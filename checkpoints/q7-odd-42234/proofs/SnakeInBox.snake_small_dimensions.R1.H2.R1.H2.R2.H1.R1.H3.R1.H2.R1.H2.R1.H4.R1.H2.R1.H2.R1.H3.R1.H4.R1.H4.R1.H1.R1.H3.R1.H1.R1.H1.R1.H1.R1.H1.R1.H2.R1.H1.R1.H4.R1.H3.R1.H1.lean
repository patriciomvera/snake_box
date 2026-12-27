import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 3473719) (lf 141841429446674) (lf 141841429446674)) (lf 102816082665643) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 1237015) (lf 3195245) (lf 1237015) (lf 1237015)) (lf 97318457409704) (lf 1513254010252525640) (lf 129207851638955)) (node (node (lf 2214846491) (lf 139650057355316) (lf 2214846491) (lf 2214846491)) (lf 855787295844221098) (lf 12765570287955625000986) (lf 1071986469257216176)) (node (lf 125905424130211) (lf 55531042021443) (lf 1144037465621381278) (lf 17249018081))) (node (node (node (lf 147339658756124) (lf 3162439) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 129207314800843) (lf 9076843046387410583718)) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (lf 837768498751226002) (lf 679955) (lf 15906676909)) (node (node (lf 12819095703) (lf 136352864600136) (lf 12819095703) (lf 12819095703)) (lf 103916332482716) (lf 1810525) (lf 16712130791)) (node (lf 3154452519) (lf 125908377247941) (lf 141302345474257) (lf 3383707))) (node (node (node (lf 5570224147) (lf 3490133) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 13758980293) (lf 128108608659657)) (node (node (lf 102815008792731) (lf 102264782405656) (lf 102815008792731) (lf 102815008792731)) (lf 846777897163456660) (lf 119311307415701) (lf 17114718439)) (node (node (lf 123156108132504) (lf 125359358771296) (lf 123156108132504) (lf 123156108132504)) (lf 105015844126878) (lf 1008927827197329612) (lf 141303956185273)) (node (lf 26940786663433) (lf 113812943986883) (lf 6913024067) (lf 3195157))) (node (node (node (lf 46732801187861) (lf 3440993) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 7449731143) (lf 15638012073)) (node (node (lf 6241394717) (lf 123156577386536) (lf 6241394717) (lf 6241394717)) (lf 136351858360472) (lf 136904298930389) (lf 16040960177)) (node (node (lf 12013887651) (lf 1917034) (lf 12013887651) (lf 12013887651)) (lf 6644359235) (lf 6376087583) (lf 141304358953183)) (node (lf 128104984289445) (lf 114912455614661) (lf 13134568226422340206660) (lf 3408169)))) (node (node (node (node (lf 13020446866) (lf 3440955) (lf 13020446866) (lf 13020446866)) (lf 129205167038635) (lf 8560262142083443753096) (lf 13208364209916567371814)) (node (node (lf 253975) (lf 3309935) (lf 253975) (lf 253975)) (lf 3557187619) (lf 15101206735) (lf 1062978719843958954)) (node (node (lf 4228112411) (lf 125356808634426) (lf 4228112411) (lf 4228112411)) (lf 855786745484361882) (lf 122610379350171) (lf 811091)) (node (lf 99517413531813) (lf 55531042086981) (lf 1585320401457348688) (lf 3195139))) (node (node (node (lf 13691617436) (lf 3457353) (lf 13691617436) (lf 13691617436)) (lf 7315267629) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 119309428007061) (lf 3187075) (lf 119309428007061) (lf 119309428007061)) (lf 1387141674136125460) (lf 14295916691) (lf 61030076833871)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 4228341791) (lf 51133398294605) (lf 25233924200)) (node (lf 6912598055) (lf 1026937276964839618) (lf 9445746397716005191888) (lf 3178765))) (node (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (lf 3288719403) (lf 14832771277) (lf 15638257833)) (node (node (lf 120409073885339) (lf 123155503644696) (lf 120409073885339) (lf 120409073885339)) (lf 170428463464486) (lf 990910679573217428) (lf 17114718383)) (node (node (lf 2885984291) (lf 1835104) (lf 2885984291) (lf 2885984291)) (lf 1144019321196232862) (lf 1008927826794610844) (lf 1153058410315186360)) (node (lf 10920940888539839889416) (lf 113263121064130) (lf 15504023779) (lf 3424537))) (node (node (node (lf 117108257235091) (lf 3391845) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 14966989007) (lf 61030211084363)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 136903762026649) (lf 17248936145)) (node (node (lf 29139809902627) (lf 2080894) (lf 29139809902627) (lf 29139809902627)) (lf 15235326147) (lf 8523603999) (lf 140204310388959)) (node (lf 128105521225897) (lf 119311039013063) (lf 128108474425541) (lf 3178801)))) (node (node (node (node (lf 145140366901257) (lf 3408193) (lf 145140366901257) (lf 145140366901257)) (lf 129205167022243) (lf 12175328519692063703115) (lf 128108608643271)) (node (node (lf 10604437650) (lf 3424627) (lf 10604437650) (lf 10604437650)) (lf 417811) (lf 1008921229322191048) (lf 59930565189677)) (node (node (lf 6375858207) (lf 1523770) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 122610245066907) (lf 2023651)) (node (lf 810742502202319010) (lf 117111478853827) (lf 123710025212113) (lf 3293443))) (node (node (node (lf 1695919) (lf 3260747) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 7315497035) (lf 66527500754985)) (node (node (lf 7969822190145161576596) (lf 3383707) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973740181) (lf 1744981) (lf 69826438291535)) (node (node (lf 6509830173) (lf 136353669906516) (lf 6509830173) (lf 6509830173)) (lf 8523341871) (lf 12839366271999406604316) (lf 25233924200)) (node (lf 127005338443943) (lf 56629748359235) (lf 9445746397715736690848) (lf 3293453))) (node (node (node (lf 12013756563) (lf 3391835) (lf 12013756563) (lf 12013756563)) (lf 3154468903) (lf 15906611405) (lf 16712016101)) (node (node (lf 120409073868947) (lf 136349643374616) (lf 120409073868947) (lf 120409073868947)) (lf 1396149972701069334) (lf 6376022039) (lf 140203773485263)) (node (node (lf 87650737709102135901454371) (lf 136354743648356) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 175926021685296) (lf 53332690034719) (lf 1153058409375531192)) (node (lf 92919941079177) (lf 1646665) (lf 15772475619) (lf 3244315))) (node (node (node (lf 99516339658901) (lf 3359079) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 16040714443) (lf 13355929156955920744490)) (node (node (lf 10805813397) (lf 109963242962996) (lf 10805813397) (lf 10805813397)) (lf 105016045559979) (lf 136903761928345) (lf 17248919761)) (node (lf 55528894275619) (lf 14161633475) (lf 123710025195679) (lf 1153061708850118878)) (node (lf 8560081976655523119240) (lf 128107132035269) (lf 130307766132901) (lf 3391797)))) (node (node (node (node (lf 13423018121) (lf 3457347) (lf 13423018121) (lf 13423018121)) (lf 1053944578930204834) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 1261021641035644936) (lf 3252619) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148170915) (lf 5704933443) (lf 15906726061)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 999920078253867162) (lf 1859763)) (node (lf 1026919682631073957) (lf 125908377182403) (lf 123710025179297) (lf 3449251))) (node (node (node (lf 1812111379) (lf 3375445) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 6241755205) (lf 57731139051561)) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 1531274456545656852) (lf 16040943847)) (node (node (lf 123705863954585) (lf 126458467762266) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 121510733455565) (lf 136905775456473)) (node (lf 126455515512999) (lf 5302181955) (lf 7181475939) (lf 3244303))) (node (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 5436465223) (lf 136904835899561)) (node (node (lf 1946378261) (lf 102265856147496) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 188022797254678) (lf 9372022478413690945710)) (node (node (lf 15235063971) (lf 136354877866086) (lf 15235063971) (lf 15235063971)) (lf 1597507) (lf 69825498701903) (lf 210015244632126)) (node (lf 101716168335497) (lf 12101532530700077023300) (lf 15772442787) (lf 3178789))) (node (node (node (lf 810733705035423890) (lf 3506535) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 8781650092566125297862) (lf 130307900334251)) (node (node (lf 14832345237) (lf 126455917625396) (lf 14832345237) (lf 14832345237)) (lf 105015911276715) (lf 1117012018828214424) (lf 15638077617)) (node (lf 55528894341157) (lf 46734143692867) (lf 140202699612319) (lf 1148553160883421374)) (node (lf 1400875) (lf 128106595131529) (lf 1062977070778040484) (lf 3522869))))) (node (node (node (node (node (lf 1335443) (lf 3506487) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 8560226109437932765320) (lf 61029942616103)) (node (node (lf 2080579607) (lf 3244397) (lf 2080579607) (lf 2080579607)) (lf 1466419) (lf 1513262256791076940) (lf 1071986469458690250)) (node (node (lf 4228128799) (lf 109963645616186) (lf 4228128799) (lf 4228128799)) (lf 855787295844221082) (lf 12765570287405265141786) (lf 1153052362329948336)) (node (lf 99517413499043) (lf 46734412161093) (lf 1144036915530023070) (lf 141304291852512))) (node (node (node (lf 1417373) (lf 3375433) (lf 1417373) (lf 1417373)) (lf 4094009387) (lf 129207314768067) (lf 9076870068535266164902)) (node (node (lf 119307817394325) (lf 3473785) (lf 119307817394325) (lf 119307817394325)) (lf 1482805) (lf 6107586627) (lf 1067481769849749676)) (node (node (lf 14966579351) (lf 1638472) (lf 14966579351) (lf 14966579351)) (lf 103915929829532) (lf 53332555817045) (lf 17114783975)) (node (lf 56628003282983) (lf 954875284611965122) (lf 123709890896033) (lf 3178761))) (node (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 14832738507) (lf 128108608659625)) (node (node (lf 120407194837147) (lf 109961363914776) (lf 120407194837147) (lf 120407194837147)) (lf 4228276247) (lf 121510330671253) (lf 16040911055)) (node (node (lf 123156108116120) (lf 126458870415456) (lf 123156108116120) (lf 123156108116120)) (lf 139650796044462) (lf 1008927827197329564) (lf 141303956054201)) (node (lf 26940786647049) (lf 127007083520195) (lf 6913024035) (lf 3277077))) (node (node (node (lf 10182836931263069331474) (lf 3490145) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 7449862223) (lf 136904835670185)) (node (node (lf 4093878293) (lf 125355600674856) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 123709622493337) (lf 17248936169)) (node (node (lf 15235113123) (lf 139653681234026) (lf 15235113123) (lf 15235113123)) (lf 97322144410151951708749891) (lf 69825364451407) (lf 141304358953151)) (node (lf 128105521160357) (lf 119310502125765) (lf 13134568226422340206628) (lf 3457321)))) (node (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 87421443301523) (lf 3482023) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 14027432137) (lf 1071985919098699946)) (node (node (lf 6375596059) (lf 126456320278586) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 121510733439179) (lf 811059)) (node (lf 125905692598437) (lf 11953868503918762827842) (lf 1585320401457348640) (lf 3219847))) (node (node (node (lf 148439304618014) (lf 3490121) (lf 148439304618014) (lf 148439304618014)) (lf 4094009381) (lf 1679437) (lf 57731273498697)) (node (node (lf 101715631349897) (lf 3219847) (lf 101715631349897) (lf 101715631349897)) (lf 1387137825643986964) (lf 14698569923) (lf 61030076833839)) (node (node (lf 2214846489) (lf 125358553464916) (lf 2214846489) (lf 2214846489)) (lf 8523341883) (lf 51133398294557) (lf 25233924200)) (node (lf 10847144907794660253730) (lf 1026937276964864197) (lf 8302034753247350751392) (lf 3195149))) (node (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 15906513101) (lf 136904835915977)) (node (node (lf 102815008776339) (lf 125354526933016) (lf 102815008776339) (lf 102815008776339)) (lf 170428463464470) (lf 972894631594852500) (lf 140203773485287)) (node (node (lf 3422855203) (lf 139653010145376) (lf 3422855203) (lf 3422855203)) (lf 4228358193) (lf 1826911) (lf 1153058410315055288)) (node (lf 10920940892388331929608) (lf 126457260597442) (lf 15772459235) (lf 3490073))) (node (node (node (lf 99516339626131) (lf 3424613) (lf 99516339626131) (lf 99516339626131)) (lf 16040452263) (lf 16040730831) (lf 13355938164705535475786)) (node (node (lf 10537361557) (lf 1376296) (lf 10537361557) (lf 10537361557)) (lf 11584834534455803985946) (lf 136904298930377) (lf 17248936113)) (node (lf 55528088969251) (lf 13624729795) (lf 105785658228184424664121374) (lf 140204310388927)) (node (lf 128105521160329) (lf 114912455614601) (lf 130307497681093) (lf 3260721)))) (node (node (node (node (lf 145140367032329) (lf 3440961) (lf 145140367032329) (lf 145140367032329)) (lf 837765199746654370) (lf 120410416455883) (lf 128108608643239)) (node (node (lf 1253401) (lf 3473779) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 1728595) (lf 1639370194860736556)) (node (node (lf 10805829787) (lf 139650460008506) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 122610245001371) (lf 2023635)) (node (lf 1026915284316102818) (lf 125907571876035) (lf 141302345490653) (lf 3326211))) (node (node (node (lf 13825851550) (lf 3342667) (lf 13825851550) (lf 13825851550)) (lf 11611234469) (lf 5436448837) (lf 57731273269289)) (node (node (lf 7969822186296669536392) (lf 3408255) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 1531274456545771588) (lf 69826438291503)) (node (node (lf 6509830169) (lf 1736788) (lf 6509830169) (lf 6509830169)) (lf 8523341855) (lf 123709890978005) (lf 141303956300009)) (node (lf 127005338427555) (lf 5302198343) (lf 9445746396616225063072) (lf 3326221))) (node (node (node (lf 14161240211) (lf 3440987) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 8707854109071898132676) (lf 15638241481)) (node (node (lf 837756402579759250) (lf 1245208) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 5570617367) (lf 140203773485231)) (node (node (lf 11208532131) (lf 1867876) (lf 11208532131) (lf 11208532131)) (lf 175926021685280) (lf 6510338127) (lf 2089087)) (node (lf 128104447402149) (lf 44535120453701) (lf 15504007363) (lf 3277083))) (node (node (node (lf 117108525703317) (lf 3408231) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 14966972615) (lf 13355938164155175485482)) (node (node (lf 12684894365) (lf 116560312827956) (lf 12684894365) (lf 12684894365)) (lf 105016045559963) (lf 1117015867454554312) (lf 17248919729)) (node (lf 29140078370853) (lf 15235375299) (lf 140202833862863) (lf 1153061708850118846)) (node (lf 8560118005452542083208) (lf 114912455598217) (lf 128108474179749) (lf 3424565)))) (node (node (node (node (lf 13423149193) (lf 3178821) (lf 13423149193) (lf 13423149193)) (lf 1053944579064422562) (lf 129207314784459) (lf 9076870068535266394310)) (node (node (lf 1261025489527685128) (lf 3375481) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148170899) (lf 5704933395) (lf 130307900350669)) (node (node (lf 10671579287) (lf 125357748158536) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 999920078253801626) (lf 1728691)) (node (lf 1368103) (lf 117111747322053) (lf 141302345490641) (lf 3482023))) (node (node (node (lf 3422724115) (lf 3391829) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 7315497029) (lf 66527500509225)) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571348) (lf 119311307530389) (lf 17114718443)) (node (node (lf 123705863938201) (lf 136354072559706) (lf 123705863938201) (lf 123705863938201)) (lf 8523341855) (lf 121510733455517) (lf 136905775456441)) (node (lf 126455515504802) (lf 6912794691) (lf 6778806339) (lf 3260687))) (node (node (node (lf 46732801122323) (lf 3342687) (lf 46732801122323) (lf 46732801122323)) (lf 11879702699) (lf 6376005711) (lf 128108474212521)) (node (node (lf 4093878299) (lf 109962437656616) (lf 4093878299) (lf 4093878299)) (lf 101716906541208) (lf 188021991850006) (lf 16040960233)) (node (node (lf 11476983971) (lf 1884262) (lf 11476983971) (lf 11476983971)) (lf 4765294659) (lf 69825498701855) (lf 210015244501054)) (node (lf 128105521160359) (lf 12101532526851584983048) (lf 8634112179769926238370) (lf 3227941))) (node (node (node (lf 954848893111279762) (lf 3539303) (lf 954848893111279762) (lf 954848893111279762)) (lf 11879702701) (lf 1712209) (lf 130307900137643)) (node (node (lf 14832607389) (lf 128654940913716) (lf 14832607389) (lf 14832607389)) (lf 105015911276699) (lf 1117015867454455960) (lf 17248690353)) (node (lf 10773132750418941878306) (lf 55530236715075) (lf 1144037465621479630) (lf 17249067257)) (node (lf 58826892337187) (lf 128107668971721) (lf 1044961022799544484) (lf 3359031))))) (node (node (node (node (node (lf 1597587) (lf 3522871) (lf 1597587) (lf 1597587)) (lf 102815948431523) (lf 8560262138234951729288) (lf 56631493189671)) (node (node (lf 204823) (lf 3342701) (lf 204823) (lf 204823)) (lf 434227) (lf 14027448525) (lf 1071986469458690218)) (node (node (lf 6375612447) (lf 116560715481146) (lf 6375612447) (lf 6375612447)) (lf 855787295844155546) (lf 122610379350227) (lf 1153052362061512880)) (node (lf 125905692565667) (lf 55530505183301) (lf 1843297) (lf 3162371))) (node (node (node (lf 1679517) (lf 3408201) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 981897982156300482) (lf 9076870067985174806694)) (node (node (lf 101715094446217) (lf 3506553) (lf 101715094446217) (lf 101715094446217)) (lf 33538661720085) (lf 14698586323) (lf 1957999)) (node (node (lf 14966841503) (lf 139651399532616) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 53332555817037) (lf 139654621749478)) (node (lf 6912548903) (lf 1026932878649893058) (lf 123709622460577) (lf 3211529))) (node (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 15906480331) (lf 16712016103)) (node (node (lf 102814874558611) (lf 116558433779736) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 990910679573217476) (lf 16040911023)) (node (node (lf 1335331) (lf 128657893703776) (lf 1335331) (lf 1335331)) (lf 139650796044446) (lf 1008927827197264028) (lf 136904835801273)) (node (lf 57727649128485) (lf 127007486189767) (lf 7181459523) (lf 3375385))) (node (node (node (lf 86321931657363) (lf 3514795) (lf 86321931657363) (lf 86321931657363)) (lf 12819226795) (lf 14027448523) (lf 9150634525732254580904)) (node (node (lf 6241361941) (lf 126455112319016) (lf 6241361941) (lf 6241361941)) (lf 94902964506261946789871642) (lf 136903762026697) (lf 16040927441)) (node (node (lf 8338730055520019054755) (lf 2031736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13356277955) (lf 69825364451359) (lf 141304358887647)) (node (lf 128104447385737) (lf 128106595147973) (lf 13134550210374361710628) (lf 3522857)))) (node (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 10201784466) (lf 3359091) (lf 10201784466) (lf 10201784466)) (lf 483379) (lf 15101206733) (lf 1941613)) (node (node (lf 4228112407) (lf 128655343566906) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 121510733439131) (lf 679987)) (node (lf 125906229469349) (lf 11953940561512800755778) (lf 1585320401457250336) (lf 3227907))) (node (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 5436448843) (lf 57731273498665)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447603) (lf 14698569875) (lf 69826438324303)) (node (node (lf 6509830175) (lf 126458065109076) (lf 6509830175) (lf 6509830175)) (lf 516127) (lf 53332555767885) (lf 3080313)) (node (lf 96218610196643) (lf 1630279) (lf 9445746397716005191840) (lf 3244301))) (node (node (node (lf 12013723795) (lf 3539287) (lf 12013723795) (lf 12013723795)) (lf 4228259887) (lf 14832738501) (lf 136904835915945)) (node (node (lf 120407194820755) (lf 126454038577176) (lf 120407194820755) (lf 120407194820755)) (lf 170427658059798) (lf 990909030104334484) (lf 131407411994831)) (node (node (lf 2886000675) (lf 126459138850916) (lf 2886000675) (lf 2886000675)) (lf 4228259873) (lf 6510338139) (lf 1121531562716496056)) (node (lf 97318121824421) (lf 126457663258823) (lf 15369789635) (lf 3522841))) (node (node (node (lf 117108525670547) (lf 3457381) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 13893198023) (lf 13355938164705535475754)) (node (node (lf 12684861595) (lf 139649252048936) (lf 12684861595) (lf 12684861595)) (lf 11584834533905444192282) (lf 123709622395033) (lf 17248919785)) (node (lf 29140078338083) (lf 14161600707) (lf 123710025195727) (lf 140204310257855)) (node (lf 6789194545579406164104) (lf 119310502125705) (lf 125909316706469) (lf 3309873)))) (node (node (node (node (lf 110512261243017) (lf 3522881) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 129206509478091) (lf 135805726957799)) (node (node (lf 18143619768341) (lf 3506547) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 696403) (lf 15906726117)) (node (node (lf 10805829783) (lf 116561655005256) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 120410684874907) (lf 2023603)) (node (lf 1026919682362613922) (lf 117111747289283) (lf 123710025179345) (lf 3350935))) (node (node (node (lf 1204243) (lf 3178833) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 6241787981) (lf 66527500738633)) (node (node (lf 7969822190145161576584) (lf 3441023) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 1531274456545771540) (lf 13503516619794991923246)) (node (node (lf 10625756950164884652056) (lf 139652204838996) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 8523341883) (lf 123709890977997) (lf 141303956299993)) (node (lf 95668787273890) (lf 56630151028807) (lf 1859683) (lf 3162383))) (node (node (node (lf 7748434236364146507923) (lf 3277149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 1695823) (lf 15638241449)) (node (node (lf 981871590655615122) (lf 139648178307096) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 6375923735) (lf 140203773452495)) (node (node (lf 11476967587) (lf 139653278580836) (lf 11476967587) (lf 11476967587)) (lf 175926021586976) (lf 8523620447) (lf 69826438225983)) (node (lf 101716705222823) (lf 40136939708425) (lf 15504007331) (lf 3178785))) (node (node (node (lf 117110136316053) (lf 3424615) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 16040714439) (lf 131407546245323)) (node (node (lf 14832378013) (lf 123157382692916) (lf 14832378013) (lf 14832378013)) (lf 103916399648923) (lf 1008925627771322520) (lf 17248886993)) (node (lf 55528357437477) (lf 8338874188302428700867) (lf 140202833862815) (lf 1153061708849987774)) (node (lf 8560118009301034123400) (lf 128107668906181) (lf 130307497435301) (lf 3473717)))) (node (node (node (node (lf 368669) (lf 3195205) (lf 368669) (lf 368669)) (lf 1417261) (lf 120410416439491) (lf 9076870068535266394278)) (node (node (lf 1261025489527668744) (lf 3408249) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550824099) (lf 745555) (lf 130307900350637)) (node (node (lf 12819095707) (lf 126457259802696) (lf 12819095707) (lf 12819095707)) (lf 103916332548268) (lf 990912328639266970) (lf 135255098540210)) (node (lf 2751782947) (lf 125907840344261) (lf 123709890961617) (lf 3514795))) (node (node (node (lf 1812127763) (lf 3424597) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 7315628109) (lf 15638257893)) (node (node (lf 10404368998033204142098) (lf 92369177608216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828761849185206420) (lf 121510599237829) (lf 16040943823)) (node (node (lf 88521290514584) (lf 1785946) (lf 88521290514584) (lf 88521290514584)) (lf 140200551866543) (lf 123709890928845) (lf 136905775325369)) (node (lf 1384489) (lf 6912860231) (lf 6778806307) (lf 3293455))) (node (node (node (lf 46731190542357) (lf 3375457) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 7449747535) (lf 16712016073)) (node (node (lf 6241361947) (lf 116559507521576) (lf 6241361947) (lf 6241361947)) (lf 136351858458792) (lf 188022797156374) (lf 17248936173)) (node (node (lf 12013854883) (lf 139653412798566) (lf 12013854883) (lf 12013854883)) (lf 5033730115) (lf 6376087631) (lf 1720444884026638398)) (node (lf 101716705222821) (lf 12101532530700077023240) (lf 1876069) (lf 3309861))) (node (node (node (lf 954862087250813074) (lf 3391851) (lf 954862087250813074) (lf 954862087250813074)) (lf 11879702697) (lf 53331750412361) (lf 131407411962059)) (node (node (lf 8117414157133615939732) (lf 136351522422836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 1794139) (lf 1153052362330144976)) (node (lf 95119098552483) (lf 46734412128323) (lf 1008928926708908190) (lf 141304358969569)) (node (lf 10994520702001000833058) (lf 119311039013001) (lf 1062975421309026468) (lf 3408183))))) (node (node (node (node (node (lf 1597603) (lf 3391803) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 8560262142083443769480) (lf 13208364209916567371846)) (node (node (lf 188435) (lf 3285391) (lf 188435) (lf 188435)) (lf 3959857203) (lf 14027448521) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 123157785346106) (lf 2080595991) (lf 2080595991)) (lf 846779546229620890) (lf 122610379350219) (lf 1153051262549885104)) (node (lf 125906229436579) (lf 55531042054213) (lf 53332690051153) (lf 3187075))) (node (node (node (lf 1679533) (lf 3424585) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 119307280490633) (lf 3539321) (lf 119307280490633) (lf 119307280490633)) (lf 1387141674136125476) (lf 14295916739) (lf 69826438324327)) (node (node (lf 8191210140627843104918) (lf 119860995244116) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 516155) (lf 53332555816989) (lf 2039929)) (node (lf 6912532515) (lf 1026937276696404162) (lf 141302345441441) (lf 3227913))) (node (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 14027432133) (lf 15638257865)) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 8117540287063797563540) (lf 17114718415)) (node (node (lf 2617548835) (lf 136354475212896) (lf 2617548835) (lf 2617548835)) (lf 139650795946142) (lf 995415378645057692) (lf 1153058410315186392)) (node (lf 10920940892388331929636) (lf 127007486173379) (lf 7181459491) (lf 3408153))) (node (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (lf 16040452267) (lf 14027448519) (lf 1925227)) (node (node (lf 6241624093) (lf 128654135607336) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 119311307448473) (lf 16040927409)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 8523604047) (lf 141304358756543)) (node (lf 101716705222793) (lf 110514274869385) (lf 13134568226422339960868) (lf 3195179)))) (node (node (node (node (lf 145138219417609) (lf 3375425) (lf 145138219417609) (lf 145138219417609)) (lf 129205167055019) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 10604445847) (lf 3391859) (lf 10604445847) (lf 10604445847)) (lf 417827) (lf 15101206729) (lf 59930565189709)) (node (node (lf 6375596055) (lf 136351925076026) (lf 6375596055) (lf 6375596055)) (lf 4094124077) (lf 121510733373595) (lf 203416228479026)) (node (lf 125906229502117) (lf 112713432342723) (lf 1585320401323032608) (lf 3260675))) (node (node (node (lf 1695903) (lf 3244363) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 5167996997) (lf 66527500755017)) (node (node (lf 7969714099905612644488) (lf 3359103) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973740197) (lf 981901281160872082) (lf 69826438324271)) (node (node (lf 2214830105) (lf 128657088397396) (lf 2214830105) (lf 2214830105)) (lf 1040447) (lf 53332555767837) (lf 25233924200)) (node (lf 127004935774371) (lf 4899528771) (lf 9445746397716005126304) (lf 3260685))) (node (node (node (lf 14161207443) (lf 3359067) (lf 14161207443) (lf 14161207443)) (lf 7449485359) (lf 15906480325) (lf 128108608430249)) (node (node (lf 120409073901723) (lf 128653061865496) (lf 120409073901723) (lf 120409073901723)) (lf 170428463366166) (lf 990910679573102740) (lf 131407411994799)) (node (node (lf 3422871587) (lf 128658162139236) (lf 3422871587) (lf 3422871587)) (lf 4094042145) (lf 69825498701915) (lf 9445854497302006923448)) (node (lf 101716168335525) (lf 126457663250626) (lf 15369789603) (lf 3195163))) (node (node (node (lf 117110136283283) (lf 3539301) (lf 117110136283283) (lf 117110136283283)) (lf 8781505959783715651750) (lf 14966972619) (lf 109411845445267746617638954)) (node (node (lf 14832345243) (lf 102266661453876) (lf 14832345243) (lf 14832345243)) (lf 105016045559987) (lf 136904298930329) (lf 15906709713)) (node (lf 55528357404707) (lf 15235342531) (lf 140202833862875) (lf 140203773386943)) (node (lf 8560118009301034123428) (lf 119311039013061) (lf 130307766132933) (lf 3375413)))) (node (node (node (node (lf 11275534473) (lf 3547567) (lf 11275534473) (lf 11275534473)) (lf 1053944579064430763) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 1261025489527685140) (lf 3539315) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550840499) (lf 6107603027) (lf 15906726093)) (node (node (lf 12819112095) (lf 119860189937736) (lf 12819112095) (lf 12819112095)) (lf 11658617006051033448476) (lf 999920078253867210) (lf 1859795)) (node (lf 1026919682631049378) (lf 125907840311491) (lf 141302345490649) (lf 3416479))) (node (node (node (lf 1543675923) (lf 3342673) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 7315529805) (lf 66527500738601)) (node (node (lf 7969822190145161560200) (lf 3473791) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 1531270608053633044) (lf 13503584176538449985582)) (node (node (lf 123705863954589) (lf 123159932829786) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705583) (lf 123709890977949) (lf 141303956299961)) (node (lf 126455112851618) (lf 6912811079) (lf 6913040483) (lf 3211535))) (node (node (node (lf 1220629) (lf 3342685) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 5436465227) (lf 136904835899593)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 188022797254726) (lf 140203773452463)) (node (node (lf 12013838499) (lf 128658296356966) (lf 12013838499) (lf 12013838499)) (lf 175925887369248) (lf 6510338079) (lf 210015244632158)) (node (lf 97318121824393) (lf 57729796874311) (lf 15772442819) (lf 3391779))) (node (node (node (lf 117110136348821) (lf 3457383) (lf 117110136348821) (lf 117110136348821)) (lf 1369121227842879528) (lf 16040845519) (lf 131407546245291)) (node (node (lf 12684861589) (lf 125356405981236) (lf 12684861589) (lf 12684861589)) (lf 103916399583387) (lf 1117015867454554264) (lf 17248886961)) (node (lf 55528894308389) (lf 1613893) (lf 140202699612367) (lf 1153061708313116862)) (node (lf 8560118009301034107016) (lf 119310502109321) (lf 1062977070778040516) (lf 3506485)))) (node (node (node (node (lf 630829) (lf 3342661) (lf 630829) (lf 630829)) (lf 3288703019) (lf 129206509461699) (lf 8781695141208057757862)) (node (node (lf 119307817394327) (lf 3424633) (lf 119307817394327) (lf 119307817394327)) (lf 12550824083) (lf 680003) (lf 15906676941)) (node (node (lf 14966579355) (lf 128656283091016) (lf 14966579355) (lf 14966579355)) (lf 103916332548252) (lf 999919527894007962) (lf 17114800375)) (node (lf 56627600613411) (lf 125908377215173) (lf 123709890961569) (lf 3547567))) (node (node (node (lf 3422740499) (lf 3473749) (lf 3422740499) (lf 3422740499)) (lf 12684992677) (lf 14027432139) (lf 136904835916005)) (node (node (lf 87421711769747) (lf 98966247473176) (lf 87421711769747) (lf 87421711769747)) (lf 846776247694688404) (lf 121510599237781) (lf 16040943791)) (node (node (lf 123156108132508) (lf 139652607492186) (lf 123156108132508) (lf 123156108132508)) (lf 140200551866527) (lf 123709890928797) (lf 141303956185305)) (node (lf 26940786663461) (lf 12027736546106405347394) (lf 7181492323) (lf 3326223))) (node (node (node (lf 46732801155093) (lf 3408225) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 6375989319) (lf 16712016041)) (node (node (lf 2214830101) (lf 119858042454056) (lf 2214830101) (lf 2214830101)) (lf 136351858458776) (lf 123709622493385) (lf 16040960209)) (node (node (lf 15235080355) (lf 136355146301546) (lf 15235080355) (lf 15235080355)) (lf 5033746499) (lf 8523604059) (lf 1720444884026638398)) (node (lf 97318121808009) (lf 12101532530700077006856) (lf 57731139018789) (lf 3309863))) (node (node (node (lf 954862087519248530) (lf 3178861) (lf 954862087519248530) (lf 954862087519248530)) (lf 11879686313) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 1302559) (lf 1474612) (lf 1302559) (lf 1302559)) (lf 7010609527555859234970) (lf 12765570287955625001034) (lf 1153052362330144944)) (node (lf 99517145063587) (lf 55530505150531) (lf 1144037465621479582) (lf 17249067233)) (node (lf 96218878664867) (lf 8560262142083443769540) (lf 1062977070777794724) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cbe163860c965b0b2c4d782c88f731ee40154b2b810a2ca61db84da908f22d4450884715c52c9e31e85f6964b1c8c3b84b23913622c44218b21893a15345714b1f8d4a1c0a58ec335051a1d6c58282ca93c327843fd48618266162c430873090c721944314b1b800a034456c4b1982662b8c2c58a5b10b92c5e03a80b6962b16fc3034b13864a1dca574c3ad15d12c3602b8b0c962301bc15f4b0f85ba01d41704b0d86ee132a57bcaf70e392c2e0bb89d494cf299c3fd475d865e1d72584c68d0bc12c1e02f82aa960b22d43ffc8a10ffd2c0e45a8b01914221d257fc177054e280c4eb4afd9172282c2594afb8ba21a0a57cc84b10ca200a446cab70592223c45687fc8f431e84446870e95ef000c00285da95eb2114456888e933312541db838709ae26642594ae595ca226a579c0570e5a29cc56b489f82661cb42c5886190c2227a52eca5d15ad2bc624a84d913e327c44214aef94b6226a576cae30f3b212c0428327051a1e7440182ca94e329c44254ae795ce0aa2575c49509652ba6352860695cf296c3f74ae58f422b923ccc4d7108e1e6445a8a6895cb210c571c08509b12b8631a89f713ad2b7e16a874895bb18a44b9c70f12e61cba56dc89b0f4222bc5324ad9884e147a56bc495096920564fb85e28f3f1e7c40a4ad5884e1472569c6a70c0d2b462aa8756959f1e844468ab693a70c9c146899c8ce70a143394991892e274c25b899111192b3614682ca959706943044ac98c521ca2563c6270e512b163538608958718dc397437b86f60ebc1ed4ac1810a026255fc32705952af64c282ca957716e434783890bc12ae63fd88b10f892ade146870e8f1322ac3c447ab8f5600aa55ac3ad09b52ace04284da8ce70214166466d850a0b2a218c6730cda10c42064ab18d4e29ba438c9e110e12abe44d87a110e229423fac05f0fe92ab6143830d054d1ea63d4802095571254554c05f09691e1e31a83870bc11e163c38784954f0edc26b4aa5914a282c25a4aa38f32227c3964aa180be0aa2436c3870bc221b425946b580561ad43de885911110c7e1b3844107510c7618f802306392a7e2528518948312345204a9d8896111c2fb4a9b8d8a2a660d9861c952f11443514a95889a0e8a549c44d07512a463628704951f17242fd4a8d951a247431c88e4951b18ac31688da951713b42d84a89878a186a543c6470c392a163838a8384c21bf2540c89d0e5129fe45a8a270e5120a6445882894fb15342c54a7b873e133a53cc32714ef066c1644a75866a28ea539ca07113921064208a718e561e744524a6f865e1d623a5c2d70e9529b616b874894d71aec4de4a698aaa2992533c8b110cd2996197875a94c7155451d8a6193d2135a52fc8a1108d29764cc84d694b722c44214a59847e0af252bc9d910cd29563888a53831a19542fc4a51876e181a527c5cb0e391efe0c686550b961a542fc479580561e543df4a4d90e222c44114a4b8e321a1241dc83b115a217a524c6b10ead291e0688308948b1a7c01447e58f3e1f92521c39f0bed290634f8706947f16dc3034a3d8b6e182a51dc5550eb51f8643487e094731b543b84a3784d200ca430c79910c128d63228746946720443f8c8ad0fe128c6317872e90d322b443447cb90ca1f2a4f3c9e70eb128be32e8746945b1a9c3074a2b87361312514c7fb1162203a513c799113d28963ad84630eb1288e14b83028f6f00ac05e87b70f9f22ac3e749ff8e5a27fc3ad4a2189ae11843ab4a1f8f4222bc3ad4a1d8d8e286e244870294330e8401447f5892a12da3f1c7f503921e6e3cd87e2942f1c3c3f788b1111928561ca84c494271b043b949e393c60722507c4a5141d2846211851e941f14cc28c47f98f3e1fe23cbc7f10f2e22743964a0d913a22b43f882aa94171e744204a09896e21b6436888b107d1fde42088650fed281e456883a940b0b543a64a03933e1fd2500c75913ff226c4fec8b1115d27ee4ec889a93f317944fbc9b30e5d27d63ac89f3915e27c63d089ef91361cb24f1c9e30fc527b631f874690571e7441549eb877a135c231860693d3211c4f3c8a1116927962df870e8abb12742ae83bd09ad278e3cd88a30e5d27863d089df91361cba4d8c72f13621fc24eec7810e8d276e14281a50556182c3f789d9916221c24ebc3870bc927562db85e293a7125c38749d1849207f24e7c5fb0bf2113c3508028939b17ec2fc844f0745272e23a89be93931b5c23a8032938f084434549c5835e193431049c38d721a2a4e0c7210e3926fe1368032937b1c7c3bd87709377111411b80289373082c18449b78e360bd428c49b584020c124d9c869136322b444e49af8112021c4d549ad900221de44588769357069c0d4897792ee00024d4c1670bf9269e026871c934b03ec18149a38606049428c49a181a214624cfc79b10d9267604282ca9337069416449999322210a4cbc4510d0526563cb87f10551264e3cb883b096926463d08838931f1a143458243131b111401447ab8f6e1e2e010878b0f551e163c280009317175c211868893130004010878511521ea24c3c2c9130b226c4c1c8b10ff5260621085770a2d25fe19a875892fb0e1c48c497b878225e620e837492ef00ac3c488ab0f6d25d63db802a92e72234458889a92e30da41b3868292df06bc310496d80ea132a4b5c18d0bf5) (ReplayFast.packedGroup 6 0x1a4c010888498871fcc3ff879f06560c341a88b61037e3042586c17710d21fc42f28b0d05553106353897e8947128c4254c3f8346067c4bb4c3d8a4a11fc2c44c3b8bf617dc120819098732a74248417382e60a9a1a2c495116a22e441e8a5f068a1eea61bc335182130d60da8c33800e054c4e64c318f3e22ea617c47d0f5530b60d28c10985719442fc4c29866a0b2a423c84717d9309e2df86a7109630964598756984711d41e44c218b9218fc390861a983f129c1cc8374983b1e5c44849ef8c8a1d2222cc72108b1207e57188d4896b22d414687ba88b3192c3a343d3850a212a1c6c9490a9a24f21a2c86309ae0d142c443618f4227ba000c38d0002207a1a2c36108b212d4259805b07a610cc1a24c1b851a212a60ac2871095206e38f8774877f305405d4345871a206c1a287850b860efa60cc84b1165305e2968389096530563e78974982727cc5f64891861a224249fc93f0aaa157c49b493f9296153449f4c11851a0b22607c2030d0d30362348473080d302e10888a898130fbc1fa8700980f208401483a10bf93016133826b02c9300e0d98624980308445df868497ff2efc3414bfd806211bc5fdc68b1102084a5fcc6470c352fde239846f06e92fd6091808e97e711cc1e74ac58b7e2b125f8c11f01a52fbe2dc85e097db0cd43ad4beb805a16022bfc5d905321c722bdc57f005e15ea5f4c6e30dda1a0a5f3c4a70bae1c725f2c12301212f8e2e9861a97c30a6438e815905712f7e15d82c10532064a5e1c085118d2ea65bb854509892dde26580f90989280e14d84a90e39228629c88a0938b08c4342489980060a6c44c48b1804a034a456c5b7034a212c30584d389a60b32455c5fd10cb055443248a18a0e14ec4408028913301bc44bc2bd057608fc0c94895894a108c20d8507074a1312449c64b0e9922461438177054d222e2118374910f195c3a648818d0608dc34548658466064242cc17513a921463168a02901b1c844e24021901a0082000c80d000100ae42c802a8f2321643c847af910e1eba3c9c8870f251e3e443878e9063221c41847eb910e1faa3c6c8990f191f6e44c87da8f4f22643d3484f91562202416c8ab10591f9e45587e68f8322ac3e047bb91421eea425c8ad16ed05464568150903322b44284807915a201a40bc8b1109d1f3640b87cc8faf2194425436391160d8a387c8970e1d1ef644a870e8f77224438747b391261c3a1b1c81906c505463eb815080571ef401547af8f7600aa010c7b300411eb63d680208f271ebc01040018f2600023c8c79100011e3e3c780008f1b1e3400049c78bb2271a57fc63915fd2d962db8b6490db18ac436405380a2014a56cc4ad15b12c6e2568b1a93f716dc4fd4ba58b962f0a516c5bf14592e7e16c8ba88e9f0b643a74a138e46284a5b3c2d9173d2c2e3168b0a9537175454d49c38ba2270a4e2c5d513892ad61198ba493a3087c4e8484388822d9a3fdc0850e5a226c45887fb10860b3c165819b0e1a2ad43114bdd82fe062410a4bdb82660d4a5ecc0fb0a922f5e013832293cb108428b488f915a223c4f24bd588421a0a5e9c47708d21c125e8c6ff08d61c1a5e7c015080d2f36210847883a307442014bcb802a02da5e4c67b0a391fce45087f290fb22b443e4bc7840209ba5e2c39d0bfd2f0e34d8683088217da5e0c11f06052efe34b869900511ed63da802a977b08dc10a4b89876e2e2258ac3b716292eee12c825705912ee619d855b0eb51ec601088590f612ede2af8bb5893a135a5d9c7090bc12ec638d830288971bfc2258704975f0a140428bad859a2be426e47898f120002525ca4b0601092e126824b05912eae3868ae2903b22ac40e4ba98cc613c43a8474f8cc613c43a74ba7808a03ac03f4ba582aa065a5d1c01501592e860ae815b06012e7e00a84f101692e7604288c4973713c43a64b9984660c025cbc62103360b325cac1a70b8618225c9c21106012e461c985f6971f1f1404d4b899712181a5c6c6590e912e2e24e892697131c2426d4af78d2e1a0a522c39d0bed22a6184830101da263a410c6a11489014e0298af6868b22a44104343868a00b41a14b878c5e0edc3948aef09b92e1619d85690eb5279e3858b510eb121d64f388749707099c10a49fb8c521cac4fd860a97030af415c80f700f52dfe225849090db16dc4364b7d851a2dee19382c896f3197c56f4b77911e1c3a5bac1810bf12dce3648b71867a1dca5b7c27d0d921c125b6c6510bfd280e0bb8a0316152dae002800716852da628c851b06e2109a57ac5b70b72255a55bcab715ea2b8a3f0c7e103911ed645487b49407280c1534b6786ce109a5b2c60714ae17825b1c70f15ea135a5b0c287054d2d7e142899c96bb1c7c3bd87468a17142c38e4b5b8d72186a41ec8a110792d66365877090d7228443548af916222bc53747c991421f225a8cb51116d1a06340851e904f22844134b578b7e1a9c5654b55850a2af2402c81710092d4e19789f496a321dc3034ad9800a012c56c4b4f8d020c225a6c05101a52c963608b2496970edc5a4c4d70c0e2d1e43b8848968b29fc3ad4b4385421c725a0ca7f0ead28d63908a34967f2c0c3ab4b3d852e293a59dc63f0c392b6e56d873096731ca453984b2966f194c5214b358b92063432185fa96670214571832f15f20b2a598c5b90bc5)) (q (ReplayFast.packedGroup 6 0xb2c0d28085119936de1fa8a949b6b03ec07783049b67113c1d24db18abe1d5a6d7c4e7015d36b622084249b5703b40694da98466084a4d8c2851361369e2e887230c49369624a8b329b4715542c44da1827a16ba6cfc5b71b3a366c6358d9e9b37275442c8d9a9b3f30fc4ba81c704521e2a635c1a318d618226cec1751b3705ac4c44d9982e20a241554d97810a025a539ca73096d282624a805f141136562e886cf1a79364e3658772999f1b7c2d74a098c720e1c5048cce9b2312742a684d69b1f020c2b08c609b1b09d40ba81c69b0700346c14851861a0a1c4284d8b8ace29226c2c49d1b09333e0bb8ccf0e16275a6c4c6a70eb1361e23d84029b0b157c26c4d8387620f6a6c0c55f0eb535fe24e854d09b135f628b8d7b88ee1a0a082c6d10aee1de2081c103020a1d6a6bcc7790dc61dd26bbc28b109535d60a78147054d35ce57c84da9ae30a4424d884a9adf12541a64d6d810a0b3a6b5c781146905ce18981729ad30cf41804d6786260a9c6b2c22506a1358e18a813115453586324861c9abf117c3034d5d84da0d1a6adc20f067a0c226acc285065a02241654c59862a31625ddc32f050a2eea6abc64d0e99333e0bb8639199d2bbe0da86248d5b1ab43da433b86760b2c087875a94172bbc26d45df8f7a1c3c4258a0b0ff2227425b82ab0bbe1cba6aac4a50999354e3c9880a9aa3157c40187d715c5353e1ae840c9a9b20141664d4b8e261dc26a4c08909b1351e2bc851698bf1e8444d43298652317a6a2c433086a2baa070c0e706a6038406f8ad681cf039c0718ad69a8715bc3ba4d4182f20c4c1534d3f86722eee5dd87589a7b083c3424d3b865e0b22457c8af113526c64d882a69a7313cc0594d378d86187269ac63702ee2052699c125023e0c12698c0b3022a0242697c13315470d4c55188128fb3311c3ec817a9a5b186c58fc6210d8a06d20e5c5b7034a30443fe880110d21e6c41488770bc2072c1ef86090d1a09c423d8b1e9a5716ec2de8784999f0e1c4eb82ab0e12333a694c5af0e7e16aa573c49500be2b9c5714a2f89d628ba693c0b70166045409f4d259076162a691c031068134863058083187d347e237851c9a3b050c09e8599022e1dd2598c119027d1a760bc8b308d371a7434d80289a370b5c68cc0750575345e01280230d45345626d8a4d968e182a3e6ca4d07b90d360d28085076e18cc0068ab3109221343cd87cd100a072c04d834d059d344e32e84089a230db423383ce9a1f0eec1de89769a1b34041654d0b89b6212c4224d0981921472683c48f080d34161b283ce9a07123c2d94d0190961ff267fc0ef060d33f61658995932a1ff267dc3271225094638a8303061208d419141fd860608d4184414d84a205340fe4bbd94460c1c1328bbc99f306342fc4cf78bc633d638582a6912b129466a85331932146444a851c99e7046409e4b5b8ba22d6a678c5bd0512212a677c45f022225d21d7c49f075e136a02cc05905160aa2676c4c9099603ec50c4ceb802a1012674c5f10be6114a5fdc71917f5339e35c861c99cb127c3c44ce387422c9a2b1c5630ead338624b850099bf127c4254cdd80be1e5a66dc09b0f9a213266cca0b0f79335e1f283650749334e669897499ab129429984c899a731e43d049ed8e4227b2668c36b08da0f22667c7f7096d33361db89149997267c3d941c982ee07221c1c38307b133262dc87a0998f1e8c0084cc5876e330e303870909ad330639086450e99317662e8974812b297c41e8c61012a2b5a0cfc5c3033e182265fc367197b11041d24c638e22318a65dcc9909992f6e1958bda992b190464a4cb9892e12ca659c3af196532de12681ca910f13c44434b51894a24fa1dac6b1076a2d445244cb5873e132a659c49f09ad32c652d8822995f125426b489389e2224a656c46d084d326e64d851699571a542fb4ca9846a1a12653c8650d1132961958ca3861a2f6a650c30d05d1327e00683da993b047c02a4c9b823e147264cc0eb008a01e2636c631034a1cac4c2c9851821313e14382a905d20b9c02d810b189d11f61438c6c876711f41d983dc98530a3461442eb80da03f205ec2e705d60a5405e49878c6206944c3872a992f10fc2484c958b92290a649c0f5016d041e083803d0179324623e83d8991f16dc31685e4991b1fcc40447978f2e0aa2645c41b092132261cf85fe990f0e7c2624c85894200f426c4c8387321312640c7d3017931fe43b87b29443159c5104a618ace2984524437d8f6a0df44ba4a7594ea23fa63ec7210c4931ee2dc88fa813b017404e437d8f520df43c44c798b7a16ec3c44c778aaa318253aca75129131d62e485cb12861a9c4a24a7594ea25a2639c49909361e22638c7b512ea1ee43c687a918920df2637c15b04251f463c681070fa202f253aca7511d531b61868a3298d313c46344c6b849e095c0e3437d89320df42594c43944e202253acc4314e931a632b8746988722d462188ba98cf13c422c4a3380be2f6c51982a898cb1764631c2070d09318624a84d898bf0c3462ec12d06a5316e01c87eb817a1f4c3f5827686230a1c1888c5980c20aa262ac5c90d2a315262bc5c918ab18f42fc4c5382ee179a628c08511a5313e12987b6989b11bc4214aa5954a1cb2625c6af0eb13126297852d0f15311e24c849b0f0931161958b44910b) (ReplayFast.packedGroup 6 0x1f6e3ed87ac9e3b108c75a4f1b8da21de278cc0290742131278bc00d13c53c5623383c89e27138c29e84c89e23061c15e4d39803634e22d3c01b016602b42d384f29d3f15c474f4f0f8d7e3c3613e87009e170a6c784c29900113c1e24a8b628d5b1abc35643839a8a0e0a505c49514161ca2782c6f70dda0912780cf010a313c0e2528a9f1e03145c064841b00513bfe3ff87bb0b822cb277ec4ab095a0022679c5b319e616a277dc4e50cba2d7277cc235042d3bde0c085fa967f1a9c59f8ac4942f22442db8a169847187461186209deb061c2fe420d841a00ca779c6250c3a19041e44ef18dae1dca777c6f50b593bb63208a889dd70ae458782be9dd31d6451286b4845308bc1144d65845635920cec28f033a34ea773c2fd1d553b9635e86bf00653b8e0348e2a9dc33b84471863112993b86314863711c93b7e4a9863711d53b7624a83609db718a40bc89d5045e0a9a76cc6470d860f142a14ed7927a36044b44ed58d821c8c543861b078a28da769c5b70c521782768c53b0a7200a2767c71b094e12a415e8ecd82fe0022765c07501e603d468c871b09913b2612082be9d8f15dc762c57900653b0e38b844f08a21332760c18d19f217ec2278dd49d7f1c443898ea693e727cc6c04ccf8dba333a5e0c0ef1cc11f960928bc08fc31f84647434b834a18b42db81770bca219c43789830fca1fe416481c706960a9a75ec7150e3218845f1826b03693aee26484cd09be0e9229ec53d0a7e00a275ccdc10f593ade29c851c9d6b1a24341826704253ab63418ead0d0d3ace388876b0d053ac61938b2c9d5f1aec5ff86870ee63ab62ec8eab84ca084a754c0f905753a9e1cf8c870bee17ec5bb8451048200a26abc7211aad3a960d286330c152d1e5a384dc993b1c6438b812319393a8e236836b08493a86003841f04293a7e20d80290a6e030c28c4e9d8e42193430e4e9b853e3a6614e80089d2f1b5c3bc4e6182363982378c5ad0de216aa3c3c5b70f0d3a56078813c9d2718d41c383d89d23190430e4e8f81920c1a72ac6611ca93a362b98e8b8d8e1dc2744c83d15d53a1e09080549d0b1a3423d86fc9c4338840f380169d07119464b4e81810a22fa73fc08b001139f637f8e7b84620a0273cc1af03e539de11f83009ceb1a9c70b4e7388460f225b2c387076e18ac5b24e71892a21b2737c65d09d60ffa736c28d11dd39ae22184269cd324240bb88d89ccf04841a04e658a3e145c07780d29cc7008c2a44e618096034a692c31f0a3e145c077844d0a912aa60998d251551397e07b83229cbb12545b1870f077a0eec4028b2c9cb70cfc72cc30d1221395e142808500be04cc4ce8ab9012d1d3e47589230e9e234a4cac9951339395600a81f49ca709ac01948ad8c5a22b2573c2a31ca51a761428ae68c471a4434e461f81d600a22a1c6230c3d15062a080250a8537063858dc09ca71d4c53a4ce38d3e338a42cc62d10b12ff623b8bfc95a716fc5694dc98d8a3722449c7211125300e2ea8c029bbb17646ee4da78d96369a6f6c71f12d1307e2e68c1e98df098c63745eb8bd637b26d4c1551b512a2654480329ca301a402a4c77926631dc4b44e4f800e0642726c6a514dd392e14e871c9c93281c5754e479086145a722ca6d09e9390e0a986209c8321941804e3f86e210923f1c00d0fc62c1a71ec0751c770b4c15e4e398266365a4b7c3c912dd38de391871c9c6b0cbc6df4e338c7a18720aec15d036938c60ae871c9a9b054c0da487b9a9a21ea717c15d037538b60aa81929aa7354c18b4e2b89ce1322714c2110d092ece50388691765389e1938acc9b730b4c2738075179533de43487f119ed0d5e1468db8849b0d4c1ab824d04ed2ece5d984b2950f1c8c3608a869c4b1acc3ac82551c35388e2748cc09c43344c68284069c3f0e2459c4e1d887a10dc2c74227844e09da70dc5b70c1138660a981929c2f0cbc2db862d034a21d43044e158e721312709c54f14c938460688a9e9c1f1d6c08684d89c1b066c6df4e0b870e38264208aea9c0f18fc3a44d21876e3484411485b89561c722b5c79510b615aa510ca5b13fa28824d0c4ad134138160c382be9c070cc435987589c030cbc4ce4dff8846145a6fec36f079d08a611483509bf703441834df9893a0f4a6fbc06909f52d2e24a8b4a9beb0da41d44df381a214726f8c1bb03e137be1b483a49bdb0da46d94deb90961ff44ce4de997ea01524d3c49d18323602027c04f134d379e02b8aa49bcb129c64146238e22188a021c0b5016e010c048458d890216326f1c075099137862038d050811364e3918d9289a71c342694cbd92e232f26efc91316ae24326eec2110d11375615e82b901ee37526edc2970572376618c831b0051375e14c85cf057a0ae42fc85fb01ee113c6eac2430051374e19e820f0da637463bc87110d09373e3268a049b9b1c54181830901f608d40144d2193b2296c66184d709ba1ac4384849f09423482661c9d914b6330a281c2d505ae005a1dfc4f5002e100a084c45101f600a206ec50309fe042406e83be9b97123c26f85a89b9319240d8861c9b8f1d645128103049e25d26e2cb7b1221370e32481b49b8335c4147878c9a3f129468f8a9e907701846de883b15ad20c620788310fa536fe14282c89b7b04c4297858a9a23102468884049b7703dc03c4db98592))) (q (q (ReplayFast.packedGroup 6 0x210c6f9851d00120bcc06483971fcd3fc6019846f1be712b46f94fc59fc20cf47e28fef8aee00ca7e2c33d1fc226847ec8fc496230a6c5884c9f923e239c4ab8c9f119d3fb64b0895b16ae23aa6efc90b1bbe23627f5c44106ce0e8a7f4c44106ce3e6266cccd915d53e967d283429fcf09140144fe588fa234a64fc3b7193d3f8e4b3895f124225646c483b716062b4a7d2cfa50ede3f842bb856f1f8e1d9c79083409fc300bc4218fa69fbb2444650c287194130662df8c191b113f6e2df8edc9f870c3466e4fa58e823bf428c8517023a348c4214f979f7612947d287411e7e03447ec85170a960bcc06482fd1f820c941bb8fdb068e35747a4825f00120d941c8839506d200a41228fc318fa059c3138f969f87152c7e14fdb867a3f127ecc367001139a673488ee9f4b3eec7e08fa5069209b47ec8fdd04be3f6a7efc96111fe256c46986a716be2c143af4fdd9f4a3eec7e08349006216047ec4fdb8b2e3cfc7de8cd48b2f16542cb87029fb33eec25280311c8d3f5e1b283c89fab2584353895a9fa73f1c381873f0f053e967dd8f3f023a3e947e8c5770ede1d9c2b78fc71f9f3c840194fcb85a60aea7e3c3f1088e12427d2cfbb1e7e04747de84a50a2e11041b38fa49f771d047dd8fc71f960c7c7d38be10cba197c1d383ab095600cc1b480270a3a145c23b82fb0e663f3614087029f973f2c19286271f2a0c7c4d08517095600227e5c31f1f4e3f127e3cfbb063e1d04192826d067a097c77e851d0a2e034417d8fc700113f263ff866c9f8f0da45f0854b0c4e1c0c7c987338e661c727ddc7411f760c7c7d38349063e3f160198fbf8aee3bf428b4f07876e3c1a7ddc31f0e823bf47dd85169f7b01147d14fbb84be09b45f087030ece0d0a7c5c91111fe224447548b1874e0eac00288b097c30fc422383aa961f009401383208e832c3c7c58fc100663ef45f08fbf0e812f862e785f31f751d067de8b0f1f163f040198f3f05e6129414e825f04da0ddc7e28f6b0e82197c1a54741800e1d0432e8703088e0e923a0c7410e662f827e2cfbd161e3e2c7e08033067a12944218fb30a2d3f0e3138f929f7b2c3c7c58fc10066099413684a51f7a173c1cf83a10d0a210c28b80330686097c13687670ade12443814fc1824a047454f4fbd9f7a3efe2ec8fae9f7b00b47c584a5000e000c79f80d31f4600947d2cf9b07493e2e58780071f4a3e2c2e785f31f7600cc06781250a36210c20d8f989f770a741348fb9841605927dbc33d1f6b0cfc0194f8b9f4a2c3c0038377063e0e9c1f28f8b0cba0494019833d1f67189c1928f949f632d144b44f8b9bba0a74192851b0a2e033c17e87170e2600cc51b826d067a059460181670cba3e2a7d5c8e3129a253c6c48b0316ad3e965878fa50ca63eaa7d7c26d04ca1a127d6c8ed12ba261c4b34fab961e3e941f8800707520c7c7d380251f560d0a7c5c6271f153eae00180d30a3600cc7d4c25f04da1d9c3814fa5800e0e9c1d185cf0be600942208fa51f4f049408e851a9f4b000c0198a3701a6099428e871b02c93e8e07580d2842f008c10b4fa194ea24427cfc96912c22cfc4ad4b0f961e3e76018802f06813e6e1fa84c89c631c8c71886249f33194c1d14a7394e61ca27c1c5bf0c113d6e49785bf12592c3e018829d1eb6347c17e8b0f0b9e17cc32a863d1ed12c3e0038b0f0cba0e942208f829f2f25a47cb8af510d62c042f28f8e9f2f22d43ad4f8f929e253448d83b715a52c3e7ad83250c4e2c3c7c78f958a963e4e4b48b4512c93e4639489649f1f3d6c58784a5000e189c28b841308420e943238f8e9f1725a44b28af51f153e3e192896912ca1cc444d89fd1f1b25846c4895a9f171cac44e889b10d227f42f287591f13253c353894c961f347c06484a5005e001c2bb8f57082611941d283f507f219845878f858efe16a2587c029027e132458780431932060c6ed4f5b806200bc7c28f5b068d3e1e39489589eb7194c2bb86c71eb53e16003831f1f073d5c7bc4f8180623da27abc5770d8e3d5a7bfc9f912a53df61408f7b8f061c0a7bcc0311eef00bc1a34f75834a2cfa7b9c2d505710d2e4a9895b11d623fc142834a9ee325a47b7c55512913db62aa89429ed717544e04f698372059257acaf5129e16fc4a64f67853a3d827b2c555128d3d8e2aa89409ec31c9438e4f5f8b7227e27aec285130d3d6e2f985cf053a001c1d18441088e146c23c82fd0796185c0b24f598ffa22743948b5f11a128e63918a389eaf145c25283a9074e111c1f284789eab0fbc7a9c44707453d4606480f7060d3d3e55980629e9b00a420d8bfe9e970a5c3428697177e3a3e6ec8e8e8237048408d83089e9309a41a34f478236012c0484f45876e12541ec882b0f7921c631488711c353d0e14f83089bff12ac6ff4f4183461aac3044f3f894a347c421851c8f2f133402b87969e7b1c0c37e825b046219541404f3b8e222ffc5df8cbc9cf305fc73c4a8b891e2a2a79cc6551d813cde26f87ec9e6b1b2c3bc4f339e161c72798c29b00113cbe38c82bc9e5b06044e64f2b89fe205c44d4f298b92190c30e4eed8b923bb23f6c5c90c823a9a126c7ed049901e62658b7700f135863608d609e4f108c3414f258baa1894791c6c30d8a00ca790c25f0e0526fe23b8125137d0276097809c9e3f1c1437e823d0501) (ReplayFast.packedGroup 6 0x9bc309871c85df164c3288cbd0b263d6425583690e82409476885331fd23e5c1b283671f9e0d1c32f825f20221ccc0ca82ee9f9f0cf47e78fb3137a11ac01950258b261d0422690058cba0eaa7f7c56d08f13d662c98741089a348a0cac2970329348e32890048dcf099412f82448b273d642f98cbd1a4612ac7f48f9706ca0d9c3a0844d1fde14dc01485930956147c17e82f3048a1be43734fef9eb218f43a0844d197a348c1b3836509563fa47cb83991fde19541c985f3064a189c2a480c901f2147c7dd854b1bea1d6c45a8a270e623f8a7f7c4ab067a3f3c01984690912147c07785489fd30da41b384ab0d123ebc4b882fd0a3e04947f44fb3867a3fba7accd2306d20d9c65e87411f663b4480e87411f660ddc65e8d2306ce0d94299853b098612f4768839109563e5c7ac878320220d1a7acc4ab000a0c94313833d1f9e00cc09f80910df21bd42348a390a3e199457a82fd05e609140b381e5031202bc7bf8f58a03b08243444fb38e8211341d58647197a348c1b3836517c23f3c1b484ab1f66407428f46e79e0a091479086e7204311e4019501d85f63d827d9ccbd1a460d9c1b28be11f663f3e19e833f006615dc36384789a471d042268d231f5b195433083a49f2f04947e74df592020a147d64d238e8237d465e901d0be618f42f485331a463b44252878320220d1c392802f019e04948108f96a02300c4808501d8e8211341d2864707e2348c6fa8ed1098614cc2528cbd0f063c8480e8725068e048406781251f9e408c38e9021032b0a740ca50238e321764803502184121c7434286e705dd407e2108032a03b3b4480dc2971bb23eec119818320330c1c7fdc0d10011348e7fd8655197a1d046918df5067e3fec1cf801b0a6614ec09f84c3089a17cc7dd82dd016e259419286270e62405e44d8983202b23fc5af88d29ff71d046fa8533197a14ec19f813f1da2130c2268377074a0fe480a823f046619847fd829705760c1c1708f471b5d40567dd8ffa979b15dc3688bcc9ff7191c7fd4fbb852e3eea809c2fd0a3d3f163928a4e9beb1d046dbcdf515250bbe17c82ef048934be3b1871c9a4712f46db4cbd8686348c65e85e90e823f143288d2e9f8b141c3b786829a5f348c65e8741137e34bc2998df49a5f1d0469189bf197a17a47d78fc5073e130c25e9013202a07ae19283411cce34bc08b80af03d602c280acd23197a17a47d78325003634bc16e8e670165404e3a08d23137e3f1476884c3094a32f42f48d230be61aec3428235057e1c5479849bf895626fa798c71d0afe3cc24dfc005084626fa691cd230685164e2b685930b223c840194fd18a6e00a2691cd23024a3f42808cfc71e41400e24a89329a471d0469180050956400a807c9331c122592806ce091265402e07c80fb057d0d2601783489a47348c1a15009810a2302691c741197a17a47e284a51f9e14cc2f990091a463f1a804ced10a7612947e78341006209b4132825f10861c0c122851f0ec60c7450180d29f8b32f43a08df58ca62a5265eccbd0e8237d42838fc5024a0d026facdf5068534be488894912ca23fc469830d1a5d401e02a80089beb1d0465e8df50d7626f433086471f2b0c94636c91112b6259463688ea985b1ffc513872b121e23a461689589beb11346fa83aa9e4309b47904df5894a32fc1d28005137d32f61a187411bea14cc7ca85771f8e32f2802c65d07493e566fa84a50e823e54002900386ce26fa7cacdf5094a3f3c3a0844d074a3e541a04e319c622bba800c9651ffb252469788d2937f26fc28f4fcf805e04747cbc8430a3d3e563a08df507e214ec2528031005a09b412f88430a3e034c7ca864700a53e563b18702869300c41a44df58e8211341d58a9317c20c7c19286271bea3e5c32e8f949f2f1d0418f8a93000a26fc255851e9beb00144df84ab0a3e32f609287670ede15dc7e749bf81de047406947418e823e5c65e89bf0bd217cc7d78df507323f047fe8fff9fe200227fecf03153e082417986851fe71b9c1224df59f2e26fc2f48faf197a1d046fa81251fe23fcc7fcc39300113fce6fa8125197a3e5c4df85e91f5e3fac7fa8fe988ee00ca6facf97137e32f47f48df49f77376415f49bf9f763f0465e8ff91fe63fc47cb8741137e0e4400449bf997e26fc7fa4ff3997a3e5c3a0837704da09947d78d951fe63fd438c80d1083632fc1838dd91ff719841a54ff98e823e5c65e89a11bfe00227fbc6bb0d093fd634186870e2e0bf428e4ff384da25c40044df58a2e146c38b82fd0d1132f665e8df51f823e5c2f48faf069237d47e08f97197a17a47d787411fe62ff43b3876f0ade1a147e3821304621c0a7f9cfaf153e279406980231d561a1435d83489beb3e5c65e85e91f5e1d046fa812517fa00ca6facf97197a17a43a08dff0ca637d24f2c4ad13ca00ca7f3c11d001212b428c4df59fd63f9c1d14cbd997a1d047cb8df51f820d243a08f971bea3f0465e84a5130200ca7d4c4a50a2e146465f8fbd1f3532f63a08f971bea3f04252826d1f8a32f41fa83f109923ef454f8fa906853d664a888fd0bca21a47ac4df5863e3e9c7e280331dfa145c5fe84771bea009c7564fe7804e3ad27e2c26d181e3ab27d2cb031b113e5e3a08f970be63e947f38fc49fc326847ec85169f8b3f147f083469fcf00c4132825f1dfa)) (q (ReplayFast.packedGroup 6 0x2a8c17785932102189c1bb8df30012377457a8be1052e3d5c6a389b90a2e42740b3909b0e22058a84ec95313f2259284dc0330d920a5c7dc825d0e0642663b0871ca0ef25a483b89649ceb24b446e8e75125d425e06785710a352a8e32885f318ae2a8a7dccfb90065425681d80329547164c1779081052e189c3299091154642147c3c9691f0e3d947b68729113627f45588960a10b37cc5abcddd00112a8e2c9829705de42046f985f30ca60e8c0129091088e009c32a85e906ee4254551856d0ae20024019820b061214447b04aa38c4e145c2d5849302522a8c02b9085155e3f8c3948a73114624b446e887716ad2a8e14b82bf06162abc5518fe3865e3f8a551c32f154542567a68be920761af48338032a123351c32983a3088e17cc2f485931be60bbc4dc871d0a2e1da42bb876100121c0c79e803304ba05924dcc7131dfa35e42bb8511137200ca7c2c56f1f09422635d8f4ca10b257c539892ea1030a5c220831f1bb217cc1808a231f76034430f82051fb1164e2c986452122164c84284a52102422432e8d23197e0094013844d21261ce428b851d19362fc42c0800300a600c435e909497d700c45f5509584261a1a849c4a5206e1322847c7150e76423c11f82baa123164c84284e119aa42047ac84a50cba32fc81b508f8e2a1cec15e508d894a40dc79f8843005e3ef2844c2ef2112164a845c94d11ca224447c50898e3e1dec6bc90878ee615e42bb86c9006542162c99081210719741d350818ca2164a83fc2bf05720b5c03d507d8e36147464d8b4c9a871c7c3be8d42988b24444b489490aaa311283dc1a516f93c2614d8f08a0f30ddc31389650a424032620cfed1606310283bc731114621dc7f65051810a30a2557c96712c6257447689250b7e0edc828872e8d4f1a9c557507589c6378a839c51b20e6034a7c3d0751f0e1ca44af892112621a9c2df8b4aa0eb226c4fe8fd50ead41be3ad906f202141ce2568516a0df1a9c83750718e26326a837c32b12153d967b28966a0db125449a506b9e7a1a12568c97f15a2241a834c571153e410c08986e30dca16ba833c5710a36044c2d750658052418e0398f129afb10846be4d7b884235ea830c4210ada145a82fc5190a3a15dc421505d80320b7c0f6505b95c6233282cc67f040e146c06180289a8f15e401782ef1af21c4c6a385190882210c35d9042a0af00cc0639055a04600a2829c7931901414645188771d49413e16e80ac9e133c2416e504d876e3a92825c0c70011164e2c990498c7a411e32a8c6c8fb71f6c0bd40e594e6039459c503f8066300c004503b8d06099c34450338da6303a3fac93311fe1fd44695031922225fc4b4502d827e36ba811c6d304061a1280fc0cd00113cd63918f349fa71de461685169e63062415c4cbd997a3cfc81884c8985b11c4421467d846a0afa2c9c59306ee189c33e871709261c6c2528a9307520e9c18f80270c8e1984341868917d23ad435d86bd02aa08346168571205930b6352903b12d22c3c15f8057185a243c5398904985b25fc19a8c2d1169209e2ec820d0d0919f6413859306ee189c7e9844d1526130c7688f59074a3eb41f88647203e00b481186a52066143c33e867f20763cc481e87150012015444b808b05c140f614c81831ed140ce8198009019a147c2a58123207a0a6c02a50338bb2081c3445023a03e1e0c8218703046208e411d86850e32408c15f808114ea40cc487501f8f063b94381823104f6407c3434fd3904e164c81f8fad0cc200940138441074e409c28e903719362fc40018ee50d0e084c264803104fa165c7e950459936106c0169043153e048c2b88055205e3df2821c0c3019a40bc0145041834a21c281fc5931bbe191c636503d94ea243c5a08912a07729d4487890911b239a4485872b1366323a81cc06d001140de28b90310a39377e65f86650d722bea413c593104e11341778ddf1f5a31b2819ce6d0e62227444d886913062afc48488d91cd2323c485502f98ca0022413c2ef0b26209c3308ddf18d932467de82be904f0bbc2c98ddf0d760ddc3138cbf074a0e9c81386650d061a1c28e8d470a9615bc2da871903f202e47de84c909f62c3c7e58e6d2066243c490894712b20edc193902f16c6202424f87ff104e324459650338e5222744039032a06b256c5538922a06739b4488902f864e0bb2736c2851cd9377e32385d11b2632fc5f445938c4e164c6ef84a5074e191c8175031823e3ef26efc5931bbe3e4e2a5862712d240947c9502f92d22594394889b13fa3102698c0b7113234c2816c3f507e216a2268c4d110953106488895b188225826efcddf1eb2145c65e831ea05724244868e690b721792814c32b1211377e2c98627204e191c33089691bbe2592813ccbf074a113428b4ddf8e5e228c44d887713fa377c53283351eda28ec6c48944a04b0cac4885011865624322c9c593094a0e9c3238fcf8cc231b23a0c17711fd164e3a0866105de164a7acc5331525164e2c98c6d92220c9c6364cbd8a2e3ea4017884282c7176c0b1803302be1b243b986f704dd1d061778593197e0e941d38665004a111c2268eb71eae351c28b80d300661b2413e87030ec2014a309c9531246256c4b283b713f5164e32387230d8232fc1d283a70ee61de401280271d6e1bdc2bc857701a62d3400180330432) (ReplayFast.packedGroup 6 0x19245098367095614740648369072a00a40ca82f51c6d0e3e394889b13063d7c465867311ed06560ca8f0484f342142a5836906ee189c57a8279213a059c7f9838f12ca24cc39484951136296c81a4ff38d9200a4100827b0e0642441224279a10a1b241b48391072a199401482790e063fcc848c76105ea1c72842c397005208042f986c904f61c0c122876105ea19fa841cdd9060106560ca8300a0ef3d7c4b04a71923e29c4822c92f12ae3ffe24a8aa69fe708040e982449ef715b47bd4fe380660a047d8c46908ee1c0a7bac54b0c4e3ec44b44c058d4a2d044b24aa38956326c6be90948cff17a438e43f18e3e1dec5b943cb8796058c1bb86510cbe19141a543cb85de164c5518c051ffe41dc7f982ef0b262a8c6028fff1fc63dd41e5866507e219fa7ffcddd0a26130233fc67f1f0e2d3e38c8513169d19fe7d58441063e3ffc7d585131fde0c24104820f0cfe00a407b8009208a3fc27f9caa30b260bbc5c98ff2a0ef3eb42208f8697270a745c94ff3980a164c1778ff29fff3e240044fe38be617a46028aa30b260bbc7f18ff3053a08445d081649fe73e1c2898fef06053f8e2f48c0515460f2c2c982ef1f56110428984c11f56144c7f783091fc608240918009005203dc02a4fef853e00227f1cfab0a260c241078ffe9f57147417b868889830a742604f898af20a7c0688d5b1fe130161e5851708823eb47c48aa30b260f2c78082090a32033c28b842105de30141808a4b032a3fca602c9a1136e08fc00485d9181630140194dd18d7637427c4c59315460f2c78082090bd21a142f98ff31546164c1e58517084214640678f01041217a43428e530be626844db8b5700113e060d6826e9a8f32cc4d74aa39eea351c3138aa30cc21a9a7b3c0c906452a8e7b381631eea2a8a7abc731113a21a457a8f891cef1d042f24d479f563d9c1e5859305de417c0678d470cc232fc7ab80330d92082c0d6827d04dd351e2c983cb1f563d9c7ba816305de19941f88d4720be032414e8ec70d92082c180832304f609bc381815f2131351e2c9829d07960bbc7e98fb90e22081473b8d469ecf3dd42f485f31f5619546a3859307963d9a6a3c59307960a7438e8d471f0215dc2b787611f8e426a7c0c29d0a2e3ee442182051f013ee628b8519088203240144fab8796164c7f08c4d1f0f37cc0044f759eea18f46ef4f7d819e0c226efc6470c92377a7bac63d0c4e058c324837712c23dd44b24ce592ea12846724f7592a63d7e3a08f5e8a23257c4a788fb0a22239a690c5d51c95301e23984770c492e6614e85d51f7206cc0194b57840a05921e5c4a50796420c32883ca937325744768925069a23520e9c1d304dd0f2e25283cb063e12b42c98b57079626e42528163074e1984551c3770c4e2bd44a9909d0e831d0447549b9894a0f2c32383a68a2305dc4d843cb8c7a12b4004859302c617cc28883f5094a3d547f583cb0746009c01282ef1bba195431384a509e62a8c84b871b0e2e0c8c5d08fb91fde1a945578fe3115f22bc39445118c7a17cc2568653137200242c984a51fd60e8c2238027004a0f2c0b182ef0646425c38d871706062e842888fb90b521b8c7f749b9895a002425286531fd6164c3138ddd1f0e12943298feb0e36424230ac13311991306108830882c7164c17782971372058c22684c31da237645cc8fba82c726e42528593052e1854603816307ea13043a28739074a0af438e802702b2197c0c941638c2a19144dc84a5099201bc004861506ee164c4dc84a5180e378c177865d204e152c65f81631bba197c31389691a4223ac7ba895a9a43247c4ab88cf11ce348464f4ecd865e3eaa0b1c4a51936132403782970e3e15dc38e80090e3e37740b14c07852e17a42f983a10e3a1cec6ed46158b2626e42528c0707ea130483b8cbf074a409c6f98027088e42147668009094a326c14b85d50e3a38dc27d86150b0200c47be909f82fe38ea766c2970cca3b343328e3b09f542164dc84a5180e0fd42c984c120ee409c313856f12d215bc2a58fb192ca0cbc7d850778be636de1d08fba980f164c4dc84a505de132403b806f20ee301c31e90a1197e0e948138c9b004e111c6db90818baa00226dbc649052e1c7471b8615213e1602603c9b9094a132403780090b2626e425282ef1bc6132403b806f180e36dc22085170a960e6c00c8665193642946ee8f5712d2189c56d8fe29b6f0a5c8404c07852e17a42f983a1180e37646db507793721294264806f00ee378c2c982ef210a428c3238cbf074a409c64d8447001215b483b86f719e5428e25284c9210a01bc6f190a3197e199400c9027193615b400490a5852e05fc019820b035a09f418082b503d9428e25284c900de01dc850c29707364202842c06f00ee0a5c1d090819bb200a46dbc301040a00224dccdb713720fd41d3863d13720fd41d390810ca213ca840c9b907ea0e9c2f9859305de42046f98297210a1d142778b80a10b0bbc2c9908113720fd4313908515461a9e4b2896912b6258449187290b7e1a9a551c56f1af21c4c28b49b995460e9c32e8aa3074e191c4dc5077852e175401981b3041609bc18486150a221c724dccaa30b260e9c17790810c4e19844dc90769f1325447c48b40a0ef37cc83b8008a13f00c47be50779bba41da84dc0331f72301412e87029373)))) (q (q (q (ReplayFast.packedGroup 6 0x301632383aa968f18f40b145118d921dda0b1c07f089a058c156851095a30cd467d49b98036413a30ad06d137117ce6ec829720fd17a60d288dc8a23058c83c807e871f257c704892e82c7072c1778163071e1c7c6bc438f82c601fc22686510cbe3b4426182ef06ee189c1c78fe306960f2e7dd82970466420a1c7c1630ca2197465f84a50396147c03f844d0cbe006c6f78d230a663b44261853b097a148431389712076407435286bd0066398408980af129225a42aa8614843716dc5284163879601fc2f485331da2130c29d84a503960bbc6bc871502c6001400383670722147c332838f01a600b41fc821b0a22062471d82bf061640042c9c3271221144657a866504fe0ddc313831d12ca09140b38f7e87f31aec4b8438f85de072c1e5807f089a17a466b816306ce0e3c76883910cca09fc252851f019e00cc36482011fe50e3e36387770dea11e20b1c3cb05de072c6bc87150e2201fc25e844d0bd214cc76884c30a760ddc313859302c60e947d68dcd07f2034428780cf1e8e407409f80af00120814180830b047e2594288816503360e3a2f4c07f07320e7c29982ef079612f42c985f30bd23b44261853b039611341bb86271af2195438a8dcd00363d1c068850f019e407409f80af001208140b2819b1f22228c4148877193e19fe491895b076e16fc30543cb80fe14cc768862707960e44353836906ce25c480e86a5201a3d94397889b13fa40c21e5c07f079614cc22682ef06ee189c2c981631f5a19fc57a896912ca3d5c3988f63113a21a473b491d8a3e3a640fe829f1fb119fe76882090cfe1c642ec8ffb03f90f2e03f82ef0c4e17a41cf83990b260f2c353867f9da21a242878f8e87970e6476884a5089a08141e58ffb1b990f2e1e5829f0cfd0ab6328900484f32c541db8b4683970ab417781cb0ef609e20e5c07f055a1944226865d07563b4432f86450a120bbc1bb862703963f8c7ba81fc839701fc1568651089a19741d585331da2130c25e865f003637bc69186450a0e152c29083770c4e25c44c58d7b17d21a94104858102460464057861512aa24944ae88ed122633ec46a800d0395185656888b511721ffc52f8b0110c6218430a894890c3240c46d907b1239185666286150b15184e05782e0855b01fc83c807f0c263e641cc85331da2130c29d84bd07220da400380050a0a152c29086271f2615dc7638fc70d9209ec3818b310ec21c741508be5180a0ab40588860980b189c6028649003602bc4304c058c4e19940c482c105a621864b2894910c2234a309c2ef00fe142476881fd052e3e641cc8533098614ec25e8391205600141bb862717ca301476386c904f60804598826f060a066c1858f7b0c92184a7bdc01b0a2202bc1c78964980b3e64177807f0a1211346e68391073240ac1b48365000e152c31389691ef600b435386490c4e19940da8c050c493dee03f85331da216047bd823b0f063ec27bdc47708d201fc17785091da20c141188f7aa0573e6403f850706d240ec6bd80330af225c4352854b0c4e40364b28b4112d13e6603f82ef0b2611348068f99075140362848ed11f1f3a647f781fc9d330a74102830887973a6433f407f879612ac1b3807f0a2d39d63c0906697e313a46f148b180f6225a39fcaf50e7d21ae2b6857100651cfe4358b010bc23e3a1cac91f11ce23ec4978a09119d09e638f908680ff0f2c1b3836915460e54458807f0cba197c32286510a9612ac003800506ee189c39f83ab004a009c587907d17e2064c82f896920fe09e453a88b510d640aa39fc2ef07960d9c03f836915460e54322865f0c4e39d439f8739210e3f8e62089689ceb01fc1e584ab06ce0da455183950ca232f21cac07f0ca219741ca83ab004e0f2c2558367193640341b488b106ee191432f86510b0200c47f1834b052e1cca1cac3cb06ce12ac28e80c9072a00a41b4807f1936403445882ef06ee39d2806c5771d9b0fc40194e758c8a197c328858106960a5c6ec8733060208c47d84bc7916a2992458c3cb00fe2f1c1b384ab0ae219743288e751162147273ac4e121252f1e1e585710ada00cc03f83670956147406482ef1a860da481d86450ca22bd432f854b000e0ddc3138bc7201a04f41a5829705ae225c02b89691d9a39d424a84b7107227f452d87a10eb60b0c630500d86ee04f483a834a97c31c541804bc786ce12ac28e80c90c8a15c42b680330f02197c328836906ee2f1c5f085b30e721c747bac29706952f1e3c086450cbe001c27083950b6600a40db86f90dca2f1a03fc3cb06ce12ac03f85169de316e44b04c45988a2592648cdab19213bbe48f88e71e2e233a1acceef0b550bd61228f050df216ba0b5c7231de101fe17a856f0aee0f2c2558367193600cc0038369154601fc002851d17e2008c10c80d706ca0d6417783770c4e41247ba83910c8e198457a909d12a624444b2893311d62524806817502d614b43d48785052a3b727bac6c91eea192413e8ff384de066c3094f758cca1c8c312819b12ca189c394889b13061c741418dc49ebf0c9c48442f580fe3e4a13cd06f0ead0656822891e80ff0f2c25583670a3a03241b48aa31eea15bc64d857700663f1c8428365000a0bbc1bb86270d922cc413c86470c921c8c312819b04c63d1c0ca8e3709e6006c14b807f015e25941c78960832b) (ReplayFast.packedGroup 6 0x1794358843b070215a46394f6185de254a584c41b08a5058e31383771612058a62ec78b1aa631727a8c2331c5935de114885898e71ed443f8693003a3b6c1458d9e987f05dc395889d10d217941c088a310ee1e6c635872b114621dc0cf86070c12226c4fe889d16821d6422f811119de30fc6398d76996f044c620c0e902792e26177895b12a623ac7ea9040965f14cc6e54417882e0022557c06f1aa926a6017857116d125b627384a512d923be077851e86730edc5978b8885df25a47e88339155e1a542e585fd031e0bbc0c38eb5084623ba4c3c4a500ee3d42477c009095a0a6c7b04339867225921eec795106e0f7219cc2ef155e1a5432a8fd10c4e0ce246cc1a3196d0ce6398889b13fa236419c890a91b3172c620897e867339b4398889d0fe2226c4c188a310ee172c46c88ef034a261c16683391352310635288ab0d0926a65a08609033e183467785c10f1200dc4d482aa87bb0f6c1ee843309052abe32986550c4e2abc17786550c4e31027e8c5ef02c53efe780851b0e36377e33d830685df0bbc34a8dde9f6301c41704fad865e259a777ced1153d377e3138ddf12d135ee3888d790ca633a42e785cd0e321c5c32a86270ade152c00480d103fa3bbc7ba8d7a9ddf3b446bdc51512c933a632a8d6f0e2235e42bb85cd0e3229c406881fd06060c8c01280fb1707109c6f94a718b9e19fe2e680088a2b1ca428a895b1136296c2f48fe3195d14563948a71114621dc33f450d850a3f6a17bc50d05de01fc2fe8515030e0bdc19e833f0df21d967f889a08df334bc01942f780fe17f428a8187031e0a5c286865305de1d946ec8b830dea114c17b8efd0e3a1d8428c42f79bb2104c0c380d1019e0bdc37c4b8385de33a41848b831dfa10fc28e4ce981a2033c17b8d2f0df319540db80330d92002413784170df233a23b2c2971a4603440648d2f00523bf400484171f59145603f85fd0a1a195417788650eca064414e85150d4e03241848d6f864a311246bc28511e2413446b4cd781921a9a28ac29d00fe400418083070dea1d8c064871d0052145422947658caa21941778239047e06146fd81b71a5e3edc0e58fd119ae047c3b2826f006534be7778fbe99af21940e583011fa2047c38a8fb1183f2dcc0194a1d8aee3a2a2d3c3030a1235e2286c6530caa0bbc03f86270bfa059c50e8c1f052e063c0c38ed10a1a0adc1598d2f0b4e1d8c77e871c8b4f0a5c1848f470b4e335c4ac88e9124224c46b788d099af1ca466b8d7b12b63f8e1db892299af335c4ab4d7b914621dc4ad88eb124616fc7524d2f852e0bdc77e871d0ec235ea286c2971a460344286850f0e3a1d8c180821500623eb40044c1f8efe19544328c1f03223b4414e8bd9060e0c042868d2e983f1954432877f047e06147318fe31bf612943b18767067a0cfc004871d00660bec20e851e943b01fc2fe865505de28740c78187183e37642248b83201a0cf419f8281200a1c0a806c2970612142406787770d9240163638032983f0a5c69180c90a121434014871d0892307c19e876b1f99307e18087770d92085250ec65505de219450e8c1f03223b445ec9001853a0c1c18080c9067a3edc01482810d8e12143814c1f8caa21941778239047e06147318dfb1fc60cf419f800900661b1c20e870308ce307a7f1c865039614247e84a1d8caa21942b78f8d047208fc7e8833d067e28740194fd186021c546bc4fc790ca1a127e2c29d061209bc06780329bf70a7c6fd4fad879a0dd27ccca27158d3d4676884cc9beb0a5c0688d7b134136d625585190a2e032420b802892f703444d081fd0606147c7688f8d01f6110c2a447e39f1a0fea282c97b00110fee2d783fb0b590bbe03f865505de14142e58f990b963dfc69e8033019e1f8c2608db48fc70c946fa450585de172c69e8f7f0caa01fc3f18033019e04942608f51052e288c0fe85049ea304946dac5fd039721940e581908a0b0c6c6ec8f4d08361b9422987250a0a1c723f1c2ef0b96194c32a807f0c4e36d47cc85cb1efe34f401985fd019e172c0b3886513161a247d6841b032200a47e2829d09823d44781811b022e26e43f14fc590ca3eb40c88029053a03ec1834fad847e06147f783069b6b0bbc2e5807f1b6a3e662fe8187052e3bf47e24f939efe00ca7c7c495165136d617785cb1a7a3dfc32a807f0c4e36d2500c3250d4a28026dac5cb0e5236d42fe4f7b8d4a31926dac8650d0a1a243528a01064a00cc6da80cf1eaf1c6c1844db58836219401980cf1ef614647ab8db50a9134f635f8d3c9f1b14d47e84f7f88421af43414f7b819e072c74f4f75898a133403a84fa9ecb0a5c252800301a226840378d7b0a72063c7dd4f5d83fa3b427abca9f060a08fc7684eef883a002273bc41d0065398e0138e6297072e0c79e4ddf993e25926bdc51f08863764691ca23060e099410a47e392b224c4474892111fa234414281a50fc5335e47381a51ddd327e398889b13fa0cbc7c64c4592b623ac4b28f5d11fd1a9e11f832285df194c31386a6839708fc182407f82c619140b181cb05de01fc3918d78980b12ac5a3c033019e147a03fc16300fe2d1c64f844d0c4e30142998c44993f327c0b1807f089a2d1c29982ef1da2130c1e583770c4e377c324896912ca1ca444d89fd20ee33167b18a64993f2d1c03f844d02c6)) (q (ReplayFast.packedGroup 6 0x30fe2528e2a979303245e48a00979713b4169807102762f2a42bc8810961008601088570a61303e108816498171c0c64b868696af139c6f1487f8d2e21c20acc19302b205547cd47d9a0f623b206dc0db12d11e9614e8b568f0f2efc4414755853a0c1a349c2650605165e14387a08ab7015c56b4559900a0b3a24dc2010601117e64c8d548863123c1fd85a9022613b409e43b5977e1afc60742ef8f4a40aa15cc30d06a106fe5c984a51816002434c8bbf08463b4468440db837e198415c892112b20bbc1db862701b625442db83b5086222d452f8b01147a32cc4d784dc88633eb43ad435b935e182a176c533094a13146aa8077177e00a41ad827f0b2d0ae63138a7f01b62992110c8b514be3ffa0f4c48d187d036e06d8964829b1a6470840db85de254c06d82ef15ea06fc330862709fa256c4b089231faa1ca444e88a3113621a443e887713fa2b145698d8904aa117c67783b10fce20b42188335029a1a4411085e283b70c640c482970571036e177895301b62efc34c868d0a960bbc0df86610c4e076c2528ed11dde145c0758cbf1aa9076e394889d10d21e1a0a4cf8d1e4d036e177895303b601fc0f486670a9606fc33081bd0c4e3dec4ad8923126624442db8ae10e52227444d88690f0e08b406d82a3050e05c424c87a1188e10f443f869281b724cc491895b0b6e2b84394889d10d21e1c11688a310ee201c50383871222199c27e8e0b129215642ad80db182e039444240db8e1a126c3ec81470292386c3aa86b305da0b9c3d780db1901382e499892312b616dc570822d0cce31ac7058029087a035c4424f7b894a3b4477785170836187c6aa48838bb23dfc441803283c703e480581e305753c7600385d71e393c9e2d485af027613e2441c6bf104d076e177895303d2152c17781db11063dc2574c5d708460dd45748bfe976712947ba4883894a009c2998a0f1bfe41a47de8eba83b73dc40f4854b037e220c10e86670cc206f4313895b124624cc48885b715c21ca444e889b10d227f43c381db093223fc21e828702e21a4c3d08c4710fd076e4888dff03b625fc7bd800883b7062413f84ad0a32418402280cd00663b9410186851e5e076c1a1826e91071484806449992b6248c49988ff0b6e0e1c5708729167205c444e88a3093612643c68c47140e2ecc41488830f4612e4349805f1e4d40ae00783dea03b175c2118880a01b189c0df86611c17248c70589329c3b0a6c70e41e98a960bbc0df86610c4e07a4346869909623e8e394889d10d23db64a9878792b6248c3c3893292f703247c68fbf01e616ba0f4c2ef03d2254a438c41b1bb907a60df866103d23db44ad854b09620824438854b0962384413f8209004e12947b7800901a20a7c4bd8dfb0a3e08fc210878309223c847438069037641727b6c4a50a963dbc2998a0f20c226840678f6d001107a60f48f709d0f0a7c4bd8e8700653e6e500841b0d113dbe2eb84231efe34f46024ea98052376407c82c09d1f3aa40144cdd8192147a500c2971d1e00a20f4c95b00fe31ac2a581bf0cc2189c0f48cdd1f1a00a46ff89a11e02032438b8729001208442608a010d0933762db854b041209fc4c58cdd13420024438c5d902fa0a7463281650d4a066c4384f6d8bb23c0e69e803299bb08244c58521043a06f4491893311fe2b841c38f030e5205c459c830b113a228c3868c470fe22ecc4148c5919ba1e8c3d48f27801e10dc1ef4f03848a37ec0be800883d301fc0f48c6b891a31aa0f4cf0303c207a46ed4e11863209fc7084f03852e213c6ec8e1100523e340648dff060e08441328fe7068d38461048189048906fe0df8964812f017404b4d77850a1eea605cb930012175c7934b938bb20a746054b89853e25ea56dc6b1077a181a0dfc2ef037e254a258ced11e05114e76884a5130e01dc7cd41bf8c4e06fc56d4359930e00a20dfc2ef0cca2e245c9838b0a960d640df8f6c87171a5c20d848b073614e422941bf97122e4c2a58627037e1a647688eef0c3e27dc2db81631aa906fe177866517122e4c2a583590716189c53f86270e5201fc177866517122e4c2a583590c4e384419787591aee1a947d0854b0962199c1e8896d06b614840df435b953e37fc5578d5520863e8a0dfc94911a60d6c0df4e11865e2e245c987590d4a31142a58dd9052e1b8c6ff8e11205e3c0a371ced104123dbc3434359894a137c2998a0f1b960d648308dff0dda1b8c074811300fe04f441384c7200301a40044b939726189c56d4f6f8a1e0c1a7b0c41b0916114a70ec045057d213e6ec8297103b0c0c18080c918e50e2e2aa88e086b72294431889d10d204cc70e858f08663b4a0dfc55b114621dc0d185b70ab225d4427881d113a21a4453879f0d261e2c76989d502620e2c1ad86070c161d540df835497272e4c4ad4c3f8d2e01fc6354b9391d62e4c7b7488b8bae222a5c9c6270e520bbc332848f1ec216dc5c48627113a228c434887702c630fc63581a3172640020d1c1a30d66386a5c9c325204a0a5c6ec830117260c0c10481930c3e0afa800c5b7113a21a4453879f140e35dc2b389331fe215a407087aa9aef229c3cf889d10d235da7f8c9330712403c7edc43d0bc131ce104802898d71a5c20d853508a530fe31385b7114621dc44e88690f361fc433388ff12661d0461f8d3518d6) (ReplayFast.packedGroup 6 0xc747b086e300123bf413285191cda2e9c0638e61005204fc12284f303ca02bc4ce88d282c30c94394889b13061aec7318161137e00247568eab095a106c287868500521c6407c8055010239b416542ed8292036c35d82ed0d021dcc3bb87110aee15e47814681867a0cfc44587111f250bb635d877f05da1a044388af301922f7c1078ec71af21c4c78048718d762f64525820f1d8e1aec5c98f6f1af200243898b888d031dfc19e833f0ec61d9c4418f6f0d021d94004468197b20024256829f0e3a142e38b80d10d0237ea0b0c5d90d0a1a0c0b0850a8b4f31b40a4898701b61aec2d38af3019221c45e48acd0aee1f8c06d8bc9159a15e42bb86bb0ece27945efc6850e320c225e4c883067e13024f2c20f006521c638887131efe34f475445a781b61aec7c68bd913ca169c50e87e39f6e1dca2d3c0db13ca1aec5e48025083621c484486870e2e1c643f185a69793036c4f2802901922f246bc8acd067e220a5e4c7670a0e207438c8be8959b036c6bc8fb708423bf428f49e58d761c4438a8f7f0d063edc221881c930f114c63646e39bfe35e40048fe713c9114e06d82ed8d760824342868708423edc0f6c711169e35e20a4c0db0d76052425281ed0dda2efc34c86970a7601dc1588453179213242f58cbf074a1994345851d0a2e001c75580ed0ade1dcc66684fa83db0524313807f0dc61ca40f682b18046261a0f6c66100fe129406d81ed004e106c29c8af31a1107b625286bb005205341768f7504fe053435d8c651136260c25281ed046a262c4c7868700121c64283850f00de01546e88081064a2b3448841ed831231941228203037632a40f682bf05362f7c5fd41ed80ea01bc00c800903da0ac45f34ca98e221c5434182bf08461be603780088dc70524332838b0dc6114c01446e381b60524332807f07161aec63286e30df232a47088771143a38b2654c4a5099a2abc5ef90368df31c4465486f89c23036c35d8c6500fe38440828d791c5b15e470ec507206600ca708c66512da036c3b389bf00120b8444c46f98e221c5434282331dd51b8e6328297109e376464086e3067a0cfc37c455b8e2a0aea0a4c62702921ca444e88690d1a156c3308f6c999b1c540388fca91170cfc705455b829231b434b8699177e0a5c18d8a011c5a37547d882be88034224708802882b312ac445414982b2052406d86bb0c4e156c200802500463c7479386610e52226c52d8e1d199a0a640bf88830af2410c28c84930e2635e419289330e5222745038f0900ae3dec15f4f09896e3abe491838712a53336004806b199938760118f1d00e2333414c909e999b412c0048efd0536146402a854b0102318426e8ccd125910062ad815900fe036c200908900521c4420d8b090dea3aba200c0db029238740ac86bb18ca3c2438887170bae10044c08661031209fc7ca8d790af200cc1018ff29f2b0c947b080330dce3dee1858ffc9e131aec6328f088803199400b80db0d7605242ad807f0e22175c7ca80db1af21dcc5f986f508013d862bc8fe69c3b156c0ac80db1e4e3874844802906421c5c38c841b206e3f2a70ec6bb18ca06247b08f7f0d0a1a0c81182351c393d8616985d71c363cba793c55b18d93c267bf86850d06408c11a82331c3b108c00484ad1c3a3aa601985790a3138ae389876d1bc614622adc15901b61aec14b855b004a008c064884f1402356c19f8ff504221d945efc4230011156e0ac80db15e605342ad4af380fe1aec84480290e22106c5848ff50dea1dca2adc15900fe19947b0802901b61aec6328209063232044c5800883c7398c8448e110a91056649981491cc6036c31381590cca1ca444e8a0717be2bcc78e855b01f638ac14c81e29c5703ec004829b03c5156e7318f1d0c4e1ca444e8a070a421aec84485490e221c5c38c85d908363ab46bc850900122fd42ad805495e70a5c57980fb03c52bce73186bb2112152438887170bb2106c343820f15e60cfc3f18e0b943a00ca579d0890e222bca5efc2d317be382c07c80fb01ea0b040f284f3016d382e7318f1d21120c8438c85d91c363f2a5efc29717be03e407d8fca97bf0a5c1698e630a421aec84485490e221c5c2ec841b08921a1c5ef855b1c752f7e0f081e50e061f8c6bc8579166213cc02141598292398c06d86bb0cc22f7c0ac8e0b01f203ec79386851c5a0b841604e0b9cc6036c84485491c163846388841b1d5d05663308e6301b605647088e0b004a0b847544e0b8dea198400b8e6300fe036c35d90890a921c4438b85d90bae106c34387e31af22fcc200c4f708012f7e330814901b6382c7318f1d0d7638ac07c80fb17be3c9c3428e2d1e120afa793c7190bb23b9e0c9900a9c57398c78e908906421c642ec8193057e386e03380089c17036c0a486611cc605647058e11852e402c73186bb21121524388848b16e63f32705c6610292398c0ac829701b61aec80590890a921c4438b85d908361a1c10787e315e704147628d788fc71d9c773851e8293036c35d856f0efe07a46a58af30dde2efc34c853702921f8c074851895e71dfc35d856f0ee21c543888d4b0eee3acc7d786850846378c28c8af31265378e82182fd06812bce2908f8d046a08cc57982be987f01cc61f4d09a06e3552612c495184933be64c8f3e990308246fd4c25982a3092623c4e70989))) (q (q (ReplayFast.packedGroup 6 0x27ac3528777064a038462e41958c4e05240b18729114620a444d8a5b032a21dc44e886915ea1b8a0b1caa3158e114c06d84a502c615bc2998a0f165e41d428b80cf0192199409e85af0dde1b9421f87771bb200a417e818905e9058e2298aa3052e052457a86270b0e255c2a581db0cc21ca444e88a3113621dc4c18a5b02c6253447181a51e82182c269888f09b20a3c148889683b7189c3328729113a228c44d88a510d221dc52d87cb03b60d6c4a649578b0e036c563845315460a5c0a48af50c4e255c330872902c62274451889b129a238c43b89831e820694565860b0d4a134c3bb888f064a0a3c14882cf112f022468741638c4e1ca444e88a510d21f2c0b1896d05c2225a4abc6270cca1ca444e88a510d21f2c4a981db894a058c7ba8ed10a72076a2c3c14912c10e3e4918729113a2bcc43489331eda3fc41c384950d2203940104195929e255c4a2892f123e06541db83871d26161c1c74aa38c4e2a8c3308bb290b31a4442c4bc98a123d721adc91b14a20edc6598b870d520d6a574c9ab0c152b360028426958f036c229814915ea2b345e48ae9158e25844a980db0efe229443188a310ee1e6c44e88690cc2189c4ad893312923fc44758f41034a182c6c683bb1dba35c41478dc11a1e1eb42ab8dbc979b26847318df495d30a5c33086ed00fe1dfc563896d114a0b843e5889795d2355444b82bd03063b425e4cacd0cc2189c5d9c7311136260c4518877113a254c4ad88ff11d60a144564acd81b61bb403f877f02922bd43138acd15462ecc563889d1146226c434887714b62584371c6e312910b1630582c50f412a8e313814915ea25844a988ff0e56226c4c188a310ee22744ad8aa312452b363138521159a254c579c93312460e1c8074acd8cca036c3bf845302923b4429c8ac7114a1f2c56681db8312076c7dd82d315d3015c567c9491c72234a566caf50c4e25844a9889b1306228c43b889d12b6248c47f8aa384360edc1428d590d52182c525c84b093e12844d549e5805e00c436383410eed10c6002800706e62d0a1fdc48f0ade0fec7c284ed13ca1c4c28c80e90861279650e8d1d004a03a45b442e9851a0ba24c3c7f1050e0c34194884b1aea3392445c8e320f62422229c14915ea2b1c44e88a3113621dc4c189611f9e244419384528fd7226c3cbc9111266125456746e392b624cc24a89eb12a62aec4918f6d206a0edc52883870d22155c305825701ca1eaa2d3d07b11c5114e488895b0c4e248c52886a9051a337c5964401894a0bb648888ff02c30c3414387968293058434c8bbf0dde1bb406d82ed029215bc4bd414981b6058437682ed177e032424c86bb0d3205242008ec708a512666ad871516e5114e6a587711e02147c38a8bd91bbd10060b08bbf05da032406d86bb0d32129429d84b1130214742bc8f89084600cc1b7c33d17260022176c2ed02c21a341b742ed85da05845df80d70d1a052431384010a963f3c394889d113621a43f88a5b12b6254c488892311fe40d42db88151da60a1c76d849f094205c41c289888803129428c80c31f5207aa176c161177e1a34313853b05d90dbe31382ed9f9e3e8a0f5c4a503a714647de84cc82c307ac06d81d302c215e42b7857703ca1aec7e7866509221c0c0fcc27d0065058606d81d303ca1aec0b087710eee1c447d78eb30d0a108c71585331da208c43818fcf03c5074e0b0807f0292036c35d86f505da0c74200866503f215dc2bc876711060dbc4388b09006600240e9802900da35520e9c6f70932080c0e9436f8af215dc70e8ed083f30bb437a8161094a01fc06d86bb03f237fc28c8b0908a507e631382ed0802052406d877f0e52228c43b889d0fe219940de831d0dee1bd40b084a500fe1aec27e853b1da214e410e8c650b4e0dbc4ad8953122223fc4a485b7061a0a1c5568ae90552059c004904300ae3c1401a81f90dc603fc453879f1136260c44e8807064a0d441a982e5049604c43f546e39af21c5402a81bb011641721b7c4a50d7600cc5e684211efe0dbc343851f0e22378c08245a782c23b4431382ed02921ca444e87f1063a12640b38911155a23fa24cc2031e09114e8218fbd1aa910067e782ed81b6058435d82ed0af21d9c44184011f1221c400444019da214241048bde85db1aec2588dd304121a1c6e884211f6907ae0b084a501b6114c7688f011f1221c42bc86e283c7078c2bb849083cb0094013840083c71aec3b887770e223acc7bf8c8a82c3036c0b082ed0b4e19840a486270e52226c52d81e51246222c35d866109e61dc43bb87111d661a147d7841b084638ac0f180f903d5079631385a70cc2052406d86bb02c20bb40de86670ade07a46a587710eee1c4475986851f5e108c1a08e2b1d3e148410e849912a505862d3866101b6189c3bf87291136296c491816103ca222e2a5895b1ffe24ca438c5d708462a8a0f2c6bb1af21c4438987151efe1a0c20d842303ca146482190570dc50796211841b0a1e152407c80f503ca020402a81270dc7220c00441e592b63e3c49941618c4e05242d3866101b61dfc394889d140e0bb418e86f500fe1aec3b1876702c22c246ff81e5110617646329043022e422428c80fd09261a0602b8f091265079606d87670c4e05242d3866105da1dfc37b876302c237fc37a807f16120c94394889b1306) (ReplayFast.packedGroup 6 0x3ae44ad87811d563b6c491801911a63c7475ac34d11d51d3e3e8878111fe24cc4ad82f5199a1d3c7558eb51d273a4c6534eb592220c3424a89611d6a16fc46981491d6713bc759474f8f021d3a78ec18d05aa3c0e6eb81f383ee07cc13e81ba9db713bc16b87509d731c7c6a1877d0ee209b410b8340988316bc620851a994f172c34a85f70bf23fac6534eb5850e2a843f787a10b7e2582759c2d90ea13ac638987110a32147c7c68feb1d5b1a842fb4eab8f0213ac24787470ea216c42d4871118fe04ec7c68e57939e208411c87068e9f1c7c6a18a6b137a2d743a48a1d0d9213ac277834105b604743a78717095a12ac79680088fa324444ad8933092a1f444b48f71204a2fb445a87ff14be135c1dd83bd051a2cb23e8c2f50fa226f436486c7042e00ca3e8c933092a256c4a4891105ea177427e88ff050e395c4b48f71204a2fb445a88b3068a297c3dd88070a5e31dc2e085c3194200f43e84e5792b6252417a8ccd0e3e244447f830d126629ac4de8b5d0ef6258436486c7103616fc0198797064a04743f78e5716c21d3c46981670e2e12ac27889cc9d53172c34a85f70bf23fac0c781871d693a4e2e586950bee17e47f5818b03023ad2742cfeb0bed391638f8b5d0ef63912716c1871399329681d8da90d1130c6494893511e623141958ca5186228ea443c2d7110d38ae07e811702812b6638e81570bf11ece16c8886842f1dec40d871f199a1d244de86c70d9229ac5bc81b90f661c5c38d84ad095600240c389cf042e05923d9c11d1f2e146428f8443084e173438e82af0bf51d3e28c851f0886109c5798ad885eb24cc48882f5199a1d3c4a9895b0f02374c491828d092a16dc3d94dd38f0213ac3a88dd318fd38861d6847b07fd374e3c0848f151616a40558d13080e0d947ac4c7f8f02123c2d885a901ea3e3409e802f005a38844cec7070e0a1a6436c47b398fe374a17ac2f50e9f1dec40d871f199a0c945358af51222256c4998953092a0a343d9870f10ee20146e9899d20f61d3a70ec28d1a0241ea612c9691ee23092708c28d10961ff47004c15892a2fb460a88b29bc708fc0144ddf892a12d625a8bec9ba712542db87b3133e0e1c315821b1e8a17843528e849ba30114075807a9b1b0b643a64d7b92d240947f24d759332248a68ec5b71a390bd6488895b1266254c4b48f710b6e409417a4d31977e1524224870691c718cc47143df90520f7a68ec38719b123c647c88f311ee39c44784af3800a12b4579851e99fb31fc528447da04a11f20f6c1ed11a533a6252853309c213123e6c7cd0c0d339611c823b057d337e0128027083614d44139072999b256c06d865112a616dc32e865f029132a603a82d709d234c2645cb05059d156655980850ab2213260fc8731d492f560a9800894c70edc5314bcd88da2e225e0c95b15ea05264888923029223aa5d9c28d122121064208ad691df23bc3bb4b898a2e2f0428f4b43810e016c67e4af388e2109a56cc0070b9a2d0a460c9071c722302563c02f000a1074069851e95570eb40ac499788723f6a4c7c8f70b6e23e2477c53309a522ae3688bd4904f3e3474f85168097012c56c851f088614623d6c82720ae00222f8c42111010c861468eb0846b263c11a83208a2b106c4cb42f79f3a1de20f6c933155623fa06dc0db12c905261db907b135a3a9206dc1490caa194c06d86270f5a17c42a585770af20bdc28a81ed00650bde06d856f0af215dc32986551fa2129445588ef158e0bdc35088211da22ddc6aa807309f52b1e06d8711183d23be06d8fd10dda1d9c6bd82f68be305243d680db15e617c44778ac705ee1b6c7db8776958f23bc06d87110b9a173c5b98ac691df036c7e886ed05ee17342e78d7b15460cf401945f181b6052432a87ad15e61b1c4778a1d0eee352c3888715064a0bdc2f88821019214648058c4491df23bc06d86ed0efe0bdc38b85cd0b9e33a45e6800895e7172c35d86951ba63dbc34281e504222b1e0198aa3867e00244abc4ad171123be06d8a9f11de255c17b4a9f8d4220840648eee92af036c47785cd0b9e33a47b2800891df172c35d86950d0a082425841e58b963dfa0f1c5cb0d761a540f281e320d522ae252856f0b961aec34a868511423dd445548ad822600ca42bc18f1da23dd23d6d04702911b8e20980288ccb110c28f45878d761a5424c44d3953e355408e8fbc8933172c7d786851b5217f20f6c1ed0dda2efc064849883db083c364833d1a7a07b434341bf9d8e1b2419e81bf1f12114e14f8bc887f710840ed88ef13010e3e210885686b70c9c17ac28d1cb9076e5df8f7e829305244b241958d52182c146884b093e12844d789ab0aae2e1a0a4c14912a5058e1dd8eb88293036c0ca856f158e058c0a48af50c4e076c33283fb0a423e3410e8729113a228c44d88a710d2281c43b89830f3e256c49988eb1fe2403c56583810d4a1ddc45683251b8203843d641db8b0e06542c2816302922bd431384fd0cc20e3a0cac16302922bd43138729113a228c44d88a510d221dc52d8863032a19842c381db12a6152c4ad8933129223ac7f8849518c236f47a0885913d602243d541db8b0e06543308163158e2a8c151845302922bd44a980db0c4e0b8c39488a70f3e226c52d88a310ee2274503886912b624cc4a488eb1fe212547a088591596)) (q (ReplayFast.packedGroup 6 0x6341df8bf31bea00224f3c2971bb2376c15d818f1ba220ea470c69f1fc917a65998fd10ca21c9c1ad82d71d26265434f88e1125a24a449a892f14d222d45808f870bee17fc388818d110e17a448a83b7145923864b484950e4e0d6c5998e930d3e194416b89951fa20a5c7f287110e9a221c7f38fe91286251463a88e112320cbc1db863313ce30627f4c95b092a0cbc53189229fcf19440c68f1d014e38ea7f2c5f71f0f11047c34fdb8916100a5b6cddb0d3e0e745b64fd18e4e0d6c59982970b9619440f28f9b0d2a34f42fc8187031e3f444278dd900523fa41a387e5001212b40358e869fa3106c7c3c397089a3e1a749c2d71d253f3e32c82d51d813a4e14b8dd91bb60aec0c780710051377e2fe807f0bf12cce4ad872706b63a4c599871f0d4a0fc43bd89bd16cf28747624b338e4e0d6c6ef8e930d4a24cc24a88ff12d23dc43288fd5174a172c7cd869503ca34f42fc89710d061a1401983a310ca3404256829f1b2e2d9c1428b3311a53f360fe82149f6722d43ae4e939d2622d4393835b1cba1d764b48f710eb93e6e3288aa09d2723fc749893314be1ffc24a89691ee23e6a7d8c0331f5b15e47d1c33f0ee93e6e26b83bd07763e26142832f1659356e19f8f8886df0dbc14f80d11ab53e2606784c1005a15e47818aa29e0f13c46c6c6631b193c0e2118c0486df1b4c107836f0bae108c3454ddf91fe3a4c6ef4eff88421af442d89c700113aa614f87e503fa397c02a4ddf92a6256c2db8ddf12d1216e2eb885a973719745cd4e938e4e0d6c72ec71f07e21dec50e8ec50ef60fc47da881a99bb108466e81da9bbf256c4998f71065e0a1472e4d97805a033c28c851f08862f647318549060e03e47438d01084e001c10a4d01884608440044cab89d6195c3a84963810e25da3ecc91112c61f644ad8cab0b7e0bd42b68651131e3aa44b04cab85ea15b43c086511db6263c00c8f1d0291263e3c084eb091e1d442818de08fb3256c4b18fa312660bd42b7854b092a377c3c08d01051a3b6c425865f0ffa1f624b1c2f50ade15b42b8854b11f223cc0198cab0b6e16fc4c7896311f532ae17a856f1202152c6ef88f295a30634781435b86b6259255cc13313a62ae46cb4aa18b9632aa519c6510bed0d6e4ad891106b628cc17a854b15421c2c3848ad112d22fb45308eff11692a862df82f50a9615dc2bc8e930b7e3e8c3bd871f0ca229b438485b500662a8457688ce9d2716d44c78f0711f50d6e4ad891112660bd42a5835a94672594194cf8906523a4c51949639f36258a749c95b0a9615bc49982a30b6e16fc7d6896392c63ecc3288e9320223ec448f4fb3a052246c7d8c2210eb5258e4aa89630ca23a4a7d6c56d0ae216fc7d18fa90d2a25827d4ca8500653e8e2db89529f371a545424a33946624427cac2db0ea1340e2758d0294673e24194856f0a9628ca7c7c085118528ce5198932950b1e0432e848f1509202613e8f8e86533e24194895b10122442618cda90d0920267ca85bf0b6e1c241518c3114ea197c4048b6712a63a4c4b04c31920a24a449a8a7518620cac5b38a6312293e567ca85790aee152c488877b0e3e16dc7cd80330d9235ec12f89530ca231a45bfc70516fe1bfa7cdc8d3061a1a727cac5790aee16dc2da8f5b12563c1e0198aa18e3e2a846bd43298652256a6bdc77b0d921dca5b3c4f1002a198c6068581024604645b34b8d85b22e32194c329122130562e58aa18d2a3eba194cf891266152c1948a33982a25a2404cd7b12910ca67c489330e3e15dc2bc877b065219445ae8749146613c416c814886533e2449982870a960ca47c98f0712450ca624a830d050e13f4194859715410ca614382a30b2e203c1948327101128ce143894911a600cc1868a330d922c4a7c9c65d09e22d727c7c65f0dfd2a863f78aa0979f13b42478bce89331a543bf86bb0eee1bf43418499091e3faa7c4c2f512c9366e3168d9a997b129465e43398c5e0ce27c1c0152059348e34a8d228e9f0a143a74f178c763c5a10dc62b043531f6365871f0efa1dc42b785d10ae61dcc0928a3718fa00cc132868b1f5e11147514d9f8c5a367a627c463189d32f665e84c490af129442b4e8781a23a1a7bdc7112079235e38588d692f7008c4bd4d238b9641aa3f0c62d0fc129861de8a6090770a5c691452f8a5e20ea6c1c6331b052ef614b8bbc87f715dc1fd45059dfa14120d1c62d03450f2e01383ca9edb130c8464f65824a3f9a75ec0071d793b563238ed4987f14ec61f43b580460ed21b7c6d306dd26fe4df8dfe9ec304947d94d618e463582771c4a91dc53a462e48e909ca312a47284eb7894a3ada74bc7231d2d39be2478e6e980317646004ad185c62b42788c47307913a8614c8f109b5b00c47504d4f885e353a671c5c919c50d9e1b38dac8213090c0844f5d80c214bc56b4f598aae3d06096858a95bb16dc56e4f278d5606a47c141e58d2a079275ccaf51095361e1d68d869d03274c4624d0192262354836828d1a02274a686c46d080d328e3838bd1092128a66518a2916bd2d0e6808b5e901334345ce8e81061a3ae446588c91686165c3dd8839101e1fbc4048c1701c2359c8298ca09d730c343a749ad935a1832550caa11191375e22285f6932b061c6eb47d18fea10e4010474f80be265217ac2f5199a1f4449984950e9e) (q (ReplayFast.packedGroup 6 0x30ea34ec7150e221a7406489cf0d4e390234ec7150e261c4412883090a6e082c28e8feb187501f603387cd0ae215b432887811d660064335803304fa290452b853701921a7418586930e2a0a7c3a3807d0b3203f234ec0670f9a152c3c086511d66006433585710ada00cc4158b67126a240434e88d496cf0cbc7ef482b8d2a172c69e47cd8ca2019c3c087cd105600c4244834712ae2ec45d3885b0a6a14dc7c6882116ce2f4416d823104762f843a44bb1891219443c08eb310b614dc7c6882104fe2f4242dc5af196e04f428c80f3176120ae03387cd10562f745d38c170066216c29a85371f1a2c6c5b3485b8f022684613885b030e063c6204c9d9342082c1008c419b6a0022613cdd9063612346d04c17974e19443c082db00663e543a487110e261c5475880c91042273c2fb86a710ca3fac18085170b3a3c825d3c01b0ca21e042778edb0e8e1c4438987151d6203247a38ba71042273c05785f70d4e21947f583010a2e35741a3825f0b461c125eec067105619443c08eb3003200cc13e8a4114ae14dc0648b6894af09f43288821005220240c58e5303e120ae3c08f9b0d2a3fac7b78a95074612342d484ef18811f3632880670f0200bc01680cf1d621d1c3e68a570db214dc2ce88210df91f367cd8b0716123fac54a8fa688b724cc4ad892312c23f5401988eb11a612541db85bf048e18cc0068ad30f9a2d2443c845b0ad220ac1ee469b8b96082434d8688931b3ab44c685f696cf063c2f94b4f9f1a3c02081c10306a529160678a45212d2cce4ad89231d6a234a584cb07019e255c2608008960f00b40178f0294af033c84b851913523fac38b8dd6948b16ac21f89a891c3256c47581a51f3d21fe47f828511fe2c1c469485b852e41fc0648692905f173c72546938d260c1a40fc7070dfa0984140478d865e3e923b2c93312a6248c1c3834a8ebb09f40fa468f92a6248c4b0862b13ae295c562466b8cb23c72285c66d11e5121610a830488c3147c7358518881b3e945694199847e06621cec241033107ce121832283bf3d4418041db97ba3d420c9cd771169058e28f80c90a91019e393835b1cba019c49940a18e3e1dec5bc406792b6019c1ce84fd12922bd44a980a1092a25a47b8896114d23f545308c27116a22cc41e8a5f10fa305c26b866b077610346e0882e8143254c24a89691ee225845348c270d221a3c45a88b31172297c43184d71b7a058a04cc2910f19019e393835b166601ac033871f06de1dec5b38a6a80d70a5c2ec821118ea3d2c35e8033019e0c1c43f8dd880cf2ccc393835b052e01ac388885b01422fac393835b16660a5c1ce806b0e22026442d80671dca02842a580d1068e00cc3b281fd060611a4290810905021c04499865d03b5019e050854b01a21c5c14b80ff00ce1f940928c9d1bb22d3c02b842b1be614844998193092a297456b83b71072296c82d40a181a21c5c2858a450a3d026603587170e222ccc393835b052e053442d80d101322fac107851f0836280204cc72706b62ccc14b839d00d61c4442d80d105aa197c3a685d70e2e0264772834700661d944278957060614845498109085612142a58bf30e0224cc0ef81f31e5e028400c805707a22b5c0c9883914b60ad60448c6083bf077c20181db92b635d44a940998e4e0d6c599829700d61c4442d80d105aa197c3a6814d0e2e00bc07f806711c2348c27a81f31bb6015c1e8848b07ee002c215869708362c2428f85210a96064c49a8b9d118a0cbc50f87c50131064e24a875d14ba2b5c2308839140e296c42f881f20b61acc3da88350902368c4a4406b96660e74393835b052e31d46fa81db000a12b40688d5b03261c7401780671a4601ac70b8737056a1cec6408a23050234c47b24e17852e31d46ad802f095a03440338d2300d6015c6ed802708363d346f986a50a421d74496892b126a385c46e4a5d892a29726fac72706b62ccc63a829705aa05340ed84ad01a2356c017806711c2348c7b98ddb00ae03dc34b841b1e9a3eac352852112661d7656b883913fa1d726adc0d1068e00cc3b2830302123dfa470c0d1095a0a5c01780671a460adc6fd87e511c1348e06884ad00aa2fd4743406780ce022c02a41db8e4e0d6c5998c75052e216c00487132006076a63ac6bf041e3d2a0edc42316661c9c1ad829703b600bc64d8c050a961f946ec8515089a1a940ac83ad09ae297c7d941db80660d1c0ed8025109d216e42d80089833356c01942b581a20a5c6ec82b5083601545fa851e83273d440c9823f1bf5291620d8dd891c3034425682971e02255c28f82f108363a3a050c067014201521cec72706b62ccc14b839d0e3e19441f8877b1c8a28744708a450b9a173c0198b6d8af22a8a522c2970e3a279c2558a2d077e00a421381870066402c06485790a3528b634f8a4491c31dec3288b5d0e3e216c7cd86bb1eaa348a2f4c5cb052e061c607439d8e4e0d6c59982971fa219442f4839d11c21c5c2e685cf14e2034451681fd0d42063c73183191eca1b9c3b24a2d852e37d40688bf510760ad402a48e1852e279c4708007030e273c012900b063603245008a2304160d1c01784271f4d23864f388e1077d279e011818f139d0efe6ec8029019220ea1cec5e916663f44328872706b626544f3802711c21c4438b85cd0e9a13d45b6839d0916) (ReplayFast.packedGroup 6 0x79c01987050e0e099c68b81f30601116e32e87811d5615b42b88fa90d4220847c680c91a0603cc181432980ce01f432e8781091e0ca422d8dd30ae214166ae8a57068d116e32e8eab0ae2116a194c06700fa13ac32e87810e8e1d44247832908b6374c2b68de10a0a16467ca80ab1a0614d42848dcc8a0b19740f380330d7e1c1222dc1e50d2a3ea218ac2371bf50c4e4b488ff11a6116c5af831506261ff450387d103d9116e1978590879b173c004439596ea3fe428243298ae22c220f4c29f148d01f6033872700fa077e19487d883bb2a34427891a826f0e544a7407d80ce1e0403e81dd005a1a7414b81370d7e099c136826115ea0c046ec848d0a6a216c2a581df0c4e209a0efc78108b61c1a09bc0670f0201f409b869d03ba077c12f8265079a07a43b2848d0dde376450086e702ce2bd4499895b12d223ac0d2868e8ecb019c0ee869d00fa04dc3c081df04ca097c1e681e91e42116e346845a8e7f1cfc5e3461589de32da2f9cdd905e60424222851a88b725a47ea876483d331d403581e90bae37646fd8008879b112c37f8dd9140237ec011897a83bf00c41e680670c2a376424685f30a96116c31381df15ea209e499895b12d2248c7ea8b4a88b7019c30a8dd9091a1e0476d845a8c2b0a5c5118301019203447a8907e88b7185401883cd005a019c3c085850e0a1bf412d882708b5213e471894c855b1c54388820f1151077e10781e9104e0ab45ef80d103bd209e34b8bbf075603247a181de8be700b43c0885b1f1a080413d870304de04245d081b683bf2e4c0ac800883bb04dc03e80670f0221ac413869d052e213c37281dd068e255c42d85350a6e37640ef85f283bb1b6c03f86e5005e07741e686d9022e01ac0f481591a5237640048c811f19213e033807d026e1a744358827109e123424486ef0066376414b80cf124a0c1c29b8f8d1ea2082458d907e909f0a5c3c0884f11620d1c4ab825110b61c0c29a85371f1a25ee12085f291630a5c3c0802f12f6045c69485b10a6a14dc7c684ef0e8a2c6c2f98183116125ee067829704a2288c0fe83090e060c6c7c689bb212d213e03581e9109e37643818f6f050232040044925819e268484b89a90a32340438b868490b7216c27785a8909f25ec5df4827826e01f403387810d3a209c1a3802f019e213c36c8b0700d60e9c7b2800918d63e346ec8c80909f0a5c78f848d1bb20c1c73e82371f1a3efc351482780ce1e0434e8edb052e04dc03e895704a2209c0ee803309122f4435e885b1a2e3e3403d83ca904f0a5c22586ff1bb2213c3518d17048241fa404c93312a6248c47f88eb1412234a3b2c93312b6254c5b289228d3b04dc03e876484a30a04118823b060107760178b090db104de03387810cbe3acc00c81370ada15c4019827d03ba0b543a881f50b2a09ac38241dd80ce1e0432f8eb3026e15b42b8803304fa006403e81dd064a35747a4826510121c1422581f10b2a09043a380290e2a032434e41dd84fa15c42b6865f0f0209443a385950e0a1c1c72981dd03e20a742d2c241032d094613e865f0e2a0774404844b15061c541288309041e345a09bc0670f02197c7598019026e00b413e85a505aa07d40fb8f49035a06244ab882690ff3e346da45a5826e09f401680670f02197c759801900fa21fc1928d5d1e92202422581f104823e3401486a30192169243fc13704fa00b401880670f02197c759801900fa2d9c3a389b5019232dc43f8bbf03e624947298ccf03e209047c649258e0a11ec2ce8c9d060209bc141819b12662bd44db895d124a25541c3862b1e8926de57a849510961ff469d487f84fa00b401880670f02197c759801910121afc72981dd03e20a0c0b38af5126612543d087ef10fd26d64db8ba71f1a04244da4ba7993a3d5c28c49b784fa197c3c088090e0e099c0ee859d136e0c125b3c27d0cbe1c540ee880908962914541c0c9005207cc24d4a458e26373428c41dd805a00c41338e5306120c0466b81f0826f019c3c0865f1d6604dc14b8b7905aa1c4c3a881dd068e255c5c0818902fe209e7c68c4083bb00bc06785191f1a167413f899c826f019c3c0865f1d66006409b83470066122442d85371f1a09fc5e88237048207cc0f88e2f060104de32f80670f0200bc0678137022e077436c8827148216bc37e8705047a3e32520c48d0b3a26a2413c0cf0cbe1e0452287470a6e3e3438a827f0dfe1f3611b81f3060d07760338137064a033c3c0865f1d66077434c8f8d0b4b16947df41dd80ce04dc19280cf0f02197c75981dd0e261c5441382090d39077658380670f02197c759807d0e8e1d243e6827f03ba07547c688271342425c7b287170e3634040b247cd80ce2c1c1d38c6b064a033c3c086ff0e0e167428c8f6520b21c6c34ec3070b4b0c2c2c8c93311fe1d3c4694137819e00bc3c0865f1d66255c584808d0db2049c09b82510e8e167c2d28e751352111437e407d80ce1e0432887cd0ada15c403e859100661a745418d5d04be099452086ff0d422802541cb670192374441083cb005212345418a4096cf0a5c51183091bb2096c520469d8ae219443c082db1f2a1d242ca869d1aba295e12f87048b2301f403387cd0ae215b4328878109de3b6c3a38ca70e221c4c019869d1aba097c3828a410dfe164441080c90a3a3fac213882b800e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bec0f1871f0d761dcc50e84a514ae099412f8c0b0d323b442f584c5099a015c2748a41148e05262db81488bd732fc2f5868a842f1c7c50e8a110e3e3ec410b84e9199a2d7210bca110e3e3ec410b443190f61c341a6421794221c7c2528a57042e028454683410ede047428f843108c1085e5088a570e3e2a0c328874905b6085c546cec50ee9085e1a0876f042d2a0e77d8bc094af1c7c4de87730af20d02508ca110e3e3bec5b986c91af6097c5bf86510cbe2f02523c94111962ae44844a41919a250c55c890a829305244ad4a39a116242a508c4a50a6633a42b78e469403129482f8d54939715dc51c487b876e0694042887b1d4926ee30c85910a3d26de14d89c0936b0f2434e43a3939a30ec0c88027074526a62c8836b0d391b3e367868a92f7147c28b80ef158d249603e8721077225ec3bd8fac890b033c19f8579005a00bc5b685f309560a5c28c89251cc612124bdc3b900fa1c843bd83f11c1525e6003803307921b5c601487f85ae224a373c5d5053a00cc7db86d70dcd216e36b800907862f8a427c33d1d2d1c9e36a83c70c350ee603e806b0c2a174c2ea85d10772033c0928726901b042438043b9877201f430a85d10baa1c64035886b01a22032282c39d17b22e0a1dcc07d0e4201ac32283b90f0215b4282884f006607a412d8a90909f01f44358614901b2fac3b2c3470be51c9e0168009053e17ca347ca9b006519960da8c068c2b01ac03e87210c8a186430a8007053a2a6c0198571019e04943f283090982056c31083ad11c601f43ec8bd9073a2b5230ac07d0e4201ac322854b1dfa1f6430a86b90c3a066c4b4868f14c9185603e8efd0fb201ac332802d0ae2033c30a80090e4e0dac64d8e6317b20854699472780fa01ac39086451dfa1f642a5861b0c421a940cd89690eae1a3e45a87ff1c6a23fa332c7210c8a186401985810d8a16743c083b90e09186623984770c35185609181251d5117ce7e683088b3b098412e861c877316542cd874682bb098c133861c80d701f403585d10baa174c38b815d04ea00220aec02f006200241a3895680d701ac03e872102ba19143c086c30912164438286fd047a3e342d785a90c2a146a189cb5f11950576035807d0e4219143c083b902ba000c003829d153600cc06787490e8e13ac2778a410d1e0f24310815b060e0c2408b82db0b5e14d46ec415d80d601f4390864507723bf413a800910fe216c1898c0506d60572189c7810c8a1c8413d859d1521057603e87210c8a3bf403587d90b0a13f430d86210d8a1c740ae845b062516762ce874687731e0432287210d722d6c215887f077110ae10486990d090ee63a384eb07910c4e4b4832f062501ae03e806b0e2e17542e8886b01a2268413a851f1cc600c420989a884eb034433289a080d701f432287270e421d9454d8f7700d601f439086450eca2a6c14e80070e4e0c94171894f019e25e4249897b07720f24406884f1bb20c642f9842b09160a0413a86190e0109d618582a3028a1c8430e86a504e9213e14e8003060e055483f802520162da2406c00305aa05fc42743b985460a740a2864505c61c8430d880d0c421a940ad830706163764215827592d21d6445a88b91176297c431879f1ee2252449988eb18ee36f426b8351010e09cc13a8c5d0f520ee43c2497b8eca1c9c14e807d0e4219144a789790926033c0358925060e056c31088b1875a22c2492cbd916d20e760128bd680d71d9403e86450e4e0c94390806b0d722d6c108897b0c3a0eb4342819b035e1a541ce84931ee223fc26b8af91b7d1d9603e86450e423bf43b286c30b22186c28f83c71ff51d96393807d0e4219144a780cf124a0c943ec89791f2e147c28c8283053e1484004836b0c363af431086a5126626d44b487590eca22d424a8ef10f7526d63228721151e17dc0e786dd0e91249603e8645124a3bf466e492580fa1c84492894e9353152410a80fb1bf525ee21086cd138d19963328b1a873b0a7403e87d912f200cc5cc839d1b2925e603e87d91b2d24960678b07001212b4492494f8d3a28dc4e5861c924b01f43ec85190a3e2f6422184230a92002407c829f0d263a1a393c95700fa1914390886b0e4e1b0c30d83c700120a741d689c111c7124c458c9690f333dc43cc894890d7174c840472792ae01f432287210e4e001c14e8a9b0dce00cc35c80cf03fa0c0c184815502b618841e4886b004a03ec5b4486b8646213c16b8143811a050c093484f97362e02393c95700fa19143908727001212ac42d884f06d6301428f86c5019218742a4825d08a21124380485b8a2e1464067869d06d60022393c9570e4e2efc00480c91dfa2842427ce6300fa191439086210c3600243628e530956085406787d917b20c12413c3c712f11f6614b89c08fa30a747b54765925625047b188f7068a3312393cb091b2a00ca377c3c31d791b9e30e81b302b63df4019469d8c42394c30d468f87922034004459188e211b430d42f58a362da42208dd680fb019c03e856f05ea1c7c6a1877d143a3eda22dc7810cbe3aca0f3c46d07fd077e14e8fc506020c2411d8f6680fb019c39381df00ce01f427587810cba123c3a8845b03ce263c76d856d18fd116e28285710653045c2d841e78652019c03e84eb0cba1e043a387150ea2123c22d8dd30ada15c46f085910cba) (ReplayFast.packedGroup 6 0xc8c1ce827b16cd11fe0f189650ade1b9c768821d0a42152c763824708fe1cb2373c1e312ca081c0f180db0ed215bc25286e713523db479f8399074215e42bb80330ade15dc248854b136220842fa80c7001225bc0768299057d25be123896e93631b2437e87010ec209ec01480c714e22b64004496f92b625244918961122223fc1db862f0b7e1cb444e88a31136229c43b8cc30f3e25bc30549a9894a3554262903709f601cc0348a711319261e56489b31da525be35489868ed3078c4b2820703c6036c4b786e70ed21d8438a87110ade15dc61c86fd104203244138a0092df12944b78c4d1be61b9c1cc882f001125be10381e301b615bc25286e7105e355426284fb00e601a4410867f0bed209e06480f70d263b1a373c2070a961b9a3d5c27f03ee090438046f7853a00cc1058fb706011b9e4ad892312c2254c3148ac9076e2e1c44d8cc313f6296c3548d46870b0b4c76042f392a623fc69a88ea843303342304207894a086410385330ade283c4c08dff1e6a04741e48a371b4d081e10c86cb0ba20bcc39184a5070a3cd43b889bf07f60f246d3861b146e09a432486ed023a1a14777820703690e1610c86cb0ba20bcc39181e30aee15e476388a11b920bdc37389ca85ef1b2c2e882f708460f246d38a3704c6364c376868485ef17443678be904ca364a10cc6c1070a086417984a50c2e1c8c3bc82f70dee174c4a746f78e461de41a082f704d20f242a146178e4600bc55145ef90d625bc00443858c7a0e121d2c5ef00fd0e1610c82f30e46078c25286c11af219243b886ed00fe134c2908ed1043a0e141a08723005e0474230851f000e174c1b58aee870b1c8c36087710efe35e419286270c2e2594394889d1136260c4b08953122216e414684d10595086610c863d070908660f1856f0af215dc2a582190066091c30883a50a423b4410e861708fe1cb449089510c7223a21d2c5790aee1b0410c803303c615bc308872312f20bcc37383c90a8609745b283a51b66111c38046e78036129400285d313522f8c81b851d06ca131c0698f471eea0b7427d80e9015908660f1856f0aee15e42a5862704321484768821d0066185e1238f9108ff229443189231292162c2c48f59026211fc61743158fe23e2c4a942198aee15e40198219062a36cc03f43158e4615dc2bc8979043200240f1856f05e60c5465e421983c615e417980050c2e08644b2461780fe3cfc68b80d28433189c0f1856f0e52226c4c185d3000a192436087230aee15e44bc82f3094a3dd410c877317ca09a4312836b206e147426380d309f603a44dc42198ba61b042bc8723094a1bdc3b382190c4a39b40cd8dc4843300141b586170a3a09bc06980230431184639186d7036218741c7ca8d0a850e1639185770af225e42e489c90732272a18acdf71aa90bce17985d10d960dbc763838f1f6a3cd2179c72303c6129418a86270d8218f432486e7109e35e43b88325067e1dfc376807f05e63b4429c821d05fa209c2da85d50c22143c213800908aa1eac1c289648f5701bc56343858e52226c4c1889d10d22524491895311fe23ac6df87410bca358c6ac81a1070a1eaa37ac95311fe1d044d846118c221bd481048278d821c8c37383151af20cfc4278649094a00cc413846d1c61209e39186e7062a35e4252851f05f638da17ec5d3104e00ca179c4a50a2e14644d080c905e60bf473b8033001211b42098f2500522f5478246e7862a1c8c25285770af225e43738ed10a0e2b540198453867a114c0044ad58d82174c7b08ec71426080413d86ed04de01fc30b83748dcf1c8c2bc857712f215bc18a86e70066078c2528b7300121bb414f80d11be601fc34984271eea0e72373c56f062a192431e872303c63d8450986ed00fe12947ba85d30e3a3554141805716950c5639184a5062a2b5465f86e70aee15e43478fd70d821a745f18def0012034475b4ad58b920e644178fef0e391b9e4279027197e1c9c60243158e461294373884f0d821de419f80330e4e0c5428b89a110190c5601984a51da2348400480d10a3e11942368543036a09fc380824306291c9e39185d30e4d203639185910baa34ba373c72303c615dc2bc856f0dce27243608ad500661d9c4068b6496cf12443804b65894a3dd46aa84c500ae13ec03480090ba61c746e48283169725944a98b4b0c6f18d431b88da96971cc444e87f111fe1d04155480d9da214e4284820104f612444068304939315bc2bc85770e46078c2e48ead0bf61a7442b81911d8e272458dc1b11e51078e77d81e2960f0f0c1ff4af99712109c23080251cc1272e2bb85791369078e0f1871f15f21dec32286c113952a0e0d885429397272c3b887730af20d041348a83129d2be60f1871f0ef628743608fad15ab2dc40194ac7852e3eec18c8233060d2a8e3bc811d08c2147c1b58be285ef1b5417b4a8d8ba60f224f7c71f0ef627ba541c5430ba63c4252bc6c1137912fe2528005053e0344551808f134212fc02a4a29867e033c0a145eb8bd6010a508c4a5098a01e45e489568edf12942bb86d108420e3c28f85d71ff517ae09f80f101ea13220f1c77b03c5085e03484ca83f324444a488d3145223fa0acc159155e00220f1c2170e3e287477d86bb14d615e42b781e30cbe07e45bf41e38e3e085c5358579143a3b3410b8a6b0ade)) (q (ReplayFast.packedGroup 6 0x2fcc6fe8ac1000e066c15081f10e3a2ad43b6826e836721ac0d94687951a3b4413d85070d9200ac0f184a5067a08045e486e704de1c64343837503360eb44a98965158327ec4ad4aa393a6234254cc6c904fa07d437a83fd0ece2dba339c72d1136260c33946f583de2ad4137447f9dc21bd20d9c3b3150e06cc004416188fe05843148a46951b12946aa80570056131427381e314a32594525c72d114a28fe3e58ace941f05fc1704a01848609045884313862623da1f2c5790aee1c8c365903f1d8e00241f286b69397274c48849c982123b224dcc953147e256a22ec45d183126c627382168ce7234c33988fe935700bc2108e6493530b7c0f748f5911200aa460c65b1ded05860b088bf928e243c55c88d082c31ca445287cb1182058447a8e39117d25ee00a81b492171c8c7e98f97068123e632085c91d5923be236836b08c122262528c470801126e19e849a90af32746b444bf8056139c00184be8f5b0cfc06781fc80171cb445287cb113a1fc432d81ef03ea059c00582ab158222fa3b7cdd90ded1b9e2848ed11d32114a35bc72310d62a62343c86b076519f61b58bf2886710e4219858889a725842dc8952898f16244a443b387860dd21bdc5b51c6e2bd2189cf5f0625081e03484e7098d029e32781ee808317e4380825b1b5100ae0f189650082029c252802b0a66283c4c08dff0a2e106c35d877f01861dc438881e507661a543d641e5885612c2015c041014e081c0f186bb01b600ac269837b0b961a540f28aa113ce2e941fc87ad1ddd134e252802f018614ec7688539177e31942488701046208ec11c898b162200221bdc02b0dce029c35d8041076614ec7688bbf06f631942528031084225ec004868717f601bc6d4867c818737fc28b85190836030c5df904286f71b9c10381e301b6029c02083b30a763b445df8033014e1aec020837b0ef21c4481143b3894a37fc81381ea86f712944df825f204e134c29d8539177e2d9a015c1e3014e1b9c10380db0d76256c491862f076e1ca44518877005600b41bd85cb0d2a30c42fc437b840e256c491862f03c6036c4a98a3d076600bc0538041040e256c35d837b034a23aa1d9c6e7014e010435d84a5023a030c3bc8bbf1e761c44341850f05d90dee252851f1dde325c34c827f0e0100ae0f180a7040e256c491862f0e522294431889b1306228c43b8829113a1fc437389111292036c35d84a50056254c2e5869503ca30e42fc868500663c3c432402b92460edc31786670ea6086c51e819b04ae0dec019845513021adc29088891eb200aa1bdc9230c5e23fc55681670e8209f40f8800b06f60ecc19046e7814e010422fc6bb0962117421587111f6e1de222ec6d10842271c3b74401894a117c28c404183c625942008377040e152c4ad80411245100605385770ade1aec10381e301b61b9c2bc84a51eea117420046e78a763b4429c8507177e1244309c68704621c0223fc8f902c2242a22ec36f0065010631787291136296c451887710520edc5c38cb3154e0f64661804101121c2422e8ae8814f078c4b284a508fe029c2998517040e215c66689a90efe184c24684891086109c15888ef06e600a435289e70dce1cb24d4c857094a11fc05385330a2e283c3bf86130912210c47786c9115a16b42718cba90af11fc42b80a6865b0cb44d54857941e033c25285330a2e1dfc309848d0912109c73b8511867a1442309c77f141e14cc7c285af09c632da053c1e3014e25921e6c3411fa5065613f818903ed029e10380a712b6248c4b085bf0c5e0edc48889490e5222744518877032a2942053c0a70a723b4429d81e3079a12f42618857052e37641e58ac71f760aec19f8f47031204fc00d861290af029c1e681e31da211fc10380db10ae0c944d4872d153e0e6444d80a9130626c24d9c0d104ea2bcc28f84650e0208c411d8dfa936323fc0048b5f0cda0a7c06888d30102394242bc20703c6036c23f895713522a7c1cc80a900110f360f180a70a723b4429d847f040e036c1e68dd913622a7c42b85fe93630a5c3968af5114621dc4ad892312a60edc75289fb11d6066c13f8f31031207c41698018879b081c0f180db08fe26a454f8ead0bfe173435382331bf60f324d4c72d0dce2bd444d8983113a256c491896111fe254c3548d59076e0a1452589fa8dcf228c43b82fb92b6248c4b081991629029e053820703c6036c37384a508fe146428b82fb1eda32fc6168843088200bc23284c909f626c44d487110e2a279c1c280290502031c38085f5192126c605384a508fe146405c876893533e747e9496f9fba23fa3b4c8ff12220c9c7ee8c430e590bee0f184a51eea0bb4053c20703c6036c252847f0a32145c06480a7094a32fc7f08fb9104202a62e781850bf1029e252847f0a2e1b9c28c80cf1cee03244d0820703c6036c05383cd1319029e0f184a51eea11fc28b86e70a32033c06489a1040e036c80280a9064a0bec019841308ca34bc0148c4504fe05f43828763014d0666314862f1235029e2528d55098a1c7464c815f014e07c2054c1e3094a11fc28b8519019e03244d0820701b61de438887151aaa131464c80a9014e00cc20984651a5e00a410287ab060206647b446e7840e078c06d84a508fe145c0188843005a14647ba81eb0d9200c419e80c9193a1de438a830103e6) (ReplayFast.packedGroup 6 0x129428b88430062242a0ffc1e3094a012c0158b570016079c1cd82971fc23ee46ec818303660afa0f3c2ed0095014614b8c9d10ae09f47c084171bb1012e015804b073e002c0f184a503ce3db40ff86c1185a1b24363851f171222b41058051040300546d741ff83ce014402581ff0a76079c7b6802b0722002c0f184a504021de47cb84a51f3a2be42024201809612f429d81e71eda00ac1c8839f0016078c1bd84a50e46082c00a8201005e121c2028bcd080d0806252846115f210140898dae83ff078c00584a50a3202e418281e78096002c25281e7185a1b243638b4683cf00ac025839b03c6002c1bd81e70a763b4426184530542101410081e305be00ac1cd84531da20e441cf837b094a255c48e87790a1e1c5439181ff0066121c0048479040a0f9c3d5837283ff0b7c004867303fe0dca150c4a51e8e024414f87cd136507ce4ab809083cf002c015804b073e0ddc0f1837b094a145c28c89a1108611b4406848703ce32640f98201864a259480b872c83e712947dc8fe1040a0a740158301048608ec15041e789ce101c00a834a8097012c0f9805183c60ff2025c0511da214ec0f1802b06f61294025882101523ab44d8867e809700ac0f981e306f6012c36086c70401012e01581f30096002c0f1837b094a079c01786170403082c10083f484eb23bc28f420183c607cc00584a5079e0dac28f80b90609079e01584e7094a00cc0f389b11cc907ce00581f303c600ac1bd84a5153e22242ff8a431da214e40c285cd136600220f9c04b0016078c015837b0402014429d827503e61b1c514803283e7078c015837b0016014413a82010a72012c22981f284eb00ac25284bf04e907ce16f8ed10a760dec2528033090e11fc0f9807888ff005c20183c50782002414e820506e7259423f830b1ade0c020f9c48704fe1eac38083ed03e608dc23c850f1cee1d5400442018096002c0f1802b06f6129427382010a7209d41b980cf067e114c28f8dcd0eea23bc37483fe84eb09d406881e70a3d0dce005802b03c60dec02584e7040214ec1b94453819e0cfc6e6877886e7139c09f8033090e10241ff8015075a0f141b982dd00ae0244058437395ea25944a98ee111fe256c3a089db11d5080625285170a32033c01981e7890e079a025c1e3001600ac2528031005a014429d820106e6001402584611f7a0ff4202c13f09ce1b9a1b9c20100a214e429d802d0062002c0f1802b06f61294732842706e626340f1802b06f61b2401880510a7200b400584a504023994213853b01a623bc103820b07ea0ff64b2872d1136260c4e588d287eb139c675420b8eda2592103c72317c508060288ed104f614ec00586c903c600ac1bd884f067a08043bc826f0e221c540cd8ead09360c2c08486a70e02081c16f8a1107fa07dc23f8964840f139c4b2847f002a10144a983ad1581014647a800b83c600ac00585770af200cc10386c9189a01441fa85210a96082c37b43f587363cfc6f99093018e00a413d8a011811082e005805100de0a6c0f1802b0aee15e401986c90a960dec2528b570a423b4413d89c9041501460f180510a42152c37b80510a762cc400580030aee15e4019800508a63b4413d8207098612f4290802b073e1b242a581e306f612941fa85db0dce013438e8761104e1c121fac3f512c9131e0d8847b802a07c21fac27b0e5a2274263831508f606c400a8701048207c21bdc64701b5014e47e890f12a2256442888e880a315dc2bc800b006600ac103839b1e7e031c014827b00a21a1c0f1839f189a1b24252909306f60fbc1fa8c090e0a1a3411b87670ec209bc02981b105e62592105c8270e01081e005802b094a081c14d8aaf00de25b42848de8840f002c10385210a9600ac0f184a513621bda103c577001615e4019868703c61294015800b040e355402b820a8d0f00140688df3053e0cf4181839d084d002e2bc8577006600ac343839b0722002c2bc85770a96078c364800905321dbc7b6889f0a4214ec768827b139201fc3808b3117ca0fcc6d786f6913f15dc2bc802b07360e44004876f1eda0a640f184a51e7e2d5c6d58c91141e0aea343c00b005625b40f1854b0d0e148437b482788f6131c3b4c72d12c9131e4528863098d1bde4b288d3113e2522343c00b05db3554015896d03c606ca105ca4b117d06ce02b8a50801715e42bb80330056002c1c8839f03c600240d9853b1da2142426182ed1662082c16f8673062a1ff444e872d1546243a339c27b0cc206b40be81ee85db0cf474c41b380163cfc05c802b072200240f181b305da0c163b4896485db3cfc64c86c9005615e42bb84a50dee03240f9832304f60a8660484c88367002c79f802b0722002462684e70366424a105c4e717ca077e0588daf002a0b720d9c02b09ce1b242bc857703c60cf437b80c9041607cc1918b3103be01fc13d81ad0e020b741f98042801715e42bb80330aee00ac25281b30ca629c47538a430bf628b475684e710423b446aa8c991b761474213800703223b442528d5503c6002c1768964801709f464c805703c600ac19e8827060a0b7c1418263001625920d9c4a500562a3428381b303c6036c76885770d0e25940d9827b0d921db415082df0ce6066c37a832503f11db67708731062a2272373cf8305ba02c2150c4e712a631b400a8405075a))) (q (q (ReplayFast.packedGroup 6 0x1fc4b2804d892a0a5c77e854b0e52226c52d8c61195e02041d6804d01a2015402b8a73070e248a026cefd10d60024312837504c6144c18440438e4615dc2a5800b00860dec54d885b009a029c08986c91cda04fc4a980cd12be23ec60e88e6819b16e424a80cc827f39b4089890f121a242409bc5b91db9029e3918a9b04fa06c409b84c705be029a09bc6c9156a065c13782410ece1bfa026c0050016034414f85050d25010e00587230af215dc4bc8efd01a60134005811302a2152c73682dd008604dc09f895111ee3f0c465413f8b72125476e8ab711a1010e00d800b09e615e42bb8043027e03a4078802501ea34e428e8acd17c90546487890d1212240c73485b915c1044e4988905125623cc60e88dc809b0cf416e8809003613cc021813f01d203c40798d39009a0c0a069c6490c2103361938b630e1e0eb44028a770a85030e250870d065a2cb2045c16f102901be5be8906809b01345f2406980de343c4ba81fb00d101be1de8a070a5e35640438d0f12ea05440b6806998921e2c6a2858880a7193c541404b875a150a015c369074d002e015800b0ade1dfc597400b81863b4400586bb0a762efc632901d00a6012c015838b094a01a404580d30012410c14d806f00aa04843bc8711046a1a146d48b108117002c029845c80d3030c768800b0d7614ec5df8c65203a014c02581e300560dec1c5845f01a60024821811312ca022c3bc8325022e399c034872d18a20332034c4e700d2077a045c7110e2a1a140dd8da90462022c16f81ef18d9022e0458e5082271aec3918f350ba22d6c08b8e67150e1a140da8da904621c041f581f705be01a410040d38016078c015837b00a6030c35d8ed10a762efc01984870842184a063c7230ba22a22061c4a500162604029804b0d76030c01940538096078c015837b00160e2c35d84a5005a0dbc03680530a763b445df813f036640741da88830e221c6428780090ef20c94063806f00aa044c04740c7818e39440408769019b39b455e40c792ca023c3968055114a015c51f40538096002c35d836f005a00ac1c581e3094a37fc28c8fbd00a62d5c0f584c9019a031c07680090afe0a642ad8a0f057d014e02981e312c9014e015805303c612940258519001637fc35d837b00da0dbc1cf8377005a3ef41c584a501a6132439680cd113a226c06388691306002418988830d1a3b4c4ad406d805a00c43918f350ba2253a029c00b06de00b425281d3009715e42bb80330016014c005836f0096078c015837b07161aec252806d03ce01dc15884c907de0f8c3828b6f04ba369c636406d894a012c0158b5703c6002c1bd838b0d761d842bf806d0722002414d806f099203340638de8819b2efc014827b181101b6252857f06de00ac2668aaf02b240dc42d867c8097002c763804b00a73b4428383b4809700ac0f1837b00160e2c35d80cd03ce30fc00586bb00560e2c0f1837b019a079c025831d00da0e441cf85790aee050416f81bf07ca002444185d9041a1a34345851301fa015c5238a410b6e014c5b7827d035a0fcc0fa405385e6014a0f3cbbf005209ec37f41b3977e41520b0c6f304b61a12066c76700960c74015806d07220e7c2bc857700161aec0f180cd01a605040b08947121e06cc0df800907ca220c1068f810d1a014a0d9c02b0722034c0f188d10d7612945df8c090992015c55c41618af200ac005806d0722034c0a0804b063a03343b3839f03c60dec35d8161037e0f9400485d903cd0586015800b0af201b41c880d300960c741cf837707161aec2528bbf005230241019023099209142da85d100ae059c5238a410c5227e2069cee3187e1e1c00440cd87161bcc13d88830052002461f8141037d01b62bc8577001601b47688507076a00ca036cec700da012c0f1802b06f6002c35d84a501a60334134825f0e0a1bfc346869505be1334262805715320fa46d381b2819b364c55080cc80db3b1c025802b00160e2c0f184a501a601b45df8029204617442e580cd899a015c0b088be80db15e4005802b071603343b3806c83cf0b7c18e872d114a1f2c567805701fa144c34582630dea31b20dfc0c705d501b600580d3009615e42bb81e300560dec35d84a51542133402b903700da108c0048883041a1adc7c0868d0367058402940d38056129462340cd894a1bcc13d888310e200a4004806d0999012e0df800b8096034c7688539005606cc1c884c32036078c1fe800b0096034c7688539005606cc1c884c32036078c25280cd0d8230b436486c70a3e22b4089cdb918d90336005804b01a63b4429c802b03660e44261901b03c60dec06684871f3a1de438a89c919ca1c02066c00b0096034c7688539005606cc1c884c32036078c1bd84a508c2079c0168f970c2e033408980090ef236e414c81831ef63be415f41e7894a0e4457c846109863b4429d813f169a00cc6d789c904f60fcc38041b383c606cc015804b12da0ff20d9c02b009625b406985391da2078c1bd82971bb21eb424d80330d8e0a5c6ec849b0066121c0d98fbb139208e438040d38096002c0f1802b06f6129428b851916ae079c421802f006207fc7b684c907ee08141e68f6d108600bc015839b073e078c38a80d305c2156c44c8daa81a7210c018802f01a6031c7ec817f1921034e01480d3031209fc0018df0840b) (ReplayFast.packedGroup 6 0x34bc5388145053a050c0d48dbf059e23fc042815882871774396889b14b6252431780010c6223ac2df8495011605bc44e8a07114e1e7c45287cb130621f44ba81430fce20b46248acf096e353c11481b3070a19bc47f86031b7d00062df872d113a281c45288631136260c4518877092a2a94575814303521aac30782cf05920eec26a80870001050e396889d140e229c3cf80e11136296c24a808b02de25d43e0814282c71b1c4ab877914e2058a09fc5bf0e5a226c52d84951292022c0b7889d140e229c3cf88a310ee21f4171802b09fa3c9c4ba87e7105a04fc192816d15ae29cc2908c491a9e26846978229028a19c40d9c9d104460d420b6c72d113a281c453879f01c2226c52d816f092a022c45188771e4e25d43e085bf02871cb444e889b14b6125476e8d71051e0a146878f4e827f1b1c4ab877914e21c4c0b685f706ee2ce42908c49043a3ee2073c0510056002c0198485019e0cfc14e85cf06120c0c17a815501f6273a069c72d1136296c44e8a07114e1e7c451887710d2256c57a849505c600ac4a4896112a605bc045862915763c9c4ba87b501ce034c47f81430d8e04fc19280e106a231741128691102904fe017883512a618a44b0877903e61c4c09f85211892146428b821d02f703243714143852e254c3148af500a200ac0058033090a033c19f8003000e0c0c18484610636076c0ad871302861de43ba86a50dd62b2c17d847b11d5058e0b68394809b002c39181630d822444146872d113601344c18a7900d9058e391802b0d821de419f8325001601440b1862700661c9c0d98eed00da1cb444d898302f506ce02886c10e4600ac3bc833f0066189c391802b0d821de4192800b12a63b7c3fd8635025a234c4918efd002a0f142438d250805058e4b0800b0e52226c4c180430e4600ac3608779067e0c9402881630c7a3bb403680330e4e05ee0cd85c90ff636fc46988ff1d360e1471681b482c71c8c01586c10ef20cfc171805112921ca444e8a07114e1e7c44d8a5b130621a424a832509a6254c019808b1576115407081b3167227e45f78a73045a31243c989751016058c1258351054a0c5a0b1c7b10fba0a3c142816302f506ce01983250d821c8c1bb838712460dec76a8ed9078a121c3fd85d5080625ec46941ad846608520b7c3bd02dd065e1428edc82df154c657416398ba354c1398350825b17540d78d36822738e446240cd925225f44a040518016014403e86d7005626f2036c5c91c6501464b2806d001613f4028893312b61254123894912220a34193872d113a226c4538a07100e260c52d879f13a62dec165808b01c2069c0438d0f019a154c3da87af02261f4c3d48107820e04b20acc38511a50146036800b006200ac1b7833d00861b2406d87790e221c4c028815902da17dc421844d02c505b6410869f019229120acc031174e145c064815190862632028c051028f256c314895280a30dbc4b0836f15ea256c24a87291136296c451887713d622745038869067a00ac36487790e2600b40f98957048e25244a9808b0f2a25d43da883701ce23fc09f85211892145c42c805111d504fe394889d10d2254c55d8a07114a218c24a8b3915ae0e1c02b89230902163c094813102661ea4469885911d60b4c5d140e79576188c7ae878a81a71ca444e8a0701ce1ea4117822b1029022e2ab8d4880db002c016803100561c8c74b884f0dae09a4069808b00da01343b4406d9d2e09a401680310ba201b454382f6825b0c3c1a8821f05c9044e3d787c30e5a22743f88a07003e14b4552837d00c6051c55640d3800a174c31280a789560dac732408b8b923bca015c5790aee00ac0194001851e10cc000402b8056022c38f8d7b001601f42e8871f0da615e42bb826904ca253c6d3868b0c9639ca045c00b0116152c015836f06b624cc488895b019a0ef41dd872d1136260c190408b92ca00ac04583ad0a960334021408b8ba21c8c36985790aee2d6c5fc82f68087002c499402b8aee002c364802b00fa1c7c6bd877b0c8a09a412f8a350a862dfc1f48a90805700ac005804306b601a6396889b12b625842df87968087259400580430056036c2a58069014e1cb4499889d113622944348a5b10c632bc6308af5048e25844ad894912a636f43148abb0c520ef4043808912ea343c3c586910115029e05385790aee29c451689e70ede0efa034c72d0056002c2a58933113a281c44d8a5b195e2294431894918c2260c02183d1048e258447f895b0b7e14bc1de83bb01a6021c04489af00d1034e1dd83bd05160a2468787851eb204b441a852d0b19010e4b2872d0016152c01580431136296c2a584952069010e498892f1eb624b448a862f076e1cb4451889b10ee260c52d8cc30c162a9c65986a9018500ae015863d0e46172400585770af21a741d6854b126604fc3b4402b8e46002c2a5804300560dec54d885b014e24cc4b287230d92034c089413f9136296c6574113819a0eb45fc85b51dbe1fac39440d380a60eb4066c9f1195d029e364833d01a207a4511825b1bb2122c3808109088a37ca015c00b0aee034c015895312ca18dc394804d9136134c3cb402b92a6002c021857701a60cf439189330af225e436480a70056259431b804c80573f5c015869c814f002c0218577067a1c8c4998b730af225e436486270dda)) (q (ReplayFast.packedGroup 6 0x1bc5ad80031a5a1c5c38c807b124a0b94053821d0d4a1b0c36282130be61d9419281210012015402b82251e1220e44fe875912d1089649a8b9d124e36144f487588427374465b82bf04260424667811f0b0508762a181b504ba09a4131844b2105029e32286c107e206d42a1407b8e4219143c0807b0d8226f43b985430aea09a41a0407b800601ae48887210c8a1e0456f874709c225a476d8d2d0b6a400c115828d0e1e1eec40288b5042e066c7268542800719143908b5b0f021d1c2708edb00060a642ea808d0c36188436086c31ca6066c053857100d60d0c03d82bf06162c3c0f4821d01720894115c32f19f5089610b87fd100e0ba4488421d8ae2146c2cf8126842f304480482ce80f7374403d80f1024d029e32287210f021d1c27080030532029a109c2bf1f760c64246881e814f12bc7b5406f8c8a1c842e480a7000e061c62b806f00a21b743a3821309d613844e642138e4201bc02886c10c8a029c4ca818718ae1a9434f82d70532085c4b4821300ae0cbc7b88acf143e1f12109c2bf1f7629bc18588bb0f3e08aa037c3ad04261e0403742138b92191405381870bf60a647e787211536001c3a383e31e2a0f24089c6c31e3d01be053818718ae1a7c322899505ae17244e782990e422a6c003877b0e861b74036819b02b6402c089807712d2132415f8fbb16a20c2c53288b511761ffc3cf822b00dd044e2e485fb06ee1c844e68eed12d2252412286151f7603040fd893f00ae0874192875b116a20f43e484b90225029e112821306ca2cd439082a10b9219142fb86dd00da06d40cd877b075a09bc3c080a719820b5c5f5823500d609141234235849625a2109c5c90c8a1c8402882130469029e15087810e42191411282a504de13d43a1877b000a172459a85f7046a006c410869f0dba01c4749806d036a00b45f58091015a04a405381fb127e25242c5885d13fa29944b442e5892a2e2a152c39307862cd411a426f85421e043bd82250b9219144f38ce30732129c01485f716ee0ac44b486dd09d224fc61083ad04de2992150c2250b9219143908adf0e9208d41b2836d151e0abc4e0426f916a297c26b84dd093a2f0a125c24b124e231c24a832f0ab1092e2af849d09ae297c5e34247a0da235467d8558848b234c4999025092a1562112c5c90c8a1c84004829b1f9e08943a38235048a13942758246848b3c541e48245036a34da123c7210c8a1724004829b1f9e089411a83ad0e8e29b427a83e9048a06d454388e3136d09162ce8a90846b172411a42258c8a1724390800905363f3c1128235963e0142115c8d317b62442112c7810b921c84004829b0e3a1dec24988b0844700c4140421d86360bfa10bc72100a21b044a586450b92084c310819b0d8a1a9419781b5132a0b5c464808519161d62109cb790dba33e2106c7210e8e1e044a4420b8cbe28120fec1fd1cbe0c0a102ca65065e3f2445a420189d212a410b41ff8c6a1caa0fdc93d1292148c49941f58b8e212a0f9c7210c9a1d220f5c36b03d3164421341e7824606fa0f1c3c30726100a0efc7190e360dd20edc933127a148c53e41d38b6e20520dfc57d000216020d9c54d113a226c4528a0714b6218c5758d910b120ddc6c3417b88d611dc2d8416d894e12a400441458cae139475f40b780ee0b5c2748ecb016d01a608285f70062098403486fc820b17dc5e8870700d30fbc61c400b861a1d3a000c00b00d201f4000856f14ad01a64b28069000215bc0a2817b00621b440b681050ee106a634c89c50dfd05ee000856f00d205140b7800b02f633342c2875309fa24cc4ad891118da1aec24a828d0ee21ddc3968711137e228c44d8499079e21dc4c18a5b12a6274c55f8dc50b6e18a44698089035227ac5e7856b206905ee000856f0d761dc46a5871108562d3a0b7c72316b105b621086d1000215bc4e38efd169e147c80e8ffa82c7190c67c406980d2259206dc18b139d01a60a2800b02da01a40b1814502da00042b780db02de00cc2448a1d0d8e1c1437e8713047a3e3428b817b0a3105be000856f067e033c7d68a450e2614d428c416d800215bc5924163800215bc0a2816d0016058c034896482db1c8c36b877082c70514000856f0a2105662e48f32828b1dfc000402b8ca61242000c00b000201f40158a5682870dac1e4413f920a2e746b98e80820f1a8438040d3900e25ba028c5c90c7a186a026c1af1ac100064b2805100020134069410588421c4438985f10d1626ac001821281a73e7408287110e260fea028c00b009a13f4499805112b6034c4a440e7851a2b72069c911092a1cb444e889b114e281c403898314b61e7c0b7808b051a0c9c5bd80e1059606a40d38975010e1f3c0838c7080a30134000805100561c8c79a86cb0ba21dc419289bf01a618740cd8911130a1cb2069c5d10d96191c32486ed07921a146d380d182b606d2026c0010056013406887110e261dac069842120261a2a068c0010056034c3688421138e3bf41fd851f0e32034477f40d3809a0cfc0288032809b000402687110e261c5406986d11156260408485151039034e015800100a22c24019404d8056000435d87788087054c0dd400192ca002c0268069009a036c02180d30e5a226c4c185dd05c600ac27e894912c2256c073813f0c6218bc475892302c60c9400085211342) (q (ReplayFast.packedGroup 6 0x135e2778d56895b00041dc84ad12d113562758d6a895b12b446944bf8c3a075438244ad89a624448018e10843312b4002802f043112e626989331222309447f44af8e42373a0f9c2d903e509a613481b88953027429589930f8d129e06083088947173c79643419b2605bc0928341037d126e1db8a4d154d0f563868709093a245c46f88c710f624e20e4c80110ee1e6c3fe88690b6e0694752817703920f5464742ff9202255448988ed05fe257217bc52305ed12662918cd8890b00bc01686d8890331ec47b415f8a86186c0af81b486b739b43f9835b147101a608280690bf111fe3298a2c88f70e642fe414f8b86212c0a7860a88ef01c4649446d800e173c7164397872e00a2235c125037d118632c8ade80d301a411c828088bf1724593445d85021c021fbca9d103d0f1e1f08f52874715cc1fb42a58b9230ec390874905b6319c15283a3078e3f5a22bc71f0efa1d1a225c5cb0d2a30aa20bc54d15d90fde2ba803286ff0b64711434388e6048c019429f8d2a172c2fb85f9194a21941b384710d0907be69b862118463f5c41541df9d3e326a0ddc78906fe1e2a08ec695177e1a3419286a50d7e19dc35e86b90db61b7437086750d7600cc08e841712a6256c1fb88ff06860fcc18381bb0b4a1c5414f8457001223ac0f7844b03be1d1a22bc2851616299c4cd43f786860fb614b830683bf0b640f8801907da0fdc0ef4453851a2232225c96912ca1d643148a7e882f045c09286a502123e9c667832512d224f44a4895312b6153c3af85b711661274425840f851a0a14488831b11fd1016342868b088a10920c9c19314c9100e03980fb099102ce27482d700ea02ca1a3c307060204741a340bb9eb2162405d845710610ffe24b8aa887fb14ec03e43fb89c20f6c2648c8320710fce1088754866f1acc19b875887df170425143eb8efe1c4c74643e98952129c004871707cf0e7c46043e587860e441ff43db8a7a3c621ebc5f90bee063c50c43cf80ee14fc26443cd8cca00ca1dec5d1088a3a8c1de43c992ce234449d890f0abe127442343bf913627f476b43bd8cea186a1dac6b90ba21a5c380843f0d050e9e2778d6a872b157c49e438b878a2fe21c2c5d119cd0df62dc85b7119e31f4466437b88f626a21bac07700510c3e2768015061d0dce6c089e91b090dbe7688b5686db0b4c00a865b031a0e144ca8ad1151e0a6c7fc43699da2342212cc75704b21d6a1afc7131db641d403a908f0a790d6e3ff87bb0b6e222a1a0cf9d0ee611dc3ba4339893a2c62196c4c50992113c30f419f9136260c0d288a310ee18c4304870b059a0b2408685c10c1a067c52d879b067202140438d0f0f0a331c46c43218c861724310431d8b2e18d44ef40dd893a157c06e84d706be103a18bcb230e590c4e2df8c5e861f123c3308406860b0a144b942ff850e285a17dc4310e120d3217bc49715fa384a17ac4eb0cba341a176c49f0b8a212a03dc09b00f507de16c865f0e99010e27480151b1a2e7c16c87130bd600bc0168de10df6395402181f685d703ec2a342e99d5e32e449e42af97663712066cb7f019a3c7a04dc2d501350a9639085c9163e3082150c017081109be45a875e84bb37840178c0d0b5216c407a813c84971c842758657091e1e044c78cab0062140c78f8475080d091e2538399099a04242fe4245874a33a211ac44d0a8908962708cd4819b12440138280813727bc0018f710135029e4b4854f1279026e03780cd0c8a1c844f7809b0006029c43f8949126625a44a9900312463abc5758839107e281c4fe8a5b102e267c42f8bed195e162448883ad07ae24945ad893d09a625843ab84ff0cd21782106ce491089033671180a793de000c099409b8e42026c3228a050142000c03780cd09d207ec492891112d2400c3cc8f71075a029a0e0c717095612b400481af184504ce46989691ee20912066c00301362524050896911a6155411a8a688137000c066809b000227bc77d82d711a623ac4a4893d124604cc590800d010a336a04dc003044a330416b820d11a623ac4b48133065e3dc450f80851476203c3e288b506aa026c3ff81c1059d0916197875b046b22d43ff8a5f046908762e9821c841b191410642258006033427484e5044908d65d58e00844b234c475894912d23dc4491832f026600340428a1f171d08761b28d2c819b000c03d800103f5029e5ad84d3096901ee001806f00f6249449f81fb014e08744a588c9125221fc53280cd1d1222d210ec07b124a000c49f80a712d229a446988b910c622d452f883d000607ec03782e505ae21fc00d84d90b16020409486810159029e03d8925000607ec172893f1632000c03d892505ca24fc4a58937065e2b8c52f88b51b0101ee801800300de19143908969129208ac2aa8a3b116a297c26b83ad16b6134c25a891080d741b400082e48007191439087810e8e138480186450e421e043a384e115be000c00385d31a5a0eb476d806f09d6248c46988eb1266254c757800d156618e465883da8007191439087810e8e13ac56f807b000601ac2ea8e4280d71c84322806f0f022b7c3a384eb00f6000c05386c10e920abc1598f5100d6084e1838301023a3572089c325060208aa053c61b0a8617540da8e1904ba090437f407b87923c5401881128007191439087810e8e13842758adf1db6) (ReplayFast.packedGroup 6 0xc4016858288eb3c7c0bd8425133a1b6437082310d110976682803108ea3c7a125c48f0f021974275801705ea10241b2858104960ea42a4825c84971e0432e84eb0a5a092c7ca4563891e1e0454282510e0d15860188fd6895f1c842578e908097012c26d452b806200b40df884e841b083465744af89ca1fb41cf816d02a62a3a19cc54d067102e605c9006890f174c2ea86f889031ae4342445788ae1a4c28c851d08de00ca22bc0cf1345114e2ab87b50d5a158a1f8cc9903f90af6123818f19da132c15d83991e15091e15e824705810ee661d85fb0bee054c36e8b3a848f1c641238f0a86fb173c295432996461cba0a4c3a31f4600ca005c14900161c7c29641498292002c3be845706fa206c13686c70dca0ca4019437d82921b241d1433d95da234a16dc49d1bd5052616d895b0016115c32f8953067a1df438f82db0aea052219ec00b0cba115a16dc00b1ad5003e17d891a8017003c001800a84af134c5a188d280170cf41f883250ea61384035800b0b6a095c7368dea84af13bc469400b84ae003c19e891107e20c943a984e100d613bc38f86c10c8a18740cd800b11960df4229400b87e21c7c00786450d82186c1d68257067a39b463e8911064a1d4c270806b09de04fc00582da86af396c3a742db890202142b04257801e0cf41f884eb09de1df41dc8f9d05b602de2e4863f0d82358461081cf1fae2a3a007c33d07e20c9427084eb09de1df438f800f016e1ff4422825708c2405212bc75300d6095c46d88bd1656239212bc357122102de4ad833d12221d4c270806b09d613bc05b828d109616fc2c6879d119d02de00783f10d2a172c7d783a314d5003e19e89110ea6138403584eb09de003c48d894d11960edc3ce8ab2801f161427084ef09d60cf4488895b001e16dc3a9806b051a121c2cb8eb8801f1d4c03587fd104a211443984af0a9629ac2c6800f13a6230a007c4af0b6e0edc31584db04ae27ac08787b907ba1e9c1db828d016e2acc007459794d6152c2574487908a0cf4488875309c201ac60d433d87e20cfc19e80330efa1c7c1d18e8a87e30fc4243458f986a07ba2c6c91f1656233a2b0c70f1a1620141d68b96890f121c4b085610b1a256a2b0c4e109d613bc3be85bf0ea601ac38f856117661ef4387858f0fae20143a28597117a2cac46d459792222b7c19390148b1f180438f87bd0fae12bc2a587770d4a1d24313865f19fa236a2b0c9110ea601ac2df8e1c87e31df41f885608b1b1df40b585618746206a26cc78109c21d42041c49d0ac2020c26c437f85a60dfa199c729076e228c44d887714b60b1459442578c16095c30341038666040a2c0c025091a1134679407f80fe33a22bfc53d1b9515f624e89728af33fec80345778efe15d65b983a30ee115be7918a370a8515ae54985a88acb15345d741f5851e07d22adcf230e0115662b48e0e887b07ec4cc443587461dda177ca490d62357a0ddc01f087a10d40dd8c5305dd155e2b283330eb5154e2fc83d7031e061c1fd454f8afe1be22a4c4e11ad5116627284588a5f054c0c8452d8ca22772295c5cd0df1127e0d2849e8a2b13a43a642cd8e16181416645118cc22dba284c9971c3d118e231824f0f69141e145805b055506ae3ef81aa837731e42f185e102e206ea282c4e30992379480044ab82da1c7224fc5b709350c461888c4e8187127c06144a98ea61e62251c05d0951072631c81c886d312941b4421d800e08721fdc16d07f5098600384a2818f1b2c063416184c205821b7cefd1fc102ce25280b285fb12941b740d589560bf2062c6cb15f500260628008817f02fc00440cb81960022032c0650011011e0238008809301240044045808a002201ac0350011001600280d489bb23ac78b892289af148c7a044b980e614fc53d42b58ac20ad2079ce9b149d03a607980e907e512d6172893d202a3544469408d865e25a2027c04f011912be82d84d9154e3e3a1fdc53f07f512b607980f1057d121e3be871f10361dcc36983a28727280c5f3800883bf3e340ef429b892a2882110c393160d08061428d1c822b157c1108d80816f16fc4478c1e816701cc29d84c8812301d416b84e9003602dc58b80b3022a08040488ca905360e8468c8de30579080605982d709d22c5c08a82010121104e14285b70c5a2c32203c5b71b02269c45a828f05221ffc58082cf112e28f2152c72113da2e3431f85c918d213a453682a5186607ba1dcc7211c0d0e3e092894e86ff01d469340d38cbe015427087810ea2015416c82d501a50b467918542825b04b402a837f00020866270813280f3129410c851f1fb201e213ac487080d04b602a84af06fe000409980d3844a33a42998cee81370b646ab405580fa12b416c889300fa12e402a864d006206c41c78e9c80ab12d403e864d0e4200041dc8033013639b402a854b0c3216d44b48a65116a400c3dd405580020ee403e864d095a12d401984d7013639b4390812d1dfa08ac25c8d2505fa002426e871901a602e428f851904ea104c2a18549033603e42818055116a02043ff82d089bb00044dd80b901a5135e16c84d6896b000403e87210c9a0ee404d896909ba152c2698911200612d2281c9691ee22992069c9690456252406988b3147513760e0802f043221ac5b585ee897312b403e800107721a9422d809b0971))))) (q (q (q (ReplayFast.packedGroup 6 0x132408281450e3e1c5453a891103ca3b940678fc103f90416034865d0e4201f427281450e3e25a438a871312b63dc44a98fd50eae22cc03c88ff082623ac021c043026501e615e813280d3086c03486a104361c44519810500d2086c3888ddf0316006c0c28239031e009c0c8872100fa1c5438983a5073212f426181e7200e328c39b81f917ea01e404741f98e2639fc2f541e78e4201f410d839900d21c446ef818b030a063c38f8ffb1f410416034821b0e22377c0c2823903221c8403e871303ce0e9479f8399008a132439a810480d3064410d872100fa1c4c3888ed103f2377c0f383a51e7e0e841cc80290c3e412c26481810e6a01a20fcc1910e4201f4768871303f23cfc19684e904671c7c09941f984360644119872100fa3b4438f87150e26355426284e9080232645f5851d1a3e00cc2228427024a001c2f9822b03f108ce390807d1da21c4c119823f0a3a3cfc2228358847f1c8403e8ed10e261c4419687390e7a265411f82b11aaa2634022855117ee145a11fc715074217d46ea42338e4201f43888ddf030e079c1d28f3f0732412c1eb41e78e261c4470a85f68323086c390807d0e2a1c4c38886950b4a08cc76888711afa154420d8029032201dc0c386072096079c77741918e4201f410d87130d2a1c441198ed11afa154420d88710b4a11c4014871f03223e8425880c908d61302119c21b0d2a169438f87150316063c1198185047e262c80c8fa0843709e4352871f12d21c844ad8f7112a6248c3ab8b03043509e613c872100fa1c4c38881e5058e3b4422b85510a2e1a0c1b4848517f9115e3888279058e3d34390807d1da21c7c4b481e512220cd465f8513056201cc0fc42c78e2a1c4c388869911021a1474182310e061ccc38041e58e4201f438a87130e22079421588a11e9a032428e845701ee144a13cc7210e3e25a413c8943123225044a283b70c560cbc20642798e3e25a4390855512b6254c4918fd512c23f8c3158279167e0b1c206411d8e2a1c44344868b177e04742538ee48a271c4c6aa84c909ca32fa242c0071b6511c638a871308e2062c0c081e70a2600a481c900683bf1c84389871101561a1414f8ee50b8a02a40ef40b58e4202d477242678ca220841eb417b88b60292091c3b714b9047e475895b023e248a089c7810ca23e5405a800b024605ec2c1811282471c442d180f506b6395c01441138f0219447ca80b50e2205ec2d880330dbe099c2fb85f90226158c7278a948227002c49186a50e2a14f411f8213022639b4475895b023f3f8c3198574816b13bc00d878100161a94388802f090a04e430a80b50e76047c2d885ad0dbe0a7c091844b0bee21941b38688853f14cc03e4123801625a44a989230d4a256c10d8877116e29ba08fc72509de006c09c89690e2a152c2b881250246047c05781fd045624443af88b50fe61ffc5808861053e28e410d85a6816b04e43c084ef016a184c3a8461582721e0427782d71db602d4309c6e5024616c2308c9531266134c75785e486eb14f41ba8eba8c1f2104499460d8f0201f4299822509c2123c68180f119e511d62e785cd08e9026614780988c13191c548825f1425021e52d8c61010e27f414d875b04b20b0c66946079dfa412c80340c18422082406580c1083200a2254d003095115962b282d913dd08360fd838d12663abc10645658c9a174436587210c3a06bc0cd861b075a002c00088d3129224f41c6849d0aca0ce457688ff03f624440b687d88c0b021419783728aef1c8c0a4c77f0aee2dcc36381488c070fa464345f1801200a22f7c71309c63c4c03983da895f12bc2edce3d02fe05b2257c0751c7a062478944818722131222cc64108b212bc36e8c9485031a5424041a98d0a1bfc0d4825b0501174e4b48fd51371171680f85710a31170e10483068b833b442a84403805214f451543fb8bee17e41d0818103160fec01442358996100c11a45bd90421a8483145a58b96377a2cfc5cb1fed165e1b284788b1b0e7c1f484cc8b031274447438f8c320e3a2bac99b034a26b2240c5d10901158e01380230a8d036e768853b01b511c62e584711bbd154664d81bf0a2d135e2a884d6852716f414987a088eb40042654473847e03dc01444718302062c014904b1ddd068e0d186b3066221d217fcda900620d9a17ecaeb06ee16247108cae85d73a6c38e42e58dde3c2a15ec2d700fa0bf403a8a591a3109be322838484bb0614014424b80ea0af2055c6850d1211c421240a58cba1e04247826f014a009c227881e814b09bc052824b09d619743c08751091e097468185a9015604e409d8c0d05ea00cc1b28a8510420ea212ec26f014a13ac32e878104963b6c247800b1ad628bc03e87110e2a0bac2a380230276207c2d8825d0d2a15d478f817b0db10976011881f0752345c12e800717fa00c45e98f7904a109762a582e50b0600b43f28f1f05fe1a9412e435b804e114440f426f9cde1e0424784eb0cba1d441258d13015616c4239854b0b66029476d800b1ad628bc03e8bf31bfa1c546f682e50b06001c0168125023e30ec78f86a50db209742b186971b990976115835b04dd029612584eb0cba1e043a8848f145e1c4c12e84cb014a344a12ec781145e1c4c388865d0a92092c2758751091e002c1c8839b04ba0bd405280ab044a3c4c2d884750aeb) (ReplayFast.packedGroup 6 0x23429681db09de400c03e8019166619ac25a406f801604cc00586511ee225244b480671246003c197806f11fe01e44758233200629942548a63032622d41d6895b0b6a1ffc706862080df002c4a48067124625a40fe900300de298c4ad4079837a19444a48067001625a400788ff050a01e44ad85c9054a07bc0c2819b043a07640fc893d0b1e353427480b3139d01e647f8285037a002c4b4832f00ce180408f80790d4a172c34a8fc7089502860058969016e24ca033c00f0142019c03781230bba05cc0058f71129223fc142893312d229a453a80cd068905ce005800f0f6604ca0a7c74f124a3962091c45900cd03360fd8925122102de492847d1221019e4ad800b12d2003c05b84f11e0e221c47588ff034a05ec142894903b224f403380b3104209e205bc00b001e04cc050c4eb0a59002e050800b0002048c46980b709ca07ec06640b7816e2d72091cf930141034613180d0819b002c4a48001067224f205bc65d0143002c4918001127a12741c6877b001e08b406680b70142254c091895b206a3f8c31585b70e9221345a482d9100a1a9458990148247033405088ff016e000449e849d0ef6284c2b2832503e60a1412b40cd845a002c000893d093a0e34066895b206a2114424882910ee2ccc3f88a070ef6003c3a3892311d618cc7f18001127a1274005838d14da23fc27481fb1266235c0a7817307de048c1c182ac819b002c3608a57037e0332116c00b1246000449e849d071a189c32f86510c8a23ac4a9849f12b502de000893d016e24cc24b800b03f6003c1c682b1206a211450380a10ef62e340f640b78cb202dc000893d093a002c1c686590466003c81a895b108a1dec23088ff050a0cf4488822d111e2582158c659016d0a6614c8e04855b016c030898883571e440d542ab9e4e343a14fc89d11360fbc4c18b2c84f30e7c59b871708e909d60bb8a0d1585099e330848b0811092e00a82d308ee0dfa122c3c504e9090e32386c10c123c7a11fc2ad086908e632286b90dfd03c641e8a5f01e108d632f8233801e0b6428a422d8b96003c32c86950bf217dc0c083991d3612aa0dfc031005a06fa034c70d13b2296c034422b827239fc05740cd8ef626f406684691e3d07f627482d703f908960b684cc844706940ec421b80621b1c22e42138df213220fec07504963a840b641f9806200b44da41f79cfe401a0f3c07505a63b3c5ab41e58e36176a0efc07505a6063412341dd903e328c1118490822b0e8408a41db801e138429641d99c262c1469d41a3801e1d1c3c08b5d026502de2e4800f13de1dec36080b700a2119c25f41918046041c11c89ce830b172400783b8828b252427e838d206a364436083ad00a104a638b8ef502d904763298c88823717342e78e1a822b1a7c2ff41139bb21a4a082c9691ee223fc099808d12a61d6c27488b509961fcc02b82ab03ee1d02069c08d13fe25a2058c0b1015e076416e4007800e00b42528ed1042a133472f8d32814b226c52d88a310ee01a616284da80871c5452a818d1042402c25685ae801f1c8438f89690086003c49f80d312b6252449e808d14d2127453188b51172248c41e8a5f10c613c403481fb126631dc0ed8ad705fa020409480570e7602c2034c72112b6003c4a48043127a127438f8969011a298c4918a69116a02940a2806881e3218c17e40a581a613a400780430e2a1c4c05240d3801e08ca052cd1b00ea08d45f8407f88261ff2007c71f12d20cbc03f800f09d61e0432e80a505aa1d42007c71f12d201fc007804302f612d205ac38713ae178411687da80ff010c007871f12d21c844ad808d127a248c08a893280f33f5408f400f80861c84389871109c21e0400781450ca201e403f845b0b7a17bc2fb85f901520e6411c90010dfe044c264407f80f2003c328878109c2010c38f89690e421c5438987111f2a0fec34a88210a7e132407b80f10b661bc4244854b0b061f941158fde80f3003c27087130e220f3c133400f8f02010c38f89690e4201e41af800f12721814466400f80f2003c32f82d509b1003e3c0807906be010c38f8969001e237c30288bc801f02943c0807906be01fc00788ca80ff069439080a503ba1e0403c835f0e3e010c4b480b500fe245a05ac5b7034a0f541db8ea510f21f5c55988c700ff0cbc0d1840680f31c8438f896900860e54197875b116a01a64ad8953127a23fc2db849d1aed010e390807d0e3e1c54389871100860a7c1128ce909c201a479f8f6d019e01e4346832d0486090411b830100fe37940228f4902c901fe674837712d2034c13487a51ff60dbc1c8854b03ba1cfa03cc72100fa010c674829f00d23cfc27082250e3e1c4c03f807901a6029465f81dd0a2e152c470407981d61c4c6f283db01520112034c0430e4201f42708ce9053e1c440348695048a37941d0844b07f6154c43281de80d31c8403e84e100d2116c32f84d90c1a0b5444a40698e4201f42708ce900d202cc0bd80b51e7501a6390807d19d20a7c38990611a0a1384388801705ea225465f83cf20e23b945ff40438e4201a4021871f0e2a01e2021c7210e3e01f403481050cc6010a082c72100fa061476881050e3e29d4488820907fa1c543898711177e10ac08e8d3d13163b94109850f0372046c35387a5200e400409941858e261c8403e806909ca)) (q (ReplayFast.packedGroup 6 0x186c58d8eed0242045c003804f002a1c8c3d983c3035e19042e4871d008e01b605680b1039e0f8c547404f8e46186c1d6833f0ea601ac192813f11fe0d5c46940078c8217245218695019a19042e480b71d4e139c79b8a431042041402787150e4601b4003893f016a0c0c05f40b581de03ac2c640078c821724521804f0e4602dc79b8ea7019a20841cf8b35016a139c47c80db111216342a58beb2072035400380bf9222234c4b48085163901b632085c91486013c39187151042338c06680b5073e2cd405b8ea709ce139447c8a8f064a01b42c6903907860ecc05f856f0852049444440bf869236b4078406d8a760efc3b4404f8c82172452180cd104202dc75384e5073e338c05a84e71e6e23e438e8dc902460a0c08f83ad078a0f0c0f5804f207202fc74d85c10b1a03d403686c10af60f24093872d064a0efa036c06d0336050c192812d0591050e093854b175a40245be812d900a229c3b44123819a19041cf8a8f0b92290c02883210dbe074208fcf231dd9041607b81090b19033632085c9016e3a9c2738f37073e2a3c5218ce3104203340c3815502a6055c5438fa101e303c4266810919fd03c664c8473060d033632085c91486208405b8ea709ce13941cf8c3b05ca01dc266810905c20aea065cf2300d902de06583e9073e23e43208a8f016e14bc43285c91486208454380cd099e137c2738132819b1c6c29e810901de29d4183891081971c4c1f4839f11f2190454780b70a5e3a442e48a4309760e7c41086df00e60a8205bc39f02da061c54740b58b9e0f9a059c6b90e01029e0b68212814300540f884c7035e00cc800822a813705ac1d140958e4601b2048c4e704f101fe08d8f2e80fb194c1cf84df091e01ec204818b002d01ee329839f09be123c29e8603054101e6038811b139d01be31482291aca074a033c3f10992132c226854501de2692031c591028500de01b82ca80bb1a1473d8702801f06dc0dc826904d62e4a005c0630f1e1f0a001c00300de1354001800f00f2234c0058f0700b9002e0058f7080bb000c03c88d309e2002c4b4894900ce01bc03d88ff0cba24cc5738911124a07ec02e8a6480f3002c4a4806700de01ec47f8933014224f40fd80a707fd01be001800f00de1e04517406f80ce01f40058949014e07ec001865d12d201bc0468a3a80df22e443188b50006019c499805d0b1613c404a88d280bb22d407888b880ab032c181400d871214a4575400380ce002c001807d00f6019c00189251222003402e84ef00aa002c53a4003801a0174277800b1ee2019c801800312a6248c02a88eb0c7224cc00781fb041a26641d6895b00f6191447f874116b60a1405a405d8006254c491805511d6002c033893311a6282447f9003069a01ec4ad405580ce017400684f500de193402e800300ce002c4b4800f00f224f402a892503821744488871d051a234c042900312663abc7138da50ffa200c2a58a070fae337c3fa8ab307562aac785407991a602140058969011a0dca037c05d00ce01f403f405d801a248c03389330006254c00584ef1ee201744ad807d0879017600684ef00ce000c4998eaf0c9a019c801800b12d2003c03d88ff050a01745ad83ad095101760338933000604b426981fb19b10036006805d00de026c475406f80ba002c4b4800300ce24cc757892312a618e4037828502ee01e40488925127a0bdc4a480b5001e1e043228385033602ca05ac4d319961842059c00312a605dc142800b12d234ec3fe880110d2212c3cd8c5309a6071c346827104710246037805d1222000c4a982851246002c4b480671266003c186889115fe1fbc2698983186e066c13740798006254c0bb806712661c2424b85e5127a21bc49287f911222442037c8ff00160174033807a80bb0034007805d11d601bc10588fe80df019c499807d127a125c001895312b6248c1428d1d08b607ea02ec0671266000c0068eaf037a0d2c005806700fa24f400189331d5e25a4007874b0f020bdc4a4400d8006019c4998eaf1246254c00588d3011a01e44ad807d0b6e18ac49e849700ba0a44037800d034a1f8404884a31b3a14a4259886d107e10dc1ef40919b060ec441189d91d4901be001806712663abc4698079012223fc007820b11d50176001806712663abc4918091001601f449e849712a6256c31585b712d201bc4258d1d0f4201743fe852910ce34ec4cd81a701690246033893300be0a14037407f801624f4469860512d101e6005806700f201ec47f407991a6248c03389330006254c50488eb0c9a068a037c0671266000c4a9895b00fa16dc4c8893c80cf01bc03384e50cba068a037c9230006254c037895b0b6e019c4698079086223aa03cc0670016197c10c81a280df1524033800b0265019e11a806f00ce01e432e809080f323ac4ad81a5001625a4001895311fe38d432e81c9124501be3228067801e145416b88ff050a000c274874700160234475895312d21e044a48067127a1294037895b00fe266a037c00f0a2a0b5c274800b12d2000c3a3878114ea2444475808d11fe0a144a48067127a12947b887d1020a081410e80811d3640042bc40678446269c0ec895b09a6066c1c2400380de076c005808d00ce01bc1d388d3000623fc499814f00de019c1d38003001612d44b4406780de002c4b48067001e) (ReplayFast.packedGroup 6 0x41c58a870c8e2fe406383c31f6e0d9c7518e9b00aa1de41da839d087e05a41a1811903ae07541c9826709ee386c5d1406380c6186a037c009018a1aec2e886850e4600040378c6f04c6056c0138ea31b862d6a037c009018a17445438cd11b4d002601280010d3200240378723011e1bb41de838518de270a037c0090036000449e817712221274020400982ee2efc000893d00de1c642ec85d70ba219e4090800906120c947db84550e5a256c207829e80df05dc0128bbf01ae1a3400d8001127a027c4a48953071a256c4c3849d0b6e18a456480a503a625cc44d88a5114e0eec0a5829114b6218c3cf87851afe10cc161806f0f51027e0bb80250d76000449e87230a56027c30d83ad01563edc3bc854b13e22ed2055c6bb00021c8c012852b013e186c1d68177003624f41c580a39292248c6c887d7114a07fc4a9409f8e461aec32486ed0ee21f8c3b9812508de271c1e6408f8e460d02033c635070e2ce2032c629060901064ad80e712a5009635d801b0efe00940aa8a1312b610d4000893d1222254c193849d0b6e010470e848f0a2223aa012c02500ca15dc4ad4065804a1aec3bf8f9d12b600042e8816f024a0e8c51b82651b4e1b3c1b58404804b0c940128fb71222006c19280251f6e0104000893d093a0a34247860112a616dc70e8deb11d6234c02ec661002a13b46f040498b6e15f2020c003000224f44b2819900921274020404983321c2c394889b053e296c2ae40418666240c60d8a80804b000c35d877f003600bc2b983eb091227943b88715008216a42d7804900ba04f427c8e95004a133475d8cbf0b2d017635d877f0ae61dc438a871113ca0fac09d809f014630045df8bff02ae107c8034049805e13b4047813d196e3a540749007083e0f0423c40418d761dfc2b989e50ee21c44215871509120fac22a802f0036000449e853d009203e407a80ef01f616c41f9805d0d0611e4346804115160f040934041800603ec07c852109f201047e58ee6808301040cc860111e21cbc142829e80bb000c24485730efe279435d87710e2210ac29e804901de1c5407d830707e603e43a9806b0a420fac018802f0036000420f867b200e1c0c37e805d0102023c313866103c238ec03289211262254410088fc80cb1cbc44e889b140e260c174850a80931aec000854708862ffa020c003124224c473889508037006c3bf85cb0d761a54341816b00023cf4244836700823054019833f0b0d0106001801b0efe1aec34a816b1e7a12242e586830002123471f8425018205cc0aa8777086a152c2ca820302f604fc313865512ca1d4c035872f1136260c52d8861154e256a00dc04102d6083c35d8695022e05dc2e586830816000449e801b067e00cc20f84651e7a1d8c175849302da019a00dc003008201240b586bb0d2a045c2e58683017e019455085fd0ca6195400d81cb14460acc6ec831b056e110c69380df09e50196020804902d61aec34a81170b961a0c05f8177000224f41fc836708823a6c055846f1e36019438990070e5a020444d8a5b01e735fc4a4404982ee172c35d86950d06102c000893d0ea60124035806783f61cb444e8819071a13fa024c00300921c54389816b0d761a5402081170b961a0c05f8001166e047c27d8763025a0c0c03384411bb1012600186bb0d2a010408b85cb0856012459b816d09f604fc07940498d76172c34a8683008205ac08b80bf041e00042a081850ef20cfc17882f900660504527841f082a012407e80aa830b00040fd875300d605dc2e586bb0d2a1a0c205893d0a9611bc27f836710a63e64550417b8d2a172c0bd40418b961aec34a868302d60004020865302f717e417f8aa08083172c35d86950d0605ac74180410c4e1aec2e586950d0605cc0bb817b0e52226c52d8001127a127481a417b80020e320bbc00312c905ce39180510c7a018a0b5c6950b3d05a6128870082b3000449e893303f6338202ace9b00a9055e34280bf0d0505563bf823f0291054e24e814f800224f20a1c155035902ee1ae842f0175048638c8120827f1a0c4b8841916ee00a2096c4c5175211442218682824f023c803404f8bb2013a091c1690f1104862eb867900120c1a06fcb93052e22a434a80df0d0602fc511411f8d2a172c3428b370d063a0c79e41178bb238a2066cd0f0516033201dc43b110900de01d8036817b0cac6e3834f0f9e1e2c10f80bc82170df42f68db6820b01d47e5404d8baa0132080c5cd08f503c616684da81d734fc77440df9bb20e842fe8187056e089206dc48f0efe090a053c16d0902029a06cc6310e5d035637f859b0e010336250884a815731cc05540c1891e194c37e40bf841e08240608033082a36b42f840b782da285405340b589ce092c0f340b1831a01fc1b640ad93ce207a01cc30d050e204c40887f3100e0aa41738ca104a6042c01c80d90f6d01b61868287116a22cc45d87f3144e201c3cf8aad05521cac1738ca106a6359c1a881c501be09240808c5a809f0a7460740478d8217243208723071e00043a98325000e3ca430d8b1b1dda01ac0cd81af0786048408b833f008e1c6c02480ad009e1ecc00a806c815b0f0c1d680070c8217244b5818d19f20db41bb83c707c60afc084813f0b5607ec25988391306085a023c7230c82172430d83c302b21c8c79486410b92))) (q (q (ReplayFast.packedGroup 6 0x1bf2008c01102ed018644d894900c225a2008c93312a623fc396889d0022053c000849709a60f4a008c01100cb25244b4872d113601867b88086802300440bb405f95a62b146c482551a1d016e0648bbf01ed00464a9801112b616dc801806511fd00460bb805f0022053c47f80010aee016c03089151256076c4828635050e15f2030c05f0022016c47f85770002053c24b895309a6244418e892280b71dfc36080010c8e13b424786090e0a1bf41d1823d152e16a2008c93311fe017c049895320060a1400889231d5e18d40ff8e09113a228c4348a070fe233c44258829096e16ec030805b023e0ab40bc8cf5045e179a008c19711fe25a435c85d100be024c1e8864709da123c0088015061e10241e1831f15ee0ea2008c28512a602fc47587410e5e227444d87f11096141c6958c790f4600444f181a10391065e47f84d3032d017e0bb81fd1266053c24b8577000223fc4a984d311a6244402f82870bbd07f60bb81fb91fe234c042808d16aa1cb20fcc0851b0907ce1cc8cba82bb05740dc41f194b60ad20f7ccd1015d079e2df81e683d7354c3d8824c83cf227442588a310ee226c0348d7103ea0aaa0bac5b90d2205d2043c9fd1772021a0bac1750bc5078e142836081bb1a446b285e2807f00fc06e41e18c5210320edc92f0b7224aa0ecccb702e5075e067815702e507561aa822706a5074e62c87f701c106ce1c0897680431ea4010855f0365021e24a808683a3055c01940898ad2022457841b7824a06da098c1310a4e29f20e0c12702f603de0e080cf1dc903b609080f701da072c26641cf93ee179a0e5c17b189a05ca0ddc33f000905a60b481ba816f02dc01441c5824e1a220e0c0c9030230040b74181825a175c34141438b92050c0e38e85015d013e0c081af009d008e09e80231bba07020c5c5d10d9a07120a1c1210286062c0db41c993fa0a6c5c28974838f098409241c5827a1a0a0e0c1ad024a06fe09e81bb82aa02ba0dcc0c902f506de0b78172815b294c2478653015906d612f826d01a906ce12c8452835b05040a58028834f3fac4c641a38c7a0b420ccc0c9072e05ba0c9c23104f60d1a0aec36b1959030615d82bf031a00d204dc0c10b921c8c31e8c57012a1b042fb8187036a014404d859d0e020f8461c411d9d3600cc347815d023902ee32185c90d8a06c413e85430e0202ec2fb410784fe041a0c5c5cf16e9050e2e683990bed042e32a818d14a6042c2ff411d82de0c22080c1010df104361f686930285037e0df817281371b540288467018218f44f3821a81230434469407d8e46026c3ba407b80f6037c410809080f701f403d86a1023905f63178332819728dc06540a1861e0f1400a848f07ca09fc050824102fa1c04800822b1e45061609d814b0b5501a638580688047008c34d400589fa00120bdc51d127905ce28c893c82df3fec49e416ba09624f20b4c41d1279058e29c893c82b714ec49e40c9819224f2067c0cf1279055e2b8893c82ab15b449e414b8a6e24f20a0c535127904fe299893c827b108449e412d884624f2093c41b1279049677e893c8243129449e411f887206ea024c62b0091028e0518176808301040bb41198c1e05da086c4dd02ed03ee179817681f3137c20140f588920d6a079c027158d03a6394817681cf191c12240df89ce12e206bc6410441031e361838a818b19040f140b185a602c204ac6c1012903062e48162817f3b7c0bb40bb86ca0f1a057c517127902ae28d893c814b147c49e400380060dea04fc0031889023e0018f7480ab000c636403d80063baa01ac00305c1009600182de8037000c3c1400980061c92000c0030036009402a8009006a259400081fb127a25244a9895b1266028c04f8ac90cc200540d9403580062594000893d1dc21ca444e88a3113622944348a0710321e6c43b8a5b10c625244a9838d12b624cc0ac88eb09ae36442ae800d1b7a32141dd8d9e80130154004802500361aec33380350bae0fe4341840b06d605dc01e8001127a254c4ad80a30c52023c04f866107e900f6000893d12a60e344ad849d1e562b2201ac00300aa0024012801b0d76256c01e80a512ca000449e86671dc21cb444e88a510d2206418a886305c6045c01a80ab1292254c1c687410b1616dc24e84ff0a02179409880ba8157000449e8667011d029600d802500aa256c052800312ca1cb444d8a5b000224f400d802500aa256c00486bb0146198400a84e7017e02bc34185d9200202aa057c661015e110413340bf8e2e3444341839b015f10942328d0c8157139c00a8001127a1324265839b0a8a03d4057808101e500f6000893d0036009402a895b007a05dc05580b501473f8c05140ab804a006c02a895b014b05dc04fc001127a12744a9838d11a62b94564403d80062594000893d12b6199c770803d011f1ca444d8a5b0aba1274453879f114621dc3cd889d10d225244a988eb0a4e14946c88d7f0b6e0eec4b9803f1b3e366c0868229110900f67708729113a21a445288631136296c45188770f362064000893d12b625244a9838d11d6162c2db849d1b2227ac6bf8f590b1204c427f8501077600f42168d9e80df000c4b2891112a63074475405580121aec03781170ba23654062872300aa018c6688649036a369a02ac003001201bc6ca86bb022e03142e88723004a) (ReplayFast.packedGroup 6 0x10602a8949008e01044698911029e127420b405d892e0c4a020c0031292256c023800112c216fc0a782d30082063432a81df00fe01e471d85fb12660a0c1bb8497093101064ad80471222053c0518003016a24cc24b804080b33ce40014053856a079a023c00312d2011c02a87bf1faa2d4a023c95b122225a44a985b70c521cac44e88a3113621a44fe8a5b17da25fc00c854b1ee21a947ea80531266400c76e8293008d014e0018121027e0284096812706ea3aec34c854f18c61be2028c17d1245013e4f09050808f18a42db887715b60a542ac8509066e017c0d980bc8073000c26f80a68063000c0c4817f0a7a02da017c2a3000500960eb81bf0065000e0018176803b1c8c03e838f0ee10046360877f01b6123c02386090869000e00188ff002200743608723012a01440cd83ad0e5a226c52d8983029e0a1416483250ef2152c5da401d800623fc000872d029e258400e895a804720845e28028803b22741428580800725a40bb811f000500668128d808007000c0bb40138c7a07bc2a140038022004c31e85c901860074001801902ae033c011802503ae029409f807280470044003872d113a281c011852103d9008e06781570c7a17240eb80ab0e2604941b8847f03d21a54027806e8033000c31e8f230046009400c813f029606b401c88210062034401940258c7a1c4c0928121153601b200cc02300323c8c31e85c9005e00cc04f802500a6033402c809d019206e407680630e2a1a4a02cc173015e03240a8405383621d72017c63d0b9212240aa805d02e6338c06481910051008e791863d0b92123c017807b004500be38980c70195008e2478f230c7a17240118017018a11fc0668191005203240dc805902e5008e0038f23004600cc05d80530d2a208434f815c80473b640aa8169035e06da001c63d0b92008c001802d02ae033c017806d03ae0294039c14b034d01b60e3806c805f04e40678157005e18f424784ed01ae06142d58e9b104205040d680730166109c05280a90249000e011863d1e46000c01c80310066032c04f814b035a2084068c27b0dfe168438040cb8e261a3c092409f9e46172431e80330072017404e80c90372018c66887150a8615bc0688308813b18f42e4882101aa06d42ce827b04b61c541918300806318f42e4803109120554036805d00f706440d640738476064a036c5c90e26163a02ec5c902e602bc06481a680733c8c31e81c7007200cc0d880bb05a22084668814b037100e631e848902aa00e408381ac807318f40a1817301922082001cf23004618f42e4848f09da035c00180390e2611fc0c880cd035a00a40c281b900b3055421340398b92031c01c400389da123c31e830f002a0f142048033036202ec13e85f5000500e631e85c90196047200ec96911fe004c30080c300222444812801d061a01b45f6897f170a0a1c512803905720d4c13984631b8e3ba43ea805d11a61cb444e87f105da2d8402c812280bb16140498023026a074c499402399c6048409f84e30b7a132462b850500e60972009c17712d223fc03d801312b624cc28689608027256c06180110d2a034c01185cb1a7a00cc07f807b0b0a24cc801872d14c22274451889b114a281c41489fd13061f2c70187af0f2a1ed442a88370f46004c4918fe30c5e0e0c24183d906f23e22009c0c300221a54011809f07a224cc2c281bd00ba004c46981ed0fea027421c853080bb123c02e40d392d205dc03d88ff12662444812872d061a01b444e8bed12fe1fc4403831080f705dc4b480c3002201ec396889b13fa04fc090800914ca20bc2a5850502e607cc0db407b8186004403d85850e5a23fc453879f113627f44518829113a1fc44ad89231222409400e8fe3066e2e1415c862f1b162ab40e183dc819b0a044328c54813f023404f40c3810e05da008c1770022254a050c121027e02ba01dc1630d2e0702008c03b002223fc4ad85b7159202840a7403b8022256c2db862912d223fc39588a3113621dc4fe8e2501a6199c314872b113a1fc443488ff007616dc314872b113627f4451887705de38945c280c2807716dc314828902e236646a082a713aa1794071803a818718a4395889b130622742db80cd13f60a14061884a81a7256c4b4872b113627f44518877113a3f542e98b410eb204445ca80cc817b1c3414a85591a1e1e544ba8bb710661e2420883628023004447f814f0002134c24e81e2814337e444e401192d200444a94057827e04840ec85aa80230044043401f8662312a008c8ff032e015c008801f124618d4395889d113627f44c1860103022e1404685b917763ba200fc0a103f500764889025050e0c34036897f17da289401c82b902060d4c12784630fd209dc00e801f1ace323405e405792a6065c02b80879ee2034a037c5d10d721a14323848f010e1c040b08e7a80af004409f812111fe02fc47587410e5601bc44e818b01f633dc0e7870b09a60c2c1bb8275022e015c5df84cf019203f42cc8172831702fc395889b13fa260c47f806f113a004409f868d022e134c0c0c08d050a2994268866c822f1ae40c581811b2a045c0e881b6832f047c4b4417994b627f424e855f1b6228842ac82590d69047e396889b13fa03de0468d808143137c24781210c920054050840907364192075c335067603aa043c48f0c8e)) (q (ReplayFast.packedGroup 6 0xec02d806500e23d4401e40118242001c0048033008201ac01d805b00ca00a4181805902b638aa004c007001200040088961006e1dfc0a4857700261c444ad900300ae16fc0284037800e00cc00880370012011c4ad80950c7a14ac03d8d4d0d3e01dc03340478012053c24e89490a9a001c0198011006e23ac00089610c6216fc0d287310936228c44d819f124621dc52d86a90d56011c305808b0f7201541dd809880af13b4247808108fe20840328057027601d42d980ef00bd00be01781ea800704340014081815a000a03fc10b000501f6060800280f7026c00140798f7e000a03bc0790005010e021800280eb0a640014073848e000a038c3ed000501be2f4800280d7053400140679f76000a01ec03d000501966ec800280c7376c001405f977a000a02cc0770005015e0388002809f0afc001404d8576000a019c2970005009618c8002803b0c6c001401b831e000a00cc187000500560c680028023001c0048001029e1d4c0088577002601ac499895312c2256c3148ac903ce07c444d401380060524389877f052e01d483a8f1313920f2c6728fb70ed6286a008c003000e0024000814f052e254c4b084d312921cb42a6849d113a228c44d88a5109607d4434881910ee296c43182911afe3644045813101020eb4005895b0e461b042958013009a192400882070c36056470d87170171004e2a6895311d602fc0af81750c8e248c6598c3d1311004600180750d820a5c05a81e51c7a04143248e371bb2150c761801d039a1c02005c629055500260cb80030022002c00380250012172431e801313ce0052004c003000e0a5c005803711d6256c31880d9114621dc0018969052e00dc7f68009006500460cb8003000e0a5c00580370022013c00c85c90c7a017403740198006001c14b800b006e23ac00889230c761cc444d89fd114621dc027801b12d202347f687590b961a9400c401588da013c0d6812508be00540cc81ca809f000c34a8821063603240388299177900ce0018033024a2cf201bc00305a6063403f80588027194c2e4805d002600860d680148023000c00d80b1052e008434a85cb0066016c0088019024a386c0fb8ee48043000c00d865301620a5c00987170b9a173c08d816f01e6401c41d8e7f1bb21d9407a80de8027000c329847f13ce376401480c900e20a6441d400b80ae254c0098969017e013c046811f005e23ac561889b13fa260c0ce8933114e1e7c44e8a0710d2024c070802102322bac01b8381001500862c280070a4200544b08abb02ea008202bc953002623ac561889b13fa25a402780f70049013e4a9801311d62b0c44d89fd0a050096001813f024241d200ac003052e016c0198024802725a408f8003000e0a5c4a9896900261614257804112662584269801512463abc31a8729113a226c43489fd15761784348900300ce0394010401592d20054187808d12b60eb40f0401392d2013c4918635011a004a027c003016a0194499404180060a5c0a6805b006606b4012c12502f6009409381128067000c02d821107e617646ec8697038900ae0808002802b000c3248bcb00662efc00a401d80061124223808e80331a0c34281a9024e04f40158f3c80273dc45a240118ca62e42003c011000e053c24e80410026172439186c1012a18f40cd82af10061f5c00e81448023001c00980410e5a226c52d85c90e46053c3608bf9075a3644008894880272444003828d0002134c0a98360800f25a403d800300820064003863d00ba25a4488804f08da1cb4092889b182627f44c1854b12fe0abc352819b1ee206b4009404f80060104031863d00ba338c090802900ee056c266839900ae03b414c400780320104003893312d22444300828d0e5a022476e8c13113a226c2b389fd1306017c69f8c2905da171c4b14019808224444b4895300e6248c31a801912661cac44d898313fa1804146813700bd0066488896912a601cc49186350e56226c4fe807d0032000c4888953124618d4090813f20ea013a03ec07d12d101ce4b4902513e625a44a989110082180403990030e5a226c4fe8983051a332402f407d9ee22fb2039c911008201cc018803880f740944f9404f809e234a039c9691ee2304a00ec77f003901be00d83f703b901b60cd83ad0345018e31e805d0d720a0462a8aa118de36a42b0854280bf0a34075405d800617244f3405782d6072a00ac003091e13b405882d3002a0654204844f0d4500ce001848f0c8e13b41698015061e39e407383c30066386c11540398006123c32384df07ca3c2c090813f079e00e483a84c501f2060c01a8057073600f46ea81570476156a019cf231e1a00ca018c003091e191c26f83e51e1612bc090813f00ae13241e7803902ae121c01880f9035e3c8c0b2827f046e0352024c72f113a226c425898314b603c2023c003073e01d42738cb5099e05b40948109053101064ad804111d6011c00089610b7e24440a7849d1c3901064ad8047000225842df89110082164c146804880ab24cc02e872e8093234c16d814e8083000c4ad8047000225842df814f05a60104058818d0caa077c491807f00f20b044e78933081e017a020c04112b6011c488814f12a60a3402a80491245017e24b8c5f1461015600182d30efe123c33084ed061e0054288840906ca06541d1857f0ad5) (q (ReplayFast.packedGroup 5 0x53c4ad86310c5e23ac491800d002a24cc002804f001e3744291869312920e8c0a4877f091e010a007c00b029e125c0018007002a00cc0028de7009d002e001800112b625a431888eb00f23f5404689f4800b00043138007004a00740114003828e00060048007001e053c000872311a61cbc44d8a5b164205244a44001801e00040018933001e1cbc44d8a5b12c2053c24b805312b5000e0058007003e003400180650742256c00788eb034a002400b89610b7e234c0a7849d010a0bec68a8923075a194c7ed4003800e002c0078009006a00440a7803300fa00f402c8019000a000c0dd8044800b053c019830106060854022802d0009007e000800f92d2047c005800f003e002446989330e5e226c4b489fd011a1d64352863d00ba260c0038133010a1fec0d682cf14161c4c0eb806c803f0024469872f1136260c4fe895b12d2002c0468ab112c201e401b88ea801f002c009895b12d2002c0048007001a00d400f895b000e003447581a50012172c34a800f166e01bc0488167005601ca00fc9610f1a3fb200dc6a50336012a009c009000e00cc31e800d19c6017401a8065005201640264011804e006c031400d802a195403f811510420164033400b8012234c0058933000e0034000872f1136296c4b0814f092e363c0f38b2112b615dc4a4400d92a6002c499872d113a21a400689611576004447581750026007c3d44013802625a4396889b13fa00344b086ad011a1d6200fc00b12661cb4453879f113a281c04680e080271cb444d89fd170a25a2008c969001624cc00488d30e5a226c4fe800d12c2007c4a9889d10d22aec26988a70f3e22943e5800705c606f40468a250eb6037400887b50fd21ea409781d4802304ac0878097005d0036333872d113625a40038011002605e400589330e5a227450389530022001c009800d092e25a444d89fd0aae199c52d88a310ee20642db8e2505de1e544b98833000e0b8c4f9803f1b09004e01080250066016c2e180208023002c499895300c203a2005c00911a6001c0058011002615dc19489488027065c008c00b0022258400488d3029e25a4394889b13fa260c52d8b85002623ac01d808d007222bc042819d1c02289449186af05220ebc4bb403b829e021a009c00911a6002c00887291136296c4c1814f12d218044b081bd011a04cc45780851c020b3c01886af051e0a4449183af0355002e008896112b6004c4a9800911a612740428ac90092228c44d828f00d20a4443b8a5b0106002a009c011029e327c4b440118012234c000896900221cac01d889a8023001c00880128077296c0fc4037834a35b2009c0330242) (ReplayFast.packedGroup 2 0x5dc0038001000615dc4a48009029e0c5c46940018012000c005896911a60004313808d00260012005c969011a27cc0438003000202fc4a98635124602344b4800911a6189c0188005a0061cb4042889b13fa260c52d875900360b3a001c0010012001c01980030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h43 h44 h56 h58 h59 h61 h62 h64 h91 h107 h120 h122 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3577,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1032,Z1847,Z2594⟩,⟨⟨Z474,Z3811,Z474,Z474⟩,(R (R Z1210 u72 72) u96 96),(R (R Z2034 u8 8) u56 56),Z2745⟩,⟨⟨(R u7 Z688 7),Z4062,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1476 u125 125),(R Z2299 u61 61),(R u120 Z2908 120)⟩,⟨Z875,Z1701,(R Z2433 u107 107),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3642,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),Z1892,Z2644⟩,⟨⟨Z562,Z3861,Z562,Z562⟩,(R Z1263 u91 91),(R u57 (R u43 Z2080 43) 57),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z729 71),Z4110,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1531 u96 96) u126 126),Z2329,(R u121 Z3027 121)⟩,⟨(R u27 Z903 27),Z1736,Z2475,Z3341⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3713,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2676⟩,⟨⟨Z609,Z4018,Z609,Z609⟩,(R Z1321 u122 122),Z2158,(R u120 Z2837 120)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4140,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R (R Z1581 u91 91) u96 96),(R Z2376 u126 126),Z3096⟩,⟨Z957,Z1773,(R u57 Z2502 57),Z3413⟩⟩,⟨⟨⟨Z440,Z3760,Z440,Z440⟩,(R u71 Z1146 71),(R u7 Z1977 7),(R u120 Z2692 120)⟩,⟨⟨(R u6 Z648 6),Z4040,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1426 u91 91) u96 96),Z2261,(R u120 Z2889 120)⟩,⟨⟨(R u65 Z835 65),(R (R Z4160 u62 62) u126 126),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1656 1),(R u43 Z2395 43),Z3243⟩,⟨Z990,Z1826,(R Z2562 u58 58),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3593,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1039,Z1851,(R Z2616 u59 59)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3824,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R u57 Z1225 57),(R u120 Z2045 120),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z700 7),Z4083,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1480 u125 125),Z2306,(R u57 Z2926 57)⟩,⟨Z882,Z1710,(R (R Z2456 u44 44) u64 64),Z3319⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3656,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1073 6),(R Z1902 u69 69),Z2649⟩,⟨⟨Z569,Z3866,Z569,Z569⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2100 121),Z2818⟩,⟨⟨Z739,Z4115,Z739,Z739⟩,(R u32 Z1537 32),Z2334,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u27 Z916 27),(R Z1744 u66 66),Z2482,Z3372⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3721,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1113 7),(R u70 Z1946 70),(R u120 Z2680 120)⟩,⟨⟨Z616,Z4024,Z616,Z616⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R Z2166 u122 122),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z798 1),(R (R Z4145 u62 62) u126 126),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1586 u91 91),(R Z2381 u126 126),(R Z3100 u122 122)⟩,⟨(R Z975 u28 28),(R (R Z1794 u67 67) u107 107),(R u121 Z2516 121),Z3434⟩⟩,⟨⟨⟨Z451,Z3776,Z451,Z451⟩,(R u71 Z1153 71),(R u71 Z1993 71),Z2703⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),Z2265,(R u120 Z2893 120)⟩,⟨⟨Z847,(R (R Z4167 u62 62) u126 126),Z847,Z847⟩,(R u65 Z1676 65),(R u43 Z2401 43),Z3254⟩,⟨Z995,Z1830,Z2570,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3615,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1048,(R Z1876 u5 5),Z2623⟩,⟨⟨(R (R (R Z526 u67 67) u91 91) u107 107),Z3837,(R (R (R Z526 u67 67) u91 91) u107 107),(R (R (R Z526 u67 67) u91 91) u107 107)⟩,(R u57 (R u27 Z1232 27) 57),(R Z2059 u72 72),Z2760⟩,⟨⟨(R u7 Z706 7),(R (R Z4088 u62 62) u126 126),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1487,Z2315,(R u121 Z2936 121)⟩,⟨(R Z892 u66 66),Z1721,Z2463,Z3325⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3666,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),(R u6 Z1915 6),Z2656⟩,⟨⟨Z576,Z3881,Z576,Z576⟩,Z1298,Z2117,Z2823⟩,⟨⟨(R u32 Z755 32),Z4120,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1543 32),(R Z2353 u62 62),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z931,Z1749,Z2486,Z3378⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3735,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1122 7),(R u70 Z1951 70),(R u120 Z2684 120)⟩,⟨⟨Z625,Z4029,Z625,Z625⟩,(R (R u27 Z1348 27) u59 59),(R u43 Z2183 43),Z2846⟩,⟨⟨Z814,Z4150,Z814,Z814⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2386,(R Z3104 u122 122)⟩,⟨Z980,Z1799,(R u121 Z2525 121),Z3445⟩⟩,⟨⟨⟨Z459,Z3784,Z459,Z459⟩,Z1163,(R u71 Z2000 71),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z670 70),Z4051,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1456,Z2269,(R u120 Z2899 120)⟩,⟨Z854,(R u65 Z1684 65),Z2412,(R Z3258 u125 125)⟩,⟨Z1000,Z1837,Z2580,Z3564⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3627,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),Z1884,Z2639⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3854,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u121 Z1251 121),(R u57 Z2072 57),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z721 71),Z4105,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,(R Z2325 u125 125),(R u121 Z2943 121)⟩,⟨(R Z897 u66 66),Z1727,Z2468,Z3333⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3707,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),(R u6 Z1923 6),Z2663⟩,⟨⟨Z580,Z3885,Z580,Z580⟩,(R Z1317 u122 122),(R (R Z2143 u44 44) u58 58),(R u120 Z2833 120)⟩,⟨⟨Z772,Z4134,Z772,Z772⟩,(R u27 Z1552 27),Z2360,Z3086⟩,⟨(R (R Z949 u67 67) u91 91),(R u43 Z1757 43),(R u57 Z2493 57),Z3385⟩⟩,⟨⟨⟨Z424,Z3756,Z424,Z424⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2688⟩,⟨⟨(R u6 Z638 6),Z4034,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,(R (R (R u43 Z2193 43) u44 44) u59 59),Z2858⟩,⟨⟨(R u65 Z828 65),Z4155,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1640,Z2390,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z985,(R Z1820 u44 44),(R u121 Z2532 121),Z3488⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3791,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1190,Z2005,Z2733⟩,⟨⟨(R u70 Z677 70),Z4057,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1465,(R Z2273 u107 107),(R u120 Z2904 120)⟩,⟨Z863,Z1695,Z2424,(R Z3263 u125 125)⟩,⟨Z1004,Z1841,(R Z2589 u122 122),Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,Z1848,Z2601⟩,⟨⟨(R u43 Z481 43),Z3813,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1216,(R (R Z2035 u8 8) u56 56),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z694 7),Z4078,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1477 u125 125),(R Z2302 u61 61),(R u120 Z2909 120)⟩,⟨Z876,Z1704,(R Z2434 u107 107),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3652,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1065 6),Z1895,Z2645⟩,⟨⟨Z566,Z3862,Z566,Z566⟩,Z1269,(R u57 Z2081 57),(R Z2804 u126 126)⟩,⟨⟨(R u71 Z730 71),(R (R Z4111 u62 62) u126 126),(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1533 u96 96) u126 126),Z2330,(R u121 Z3036 121)⟩,⟨Z905,(R Z1741 u66 66),Z2476,Z3351⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3716,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2677⟩,⟨⟨Z610,Z4020,Z610,Z610⟩,(R u27 Z1334 27),Z2161,(R u120 Z2838 120)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4141,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R (R Z1582 u91 91) u96 96),(R Z2378 u126 126),Z3097⟩,⟨Z963,Z1775,(R u57 Z2503 57),Z3417⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3762,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2693⟩,⟨⟨(R u6 Z650 6),Z4041,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,Z2262,(R u120 Z2890 120)⟩,⟨⟨(R u65 Z837 65),Z4161,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1661,Z2396,Z3244⟩,⟨Z992,Z1827,(R Z2563 u58 58),Z3512⟩⟩⟩,⟨⟨⟨⟨Z141,Z3602,Z141,Z141⟩,Z1041,Z1852,(R Z2618 u59 59)⟩,⟨⟨Z501,Z3830,Z501,Z501⟩,(R u57 Z1226 57),(R u120 Z2049 120),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z701 7),Z4084,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2307,(R u57 Z2927 57)⟩,⟨Z884,(R Z1715 u2 2),(R (R Z2458 u44 44) u64 64),Z3320⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3658,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1074 6),Z1905,Z2650⟩,⟨⟨Z570,Z3868,Z570,Z570⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2107 121),Z2819⟩,⟨⟨(R u32 Z745 32),Z4116,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1538 32),Z2336,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨(R Z921 u3 3),(R Z1745 u66 66),Z2483,Z3373⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3722,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R u70 Z1947 70),Z2681⟩,⟨⟨Z618,Z4025,Z618,Z618⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R Z2167 u122 122),Z2843⟩,⟨⟨(R u1 Z800 1),Z4146,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1589 32),Z2382,(R Z3101 u122 122)⟩,⟨(R Z976 u28 28),(R (R Z1796 u67 67) u107 107),(R u121 Z2519 121),Z3437⟩⟩,⟨⟨⟨Z453,Z3778,Z453,Z453⟩,(R u71 Z1155 71),(R u71 Z1994 71),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z664 70),(R (R Z4046 u62 62) u126 126),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1452 u61 61),Z2266,(R u120 Z2894 120)⟩,⟨Z849,(R u65 Z1679 65),Z2406,Z3255⟩,⟨Z997,Z1832,Z2573,Z3548⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3616,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1880,Z2624⟩,⟨⟨Z527,Z3839,Z527,Z527⟩,(R u57 Z1234 57),Z2064,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z714 71),Z4089,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),Z2317,(R u121 Z2937 121)⟩,⟨(R Z894 u66 66),Z1722,Z2464,Z3327⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3670,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1089 70),(R u6 Z1918 6),Z2657⟩,⟨⟨Z577,Z3882,Z577,Z577⟩,Z1306,(R (R Z2138 u44 44) u58 58),Z2824⟩,⟨⟨(R u32 Z758 32),(R (R Z4121 u62 62) u126 126),(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1544 32),Z2356,Z3083⟩,⟨Z937,(R u43 Z1751 43),Z2487,Z3380⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3737,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1126 7),Z1952,(R u120 Z2685 120)⟩,⟨⟨(R Z627 u69 69),(R (R Z4030 u62 62) u126 126),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,(R u43 Z2185 43),Z2847⟩,⟨⟨(R u65 Z821 65),(R (R Z4151 u62 62) u126 126),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u43 Z2387 43),Z3211⟩,⟨Z981,Z1800,(R u121 Z2528 121),Z3446⟩⟩,⟨⟨⟨Z460,Z3786,Z460,Z460⟩,(R u32 Z1168 32),(R u71 Z2002 71),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z673 70),Z4052,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1457,(R Z2270 u107 107),(R u120 Z2900 120)⟩,⟨Z856,(R u65 Z1685 65),Z2416,(R Z3259 u125 125)⟩,⟨Z1001,Z1838,Z2583,Z3566⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3632,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1056 u69 69),Z1886,Z2641⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3858,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1252 121),(R u57 Z2074 57),Z2785⟩,⟨⟨(R u71 Z723 71),Z4106,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,(R Z2326 u125 125),(R u121 Z2944 121)⟩,⟨Z898,Z1730,Z2469,Z3335⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3708,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R u6 Z1924 6),Z2667⟩,⟨⟨(R Z601 u5 5),Z3886,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1318 u122 122),Z2147,(R u120 Z2834 120)⟩,⟨⟨Z778,Z4137,Z778,Z778⟩,(R u27 Z1553 27),Z2362,Z3087⟩,⟨(R (R Z950 u67 67) u91 91),(R u43 Z1760 43),(R u57 Z2496 57),Z3386⟩⟩,⟨⟨⟨Z431,Z3757,Z431,Z431⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2689⟩,⟨⟨(R u6 Z641 6),Z4036,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1422 u91 91) u96 96),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z830 65),(R (R Z4156 u62 62) u126 126),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1644 1),Z2392,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z986,(R Z1823 u44 44),Z2537,Z3491⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3792,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u120 Z1193 120),Z2011,Z2736⟩,⟨⟨(R u70 Z679 70),Z4058,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1466,(R Z2274 u107 107),(R u120 Z2905 120)⟩,⟨(R Z866 u2 2),Z1696,(R Z2429 u107 107),(R u120 Z3295 120)⟩,⟨Z1011,Z1842,(R Z2591 u122 122),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3579,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1035,Z1849,Z2610⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3817,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u57 (R u27 Z1220 27) 57),(R u120 Z2040 120),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z695 7),Z4079,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1478 u125 125),Z2303,(R u120 Z2910 120)⟩,⟨Z878,Z1705,Z2435,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3653,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),(R Z1900 u69 69),Z2646⟩,⟨⟨Z567,Z3863,Z567,Z567⟩,Z1286,(R u121 Z2096 121),Z2806⟩,⟨⟨(R u71 Z732 71),Z4112,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1534,Z2331,(R (R Z3050 u91 91) u107 107)⟩,⟨(R u27 Z907 27),(R Z1742 u66 66),Z2479,Z3352⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3718,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R u70 Z1941 70),(R u120 Z2678 120)⟩,⟨⟨Z612,Z4021,Z612,Z612⟩,(R u27 Z1336 27),(R Z2164 u122 122),(R u120 Z2839 120)⟩,⟨⟨Z792,Z4142,Z792,Z792⟩,(R (R Z1583 u91 91) u96 96),(R Z2379 u126 126),Z3098⟩,⟨Z964,Z1778,(R u57 Z2505 57),Z3432⟩⟩,⟨⟨⟨Z448,Z3763,Z448,Z448⟩,(R u71 Z1150 71),(R u71 Z1988 71),Z2697⟩,⟨⟨(R u6 Z651 6),Z4042,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1449,Z2263,(R u120 Z2891 120)⟩,⟨⟨Z840,(R (R Z4165 u62 62) u126 126),Z840,Z840⟩,(R u65 Z1670 65),Z2398,Z3245⟩,⟨Z993,Z1828,(R Z2565 u58 58),Z3515⟩⟩⟩,⟨⟨⟨⟨Z161,Z3613,Z161,Z161⟩,Z1043,(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨(R (R (R Z524 u67 67) u91 91) u107 107),Z3833,(R (R (R Z524 u67 67) u91 91) u107 107),(R (R (R Z524 u67 67) u91 91) u107 107)⟩,(R u57 (R u27 Z1229 27) 57),(R u120 Z2051 120),Z2753⟩,⟨⟨(R u7 Z703 7),Z4085,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),Z2309,(R u57 Z2928 57)⟩,⟨Z886,(R Z1716 u2 2),(R (R Z2460 u44 44) u64 64),Z3321⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u6 Z1909 6),Z2651⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,Z1296,(R u121 Z2109 121),Z2820⟩,⟨⟨(R u32 Z749 32),Z4117,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 (R u27 Z1540 27) 32),Z2340,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z925,Z1746,Z2484,Z3375⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3724,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1118 7),(R u70 Z1949 70),Z2682⟩,⟨⟨Z619,Z4026,Z619,Z619⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R Z2168 u122 122),Z2844⟩,⟨⟨(R u1 Z804 1),Z4147,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1595 32),(R u43 Z2383 43),(R Z3102 u122 122)⟩,⟨Z978,(R (R Z1797 u67 67) u107 107),(R u121 Z2522 121),Z3439⟩⟩,⟨⟨⟨Z454,Z3780,Z454,Z454⟩,(R u71 Z1156 71),(R u71 Z1997 71),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z667 70),Z4047,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1454 u61 61),Z2267,(R u120 Z2896 120)⟩,⟨Z850,(R u65 Z1681 65),Z2410,Z3256⟩,⟨Z998,Z1834,Z2577,Z3550⟩⟩⟩,⟨⟨⟨⟨Z187,Z3619,Z187,Z187⟩,(R Z1053 u69 69),Z1881,Z2625⟩,⟨⟨Z528,Z3840,Z528,Z528⟩,(R u57 Z1235 57),(R u57 (R u43 Z2067 43) 57),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z717 71),Z4102,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),Z2320,(R u121 Z2938 121)⟩,⟨(R Z895 u66 66),Z1724,Z2466,Z3328⟩⟩,⟨⟨⟨Z368,Z3689,Z368,Z368⟩,(R u70 Z1091 70),(R u6 Z1920 6),Z2661⟩,⟨⟨Z578,Z3883,Z578,Z578⟩,Z1307,(R (R Z2140 u44 44) u58 58),(R Z2829 u56 56)⟩,⟨⟨(R Z761 u8 8),Z4122,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u27 Z1547 27),Z2357,Z3084⟩,⟨(R (R Z945 u67 67) u91 91),Z1752,Z2488,Z3382⟩⟩,⟨⟨⟨Z417,Z3746,Z417,Z417⟩,(R u7 Z1127 7),Z1958,(R u120 Z2686 120)⟩,⟨⟨(R Z628 u69 69),Z4031,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,(R u43 Z2188 43),Z2849⟩,⟨⟨(R u65 Z824 65),Z4152,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u43 Z2388 43),Z3231⟩,⟨Z982,Z1803,(R u121 Z2529 121),Z3469⟩⟩,⟨⟨⟨Z463,Z3787,Z463,Z463⟩,(R u32 Z1174 32),(R u71 Z2003 71),Z2729⟩,⟨⟨(R u70 Z674 70),Z4055,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1460,(R Z2271 u107 107),(R u120 Z2902 120)⟩,⟨Z858,Z1687,Z2418,(R Z3260 u125 125)⟩,⟨Z1002,Z1839,Z2586,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3633,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,Z1889,Z2642⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3859,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u121 Z1260 121),(R u57 (R u43 Z2076 43) 57),Z2786⟩,⟨⟨(R u71 Z726 71),Z4107,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1529 u96 96) u126 126),(R Z2327 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨(R u27 Z900 27),Z1731,Z2472,Z3337⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3710,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1099 70),(R u6 Z1925 6),(R u120 Z2674 120)⟩,⟨⟨(R Z602 u5 5),Z4015,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1319 u122 122),Z2154,(R u120 Z2835 120)⟩,⟨⟨(R (R Z786 u72 72) u96 96),(R (R Z4138 u62 62) u126 126),(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1575,Z2366,Z3088⟩,⟨Z951,(R u43 Z1763 43),(R u57 Z2497 57),Z3388⟩⟩,⟨⟨⟨Z434,Z3758,Z434,Z434⟩,(R u71 Z1142 71),(R u7 Z1968 7),(R u120 Z2690 120)⟩,⟨⟨(R u6 Z642 6),Z4037,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1423 u91 91) u96 96),(R (R (R u43 Z2195 43) u44 44) u59 59),(R u120 Z2887 120)⟩,⟨⟨(R u65 Z832 65),Z4157,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1647 1),(R u43 Z2393 43),(R (R Z3236 u59 59) u64 64)⟩,⟨Z988,(R Z1824 u44 44),Z2541,Z3495⟩⟩,⟨⟨⟨(R Z471 u66 66),Z3803,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u120 Z1196 120),Z2016,Z2738⟩,⟨⟨Z682,Z4060,Z682,Z682⟩,Z1468,Z2276,(R u120 Z2906 120)⟩,⟨Z872,Z1698,(R Z2430 u107 107),Z3296⟩,⟨(R Z1025 u5 5),Z1843,(R Z2592 u122 122),Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z3591,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1037,Z1850,(R Z2615 u59 59)⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3823,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u57 Z1223 57),(R u120 Z2043 120),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z697 7),Z4082,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1479 u125 125),Z2304,(R u120 Z2911 120)⟩,⟨Z880,Z1707,Z2437,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3654,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R Z1901 u69 69),Z2647⟩,⟨⟨Z568,Z3864,Z568,Z568⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2098 121),Z2817⟩,⟨⟨Z735,Z4114,Z735,Z735⟩,(R u32 (R u27 Z1535 27) 32),Z2333,Z3052⟩,⟨(R u27 Z913 27),(R Z1743 u66 66),Z2480,Z3353⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3719,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,(R u70 Z1944 70),(R u120 Z2679 120)⟩,⟨⟨Z613,Z4023,Z613,Z613⟩,(R u27 Z1339 27),Z2165,(R u120 Z2840 120)⟩,⟨⟨(R u1 Z795 1),Z4144,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1585 u91 91) u96 96),(R Z2380 u126 126),(R Z3099 u122 122)⟩,⟨(R Z973 u28 28),Z1784,(R u57 Z2506 57),Z3433⟩⟩,⟨⟨⟨Z450,Z3775,Z450,Z450⟩,(R u71 Z1152 71),(R u71 Z1991 71),Z2700⟩,⟨⟨(R u6 Z653 6),Z4043,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),Z2264,(R u120 Z2892 120)⟩,⟨⟨Z845,Z4166,Z845,Z845⟩,(R u65 Z1673 65),(R u43 Z2399 43),Z3247⟩,⟨Z994,Z1829,(R Z2567 u58 58),Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3614,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1045,(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R (R (R Z525 u67 67) u91 91) u107 107),Z3835,(R (R (R Z525 u67 67) u91 91) u107 107),(R (R (R Z525 u67 67) u91 91) u107 107)⟩,(R u57 (R u27 Z1231 27) 57),(R u120 Z2054 120),Z2759⟩,⟨⟨(R u7 Z704 7),Z4087,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1483 32),Z2311,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z889,Z1720,(R (R Z2461 u44 44) u64 64),Z3323⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3665,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u6 Z1912 6),Z2655⟩,⟨⟨Z575,Z3880,Z575,Z575⟩,Z1297,(R Z2112 u107 107),Z2821⟩,⟨⟨(R u32 Z751 32),Z4118,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 (R u27 Z1541 27) 32),Z2342,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z928,(R u43 Z1748 43),Z2485,Z3376⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3733,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1120 7),(R u70 Z1950 70),Z2683⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R Z2169 u122 122),Z2845⟩,⟨⟨(R u1 Z806 1),Z4148,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1601 32),Z2385,Z3103⟩,⟨Z979,(R (R Z1798 u67 67) u107 107),(R u121 Z2523 121),Z3443⟩⟩,⟨⟨⟨Z457,Z3783,Z457,Z457⟩,Z1158,(R u71 Z1999 71),Z2723⟩,⟨⟨(R u70 Z668 70),Z4049,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1455,Z2268,(R u120 Z2897 120)⟩,⟨Z852,(R u65 Z1682 65),Z2411,Z3257⟩,⟨Z999,Z1836,Z2579,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3620,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),Z1883,Z2630⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3841,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u121 Z1249 121),(R u57 Z2070 57),(R u120 Z2782 120)⟩,⟨⟨(R u71 Z720 71),Z4104,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1506 u62 62),(R Z2323 u125 125),(R u121 Z2942 121)⟩,⟨(R Z896 u66 66),Z1725,Z2467,Z3331⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3696,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),(R u6 Z1921 6),Z2662⟩,⟨⟨Z579,Z3884,Z579,Z579⟩,Z1312,(R (R Z2141 u44 44) u58 58),(R Z2830 u56 56)⟩,⟨⟨Z769,Z4132,Z769,Z769⟩,Z1549,Z2359,Z3085⟩,⟨(R (R Z948 u67 67) u91 91),(R u43 Z1754 43),(R u57 Z2490 57),Z3384⟩⟩,⟨⟨⟨Z421,Z3749,Z421,Z421⟩,(R u7 Z1129 7),(R u7 Z1962 7),Z2687⟩,⟨⟨Z633,Z4032,Z633,Z633⟩,Z1417,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2850⟩,⟨⟨(R u65 Z826 65),Z4153,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u43 Z2389 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z983,Z1805,(R u121 Z2531 121),Z3479⟩⟩,⟨⟨⟨Z466,Z3789,Z466,Z466⟩,(R (R Z1186 u8 8) u56 56),(R u71 Z2004 71),Z2730⟩,⟨⟨(R u70 Z676 70),Z4056,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1462,(R Z2272 u107 107),(R u120 Z2903 120)⟩,⟨Z860,Z1693,Z2422,(R Z3261 u125 125)⟩,⟨Z1003,Z1840,(R Z2588 u122 122),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3641,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),Z1890,Z2643⟩,⟨⟨Z560,Z3860,Z560,Z560⟩,(R u121 Z1261 121),(R u57 (R u43 Z2078 43) 57),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z727 71),Z4108,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1530 u96 96) u126 126),(R Z2328 u125 125),(R u121 Z3026 121)⟩,⟨Z902,Z1733,Z2474,Z3339⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3712,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2675⟩,⟨⟨Z607,Z4016,Z607,Z607⟩,(R Z1320 u122 122),Z2156,(R u120 Z2836 120)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4139,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1576,Z2368,Z3095⟩,⟨Z952,(R Z1769 u3 3),(R u57 Z2499 57),Z3390⟩⟩,⟨⟨⟨Z437,Z3759,Z437,Z437⟩,(R u71 Z1144 71),(R u7 Z1976 7),(R u120 Z2691 120)⟩,⟨⟨(R u6 Z644 6),Z4039,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1424 u91 91) u96 96),Z2260,(R u120 Z2888 120)⟩,⟨⟨(R u65 Z834 65),Z4159,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1653 1),(R u43 Z2394 43),(R (R Z3237 u59 59) u61 61)⟩,⟨Z989,(R Z1825 u44 44),Z2557,Z3505⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3810,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u120 Z1202 120),Z2022,Z2742⟩,⟨⟨Z686,(R (R Z4061 u62 62) u126 126),Z686,Z686⟩,Z1475,(R Z2297 u61 61),(R u120 Z2907 120)⟩,⟨Z873,Z1699,(R Z2431 u107 107),(R u120 Z3298 120)⟩,⟨Z1031,Z1846,(R Z2593 u122 122),Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
