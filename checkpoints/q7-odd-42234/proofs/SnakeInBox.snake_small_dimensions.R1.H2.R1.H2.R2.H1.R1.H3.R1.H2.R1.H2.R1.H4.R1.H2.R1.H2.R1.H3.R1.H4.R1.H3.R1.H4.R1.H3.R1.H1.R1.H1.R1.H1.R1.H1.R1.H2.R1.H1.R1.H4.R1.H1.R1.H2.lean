import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2462266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1062978719843958954) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 3293509) (lf 12013838499) (lf 12013838499)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192777)) (node (node (lf 1433735) (lf 140203773485231) (lf 1433735) (lf 1433735)) (node (lf 128104447402149) (lf 3195245) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672799) (lf 123709622395033)) (node (node (lf 100615582834835) (lf 2072825) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719399) (lf 2031621) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 1826911)) (node (node (lf 6241361947) (lf 3244321) (lf 6241361947) (lf 6241361947)) (node (lf 29140480991253) (lf 2031761) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 1603336999258325028))) (node (node (node (lf 873787397950718084) (lf 68727060930605) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 3293515) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105016045559987) (lf 138552693194836) (lf 105016045559987) (lf 105016045559987)) (lf 5704933443)) (node (node (lf 1812111379) (lf 132507192074417) (lf 1812111379) (lf 1812111379)) (node (lf 25841543503907) (lf 3252619) (lf 25841543503907) (lf 25841543503907)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 31338296188937) (lf 3350935) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819226791) (lf 12214919222) (lf 12819226791) (lf 12819226791)) (lf 5302198343) (lf 17114587355)) (node (node (lf 14832345237) (lf 3457321) (lf 14832345237) (lf 14832345237)) (node (lf 846777897163571348) (lf 16644243480) (lf 846777897163571348) (lf 846777897163571348)) (lf 6241787981) (lf 1062977070777794724))) (node (node (node (lf 1368199) (lf 139104396091597) (lf 1368199) (lf 1368199)) (node (lf 8412526040113556504708) (lf 3490133) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 33539064504349) (lf 131956697071716) (lf 33539064504349) (lf 33539064504349)) (lf 119311307415701)) (node (node (lf 29138736029715) (lf 16711884985) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167055019) (lf 3506559) (lf 129205167055019) (lf 129205167055019)) (lf 4765294659) (lf 51133398294557)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16174686383) (lf 16107233392) (lf 16174686383) (lf 16174686383)) (lf 1477220814650114056) (lf 1585320401323032608)) (node (node (lf 10805829783) (lf 3424565) (lf 10805829783) (lf 10805829783)) (node (lf 101717107957911) (lf 100067638165556) (lf 101717107957911) (lf 101717107957911)) (lf 8707854109071898132676) (lf 136905372803273))) (node (node (node (lf 1679505) (lf 7584211023) (lf 1679505) (lf 1679505)) (node (lf 819747502366670982) (lf 3375461) (lf 819747502366670982) (lf 819747502366670982)) (lf 139100906021021) (lf 15101272277)) (node (node (lf 117110136283283) (lf 1720444884026638398) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315234853) (lf 12482723845) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 121510733455565)) (node (node (lf 102814874558611) (lf 3375385) (lf 102814874558611) (lf 102814874558611)) (node (lf 12282405043) (lf 12483436602) (lf 12282405043) (lf 12282405043)) (lf 8560226109437932765320) (lf 811075)) (node (node (lf 10805829789) (lf 3440955) (lf 10805829789) (lf 10805829789)) (node (lf 1405154423445192728) (lf 123157516910646) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 16040730831) (lf 13355938164705535475786)))) (node (node (node (node (lf 548883) (lf 68727060930667) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 3227975) (lf 15235080355) (lf 15235080355)) (node (lf 16711622809) (lf 125357748158536) (lf 16711622809) (lf 16711622809)) (lf 123709085573325)) (node (node (lf 1695919) (lf 1144046262788145326) (lf 1695919) (lf 1695919)) (node (lf 128104984289445) (lf 3375473) (lf 128104984289445) (lf 128104984289445)) (lf 12819325103) (lf 1794139)) (node (node (lf 12282175639) (lf 2040049) (lf 12282175639) (lf 12282175639)) (node (lf 4228243499) (lf 17046683653) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 69825498701903)) (node (node (lf 4093878293) (lf 3424547) (lf 4093878293) (lf 4093878293)) (node (lf 11363464596172608782372) (lf 17046839422) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 128108474425541))) (node (node (node (lf 303109) (lf 110016824868412175078228012) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3178833) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399583387) (lf 128657491050586) (lf 103916399583387) (lf 103916399583387)) (lf 12470404363979179180050)) (node (node (lf 5570224147) (lf 16175177937) (lf 5570224147) (lf 5570224147)) (node (lf 58827831894059) (lf 3375485) (lf 58827831894059) (lf 58827831894059)) (lf 12819341497) (lf 122060556427466)) (node (node (lf 10330428896601853558792) (lf 3514795) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1450033) (lf 13422878792) (lf 1450033) (lf 1450033)) (lf 13490512067) (lf 17114587343)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 1499191) (lf 100066832859176) (lf 1499191) (lf 1499191)) (lf 7315628109) (lf 7449665575))) (node (node (node (lf 79790579942186610048679940) (lf 9298240007368016167116) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 30239724216359) (lf 3440987) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570810925) (lf 131957099724906) (lf 68723570810925) (lf 68723570810925)) (lf 118761551593620)) (node (node (lf 46732801122323) (lf 208915598770268) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064430763) (lf 1089543) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033746499) (lf 68725987057749)) (node (node (lf 7969822190145161560200) (lf 3260687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16174686377) (lf 16912539772) (lf 16174686377) (lf 16174686377)) (lf 128106595147973) (lf 123709890961617)) (node (node (lf 12819095707) (lf 3359031) (lf 12819095707) (lf 12819095707)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (lf 6376005711) (lf 1117024664621449416))) (node (node (node (lf 1417373) (lf 8523735147) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 3506533) (lf 26940786663461) (lf 26940786663461)) (lf 16980091053) (lf 15101272265)) (node (node (lf 117110136348821) (lf 17114587327) (lf 117110136348821) (lf 117110136348821)) (node (lf 11611234469) (lf 14227767301) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 139103053766813)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550856883) (lf 14228267092) (lf 12550856883) (lf 12550856883)) (lf 1663051) (lf 15772459235)) (node (node (lf 8264866511433774596240) (lf 3277117) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 101717107974297) (lf 16644489270) (lf 101717107974297) (lf 101717107974297)) (lf 14966972615) (lf 131407546245347)))) (node (node (node (node (lf 1335429) (lf 59930565189709) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 3424585) (lf 1351717) (lf 1351717)) (node (lf 33539064487963) (lf 138551887888456) (lf 33539064487963) (lf 33539064487963)) (lf 132505178579145)) (node (node (lf 270353) (lf 1657386792662171728) (lf 270353) (lf 270353)) (node (lf 128104984289417) (lf 3482023) (lf 128104984289417) (lf 128104984289417)) (lf 12819292319) (lf 51133398278219)) (node (node (lf 12282224791) (lf 3162371) (lf 12282224791) (lf 12282224791)) (node (lf 7449600047) (lf 1187975) (lf 7449600047) (lf 7449600047)) (lf 7822338331541218279556) (lf 12913153249393756454942)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608667668) (lf 102264782405656) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 130307766132933))) (node (node (node (lf 1351813) (lf 139104127639781) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3195219) (lf 125906229436579) (lf 125906229436579)) (node (lf 102816351084699) (lf 139652607492186) (lf 102816351084699) (lf 102816351084699)) (lf 46734814781461)) (node (node (lf 10134659219) (lf 811091) (lf 10134659219) (lf 10134659219)) (node (lf 10994736881380318609451) (lf 3473789) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1564833) (lf 120960977551514)) (node (node (lf 84122774184073) (lf 3211529) (lf 84122774184073) (lf 84122774184073)) (node (lf 11215841098488869093392) (lf 14630838362) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1646665) (lf 53332690051153)) (node (node (lf 2080595991) (lf 3326251) (lf 2080595991) (lf 2080595991)) (node (lf 34638307680279) (lf 119858042454056) (lf 34638307680279) (lf 34638307680279)) (lf 14832738507) (lf 196819963920422))) (node (node (node (lf 6198790635083801870468) (lf 9298226494919463764140) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3691307043) (lf 3277151) (lf 3691307043) (lf 3691307043)) (node (lf 12685107381) (lf 16644964464) (lf 12685107381) (lf 12685107381)) (lf 14967054487)) (node (node (lf 46732801187861) (lf 16980484317) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703019) (lf 10200743941) (lf 3288703019) (lf 3288703019)) (lf 97322144410151951708749891) (lf 68725718556749)) (node (node (lf 50031738724379) (lf 3178773) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 10201735192) (lf 3959857203) (lf 3959857203)) (lf 128107668906183) (lf 15101272273)) (node (node (lf 14966841503) (lf 3522871) (lf 14966841503) (lf 14966841503)) (node (lf 855785096552431766) (lf 131953475846196) (lf 855785096552431766) (lf 855785096552431766)) (lf 7449731147) (lf 1117024664621220008))) (node (node (node (lf 385055) (lf 69826438324271) (lf 385055) (lf 385055)) (node (lf 31339370061861) (lf 3424615) (lf 31339370061861) (lf 31339370061861)) (lf 9298010295745849426076) (lf 14564270233)) (node (node (lf 7822230220957683957892) (lf 2089213) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685025453) (lf 15033171973) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824083) (lf 15033573472) (lf 12550824083) (lf 12550824083)) (lf 58829979639883) (lf 15772442787)) (node (node (lf 3422855203) (lf 3309887) (lf 3422855203) (lf 3422855203)) (node (lf 16711622839) (lf 116560715481146) (lf 16711622839) (lf 16711622839)) (lf 1712209) (lf 130307900137643)))) (node (node (node (node (lf 1597575) (lf 68727060930661) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 3162443) (lf 29140078370853) (lf 29140078370853)) (node (lf 11584834534455804051482) (lf 125358553464916) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8855446076609906966672)) (node (node (lf 1319057) (lf 1657386792527724592) (lf 1319057) (lf 1319057)) (node (lf 8560118005452542083208) (lf 3424627) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 12765570287955625000986)) (node (node (lf 13745439023113) (lf 3227907) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040468655) (lf 11275395112) (lf 16040468655) (lf 16040468655)) (lf 8412670172896167501956) (lf 15101321423)) (node (node (lf 10805813397) (lf 3309863) (lf 10805813397) (lf 10805813397)) (node (lf 103916265447573) (lf 123155503644696) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 1062977070778040516))) (node (node (node (lf 319495) (lf 139104127639725) (lf 319495) (lf 319495)) (node (lf 125906229502117) (lf 3375445) (lf 125906229502117) (lf 125906229502117)) (node (lf 846779546229620890) (lf 16644833376) (lf 846779546229620890) (lf 846779546229620890)) (lf 12544200348022960848916)) (node (node (lf 12013723795) (lf 1859763) (lf 12013723795) (lf 12013723795)) (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 1515681) (lf 53332555817037)) (node (node (lf 119309428007063) (lf 3195149) (lf 119309428007063) (lf 119309428007063)) (node (lf 11879702701) (lf 15301927012) (lf 11879702701) (lf 11879702701)) (lf 44535120437257) (lf 1585320401457348688)) (node (node (lf 6375596055) (lf 3244337) (lf 6375596055) (lf 6375596055)) (node (lf 11437233557518980268054) (lf 131952670539816) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906513101) (lf 132506789388457))) (node (node (node (lf 630813) (lf 69826572574827) (lf 630813) (lf 630813)) (node (lf 100616656707747) (lf 3440993) (lf 100616656707747) (lf 100616656707747)) (node (lf 103916399665325) (lf 17047683198) (lf 103916399665325) (lf 103916399665325)) (lf 14899937430)) (node (node (lf 99516071190675) (lf 69826438225983) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 12080021509) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 123709890978005)) (node (node (lf 10404224882845128286226) (lf 3162391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691405347) (lf 12080783412) (lf 3691405347) (lf 3691405347)) (lf 128106595131529) (lf 7181475939)) (node (node (lf 53328528793625) (lf 3277113) (lf 53328528793625) (lf 53328528793625)) (node (lf 31339772813337) (lf 102266795671606) (lf 31339772813337) (lf 31339772813337)) (lf 100949364644900102929465414) (lf 59930565173291))) (node (node (node (lf 1302673) (lf 132507192090831) (lf 1302673) (lf 1302673)) (node (lf 10920688686960707141640) (lf 3359083) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 69823216705591) (lf 123709622493337)) (node (node (lf 30238650343447) (lf 2089201) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906349229) (lf 15704342533) (lf 15906349229) (lf 15906349229)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 1286173) (lf 3522845) (lf 1286173) (lf 1286173)) (node (lf 31339638579237) (lf 15704662122) (lf 31339638579237) (lf 31339638579237)) (lf 12175328519692063703115) (lf 59930162520101)) (node (node (lf 6644129827) (lf 3391811) (lf 6644129827) (lf 6644129827)) (node (lf 12416622761) (lf 128655343566906) (lf 12416622761) (lf 12416622761)) (lf 62128917192783) (lf 129207851638955))))) (node (node (node (node (node (lf 155655) (lf 1071985919098699946) (lf 155655) (lf 155655)) (node (lf 15235063971) (lf 3342661) (lf 15235063971) (lf 15235063971)) (node (lf 136901614280857) (lf 116561655005256) (lf 136901614280857) (lf 136901614280857)) (lf 101553310987325458780586000)) (node (node (lf 1695879) (lf 1144046262788374734) (lf 1695879) (lf 1695879)) (node (lf 97318121824393) (lf 3309933) (lf 97318121824393) (lf 97318121824393)) (lf 11732412989545260630046) (lf 136904298930329)) (node (node (lf 10268893331) (lf 2072817) (lf 10268893331) (lf 10268893331)) (node (lf 4228259887) (lf 2031749) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 53332690034767)) (node (node (lf 2214830101) (lf 3277089) (lf 2214830101) (lf 2214830101)) (node (lf 33538930286629) (lf 16912449553) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 13134568224772871192612))) (node (node (node (lf 1089541) (lf 68726792429645) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 3342667) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105016045559963) (lf 139652204838996) (lf 105016045559963) (lf 105016045559963)) (lf 5704933395)) (node (node (lf 3422724115) (lf 16175194321) (lf 3422724115) (lf 3422724115)) (node (lf 32438613270563) (lf 3449251) (lf 32438613270563) (lf 32438613270563)) (lf 140200551833775) (lf 122610379350171)) (node (node (lf 84626873552489231146975240) (lf 3416479) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16040452263) (lf 12482723847) (lf 16040452263) (lf 16040452263)) (lf 5302181955) (lf 14967070879)) (node (node (lf 14832607389) (lf 3506473) (lf 14832607389) (lf 14832607389)) (node (lf 828761849185206420) (lf 138548666662936) (lf 828761849185206420) (lf 828761849185206420)) (lf 7315529805) (lf 7449894983))) (node (node (node (lf 1630343) (lf 139104396091565) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 3539285) (lf 1368103) (lf 1368103)) (node (lf 68723570860085) (lf 16644866148) (lf 68723570860085) (lf 68723570860085)) (lf 121510330671253)) (node (node (lf 46730922074131) (lf 136904835801273) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167022243) (lf 3539327) (lf 129205167022243) (lf 129205167022243)) (lf 5033730115) (lf 68725718605901)) (node (node (lf 7969822190145161576596) (lf 3162383) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11879686313) (lf 2031623) (lf 11879686313) (lf 11879686313)) (lf 1477224663142154248) (lf 15101321437)) (node (node (lf 12819112095) (lf 3473717) (lf 12819112095) (lf 12819112095)) (node (lf 101717107859607) (lf 102266661453876) (lf 101717107859607) (lf 101717107859607)) (lf 1695823) (lf 136905372803241))) (node (node (node (lf 1286277) (lf 7584210991) (lf 1286277) (lf 1286277)) (node (lf 819750800968704134) (lf 3391845) (lf 819750800968704134) (lf 819750800968704134)) (lf 12685058221) (lf 14564368585)) (node (node (lf 99516339658901) (lf 1720444884026638398) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315365933) (lf 12483338298) (lf 7315365933) (lf 7315365933)) (lf 42336097181763) (lf 139103053766869)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550840499) (lf 13422362641) (lf 12550840499) (lf 12550840499)) (lf 8560262138234951729288) (lf 811043)) (node (node (lf 10805829785) (lf 3506491) (lf 10805829785) (lf 10805829785)) (node (lf 1405154423310975000) (lf 125356540198966) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 13893198023) (lf 13355938164705535475754)))) (node (node (node (node (lf 548899) (lf 62129722712141) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 3342663) (lf 12013887651) (lf 12013887651)) (node (lf 136901614182553) (lf 128656283091016) (lf 136901614182553) (lf 136901614182553)) (lf 123709085573321)) (node (node (lf 927837191354318982) (lf 1144045712696787118) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716168319113) (lf 3408241) (lf 101716168319113) (lf 101716168319113)) (lf 12819325087) (lf 52233044189267)) (node (node (lf 100615985488019) (lf 2040033) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 17046741118) (lf 7449468971) (lf 7449468971)) (lf 125907840344261) (lf 69825498701855)) (node (node (lf 6241361941) (lf 3457315) (lf 6241361941) (lf 6241361941)) (node (lf 11363464596172608782356) (lf 92369177608216) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 128108474425509))) (node (node (node (lf 565253) (lf 132507057873125) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3211601) (lf 125905424130211) (lf 125905424130211)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (lf 1744981)) (node (node (lf 3422773267) (lf 16175145169) (lf 3422773267) (lf 3422773267)) (node (lf 58827831861283) (lf 3391869) (lf 58827831861283) (lf 58827831861283)) (lf 1564861) (lf 999920078253801626)) (node (node (lf 10330428900450345598984) (lf 3547567) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 62125695688749) (lf 14227767303) (lf 62125695688749) (lf 62125695688749)) (lf 13893181639) (lf 17114587295)) (node (node (lf 2214846487) (lf 3244331) (lf 2214846487) (lf 2214846487)) (node (lf 34638441930791) (lf 102265856147496) (lf 34638441930791) (lf 34638441930791)) (lf 100344827939109294114947140) (lf 196819964149830))) (node (node (node (lf 79791760533807327459983364) (lf 9298240007368016167084) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154452519) (lf 3490139) (lf 3154452519) (lf 3154452519)) (node (lf 68723570810909) (lf 16644915306) (lf 68723570810909) (lf 68723570810909)) (lf 120960574849172)) (node (node (lf 29139004497941) (lf 208915598770236) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 1187845) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570617411) (lf 53332555767837)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 17046683655) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013063) (lf 15101305049)) (node (node (lf 14966579355) (lf 3408183) (lf 14966579355) (lf 14966579355)) (node (lf 855785096552530086) (lf 123157382692916) (lf 855785096552530086) (lf 855785096552530086)) (lf 7449747535) (lf 1117024664621449384))) (node (node (node (lf 1679517) (lf 7449960527) (lf 1679517) (lf 1679517)) (node (lf 31338833174565) (lf 3539301) (lf 31338833174565) (lf 31338833174565)) (lf 16980091037) (lf 16711950553)) (node (node (lf 6641530511650192507012) (lf 140203773386943) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992683) (lf 14228168788) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 123709890928845)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 12282388643) (lf 14630469649) (lf 12282388643) (lf 12282388643)) (lf 58829040083011) (lf 15369789635)) (node (node (lf 1335331) (lf 3309885) (lf 1335331) (lf 1335331)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (lf 16040714439) (lf 131407546245323)))) (node (node (node (node (lf 1597573) (lf 59930565189677) (lf 1597573) (lf 1597573)) (node (lf 29139809902627) (lf 3457353) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (lf 132506252353741)) (node (node (lf 401425) (lf 1657386792662171696) (lf 401425) (lf 401425)) (node (lf 6789194545579406164104) (lf 3506545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17114325175) (lf 51133398278171)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702699) (lf 10200743943) (lf 11879702699) (lf 11879702699)) (lf 8412634141899923931268) (lf 15101321435)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (node (lf 101716973740197) (lf 109961363914776) (lf 101716973740197) (lf 101716973740197)) (lf 1053955576194228418) (lf 130307766132901))) (node (node (node (lf 1613957) (lf 130307900350669) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3227987) (lf 99517413531813) (lf 99517413531813)) (node (lf 855787295844221098) (lf 125359358771296) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531274456545771588)) (node (node (lf 10403094675) (lf 811059) (lf 10403094675) (lf 10403094675)) (node (lf 102816082665643) (lf 3506557) (lf 102816082665643) (lf 102816082665643)) (lf 1548473) (lf 122060489179290)) (node (node (lf 101715094462613) (lf 3227913) (lf 101715094462613) (lf 101715094462613)) (node (lf 11216124826914795126800) (lf 15033171975) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 44535120453701) (lf 53332690051105)) (node (node (lf 4228112411) (lf 3457325) (lf 4228112411) (lf 4228112411)) (node (lf 34638307581975) (lf 123156577386536) (lf 34638307581975) (lf 34638307581975)) (lf 15906480331) (lf 1612349146315407398))) (node (node (node (lf 7379382255801213173892) (lf 9298240007367613317292) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3691372583) (lf 3318163) (lf 3691372583) (lf 3691372583)) (node (lf 12685107373) (lf 138554572243056) (lf 12685107373) (lf 12685107373)) (lf 14564253847)) (node (node (lf 83417800140907063963435012) (lf 16980353213) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020251173) (lf 10201636888) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 32437673615379) (lf 3195157) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187619) (lf 11274616849) (lf 3557187619) (lf 3557187619)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 8191210140627843104918) (lf 3178809) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855784546461073558) (lf 16644472884) (lf 855784546461073558) (lf 855784546461073558)) (lf 6375989319) (lf 1925227))) (node (node (node (lf 647199) (lf 8523735119) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 3457383) (lf 26940786647049) (lf 26940786647049)) (lf 1564735) (lf 16711884953)) (node (node (lf 7822230220957885309060) (lf 17114800369) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15906250925) (lf 15033475168) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 981886983952629915) (lf 3277083) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 6863008549520194945170) (lf 15301640209) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829979607107) (lf 1053967672365564066)) (node (node (lf 6644080675) (lf 3350935) (lf 6644080675) (lf 6644080675)) (node (lf 101717107875993) (lf 119859250413626) (lf 101717107875993) (lf 101717107875993)) (lf 62127843434573) (lf 131407411962059)))) (node (node (node (node (lf 1335443) (lf 62129722662989) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 3195211) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834534455803985946) (lf 128657088397396) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906933904)) (node (node (lf 1450129) (lf 132507192107241) (lf 1450129) (lf 1450129)) (node (lf 8560118009301034123400) (lf 3473779) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 12765570287955624935450)) (node (node (lf 31338296188951) (lf 3260675) (lf 31338296188951) (lf 31338296188951)) (node (lf 11745452199) (lf 12080021511) (lf 11745452199) (lf 11745452199)) (lf 1630279) (lf 17114603743)) (node (node (lf 12684894365) (lf 3375401) (lf 12684894365) (lf 12684894365)) (node (lf 101716973625493) (lf 125354526933016) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 1062977070778040484))) (node (node (node (lf 581639) (lf 139104396091621) (lf 581639) (lf 581639)) (node (lf 6641602578041397330052) (lf 3391829) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855786745484361882) (lf 138553498501216) (lf 855786745484361882) (lf 855786745484361882)) (lf 1531274456545656852)) (node (node (lf 12013756563) (lf 1851570) (lf 12013756563) (lf 12013756563)) (node (lf 129205167038635) (lf 3408255) (lf 129205167038635) (lf 129205167038635)) (lf 1450145) (lf 68725987057755)) (node (node (lf 88520954912905) (lf 3244301) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030849709) (lf 15704342535) (lf 132503030849709) (lf 132503030849709)) (lf 1477224663142154308) (lf 1585320401457348640)) (node (node (lf 6375858207) (lf 3309873) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835849238) (lf 16644374568) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14832738501) (lf 136904835899593))) (node (node (node (lf 9887797121271134814212) (lf 62129856929871) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059377319) (lf 3473761) (lf 100617059377319) (lf 100617059377319)) (node (lf 103916399665309) (lf 139654889193596) (lf 103916399665309) (lf 103916399665309)) (lf 14497136790)) (node (node (lf 117108257235091) (lf 210015244632158) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 12080685108) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 123709890977997)) (node (node (lf 10404368998033204142098) (lf 3211543) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691405331) (lf 12214255633) (lf 3691405331) (lf 3691405331)) (lf 128107668971721) (lf 6778806339)) (node (node (lf 53328528777241) (lf 3309881) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339772715033) (lf 109963377180726) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 59930564976683))) (node (node (node (lf 1433745) (lf 132507192090799) (lf 1433745) (lf 1433745)) (node (lf 10920724715757726105608) (lf 3391851) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823216705583) (lf 136903762026697)) (node (node (lf 10256524826167014998022) (lf 2089185) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8707709976289488486564) (lf 15704563818) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681115943859833552900) (lf 9298167940976811278492)) (node (node (lf 2214830107) (lf 3440927) (lf 2214830107) (lf 2214830107)) (node (lf 31339638579221) (lf 16107044881) (lf 31339638579221) (lf 31339638579221)) (lf 12175328519692063694914) (lf 59930162274341)) (node (node (lf 87650737709102135901454371) (lf 3178821) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12416622745) (lf 131953878499386) (lf 12416622745) (lf 12416622745)) (lf 53331750395977) (lf 1071986469458690250))))) (node (node (node (node (node (lf 548871) (lf 1941613) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 3162439) (lf 11476983971) (lf 11476983971)) (node (lf 12416524441) (lf 119860189937736) (lf 12416524441) (lf 12416524441)) (lf 101553901283135817486237712)) (node (node (lf 1433759) (lf 1144046262788374702) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 3342701) (lf 128105521160359) (lf 128105521160359)) (lf 11732696719070832476190) (lf 136903761928345)) (node (node (lf 100615985504407) (lf 2072801) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449485359) (lf 16912449541) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 69825498701915)) (node (node (lf 4093911069) (lf 3359011) (lf 4093911069) (lf 4093911069)) (node (lf 33538930286613) (lf 16912621692) (lf 33538930286613) (lf 33538930286613)) (lf 129206375243971) (lf 1603340847750348836))) (node (node (node (lf 73733) (lf 68726792429613) (lf 73733) (lf 73733)) (node (lf 88255274414894044026257412) (lf 3457357) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399648939) (lf 123159932829786) (lf 103916399648939) (lf 103916399648939)) (lf 6107586627)) (node (node (lf 5570207763) (lf 16175194289) (lf 5570207763) (lf 5570207763)) (node (lf 58827831877675) (lf 3187075) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 121510733373595)) (node (node (lf 10330320810210796666888) (lf 3449251) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040583343) (lf 12483354682) (lf 16040583343) (lf 16040583343)) (lf 12027628456416746422278) (lf 140202699612367)) (node (node (lf 8117414157133615939732) (lf 3522857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 846776247694688404) (lf 139648178307096) (lf 846776247694688404) (lf 846776247694688404)) (lf 6241755205) (lf 7449894951))) (node (node (node (lf 1122313) (lf 139104127590605) (lf 1122313) (lf 1122313)) (node (lf 30239321546787) (lf 3359067) (lf 30239321546787) (lf 30239321546787)) (node (lf 68723570860077) (lf 138553766936676) (lf 68723570860077) (lf 68723570860077)) (lf 120960776315076)) (node (node (lf 29139004465171) (lf 136904768684216) (lf 29139004465171) (lf 29139004465171)) (node (lf 837765199746654370) (lf 57349) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570601027) (lf 68725718605853)) (node (node (lf 7969822186296669536392) (lf 3211535) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030833321) (lf 2031751) (lf 132503030833321) (lf 132503030833321)) (lf 1477224663142137864) (lf 15101321433)) (node (node (lf 14966595743) (lf 3506485) (lf 14966595743) (lf 14966595743)) (node (lf 105015642841239) (lf 109963242962996) (lf 105015642841239) (lf 105015642841239)) (lf 5436465227) (lf 132506789159081))) (node (node (node (lf 1417349) (lf 69826572574799) (lf 1417349) (lf 1417349)) (node (lf 819750800901554310) (lf 3424613) (lf 819750800901554310) (lf 819750800901554310)) (lf 12685058205) (lf 16711885013)) (node (node (lf 117108525703317) (lf 17114718431) (lf 117108525703317) (lf 117108525703317)) (node (lf 90673421238059478307651620) (lf 13422362629) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 12148170915) (lf 13422960712) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443769480) (lf 7181459523)) (node (node (lf 10805813401) (lf 3522875) (lf 10805813401) (lf 10805813401)) (node (lf 12416639157) (lf 128655075131446) (lf 12416639157) (lf 12416639157)) (lf 14966972619) (lf 13355938164705535279146)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129722712109) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235113123) (lf 3375433) (lf 15235113123) (lf 15235113123)) (node (lf 9150418326558640242840) (lf 131954818023496) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132505178595529)) (node (node (lf 1187857) (lf 1974385) (lf 1187857) (lf 1187857)) (node (lf 128105521160357) (lf 3441009) (lf 128105521160357) (lf 128105521160357)) (lf 17114325179) (lf 52233044189259)) (node (node (lf 10671546515) (lf 1974497) (lf 10671546515) (lf 10671546515)) (node (lf 4228243495) (lf 139271) (lf 4228243495) (lf 4228243495)) (lf 125908377215173) (lf 69825364451407)) (node (node (lf 6241624093) (lf 3178789) (lf 6241624093) (lf 6241624093)) (node (lf 11363446580124630417428) (lf 98966247473176) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 130307497681093))) (node (node (node (lf 1122437) (lf 132507057873101) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3342673) (lf 99517413499043) (lf 99517413499043)) (node (lf 105015911276699) (lf 16644784218) (lf 105015911276699) (lf 105015911276699)) (lf 51132995625029)) (node (node (lf 5570256915) (lf 16175145137) (lf 5570256915) (lf 5570256915)) (node (lf 10994520702001000833058) (lf 3416479) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1564857) (lf 122060556427418)) (node (node (lf 10330428900450345582600) (lf 3383707) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 62125695688745) (lf 14228185172) (lf 62125695688745) (lf 62125695688745)) (lf 13893165251) (lf 9371954918371161129118)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 34638441930775) (lf 109962437656616) (lf 34638441930775) (lf 34638441930775)) (lf 14027432139) (lf 196819964149798))) (node (node (node (lf 79791760605864921497911300) (lf 8855504637150434525356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691323431) (lf 3277149) (lf 3691323431) (lf 3691323431)) (node (lf 11658617006051033448476) (lf 138554169589866) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 990910679573102740)) (node (node (lf 46731190542357) (lf 208915598639164) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064422562) (lf 1089553) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570650179) (lf 68725987057741)) (node (node (lf 32437673631771) (lf 3326223) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 17046757502) (lf 1466419) (lf 1466419)) (lf 128107132035271) (lf 15101305041)) (node (node (lf 12819095703) (lf 3424567) (lf 12819095703) (lf 12819095703)) (node (lf 855785096552530070) (lf 125356405981236) (lf 855785096552530070) (lf 855785096552530070)) (lf 5302214727) (lf 1080992018976014504))) (node (node (node (lf 1679533) (lf 7449960495) (lf 1679533) (lf 1679533)) (node (lf 31339370061863) (lf 3359079) (lf 31339370061863) (lf 31339370061863)) (lf 139100905971885) (lf 15101272217)) (node (node (lf 7822122132367603810436) (lf 140203706269886) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218155) (lf 14630469637) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 139103322218709)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282388627) (lf 14630920282) (lf 12282388627) (lf 12282388627)) (lf 58829979623499) (lf 15369789603)) (node (node (lf 2617548835) (lf 3162431) (lf 2617548835) (lf 2617548835)) (node (lf 12416639145) (lf 139650191573046) (lf 12416639145) (lf 12416639145)) (lf 16040845519) (lf 131407546245291)))) (node (node (node (node (lf 1204359) (lf 68726792478797) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 3490121) (lf 55528088969251) (lf 55528088969251)) (node (lf 34638576115739) (lf 119860995244116) (lf 34638576115739) (lf 34638576115739)) (lf 8265082710607389065360)) (node (node (lf 663569) (lf 13577312605488510795824) (lf 663569) (lf 663569)) (node (lf 8560118009301034123428) (lf 3359091) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17114325167) (lf 50033349713947)) (node (node (lf 1253401) (lf 3195139) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 10201653272) (lf 11879702695) (lf 11879702695)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 12684861595) (lf 3162407) (lf 12684861595) (lf 12684861595)) (node (lf 103915996995749) (lf 116558433779736) (lf 103915996995749) (lf 103915996995749)) (lf 1053962173398221003) (lf 128108474179749))) (node (node (node (lf 73735) (lf 130307900350637) (lf 73735) (lf 73735)) (node (lf 125905692598437) (lf 3277139) (lf 125905692598437) (lf 125905692598437)) (node (lf 855787295844221082) (lf 128657893703776) (lf 855787295844221082) (lf 855787295844221082)) (lf 1531274456545771540)) (node (node (lf 12013707411) (lf 679987) (lf 12013707411) (lf 12013707411)) (node (lf 129204361732267) (lf 3539325) (lf 129204361732267) (lf 129204361732267)) (lf 1548465) (lf 1810525)) (node (node (lf 88520954929289) (lf 3293449) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124826914660876304) (lf 15033491552) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 40136939708425) (lf 53332689952801)) (node (node (lf 6375596059) (lf 3178801) (lf 6375596059) (lf 6375596059)) (node (lf 11437260579666835947558) (lf 125355600674856) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027432133) (lf 136905372803301))) (node (node (node (lf 7379454313395251101828) (lf 1957999) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 3375457) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685107357) (lf 139654083887216) (lf 12685107357) (lf 12685107357)) (lf 14966907031)) (node (node (lf 83418980732527781374738436) (lf 139104060407996) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009387) (lf 11274616837) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 105180088500219139439820828)) (node (node (lf 50031738740763) (lf 3227925) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 11275477032) (lf 3557187603) (lf 3557187603)) (lf 128107132035269) (lf 1859683)) (node (node (lf 1318945) (lf 3211577) (lf 1318945) (lf 1318945)) (node (lf 1515577) (lf 138550545711156) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 61030211084363))) (node (node (node (lf 647215) (lf 8523735087) (lf 647215) (lf 647215)) (node (lf 31338833158153) (lf 3506535) (lf 31338833158153) (lf 31338833158153)) (lf 34638576148527) (lf 123709622493385)) (node (node (lf 1237015) (lf 17114800353) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 15301640197) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 9298167940976811344076)) (node (node (lf 981886983818403986) (lf 3440925) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482805) (lf 15302008932) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 1876069)) (node (node (lf 2886000675) (lf 3547567) (lf 2886000675) (lf 2886000675)) (node (lf 136901614297257) (lf 123157785346106) (lf 136901614297257) (lf 136901614297257)) (lf 53331750412361) (lf 131407411962027)))) (node (node (node (node (lf 1597587) (lf 62129722662957) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 3244363) (lf 55528894308389) (lf 55528894308389)) (node (lf 11584825526706189451290) (lf 131955623329876) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 8855446076609772716176)) (node (node (lf 1712273) (lf 16175194349) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034107016) (lf 3506547) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 12765561280206010400794)) (node (node (lf 18143619751945) (lf 3293443) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 12080701492) (lf 12819226795) (lf 12819226795)) (lf 43435608825923) (lf 15101321375)) (node (node (lf 14832378013) (lf 3408169) (lf 14832378013) (lf 14832378013)) (node (lf 103915996881045) (lf 128653061865496) (lf 103915996881045) (lf 103915996881045)) (lf 7315497035) (lf 1044961022799544484))) (node (node (node (lf 1122439) (lf 132507057823949) (lf 1122439) (lf 1122439)) (node (lf 8412490009117514285188) (lf 3424597) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548349) (lf 139653010145376) (lf 1548349) (lf 1548349)) (lf 121510599237829)) (node (node (lf 801725406134829203) (lf 16712016089) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 102816082649251) (lf 3441023) (lf 102816082649251) (lf 102816082649251)) (lf 855787295642878112) (lf 53332555816989)) (node (node (lf 119307817394325) (lf 3260685) (lf 119307817394325) (lf 119307817394325)) (node (lf 11879702697) (lf 15704580202) (lf 11879702697) (lf 11879702697)) (lf 12101424440460528091144) (lf 12986944728738600452128)) (node (node (lf 86441664369572614550798358) (lf 3375413) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11437260579116744491030) (lf 138549740404776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 15906480325) (lf 136904835899561))) (node (node (node (lf 1286289) (lf 62129856929839) (lf 1286289) (lf 1286289)) (node (lf 100617059360931) (lf 3490145) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021045) (lf 122060287819926)) (node (node (lf 99516339626131) (lf 210015244632126) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315267629) (lf 12214255621) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 139103322218715)) (node (node (lf 102815008792731) (lf 3227927) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959840803) (lf 12215001142) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769540) (lf 6778806307)) (node (node (lf 10625473221738958618640) (lf 3359035) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 31339638497305) (lf 116560447045686) (lf 31339638497305) (lf 31339638497305)) (lf 14027448519) (lf 61030076801099))) (node (node (node (lf 1695889) (lf 140203907735759) (lf 1695889) (lf 1695889)) (node (lf 10920724719606218145800) (lf 3441003) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 69823216705567) (lf 119311307448473)) (node (node (lf 10256632912558071889926) (lf 16980582641) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1433647) (lf 16107044869) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 9298154428528259072156)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (node (lf 33538661834789) (lf 16107315312) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 1603340847750594628)) (node (node (lf 11208532131) (lf 3195205) (lf 11208532131) (lf 11208532131)) (node (lf 16711622837) (lf 16644522042) (lf 16711622837) (lf 16711622837)) (lf 62127843418185) (lf 1071986469458690218))))) (node (node (node (node (node (lf 286739) (lf 62129722712165) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 3211591) (lf 12013854883) (lf 12013854883)) (node (lf 16711622825) (lf 123158724870216) (lf 16711622825) (lf 16711622825)) (lf 114912858317001)) (node (node (lf 1695903) (lf 1080995317913600174) (lf 1695903) (lf 1695903)) (node (lf 97318121808009) (lf 3285391) (lf 97318121808009) (lf 97318121808009)) (lf 12819325111) (lf 9150593986187708924056)) (node (node (lf 10671562903) (lf 16712081633) (lf 10671562903) (lf 10671562903)) (node (lf 3154468903) (lf 16912523388) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 53332690034719)) (node (node (lf 6241394717) (lf 3391779) (lf 6241394717) (lf 6241394717)) (node (lf 31339638464533) (lf 17046683665) (lf 31339638464533) (lf 31339638464533)) (lf 129207314784459) (lf 130307766132963))) (node (node (node (lf 172037) (lf 110016382146554406048989228) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3457359) (lf 95119098552483) (lf 95119098552483)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (lf 6107586579)) (node (node (lf 1812127763) (lf 16175177961) (lf 1812127763) (lf 1812127763)) (node (lf 58827026554915) (lf 3219847) (lf 58827026554915) (lf 58827026554915)) (lf 9371806279240076607646) (lf 122610245001371)) (node (node (lf 10330428900450345598996) (lf 3482023) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8781505959783715651750) (lf 13422362631) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 113812943986883) (lf 140202699612319)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 846777897163456660) (lf 98967321215016) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 6644359207))) (node (node (node (lf 40134926082057) (lf 139104127590573) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782947) (lf 3391835) (lf 2751782947) (lf 2751782947)) (node (lf 68723570860061) (lf 139653278580836) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315028)) (node (node (lf 46731190509587) (lf 2072701) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053937981860438178) (lf 1105925) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644342851) (lf 53332555767885)) (node (node (lf 7969822190145161576584) (lf 3244303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16174686381) (lf 16912449543) (lf 16174686381) (lf 16174686381)) (lf 119310502125765) (lf 15101321425)) (node (node (lf 10671579287) (lf 3522869) (lf 10671579287) (lf 10671579287)) (node (lf 100617327796375) (lf 116560312827956) (lf 100617327796375) (lf 100617327796375)) (lf 5436465223) (lf 136904835670185))) (node (node (node (lf 1679493) (lf 69826572574767) (lf 1679493) (lf 1679493)) (node (lf 1384489) (lf 3457381) (lf 1384489) (lf 1384489)) (lf 16980091061) (lf 14564368537)) (node (node (lf 117110136316053) (lf 17114718399) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879686315) (lf 13422862408) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 139103053766861)) (node (node (lf 102815008776339) (lf 3473689) (lf 102815008776339) (lf 102815008776339)) (node (lf 12148170899) (lf 14227767313) (lf 12148170899) (lf 12148170899)) (lf 8560262142083443753096) (lf 7181459491)) (node (node (lf 15100813465) (lf 3178813) (lf 15100813465) (lf 15100813465)) (node (lf 101717107974313) (lf 131953610063926) (lf 101717107974313) (lf 101717107974313)) (lf 16040714443) (lf 13355938164155175485482)))) (node (node (node (node (lf 1204357) (lf 68726792478821) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 3408201) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1531963) (lf 16644636744) (lf 1531963) (lf 1531963)) (lf 123709085556937)) (node (node (lf 139273) (lf 62129856946257) (lf 139273) (lf 139273)) (node (lf 128104447385737) (lf 3457393) (lf 128104447385737) (lf 128104447385737)) (lf 12819292335) (lf 52233044189211)) (node (node (lf 12282159251) (lf 1144052860462170336) (lf 12282159251) (lf 12282159251)) (node (lf 7449468967) (lf 1187847) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 69825364451359)) (node (node (lf 85837127663781805736280084) (lf 3195173) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11363464594523139899412) (lf 100065759117336) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 125909316706469))) (node (node (node (lf 1220741) (lf 132507057873069) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3162451) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 51132995624981)) (node (node (lf 82814444134824463330082835) (lf 8892402629997261095088) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994736874783114616866) (lf 3441021) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1564849) (lf 999920078253801626)) (node (node (lf 88520954929301) (lf 3178761) (lf 88520954929301) (lf 88520954929301)) (node (lf 62125695672361) (lf 14630469639) (lf 62125695672361) (lf 62125695672361)) (lf 927851487757353094) (lf 1843297)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 34638307680295) (lf 116559507521576) (lf 34638307680295) (lf 34638307680295)) (lf 13758980293) (lf 196819158614054))) (node (node (node (lf 110512261243017) (lf 9298240007368015970476) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154436131) (lf 3342685) (lf 3154436131) (lf 3154436131)) (node (lf 11658900734477227884572) (lf 139653681234026) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14967054535)) (node (node (lf 46732801155093) (lf 1711436585126035516) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 1187973) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 68725987057693)) (node (node (lf 50029859676187) (lf 3522835) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691421747) (lf 10200743953) (lf 3691421747) (lf 3691421747)) (lf 114912455614601) (lf 15101304993)) (node (node (lf 14966579351) (lf 3473719) (lf 14966579351) (lf 14966579351)) (node (lf 828762948696850582) (lf 128654940913716) (lf 828762948696850582) (lf 828762948696850582)) (lf 6375989323) (lf 1117020815994978472))) (node (node (node (lf 918828892453732484) (lf 69826438324303) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174537) (lf 3408231) (lf 31338833174537) (lf 31338833174537)) (lf 139100905971869) (lf 16711885001)) (node (node (lf 7822230218758660702340) (lf 17114833145) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686309) (lf 14630821978) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 123709890928797)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550824099) (lf 15033171985) (lf 12550824099) (lf 12550824099)) (lf 50033081278531) (lf 15772442819)) (node (node (lf 2885984291) (lf 3277119) (lf 2885984291) (lf 2885984291)) (node (lf 12416639129) (lf 109963645616186) (lf 12416639129) (lf 12416639129)) (lf 8781650092566125297862) (lf 130307900334251)))) (node (node (node (node (lf 1335431) (lf 68726792478765) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 3539273) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584834534455804051498) (lf 123159530176596) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8855378520966094717072)) (node (node (lf 1187977) (lf 1657386792661942320) (lf 1187977) (lf 1187977)) (node (lf 8560081976655523119240) (lf 3391859) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325151) (lf 12765570287955625001034)) (node (node (lf 18143619768341) (lf 3219847) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 11274616839) (lf 12819243183) (lf 12819243183)) (lf 8412670172895966150788) (lf 123710025195679)) (node (node (lf 14832345243) (lf 3227943) (lf 14832345243) (lf 14832345243)) (node (lf 99517816152213) (lf 119856968712216) (lf 99517816152213) (lf 99517816152213)) (lf 1679437) (lf 130307497435301))) (node (node (node (lf 188423) (lf 139104127639757) (lf 188423) (lf 188423)) (node (lf 125906229469349) (lf 3342675) (lf 125906229469349) (lf 125906229469349)) (node (lf 855787295844155546) (lf 131956428636256) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531270608053633044)) (node (node (lf 10403111059) (lf 203416228479026) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 3359103) (lf 102815948431523) (lf 102815948431523)) (lf 1548449) (lf 53332555817045)) (node (node (lf 119307280507017) (lf 3178765) (lf 119307280507017) (lf 119307280507017)) (node (lf 97318524526761) (lf 15301640199) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453641) (lf 53332555735073)) (node (node (lf 4228112407) (lf 3211569) (lf 4228112407) (lf 4228112407)) (node (lf 11437260579666835947542) (lf 128654135607336) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832771277) (lf 132506789388489))) (node (node (node (lf 368669) (lf 7584211051) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 3408225) (lf 96218610196643) (lf 96218610196643)) (node (lf 16980091067) (lf 16913465468) (lf 16980091067) (lf 16980091067)) (lf 14899937478)) (node (node (lf 86321931657363) (lf 2089087) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315234859) (lf 11275378728) (lf 7315234859) (lf 7315234859)) (lf 15235326147) (lf 105181121517887267174711324)) (node (node (lf 50031738707987) (lf 3277077) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959873587) (lf 12080021521) (lf 3959873587) (lf 3959873587)) (lf 128107668906181) (lf 827491)) (node (node (lf 53328528793629) (lf 3227961) (lf 53328528793629) (lf 53328528793629)) (node (lf 31339772813353) (lf 139650057355316) (lf 31339772813353) (lf 31339772813353)) (lf 7449862223) (lf 59930565173323))) (node (node (node (lf 9961593105864873607174) (lf 140203907735787) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10920724719606218145828) (lf 3539303) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 34638576148511) (lf 136904298930389)) (node (node (lf 30238247673875) (lf 2089209) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906218149) (lf 15301910628) (lf 15906218149) (lf 15906218149)) (lf 97926090784102505085681668) (lf 8265136760400524181660)) (node (node (lf 981886983952621714) (lf 3490077) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538930286643) (lf 15704342545) (lf 33538930286643) (lf 33538930286643)) (lf 12175328513094859710530) (lf 59930162520133)) (node (node (lf 3422871587) (lf 3359043) (lf 3422871587) (lf 3422871587)) (node (lf 136901614297241) (lf 125356808634426) (lf 136901614297241) (lf 136901614297241)) (lf 62127843434569) (lf 131407411765419)))) (node (node (node (node (lf 1597603) (lf 68727060930637) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 3260747) (lf 55528894341157) (lf 55528894341157)) (node (lf 11584834533905444192282) (lf 16644735060) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107603027)) (node (node (lf 1204243) (lf 16175194345) (lf 1204243) (lf 1204243)) (node (lf 1400875) (lf 3539315) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 12765570287405265141786)) (node (node (lf 31338296188949) (lf 3326211) (lf 31338296188949) (lf 31338296188949)) (node (lf 16040452267) (lf 12214255623) (lf 16040452267) (lf 16040452267)) (lf 4899528771) (lf 14967070927)) (node (node (lf 12684861589) (lf 3424553) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163571364) (lf 131951596797976) (lf 846777897163571364) (lf 846777897163571364)) (lf 5436448837) (lf 1062975421309026468))) (node (node (node (lf 1237127) (lf 132507057823917) (lf 1237127) (lf 1237127)) (node (lf 8412526037914533249156) (lf 3473749) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 33539064504365) (lf 128658162139236) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237781)) (node (node (lf 1220629) (lf 16712016057) (lf 1220629) (lf 1220629)) (node (lf 129204361715875) (lf 3473791) (lf 129204361715875) (lf 129204361715875)) (lf 1597507) (lf 68725718605909)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849705) (lf 16107044871) (lf 132503030849705) (lf 132503030849705)) (lf 12101424440460528091144) (lf 1585320401457250336)) (node (node (lf 10805829787) (lf 3391797) (lf 10805829787) (lf 10805829787)) (node (lf 101717107957927) (lf 139649252048936) (lf 101717107957927) (lf 101717107957927)) (lf 15906611405) (lf 128108474212521))) (node (node (node (lf 1417361) (lf 8523751535) (lf 1417361) (lf 1417361)) (node (lf 783718705347707014) (lf 3514795) (lf 783718705347707014) (lf 783718705347707014)) (lf 139100906021037) (lf 14899789974)) (node (node (lf 117108525670547) (lf 210015244501054) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009381) (lf 12214902838) (lf 4094009381) (lf 4094009381)) (lf 1017924579749298371) (lf 123709890977949)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840787) (lf 12482723857) (lf 3959840787) (lf 3959840787)) (lf 7969930299079227113608) (lf 876643)) (node (node (lf 10625756950164884652048) (lf 3391803) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1405154423445291032) (lf 119858981978166) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 14966989007) (lf 61030076801067))) (node (node (node (lf 1302663) (lf 140203773485263) (lf 1302663) (lf 1302663)) (node (lf 10920724719606218129416) (lf 3457387) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216672815) (lf 136903762026649)) (node (node (lf 10256632915856606773254) (lf 16980582625) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3288719403) (lf 16107217008) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 9298167940976408625308)) (node (node (lf 4093878299) (lf 3211553) (lf 4093878299) (lf 4093878299)) (node (lf 33538661834773) (lf 2031633) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 1603340847750594596)) (node (node (lf 11476967587) (lf 3227973) (lf 11476967587) (lf 11476967587)) (node (lf 101716973658265) (lf 138550948364346) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192781) (lf 1071986469458493610))))))
set_option maxRecDepth 524288 in
private def p2462266 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x34ec33586650cde2bc45748ae51b1700ac013890112122c1457e86c91b19343e01580251a1d34ee0158027121624044848af1160a2bf469d8ae90d9218ec51d892314ae34ac39d4d3b87aa00ac0128cd10cb61c04462851b1a762b9430085410e7e36066c58a109a771f1c56a83db07ba2b7469d8ad89adf26fc51d838d116a18da6b2ca0f133a00ac01480251ade09ec2a28ad50c0235926bbc9c1083224944f047378e6e15121d8c0f50056009c01283b10cd619943378af115d22b944808909160a35dc57e43b19b8611cc07a802b0052009c012890b120224245788b0515fa35ec57486c90c7628ec51e8a41124624944948963133a2abc4e2812d119a23240ea843d10322bd41d888c5097a1ef4194827f15a90ec6014802707e20ff456e8ad907620e326bdc90915fa23dc584890b15e22b1c015802519a2196c380851b0bd2360457286010a7a28444928a590e721ad46bd4dc381ea00ac01380251216240447b890915e22c145848afd19f619943378ae915ca35de36486010c7628ec4918a0f14ae14f439c851b1abb1c0432f4cfb8056009c0128cfb15ca18046ae8ae90d9218ec51d8923141e295c29e87390a361c0432e4d5d8c0200ac0128cd10cb61c0428d853d1aba283267dc02b0052009c67d8ae90d9218ec51e8a41124a24a455789c51192206457a87bb118a0fc41fe8add15b20d3c1c64cfb99a2339438085e910be237c55b8abd125a24944cd89cd14e233ec6bb8adc9b832b946dfc6010a8936f61f588c49b77134c2974d999b3236aa6dcc83d00dd269613d892b925626926c0cce50a56334428d870110be236c55b8abd125a24944cd8a7119f62b746c087b099f70fc467d88c5048635526bbcce50a3636046bb499f9546267a6dbcd0714c136d643988da9b670e446d8cda5119936be68c8cda9b5b2724496899b04f536ae015802919fd36a628687989087090c13d48419082210a6d3c4931a51369663489c09b4731a451e4da190be367e3ab87aa9b3b1d5c3d74d9b8eae217c3d64d59890e35626ccca631339365e46d8d959a0e29526c9c029004e009409683911b23361c4b14d8f8642022a6c6c63b0c0228f43a08d8b924a29626c4ca41119a24a45594c9f993e2ada2e5c5cb11b5279e4f3844e9aab00a401287c71aa9361e55689be9adf00ac0128d6f0a8a180457e4d858e261962531caad14c5210e421806e9b07242c5804d81849a2b546b88d7f880e23124b4ca5f12d135f667788dc9af714bc26986449af321a43d94d77876a22cc3d94d758a1219124b6caa512d935ce42f88dc9adf1f0c6b74d718f8e35be1268ad49adb1f1c6864d6b86c610d26b4c07702b625144b7caa712dd358e1b48d629acf206466c4d658f862bf26b1c457086935864968ab71abf217c46d4d5d925a2adc46f4d5b88ba10d26acc3690799355e1ce879e9aab09ec56a4d53956e24b454488929aa308dc3df879a9a9f143c0374d4d86c20fac1e649a1924e26826a5c71f0b1a1aca6a4c5030c89351e423806e9a8b1b2431d4d43925a2adc46d4d4192de2a9c4ad4d3f955a2aaa69ec665118934ee1f88ac706c2338c694832104be34e60fe8d3789560e7a69ac9bf1246267413d4ce78056009c6734d3398fe26f2698c48d18ed34be53187ad1a5b248c5374d2b8e021962694c36107ca0f32693c6610e361962692c92d156e2372691c58f0d65348636c86ac938f24ac4e34d1f88d201ba68ec9291481346e3c08d198c6e345e5338a91147d34561c68d139482297c4e24d11955a28ea687c60110be151446e8d071419343620088c49a1732944e14d0990e62372683cab9156d3416390865e9a071aec4664d018a421eaa67fc7570f01265e550899699fb105c4eec92d13b933ee5658ac707e20f44248848f011533e65658ac7093612640454cf786a233d60148027071933ce28d8ce499e314342b34a1592522852677caa3157928265508a0899db1d7c45b4ceb8a1a1e7a674c51b0f55339e30f863699cb198c32d4ce386c20fac1e749ad950e26b2670c35108860e2266fc34f07ae09341c687af137a337655c8a6c99b713cc3c04cd98eae1dfa66bc81f1042016a66ac46300dd334e30f88b699a3199432c4ccf85fe0ab2666ca19154a27ea665c79d0f3616f441f806e99931e743cd85bd0a21331e1618802998b1d6440387e299871d6440787e099832aa453ccab914f132f63b58cbc997f109c3564cbd8eda008265dc2b3086d32e63b688ba996f2e640678bca996b0ed43d68cb3939e32c65488a72995f02fc31a4cad84221e7a655c4a10e5623b2654c43503a21ab2653c16d0d5932964938a66994709341da4ca1924626fc1c54c9f925a28e264ec79f0f321ef411d4c83801a087c6414c9b8dce01ba64cc36f06e2008264bc7fd10060be42d9806e992b2514649c05b122f245c49c4c9190ae1eb2647c911001932363b7858f1001322e3b78771004132260648c8781a232160068c8380b62444552893699032a944884c7f9572272263ec839106e01ba63dc58d18f31c943544c7786c6114421a4c7588f22372639c4f3180d149e293858909bd31c6128825318df003403b8915154e2512636c94500ed31ae4648c69924a2aba633c4d709aa1fea632c1090cb5318e070864898c308a41d14c5f81ce192262ec02f0166064c0b7807900dd) (ReplayFast.packedGroup 6 0x772763c36111753b166ca873a9d8711e41ab8ec191be39841db4ebf94b21d0252eca5f14b932f603c8b1101ce0384089492d90122322491c6ed0d6a01f40308923124b00740b68e3492471d545888acf124632f45ba492396f2215c404809d012e23245548aab155e24b4491892514da2a2c53287ab0cca22443be851b0c0213842af8b649d7b33043f14ebb87aa12f275cc4ff0f913ade47b8b809d6b026404b84030cfe3a7a759c44311993ac63fd88b908693abe536892d15522322756c92315562322640c00d190225f2755cab7157a24b44928aa914e2232440c8b7d0f862d54707c7571c1d39a63e08b7d1032217c4648e691d1b33745544e7580f22c4409980b102251bb674686ed0e021ad403e80790e861cb43508e7517013aa6300885f11b63a9e4488ea5956e3a8e55c8a889ceb24245be8b89170a39d4750cd61119139d65be807d00f6201440c880916ea39d45bc4e9f81ce052274ec0fd11993a6e4648e9981fa236a6b0cd6115513a5e2438b609d2b1cec4668e939a7e295a748c3f111893a3e04c809702121bf61fb81468ddb1bf403e80790dc61bb43964e8d80ba018438d87210df623bc5c04e8b90ae1d7c3d54cc78ee2331a493ca8f124e296c39c4e8982961a62743c3690865391e28d8e469d0b02fc73e4e8381ea196a740c0e1074939fe0848d649cfb13843244e7b843a33623fac7f508751bf673686fc9cf329c44928abd11b539de7328d6114a939d63b48e7391121fea738c8050ef939be33788c49cdb24045c04e6b819e0e32734c7bb0f8e2dd45aa87571ccf09343d64e658c021ce2696c24d116e1eb46968a969cc70ed4730cabd1cbf2a8c4e64e5d957a396e5518a709cb304241f781469caf217c5be4e5580ba2b3c084810f01d91bf6030805d0dfe1c4c37e4929948238644948a929ca7017c567820104752a564968a95116d394621e88cc9c9f087467f4e4d841a22ea725c4f30c65392642a88ae9c8f21543d54d339a660eda722c85911b5390e37186a89c830fd41e74e018d92380271fc8f7171138f63008e3b90ae224271cc86911b538de3ac877e9c6b164c3594e338ee622ea718cab7125a29843bf4e2f90d21eaa716caaf1c572494532877e9c53368c4674e2786ae328a712cc691c11388e4848b7c9c4319bc5b24e1f84d2224a634cc6914c938761f58361073d386e30088909c33180444c4e1790d21eb270ac4f10ef9384e36488c89c23201446a4e0f849a1eba706c6cb1c1718843118c8490231d6440884f50ef927264e48ab912c1382640788ca9c0f2c3c565808d018603346424e05849a0ee2701c759192b201c3be4915954e24524d8cc9500ed24864d885751242288a700c66516d137fe3f387e30b3a15d26fec401053937ee065838a926f24dc02d4df38e021c146f94df9915e2df26fbc0cf0c6937d6279877c9be71aa45b64c8f9a321df2489c913191d37c640788c89bdf033c1c54ded8eb2203c6f5c4f31bd31df4635cc6b14c9379e056815a9bcb0a9415586990d2e05440ab85730ada321250ccaa51431378e26a85af0a2d0f0e0fe83c3074537864668aa9125a2adc63a4ddf8172044a68fc46b1a3d37761f683ca9bb716ec2884dc58cd630ca6e0c66f0cd6301a6d9c5bb0a2d362e1ee8047025935ee3328c229ae31c14616454b8cb2152c32f4c9b8dd2326a6b7c40503ce051a67bc467074126fe67b89be9acb199c32d4d558a021e7269dca570e7534be12b829899f709641e74a139522284a64fc719158f14ac32e4a67900a1e621efc50d0c990ece530885f125a2adc471400187662c0400083d501ea00ac0148027004a0f7c485890111ee24245788b0516122bf45638add1ab22b841a88443071e26fc4e18923124e283c5338d3b1b812b1e1eb8d2f15a90f7e1ea8cfa875b232407ecd071551000658083b307aa2b6467d83b100022b141d680fd07be256455289d2875b242457e88f71612242c57888bd07aa0ec456880f515962b1c01183ad1a5e327c6ed8d3a9a4b217c6924d3b8f7634ea67dc3b115a233e633988c499ef2ab44ce43b396020ecc56c83b115a203d43398cfb1b8a33dc5748029004e33e45828dcf0d9229046b2892908862714570838d1ab2355267cccf715d235bc4918a0f0056009447e88c515fa33e46e04d6f805600a40138d6e99ef00ac0148027004a334432d88c50a3617a467c8ae50a82283c49189bf071a33dc6aac34f15b933e601480270f76355457a82431ae236ac56e8a67079e249c1a689c3071933de0148027071a33dc1a68ae119f20f326b2c029004e36ca67dc3b108122b4264fcae500aa051c0a281d501ce362c5744a3b993e236a1d9c3b115a2100c33988c501ea242c48088f712122bc45828b0915fa33ec2398d7b1a9a2ba456e8dcf076628ec6aa89231aca2b92697c7bd1bba2bd41d9875710be34bc6d54d9999ba29826aac7bb1b3235526eec7bd15ea36ac6edc85f14ce23744938abe9b33366457a4dd980ee120c4f7c949150e27ba6ebc2370f721e6a6eac76911750ec61d88b009ba71da4415879a8b9717242e54dd1867a12f26dfc02b004a36fa6e7c02b004e35126e6c36308a20e7a6e5c3f9069212f24a6c077124225326e4c4430831371e5368ab9141937164858af09b8722e43fe4d8d82da1aca69dcdab15e90ec607a83b10236)) (q (ReplayFast.packedGroup 6 0x3e5e23f89b09f27062c1c5493f80b6294c49f4f9191621df27c6c1a10ea53e2e40488ca9ec71aec60a4f47951e2a4452d4ef9954628442a14cd79e8e22424e6cf91080e3d8c6018ef917ba23dc48489011216308c60e8c21182e18047c98bc71f1a19cc5ca83d9139932667228ab781fa24b24e6cbc717ba300c3008b2d16d22bac7c68673117a2e5402989cd112e22447978329100a206460d829b053a30643b481fd1baa08d464e826519320c8c63349cd869e2d9c5748b2b151a2a2c5448aa3155a2ae44e089cd14e22aac55b88dd11b611fc240870900ee25145538f8b1272090c14c8211071a0e24065844919ae016c36688c89f1b3e3460c8f958f7a23127c6c81911222a345448aa3157229c455b8f8c9f2724046108909183a101c1b18f651b9a3064108881911222a345518a650efe1d5445d4f9191ee24246118f8f90be30727c6cda10a363d867b088da940313045004f639ec6101c60f4915922a0032500c89311220cc42cf89bb09ee294c5004f8b87721ec407a851b1aba236a7c4c6bb1259245e198805b122e26da6e1cdc3086527fe55089fe9f0f0c0c18083b49f0b0b0421949fd954e27f27c1c0b3032603c27c0c1ff04813dfe027813e9efb081c10284329ef71aec4644f7981fa232a7bbc43d155a2aac4654f7585d210ca7b9c31b087527be12887630f591216430886300ee27bc2424f718b66213a7b7c7051c713db616184329ed714a432d4f698e02236a7b3c36308653d9611b8dcc9ec73d4460f4f618e02195a7afc5290cad3d7639088ec9eab146c7aa4f5b837e06440f44f5983aa1cfa7abc6b512593d562f8855e9ea722c43d64ef9965a2da457583ed1ab20da41e58243183e096c47b8c2304b20444045810f00423d44601852d1ea619ac60b890912023074610885f0c023be460c8dd518361d7c7978a6d0f593be642f8ef91b363a8e4488a6d9d4629b27a9c6570e0223143de87c31832307442f8e791b353d463e38e6e9e9f1f1c4624f4d8b16137a7a5c75f18353d264498f4791963d1669f8a8a9e87142c3cc4f41887610cc0ca8c969b73114425e484b907e36e2424c84900da212a79fc33100ee250c4da4a05954a281279ece8d0f593cee5518a710f593be65968aeb100e3be460d4f3986ae11e420c4f3780d601a44264f35839a07446684f11955e29643678f1111993a9e7538c749afb35f45384f338de61bc4037428b851a0a2c2b34f31896612ac1e54f2f8c02215c40488909e5b0e8c1cf819f01d93cae2488105079933266648f2980661e72793ca97116d3c962998738996b09343af8cb49b1f08ac3cd4cd38082363a520ca4119a6297c54e4f23805e00cc3244f218c3e392a78fc21d09e639a278ec7b50f413c6e6c8838a9e330d441a78bd89e2f19943234d0b843a342c73d4f07968a022a771c1cd0cbd250e55289429a17342c1c44ed389aa164a6ccc7ab1b321df275dc02f0066192a755c48d11d939d61a883889cd318cc68b87809caf12741e94df984223362678ceaf0f5532f633d8cf0991720642798a739192368c3194a3d954628f24e8ce2d119125965518a6492472a8c4b2447197022404238485194e62afa238c4711702017403086650cd61bfa238cf17170a2e04376805f00ba1ad432c80f51e3632f45ac8851124611c471f8b611d662abc55189cd16ba0d3c04d809900f601e446b8479094e3aec1db49239dc61bb432c8657013602645678b111932136426986b30c92109c2168e750979214635a8ee317022e1478b8b5d0dda196478d8cbd0db22dc432b809d013601ec03c805f00ba2b3c588807d00c2274408188bb1cae322c26d816f0a5e33c45ba88511d6e2e244458e69124637e272bcf19117527465ae8b59069e196407a807b00f2017c5678b1100fa01845a8811307b202dc47b8b891cae0edc4e589d1155a27d45558ac31d66232446688dd16c2201421e8855124a3c1c7694e5780fa01847554cbd9dc63c6c5c086ed0cb23c5c03c8b110d6a3ad465e81131bbe192471f8659016e2d7403e80611cae3aae23984791d562d8272bc65716ba242472b4eab924a10ec45d87f90d65395e5c2851b1cae23741fe88c507463aac3ca8b749e372e0402e806112161bfa78bcb8112162e145c086ed00ba018435a86ff0cca334478b86569e33322c26d8e349e2f199448488f717123a3c0878b7d0a363b9c5ba8cf11e2d3b9e40c8ee69e2f01745678b1100fa14bc6dd84db0c923b1c0754f15955e3c4e5518a109e23061439d4f0f8ebe21a47334f0d93ea2742785c7690f313b4e45d87fb0ffa163c1058ed29e13007405b8e349e0f1acc3fc84389e0b1fe421d4f03817605ba6fac757103237d2780c36911753bfe20284bc9dfb29bc40c8eac9df711cc46e4ee39dc62e0277ccc8b11753bde10e838c9deb146c32b4ef381ea3342778c75710be33be45b88db19de2a62771c9011dc53bbe3828d5e9ddb39e46d04eeb91be3b967728abc9dd3146c6d04ee791922abc772caa314e23682771c05d00c21bec770c90b17013b7e23983ca9dbb0d8c6ea4d259a4a2aa2678c7bb19e13b6e42c8ea71c8933c604e809719e13b6655f88971daf2a445474ed586c622ea769cc9905893b461b388ba9d9f1edc6d44ecd8f6a2e02765c8071c6d251e4a3807694e72a4453987aa9d9301dc4a48a871306) (ReplayFast.packedGroup 6 0xd9445d4fcb913e229c3fd4fc98ede22ea7e3c5090abd3f1627f855e9f870d9445d8203073d3f061d083a706ca08f27dfc09700a93ef632486470b761bec0ce81490ab201527ddc809103230fa7dcc16f0d6131763b485070b1e192c3fd8aa50d6220cc62e4f8197762ff45e98b3518852d1659c8b45103230cc35d8c269e4f007c105859110052d063b7877100412a865508b411191358e58a86fb0c892d36019850716592c5632481a10c891bb637686e116292d2608783cc968b2ce45a0c8cb08862f2c35d8bc8967b13542818b209623006c1b38b1096733acc464881917992cd6221881916322cc66d288ca965b0dcc01f804107a12ca6035816e964b00c401783a696431fec5528852963b2fa452f820507952a8e0ff8aa2963308746704b158d421b94552806e9623038457dc3a307420bd411e4acf8b1e161c35085130c892a8655088c89573163c26f4aad8cf62a9e3dd88c4954b1fec176880295470ba411d4aa197ea1aec5f94a9f8436336254ec73d1e8e2262010caff00412a665758a9895232b7c5484a87960e2a1a540caf31501297e5818a5e94a72c2c5294a4b95f6292a523cae7148d291656d8a44946f2b4c51b4a3595ee28d2519cad7146528c65718a30945f2bbc5174a9b890e358a4f9cacf13e500f6016803c811700c47c04055805a0152028c02d00a1014e01680528097023c0254049811e0122026c08f0099012e01a804a809300d4024404d806a013200cc0190115005e00b808a802b005404540219682008254ccb2d00412a465908020950f2d240104a81966a008252fcb450041294e5a6802094972cf40104a4796520082522cb1d004128de58a8020946b2ce40104a3396320082518cb25004128be598802093e72c4401040818102008203fc07f0041010e021802080830104010403d807a0082041c083004100fe01f802080b727cc02d400d93e6003203bca5300ed2476529891c9443294c510493594a624d249eca871279247e543891e92372a1c48d4a1f950e287a4bccaa112f12466550891893af2a844eb4991954226424aecaa112b92556550895492672a844994987954e261a513caa71501286e5538a1a93532a9c4d4498f954e263a4a9caa712a52616552898493db2a944f649a7954a269a4cacaa513292566552895893172a8c4c5494f9546253a512caad1e4d134655684d092eb2ab44ba49f9955a291a4efcaad13bd25de55c897692972ae44a549f5957229120c7c9f5031d02be4fa80ae93cb27d44f2496b93ea25aa4a4ca5f129127de52f8a4a8bb32a442ec45ab952216aa172ca9105c907ee54881fa916f2a7c45b49b3953a22da4c5ca99116d262654d88b68c5328d43144987946218a24c2ca2f0c5125ee51b862892f328cc31445d9944e17622d5ca250b5513464fc84d092ef27dc26842e593660b920fdc98b03f525d64c381fa929f26240fd494b930a07ea0dec97b0379063e4bc818e929325dc0c7494192ea063a057c94f015d01de4a58076927b252403b405b9282016a49dc93b00b5247e49e805a801b247c006491d923a003248dc91b0019246648c800c890b217c24249d1903227426ccc7571b3131c601c8c70922300a44884fb58ed23ed21e1c36b078535e63af8d789e570fbc7954d5b86c6356a07dc03701f50cce0498332866b024c19a41dd812207720efc09103bd035601380d48663024c198422580520892110c0290441088e014822281ff00dc07f425580720952292c03b0a4913e601584f889ef00ac27b44fb805613ea301c0950c05012e012804a809300940244605812a1812026c0250099034e01380d29cdf1eec7374f8185d23e027c1c3fd1b993d961fc8f649d1f19cc7474dbb808636ea6edc0331bb536ce0198db29bbf00fc6ef461b813a186a297c0430a5d1456019851480ab00f402a461d813a187230ac09d0c29186604e86188c2f027430b40eb805e03aa077c02f01dd03b601780ec81e300bc078434b81360d2a028c03d00a1014e01e8052999f0b4466741e9813207a2089c03f0225098e02082628a2300cc28840f3805e03ca130c04104c10996020826484bf010412f45178066145a289c0330a2514660198518848300c4120423d806208f211fc031047d08ee018823a9eb702647ad4ed3805e3e0a6f1c5af1da533b60198de2955708a411982c692231d5c3b08763001a088c4888aa513192a5e0278146951f16343544a718b1a2002532c6070abd28465568a9719d928062998890808b011460f49cd8b1a17ba022c9cd095a12bc2438bdd091a308c244847304ce2cb45b38ae9121224044858c1d1842305c42f88dd157a2aec55f8aa3155a2a445328a1114e22aac5478a0118321ef47378c030c023cbc60d8769112220143cc879b09c208ac2a28265008a0a6a500c85f1b361d5c40c8cd91b42094c448877d11960b7c3008a0094ff2a4453f4fa1809e052253dc7f10d61270655189c0928b2ab453d49399f4a21bc03b8945154e24e47d08817102a016a7dbc50109bd3ed641987fb0b5e1e627d9c0c1024d3ec6416882f00dd3ebe15d84329287250c03b4fad90be225a7d5c5810ff53ea617682c6939b273460f4fa78a86151426084fa9f4b1b3c7d1c44b11993e8646588c908961124366805a9f3f0c4418783b49f3b12047cdc70b11bd3e66065844b0715))) (q (q (ReplayFast.packedGroup 6 0x24fc20e8c6d135e1c24157893911b5379e6f38ba0a26b143432251339cea416c897c2131909379e5808b431bcd3f5e28386449bcf1a246f38fd68f4b1e9413b512d86a2416c1c5891f014244ae4b9815a9faf11e45f4847d08f63e948968abd13c2110c46588051d661b34239868906a2103c084912f11b644ac42a89391926416c16b8825137a107454a815b0eaa027c60f8b031896310c333907107de1ff47eb8feb040a0f426f3ceb30d9a110c4658fa508f2379c5f45131800e002c3144de793c211ec23e8351225a44bc8958c9305ae379c20e512b957a29644bf912b18d944be3809071183d44b655e8a5912e625b449e897d0e1244ae2e581dd0e7d44a62778c12a24f0d445578aa91382262c4ee8419082e07e43ef82af00ae08640ad80c9071d44761a88443224a342455e8abb138234fc4ef90c720b63acc20c86d1223a25b449b512586a2110c49e894312e6449475988cb0da21b4c49b8cfda0b60b5c67e89bca24b0d445578aa91382277488e8418a24703441c751218ce641ba88fc7090e162eec88dc689223544761a890c7071603240ad511b8d923acc55789c1147a0d442218dcf16862dfc636896f222a056c0689119871e18d488bc21321fd445631180c90c6914e65d483f1162e2b545a9835121ba250c636894713a625bc4ae83e1019e37dc1c7863b0c4643fc07f81ef042e10745da815b1cde076c5d687410a720492889c4730e02236408483d10cbe090c888c51b0f61443e3648eb3156629745548d07155e270451e847b08fa0d442218e75218e416c67a838b042603245a18b7f221b441c86ec70921b9441e4a1910718d9442e8018738a213217c5e85107926e13a448a510585ae1072881c75d0eb62452880d09b1bee43fe31086231229439e05380fe8e6f27144b48d1d1386284c65280cf008e13cc87387371b1543f6270879ca1f71da43cd4e618f6a314c42f824d1cc2237287cc205058934ae4e58abb076e237c07a8d2aa1ef012c13d50f5937a31fc65150f386d60db452950f18eae336a877c08f012609fa876c2a3083943ae42f8c50a1d30edc5f450e789e618cc4588cdaa1cb0c14187827689d318842748632a04f0d445a18b7f21ca26f463f89dd076e409c0538418a1cb0d44863838b01922d0c5bf902721ca272a813c3b71f3e409c07d50e593be10648578416a1c721a415750e18c661d54270879ea1bf17ec29d50dd8b961ce286dc0c90c6d43665ae8e8f16a1435e0a586aca1ab13cc3c250d388120fc45c750d189e618ea867c5ff0e7943364498891065a400a865c6210eca262a864c77105721ff2863c351088203441c550c58032005402050c3871605f420c50c199462faa85fcdb518d942f64b789a9055e1074050815aa1771da441a879ea173011c2a250b7903617fc44850b583ba1cf2859c21d0f0942c63ab8e84949f217c62946d780b6293c36b50af861635a2856c5e51bc542ae8518418a1531d843b18c6ea14f216463a50a591ba428e4f28ac2a1431ed484fc85f186d427635b861f06a234546fb8213043228e468889f5152a295c34c86970e7205440ab84cf0b32321284dc6cb0d8e324a82dc35120b542661c69097916218c43c050958bf61512849c85f18e9424626384f8a11f084c10c8e0aa11b284c4b3508b871a4226689863aa10f196c32c852d0e5a021412f508587ba34560678d151bed420e3108623122542063639060a0ff39945cf4c8199020772725c61f0d6e392a83ec10902853bce3808ef2a0f721a446e50798c4e246276dc8070c023b6a83bc60110b2224283ac985126d41ce10e8e8594c6361c3c08e85071941c6333906f82121962836c76520d71894512506983ba1d02833c24b048e31ba832c6670c89418e35c90618bf61ce282fc79d0f320bdc11d505d82120f3282dc43f04320e2282cc6270c4a0554637505787e22f6a82acc490c02302a829c98b0d2e1a6467787610b3217140a8857720a3286449b504f94ba1ce2826c0cf0d6e18d2825cfd508f20f5c1268e619cc24042824c7b50f35411e23c83b699df1d7c4348ceea08b2aec46d50438ebe30fa820c32d112d40fe4348c3ea07b11f423d89b0a07722e41e6503982ae321281bc955127540d63008542a0670254048873ea0632db400c8015002e28ba817c4f9001a280a816c3d7194540ae1a88a24a05327d453c8de50fc5409e4ae8946a04b0dac12f50239faa40865128abaa03f077480ec91f1305406e0ee8577143e260a80cc7571a59405e48c8a1ca02b25f40ee5013943615da808c3570769403e15a87fea01b30e435d8c2ca0171ca43958018a013177c2f48564a00f3fac26d865a9e830b0c7a05005960230e45a18b7f18a22e8439d873903b60764801c5ff0bf226c2800c0e908ca0e827ffcbe5101e2f8a7fecc3d0d7630c27fdc1c503d13fe6425806f1fef143c3cf4ff585863ec43fe4ff39f621fea7f8c0890bca3fbe4018aa505893fb62f485e509bd3fae021803f0cb53fa65cf8f2f1725385e3af8e169fbf3f7c7f3cc4f101e311a7f2cfd517ce39145f24fe390ae1f827f0c1cb02dd3f7e6278fd9188d3f763ab880f0ef93f6e5258a351fb31d643be4fbb9f7631244078c409e5300c47944fd780261da43768c5c9fab11e446f4e0f988e2efc7078bec9fa717b43968fd1810a22227e7c7711f9b) (ReplayFast.packedGroup 6 0x14ba8cecba114b2465e384870b0e02042432c867118ae2d0c607890318a2219c3008943232d466e89c919d233544e672d9139174146765d080d1088211cc380840f021219643388fbf07de042432c86710cbe05e452c83cd06d60db4078813f03aa1d044a0814b0d6613645238b2d150e18044818afea3371c045a18ba1021219643388a5908f61c24385894312fa07743a08c57181e4666300890318a141a68019068a32f25f48345195888a232c16b8416a32721cc4f7519190ce41028c7c47d08f631b28c6c3f11781462e2e585d50a85411e1ab9046a313237c23d847d119a232439c90dd088a168c4d8518785460b928c2c7012241460e2d6861496b32d6400a8019002e29128c0c21b104a33628bfd011178145f62f58888a037304c7328c54899f0554267873b0e7207742e2897d20361d9c489508782120f441e6836b06da421c596501b8c661cec39c859f20353d8e3648f628fbb11ec23e8351183e30b48068b4316fe187c3828eb3155e2aa4559898b13ea341c52e86970d32236c2e887dd099e05444a6893d1446260c2bb81dd0b321cf280ad03321ba1cec4a18183202945ee8ab80c122f31c1486e873918da324c48a85990c4a1a5a8bbc3ef20b945d635d87051d6603f446f51738d923acc5548d071ae2237a8b8c5771446016c586800ca2df166439c510fa21e307a8b6c1b1014e056a8b5c38b017e3acc35a8f16a2d30c34181827ca2cf06cc8964d6996de2bc45998351088633f45578aa913822774683838b0832237446f8d0902fa028443a81b51ad133f61a884431d66232c2d48cfd22c606040c5841922cb0e2c4e089e0937f060420c418786a2110c75988cb0b5226fc8b1818703163e646c8812ca2c71b5448f8a4c937f086482d82dd137e09fa8b0c0171465457e03882aea2bb2fa47838ba09e370e3c05080d49e0f2e04581907122a61c8c38f848f1e0d364e00b8a5e9a672fa48a28ba09943430c1a884431d66232c3668cfd1632237c55e8abb1582248c4e089df14ba33d473a838b0832105c10980a12066324c49d893f22b92c6675986b506a2110c6c98b1900062d6c3328f171a5602fc6504b19800233d46998adc80071c2c22188cb19fa3acc36690c306a22c6448f8003006e2c7c4b983b702b6272c4ef84189b273acc39987010d6a0d442218d9322be023c8388f1719a22d3c05f80f51e3604aa8afceb30e661c2c3808443119633f436690c306a22c6448f8003006e00d44b9907102b62c4c20c812b12462782861c3510886430a8adc68906a2110c8ad8aaf155227044ee8d0719ea39d482d838b0832105c46e88df04260284185870b02b625c44b98955135a035415787df131625e40028b7f215d456e344835108863acc46586cd19fa2dfc8ad915ea2bb44b45158955135e45728adcb0122b5457e46f8abd15762b0449189c113be297467a8e750716106420b8c93126e247c10980a1225a28ac4d3895722bb01c403981b10352035415788090e7e04ac02386049b27364c8388ad0a2b72d0c58c50c39f4a2abc55489c113ba430a8accb6715d21a241a8844322b2237c55e8abb1382397c69f89df076e3acc20c81b10d9a44b28accb2b16ce2ba43448351163242bc69f8b950ce634aa8abcfa51b4a3e62857c7090e160d442218b19155e2aa44e089dd1a0e0e2c20c841711ba03048574b198e121c2c1a884431d66232c3668cfd192624fc6368a831632237455e8abb1382277c896841896330d4422188710616219c20b882713c2270458c4cfd86a233f281bd03701a945565598a5d0e7541863669060a2a7199c8a35151817e0e3a8a7cc93228231b28a6c8691895452e10c838ea29325fc63681dd0bea1cfa8a3c109079a35941e8836b06da19142698040a28b1c048385143963e2c9c59b83f1155915ae23d847d06a2110c38488d9128e31b448c8c93217a15ac40a87650fc1450638490dd0b961b3480f873e9f671f6415743b1804e00941d881288f4b11ec23e893d18da25cc3d2495f88f611e423e83510e121ccc49e8c6d1b2625cc4af8c9305ae10740ad90e71f651e9675986cd0886232c7d2847d06a2324c10c82d705ba10740ad80ad0f4a2a5289fcbdd22422e5262ecaaf1d661ad4221835119ea0e2c89b80bf1e2e2caa29ecb7f18ba2abc4e08ab314ba2aa468389dd156229fc72d8f130a7944f628687a0a27704240a2453d88860d441c5847917d214f43678f9903062e8439d913987de444a29ecc1f088639d410983510716416c67a868922721ad4366853ca27311e45f48b4308f611f41a8844321ba251c6368c93217a205471c8b430e0223648388ba1018224643b2856b0fc131767598fa50d6a1b345bf8c5d13823c4c29e50d78c8e307a29ecb7f06a233d482d8443071602fc6498b1908f611f460f8b43188631b4323864b09c2143460785f521ae030402391330a3a14f286bcc1f0cce2e826f3c54516c531761a88de718ba009c01283b119ea42fe4e28969025131765a18abd13c2110c46588051d661b3435a8fa508f611e423e840f183e2c0c5f490d711b6215449c8c4b217e0b3c4128c430ed2317445d87fd06d60db404082c4a17f2af423d847d192642fa86bc47b08fa0d4422187010e1231b464982d721ae107289bcabd13c23acc3668fa508f611f41a884431cea416c89682131926)) (q (ReplayFast.packedGroup 6 0x2d0c5808ac114ba2af44e08a3d019e0e2c1c6843d043a414c62191a11bee33bc35a90e718954686847862d0bfe1ce287ac01914bd414e31d86370d8e423a1efc36d1175049e1398abd1e2627041a8840f07be1c043828bbb18ae30b409386e321ea1ab4481811507ba441462891a70c96198c2708c0f1ea7180485c43df84e62afc76b8abd13820d448da8bbb18ae2c0c5c08c2d1ea62e848258be912063144829885f059e10fc10c832f1e660e3c44b8893017e180440e8c0f188619f41ef505397422dfc5a18b0118ae2afc76b8abb13f2277c55e8e5b18a2217c8298cef144a17646408c4b0eae1d8c3b086b50d72310c49b893f21ce244c5418829087a055c866847d0831414e45887ab0a3639fa640cac114ba2aec4fc8abd144a176434c90530ec61d840ab815519021cf280ec66707de04248db84b1028d176635e91a08adf324c49b8c6d122621942b785d8a00b1cec39c81ab03ba17fc80e4f53985a2eec4818f5299e733cc3d54f5386a22af44e083dd1282416c628885f022a2dfc5808ac114ba2aec4fc8e5b12ca3bdc607866323961ad4802873904963d4c8294ef787ba18ac5608a5d157a3c4c4e080470c02418c85c87391276138435a89ff0c963e9c05f8ef6a38f17a439651b598ae2eec8e491c71742103c8da51cb8c8a44d42708e4f18851b5e2d486d6a393412c5f451c784e618ac3448bbb07ba240c55e89c120b6250408a86e31d762b0452e8abf1dae2aec4ef89652392314482d8b7f16862e04580835110be471c866880511aa10f468f84190b2e44b28e4cc51022a2dfc580807103b2401439f85ff0dad471e6288b7f16862e04580862b08fa11ec80286d70b2e16942d48d1f219a42cc46a8859188620c462551b58dc6199c32380db01ca191475d90710e3e042432d84d3236a010a139c273187147162fe880b1121470e1b591c18ee222ea8dfc0471b1604ac06080fea37b0dac65c51a182a21a62139c273234146ee4348c4ca373072c35850b5a00642d28dbc667210d42c610e90b0a36b3f841b586b111761dc46f151b389c242e28d2d1a5162546a612e83caa20b064c05980eaa1d7237c23d847d06a211047c99015071509ce1398bbb18ae049c87588dca1eb1c1461687011a662e841eb866721ea469a093c7010e0a30b437186ad02962dfc5a187090e1611e423d88d9231e34cc5f483dd120631440938e1186a210fc197905b138626f476b89dd220a224a093c3dd0dc62dfc5a18b8116062c048d489c3138a3b5c4b48e110196076c0938d8b01ea303c33186589c23324c86685971c2146a61ee81150dc61ab45bf8b4317022c0c5808351081e25048d38c932006198c2cb8c0f1a3e011c46a8805219a2a3478991a8a363087462251af9122225c16e8330a35b093413e51ab807600d481a8b26a353150c2a2851b09c2197c325810f032603aa8d3c6e31d76191432386ad0d5202fc0c980b302de13542d7838b010e01e421e859318fa23527c9c3511f2546968388b1e9c23347c70851a3a0e22f9a139c2731871467e42f8890a33b11e48378be09aef463c6bb85a11925294623e8711927a2944388427384e635c48d0495f9abe3072139c27312be4682876cd5f1771439e41888d49f2711047c9508b83ba400c39f502790be2cfa4afcbbb204e257c60f4d7791b2463c44885a91925257e5bf83dd0e121c2c38086b50d120d4462b8b0116861ab40a5895f11ba240c628886718da426c21f8d7720b5257e5a18b010d8e1b2c1ee87310e1223648c7909b120610fc82d8c51138626f44e2832f1dae27744b4895f1129409e8138c1ea10b26a415750278d123afc5bf87090e16315c5808b4317d211e41eb8c75204e10fc84d890318da219c6284ebf8e021ad45d08109233e1aa26fdc4d90bc614ba139c27318ae2fa48758c7484e71a2475f82731776307c1ee88df08f611f446d8351019e151c62b8b011686240c6288865231e25bc6fd843f0432416c84289bd0c4643fc4ee82a3083a015c0ad4dfb96862c041ee80cf0a8e04548028a59147a27048808213071909ce1398bba92c720c43cf427384e6307a4a0c351088237ea139c3dd019e151c139919d11b9151e04a8091011e1d04096892314b109ce06783dd0e120d4462b8b011686463c4818c5104e628f44e08df7222e0e32139c7090e1611ec5a1894712ba033c1ee83a904e611040ed90c7128227148738969024d09ce380870b0e1211ec5808b0317022d0c8c789e10a8e2a3452c88d9019e0f741a8910d12c609ca2a3c351059e10fc10c8c9b210a1ab487f814b21d909ce5a18b01019e0f7408a8c932006151c07a8129112e433413985a72115151e5a18b010cb2197c34385470aa2433485b88051016310c7858c4aa21b0d446888d87222a416c1c6821322193afe5dd8ebf2343236c8cecc5721d7240c875519b883a0a7c3fe4ebf983e3afc46e919796fe465a75fd19b227202540488ebea33341bc5d051978e020d448ce89c11e26315c5d081090cb2197c338851b181e465c22080d1218e0e3c13a91990a85465e8ce8ba10e02042432c8671181e197c28d8b431602315c51e91151e261c24385868906a2465c52b890313be3144433860118da14ec4b784ef02b6324c21f8418a33b1c041a889e1233a110420c8ba102960424359919f8cb2197c26c85e30ce2) (ReplayFast.packedGroup 6 0x8748298c4509c246844c587550f3e1e7440287bb182242d6300919e8daf242462990b50dae2e8c8c2909317d51b5e4848c531ae6033c1ee87090e161c044848c53160a2e0c5a3835108f211ec46c918f099e430460886010dad4306737866f188a195c10e851b071a270c6588da0a16b24246af8c529eb30f5c1db4ef7940e1492730c1090ce6051a37ec1090ce61bf2583c601112d1b5e5838601019e0f7452c8a8d112e0cbc84d874103b644346498a0f0dad2c1e4e08f1321621b5e27790b884db1b5c85a8c2f0e0a2c1c093840f1212314c77b8ba30cfe10248608abd1582270452e826d1f7e3044300901d118a2fac23c83d71cc246c45d18351071a02fc7ac426da1822afc76b8abd1cb6259455d81270dae42d46178ef71746102433f890918a61c141a89107155a311410e875710be09b47425107960e103c2398479236e2faa860c1270dae42d48608c2ea1c727d452a4ef79212314c3828b0517060d441ee90c1157a2aec56089c114ba250482d90e31dee3042871c351209619ec78989c11212314c2679112a18324247778c52a1630f744a0905b19253d667ac8148949f1d5467449bf83b226c23eec5dd0c311b5e09383510fba42d48878abd15762afc56089651382397c7898e5b1dae297448490c11746102436b902d17d51b5e62989df160a2e0c344862b06a246148588a4f220e438c1368c110c02399444886d7088226fa136c62b0a622ab462287571dd642dc6cd8781098209b427b889713f617e4502ca050a4942c68c2867f18a62c145c186890c560d4482d90b1149e30443008e6511223e4c36b50c186a20f748608c5307e21994889c3dd118a444c35a90b11822011c3008e650a863bd63808ef4a1632ab48588c44a2270f743238645017e13841c6821d188a1eec7a98c10a21f237442f890918a542d648081269d7f3f8435847dd824e11cc23e847908f61f7455e8abf158225944e08ed714ba3afc1ee890117d62e8c4848c5310be461487183dd174619fc1ea8351216a11041c780bf0316060c324873d09c218046088aad21eb33fc62250e387aa09c410e90e3112d42d61ea910707ba2e8c33f8b0517062d1c1a890f52169441e19788971126180440e8c11155a311285ac3dd174619fc5828b83168e0f5480190b5112e1cf44bf832904e2075464984bd216e10f4622838f155a02fc7df8148a1eb1a2431586b5220e191c05f843f86a210fc8a54ebf824e1f745608a5d157e3b5c55d89df157a270423c847312022fac48484cf18a643d438088d91d7e41c45d150f597062d1c1a8847b08fa11cc344862b21ea217c887911308820e2c73a8183043a1cf4871cc450c02438a889d05b06a233d480190b5219a225c39e897f0652075464984bd101610f41c58e75042642f2887d05b06a233d47c991078dae433287acb83168e416c1a88cf508f611f431589412006217c86686d70e71438e5568c109e0f19ec89a47dd88f23c1c3ee870112022fac8908ba29e0f11e423987dd0e02236475fc115121224042678c5317d619946688657118a043c28d8d710dca03ac32484d30a922a1c608836b008e18042a183cb141a090c66e87b09ae33c5c88286ac8fbb236c4848901149d14f68dc86a8899f0fc4139c90117d5049e0938bbb187209cc1ea83dd07ae2fa42678c1f0a7a30b43ee91748a7b30e43648eb3156629745548d0713ba2abc72d89c1147a110c1a8853d11be237420c84171a121c2c185911a8a7b2e845bf8b43160230e41a8847d08f6444c80a90dd071e18d488b918e899f2eec093827307ae0f7461c84431a66133c8068eb3155e2aa455989c113ba341c29e4c8190561e62267cbbb024e09cc1eb83dd07aa133c55d8d3f1d661ad48ae44cf9776049c13983d718720f746998443099e3acc5578aa9156627044ee853d94ba237c23d847d11b62dfc5a18351202a437439d838f231e250c1098219135225f40ee817b21c61072267c127177609cc1eb8be907ba2e841ea86b51e0d09ce61c8bbb08860d44139910f183e45cc3648eb3155227746838419082e237426788de84e72dfc5a18b0118722eec221835104e630b4806870522ea3acc23e847b155e2aa455989c113ea341c52e8ce10716416c109917b2029133e185911e84e718ac29e90c30c5614f48ad4127987209cc55e8e5b024e2eec62b8c1f19020f541eb83dd17d22e8448184cf1ae2444c75f9106899f307c5d08b4316022b0452e8abb13f22af451e835121ea30b430f86b7144a176434b8699222a133a87acc5110be2af472d90f4a2731e7c84ecaa3100132060938273183e2dfc5a18b0117762af44e0835120b644e46b88c2d0c3e1adc84e8c80a27309cc09383511776315c60f8abd1382416c863890318a2469c3858709236a2e845bf8b431602396c1228be91d7e44e4883d19721e90916384870b1382431c82d8e5f147a0d4423c83b5048a0924636909b222a441a8dacb7f16862c0455f8ed7157a396c4e08a3d019e0e34108821d0426414c42f8c43220213848668c6d100a092c3cf87550f59469e5dd8c1f1206314455e89c1218e396c1a8904b10be2fa48d38ba121eb0fbc08490f50eaa1d7c3ab8c4b188620c445d836d06d6297c6468aa30f361e7c28087d0a1eb2e043d587ad0a36090c32f83cf07a21c8c38f836d06d6123c87a51a796fe)))) (q (q (q (ReplayFast.packedGroup 6 0x260c46d8ac114ba422a2b5c5210f61133e221835107ba133c5578aa91382341c1c588db019e3e3a267c35107ba455c23d84431d66232c36686c90d762ba45b38b2b183a2024410903d127e21944d788db157a2aec4e089df04d733848b38eea806b21cc29088511b69001628686488007049c1228443118e0d4448480050e021c140018b6d1856199401a84cf172e23148388fbd17be02fc23c83d70716361c69540358e0a2dac5978aed0e121c2c1a883dd22ae42bc46c86d7231e2abc55889c11dae42c482d881f2199000e38587051212110c1a88035135a000c13583d71632430c5578aa91382397c4ee838b076e106405080fb1a8245b2135c7090e161c14380844306a215ac8d2826b1d662abc55489c113ba341c20c841711ba219c42c8077127a26bc4b98aef02b6015c0be82af04260e3a577c007014210fc157426b8cca110c1a886b50e62191c05f885f11ba2af455f89c11dae0e2c1c78271112d000e33287050e020d4457e8b7b173e09ac83883d7000634fc69549ad8cca1c24385870108860d44207847911b2434c135856b234a26b47598aaf156225944e08ed7168a317457781791f5a202440c865719a23d645c78be517c6041c0818aad02de352c359858f0a5d3d663328cd10cae0424088810f1eb22e740b780eb0a62352c6dd86489f5b1c0444886011eb241c45ed8e6f1cf62f8a7acc6651726195c737851b1dce2e6a62ec32f1042224a5a2c02700520e3a577c47b200640f44f1c81f112126b623c84731e461ad44f187310d9e1b34380856b11b21c248c7903d15de31722b5cb4f20e22d6a135d1a3173d00d638587051212110c1a883dd22ae09ac01a8b19155e2aa44e089dd0716338482d8419082e0304109815b12e626b468388dd10ce2164157403587ba2cd41a89157088611e45a28eb3155e2ac455489c11e263b5c53f89dd19ea0e2c670905b0182084c2b5803b006a40d48a1456b91b211ec3858705200615ac650c093112d2d1608a87010d6a35c2586d18f207a42c4577c32f1042270c76b889487630304109856a84d70d441ee9157022a1c243828701167e2bf45bd8b7d15fe42bc332865719a211e48c7851b17ce0fc408788c51ae21ad437086e51d6603ac0378aaf0c920b3c78984e10a92324c86f8c0c800b0914221812706a2103c002826b0762133c5868abd15762b0472f8d3f13be29747598fa515422d1436686bb10422bb45b58b97126e25b4650841922da2bbc7ac8bde95df1aec5778aad1f7e4072650c6cd0d762dac5768c9312fe2cbc23e847b21152c366af83b08e670254048873c8daf103c7598fa515421b3435d882115da2dac81e44cfa1a6102423c9175172d0ec60938245000a09ac484840f15fe2e7c615867f081245d42398479210e2f9a135c90908860d441ee826b099e0f7459a862b11be3f5446d8e4510ca0ec459791430d7639947498eb2876311ec23e835107ba455c36b892313820ec482d90030e661aec562ceb30f4b3a4c39c473396d61cca36bcaaf0dae09b635d8eb284d70d441ee915708862cfc57e8b7b18561aec8ba8eb308fa11ec5578aa9156627044fa8d0714ba0e2c670905b0182084c8bc4005824e2424315824508861a2413687a5157a2aec55f89c11e26396c69f8ed71d663e9446586b50d9a412c410881920a609ac01d8ac5161a001401a8b13166e24ec33f913513fe2c9c27d86010a7d09ae22188cb10423acc36686b51f4a1a2431583511f5a32843328647017e0e3c014826b04e2217c3d887ad112e1d8404a85f90c0224ec50485249f5b110c46588211d661ad475d8fa506a211cc23e847908f619944f18647200602fc1c5838f04e23eb2801c0952005414e31583d521a611e4650504b86a22bf45bd8b9f0cfe191c05f843f07160e3c49f826b043a2a0c70b88268f4b3f5486988db1212217c3d24eeb883a084c1574c5d9e461ad4366864713c602fc21f8c9293c72b748a98ad08f4b236c42a88df08e63f5457f8be7173e41c48a98109079a22e443486ed189109b6093824508860d441ee826d099f2af455d89c11a7e45aa136c1271212236c8138127048a242434488db10be236c7ea88df06a20f748ab844315fa2dec5f383f104da303402384cf13823c4c670838b2316084c060918f122a42c427190948e670f74670821320b6110c1a8838b08f611f48ab918f200642c485e86cd209e278a36bc47b08fa0d441ee91570886296455790331d66232c4a18c5d0d9a20844e2893712d20ec2267c9e1155e44dc4e189bd1342284c8c587a484db19ec553885f167e110c1a88afd16f631046da8d0b231e208c4128c92848b049c122890117790916093826d120230844848c53160a2e0c5a386d7157a28f449189c11e26396c7758701099e30443008733174646145f583d704891cce1a883dd019e250485c8d8b071a13bc399908f1bed133e4848c530cde195c28d885f1b421ec4622824d099e39ba775cac114ba2afc76b8abd1cbe2c145c18b4706a2414c5d1840910be3bac7df8c110c02399484088970e7e1b2c196832f03aa324c8a4847d035619cc0a381091eb22faa775c4090d0a43048258beb154e3114775851b18c9430672d847308f22fac7378109188a0f441218d9aa0a72b0452e8abf1dae2af44e08a3d160a2e0c5a3835107ba033c4a0838d0422) (ReplayFast.packedGroup 6 0x2e945c38b4b16123994802873b0e72304c0ea85ff0ce2247c4c181dd035a0edc5f683ef0212050c05f838d211e18d229cc50d04eb198c322427189c214347a98c12848b199c3234127824e24240018127120230ec5d98c37048a09c46b98c1708862dbc5788351157a2aec4e08d3f13be3acc4658419082e465435f86d10da620144048819053e309448f893f186a30cc4b989af0ed232344008587087e08441c780c90c5e056c4c5807103f307e47d9427184e21c0413a83dd07ae2e648388be084eb09c4315844306a22cd46b48c330cca09d47598aa91a7e341c69588dd17c24284748427586a21ad43478f17083202fc8b242718c56110c5b78af116660d4446f8abd157634fc4ef8eb31196465420c8417103e06048b1893702ae1a4c4c581f90ec2244a122c1270006240461b8c3b176611e45f083f1048a305c138870104ea2e64339919c84eb11e423e844316de2bc41a883dd05462cd44e289c7186625a455a8eb311961b4436988211276247c4ae898303be39bc8df8c0684e3000c0938901187635841a884431766305c5998af116de09d41518b9908f22f8423d8eb311961afc36886d31042202440c903d1866219446d8abb157e277c76b826b0a3a3efc60385f7112e09c40848673071e02fc0a2451d8d0a2a9a135c93f135e110c1a8826a84eb110c4de89c71a0e2ad446d8eb31196219436886d3104240f2122c1270006240423c8be107e230dc61d8bb3048a1c0413a8eb3155e2ac44e08f131dae147446c844316de2bc4599835107ba3e6459a838b20b630cc05f8aad180e011c29c903d0bfa278a29cc5d30b9214fc3328e7c84eb1c0413a851d973219fc8ce427591b22dbc5788b3307ba2cd46198aad180e09d4386868f0d8a1b0c8c78e11192509d602383dd11b218ac5b78af116660d440c38aaf1562270476b8f9920b6458c6bb85f30b522242122c1270c56000c480847917c20fc42398c371876110c5d98b6f15e22ccc2078d5f157a2aec55f89c11a7e3acc46586b5103e20844048819186a30cc5568c07048a2e6433f87690c8e191445d80db06d62d32122c47b08fa110c1a883dd21623e64670838b231e458c49d8213018217dc48c851d0add00de63688592109000e09382450886000c01b8baf0d923acc5578aa9156628f449189c113ba341c52e827511ba217c36b427586a211f423c847b175224245dc8d5f0e021c148908b8b019e14e41c5403780060914093803704ea1b5e4848bb8876316bc3584275a2ea35cc56a8b5308860d4455e8abb138234fc4ef8eb31f4a232c20c8417232a1ad43668809103224ec48f893f132225cc4d7827502b6001c0508223071d09d603882af1e2e07bc8a84037824e000c122844308f22ea44848bb904ea2e2c8a2803684eb000c0938909177211e45d483f108f611f458b8ad716aa2d4c122811504ea1c04382870911b22ec44a189b50cca195c66888c51ae2043c35a86e10dca3acc03780eb15620b3c3248ed70662152444b8601175909d65dc8443006f00dc6b08eb2806f2ee423d847d162e2b545a986cd0d9e43b455d8abf1a7e3b5c4658821207a400c49f886513760cc444b4003848a049c0018275121245d4221835107621ccc380870b0e1226b43648eb3155e2aa469f8e5f1a0e237401b8aef169e1b5c33983d71a5500de01b803916260ef44af4aef86a22aa44ee84170616106455789c1168a01dc49e8c6d135e25cc893862321fe056c1099122935b0ec4399870122ea305489f83d721864562399c44306a2237c55e8abb1582270469f89df14ba2d147598fa51196106420b91950e661b343648f63100a0a7c49d8c1d12aa202440c8c1b18321da464688010b0e10fc1088f1a887f1e6c3cf87bb0a210ec68ba844306a20ec446f843f0d920a8c2a3cda51d6510fe1ee843f06a2455c8ba8ae9165642ba1d8c3dd087e0d448ab8443157a2aec4e08d3f13be2d141518ce120b63acc4658419082e307410986cd101224fc89689af22bd0a8e1ee8dee84eb11e448482750e020ec42a3913f0dae0a8c589895fa2422c7a36bcb4f22422d6a151c4790e021c14428835108863acc55789c1168a2aa44ee8a3d0e1211ec23e918f128e25bc36b80c901a2056c20e895f054643fc48c898b098e18ca4afc3511d66110c23e80d10e1211ec49e8983155e27045a28ab314ba41a2428cbe722422e7a36bcb452231151e364913e8763110c1a883dd087e0ec459586c9019e3acc267cda5071510fe5b386c9019e151a1d8c35107ba455c3828443087e3acc5578ab11552270453f89dd168a33841c5905b076110fe1a883dd22ae236438486cd0d921cc45748b0d183909d626789ad0dae2aa468388db204e1b5c5598a5d1552341c46d8aaf138211ec23e8275087e40543648f8e84eb1b5c5598a5d0e662aa468388db06a2110c55789c1168a3c4c51e885112be2bbc02c80d1071e09d4109821d1632350486e918e9a8328f44fe90ff16db262c84886389633462c31a90ff231d2bbe1a8844313822d1423d847d22823b2439d48518d9e21424d6c6d7156629743998aa91a0e236c55789c120b6409c4d6473396ce1b2439949ad88860d444e0838b168a43ac46d847b08fa4054428c6cd0d9240f44328c1c8daf11ec23e84431d663e9446586cd0d922ba45b38b2b183a208481e891f10ca)) (q (ReplayFast.packedGroup 6 0x246440f85fd09c6232c78a90b8968b2e84135c1e720f9015658d844306a209bc3978c5104d6237c55e8abb133e270469f89df1d66232c73e84170832201440f8819101201d41ee83d71702310c6258ba117d2409c3b481e70212015483e8d85017e30b41c786bf042233ac60f407583020d442218b4519c20e2c1098b7f192624dc48f8a2b134e255c157807100ea0cb46a08307225a180c13e86bf008e430a135c47308f209ac1ea83dd16062e045f48ba1204e042402a83cd07a20dac1b6865b0a520102135c47b08860d4486f8cf50716416c05f8d5f157634fc4ef8eb311962dfc35a8f93103e202413586bf21ad444e15782fd1111443e7598e7d0da61b4481e510d8d861b1481e50eda1da357c55d8d3f1d66442e35f8c1ea20f2aa44fa8696a1db11ec82d835119ea110c6af8abb1a7e277c75988cb16fe307c36986d1101209aa875c9e51569437e2218351081e26f44e389dd1a0e2ad446f88db1c8a3acc4658e7d10aa21946258805103e2c045a18b7f1f021da481e81812335434e3b0898aa187055c0a880d4a0fb0fbc83e50c19a3a26ca85ec54909a6144a857c6d90c8d423606783dd218e42c40ef85fd09de362c84690b896372c6c84ac90b04dd3b2e10e8ecaa123344c31b508b8e3a1c648624e039c06421e6db8e44a10b32944c450699dae2242829c21d04f5328604a8ca0a09711ec81ac86711b9351e4228d46a04f0f741eb8ba117d240760f3866d1cb140565458890a00b216446e4fbd928624bc0254fb384fe09ec18083329f5b187c5084f8f86a211048914def8cf21b6435487530b1a161c30b4b1b963609ba6b0c897087a349619484bc966b1b6489a4b1b920a315a137cb3512122cd46b0827117ae2d5c58d8ad917962e9c5e8826f0e021c2c3848def178a18047c78d411286349478d4d4190ce0cb46a04f8f8c021c24385870116ae2c6c56c847908f623645e0894322422e340238f1b155e2ac47898ed72172150c44884e10a36201440c88090cae2f345e78f59917a3c2a78dce7d1dea24dc366881f11913bd63678e61888e23326f7c66f0cae196428d852b0a52217c6f788dd157a396c6d087b1179a09348c68e6e9bdf11cc23c8bc107e204440878b59148a34ae1b591a884df35841388bd1166a2f5c5ab8ad917962e9c6f785310c023efc69588df157a2aec55f8ac11cbe3c4c69f8ed714ba39f4884889711220cb440f88191dea2e342048b5716362b6439c826f0d9e01cc649914884df2e343398b5716361ce439f86b50d9e1b240ea8ec9178e39840d58bc10c8a0d5c1db83bd09c209bc2a249bf8c023994830873f0d9e26fa695c27117ae2e9c5e58d61166a2f446f785311f7e18045ab8ad915b611cc23c8bc107e234ac46d8abd15762afc5608f131a7e3b5c52e8e7d1122207c40c8ef5171a19cc0848e61079a05140ea81e506da1cf407886b5228d3bd63008047217239942a184c10d9e1b24775c4fb13fe24ea695c2711a553b6652c8f1120c224da73ec4451c2320844654def978a37bc46f8abd157e259472f8e5b1dae217c76c8bc1049a387c7088e7c9db337bc46f8abd10be2afc76b8e5b12ca0fc470f8e7d9cde2f3270fcd9b1032387c66c4e1187aa0fc48bf4def96ae2c6c56c847d08f211ec5e083f110be236c55d8abf158234fc76b8a5d18ba37bc36786c9219a2f1c40c8aad179937be4668447221535de13e827b05b20cca6b4c817119535861388bd512022cd26a0ced911b934ae5e8885f17ad2d363b182470f592cd61388bd2961b1914577c4d512bf16bc289453f8d5a44143254271824e2efc4af844318b2242462a8271188e20644658aaf12ca39ea138cbbf18b209c44848c5507ae0f745d283d50a3a3efc6098aef0a7e308a577cc3d0c022fb45d28c590d923acc5598a5d0e820754730453f921214fc62a45f39d261cf229fc3d717da0f541ee8ba50cfe231428e8c13187a180429f9145158914fe1eb8bed0d6a19142838789098f43cc45d4271977e31641388c47166a2c62138cc59088630f426389c3137a27144e38a1313ba297455a8eb31f4a232c35a8c3d0d92308c7838c13100a110c5df8b8916160d4429f8ba50cfe2c3432280db01ca1384283850f14a601bc3b6822f0f361ed462a860104e23bd429d453f987a1b245df8d7b0d6a30f43648c230a7e2c62138cc3d0d92308c40286cd0d6a2e1c584890918aa2084404891f127e313c4c189af0ed209c45d2867f161a191489a80db0a0e304c529860103d61cfc0ee8071035a0abc20b42718a7e22f413887988a7f09c432244c798b230f45778c230d923acc5598a5d155e0d442218bbf0546431c6708211170e2d2c584853f098e17cc58cc90918a9131e51e8351071603248638b8716962c24319898b09c21d54263879d22661eec894453f977e1b247598aaf147a431c82d844306a22acc52e8e5f0546242429f8c5495df2efc62c844306a20e2c05f8aef1f7e2c6258fce930e812c6662c844306a20e2c05f8aef182618ac61e890918aa18046bd8c3d161a19247598aaf15663c4c52e82710e822e940ea840902912c5e8aa8eb29627297439e4b0d8d6a191a577c67b0009257e0938c5b1202257a4d6c9331275257e0938c588e671ce40d787408daf17fc2d388908be7084c84790830bfe25f43a081af03b915be30f86328a7f) (ReplayFast.packedGroup 6 0x1964759874722c924a645c8f2915ee3c8c5758ae709e624a44e189c5194a34748ad915d15ae457c462866b0c7645963648af2a2bf3c8c57580130022003c20583f50c761ad435f86c9145e2bcc38986ad0cd6416c32c515d91723ca457b8f2315d62b9c2798e4ea2b73c8c8ad8aea92533c8c575892922b7033c56991598ce6455e20488c4925322e47948af71e462bac279834d005a004c008800f00620e3410e8ad71216101c14e8af306520d2436480210c7620644944b3196620e2a8aac3af15ed1f76019802d00ce158c3ee8566a2a31024569514b91ee24248a4cb0b228f0ebc010514589ea13b46425143900a20643cf8af6a2832a54554513f8bca1ac2791c6651e4544de297865ea26719843234e37843e38da896c835106601ba894c403224f039c1d04dc79b8e150a892c7c10acd448e236846f00dd413630f904ca23f0594358511d955e232a88dcaaf223325943be511785da10e2887c43505d610ea886c34f0eae39ec1268a6119ba31fc3d683b921db0ed40db8484a1d30c1c0fa82aca1bf08dc3cd4ac38eaa2b0c3be50d794c62a2a85fc96513821dfc4598388a163127421950858b3613da773d0850ef93b7e11b883510660e7c1d1819f00dd360e5b88017002a2a02641c217190529b61218ede940311244fec825119516863ae835314490ebe40c875710be360c46e88db037629b41d787ab1b323b9c5378e5b005616945318d3f151a33644658ca11122063416f89370b961cc44a18b3312162d0a1d7c85f1b06237453688db0eae206401d8a010ba616845468a8b12ca396c69f8cd90efa36ac6cd88c9119613042d2818d05be180c77b85a5048607b423989fd122a13dc311898b16fe0d341d7837d16b62d5c70fc3eb0795180e01d90b08b43217c6c188db0ba6280401d88dd14da06ec3ab8819194222444a1894d1452282c70f877d194a2ac446485a10e62180a70fc5d3098214926c1c85f0eae206455e8abb157e259472d8d3f1dae33643be8dab1b36387c46488cb1942224c16f85a50602063448b4a0190be1d5c40c8d8311b62af455f89651dae28043be4d838a36217c3808d8319422a344b28df516ce2dfc855c6650cad360e42f8819217e224485586011b062bc285fc03b10be1d5c40c8a8d15162a244b28d3f1a0e33643be8dab1192232c46e82df09e2063453690b19926409a857c6610c8942ae01d885f0eae206444888930bfa14cc3be8a61194a341c55888dd1192232c5369027031a0b6c6494a6d90be206418683031b3629b4449508d98fe2a541db83b50ec203dc07c8c709a27110c35f838b1a2618d283ec3fb1b99416e0e38112a04f174c7f7c1bb18d93e4e1db830d07713e0606083550715353e32386490346353a66ad00119a93c56027856299231d7c6484def8f261e542e04de791723fba6c8c50904e9350600b8019007d33f60f3814899eb1c346da4ceb830e2d16486826e966b196c2f48dba9637195c2f58dba958713843224a4d812a023c6f346d58c3e1a62347c0b101d5061e1378037030d138e0f782d3055d07ce1698222830f242c5dd4075a0d22ac202ac1f3044500de137890b006d00060138025000233d485f8ad0806f2c6c137805518a200dc03a8f15030d01d603a8b7f16862c042218351149a1a3a0c3c07516fe2d0c580844306a2061c5578aa91382277468386d519c20e2c20c904b1a12307c10981b509c631b20c3c07516fe2d0c580844306a21cbc67e86d5137a061a03acac31e2a01d2561c47b08fa2dfc5a18b010e5e1c348c7894312fa19a43368661181e2e8460f908d1b4a443a03ac44306a201d4526caaf1382198460f81878546350203ac47d16fe2c0422183510e5e3acc4658e7d103e01d4369891f130619a433681df181e2e8406782a31b22362a03acb7f16021cbc60f86750cf2303c5d08047030d00de380803707ba0f5c5d0906f17d100de03a8c5116fe2d0c580844306a22934386870f0d1e2abc55489c113ba341c670905b082e412c46e8213006d1a3e387870d08860d447598e7d0d1e1b0c3628419192627946368ac3209529366288b7f16862c042218351185a29345578aa913821b541c58c1f017e42ba526cc5116fe2d0c580844306a21cbc75988cb19fa207c36986d5137a0e2c15180bf1742079c52681b5037210644f0907d1cbe43a2526c44306a2447489690ab20951b56221835113ba341c20c904b1a1206d489240758e0211e45f4807507ba466203acc5116fe2d0c580844306a2103c7c08075137a271c4ee8ab51d66232c73e881f10121b54616870d22191b5662586b508f22fa423d8b7f16062c0438086d50da624dc4d38d850cae1aa4356810f09b2052c01f841d03d60aba36acc1f21ae1ab459a910503ce37ba03ac47917d223645bf8b430e02110c1a8872f071602fc03a8ab11dae2934386918f0daa2dfc580907117421924858850d103e303c2fe8890949b0d441c580bf08f22fa461690af0dab307c1518b4480eb416c23c8be916fe2d0c580870108860d4475988cb1f26207c48f903d149a1c3436a82a32331015658d844306a209bc397805518a233ac46f8abd1576267c4e08d3f13be3acc4658e7d082e106440f88091e2a01d2675cceb1e2b0f746a0c66d174133ae86f866121d9138e4a38b7f16862c0422186750cf2303c5d080c12162))) (q (q (ReplayFast.packedGroup 6 0x3c0215007801e401a799c00f1e65212e007884a9f63003c7d84f2d801e3cb2420c00f1081347e0078d1e9937003c64d4ccb801e332a64ec00f193901be007806e992f003c64b4c7d801e31f28dcc1a3032e10da886c3d7221946de2de8512a36b19f407551a9801e46a28d8c5af0b214576175915ca35319947f551a7832a05ba8d2c1a10dee190c31f855ea3470ba41624d7388e635ca8d0c90114bd467e0ce81e89fdf17247f7519b8c3e1c146774c8389ea13b46414683861a1a0a54fccd9153e466a872c24b21ca1eb28cdc215190945fe10b8353071934661f683d0961700c41e64011819e00422a3c54719c100462798d1900212c0e39186589393011c58540238046097a4e2c1110799008e19189c8802712f4456890e802308744e288b319b5003e5818909001e00440098023004145ee273875b0f012c2e28f854095ef1d5c3d6402380462bdc0098011001e240447b8a87075e2c2a7bbc6a915ff17b43fd492990fe1c944764067835a06bc46f406587de00ce0848d5880630c8412f40238046240458140238022003c0098b0322fe2914011892900ca00cc0338031150e45ec585919f0042466c57f87bd1466217c01b8a3107e2121c1e5824304be0c6c7bb879f1baa213a7bbc7550f5a10cc7bb8a6ea33f2424581519d8646097a8cdc0650066019c01887a10f3a1da44275151837637624b1c76912c544be1ad862314493ca63ab877c9e471d042e4860499bf13946424aff802600440078afe963f11741d24aff901220647948a4b0ed22bda579c6bf11992b9e30f86bf0c6902be06480ae95bf0d3c7024ad38d923aca566c6670c912b26160843a946f19542af4a2f8ba61eaa4e4c31b0ff925be160849f08751f7610c912e8e6f13b448c4683922a409a011c0130022003c5818023163d018e06787368047004400780131606008c791402f8f82451a011cb0300464542016c12913920ee2011c011001e004c018896f16063e0c522802f146e2b7c1ec8ad315ee18ac463917b1616018c019802d00ce1cbc37f86830046291c3dd866f0f42159c45487dc8d0745ec585892900260044033800f0e021c1451786a91baa1ab42c9905b0bc6197a011c6c90022003c00980311f0629141a78929159a2b2401186831a0e31fc7ce88db1f3e2b9c52b8d3f127237545254ae79cca242457f46838d9200cc0188aa914aa232473288051e3a2bfa017cad315ee2c0c3418af30d9219cc581868315e6102456f8011001e004c018896f1f0629141a7802f005a05140a480f503aa24240108e6f1f2a2b9c519860107ae09343a083b918fe2952569ccdf16051a0e3418ad290df21bc4a1519989020edc0dc88dea297208c85985a5119138462248e109d5b120407c83b695c71c1446f869908e6052c21a496f92de004c008800f14bd25be0078011002625bc58f4ad388122b4a4b7cae312dd33f636888c895c7004c008800f1216297a569c02f005a33f24b7d17b16162b8c56f847906ae2b3456480130022003c5799199148a45d422182711d5a3acc6f08aaf1552270472f8d0713ba3e746848419082e0c2c636896f1606101c8cd83d915a619cc4848f952295466e1c583b702fa45b28ccc0130022003c8bf8a5e89530e8c25483a4a32f130c2ba518d9e1a0ee28c5c91f13d211328bfc929005e00c48bf4f239e462a628c2c457086545fe1fe83a2a2f723dc581517988a210ca8b9c667022545ae42b875f1a59459e18c834aa2cb1c044764f9b88fa3e6a7c3cf87112d457e3388658a2bb1094162515b8cda1d4a8aac25b091e0f428a1c66d0cb13ca6019803122853aee16087fc9d5b004c008800f0d6a1b2475d8a988eef34fc4648d11144a1ddc3194b25871a1dec31d4aeb83b61d02494c0130022003c4948a5e95b707440e5843692533ab44948adb06c62b8c007801100263ca45928467150e10f47918aeb12162bcc36488cd15522774683806700c61bfc1b08adf1faa3ce4380870502961ab4517514989e6180463a8ea7157a20744b28e5b13161e044f79091a10626341104f2992520ff456d4df58eb61d744894929801e00440098929163f24045434737843a1cdc1c649c5843a271256bced7112527162798cdb071a22c48484929802600440078929138a291c3dd87c115ee00841d78eac938b271479489291e462bac1a6802f005a004c008800f1bea2bdc45f914915e61b2456b80cf15a605240ea8909004220643008b1f119145260098011001e23d448391489beb37d48a8c90b15e544ee42f8f489beb004c008800f12521ed401088b90062019c791843f100a18046fa889110be3ab647b8b0a9beb004c7918aeb0d9222e40188067087e20147568a8a95af004c008800f09e618ec51f8a43194a271c1c6821d15ae1f0c6fa80209e5327141ea892900260044007913b15a63ca456f83d715ae23dc48487bd1616452e8aa8020a2770f7466f8ad70f7a2bda794c02f005a44ea66fc0130022003c8a549c5917a24a67918aeb06ea22e40098011001e3ca457b892907aa231433786730cd62b9c51b8af309e60f6406786c9152218ec1b48909147a2b8c0108aaf167124a645c8f2915ee3c8c5758033005a24a433785630ace231428d89c5019e45424e2c7571e462bac1a680130022003c2038a33043a0e3466f89c115222abc1b483c115c6) (ReplayFast.packedGroup 6 0x1e403e87bd1bfa2d64203829d0422232455789c125424a7c5a852a1869a033c735838f07b2110c5ae836916c14a7e6fe840b248f19cc923529d8a0e192a702cb8108e23c5c5c08e05253a37f404e805d01d602d445d529da4be2dd494dc7bd24e537f692f8b750f7a026c04b8dfca533039c94bc3ff07454a5621e928e9bfb08dc6fe52938886232a948c237251f0fe41cf52738cfe46ce20588c49c0b38145c0518d86d2375275ac7b1069e463453b4e3f9dc22dc43008a8d1122217c71f4e97849a0d3c7708b710c02011c4cf8e5f1e2609f413d83b92172150c1968213098214849394e0591ee2d544848b7d1712217c7708b7124be2dd465e8b650c0238145a8847111222a34711cf132366476a702ce2300fa01ec03c8eb516b219fc08a925f16ea32f45b28ee116e2026404b860111ee10245c4814701ea217c4488a8d21b2397c74b83d71c09497e92f8eb71711483e3ab920ea51b124c1e5528b83fe08f2944c45d11a94a1e674855e8a47246429187aaa50b02fc1d3528385861ff27c8cd1114c63e42940c259079549fe00d80f0a4fb19c40a4510d903244328b2d1650e7549ee00d81fd1e593e467c88632a4f30d3c1dc527789e649d63648de8a4e72c3c0468acb01f203dc63752718eba07b43bf526f89263772936c45711a949ae3848db4a4d321d4933c8dd061a2bda74bc34d1d2e0d3c8bb8b5c93fb11144fe526589c21df292fd25f170136b66d683b8a4c70074075525fa4be4872930c3dd21b1497e1d78e22a4bb3a7446e525b86c2387a92cc80f0eb238243bf843d04220e7a92bc1fd0479495640e89369e77093479d5253853a0a6c0fe8240a4a309941494cad900a32b259ec5071679493e587808d1bb1493600d816ea4971b4c46652498da213bc31952478132025c02e8149028e02c40785025879a40941e852458d2e23242b488050ff51dde3bb84f8a4871eec5b2524190ce48fe23f88dca47b08c41d2523b90ea237291cc4e10f31299e55e8abb147a34fc31988c909c2299a91bcda315cd48d6108827a8b9317242eb8890a467163c354523191121ff2917c29f245b1d7c3f1522b874602c4796522983b21cea913c4db0a5d488625588d4a4370fe4149521587a60a141e6512582da10e27b0c80f0efd388641188c89c0322e41f683cc9be728ac302409d813a2e026f4c8191bd102767b0809d1c4129ce4048a72813b018403e912516ea1da43b5859316f211c403d8079013a2df490d8b711be62e24700870111de1aa45c290311e5e1aec90a4e019be62e2404e8b7d24362dc48928b750ed22de47b08e0111de2e12700c6011e5e2a4c52e8e010e7137ce04e8b7d24362dc48928b750ed22de442b806100fa1dac2c984711be6236c55f8ed71e5e487290dc66b1ec102767b0809d2435222e35f88c8813b44945ba87690f6a027440288fd170a3d843328b690d9223245548d07111623cc5c4488b80c201f48928b750ed21dac2c98b7908e221a46f988da813b027404d807b00fa22bc479888aa43719ac5b851259c463d843378b650cca2da489292209ec338fc4848b7d1ec22dd41d7921c9ec311c47b08b690c8a135c323807d0eda3c1c29789f3243302c432d4f619c463d845ba9219243648845b252258d9224b2910d22116e223fc47a8b85075e2e22910c755241e48445c2885f11de2e2290dc0610c563d849118b7508e238fc90d922119622afc6af522389ae145a910c09d012e3ba42af521b813a026403d807900fa0184380875316e2195c32c87051be6136c81885930d5a1dc405b89f2a4333d845ba9125903248727b0c76916f21dac04e809b012e01ec03e921916fa23f447987b5120e2e145c4888b115e2dc443488050f1a1b2489288c90a5e3d845545219a436486290fc16d0d61486e3b48b7912022e1490d8857013a025c3649217125a2d9455785651cb6293a90dd21b243b24045c2521b8f762d943b48b79242e48664858b70a42f3cbc36492159516484e69f892ca4231804279889121ae1df27b0cd071ec1483e3648deaa41b2974732520b89ae144a904c4d7236d3a5e1a783511d2e2d72903c6a9206148160738646a4071e04459838c9b73026c04c8db8a40320cc28287fb0bd6137a8ffc48723fa064c63b51fd87ca0e828fdc46b18f947e622e8f66a3ef201c3f0495f98ce257a8facbd918023c3c5fc4b0b96160f3a8f9c1a11bb647c600e80eca3df0b0c40051e787460e7c0cf91e6a3db0d8c1cf91eb88b2116c03751e986ca1db41d1839f0f361e740cf85bd23cf0be403751e586de0dc454851e3858210cc19287fca06b0c0c81a51e19192233440f8447126d477e4fb8ac0a3bb1db43cf51db8cca19128ecc5bf034601ba83cc62520f1475e4118e1493db110c224848313da24da8ead0610e721cec2fa81851361474e5ae8017002a006454851d18db244ca8e7c36506ce46a28e6c5851001472e01580290f09472602d8a85104d44fe89f86aca37f067c0754cd58aae376a007c00f19a9448e0079122a117003c8454d41801e35026a3c00f1a8d44b6007912c9dbf003c76f4d4f801e353a8a9c00f22a5431600790c49ff3003c7fc4ff5801e3fd27a0c00f1e81020600780809fe7003c7f946ed801e1bb203fc00f00fd00fe007803e965b003c5964083801e020a020c00f00813fae0078fea8087)) (q (ReplayFast.packedGroup 6 0x111c39a8948a163242c5e5508f85ea10ca844cbc306ae2f02842c5b10b25419e8a088c8a0b71acc354819702dd410603486fea04f02dc0b74d41800600546a04f639ec6305c35f8c249fe3040c07881489fdf3c4c29d4c878c42085c6434f279dc21acc35481970b6e1bfa770c5db0b5a1862766cced0d661aa40cb8ec98b761bfa75bc25b07953a5e19288869d1f000c00b8019002a2a1a736c5630aca16d428b4e55900a1fec7dd4e3b809e0a7271bc04f053538be191807a9c0f044432c407b800601ea689cf63119133ae1ba8cea806f099c01b406387ba018a5a4c61f1a25061e46b8186824f0dd4093457d8ede15f2409c8131c6d22161b68b489107000c0c9806e8df3220c04488848deb1bd403586f893db112c4f64ceb84ce33aa6f5c7571bd500de46b8036990700a46414d1386a2344a0c3c375030d3816014908e824f235c0934dfd8072419a2bec57d240134d60488ec8967b135c59e4cd391723c9a65ec75923ed2e262f68ff0970b1d7c7174b81812a3fba5bcc03b204d2dd63b891ee96e30fb48aa4b69898642125b2c369216107e616b81f896c30c6c87c4b5d8f1a48225aac20b22b92d460ff91a2813b02dc82d409b81b602f203ec00319a501ee00b90c480f30fdc28e400397022de403e807b00f22d545ac925f16ea000c5b28b81197a2da43dd8ee116e202745b083f108122d745a8834f019e39b45c2809b0d9220143cd8799042213848448e6a96c32d845c04b7d880e39ba5bcc3d516c3497c5ba80031cde2d925aad25f16ea000c5b28b81161f0ff47374acb86ae0ee24f9c3e52519259e23c901088e3043c5854271887a02fc1d04061803608c4796405fa41a2b0202ec36f1175000e02f80611702000c02e82711202213a001cb8112122e045be800316f24874404809a8007000c75b809d00f6017c03e88891c0a1ff410589f306e20b1213fc70511b62b0452e83ba8007000c75b84711dc22dc4402805d04e22df45bc860104fd000e0018eb7170201ec03e890912022df45c2809b10122de44448c6691df3bd481e43bb8e0a1aec39c400397023b845b8809d24be2dd4001879900ba2df4300805f00c209c44278b79100a11c4477827f8ebe2df442b8ee116e201ec03c807d171222445458a89128a341c3f08e450ad21c04382920684e3497c5ba88051062491a001d25f16ea000c7668b7c835f0d8408483e9079d026608483ef2049023600d80ea80bb497c5ba88051076491a001c47124be2dd403d807900fa2e043de91db16aa2da402e8a59151a2af40468b5924c2000c126807d00f601e45ac834f1dc22dc4300925f16ea0264402809b170a20c471d8b78813301f403d807916b22da492f8b75013a1e7c1088dfd012f011c69a8e6a80072d5403e807b00f22d647708b710c024364138804712ce284c2a1852111ee2e2442f800311b6237444b81bb0606493a046c47123b62d5492f8b7500f602345ae836107d60eea046cee116e211c48ed8b6924be2dd4300809d161e0234565824d012e2d441ed804712022e1404d881f10421b244028e650e821e7c0d781db0422324c13d89a3142a150c2908c6d10c6410204bc40311ee2e2442f88dd18ea2d8202ecee116e211c45c091db16d2497c5ba87bd16aa026404b8a3d1cb6017413f83d51c0e09341ed8b51120223dc3398b8517120524364885f017e1eb445886349c0f0f5492f8b7500f62d741b083bb9d1e36e4118825f1616395479883a084ff2e0492f8b750f7a11c48ed805d1e26397c4cf89231dc22dc45b48b550c020eec5ae90d906c20fac7478047217213bc2728db9042208c413f827b16160cbc12380f51c0e04a26dcc3611e5a48ac00d8b0a8777497c5ba87bd16aa027412683bb16a2011c13d821112021e7c5c2880501350eee92f8b750f7a2d541268099012e100c339814701ea0ee41dd835716c311cc6dc8b6080bb397c4918b6916aa14c404c809700f601e402e807d16b24984138834f049a3a5c1dc8b5101ea19cc0a080f10cb60074297427196aa01f403d807916b249847708b5d21b2033c023812901ea23dc1f88d5904e22d82930c3d724c1491e04d8b84a48700740b74e538ce2159a04dc09b1c0b027445d4dfd9bfa2d4204dc09b17010a8e2218b3081370d347028b691dc22dc4364807b00f201f404d801b003a02d41b880b906ce0db45b08b5916ba110c4678aaf13820a8c5a88e3f819e0f641c542a3a4be2dd404e8099012e017c09f81410816230c342823b1991026e7708b711c0a2da4364809b06c62d844648aa91a0e0d845ae890916fa23dc8498b888137026c5aa8ee116e238145b486c924be2dd404e807b00f201f45ac8e53248e2d44067929f25461e742709089013a026c729925f16ea2d549238b511c0a2da403e807b00f22d6494f92a30f3a3b845b8834d07ba033c3648b0f15960a8c9508f99088611241098b6106de0da44f98b5d097e490c51c8a3f148631fc4d0896b0a022d940238129049a03dc71f83b504fa247418189bb06654a8e92f8b750f6a1eec5be8e3f16c9490e067925f16ea0274587808d159637dc921863aa53f0f740678ee116e20d34364925f16ea0274587808d159628f44e08df70c764a847cc9243a11e138427792430f39491e7028dfd8812491a04dce0516d23b845b886c924be2dd404d809700f6) (ReplayFast.packedGroup 6 0x138424693970bca2dd49e2d3bd18b14f0e6258c431fba315a9e0c3fb224d4e5e9cb86a90afe007c9a88512a77f41ec62653bd9896310c62b907b1b6e3f729ddd03f11b94ede821914d276d4e5e38f9396a7731b243195397a73a4e5c00f87b70a2216bc3dc87950eda0dbc04486af085e083c2438262a76f237455e89650f02310a9dac3a520fa03b29cec71f27394ece1268e78a763100497f539f987a304c6278fdf21ae3cba9ced39d273e1aa42f190aa93cf31145a38b83177a2fac5ea834f13cd4ebe12692b6a7472e1c5a58bbf188e2f5c8868beca73f4e8c38f939ea75b315473c8c489fd33fa45ce53ab84c6083a9d1c48d003e145c67685150b6a152438f93a2a75339e461f50438eae410a9d2cc5b1cf231329ced39d0f2a4e9489f850d0a1e10bc211816500de4e9e17d83430fa14e9638f939f27394e8e5ba93a18df217ba9cfc7950eda0dbc044801f1e021aa4356857f085e144410787bf04c54e769cb913f0846059421787c90a1201bc3e5822727370d0c17d539991be36dc3be539799da4e4a9cac3af18654e4e38f86a8a7231b24619538f873e0e941ff80eca71b2f6c5f38be51e5e2f829c5c34f22d542a61b19104a11b423454a847f21514e2600a8d92a28f451c51a53878b7e1fea930d1eb24c14e160e681c708754e0e3728f16a70305247ca8fbea6ff11d423b8c6ca6fb08dc9bdc3f9074d4de632d86590bd2489a9bbc24b10da1eb299cc0172671321e66d91150c76321c3194b1f86c62c7a9bad13f1bc61ac298ac06f261a4c529b9c16b0d594dc60428087110d4dbe2dd930ca6db0d7c54a536b91760d941b38042a6d322e41d15367821a197a9b2c66724094d8e333935f01ce191c2dd8f3322464d8611983a6a6bf039c566503982a240e29aec04107a54d6e221929321d610629acc36b00fd4d569aa843aa6af04241f783d0a6ab0c6c1e9535388863e2a9a8c66324bd4d3e12d83d2a69b192458a80eaa697042483883f320164d2612d83d08e8b1d143a18644a68f0cf41495345803214b498d5343894a042c1e953418b1e1fea99fc11109220f4a99ec0471f4d4cee2438434a673005400c8a52a66f043c32f533586860b22999c49100fa0d841f2848f1a820f3a998c99112754cbe2c792b0a65b43e4219532b90fe23b2994c36107ce3ada993c06f0a1e191230bc06b0332185c3a94f2d9e5a03b4034823ca64b34fc7bd532385de0d2a990c6790dd6191a98fc23107454c7611c91e70f3d4c6e805865ea63312744765317880a079c0a14d979b2e1cf2106c7ff0ff60834162486f90e221ba98ac0e307414c4e3408361035e042482e8f2b193e01f2988c6bf0d394c3e45688a705f54c36232846300dd4c2e78b91db033e16f403753098d5a1aa40b2858700dd4c1e22f8faea60b1f1c33d83f511894c0e20f841b06ba0d7c223844519094c06115879c9cf321a473c8e16a5ff08a41cf52fd900a386a97dc2bf002d4be612c87d0a5ef351c46a52f5887207240b852f38912005a978c7011c714bbe22a845300dd4bb6230845f00dd3f460438fd0a5d71d64704880f1d794ba655d89df1e714b9e15b8432a5cb10bc95551fb90f221ec00a4003800647ea8ecc00323b1479e00191e6a3db000c8f651e9800647a2007c003001d448e0019122a117000c8454d478006351a896c00322593b7e0018ede9a9f000c6a74ff980063fe27fac0031fe93d060018f409fe7000c7f940178006005a00ac003002900660018018a017000c8054f3380063cca425c00310953ec60018fb09083000c4204d1f8006347a64dc0031935332e0018cca80a3000c02840538006014a037c00300dd325e0018c9698fb000c63e52e385c6462a970c6210c4631c296fc0030dca1b8403752dd874608a401f52db81ce0674323414d927605344a34f618eb23d8296cc2f504814b5e1f9905ca5ab1dac3b68a5ea5a70bdc1d24d93800600646c950df800608dc86f879d0b7a479a968c24d17c147ae00191eaa59f0be417b83a6a59b038c1fd8fc0a5971b246f852c98cae197c3388112a58f000c0378c9b0b061aa28b0c00300324582962c7011cc94b0e404807512594b062f392bf8d66341435492bd832e409a95dc0b1022517d629085f50a85279e1eb824d0eae08743c08a6114d6337463f892b138e2bdc3d783b50772439413b8389071a17540db82db0312250c4f352b98c8e192c33a85128dd7000c37586ef00dd4ade47092b59cba2bda959c6e10d614ac640087fb063e0b12957c003002e005400c8a30a55b1fec3ff877125570c7416252a983420e82953c0030a1a44d43cc879d162a16fc17b806ea43b101c47b8bd712122f447ca890124394a962f184d90b214a8e00f858b058d4a860af86aca53f043c1e95027838e409a946c809179d49860b28438a4bf14ac32b524f919a104434c5247a43a2f4271bc7c51c6d48765e683af17a948261218af6a40f073405e51838bb6460a900cabb18e947de23c8357077947be1378bc2a347096c6ee515d815605628aac17d22e143e614f87e2a1b319bc6fd50c58cd6195a471c4f31b31204623c8a251576238a39ace991be1031e3648df1156229fc6628cc3155227d476b8aaf12ca2acc40787591bd220443bf8891112613b40f782d30bf20bfc8018c6d1352286c87f8915199e15d40ab80c70bb2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c34740c3671d01513ea199393a726129aa13d4332896509a007c36107ca003c1cf54279d7e123c1668c792786143c3ca86a926ea4be40b1806f068e12ac17d53c3a88231e43ca87891d7e509ca2787b50f7a1eec9e1945d0e2650b2a2ec7012866129c0448de308e60ff4a24843d0e26515c46f8abd1576396c69f944528b2516e6268beb1e1e2ef2a2cc8cd0d92306c7c58c1ca8af313c62d8c231826315490b8c3ca8ab0d449ad54538cbe195c339809ca89f510463c8ebf289a513ca29871327ee1efca1dcc1f189650ec62b54538f72514638993f6a89f5104a199427094e02246f18c790f2a12ac2569449874e4cd435851f5a3ea2eaaa13d441286631e475f94490f6a1ef43dd944d091e1c4c38f8e8f2666509aa26c78927855126a1994492897123c38f9388a89331e43c48ebf2785511e2d784d50a21510663c8ebf0f125102a22cc37186a2f84a0f8bb2a8874c341d254418e424f0aa1fcbfd17a60d4420c543d97fe316c0c38bd4a877303c61c921718a150e61b0922b079d50de5fc880917f550d6627880918a950ce0438de3279550c63af902120f550b69f29427a7f650940c38bf117f22fbc5fd921717e950965e88bc517962f3c90b8bc6a7f709bc60053c391761ab435480bb25f131e675f847309c2503463c937502da108c46a92f90d52122424693998e021c7c99c801927314be66f184d5010531e69108c79281a3afc97c9425284e129c9c9940d27f64f0a9cfcc5b273e31529e1c70108e613849e15427a85a5034a13542f86c20e8aa13c48f284e506aa16c48f281a505c2ab86650f914e667478a3514961d644079398a8570f9457d5425a5f211cc2709424a84f123c38f86652711509648493c4a8371c7c00c80151fd5505e32c94058cae3504087852d00854fee78b93efa66a4dd29c9c0891bc61aa297ccc7926ea072499a92f90e4a125400c8015280a05ba97ccc7926ea072499a86a90b5e13549fd4c79a5f249b463c4fdb847e0bea63cd3ef25f233b49e58ebf08e6138463c8fdb272650943809417284e006438a941b1fcd509e38084e128361452a0bc369282e509aa14cabb11bd509e3b98f00a84b33b43545423950e451c52953939d7e4be49f78fdb19da4f2c3e08515272600627edd41918f333b49e584e1093a31e48e98019002a3a3c28a8a4b146a203c7ed8a6119ba364c3e087c700424584a0fc24d19214fbe24492f8a7874fbc9e152f9a5f2507a64ac473192950861b08cf6a83f33b49e5941f27262ca2a0fcced0d612ca600c80151652145aa0ecc471846313c6098c5b18aa30f43ac9276a5f3488497c5415a34e235264ad04318b2237c55e89651886312c64a8c50a5f3021467686b125f21aa4380847309c2505424a848f2832506e3e393fea83311cc27093c4a66b02cc99a541789ae22eaa0ac08525f211cc27088e90f824f129cec0b7013a4cd40a44fe7a0863f9c46f8abd1576259469f94131f764e72a09cc45189a325462954119f76232a7f3cc471846304c62d8fe7241e30f2a03c3af18a14fae7ef8c5aa5f3145428c801d165115562aa85b50a314bce2a484d30a293afe75f92f9281a4bca9f4c22d05f53afe97c8ebf281a005c18e8325280e1db43ca850d0ffa4fa46f193750d524fac0ca88d5117a01f400b831d0eda083c192836b06ca1ff4390871327ee1ee462b8c51181e2ff462c8c4b17d230e43008809281f21a4753540d83a2502e0e486aca813123c9cb53b784224edc62c53e980364fa49ba53fd9f764ff46225407a80e1dc49fa5407810a3afc00f801b26ea05bc99a940580d64fee9f085129d7f4be400f8ebf27f61db43ca9401280a005c0b581d10d5e378c2c382c30a221ff43db8888a80b0dbc1909403857a083aa00c49f0942005a9fdcebf25f233b49fd86a8a7ff410c9cb93f911be2af44b2877d1f764ff6626880718a54fee0e892f2a7f32ed461f8be327e741ec9f6ce5d1e1d4e5e5df8c5b189e31545f68fdf049a298466e8c909d7f007c00d93970f12145c676806b1d7e1aa29cbd2f927da15242ab93970f2a1efc3dd87b727e6378c9fa801703a24fd400b81cd0cb94fde1378bfca7eb0c9418e87fca7e71aa40e8801700fa0c741078365092a4fc662c8bbb17fa00dc5e94dc993be37229cbc01f0a2e33b49e5806b272d4fbe5308d0711be31629f6c01f0a2201ac2d793eba72e4f2e0e881c90d5d4e5e00d8fb8a5f34e5c9e592f90aae021c00d913f27d34cd432353e7a7ca09bc9f1cc0117ee0ebc5fd53dd86d64f3c074822d00dd4cd60c9816ea5f34e5c9ee93e3010e02248de84a6826f0dac3e892f9266a0fb41e78053026204dc32353e584de2ffa99ac36b0fa24be41f6820f266a0a4a9f1c087272e007c00d851300d605bc89f53dda7964e5c043801b0e4a1aa489f857f0bc605bc0c993dd27c3155c32353df86a237229eec01f0a261db43238d051176199c1b58ddea797007c9e5857f0bc6179428893db8aae195a9ecc145028e066407853d78ebe1eb29ead2d117654f4e73c8c1aa7974e5c38f93caa7a3347c46a53cfa61a4f361f2839e85930dac00f851125f20b229e5c0870d57007c00d86ab02de01ac28893c98aae4f1e2a486568593083c03682c8a73b1df44649391a72230629cbc36f19724e7400f93970f82144c2d79392a72f44fc21188d508e6) (ReplayFast.packedGroup 6 0x505a475c31707661e2401790a50d4223ac3fd548397fa3acc5e9547b873e0e9c1b380eca81722ec7e7836700fd429618b83b30f124fd401788bb09524f1c31e92df0cb2073405c8a71007d12a600e858f21490c5e1d98795005e16eca0584a90a02141ca3d831703a21c7c3898019290a326c2479482a90b1ef43da86ff0342068ca16944b87fa0e9a18bc3b30952502c0e8802f0f2a1c7c00c831d062e512c64d88d305f551f662c8c0f18a230e402f88dea897502c389947b076612a4280944b27ee1ee4a38544b805e0ecc25485070b76502c38986ff034606843ca84ad074d31e636f806e8953502c01783b30f1231e428686430c7a12a40e8871f117614bc32d83c51bbe10242589380895351ec0178c790db21b8c32183b30a1a502c3ca85bb09521f44a359470895307443dc93f72896517425483650102129aa3dc721281550dea3d9437119131e6a0581d1005e0ecc3ca87890b76376c66a843f0a921efc3db872128fa326c63c9483894e347ca40c4af063a0beaa3ed47d27e151fe38f8016a8fb1c4c37f947528d30d941b38feaa81700bca059468a8f73acc5e8892d179d51e61d2839f07d203b2a3bcaa91a0e237462c54758342068c1d25461810e5182a39c3e7285d51c66258c571872303c628935328df3d14797546ba61a4df2a34c02f07661e24a348c950c7a1b9428686571bf622ec78186b2a8d300bc9e3cddb19aa4f1a9e7c361279d519e1078080a8572fc46118187178d50661f4942ea7b717b400c495f98861d5c4af5219810e021490c8889219129c615c80170ee229c29e5c361285548660e681c900fe0db405e4e279cbe2ff45dd8e2717d10ece1d9802f0b7642f49e581d10d421c7c90c80191a82145c6728512a79700bc2dd90bd27b616ec28c8aef0dca18f4a2f43b3a832519c0e8802f27960ecc96f86e30c7a190c36c85bb217a1ad423984e10e3e196c6a0946b091e51bc27f87c728d2473c1fe930d074151be90585131176007400f87cd06e6101c119946da61a0e9aa35c90928334f2c01783b30dc65062a34c26f17f22fdc5ff880f1b25519e01785bb217a0ecc31e8656a8c30224253545f8cba409c359540b803a135485253cb876600bc37184e111ee4f2aa04c36b06da020a9e5c6b511f24eee821895e950f4ff45434c95810e07246f186b292bf310c62b8de918a10ece01784e119da36cc00e895f07661acc48088e90e02240c64a4c7991760f1432d43b3805e16ec28c8db319da138463c93bb03a20ecc75fc71f00310ece38086b508e64f0c3e087c72812410c75f8c530766504a9e1c47327894eee0178ced1b660074852c95f0d653afe9fe84731b27410c4648aaf1552259468393eb0efa4eea63cc01d12be1acc0e88725092a0062543ca631a7e2324a09495f832e07240b7402f9d7e31e44af802f0f121e549fa8a870a0e50346c990a52442020c9e187b511121ff42158dd4a14b364c9fa8ca726121ab404182bb08461ff417d88a11111364e6c988eb0ffa10ac45d4d938d5a10b46ea4a8798f200bc3c493f512be3afc54381d12442364c3dd850114bd364e54381d112be31e4017878927ea4f2c75f9447255617b400c946127852a1e63c802f0f124fd43ca895f1d7e48cc65386a92816020c2c3843f1b250ec68f583a4805f257c01788d508be118421183b100dd00be9e590a5281a257ca2f9467244231e475f946909fe28d45298a87005e020c6c95469a81a488457792ab0bda00648d493c2a8cf12244af5465a7463152a2fd40d12be31e475f9233194e1ab43548081146a020c2118aef11aa3a3c9e58a53075e00843e08d92a79712344af50a592be31e475f8ced2796487c35490a5255623ac2f680190a2a020c52f94278f822222955c7ff085e1ac2852c32518ce02024afc95f284e141c75f940d18f21e249fa87950a1e42945c48015255e4aac2538a53001e2d649e187bd1216049a955d427281a31e44af87891d7e1e54283850f0e4242969fa84730d5a1aa4547814b02de16345188069032a4aac46a87fd150e2154a2f84a714a6003c5ac90a527bd51863da8888a8bf2a3c01f80431a09509e63c895f0f124fd475f945f03a22e2400c8b290f760744a13545f98f2257c3c493f51d7e48cc59485570a92502c5479451807e1972547ca8f00292ca6a2394510a21257ea308ebf18f22ca4a06946328be007400a913f0bda4cd49f0895ea8bf518475f8c79281a517c2ab941aa8bf2bbc358816f00d601a490592b092bf257ca2f8512a8c71aa43568aef266a4f82a30cebf18f22ca4192921918ce257c04085570a92191c0588ce4a80f310c62c940718ad2ca667693cb24322ca43548b890bda488ca2fc06d25592ca66768b290d61514603692b0a4330c9480792ac98f331e490c878926ea513e21688baa89b2a445298a4b004228cca20d41f2867397483d542780324f0e00a8a5ea727329c97c86a8a44300542f2921ea4334884a198c791d7e51049e185070a1a4e4ca1384a7011202042978f170cca4862a13c48f0cca506ca0b539398f24f0c2878507288250cc3ca8ebf08e6509ca2684a7010251749c9870118b2237c55d8d3f26a72ff46258c5718a24d4c5e9539398f23afca20943327265136a19944b2899509e63c93c30a1e141ca2094330f2a3afc3dc9427094e0204a27945128bb)) (q (ReplayFast.packedGroup 6 0x1fde17583a4862f240c47c87f70b76364ca45831727ed228608680bc862f0c5c44f85bb0a2636cc96f86432192228435093c89143403c3ff8de716a2510a3fbc8f9062e428c29e858719da2bbca45855723f622843fb890d27ee191c07480e1261a01bc9f4807ea3f70c5c851853d15de155c2c3948b19da23e4a4a86ad0c8e1c5c9fb80e901c2523a851c8f9062e00bc270949d29161f141a4806b00da16bc28a94270d6252443808fe1016e191c00d91fb25621ffc3aa8e01053e2d843338053293e084414983f91e322ff462b8be918b22f4c23c8fd50886428c20b54a188861072a4fcc5917fa310c5f487811b6e3f52a4ec317293a21ec8fd8879002e297aa4ec3170f9e15242ab94970c8e52442c694992937196c0588feaa9331dc497d87fca92f145c676806b0d521ac47f080b70cb552560af8169291f523c03754938cb622ec0878771007d524635493c50d61523e864807ea1134cd41d24f199e324222a46c3cd079600fc12e8d40862f240c18b53c583964cd218bc3170e264f12a43cbfd1886312c62b8be9101e3f546db8fd8a78b0c5c47c802f09c24f142ab85490f8a518ca438bfd07ca09baa43c71f0e46196c4428d411a563faa9e2c4e115de144c28a8c5900d64acc7f09027039602ec3e7871f1d724d3c9e25463a78a3162a26c47917d13ffe5ff847917d529c67ff847928990c5e47c94270f8a24342708ecd062e29c435a93c527d7311c6278c5b27d631a46f84317a84e3b34284831727ee4c341f28a710c860e82a27cbff189a2fac4348c74a89b51345fb4fff9ffe2f8aa26cfdd17f13ffe5f28fff1fb151069ee80e1007d509e57785130b761aa29e2cbfd17d211e49e253db843a2f529dbc6e31b654e9e2ab8549278d3ae600a816e9b271b646d94a718d52518c211c0871bc50c5e1b5836d14bd00be01785bb062e108c53884d509ae4f6c64a8d930a0e3ae403484890032240437f8715276d4e6642f886918913ae675c806e9b270c5c53893db192a134c211802f1b2618f42448fdaa72f0ff41d044218e8610826c9c31714e24f6c64a84d709aa108c01785bb09c214643e087c727321ad42398f0112024e5c9fe90431b262a1c537945aa7334e649db4a7188460c5c01785bb095229c49d387890f2a10fc96f848d24314e9e538802f0b76108c2548317217a145c28992df0576123490c8771274e1a8485553a78ffe0c94a1385ed1b1a020a538c02f0b76108c254831708e629c43c487bd091a3c0445d837106de51327edd0ab1fb6196a538c02f0b76108c2548cd5062e1ad427090bd0a2e144c32186e325be1f1c9d3848d14e14f0e8218aaf1562259453f877d187e3f8c62053a786c60ec41168e3294e34ff4207847314e21264a204a719b26279a3a1c363290d12a63da87c10a25108e18b802f095213549ed8c9514e21e542118c9b08be520400c84af05f610bc38f86b2884712a453885070a021e5418b93db192a135401785bb0e864f0c36f806f0e261acc2178423274d4f0e35a84730dfe05943598701273251f23a1ca710f2a0c5c25484d5005e16ec9e186df00de1d0c359842f08464c3a9e1ca71005e16ec18b84a909aa4f6c64a85070dfe3ae60b286b309123afa538c31709524f6c5388eb927854f6e26b84d510024fd4633842f0d6607449ed53c3805e16ec28c85570aaa29c425484d309aa0c5c64a93c70df2122400c871f0bdd4e6624f8725003129c625484d709aa0c5c0178a7125be4efc2548a7109fe00bc96f84d5003e007418b84e1192a12343e7834527314edea2786b2a7334b7c229848908e61b8c9cc86b3085e4edc17d53bf85762002538c90314e2243476650a58bde0062538c31709521354269855514e2135c27081d127864fd46338879003129c624f84a100321c9443e85ee89530c5c01785bb0d6a11cc85286e325be12a4538948b277e1e2490c8c5918ae312c628886928ee24b29dfc02f214a12a42dd8a712916335418b84e125be114c37186b508e64efc15d92190ee222e48928feaa77f4ff48218c59150e364c55d93bea9171ee43e285129fb71c7c6a04a7194e242947ed948a992b074464a548b94e21f2a7edc50d0fa129c601790a509524b7c18b847314e21e542438453068e0bec15d8c5918962eec9f98be894e300bc85286e309524b7c3218cd5062e16ec23984e1217a1224245848708a60d1ca4593c5057629c47ed548ba5be114c1b183b127820ba421c86a32913027432e548786de08faa20c49b0cae1c7ca04c01728354f1e390865687630d8c1d850a5805e335418b8db31bb61e242a487bf0f6e12a48525219a7ea0aec3fe88010b1a2222852cf3527ea5214852858d100210bc35950a5a7ea19740e68d409e6b11cc24388eb98b2312c5dd8c5128822fa2254c48d062d1086215842105f50ece39093c6862f00bc2dd83b30f121e5418b93f511d612a4852843f0c864b7c90c8f35094d48663de87b527ea486476388bb14e243cca04836d1462061c5ac44a9803e12a45c481d1003142960178cd5062e0ecc3c493f5290e1b6496f90a503a229c4a0d5487805e3354475831707661e249fa8ddb0a921edc32b94858d421feca30c5ed1111335631e8cd4a14b23ac18b83b30f124fd401793c70a1a190c31e92df214a518425381cd0a5e1972852d3f51d8e4fdc3dc921914e2) (ReplayFast.packedGroup 6 0x2c4490f94971eca1f42a7bcb75010653c63fd94b31111525e3ca83630a1647ac1d884331ad6220c93ac2b714bd2c461b185af19da47ac3ca84331ad60ec40b6888305760adc97c4137826e240409b9275087e2c443e084a915de525a588c13724ea10fc5888aef0a26525e2dd9496a9c704bc25e54978cca4fe6a48864696234fe421f94f7026e1f1c9f392750a1204dc3e3843f29ee0ff49868b11292e190c96f83a7045a508aa4bc55724ea191ca7d92750aae191c2a48fcf293551b6a5d8b0aa7f3242c09b5275887e14542ab92f3292d495e5f1847927f1473e6238c5b18aa308c61e875724e929c61fe83611c3e495ca784a4594e23f9221fc137120204dc3dd87bd1f7e1ed43ca878929ee138421f850f239e1ad466a864325be1b64167946d148a4feca839505081205240a284b70976040c17d8feb057209bca7194e523ea5426746892caa0f3c645ff8c53177a2f545f58fff049a217c63a83d71cc5541678c950315c22d7c5f78bab17ea2fec5e18bd917221804126885f2172283c5068d3f1a0e33747d288c911b623743d8881f08fe180aa81c18717a22e9c5c68bc1049a217c1ed94a788f2398c63a4a458f6a1ef4522546d87fa51b28e7c43f0a1e04dc3dd87bd0f6a1e24a7b802f239e529c33294fb0c8d529e3328a450c8e3ddca5386ad0e0202fc29794c923f6196ca4d8fdb257604bca4c83190812215425e843d1e324fec46d8abd138209bc5d58bc317b20f5c1c55501974e399c5e054ff8812051aa7ec6ab18b553eea4893751bc653e60439334948b291445d51cf887e143c09b879507fa4c348e7839e9ce752cc7bb8e72887f04dc3ca8789087e01ac3dd94471bb61e2418b88ba84070d841f5942f1176080c57d54f791ee04daa7ace651816507c5d64e2798a61b2461b43b3874a0e7c20180ec862f1ac429e8f02826f0c5c3c48795026e335471386e31bb615243df87b707664fc46288c5910be2eec5fe8c9b0b7611b49e78be90592093423c835718ea534c55e94851cbe0ef4a65c0f50cb9389e1d981370b760c5c3ca8e270f6e1ee46ed86430db22ff4137945d28860d9452f4e27876604dc66a85bb062e389c6ed86d9121d52de6fd86569c4f3164628885f17fa1e543df93f1261a4f3c5f4847918ea2af471383d528d20e7a1d9c02f026e335418b83b30a1a4ba69e38f5d0bd614ba6c9c36516530d9c52f41379b2652dc18b813711aa2ca401794f718b2312ca23851100d6240c5fe843d0fa2314435886a90a7a052c81387010e3e532c75c934f1c8a4ba45f454b7862e364c09b88d516521e24a7a87b9296e53de2878d1ea9eb235459489030fa12ca62858d1e8d57516c72e944e826f1aac18b81370f722ca46c98c5929e72ff46258bbb17d221a4a67cf0f23a3397463a46ab9b260c5c09b87b90f6e533c5948795005e1aac8e893f7062e1e2476346ab8d561c4c9fb83e529e30d8482e8db88d57144403594470d561abc8138f030cbe0f4c297808904bd51361e5813307a54fbe03d8d4107a104dea678b291b260c5c09b93ef289953be32c94ed8bd214ba9f7c90f23a34fbc8e854eb8c022024753544da89a511ca1d94e98e261aa2a4ac80911254a3e986928e9fcb3f94a4a8bf8a9cf10f405f83a4a89b1efc62c82c997fa513447541379652364c18b87950f1200bca7387d105920fb44428d191a5604da164c7d107da221468c8d2b0591539e3ca87bf0a164f3c9f854e597f6061c5e854e397f2061c5e754e1816e00fa946d28d17a1537e50a8a92a9bb09bc5fa54d997fe2fd43648bf0a99f2ca4a6754d7839e071c35754cf810e378c29e54b1a962236aa4ace4517f52ca66c983170f2a533c3dc8b290a1e24349fb945d29b14bee38b86ad113e5252594c317299e1edc3c4944716521fec40088790a7a4beaa67cd93062e1e24a6794b70a1e535c48754db83223c0aa6bd4c929ae1c4c35654d99f9e297aa6bd33523a1535607286469eef16347bb54cf9b26533c48754d3856a534619c82faa99f1c4c9e45467a5f6519a68cc03f0082346257fc58d15fd529ea539334a99b0d841f3839ea96f511c2888b290ff62004a59806b003652dc0438888a997065478154c9810e529c39186aca98b0daca624a45a1e60dac1b68a31030e2912a63c58d0e2a1aa2a33c7fd1c5e519c44454c3882e06cc0ad42dd912e0b7444854bd883a106418482ae9b27364c39386ad062e071c04394bd0a1a14bc6824d9391f252f46c983170a1a143c3c4802f11761c84a6154c59d8e0db41f68b2ca98731ec35688ed266a02ec71788810fa2005c6a0946b1a320dca6c9c02f0e42364aa60cc91186905060f28140a97f40cc5b754bd8e421aa49e4944684434cc411054a586ae2fa29dbc58727a10c5ea5293b7062e1f242ab8549292e14249e854bb816200faa5cc3f9074552de0b792fb0bda1abaa5acc192147428c61054b38ff60c7c4004bf797ee31d45f154b190be2f9c7ea8bfaa28f00547478017228e4ce2a4bcdb3292d52be813865aa95b1ffc04482c4a957095c10754a5862e5294a0354a9844e083aa53c08511125252a52c317274e1f22a51cbfb1d662f429acc36d26b1527e40c9292a93b31a49494d9391da364c354548f84660e7a8fdc7130cad36de5f183af17cd29c66db8a70a1470ebc60e500f875e30da6c9c5e71bc5))) (q (q (ReplayFast.packedGroup 6 0xecc3b984d50a7a135c21486b1003a469c7f08191050a004e380890d00264e4c3e293f707ca518a9c9c7cf06924b9e25e83ed290e3162142c01f003a13543588fe100d20b2c0c8853d234e140497386f90fa21c7c00c833d097a0a1419352e7803e007426a86b11fc201a416581910a7a469c38f8019077f1ee41a084bd113e0c9c13083bf1b6549d63ac8859242148c65e3821d175d3dd66258c4318a2201c7ba47738ee6115c46a87738e421dca843d087261d46fe8f58432a10f1d0c2194f759896310c62890871fb132fe22988ad856653423b9c773280e0ecc26a84d708521dcc37c86b102ca14f401785010a0a1f4438f806f0fe7006419b92ef14651dce1d984d509ae10a429e86b102ca1dcc3f992ef09fa140c65f87ce8fe714149774773805e1dcc62c836308660a7c3f9904309c2315c6258c431fba203c4348a6114f21f8a3b9c7f3115a227c01787730f8a1c7c00c8a3300de140c65fc90d008a315c6258c0f1872310c407920e95231b2474d4a338566543c17d47738fe6007c3e7823f09fa1dca3f9c7950a0a1dce38f806f00320acc98744a9a5de0bea214c53d1eee52cc00c43b39eea04dc20783b3005e13843f98773087a2a4465386a90d5a4e4ca938cbf0ad216bc6f1842908be0bd425480892462509c67693fd0aae1f1c3238a33237e0824a2693c313cd48c63c487bd14652a467ba89011eea23dc09b87730fe642b43588427087a1c0427092311b66294e82195332732236c55e8abb12ca34fca08941294673c049d547738fe63dd409b802f11aa1dcc9c9952706de4b9a3b9c721215a14f43b98a91215a487c3808a4b2846487c52987890f7a28ca3b9d0ad0a7a1c043b98a9186de51fa3b9c7c30f6a487c3b98a4b14a628ce5198f0127662a423f9cf75026e00bc93a9521194e1aa435693092a3632fc0b5842905ea519c47687f31175519e2d784a90b1a548c3b89466aa4716bc254858d010222243fe87892845548693a8f75026e00bca90952308c2117c03788bd0b5e487c7f55523a46249d4390802f026e5484a9c95232a7604daa9cc1370f1254e4a9dc5af25dd49d67ba8137005e3db491888d524ea329c984808101060aec6e188f7111149d63909274a91710c44005275a46200bc09b8f6d24ea522ca91d21f2845547e40084311175522e353843506e2508a93ad231005e04dc7b68f750f121eec73994470d4e10d41b891a8a46324247bacf75026e00bca9195212462522ca8f5231a46200bc09b8f752a4649d4a90cb750d4e145293ad27529175484782c8b90d4e3c1293ad5390b5e49d2918cf75026e00bc7b69231291616bca904f6d86de3db2a9bc16d14bd48c6a9d87cf0a92155c09b952119da526c3235221aa721a9c28a8f77084a10ec15d82c100de067c52f9537244110961b88425010248c2a9ed53d29e154ee3ca87892a463dd409b802f2a7654fc1b782c31efa083aa9fd5212a7b1a9ca8e8434aa771e24a918f75026e00bca9c85af0d4e145493ad51d2a721a9c93a55398d6210a4400551f9eee1c84a7886a72a3e14561b78514a4eb10ec15d9274aa6f073c05e5523826e3dd498482bb194e00bca9184332a530dbc52f55239eea04dc2299308a92f095c1934f75a92e04dc7ba90ad0a7a548c1b7802f28fe54a42709535887a54aaa99cc47189e389462d4f75826e548c1b7802f1ee954c612c83cb051a083aa3fc433057a51faa97d39911b554b663f9278aa57312c62b8e2518854f0e9e19410aa531e24a9495229eeb3dd4a93552980ba04daa93c6a90d5a16bc0b2806eaa4b0dbc7ba5523826e4e4c8569521a43e297aa8fc8bb2a3b0dc452f551b826e4c24a8cc45f11a9545e72288591aa5545615b820eaa274e6474c4ebd90123af47c5550f85020c9a9edd3db1779389e7138c1ca9af25143f15497a4da04da93ac45500dd3dd622992e68a2b0b0c21d43b3826e00bc1b183b30a2a16ec32192df23d63dd41d845158766145433283b30c8e038490281370a2a49d41b1802f292e2bbc289942725661c7c29794d72973027432d549781d249d41b1850923d601bc21988bb056e0aec3b9527586c636ce3c488ba8a2b04dc1d985150aae19046d98aef243e49d29dac36308a24f0293ac3630f9e49d41148a5ea4eb52e43e74db38f2a2c4628783b08a2b04dc1d9802f240a191c07480e124ea145458885af25663d6c28487cf1b6611446e54b1186c62c4228acdb306c61e243ca850f1ff247ac28a4db386c636cc9da87c8a4eb0ecc09b802f0c8e49d4a4b8aef29d154161b18229002e0af412b833f08660e6414954978c8e03840748363276b1424588527581c203a46d9c3630a1e2c468f5806f0a2b49d421943b3826e00bc1d985bb1b66376c8f587bb1ad605b4a4b43b3826e00bc58883b30aae145490f851100d61e549da43b3826e00bc588921f2512541428b851525e601aca8787c107664f1ca1143b388a20d8c21981ff076554463648c1aaa1f541409b8515005e2c44a8887c52a1d38967128fdcaa1f487c28b806d00d6543c9da5511aa0a145c0358137005e2c4490f87cb14be08a490f93b4aa1f0d8c11e81ff22f1541609b87951f065412a6bcd4d07d6535ca46550d9cb6385aa85ce8d1f15500ea018016aa0b1e5409b802f1622487ca8287b70a2201ac9dac36308a24ed2a82c137005e) (ReplayFast.packedGroup 6 0x4dc1d982850b7614642ab90bd278e04dc1d98ced050a16ec00985490dd214642ab90bd28be04dc1d98ced050a16ec28b80130a921acc64d8555244642f4017845f277e05ac25487cb0df217bc00c8337146512a609b83b319da0a142dd851700261524359816b1936117c28c8555217a00bc3e284a88fe72eec6218e4f17a512a644f84a9210d152609b83b30a92004c4858ecc8a930a142dd81370766004c76690bd0a920a142dd81370766004c76686df19da14642ab90bd28be0a142dd81370766488c676851700263b3436f806f277e1acc0b58555217a00bc48687cb0df217bc3f9474b9d1a4f5a21fd12328f10ece1d9843f09aa004c359828509a6065c813865e87670ecc478874a8e9b305c3008c028e970ecc9d383b3026e004c14285bb288e144426986b3032e1bfc2a4c74b278d0ece2a487950f1204dc00982850b760ecc64d86e90dba22b49e494470a2218749df84d30df21acc2f7816b00310ece00982850b7600bc1d9806f02ca068c21a836f06e21acc97c858f19aa3faa1d9c3b300264f221d9c137050a16ec03486ff0a921e24009802f288e14449df86f9076605ac2698069272600643a685ee8a931e5409b8013050a16ec3db94470a22134c359819702d601bc2a4845f1156227c254930e8a9304dc14285bb0f6e511c00986b3032e243437f4427975e09345ee4137826e23dc09b8013050a16ec21390bd21550f061d8836305d246fa09bc137050a18f42dd83c1217a4f1a1e0c137050a18f4017850d0a0e4ba209bc2850dc61ad401784e10782109c3e484ff026e4eec37192df084a22e43b8910f02da508a213c3c1050a4b7c31e8013005e1e242838137084a54941d9816d077d10969df82bb0d4a1634213910f084a10da1e0c2850c7a004c2dd83c1217a195a254c2b321490f0614292df0c7a004c2dd87950a1a141c09b94b70d6605b41df82b706750efe021945087671acc213910f06e24be211fd2ef05763db411f833b868e12a2175c2eb1001004e00982850d461a8438085bb005e138419d87130e421c7c39183b3150e155c2a487bb0f8e196c9118d4129e20efc48086ff239e01a40d081a3148a4f9c1f58fc0877f0f041df8c9a87830f0437f4a8787661c8c38f87210e26004c19d82850d4216ec01785190a221e243ca801929e224045434f75975e2f7412693d29b672ee45f3824d27592a1e37f81a103460f04a2590b28783068c0ce91b9062629c21d9c2850d4600bc31e92df078213fc1d9813687830a1437180130e421c4c19d86a10b761ad42708a87217a482c7ed94b3078134ee5dc8c5318822fec5e88b9f043a0f742a343c1a73e410c38083c0950f0a1496f871f00261a8c0178db30a0e36ec09b8fdb084e0dc40404a71917e12f21e0d52f150e2aea19dc909002734ec3908285002629c419d86dd0e021ad427083c10e023dd462c43c18a0230e46288c0f18b239946ca952e877f117c65d433b9206004e19d8d3b14e20a1435a84e10e26004c9dd85012875004e14285bb06761c4c37f81a3033a34ec35187010d6a00bc2708721077e14649f587c500261ad42078d6b086a0da44f38c4b188621a439a43bf8e2634ec5388fe1050a16ec19d86ff0346067403484d7003e00bc3dc83c105960efa1e0c7210e023c046258c5917d24ecc5dd433b94e2141c27f87c922320a1436c86e325be1b9431e8a7109fe141c69d84d709a600bc27093c71fc20cec1e08ec728c50f0627094630cb6042445d83c1078e014c7fd93f705260bd484452e798d23d828d3cbd318ae2ff4221952aa23300bc14286a325be16ec5388fe105663f9e97784369a7729c426b82850d4252cc7f04a71850a00bc09b85bb14e2145c6d983712a5129c63518cd525be0ece21383b3221d109e1b782b708750ece1b88fea850b0ecc00e84d509ae109c14286a894a72fd490b8bf08e8719fc902442791aa1ac429e88bb084e469a142c28511ee1d0c97387010766135426b8429050a134c00f801d005e13847f080851a76242c88c8a530aae1f1c32d91cf148a04249f3836107e229c403480ed15f529169ff8a450d55294e270851900d60c5c3e68a53283a49d45228fe6a4eb4ff493a8c52a23313543ca85010a0a42cc1fe930d289142ce3de942c9a77135400e8d3a9fc31c7c39180189fb71c8c75fc6651fb534ee358949127063f82529c3f51d6d1d0e39093c30766135435881650a7a4b9c38084d708520a1401784e127563afc9c993fd0e861f1c203833d28ae410c529843d097a075469d8d5f24ea2af488c94128e874e4c9fe84d709a600742708f0111760d8c3a180f1115a13f4a0e8fbf117a22fc32d809d0292075469d90b324eb31346088c21188a49d461d50b3a82642cc5308ca51a0e2ac472288c9282b544461a5413987e4e4442c8e9a9a7731247138c3718821d645438d3aa7570ecc26a86b102ca14f4973870109ae10a401793ab1d7d4f0e4858284a16742cc7ec8bcea757138428384ff0a0601bc3e683370df228cc21e8a52a1673f648598bb6a7271e5428288ada5de22b403752e792120a161d984d5050a1aa2844c34907da12f23b9d1a721110a161d984d5003a1dcc14286b10a7a5052142c72107661354358877309ae10a429e802f050a4e4c00e8fe10322469c27087cb121e1c0438a8019067a4b9a9c9c4e1005e)) (q (ReplayFast.packedGroup 6 0x24842198fe706de05ac91148ad884a1e1c780889f115a487e3808c5118b2312c9d98e44915b227c21288ad109e16cc859c5bf0d5122b644f87d1084a1e44402806d00d2114c176892118a2315c6258c0f17a62fa41a788ad21661ad436c892d28de30e290cced71e5d22b6625875f18a2215c5f48c5718b22dfc58080452876449435a88ad08e641eca748abb23cb15a44a287e0915b3f9c0b586a91bf622b2892c75f10ae24b474d9067155e2ac455486210c46396c76b8d071c2e172446e848118e142ce325864501d619e448748ad8866243c32f86570cda377a44fc8a708491b761b4933a8d4f4b7c35644a998061b246034425802612a435387690f3e22b436e9017084a326c873846100de161c90f94f6884b1da417a9219084a439a36ec7690f72227c55187fc8d4f316485984a927321a9c3aa88b918964b540b691250f7e1b7493686b51936117c887892108e60a7c46e947d15761c044a286b30ad21f9a36ec6dd0e26329a892c16d24da326c79a910e8d4f12a4009879f224a12a4009879f115a42cc37c87d1154649b464d82f5045e24843538a5ea24b08d464d926c8d4f2a8c11d82f51242149c353848b09120062859c90309512bfe1b7843b064e05ac00b492186e24492456d2890472326a353c23b05ea0bbc551843307660da40b591e48953004c25488ad0ed224848598aff0d4e4fd40e8938892431da41b78b75058624842c3858d0ffa08bc037888902ca4fd428a50b3a02e42cc52f46a795fe53c42c786a70d42161c28a92212a7942ce1b8816d262a329c359921927ea161c2c6806f2166005280bc58f16f3137c3fd8ab78bd653c2490cb750586083c2c687fd06462222456cc5909521a249cc8b79115a1d5449087012a5e2af455d8abf1cb6251476b8b011686314462b8c4b25aa0a1473c8809013e1f843f188910b8a1664264857503ea405a490c363156d0eb61d688dc915b2de42549399081e004c344879f046e22b4380952f157a2aec55f8e5b128a3b5c5dd8c5118ae312c1428b4d10121d7ca8b87e10fc6224466785c50b32132449048ad96f2004c3cf8231047212a46288c571896202462b93c914be4f0c9e48a5f06c61ad445686a51192137c55793f78a364fae72d8284a7a74b7c32553c986c605b44568ca6a73f14a426f4b7989522de43df939f279222e455bd39918a2315c62592d5262a329c23986b5156e23729cfcb790f7e12a49cf93c98e0254bc9d9cabf1dae303c6288c5718963cbc3898c38a73f2de43df84a900264e7c3cf822b2766329c52f93c38d5a1aa40b2858300dd4ece96f8c7928754eae12b807aa74f31347458c52a73f2de400982350f3d4e4e35a85690d512de625493991e6a2de43aa88b925aa05b421d8435053e10f46288c571d7a312a98ac16d194e443c21a86b325be31e40d185b10dfd2de62548f3500262de40b5879f15460ecc1b7843a96f346fc00984a90fa24c5411d836f03d62a8c9cc840f086610f45bf8bbb18a2315c6258f8b10121d7c5578aa91e923af472d8d07065e0cb415682852a5e23744d48b78a62b2a8c37c806d05de0bd41178f351fce10cc0b683692447297c29391e584c20c9c00c45278a4e020a8dfc0130f3d0ece55183b3047544661fd9314895312a43dc80131dba4462859c1cd216544663b48f971d764e243cf816b1546323488c823b0916145288cc2f5045e547421c50b3834202f2857c36923c93aee43d8eba98f31b6c63c50a588e610da847c65f020e1a1a843d08f047541066fd865e9fb700646a091369f2f163443c87fa895312a462c4d698db219124f6c4491ad112a63dc84a90e021c7c3918bbb189639e4121824d17d20da478092d5253e126400a49c988922332254c4a918b1146643a8942895327b400984a9142a272435686a90a32192a50ac363003605b465380e1115a1b8411c83b093930d8c37092df23d608e41d2879f0c7e3f6a254c7b713da12a47cb862b0f721a245a18b7f1776303c6258bd318722fa43af83d7069e09347878e7914de29d453b87090e16289450a8f0d24f20ed4054847f128e25744bc80fb098a27227edc3370cb112a6780876b0eda12a4519d33714653f0688792de8667250c4da83329f2f27b40098e4f8db242ba28cd2d50f3e08e41188519110527b648687b913da393c62c845106c60dd4207868916022d0c5bf8c1f1776315c6258c3917d21b243af8869049a3c3c73c8a6f19621c243858d111a7e251455f8e13119a41ec40a847308fe4b8c2198c6d03120a7c50d863b232e1f9a727c3e51d8e1e2c6e649ed93da31626c6c21306a6091c4a549ed921a1edc3dc868916022d0c5bf8c1f1776303c62b8c4b17a630e43af88690d9236345f484871c9e29bc53a8cb11a7e251450a8a5d157e3e9470988cd20f6236c86e8815102e06ec4f6805b05fa0c2451180990fce465c5d089c90ae9393e62582851c2e146c121865726ae1a1a6c6c3d7069e09347878e7914de29dc384870b1a7e3c347d28e13076a205440b8f9699ab162400c4a8780da4102522cbb3186a3c3c5f04a33866e197a456c6b30b6247ac455cd6b08720c74163455787ae0d3c12680968a930cdc45d45198b06297a28bc16d18ed12a66fd8d8d00850ece17a8436866f1dac3b6803e850b2e14625413787fa2bea017c01902d61aca009c5491202) (ReplayFast.packedGroup 6 0x163443c8b7525561ffc54392e51a9554ce244848b2711273643c860d0a562732a98cb752a6d54aea878efb16fe2d0c580885510ea31b4649817900de1bfc8648ca714bd54a641193b72a4b31a47095523a5be4c229f4c2b927d14e7e3b7858f273d4f8696f93d301d24f8211fc8db10aa08faa8ed3d300dd08fe210823f04e9108641685870c22142437085c0847f4bbc96f951d047e0d1c210551da5be0aeca8e87fea2c300548b055218b8e1eaaa8ec6a5087128a639d873900ce250c514860509ea168c3be551ba2462352a88ca290c0939863698e60aa1f47ac1b194c5886a10cc0b294c4aa170f941b0852b0a524ccc442948c95731dbc55c54f3849621d457b54d18b521df2a62c2bb00dd52de41685870db61702a43c03b00721ebaa38c5870b81492e225924a9c431b347104d698cea35a2738c4e11ce2004a945c2e92515513600582470a4a1eba9dbc4f510461df2828c5cf232d27c646d8abb128a34fc55e89650e6a3d847ee8e091986169416f818d0b9a41448cb44838ba600ec0dd8077128e27c45048483276614944c484c908261f9a92cca631a7e49629d9c5d3099614929c9d0e90fcd4c764348a6f15762e1446d851b0e02198c32b52c7928a34fc6f89393198504ae07a812aa52b043c90fc5290085479699983cc949f01b498e442590d22fe20a9c15318b10606070864a82a706049ff842502a61da4418879f149e2ff4482899504dd293e11582352562326c9db499588ce08e464d90e682a71094527818127fe1a249cc8153075231445fe8c4b0ebe241461c921f04ce1efc607860123ca2af455d8abf1cb6251476b82851c2e471444b82dd0a3e14841808331136a265450c82550aea0aac3f351e587da312c3af8c51273254bc46e870108e6221496a88bb298a4a5440288d111221aa48f28a8aa52b1e7c11a8c9b258e494603593d0a43f06040a9921f149e10949f8521f86c20f94233839f0f2608e464d88d4a14b312461a905511210b261b588ba82a7293c9cc842503024ffc6288bfd0592312c5f4835708f2099c3df875f18ea303c55e8abb157e396c4ef89451dae0a143d689ef238a147c290825302a642944028d471d4e1f8437486010ad253a461c50a5846e31445bf8b4316021a243cf88b925aa027c48c8a1d0aea1f84406814d252a10620a9c25317fa2dfc5a18b0117a6241461c8601112e0b7419889b5136e250c4898c9302a61104a1f4f77a73223ae63a8be888c32fec63a8be6884b06042128d4708c205945278831100a23ac3df939918a2303c625875f120a30e4300889115162a244a28d070fc6237414f90a49eaf15a43f048eb830210946a3846102ca293c4189399108a2014625875f11d60da421c8435053e11cc3f1907b163b29fc55f48eb98961d7c5dd8c5117d223aca0f847314de3f9c4a290f8949f240c0c0c18118b1227e36986d1126d06069ff8181149e3d5c44f836107ce3b7a44fcf5703020fb40c08bd3149e1da444f8bfd18ae4ecc9ff8b1d157634fc9499483100a1ad480b8e731eee161ca64938927ea34ac4428b2d29192c760c08f57149e1da41d493b318a2217c44f93ff11ba236c2398701110a444ca628b1d2a623462889c7690b1e405c9198a518d66065c8964a4f83024ecc628885f18ae227c3448c4b1eae1efc90f8a51046e0d841f3839f087a542c5274a51981e314442f8bfd16fe2d0c9a99471155e2aa43978e5b1a0e0a14a9788dd209614845284f57a766060444f8bfd030e51345e94181a766314442f889f17fa315c5bf8b0127fe2fa423c8c75157a2aec55f8e5b1a7e277c76b89ef290e099c3df8c0f030208dc7ab87690f3e20148968ea7112605e42fe83291cfa232c49f843d13760fe49be83311dbe038c17e836500a649427abcc0f17fa217c5f48c75157e3b5c55d89451a7e315c6258f2f0ebe202461c87e10ad23d5ca74418197fa315c6288b7f16024d4c5e994831cfa1f4c3b4929327be51442d4880503020a7c3fe8801127e16344d79112a90f2fa49d98c5110be227c5fe8c75157a396c72f84790fa22eec12691f720221ec407a83db0a362e84338865aa8ff19f462f4edf846e1da476f879ea8fb040401f546d86c21e7c1d1876b0eda51b2527cec7149e28ca8f3c7931066479aa3cc793106644b4986946781c60e9a9e4c5c90ba62a3472d8b848aa3197c2a88658a76731649e4882b0ed2227c9ff93b30f3e08e411892b10b1e3b4452f53d381d24f4aa31c1630d594ece44f87b92765517e5f58fff194551462218351082d4f2662c93c9113e1ee4a79944d87ca512e1b094499d8e1dac3b6878b28da4da2a0eca1b231d504e5198ec6a7ff1e4400953c9913e1ee462c93b397762f4c6758bfca0d3110c6f048ada5de1b7244fc425115a44b40b28179106a20cc44f880520d21efc5808b4316fe314462c8c571776217c9d986b518f2232474d8c3915621c2c76b8c5d21994ece977933b8d621fc42c78439124254a2834c165100a314462c8c57181e217c83492ef26121ac43f8858d1fce2b6c2449388a0d31ad463c88c918722ac43009068915b22b421287871da93cd69cc88dc915b227c21287910f0e22b43df8f011e69488622982ed08653cd637c8c591e6a488442785b30b7e1aa43808db32a5e2af472d8c4b1776488ea0f8be8a44301b422982f305da)))) (q (q (q (ReplayFast.packedGroup 6 0x2d0c580870114d628b45f48d3320e23e6406581db00a60f541c789490422052c14986b31a96096c12c807b1bf64d9c52f4a2d86a2110c23c8de11e72514443a817d00ee0e3c4d784e28a331c245e98bfd06a22dfc5a18b010e02520c35a86cd0d5a23bc28c814b1b922aea4f0c7012a4620bc1a28a2d262925de3098701047e1f140a9897725be48cc35494270b0e54724bbc23f0e02184c4bb8bfd18ae054c62187570f8a303c1678069105e0d146908233002630e49af805313c22abc4b28e5b23ae486c6be8855190d35f66be9476990f01b4864945d14bd29ae49b903d128621d4a3b49e19c423bd4385870916fe2d0c5808519126e2af44a18e5b10ea2bdc121825305260f9c5f449778fe6548a309cc5702a6310c3ab823f0f8a303c60f84f3190e184c5e989771402209488d497796022d0c5bf8bfd06a21d5c4bb8aaf12ca28f44c591d719b6188c3108217123224ec36980d121a125de5fe8351088613cc3ab88cd0da225dc3c08a6114d62a544e3862f071d25de5bf924b160224dc4d3896d06a2110c27987d30eae2d0c3448977042e28e4841898b13c252f40da90db02b5184e4538689047e099c0a98b0116862dfc62187c5181e315c60f8c8717fa0dd42eb8c390e0244ac94b86128baf13cc3ab95290d92483c41292670a322abc5548965147a396c4ee85d6a4cf13cc3ab8abd1576259451e8e5b13be175e66d85d70c65184e0098c790c2544ae6438701047e1f14034890d150e1ab435490272081175e848862103da07bc57b88d90bae4c0c0da912a990f307c62b823f0f8a303c0a98c4316fe2d0c580870125f62f4c6438c39114e4c742104c8789e61d5c384870b2a521b249079267104a2abc4b28a3d190d499e3ab8a01249624dc4a18875265e29bc55d9266a65f13cc5318d11190d4c76516823f068a4c5622992a0a61318ec31980d11c154bee60f8c57047e1f14607815318861c043f992fb100a483c2108c38a5f70d8c11f87c5181e054c6218c1f09e6315c3ab890d187254a4364920f104a4bec55e8abb12ca28f469f8cdb0c76233410894e68fe720bc3f945198e121c2c77a88ef126e146446e52a1857624849048a5e8c27184c03792a128c6297a4bbc4f30eae492c10b89372106286454a83551226147c4bb85cf0af14bee3808a2d121a30e4384870b2a56161ca9886b2a5cb1c0443492c6a51f01b41198363251d44ae45a8623212207b40f78af711b221d420f8417127a05fc89552b9a5be1a9c35485871106192a955ca01126d4a8695092618ee23e5c9308016a50b08449425297803e1dbc997526190f6526290dc76f0b1e137c7238ff29a4301b436c8d2124664bec99a92b8968b08cc7288b452413089c15c82fa939b1dc415c83651399481e0248544a2a31dbc2c78aa49e83036494b4b45807a010490d4a9f95321b245404a6d86e24c549038014945b1dbc2c78f971d7600ba4f8c36324c201ba4e6d0c92952215490446138c2652da3f9c459068a0aec11982fa847f229c11f47cf835a1cf2210cc79261108fe481801302a6310c3e7868918ae08fc2918421189609d435a8df11a7e4c72291cc4b10d22dfc58089f111b639741424421983e054c6218c571896203c5dd842117fa148c5e9949d1cf5148e3808b0116862dfc625834717d221a41f28361258e29bc55d8e1714da41ea210c70116022d0c5bf8bbb1896307c1a388690eae103c9638c4b16fe2d0c5378abb050a4ddc83d85d322a10d1e40787571e1e29bc5318d3f225e3f749db8df109da1b4c54f423f868e08fc5a28bfc847f054c3e783471776310c5e98523139a10843158c5700261d5c5bf8b010a6228b49778c39047e2af455d89651a7e1fcc8c08fa52296016c50184f7098a262c1a6834f298a121c5f44d698c0a297c3b79340945b004c6b449cd8842004c380890d04de2ff44e692ef2a663db45164523868e054c00987cf121a09bc5fe92ab0a4628b69cf8a5f145305b41b893151a9610ec39182c1002918163b8836f1e81148e5ba8f6d0b0e4bba20dc37126290d1e0a980130f9e106c210930d0cc64e7c13a864925be03841a393e914bd106e62b81530026310c5dd87cf183e243461c92e517fa106c514944d0eae54a43648b7f16862c04298888d273e1c8c38f938910f6526452f809f2a6e2af455d8ac11cb634fc52e8ef500b624ec516860510e62d34291553791be3f542398be907ca2212514cc39289a1d5ca948531111a2734a9b8a2910e636d455e8e5b1cce2bdc5f482432a4b0d841f283ca945330e4a2687572a521b245bf8b0114522aec5608d3f14ba3bd402d8a2d2a4928a63ab8c392a521b245bf8b431602236c46f887511de2abc559896514ba28a2a9bcc390d922dfc580847311be2af455d8ac11cb634fc52e8ef500b628b4a9288731cce4ccc5f455259872181630287388837054c6218bbb18ae307c3e78757121a30e4a2692e517fa54a45bf8b43160214c438087090e1635f420d806b0b0e1acc81385509afb1c245bf8b43160211cc46c88ef08f22abc5f48e5b06c20f9457b82430795106e3ab841b10ea35f4a79441b98da251c504841aa89b46044129524883726a43e98c9302f23bd422386ff155e2aa43568e5b13ba052ca2682af08354b961b184512556543c63b84330b0e54c40b582c10ede3e5c00c52abaa66) (ReplayFast.packedGroup 6 0x18645b8855f17d2146c7728c74946f20dc63e86e903ca05240a380e50326352c51b534191aa115c68f846b0b0e1ac4a489027028928de30c86b10d5a33b451b531d91aa4c0a943c16d010549f633e86449eef2af455f89651cb63b5c7bb42f185ea0bc41494f77912217c47aac75710be39c49434a7b8eae217c66c8a6114c6337454587ab1eaa22424f8cc7d11a923ae9818153047e1f2c628875710be3ddc23383f9263a23544758c4b1e6e4d6c6e694cd073e2ff45f4831726da31d2475c3f92682119c46a880507f20844114877f14c2341c23388d5107231f441b8a7b13e250844758bfc9eef08fc628885f2606054c3e487cb07fe013c233927d268e23546258f3726b641f4a66839f17fa0c5c7bb936d8ad22aec4a28cbca6b720143ab821104661dfc0378a610b66341ca9787010d514d1e1fc84670dce326c1198343168a4f3c1cf836504ca0c6c46882faa683119c1cf83a706ca29ee23388d5106e31f441c89f101ba52442c791a093e3059453d89f0a63b0fe423386e319361ba4119947aa4fb0fe4233804f263a235463e80e303ca49f298ec4670dce326c468823306862d14a6993cf2412099298ac6190abd4c3e1b0906f035e417438f872300f94c0e0a9823f280d4bee5529522a42b4b3c96f50dba42a039ca3f90db25bd4bae338935f25d613fca3452eba6be48549b793c0a5cb195c29483ed251f22144bb9422a5031ad455f87531dae17c4448526784ae4d1a107c08b0525066e161820e833306640cd83a09ebf3d7ca34521b814a035211fc23f18b1485633e9204a34f0384895c6630c91436e9678012a13324dc841936d12253f2e15b822d261d3e661b795149f2f0dbc21c4f57869e1d5c10e83d71e1e38366438a6e9b930c7421a4d83856610ca6beca7914c135a653c8f569a4300646c14c8794c6361c84c8a24968b0fe4119829294d70dc445d4a2d934e43a24e6c351042e4cbc7068a24847f240c11f489b87da1fce4bb8579910a3462291cbf506a22f2a28cc09501221d0228bca0b276508fe0a986890a3208fc621852318ad10860ed903c847f145c5fe889b187208fc3e28c0f0a32315c0a98c430eae00d45bf8b431602108431587d30d1215e45168abd1576259472d8d3f13be1fcc73891d713fa3bd449f891f135e29ac5e9864b030203a4a48921b0b0e01bc7d889cd14bd29ae4b9835127be51444c580ad02b618a4038800b055d28b646f8fd508e62fa41f6888512ee297c3b7858f1f9525de1b592808fe7298c69f91d70c2515e65fe86b525be1b84372882f068a004c2bc8abd1576396c69f921b290608cca2e8b448af320bc46d88df1faa21542398be921920fb44428a5f0ede163c7f945178842054c6218757145a2af472d89651ce2145c2bc8a2914be1fcc4bb4579847e054c2108c57145a2aec69f8c430eae2af472d89651ce2145c535857910f221ec9c481d126e515e60a98421145a310c3ab8abd1cb6259473885170af2297c0b68d4b2a6529ae35a92df119a20bc1a2843d254128b6210851911b6237c42a8473145225de3028d6914be20bc7d8858f25be447a44dc42102a608fc3e286d929d22bbc72747f38a2a226c0b592608af31dc41618cc706de3fd43fe858d00d22014a918cd90e46084403e94028a2f163c90d81650dca1ac2268c369090e4bbca6244218fa614640a9823f0f8a1a245808b4316fe310c6078c57183e1d5c279803508422f4c2688abb11b6237c42a851717fa11f44868c392a521b249078eb3104a2abc5358a3d01a218ea28bc4731452229c6b444d189e61d5c5318d3f19b64edc500924b042e24dc49d8a19210615e451283551232147c268442198ae307c3e28c0f08422ff428b8abb11be3f542398be9121a54dc1b092151bba30e4994811104b20104907807b0ede20147cb4517983e1d5c3e28c0f09e6298c6888d3f19b608444868c390d92233431d843d017e4dea210cc5708422aec46d88df10aa11cca87882d145235a2210c7f3081e0dd43e28c0f0eae13cc5bf8b0114c634fc9db877d100a145c5608a5d084230e436488cd0e76061497144218e26108228bc8db11be215423985171ad1252610b94bc91df475c458924887030e0431b461393fa23ba28cc153047e1f143448b4316fe310c6078c570eae1464625880f10d2184c60f894917a625dc5fe91a7252613c42738aaf15622aa472d8a7f1a0e0a143f088dd0ba650742ba4977989627844348757181e2dfc5a18b01081e4b945378abb050a385c46e85d3061a06ec03b8943135e25da4f0c81318d228024bbc80f21d24bac3f1844b14fa24dc4b291d6929321a462b870112922ff41fc92c714de2aec70b88dd18ea090c2398be906c20f2a4a4c86918ae1c049728abb11ba11cc20d928f25be1a9c9e195270d52192c0b58a5f26be220c029857f2a09184e62588691886315c4078b7f168613cc90788e3277a3f742e981bb14c21c4466e830d1c2d146662b8701047e184c4bb8bd313c22ff41a8851925be1a9c91986a90296161c2c6806f02be058c9c48a5f10f60cfc15f949724c211cc402935a8a332ff45e9815318861d5c11f87c5181e2dfc5a18b010e020b3c034882f068a34840098c390e121c2c28c8aaf12ca396c8eb921b12921b3c53549499552277455789c1156630e43858709059e0d4422187d316fe)) (q (ReplayFast.packedGroup 6 0x310c6288c4b100e215c5fe82670d124b1c545889306521a0c35a86ad0d5215a46618a7d14fe25945588d6726a63e2c10883f9087a0e9c99a8497037e12f2341cc511896215c62188071126224462b93bb125a167c5578ab112ca29fc6b38fe3198a0b64341428581a20a1269bc73311e21ccc69b8c7b25f534de6218f9118a2315c40c8bfd0f961ccc35a88c912be2abc4b28d6704224d041fc8d37263a2c84986858f1b260e7a69bc8b91a6e23b29a0cc5718863e4462888190d6a232455789651ace2f4c10b83511552277455887570e6615344c584c527d64c749a092faa7d71f4c5a18b010ee21dbc4768a5f08e6027ca2889191356138a9f4c847045e1e7a9e9c2390f3d355e6ab88d4a78f08dca3946838b8a0aa43418330a787128c476416f810e00742c4816f0d654f064788732a77b065403751738aa245cc9c3c10d1a8145ce9cf803f0aa13d562d294d09e1308cca6645938bd6179c26f8082816f02dc78486b30b621ab2178c73327fe326c37092df0dca1efc178938711763c0c3598dfb0b263d549e3801d22e54e1e3b592270b264afa178d07107da014c0f482f109794b062f592c0a6f748cc9b9ca8714a11fae3b4939f0aa222ec6a081c7021a00fc35982010fd61e7a974c2e919193da67b48fdb150e423e35486ad038e3d527b4c7331fb63da4528852f211e4ba2528c58f2466294494b52b9a572426611a90ba859b215c9ff87331eba12bc2558f692132125437292df046a0b344028787112222ec5458f03128a1acc2b48fe2a6df22e43c5839ea08b1da48224edf87f23b7a162c769011216349b68803191e0b127f1c75f1fc54bee7ae92fb1ed212542a88fdaa6db1634552535b892623b2166d0bb0f3e0b3417d53478f56146c33193c6a683163459041c3838607340a3533b87f208a41d3531d8b0e4e1a981c34309794bee24a8f691a8149c6250841b00fd49462d886b2a1331ab432581c926690b363b682cca08b1ff45a8879ea083163497d4fcb88b23f2a7e0c7570d9223345578965276e2aa44ee8a3d09e6336c90786330c76209445a86210832105c0be81ef21313e4647c8732946b005c00c8a349eef1a8c7e04eb9a82a313271aceb9003238d27b4c721039a07243598f558aa241026fcc49f0c0a020264dc6ad266a192a214c76f0b1e10a2647c20b11752c9603493d2946f1234a8748eb820600fa399c15318b115366588ed710c62bdc18088928907218c447873318d90a160648c82847f5244325415382a6310c9818153047e1f243e5826711d628dc6288bd3174215346258807050a37e446884828d07465c51089ba850b08fc628854d1896201c51b8ba111d62f4c98181530f9214c43e58267120a30e414284839eaa30e44038b7f16862c042418e791c72545c55e830112ca28f44099271066244044db44839872201c42f8b7f16862c0438086a90ad232f453e8a7f128a259451e8e5b157e2a2c66c88131b3623744488217061a44045c0428598962d0c58082670d6a1b8c3738c9b183e347c1678343019e0a144038e791c72545c55e83010662259451e89b524e2420c6fb42859896201c42f875716fe2c04384870b0d062c943bf8a61194a341c66e8a7911ba0a146cd92e1061a120a592c6211896217c5a18b010422085c17d90ff053e281c662852527d629f2341cc4b100e217c3ab8b7f16862c04647863509da28e46838cdd152a23741428d9b06a60d54341454d847e314451b8ba111d62f4c98181530f9237e461c854d100a31f43748003164a3d5660f885f0cc609d43238559220a3ddc7b486ac964b05e4402885f0eae2dfc5a18b2517fa3d5431086230ab6298468388db0e0248cc7c8455b8eae156a7c8cb7f16862c0438087090e161aa4356858d02be058c9c48a5f05fa07ac6374f5586a23b948158a95151628e444887311bed2c960b2933a8a9b4c0c009854d0dc6192c93693d10b0e52422adccd919061df22a6cb25260649b492880132606054c11f87c9263a347c2c394710d6215342ad94ae964b28dc5d08c1f002608fc628885f0eae23ac5e9930302a61f243e586e719361ba459290451a3e0d0c0798bfd24120d4435a8b7f16864e7c7aa8a5f17d2027c1ec8c75157a2aec4e08c871f2225046414b25946e2e8460f8013047e314442f88eb17a64c0c0a987c90f961ad43738c9b0dd203cc68f8343208a48245fe8b2517d23d569cf8f5514bd2c961a880cf07b231d455e8a3d13822c927aac36d021e154435180bc9bf324149814a7b9dc218642f087fa946f4c0c0a9823f0f921f2c0278405120a314442f8a37189637e4380867114f6234435485691dc232f453e89651cb63d526fcc8072a5e39e4a8b8abd04860ca46fc4a7b94f6004c11f8c51146e312c403885f02a61f2c3e49303120a013c3388f771c721c0435485691dc232f42af93f714f929ee11f8c51146e312c0a987cb0f924c0c20286e71936347c1a18a7a9bf325946fc829294f7004c403885f009e19c47bb8a7b1c72084438082fb052641bc950c31b040a0992822c45719360d0c950876f202d3b968159044946f054c11f87cb0f924c0c4828405009e19c451b8153047e1f2433887cb26062414202804f11d6004c9a0939f0ce2314442f8405009e1b8c3738c9b1a3e0d0c90492a114be2ff40818145028e3b4c0f18d4b002a) (ReplayFast.packedGroup 6 0x311c5eb80cf10324af41a882a3250a0f645f6442192124f8ca5a86c908422f3442f8b39075e03f48894bcd9e322f445f38b9f2946110c1ec80cf099d21461628cf888432424a5a86c927c64f9c1d49121250a214442f8b39257a2abc5588aa915662bd459b8b7318122e6c5e68a3d1dae341c52e8601019e237431d90dd0e820b742778420a50b19bc32c865725ca04442958529091e451a757c909058a23143378c3f1d5e4ae41b092849d5f3f3c16288c50cde24245438683252e508c1b388bb1d5e16c437f930d255103b6059819301d94cd61a688b5195e0e8298ac75726294c766108bf1184637845ee531589e62e3a97dcbd718262efc0318ba4971f430431943479826308c9088c3c858b0b14480834689531ef41f587871d8d0d1e16284a9068d28c61eb83dd171d131e8f784c7024e50b43b4937b11760dac1b68a30898f515c3b4937b098d4b3ea6f8542868f0b1447b8346987f30fca2b8e2724ea0ebc9c852bd8eae0ebc6118c1324ee30f2428cc1d18823034713885117a2528c27980cf155e28f431d52b98d5a1aa46fd9452a50b48cc35488bb1bf61dc490cc65f266e00fa851c90b27cd3ae6a728c54987f4ff4a2b92751192428c5588c41181230cc90c8c3e868f3ae41a35257864209928e8cc5310be316a8e7cc4110be311a75cd31d05893abe3b88d370cbe489c2f594ac8d0716fc42943479d5e0d1c9f3890b05890d1e16283471d721eec3414fcd8eda3f328a4c23926d24b3c3cf4e3580fe020c0408e349d730b1475c87c70d060d1a75cc2c511ee3ae2892c04301064c5275cc2c507fa3ae2889cbf7188d3ae61a382c51d5e1f3433d8eb91092004c32480e10c8a1b84a3f805114a62c949868fc3284605bc30c85290abd43169cc8857189d3ae675792849c3f4b7c8ed47878f161e1ca364c0b86c20214248825f1c3d294e36c86770c89003e37092df0466003a1a3c2c5068e12a63dd92fb058906e60dc890b28ad06e64859399218a06e45728b6318062fbc60584a917b620241ab912483734e6486281b914a620249cc8eb9242e2f848e894449d732f743a68ea6837343145fc8b3b176e3ae461a8be51bc2415423c835718ea09342238abd157e2b0472f8e5b1dae29741de90110f62225c732874103720f6c290832d1a6943166248bb917ce4fb4230504587d6512a6e3cdc70f553e466718d4d048611cca198c909b0b1da44af9113281622ec339936b1bbe197a030c36500c1238e3b4879f202e08e411892b10b1a238c768808091c7222482245518ed23b1a1a3ceaf058a473c1a38c5b18a63114610885f0aa21f1c6088d8527fa238c28d90c524e9361616287c71822099c62287571d5e314c8e78c5b10be2d1c5828bff06ea4af46c28beb18760d5c8a44551868e31143ab8eaf18a6473c62d885f17fe0b143e68bbd250a19bc2a893fd0cae03d428d8d9f14de29dc5318f0d0efe084474b8f9117d53a5e1f58e96868f473c75793e3068e0b1498e8eaf239e311c16287cd250a19bc2a892572572195a98ec7c725f722f44af51cf91ee0b122ebd4bb15f50d1e75782c5068e1f1c2eb93fd1216428ea2b83af214630349078c368baf0b141a384010f8e099c75793e30d1236144af8673257a175c1d791cf18464b062798c128baf1d5c1ba8c5515fa2cfc5bd8c1d181a389c5f38c37173e13cc6f5847906ae54a42eb8fc1104a237c21e8447157a2b048808937147a397c52e90830c761cec128811707794af61628fcf0f8e3abc1b088bb0ede508c99b810f1bf614bc67186b3010e0a0499a9472868f0b144858eaf250a0b143e6866f0cae146c95e8347075e30f46118c4f1c1e3a3496543479892315457e8b3f16f630745dc834717cd4af675782c50f9a19bc32b855125730444a8552858f9a0b1433786570a523d7c2a88fcf297604da03ac075119128d600a8a34a4472064907517382f201ba880c4f31b5e0d3454a8a611472336c94286369b5f13cc1d0839f017e08446d7508f83fa01027c8c24d23ed3da61b093332919257e4af865884070fac7e78361040622ec585876f29753abe48482c48d07334434190aa9d2f44846dc4e4f99ba383a6c9c01d022536163358d8512bf195c341cdfb1a6d0c66605886918250bc660d886918450b361eb8bd2858b1ccc7c88683058a31449ff8c4b2782257c3df8c0f1b26393c61c8601059a4dc496088871d2e38bc18c82f09b2723eca1d495f9f2231441628c4b2782315c40486830e661f445dd895f2582154405b92d51a6e15a47f18a7d14fe396c55893531d8e488a69bc6a9257a1aca4afcbbb1f221f4462882c518964f0462b88090e663d7497d88fb09264d4461c8be9183e1b24757941e85f708d417d42c58e6623c416247eb9cb61ec2162c6831f221ccc162895f0fa2220443f93ff0fd5257e39982c510fe2204341873327fe4ae43df88fb1ed10b163418733058a4bea341cf910e661f2c4af93c10d05257e39988f10e6634dc43f88812712423c6218f9118ae2ff469b873310fe22049c488550f921ad44af84e11b262f4c7e791729b273e44628881911922ac476b8893155e25946b382d91122396c72f8a3d0e661d5c5bf8b4316020d4410b88fb0aa2041c6c98c3901ea04445d08c1f0bf22fa41ec910126fe0eda6c9d3470e6534de7c887cb0e6634dc478868398ae))) (q (q (ReplayFast.packedGroup 6 0x133c46650c1a18237da555caab25154fde23992b6a7db163435853eba7162faa9f4c16522591476204851c8e6f28f44c5863306b60d6439b47279bf2005ca008726a7cb163c73990172966521476653e18ed220cc2c394b329e239cca42857d0d6605b4a7b53c18f7a100486f51ed86c647ac8f683a10472038c03753bb8f3e004c3cd4e5780f600646a091d3215e395a9d8d10f058d4e761b483caa7231e644028074a7031ed4640537b8d964dde0ed873a9c830da4720527189421c9a6fccdf906e205b44b7472782d61454042872726c649c28d9c6850f8e46ca9b1c58f005d37e644082c11bf21dbc9a4c58f10051a0e5438682a68f237c46d847310aa18126dbcdb717d54d0ea5a8c22a0470d5c8114b29846e1efc3ce91e921be14045944c818ed232029a0c551040539466888d3f1ca22892749ce931cc94cde1f99348a65f005400c8017148d4c7e00e801f06e54c762dc8618a6270d0c11a8e3aa623142c037530f81a21b2c31a4939903a087c66c487190e224e2985c8d727cd478673e91e0887f0d8421f4471803611c23c3c7890f0d4bee391941aa57f119495f529f87fe4d8a8eac61f262102be1aa80aea18b223486251b186da4d0a8d5ceb5236146261b6929e88b7116c8d55033a0664622892d03323a9433665090cc9ee31dac7b84a6d82da29b266ac3e519a900f601e912499d7235c675447186da11c27b4c3e51ed10cce0498332a12300a484848ab86c622aa972c1c72739451e00c91468c2f068430b52cd8a3a4e0295fc069259900de1ba8036849f1d8c127433b80da0cea1e0c06d07814af632194faa5531d7c9bb52a387d24c4a94ac721257d0a8e1a882a2815f188c057528587d24c3a6fcc8811bf12d161a18b44a3ff01a49f04d8d8ec636328fdc351294147ce33091faa3b30d949d851b185f24c2a135c66d04d546ae1b091fe9feb1dc47fa51978eda4fa2828c59b20a144de1f29420a1b30d9498f509d81124a8a847c59b232d3fa632191f29e7f06fca6d4ebd89aa46c275ac2f923b13a5e1a886c922823aca71dc4051c75361641890fa849f218c12787ac9a1f2184636486d90da094c9eb4cb3814252f24e6c85f0eae484440d881d09e623746878abd157625947898cdb149a46ac4e640979202025a329c65921b2197a2a4c5b31099109655e8a3d266910863378659252a195a100d2fb188d06e64039210812f242c04b40bb821e152204bc0bb07aa0fc41fe840711ee025c32c8657121203d428d91ef1d724fec137885f17b22eac1268eb4812f02ec1f8842111ee102420383fd07aa0b143378097285a1da49bd92b91176332454382010475025e78c909d012e316c5f58bbd189a517c6598f0e812f3c648f793fb04de2d7c5f88b2317ea53645c88bf917de10945ec8bab019e1d7c12680971cce29bc6888d3f142218ec7d284ef1c0902ee21082c5118a39bc3398053017647a447b89091b0a515c0dc8c53189a3cfc1b08cd51f223a5c2388653007e08e419b8ebd1ee31e647b884de9e7f15e4a7e41b983723616210890911ee02ec737855126f64ae46ed8d84837323dc21082c5017647a446286731cde014c0dc836119aa2c2c32994129d7b511c282930d00de0e840c981a10d5d335611b94cd096a0a720dcc909118a19cc7378053037215e68f482370a470a7414c833d04c90f166018c1d183653ac5ee40bb88420b1446286731cde23dc48480bb28ae4e642918bff168e2e0c6108c3b17aa314c5d18c1127ca313430080370af20f149cc8cb11cb62afc546952f1f36412c44b82dd0e123cfa1e2c8c50ce639bc0298e8b27ae146c1218a33266e197c14c829b11760f1469b811104560cf466a8b2c8af331343af8bff06a22e0c5a38b0517d6513c1ec8ea7157a2aec405880d1382396c865912f218e27bc642452388420b1448488f71cde02eca2b9399118a19cc9549425098e2bc45998bf50a4630dc61a844310121d7c7c58ebd006e3d2455782ab05520a94198898b21fe26da263c579250902ee21082c5121223dc46286731cde014c3b4937b1176332410080bb06e6423c59684af0536131a05dc0bb0172352c89b45798d92014ca2b9425273250dc2218351155e2ac45548de1147a270476b8d07271a3fa4067838f0c760844270818711ba0a643ce847304b21dac2bc52a9858a108447b89091cde2fc460b8bc71806308c60e844310be4aa43b4937b117633241008a9906da4ae435a931ca553307460d946f28b14a3e1558dfea50b2fec5fc921717dd39467289334a4ef08dca6651e9846247a293ac5bb0f3143f6257829aa13b43f43b4882b0f321e6ca23909ca22703641d050fd8ed220ac3cc879b288e08d411592b0a01f08c46644efba9662d444004eaf842243f2210c90b084100461ee8010884323dc2104e0b937a39aa210c909128224242108bcd987630cc8078c3c92830ff420393e690a349dc4588c8a8843242475793e708422ffc5828b47170630846228c5b18a647445ea875706a221445d180cf179a2fac1ec8c75157a2aec55f89c11316321c76b917f1282087c85b8e0a979b30844848c5318b631145c18b47160a4a1493a8c1124223b347938805103a206c5e692330d5251c4947858d2992123c7474bcd8d6a2a1c997929715763bec947442192123abc9f393e310a210845d28c2318aa) (ReplayFast.packedGroup 6 0xbc04b8701080e3e543de867300a64a14341833d05360a74121831b064608443fe880511122cb468c8443178e2f2c5eb9109152134666008bfb29b23a82596c8cb155e2aa44e08d072962308c5d28bd71503033c1c7488998b62f545f58ba323a23ffc1ec8e628d071c8c38f84a71fc2005c00a8b2c816f240401780970e461c7c1f880b7121210868a3848f110a34aca118fc90ede0f7e2c793e50d060c5c089c06b00d2214a05bc3f1005e025c391871f0aa21da445d83df06d602dc08993ff255e0204247858f157219542104113816e1da445d836b07be24042a8890907e200bc04b871f118a417c328944729e220cc089848f08430f4418d80f38646200a05bc76911760dac1ef890112120fc401780970e3e3e543de865116e201064448fb5022500be05b87230e3e1c0421080f3120200bc020890915024d0c5e6904327fa2d666d98a9f0d922bfc4648bbf17da2abc8628f3a95ff544c4644a9f977a2fac12693a4950319bc737946f0a3a3dac1b8816d002a12cc6e440b7884219bc48080f300824e0432b86591212041c28e852b0a5202dc6a086f92846122415e836f086622ec25a820915fd1086020802f120203cc2108701121228a6a2b952f157a2afc5608e5b1dae2974a22945b271a50747ba49e794de2e123d2caf916762ddc4d844219212240402092b9150e03cc0178c3f28de0d1c210876b008605b420d86b3091216c416392ef12411086a3788bb06c608ec3cd93ff19390d1e2df884e8087010c01f865e81e72424480802f01e610841a387230e0219bc020840f23823fac7b58fe11f921dbc2c7939f0a3a0b04a598363100613849a18bcd100a21544f38a9128c9108633786570cb214ac29491c1077e52ec514848914d903ce48480f2868f1c8c38f8a2909120052079c90101e64d0c21087010e3e1c8c8e08346884303cc48091c11c8103ce48080411baa51bc3b48ddb27c20dc4079871f0e4610843d28489022600644618fea88430104480946f1bb64f846ea837101e61c8c38f8363069a00bc7df84210f4a11cc24491d32672458400c8b59146209340108a4b90be398a3d2c041120251bc6ed93e11baa0dc407987230e3e4bbc01787a5148e0b0404084370b1e1a8c7394a47803222f47f547a58e3e37541b1837127c21da4a37905f0226511c16094f11ce646e489644218ce633e49ec8feb27fe195455c40f38f4a4ae2017c407120200bc2288f6523b23d444848c3f08423902017c901080e01140208f51005e1c0438f87231212108461f94572a5e3e543de946f157a19cc328864f1382014c2918211046a291c26e88a506e205b400a8dc9017a115407944dd97aa2fac1a784dc948f3f842448fe11ee20cf4282829b25de01bc18d8165086d22960108a81148e485c52544dd97aa2fac5d184af87b239aa210c9090e461c7c38084071ea2240402291c108420d1e5e6914709120b0451494230ede163c6468803100a215425786c91d3631546238757068d12be6228c5318221d5c9084421a382101c7a88901008237547ca87bd0ed222941b8867327c2014c9778523046a01bc0b2811309120b0421b41138e461c7c7f093391d1e4cbc6908021153e1444300885f272100be2038f5112020104210802f121230fa017c4071ea24ae44808f950f7a51bc3398053005e12242578265053500bea378a87083600bc08986530cbe1acc021816509ba134c37f85bf0f3100be043808502d601fc01782c70b623f9a210c9010082101c7a892b9150e47042108d1900a639043e194029c833b3402092b90d063904a118a2902da122c2448d4b1fb5390626e90169a334704480840700823754737890906e24ae49f087a58dfe059435986530b1e00fa210d1c11202101c020867328e63e5432c94631d9a040c01f92b909ba1a0c80b4041890e3464480836907e24174028939d048622146ac8f01066e0824020825f1f92135c26d831b086610f44848c3f179a4d0c33784210abe1c042f893a528b21b243d24d1987e235640888487110a4e747208eb712ee01ec68c85890a5a1acc354816512021bfc2db85bb0bde2ae448486f8867f0cfc12d829aa1e343c462254738f86509a957c26f255d51c6280905ea8df1db402e4dc99b9210e2a36c6590cae040c294833700ba3faaa31cecd0cb24e7c47544dd89ba136ca0552cba59631a47ee545f916a0042a29cfeb0206196aa0dc1111a813dae7f581131ed5502ea2986b2a3830dbc8e054038482148a720c3f51d6e50241fa8eb71c8104b6067812ca703195c32c940b0a56506a75dc6570cb237eca014ddb8ed24e0441594471d76547c35986b11fc2376aa2ec84b0f3122963e1942700a61da49c0882b1baa511c75d836f0ff60994452829a9b5732846d590b70eae18045838e6519b60b7418086cb04d2245aa27c5650ac616d430c544b880633e2a13c40b19f14a163de84010af1154e337810907ee33e494285530cb5338ea138ce2a50b4a1408483f708e24f62a13c07d1a9950861fa8f4ea83b36cca2d86c929e9506e04e90858d664214356541588e641ea095c12b0cbd390638f87230ca201ec72054098e3e1c8ca044eb786d2126475b5413a8662e12a05c6570cb21364a01c09d0d654fa632b8dfb0d5133ee0848cfa808300fc02083ce9ce71da473993e90d61398e73188dc899f)) (q (ReplayFast.packedGroup 6 0x1ab465381651fb51286250816b221d4ae626084f7140a27ea957c7e11982504290ac55310122fa43df8fe3177629f472d941ea3e720245588a7f1fc546d66298bd108862fea2d2d51b1e6e213478185a4a363076480150c996d2333484745a5aa36448c969459f8b4a167c39c501b8f9601442b04fdb8c8a46d4325498f91f223ec47b921517fa1c84162898f1fb6021480d876921921ad437292df0dc644b411783df18ae1e6c2838211047208d452f8bd31776097c8d8854707ae2fa2864d2330d521ab42c3815f02d201bc896822f14bd406e7ed81a711ee303c6288c390c0248545fe8b7f16862c04390898f0fa6310c3ab90c90d6a4b7c37182cf18ae20646f4901b119201d42788aa915662154430886313ba29749ad8c6d17d226a4649874106ae138c223817b083943267ed80870e4249444c74fdb931e3f6c3b490c918f621fc9b692de9fb723dc628921517fa1c844c78c432192022463d887f0b1a1b8c3598fdb1eba315c0a58bd308e62064a2a50c991ee47cc9c447f7a4e24e220b7d0c9011216340b780830ffe379c0708b510fed42ee11c90baa50f125c7ae4fdb931e1c844af8fdb18f6352c49486e50c7e3c0c25584ad0741331e3b483de8e4b21fc2c68cc70e49494691986ad0a5e071c6825247a44e36ec3cc5215a3e61c844c79523242a123422980971eda1c947ed52158dc620e4a8c51f3931e476644084951eb9474e4a18f1a931f1c844c786d90d5237ec8f9498f8e4223dc6078c4b187223c462b88f918a2180442b88091e5e2a2c4a28fe30ad21aa435a80748a6f263c636412b8a3614dc09551619d0238d2724c5f11c9108be3b6822f0f35451e1b48f3116c943f607383a6a1e30d1414e82f7115d42461b78017057a5004219504182d2421280dcc511886274462b433988a60ce425e4eff83c63bfa80acc4b1886203c62b4fb986d23dda7dac9651acd2b0e5318d3f15861ad46f847258e4a21fc2c690410d661dbc9434f7990ae335a7b8c769254d0dce00e801f06e63f227b5c0db0c913da633f920501ce100c90a867f0806317c00988c49e772bbc3ff8aef16ba200a796cb5d00253bf6531860120293a863008ecb21ae2242664ccc920be08ec03685109d3b3cb457d4e7397f640445f3416f8d661aa40cb816e83731d640dc4e6b963a1f9a720c08500fe0dc47074e3f9d3a236a707d3b10875376e15d882f0ff924960b68ca724a22492536cdc914d9346642c88070eb230fe3f08b1d11b92d6600c80170085164e2f3946f0d6605b4471859296730fd475b4b2d9216017a525c3130865131e2638ba2948f3974a0f4a29849a398a490cdc912420dbc04049418ed61db404048e38ed61db404147eb849a292a341cf7911bd193e3b482bb225a20022a9c3df0f3216cc0374523903e17f403a44dd869e38fa263cb9f075e2e6a210d46f06d23c043b5833726b90f7e3ce82f70f310f166db8bec812f025c0b5841b0a2a01fa04bc085010e4d8a03dc40b1f29017e47b802e80832ce4a51402f805e025c391871f0e02010403d866f1212017c82189012686451c5e693fd109225047a888c500262d642a98471091e014469594230a52157c77086190b6e01ac7dc405f80f6242401780970e3e1c0402f407b9212010403d8901187d01ee0178041012e1c8c38f87011202515c03d8a291fca101c7ca87bd157a2afc33989c11dae014c94283c507be084414c93ab0a450f169cc8c1718420f145f843df9e321374a12938d098e2fd45cc84431c7d01ee4808041005e025c391871f07e201ec238942d1ed202de3b58ec680f70fc47ca87bd0ce619440298b7127de01ec87e4041805e025c391871f0e022404020866f1212017c9a18bcd12823d4421093e7139a3f3c36483df1f9222ec57d8755017e526c28d80b718aa311c77e8e0e816f4d0c5e686c929622aec69f88cd11924f8c2238445148d017e3378e6f0a3a1eec1f883fd080e3ae49fd826f00a2217ca588bab17b2513c55e824d0a361faa020c9091202010405b802f012e1c8c38f87012686451c5e689410c9e3f3c02f83df1176238c3aa8afb017e27343648683119a23249f18447088a291c62a8819188d291e36494b11b6e408c55e8ac10c4228f472d8a5d1b9e18eca4394bf0b4e324c49b8a07210609444f787af10e63c9429249cd98b62ef45f58c4523a23ffc9d743df91720d9c1ef942291c70cf41338fcf06ea2f343808fc91176508c3aa88e30d921a0c46688c9087a20141d0839f01ba08cc7fd806f097a161c19292ac91c7316c5ff8b4717d631146298c1123a23ffca58902324224adc55e881d04a2259484890f080bf193c0208901005e025c38f867300be22e41ef94688c9f010448080b7005e025c380864f1113491c5eb464f979a4d0c32786c90d063acc9f1468395522acc6838a5d2962406a327cc5b17fe31146298c111ffe273202fcfc9117614bc3b89452808324243b488bb016e240401780970e461c7c380868300be0ff47e7836700824ffc471912d0f2611941d381a12922163c0408a46808300bc04b8701120202dc3b488bb0d06017c44483671f9e0ff438f88c50c9e0104040858f157253c42828797261a0e9c7f4949080831da438f804091130ff467c93ff28f2238a02fd3fb285650f475c826f29ba52c4364805f17dd1a0e480834d0ed2) (q (ReplayFast.packedGroup 6 0x29fc9174721903e33f204bcaaf1cb63a2a01ec8fb007a2cb404b4631983a127c03a40978ee61c8401e8c39183e025c5fe88f118ae1b243fb87272712221c682929526ce0444083858f14be2fa45d083570c623f345ac46318e4200f447887f70ee6025c3939389110e34140e68f5d10ee3c9c62881c70d5a4a542c386ff0342068c0888bfd17d20d5c32b81070d0e2e842c7936714be30e460f8c570d92310c766901b0eae206499d8de920ce2f4c318844312530f642674727807a24a443f858d1a9631ec3938163150e1bfc85992ac910f1fdc61c803d183e23c462b86c9012e2ff43b987212712326c08884a51b4e2f4c2218351110e33c45d0895f019e14a4267935907aa0f32443cc9b0ee64e243fb84a51eba21dc4434c9b8ee64e245f48c9b11f2221e28d8c39007a307c4788c570d924a1c42a88869937025c5fe83570ee64e243fb8c39007a307c4788c570d921c8467887691742257c294936b16b32f4c22183d9019e133a443cc510b4a310a3fbcc39007a307c4788c57012e312c3fb92950ad2221c547c8f918a1221e8f992248fef2d6401e88f10a5623e4a1d4097807a307c61c87730e421fdc98c885511e2315c04b8c4b110e21f4628922510121d7c5578ab11cb629fc3f1829f151e451a443c7210ee61fdc478809711f2221a3fbc7730e4223c472b8c9b0fed395e47c88f10e4200f47558887010e179c2f5943b0d6605b496448878e423aac3b988869c6b05ac8424e2f907e22ba6fcc363074135a6270863a99e349c401e810719d2341492893730a5d257e01e868712bd33a6083915e96b31c843b98b5919d207340e4825d1a092d6600a8b5899d33d7447c8886913f39f444f91e09283218c4a040978752127449480971cad326e43f8eaa98e738ec0fe8264952f056c20e4a8f84864f5a51bc2e9058d285611b83ff073d263e0b28d469283094c57b4925981e13cc62148a1982e31cc6194773807a2cb404280890e4200f461c8c1f11e2315c24a88f911da31444408e2f063e312ca1d922510122ac453f8fe30ad21dcc8a3918920b51dce47c8c51092a23b44408c4b101200f460f9225156229fc7f1856910aa2abc72d875f0ee633a494a4773810a2154044892519d24b223a6c01d0a524b22392cccb046a01ba250c831237e361224fc74d183900f647c803c84bb128435941818cfa3c520b7c31b086505a6251825d06d60f4a086c3f3009e0cfa01ec8fb007a263c0c0850d0a120434390872506ce0384478849f0ee625040b78169114105be00a8a8f10fe05bc96f4941a3b200f23b9ca1510a51c964c78181021a13fc01e894103020434390877311ee00f439293888ee700f44c784ff0a1223c4392850d010a37e4440808129320d9442982f905ee1dcc1d286430d59285617c82f71d0104363908a37007a263c9a886630cb2043450a8014893f37e424f4a37807a1c8451b87258e4a1c9a51bc8f7131e060428684e1007a23c454b927118a2310c62b8819146d2a5e47b898f03021c8427f803d14be285400b4a3797a62ff46218c57293a3ca20c0c98f0302469c0c08721007a263c331939f1f9e0efa2d2c8190eae33c2293cd9f188906063908a37131e06049a88663270e196224fc72524e200520c0c98f0b4a1c840c08a37007a1b8c370898f0cfa149c3938619093d1c9e043858d20b5149e01e898f0e4a1c9c9388526946f00f450ac881092a23b22d2c6632699127e162898f0cfa19242b381310cb10606390803d24661aa42c3849f0302169464d89419f9e01fa2d2ca370079108e12d926e80bb1efc980403d91f6263c47b8721007a01746258c510b4a138428685091886410c211880718ae215c6f48fdd0d6a29846b486a88b4b23dc01e8c4b1872314402e8721131e14c4315868910ae28544a08c430d6a1b8c4038c5726ba17e403a4423a57a1b8c35686a90846169250ac2c5164a3f344a092df0dc208e41ef87a10ed63ad48b049418d5a116464d453f989a3f8c629405d807a263c47b805d09c214346258c5118861d6440388f122364d4a02ec721131e14fc02e86e125be00f416283df0eda1b943b58e3512824d448424941816644aa471c2650529164e11a82948a7f00f44c7853111ee18ac344849f0d6a1b8c9fe8c4b18a2310c5e98c5717fa4d4c2218ab114fe215c7f18f790b8a4d72250c5e309b2421224fc72100ba263a22cd371039223b216dc405152d017693e853e807b1c844c788f711c60b6c2868a15164a25042c9803d0d5215a46258c5125aa485462b403d931e14341b192df0dc208e422c84a1093e01741d89091003218fc01e4d83846247724a0c6e31a8e4a2216dc8f71896310c628880718722dfc58088e320860dd42078721131e14c4315868911e2315c42b92c71516224c44890b70bf24d7435a86cf0d5215a495782db2315127e24f8d8291c71c844c788f71fb6143496986b525be1b8c2c98c4b18a2315c5f48809125a1d7c42b8aaf1562396c53f941f0fc22eec2b487bf0d660f7c0b692d48b27263c286935b06d2127445d8593110e106c4a04527803200f202ec98f0a1a238c02e85269fb71c844c7853111ee18ac3448c4b18a230e46218759100e23c462b8857258e2a2c44885f926ba1ad435486ad194e15a40b28cc314fa25949328fdaa6bb1d644968de9156229fc8648cc2a5a7) (ReplayFast.packedGroup 6 0x191435084dea55b19242dd8f16a52f19e47eb529598461b2462d50df86c2437a8d3d1a70ade30ba90fc901243d4a1e60a8c25185e2994428527d8b760e94a3a86430ded49c605f80e724df18d46114a8587ea3e52435c57110d61f82175ceb503461dbc2dd84d505d601ba3ebc5070c963ad43cf477796d600f45c347659a7e344430f8af3119218cc17181890b4e24dc48f805b12ae280c54287d70eee034c1bf926f0eca28923bbc00901461dda3ebcd110c3e18cc2d389f909e61394413926f01a6028c0508a250fae4752937cd110c66169c88a86071225499e00480a123aa1b542e78576a4cb3c5c324850f0df533c67688fcd1daa3fac2838cf11fad495633291db0c8e2cd46dd92bb0e46195a827cbed24aa1c148278ac0a4ab3bbc5f65251a7fe294a90fc67f1d563da49af9205242b16ec37d511da17e44728f9c0690df5478662d8705185d47767fe8c5a9d3b2bec0588e9ca3b33c4c85c48a1982e228431951bf95ce18dc8d3cc1109e631126ddcb351b76021c95d51a198b6474446d5189849a148443087b0a2c32324466859d22bf05fc971514797c21c145ef51298cca35fa891d05b257543b635a91daa123523c0374b358cca2cd4668505b810e073c7b5cdbb21553d0e324934d01620074736ccd129da196a723cab91adf391c8a84c898cfe3daa3adc75b18b123be40d92548eb714c452f8c23147a1d6c61e8c890c661adc4774c899846187c477cb2d18611d6e483853114be308c6238a3d12ca2e1c5a58b0918aa35bc61e890518b623bc40c877d0f0a22c43ae875b043e322431b4d6f984628f44b28b8716962c243ab8f2912722cb466d881b1862085c35b93089a831bf4258905c95bf2fb412683d7069e2e1c5a588c900ea2abc72f90ed15be2fb2697c23900dd31ce28f852118dd2d1635e9376958f30dc6af8c3c94cb3d8c6178c3b0d6e30823b2cdf50eca209a303c5a106a6209c3b38a248b2b44a407388d32246142432640f396c203ca27ed3132621090614d82990686090226bc06f1a8e3d0a1e4c67100850efe45c84de8503368c7bd407d880a013c639829a8087010c202804f028a0b6c06c81e300fa0f24140865d0a520efa1e4c07d00862b1a03ec07d009e0f2480487bf0f8a1f1c3949406887f309c1d78c2a8793010c16d81e3009e10140a280d90502487c021865a850308a4933801680fb010c16d81e3009e10140a280d901ce16546b784670792468426b852900fa01bc11983431c7610fc3e382810e6623c439644d789ae010c0278405028a03640738595079214a48d044d78086197203ec4fd0ac6157c3e28607263a16dc46a40438ce24bac0818109020e165403e83c9007e14a4964867100861f1c39992eb0b2a01f408183c9007e14a447881070212013c14089050e590a0604485df04ca157c5a284fd00dd01f614084d7020e040c02187c70e6619c42ca8171021210140278d2f14ca0cf41908293168a08a4037803f09fa1614294807d09bd29966a084a70a5611441b1843905760b0c037803f09fa2992697c4951a8214ac2d644d7850219c402187c70f7e4bac08381030f8a1014027884909ae00fc736822925e6499c6a094070b5b1ca432b44d78ce2165408492eb00861f1c39987bf009e007c294807d09ae157c27e930d00de08cc5a2948104c9165620280e30aab07947d044d78aaa137c2d685db0b2901f629481070212010c3e387330ce2013c45c84d70e9a157c2ef8d4100fa12545a2872d0c1e4462140c0430f8e04243df92eb020e040c39987c50ce210140278d2f1cda007c294855f0be2416c035806d0c1e181c2d681711a82137c19e876f0e9a31dc9fe82cb0e020a047d084bd087a0e74149824318ae4244557912b9cb632466288c9118950a0645c875503aa04bc9b483a104220a0421e832710aa44ac5318d3f0efe4244622512b94ae2a2c4488e270e7a30da82dc671080a416c7d081e51fb5416e20280e3025e446a736d469007e08a49338d410a56157c303930d073d34be0838109020619c4202804f1a5e04bc0f28e6d1a823f6c27e803f0452499a736c0891cda007c27e8265168a01ba736d46925b934be02187bf09c21f1c08387c50ce210140278fa101c6446c27e9469297608a49338d41280e1ca49959535073d1cce01e8732879308a41b28467271d010e08386710792416c021852b1a81010e338905b067a38ec11481030a52195402143c98ce2101402780e701c604bc69794bb079214a42b14d2f803e08a48f48d2f002e14ac73643c9a97613f4986806f06860f2288dd30d21674c0c03750919ec623321e4d085053612f41e48264a10b0224042833d053601f425e505b880a013c7d085650ac607942da8fdba61a4d840374f5d8ce23e82793c2111df61d543c04f15814606246424ecd8cca2c52755c0e9080619fc96d81489d03187c6184e57984635ec8ed93ff1189352e3158b2c9a0b19948ed8aef27f133f65fe82a317a5239e47288e703a5334e32b865b0e521cac05c803f1a8222046694cf18ed244b43cf823904624ac42d8806e99832fcc3828bf499374ba494b4153807a054c9ff91db165931ee098865c96b3013c3df8578835b06b40d583b694bf308c9608c46924b249460f495f84721e6a443c881278521de660922c8fef08d46654773902a205c49d47278866))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3c54c4557972e30546028bc917be155c5d854c5869e5312a57d4af183553165128a9514de28e47339501171641345d851bfa37e308aa60cc37186a2f2c5d9938b17c152fe61587051b6552de35b9468a96b195c32d81cf1fa61cb42f287fa9fdb2fb46118c31174a3a046278bd70d6e3fb2520ca41209942863de9427250a100485054af973a30a48268bcea95b2fcc5f88b91209a2f0aa54c3511365528e1218e78820b2294082849120494dde9bb8c14a943301430f8c02a93b309c30f8c18a9332ec430f8baea92f2e5430f8b96a92341e449d40bd817a01fa085cc0106a22f5a01fc10b007d080661e820118453a067408c22944310d46e48ee288bb0d8c22e8b1f087202cc0c992da8b9f173c15689af144201dc38790509c5738ac546548f86d212f452582e70865292e1b48a4b0695523654a8a611472336c979c3870c6d07de3b18a2503ee1eba93ed2f317291286418876912c6128493e548788de01a441890e712c651d4a22c3652889519e1ff9466a90b0f6c51451b18e7646c439c54819cba399aa3dc4031a830d846a05479a5aa195aa3bd1df0d31403e00f876d201d51a63828e76a8cb1e64282806ea8c71db411d545986ca0d9c03f527da4fa235206ec0dd00fd211e423895ea8a703b41d0544f9d4a3912a22c36306ce4ac426a807ea0931da441590488c373a9446d45e18dea170430d80890bc250b65a887fea3b3476452c492192423724105942586e201faa11c67b1ee1507620394038cca3e5256fcc3d23ba304c3008adea8031da48e08dd520be0dc4283807ea7df21e443d88a4a1e7090c1268bed07ee04241e790f30a523192883d10711914f96430952111214f8648a84eb19254f0e1b18438a7631ff42f38800a3d70fb46ac4399a3d60e6432393af8b761922564c49915914eae07281a30c8d387e59e91511c3d3ff635a8e571ff946fe35b8c30a34f101c7a840ab8eae13b427a802b1cb6187c6cd885f1b42262ca4388db03ee2aec55f89f9128a3b5c36a8697194202ac2e68919135628742bb88072a2e33146f28ccea2bf310473b8c0884e3296452b8a3d1a7e46fc1388af2850318cc402828095b32cb4207840712023d448af87bd1eca33e456c8b5717922f445ea8bc5171a187c3828e6514b2295c51e8d3f0c6a49244648af3019a4b8a8afc901165a103c9198ce7a50e474c6738e65210252fc57e8c531fee28f45578f1111924b8c5794ce78c3e296452b8a3d1a7e27e48d38f2119ce49244648af30d322dcc8af528791ae1c149b88c2b250e3012919cc0d18220ebc60451d398564a1c61350a19ea2014a7fbcc0d1e4231027f6c75f069e4302741c7051d35329e3728b2c9573065c03740df81be01fa257c34f095d230e38591d28f0f48cc653807e8a6f308c60b8c15093e0eea29ad2371115089611286731732011c3398b9904ce397c4cf847117c24f541ed827b04223e0c5fa901108f212a647b8c3c88e319cc46186651b721e542544199833207a2112c53104ce3efc72d88f7187a42841fe822517c20d843c38d4108e2090c1e783cb1e624ccc1cf83a104621e54a5d852d1fda195a238c3fd08e21e1c1b08c3d214253043d891e70a3614d41188795181601fc26f8ab90cae162c39645359b723fdc9e74225987a396c5a683750eea14c41338fbf1cbe267c5b78b33049a462473388b1116614d4196832f1d062e6402383db04f63ab429b82249d07240461e8e5f147a487c5968a65182e32bc1fe92cd028a07940f184b101ea040c0b891f718ee2fd229acc3d1cb609343d8851b1cce22cc45889010a62099c7df8e5f133e28f49d583db1732487c5968a65182e3a0c10882790a6a18ca741d07d17ea3a0c8fb53ab849a397c4cf827d194609dc023847904222e6483e8bf499bf187c5738633249203340618cde9f2f0b0c7cb506b8d76441c7bd44978ec241aa24ac497092a22929cfc50d00b94e4627f855c98c7144c631807ea64f1bac993538f8f361e6411c850f00dd1bbe07486ef0c8d4e2617b823c88c3118462a53879192316a9bbc705182d4dce603870518254dc66238c330e0a309a9b5d1cb15e938a657386bf1c51424624584329dc7122c452408183a23b8a03fc07f0101020e1fc9001261a4242040c083010222920afc15f0d61422e60f86bf1859401e845865e866f1db419b9006a6cf315c71f8c58a6c70b9c1a550a9a92242a4358535d87d241729acc67522694cee1889124a673187c8335037842e001c8bf8389031240da997c9f515512d661ff8b58a6231cac39488a4847f4b7c11f431191b60c4446f53018c021aec03a504f97b62f745968bdf209e242c5f0504f8c021adc82744a5894a229297ac5bd0c894bce2798b92a5d30fac1d052dd8c8a191c2de8882a5b70d8c22e92f523f14b56804944e95c7341c4fa8ae2a5a72a1494252c990323dea95ec815119144e66da88730ba61ec2870c8b306a60d5448c8dfd128e21d43d650af890e42bc1e950319a5209ba747c8310ed244e2690cd1121c2289254cc6b70c3e345251ac67105b5229600a938880331c047ea4015a57a22f400a401790be09fa00ad2bd0cd63484337932f002e006400a91a9153224240108b2d2062187c35b89011d1e322c4528a350ed2299c47b8eef26714b1e51e904ca58323dc39652bd8032005400b8feaa55f) (ReplayFast.packedGroup 6 0x449c630823300fe140c9d5806e8ddb19fc00d801d06ce32247a09205046e16ec63141019f7e1082010c67f0dda008462f8bd0804323dc62a86ed0cfe2c54080810907ee23141d489011ab200845fd87bd024d1bb602182908d0b039ca0c429182122cd2080c74520dd01e6620867f0086102447b8c551202314c8ac87cd00f201a407281e50c8e052435a86e50dd6068c1488c2b186e29c4382847311be2aec69f8df11892040c5668b41020101e602187cd081219fc03c80e71fb64ebc902437180262cf48db407991ee3154021890b186e0dc403c804302062d0445d410382062cd4644437198a646ec9fe9399185605ce35d8e8280f3010c33f88f7121622e403c809b0c8a04065778101167a46dc3fd41019fa62c6a04dc6fb0b6216fc3fd8ab7296901e6021867f11ee00841d48c5318aa31043ab809b17f646d403c8d0508f2215435a925c813722e4204867f23820dc47f5858f01364fa432386450d623f8459a8503110610b409783388137387c42a858f0d6a4b7c9df88051d3623243808aaf2816396c6b7407991720b1456786ed062d0086629804311ee31545f3807906d60db4010836906d622e448587cd11ee19fc084906f18ca2cd45b8870125f63f4c26c91db1caa379c35a8afe80f32f9c45d890b18a623dc62a8043188219fc03c8b4118924ff45618a6f15162aeca7e40799e561024644810101363cb46ac8172808710240218c2b007a2cb45568f6900f22f9c9828a5280f3010c6158b2d08122ab46208f6917a21a1403c8a45176f0d3c3ab83d720e501e60218c2b165a3da45e8834f0812010c6158b2d155a310401e8c550a6204545bd8b3f00f229167a88bb880f32aec53789cb133a09341eb8a4529e644e48cc8fbc808710240218e6f1881010e4808c53121630dc35d8043022a01e45f388f718aa0d3c5bd8b3f15fa1d5c8d98bb907ae087420d844908962be45318d3f1b0e2894643914b206e524257cc24d133a272c5378abb04ee4664a7991390665291612683d720a5010e204868511ee31545e8804300f22f9c5538901121631046298c370eae1c145db93e306c6114495f8689148a4a2c8898af8976f408c30f92eb18392be622893c3212205c2522d07d07462fec07390230c3e307203cc40911ee01e45e891b306c204240d7905d1a722c2a03cc079148a0dd4529c409120204246ac90a2948b242c98288f705ea30da4fdc6990d2e05f42618c848e9f436c5964421880619cc902921f0e9e3a7a20dcdb107110bd617a91b3183a2cb4615861f0d6e19cc03d8c410e5e3fdc51c8d1d0eae2a54a54834d069e2fec5f392d718ca41bc24d91c685eb307462a872f173e24046298e27234e303417a8b2d18550bd659f8afd0e0a413451c8d11147a341c52b8aaf0e762bcc0ec8449267503ae4fd8a03134e250c489805b199e1c1c31385d881632cb44628901007a494455687b527fe191435a80b1189e316c6098c3d18aa202430090c500e902c659688c527fe191435a8649120200f492887b5155a3e5452980eb01620b1438094091e86123c9ab824305ea50dc9d242f58f6a544a058c4871ab202c421040eb965a4ffc32286b50f6a24040758c37187630d4a848a4481d71ed49cc8b2d27fe191496f82cf0c9202fc35a8b15120203ac6248b7715f231345db905517ca2f3c1eb824d069e133c73180751e86112c240847f103e04543d2891f0e12260c0ee8d9681d71ed49cc8b2d25be1ad44808db31fca32c417a82ef157e54bc46e870108e60b1420d8a711cae03aa7f2c7b527324ffc59689011b6632c455f952f11ba1c0423982c50836114ca3780eb00fe1dac3cf82f314e2395e0978cd09b6700f4596890128b62e1428d8e1d1b66202457f4e1d8e0242aa529cb2d118a4ffc32292df0c92294c3da8e5701c2118c11c939926de0e7c70e8dcd0f3e0d94162880500fe1c049578fe50a362af455f8e5b1dae2e148524e57918a294c5968f6900a618ac480803d189e316c6098c3d121231547978a8d1cb646ec9698e57177e4b7c370941f04724f3c5f651bb8a7e1f32529cb2d24a2294c48387cc9c7b4b7c322864726ea14244414a53920e14fa407c9451a7e203c92c8df10fc20d8c35a8569062d14fe5968901109246ec3e38013007a24045298bcd27fa14fc8ed86b511922abc5588aa91cb63b5c68394fd189e315471e8c12a9fb4ff49cc90a529f738e497c8b84a37744a4596453f807a24045e693fd20863114480803d18b618ac34494fb18a646ec6268d5f1c062af455d8abf1cb6251476b93e50a7d53ee4808c53007a316c8dd8c4d0c561a2438093c92156146c6d08d9914de396c4a28a8d0a7f14fc448860121914be6380851b2155410682086b325f24d32581c673020e2c0a820c01d010e4102630c40118c153de21c8dc9058d4a1e1908262a2bf315462d8c131916311a870c72f14ca48cc943931522bd3ae66028d15a42e30a2656c72f04de4fec75c8bef28d22fca008c6011bee344452b87390e121c2c51f8a131dae28e466e8b6b165e2bb41ee8011008e150c85c8c270982138442f90e1112232b468a54f5a2d2180aa76ca3d15cd53ae61e8c2318622e94a648beca9cf11e48ba44c7898e2e92a6ecb8d174a536e0c38b90a95f52bc61a54d190124c029c5cbe1176630d49c58c3690ff21fc44088a4a993)) (q (ReplayFast.packedGroup 6 0x40c23988f7059200bc41a912d106620c40f2915914522a864858a6b94ca09bc6568bf49453102497784bd06960c4c45e843711064b3230dc51d0cde040c23988f705920a8e3dd8831105620143b48aa70966242c13782a31eda3754a38833685470a8c5fa4103820611863dd9422820723dc418802f059244b40bc882b100a242c08193fb2a0e2a845588aa91dae341ca58914703762364624847908c231745708b23219a2fd2081c82b106644b4485847311ee0b240178179106220143b492ef1eda040c6298c5b185e4744608861b1875040e207888502062f445e49109178a2f2c30dc7050c36386a081c10317662ee45148bac82072adc0108be7185630dc1268a311ef629ac3328aaf02064d3255bcab7184a2ccc5788b6f17c2301c42f847f09022b7c3618c5f192631b467a8e5d2311317e197844922752b7e23f88c900ea3a6c55885fd17023b5c62e8c92956f28a4602885f02e528a651486b514d619947eb91a894531804464807515662364906488598aa2f5c56f8bbe8f470d3c1eb8a288f27402c32b459985820c9a2a7cf451c310b2647b82c886cf2abc3d18ef885931da476a912d10660b2407483fd261a0e9c3cb8ecc85930b241b2836700fe12fc1b0834d106200bc41587750a9e2c146298c5b168e2ffc6108c2f17d6217c30f890b18ea299461d8abd15762b048f08a3d131627e452e86990d2e399439c86350c661d8c0508599205d153e419930d07fa0b241b0834d106200bc4158805110a1eec3de8793074e02fc4858a6511922acc68e8ab714ca2324557854f16832ecc5dc8bad189239da2a7c54f209e2f9a2a7ce5b147a29944648aa91a0e52c49bb863515ce22c42a74885a61a0ff4462890b14ca23245578aa91a0e2d04a5890a10ce6451c44280bf074e08445e7811918932ecc3828bb08233093408c4bcf97321c145cb4b41947a4c341fe8e8117da308c31a80bf28d60e9c5df8211049a0464a258ba48233397c4cf83db04f604641dc42c9906200bc41a8833105620143b493c107fa4c3488c890b0742299405f8ec7059223245578a3d110a2ade740926e910b29944648aa91a0e2abc72d8a3d29624ddc8a3863515ce22c4a4c854f9856217c73342c998b62ffc5de8ba31ffe2fac1ab91d1290900be41a803d0dda0b244428ab70a9e00ba55bc8850ed23b1c402882b225a1bb41648885156e00f46288c5917fa30e45f4885f18ea2aec55f8d3f1dae384c60f8b250a1a386c6074b1ba52a30f22a7c76912423b442a74a6d8d9237da151d43d054629b41378bd8854730046118ba5177e2f5c1ee80cf054529b6137942b14da53645e18e13019e2abc561ca3d138218ec75784ae910b00f441582c90dda221462a8c5117f62f440178a51a83a049a442c03d106220ac16486ed106a44b45618b1b165a307c62b8c5917fa30e49f88bd310be1b242218e3f24ba3784202870108e62fa4442905d14a24d5c103807e9637199c5224ac3958600f4418882b05921bb441a8805165a307c62b8c5917fa30e49f88bd31742217c36480cf088638fc92e8de119fa1c042398be907aa29443f94ac3807a20c441582c9106a4b7c561890f0cca50246b84ac3906a1bb449092df007a20c441582c9225a02244878f070a5e19949c192552386526a2a7cfcd00fd0b2641a8c79225a53a438982c90d5a163c0b1c16300fd0b26485883518f21bb4896882b0e26531c356819105921c4c356801f007a3f34561809d0cda4fa432b87530a9e4b9420293f09587196432f86690a5d0b263b482c894db536c5c649218b1e141c11f46ed8dda29b459646ed8dda2b0c38b8715225a059441a8c79114a1ac42c7883325de2482561c82b0dda1c044028ab714da314461c8c1f1c262aa4683803d1abe3162536d12d02ca20d45364ab79062315a536d2df0d62163c529c3371ba91bb6896816510661bb49778f968ddb44b40b28d23066e20d441887870dda01fc75a81a114d91bb63c3858d0d66065c0b6806f0afa01fa19bc36f28490bd60f386810ea50bae0d08f330dc6038417492da808722e41e7820916150086339890122b223dc010804308120bac0848d5917f6242c61b82f50f7a3efc6a0826e85eb31545968c2b0e0a30746068c530d7e187c5bd8afd18821f347fb90e10eae54a4279920f04ce0bd451e835d1cd22094788822085d72f9c62a8021165a30ac60e8c530d7e187c08a8b7b167e2bf41758bfb08f2242c61b870511be2af455d8a3d066d0bae1758be717a20d3c2048c5500422cb46158c1d18a61afc30f8043022a2dec59f8afd121630dc17a90e117723efca5f8769049a0f5c53593d901ea49e44e58d11066f1d9431a42eb881e102462a8021165a30ac60e8c530d7e010c606837512160d8c2288c370742339c06c83371da9040e72f927901ea2cd2010c6ed00420bac33f8043081223dc62a88c5121630dc03c87bd0a0e4ffca7294bf020647047f54a4581ca1b9432346ed8dda240462946ed8dda01e417588c71912008433f9159117e23dc56680e512163154a728c3723b6291405894be948b0cdc89691c10136405c03f46ed881619fc7ca807885d719fc07386490086040437680e7080619fc2708a4506ca4814686807f0b76294c1d3843d11a60bac6298c491c4a3e546204a5384660a3c755806e948b039c201867f2532) (ReplayFast.packedGroup 6 0x1c7c45247658d7e1d925f9c7d50d2d0a9e1538dfe8923123c24888a497df0d848f24bd9a66603c25d5d3fd1723242480a4b5f96be071c00d4b5fa9c2071c0b84785926e23bc10f8784945f36d44398a2e964706145fe4ae1842e1e02303c8731a0107ee15881fa890b360473244619f9e01fa13fcca31166399a0c2c90b030a2e4472b888d0c0e11843dd827f165a2d7c5918bf515c20f541f883fd080e2f6478c94ad1756014451c824d19ba31fc1dc8ca301f219bca3c848522212b863038e6f08c3395c5f78db104fe2fc45968bf3296e2b8213fc60708c2242c1f8890917ea2ab45fd8bef0c02365433288f7120230045ff885f1d0609fc5f94d9588c20fc469e4bf9821e2cd25e1c50d263a18646d487a100da518a230c90b0cca181c23083fd155a2fbc4848bfb17ea180447b8c011a7a24047418bff17e61c141dd8d9529611186768890917f6181c47b8c0110be06140288bc30cf614343dd84611202159c5fc91f517fe17c44048ea29787242c5fa8ed117562f644848bfb178606145c883d7049a2fbc30086651e86138459a90b901ea54b450641858c0e06146d84ed1880e500c3034ecda1be4f1c8f48eaf8ed601fa755cb350c913a7e2708f429caf24245fd460791ee24045ff890927c5061620481850f6a33e20c2cbfb030a2fc4596860715c323dc600460797e6217c38288db157a2aec51e8d3f13f224043038bfe830b2fec204811515c22d7c47b867f1cae2ab46008bab17de3efc42f8601120233e42108bff17863a0c5f987050d764c0446d8d971c7e207c4108abd03aa06146498e5f0dfa25fc5ec8f1903ba0f5c0d64e8381620b140a982c90ed21a8472ecefb2775395e47b867f081224247ca93e312022ffa720c67f11891e9e45987a7077135c610b8d710b41389e37193d09c4b51641d24db38b0a4ac2303cae10c3e1adc31a88cd031218cc46485a716be0b8c49f8a83126e28644b68b230d321a5c05084c313f605646d981a9125a1cec52b860725c536ce30f86990d2e499c0ac80730aed36c64858bf480cf019c39d4d7b8e1648a23b2cd110eca2b9a1c6c35501920e326b8c8b1116a321a6b7d1030efe1df410b93e09a8344b49c74d39836a06eca1f4d23a526343687594509a0b198c9534cfb90122164980468d9fc61a344644ce78cda41ba669c5330c65332661d860118a527ee01389fa95b31cbc56c4cc1807a334a656c75727c932260138f14990b00f480b4c7981c2524a22cc1cb08b1175ea2c85d698c746ec399486b8ebe21aa630c3a9215d0dae1b58cfa9593059c720436d86d22b22078c36126b903861b580f080ff038403f416182c201fa0b3c16700fd043e087807e81af035c03f40db81b601fa06cc0d900fd05b60b6807e816b02d403f40b9817201fa059c0b300fd03c61b6807e813f027c03f401d803a03c20bac01d02e905c600e817082ef00740bb401b803605c262fd499294242e4a4b4b41a46e2bca56fc52b0ce2197255bc22b05260a543df80528abb182c295855c86973a9470d42c99496186c3de82c9005e20c4415942712160d2c55b461d8c3a2e9255bcbd5185e308461d8ba3209a28e468388f7154347848d0434b8c3620144158831005e0b24525890b11ee29943de942711922abc5588ab3147a3b5c52e84071cde14dc1a58bd718622e948268c3c869718741a58ae7019e44240b98bca9497507430d4a29880e3e52442cbc9030e2fca30dd12d002a06441f88665162a1e444624191802a20c447b82c9106a44b4419882b0c3650f41f88487115a4bbc0c88a4b0979186e0f0802f059220ac402861b179244245e3888b1552341c46d870521611fae30f8f0117e5186e00a810303c200bc41588050c36307460a8c0310be4c044858c168c3720ac7df81e1002a20c4017912d100a242c30d47a380422e7a30dca6511922abc5588a3d1dae186c0678ae706970d2c615461b94ca23245598a5d15623b5c30e80210c360d2e1a58c248c3b2e4c5cc8bcf20fd186e5578a3d07ee19cc0f28149017e2b9a0f0c015106200bc47b82c91056201462d8bd71862040c0f08c230d7e186c4648aaf147a2b9c06786731749186e6188c5b0d7e304c5eb8c5511922abc5598a3d14ba242c61e8e65209a1c048378ba483c344b40f08791162a0a8e3158d7a83c318ac1f88d7b1189040e1f88e6e802b005423082c911ee00543378e6f0a3a12b415140ef8fd62ec200ac90b002a23dc41882c9105603bc62d8bd517d62ef48e887a281df23dc418882b002a00bc164880504de221408181e111be2af455d8abf1cbe34fc76b861b17962f840778bb28c373dec615834ba16a30120f0c02f225a199458a879128023302081ca6516820eb44649109155e2aa472f8d0711be451c077c34f2059005647b8831005e0b2441a912d106620ac402876908e6040c30d8a291542242c37a826f14d64bbc7b6834b20be3324a23801d09a603bc4428015097a069446094b8802b1874532880503aa06440f08fe705821fb400a85ef0e022adc4648c53182239dc61d4ab795522acc6838a5d0e762b1a442c88518b52a86514861b020611cc47b82c9005e20d48968833106220ac3b487911542242c977834b14e206440f084351fce0cdc16087f1002a14b41df434b8696459c1898089010a10cc401872d1bbe194a514c82b0c36))) (q (q (ReplayFast.packedGroup 6 0x3abc2a9c7890c9111c6238939911ee3152238d39910ae23dc6274317862e017e02f86e109a10c5e18b86b50dc64b7c23891c3004219940878c7919a217a43918ce30a5e4c1469d447198a600f462a8fc90b1e45441b08855236a38fc3808d3719a10c5e01084711f92163c18b90a9270511c601e8c5523b60db4982820329c90db68e18bf880bf0da47e48f0123861e1c0b6836d0d6244fc452940d1e090046332866f118e515a004d0550cca002460a8c2b00be24b42388c2914b2004202fc66f001230146188c2b0cca305402f8ab115663b5c52e80111852202483b4471801230ac3378c051762017c3008673172e011c789854509c219ac463866523a62cbc5b58c31182a0ea482a892d1852004452d8a551dae341c8c8885f24d6228473b826f11ba1c2c6ec400980be4154332866b0ce619bc0048b4908e22e945e7927d173e2e547328b9b14b2295c67d8a3d1a7e2e7457388cd0ed202fc21e900b1e025372238c6650cde19cc335905500be00242388c551772307438280470aa628f44cf8ae717a202fc1f5900b285e10f41088af315522acc6838a5d11be1cec239811f1086496a2a9ca59155e2af446688c905c61faa238c6650cde19cc335905500be00245a484e1002e308c52f8e8109de13cc0ac870108e22abc46488051eb250d2238cbbf008e199461186010ce628f4789904d15ce150c5eb80bf0a360fac030900b1466197c08784df08e211942a941599cca296452b8a3d1e2634fc4fc88cd119224b41718158802f180400b4159887a00ac34c869702fe130c0ac8b671dd50566300904d15ce02fc8058b57174e016c0238a230a8617342bb4009918e1bd46069373182652846018b930012056452c8a57147a34fc8268ae7119a2f1405f905282b30ea482b81588013300ca508c0d14e600220acc7390bf217fc2f88ae5164e13840ac8a3d209a2b9c5e280bf01860d8480583a3087a4c341088af31552341c4fa86970ad217044028e45098605644b2859f0aee1dfc511875d001905665248aaf125a4b242cf400996922c9c606937315ca2d8c60994a118062e4c3198a391a2228f468389f514ae2abc78886d50d2e1ce46bd88cd11921c842e2888f05c624dc470896d143240f42bb800902b12d265a48b95093e2ebc8ec85369693187c3198a39147e344451e8d071426295c557861d119a232417187eb177e3d4c62a47eb9af61c147328b3f15fa4cea008d0550ce619ac337861d00be14644638665176230ac6188aed165e30148e986011cca1da438480112172283c7898d111a7e2a34319919111861faa008c05f20aa19cc335866f0c3a30ac60286010e82076c463866523a61da45978c311762146427084ef11422f24780801107ba38142a3818491431da482a84710f323c0440288c9030a017c82a86650cd619cc3378aaf15622aa45598a3d1e26341c52e85190a6e373c30e826f1142188431194991d02187ca508f9b21ba30ac59786012096317c3a08471128631b427084ef03b61e743cc8937122a0844402832f088a461a450c66f0cd6199482a8185155e28f45598a5d0a6e09bc31a8633017e1384805847120fd167e3828697077639942cf84c30b8a13e4666857680bf19ac332805f0cd630dc4508809186a20646e28769176619cc5cc8665182e41cc5e58cb71e020f745a48184a0e719943358c170c3e30dc4508809186a20646e28769103e20844028b3315e22dbc61e90550ce60d841f580611e0206148398b0b1b72043c11c84710f32299c2828cf511ba01bc0bc903ca0e730dc42f8c3c914319ac61b8c3d10be19ac3329055186e37045d986730cde41cc450805f80be3092450c8c9155e28f460b861f0a6a18cc45080bf196e13843b4900b044a41fe3cc8465225941ce3358c370cca41544648dc100ea2abc72d8a3d187a305c61a9073184a187c6698b84a0e719ac332805ea0ab1994335805f1ec5414e21e900a995332a46e486ad0d6217944524ca982d632a2827c859197940be33287bb1e85025e04b892c9a9f389411c8d4f0c920e8428394589c4b0e8c71283a6a05b224444c82d9060a245a659c0d5000e32ca5e1c50d0f7619ec2b385630bba2f0a80bc5770d2d15461f58dbd0f9a1544058500b86c24ba23ebc76b0fad389645c87d728b1355e6ab846d9e6611b48054d579aae351c074846f0c961e5c2838e249aaf40b480b8d571d5f1db4757502d8c96405e287951aa0171bcc7998d4704723f941d28fff917251647f5c5070f3d3f9679982390de6351c321879f232e3aba4e4c6bb139120fe3ce87a10eda1dac425883f08aa0584a7b4bd198561e8c8268bd09fc3498c046949a9b274aec6c985130c913f3662d8c4714be30c43ab86bf1bd1343e0cf843685db0bb421b4b8d90c6343a518ca31171a0f6c5e04cdf8d7e337a7decb97019e3052686cd0d1d653eee5578abd1f3a21c27d1c48727393d064d489b69e572aec53794fa9e2b298c69f877d11923c1e27090ec9df34c449a88ce911493b460a586d49d474e4c6bc4e838a524e4272cc71926a1381e38e8e069caf16ec905430f8f5e0c3c3d54db58cca0fdc1f58f429b6319944628dbd07ee3d0a6cac7c322512e467dd88c71721060629484ff03010436338804f021a39640f1906f201222926c0c1d50e7934063628fa297f705ac63b4bf58e46) (ReplayFast.packedGroup 6 0x2c54642809a8403242c00a89010402316c3158c131f7e30f45df8b8716122d2c4848b2d18aa040c6188e8103221214a3d8bed1dba061427983571472150454a44f38c56316c58d84090ce62cb474084f31212040c3b4863324e21384966814522921e7c0f288eb00de16142f045418ec61d8490b8a39147e28f466e89f51dae2abc8c487eb113e1c8481c8a190aee4752279c365046243641cf9271087a3622242c201002a19cc3158909020606443b4890b12022cb45358a53238252d46fd84d3277e3272100cbbf188e18ac48589011636316c6098015165a1d5c6188e811e3e3c845eb8a3d08062abc466843d2201042e59691be802b240424284f306ea242c0858bed069e08045d28bbf07b630f4596801529d608448248fec802b121427983751216042c5f6834f04022c6c62d8c3d18262e945968c311692138400a44f3921212145eb8b2d1d0230c40858bed12162c6c62d8c23187a304c5d281031692457c3b484e11daa06141ab801482b303749cb401582061da45df8c5517da0f6c023890b187a0054126879f134a084428d827b1b5a268c07a8a5d258a197a085c48512162c6c62d8c23187a304c5d28bbf07e215042708a5f09e613bc4848c5502061da40858bd706c22cb40308c311d0200240ac88c51e021c048f38db918162c2c32b8199021e37ec29685e1114a1244986925b062a12f2085cc5b174a0dd41ee80cf1e02061408585518886133a031d45f00c51506242890b1636316c61e8c13165a30c44848b48890b2e9424285412156199432d81110c560fc448489011a7a316c4858c3d1826315430081030e022efc3e681e10ed23ff47808739030a29645628f1317ae42e42a884e10e5a3f4c3cf80890bca50b22a0c4850c562efc6098ba5008e242c28d8a1709c2134c2a08a0f1a7e0fc448489011a7a040c62d87cd14a63ff42878795030a4f3c527ceb317ad285e3328485174a36c47a18a1712121f3250bc6651b6a0d846098bbf1b62476c35a8b150c92146c023890b187a2e1c5848b4b0f6a167c7f28a4f18aa040c2a88c5b00de18040f08c310b2e150c3cf8a131e2608c452d8a8d18162c2c73287410fd61954383870303b6324ca0b82fd18d912163328ba518262efc5f683db18be121428d824d199a192458a8f431d5e26943da945c934b2efc023890b187a3154081860103c2150c3cf8a1704222692666c485199e317c242851b177e24247f486b50a0e13843328c13174a011c0818a53120215040c28c5b141e34fc7598bd707fa353a242c665121630f46098ba5177e42ac32d8701039e4aec78b86490d6a13844848c550c02121485c4c5f8cca333462f90ab0cb6073c95d92ac999f36ec78b4ccd98be32f633290ab0cb6073c6c94c5f977e2e946098047121630f428d890918aa18042a18e4f1419313e5db8a6e9787036c3234b9f9ca229ba2f3c1c900350e661b18771073201fc1d245918ffa20042f38590973b0ebc5da4b258866126c24c88a48eb320240b9474397aa4a340b941039202242c008cc4f18aa316c3a18ab11dae30f40088f2f1825004600891a7177d00460088bd7189e31543a18aaf1cb625947658c4718aa040ca0f8bec8803147459240118e862aa44fa8ab114fe3b5c5578965170e2c245a58c4f18aa11c40088bbf0802311c4038cc5197a240462d8f611fbe084410a821b0986166c7c181850552242c61e8b9d292a22442fc87590c5643240758b688eb330f462d8759100e2e1c5848b4b18462c6c0638b2d18623a043839028973b2e7462a440198aa1004609874315623b5c62784711202316c404890b173b386c61e44018f7600445df8743155e396c6278c55283e2fb43378dbc80231004407866b12021004407801118b510062008c4f18aa11c4623853f100e30c47a88c131202242c62d93011879203e2008f948e87242c5ce8c23187a24043a18ba5101e2c945cf941d182631545df8601008e11c46278c5b1012386c5468f130a8a138472d8c2317861d7c733904517d92f0e2388c13189e315462d88091c362a3472d875f1cce36c45f64b9f973a308c4808743101e2c946098775174a313c62a8c5b101230f45c38b0908e22f5c7088fa511921b3402d8a03173e50745df4b9f8c02011c70d94df1f4d2c9655683fd080e01445e1480f989e31545ce890118b6202461e8c23170e2c242388c47259237c461886b50d9e1b3429f8bbf101e304c33d864509c23f645308a6314f22a2c6618cc518ba52544488569127e016c2fc89af144615d40058ccf081e4fe2407c7591012386c5468a8b12ca3b2c7ec8bd709c20ff4592880e8e87313c62a8b9d1202316c4048c3d184611c45cf8bbf18be304c70d8a8d12ca33346238df11d961ad43a18bd6999b10245ce8c230cfe313c62a890118b630f40588f891861317e5ce8c2318be1eec4504c5f973a308c33f8c4f18aa240462d8c3d188e21249648df118621ad45d3c6450026455a5cfcb9d1202316c61e8c2318aa102c5cf8aad188e14fc9648c30973f313c3af8c551012304c7978a8b1e2a4a6c6234b9d989e242c4808c3d18aa489462d4b9b9202316a2a7c8090a9d29ce1fb8e4091c301fc1d048a188123902447c6651e2e395c32448438ebe419a3f5c32f104238623c4c6b71fed1e1e35a8e228ebb1aec46487051d25153e2a7892c8b3f)) (q (ReplayFast.packedGroup 6 0x476a539c443081e2f8c5fb8f3908f22af48b694511cbe47dc1288253055d29ae5968a679a7e110c46388cd1216299252fc909185518564848c1c868b2dfc4848b7f1a7e2dec30a8b5b16f60d145b38b7f1b0e34fc22192931f16201440c8b7716e61da452f8ce104221e6c9dd87bd16d6061c6818b8711ea2dba52fc3d707b22d4c94d8b4e8c2b110c4858b6f1a064a4c4668f8b16d6201440c86b516ee2dcc3b484290a4d13464d594bc868b34fc759862b0d7e2dac5968b7e80ab1de402a403186c206bc018905c847f0d1401e80150c2a14fc59684d10cfe1b8c62a8c4718b6206452f89651e52138472d875725be391c30d87710db230f489491b32382304c16286010d4208fa52fc03d068a311c30a8c55002a2cb42688f690cfe1b8c62d88190db230f496f853f0d6a2a3455785e1057646cc8e08c131c3621548a88f3b0c35134601e80150d6a0d142688615165a4b7c37086d9080e311c62a8757187a14fc89486651ea2304c75d8cbd0c021c0438f90bd0e7214bc52c8a179cb6391a30ac6151659269696f8f77221e027466847f789fe498c3244615807a365400a44d1921200f400a83f5068a14fc30a8b2d25be470c3fb8bd718aa1f1c60986d9187a18043718c5b0dc21ad42688c01058a1c0456247f784660d841d1863d9f9201fa30acb2d068a00f400a8c5507ea311c35a86e325be29cc9828c5b00a60d0c14e8757042227421a2c03d068a185452f8015150a24240818769005e1e6431e8b2c868b0d1430ac03d0e66285c00a4345807a1fdc3b6876914be00546538b2d0206212c96f86e10db24a6c11a83451e3a1434029829704ca022419186151c5d1fde3fb803d134a297c596810325be00bc11a93ba94bf00f462c49a5807a26923fbc03d18b200f400a8b2d25be1b943fb49cd807a2732527c3370871285e3de8732939b2cb462c49b18c8618f46a749a5802a31624d1c5f90e061ce23cac44129791d661b093cc8e9f34fc92545d38a4a17342e986968e8747744668c5a82bf068c0cf815f0b1e02f230dc0db0c9117865278c008baf007c3b885908bab1b8c46a452781c222ea279c82318d64eda051c90b07fa056400a8b2d12024d0c5e68a6509e614742ea87d30146149c59f8afd16f62ee462087a31856513430f87572a52394452b8a6f157635ec5a294f324d626c2293cb2d06ea0ebc5b98c27176a2cdc57a949d10be38fc46d843d157a2aec55f9397147a396c69f89f91dae02fc5a687210d321a5c62e863922c2130c81c40a3960a2ef46228c53185e4744550861f0eae2af455d8abf12ca28f472d898b015627e476b90f50a4e2d3431c86990d2e42dc10d84c90b9a028c8aa45d5802a056459689010a3a29945e6934327fa2bfc6228c53189a30bc5508e0301562af228ecbcd26e2175c1d791e089e719bc5e6801511720d841b2836328b23d7c1e281850a521c047ea865b139a2aec0e78d3f0e5a384c5c48baa82b32c3c596890102b214746108c2f1cde187c1f884f28a3b24044858a6502b2147400a93991cde0f541f885e10baa2f243a18bca8bc3307460d8c150eb2305a2ead3990baa236c46e8bcf228e06ec23f834f0bae1784612861f2715178606784cf089611243828001165e30a480192c28baf30ac3828c368bab2af455d8a3d1a7e52bc4968bd1186d13ce5de8c5317aa4fac6264159965a13cc3b487bb07fa47a430d879b0f3208e42858501288a4c340ac806e8a833c64a8140fd81fa222a279c7bb0592042e3b4810a890b299c46e41e18c1e142c2b3410b8f361e64551850b0a02164206ec7691b0a20c477d87991d7a142c280808916a2164200ac901021600543dd890902061da40f0879b0f321404285890b080203745518b2d0b21037600a810b1212242c2008b2d1216005408589090206100461187690f7607843cc85010a161e6c11c806f04620374a2c8c5b163613847408633147a2abc466843d272d0786085890903c2040a085cb9b02162f5c2428909020631545df8c47043a242c61e88191ace10846528c3115624a4c0c2805f274512165df8c4702162f5c4858b9b187a2cb4618821d1632108627992c884070cdc45d410b8406042c5df890b187a0054623866f12022424210805118aa316c40c810307fa1d5c2428b2d0a823c5453745419f9e1d5c3d78af70a36215432d8e1f0bad121662d88190eae30f461891dd259237a48338aaf09c23a0472d8645162a1ebc37d851b0b6e3f1a085c90b187a0054623866f1202242462a8c5b1032040c1fe8757040612145378d3f1e2a042c4644203977e09341018bec89e73ed45574485869a311c3ab87af0a3622ec7e4865b0ee2175a210c90918aa19bc4808c5b10320ff446287570a622c245a590f325d61d3c2108c231d0246fc6898cdd152a37a455787af15ee13b44b285d51ace14941088215140e3e0c48a835f0309108640c8a6115523ca47bd84e1186251fc59642039212080c081423f8d6a1b8403a8855164108062838a5280f3039c6a740159f7e242c00a86730402308c03c8a7305220fdc73f86fd021241bc6fd81c5008617a429784910e5a24246ac801f26ae08fc08187cd106a008a03ccb9b1f7e00541008c230842242c13784852746242403c448592163efc00a8201184610849fd88c7184619cc484810314961da452985071fae) (ReplayFast.packedGroup 6 0x231c58d8c2306ea1ef41fa8cf9174a2cb40678e810c6a28f44848aaf020646342f04011802209b401f8c5880e31c74452403f802210645a1803f00520d144ef8d3f08864a4c46682e10b52056c052945103de01c4133821d23921f6401f80291a7e4a4c22188cd0b520b841a2893704da0d441ba8767144a09bc8418a9680e334fc9498443119a16a401f82e100520d1449d801116860d443a18b1900e22892052c03f005234fc9498443119a16a41708345014a056c48f89d912ae04546c3835108f233ac3a183e107162894317921a82b7004420c8c510d9e243461c4071807e34fc94982e1088623342d48345005224fc4d7893b1322247c4b989df06a2088c70494bd015a056c03881b3177d029620c801118a234fc00888c7121a4a4c22188cd0b521ad401f82e1100a00a4108826d068a277c1a88ba1201a30e4344873315a63e9460f893f135e02945dd8743069228940c58be907da0a7414a805304b244f46219015042e382421494bd013e246a0c5c03f005234fc9498443119a16a41708345123e25cc00889df06ea103c79c80ad02b645b469c8a6a814b0dd4133826e8143538432f403f86a202941a284191a7e110c46692930b52361c1c7802703f21dd40c58b0f1b0e0d44221838f1a7e23340c592931cea09b400889df05ae465420e81b3014200fc35f8a8102b625c44eb8c5908f20cfa01fcd8706a2110c1c789df1a7e4a4c16b841d01424654466818b1cea09b40088c59183e11e401f80d512a6275419fcceb07c100fe3b98d3f252620140fc8011102e312c3b48ecf06a2277c8ca826d18b211e45f4847b1b0e110c1c782d7083a02840a581b3014a02fc73a83d5068a04541ee805317762c843dc822b0f320cfc2838a250ec61d840708b49017a170c01f88a4814b07e46c3835108860e3c69f88cd03164a4c3b98e7500220d144ef840f0c5e02942d082cf102e0b5c8ca841d03661a4c0ad897112aa03541ec8c4b183e30b45f487691242149a2d0c0a50c5e062c35a85a9017e009c1ea891f12ae035408a83d907ba307c5f48bbb06921ee432585070a1e14340708053053a08d4115890d00de40340b1810f017907e66c3835108860e3c69f88cd03161ad494985a9100a1dcc05f80271cea00441a289df17221f4c0fc862f014a168406a83d907ba310c60f8be91776280449f89af123652f400590750d1244cc806491b923e25cc35a814b0d26056c61681a7085244fc93088a5021e2dc22d0cd3f0886233494985a904da0d144ef835112a2255c4b6891f14020b5c8ca8c47083a11f4349815a83f3361c1a88443071e34fc466818b252616a40138011068a28940fc80c11686310c6fa92aa83f30d445128d3f25262e443e98d8708860e3c466818b0b52009c20c826d068a277c2d08b37188e472416b9195083a02843b18761123624744b98957135e07e457980d48b4334fc22188cd03164a4c2d48027068a277c1a88a010b42247c49f897312ae26bc65994bd0d7e29423b9c4190022314220cc0111b0e34fc2218351119a10643448ba9071e02fc3b9900c975310644ef8d3f08860044136888d1f16384446692930b520d143628029127e26bc5da869313260d441ba840f144a015413393f0952f1cbc8b14419881e0dd44638d3f0022223494988051032110c46686b5083218ac2d48e111f160d144ef8d8706a22c046169353188610a43b487330f36084473a838f0316247c49f8957135e32cc1ec852717d1106669f834500222c04136888d183e227c4d3896d249631645d48443119a4a4c4ef8d8706a200dc54b838f0c5e03245288a2503f2106254bc0291a7e4a4c40c8443119a16a47088f8b068a277c1a8891f127e1d0c4b98993135e28941118bb5015a07bca614a519a7e492c22188cd2526277c1a8862f019228940ad81b314a107e623d847d03f22a5a528d45127be29440fc4ba99a7e110c008910b11992c6669f8443119a1b1494985a9068a277c1a88b1917512efe2719450976b110c1a8841923f60c242714ba98e862892136c8fb04d91dce35a913321151d9e1a28d3f08864a4c46686c50ee616a41a289df08860d443b38b1914492c3e50891c88ecf1d9c40b8b0e96932d0c5808c6e96431ee41a483ed05392c3e4ef906d0fb22c3a58cc69320f207bc8fd4b0fa0721072136c03d002234fc221900d1199004658780111a7e4a4c1b688f511e62c6440c8c3304da309a3a1c2e1266201521b6c01106da00f43a14b0f80220db43a1cc471a7e2424a4f8c5480230db46c388c7161e1d0c01e8b2d0cee2c844848010964300f4596867f174a00543de844305921da49dd8799169208445f683d91ce91d0e587836d1a7e110c4638b2118621d0c579867718452c86587844316412d262838526964334fc47a88c7119a19945324b19986e09b46154b0f86da28a447b801486db242c1b64ac586ea28c45d483d917150db6484836c94d70f64761436d94d60d144ef8d871a7e110c94988cd0b520db43ba949f14023824a088c370f462bf468186cf185624fc48f8317135e25cc5f38f3908f20f64a288ce11f02138c528c07102b50db6535836d14a230ca1b6ca6b14a20db2539c7690a4d0db669f844311ae23343678d030d6a4a4c4028a6b068a277c6138af5188250448e78f8b1c223c6c214812712da269c539930506da)))) (q (q (q (ReplayFast.packedGroup 6 0xe4047910c8c07023c30149bf8072023c4df4b67807243fa5b1c03921052d6e047909a96af00e48664b538072023c8c74b4f8072023c7024b4b811e00e481e4b47811e458a5a1c039011e453a59fc0391a692cee01c9002966f00e4819491d80722472006c0390019245601c8914966700e40479058923300e448c49138072244a597c039011e31b24a3c039011e251a4a1c08f0072250a4a6c039011e253249ec039011e24f203bc039011e01da48fc08f123d24fe047893e80b7023c02d493b811e24ea595c08f192524de0478936964f023c6fe491180722442438c08f007221c258dc039011e379258cc08f18e12c3e1378184961311448484ad38dd644ca553d4a517f92a7662c8bfd18862fa454bc757204529ae5fe8c5118862eec62c8be910be093423c92b694a32f745f893771fa91d9e1fc876693af51644eb4a4d83c6041c0a149f396be196a4ecc0d911d6050a4ebc0d907410c4e1899362939b023c4668721231526562288df89323119c4f890e7257d25c620b841f02fe45b2205d4590cfa102a232d4590817039c20540718e3201c21f9c76b1066161477d436b847226c43cf413b87e60daa01cc0391685025e11b83f906921ee48f4829d052a025c9be94cd0ece495c029813b1b95025e1fc87b9046e0d2414e91e9261a119441e8ccb0f421dac9b4850b01b2014a01dc52901c100e64c888f7169600e459b83af139900e64eb899512e200e401d88d712022d1c484890b212a2cfc599818510be1ec46588abf11b61c043828b2f165a1994200865727d237ec35a86e525be025c3278b3a932b26544e6c901168d26564ca89cd13b22d2c35a86bb0d922cbc59581531359276601e88f5165e1aec5994995932a275e47b8b4a932b26544e6c90b166526564ca8b2f165a19944d68153117e4ffc96f90bb016126b61fe8d3c932b1c141fe8e6f164e39dc4c8c909167d25c64808b4711ee2d2ca0e8b2b165a2cbc35f890b1212101c5998b3f1cde1c1473b8b2692bf44f411a8f3292af023c35d8f7b119a1a5c34c82e30b3a05fc8e4492191c64a9a48dc79f11c71db43b5861a908f21a4a0984c9187d1f6616182bb02ce05742c2806e8833288c2bb41059d66110c55789c11501024e9648c08804b023c01289ad0099023e5bf810516fe242c3ec8b83011e2d4c5bf8407012624245bd409396de2dfc0478b5301260ebc42f8b731cde3e545b184191e8e2c1a3ecc90116fd1dde191807c8ee7198c2868b148e3b0d2438e47678f7e08dc1cf88b91aaa51623adceaf0f391c762028e368c5f058403745e1a642039499345a9962a1fda2d0c5e90921153e11b810a8a3320247bc42798f7e437a096c57901c1023e0478b7e82170d8423393cc812b0d844f9409188020562047c08f12022e0a047c90b0216267c0488f1312122dec047809516de04b45c3885f075e32845b98a89152639bc6838a5d16c6236c1dd85430e022dac28d90ab165904b65b7890916f6024c04a88d70eee1aec28c8a5b1dae04b444b409181222d5c049808f07aa0fac13e824d16b504b646b877716de042c789899f12122dec049808f012a11c40968a5714b634fc76b92c911322dcc40287690a9e2d8c526854309c21ea413c879e8a9f042c4cf89091cde1eec1ea85a10c5d04b65b788d70eee1aec28c410b92122dec0498095021502464848b7b01260254048810b951a225c42f810591ee2e1a048c26702163efc4cf85a916b604b42f08091165a41bc48586fd18ca17a40e292c0812324245bd899f0b522d6c2f083f7021604b41338b630126024404a8e7f052241bc48581091bf6191438085e916de010c35a8a9d020a153c40294b316ed1786085812d1e26248c5b1837501222d3c2f08b671d3e29322f0c0cf1b1504b6491808f012219cc3328b4f16ce0f74096410b8cde24245bd85e116e61eec08582110c5e2a344cf85a916b60fc4553462f96f6024c04a8899112e201487d8470821724245bd85e116e61eec1ba826701260254317899f151a226444b880508e2217c5c3803d021518be87783d5118917860498095043a20646b390d7113116a6049808f07ae46b213cc21104f109c630f82708b430844877457989fe191220ccb6f20aa146206ecd85132a211c41887991df603742d794471e66546a205c4ff0c910dc681a8330868b192c2708f26867f1da44af42d786c247f2136d20929a6238a11fcf230e75040e1fc8dcc814b01bc3758d74802b242c1368909020631540528c3d002a44a448087bd0f8e316c6238c1310321d5c16b823f0c8a0dc473888551df90b5e4848c55187a005413691290f8e304c30087bd188e1d5c4808c5b1032040c3e9826716122d2c5c38c3123ba4b2421093011bd23c54554886310c213c42738a8b13ea3864151c2d9205a0cc44da8a19128615dc0a787070d3509b613680a51afe0052136c26d1212315461e80150f7a1f1c6238c13165a1d6c6188aaf25922e6a136cc2312123154052801517ae35b44078b2d12023f320c5c40b01ce449c9028f690c924eac90a40a5854619bc339890100a600542038c2318b62c6c0c587bd014a2f5c0fcccd50af1062e62d8c13187a311c484885118a9056e2c78336814b02945f688c71636308c3de9427174a033c1ec8909020627343b48c3129d62b9c1088a3d0f362abc4029386814b) (ReplayFast.packedGroup 6 0x17ee0778c15121630944848c2b120230bc3c38a290cde17ec75c478791ee005448488848bf71da42fd8901185e061448580ef14ca2f247598aaf138223dc00a8a6715760d442218c15121230ac164885f0f36061c46d8211284e2a045e745fb91ee005448487bd110903be485890111ee005448487870f7a22f42fd8df9030a03bc0c38bc89bf31da476a8a531fae141c04d81a1159a40ba2fdc90b1212240447b8401185e301400a8c291b5a17ea077c90911ee1e1c45e8403172e167c00a87bd185606140778ec717bd03be5d883db01dd1e1e332890b184a240448488f7080230144508b97185618046178015145223145d883fd110a500461484710bf62024546878700e937963b68d2e9a2b2cac5b94b4f9546421a329c76b0eda212c3c680df02c2192c75a84348bf730a46128c2b08e2202470d45579a2a30ba077c35708f203ba016cc05182a2ec45ef8bc907ae0d3c1268015172e3ef42ab8047005a133c10880f508963794380865f0ca6146c6fc8c2910d21d7ca628dc70bf62d3a6fcc769032241245298df58a5a53c26f2ce791cee30a48248c2a9bb3201c75043bf877e0cda6e8c36322f111be0d0846f0741265e4a3899704a9373e76f850f010537161ed8ca29b772d848ce87fe8bb317648718b449b73347c9cd4db59e2e448c59a4a5b9412251a509cfd51de6411a506d0b9141a284c6838a5b07762a8269cce5b1dae366c16e8d39160d36c67e7863c9b5b2a345448e5b1a0e53ea69dc43b0636383a542c6651a762a146ca876b0a0e3b1c7a14d9581c2043c5854d93a0b62cd26c5c5bb217a32f26c4c6cf0e7535be20180db0ed63272201c67f080601e26aac93f150620a22cac67b0816165256dcadb0e5935063968f6a9a7734ec2838db49a7736d48de8bf89a730c0448b4d3786963dba4afc7bf12bd14e63df853912bf1dcc6a3895e99c3039c79988d319c134d639493509a5f1daca3e80429a2701b48f94cf98ed200bc72e4ceb8ed23502671d20b0de2191a670c3ff26c1337e03f864699ab2344a6a8c7c924f18044938e1a999f30e438087051c8630b2214c50f0851331e32c86170d1d325694d8407155a014c66a92848b6f1da43fd428b8a1a16fc2db828b2279324e07383e90cce353a5fdc7b907ce3b32252cd2f279d128e25184a4959303a475793d300dd2aae3b48efb0f3d073e0e78dde91831d7c42f93c911b62af455d8e5b128a1eac2e68fe28ddb1d7c42f86ed157e401481a830919265252376c85f1dae32c444983011c2d1a9e3b5876d01b114f604483ed0922374214bc369052e2292214c83d0f4110361148102876706345a342e786c6121c22883e50eb23d9c1e5831b155509765fa825d21550a5e24d8e0e82bf05ac1d9872304ba057c0e0865e839b4a8414a415f89162fec0e6816b0e461ab43708fe701161a9c17383b30dc6021c3598de308a61ad40af801f010a383c1b4834d03a612f407a83d50272410433188c100a6103439982970486315c1768aaf1cbe0ee45f44139827204cc32443b38916057c0b5858f0a7a4acc96f82bb1fcd0bb65c888c882bf05ac0af86a7066e122c887415f85da0cdc0e881cf1eee057c29e42ed810e1c8c71a422f98ae382462141cd845e073417683b282bf05ac21a910f0b0e14540af806e85db0bb43768c8d08520aec96f42ed8a0e1dac117816b15920bb43534ac98e660f7a176c01f010a4b7c163853d15b6160c977422f82d60214a37822f25be1a9c29e81d105da192c1d985830b1e01bc163819f15b50ecea378a5315910bb62838a5326e908be0b5822f0a0e0cdc5298c95221d08bea37816b0916443c45c836307be1ef41d9879f05f20bb20e6c16b03a21a9c6678cc702d6074435381cd27fe325428386ed066e08bc05e4ccf82d6074435686a70c86331e399808707be331c3b58e34999b0f3c1e6824327ed332e0b686b0996711cc7314ca7954e2a52650c817102a24da649d4d715151a7e34f869b16fe1af449d4c899446111c02d42cd97760b345f44c8391d61962639c23120f931c61ec834f157a2aec5608e5f1a7e297475689c9119a2dec23f8f9f04a6398a20cc9f91a7e299449688c9119a1a6434b8821103e05fc26485cd00b610622a0c541030931be3de923298db093402383db147a267c72d827b04fa27bc16c8c008547244c49b408f928624da01cc039011e0a8a5a4c08f16911d0e047874298d7023c8e44c5f811e407a3b2c039011e1d923c2c08f0f092e3601c808f1719315601c808f1f7503ae01c808f01d5311e04780391add2be601c8af8987b00e40478dd893f700e404789fa9863023ca7a45cf8072023c2e748ef811e23ba611c08f206d304e01c91b0918700e404788c28fbb023c01c87dc981700e40478c72980300e40478cde97ef00e40478c8897e300e404791448443023c110489f811e227a48bc08f122d1cde01c87368c27023c01c8612850b023c01c8284890700e404784828ab7023c01c855a97af023c8c54bbf811e00e47e0433380720cca388c08f00721c425dac08f00724c225d4c08f00724dfa5d2c039011e40e2437c039011e21ba5cdc039011e42320a6c08f00720532063c08f0072031a5c3c08f25c52e0e04792e0970300e4047902896ff00e483c4b7b807244925bbc039011e320a5b9c03917012dbe0478ed896d7)) (q (ReplayFast.packedGroup 6 0x20147538e1b17fe2a341df89651ce11aae3ab8c5314de32c472d8a63157e2a347388c751c362ffc4028c850405154e1e188f724e61f0c8e88c530cfe026c6228c5b20de3194380851b1dd90fde375864c8787154c4858c3b12120fdc04d8c4511ee316c8e8806527ce3da41b080e7224e478457d8f31078633322a9cbbd0cfe026c62288f718b62fac126890b187624246298d9b14de32c455f8aa11ed22edc5ea409b92122c7c6088c530136149e4858c3b11ee316c5968a6523c239da04dc90b01350ae60168a0d1e0e39da04dc8f7163e19945148c5b013634f445083f107fa12cc25682b91176149c19b85071e85149e47b854118b50ae645c876b0eda1da49bc86ab29c210d204dc665163e026c3b5876d26f252ec2a9409b91ee19946298b1f16ba149c164809b0a0e143c00982b92969026e62988f716ba149c16486651452316c8ed8b150f3e33c404d8c9b14e6541a293cc3b163e30443328a2911ee316c62686ab1b5a41dc1f88527237a3b1c40280b113212d7645d88f718762c7c3328a291e023b5419b85071e8610240178a9f01624782017c8bb066e141c3328df9005e321258fc8f70cde0242490c50d1241024648589091452024256dca6f1516367c4f78cad1507245477b41fd83fa097a4c8c5071fae344c64e483989ca164241bc76b09aa1e621b2c365247920a641e92748f170b147c1878b1da91cce7a288cc8d1b26a45974643901229f4557868c8bab06545af45918192034415144b9955e24b2175c903120223c4321846702b60bac468883118fa20dc41c80e9226e12e494f8990897303a43e480530972192c5ae851309a6135400f938907f2020c2c884bb053603cc1324591834a421404e8de728c2197a25cc0e928860e9c325945907f212e426981a514d602746ae445d87f643f2175c64312062414478846711aa17544808c5918721ad42c88c5082b7119c1b1815b0e6649b479982bb260e117425682eb19ed1cce1b1883118fa20dc80080e9010612b458f928b23f1190e48089051206186c321845702b630e46288c0f185a217c38288db1cee2afc35a8ed725fa49b20adc6e313e2059488f815b1951190e30d864311e2240448289030fa61ccc02988c7160230e46288c0f185a1c14300885f1cee236c35a86bd0d722afc76b8e1b05ba225c402893f065223545418469096620a43ba87c924a64fc2399c61b0c86014c480890512061b8c39990e713e223540bc8805160230e46288c0f17a6310c5fe885f0eae386c5468a8912ca396c68389391e52181c46e84f116951cce478890112061ccc5d893f114f711a425a84b324a5190e481812e8c3723c44808c588b23303ca348c2c85734a9429785eb0ff504be47889051202199c66a82b90c36190c79986f10dc6234c2c8812f27e1164615d93bf0b224a942c58adb0cad0ae63338cd511e224145c4926d08ae3ccc37886e305720aec53d833701b623ac21984b1095a050a53dc66709fe14a43b782b5159a29ec56d8c7b0abd2e263338c0512022ff2321ccd511e22414936812f039b09bc591412f880a186c480812f11aa191432384b51a3e140c28785af01b6200477d82050f920a52097c4050c362f24478890512023ccc37882b911a60d0c0e6864301b60ad45c488a50e5a4fd4a599303254a04bc32e4b89820e3bfc0e885fb0cb90ad62968f4c839b0d0c2028acd149a0ad428384d309aa31944008efb0f92073215ac8eb0b220ad44528b890cb1186e3b4876f0ee2036c671861a980b103c5e48905180a10140278bcf18fa309415c8c150ede036c4758144984b27c46c88d1e982b1bc415c8a7b182a2b340a284ff11d5305606d852923493016478890504dd2f3e072855497931b8c52293f913e2161c68f4bb18ed220c46c287990a1e141c68f8e270b22439c1748f3290831bcc42045d78a1a238c76742b98de23ccc37182b90bad159e3e286110acd15562028554972f0994950887b0ff92bb63b8861a958706fc0e3814694cf296c2924a5f90ae3f8c91690b7112603ac5b4427f90be09fa45ecfbf2039221610e834f07ae0e246858d87104a2be23f5c6cd0d9e023a21fc865165d00b64808909185e0054016843e8f0f012496746fd9b6a476a2d5c66523b62c5437d457b91ee00522abc557120230ba2abc8f7002a00b461383af14bd03be95a88dc805b00b42038f510af600b47b28bc90f7a240448580ef14ca30546128909185630bc47b801515da509c5cb8fbd0aae1da47808dd517be0d341ec84cf089611245618a59155e2af46bd872121ba24dc92089428aaf03bc4848c2b1216309460289010aae3052016c57b01de30544808c2f121630944848c2b11ee0564602921718521da43008a65002a217c03a88050b563b740168a530bf619cca5a45fb89b237d22d5c8f7121203bc0ac8c050af630544858c25185624046179217231a30a22bdc5fb0af607e61fe8e6f0f7a509c02981f88af7242c61288f7002a1e1c385870901de30542fd83fd1cde30144848c2b0c0206144808a65185e2bb45d88fbf110a230c4a18b2f155e2ac45548ab3143628f476b89dd14ba1d042bd87eb03aa24dc22381db02f62e5c79c86fd17bd15ee76b8601103e13a427785ab20ee15ea442d1911d4a412a3c3c0ef121630942fd83fd1cde30144808a65121230ac47b8e770029) (ReplayFast.packedGroup 6 0x33455e8abb158228f469f89f914ba232417688cd0d2e1a642ce87d302fe0b8c2548f2115ca24fc3ab89eb1316408c1a7844c819b00cc00a87050c3e1b2446f88db1faa11cc42a8185019a28e451e89f5155e1a5c34c88c90e6e0bb2066c01500661c147ea818511b6215446f84730c3e1b2418c86c1019a292455786970d32232439bc8cd0ad2052c402843d1d611b0642f8788819b00cc36480150e0a236c18c87d31f3a0c4430f888d019a3024924926b0c662cbc2728a1b144e15dc34b906b13ee209c55982e3119903367ce87050622187c7908ae50eae49ac066431986323c8481f46ab97b63c845f140938d922af455d8ac1147a34fc52e87891cca024a2a9c4711d320bb2254cc0915ea399463540cd8e6e251a000c033234e242400a862b165a155c38288c70d92056405183c511120d3c000811500422e741eb83af10be093474d8af51c7e236c7318821103e112c560847f0902317c59d8b128003231c1e2834f0e0a187c36484c7158a033c6fb90c100022a6429a84cf147234443bc82e10896341c52b80cd188100b6596802c83ef52c400a40cd8622304a019c62b0066242461b80cd11ee1aaa066c909118e23dc5e640338c5603344848c37006612a2066cb2d0aad00ce2a980cd00662abc603939522b21ef41128bb2819b235c44688c7179a154c46b861f0d1222348ac87bd04de19cc0c2806529821da41648a530bf652d2019c6bf1192206461986c107fa1afc4648819186619cc60388c50c562cb42ab861f1ec6223484f8af103ee1c340198a3f15622afc57392490c66232446688dd10420624293883917ae0d4c3b18988806718ac59685571ec6187c46b888d213e07dc38687bd17662bc476b8cb118ba1f1c31a8535147228f44028809103e341c5578c3511ba23343b48527019a0614204867300664f543d8851b29691f1e3de8bb3111a427c6588b4d1dae31743158b2d0aae3d8c30f81f70e1a1c3c57887c71576237441c8633147a2abc39088cd0312149c0668b2b030a1024597803308fe2f8241cc7bd17662bc427284ef0b222f2c1128aaf119a062429389cc8f8f187c6888d3f13f2492431988cd125a13940c4893b126e246450c926683ef1ef45d9855715e218ac46388db157a2aec55f8a3d1cb6089420c8ed715ce492431981f71796317441c46c1895218ac44688d70aa61aae0ac87bb0d55154e603862b165a154c2ab46ab8c562cb42ab942711ee28a400a8dc10aa7187c35f8c8b18662e645788689111a235c84f80cd147a18d465b83fd03f22ecc636822517c2002446240cd9732223484f88d70c3e1afc6458c3315e22abc55e888b15e624b43908ac719ea23744108c35019a1da431a8a39147e290c66e89a1138e149c0c28ed51e0237545e58be1069a12bc22585530e862a522a9cb9915e2011c51892d118621ec2293c4471695033639086bf019e03345a589cc84131c1435f861f10be39dc46d8b93175a2af455d8abf147a396c69f89f91dae18cc31a8b4d0e42317406189fa826f1c147628fd4815723fc04dc909041204dc610809b188a23dc62d8c53121630ec5968aa10a3a149c0168a65157a028c9ed8965015633fa293c2090cde35b45ea852717d60d3c47b890b187604dc610809b188a2cb45508757005a2af430f898a8a4f0824337942085df059c21a42e7957627e455e8a3d0d8218d40be8698857347c4719424990ce09247314209982224246298527026f242409b418b8b96250ca884137921623dc62d809b057248cc33d818b041201445de8137188a314c3ab91d118762a8455e8e5b1b3e399c6cd851b17d6090c672865707e23e8c08893e70e5a0d842ef8f311f8a3f1ca20900a857308245de88f7026e314c0c58ba30136316c4858c3b1992147415c420984ce23dc09b802d0136311462991d118b62c1420381e91822242c61d8cc90a3a2a8473b8abd157e1af435c8d3883d319ec7a74137813623dc62d81e9246619ec09b87c71afd04de47b8c5b013607a4919867b188a47445de813717aa50f412e8beb06d2017c7808e3d07e205be7d1848708a608240b7825e84bb1d5c6278e66826f2ef447b8c5b013631143ab91d103162e8c12e93411f9e2fac1ed824d1cce29dc786896717fe0d8c7e4807f026d097648588f718b6026c0f492330cf6314c0c58c4d04ba2a7c380938084bb212433d83eb1b7a3e4400991ff05ce1914162902725be1b847fd8463279e0974177848f097907a604d88f703d20f0e4858bcc83d314c40c5809b0e5e19941e1800f0f9a3a42007c53f2252470c0078bf90026364c28190bd2356044c0f4853d1d7d003e33291db001e3d0a1e1c8f70a6219940c58c530c02026c6228c5b0dfa1ad43708cbd0a36368453a8a5d0e721c0475d418b813619fc1e18267236649cc60887c30aa62fac355890b1876062c5ea89910a7e3f2445d8f2d15d926461a7809b188a1d5c47b91d118a62c140168aa1157a2afc4b28e5b13163b5c49c894113de2dfc4c88b068d57154c5f5809b188a0f0c3ab88f724e61f0c8e88c53236630441338b05069a242c61d8cc90d5600b45508abd157e396c4c58ed7128227bc5bf8b0705ba26464dc83308d570f0c93987c32366304404d890b199223dc61d88b90aa62fac622875723a2314c33f8c5b0a7e2c0c3558d9f0a36195c75f8acf2966))) (q (q (ReplayFast.packedGroup 6 0x232567ca9f0036057c75f90ab09323ee2542c76d1a5e2a121fac48716720fd400d8369153e22ec0af89771c1e05b426d8ebe803723dc00d4ac78cfe2f0a00dc01b158b240404d419b8ee2066a00dcac5231a0fc46ac8fa3090e0da400d88bb0ed6538469d401b840a3df421d938508aa006a562c90907e2356448588c70aae005428e8bcd0d762b145c88afe958b0da47e491c1021d2a7e5628a9907e22a7c7804ac591ee240404d8015005a306c596890b07e23e8c9bb94a295433eac0374a9fa3821dbc6ca4a999202026c016804481ab03541c7498f91e229d438285570e02115c46a898f0d5929d600a8c58854715cc2b682a294e73ccc0c34a5fa16e24da1e7c361079e49ec5854a5b965637ca12ac771250507d612a81f5001637fa3c7ceaf0f1e2c42002c663000928ee4758d64946303c425181090e522b7a513c52b11492866006897a941b1dac7f549fb84c615d24fbc5ff126d27ae46a8dc305763cca4f1c4bd12060c4a2abc557185927363d687b10ec214924caca5b276526461868c3c92cf1d34475448390c2120a47fc5ff13c522fe23f923a90a311441b183a507420fe411e40a18ee21dbc3fc85e50bc602849e1483986c20f940788d29097a04440cc4827a55230f23ecc19500351f562fb886111211f1e05f83c08f87044432f47c18092245449845798cc24c9a0c3c579030d0fae3df83ea8f4b0da459285d58baa10ea3c4c9450fcd0c9619281d10bda2292317c2c105761f644528581213a18ba3bcc4891dc51d6e4118b2a8e6f352466f45959eb642221c1c77f0706232a232c7bf046e171486f8b58831306245eb43c591261b5c48b439b8f7e3dc21b7c5d508650dae3b18918861f101406b813e83370dbc0cd42738eda4e7a0c3c6450c8e142406f806e82031d5c6ce830f132d00be01788f717d900be139802f118e24246db402f8ef20e6c5258665030e04042cf87b517ce00bc47b80910dfa1ad45ed8bed07fa242c1b58be125be1cda1cdc8f717da061c3da890117d61de40488be51b5a242c9c6410192022fac0c387b517ce1de4017810111ee024437e86b50cca2fb47a185410a0e294c5f292131e55061e3bc802f020223dc04886fd0d6a2f6c5f68d3d030e2cd46c98ddf073642544858909095a06145f08be7134a1cda1cdc9ad0ef1061e69e86651e8619241cd875a812319ec0484101880e1de469e87c30f7a23dc48083c4805f1e2448088f7121200bc3de83c4805f1de40808bc11216242447b8bed0f1224041e28187030a11943b4802e88cb1e2445f877911ee242433f8901078a2ab45ed890b17c22f9c5f68beb17ca02c467d855682031e2445f87790cfe039c7b4840317be2f8c3d281010f8211942ca8be707462fac1e2821111ea10845f047a58ef2100c5f180e70f1219fc3e18be70eae481432486b519c213846f48bea8f1322843bccbdd005a09ca39bd1471ced1b067f1886b0ae6297a355ca59155e2af478887391192233459b85a3170d1a9e69f89f92489175e33e85d68ce73eb460f461d83ce0fa42288487121a523a2e2c6a726d11676440931089f308ec89e44c3869e3e4a254c077137511369cc88fd22990fae11a913c86471b3495e4319862230f2138ccb11cb62afc321952e84c7246450e401d803a23aa016c90b005909861308263250e0c8c30242099cb6190a051c757014503362e285d100e902de4fa86d48147187c36492c910a220642108aaf156234fc8338de903e2396c76b854d06b613b427a800d122a32b456d8a23165e215c383857720d5024e91c8632805b23dc016407b816e3652016c909005900ce3828d0713ea237c188926b0d3206cc61e402d800200cc00a88c70c561b24016837506c20fac59685570e0a002456c8f51030a07e4919809324d6237c138847b08fa39dc39d908112862bf43d18c4103b624dc4128dea80132cb41f58361014600246de94490f9900b60168aa91a0e2abc51e8033002a18ac59685571dde2f42016c02d000201ec0328b0e80f700cc00a86c9118e18ac466843d11920b8c0008b2d0aae187c382807b02b22224263930b209a28e436e89f51d1101ee3158b2d0aae00cc00a8209019a3032016c00100660054463862b0d920fd47a8802d11922334171807b165a155c38280cd181a2f145c9885f14764132066c033002a18ac59685570e0a1b2473b8afd0f462f4451c8d11147a341c52b8b6f24d60c446bd894280f718ac00a80330d9200843398b2d075e01ec60493711ced00b600a862b1566297401680210ce62cb403d92330a3a3992016cab314ba2abc51e80150c562cb42ab8bd10c3a1c148268e6517890006315802d00661b2400a80cd157634fc46487050c3e27e434b859d119a0b8c34c817f1582297455e8e5b00021dd418c802b0986016c50184f91cca3c945c289568633033455e8a3d0066187c9dc40cd80660054382861f00021b240668ae70c6602fc2708909002a236c42a952f29621da416487990f3e1ff43de8aa307fa2652066c0150e0a187c3648a39147a27d455788c9119a0b8c34c817f100a1a5c2ce856911be236c18881b310aa1f542e885b70f4900060008033002a1b246a585570c3e1c140668add17b62f8c35587571bd628e451e8f11006a208c4128d0713ea2cac46f83110d3206cc59740cd80660054382861f0d92) (ReplayFast.packedGroup 6 0x3b5c5a688ff077e155c1e1c6bb13f234fc00081851cfa3bd449d8d0316fe1a64208849717490efe33283fd1a9e03a469e859f19e202c2179c7010e0a1e2c2ab42f18e12230a159c90b178a240448482b31a7a00040c28c6f024d0ace0008185178a240404d80111576272c1ea8a1320ad08065d2819883ff00f42ab41cfa8b23d7c29481cf19c906f61cb863c83331a7c35c869a8323146c6e3415f8e1200d209ecd7b16f503e61ab81d901f211dc0aa83b91cbe06f2055c0471aed02460ff8a3680bf04f40cc401ba64a29ba009c68d05590006484805f08e2000400986650cd619bc596890101364ff4532802d0c61004e4808001013600b400988f72685004e485800111ee2f3400d801500be4ff4424809b08e202ac01780910aae057c01088a1276a06445ce801311121ad496f83d7159a0d3c1d688c9059e02fc2408aaf15622cc44b28ed708964dac5ab415f82be017c00d820105e24e0471e871f17ea114c159877908650bc60af820100361bf475d89a50e3e1de2100c01b06c60cdc6ef865b0a52134c7a1416f93de1b02048c05f08e2026c5c8809081572424480809b0002242c02f8b9108e214fc2ab88f7012305bc00a400181222a640488b2d00be006c0558001040209c60168ac4840302ac0488b2d0aae017c00d802f18362ebc60e941f14de34fc5628c1d1f12305a055c091165a155c02f801b005e23d40558015005a241c60d8f4b175e307417882711ccd000647e88f30136005400093771ee9068e7c48e8d283d02463328091003e141c7eb8b150346242c164890104010b26324806d085a35ba100c05f0df6102405841a38cca02442838649162a1dac76a9262812351bc04841938cca39b2048c193066e199402f80912976191c1008069034653da100c09129760804332890112164992100c09111d652ec3328647066e017c00d80b1095a2692048c193066e1994668865b017a17a403f80df0a5e2ab428687bb12021d14100803d0121080689a8d130df60a2c21684f883271994a3780b329c2001475541918cfe2e9a0c3c66507ea192428984d3197904ce480890b01364c0460b405f9216017c59685570fa6006c017840f1202026c532802d15d2305c0228baf084e061c60c81330eae2f1c918834f07ae2dac60e88f9002a4ddc442844b08922be45318d3f1b0e125c5128cff1c42189c49b805b134e244c5018975184613dc1588c710621061e480809b005a017c47b8015030e217c30a41879202026c016805f008a006c213802f175e2ba4596855726ee236c55e8abb1cb6061c3da87b11cce30744588418830f51bc480809b005a017c02281910ed21e643cd8edd1baa0b2411d41339202026c016805f008a2cb41b184511f064e5c94593c308662c24076819302e2179c06c405f830e017c00d91c102660804179816107850bce3328b1500d201ac3b784ff0a0e13542698cbd2966196c32b8a4501ca4c843c981070bda1cb2100c1332382061c02f820100de0fd417983bf07870cdc3fa8202877f4704099820100de0fd41798665030e3f243b785030b0a0d8c8ed83bf056a52cc95992630dd614a4452810719a216740e28fd328e63efca7f42f381663f243b7858529150b2645c833709aa4efa100c05f0cca04cc2298139857610cc21b88b9066e4efc64684d913e504ce332818700be1fa421687ed23563b541018437040201bc63e82f302660b2432491051216344c3518cd10272538a164c66509a6242c32b86a31a2504ce33286451e2e134c882865b0266538a100c06923724b720c3c05f0c0a080415d82c10592061c45c83370cca10ac216806f162a134c32b8071078510b62df92f488571fec6338585162a01ba1e1c901078619146b185bf0b621fea1e1c9091679061e02f860504020aec00d8fc907862b1c33281870df90f0e02f83c3086a080415d81a300de0fd4100805f0c0a0aec799809b078610d435a843d1baa3f2400d802f017e118406d88f712122224263834f12510f0e100805f0c0a3f2415d816101660fd403742c985820aec0af952325be22942f2913f199610c47e4420180be181410082c911724d2419b42c99f9205b421d420180be181410082c91f9202cc21d42c98592080402f88b906c60cdc40184d50c8a19fc93191051a1d0b2602f91b9064a0b2463e890b0df50b269778dc28403080416483258b7e16c43ff42c980be08048dc890125de1bec2198dc30cee0cdc7d88b3d0c910806323864b0cf6080479d405f80be10b48e088bb1f9205b46ea816129c202cc48087790cca3c5c44783f5193e1bea02fd1c100bd05be0b98bcc80bf017c255816e80bf123400a890101361de402f85571f921dbc2c5842b1006200442a8879100a0b240b983c282df006c017848d002a017c480877902de11cc19b8a53040610e415d87ef0ff20c9405e80f507ea01bc2ac8ad312122224263851d069e0f647604559881219fc4858e4103ca358c0a485590a250fd633292ac864b037ca5d806f19a2177c2f483250c7e526a192c5c10c82526a0b7c3631f921144230939680bf1de49f6858d0dc24b7c35992ef05760c9421c88b926d9006e54f801b00be0fc41fa801b06d22a7c45d8a850cf605bc71e4a8587ea0da400d8a9f1176199469e8f2d23b6192458a92df150a2b3c26d92270bd2365463191211f96)) (q (ReplayFast.packedGroup 6 0xf424e802f01363934020409b9c1e026c1b7402fa3d600041b4849d07a6090c01a803d04be410c1028f7d005e10ec21e81cb263221546258f3d045d00d624e8369006a0f4c0a98f7d16ca0c6c12f803523d5054e01a8369093a12cc1e64035893a0da401e80350baa10ca01ac369007a127401a809b0636054c798843482a70da401a94e102671dac45d409b9c1e0b1c0348b5e806b12741b4803d00820af401a4041a70a00ba01ac29f11f600f401093112632215408888a510fa0004625900d18a224b44048876805f10cc3ec843a805b0d5415140218002315a00ac33705dd003e3fe862f0ff5002606b80bc800324240208009121605642988001030a003c13380210f9a15ec00a82f30cca30dc112859f157a424c763802e802b0104004890902b214c4007826700421f34000857b07fa19946a780e9006a2154238801514aa341c46f94b108e6129492d806d0a1e2d8419291da802b24240ac8531001e099c01087cd001200d42388a4b0af621cc43a88551202026c02083bf0aae242c0168c370d762bf400083fd0cca353c074859f002a41845a2873b1af607544a18937059e01bc28791db0f3e0c941ce831316a20c74538403592120564298800f04ce00843e689010136002402083bf0aae242c0168c370d762bf42bd8775002a011c000818511b605cc55e8abb15823c4c72d8d3f13be27e452e85f5169a41845a28d7b006a092c23d92a90f5a31ac4599194806b251c4a18b7f1942255a016c00912120564298800f04ce00843e68041077e155c480890b0af6026c42f88db157a089435d8e76804301044d68008802b010400483fd120234f448481590a62003c13387cd11ee00543d18041121600b45cc8ad110be026c01082f30aae236c0c98172805b003c1338909001201040ac85311142100c3e6400f8082002448583fd02b214c400788f70cca2404462802d01ce487c1fa8fbf051e4c3422e402d921200240208b8b005a131a010c909001201047b483bf098d003e47b81591216003c5d989091772180456a813311620054010885f11b600d455e8abf1582396c76b8a5d0f5a240444b82dd01360c044df400f826622d4458811512120104004890b02b200b447b80150042240404d8bcd001e155c31386250d7639dc4848041001200b42ab86bb0aa6056401a837515fa1aac72f815306c2020c6d883f482a7242457e8001030a00bc23c813703b22c64739811b0779003e02083fd001234f4484890b002a00b40ac8531000214fc00781870dfa52c42308d8b25be285c55e413391ee2424020800912160ff40ac8531002a0084480809b1a7a04cc3e68bb917660efc73b86bb0aad04ce0208009022a005448089091216026c010837502b214c4000818503f22f3409983a9001e155c35d8e7715fa31043ab86ab006a262c72d835d06be054c52b8abb1af60c44605810082a700040c28d3f13f2493a099c115121200240ac85310002061401786fd0d6a39dc54b8c40805b1ef464a402192021c0400a89090082002448583fd0002199469e82c50a3a203c62440099212240400488f703ed00260a98021121601040ac80011202026c0168ae9182e23dc00a81f9175e2cb4004855726ee217c528813303272af455d881f1cb62d341e1415384e224242bd8ac51216235c0ac8531093e30745ca8c1715d201040008185165a155c29b875d14b2295c52a88191012208440f8f131a7e341c60c8c1b1dea29443b4893b06c24f044ff933d175d02c67158e1a80832424020803d002a00040588193058a07a467c86a102a507a64858041000200f400a8b2d03260b145fa81e91202026c0ac8531030a22241eb836d157652c4007810916e102c60208b2d02b214c4332819318c602c49ff84091e85064e020803d002a2cb4000819283d3010401e8015165a000438082c50327228469e912907e21502020c27103d201045628bc711ee00040c2801114ae1cbc0ac8531121214da020c1e90cca0acc48089090e5e23dc0ac8531000206140c98f4309c2364c6a085c3008228a41374041802a155c0f4809b0d761c140ac8001030a2224263804122ea004473b8aaf14ae2bf46208965168a41843ab8781043e2d2a0c9c0150cca240404d89090e5e155c0ac8531021239fc83882910042064c6fd8fd30b56217c00f84db02e60b2472a42b383d21cbc47b80150cca155c0008185005e240404d94e7243a47ba0f4c2711216305c2bd86650002061446b890112122f34514909482b307a40ac82711805056647b81e905662df44848158856707a4480890903ef026c016934283d30acc484867b11ee00540f4840712164bac200805103ee109c92d8d4d075e090c088950b215638749d683170831109e1b081e925d6014433d849109564d4429585df272e33947e38fc528810ebe480809b075e07a492d8d4d04860444a8590ab0e024d049d444198e5a02242ef81fd1f8e4f3a0fbc01500020614017847906ae242420389011216100497584c7013607a40fb8b9d10be52120fbc01500020614017847906ae242420389011216100497584c703d22ee4620824d1b8a273c72f8cb1157a367497c81f6880f0f5c0f4c40703d10f5e000909503090ace47b866515ca00544858c07056624241fe8901181a34f404d923310be28a45d682f311b62af455d8abf1cb6) (ReplayFast.packedGroup 6 0x471f446fa20a192c283816d0eda3c021bbc351164622cc1a6831305e628e46888a3d1a0e29e452b8aaf1af62334438843d11b610cc380829f0fce0c662b4850284ef02dc1388351164600bc53a848700421a9c11288b50d2a07a418982ef05e61ad418c828f14da28e451f8d11147a341c4d08a57155e43746bd88cd249621c421e837706fa328446e86dd12863d6c1868303211209dc18b43198d6a09c41a88b23075208941a68313100a0a8c174c4870ca6190497788ad00de10cc17482b7141a05b2151ca7506aa0d4c1a88021102e22d4179870508de0a8c34b89f914ae2aec6bd90dd0632237a237c021116a34042258aa907ea27d45f940b78d2a07a440280b716460d4413888f114ea0f94233834d0626240c46a93990d6a11b4237828f094a4cd4317871b94721c146a140b7844a0d341898457090e2a6c46a84330296065c7ad86b511e2240c53a93990e2a02dc31790b313c502de22b88f114ea240c46a8a9b032e052c1a6848708660f941f68271154602dc15b816d0ed61e7c3cd87178a0207e238ac8b50e0a51dc46d4133826605b205bc6b5116a3ccc037828f0c5e37dc38280b714711c4e317806e81234f0c6e480908dfb021404890908df705c431746f78b9a2e1237ad4331c2d1bb68cd83128c7327045ad8b2b0c723e3c10b8b668dd3107c3f3814b0ad2136a373c2a905561002372c6150b1e2292371c3d507ba4174112463981a228f44e086390ef63e3a370c441126d1b7e1ee82248d530bcc5b38b6313aa24dc9bd83e1218d1a563ba86939756240c354441d93f2251420e86950d26080220ec9f913be10743ed82ab03311b6e20188108db3140c9e285568d7342b46f194f90cc91ace33e8d748d632dfc49d46af916a1a5420f42018fce1a5c155862504011ab64fc86ad0ae61a5a356c9f9144a1b541ae8ba48573030c015422987ce0d8446a94cd074211bc11482331e660ae2354c2ef058a201c0f446a785de202416246a58a4a1a8e5038a0b122a093c4a646a198ce0ad234fc6bf0c3e1a9a075ce8b1b3229bc72d8a6313f22514546877f0fc2331443590b7112615cc5b481ef01d51a36988811128091a2630f914115e51a1e334807124be2292190c1af064203c21b8c07119cd00a6014889881d70bfc075433586e20cd233fc01f0061061e45a818687331dbc1cc41cf8cc6073a145c7bf0515003e12a800e8cf71da4a43464f80d2193a33bc6890df519ce344872c8cdf1a2437b41758d1205d20b8c68902e105de34481768cd71a2437a45578d62155a332c6ad0aad05b60b6855682c7058c2ab45898b12155a329c6e10aad190637285568c7f1ba42ab463d8d4a155a0b2c1650aad05ae0b585568c631b8c2ab45838b06155a317c6e70aad185639185568c271c5c2ab46058e2a155a2fdc7130aad17d636f85568bcf1b6c2ab45e38db2155a2c6c58d0aad163e38f85568aff15fc2ab45878b1e155a28cc5870aad00e640488570c022244545894529a207fc53a86ed1512341c46d870b24d62a347898dbf245a146416a87eb00e900a6014803881d70b4407541858d9a06122efc8571a6d175e338946c849311fc12445d58ede17ea2e3cc81107d16c68e58c468817388430941cf8816073a173c61f05cd149e222852685170a2c89a45ab9172194a082c3510209029633a80a48b231ee439243e980da36e2013c0270b2100c61f48030821b1f14086459f80521f7227ec7bf09f915ee1fc911a805700ac5f84221805208822aec48f234505663948158856b1dbc15a45598cfa2f3a06ec76901b909e61f382788aa700a43a1454b86c62c222a0c6631d0514fe1f28bee8a6f19a42ae452f9172511228ec7bf262511961fc8fda80bb1db402e433989120ce21ffc3ff08c9144e161862e85c31bc46c8405585c2015219fc835067d140e354855689f31abc2ab41ab83562cfa26dc6b30aad13662eb850d0cfa2c5442544d58cbe17742a5852e898f4e6416282ef03d238e458e8cc4893f0b141898b07056512763b5876d021d11c60f48a7510be0bcc14783fd1b5618845b389b7140e14942e391ae8857042499b400991d600221e5c3cb07ca0fb4137403f9faa00fc55d400180024532213c0010ce50b3600082cc88330004667422f800208ba204c001194d101e0008a6a88070004553440180022d221fec00115390fd6000936687e3000464843d7800233f21e1c00112490efe000901a875f0004594439d800250ea1b7c001280d0db60009352864b0004a41431f80024fc218ec0011a650c5e0008bba8627000461c42f380022c02177c00118950b260008be8858b000462842bd8002243a159c001181d0a460008686851f000460f427180022f4a112c001174107e600087d083ef00043e441e98002310a0e5c0010f95065611494aa83272dc42479030830f1a5c34e81b522b90616411932520d6295c8b741598a5619c432b403d807a155c9888159058225bc21e87ff029623342b4932f0d3505a6323864b0cc646da0acd31111d23e120a9ccab04aa0b0445293110b16178c04dc8eb0cbd010669f82ec806b0004895402f806a12741b4803d005e021402083d302d20c6c219843b1c6606540b84041800200d4017803d011212743d29043063e4c6438d829f0aae315c625901518723dec5588a7f0fc6215c547402f86d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x201404b87b904e219fc19b80070016027c0b682a7157a2aec123898a854f236c83d870108e6199421a865325dd091e3af8815102e34fc4a28fa51942247c4d38629099a132c751400b8eda363a003c271102a205c31582f3100a29bc69f8a111f4a0a9c650800700162612100c75f00420804658824713110cee14f8dd0848f18ac17982a7000e002c12342a799622afc46d870b24d641ec53789450ebe103c1538013099a1f9a100c75f1c2e399c10042a78ebe103c1798a6f196234fc4a28abf11b641ec93587010e16004c3f38dff0ad2288c281805b06763e9413840138612004a123c75f0c5228644c38a1f048e2d3473c8a6f0e161c244a282a7165d11063af802106260bcc3828f6f157a2aec5608e5b14ba284424b862708820c5c7338b4d0592244c0328ca1168a0892220c6bb1ede2aec69f88cd087a2af472d875f03d20bcc40280970f7209c47d28ca1122607ac220867f066e1a3c35785310ae211b411287990cce036c2878647157202f2357ccf305651a3e35d870505e6043ca5d88eb059200141128c71056519fe3b585070f3115c65608a5d0d761c141798c710e760b240ea84872111110604b82710d761c14179806d00d20fac11a859105662834236810f11d61102236c2b30d761c14179937923d6199c220c2c918e2089205ac69503d20c4c40280b508ae235448186b50c620b14382952f157a2b0472d8a5d083a257c73282b2883b0b14177831707e2507c100c2430592121c7808369093a0f4a05ac20116461a540f488d7016e201420e890311aa1be423384691a3e11ac25584b504de143c32586d90b0602d48328224816b09c4177886916460454882868f011a199416580b51176380422082c8883b0c4c38282ef10d21d7c1008b23016e0bcc402890311aa0b14a97843d101a202c677841d1575110623c83d91cc6090c19386e484032c8c34a81e905de02dc18986310e0a3ccc167846d04e21ad4179875f10d2240c162880b1c8a2aec4ef89f9128a080451287db0ae210743578441169517963dc82371bae1e3c3d0443b9646100c1a88bfb04e10fbe31f871286b703b40484357a0de1964674896686070d3c591802f059103c6406880b126d02de34a81e905de02dc181828f06b62c8c201836500421a9c21d831300421b241a8827107de23e40788a7508e61c141ab88de8877008414781ff14ea0c4c364835104e20fbc1ab941501e10d962018b2306a209c41f7834d08ce042c50a82310cfe275a1adc0b7069a1a540f4880506b60b241a7827120fa11441fd8c7323da275c035836511aa1bf437d809086cb0d6c164834f04e21a540f480b707f63d9418b8303051e22d4459831305de008435386c911f229d45cf8f0e86b7019405b4357916a22cc55e8abb147a34fc7288635119a0dfc1384303816e1a540f483031646100c1a88c9304e10c0e05b93b504e20d3c13bc065059102de1a6869503d2201405b82c908060d3c138845104ee0c0c35a846d00421a9c19d872d100a1a540f480b708060b241a7827104ee0c0c23680210d4e0cec1a694750cee201434a81e9016e100c164834f04e209dc181846d00421a9c19d86b508a201b42dd8d83087622aa19dc6530c8201bc11c833b056e0ec4506807e860709dc34a81e9016e100c164834f04e23d9418b845106b60d64112834d06260bbc1798805251200843538809102e0d940ff8a7506060d5c3678ca1122612fc39284350aae19942f287788e4b05940b6876d04623fe415b833a860707fc53a83db06261c0438587090cca140c12687250f6e3c3c1598a771962011c4958abf04fa41ec18183328e4b059441b938f0eda05b21abc2ef102a0d3c1ab831305e6000471c8e3f15822e1c52e81db1b110d9605b82c9069e09c420188052512008435388f905de02dc1648403069e09c4402928900421a9c18986bb102a0d5c1798a750e0a0d940008e3f02fe2e1a13bc28f062602dc164834f04e2100c40287252512008436486a70d2a07a47b2831708a20d3413b8729074a1cb6048843b82960d9618988f914ea000438a4277851e0c4c1a78271100a4a2401086c905de205440b869506b60d641ab822503d20bcc0ff8a750002093413b843b0e021c2c384907b0cca11fc1b24729851e0c4c01086c904e222d417980bf01da18d46988a3d14ea1aae38286aa8e4b0a3c05b82c90d2a07a4201834f04e23d9418b845106261c9401088f1120629d416286b5069e09c445a82ef049a507c01a8e7914de2af43828d111e6a18bc31f863508e61f1c03747258d6a0a3c34a834f04e20d6c1ac8357044a07a418982ef05e6231c40b88150cd607fc53a8001049a09dc3858709087641ec239847f1ad60d9620080ed097e0d940b6443b916a2af455d8a3d1cb634fc31a86331af223342608bf684ef205471c8e3f15822e1c52e937a816f1a540f48805016e0084353827707ca10ec3918061012e01ea391c3e517f626c438fcd8300f510ee1a683e5012e0ddc030807a86ef0f9480084a50a1e192c151ceaf1d8d09de05b802111660d3434a81e906260bbc1388351164600bc2438a7504ee0a8c35d86c9051e11bc2ab843b0cca15a414f8701000239ac71c42a384ee02dc1388351164600bc53a848700420ea411288b50d2a07a418982ef05460ddc6fb828f08de1b74332843d0e02) (ReplayFast.packedGroup 6 0x79c03683430b261bdc38982430e0239e2392c7010c0a1afc64c472386261bd4162880500d601a43918329120a213c189890500420b2413883d9044a29d4336885f0dce1784147888b15ae2ac2391c9050dea0b14402802107aa0b24035827107b208940f38a750dee19b438c871383ce217c46e928107591bd6402883b109620f441588f90dea1bee48683128deb29d417782cd06920b241ea827100420f6411281e50dea1bdc2c7800120f61d7c1d68abb187e1ad4008856909f2059459146f788e611e425e92ef16451bd600081728dd301bc0b286648dcf0ab42c686e38c0a140a357c6790d4908ae115879e8d5b430c1c746a588a6115499346958e161c2446c889705ba40d425483348d1f146428144d788d6135a0e1c10703c6070c561861503a5186e33e8920803b49fc00e457f8ce20524769855719da3b842af45718e3a1f141a4877689fb1f141a4808900f9132e5418d9c898318d431d861f09c207fc2af8ee914e911063528da0851705942ab40b5809e140405a84fc84e7178c9ac40b38a721efc28682750d6a341445c80051d5e09cc3b580b30cc6526c28d852b2976196438084410042198c13980050f7e34143b594bb0cb2526c295850d11c63abc45c82750d6a14e43b98271044a29d40ff84951a4e4c4433b934f1ff60cf42df828b05921e8425e834f07b211b6108843d083511069cc88db157a2aec72d8d3f274e38fca1b843d144110c63a493a0885f08dc1f39438861f05b433242b78c3e0bcc4fc86ad0daa2c8c0a58438846308c403d42ad8bce17d403742978afe140a13ec04707b609f20f6c16b0c2619920bdc2fd05590536600822481e30f641124007800e03c4486800681e31a9c4828020800f03c43538021000e186a078c00711f229d205bc69721c61cea05ac1e5061d001e402869503d202dc00380b5052e03c4177875f0002053422b88d50c7e18bc0378235197e0fa4372829f056e04cc239842f20f6136c55d85690f1104ce0bd88b9026610d20bdc8bb0f361e7c21887bf288e136a0a6c69503d202dc00380b5052e0bbc14780f11eca09c40008313004205341648369090e0fb41e68eb712ee1274088810f0dca383c452858902ca14b42818ec909bd05363af82f3029a2aec83d926b1f3a11fc4a68943165e288c650924b089603445578ab11382432c4c58a7f071e2d9c0f78dfe829b205440b82f31a7e28449258ca116562d8c0a6907b24d63e7423f8b2e829b2af472d89ee81e31a540f480b7000e02d414b8001051e0c4c1778b2303da0b2463a8abb1a7e03c401086a70d92025c19240f18ebe31d455d912f13be2af44c590cb1cbe11e418982f312060b14406880b08da3ce420b82a905562d8c48c80f1029a1b2c0bd844088db11e4402843d11aa18fc317806f046a0fa414f841f02fe03c44b68b6312e209448fb44418e1217e46cb41ed96461a540f480b7000e02d414b82ef0ebe0004147831303da008435386c9012e09c41928e9708862ac431186211c7e497453f870b0e1207d623d82a683db0a3c40283a904ce1d7c18982f312060b14406880b03ea188c31081ed1c722af455d8ac11382396c4ef894514ba153c13886a905561f9c220847d08f61bdc15344418dd2105c2c786150dca10f4248853d0856467c46a42a7929a1004511928e83db1d7c380870b0e1207b483d8abb13be251437386e883db1c24385875f05e611cc23d8b531696250c4a68401143626d450582ab066237fc53e89451382396c5458b070a4a35e412181ed2a4a3e3c13841f58ebe262c5128cef14fa2a3455e8a6f0e161c2483d904b16a6250c4a6807714362d6c4da8a0b13320cc40fa8b071af214942608b8e852f0bbc376828e81770da4780946f0266372414b86e51466136c2958dfa816b02d4591831705de000400380b70d2a07a418982a70752121c1b4844108da39e40f4824301760f4a236c28f0c42188c1d48b2306260bcc3858709164e11b461e86f488db0a3c31182f306261c24310870b164e1c04032822506d2121c17e84cb08da14c402382911c2e196432b8a77093a146c4958ed5282609c4371916889970a7c18491850866008421e86c924b911b615987010c3e1884311875f05e611b46bc8a6f128a1f9c6ff85691446136c006816b03d622940b6852b0ed63eda236c7010c42188c1b482f30a364ecc5198a071daa24541388d8d0dc6084c70544418ebe33bc4c58a250e161c2455e8a6f104e41ea153c0b516460c5c177875f0002001c14780b706260b24126820108e6120423f8d2d1cf2385c30f86230c421c245378a77165e251c2008d87128a3c3450d895d1bfe0a7c0f78dd104e20b3493c84af01f5080618b82c927e60bba05ac31705de0004220869503d2235c13783e506c232e403d400791ae02dc34a81e905de201405a80210d4e205c40a80071646000415382010f720c5c13794cf1d8e0b22153c021054e025c1388011157641ec63a84730592127470042a791ae0c5c13782a70883533c16442a791721c8c1bb42018cfe235c01083130f32143c100831704de51649c7900107aa0a9c1f282c8854f11e465a420185e6025c2c8827102f200445958abb20f649ac5a94007816a0084353869503d202dc18982ef000211040108815102e20140038201062d091e3bc8b4e800f1d7c207862b05e6)) (q (ReplayFast.packedGroup 6 0x391217cc01d01aa0dba0b7c01d01aa0dbc00182b3058a0b3416480d5003a29d40b783130c020454402826705b60be45078a8b1576386c7ce88652732250c097892f0786481a17cc0d500060acc1648271069e07a44028a25208604bc14783c305f112c69928a5685f3298c68892f321a90b6e402886724822afc76b8e1b120a0c4a00ec0d500060acc0f483d5003a0a3c47882c5004223ec9118312803b0074089c8fb0625007633388f1004207fc1628271100a180496486bb26022abc5588ab310aa259476b8a5d1c320ca400e811308e6123459194551a4605440ab815505a216c45c6411391da12f43808d80803b0be4216885280070354001801d11e2212200ec00311e20f5416680d5000623ec18981ff058a07a4010811325922abc4b282db0ce2007216dc02103fe0c4c35d92c9156629740ea81e3096221fc8b2401d9f420b6c0278805003a34d477c8f29263a1254270855f0caa1592001c0d5000605be482836e800729d429882c504e20bcc06a81e9100a0b2416683d506260dbc00182ef27323cdc821836d07b2187c3828e031c8a545c55e8abb157e131c72d89f9128a3b5c2a682d102dd0f66027880504c60a3c33e86310d66191403784e106860bdc7ec829314c2090c1c1ccdd1b35098e29882f30c4618844608adb14c62514794877f209e085c131908e86db0d3c5128a9513123b9c5458abb14c229fc4498e4518ea1dfc40987e3209e40d4150c2170b9d000e16682c901aa07a453a836f058a09c41ea8c7d00061564147836d0c7e0a821b6c313069e0b9630f87051de10a862ac81e5009e035c3388a350afe4b9432a866483db298c69f838281af05947cb81a501ae161c2ab41b58ce2013c51a84bb0292229400e819f21090356150877505920b341ea8271069e0f6411282e514ea07b41a4883b109620f4415802103ca1bdc1778179044a0bcc402826706da1de4591801108864a4ca2a8d2315761a0c55781b5054a0aac15488dd1a1227044a18b2f0fbe25444c6898b04462d9c05680d486db07941a48805097a10f44658aa91a0e000446e41ed85ca16b415e85ad00420b941628a75059209c41ec82250542201416683d503ce07b4452833d068e2aec1b68d7309790db61ea880504e216b4172802105920f6411281e7054207b445282cd067a0d1c55d82c514ea0db417285ad14ea20140108eb507aa09c416483d9044a079c15081ed114a0b3419e834715760b1422a92ef225a16e437a82ee868f34fc00888cb164610f424484bc83db0b242d6802105ca0b1453a880503da10f44658aa91a0e0d1c41992ef06db424c591434785ca16b453a8805004207b421e88cb1552341c17c8eb5059209c41ec822503ce0b14177884f1c8a16e430d41ed859a0b24150827107b208941728a75058a16b401085bd03ce20141ea93030c2e44b403782ef068e16e437a8abb1a7e0db40f6888b0e260a3a37ace450c371c048ad461787aa0b2413883d9044a079c16682a1010a19b403884bb0c2e29322dec7791646004455d90928b5b241441882e5054216b42398a75059209c41ec82251a8e07949cc846b058a201418988dd157e3b5c2de86099c360aca2dec2c904e20f6411282cd07aa013c3df9085097622922d6c2e514ea20c417782c904e20f641128d4703ca4e6423582c5100a0f5448284bd062623441948d53065512ee0838a348657429c46d898f16450b9647888f900420a840ff82c904e20f641128805059a0b1447d8313263a1aec7bd8ab314ba0cac3809311067a399415987bf1c761e5c172432b900a0b141ea82cd05420b2413883d9044a125447d8313004207fc7bd8ab11dae4c74195832906860cf425d88a5020e074c2d685bd05ca386415945ad91063dfc4768855093d0cae16282cd05420b2413883d9044a125447d831300420cac1a588a50aca0bbc42780390a3a0aca2b2c88111d90d2e0f18eff020e0be49de81d286570b1416682a1059209c41ec822511f60c4c98e8021106616f417782e500720aca172c04f0f7e394a150c8050dea0d2c47888fb059209c401083d9044a0b1417981ff0b860224189856505664c44150828f0cce16b432c8dfb0bd614b447580390eda0bbc64788028543180435d8f7b156629745578a3d1562187c732930f15ce18cc88a92490e821c1c1c3838509ca2cfc0ee8c5f12fa0cac48982a105c91596164827107b208940ff82cd0f7e013c7bd8ab11dae022403e8329113217c429586710ac90d2e37a880505920b341ea8a750c120b14138834f07b208941a582b30f7e186c39288311a8e0bbc9cc81e511a2176e02780890a5619c403e8fa10aca40241948ed30be2176c44a84f9084e2a2a394c1a11eb91c9639782bc86971bd4162860914ea20141a5912d1d521c04382858d09b6065c2814723967e1cf21a5c6090dea0b14164827107b229d41ea82ef27320d2c01c802086970b143008225100a351c0f2872306962372391c845100a11e437b8b230652234444a898f289d182e02787bf0c161a047d090091f19182653a86f505920b341ea82c504e20c4c1ec822503ce1c8c6a3912d00420bbc9cc8713051e1c94394806f068e18248ad47298ebe201403683430dee0eb461f86b50d7e0c62389d12d2732351c01081e7058a201433c9327085a0d0c38987910dee191435a83ac8e27) (ReplayFast.packedGroup 6 0x29bc221834f13de0d1c8fd93df297a0c241d58477135215ac59743479646110c0ff830b93ca2ad4681811283df27bc0ab87611231055e4f787ad0f56094c605415182aa05440ab8b2b12762e344f789190ec2147c3d541eb858a0acc0108271164600445458443040607fc164834f05e6007408a92930faa2abc0f58d2328aa07bc18582ff1e9107be0ab81551382110c597894712a610243b181ef0d121ab20f5c271164600849498aa913ba2abc162801115160acc3ea824f03d229bc221820303fe0b241a782f3000600741668267075611d423b83f11286251c3b489b5068e47ec0ab83f710aa1fec6fd840903d61d8c344894b051e08445068a3a88132dfc869891887ef27bc60587b0868f0a7c3fe88551e920b44198424f804209c45918011151629bc10181ff05660b1417982c910324a4c5578aa912ca2504656875719b23ca4204821709ce189c599840108ee5152101c2c514ea217c12786b5003a0af40f38a7500420acc162827106de080c2248e1110422aa466b8d070be2186c46d42038d6a007453a802104e2000c16683d509522aec55f80111dae2c8c1a38891000e1da42ac86bf051e4a5c1014347804209c453a84a9157600445918abf1dae251455e86b5003a079c00182c9059a0f542f885f70bfa0fdc29986bf051e19e494b8753066e0d1c00387690d5e478c038434783ce224c194834700e114ce179805b14461cbc01082c904e20d3c001801d059a099c1ea8559168e0bbc00390cb292a15d448b82ff0fc90fde133844b0d8a15941fb44a98d6a00740f3802104e20bcc00182c9059a0f5492088db11ba31d43808b230b5a14cc2f884a90ea62cac33c86d3051d14ce38085ad05e60454133857f0a6516b635a86d10d860a3c94b946f061d15fe22586c519ae15962ac80068a67245c3018b2b112e24c43c344a9a482236c5b988dc87ef232c7a48aa91a0e490446e8335090212a2127c2bd14ea008415982c5059209c41a782f3003a0b34133824f0bee17f429981e9103223241d68aaf156211fc240896513823b5c03b8943112626ec1988057059e112416c8785071e13841e180bf0cf20fda299c2c514ea14cc2fe85f700420b24138834f05e6159446d8c9907ea2af455d84490896396c4fc893b00b627bc24b8a2316fe405a2b2c2c514ea14cc2fe85f70be20b24138802120d22c8c00e81e705e6000c16687010e1e19b43a9856505f61bac14785ad0afe29bc6588d3f157e384468092411a2a23722d6c3ab04a60eb492e8b2f1042112c595457f8c3e1c042fe834f0f62146c669865d147228f407a8d0718fe2abc1de92411c223404301456580420b1416482ef000e24b41d68aaf075600d2299c5f7059209c40109069164600743978003059a0f542ac82ef000e32641d6847f06031204388424f859209c40108a75003a0af41628003059a0f548348b2303ce0bcc1338075000e20640f48559049e0c0455d8abf1a7e3b5c6b088cc8603490446d870f0e1a14ca127c07520d22c8c4048821103e0d3c17984730ef2237492e85c3157a2aec55f844b1cbe396c4fc8ed71276016c44b8a23122e0c041de824f092e2dfc48c8577014e1a7217dc34308a60aec17d45598ed2079c2ac87790aca114c981456583ce0ab42b2851925de035c0374565a966229430985028ab3163432786e68a6701d4410881f00ee2cbc4dd8b2b0662112c3998896887f49047ce843f11b50e1e7d286cf0be50be69eb83ab11b90bde7fa82db0ede320a16dc7fb1bb61464037416f8cfe002c18740d58c1606d2058c8db1c921ce2001c01d000623e40b783130162007400189030042035413881e9100a0b6c17b828e85b70b3400e8003120605bc53a82db0626008413883d501aa0d24078880505920be44168fb103ca039437b83870d06237c21e844315762c8c992864101ad0e1e38087050c82140c577864c85f30074001890302de29d418980b10042035413882f303d2201408a82c905de3f645308a69194a25946838a5d156231545008e211f4a237423f848116850b6e0b783130162007400189030042035413881e9100a0b6c17bc6c91c262abc4b28a3d0c6618ec45883870f050b6e333828e82df0074486800281630074001890d003a000c47c83d5059a007406a8003059209c41a480f107860c4c15981e909e21384481802105e6201408a8a750cce05bc16d82f71f620bbc82189e103da02c455d85331e4a3e7439f86cf18bd0bde03581e501ca1bdc32688df0c824c9455d42db81aa0f54166801d00060d2407883c3114e22a444e8a7506261384380870505b6146c6fd80b11f62190428142db8cce197458a842d159a01bc09890f082df03541ea82cd003a000c1a480f10786199c53a82c904e20c4c15981e909e21384481802105e6201452b8a551a7e25146838a0111923e947bd8f9d00b61ad4511864d01ca3ec4177904310e2236c82887e081e3013c3e2925305ee0a72058c01d000602c401080d520860bbc13881e9100a29d40f689e681632104832401d859203c41384003803a29d406a800305660b140f4880502de22c417c8905062602c4097828f10be4842058c00305660b1406a82f9120a0c4c30082c903d2007453a82db02de22c4138880505de4e64a078e1b01622a345458a89042e087c4b289451a0e1df43f1904f0b9e))) (q (q (ReplayFast.packedGroup 6 0xbcc35d870529ce05ec02b844b1a020fd45578aa910ea262c68386270c4a3e742008b2f1632085c4a589a9056105ee38287570302057c0bd8aaf157a27247ce8311011d05ee3ab818112ca05ec412821f0efd05ee1a787571316539c49f893b02f626bc5bf88750562085c128894e8303388463491d682f71c140b988db02f62af2045c349011622ba0bdce5b0eae208c4c589ef0d6105be4818313004221549f78879036a078c0838b230ef212f421e816f03a605ac35d870507e905be18980210e02185435d83f481170d248c188a30ffe4a8414a85b70115054e53a82c904e200040a98b23036a05bc0a8415382a2054c0b7c9030041054e53a800102a2001c177827100060b24166815303d21ee437d815303d2103c3af834f05e605cc0c08abd1576262c69f894513da3e9419188c91c261f8c48f893f02de44c44d7817b0dc906060b988dd1c720eac380816f0e9623220b7c6b50d9205bc14741538ebe07b45378abb05f100661668151069209c4001801d05920f5448687c50ae21c741fb831300fa38ec45792a104ae495c47c890309fa184453a802102a64b6400c8007000205cc0da8b23086e05b40c0874d051e1c0454841b58022480200cc7ff1b862c8ca738587002223ac55d801909a9054e3e2851d09b201bc0f281b482a30b24138834f05e6000c00e82cd07aa0b140a8804f03ba00840f08a7503fe0e14147861f0d7e23ec18980a303d21efc1fb82991d2e419c59180070ed221fc3fe81530ff50a663aa875f05de21fc3fe87fb02a64a8414c829b067a2d421fbc1e309750e160f08a7502a20074166867d070e23ec1c24387873602ca1c2c1e114ea07fc0ee802106261aec00e82cd02a2013c29882c5059209c41a782f307aa07a440c92c9155e2ac44b28e5b1dae3be419e84210eae3ca46568211042e419c26282930c4e090c26541e183ba235c1b781e12732001c17781dd00420b1400e82cd02a20b24138834f07aa14743df80b3051e0e1c64c86c90d7e0e1418943878f7e14c4138834f05e619c41c3831303ce3e841ab81a1055d0e1e3af92250d921c2c3848aaf075a419c5c18e5b08fe26546bc438583ce0ab41abc5db036907860ee88d706de07740a88003003a0b3446b83d5057a1da43df8da90a3a013c0f3868103c203540374227947a2db20eec00303ba347c46a8387003a0b340a8804f07aa089c7998343041e0b3400182271e660e1c0f483e904221d5c00e89050626089c4788a750c621c141c381e9058a04bc0038e311abd089e4788a75051e0e1c0f481dd059a00740018151120a013c16282c904e20d3c1ea83f70c7e01bc1a18671055e083c0ea83e9044e0e143808356870b0b340ee863f00de000c1ea801d02a2013c1a18387041e0fa410881e9058a217c33881c30d6a2414189838511b6365c55e85f112ca28f472d909709810e16166863f00de000c1f4822711ae347c1c283fd082e107c9d888a4887f107c9d8817e883f22e43b7816d0871105e31f806f011212240bf88b9260d0fde1728312870f077468f82cd003a000c0a883d50a3a01bc0f2872911a90e161648271069e0bbc82190211c8907760ee801d059a054400183d500d60b8415784b711a9083e950820e855f19c40278ff1146907764788a75059a000c0a8890506260b141648271069e1bc431785bb051e187c38281dd1de207a43df8f0a83bb1bc4147862f059209c41a782ef11e21bb453a417f85764efc3bc863d1fcd0576382861f0d6e399452c8a5714aa28f44fc8d070c661a5c72288db087e13bc27285d1202505460ae8a7502a20acc1628003120a0c4c0bf8b2308ae0abc14781dd24d90d1e2c6877883bb180442f88c704e20bcc00e811505920b3413386b502ae07740d48a59157a3994101c69511b906a642f860103ba0b745838347147a3c4c72d81a9222a27bc06882030dae13a43e0854483bb180442f8a8d152628f472d81a914ba44540688e650e821c2c0ee43478c02217c70d8927151a2a4c3858a3d1cb606a452e911501a21d040eec1ef130207720abc85f05e61f4c3af80071cee386c3858a8d1516396c8978156855f0acc00182eb11aa0bbc00385df0c61093e36586c7089e247c4f441a99cb628f442f91150c6a22c473b870b02ad05fe159860110be231c1648271069e0bcc166826708f2424c7538abd15762afc0038a3d1cb6277c76b87d305d627bc58382dd03520a3c20f841702fe0e14101822b8d8e1b5c31d4203922e25046aa41a99d4e225c16e800705fe0cc43e98f41055d0576478815184060084162800302a212340ae81e9103206a447d803d83fe008415982c506261aec980885511da1c04988803d117207aa0d4c021058a05740f488190406054424681ff056609c417982cd04ce0bbc82189e103da2a2c47d83130c021aec96489d1260238646f48aa9042e215442e885b066213c44fa88ed136a26e448b870112862dfc1c381a90d310576101815100420acc1628003003a0b340ae82ef02cf00e4089415d8ed207ac17d848d262223b443f81e3020e239c0ae806f049e0c2c2c2822b02cd0c2e3b4951e849f16bc2828b7502cd07ae16088810ff9054612781e9004209c4591801114de110c10181ff05660b1416482f3000607ac003881f104220243b48151068e21543fe829f061647ea1a3cb230022) (ReplayFast.packedGroup 6 0x8d41f7826482df20c43b4805302de439c234c3ef0c7e18bc84c94470a221feca788fd10bda490c26d416f9a3e11a425a816f0a322d8477d829289571da478083ed1062439c68f846909561fcc4bb8db2826718c433291050c96141c09980e10f1a22ea259c0cf09ba12bc21e84b28783119c1ad8363095a10d407681650782351c1f7926c81bb0fbc06e90bb0472128438b945889af1da40bf858d0c9d12ce87382110d6a35a44b143218aca5164233937d046e0c5433d91f084cb135c873409d8642027411a83ee8267140c46a85af1a3d027622b809d0f7e0c8446883ef00160d0c65f83e904ca04cc25685928643115c2598664813b0a4404e43158a720baa11ec3152645036694580d9047a1dbc03688010cde161a0fec32103fa06ba2f9c46701d218c44f841bd821644dc17582e127ba06f224cc6e50931176e8f88d948a27121c8c2416d821205b41fb8b71144d13a60848cb11dd2197a0b6c67118c905ae22b848715360da47b69307230a0b04289816b02ca05b44528c7d00de1dbc3fd85ed09d113fe54d910509fd1746175841f0cc6470c2488a730a5601a43fb8c78883f0fb433187f312ee107c3fb44ff86d22a6c24384571eda4c1c79989f10c960bac27f81608b9f341c84945b38dca16ca2e6c61f0d6e2b8a2e0d00510b211cc19d8cc48b73115c7b685b88b7b115c1b1828b0c7e18bc03782bb260e4f0c25694528b730d8c63b930701da2142127c24f182516de2c384da8b670bdc332816b11490d6e23383631b9a0d6c67b45ad94f623522d0c58716f1027632b86591bf6027426d40b9a63e02e4a77865a8aff140c3328dfb291110fe14584570c7e18bc63e806f05760d0c904843e8517115c46a89f10516161c2c687f1066e1de48c244178cc6105a2b5c2e1039e020a2b3c7010e0a18c4213456588ce4a422a2ce45200a1c04239850324421522299c4bf0801142648a85088a3f1c1c0d6873a8a13256c59780fb09850dae24b836b14490e6e381839a89fb1c04274449989d2199431f806e817746f41b48f010ed612740b680bb061e1b9424c93548177234c05d44efa8b203641d144e98c5e1a3a272cb63126d0e061aa802b07021e0226cc5fb1e02127432c44c98c1e142c26444d58e1a173434b41bb83762642265c5fb0cad132628c85c0898b1c4446d44c182c6199225dc23703f10b0e16180148967059497b44a986a22dfc5d289ab0f2a24ea23bc6bd15d5117e40d8e14889f237c46d847310aa27aa213c4270cca140c333910515de192a226c5190aae006600c816b27dd067e8829263149d023632284ff0a120234882819e884f2c34281419fa5da0cdc1c2911711a902368828427033e117c0468a72884f27c47cb841f80d229ca20bc6470db21ae432244158b121b8a1f5cfc908c20e921d5c05303ee0a721cdc707165d0e16426838481d7410c179831303d20bbc003885701d50e160378f330c8e067c46a405d8cc644d428680050f7e14e41c3839b0ee6017435a80071a0a0084425876b227a0faca5d806f0cb218442b38701050e22bc42a88e51d3629d21a6cb4d08010cf645a84150d310c1e16486db164500de4828313060e1c1401b430786261f4c2268307051e001c17988db157627e44a2922d053e00dc213861f0d6e0d3458d86991646052c22b8438806f0b143e9800703fe29d419e8abb128a3f8c2b48abd1cb6259431783070ebe140c380803704e2119c46a884503d23ca43bf8d9b2a2e0f0c13483c9062d00de31782c50fa6001c0ff8a75067a2aec4a28fe30ad2155c0a585030e0211349168ac114ba2af472d89c112ca0c4c183828f0ebe165c01b8b2324da21140f48f291cf61dfc6cd951707860c5c10882430652013c2028292806f277c17982a5055640ac01b86a916c61b8479c433d83fe0b1453a862f0fa6391479a870108e6140c2d9858324da235459184670966429c13787f305910c1e3e980070de2241448182c510ae0cf40ff830714ea2a2c54489451a0e3f8c722856908310cf6482831312060b1437887d3000e23c453a85df0d660aca183c2c506261acc30442f9a0e2454c2d08e7e85ef163428142cd88a20d8c1d283a107f24a2c9e1401f803e02242be82c6803b0894164801d299209c2158c00705de29d40008e390ebe4f5c5c28a2f0fc248b438583070992299a14ccb91062607a417792e71c250a5614982950f8a014a0f0d45925fe01fa0eec8b90ee21dbc470416f8a3220020a9c2371ffe373a0a8c3a1253a5162062c39f117251643cf86d90a02511a05ec6bf2671022e0078c76803305940bd8ff502d9000e0a888f902a224341ea82cd003a000c0a8801902a6240c01087d314ea0acc1a4827105e60b24189816f01161ee40f4875702be060402b80c501de02f47ce8b2f16562804412821f1c5902f6001817b02a2240c010801904e2007455e8abb147a00445918255066e23ac0b680bd017e036c14783c31a8905ee2c3876f0ff503be23f887504a603ba062cfa51552341c45f8fa51552341c7ce8ab314ba0d3c3ab8aaf1316396c4e089650d9e112c0bc815f165e251c49e817b0e0207748bd838f19b6031431441dd93521f4c179821709c62d9c147866705ee2c8c23c8d0c82f71d5c1798fd511be2c8c1d5825505b636743b7851f1e4a027c570891880af1d5c0af8021069e)) (q (ReplayFast.packedGroup 6 0xdc04e828f01fe05b403282b316460d942ef812481ff0bbc3af86f907da1dd41338a752732001c18982c505e6089407f8b2306a2290409282b3025e2af455d8abf1382262c4a28ed7245a0aac15482a516c626344da822306623e3c4fb8894825f1efc8de8e3911ba1c0423987f30ed614a428088bb0cbe1e7426f83df02220f1c7708589059615844528287064d04963af815f1c362a345458a892196262c4a28d070c46412c7cd82a6813b023402483ed14ea4e64177800706260b1425b82b30bbe386c3188a8905f2341c9788132806f023453a804927320bbc003831304e20b1400182c9069e049414780b505661efc04e8405006e19c428e806f03ca15540d08356813b1d7c14782c9069e1dd41338a75058a0bcc112809d164611e48538e63157a2aec12889c1131625145b184af245a26340f9409d862629d43af828f05920d3c1128a41058a0bcc463840f013a1c043728e4505fa2af455d8ac11382251452e84af09ba48b49bd82d3049d02d69cc82ef000e0b140ab86b5016a386a092c2c9011a29d4024939905de001c18982c5096e0acc2ef8e1b0c6202d65448d070655023616281e914ea01249cc82ef0626023414781b90566099c003827105e602d40b6822501fe2c8c1a882030c4618841c18a61147229544de81250ab503fe1f68457090e2a6c1b48eb712ee46147ad9303058d03ae0f482ef000e0b1417984c71c8a380ca8b82ff05a22b0427a8a5d26f6245a05ac2c503d229d4024939905de0c4c046828f03720acc821800704e20b241a782e504c60db2046c62b03d229d402482ef000e0c4c13882c505e6023405a853102da107c2398487091e124479a8b2326a22af455d8abf0e021b944b289f9128a3b5c2a684c71c0624e415586c0816b07a418982c50566159c76d408d8c5607a4024904314ea0bbc9cc800704e20b14164836d016a14c433182e11a3e03ac3188385011a2354034840507b103ae00382ef11820c4c17980eb0e0a189c31285251cf2281c1288914816b0c4c16282b30bbe18c40f48313058a0acc21387011db5012602480b50ed203fc780831e81ff02d4024831714ea0c4c13882c505e6000c164834f01fe0a3c18f84b50e0a057430f86b710be093446d8d2d1cc62af455d87610902397c72d89f924f21ec436a85d309aa029c35140ff8592000c05a8049062e29d418982c504ca1c1407f8b2308f23f5455e8e5f1cb609fa07fca75062602d41328705025e20c4162845724da113c35a8f330de62b0415d8a5d033e399400282b2816b012418980b501fe0a3c53a8271063e115c1b4806502d617341128a39209903fe05a8049025e13fc18f40b584e2012418b81e9043a29d4162800305920d3c05a828f049a1d5c7068d9a816b0b240f4831704e20b14175866310be0972024ca75062609c41628315016a217c02484ab0d6a03fc0b682b328d211a207fc28f14ea08940b7871b209901261628a75016a217c1d48315051e099c189827103d21d5c0d4816b16460fa407f811502da04241f082b30326276c30086e5126a197c024819081ff09c405a831314ea0c5414781e9035205ac5918351058a217c13382f3044a090406782030a62188c310838314c228e452a8a89137a258411580ff024b033c3658f8f26f618ec6bd82170e121dec200904b0a9a2afa07fd1c3058a24e43118531019e05ac59183510eae0fb41d4826705e6156c4778025100a25645b182170f022a04270862d087a35ec46a80ff07de04941a181d5097a14f424886e50a560ad490c43e994ea02d41388313062a0a3c0f481a902d62c8c3ab82c510be0bcc1f4816d02120acc0c9921102be1b9440d881d09d2270c55f90c7169623721f4c271016a0c4c53a8315051e07a40d4816b16460d44162885f04ce0bcc11280cf048214c410186230c420e0c5308a39151226f449c822b218e45fc27243839a0e33749358f9b0881080e3ab885f1de2262c8608731151a2af41014241862a0a3c1388225019e0c4c53a80b503d21d5c162885f056607dc0299211100a0fb42d691c30d6a09048688243070628e20d4c757058a217c382861f0d6e0b9477287151646052c54d40b5862a0a3c13387d314ea0c4c13882c500060b2442f83e90eea20c43b480b5096a2c8c8498abd157e28f44e08ed7218e12a408a846b03520aca235c46b0a3a0fba0d4c2c510be0bcc46386010352386c16e86c71aa912a614784b3044902d6382815d11b60acc55e87bf147a1e64005904d0a02089447580b487d30b1453a885f069e0c4c17981e90eae0b9421f8b2308f2424c7318abd157e09444b289c113163b5c49c90c716c6297a18ac7d314ea0c4c13882c505e60c5409781e90ba2000c164834f05d6217c3ab8663011a18c44688f330e0a0b3c46d8ef1157a2aec55f86251cb6277c7428ed713de084485b83e909520aec591408d85c2347c33181e9058a09d432388d509c202344028f291646173c530414987f6079407181488acb15ac17544b7862a02ca235c40511aa11ac25b82ae8a730fec8f688450c5e49b2288cd5708ce439c3b48831252208dc7b2945928ce258ca23850518ce53c43378fd10bda3c0c26d446990621da425a84690955135e35189cc896b20c414583ef0c5e135a132c631062a439c68f850f0a323a3a0b7c16b0ed20fb40b787bf1b0a) (ReplayFast.packedGroup 6 0x269c0fd89c2825304a4138412f801a008418986c9022a033c267843d08862c8c243802b8b2a1b7200cc00d07da0d243e280210d9209c40f488b506a20d4c1aa8b23003229b4319930f044a00ac02782cf24a500661d48a39147a00cc55782ed119a00644644129801a2234179802103d20c4c2988a7500960c5c1f686c9021a089406780590176133c0928443013b2c8c78084870ede1fca02cc00d07da1d5c01086c9116a0d441a98355013a2c8c52b8a6f1576121c86e8d7b24d214cc3f9404b8eae1b24a26821d2a52016405d8c8712762cac4ce8a5714de2aec49989b71456439486e8fb3047e2cbc0ec804a80b322d41a9835500b200ac7344125801a008418986c903d2001c177904305324b2c833862316ed042e98b826b01ea0edc16440ff86a20d3c13b8b2281f70e2c6d288ce81a3033c068882510462cac013895b1ae209444e59279076a06dc07d40f1916a0de41bd8d1a81d700341a88302816b121c59140a786921014078405986a622d402c924b0da6034405380b481bb188c5b1802b126e18ec68b93b681b31b4427940bb88961b4c06884ce814f112c36980a70c6902d66d18bb4814f290c51e89c7155e0e443bd88ce813b298c6888d3f1ae22894500924b070102460848b7106e10066402843d00321b72024c1651f62006201bc5fb0cb100364828049012223c404e8d57062629d4006870509fa10642f986312a36161c0b4400d80920244478809d1206056c01b8d57001a101a04ec0490122355c024809111e2119c05389030c620b1446a800705de07a48218a7510b2027405a8631082d02d642c8363017615141088abb1b9a2514256833b0fc5029e177904303d2001c189800d062e29d43828903058a3914a8b8abd1c62396c13483f081230124233800d016a024448190e7014e12d406e40a78092119c05a809121ce1ad44788903058a29d41478313001a0c5c01b82c905e6187c382815d01b22c8c8118fd50ec22af455d824d10be397c72d89f923ee1ec434c80a70362135426b40d9851e00dc1648313009202d44788a7501221c1430f846721ce1ad41b18ae3094228e452a899b0422003418b86350e7602fc67b83d507f60934112811d04f502464788a75001a0c5c01b82c905de02445918903058a291c853409185de02d414783130092240c47882c514ea02440a580d90a720f0206cc6b70e0a1b548ef8e4481230d8c2338d5b012212b46e640b5801a0c5c01b82c903d2240c16288f114ea02d42018b2301b2217c80c40d9920623c453a800d058a0c5c16488b110be520484940b5816a0124006836301d60a2c2de88d107de18fc1fd907d045a036467b40eb80920d8c05a846711e229d414783130d6e187c2e68a39195e23c453a8705051e1adc1b182cd19ee052c1fd86d50b7227e42399428816b23c482182ef000e07a41478313001a0c5c01b82c905e6012453a8903058a4e6405a80eb08062c8c23c940f214e34642fc85ff157a2aec71890cb225e08544fd40eb88ce0d8c05d821120fa0e7c1d280ed095a356a05dce310efe35f42e040b592060b141478313001a0c5c0248467006e1adc30f8705060e3914a8b8e0306c62aec19784f5128a43e415b404991e2012405d8a75016a0c4c0068317006e0b241778903058a4e645238e4506561c1431840bb809209c4006831703d2087453a8313000e0bbc8218903058a4e647658dd91c62298466e8a79056102d64788049001a073401b82c9062609c405d8a7505de240c162834f001a0c5c001916b051e188431182c9069e003418b82ef12060b141248007083a080412688c1016a29bc53b84810802251c6c3892b042624cc25790f6817723c405d80499206012205dca7503d20a3c13880370592003418b8f5705dd02369638a48806f240c0068037011a042c1f28230811b23c401b8313001a0b1453a80492732001c17780bb0e0a023472240bb801a02ec18f408d9576251418f8369245e144a01bc8f103d2003453a803708ce042c108808d2732001c8218e3111ba11cc41c823d2a49023601b8361001a042c1f281bd03fa0f3c8e18e9c806f29d40f4800d062e0b14138831f06d2144c14f804927320bbc7658d7d19890036481800c804b033c1a789b3116e430468e8969138e1b1c3658637095e087c5bb802501ee04a2006c2c5006e119c4788a75120a0c4c00687670a9e3d9415982c91646180442f8ea7000e1444190400d806e119c478890514ea023400382ef2732003404e856b0cc60b8489b8f0927ba29ca04ec1e906260b14159809d1c3610645458569128a413a04ec1e9058a3b6c159400d811a410c01b846711e229d49cc800703d2241418983f9058a099c147921105660f24112835b01d60274380800d226e3c2411480ed0a92136a046c037011a06f42b2408d83d200dc23388f1120a0c4c53a83f9058a099c147808d0a620f2404e843f001a0d8489b8f090aba03b424c400d94ea2c8c0f4875710be0a3c17982c9080631d40778abd15762afc56089651cb6262c8978ed714ba36846cd89ef0c42003428b8470813b217c38282e50d6e109446d408d83d21d5c162846711e229d442f83f9056607dc908880511aa02341b08f091b5e187c1f7408d88ce23541fc82c902ba0fbc1a1823304d900de48288f1011a29d4024939905de001c1898271058a)))) (q (q (q (ReplayFast.packedGroup 6 0xfc2c887010e0a190426041b3836616ac78041b380ca121c1b48f01237a0ba43b5849d061e11bc6308f730dc9003e9a3847310aa376c007823b141a3fe419b8455086906c628687b70cc600140d88d05162a51bc7f088b90a56091c2e341b18cce238c58a945c82c30d243dc876910563204005867f0a1e2e5c19b92ef0b220584004843500a612b414d41ad93da24da0d4c369090e0fb43dc80650fe63adc4bb8dd50cfe3ea4425845521123d6c21b419fa0f638e40dd8e168333376c55040a7814e121c039852d113503ee2438e86819b243401e402990324b2455789650efe2aa44fa8ab11dae1aec6f48e1b1c320c1401440598d761724066906a807b07a41388199058a00f400c802110320c4c0ff92c9155e016455489f5156229fc76b896505e618ac2a68d671e52085c07d82ef00721b0207dc31303fe008435d881925922abc4b28ab11dae2aa44fa87570a9a359c7948e7b1cb632b43e9802905660c5c270821700b22acc52e89dd1cbe0bcc69a849501f6112c221837d078a2c8c833885500e6189c3128b7f11da0b24200893b0e0206b486740fb8fa607fc01082f3033e03ec59140298c02117c273802881f7008469a866300e60b241a780fa833f0d448338b7f166613420ccc8f9007906465008e211f4a2caa01ec03d029d063e437923f128500fe01080111576237c01f847311360b22039c36923d61574a0d404b80e6076452d873c807b07a40258018801b003401e4187801a19da0bec00d0cd500be006802e82df00341174169801a0fd20adc00d150d055e006839c829f00341b7412f801a0af2010c00d0041015e00686fe8097003453a831304e2008417987570096001c177800113c2015c0978aaf15622aa44b28e5b14fe341c7ee877f198648b493482a111b504be0b989e10eae38846f88fa50d6a24fc59589af01961c04384870b0a062cbc2b48c3f19860c34a868a7c819738e473c8abb21d2535a02bc75706a2004422181b51a1629bc55d911d145e385c9348f9b042e265a025c00d14ea1d5c446831304e2008431587d302d2103c078870500ae4c947bd817314ae2aec5578aa9156a21cc43a88df12ca01643bf877d042e04bc02580ca825f00340108f7b155227d4179859b09d641ac0cc862703661002065c00d00420bcc49d8b2b16fe2cbc7ce812e80af00341898a750e0a103c3e98757111a0084179882302b62abc5548ab3156a396c6838a5d145e49a446f81570097012c61e8057001a00840c583ba80970034010844b0d76075c0a78f9d031e0b24065804a82af1c1468388df13ea208c41286bb00b605ac5118b2f1f3a06cc0ab803282b700340108823104a201418986bb081e1f4c53a888d05e63e94466816b087a056c02b82c9090e0da403286dd1eda10cc7ad82c12112097c1e9933f021e4fbc35088a482b7247c4b9893b0e0a1d5c0ad8a5714de2aec517926911be296c3e78b2e82b727fc3ab8a6302b6125c51284f715c22dfa0adc9f91b0e298c0c3837f06fa2da490140f182b601243bc858f01e105a6006875704e200841798b2306a200442218a6f157628bc9348f9b128e01dc5978955135e05a40b788cb07ae44745578aa909c6262c4ee91fb02fa486a0b7c44306a220940b58fa50d9e2aa4267841b13ba05f44a44169801a00841388b2308860bcc0b4816b11960f5c88e8aaf0182087c4b285b082d720943ad416988860d4436780cb099d056e099804925de3f9c21a82bb066e01bc2c386410aad03ee32286490d6a02fc07d41578c4a1aec2bb869a8267194c416844c825f1aec01941298e02136a092c049086a37243bc86e501e3163426d40dd8dca136a068c82511960b7c3bf40a78cc20da42ae80710cad027600a88a480c731d43f182d517ad0066006801903d20dbc162800d00420a3c0ff86bf0eae20641388de911922abc4b28a3d1ace0a14006802103fe2b9c14740598892087c85f40418c3e0daa012cb071399006647c800d004a000c1d48021051e243418986c904e207a41798a750eae006415983c3241e03c4a4688251046188c310806304ce010411283e100ca275459183250c722aba020c00d0eae057c01086c9019e434451c8a3f1a22341c66e8ca514ae49a466d8d7b042e100200cc90d14ea00940018313051e09c400c816d00810066006853103d21d5c53a800307aa00843648271044a0f7418b83490032430402c809d001a188431182250eae008436482f30022041452b8a6f1576084410b8d7b21ba0a545b384010486281c43a807d8a4a1eca02cc00d00421b241768aaf15622aa472d8a7f1a0e0ac2012c8f9001a2434189828f004a0acc01086c904e207a4179920f00b20b241a793150c46188406880dc80b300340108313241e20943ab8a752a521b24179806300b202ec98a812f126e08945b18065042e151c591405981fe0164112406394ea0c4c18b812700c62c8c025c06504490096147890d0049010603281271645009647c800d0a62008418986c904e207a4179888d14ea012c18b87c5069204a41648025044a15c4053804f0e3a101403e8e3b115e494c107825724ae084496c85f12606151c0ea8b230e82370c0208a56804b07a43ab8313019e009406ec00d00420c4c364834f099e112422180bb14ea07a43ab82f32a5203bc09280dd126e1f4c10b917f04a2) (ReplayFast.packedGroup 6 0x3562fd8ce6818319840f384052606178205bc45302fe3db418740b59c221c849258b2a802719842f1935909b2004a058c069106a04e2056c675070d004e33085e30025021620281e70ab220d489682ad08aa035a022c40503ce1efc06a82ae807f4634017402b87da3adc017849300e64c4499540158ed207ac2468f6d262223b443f81e3020e33a400a81d3263637ec185401f94122732007c49303fe1014004816d021201949ab842b11364d14988934b2636134c0f181d308b200646fd8ed302ea2aac09f806b05060d2a005c6df04e1002647c890d001e000c1388a750056002411283dd062e00fc00581a9008a007c067802c801729d4189802b001200fc38280210d7609c4007822507ba0c5c591832508862abc0b48a3d00024134005828e807f003c1ea800304e208941ee8317069203f43dc831300420374591803f051e1b240828211052a0a7412d80530dca033432f8a330222043c4528589013900fe010801115763e6c935844306a20894315800b00ba0bbc00380530ebe41ec4658b2108e611ec55782111136251c4e0898b071e12fc0608978801300ac53a8271001e000c0048115062600841d480651646049c8ba801104ce11ec23e8abb07c249ac4a189d280130f5453a8065021a2c8c004812680570c4c53a82710042003c00183d5003207a43ab8085044a0f7418b802b0e0a00fc05682b302be0604058836900e63e8c04694a3016e0bba058c70500421aec112827105e62c8c192917506a2110c58b8aaf08f611f40ed811f1382250c49b821f071d02b63e280cd0cc6150467286570c1a02c201fc89b007e02d2015c271001e08941ee83170c560c4c179802100060ea407282b3015a2c8c24380730056226c2c7858925de194c28140ad8eae057c1a88011088629bc55d92691f362cbc49e89a903222abc55489c1131627748988101132e302c70b80c1015a0e3c10f94bc81cb033433186570dca1574070812d0c821fda042ca7507520f5408a810920e2199c73f831d0bd204a43398085038a07440a3814322a641741e8903b204a013c0728369040e37ec0c394a300da10b495882ee825341c4372810d821201940c98b2281fb096455b40dd890e0582066c5290a56124444d400982760d243dc81090dca197c06684910bd614b42ee80e1115e212c0b18008819b043408486e50cbe37ec1a487b9113640ec2968503114a491c414834a816f1dbc9f7858b1fe6115401540b1822219ca04ec5291f6d003e47c800e811b126c4e2406781fa236a007c90d001d00b60108ae7147229e430f82f305de001c000875f1c522a543f0844908960d4c01640498ebe00cc5378abb1e1e181c0cf40339a7e251446487e10d6a0c62009c5fb0afd003e066800f016209bc1388a75051e0c4c01086c9062e004c17780070002384c1d68aaf15622aa451e8e5b14fe341c88a922d24d638e4184870b187a0d341a790ca80270c4c01086c916460bcc3ba8013157a2aec5608a3d1a7e1d3c52e8e13119a10f4224812880272c8c415876906260084364926b00660b241a78f9d0176004c30f870511b60c4442a87fb0ad202dc34b808d167d004e024801308aa4bbc16d851910f60372009c013035900ce93583a9013a187c382803311be0c4452a80671879004e00983410dc902c60078a75051e0c4c01086c904e203340c7840f01620bbc00380010ebe384c1d68173155e2ac45548a7f1a0e1f8c3f0926b1c720c242b487010e1630f459784db0a060d3c50d816502b6432c03785970ae902c61a4831300421b2417987b90ed220ac00f82c9069e06c444680b1157a2aec51e904d0ec902c638286c911b602c442a869f14ad06c64158769035a10f4977841b089a08442dd87a0835b01240098f970b1e1b945cb877910f616620c7c31300421b2413880cd0f722c8c1928351088600442a38aaf1562133c55d821114fe03247cd926b1ba60bbc000875f1ede41ec86581f4825322343e98c6b0b46169c39c86330e02187c009409d8ed220ac243809d0092215445688db0a3204a204ec0490a2a1ff43fd82db02f60b042c684550139007e41582fb0ed2121c039802b11364ec400f92ee82c347ac039802b1136127497785890a5a141426f40a987da121c03988ad0afa1fca015c48700ca00aa009c04909b6161c2c683371441003e0668271015209bc53a8b23062609c41798021001e0bbc00380010ebe004c55e8abb1cb634fc4a293d713da06b451687e280272c8c189802102e609c417980cd0c5641ec009847303660b22007c317019a06c4159827105e600843ba888d0fa61da40788f010e0a1aec164834f001e2af455d8ac118e2397c72d8d3f13f24c9452e8ca31f4a27244ab848108fe31ac45885a30c0e1c8a007c82b0ed2236c00788de815329d40db840f06260bcc010862b00ba06a41648161069e0bbc00380010ebe05cc0098abd1576397c4c58d3f128a3e9419189ed035a1f8c3f0805b134e1334874897b01520ee2009c1730ebe0d3c9358f9d20f6063c23f893d035a2abc55889c1131629fc89887e300260b4c2248388835b3e9419181ac836f0c4c591802100222aec7cd926b088610ec315800b05de001c000875f1c723dbc83d9293036a11cc23d8aaf05920c744a689c11316226c7c084bf12f5002e3dc876910563204005867f0a1e)) (q (ReplayFast.packedGroup 6 0x2abc55480bb1516047c06487610ebe1d8c4ee8225081224544d58041062e08642cf94bd11fe05545c6404185e61d8c3b0891d13262454010827100222a2c1898009058a099c007805512220b2416c82d3113251442fc8ba8807b00d4020803c809b1a9c17780eb108501267b6846d03350106189801303fe00241628021007e0b2402082ef034600e418b80b3056501061388013007e0b241a781ff00420c4c35d8009058a294c2838041009250040fc80050cc609d40d087f68093294c28382b5097e1da401f82c9069e123431581ff00420c4c35d877505e6017415986010092215443f859d2602148c4028821141a1e641088289051a106c21e844b097a016c0ea81c114061d0432f84fb14b2146c7f7404983fe1aec65588ed114a1c040f58e65100a12c2020ca530a0e199c5668b15017e44b4267843d002900f60108009002607fc18986bb064a2abc4e082711646041405f85470422004454589cb006a0b1400282b300720bbc6ea803d059201243338acd048a01042878187062e3efc0a0824d01ea2b2a024c313056618041a880210022272c545810114de295c50786bb020a110c17982251f02268c3a0851f023a045c4a3854315961ea40f7404186e637543b48005080a199c5668a4d0172143c43f820b198237ec401403d8ed2124c0708507141a1f5c325879d100a44b40fc8e19033a0fb46924035802623ec01e40278bce20cc264401380260a3c53a8009058a217c0a7810d04e200d40208317004e0acc024804d0042187c53a885f05e60d3c1268249017634b473187610ec61204042870d165e100405a80c9246d021601086bf14ea217c17988db02d2019c55e8449103e396c49b918912850136159840f051e29d401082c900ca0134112870d0e1e033c0238ae7147228fc68389a111ba45a461e4049881e0024162885f004217ec02286a700920bba022c5fb0ed20214036864f106a161c2c68779016d009e00482c500820c5c01a840f00260a3c53a885f029e1dd40868271004214c433480450d7e009c16480b10d4e0bbc03383ad1182190c3878c3d1cb64aa2013c61f14ea217c1798021069e093412480bb1a5a398c3b087630902009c386894d165e282c08380b4804f008435f861f14ea217c17988db02d2019c55e8449103e009c49d89ff044d02c6004918d029d013601086bf14ea236c0b48abb087a27e476886dc808b103c00482c510be00842fd80450d4e0bbc3af88c1006629bc55d941f033d01160428045068e193a022c08508a602c2020c035081e004c1478a7500120b1442f814f021a1cbc1388021008a089406780410d4e0bbc3af8535118217ec0198a6f1576236c46e819f24820c02020c28f044a033c1338a7510be1cbc179802101be021430f86bf00820acc31a8a39147e290c51e8d0719ba3b5c4b58aaf11b6237467a924b016a1c04387897f136e2cbc0ef80d7061a04ac3d840418c3e033c1338a7510be1cbc17980210a620304164834f01760104386870f019624f44a38b2f130624cc05a81df009a2abc5548923173603dc09140cb84a611fc73140c18f7e01cc24385370a02226a042c5fb055a1a3c374404584ce00d4009828f14ea0024162885f029e0434397827100420454048804501fe0b2415980c10bf6021435382ef0ebe230401989cb14de2aec43691990989030601080bb14ea217c179861f0d7e0104386870f01822af455d89c11cbe396c4c58d3f092e27bc390888b0a12154c1c640c190be49044a38b2f016a2abc51e8e5b222a07ba020c0210d7e187c05d8a7510be0bcc46d816900ce2af455d8449103e27044c5893b0aa60e34020403580260a3c53a8009058a217c086827100420c7c5918011036a2aec16488db11ba02441f6870108e608943f980cf020a0f5c35a86bf0d4e161c28140138012053c0868a75058a09c417980210cc2049c20786a501820c5c085801301b61a9c1778129069e09340658035097104a600482c5004229d4086814f024e198435280c1062e042c06d86a705de23040098225081e217c1648e07090e04a41598047025a1ad44968c99075a2abc3878c3d133e45a2096c6610d4a44cc88286dc8253198400291351cb244143758cbb1149036e3308009058a217c138918d01b60b24375834f049a32cc058410b80120b140608317021a053c33081270d4a29d442f872f04e2008407f80650bc20b2412682491cc611cc24080b10d4e0bbc01a88c11cf2190c38840c1821a049c2078009029e29d4162885f04e20bcc01080ad014e0acc164834f0182004c08586a705de1d7c46080cb125a3a6c1d69067155e1c3c23f86271cb607bc4a340cb8ebe217c35a86c50d8644cc05f8b31089224dc4d380cb0d16262c321410b8cc21a9406d86eb01bf20d417d40db8cc244cc7eb9105066e3e5c21c80df05764c9a060c0a70592198435281e7080a17840608343046a0ce4239877900e223747318abd0486397c149810b02624de432e8f990a5a036a093c6610012053c53a82c510be09c4010831f164602b400881b515760b2446d88dd01220fb438084730cae1fcc2968507198e192208fc0cf0d9223342678aaf116a28f4536410d801204ba083caaf1cb62732082c3510aa104067cf8f8681fb3dec46486bf182d039633480cd0cad037633480cd0995035e16e8335112d) (ReplayFast.packedGroup 6 0xa086cdcb0005042e6d38002820f0f9400140e981d2000a073c0e70005038e0718002820b31dc0014101872e000a07fc361000503e61cf800281ef00141f140f3874a000a075c3a1000503961b1800281a7001406940e188a2000a06fc39500050376231800281b70e4c00140d78472000a06ac2370005033e1fc800281970f9c00140c987f6000a062c00308a20d8c09240c180060d8469a84a312ee4ca434683cc81772abc05f94ec8173000c0f3833f23d21da4336814913b244b4a32409ba5d6000a040c0030cda08dc2e281e7010201b4419879f0b6a16ec282852f0ea613bc03882bf032902060018237261a4a44a339459225a01bc2bd85d529a602042534079800617ec02b930d28d63f0c04d8078816f2d8414a40b580064464034804e8163000c7df803b0cce48149af92bf03861ad43298aef241601bc17693ef1549026e2c38dfb01350226044858f0b1a136c17b815b032e3ec410640af800651642c388b90692379c3fd8aa501e6229c14d40ad8006199c04192050b764d7a054c003283614fa011c8790045029e0e7800280ff000c6c187990f3e42ec375864b0c8a01fc56485850ea237ba049c805012502966a880028127187c04940998792000a048ca310005023638380f8810f2cac1cd4085800620ac3b4817b28b222ea01ec769007901ae001836107ca400403584a480f317ec36c84db0bea03b4813914280e7000c1f280d500c217ec0158361046e4f1c2ae842f279e48ac07690070bce37ec27c406b8a1e01b43b48833014a01ca02bc5e700d61da402b851900f244b4a784079810e181492684f880e7000c9c784bb0f3d0196001876900ba0f9433482791c0e01446ca950b0a02195c3a3855e80bb000c95180911179015e0368769225a146495840558b0e4ac2027c003261a01bc02b8239000603141d3404d80060a8c9e3400d800a0032024c003012e0d841f29001094a212c287871e8083000c1fc82371c4a03a48968152807f000c1b083e5200212943298376807b3b1c001403b80060fec3338078806b000c32985190db20d141d1402d800a2bcc0c48ae68057000c3348e072a16132a012c4910795008e2c685ee8033194c6c840158006039c9b286410ca61192009c00307f207741a488bb1f9e51645cb85871df6117414a4011848611cc1e5400f8ca61b94347400d8d761aaa005c00303fa1a12004c00306c2470c7e4807f279500161ba8003800a23ec006800f00160c5c1128009058a29d442f8013000a000c1ea827105e6008400a82b30022121c1b4808d00e647ac0538fa30fe6170c38c852d01ea0a3c12184bf0cae033c00c86bf005a2b9c29a85230fa602a451c8a431042052c0b88cdd13ea475405781790f5a1d8c8b840198a5a1c6402284150b1210c2008c01300120b1453a885f001a003c0058317002a0acc11280050e5e000c1ea827100422c8c093801108860a3c5078a8b1576033c46e904b08e611f43f9876b16820b1453a885f11b6008438885cb0a421f5429d88050d4e13842d04015801a000c004800504e2008406080ad01ba2c8c14786bf088605a438080e4801f0024002800d000602440074013800a002447d814e801f019418f4005802a0034001810d092607fc1ea8009000a0a3c30f8023001e379400c801302ad008e189802103fe1aec006800304e20894005904d062e28f40158aaf0649006682e867100763192002c00d000600540868313004207fc35d8009058a09c401f8b230022283c52b80050566180401c82ef0ed237548de80e10a0e006400782251cca1d04380812126b6150c43f851b0f85006600481f920bd00160108313021a07fc35d800d0006005401f8325155e27041388b2308860d44002850d0cc6017405f8275162a0c5c1c78187001608442df891a802b0c4c010810d03fe1aec004800d058a09c40f48757103237a40f684e1151609c40f48009058a07fc0108421043a0c5c10888190032003400183d5001e0054159805b07550056006800309260f543f986630b51004e0ff802106261aec249800f26ae45dc04c831b040e221c44080230e020054401400d802623ec006401d88a63eba006c01303fe008418986bb007a0a3c30f800d04e20084004804c801b004c020848d03fe00f4147861f00420c4c35d8009006a0b1413882f30ed2003418b801d044a37dc51c8a3f1a2228f466e8ed714ae2abc4d18f7b016a2014503848303d64c44476887f034e2cbc196824b00490076009848d03fe008418986bb04e203fc032826100920c4c0ff861f003a00240fc876900421aec5298dd520be01542708280803b1da40ff802106261aec5298dd50bae027402a8701002b15a44029106801b010400981ff007a0a3c30f802106261aec00480350eea0b14138826700560b241a7800d044a0074520811f1bee1d8c2248a391a2224441118c7f14ae03dc4c6851f1346130c4a1400d8042002401e828f04e20104009802b05920d3c05d8267091a07fc18986bb006a0b14202804f0566021400a800d087a207c20d85530d1102164028833225a3dec97781e5156212f476b805b8652386202ac769002a07ac9778b552399013e24686710f7e013c1fb887f11da4b542948a528083004c0ff803d051e187c01083130d760024162827105e62c8c19283510022110c2a381051d2e))) (q (q (ReplayFast.packedGroup 6 0x4d1c0db4011801203840b181d90ede07340c4818d2516229405087fe8013038406781af039a07749f7848b020a06fc0864003804207a400283130d7629d438280130fa622345918009051e187c1fe8011062e000c1798021051e187c59183130e0a1aec0f48757044a00640068e3f1316104438a4003820e03fc094810902fe000c018804310f203e41028127192d0046179802114ea0c4c1478011056603fc30f87050d7607a43ab8099001a06141128a3d13161764573856f06be0d7427682b9123215744128a1d015241ac2e185768023008417981e91c96002e51e800c80132c8c53a800506262234004831700160b242018011044a04b40e081270b76061a005c31714ea0c4c00a800b0449005601082f303d22c8c38286bb0eae00640b988db1c7e20944118abd15762b0421e844712ca396c4fc8a5d032624eca798b4d0f5608445bf84d519fe3c9400a401985e6008459187050d7607a443988750032209441180150046237c55d8ac11a7e297409e8d0280470bcc0108b4b0a4e076c74a401980420bcc43a887303d21c1435d87571ef64c945578aa9157625944fa8f9b11be336419e81df128d005601082f303d22094411801515762b0469f8a5d1dea012c0c8401580420bcc41188251f36237c0c5840b16962acc0ed8b12801300841798b2303d2001418986bb14ea1c14009826700120b2420183fd08f23f543138625157a2aec72f8d3f264a388477a89fd02d624dc4ea891304a240441de80f7023604da009c02114ea0bbc0008734801303fc041882d00da033c1a480ad0aba02a443c85810ffe2d4405b4005921a008453a83130012001414786c900262aec69f80c505d9004e07080c500420394177800700020bb483d8ab108e61c9a002c009062629d400782c900260c5c07882ef1e1e396c55e82f3004207a45578e2114fa1d5c177800700020bb40b786cf0009004e00480e101ca033c0d78103010603ac3298133037a070c37e805f03ae0782007c14301c2121c36e81d501f5002618981e90eae29d459180090592100c007828f004614c400c8317049a005455e8abb1cb6262c69f8e670f5e188400988731409008e01082f3051e1b2423c81e90eae0acc1e1920f02be060498a8bbf01de20943118447165624ec59789551f3a2af45608a3d14ba18ec6bd80d280330c4c1478531013200641124013804207a471080128033008417986c903d21d5c07780d9002a2af455d8ac11cb6262c69f8a5d002635ec5b191931285005601082f303d21d5c06c80ef08f23e6c93588df128625345058013155e396c4c58b8327663672009c02105e607a473089fd126d003e004840305922c8c1898a75001e0c5c1268011044a008407380c91646026c33380b11f7e051455780f51cbe47da008c02105e607a4077824d08f20f6c6e28e631396397c4398a631a7e2af48c08e211dea3e6c047400f8012008417982670c5629d459182c908f207a43ab800f05de001c000907b075a034455d400f8022005402980cf002605d408e8587015e4fbc43d8615001e136c0988f3f03920432009c0cf05922c8c0f480830ca614644168557002600d40a5843d14c2277479c4011814e00640414009804207a4008831300120a3c364802305de0bb45578ab11552396c53f8d071bda0ac2011c10701fe008c0bf80a9092205ec6958164802300841898009051e2c8c0f480110566483c34980ff0aba02a4011c879011100460108313051e1b240108531020e03fc18981e90eae29d4066855d0dca02a42e1860d00460bbc003800105da1cd41d68aaf0e1611cc23d8e5b0fe637744a684bf0486282c03e40099646078c01081e9020e03fc53a800905de00040a48a6f15762bdc008907a83c703fc04186530aba1b9414b80a881271afc04988c883c3194c2c1850283a3067c03085da82b7056ca37876b061d05c633081710af104ee06a87b903a210a442580e90275077e10a8b7f152907766ed81d9036e03a47d841d99bb6022c12a8779036e03a40cc419182d62cba0c6c0e10322122c16140fb81c203ec945819282c7122416081a081a334fc465818d14c61dfc0688f5502c6247c89881f11449075e086858f0ef107567ad810c80c71c3c24088de800707f40014005800a018a0e9cd83000507462f28002839f0fac001408b8116000a0e6c1dd0005071693b800280f701ec00141c383c2000a0a8c151000507069b2800280bf017c00140a18142000a0dec737000506ee1ff80028373118400141b790a2000a0dad525000506ce76e80028363187400141af881a000a0d6cc73000506a685d8002834f129400141a19ba2000a0cfc2d70005066e3b38002812b02540014197a3da000a04bc097000506564eb8002806300c400141038206000a0c9c759000506462a58002831f0cfc00141898732000a0bfcbd9000505ee29f800282f333ac0014175a8b2000a0b8c6ef000505b680780028107020c00141659d3a000a0b1c005044105869e3800282b73b540014157875e000a0aacf5f0005054e0028bd6829349640014147aa16000a0a1d3b500050506a35800282770ec40014139a1b2000a098d30d000504b69af800282574464001406180c2000a094c1af0005049e95f8002824b48ac001412388b6000a090d1e90005047e8008002823b3f3c00141179eca) (ReplayFast.packedGroup 6 0x29d442f8117019e0104591828f21261afc0ae8abd1bc20c4c51e8e5b088a27bc040814c801f00040a7810700160014007801103f2007a008c00100421a9c0b081c5017e10f40268e29051d0016000802100120bcc00582b314ea217c00886a705de1d7c01c801d062e008c16480191e1e29bc6588e5b1a7e2afc5468f35248231748e28891125a3e2c5b980050765008e000814f001600740fc8107003f048403d401d8002002401082f300160acc00882ef00720c4c53a86a711821d7c42f814f022e2c8c00e82c9281e424c23c85fd1576211c61f8d3f0aea3e2c73e8c88803b071406e817100e50046004800100220c5c00782c9049a053c00581f91f7e29d442f801d051e0034022812e801b0004004802105e60b24126800b056629d442f814f1646003484983d507b62aec55f8ac1044a34fc76b8a5d0172127c189832d0d920bc4732401d859200ec0bc82250c820f6c00681630b65004601082f3001200040a7811714ea002c06a8041051e003c2018b230592424c55d885f157a396c4f78d3f113e2d8c008831300ae050473e87211cc224ec51287611232033c03c85fb00c203b42db809e8023008469f86c91c262014690400f800200f40a7400b800200240108a7510be053c00780110592002c177875f0006004e18b8f0f04120062001c00100421a9c08b80b30806000a005c0090002008400882c9029e1da400a8317049a003c0058013051e1afc2988a7510be00744458067075a2abc386870f08fe396c00f8946803b00840048001001619a40a78769002a0c5c0078013051e1afc30f8011059214c453a885f100a208440f802302c601c4012822500a20f6c0138abd11ba0074239850b0c1e022c8be855e804f0c5c1268e5f1cb6399c3d8851b29961e9a00ec00905e6039442f924119ea23740318473165e00748b98b2a804b03843b480c9035a065c0ca85850139008e004802105e6207c41082c9049a217c5918403212637846968abd1576111c3b08e5b13f22cac3d88a070ba50056067815680271da4286867500fe06a489686eb01d21932008c00900420004007800b14ea217c0a780110d4e004c14786bf11160eb455784731cb606d412183f08027041c07f811f034e01b40b840118002002c0a7800100d6041c02e806100c9003e000800b029e09cc33485fb00560554164800f00220bbc00980d50376033c092803680270024010875f14ea217c18b8f0f006629ba008c0210012003c01582c90bf629d442f8045004e2c8c2018131212611e40cd8abd157e0eb418b8e5f1dae1ad44488dc50be20bd4112400f80120004010802b059217ec334815514ea217c40286a70ed2011401380a502620c5c126800d07aa0f6c07c822501ae04aa006c2c91646100ca53400b800204ba004c0010589001e06586630181000e05e828e800323e40108a750012003c003800102e60c4c177875f0006025c18b800d051e1afc30f800b00220b246968f0f06b229bc6888d3f128a233c3f187e105aa15b42b98bf715cd00460708107024606c40e8400f800606cc005400d8042002453a800d0016000c09d8317028608943b4882b1d9e0acc023800914ea24348c6831305921c1412683db001e21549f788db031a2af4506899f2469003e072808b0ef212b408f8198801700840048a7500160036003800102e61bea005c0030012003c591800d121a008417987d3051e1afc3ba8a75111a0c4c38281730016236c0b482e305662b042238c6b14ba418a006c90d05e6008453a887510e6000c4158769012e0c5c004800f051e1afc30f8b2306261c140068a3d1cbe2b9c31980bf09c206a43cf81d3042200441648403049a3f548fb813702320b9c0d54011964603fc083819f1b2a04c42c282b51b760092005c02105e60c4c14786bf0f6e3204270800b0add003e59180030092243401d82c908060c4c00782248013002453a801101c20314177800700021d7c37d802101ca0a3c3648e13075a2ac42398a7f265900460048a7516460044177800700021bec17980210ebe0a3c3648e13075a2ac45548a7f1a0e1f8c93582ab08262d4c5b39066802300841798b2300120a3c0018097062e1dd453a888d0fa61da4415803d0592100c1268479002631d47318abb07aa0f6c69f89df044a39848ca890d0626384c6358597009e004403480e302ea04e402a4013800621540424011819202d2004c003121a00ec18980090449003e0018097062e0f6c1268a75111a11e48088e63139e397c000887310ea268455e876910563e6c7678077056626ec05540098042000c01f8a7500120314177800700021d7c00783ad119211cc55881a114fe43e2007c02105e61d7c20786b50d9e1b340078abb1a7e251446587e305aa054a007ce390e02056a004c0210006025c18b82c907b6093453a888d1646100c23c90111cc6272c4e78e5f000221cc43a8d3f13be268455e8769105646547cd8ecf066609f4159400580420bcc36886d31655000e486802105e600140f48a7506261aec38280130006103c07280e100120a3c2e68a391552384c710882500590026189870503d21d5c0a1800f044a0b24004831707b6093400c885500420bcc00a8009062e050c11280e101ca0044331800d0566073c4cf804724690066a4088da802b008438288051f6220bc99280e91576)) (q (ReplayFast.packedGroup 5 0x5d40078225008e005c40280fd017a0d9c9804017831e1da441b92b0801f05d459181ff02fa1da408a80c9001e0fcc08080df00de07940d2813f038e05da008c1b303fe23ec0be8011044a008400482c907b607fc147861f062609345918403011a005c07e80bd155e2ac43b18761147a397c76b8ae71b8a016406184750801005e00482f3004207fc3b488051042207c00b87630ec22e946ea81750a0202743cf8569042247545248a3d02322b9a008c1ff019219c40128011106644b441a813103ca038c09581a5149a05dc0ba40118002009433888fb0ed207fc45d817502aa05640088501013a14a42c2872b0c32035c08080df0cb605dc2af806f026a069200bc00900420bcc40f8821100a187c35d8d2d0d12262c42a8863088e29243fd8b2b0ad20e6c34b40158002002400288fb0626004c3b4800b0592003418b824d007622ec1128175014e0f6c28382b5056607e43cc8495008e1e740bc88050422036c08080df04f605444cf819d151a016c25e40138002002c006800503d2072c010800905e61d5c40c82c9062e09340ff88fb06261aec21092c9014637a410d8aaf15622acc14784e11cb63b5c2a68a5d025a32b46ce822500a2146c00982b30c0213c44df8477010d004e000866328f100360058005001a045c20180210ed200541598041051e045c59180d503fe23ec007811505220044402883301fa02ec0a040119baa05d43b4879f18ce134c2ce8656801f0024010828f0626180435f800f01fa4c045578ab310c2218c51e8a5d15ce1ce43a081830e0e2cfa007c00905e6008435f861f100a208440f8d210f3e295c27087390e8215bc3838a3d18be2abc77a400d83d2099c005800505e60084004875710320b243e981ff11f60c4c35d92c9014637a45578ab1051e138472d8ed7195a00a41598663014e19247e481b8801700f40048001004200140ff88fb06261aec249810b03d24b243ab8ab31bd22974270800b0396008400481ff0d760424088805110fe23b438086550ca239942b182b28017002401081e9000a07fc47d83130d761d5c6f484e10216124c08380ff084625dc08782b5015100160008009004229d40a7885f000a003c164800b0d4e0bbc3af800d022e004a006c00900421d7c164885f1646100c23c9431075a1a4461f400b80020024010814f00160acc002800f002207e40c782c9062e09347df876914ea217c00b828f001a187c35f815d01ca03841898019020a11cc24240198ed2006407580b901d90066010828f05660f54064822501da011c079821104f626746888d3f0125005e010800902e2005c18940118012000401082f30592) (q (ReplayFast.packedGroup 3 0x7a400582ef10ae1d7c353800503fe14c40068007000a042c0488111028e23ec0048021000207a400582ef10ae1d7c353800503fe0c4c35d80751bd217c427083be800f00840048001000a002c17788570d4e07fc003800f85664c0408940078012000401081e900160bbc42b875f0d4e00140ff8531000e003616488fb05e6008400483130d76028c03a85a51bd217e42ff92b8800f0004010800905e60bbc35381ff01fe00bc085855d000e2c8c088828f0d0e187c35f831301fa031c55487071701002e00080210012004c0068317001600140ff88fb0626005414781b3080600441598fbf03f205b4300818f1baa) (ReplayFast.packedGroup 2 0x1400582ef000e00040018009001a0082001c1ff11f6002401082c905de1d7c189800303460c5a006c1670565000600288fb0002008400280950486002c35381ff0626006c1f8400780420024000800b05de215c353800503fe003c00080210012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462266 : (runProg 6 (evenMask 217) (s2462266,get4 s2462266 0) p2462266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h107 h115 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2751 u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3639,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1416,Z4089,Z1416,Z1416⟩,Z2028⟩,⟨⟨(R u71 Z309 71),Z2847,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z981,Z3811,Z981,Z981⟩,Z1553,Z2267⟩,⟨⟨Z503,(R u128 (R u96 Z3303 96) 128),Z503,Z503⟩,⟨(R u7 Z1116 7),(R Z3933 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2382⟩,⟨⟨(R u6 Z642 6),Z3471,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1277,(R Z4010 u60 60),Z1277,Z1277⟩,Z1881,(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2768,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z866,Z3668,Z866,Z866⟩,⟨Z1455,Z4121,Z1455,Z1455⟩,(R u57 Z2072 57)⟩,⟨⟨(R u1 Z373 1),Z2892,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1005,Z3854,Z1005,Z1005⟩,Z1576,Z2304⟩,⟨⟨Z544,Z3328,Z544,Z544⟩,⟨(R u71 Z1153 71),Z3950,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u51 Z1752 51),(R u107 Z2420 107)⟩,⟨⟨(R u70 Z677 70),Z3512,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1318 u122 122),(R Z4029 u60 60),(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1920 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2793,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z896,Z3713,Z896,Z896⟩,⟨Z1487,Z4149,Z1487,Z1487⟩,Z2158⟩,⟨⟨Z424,(R u128 Z3097 128),Z424,Z424⟩,⟨Z1045,Z3885,Z1045,Z1045⟩,(R u1 Z1644 1),Z2336⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨(R u96 Z1198 96),Z3972,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3566,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1351,Z4048,Z1351,Z1351⟩,Z1952,Z2690⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u51 Z2812 51),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z948 u115 115),Z3775,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1517,(R u107 Z2250 107)⟩,⟨⟨Z457,(R (R Z3236 u59 59) u64 64),Z457,Z457⟩,⟨(R u6 Z1076 6),Z3911,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,Z2360⟩,⟨⟨Z612,Z3432,Z612,Z612⟩,⟨(R u121 Z1246 121),Z3988,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1848,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u96 Z768 96),Z3593,(R u96 Z768 96),(R u96 Z768 96)⟩,⟨(R (R Z1400 u32 32) u60 60),Z4069,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u71 Z1994 71),(R Z2721 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2755,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z834 65),Z3645,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u96 Z1420 96),Z4106,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2039⟩,⟨⟨(R u71 Z313 71),(R Z2857 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z990,Z3826,Z990,Z990⟩,(R u96 Z1562 96),Z2276⟩,⟨⟨(R u107 Z510 107),(R u128 (R u96 Z3308 96) 128),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u7 Z1124 7),Z3937,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,Z2390⟩,⟨⟨(R u6 Z650 6),Z3481,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1291 u58 58),Z4014,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,Z2570⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2778,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3689,Z873,Z873⟩,⟨Z1462,Z4135,Z1462,Z1462⟩,(R Z2086 u43 43)⟩,⟨⟨(R u1 Z383 1),(R u128 Z2899 128),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1019,Z3873,Z1019,Z1019⟩,(R u96 Z1614 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z551 u44 44),Z3337,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1163,Z3956,Z1163,Z1163⟩,(R u107 Z1774 107),(R u107 Z2425 107)⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1322,Z4033,Z1322,Z1322⟩,(R u6 Z1925 6),(R u51 Z2613 51)⟩⟩,⟨⟨⟨Z162,Z2800,Z162,Z162⟩,⟨Z903,Z3737,Z903,Z903⟩,⟨Z1499,Z4158,Z1499,Z1499⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z431,(R (R (R Z3179 u58 58) u61 61) u64 64),Z431,Z431⟩,⟨(R Z1054 u69 69),Z3897,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1653 1),Z2341⟩,⟨⟨Z579,Z3386,Z579,Z579⟩,⟨(R u96 Z1207 96),Z3976,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1828,Z2472⟩,⟨⟨(R u71 Z726 71),Z3572,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1365,Z4054,Z1365,Z1365⟩,(R u7 Z1967 7),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u51 Z2817 51),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3782,Z952,Z952⟩,(R u96 Z1522 96),(R u107 Z2254 107)⟩,⟨⟨Z466,(R u128 Z3247 128),Z466,Z466⟩,⟨(R u70 Z1089 70),Z3917,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2365⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨(R u121 Z1255 121),Z3994,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1852,(R u121 Z2519 121)⟩,⟨⟨Z787,Z3602,Z787,Z787⟩,⟨Z1404,(R Z4074 u60 60),Z1404,Z1404⟩,(R u71 Z2002 71),Z2727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z845,Z3654,Z845,Z845⟩,⟨Z1434,Z4111,Z1434,Z1434⟩,Z2049⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z2880 u52 52) u64 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z996,Z3830,Z996,Z996⟩,(R u96 Z1566 96),Z2281⟩,⟨⟨(R u107 Z519 107),Z3317,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R u7 Z1130 7),Z3942,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1741,(R Z2404 u43 43)⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1295 u58 58),Z4018,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),Z2579⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3699,Z880,Z880⟩,⟨Z1471,Z4139,Z1471,Z1471⟩,Z2126⟩,⟨⟨(R u65 Z396 65),(R u57 Z2926 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1028 u5 5),Z3877,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u128 (R u96 Z1623 96) 128),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z555,Z3352,Z555,Z555⟩,⟨(R Z1184 u32 32),Z3962,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1799,Z2437⟩,⟨⟨(R u7 Z697 7),Z3525,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1334,Z4039,Z1334,Z1334⟩,(R u70 Z1940 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩⟩,⟨⟨⟨Z188,Z2804,Z188,Z188⟩,⟨(R u51 Z913 51),Z3754,(R u51 Z913 51),(R u51 Z913 51)⟩,⟨(R u96 Z1508 96),(R Z4162 u60 60),(R u96 Z1508 96),(R u96 Z1508 96)⟩,(R u107 Z2203 107)⟩,⟨⟨Z440,(R u128 Z3198 128),Z440,Z440⟩,⟨(R u6 Z1060 6),Z3903,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1661,Z2346⟩,⟨⟨Z590,Z3412,Z590,Z590⟩,⟨(R u57 Z1223 57),Z3980,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1833,(R u128 Z2478 128)⟩,⟨⟨(R u71 Z732 71),Z3579,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1373 u123 123),Z4059,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1974 7),(R Z2698 u115 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2821,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z962,Z3787,Z962,Z962⟩,Z1532,(R u107 Z2258 107)⟩,⟨⟨Z472,(R u128 (R u96 Z3294 96) 128),Z472,Z472⟩,⟨(R u70 Z1097 70),Z3923,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,Z2372⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1261 121),Z4000,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1866,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z800 1),Z3611,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R u96 Z1408 96),Z4079,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2011,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2764,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3661,Z856,Z856⟩,⟨(R Z1451 u61 61),Z4116,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2061⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z2885 u52 52) u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1001,Z3837,Z1001,Z1001⟩,Z1571,(R Z2299 u61 61)⟩,⟨⟨Z529,Z3321,Z529,Z529⟩,⟨(R u71 Z1146 71),Z3946,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1745,(R u107 Z2413 107)⟩,⟨⟨(R u70 Z670 70),Z3505,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1307,Z4024,Z1307,Z1307⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2788,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z889,Z3707,Z889,Z889⟩,⟨(R Z1479 u125 125),(R Z4144 u60 60),(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u65 Z408 65),(R u121 Z2943 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1037,Z3881,Z1037,Z1037⟩,(R u128 (R u96 Z1632 96) 128),Z2331⟩,⟨⟨Z563,Z3373,Z563,Z563⟩,⟨(R u96 Z1191 96),Z3966,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1812,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3547,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1346 u59 59),Z4044,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1947 70),Z2686⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2808,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z926,Z3760,Z926,Z926⟩,⟨Z1512,(R Z4166 u60 60),Z1512,Z1512⟩,(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨Z450,Z3231,Z450,Z450⟩,⟨(R u6 Z1069 6),Z3907,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2356⟩,⟨⟨(R Z601 u5 5),Z3422,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1231 57),Z3984,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1841,(R u57 Z2493 57)⟩,⟨⟨Z746,Z3585,Z746,Z746⟩,⟨Z1378,Z4063,Z1378,Z1378⟩,Z1979,Z2707⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2835,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z974 u52 52),Z3801,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1547,Z2262⟩,⟨⟨Z480,(R u128 (R u96 Z3299 96) 128),Z480,Z480⟩,⟨(R u70 Z1103 70),Z3929,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1716,Z2378⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,⟨Z1271,Z4006,Z1271,Z1271⟩,(R Z1876 u5 5),Z2548⟩,⟨⟨(R u1 Z811 1),Z3623,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u96 Z1412 96),Z4085,(R u96 Z1412 96),(R u96 Z1412 96)⟩,Z2019,Z2745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2752 u125 125),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z828 65),Z3641,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1417,Z4102,Z1417,Z1417⟩,Z2033⟩,⟨⟨(R u71 Z310 71),(R Z2853 u115 115),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z983,Z3816,Z983,Z983⟩,(R Z1555 u32 32),Z2268⟩,⟨⟨(R u107 Z504 107),(R u128 (R u96 Z3305 96) 128),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u7 Z1118 7),(R Z3934 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2384⟩,⟨⟨(R u6 Z644 6),Z3472,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1280,Z4011,Z1280,Z1280⟩,Z1883,(R Z2566 u58 58)⟩⟩,⟨⟨⟨Z35,Z2770,Z35,Z35⟩,⟨Z868,Z3670,Z868,Z868⟩,⟨Z1457,Z4122,Z1457,Z1457⟩,(R u57 Z2074 57)⟩,⟨⟨(R u1 Z376 1),(R u128 Z2893 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1009,Z3861,Z1009,Z1009⟩,Z1578,Z2306⟩,⟨⟨Z548,Z3331,Z548,Z548⟩,⟨(R u71 Z1155 71),Z3951,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u51 Z1758 51),(R u107 Z2421 107)⟩,⟨⟨(R u70 Z679 70),Z3514,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1319 u122 122),Z4030,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1921 6),(R u51 Z2606 51)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2794,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z898,Z3715,Z898,Z898⟩,⟨Z1488,(R Z4150 u60 60),Z1488,Z1488⟩,Z2161⟩,⟨⟨Z425,Z3098,Z425,Z425⟩,⟨Z1048,Z3886,Z1048,Z1048⟩,(R u1 Z1647 1),Z2337⟩,⟨⟨Z576,Z3382,Z576,Z576⟩,⟨(R u96 Z1200 96),(R Z3973 u60 60),(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R (R Z1824 u44 44) u52 52),(R u128 Z2464 128)⟩,⟨⟨(R u71 Z720 71),Z3568,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1356,Z4049,Z1356,Z1356⟩,Z1958,Z2691⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u51 Z2813 51),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z949 u115 115),Z3776,(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1518 96),(R u107 Z2251 107)⟩,⟨⟨Z459,(R (R Z3237 u59 59) u61 61),Z459,Z459⟩,⟨(R u6 Z1077 6),Z3912,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1694,Z2361⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨(R u121 Z1249 121),Z3991,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1849,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u96 Z771 96),Z3595,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R (R Z1401 u32 32) u60 60),Z4070,(R (R Z1401 u32 32) u60 60),(R (R Z1401 u32 32) u60 60)⟩,(R u71 Z1997 71),(R Z2722 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z835 65),Z3651,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1421,Z4108,Z1421,Z1421⟩,Z2042⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2858 u115 115),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z991,Z3827,Z991,Z991⟩,(R u96 Z1563 96),Z2277⟩,⟨⟨Z512,(R u128 (R u96 Z3309 96) 128),Z512,Z512⟩,⟨(R u7 Z1126 7),Z3938,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1731,Z2392⟩,⟨⟨(R u6 Z651 6),Z3483,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1292 u58 58),Z4015,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,Z2571⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2780,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3690,Z875,Z875⟩,⟨Z1465,Z4136,Z1465,Z1465⟩,Z2117⟩,⟨⟨(R u1 Z385 1),(R u128 Z2902 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1022,Z3874,Z1022,Z1022⟩,(R u128 (R u96 Z1617 96) 128),(R Z2324 u105 105)⟩,⟨⟨(R Z552 u44 44),Z3339,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1167,Z3957,Z1167,Z1167⟩,(R u107 Z1777 107),(R u107 Z2427 107)⟩,⟨⟨(R u7 Z691 7),Z3521,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1327,Z4034,Z1327,Z1327⟩,Z1926,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩⟩,⟨⟨⟨Z163,Z2801,Z163,Z163⟩,⟨(R u51 Z905 51),Z3739,(R u51 Z905 51),(R u51 Z905 51)⟩,⟨Z1500,(R Z4159 u60 60),Z1500,Z1500⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z433,(R (R (R Z3180 u58 58) u61 61) u64 64),Z433,Z433⟩,⟨(R Z1055 u69 69),Z3900,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1655 1),Z2342⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨Z1212,Z3977,Z1212,Z1212⟩,Z1830,(R u128 Z2473 128)⟩,⟨⟨(R u71 Z727 71),Z3574,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1370 u123 123),Z4055,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u7 Z1968 7),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u51 Z2818 51),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z953,Z3783,Z953,Z953⟩,(R u96 Z1523 96),(R u107 Z2255 107)⟩,⟨⟨Z468,Z3257,Z468,Z468⟩,⟨(R u70 Z1091 70),Z3918,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,Z2366⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨(R u121 Z1257 121),Z3997,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1858,(R u121 Z2522 121)⟩,⟨⟨Z792,Z3603,Z792,Z792⟩,⟨Z1405,Z4075,Z1405,Z1405⟩,(R u71 Z2003 71),Z2729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z847,Z3656,Z847,Z847⟩,⟨Z1439,Z4112,Z1439,Z1439⟩,Z2051⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z2881 u52 52) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z998,Z3831,Z998,Z998⟩,(R u96 Z1567 96),Z2283⟩,⟨⟨Z521,Z3318,Z521,Z521⟩,⟨(R u71 Z1139 71),Z3943,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1742,(R u107 Z2409 107)⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1297,Z4020,Z1297,Z1297⟩,(R Z1901 u69 69),Z2580⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2785,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3701,Z882,Z882⟩,⟨(R Z1476 u125 125),Z4140,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2927 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1032,Z3878,Z1032,Z1032⟩,(R u128 (R u96 Z1626 96) 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z556,Z3353,Z556,Z556⟩,⟨(R Z1187 u32 32),Z3963,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1800,Z2439⟩,⟨⟨(R u7 Z700 7),Z3531,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1339,Z4040,Z1339,Z1339⟩,(R u70 Z1941 70),(R (R u51 Z2620 51) u59 59)⟩⟩,⟨⟨⟨Z189,Z2805,Z189,Z189⟩,⟨(R u51 Z916 51),Z3756,(R u51 Z916 51),(R u51 Z916 51)⟩,⟨(R u96 Z1509 96),Z4163,(R u96 Z1509 96),(R u96 Z1509 96)⟩,(R u107 Z2205 107)⟩,⟨⟨Z442,(R u128 Z3200 128),Z442,Z442⟩,⟨(R u6 Z1063 6),Z3904,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨Z592,Z3413,Z592,Z592⟩,⟨(R u57 Z1225 57),Z3981,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1835,Z2483⟩,⟨⟨Z735,Z3581,Z735,Z735⟩,⟨(R Z1374 u123 123),(R Z4060 u60 60),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1976 7),Z2700⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u51 Z2823 51),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z963,Z3789,Z963,Z963⟩,Z1534,(R u107 Z2259 107)⟩,⟨⟨Z473,(R u128 Z3295 128),Z473,Z473⟩,⟨(R u70 Z1099 70),Z3924,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,Z2374⟩,⟨⟨(R Z630 u69 69),Z3446,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1263,Z4001,Z1263,Z1263⟩,Z1869,(R Z2537 u115 115)⟩,⟨⟨(R u1 Z802 1),Z3613,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1409,Z4081,Z1409,Z1409⟩,Z2014,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z858,Z3663,Z858,Z858⟩,⟨(R Z1452 u61 61),Z4118,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2062⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1002,Z3839,Z1002,Z1002⟩,Z1572,(R Z2300 u61 61)⟩,⟨⟨Z533,Z3323,Z533,Z533⟩,⟨(R u71 Z1148 71),Z3947,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1746,(R u107 Z2414 107)⟩,⟨⟨(R u70 Z673 70),Z3508,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1309,Z4025,Z1309,Z1309⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2790,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z892,Z3708,Z892,Z892⟩,⟨(R Z1480 u125 125),Z4145,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u65 Z411 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1039,Z3882,Z1039,Z1039⟩,(R u128 (R u96 Z1633 96) 128),Z2332⟩,⟨⟨Z564,Z3375,Z564,Z564⟩,⟨Z1193,Z3969,Z1193,Z1193⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3550,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1347 u59 59),(R Z4045 u60 60),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1949 70),Z2687⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2809,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z929,Z3761,Z929,Z929⟩,⟨Z1513,Z4167,Z1513,Z1513⟩,(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨Z451,(R (R (R Z3232 u59 59) u61 61) u64 64),Z451,Z451⟩,⟨(R u6 Z1071 6),Z3908,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2357⟩,⟨⟨(R Z602 u5 5),Z3424,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1232 57),Z3985,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1842,(R u57 Z2496 57)⟩,⟨⟨Z752,Z3586,Z752,Z752⟩,⟨Z1383,Z4065,Z1383,Z1383⟩,(R u71 Z1988 71),Z2710⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2836,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z975 u52 52),Z3803,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1549,Z2263⟩,⟨⟨(R Z496 u43 43),(R u128 (R u96 Z3300 96) 128),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1105,Z3930,Z1105,Z1105⟩,Z1718,Z2379⟩,⟨⟨(R u6 Z635 6),Z3463,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1272,Z4007,Z1272,Z1272⟩,(R Z1878 u5 5),Z2560⟩,⟨⟨Z814,Z3632,Z814,Z814⟩,⟨(R u96 Z1413 96),Z4086,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2022,(R Z2747 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2753,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3642,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1418 96),Z4104,(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2034⟩,⟨⟨(R u71 Z311 71),(R Z2854 u115 115),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z3817,Z986,Z986⟩,(R Z1558 u32 32),Z2269⟩,⟨⟨Z506,(R u128 (R u96 Z3306 96) 128),Z506,Z506⟩,⟨(R u7 Z1120 7),Z3935,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2385⟩,⟨⟨(R u6 Z647 6),Z3477,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1281,Z4012,Z1281,Z1281⟩,Z1884,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2771,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z870,Z3675,Z870,Z870⟩,⟨Z1459,Z4132,Z1459,Z1459⟩,(R u57 Z2081 57)⟩,⟨⟨(R u1 Z377 1),(R u128 Z2894 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1013,Z3866,Z1013,Z1013⟩,Z1579,Z2311⟩,⟨⟨(R Z549 u44 44),Z3333,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u71 Z1156 71),Z3952,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1768 u43 43),Z2422⟩,⟨⟨Z682,Z3515,Z682,Z682⟩,⟨(R Z1320 u122 122),Z4031,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1923 6),(R u51 Z2607 51)⟩⟩,⟨⟨⟨Z141,Z2796,Z141,Z141⟩,⟨Z900,Z3733,Z900,Z900⟩,⟨Z1490,Z4151,Z1490,Z1490⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z427,(R (R Z3102 u122 122) u123 123),Z427,Z427⟩,⟨(R Z1051 u69 69),Z3895,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1649 1),Z2339⟩,⟨⟨Z577,Z3384,Z577,Z577⟩,⟨Z1202,(R Z3974 u60 60),Z1202,Z1202⟩,(R (R Z1825 u44 44) u52 52),(R u128 Z2467 128)⟩,⟨⟨(R u71 Z721 71),Z3569,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1360,Z4051,Z1360,Z1360⟩,(R u7 Z1962 7),Z2692⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2814,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z950 u115 115),Z3778,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1519 96),(R u107 Z2252 107)⟩,⟨⟨Z460,(R u128 Z3245 128),Z460,Z460⟩,⟨Z1079,Z3915,Z1079,Z1079⟩,Z1695,Z2362⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨(R u121 Z1251 121),Z3992,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1850,(R u57 Z2505 57)⟩,⟨⟨(R u96 Z777 96),Z3596,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨(R u96 Z1402 96),Z4072,(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u71 Z1999 71),(R Z2724 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z837 65),Z3652,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1425,Z4109,Z1425,Z1425⟩,Z2043⟩,⟨⟨Z315,Z2859,Z315,Z315⟩,⟨Z992,Z3828,Z992,Z992⟩,(R u96 Z1564 96),Z2278⟩,⟨⟨(R u107 Z513 107),(R u128 (R u96 Z3310 96) 128),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u7 Z1127 7),Z3939,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1733,Z2396⟩,⟨⟨(R u6 Z653 6),Z3488,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1293 u58 58),Z4016,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,Z2573⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2782,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3696,Z876,Z876⟩,⟨Z1466,(R Z4137 u60 60),Z1466,Z1466⟩,Z2122⟩,⟨⟨(R u1 Z386 1),(R u128 Z2903 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1025 u5 5),Z3875,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u128 (R u96 Z1620 96) 128),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3341,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1170,Z3958,Z1170,Z1170⟩,(R u107 Z1783 107),Z2432⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1328,Z4036,Z1328,Z1328⟩,(R u70 Z1935 70),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩⟩,⟨⟨⟨Z164,Z2802,Z164,Z164⟩,⟨(R u51 Z907 51),Z3746,(R u51 Z907 51),(R u51 Z907 51)⟩,⟨(R Z1502 u32 32),Z4160,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R Z2169 u122 122)⟩,⟨⟨Z434,(R (R (R Z3181 u58 58) u61 61) u64 64),Z434,Z434⟩,⟨(R Z1056 u69 69),Z3901,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1658 1),Z2343⟩,⟨⟨Z583,Z3390,Z583,Z583⟩,⟨Z1216,Z3978,Z1216,Z1216⟩,Z1831,(R u128 Z2475 128)⟩,⟨⟨(R u71 Z729 71),Z3575,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1371 u123 123),Z4056,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u7 Z1971 7),(R Z2696 u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u51 Z2819 51),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z956,Z3784,Z956,Z956⟩,Z1525,(R u107 Z2256 107)⟩,⟨⟨Z469,(R (R Z3263 u123 123) u125 125),Z469,Z469⟩,⟨(R u70 Z1093 70),Z3921,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2367⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨(R u121 Z1258 121),Z3998,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1860,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z795 1),Z3606,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R u96 Z1406 96),Z4076,(R u96 Z1406 96),(R u96 Z1406 96)⟩,(R u71 Z2004 71),Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z849,Z3658,Z849,Z849⟩,⟨Z1440,Z4114,Z1440,Z1440⟩,Z2059⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z2883 u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z999,Z3833,Z999,Z999⟩,(R u96 Z1569 96),Z2294⟩,⟨⟨Z527,Z3319,Z527,Z527⟩,⟨(R u71 Z1142 71),Z3944,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1743,Z2410⟩,⟨⟨(R u70 Z667 70),Z3498,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1300,Z4021,Z1300,Z1300⟩,(R Z1902 u69 69),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2786,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,Z3703,Z884,Z884⟩,⟨(R Z1477 u125 125),Z4142,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u65 Z402 65),(R u57 Z2928 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1034,Z3879,Z1034,Z1034⟩,(R u128 (R u96 Z1628 96) 128),Z2329⟩,⟨⟨Z558,Z3357,Z558,Z558⟩,⟨(R Z1189 u32 32),Z3964,(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1803,Z2444⟩,⟨⟨(R u7 Z701 7),Z3545,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1344 u59 59),Z4041,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1944 70),Z2684⟩⟩,⟨⟨⟨Z190,Z2806,Z190,Z190⟩,⟨Z919,Z3758,Z919,Z919⟩,⟨(R u96 Z1510 96),Z4164,(R u96 Z1510 96),(R u96 Z1510 96)⟩,(R u107 Z2214 107)⟩,⟨⟨Z443,(R (R Z3209 u122 122) u125 125),Z443,Z443⟩,⟨(R u6 Z1065 6),Z3905,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),Z2351⟩,⟨⟨Z596,Z3415,Z596,Z596⟩,⟨(R u57 Z1226 57),Z3982,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1837,Z2488⟩,⟨⟨Z739,Z3582,Z739,Z739⟩,⟨Z1375,Z4061,Z1375,Z1375⟩,(R u7 Z1977 7),Z2703⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u51 Z2824 51),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z965,Z3791,Z965,Z965⟩,Z1545,Z2260⟩,⟨⟨Z474,(R u128 Z3296 128),Z474,Z474⟩,⟨(R u70 Z1100 70),Z3925,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,Z2376⟩,⟨⟨(R Z631 u69 69),Z3454,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1269,Z4002,Z1269,Z1269⟩,(R Z1874 u5 5),Z2541⟩,⟨⟨(R u1 Z804 1),Z3620,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1410,Z4082,Z1410,Z1410⟩,Z2016,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2766,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z860,Z3665,Z860,Z860⟩,⟨(R Z1453 u61 61),Z4119,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2063⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u128 Z2887 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1003,Z3840,Z1003,Z1003⟩,Z1573,(R Z2301 u61 61)⟩,⟨⟨Z538,Z3325,Z538,Z538⟩,⟨(R u71 Z1150 71),Z3948,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1747,(R u107 Z2415 107)⟩,⟨⟨(R u70 Z674 70),Z3509,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1312,Z4027,Z1312,Z1312⟩,(R u6 Z1915 6),(R Z2591 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2791,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z3710,Z894,Z894⟩,⟨Z1481,Z4146,Z1481,Z1481⟩,Z2154⟩,⟨⟨(R Z417 u105 105),(R u128 Z3095 128),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1041,Z3883,Z1041,Z1041⟩,(R u96 Z1634 96),Z2333⟩,⟨⟨Z566,Z3376,Z566,Z566⟩,⟨(R u96 Z1194 96),Z3970,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1821 u44 44),(R Z2459 u64 64)⟩,⟨⟨Z709,Z3563,Z709,Z709⟩,⟨(R Z1348 u59 59),Z4046,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1950 70),Z2688⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2810,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z935,Z3762,Z935,Z935⟩,Z1514,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨Z453,(R (R (R Z3233 u59 59) u61 61) u64 64),Z453,Z453⟩,⟨(R u6 Z1073 6),Z3909,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),Z2358⟩,⟨⟨Z609,Z3425,Z609,Z609⟩,⟨(R u57 Z1234 57),Z3986,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1846,(R u57 Z2497 57)⟩,⟨⟨(R Z760 u32 32),Z3589,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨Z1389,Z4066,Z1389,Z1389⟩,(R u71 Z1991 71),Z2712⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2840,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z976 u52 52),Z3805,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1550,Z2264⟩,⟨⟨(R Z498 u43 43),(R u128 Z3301 128),(R Z498 u43 43),(R Z498 u43 43)⟩,⟨Z1110,Z3931,Z1110,Z1110⟩,Z1720,Z2380⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1274,Z4008,Z1274,Z1274⟩,Z1879,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3633,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u96 Z1414 96),(R Z4087 u60 60),(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2023,(R Z2748 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3644,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u96 Z1419 96),Z4105,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2038⟩,⟨⟨(R u71 Z312 71),(R Z2855 u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z989,Z3823,Z989,Z989⟩,(R u96 Z1561 96),Z2275⟩,⟨⟨(R u107 Z507 107),(R u128 Z3307 128),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u7 Z1122 7),Z3936,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,Z2386⟩,⟨⟨(R u6 Z648 6),Z3479,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1283,Z4013,Z1283,Z1283⟩,Z1886,Z2568⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2776,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3684,Z872,Z872⟩,⟨Z1460,Z4133,Z1460,Z1460⟩,(R u57 Z2083 57)⟩,⟨⟨(R u1 Z379 1),(R u128 Z2896 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1017,Z3868,Z1017,Z1017⟩,Z1586,Z2317⟩,⟨⟨(R Z550 u44 44),Z3335,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1158,Z3955,Z1158,Z1158⟩,Z1773,Z2424⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨(R Z1321 u122 122),Z4032,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),(R u51 Z2610 51)⟩⟩,⟨⟨⟨Z161,Z2797,Z161,Z161⟩,⟨(R u51 Z902 51),Z3735,(R u51 Z902 51),(R u51 Z902 51)⟩,⟨Z1491,Z4152,Z1491,Z1491⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z428,Z3158,Z428,Z428⟩,⟨(R Z1053 u69 69),Z3896,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1650 1),Z2340⟩,⟨⟨Z578,Z3385,Z578,Z578⟩,⟨(R u96 Z1204 96),Z3975,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1827,(R u128 Z2469 128)⟩,⟨⟨(R u71 Z723 71),Z3570,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1362,Z4052,Z1362,Z1362⟩,(R u7 Z1965 7),Z2693⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2815,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z951,Z3780,Z951,Z951⟩,(R u96 Z1520 96),(R u107 Z2253 107)⟩,⟨⟨Z463,(R u128 Z3246 128),Z463,Z463⟩,⟨(R u70 Z1086 70),Z3916,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,Z2363⟩,⟨⟨Z618,Z3436,Z618,Z618⟩,⟨(R u121 Z1252 121),Z3993,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1851,(R u57 Z2506 57)⟩,⟨⟨(R u96 Z784 96),Z3598,(R u96 Z784 96),(R u96 Z784 96)⟩,⟨Z1403,Z4073,Z1403,Z1403⟩,(R u71 Z2000 71),(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z840,Z3653,Z840,Z840⟩,⟨Z1428,(R Z4110 u60 60),Z1428,Z1428⟩,Z2048⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2862,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z993,Z3829,Z993,Z993⟩,(R u96 Z1565 96),Z2280⟩,⟨⟨(R u107 Z516 107),(R u128 Z3311 128),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R u7 Z1129 7),Z3940,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2398⟩,⟨⟨Z656,Z3489,Z656,Z656⟩,⟨(R Z1294 u58 58),Z4017,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,Z2577⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2783,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3697,Z878,Z878⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,Z2124⟩,⟨⟨Z391,Z2908,Z391,Z391⟩,⟨(R Z1027 u5 5),Z3876,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u128 (R u96 Z1622 96) 128),(R Z2326 u125 125)⟩,⟨⟨Z554,Z3351,Z554,Z554⟩,⟨Z1176,Z3961,Z1176,Z1176⟩,(R Z1795 u115 115),Z2435⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1333,Z4037,Z1333,Z1333⟩,(R u70 Z1938 70),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩⟩,⟨⟨⟨Z187,Z2803,Z187,Z187⟩,⟨(R u51 Z911 51),Z3749,(R u51 Z911 51),(R u51 Z911 51)⟩,⟨(R Z1505 u32 32),Z4161,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R u107 Z2201 107)⟩,⟨⟨Z437,(R (R Z3183 u58 58) u61 61),Z437,Z437⟩,⟨Z1057,Z3902,Z1057,Z1057⟩,(R u1 Z1659 1),Z2345⟩,⟨⟨Z584,Z3410,Z584,Z584⟩,⟨(R u57 Z1220 57),Z3979,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1832,(R u128 Z2477 128)⟩,⟨⟨(R u71 Z730 71),Z3577,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1372 u123 123),Z4058,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1973 7),(R Z2697 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2820,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z959,Z3786,Z959,Z959⟩,Z1526,(R u107 Z2257 107)⟩,⟨⟨Z471,(R u128 Z3291 128),Z471,Z471⟩,⟨(R u70 Z1095 70),Z3922,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,Z2368⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1260 121),Z3999,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1863,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z798 1),Z3610,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1407 96),Z4078,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2005,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2762,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z854,Z3660,Z854,Z854⟩,⟨(R Z1450 u61 61),Z4115,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2060⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z2884 u52 52) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1000,Z3835,Z1000,Z1000⟩,(R u96 Z1570 96),(R Z2297 u61 61)⟩,⟨⟨Z528,Z3320,Z528,Z528⟩,⟨(R u71 Z1144 71),Z3945,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1744,Z2412⟩,⟨⟨(R u70 Z668 70),Z3501,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1303,Z4023,Z1303,Z1303⟩,Z1905,Z2586⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2787,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z886,Z3706,Z886,Z886⟩,⟨(R Z1478 u125 125),Z4143,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u65 Z405 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z3880,Z1035,Z1035⟩,(R u128 (R u96 Z1629 96) 128),Z2330⟩,⟨⟨Z562,Z3372,Z562,Z562⟩,⟨Z1190,Z3965,Z1190,Z1190⟩,Z1806,Z2450⟩,⟨⟨(R u7 Z703 7),Z3546,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1345 u59 59),Z4043,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1946 70),Z2685⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u51 Z2807 51),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z3759,Z925,Z925⟩,⟨(R u96 Z1511 96),(R Z4165 u60 60),(R u96 Z1511 96),(R u96 Z1511 96)⟩,(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨Z448,Z3211,Z448,Z448⟩,⟨(R u6 Z1067 6),Z3906,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1676 65),Z2354⟩,⟨⟨Z599,Z3417,Z599,Z599⟩,⟨(R u57 Z1229 57),Z3983,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1839,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z743,Z3583,Z743,Z743⟩,⟨Z1377,Z4062,Z1377,Z1377⟩,(R u7 Z1978 7),Z2706⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2834,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z973 u52 52),Z3792,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1546,Z2261⟩,⟨⟨Z477,(R u128 (R u96 Z3297 96) 128),Z477,Z477⟩,⟨(R u70 Z1102 70),Z3926,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1715,Z2377⟩,⟨⟨(R Z632 u69 69),Z3456,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1270,Z4005,Z1270,Z1270⟩,(R Z1875 u5 5),Z2547⟩,⟨⟨(R u1 Z806 1),Z3621,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1411,Z4083,Z1411,Z1411⟩,Z2017,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2767,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z863,Z3666,Z863,Z863⟩,⟨(R Z1454 u61 61),(R Z4120 u60 60),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2070 57)⟩,⟨⟨Z368,(R u128 Z2890 128),Z368,Z368⟩,⟨Z1004,Z3841,Z1004,Z1004⟩,Z1575,(R Z2302 u61 61)⟩,⟨⟨Z539,Z3327,Z539,Z539⟩,⟨(R u71 Z1152 71),Z3949,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u51 Z1749 51),(R u107 Z2419 107)⟩,⟨⟨(R u70 Z676 70),Z3510,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1317 u122 122),Z4028,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1918 6),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z3712,Z895,Z895⟩,⟨Z1486,Z4148,Z1486,Z1486⟩,Z2156⟩,⟨⟨Z421,(R u128 Z3096 128),Z421,Z421⟩,⟨Z1043,Z3884,Z1043,Z1043⟩,Z1640,Z2335⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨Z1196,Z3971,Z1196,Z1196⟩,(R Z1822 u52 52),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z714 71),Z3564,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1350,Z4047,Z1350,Z1350⟩,(R u70 Z1951 70),Z2689⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u51 Z2811 51),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z947 u115 115),Z3763,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1516,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨Z454,(R (R (R Z3234 u59 59) u61 61) u64 64),Z454,Z454⟩,⟨(R u6 Z1074 6),Z3910,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1687 u105 105),Z2359⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨(R u57 Z1235 57),Z3987,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1847,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z763 u32 32),Z3591,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R (R Z1398 u32 32) u60 60),Z4068,(R (R Z1398 u32 32) u60 60),(R (R Z1398 u32 32) u60 60)⟩,(R u71 Z1993 71),Z2713⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2846,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z977 u52 52),Z3806,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1552,Z2265⟩,⟨⟨(R Z500 u43 43),(R u128 Z3302 128),(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u7 Z1113 7),Z3932,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2381⟩,⟨⟨(R u6 Z641 6),Z3470,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1275,(R Z4009 u60 60),Z1275,Z1275⟩,Z1880,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3635,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1415,Z4088,Z1415,Z1415⟩,Z2025,(R Z2750 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462266 ok2462266)
