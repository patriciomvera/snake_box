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
private def s2462266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490073) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 16912621692) (lf 26940786663461) (lf 26940786663461)) (lf 17248542897) (lf 59930162520101)) (node (node (lf 1302673) (lf 3293509) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 13422510152) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769480) (lf 68727060930661)) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 846777897163456660) (lf 62128917192781) (lf 1657386792662171728)) (node (node (lf 53328528777241) (lf 16912523388) (lf 53328528777241) (lf 53328528777241)) (lf 104466155389082) (lf 105180088500219139439820828) (lf 141304359002361))) (node (node (node (lf 1122437) (lf 3195173) (lf 1122437) (lf 1122437)) (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1153024871049330848) (lf 6644359207)) (node (node (lf 1319057) (lf 3342667) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 15033172058) (lf 16040452263) (lf 16040452263)) (lf 6241755211) (lf 139104127639757)) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 8855378520966094717072) (lf 132507057660081)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 15101321423) (lf 141303956250849))) (node (node (node (lf 79791760533807327459983364) (lf 3522861) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129204361715875) (lf 109963242962996) (lf 129204361715875) (lf 129204361715875)) (lf 55531042086981) (lf 136904835670185)) (node (node (lf 46732801155093) (lf 3277149) (lf 46732801155093) (lf 46732801155093)) (node (lf 8855234388183685070992) (lf 138553766936676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832738501) (lf 69826572574827)) (node (node (lf 10805813397) (lf 1106053) (lf 10805813397) (lf 10805813397)) (lf 16711622839) (lf 16711950553) (lf 140754200232120)) (node (node (lf 88255274414894044026257412) (lf 2031751) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 69823216705583) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 1679505) (lf 3211577) (lf 1679505) (lf 1679505)) (node (lf 7315365933) (lf 128655075131446) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 131407546245291)) (node (node (lf 12282224791) (lf 3408231) (lf 12282224791) (lf 12282224791)) (lf 29140480991253) (lf 14027448519) (lf 132507192090831)) (node (node (lf 6375858207) (lf 13422862408) (lf 6375858207) (lf 6375858207)) (lf 34638710399019) (lf 1810525) (lf 2089087)) (node (node (lf 30239724216359) (lf 13422960712) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309487) (lf 8302034753247350751392) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3244315) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 98966247473176) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 17248526521) (lf 1603336999258325028)) (node (node (lf 1433735) (lf 3227975) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 131954818023496) (lf 7449468971) (lf 7449468971)) (lf 58829040083011) (lf 68727060930605)) (node (node (lf 7969822190145161576584) (lf 3506545) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772698647) (lf 101553901350691461298487312) (lf 1657386792661942320)) (node (node (lf 123705863954585) (lf 1187847) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860085) (lf 123160135041180) (lf 141304358969585))) (node (node (node (lf 1105927) (lf 3260711) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 196819158614054)) (node (node (lf 3422724115) (lf 3244369) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688749) (lf 2031706) (lf 62125695688749) (lf 62125695688749)) (lf 7315529805) (lf 132507057823917)) (node (node (lf 6241361947) (lf 3506557) (lf 6241361947) (lf 6241361947)) (lf 31339772813353) (lf 186923151433748) (lf 9445818464107210014896)) (node (node (lf 11476983971) (lf 1106004) (lf 11476983971) (lf 11476983971)) (lf 12685058221) (lf 140202833862815) (lf 9482770506747171700960))) (node (node (node (lf 7379382255801213173892) (lf 3375413) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053937981860438178) (lf 125356405981236) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 1117024664621220008)) (node (node (lf 99516339658901) (lf 3408225) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 138554169589866) (lf 3557187603) (lf 3557187603)) (lf 1695823) (lf 7584211023)) (node (node (lf 14832345237) (lf 1187973) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 16711884953) (lf 2072701)) (node (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (lf 11732412989545260630046) (lf 123710025212113) (lf 3383707))) (node (node (node (lf 1417373) (lf 3522875) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 139650191573046) (lf 12684992683) (lf 12684992683)) (lf 1477220814650114056) (lf 129758144315562)) (node (node (lf 13745439023113) (lf 3539303) (lf 13745439023113) (lf 13745439023113)) (lf 33538661720085) (lf 14966972619) (lf 140203773485263)) (node (node (lf 12819112095) (lf 1089626) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 51133398294605) (lf 210015244501054)) (node (node (lf 3691307043) (lf 1187930) (lf 3691307043) (lf 3691307043)) (lf 140200551866527) (lf 9445746396616225063072) (lf 3358995)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 10920724719606218145800) (lf 10201235480) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12416589985) (lf 128108474179749)) (node (node (lf 1695919) (lf 3424585) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 737364) (lf 11879702699) (lf 11879702699)) (lf 12175256455500821782594) (lf 110016824868412175078228012)) (node (node (lf 50031738724379) (lf 3473779) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 123709085573321) (lf 132507192107217)) (node (node (lf 15100813465) (lf 10201653272) (lf 15100813465) (lf 15100813465)) (lf 68723570810909) (lf 53332690034767) (lf 17249067249))) (node (node (node (lf 581639) (lf 3457321) (lf 581639) (lf 581639)) (node (lf 58827831894059) (lf 125355600674856) (lf 58827831894059) (lf 58827831894059)) (lf 42336097181763) (lf 132506789388489)) (node (node (lf 10109040946669330530323) (lf 3424597) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 11216124826914795126800) (lf 128657893703776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 100344827939109294114947140) (lf 139104127590573)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 1405154423445291032) (lf 1827033) (lf 9445818463007429755056)) (node (node (lf 55528088969251) (lf 15033491552) (lf 55528088969251) (lf 55528088969251)) (lf 16980091037) (lf 1843297) (lf 3219847))) (node (node (node (lf 630801) (lf 3506485) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 138550545711156) (lf 3020251173) (lf 3020251173)) (lf 1026932878649892996) (lf 59930565173323)) (node (node (lf 30238247673875) (lf 3514795) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840803) (lf 139654083887216) (lf 3959840803) (lf 3959840803)) (lf 7449747535) (lf 8523735147)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 136901614280873) (lf 136903761928345) (lf 1711436585126035516)) (node (node (lf 125906229502117) (lf 11275477032) (lf 125906229502117) (lf 125906229502117)) (lf 12819325103) (lf 123710025113761) (lf 3178765))) (node (node (node (lf 253969) (lf 3277119) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 123157785346106) (lf 15906250925) (lf 15906250925)) (lf 128107132035271) (lf 68727060930667)) (node (node (lf 18143619751945) (lf 3457387) (lf 18143619751945) (lf 18143619751945)) (lf 11363446580124630417428) (lf 16040845519) (lf 1080995317913600174)) (node (node (lf 14966579355) (lf 15301910628) (lf 14966579355) (lf 14966579355)) (lf 11584834534455804051482) (lf 68725718605853) (lf 141304358887647)) (node (node (lf 100616656707747) (lf 15302008932) (lf 100616656707747) (lf 100616656707747)) (lf 12819341497) (lf 6778806307) (lf 3162391)))) (node (node (node (node (lf 73733) (lf 3244321) (lf 73733) (lf 73733)) (node (lf 101716705222821) (lf 128653061865496) (lf 101716705222821) (lf 101716705222821)) (lf 1153025970829459632) (lf 127558718357668)) (node (node (lf 270353) (lf 3195211) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 16107044948) (lf 11745452199) (lf 11745452199)) (lf 15705145547) (lf 132507057873069)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579666835849238) (lf 132505178579145) (lf 141303419363537)) (node (node (lf 2885984291) (lf 12080701492) (lf 2885984291) (lf 2885984291)) (lf 12685107373) (lf 69825498701855) (lf 17249050873))) (node (node (node (lf 1630343) (lf 3244331) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 128108474212521)) (node (node (lf 46731190509587) (lf 3359067) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686383) (lf 139653010145376) (lf 16174686383) (lf 16174686383)) (lf 15906480331) (lf 9298240007368015970476)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 1826967) (lf 141303956185273)) (node (node (lf 55528894308389) (lf 15704580202) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 53332555735073) (lf 3293443))) (node (node (node (lf 368669) (lf 3424567) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 12214501430) (lf 4094042157) (lf 4094042157)) (lf 12027628456416746422278) (lf 58830516477995)) (node (node (lf 10256632915856606773254) (lf 3457381) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 31339638579237) (lf 6375989319) (lf 69826438324271)) (node (node (lf 4228112411) (lf 12214902838) (lf 4228112411) (lf 4228112411)) (lf 16711622809) (lf 1558297154291458074) (lf 140754468831420)) (node (node (lf 8412526040113757855876) (lf 12215001142) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819292319) (lf 123709890961569) (lf 3293453))) (node (node (node (lf 385055) (lf 3490115) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 16644522042) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769540) (lf 59930565189709)) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366442524836) (lf 62127843434569) (lf 1974385)) (node (node (lf 8191210140627843104918) (lf 16107217008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466222637226) (lf 68725987057741) (lf 140754603065534)) (node (node (lf 819747502366670982) (lf 16107315312) (lf 819747502366670982) (lf 819747502366670982)) (lf 12819308721) (lf 7181459523) (lf 3375385))))) (node (node (node (node (node (lf 286725) (lf 3522841) (lf 286725) (lf 286725)) (node (lf 31338833174565) (lf 17046683665) (lf 31338833174565) (lf 31338833174565)) (lf 17248542881) (lf 59930162274341)) (node (node (lf 1433745) (lf 3342661) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 62129722662989)) (node (node (lf 7969714099905612644488) (lf 3441009) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 62128917192777) (lf 1657386792662171696)) (node (node (lf 10625473221738958618640) (lf 17046683653) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 139103322218701) (lf 141304359002353))) (node (node (node (lf 1220741) (lf 3227941) (lf 1220741) (lf 1220741)) (node (lf 8560118005452542083208) (lf 98967321215016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 4765294659) (lf 7449665575)) (node (node (lf 1450129) (lf 3457357) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 15301640282) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 139104127639725)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 8855446076609906966672) (lf 141303419314385)) (node (node (lf 87650737709102135901454371) (lf 13422362631) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 17114603743) (lf 17249018097))) (node (node (node (lf 79791760605864921497911300) (lf 3178801) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129205167055019) (lf 12080283700) (lf 129205167055019) (lf 129205167055019)) (lf 97926090784102505085681668) (lf 1117024664621449384)) (node (node (lf 46732801187861) (lf 3277151) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 139653278580836) (lf 3691421747) (lf 3691421747)) (lf 15906480325) (lf 62129856929871)) (node (node (lf 12684894365) (lf 139269) (lf 12684894365) (lf 12684894365)) (lf 101717107875993) (lf 15101272217) (lf 136904768684216)) (node (node (lf 99517145063587) (lf 16912449543) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705567) (lf 1585320401457250336) (lf 3482023))) (node (node (node (lf 1286277) (lf 3359035) (lf 1286277) (lf 1286277)) (node (lf 90673421238059478307651620) (lf 131953610063926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 40136939708425) (lf 130857723322570)) (node (node (lf 819742003801809030) (lf 3424615) (lf 819742003801809030) (lf 819742003801809030)) (lf 33538930286629) (lf 14966989007) (lf 132507192090799)) (node (node (lf 86441664369572614550798358) (lf 688133) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399003) (lf 53332555817045) (lf 69826438225983)) (node (node (lf 3154452519) (lf 688145) (lf 3154452519) (lf 3154452519)) (lf 105015911309471) (lf 9445746397716005191840) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 100065759117336) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12685025441) (lf 13134568224772871192612)) (node (node (lf 1695879) (lf 3342663) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 16644636744) (lf 4228243495) (lf 4228243495)) (lf 58829979623499) (lf 68726792429645)) (node (node (lf 7969822190145161560200) (lf 3359091) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307680295) (lf 114912858317001) (lf 1657386792527724592)) (node (node (lf 15100813471) (lf 1105937) (lf 15100813471) (lf 15100813471)) (lf 68723570860077) (lf 138553499295900) (lf 141304358969569))) (node (node (node (lf 73735) (lf 3375401) (lf 73735) (lf 73735)) (node (lf 25841543503907) (lf 11274977320) (lf 25841543503907) (lf 25841543503907)) (lf 6644392003) (lf 196819963920422)) (node (node (lf 1812127763) (lf 3342673) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 16912449626) (lf 62125695688745) (lf 62125695688745)) (lf 6241755205) (lf 139104396091597)) (node (node (lf 2214830101) (lf 3539325) (lf 2214830101) (lf 2214830101)) (lf 31339772813337) (lf 186922681532436) (lf 8892402629997261095088)) (node (node (lf 93469629776035) (lf 737287) (lf 93469629776035) (lf 93469629776035)) (lf 12685058205) (lf 17114587343) (lf 3162371))) (node (node (node (lf 7379454313395251101828) (lf 3391797) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 112163609419908) (lf 1925227)) (node (node (lf 85772108734596) (lf 3440993) (lf 85772108734596) (lf 85772108734596)) (node (lf 3959873587) (lf 139653681234026) (lf 3959873587) (lf 3959873587)) (lf 5436465227) (lf 7584210991)) (node (node (lf 14832607389) (lf 10200743941) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 136904298930377) (lf 208915598770268)) (node (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070832541742) (lf 141302345490653) (lf 3178761))) (node (node (node (lf 1679517) (lf 3178813) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 109963645616186) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154248) (lf 130857655943338)) (node (node (lf 18143619768329) (lf 3359083) (lf 18143619768329) (lf 18143619768329)) (lf 93089501971846011145191444) (lf 16040714443) (lf 140203773485231)) (node (node (lf 14966595743) (lf 15033171973) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 68725718605909) (lf 1720444884026638398)) (node (node (lf 3691372583) (lf 15033171985) (lf 3691372583) (lf 3691372583)) (lf 140200551833775) (lf 827491) (lf 3522835)))) (node (node (node (node (lf 1335431) (lf 3490079) (lf 1335431) (lf 1335431)) (node (lf 10920724719606218129416) (lf 10201284632) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 17248493729) (lf 130307497435301)) (node (node (lf 927837191354318982) (lf 3457353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 15033172052) (lf 11879702695) (lf 11879702695)) (lf 12175328513094859710530) (lf 132507057873125)) (node (node (lf 50031738740763) (lf 3506547) (lf 50031738740763) (lf 50031738740763)) (lf 11437260579666835947558) (lf 132505178595529) (lf 132507192107185)) (node (node (lf 8264866511433774596240) (lf 11274616839) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11658617006051033448476) (lf 69825498701915) (lf 17249067233))) (node (node (node (lf 1122439) (lf 3506473) (lf 1122439) (lf 1122439)) (node (lf 58827831861283) (lf 128654135607336) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 132506789388457)) (node (node (lf 1220629) (lf 3473749) (lf 1220629) (lf 1220629)) (node (lf 11216124826914660876304) (lf 131956428636256) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14027432139) (lf 9298240007368016167116)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 1405154423445192728) (lf 1777815) (lf 811059)) (node (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 53332690051153) (lf 3227907))) (node (node (node (lf 237573) (lf 3522869) (lf 237573) (lf 237573)) (node (lf 4094009387) (lf 139650057355316) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 59930565173291)) (node (node (lf 30238650343447) (lf 3375461) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 16913465468) (lf 3959840787) (lf 3959840787)) (lf 5302214727) (lf 7449960527)) (node (node (lf 4228128799) (lf 12080021509) (lf 4228128799) (lf 4228128799)) (lf 136901614280857) (lf 52233044189259) (lf 141304224653533)) (node (node (lf 6641602578041397330052) (lf 12080021521) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325087) (lf 141302345490593) (lf 3195149))) (node (node (node (lf 385041) (lf 3326271) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 125356808634426) (lf 12684992677) (lf 12684992677)) (lf 119311039013061) (lf 62129722712141)) (node (node (lf 31338296188949) (lf 3506539) (lf 31338296188949) (lf 31338296188949)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 9372026984762365821102)) (node (node (lf 12819095703) (lf 15704342533) (lf 12819095703) (lf 12819095703)) (lf 11584825526706189451290) (lf 53332555767885) (lf 141304358887615)) (node (node (lf 100617059377319) (lf 15704342545) (lf 100617059377319) (lf 100617059377319)) (lf 12819341489) (lf 876643) (lf 3211543)))) (node (node (node (node (lf 172037) (lf 3277089) (lf 172037) (lf 172037)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 1153025970829459616) (lf 129757741613220)) (node (node (lf 401425) (lf 3244363) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 2031700) (lf 12819226795) (lf 12819226795)) (lf 1679437) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579116744491030) (lf 132506252353741) (lf 132507191877809)) (node (node (lf 3422855203) (lf 12214255623) (lf 3422855203) (lf 3422855203)) (lf 12685107357) (lf 69825364451407) (lf 141304224686305))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 139649252048936) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 136905372803273)) (node (node (lf 46732801122323) (lf 3391835) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686313) (lf 128658162139236) (lf 11879686313) (lf 11879686313)) (lf 14027432133) (lf 9298226494919463764140)) (node (node (lf 10537361557) (lf 57349) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 14966907031) (lf 136904835801273)) (node (node (lf 55528894341157) (lf 16107044871) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148527) (lf 1585320401457348688) (lf 3326211))) (node (node (node (lf 9887797121271134814212) (lf 3473719) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315267629) (lf 12214550582) (lf 7315267629) (lf 7315267629)) (lf 13893181639) (lf 13355938164705535475786)) (node (node (lf 100615985504407) (lf 3506533) (lf 100615985504407) (lf 100615985504407)) (lf 31339638579221) (lf 7449731143) (lf 8523735119)) (node (node (lf 6375596059) (lf 12482723845) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 12765570287955624935450) (lf 140754468700348)) (node (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 17114325175) (lf 123709890896033) (lf 3326221))) (node (node (node (lf 647199) (lf 3178821) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 138550948364346) (lf 1433647) (lf 1433647)) (lf 7969930299079227113608) (lf 59930565189677)) (node (node (lf 10330428900450345598984) (lf 3342701) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103366442524820) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 1318945) (lf 2031621) (lf 1318945) (lf 1318945)) (lf 104466222637210) (lf 68725987057693) (lf 140754602934462)) (node (node (lf 819750800968704134) (lf 2031633) (lf 819750800968704134) (lf 819750800968704134)) (lf 12819308705) (lf 7181459491) (lf 3408153))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 548869) (lf 548869)) (node (lf 31339370061861) (lf 17046839422) (lf 31339370061861) (lf 31339370061861)) (lf 12685090993) (lf 1603340847750594628)) (node (node (lf 1695889) (lf 3162439) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 62129722662957)) (node (node (lf 7969822190145161576596) (lf 3457393) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638441930791) (lf 101553310987325458780586000) (lf 13577312605488510795824)) (node (node (lf 10625756950164884652048) (lf 17046741118) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504365) (lf 139103322218653) (lf 141304359002337))) (node (node (node (lf 1351813) (lf 3309861) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123400) (lf 100066832859176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 196819964149830)) (node (node (lf 1712273) (lf 3178833) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 15704342618) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 139104396091621)) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (lf 104465886920854) (lf 186923151433796) (lf 132506789224625)) (node (node (lf 11208532131) (lf 13422878792) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 15101321375) (lf 17249018081))) (node (node (node (lf 110512261243017) (lf 3211569) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167022243) (lf 12080332852) (lf 129205167022243) (lf 129205167022243)) (lf 97926681079912863791333380) (lf 1080992018976014504)) (node (node (lf 83417800140907063963435012) (lf 3318163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3959857203) (lf 131957099724906) (lf 3959857203) (lf 3959857203)) (lf 15906611405) (lf 62129856929839)) (node (node (lf 14832378013) (lf 1187845) (lf 14832378013) (lf 14832378013)) (lf 136901614297257) (lf 16711885001) (lf 1153058409375531192)) (node (node (lf 125905424130211) (lf 16912539772) (lf 125905424130211) (lf 125905424130211)) (lf 69823216672815) (lf 1585320401323032608) (lf 3514795))) (node (node (node (lf 1417349) (lf 3391803) (lf 1417349) (lf 1417349)) (node (lf 11879686315) (lf 16644489270) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154308) (lf 130857723322538)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 33538930286613) (lf 16040730831) (lf 140203907735759)) (node (node (lf 10805829787) (lf 1089620) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 68725987057755) (lf 210015244632158)) (node (node (lf 3691323431) (lf 1187924) (lf 3691323431) (lf 3691323431)) (lf 140200551866551) (lf 9445746397716005126304) (lf 3293455)))) (node (node (node (node (lf 548899) (lf 3440925) (lf 548899) (lf 548899)) (node (lf 10920688686960707141640) (lf 102264782405656) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 17248526513) (lf 1603340847750348836)) (node (node (lf 1433759) (lf 3375433) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 58829979639883) (lf 68726792429613)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 34638307680279) (lf 123709085573325) (lf 132507192107241)) (node (node (lf 10805813401) (lf 1187975) (lf 10805813401) (lf 10805813401)) (lf 68723570860061) (lf 138553297830044) (lf 17249067257))) (node (node (node (lf 188423) (lf 3408169) (lf 188423) (lf 188423)) (node (lf 32438613270563) (lf 11275026472) (lf 32438613270563) (lf 32438613270563)) (lf 11880144576919061954627) (lf 1612349146315407398)) (node (node (lf 3422740499) (lf 3375445) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672361) (lf 17046683738) (lf 62125695672361) (lf 62125695672361)) (lf 7315497029) (lf 139104396091565)) (node (node (lf 4093911069) (lf 3359103) (lf 4093911069) (lf 4093911069)) (lf 31339772715033) (lf 1531274456545656852) (lf 9445818464107209818288)) (node (node (lf 1351717) (lf 1106010) (lf 1351717) (lf 1351717)) (lf 16980091061) (lf 17114587295) (lf 3187075))) (node (node (node (lf 237585) (lf 3424565) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 131953475846196) (lf 1417261) (lf 1417261)) (lf 125357748953220) (lf 61030211084363)) (node (node (lf 98966516703364) (lf 3473761) (lf 98966516703364) (lf 98966516703364)) (node (lf 3691405347) (lf 16644964464) (lf 3691405347) (lf 3691405347)) (lf 5436465223) (lf 69826572574799)) (node (node (lf 1302559) (lf 10201636888) (lf 1302559) (lf 1302559)) (lf 16711622837) (lf 123709622395033) (lf 208915598770236)) (node (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 11732696719070832476190) (lf 123710025212065) (lf 3211529))) (node (node (node (lf 1679533) (lf 3277117) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 12482936890) (lf 11879686309) (lf 11879686309)) (lf 1477224663142137864) (lf 1941613)) (node (node (lf 31338296188951) (lf 3391851) (lf 31338296188951) (lf 31338296188951)) (lf 11363464596172608782372) (lf 14966972615) (lf 1144046262788374734)) (node (node (lf 10671579287) (lf 15033475168) (lf 10671579287) (lf 10671579287)) (lf 32439015923739) (lf 51133398294557) (lf 1720444884026638398)) (node (node (lf 88858040197222780681601030) (lf 15033573472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551833759) (lf 7181475939) (lf 3195157)))) (node (node (node (node (lf 10872733828) (lf 3178785) (lf 10872733828) (lf 10872733828)) (node (lf 128104984289447) (lf 123155503644696) (lf 128104984289447) (lf 128104984289447)) (lf 17248428193) (lf 129757943210180)) (node (node (lf 1187857) (lf 3490121) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 15301640276) (lf 12819243183) (lf 12819243183)) (lf 12175328519692063694914) (lf 139104396091627)) (node (node (lf 50031738707987) (lf 3539315) (lf 50031738707987) (lf 50031738707987)) (lf 11437260579666835947542) (lf 132506252353743) (lf 132507192074449)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 11658900734477227884572) (lf 53332690034719) (lf 141304224751857))) (node (node (node (lf 1237127) (lf 3522857) (lf 1237127) (lf 1237127)) (node (lf 10994520702001000833058) (lf 131952670539816) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 136904835899593)) (node (node (lf 29138736029715) (lf 3490133) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879702697) (lf 16644833376) (lf 11879702697) (lf 11879702697)) (lf 13758980293) (lf 9298240007368016167084)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 12416639157) (lf 14967054487) (lf 24831082546)) (node (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 139100905971869) (lf 53332690051105) (lf 3252619))) (node (node (node (lf 368645) (lf 3359031) (lf 368645) (lf 368645)) (node (lf 7315234859) (lf 102266795671606) (lf 7315234859) (lf 7315234859)) (lf 4899528771) (lf 61030076801099)) (node (node (lf 10256524826167014998022) (lf 3391845) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 17047683198) (lf 1482805) (lf 1482805)) (lf 6375989323) (lf 7449960495)) (node (node (lf 6375612447) (lf 12080685108) (lf 6375612447) (lf 6375612447)) (lf 12416524441) (lf 52233044189211) (lf 139104127525053)) (node (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17114325179) (lf 123709890961617) (lf 3244301))) (node (node (node (lf 647185) (lf 3350935) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 62129722712109)) (node (node (lf 31338296188937) (lf 3178861) (lf 31338296188937) (lf 31338296188937)) (lf 11363464596172608667668) (lf 1712209) (lf 1144046262788145326)) (node (node (lf 14966579351) (lf 15704563818) (lf 14966579351) (lf 14966579351)) (lf 11584834533905444192282) (lf 68725987057749) (lf 141304358756543)) (node (node (lf 100617059360931) (lf 15704662122) (lf 100617059360931) (lf 100617059360931)) (lf 12819341473) (lf 811075) (lf 3227927)))) (node (node (node (node (lf 303109) (lf 3457315) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 16644243480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1153025970829394080) (lf 1062977070777794724)) (node (node (lf 663569) (lf 3260747) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 16912449620) (lf 16040452267) (lf 16040452267)) (lf 5436448843) (lf 130307900350669)) (node (node (lf 10604478619) (lf 3219847) (lf 10604478619) (lf 10604478619)) (lf 104465954168998) (lf 132506252353737) (lf 132507057856689)) (node (node (lf 6644080675) (lf 12214919222) (lf 6644080675) (lf 6644080675)) (lf 16980091067) (lf 69825364451359) (lf 17249050865))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 100067638165556) (lf 129205167038635) (lf 129205167038635)) (lf 55530505183301) (lf 136905372803241)) (node (node (lf 29139004497941) (lf 3440987) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686381) (lf 131956697071716) (lf 16174686381) (lf 16174686381)) (lf 14832771277) (lf 1957999)) (node (node (lf 12684861595) (lf 1105925) (lf 12684861595) (lf 12684861595)) (lf 12416639145) (lf 122060287819926) (lf 140754200363224)) (node (node (lf 88253503491431971867082756) (lf 16107233392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 34638576148511) (lf 12986944728738600452128) (lf 3350935))) (node (node (node (lf 1286289) (lf 3522871) (lf 1286289) (lf 1286289)) (node (lf 4094009381) (lf 123157516910646) (lf 4094009381) (lf 4094009381)) (lf 113263121064070) (lf 13355938164705535475754)) (node (node (lf 10671562903) (lf 3539301) (lf 10671562903) (lf 10671562903)) (lf 33538661834789) (lf 7449862223) (lf 8523735087)) (node (node (lf 4228112407) (lf 12483338298) (lf 4228112407) (lf 4228112407)) (lf 9150418326558640242840) (lf 1558296054712582170) (lf 139104060407996)) (node (node (lf 30239321546787) (lf 12483436602) (lf 30239321546787) (lf 30239321546787)) (lf 17114325167) (lf 123709622460577) (lf 3162383))) (node (node (node (lf 647215) (lf 3195205) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 139650460008506) (lf 3288719403) (lf 3288719403)) (lf 8560226109437932765320) (lf 68726792478797)) (node (node (lf 10330428900450345582600) (lf 3285391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101167217803412) (lf 53331750395977) (lf 62129856946225)) (node (node (lf 53328528793629) (lf 2031749) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844155546) (lf 68725718556749) (lf 1153061708313116862)) (node (node (lf 819750800901554310) (lf 2031761) (lf 819750800901554310) (lf 819750800901554310)) (lf 17248542905) (lf 1876069) (lf 3424537))))) (node (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 92369177608216) (lf 26940786647049) (lf 26940786647049)) (lf 12685090977) (lf 1603340847750594596)) (node (node (lf 1302663) (lf 3211591) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 128656283091016) (lf 4228243499) (lf 4228243499)) (lf 50032947060803) (lf 68727060930637)) (node (node (lf 7969822186296669536392) (lf 3482023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638441930775) (lf 101553901283135817486237712) (lf 13577312605488510795824)) (node (node (lf 10805829785) (lf 139271) (lf 10805829785) (lf 10805829785)) (lf 33539064504349) (lf 138553499295948) (lf 17249067261))) (node (node (node (lf 1613957) (lf 3227943) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034107016) (lf 102265856147496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644342851) (lf 196819964149798)) (node (node (lf 1812111379) (lf 3211601) (lf 1812111379) (lf 1812111379)) (node (lf 26941189365801) (lf 16107044954) (lf 26941189365801) (lf 26941189365801)) (lf 6241787981) (lf 132507057823949)) (node (node (lf 4093878299) (lf 3473789) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 1531274456545656852) (lf 9445818464107210014928)) (node (node (lf 11476967587) (lf 688135) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 140202833862863) (lf 17248952545))) (node (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 837765199746654370) (lf 123157382692916) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926681115943859833552900) (lf 1117020815994978472)) (node (node (lf 83418980732527781374738436) (lf 3375457) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3557187619) (lf 16644915306) (lf 3557187619) (lf 3557187619)) (lf 8707854109071898132676) (lf 8523751535)) (node (node (lf 12684861589) (lf 1089553) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 14564270233) (lf 1153058409375531192)) (node (node (lf 99517413499043) (lf 17046683655) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672799) (lf 123710025212121) (lf 3547567))) (node (node (node (lf 1679493) (lf 3440955) (lf 1679493) (lf 1679493)) (node (lf 11611234469) (lf 138550679928886) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 3506535) (lf 18143619768341) (lf 18143619768341)) (lf 31339638464533) (lf 13893198023) (lf 140203907735727)) (node (node (lf 10805829783) (lf 737285) (lf 10805829783) (lf 10805829783)) (lf 33539064422427) (lf 53332555816989) (lf 210015244632126)) (node (node (lf 3154436131) (lf 737297) (lf 3154436131) (lf 3154436131)) (lf 140200551866543) (lf 9445746397715736690848) (lf 3326223)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490077) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724715757726105608) (lf 109961363914776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17248526497) (lf 130307766132901)) (node (node (lf 1695903) (lf 3408201) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 139651399532616) (lf 7449600047) (lf 7449600047)) (lf 58829979607107) (lf 110016382146554406048989228)) (node (node (lf 50029725442067) (lf 3424627) (lf 50029725442067) (lf 50029725442067)) (lf 30239992635415) (lf 132505178595533) (lf 141303419363565)) (node (node (lf 15100813469) (lf 10200743943) (lf 15100813469) (lf 15100813469)) (lf 68723570810925) (lf 1826911) (lf 141304358904033))) (node (node (node (lf 319495) (lf 3424553) (lf 319495) (lf 319495)) (node (lf 58827831877675) (lf 123156577386536) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 136905372803301)) (node (node (lf 3422773267) (lf 3391829) (lf 3422773267) (lf 3422773267)) (node (lf 11215841098488869093392) (lf 125359358771296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315628109) (lf 139104127590605)) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (lf 31339638497305) (lf 1531274456545656852) (lf 9445818464106941382832)) (node (node (lf 29139809902627) (lf 15033171975) (lf 29139809902627) (lf 29139809902627)) (lf 16980091053) (lf 1144037465621381278) (lf 3195139))) (node (node (node (lf 368657) (lf 3473717) (lf 368657) (lf 368657)) (node (lf 3288703019) (lf 16644472884) (lf 3288703019) (lf 3288703019)) (lf 125358017388676) (lf 61030211084331)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 138554572243056) (lf 3691405331) (lf 3691405331)) (lf 6376005711) (lf 69826572574767)) (node (node (lf 2214846491) (lf 11274616837) (lf 2214846491) (lf 2214846491)) (lf 101716973658265) (lf 136904298930329) (lf 208915598639164)) (node (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 12819325111) (lf 141302345490641) (lf 3227913))) (node (node (node (lf 918828892453732484) (lf 3309885) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 12482986042) (lf 12685025453) (lf 12685025453)) (lf 128106595147973) (lf 62129722712165)) (node (node (lf 31337759301641) (lf 3441003) (lf 31337759301641) (lf 31337759301641)) (lf 11363464596172608782356) (lf 16040714439) (lf 1144046262788374702)) (node (node (lf 12819095707) (lf 15301640197) (lf 12819095707) (lf 12819095707)) (lf 11584834534455804051498) (lf 68725718605901) (lf 1720444884026638398)) (node (node (lf 96218610196643) (lf 15301640209) (lf 96218610196643) (lf 96218610196643)) (lf 9371806279240076607646) (lf 6778806339) (lf 3277077)))) (node (node (node (node (lf 1089541) (lf 3211553) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 125354526933016) (lf 128105521160359) (lf 128105521160359)) (lf 855787295642878112) (lf 129757943210148)) (node (node (lf 139273) (lf 3162443) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 15704342612) (lf 16040468655) (lf 16040468655)) (lf 13826097355) (lf 132507057873101)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11437233557518980268054) (lf 123709085556937) (lf 132507192074417)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 12685107381) (lf 69825498701903) (lf 141304224751841))) (node (node (node (lf 1368199) (lf 3195179) (lf 1368199) (lf 1368199)) (node (lf 10994736874783114616866) (lf 16644374568) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412128323) (lf 136904835899561)) (node (node (lf 46730922074131) (lf 3539285) (lf 46730922074131) (lf 46730922074131)) (node (lf 132503030849705) (lf 138553498501216) (lf 132503030849705) (lf 132503030849705)) (lf 14832738507) (lf 8855504637150434525356)) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974313) (lf 14564253847) (lf 141303956185305)) (node (node (lf 55528357437477) (lf 15704342535) (lf 55528357437477) (lf 55528357437477)) (lf 9298010295745849426076) (lf 53332689952801) (lf 3285391))) (node (node (node (lf 630789) (lf 3408183) (lf 630789) (lf 630789)) (node (lf 3288703013) (lf 109963377180726) (lf 3288703013) (lf 3288703013)) (lf 5302198343) (lf 61030076801067)) (node (node (lf 10256632912558071889926) (lf 3424613) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538930286643) (lf 139654889193596) (lf 33538930286643) (lf 33538930286643)) (lf 7449731147) (lf 69826438324303)) (node (node (lf 2080595991) (lf 12214255621) (lf 2080595991) (lf 2080595991)) (lf 16711622825) (lf 1558297154291458122) (lf 140754468831452)) (node (node (lf 8412526040113556504708) (lf 12214255633) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819292335) (lf 141302345474265) (lf 3260685))) (node (node (node (lf 647175) (lf 3547567) (lf 647175) (lf 647175)) (node (lf 15906349229) (lf 131953878499386) (lf 15906349229) (lf 15906349229)) (lf 128107668906181) (lf 68726792478821)) (node (node (lf 10330428900450345598996) (lf 3195245) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103915996881045) (lf 53331750412361) (lf 1144045712696787118)) (node (node (lf 14966841503) (lf 16107044869) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 53332555767837) (lf 140754603065566)) (node (node (lf 783718705347707014) (lf 16107044881) (lf 783718705347707014) (lf 783718705347707014)) (lf 17248542909) (lf 811043) (lf 3277079)))) (node (node (node (node (lf 565253) (lf 3178789) (lf 565253) (lf 565253)) (node (lf 8560118009301034123428) (lf 138548666662936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1153025970560958624) (lf 7449894983)) (node (node (lf 1187977) (lf 3293515) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 17046683732) (lf 12819226791) (lf 12819226791)) (lf 5167996997) (lf 130307900350637)) (node (node (lf 12483526811) (lf 3375485) (lf 12483526811) (lf 12483526811)) (lf 104465954168982) (lf 8265082710607389065360) (lf 141303419347153)) (node (node (lf 3422871587) (lf 12482723847) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 12913153249393756454942) (lf 17249050849))) (node (node (node (lf 79790579942186610048679940) (lf 3457325) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 55531042054213) (lf 132506789159081)) (node (node (lf 46731190542357) (lf 3490139) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686377) (lf 16644866148) (lf 16174686377) (lf 16174686377)) (lf 15906513101) (lf 7584211051)) (node (node (lf 14832345243) (lf 1089543) (lf 14832345243) (lf 14832345243)) (lf 12416639129) (lf 15101272265) (lf 140754200363192)) (node (node (lf 88255274378863047984037892) (lf 2031623) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705591) (lf 1585320401457348640) (lf 3416479))) (node (node (node (lf 1417361) (lf 3178809) (lf 1417361) (lf 1417361)) (node (lf 7315234853) (lf 125356540198966) (lf 7315234853) (lf 7315234853)) (lf 1646665) (lf 13355938164155175485482)) (node (node (lf 12282175639) (lf 3359079) (lf 12282175639) (lf 12282175639)) (lf 33538661834773) (lf 14027448523) (lf 140203907735787)) (node (node (lf 6375596055) (lf 13422362629) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 1558297154224209946) (lf 1153060608667254972)) (node (node (lf 2751782947) (lf 13422362641) (lf 2751782947) (lf 2751782947)) (lf 17114325151) (lf 9445746397716005191888) (lf 3211535))) (node (node (node (lf 9961593105864873607174) (lf 3227973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 13422461000) (lf 3288719399) (lf 3288719399)) (lf 8560262138234951729288) (lf 68726792478765)) (node (node (lf 119307817394327) (lf 3375473) (lf 119307817394327) (lf 119307817394327)) (lf 103366241058964) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 53328528793625) (lf 16912449541) (lf 53328528793625) (lf 53328528793625)) (lf 103366643761306) (lf 68725718556701) (lf 140203706269886)) (node (node (lf 1384489) (lf 16912449553) (lf 1384489) (lf 1384489)) (lf 12819243169) (lf 59930162520133) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p2462266 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc5eb89830f1a25ea400c8d110012f5e00f801b12f61e943cc87a312d625fc4bb89630aea14bc45688af11621f243df87c1125a232449287670b8a1bec3a54b4d803e006c00c80fd169a1fea5eac63b0e79201648d880497a71b1c3b34bd18c7a07944a74bcf8c822dca5e6c3830eb52f2e48e880697931a045994bc78c7a25da5e2c39d06f52f0e3e4892d17831b1c3b24bbf875a0cd420d4bbd857e107a5ddc3a306f52ee6107894e976f24b43e488ff0e052ed619d831e97671f0c4184ba58e6a11c6424892f12150156358806e800701541dc80cf12f6000c4ab8341063d000e00180ed02ae033c1868470973f0d5c39f4b918f461d94366897688e30ee408680531286007400d8001127611c44c183bf078a256c08b8805100e1eb43d888150fbe061403f86db0b2e2b9c4a982f110922dd63e4892d0ec911c60bd893d08e21e344b58b9f02f60d5c20f82bf12ee1cfc320863712be25bc2f58b908fef248c49042098a821e9439e405592f6000c0768157021a033c029800112762dd44ab80d90fe21fcc3fa87ad0f621ed440a8843100e1f8408b81190fee253c07280551286007400d80191756260c5d2896b0b262ec44a982c505e2212442587c90f7e24b4416876f04121b1c36e82b097630d0449e8017168e2dec14f81f7034a2ebe17c82fd0756032a5d2c01d003600642a08ba512a60b141788bad90961efc416820e974b007400c833b0e822e941078b1d12592eae1a08ba387b60c7a238c5410f16168c2f3853d09c21cf4238845c8fef014c4a1801d003624ec5d18983030a164c5d58953058a0bc442487c9125a1dbc36d87f6975724f400b8b47175307c400a4ba7803e006c2954ba58f421d9c363897697470d140bd878d07b60c8c20f82150e7d2dd65ba8b9f973e253a5d0c34d0e7d2e7e00f801d00360064107882d169b1efc4578b4c972f151439e4b8b95d621225bacb8b12d60d5c5cb8983173e1ccc16182cb12a6256c1cb82f916ea073c320863d12de257c5c88976973f2e2c4b5801f00360c4c42a88590f921f044b188ad126614bc2da8768972f2e5c16182cb12a6256c5cec3d515cd2e5e00f801b062621543e48963115a14aa5c5c17b127a007c00e8541172e260c5c587330586254c5b986370c7a25bc4bb86090d8e2e6e46a862717331efc4704b8b803a006c18988550f922124178895317162dca5cbc5410f16168c2f3853d09c21cf4320845c96f70cd418f4829857e10823fbc6dd00fd1ede3e388528a4f0d5c15f8224861f16b4373809285d70ebc037400385d6253c0ed80ed02ae033c02989430006000449d830f12ae03643f887f30fee1eb43d887b7102a201c414811703da0a2c5bd895312f60d145ac8323109221443e487c5125a22d40c283db0a4e1da44c14b7b866e0c82187c2eb129e0c3c188897b16f62e2e31b896f0bd62e2a5cac52b17271f1445a4b91803e007400c8503171f11b444787bf11aa18225c6c7990e812e2e00f801d0c122e264698b878f92242c39a4b858c122e0e2958b8191b2241c4594b7f85e22df645a88d110a12dee1ab8b7496f3223c5bbc923115d2dd600f80190e861cfc2a085450f1a1e8c4b5895f130625dc28186c708da1d9c5b6888c96e70d443a14b71960e213a5b7c6db0ecd2db6497892c96d715943a74b6988ae18925b3c5eb0c112d9628a85e4904f245c4134b638f322d861a0873e96bf1cfc1a682f112a52d765ac895296b70dbc431c7c910c50d9e3c3875685d70d9c0ed80ed02ae033c029801d0032000449d81e512ae03643f987f50f621ed440387e1022e25ec5a3895316b2212c3df882d05d6084a5acc2c516af007400d82f096ab0d043a042eb83b62d1c4a982c5128624ec13f807f16ae0bac3e48b5507720d041914b57854a05ec1c1838912fe0d043cc842096ab0a940bd8863125a0dbc1c1834108421e343d1898312ee1b343b348958f8a22525a9c69b0eb12d4648c8932969f0d34444c7a30e7d20ee48b888886cf055c142883b06ce0db407681e5169d2d262f9873485d7007400d884905d62d244a94b4f92ae076c067801d003625ec5a3895305d621443e288b5003e006c5a6c52b12c5149e00f801b0b6a149c4b14b4b875a10825a4c97b168f0cec1904b458f421cf25a1c78716830eb43ac483b80aa014c0018001022e08d440588fd10752cfe162838905d92cf6161832903ca0bc43148b3b90922ce649788de966f13040374b35887e1822599c5eb0c0d2c6e25b8b1a966309f411a4b2f912e246c43d4b2d8c32185c26186a900dd2cae30c86170986112a590c4ef16412ca6122866a964f17b4337865c964b17b433b865a9647247c475c92f11d52c861518092963f1e243bb4b1d925e20aa58dc4b90ead2c661f483e701252c5e37287830eed2c5650a80c1148d2c4e18986271623216c587c90711c92c360598528961706b430d4b098c0a2c1e3e188d8960b07941894b038f9222b2577c00f03762bba580c3a715d12bfe332866b04ee12e40374afd8fbe2bee02d87d38f621f4a57cc6bf0c4d2bde3d680bb15eb1eac0074af38176030c578c00f15df016c3d5891b0fa12bb648d87aa95d724bc42a4ae98d461a840374ae7872e0dea572c3bf0ecd2b8e21f8a8295c307a40f58adf801e01fc3d7891d0fbd2b763ef807e95b71d2c56cc7c11249) (ReplayFast.packedGroup 6 0x308e6118c278b061abc3ab4c2380aa308a612c18f0b0a178a611c7570eb216141754c218eee1dec1ef8b20983f131403785850d753076260844a983715045574c198a8a15045414c178982113a60ac0a1014a27b42a085e69827017c03080a50d761cc2608c3b10eb5303e197803d01f930362c98aa89817059c0b9841c98131d44603cb87123d144e37285130e5d30161ed877a980715342f34c01875a0bea5ffc5a10bbd2f6e0a284c517b52ff639882970e4d2fe60f78222976b069417c4bb183e20c82449c90711252d762d0893b88b614f2425c66d0c291fc64b9867712dd119e139806e86630d4c3a0400386a61cfa000c97b08ce0004001894b0a922d7a076c1db06410006233897b00020c9c067801f003a006c00c83310f4a1e643c687a312d625fc4c189770fe2255c002895b058a0e24179884b109e1efc3e1888f11b203b45fc47f186522ed44a74331864e2ff2183c74b01af2db448f400192f6119c1938bfd0006000449d830701ae0cc43f8891b10bd0c1e3d189770f1a260c3d2896b0e6e0c9c001894b019e251449e8017060e2ed45ae8bb101db18d40764bfd8006252c5ebc5490e85119e4bd8bfd08cd2c7e36f8b1e88cf000c4a585490e82000c4a5846712a6007400d834706b6255c4a782c305e2212c3df882d17ad2ff65fe897a97f724bc4694bd7803a00645eb4b5d92be012c084817b16ba258a5efcb4d0ec92f5e0f2820e88cf000c4a583530a921d0406787a50f321e8c4b5897f08ce25da5dac637176a25bc18885eb0d8e2e6c5f44bc79672234a5dac63712de2fa45d8c6c711b21d9c3e18934879301fc1e488718fc623f44384003800625ea435c4cf10d520a61a488288fcf0e5c17c47bd80fe1ef43f34b8f87120dc2446c8df125e22323e2c8b70f6e0bd2076cbe912dd000e067800301da1f145af854512be15044b58327003e006439f8bb112a60cbc5c7894e97630c9c39f8b5f0a8a257c4b1854112d6039400f801b00322ed429788af0f7e223c236850312ee18f44a78bb1065a255a5dac5610aea20d44bf4b8f8c7a18dc4bb896f0a062fa45ef846c96bf0c9c3a04b5d803e006c3cc87a312fe25dc2ba8bd68f8b007c00d87a50f321e344b5897f1306258c2ba852f115e1efc4648bfb0b7d000e00180cf17fa2ffc2a0854512d6258c4af8b8f07722e9c45788b50f7e1f144288b5f12ae0d040028bb516ba256a5c7c54512be258c2a0896b1806260c00f801b180214bc45788b50f7e1f144288b5f1756255a5afcb8f0e7e2d7c1a68c04971f223c416801f003a00645c7820f08da253c2818bc6980b0b0c4a94c038a8225ac4b1801f0036300429788ad0f9224b45fd87689803007400d85610aea25fc3ad8383075a0e744a9895b05ea0b1442683710f82219a5ffcbfd003a006c5e88b5512a6255c161896305e221443e288b5174d16e62dc846c97fb033c00f801b0f4a1e643c687a312d625fc4c1897708ce15144b1895f0aea140c29788af0f7e23242dd8bfb8b26259a233c01f003600645fd895f0a06258c2ba852f115e1efc44788c908ce16ec229858f0a792fee00f801d0036258c2ba852f116222d43e087c5124a21443a5868112de18d43a18341069a255c4a982c305e12fe64af850308d92fde19d874297eb1a9c0374835875a1d6a3e3c7c7106920be48c882e97e72db44694bf18db61d925f7c8070e9d2fb65c18b3497d721543e4882b041d2fa600f801d16cd2f9e355873097cb1a9c3984be383b6083a5dcc6ab17b5250e1ed8b7a900f2b6442647b595b222c23d8c6c7061b17ac31240538bd61b1c3134005879e0c7a001c05302ae000449d830d060603643f987b1100e046408b8003019e007c00c897b000a0ee41b18bb512a61ed4193832f129e250c39f87410c8218f42a0895f12ee25ac4b18503174e2de423649438f4a1e643c687a312d625fc4c189770b26159436385bf10631d945b688c68f6b007400d801901fa0bd4187cb910ff5015e3bc830f0ef500164bd805302ae000449d830d060603643f987b1100e046408b87f50f6a1f8444c8003019e007c00d8831064e2ee43a0854112d6258c2b1852f115a22bc3e487bf117224b446480051746260a002c0571286001449d85930aae16f4265807f09261b643b74be1853e024a5ebc52f0a0622c42e287c111952ee64a1893b0f4a1e643c687a312d625fc4c189770b2615942df88c70f9224b43b586cd0d9e01fa5acc8b50e9e1f144944b4d960624b2418c01f0036006407e87fb0ffa1efc3e0884b115e232c5ac8953176a20c43ef854112d6258c2b1852e90630f6c3d28799130625ac4bf85930aca16fa3efc33b0e810c36001815712ae2d341838311061a1f7c418897a90d713443b24831803e007400d801901fa1fec3ff87bf0f86212c418889316be2ee4107895f129e11b41ab863d0e8225dc2a0850312d50e5643583949773007400c864117712f461a687408fbf1f7c4bd4b919246212a3efc0531286006c00c800112761e943c6896b13060f141df8117100e1ec43ef807f0b2e2e4449687c90ff203f25afc01d00362d7a5c7c01f00322f44236850312ed2d365eb8003003e007400c8b4d064e0cb44a7897b0e7e1d0432086370c7a15044af896f12ee25ac28185eb171d2f7e4478bdd924623525edc6ad00dd2f661ab874297af)) (q (ReplayFast.packedGroup 6 0x27541a8833b13a2344c4ec4d4b8f12175c6a4c39d0eb5316662c8d47006a00dc6a0899c9a8f024c58c885498b3268452a809318930fb442ac5ad0ef5214e3c18c850e1a1cfc193873d0e2619b42f5838310a610fc658860511a623644978907109e0bbc17680c1035a26444a68a0700920d141108a0b03b62152429c3831832283c06082ef10a62a0443b8563116e14a2472cd4711ca2a52485c1b91a92331a472c5eb07061b9c37286bd153626a44b289e3134e258c0498c85029a16b4336870d17721dec39f873d074e0fb419385490a8a29b452c8a1114fe0b1462c89111216241c49788d911ca212430286250c4e0bbc21a845718911f7648d87dc96132c244884d4996e20bb25e3c625178e18126a3c7830f122b4a6a2c2c505d9350e2928b810c1135061f283249a7f2c441894d3d887e119469dcb790a4934e63c087768f931f243124d378d0234d621f8d338e9634c63da8524916324644584d2f9232235a696c9190ff933fe67f89349a571e343a04d298f462f4268ac6811a29349e48c88909a4b04b42df4d238be61b4464f485d90ee2172690c79d0e59347e2f58681188134761aa841699270ee43b345d78b8e0294050805d00c2175c2c4858d0f3e179a638c0a301420ee46388c93083d346e05280a30d7a1cb434a86d113e931c605180a118e134662f586c716a31cd43b28b51121d345e2c98bc09a2b1d2c492891911c61ec2689c1e51a2300f41074d0f8d7a198a686c3b90639342e49a87091a13241c4824d078a061192661c6a5014a028c3ca862f0e61305631789fc8baf171c66185b10bae30544fe4d058cde32225a5c0a301420d345a54d0395d622b2680c6310e611f863f0807e99ff241c472862499fb1a946434cfb80fe1f8c47e881b030533e635e872c99ef1e1c60248cf91a2233a67ac6710e9533ce3c689fc99e31e3405180a107b633be1a0841e99db0e243a747c991be1f2448f874a99d727d436f872c95db003c5768814963b1cd41078b1d121533a659c891e99cf140c363876519cb1c04671c92d19c324bc47f4cdf81ae1d3a66ec74b19b7035c3b24cd99786247a66bc3cf13b933562df874f19a71fdc4644cd18142027c06f8ccf868e0422666c6bf0be618923e1c9050f8623342dd4ccb821a1562664c66d0eb1215642a88df0626189c1dc86bd0ef1331e0dc8b3297f72fec42a45c780c201742e385a30b1133162a483308b8f171c661c06100ba16223e0c8e30f8224cc3b24cc18b962f0c4634cbf8a8a1d0a657c5450f321cf2654c0c105e1327e0f286268b97140c2dd45c7940a32a44f2858f0ac2171c2e589e913fa1d0439e8bd113aa32bc64f835713a1327e4f885eb0372327c4fc863b13c210fc59a88d311b21f243e1890b11661cd429682c3018227641a389cc993f07fc4f885eb0df21b1c3228c9f13b232f61618b9983ca1cd43138b991219327e36380a5013e0d1c4e680c10eca24b449987c90f8222b4471852d193e1892657c6370c5e27444fc86c7195e27641a389cd197703045ef8528995f1b1c0f28359139a030429488ad0f9222e446f892d0aae32bc3134cb9862632de49988599232216265ac933196724644714cb183720bb45b88b34995f12142f585f313e227d434d87590cc60e7435e89dd077e1dba656c0df067e0422655c05d1292037c0654ca980c201742c64ca798b20c4c486892310ad32961618b8699470e0c3a74ca183722d9a64fc42f08a611ea64ec05d1292033264dc0a501461b7c34a872c993310fc2924c978d7a1caa5c5cb8b06293256360876499270d044ec4c91939a15244fe4c8f86a21cfa646c6bf0e01322e3688764991317b43034c878f061d62642c7830ead320e620843f1705320649687c918ff234c3034c7d8da2189263dc7b50ea131e61658b0496072b6463048af8e6a14ac581890a8f7f27f43df8357069a27440dc89d48f7f27d445787bf13fa240463c873f0f4a1e344f68a0518f61e8c4fc4c7b8cde1b0438085030a8a278263cc9f5035a17b445787bf11c227f463c89d1037227542fe80a30142018402f87370842107c1d68a010d7627f439b89d1115e1efc48088e113ea17b405280a3010a020c63d89f90e5a1af437b862707b607944ec4c7b8cee27442f686bf0c4e0806100870298f3028c04f821d044e076c31e8af913f12b6656c88d698ef0cec17c4c758a061c02639c5030e1531c61dc83bf083a0e744ee4c6f8da2189a636c335084131ae21e860498d315d43a54c67875a0bfa457c8af13f9316e2f6867908821812457c8d5115e27d42f68c5313ca181433686770cde28044fc8c5b0ac21492632c855125e1fe2631c0b305f9318633b874c98bf26244a28095016e02fc5784c5d83ca0c5a62dc7950ead3166165873498af17b462ac66f0c091ebe48e87ae95fb2bf403f4c538a8a313a628c0bd05dd313e4f08c4d887e2792625c3db0ef1312605a8ae0988f076c31347d18fa2016a622cc4113c1310e0608528988310fc3024c3f87720de257acb830c091eb63d68af4987b0ee41c1841c987719dc3a54c3992522e4c2944c3781820bba61ac43f15b7181456d88d6986710fc3028c3197021492617c22f046615642ab8111022a123c2458af0912f246c44b4c2d896a113a615c74f123e1f244968ae497cb146c5f242eb87620baa614c33d0639) (q (ReplayFast.packedGroup 6 0x940eb41d5804a07520e9c02503a524860508d809237009c61647ab8bd617d42fb800f037e1eac48d881e92330114084490d99c61d9a482c923121a2d2201dcdad0075238e34a875891af0e745ed8420807700ec54d40f7831a108201dc0f7007635f2448c4f109c61cba440c72909ca1cc207bca99153600ec1ab80f71b1629fa07bc03b06ae338454a8d9f0bd603dc1ea8a9f0d8e0ee43b38933126a246448388d711c6241430287b108031184380403b953603dc1fe8401079e29641ea8a9f07a20ee40ff89a913c6258c3d187990f4a2a6454e8a930d8e1d9c4998931126a2464491890711ae22444718921120a220454a8637197e29fc28187010cda185430b842f038a11b40fe803b0449220636380530bd61a0459987b103d61c04302874d04ba140c44048f1920e23c26e7c045021537360e68226909b246442648ed924623b26e5c1390835372628d85e497b71d645ed875a8d331a5c34c806e9b8f2ba43ac4dc5847a0de23eec7dd00fd370e260861a9b83168c3bd40f781ee2a6a6dfc46b08da108c2234db38af6360e1c8874e9aff0a3c14683129a8f0f1c5d4c5990ed124b605e839105dd239609982ee8fb3016c46287d88ffb05242f045dd8bba1cc2174c905120e233207bc35711ca35fc1ab88e50e7e27944b28d831752296453f8db311ca351c54f835705d22a746708a951b7a28446df8a4301ee2a4c188c5410e8103de28180f685d30e743ac875b0832106c13884c5028a01ba07bc32b0bd61a043808903120223fc48c8923125e235c3fe88e3124224b430380530e9a1d2c3b3876505d216d418880f69b7f0d5c1cb87e7043610626dec3571b6d351e4728357135227946a38db78a921d026b6cd6d0e0123966d983571b0629fc5d4878d0f461e643d28a9f15322a7454985031b6e23926dccc9501ae33d2472ca4314b20b0c53f8503135227944b28db90a921cdc0248dbd0e121c041528681044e239454a4dbd91fe24bc49687650b262a426dccdb9152a36ee31b87429b731a042f587011206243e48c890f0e6936de3cc8a9d0f4a2a4c3d18a9906ae361454a86810e02240449189210e9636d62b28a909b670d5c4f289650d7a36cc6da8a990c7a0afc39484190e5e0e6c1cc84bf00dd36d635e87790d8e2a7a6d9c78d0f462a7c6d8c6c7153136be2f58a949103108c4404d839b0636b61ab8a9a8f5f1ebc00748818e061c0415784a5108e110c46288809b57033c229853c9b53159467a4da7855e1f4e02d87d3108921fe48b887e9b4b0a0413f83129b47090c1bc4da18d7a1c0a43ec91d10f9367e3368681153a36761ce87589b3719046ccc5510e8d365e3378a969b2b069c0eb4d93808a04026c8c1a906f1363e2b2874a9b1b06b40ed821e90e307a42fb8626879b1b24365807f10e20f326a3c7790ef613c42d685a31a8e0ad420c841f0736064a6c5c6410a8a1d126c4c5931915361e12283789b0b073c3f34d839af62a6a6c0c1650272064a6bfca991afb18f439f4ce18c6e1cfa5d4c9a912ca0cf45d4831c91bf338446f4d7b8c8232fa6bcc6410e8935de32087429aeb18e430a4d738be62a5a6b8c7a70a3a1cba6b7c7031adb1d346b5c7f7120135a6224861497eb0e041bc813d15fd1ad61cb84168d531aa45fa46b38d6601b435a4885923622126b3c2cb077e0dc26b2c06b00d21ada692c925119615ec692874e99cb33945724d638b0616140374d6188120fdc18e4d5f8a061afc33887009aaf0f6406d831e96572cac013861891cb00940e280148c1712fc28f43f18bd630ca02bc7890c160fc402b89411332214c1d6875b190e1ab45dc81490d4a250400981d505fd214e31e8c8e80af2394305878900ae0f744294b19921a1cd246cc4610b75214e30588e507be024a386c1c50c2d0fc63c4847110a60fc44da86a51aad0fc6472860b0f12015c46c885311ca1e24238860b16321c341f885490eb6321c2b086a5157629cc54a8a171abb17cc6adc2c51ab3030445a852897c300dc5f048d98d2a1b7c46c8c869aaf0fc46434d55887e354e29288b5916a1cd446889129a9f1b9c1f3877891cb16ac58b48538f1211c41f88c870cda182c2f58d511a9e1dec58b885307be23926a8c6e707ba1de26a7c5ad0b5617ac42988e58126269466189a88e1b1e2423883f1190e1a9434a875b0ac2182c39e863d0e1a1ddc3bc85ab0b5a0f7404989a5132a26e44da89a9037217cc6a544718a8a2f521f8c3af08e21d542b088e511b21b9c37286df05aa182c1f885ad0126004c4a089a5132a26e40e982eb0be613044d48c59136a35360dc8d4b887e350a62cc62f0c390fc63c4860b0dca1b9c42983830ef633dc1f883df0e7e024c31789a5133a26544d489b50bd60ca465844718f12182c46c86e50dce214c64286a50e1a1cfc39e83270a9211c2472c7890c7a2e7a429c2c505863162238c74911ca1b7c1c18853142e2aec06085f30e6a11c417748d98c161e243bb87790b5616b446c4d13858a0b0c52a4cc3887e2c26584873491b30f741d783b107e6024c4a08bb900de1d5c46ac4bd0e59182e3c480a3014a175c6618c9b190a1d6c4f8866d0706352c4ee860b0e5e18f44e88b4b13aa0b14678890b06522762305c66d13ea17b43c4870d0e7e1cf419385490a8a314c3df89cd13c2182c46a88d91246241c416884f1a8a) (ReplayFast.packedGroup 6 0x2b742568afa9c8f391c3a04e598a061b043804e578bf2210272ac1830b89394e16289049ca3078c0ef8ade9c9f13f42dd4e4d8c32185413a81d29c97037c18f4e49870a06d41764e479c660d045334e458682295a721c90f0aae15645a885f5093a132c0888493112e1f42720ca4b0d7a38fe34d8e3d8cc61d5c3ac8b1b1c6d38ee4e08b6114b938e634d87570eb218542608e378296162271ac0c10ac614a2719c9c1077e0ca4718c1e5196f32dc6f14e2f8c5e185a716cb51156138ae1df8b049c530d643a34e27877e0c525a8c5f30da22d42712c9310ec9388e2f98aba9c430aac3844e1f8da22aea70ec3c307822bf2706ce0d1091386e1a387409c3304545784e1782f6107a70ac09d0132170a709c9e90026227a708c445001e220a707c329160938362f58b869c170b144204e0986b21d02703c81311d630bc32e4e0582a202ac09181169c071d5c3ad83b115d138064e08dff908224c26fec66d0ead37ee2f5890e9bf3060c3dd881a90ef060c2498877103537c61628df09bef11042924df58bd62e626f9c4930f66226a6f8c5eb108137a62f78de89bdb263c4e58a151bda284a6f7c815030537b62b185bb0b7e21ac3eb881b0306048c09585590a5222c445e4de58ed237b446588c9109a20fc6f28d449bdb1da41e083c3058a16ec2df886b02f62b7420d886507060bac6a2849b1092204c5c385570bde17b42494deb97962b726f4c5f115bd379e43284929bcb0d8c2ac4de385960c4a11cc2390ccd378655a8565155113b627184ed09012fd61228bf49bbf140427d8afc9b5b36b45104ddd94c219dc52f4ddb957215945564dd982d6064a6ebc29d054206aa6eaca6514f2270456a4dd3848a1a643324dd18d32198a6d6ca0d1382282a637c5f318dd367e558856515492c6658c8d85959619dc5614c239382298c64a8a60978b1afc32d4b199596271456149c98bd619dc30249c58bda18124d4c9a9158a19dc55e49c1877e1da24deca21157228ec5478503007a11aa4dcc08d0de926d6012802305f926c635f8ab0935b027c02549a98ce21a0455d49a594be264451e498b93161d2c3a68389148e26862b28a44933b0e2434089911333201c3a6499594ca241c0d4831c9293069c4a4499183722cfa4c6c2fd05f609cc0ea498b92821d2a4c0c6350e85252613381d2928329c42b28a6e927b1704174870a91af1e7446b492f8f3e308a3c5c78b062100564bc8014922f259448b491592b22452489c981122524464b68910920f25f448348fd930a23f247bc97511ed23464b088d0918b255446248bf929a22fa45dc971117522e64a888b891472574451489f92d2227a491c3cf1789024e4a48092913b252444e4899928e2262019c021006500a649f802890eb005c43a491d804a3612025c0210095011e0108046809300840244041812e010201fc097007d010e04b8042808300ac020403f805600fa021c02b0085024e4a080928027004c0494015937a005248bc9a9002924564ce80149227271400a491193620052483c9c1002923f64e4801491ef26e400a48d1934a0052462c999002922fe4c88014917726d400a48b9932a0052451c9a10029227e4d68014913b263400a489993160052044c0890029021e0438014807300e400a4037806e0052019c033002900a6014801490eb24f400a408b8116005201ac0350029016e43a805a801f21d4007487390ea21ca03fc8c500fd1ee646287b890f3231444f47d791fa1f5a3ddc8fd0f7521de47e889c8f67245c3d94823922e208a3fac9170fe91f3e48b87ce90d3247447b4865923a226241bc91d106d208648e88208fdb24743f6484192462c6241fc9231175207649188648fb724bc3ed4813925e22e2131c87704c502c643b80b0902321dc434480390ee200a216c8d10859058e4688162826f234409b480f91a222fa258c90709611fa648387e88347241c0d14735922a1cd2406c9130e691fae48887348963228c258442d90f210b2131c84104c51fa641f8262834720740d141639026058a3f2c81102c504de40781368fc7203409b40b18fd602c23edc7e9016101fe3f2807e8faf1f8c03f405b8fb6016a3eac7d500b51eee3eb805a801f1eec00747b98f72003a3d9c7b3001d366e2f68cc2879b1b1c1e64bc78bd62f1a570c02f15c12f6e0508bda984300e461047ab803a1eaa609c0a3182536561ad8d9a973f18dc5cf4d57867e355a612c79f1849035601680d48563026c15842b381360aca0c1c0990305061604c8184818f006c06342af81360aba0e0c01d038106f600e81bc837f00740df40d9805a03620f6c02f03d911660188458888b007c2224443803e110a223c01f088d141604e850480830064020403f803200fa284c09d0a11141e04e85068087006402140c58036031265fc635197d36161338d949b031e646ce4cd1869a1f9a64dc3491b092d2e3cc8b4a8c1702943054c2d8a92334260ec7831935305e0138c1c9693009c60b445d80721172226c0270899012e019804a8a3f029428f4523814a148a290c0a50a41032e01180ca819b008c06642c181460b02023c033008d012601980489663093c59841938142064a590c0391641038e01a80e283f700dc0fd444b804e112a0ecc02503b107e601b81f883fb00dc0fe41f7806e07da227c027089d1146013845083af)))) (q (q (ReplayFast.packedGroup 6 0xb144854e81887e183273fc9710d361a944ba86c112f139f61ac8341141539ee21f852e9cf339b44a64e739cda285a738ce3312b139be317873e9ccb17e44874e5b9a1222ca720c5450e8138ee162838701860bba0b5c16b083938b65e58837046e0dcc706c0a7023137ce01e846c937b1a0c280870092d306e42f58cc70dba396a1b6c1b90c190a9e1538a53144629445278a43148e29142b1859306da29244b48a47148a164c6458e410ec925a649989371162233c292842f137a1cf430a85450d4a25a24dec6350c5e25a652085cb14990db62b1859313a6265c1b68529115a2ddc4098b6d119215642ab8c8b0ed21d942dd811309ae0f041b5849d0f7a2e1c45085ef09250db62b1859313a6265c4a98969059628f41b6876906d615641a088bd0e8222c42a28525087e29021b6c2d305a2158c4998931126a24dc458883f119e14942ac85570b7610e4220843f06da04441b284cb0f5a22943e88507036e1a1415687e892d3158c2c989d3132e254c4b4876913821d941e183c1147a0d043a085490a8a282452080b7087e14944568813170e155c2f785f109ae2b7a4b4c563126624c449b88b1121e20fc46785250bde17c42f685590aae16ec2208115099637ca153c2a7156a0a9c5498aa1145e2adc55c82c5137a25a47068aaf1cda28540608e2d109221445c38b930a52158471d85f3156138b616282ef07062d4c5588e2d0a5222b42f98b869c931b045724e2d858a0bbc1c3859d0b3615a42aa89eb12d626bc16282f105de06d41c18afb16a62b7455883c104621b641ba8767102224e2706ca2f058a38347164e3b93da25b47014e2d837226f416282f11b5703047368a14937b0c9c19787410a9228524b4cab7145e0b144b48aaf1b5628540608e2d126621344de4e2d9c761d946f6c62f1b5b1b1c5594dab8a921d041a38e3314b926f6177838316a638b24b4c9ed156e28bc4b682c516a22ac47018561037237c449889c114ba0d043a085491832285421f80c11bd90a9e1538aad15aa2a7c2b18a3b1406271c4c182c512d22b0c7368a21065e03045bf8c4313d206b445688b3116e163c5c38d091126200c3db82ef070626f42a28a8f007a303c0bd85b716561cec317846b08422b4430f82a50e1126f65108a3b0e7a18d43178a8f15a200f44de8dab01f127a62b182c516fe310c0d781b5115a2ddc4098b87119215642ab85bb02220454215849d15e125a616281b91b5a23d67368a20854f0a9c73244fd858a3922153c2a7153a2aac569859309fa1da44e08e7314ce287c43ec3411b6d13f62c98563126622c46218a1f0a9239ba153c2c5054e23d42c985990b2e2a444b389ab13ce2aa44b48aa313d22b743ee887d1cda284c19780c11ce236b462181b5116622dc44987b705de0e1c3e88e790a8a2a0401e843b09fa11b273cc73d0e8218bc1a08aa714b639de3638ae49ce3030419782c50b6a15dc2b987d1070a06d417a884910a22e1c5c988010a56303c71fc427088927a61e087670d7a1b6471f8aa492d3164c73881b9058a0cbc0608e0d05e123d616289c10eca1af447a8a9112d227a45548a5b0682322c3a08aa50a92151471f8e0314262a045518561065e03040dc843f1bdb0bc46eacb7d0a5d23d63b483b906be23d454d8dd51ce62874664c0df067e0c7a47ac7650d7a1da41e083c3058a0d7c47a8563199239cc7378549142e37b471f88cb11922864487883f0caa155a739c563058a0cbc0608c43115a22dc40987b70ab20d8c1774cc9837233242a485451b5a37b45078de5919610fc45885249b5b0cbc5bf4cc98e820c9c5bf8b5506b236b25bfc0c116fe310a47ac7650d7a27044f2896513c6269c52c83410e821524508832f0da22a5c701856111ea38fc54a48f58ed20ee40dc8de4854f24dc4678931107e24cc45882c506be23d454d897b137e27ec55485630b26243c62185590aae044408a8113090a205c55f82a7158e38fc34d87590eae19a40a58269053a162412384c1034e186a153c42b126220fc49c8c2f0bf6122c24686510f5e1eb43e88add070a06d41538262902f10ac2f685f10f5e003c40b88a10306170424e84cb092523d649a8d0912660b1466485930b32165c54889ab13ce25a44f48e73154639e431786351cee2a9c5408aa50d8e140c38087090d36096c15587590fba0bac47a849b0d2139e669688b10e7a15242a28a131502030460785b5188539de4828930999324dc4678cc9152239cc5518e61154a38e434d862f0c6a1d5c5538a810ac2172a73ac5731c9d39ce4f48969126622c41628dff0bda2a947018561188639c65098e6d8a923822664c937119e24cc4588cc91cc239b42b18c431cde15242a285bb1432285c50785031c7218bc50d4e6f8e822d541ac8e33141539b64f28965152a2a5c71c8e030c5e18d42b08a990b9629fa735c5cb14352bb65768182999324cc4588cc9064e0cbc3a085490a8a28445078e698ac63262664c1b9126621346a283830bd624cc6978cc90c0d399651c8e65146d399e06f81049ccb28b42c98a2b0ac6264c4a789cf058a39845198e65115a204c5b68b870ab2155c3b48765022a044c21583c10d7a135c71f87e1146217c43d94e659cce1d041ac8e649ccf1524732c5291cc703045034e61858a2d4272fc27f0fb93976368876698f30efc63c4e5b8c12) (ReplayFast.packedGroup 6 0x422667c0df0a92333a782c5030e113c0e40988c69e031e8c68b8ace9dbb0cbc62884fd15f53b1e27085229d47221422c4c0d96ce2b0232ac2c5070a3b1a24ec79914cd0a361468a37156a19541978aa9093a3b7a4f4c6930c29195655a8a371d463b7454d428d956a0a3451b89e9065e303454d89bf12f624dc4678931107e24cc45882c51552158c4208efb0aae156475786549dff186c576c9490cd127a61468a9b13f626fc4bd8a371266213416284fd181a2aa42b189e915d9390e2818df295db24dc4678931107e24cc4208efb0ab2390c2fb85f5022a044c57685c09df7159c77d4efd89fe19cc38040d9807a303c07d80b501b13bee08885589df3033c07c4ef783ea0c7277ac1e50421239616288e4851b0a3455a4ef38d8e1c02664c3b9077e332452e428d854e30341464ef197822a62777c56315513bb634d875c91cb0e1c47245c38306377c2e14eeb8d8e26ea774cadd1dcf20dc11b44e789ce1172772c69b0c353146162838718a1395604e8099012e171407e8d2d11950a363b28ad30f3a0a32268c37304521992215cddf1ca90a9e15384d114a610ac521425587161d3412a836e9c4f1b3c7104de987860f0456e4dab8596389a4c5c76907820f0c3a7874b0b763a2c1c584a915f910ae4e98953148e0d7c2ba8a450b26293c6d58933126224dc3fb883f119e262c3a785590aae0984251838d06ca016c48788a10856194424984cb0b7536ae5228a470b2615d44e9899712a60d7c4e087690eca28f41e183c11dca29246f4898b0e9e09846d5838d06c62bec2ac8add1026231c7454de9924a247c40985590aae04541b584d71bd2243a259c4b30a3d3b965b0862f1d393b8e4ea801311893a860db868d166536ae345868714923b2c52648779bc628f2268c2a709a228ec43b8a9e890f121c2ab48f589de1bd243bc8f515711956089842b0b7e16ec0c184cb102a21dc2fd87ac89a30d7c15387491b56195451789cf132628b42b28edf19da0ee41e183c1124a247c49488b116da233c5158593064e310c26846559b560a9c194832f0caa3b8c76f8a5b1d422aa232acdab065e0ca432a8ee394ba2ad443e8a148cab36ac1978329064e0a9c1e083c307720d7c3a4849d1b6a33b4492891f1252204c5b688cf1dc6164c3b2865513c6269c26846558b2622c41e182c5121e155c2ac84d70caa10ac08888778a4a16fc2dd84a510ed3b8e52d8ea190fa284a6dac5751b6912761e083c3058a2aa46f089bf13f6164c6768925123e24a4487881316da233c2ab85590eca135c32a842b02221ef43eb88a11036124c0c1849d0b8136ae16282a7071236ac51789cf129e264c51685650b263b7c67683c30782249448f884d10262db46a282ef0eca28ac05d890f0aae067476c4dab854e3a846d54ee18bea1eca6d5caa1156a2a4c16283890ad633b46d589249da720747694ea19d420a9a6f7ce151d1616fc3ee812b1bdd3a8616283891d423b7c4b389ab13ce2a442ba8ced123e218c5b6836f0ece1da45b782890b323aca76fc5650b2633b406b87689dbb15d4676891f16da30343b44ea1877e3a8c7508a9114b215942c98ced124a247c4268b6d13221d9454a8b610c5e36c2750c2c5071215d46768925123e24a4426881316da233c5ab8d451c7613f417781af01763a842c987650aae243c26b865508563b6c4c3c4931142016c4c3800e9db712742dd4ea1817615d46768929119e247c5b6892511620f041e189ab13ce3a82751cea315353b6626b842b15bd3b5e145828104213b560ac8eb89da7029c1b98841050e194a460c2c5071233b43a684af16b61604094813306e20bbc42688668b0316043dd88c09da3004c45c4ecf8026241a5c5c00116ae2e2c4ab492d9b66201c4964b5b858a2d6a727c5791c9d3b3656c874c9d9718bc5b04ec98da22b1a763c1b505e512261e083c3058a0e242cb87630fc22b743d98afb1c5a122433e85f90cb53b162cb8e8b10d615e46fc85c28ca7194c11b4ec381be041a760c46d13bd3afe428880101f13af66a284fd1d7706bc5784eb9858a13f417787bb014e202c08c48f59d720cbc47a8ad49d7315d46768925109a0b141c482ef15aa030447a4eb788762a3a6d5c84d1b560bba75ac2c5124a247c426890f10c60dc41b781a10cae08dc02c81b5023202ec1794eb1858a0e247598b6f126624c442687f7103a38ec27e8ced06e215f475888050fa13ace16283890fae1f744058eb319da1d342be857f0fa22d6e27e825516b62122759c2c5124a247c426886306e23ac61628e3b05de02ec08c4eaf817614a2756cb0f0fd53aae2f58cb08e8b18ec3a24ea98d1a1a2c5784ea796aa282a268c5bf0eca16ec0bd84d10836107c3ee826f102a0edc09081829d4b114c3154ea38aea33b449488cf123e2db4492884d11620f041e182c50712351471d84fd16ae0bbc0d780bb137e27ec750ce991d17165c7454e998fba3a6456e4e9f9bbe16ea74ec6c714993a6e21f84689d331f4421b87ae9d2f17c42f787ae8b7321444008b93109e224c060803d087e32642dc8c0e9d2b10bc30c4cb78d8e079465b876698ff2e1c63f4e938bd62cd2748c43f0a553a3e04b809b04250a363638acc85070a0c146820a886f10dc2924e8d8a4a10bc30d4e8b90d616ea744ce65046d3a1e4ec8c2d13993a167368a189d07)) (q (ReplayFast.packedGroup 6 0x2a6c5e089331a5e213478e8af71669157e1978329143a32b4532438593fa25f47878ac7192a24e413189fd12fa3c3c56386c1192a24d46848efd15520b144988e57107e207449989fb137e25ec7948a9b121e17ec2af83850fa2387432c87ad022a0dd2794c9fd12fa2aa47878ac713f626fc4bd848d15360e142fd890e8abf0b141c3811106e619642af4f259e1e3c3634d8025004e186a2e3cf25014202942e385e895ef17bc2f88af6995b06442a18cac98ff111c16282a71e1a163c566897d13fa2b4c29f8c251e522afc0dc8f27158e17b43378c7e9e5724043804f298a7e30944fe897d125d3c9e7018dc7075e358a792c0a1014a179a791c6c10ecd3c86109820f04fe0ac278fcc2512f227e44974f0d888e2b3456982c5054e25f44fe8bc11266243c78f8f0f1e190e162af8557022a04442b48af084c70e140da82ad045e19d41314f1f8bd62afa57bc2c509fa38ec1788af70fa13c76220868306d93c3e5a983b1125d3c365a88ac69dd71f5c56e88c30b3e2bec21d85690a49111e22382a69dcf03042954e558e120e0c1528416888f1e7c56942a7854e39543d1842714a6291c22385931489342e36782ab1a15268677888770fa215e4343874a90ef15ec1c6874e888f3bac2138a4d1caa294c5238a2310ee140c2238769126e233c4d085ba888f109c5298a23148e3bac72a8a4d10ee140c4e9895307720efc51e83411dce1d944998931126a24dc69387f71a12233c77887010d0e1a042238e4b1411111e281803d1be6172c23584230af615d4223887f0fa93b9e2138ee69e0f0ab43854f019196349472787d09de30e2c74fc6890e9921de5208e9f0ed224cc49a8d2f10b232cc68486c71e0228f40f2820110ee3bc2780ce9f0ed224cc36389351a1232cc697834104023bc665f8a488403014c3408201166521de193834110ed3a7e4e9899712a60f0c1e086c70eca24c449a89370fee34244678f1713421d3c1c68e9e9dd7109c1538a510f323952685cd0b0ecd3b9e52686c714a53b562fb81df0c4d39565278427854e036451d8e5507122b543d18ad1084e2b0c340874d124a34bc663442794762b5421387a315a20ca41978a21064e36c44d68a8f153e2ae42818a6914422b542ba8ced1252233c2e2817b1e0d3ade66985c0884f28ec56a84271586267475b4427884e1edc4958ddb19d9109e56a8ab9153e15d46768925071228ec59f81ad084d3ade3d18ad0884f22c416282ef017638ec50189c713061494487842f084e186475e86351d6d3b1646785c09cab03641538ad70f32395275ac7cf0fa9395606c8ad49bdf16ec0aa85c4851b1404256870081b30a9c14687a3045a0a9c1468799156e2acc06c8bd3152624c43fb8ced199315ac55040d9854e0a34116879915662adc51783bf14ba0d0454980d91992285206cc3bf07860e244f5896b058a0cbc215899d10a21edc5578801125633b43a6857d0afe1a243ea87bb0fea206c0c28cbf01b22a0a6d8c551130130de3ec883d07120b1476a4bcb871221243db8b6d12561d94676874d0d9a15f42bf86891c39205e56e86c11dcd08b614682a7102e08b4515857519da247c5b687a3146a2f04403c593145919563fb8856845b205c14682a7045a3b7c1c486550b32165c403857519da247c5b687671356279c162891f10c60dbc144807f0fae20f44058eb4900f3b7c54846558ed224c43fb8db519d9170e30b861b0c6a112a244c80719d910ae1978c36845b1e8c2e18593091236d454889e71356164c55382c5071233b4492884d1e2a247c43188b10b2e0f041e18de90fc22f2c29480bb018604641b9842b045a1ecc48784270a4910ae1628ced07120f0c061859707821f5c40d8925109a3c5449488cf085512261c482c5065e195424489a70aea0304676892d900e0bba32ac9e30aea030472a4489858a0cbc4968593071219546768925124e247c42688f110c63c5459f82ef09fa122232ac2c5065e24b43b185970af215d42d989631e1e2a622e1cf010b86247c5b687651dd6170c49488cf123e2db43b28925109a0f041e18ec50caa37bc2ba8db09d8b170c49488cf1e1a247c5b68765058a0e24492884d1e2a22c478e8ef11d8a030c2944e3f921e38fc2964ec5858a0e244268f1507820f0c7628cfb0b7d3c762bd8f1c9e1b278c2ba8f0c9e3b15e42ba8e1d0d9a2a622e1c3c107860e246768db30e9a15e42ba896313c6269c54c86891c3a1eec366881b0eca24dc46785c29e37115c3154f0187120b141978f01124a247c4268b6d05de1d940608db09e030b14197892d07820e24676874d0af215d42b2896313c6269c54c86710d1238743ec86cd107a1d944998931109a207476acb3f1daa3c0267fc6db08ae33fc5f84f198012029c32a82369e2f0ab434487029e2b006c00e82f29e271a1c3804f1181361c22787cde91c3a3b741568689109e34243834489816a06bc2444f0d813a02642e04f0b8b962a026efc09d1bbd3c061b981af046d205e14682a7102e1e6451c4817851a0a9c3cc8a9d12fe270c16287a3159e2aac2c985631e0224cc49889371e16243c41f88cf143e3bec2ab85590b960d6408a8113151a205c65f8ac09e1724d46848933109a22c4162832f01820bc40d681b90a562b04217861b0c3219b431a8a8d1de7140c7794f09910e1162783c0df0a92) (q (ReplayFast.packedGroup 6 0x1b1c76a82028abf38cc4724487909a0b141c482ef167e06bc0948f15105e16c43dd87d915f61fbc41e88a7046e01e403e86cf05560a1475c856b018e1c24108803d0a0904ce2578cd907820efc1c482c519da1d3477886870ce2205c40d88e5026615c468287d90fa21b3441e8765126624c4659881d1daa08dc1b98203822a2d7c3d64133877e0e243a688e51036205c33886871de233b424383c1078604cc2bf8d0b17961eec3ec880b107a1b343b289351a1224c440e893319660b1476a823706e6046405d82f3040608142af413391ca206c40b82c50b62160409981290d8e1d944998931109a32cc40e82f31daa0dcc774820504061b343b28933126a32cc684855f8e121334315448787820efc1e18389058a205c40d88e50abe249448f884d10c6204c5b68b3f05de13f43b28c95035e1b3456e8837046e0dcc09280a715f638b43d7856f090d23960c289d68abf0e243a6868719da3bc41df881b102e0b142af8e1d0faa1f64366883d0eca24cc498884d167e0bbc0d78ed316be1eca40dc18512ad205e0c2899a8abf23945e18848895f0e2416289bb12ee27dc2688769126624c43fb881d19da1d3412a8371095e0c3e194830e895f04a425787d911f21f544268389058a264459f82ef0d1e06bc0538e650f6513461df830f94c606163d28b548097098c15384d1159a012c0c28e53061d06160c289fb137e25ec1c482c50abe24e2187c18513f626fc4bd830f123e38c454d430f830a27ec4df897b07120b142d888c11c622124187418587120b140c2855f924a213454d830f8856391a0c2c3c313f625ec1c482c50b6233b43a68ef10d0e2a6c2bf87bb103614fc2a1818515162874060842b061e303a025c9fd0b1e205c193832f06522874532855f1c96037c02583d907ae14f4483845b0025205e5e08acd13f626fc4bd8389058a2aa42cd859d1272249448f884d10c62db459f84fd06de3ca43b381af102d24e62ce859b07120b146768ef10aaa15bc2b8837115f6204456e89391e5138c61c482c510c62db41b88f2916de056c7594bc187720efc5328e31064e0cbc5e04e31959a27ec4df897b1c621edc4958ced1de22aa42cd8d049c630efc5328389058a0bbc0598a9b085638c2730c36f0c9e1d9a729c32f1c8f150c50e4e31943a064422344d184c62b34268876912621fdc6768cb7996e2aa2268c3b9077e1344193832f14ca2f067258a1c89a30f041c482c509a22d5c27e8bc112621fdc40e8ced0e9a27ec47286870ce232dc61b4d0b8afe15f470e4d058ade15c470e4cb78ad62a6a612c91f1026155a5f9c811125513461c482c510921edc4318b6d12561da43b28c9519da1d3477886bd0d9a2b1c336868712f626fc4fd8e1d025213425afc5f5121d031e08a8111018d111e19f8e6684c70a9c1318447147228d45af85410f2e25444e882c5070e2d545198a250d820efc3b389330f2e25444e883871466163c612892f146217b44874b5f8f2e25444e883871cc228ca223c263054e111c5af8bf3159d31fe56e8de91a152fce3d2854116aa299c1df8329196d2d7e5f9854116bd0d86469836111d62c9a63cc0c11d212d7e3d282c516aa2d7c63c8329058a1e945aa8b5f18f20efc71882c50f4a2d545af8e7718f3171c4ac8a5f070e2984611c5ed1712315a5afc7a516be308c499893110b231e472d87a516aa394c5304c239cb6163c61287a516aa171c61186c115ca25644974c239cee29825f9c5410f4a25e44fc8387158a2d54531832917e62af40dc85ed0f4a0b143a0835914362e9416282f101822a625f9c58f1e3d2f362c2875a95ef178c2f484e30a41111e13182a7088e2bdc3d285411c8d2bde7388af7179a24cc697854115ee1e945aa8c2317e6315e0dc8d0498472d5462b4bcd8f4a3b746114af798fe1e941628eeb1266213457b8bcd070d2bde42682c512c225c40dc8af70a9e25344b2832f19512bde0dc8947127e005c4268d2f0f4a2d544b289591e3a2cd41948af69dd71e943b489c118e20e1c4ac8edd8a822d5274bcb7d0a552f362eb85c70a9e27344f28bcd085539c672d87a50a820b145aa8b5118ad396e3d28f250d36175c3ab4c7f8f4a152c2e3884f16aa2fcc0dc8e71070e2f042f589331a5e181c3378c579c6629825f9ce3314bd213e3d286538a9618d439e44478f4a15043a083411c66298a131c263146d0e1e70185851e4d0e1662b8bf31929098e63f8447159a2b4c4d682a7070a2a2c2af8a9b04c62afc545843f058a27ec4df897b0b1e2aa42ce86c70b36396c4278849160e218c5b68b871e3a0db479487670be21a1456e8e1d106e0e1c088865306e5396e0dc89fb137e25ec16282f11cb6030456e8de9143a342c0c8854309ea179a72dc1b9058a13f471d82f115f602ec78e8e971711098e2af89fb137e27f44be897b058a3c3c5638aa90d82166c2ce8e5b126624c449a8939109a3994487881d1a12098c71d85fb1dfa387457d87d50f662b7408a823106e9396e2ce859b0d82157c4fd89bf12f616c47948ae50fba299440a8cad143a030472d8851172620042948c0f0ada061272dcadd09fa38ec76e8eeb1cb63bf2798cd090e013cbe015802f13663cb60dc820e9e2302747884f298782395e367876680ab1abc02a4659887e315a1c2c2a7135a157c5458385157e06e44fd89bf12f6) (ReplayFast.packedGroup 6 0x1e4c3c3877312da244c35c8f150c3a3bac4878951120618e46af89609e3f0f543bd4f1d81261ba44ba801103fa1b9400a84f10d7a25644b8897d0f1a1dec1ea895d05963c6633785f300420094775890f10822c244a8890311c20d5c31282230c8208744b082a508c21c1278ac01105960b0c45189551e1f0e5c1bc4efd91723bae35f85f317313ba614b82c097530f0c5d44da59b4a1c2276ec5430bc13b4e3cf875a9d9707cc1eb83229d8f090c332485587be2152761c7f70e962ddc42085ff0a493b0601080251d812c5e2d38b169d830afc1134ebf8a823ae63d28bd099f317ac0f28de310ae216c5ee8bb311262c3c302821108da189c33682a509ea33e2733c1b9128e24fc00b8f1d1cce2cd2759c5ef0be21eb22dcc1b90b720bc274bc1b9087e3a5c1784eb1802218f465088b89d4f0d6c3a04e918d8e35ba744c5ad0b560f740494e71804600847614e678bde17c45784e618a920d643a1499993320bba68ac62f1a2a25c2729c54f0add391e013802100ce11fc76384829c67079445c4e318d020052716c13500293456008863d0c7622e475589608203110421c8af081b7008c010818701b60402644c1bb1911343634f869d00dd2236446846a9a1718ec2414d0587660ed40374b378eb21d5c1d983b5166d119e3ac87570c2e052c2334cd991c218a263fc9250e9930de28e848097132e246634bff827e0dfa134c37b04d20e025f4c2c30bd6331c0f288d316722bac313831717970c4c0ae83cc973707945cd4bc7839e185a5e1cbdd12012f06697884d1717181c5bec73305d92d6e1f2837895df073c34f869d05f20bf40a3806e91bf27b400989108a0b06cc577440180a61d9c0ed8d0c86170e3c12ec68d0e9908062f882c7108104d634085eb0d8e08043b3876502c2237c1858625178e34544708cb3003e12ac5ee87f712062ccc3a68f110e0204d412e805b0fa221ac2d988ab0fba141421f89a686171b1c100876711be1d942f586810802240c4808d2f19661fdc599860517d2014c3a5874d095604d412e84a703b60ee448789fb06160b744eb89d311870cec18e44a78062230a200c6c704021d9426c840100621d9c46f81610bd61a0478887010fba1ef4452888b16b6181458389270e96129c2d9850496b71364243c42308b1080636385eb0d0224cc49889351a5e32cc3fb8d09166618145f4805304021d2c3a68f110e060974255827f026a369a200c6c70bd61a042438765126624d46978d0908021812243c6c716fa163c363868117161c045ad84f50a062fa44b58b07124e1d2c4bd85610a82121a5c5c0310d8e17ac3408903120223fc69787f716da2ccc3028be90e961d343b3825d087a04d446f88c395f6230a5becf11120634bc68f89e296b700c436385eb0d021c0438184ff08c218144698b0716da249c3b3874b0e9a237c461813504b22bea46fc6c70d020a2c140805311be1c0a5abc3890ad62be61778b7d0a5124e61a587e6921b1e3473648e58f263702461c4d91183058456e481b862a0a2c18b40b5816a0b2417748178f463b2a308c5f315f1167e3078611098d160600980348adf0644085455f8b362fc2268c51517fd12be2f5897084c7027404b8ec084071a943ab41a18a3617a2099c79b0eb504661538263000e28d408c8a2b17a624c43fb8ced0ad628b2094c19904a208da08cc3bf144a28dc03ec541030901de7988926809706740df400784c60a9c0258119025204cc2a08007065212ba003c4d1040615bc1c482c500ee157c101856f000e212403e400799da15fc778857d0fb220f41c4874d0ce215ac162886316da38c41b78f29000e08da03ec20319da15fc778856f0afa1eec46183890ad601dc16285b10856167c0ad815f06e2219c42c8315034101de03d807700fa166c75842038ade1344101456f858a06145c544d18d8e2434788420387120b142d8820309a2157e492891f109a21644318b6d167e13f41b783711e521d9c0d7815b0d8208dc41e807f005a0c5440b44d19182269c49c42038b362dbc06b88c08267150408c8129026613443b183c1077e0e24162881b102e23941018925124e247c4268d0910c62db471d8b3f05de13f40d780bb0abe15bc38086870ce238742cd8c368adf22c41e083c310d63a622afc2c50712213417780bb09fa38ec2b5857d186e399475e4203877e33b42b5820289a30efc257c32f0341121e3d285de82670efc09941a183420c3e3d28e6c8407061452d41a18f4a3a9a099c18514b104a608c89bb12ee27dc09481a10a9e286c54c832f026506864fb897713762a64187813387120b140998925123e21344318b6d167e0bbc27e836f06e21d9c5b781af0176056c14487e100fe1ecc41e8e8882670e241628ced0e9a15f42bf8b5b0fb22bec47c81330d1e2644424886316da0dbc1b8876716de056c1448adc82670b14099884d1cca0bbc05d8ebc8267219c4998e608253150426841198a820462000c01b003200045ab8ebf129504661c482c50b6212bc0998769126624c449a88b1109a32cc3fb881d1a123c54676874d1de20dbc1b886870ce204a42af87bb0fb22bec243880b107a229c1948817040615ac2b781a1046e01e43678285023202ec3158c7f0a0a118429541a18342243a2b7c07b00fa3c6408c42038652205c094855f0fa232cc16285b10b02))))) (q (q (q (ReplayFast.packedGroup 6 0x26144ae88bf065e2544744801508031b1c200495d92fa0c9c4a6c0170a9239c244fc97912d91e2e1938e4b002d0856193897d002e0f6c18f80df01b7005c19383db063a0c7c3c68011136a231403188bf065e254479f8215083e059c3c5819281270044193897d136a231400b889f130a0f6c3c6831f01b622fc1978951012605d43bd40db802e0c9c1ed831d0f1a036c049877900223ce2049c017064e0f6c18e878d03e61dec3bc84f10125227e7608011064e25f44da88c5002e0f3c4ae894d122633b42b5889e929b1d840088327136a23143cc873f1e1a22e4197894d0ade109a760c011064e26d44628017063e3b0478a88b89d8325f4193802512e200447868ec1002a04d44ba89129d830c9c7604f3f864e3cde3c6873e9e2b0cbc06f894c9e1b00944b880110bd62ddc5ee83270c82258421f8b35136a231474fc2e70a5525e600b801107720f6c4c28e9f0ed103fe0a981550ed101960608958804f0cfc06f8004804b009c012897d00ca03fc4bc86a518b103fe4be806501fe25944bac7990e7d25964be8341002d03fe4be8017068200444be80ff0c6e3b6431a896100ca3c344ba801706421e6479386bf1e2a1d042a4896d0a06033c00888b9118a005c45f832f007a259406080f90ffe3424380866d1b020f6c153895c9e4f1e5c1884ed9853e07da07fc065002e25f4031801106821e6418e831f19c21d040fb808d0526107c07f854103250196008897d1e2a231400b8065004e019c0128ed9130a3c9c79b86371172001c4518341079e0c740fb809105420a6430d86b91e7b125c3354f2792fa205c00b4ed99db200444be8f27002e0d0479dc78d063a1de479cc2a103ed3cde01380250c313c9e00b83451dfb1e346704ed987b6005a75dc33f0322105a754c7871b39391e1c1839d1a8a257268ac2cf108131962f5860498bb13342844c3f8b8a133c2834c3d88662bc2589c56b0e9d25662b58528816302ec058471f858631722dcc4d90c490f9e12183e7070112be0da8eba833b10e43d940238be6203200bc959002200945898985033a25f466888c50586005c489839d0f32360433680231e4e34542b788bf018215043a084af06ae243c5c388b911de24cc42482f1037230fa011c19d0022005c489839d12fa1e643ad806300ce1622010c0c10b71005e0088917002200940ce897d19a2231458989850e922564161801712e2008c45f832b018200844b687a50ca6258438f858f041218dc45c803d03ca24fc067854100c6019c29e858d08ba13842ef493f81f2319418b471f8f4a194c4b0820900222e7c45c803d06560b0c31780150d8e07943b289331a5a20bc4268859181e0844177831302f60a9461e461d8a961cf2010c011004a06744be8cd1118a008c45f80c1002e25c401380210b623aa449f88d10c6a151430e84830e7a1c7c7234ea9962626140088e9f8b26227a49fc575127e232c73fc8b10a5124fe22f80250b9625e43178b2a8047005c4b8897d0ade25b42ba854912fa15bc4b6835912b20044012819d19a2231416180230042041c0858e6d019e05ec3d18015197e36ec4b088b90a060ca40f285c5062e2bac4634017802200940ce897d19a22314589898512b20b0c00b88db11ba2e4c3db893f11720ca40dc82f10182253474f8961087e15bc4b689478aea149249fc01106ae3a247164017802200940ce897d19a22314589898512b239fc4a683591d3e258400b89511d12005469b857512da15be2a7856e802f10fc1618947127e005c19481b9166a3a5c1b685f10bde030c05d8ea89d3f0d6400885511c5a1d163d187449cff25640088025033a25f466888c51626261409a89791cfe25441ab8e898c7a3b0273fc5eb01820cac16181b9174a0bc273cc6d70fb930fe4b88b530eb225d473f865d0ece08a461f4e5b8f3a1d62719c3c7062a057c3b44c67871e3a7a4aac3c701a60c5247bc5930ed215641dc810d06f506760ce8011120d0676008895512262574589898512b2319c46288f712da38cc72d89170656164c1df82cb128e24fc00b856318862dfc4568b6d15d6204c5c3876f062a155c0ce8d7f01a6034476c4e5b8022255448987991cf138ce008889e91ef25741df82cb0a82004463388c51e4e1e64257884110ae0c4c3a083571c6512be00885f311ee396c257456f86b215ba68ac011122d25564ae8b1312b23bf468a8e8912a93cc62be874a9a2b004448385410f4a0b544c280110e820d5c45c80071e4e0b2c10483890022345448b456f804600842b74f2780460084193832b129a394c4be4efd962626144ae8959077e00444b68e89118a3b7c44f4e8980223c544834b139dfa3a245894f25884a1242589c0111626241c78ec78d0ef13bf65898efd0eed21b63dd886d07253c660608b569e2b008c0128f2696272c4c2d683df0ef63bf6008878d120d2c4e4ac8b130dce0a743758f1900223c944ba8f15002a004477e897c9e33256458986e7053a0a8437589751e2a1af44b88011002a256478c897c96272564032801101261b9427886e904923c744ba8f251e2a17cc3bd86bd00220ee45898951173e241a589c1e51e622c4a79ac3d51e670e741bc4c67804600946334f31864e0ca44da89549dfb2e7c77e4f27869a0bf278ac01105963c541ea88a29e4b25d42f98011002a01940138067004a) (ReplayFast.packedGroup 6 0x8727d0c0830102021467883ad13b20cac77149d593aa3e7e1d687870eb53e760d28bae9f370b0c18b4f97887e15d456d4f5d931202544a280d301a22b7a6fec39d0eb9346e2cb8bf099af1b743b3828b080109761c5825c96772cec4fe4beb97d60c5a658cb551cda038a59dcb3b13c931c63d184709677020c04080851a363e5c5008b4b1dc631c4193834106ae0d644ec89d1139a079416181b9167531c663889f90ec2171c4f68085010602047cb8a0116963b8c3cc8d1b0bd6175c05180a108420e744ee873f023219044f08dfd1ec531c6042808301023e5c5008b4b1dc61e646388d1b0bd61d8405180a11eba107c2108cd707060e741f7873f06063d4c31d89d113c232c47ccc32f1d0d3d76193834113b23d741618d3f08013e5e68d85c713da020c0408085026a15d44fc87a31f2a0c9c1a6834106ae0d6477189d913a2273416181b91eba2cee6548b3b08013e5605180a1083e10841dc83831f27337c3b34d1b8bd6171c4f680a501461af43638d1b13f228043d1872d0e5e19b431d8c3513c13e460d281d49f1f1a143e84d1b8d8e27e43ca8d1a9f1b089c11281a503ad311e62381aa9f171a543ab4b0b8cda2c2a7c4c989012a0f227c3c57f0e9d3e162be843b0a490176050809f00ba03340854f83868e1d0a7c0c5570e963dfe242866d0cc53b0e76184449efb1b3c1e287669ef7072417f45c793fa1e942e34f79926624c445887f7109714943a5842f10953dde3da895889bb06b410744cf899e13743804f7584523dce2f9865c9ee305fc2df48358f3a20d27b7c6770c0d3db6345874a9ed7229c2834adb8d022b6a699c6711a653da62b5874a9ecf15d467a4f659abe15d448087f719e93d8e281843f0e022f0c3024c358aea30d2675c0a5014619b433b8cea9ec3233c2e54f5f8652242a2e3c5410b8d3d76051809f03b607944e883570c7a089266bc2c3058a335c4ec46b58146028435a4f5b879e3d6409d8ae69eb30cd417d4f57857e1ca27aac3b115d13d4e31e83450e7d3d46337865a9e9f295453e8d2314e925964b283209e9b09143344f4785fa0be40a38f469e970be41cfc39f074201ba7a4c2fd05f2185c30c814709863d1e13b806e9caf0a0472b4f458e961d3c343838d0fa13d0e40789369e8313140a5806e9e7f04e408e4f3d874e16146b18bb9074a1d621d3c75b0eae0e9c5dc4f3b95d20ed43ad4b7d9a5e21345be860898d71a2c635412d9c9e16ec2df84f7025a2bf279cc3df0ef53c564ec801312293c363ce82bf0e613b0628e87a70bd13ac602d88fb0d1d3a5e4e68013117d313635f8a4a966f076c31b89f10c82278459b87370c7a017c03086370d6e020c042877907b607f40d48f3c966f19b42f586bd0c4e23845ee8c4d0c0900460088b369a0b004468245818022160202ac01100a934360088d0c9b8f00446e34aef80222bba233c01108cd380e0088e029ba700446e94bf580222fd2044c011011137460088dd0810f00440434035802200d2045c011011500de00880368073004401c4bdb80222f6a46bc01111ad1aa600886a89ac700446b1469980221a625d7c011175d307e0088c1e977300445dc492f802224ba175c01105d52cb60088b2c80df00440374aff80222bfa574c01115d12c060088b009d13052c09f837c97d30ca45f44e47896a125a5e9c267048d26d61dc8bd2930b26143cc8906930b00444c283ad0112391c4da8349058209c43ac49b58022391c4c283ad0112227441a8759136a09c426282c100de1adc0a481cf0601391e1d6875b00220eb4723889d1d12371c4c2875900aa131435b827505f13a261d68e711c8e1082738c3ad028a1d6a733c6ad0eb126164c28e47869a241a720c145032538b609f811c930b22743ce83ad0eb200444c28bb89183133c4604d418b262d425c1c2fb05fe0d440ea49b58022227457483b5120e0d343cc89858eb6052417d438780220e1a4bec7850ead141622084390a090a0e0f182830c4d0e1e3cf838692f306dc0d88af092e3004401b803505860b1448a8d41114525b619e832292cb3b6418f4961818200924aec54b0e89253631e87468913122459f48898f061de23c5c03d1be6317423440638e221792012c43f1706254200bc03d0f1500464b28011004a261403189070022005c1ed8f3a80c700944c2806312fa036e3c68d8a804b036c0128971002238b4031897d062315143a240db8022244c031897d0f323902049c0e1063d019e1ed88e480c70044483888912c2024c0088311122e25b40128971002226d4462843f00c622e40dc806711b623745c987b70a4a15842ba89130f32391c3ad4067804a25c421f80111d6225441b68015018602ec3428e6680c700944b8843f0022018c0338e89002a17ac06d894d1a3e1814489866d0b121d5a4a6c02512e210fc00889b5118a236c5c9894d1dce22fa188c7a5062125460dc8e970e662cd2444c97d1112004400a80db0e7d227e22d847c81db033c076478b88aa11a22b7c66d0ac20fc2200c5eb0c4d08563c1877a81270044049891681b700944b880110f321e3448981351309024e049891f16da25f406d878b0ade227a06dc011064e024c492897d136a231400b891f16da32cc0128971117e0cbc4a88e8901b60054200898481270c9c0128971002e00444be89b5118a024c4708931042a)) (q (ReplayFast.packedGroup 6 0x24c43b7413799b630ea05cc5751876249c4788b27164a247c4098d09124a34bc49486770bda2b6c62d86070e021c0c21c819904a213ec13e8ddf15ba20dc43287af1662124408a80b91df60e342db813698fb294c3688a4a98bf017428e854b0e8a177c1ac8357008e2d246854c4d859630b261aca3f059628f2616cc070e95305653b8a73144e276c52a899f13a92f8653981b9144d26964d28a2497a710fc6834bad94da0304506458180ba16025abcc4d14992d2e6da8cc9152528167568ccc940307cc18e417582ea27624fec3eb13e927e62d586e90eed27d6375877893e30174009891293db11fc24084bb089d27960dc8b7e93c3011411349dd808a08924ecc2a1010b017404249d19b6a1d2a003c1ff000d0086197802082331d8408c40d985aa0362377c67b19111bb602e813b00dd162e37680910ddd161e2c3806b0b15001e3b0800692f300744bc4505803a14124e6c2c516ad046616a811881b31d8406c4989805e39424a2c2c51e31230604c8cfa8fff17b47a847bf8be631f235ac09d1181171e19e8eca884f069c5e940a380ba2f82042c013006d020e40188b681030d1c6d8405d93fa1ffc04280830102109c77180a313e201744f089fd13ca18d42e389ed0d6a0d041ac89d9139a0b0c060894514021efc2ba866d0c2e18540d6842f1baa32a24a2c9fd014627c402e89e1113b18d465746b58d6a27f2419c357197d1ffe19386b5814627c402e8cbf13c1109e05189f100ba27844fe8319869a32fa140c2cb062d08b61c180b305f501860e48bae80bb017422f80610895040e2c98765126e233c02f40a1875a396a04ac8771c39017e2c985650b7501764fe85c713da028c4f8805d0c2a02544fc805f00c2028435c89f50cda186404180850de208b41408a051cb2227448181c902050a063c08d390a621cf2116c0a313e2071444e40a1814627c4336869b19d5017605189f100ba30544fc409f81be0ce41904095814627c433686a519d5017605189f10106020404289fd0c6e27444f2809f1196240c49980951dc633cc05081e5010a020c0408ee30586171c4f68503014627c402e866d0f7e280434d8c8d13e90176042808301023b8c4f280a313e2186c0d6805d02ab00f45d68ca881432744042808301023b8c2e389ed0a0627647438427007a1ffc449846b08ae33c450286c7045a1d943b3870902c20a047c4409593ca274405189f1010602544ec833b185a2ebc0e481f712ca32ac17d833b0b8e27b45a58cf11ac2280450285750d8e3e5204ac5c713da279405189f10a06262404a894503ca02844e6832d007a2d2c50087bf0d0e1a242ba866d0b96171430d8155030206b457d820f10662254235845715ba1b2c71040a186a6243450286c70ece2b9435a409f8b8e27b44fe89e5014627c431b89d10142027c458810306320c9c4ee832d139a2d2c2a48a01021615d458649dd864e279405189f10b8e27b404189d9185a2ebc0e48b4b19e207dc4b28a01140a32ac2ba86c705f635847ca431993fa028c4f886370206349c42c882f1a5a171c4f689e513a2140c18c89d91d0e0cec616803d1be610ec2198baf035a0724109820f12ca0ab40ef80cf18be03e218cc0a313e218dc4e881e50632273401e820f035a2d2c30d8a010cda1efa18cc0a313e218dc4e881e50142027c1a985490212033c18b831905961ad61dc86b513b9040e42c8d2d13ca2744050809f010602040428ee319e6109c16181e5186a0c5c4e680cf0a923274081442793a2021404180811dc633cc2e389d91d0e030401e80f9019e33c41a08005084e2772679c3291f3133ae3df8a009923151c2414c638c5e2d3a3dfc9e50b8e27b44fe8c91069a15d43df89251162028c4f8889d0a5207246314c91992222c449287be9923021404180811dc627942e389ed0aea310c4fe805d80ba27324ccc38913313216060832b05dd01761ac854900b9314e1c4874c989f073c1a482f8988b0d6c3a14c3583ca0b0c2e389ed0a0600f441788591a4e084410783171be611ac15581af0846115c7ae4b3b8f1a1cf2051cb3b140a27f43c680a2983b17ac61a40a393fa307462280a3139a0d6402e4c4593fa028c66289cc988315443224c1d81463242609c1a703a92fa61d1875c971709143324b3783e20c722ebcbdd17222e2a051cc4f0bae280459b80a3160e249c3dfc7bf0e952cde59d8a050d0233ac4fc49d58d022fa22ebc9fd1676281462785d70eae1d6c7d083830cda028c46e87b70106020404283ad073a33c477189dd1a26351448581ad13a20d5c59b47bf8b8e27b42ba89e4842f1b7c3c880a587aa1de2051c5d7042e27e459d8a05014617ac60e80a5013e31044f08c13166618143df842f090618fc4e88cc713a9304e59d8c13140931064f2821713f22cec50280a30bd63104609c66d1909028e4f2821713f217ac59d8a05140227f43c48ceb014618ec62240a3967628142fe80a501461cbc36f8c12842f085c627cb3b19e6281210bc9fd0bd63e8c50086810c0a2f240d68083010202147d28ee3198e2744627821718a61d027d2c5eb1f462804340860518a62f427d1cb3b140a175c4fe87810eae3e7c33685eb167628140418081010a3b8c6638b330c0a27440d68b37042e313e051809f044219046274217842e314c39e4b378146027c39f8741166e) (q (ReplayFast.packedGroup 6 0x4236823876496072b1c5698b03157d422e64a86c1176d42261618a6318ae289266dd04719b5421e5688a3b1fda29a2824d049147141e683c8a98a10b09141c04b0396062722841c3bf19722b92840ca23193e28f283fc54f1d71305660a8a3ea0fb3fbc2e5907b950e40545145079959e15d4559507785fe0be41a980caa0eb033c29e5073867e376460250719c962eba837c6710e0541b653b8119149941ae53a8119149539467288a4c9283250453d5061a0c21d924b6c035006e25b219bc33705f1096e384825b0e010dce1b98371050e08da6e5c13d1b9541a63088ab0a0cf38544f541bd98ba06f2832c2cb14c9415e54a90571539418e331829d0cd141863638a63138229da82fc1ef0355417653b8ced1499416e52f813514c5416615a8418a0af04d454c5055826a2aca829c41d08320d2c720505187120dca61acd13186907d618f831d006a07d42c0504f877e2962826c1b91449412e53d83bf14cd41260dc8a50a08f1b1c3688ac4a08b0d3417d504382e61602820c78d17a140fe53c8ced149d40f653f8a930b962a6280fd03d203e1d2a81ecced149a33d4525503b8292052c17f5031811e40c281cc33705f940de1fd83fd0bcd40d65368a9f0232290a6a2c7931a8940ce1658eea9f8b0a8c7e2503181220fba817c79916a940b63cc8e6ca0570af46904ff59fea2b42814c0350a7911d655f8ad508ea2b4a813c2a30cc540965658ad7153e2a3c5688f6515713f561628fd49e9f3d3c5135023896a112a810ca7b15ae0464528501f94ea19c453b4e5d8be637fc72e501d949a29045238a4b1eca290a80dc2a714f94066368876e97c32f8451f501792621da280ac1e50c21404e408873498ab2b045648c55159d11d609a8acc88a311d425d8450889b11bc22650118da23392806c9a9201a2b02807c29f047e06aa806cac90cde2b3a805c2a305361992003cad5146e29e40038a4ea0131e9c3965005a00a0a9c803ca7d14e604d453b5005854e29ea5c7c2c5171d400e083810902820332800c5f30c4d3d767ae8a2e9fff1f0454b4ffd98823fee19a82f89ff3388c30489c9149606e45194ff786a20be20aecac1138627fc51c8a6714a20b0c0ae4ff59406271c51d8ac314a627545344ff395a21f045624e238bd6388a7f8c135155d0d3e17c82ff069e032a7f7ca5714c629846af8a5c9fdb0b0c7754feb82e605b41c04fe980d601b41db4fe7821636ec4d64fe58f4e35125e6c3bb077a2b72497c79f179a24ba0afc17f0b7e057c07d4fe383c61b543134fe18b4a168447ec01311f906863d381a0940b17cc5024fdf856a399e1eb841e87670ecc7334faf80de31047d74fdd811a023c378411f827e163408f84c5096e3d32601c51d18053f6e1698b869fb307145954e19822238627ebc5ad0b5602127eac38918a62fcc1b8436786ce1d6c1d880549fa7037c19f832291131b9c4444fd183e60c8a7e7c2b504393f3601e8dbe9f970f3c1bd4fc98a4217a27e3c8031df20c927e2c2950e593f0e1ec80a3066a0f5c2c0832098bb208c3ea446988d231742364fc18dd21dfa7dfc06b028214842f04fbd975e032c03481d49f771fdc6c7426d84da0b027dcc1c905f93ede1f2877e9f6b20c42e0429385260b027d9c4c50f323ecc20e814500de09ac1bc4fb3898a09c4037813f06f53ec61ab841908360aec0a2806e9cf31b6473c4faf81920bea6abc54d013e037c7258d5716ba028a7d6c56b0ab931061d583a900dd000e0018c41066137061d28dc48f0b1e146e047c18da21f046374fab83860be27d4c75b0eae1aac6824fa78482004a7d2c7770ef205dc2d383dd00251c8e39185e29f470e6c1cc806e9eab122c57e49b9811e26e279ec79b1e793bbe7778ab480bb01747aa4f4180ba3d027a3c05d1e8d3d2e02e8f4a9e7b017479e43a780ba0e9a7a4c05d1e910e1e02e8386802301740084d0580ba341202ac05d00a9343602e8d0c9b8f01746e34aef80ba2bba233c05d08cd380e02e8e029ba701746e94bf580ba2fd26e8c05d1ba1004e02e801291af017446b46a980ba1aa26b1c05d1ac51a6602e8698983f017460f4bb980ba2ee2497c05d125d308602e8c2085d701741754b2d80ba2cb2023c05d008d012602e804896430174590406f80ba01ba57fc05d15fd2ba602e8ae8960301745804fa184c221b2716c37f06f205bc7164f6f8bda3dba7ccc27303ad3e5609e811c9d9f01747674f898b1e1dea5e3c05d039e2f1c30c84c31e8d3d760f28a5c9ea3178c2f384bd0a413cee6668b1106293c663d08470873f01741cf470f81920d2c17d40638e1e018a768c05d1da10e56338807719e9096622b84f708d5057619481e50bd606e430488d311ba2ce457587c70f6e10043148313062e0a0c10582ed05e2136c0ae825902621f741ca4ecb8eda32d420042478cd2198c14e82469d0f017400988a29cb7017479d87569ad301743528d6908cd37561ab8d2b14a6253452687411b761e646ea494d86ae1e8c4a64e518ce2292a710cdd51499277631f89dc9bab292409a8a509a8b06442f34d0b8dca1dda683c63f0e6133ee15e842099e705dc2f244b389be12ca678c93115c933ae1df82cb0635332629085de995f0a9c51f4cab80ba17440c786990e5930a60f98c28993b02bc08b4c8d824a261a644c2290cb92c961df85b79082) (ReplayFast.packedGroup 6 0xd448b251a5955e2acc5418659156135de1a28d76a34729f454f8ab914a60b148a351a1868a33828bcd179153d28061f08a00a33f297c530866f14c545e67118ac315722b44547917915952ec606f8bb0a33b15146bc519b806a00dc1905199883e10648cbc143032532e665c8766925b24b43a749e59476279451051959fda299a6d8c3591b610676458890f0a4a0b3c166819ca3270b3c3d95191839243ea7a5c353073d2f1e31b8351178d0e7e1cf8f4b05f60744064806e9b3318d46cc426984d209224f4c62f13d10fa61f4877aa31f15dc8c6c1810b7d31162a886411889462e3b4876507721af45fa5189858630b282dd05b14cd461e82b8a9e9c030b2c70051858c722f1a8c1d17f143d328e5bb87f71945334e66985caa2f70fac8bd4fd18f4e0ae434986e30e510d0e1a18fd09af30d5c6bc518195861a6c565515d8c7a45722eec3570bba25325fec7a10c7614745fe460b8e5e182c39449f587ba27d28bfc3590aa21d128bec3dd22f71e243738778a2f31afc8b4517780262342899c6bf152d42a625f8522a12f0aec0e689e0a0e723c43f541898a9a06242f14be78a322f9a828c0c30aee14a27adc68503762cca7a2c761200938567788f448eab1d546c04d698c6235a2387c3ab0e1d02c616480b0984f1be489943a187423d6a1d9c79b0766358c7d4492f8f3e24bc61382ea931738544c5412d9c2a04b22eec7a70bb90cde19a83369ff317f47fc4155865e05527f3c09b21513efe1e890968827104c8394fb382923efa655cdb11fcd1d563aa8fb298bf1e8c62f41e78bee079a2e9c5d319553f8e2f98fe29aaf0ce46ab4999858a266211cc06904713ce62d48f38a0571ab48154fdf858a41427d2c7931f493c9619e8fde9ce3100c738449f893e3c927f0c33518013cfe2d18fe082cb059479f4f4184ee3d028bac2c50aea301c67649e186aa27828b9c69b0c2d079e36581e70c4d45c63648adca2df1b540f59000a2af1a6c30a91570c2d45b67118840a2d724cc458914aa28f451c56151698cde3d8a8b3c7311102147a206c2ef21e6212219bc1cf066e103411351659e92073c1138223056a07f2651cca32295458e0e783369e9307247a4516185461bda8afc54f22bb0d6c3a3515b8cda1c028acc1c91655455e8119063a0c6109c334515586a636c274ac1ad1d2938a63d2854f1c51454e19d873ea2a3150439e514f865e25822eec2bf044a089c0d28f9903ae108413a85dc933b2a545218a99133a28aa82acab7155e415455c514d8276032a8a5cb0d05f52cf62f58b3c9aab17ac6aa5149898a12f4398514794a62a3c51d8021144145164818708a2870ca41978a0aa2832c44582513f923e1d4289ed06d15a144ee2a58184a2730a7c0fe5137959e1b1c56b4b3d8372030459e51358d023d7a899d0470d7e2b2a446c88d0c4944c621f8a8ea25f152c75c407780ee1d2a896c681183944ae090806ea2531e346025127887e33e25f6c43f05f60be405981ad17d933e601e83bf065a33e2892ca731c162922827d04f14d9448e54386d1151d448670f8ac2a23f2a5c3688a9ea23b0ca4527511b839a09e2881c0c3220540e60e79038a2332a5435f87fe827b04f4037511794b228f46218a0aa22b17ac52441cb83960cda889c79318093ce63c98f38978b17cc5e24e31802638c445d51118576105a66cc1e50be6241466c4f5f85960e247af510f802622ea886c3eb0ef1442e0c785e4a2130d5420f510787060e7417782c514f944165878d090d96100413f87029bdf1b2c37d8def15b9440e05d8504a20317ac59985050c0943fe14c81a903f938967058e24a1fb158449a85e11a1213d43804fcf83de3f3a48ec91d043943ee12281aaa1f305040a182fa9fb73f6c3d650f78a7e179a0b5c17702d543d616185eb1d5a348a14dc29b06f543ce1628b8699570ae43718caaa1e323ac46942398d321b8c11c50ef9f460f4420e50ed867a25b659b896ca1d729c41628a46a1d3027404c85c484bb0b84295409584ba0252873c2bf06921e9c6208418a1cb1bbc56c830aa1c7292c1c48a74a1c31e9c41450df807e11b286ec3550322108286dc3350639435e750868d21ad436634590cf21af2b6463444cd899a1892283c8a50a0d435637182b907a232ac20e41f5866a116c7e181f4a1a7078c36e8400a1a300c401786289f0f0e447c34f6d8af23db2609c2671825433e220868b0c093c9626a8f2498071e9c0c88c02a19b0e743af50cb8a3a14fc2ef49698db625a2864c1b91edd431e5188c9f14bd43165b6908ca1873f0c18f50c191e224d285fc57f0afa1f42577c1cf15de186a85ec60f0d3a3d1a85dc0c9060142e626784d9120632cc3df50b787120b141b750b5865e03e2859c389185542c6372872ca15f0c1c3b34faf86963eba763c6e31d8d42b62a18fe4a12b0f4484a50ab871e1d3a854c7dd10860ac2853ca2f1562348c52e50a586f60dfc14d8248a1470ca416181e502a933a66749000a1432a4c2818a7ea13f176c20e509d9456079452c5029807240a27ffca2b14b207947ff4ff3946a298c0f28ff2a137107439c8416a1331e8c3a04ee99dd21de2379c4f10de50db61b689c514950db64e2836d1465425e1bc82910831425615c841c8e471c8c2f05093948606e4515509189c613c4396508f8f12353a581c3831605)))) (q (q (ReplayFast.packedGroup 6 0x149e31e8526a05340a48bb8013122e3b4416a80330b02487445d914f1d2e0d642a49002a43b004c317844aa053004c01c8033186e16bc2a29028a337004c1a0919a986f152c31d8c36a437147423d48e38f3a238a90cc14b0b19485e25d84c10bc948567d58524a4273e7c8fd8d65069d3c1e33a8f06a42302fc294520f87062c4a906ca911556142c69b520b898240ec2c44ec389de120247dc0b30fdf14a454f47bb891a1b4c32d46518f4a152c6bc444d8f4639b2062c7f716ee2c4c3a5852504c204c425687d10f76016c3f7888311f6194476180c505be482c22688409d87002c0548ec28ca32ddc29284ad107e10fc219868f2416031405480a7108219447d6520b96ee14942568eaf04021eb263fc00b014e3eb42ac84d509252f065e08c7ea4132b5c2c98aaaa40f22f449289330aae15644c58c549bb7376c56b52059a4e37ca8c6ca9315c614926eecddd14cd36166c28ad6a3032a8c555867715493f3e4ac852b1f572a3421f8ac09f1f032c0a4875e965711c45954ee78f424542770c08301f92dce31e8b729d672b5c89b87649b87079422b86c90c5531563a5874f0946311e0938fa097f329742c98a5a979729c453585cb14ed17be2f78ad495e71a0c7c745ef88be44c454f88b10bde311c55c460d8ac62ab22f7cbcb08be44c454f8ac3116234bc50189c713062b4462a8ab917f22b5c7c286810c0a18342f885ef03762bcc2954c55953e22c4623caad0ac614925fccd2f153e2b0c32c838715952f2e22f913117962b0a5eac75b0d46358a5e5ca9f116234bc2f58b35037228ec8af8ee714412c0e06f900293db333c2018e4a8e3f29a40f283290586280c4e3874b00ee249442c8bcb0e3e29a249dc1d100dd246e5618acb0f322d4c8c08e031b860baa37fc0d301a21bfc235890788aa115c56f46ff8dfe13e43138ee10fc103a616188d311ba2bac3e387b71f36083c07482f08bf71e8c5ea45678ace46322fcca951546158c557450b96962aac55b856315390e963ac8757074a358a226ceb30bf21a3a100c201058e1a3c125c5fb108107f62a3803681930d5402281fd044900de1258355008a24640c380370192113481440c9806e092c49d40378192011401b84ed0c7218fc32085ab08e91146551844f826a2a9a01bc24b1232061c0228355089a00e40228355049624640c38037089b070c7e78012806f01141aa8037013e11343208906889b45944f640c9819248144c2424b8a8e0324125920500690d3e262858884972c0c12580dd06aa01141a780dd01be0d5401a81c31f9e24e41f7434f87ba16044fc83f71f5600d2125cb030a8e03245fc86410c72037431f8355008a388c01a850b038610bc228844d1236113c7e7806d0b0211d41ea85ab04963514279834f0d7a0e0c62a88e1188d03261aa80c9031a373a581c0dd0a8e0d540228b030a1518465668611158d31565ee87f724063152285c03503863f3c2c0845b08f6142c62082f896072fe431c842f0c82037431f8355008a00d40e18fcf0b0211d42d58fc116060be2902c1c3075a0d3a5fcc0dd0a8e0d54022803503863d245fc801308b627b2901cb4b0e9d028e048808d056a08940518416a403151c6e74c6197ba3dbc3fb85ed18c20b7442051ff89ca13c42f351fd815204c457851fb875a1e643ac51f98b0634123b9c5050a551dc63b8877302f1091e686861b03a2072412384b700dd054e0a98151062944c654f9131158547be8f78a9aa3ef09c413b841c96472c8c7b951f587ca1dea798c6871e6144260c39108a21b1b9c886499d933a29b283bd03b20ed42fe77890bf1c2947ce36591f283fb27840d281fc84cf099c12451f383d610028f8c43b15f947be545843f157d2b8e5498ae3155d07360e6806ea3db106420f8fa3188209dc0a183b6a143428454c51a5a34a2a4a8f5ce4108391f2634085eb0f9147a61868ac0a3cf3f740b7877e92330d5448c4ea38392186a221c42308863a8c43d51e582fe377a252c4ab094a16ea8f1c64323c3011c23e51df87ba1bac3be51dd865229924d0c7dd134120864108adc9b9b0aec6e64c9789ea325a68ec1871a39476e5638abf0cee2b4a8eccd2f179141663408c729c9b0d5c3c683dd20b20ad43bd841f02863762225cb2b1c9a074c036844a9f7b1e5c39e498d9f7a26328b4c5ed22d1475e3d18b6099bf337c3b251d584ca0922134c2690701474e11d837ea1831b0433785ed0cb643043b351d18f3235228e7ca490586297a8e6ca9f151e294c51d8a21229e2b0a8afc7a10c7a457a8e5d14d06fd47261488378a37f46fc50f51c7858647160f28cb8a37707948dd45dd8f4218f42ee915f0091470e13a81d6a38329cc53e8a77026a29ea82cc35720b105060a08420a10f2b2c8438a52990b0b0c64251bf943604d450b505ba0b629a28dec1d105fd46ce1ad8dba9c433884529519981820bca66dc2b907ae466248accdb0e9524464b989b713e62bf2468c96f136627bc57e48c5898a1ae245fc9171172234445d8915122222fc8d988c4a3771b1c65c51b9865632a26bec3570f4635f28dbc5eb1ec546d63cc87551a910ade15b81f304493a4e7498ac085370a6c1bf51b3858600828d8ca9d143e29445608a39229e2a328d7c677149546b60708580a357030407e4523890211fc25d8522a3530d6c5eb51a78c6e) (q (ReplayFast.packedGroup 6 0x3d866b287588047282c0118a188ed7298c56280238586008a2c4c58700760d5c1ce8d810f3219b42628fb10b120ee41ea814508420a9415f876b155a2a8455386c71ec235ec5408ce1236e443a7b0caa70d8e1da449a8d091e0a35ec540476b8b0e00ec6c0866d0ed6161c3cc83570ac235ec5418b8d19c20fc460d476b8b0e09ac01d87991b0213141ce8fb107aa0f3c1ab876b0b2629a45298d7b05863e7c670910e8ed700ec91785610b0e09ac3cc8d81098a0e747d883b907aa0f3c1ab8589028a108415f876b12661da45348a53058635ec7cf8ce115851dae4588e3514a6293474e8dd50ed6151449b8f61148148be2c3826b0f323604262839d1f620ee41ea83cf06ae16240a28421057e48bc50d8a091416288436382c30b261dac5a889331432243c5a985eb142d48be8168586a45b164c66e51b9858646e24d0c599134148ae54f8a931522428402f522986763d240e789650a662fda913cf771ed107060e08549142a00f42a48a1503fe32cc42c882f21f229747ae832d20d2083c0d68cd114e2378c1df88a3157143e62a4873b00c214cc4b24deda1f2064a0e0c45f03fe26b48208ab91bda0d345e881c114ba48964f69223869a20865d784038392021a0e0cab919663b5416a85fd08be07fc4d68859105e27ac4d781e51b86327c399922305560ab42018a15007a0cb4107895510420702201c34d171a2ae442c88b10a162a4c5868bd1069a32ac083818d030e100c067811d19d62b9c5385223957232cc0f2862b193e1ccc1a68b8d156e20bc4589223065a28542858a93244a06b410684630a49489649c8a7118560e0c17c522383ca21644178211160a082c01e83bf035a285449c8a70987b25642928f85017e02dc61e5221848a0dfa612c565184a363a885c7a72215487e2fa8840a43b0f7c1ee8032a39712fc35b519b8e962b5a8bbc593152544ce5418593151d443e5618aaf0b262a8a3dac7b50a5931ee4ac856b18f542ee1e98378a14b0f4c0194cf394b6158c52e408b8f322e82044c79f031633cc20d4087810e022c044803296e33e8c1e9841c923306442a6891892a303040dc8329058632a45b88950a0ef0d642a48746a05319b43408d8115ad3e7e2f585fd155a158c8988d5292371e8c7368a21153e29a41658ab90f462ab42b1891b14a611c46318a8f1aaa2b0a48dc56305960cac6ac81af128a17ac2f981ad12362b5a78ac79f05d6106a77fcad319be2b52771c78d16c13b4613282c09d9f0ce47254e97851e04b2746c813123d38c62d685ab006538b6016802f1f36266a147c765051e1da25dec3551779384e41b87af022a0dca6ecc5030aca01da6cbc3d5236935c60018ba097ab0d345c1c7a50e8d119e34d87570c2a130423343ed87da00ca4f8c75b0b0a371a4c4d133153126161a68b8c92e310fc507493f86760bea48bc2fb1826472a135c79907461d643ad84c511be38b4135806f20ee05240d38b82922713b429148f796da204c47b48fd8ac637942e548df87461d643ad8b5300aa1ac409f903b0392429245dca610cb2297a001c781069a47ec1d690411f3e000c45d892f0a961912001c3ad23f60d343c08003117f015430790ba917722e420d877b028a376245cc3df07ba390421082710581228e3c689f513f2215642a801291331a046c748759b2e2a5242dcbf10db6136431546ff8e660b1c16487b313121f8436e86268b031a6c77f44dd96ee3a3200ac015074906be2b18b7e8073151c48c403380263b3a014c2bf0c7e35c200acb0117a9004e01c88bf0e6e466c78a854111be004c019854522ee152474b89171c26158c00a88b90c6e22ec21f83f10a4a19b471888b712261edc3ac8383075a321477140158072150446f8013122e384c2b1919b1e2a152474b854522ee00cc00a889910ea00a401e832d03ca137448989851dc60b0c0608e3516fe24fc45688b3035e2ce45758bb311260c4c1088ed70dfd13768cd8f1503ca00e42a48e97065a15148bb803d0a82237c00989171c26158c019801510ea13742e589711196232441787f704221bf46c744dd8072150400989170066151400a88df22ee140c8cd8f151c26040c47e85491d2e0cb40f2803d117e1cdc2c0858f1f123c7c1dc88a3128a378c771885b175e2ecc26e49718a06158c03b86890d0e3d9401e85cb119623244588d27196620fc4ac852504b23b542ac8557024a02dc219898682071b1c08148bf8b0200e42a088df0a8a45dc009891700660054709856312ea27c469b910f1ef23cdc68b88fc8b5f22c471a458180721cec8cd85410a9215140098357069a112c45f408586820f6c19140398026384c48b80390b0214f404285a311be158c2c78033002a1e347368bd11a562d5439e8e971dc60c9c1ab8f151c6a0b0c5bf8ed116ee06e4464910f0c6a172c8bb40858026384c01c85810a7a163c48b8033002a23f42d786c70f4a39b475f87411d2e3b8c1ab80c102321d9445189331162256429489130ac23522019d19b1e2a004c01980850a4e40a47098971169e3b8c1618057122e27c42b58c7122ee3554225910e92e340a4009862f117617ac31d917723363c54709805713e2245c2b5843f1aa6350c4b882cb035a3b8c66888a2a053021400980330a4e1e8c8148ee3069a48743178cc51319487604280130066149c8148b4f1dc5) (ReplayFast.packedGroup 6 0xc4c79e8387186a388c8b6880d10ae23845c98f4f205a47342a08b8d064e15bc89090c68adf30441df8b051452288c63c8a06862740b418945379aaa2902189c31302820bdc010863b0c7a304429b8c35058647446c0856f148114de13980210c7a18ec0a083130bd6015c8e682f716c21e54420853711c215842b18e03214d0c4e0a082f7062514de13980210c76050417b880d1aa62e4c5718e7d06250506010879502810bde1a080210f2a1c743ac875705ee0fe62c182ea85ef1e5401083410e3a1d5c5aa887d19b638dc58d84bd05ee0c7c29a80e10a6e00cc72084f30e2e107a17bc273004218ec3ca887d00ae18f41a082f7239a1c746c087570ac20ee41ec88d50d7a1b8c7118fe1221e0fe44068d53172639f457143f987f243ac2c98a8124c229127f0c5b70ede43ac4998931116214948928e7d887e25c45408e3514811c76355871d05d62f6c21048d58f2a1d643ab8e3707e623520a0c34d075a05043ac4de3a2ee2a4217bcfe102820bdc5d74c59a09e2a7a588c40b030e1b8c690431384e629248e78a5f0626015c561431384e6008431e8a3106520794588831307720efc8da8a72962309cc010863d146207941948b11155e2a8c3ca885716ee39cc71a8a9496233cf41c38a7315760efc6f18b1118dd304651e8a2514b2282c8a78a5696c3258452d4b17955a2a8c5408a2d142629bc548912714b525865518a81145a291450989511521175651f8a6d14e6289c4b08a6a80431e542ea8bb900423042444c08f011a1bda10acb17042a44341f6460b84e6150402b91a287f3289c1628a22842b22242d48214804317543ca860b0e2600843bc83f90e7d00862ea860b0d5a09cc34a8c1f0ac219b43ca84710e7e1cf45a783270a920d046be83f9236a30d40108e7d186a3164521904f16c1316662c9147149131667118d592032285a305cd7d00ae182a5b0ca9517f628aa305c5d50d2a09cc5a787950e7e1ab45dc8145027e307c7a085610cda2d849338359239a1cfc20e860b20620ee41938c59221e2fe491a8593148a45865fd8a2c8c1745843054c59883a0ee47119263239e0dfc1148c590ede448c63e82c307e2296262cc933126222c4476911705863162933c795172d2d863ca8b60a4cb2a041f88a90a4c74734711884112624064890910f0edd40663f58b070c0e40648495261858a29b48a78a0ca29329f41628a5293cb27945295019a032451e5258d9b1481406680c8a33140e17b46ac501983722dfc50c8d9b141d39f655c9147153d008651e8a5f144a297473e8a570042296262cca4b18fa197243cc3bf203117563ca87570eb20bac3ca873f08e710148a442738f2a18bc35282730e7e10143ac42738d4a18bc3ca87310e7a1d5c3ac85d52292052c8b3806f08e609cc62c40e794460cb42b185bf02fe16ec27b856712a6265c4e9885712621da414783b915ba46d45289207116214a429280b701ce10cc18b82cd0f5d20f63c680a489ab290432c8a42893f135411a883d10f201fc2ce849e99933d4403581451991497e0c887a70841336e0468cda8d77131413a86990d521aea5dfc31f177e059c6f6525da21a495292dca330cee28c2132c417239209941bc51c9a3920b0267dccfb1ac549662a185e899f70ebc67d4e678572399a92bcb8711a622b474f8b34a4ab16a4602525383221e741a583ad08421c3c15e8bb91ac6493a688ca2b21263442772c1910a9a17a20cfc5f71082067c314497192e22842123c69b048e3b92928c32d238947962df91e50b75493e1d6924d8f3e1d7a925c75b069e1d627b0c3b51ec1490e3cc83ad1c06490c6e34c4993f227f4350cc490065170e35085c2996b32d464f4913998a0d4c4f645239226148c29e808f01c549267a18558a0f732cc83d4f8f8b26330217bc2f71f1d482e31b8c8e82830eb45dc871d02820bea71bc7571c6e1d624becd6312f9091e905875c8023237c34d8e5b16a600440a582468b53169c2d450c595322a5c3cc878d153a2a7c6af8593218a23fa590cb210a79491e3cc8b9e9c5f1a4c71752458836108414a82c0a487052482245c38d362d4c3ab814b00de09cc2e146a18d421d5c920cb1b247f13042c045a98b5200ca902d205119548f63d282a68e3f2ae46ed8a8f0a061c7a723c2450c2a48e47238f4c8dc71b843718032a477076c0f28a69068e037c19044cd8d9213343804bfb86520b0c6638bfb1609329e1658ca6a473199427586688973199433584b9092d48de6688397069a245a91ac7a31cda28546be8a2f18e22a0c523914f152548ce0bb8032a4630cf4002521586b22e328fcc3571af52cc62f584390882007c65980530d8e1ec448790d10eca067c4988935107e23b468485590aae3c4405784d30f6620e444d84930cde422c5938c2f16613f3e55e8cc1150927c672d91f913e108b646588c911621fdc7e7822d1625419e2c4835f06ae47446bd90670c6e326c5eb895313a629145268a51148228242c985cb1196232445887f70a523e143a58b13017e3e82833c58923a20d7c9178c47a41a46dc5d385cb1cea419c4bb8acf1f3e22c44928d250e963e845894ba79196232445887f7107e485464c8ba71f0a1d2c589855913de311a906c7610b26443c553920d150148be5448a8d026a2a128dbcaa7241a2a8a7d8cd7b00913e7e5448c991579))) (q (ReplayFast.packedGroup 6 0x29145218a4114a6140c2b185930b9623f446588c9119a2924458883f1a1214942948557086610ec05f80b7001e1eb445087d110ce288c4b8c6371fb1219e783825b0d9a124a0ecc59311f9039e0b280210a16008c0438d7d01ce18bc0ec8a45148e290c5298a510b263de46578c8b2316292a0ecc7a301ce18bc39f8327165606b440b81650042142c0ec8a1f153a299c391c2c316fd0766011816501ce205c3d1862f165606b439f83270e4a35f4010850b010e07644b887231ef2219c5098a0d0b26322c8c58a1892e3378c536909d0f822a5c3498e4690cf3de45bf8c3505862fe4645918b14c11c9655c8a9f155a288445d8a688e4728545418a2f14ba3d74161815483b335f415340e781ce14cc6be8165004607641a08005195e0a9c27044e7945e453c55744e194da28345358a27229e29ca0ecc165004235f48d88023239a142c5b081d913a6265c4a98a09148e290c5208a490b260a9c64c8ba71162463c90341d99afa2d840b280212362008c8e6850b03b2139c8a18a27144a28bc11cc3bf1dbd07666be8b6102ca00842858023010e08e48e6859303b224cc458882f222e17545088a7f213a2a541958d1081cf35f43d181650042142c011808716aa1cf43a0862f064e47345b080e709ce13842c981d9126622c441785d5142229fc84e8d1115291756621852512e2285a0ecd1cd231607643b240e796c2142c5048a471486290451e8a23149232bc2c98c99054e07945bb8ba701cd139e8d881670712175450644e18f461cf43178239a46a2aba0ecd1cd22464484368911f182228cc4a88a1882cf30d465782a7175a24b20b2c023010e150410487a5030a1d04193835702ca008431791cd2362138422e81670b1e16940198cdb186a139c0d681d900da125c11c8e2322da1cd442b88e10f6e3d3c59f89a51c56288a273cc350066021c6eb84b922da388c4708931121e1cd47a788670f6e26941df8ca70ede076c63e81ab045242da0b3c0210f4a08242a0853d1962059c39185e70a361c9490c8c0a89c3023c2d0851501c614f42f385df09de10440c7858d098a1cb20b2c5410f4a1d041ab820902ca24bc32241658a821e94270874106ae08240c2802302c91386047818b0b4a3d420b2c645064e038c685853d09ce117427090370bce177c203818f02ca158460b858d06f6131461a861b20c606b438e9021203e3084492891f109a32cc5b68ca91e9e294c51e8e9d15c9342e32280870b1e16840198cdb186a342c25c86bd1bae06b445c9021206a30842b58e410c1e155c24290629c8322f441f884d126232a43b28a529c6f2a9c50d8a4d128a29da685cc35210e2d448354d039fd2101c90c8fc899b708fc1e88c7987023e541bc4c59a37e2882610ca0914422c8608c8a0c963b45a45514aed8b56342a46aca1f18862a7217bc2f715611f4e3388dd88f2b29745178ab11fda2aca298ca1b1eca286225cc0871f4e12e226ac6e90dd600ca011c8b50f2a1e3404387d309aa163c29885ad0b5634ac019832706ae27d41ee917d0ef21af414e8dd7035a22e40118a971432292c53088bb858606ba45cca1315222a045228a5b214628b2011c023149a288c5218a41147a3bac7b28c351b2e2942011c02314b20b0c38e40238ac6008c88b85f30c330b0c46a4023915a22dc5c988130f6e008c2ac8ca9021a0e0461a44d5916a1f4c3ca878d0eee1dec78f8c2107be0f7461a803301c61b944fc853d09aa298c52c8a5b14c2282c51e8a570a063d940608e3514ce22cc45b8b0711261edc45d9247144a0cbc6f9842b05e210bc1c181ad0c3222e430d44d58f1a1e543bd83df07ba00cc4fc87770dca3c7c1dc86bd116a13543e948b98eb61cec45c44d5986a1e3457681ff173e388c8b6890f170e238448088ef11a622b4424862704e607ac17b84d5163a2a9c5518a910cb22a0226aca4d09aa292258ecb1d15322a544b189e310ea446450890a10dde122c195870518a2369a58ec5631c6a3e7c50b8659141d0bde17b8a9695db1c7446a85f3146628645528a4b065e38d46818b0491ab21045c388e1115a327c8408a071c6a28b245ac78d010e3ce447285410b463e946588b208fa71e543c68a15148e297416187d31c6227d48be8e4d15622acc7758a2e8fa71e5452e82c306562a84549878d0eee1dec78f921d14e21b944fc894515662ac455b85f31dd643cc51788d3248e46923cac78d16aa14c4894460d8c1a2a7a3aacab31562291c5178fed14b91ce655385931fe51c7654c8a2b152e3bac52c46f38ac63e3a305d2470c161e642e1460b8c16004439c88208c17491c34d861522e6455c811826b15d913f645a8e34874f18dc8d491a706a23ec217bca19154a38d4525427394de29b45068e35147d05067eb86f280af12347aa402180ae1e5443e82f7074e29b40a08273152a008431e9093148628ac31d8a7f13c6258c02b879516aa1be4508860b065e00f416285eb1c162e1c41688e111a6212410990d30c1213f462882b1087a1f4a1d3c0570f2a0f3c3aa83a68adf0b144064057a05a015a189c3bf194d015e189826b05ee008431e8273152a28ac52c8a1114da42742f5832d194e015c62c431385ee008431d863d062629fc5158a591422290c849909d0bd60cbc01e82c316390c4e17b827315290bde010863b0c7a09cc02b82f70282) (q (ReplayFast.packedGroup 6 0x228c3f7869b0d2619b46d882090a8a32fc04382a70e7a10246c38941928229c257bc18f15ed1c7e5688a530e3e28ea5b0c2c306524712009ce3107d2004a5aec78d13ea1ddc3bd86e907be004a5a8c6351dc52c863c68b548fdf228c3f74b1d839246445fa900f03f51fbe3f7869d1e96488a183c30720c1201e5178a35145233044038a2e960728542c98a128fdf1a6c34f869d0d2619b45e3834d217a3d1c39f8c411f5e1e9417d850b016648a44f6874b124a22c43f7850b0e96247c5b68925116241842948de293db2b5c53d8a39143e412c53382cb226e49420d5c4210356106a4ccc57518852506810894b12820a9c52a494b94fa2a7c5108a3b14a60cbc060899892830a9c81a894b128228fc63480c1124a22c4426852f1d2a46e24a5cb2114110e7e1a5839e852b14fc5ae426d879e0e746a48759037b131420d8419028a09c403741ab852a09b201bc549242a00dc73040c58586355201bcb03006e0d6406280df000a29dc0c28ab31cda06ac31b89ad13d906ae5688aa70b262a645448acf0ad627dc4bb8abd0c8a3e7c0d585eb21b210fc60e81ff129622c41688d430d1a34940de40c594c62b445538a99159e15ac07289f7137625dc58e8a7705960efc5a88ebf1566164c3b48933126222c40624b5195a241b482e8637124a37ec55e4b1d963a298c5268359154e2a64567856b006e03944fb89bb12ee0c3c559894b146a26b40f283292006033c7cd885716572ddc062c0c50a512c761af8ad1154e2a64567856b006e2a2416a8ebf12722acc2018c46810315949164037954e39b41ac8037197e2af201bc799159e1e945598565006e0d642a8808114c634ac56882c3137617ac6228a35065206e44d2838f1082216e0f2882d10ae2384498820b1c66434c42d8fe687ef07941948f2c806f0d642a88d2b15a2293401b808114c626045c68eb9157a2b3c55985eb0b263804803870f07ee304c1cb837f161742ec08e43f79272380453b408186b215445818081149a386c62280df013e392c4b283f717692c0e1ac8d2a8103020458182d50aa20d645c680df000a06148024b039b2a19443c6894b15652bc62ac8557024a10945784af385862e224d2cbef05d925c62b18c3292972a6456889a5143625c406086410c6e2a2455e85eb154e10fc71a856317262bd42b7866d14ee36044a58ace934b311454c8aa70ac615248d98abd05aa3e7c45685eb170e0b0c0738a6292e30d5c54c8ad10b62286c4ba8acf20f247e45448aa7129726ec4bb85931c6a22b45bb88b116da232449285bf162605fc1c78e9683af470c0eb806d22cd23f65658a5315a22b0c6118a3a90cf288c7758a4a90630a7c0fd40eb804640b448681650b62142c0738549010e03ac4b8905b230e1ce46ea82c303551ce65688ad7151e34dc56141ab8b62142c917920d1aaa3f3a075c023121a039c1ac8bd7205a05942d8850b0a92021c4d68645200603740ca8cdb03f600cc0759025035629fc8628a9083571ce40d585932412182e5408f65154906ae8468cc1126641ec52b40eb848a03aa0cac5b1054e406c89e8a6b1f1e29ba0b2c0e7004615240438e6d205a0d6448687a50f462f5c82a8a4712e226b41538795200629c406e8cdb048a00cc0fd80eb8356183c91c40e78046021c1a380e7176226b2073c549068e2c0a011c16501d62a4c5238a150182008c07380870c1625c40ca90548c17039c0b280eb1566008c55c86c71526291c50a80c1010e0a9c538860b0a162adc29488ad11622db449287670e9e33d41dc83831b0e2ac2305ca1515062a4c517914f155e46d430583cf0f2906565498ae3155e14ac2f588ad15ea2e1c3368d8121d503ae0118831153e021c07388fd155a288471a8b7711922a3c56885030c1a16ec2e285910b2a219c0c08a9f1c6a22cc4498d09116e2a3c56885031406271c4c181951e0a1c0412d894b147625c45619131205226f45e98af308da29f422a87ad01d63864058494b855647c46f94867804620c4510860d153e021c07388fd155a38d45bb88c9151e2b4428185c5030216ec2ca85911162249450189c71306309c3658add0fba219c561860b226e3cc46338afa90cf2bcc1f84831810e008c07388fd02ca219c54c86c71bc6252c418903c9297378c2b0850b23a21e645368e03058a2d4454b4867810e008c07388fd02ca219c5538a131502252c2b0850b0f32380c3ad8757154a0bac36086af1639252e5408aa70a06279c4d58967010e310c45688b316ee2ce468488c90b7617142cc85970302252c5168971221e4994363805315e6397c384494b8a06310c5bb88c90b76165c2cc88b3112634244568b3913ce26ac4b3832f229e00f42358df31546108c21786c70dfe1c045858b7e90cf021c01180e711fa05944d285930ac606545958b61131e272c4a58a1b140e172c28188cb11922334458883f1a1241442928eaf0aae10cc21d800f0f5a228443387d096c3164c2b180c11c6a22b445b8b7716da204c40188c90aae156487485bb0b7e172c265814f137628d4197803d01f20a9c1478deb1c092cae2b18593141e38d44568b7716da232454482a7192a2f2c8c58a86934b164c2b1808712e217544568b6d1026155c24285930ac63f3c3b289a50d8e2a224d2c5930ac60fc43b2908d0cda343a47ec19513a6265c4a98a4d1412) (ReplayFast.packedGroup 6 0xcbc4cf8ddd064e071c506d1af149126364cf8ddd064e403451c8a1f065e29448ed81c78f461f7c0e38baf1f2214cc5a341c780da3ff40e3898c933f267c51c832d143d267e92d832d12b7286433b8a1690131e9c620841b0832063c15e806e8ee716a43be461982da04722dccbf10db616e2291c0a714f1138636d8b68879b06443d38bbc84e74874718877a81b70d045c140a781b6138431a8209014e283430c86f901b6138431a89db133e29c43b9832706820d341ab8a55186a09cc5138047115a079459c8aeb062e2c1406985450a460f34752477381b632fc27040a781b6138431a8e29014e29c230cca7718e2138606d84e114ee18bc10480db09c229dc40b8a6f14da008453d856b0f4618bc53880a7141a318c39f8a3f186a256c19381af0be606b47178a7489c329ac2708a710aab3afc0b244e18df229b453780db014e1bcc53e878d114629d42f98f650d7e29ec2708b9f1ae20d0451f861914a913865368f6514f629bc3798a7d0f1a036c0538a0d0df23bf4513803d1ae228fc139832f018222b445b8b391006405407c8a55019e2eaa100c62f1689036e53780db14fa1384538859314da158c2aa8a55040229cc2f583410ee629ac21f8cc11a8629dc0d687a31ea62ebc5f047738a8a2e343a291c089c3155452a820101b60d0489d85411d7e2e3451f8a7b09c21774803455594de036c53e820114e629b450688091d7e0c0c2f589db133e28fc61a895b0182243c5c387350ad615b449988ad109229ec8dc80210ee6418406885550161256e58f8a3e90130c0c53885630b2617ac4ad89db133e20246a3855f051e41843f08021033a29ec46589251a4a30ec9038b1f986a3562404c5930ac624cc4988937033a20fc68a88cf101215648c78c21022d08065eb80db963e036c53d85450f1a2f445908d790bf6305206dcb1f0402228c53a8a71004229dc5399213147e32ac13988b3160e315c513835701b532ae2a89214963f29bc5368a7314d62c7c53b8cab0ac608045384cab94da0fc433788a314e92c7e5398a6f14da008453d856b0f1229ac21f83f10a4a19b433b88ad14ea204c58f86df0b1e1de42ab8485204e32aa5ebc3590a922e3453d9099200d029e1ac80a70c5e2f5a053ca7714da029c4868a7c814f29bc2b183590d8e164c660876514d624cc4988d9911621fdc41f8799014e29ea310c7330c420c5a658c191067e107a100c8b514f1038e6a280e30a79029e4ad85630a521d3c09885250e9612b44ed82610fb223e43e88897100a267c2ac8557014e10945788117195e053c67a85bf119208047d04caf8ab2155c63f811700f6124a61dc56b05aa256c4ed874f0e9630ec3458a751f4204c40938529115a204c2ac858f163e29f42c98ebf14e132ae2d585ad1d0d31f61ed833d0831311e15f851d0c7e00a439886950d4a1ab45dc8c1f2216063c278816b083a0a8c0194c3381fe16fa610c5991ee1305e16480bb05e12fce6298bf3216d302e33886c11bb12fbe5e285530e951186230852497971e043bc4bb59dc214a25d6cab70a062b3a578c01b15e12e9e2d8906681d30cb407444cd8bd613325d1c01b23f9000e010800282e305c48f347bb8be61eea08fc11f010d14c62988a148a7314e45d14b7f88b6151c29e4b619a1a48e24caccbf01cd14e6299808701be01845b0853901c2287454d8a4f132a29e40608aa919ee0f6c5698b37139a0cbc51b499586060f944ca8c7896c3260407349ed838a087410f8639009112e629e85ad0b5612e24a5cce318e9201e2d491128fdf1e4c4fe92548e7b059c31b87ef0d361a4c8d4873d100e252a183c3071559112e2258a20929729445558a9d156e287c71a88ad16da228c4a0d2091d65201e0b3866d0d261a6c3f7873d1146142c31b91a90e9624944938929116234244678357197e48ac4038a53155a288471a8ab8900f112c183895901823a740408a468e7b059c39dc63704111c7e1ab8dba8287291408c8a6e8273050c09c92208cab00dc50d44e39426153c0c24307954e0c1c550444b941e28545818e6a82cf059c3f780e708130d0465f41678cda1a4c3f7869b1146059c4278635054e151465f8db10e7a0ff44a0840906f7361c0434195a37628b20b3c16711461a6c3f78d0d0d3a1a4c336819506f6112c5298aad147629a454f856b05860ca43a586551609112e1bd844b0d8e00dc011444b8f4a42bc2b0854115ed06560b388a30d361fbc349819506f72b5c5288a67147244dc5b0419591461a6c34981670fde19b4153819506f50c1e7798a80832b142c40390af0e963a74492891f10b22db43b48bf90586383a0b3c8a30d361fbc34e869307722dfc0b38307032a3e8c6c3844a86f71c7c56b43078412059e5d38b7f0772228c3f7869f1a1a1a7434d86930cda059c7d191c9213604e41bd416787722eb40b38195031e491484d873b058202442908cc90bd2163c2b089ed060e252a0b3cbad070648640a18bb5083e0c9c39d84e30a16059c4f644e39a0617a427185e2976b0a9416080910a422ed42a085e8976b406c89e8e9113d92e9e3498b7f135a0ee445187ef0d3e343434e869b0cda00dc0c683591cc22e9c5d691ed08360a941c181471ca6406c7489020975b1e940cac50b054e06545384ba786b23e8c20b924505820a4439b837d0dda32aa5bfc6350772)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a248238ad1158a17cc35e883d014e0b2c39b8a350c6e403455e8cc315311cde35e904715a220f405382cb158a17cc36986d5151219544dd82fd007a079419687370cfe329c5c383bd10563f9c108473795121af48238ad1107a029c56285f30caa0cb40f2803d116a2acc17e8aa70aca1b4c36a89f713760b2c653890f170e0ef4492882b0fba1d44108884307160ac22f8c6bd0c6a190482382fd201a17c455e8ad1146a1cdc531883d014e3d7c2528a4c8e6f17c482386fb95a21af41ed8f1c8be318d480682fd208e1afc56588b513621904519863515762a9444c89251a5e331c52584a58a8a410217ecacf0d7e2b2208bcc2715a100563cb8014820715143a4902481e70e24642405f894a2e545b085410a92151402f80f314422c0c50d8a110b96232c46488b10fee25643a780b3070624fc07340f38a8a15242a08b61172a017c0818ad1146a2a642c9803d022e22c4417895914de02cc19d893f05fa0e0c0d68b13123e24a45b688cf0ed216fc1dc80f317c6230a08bc8cb124a24cc3a7874b04c22cba081c5450a9215045b08b9500be2f842178503020644c408b88cb124a17143a7874b02f60d041c1866d0c36185439b81aa822f2a7c2a488b11c6a2ef452941038a06040a02fc7490b0e2a248998a8f14fe283c08b805f1196232445887f71c6a25643a78a41098f02cc5a6405f8606391402f411794fe2a24699811680bf16ec27d850109ea257c4d1842f0df622c471a8959148202cc05b893f05fa0e0c62081ad1626247c5b688130aae1214263866d192a109437d8d2f00be124c30388a10be2003a37dc8bd124a33d444c805e822f2f844d18a892266257c4ef8a8f14fe283c29288ad16ee22c45b688131192249469285590aae16ec610874f0e963cc426586fb04c21f443b68805112e3874249800b022d2f865f08a11214228ac902922a97c3149445688b316ee22c45b6889311922494225874f0e9609845978a3b1c862b42597cc210b26172c4dd89771d2d12962a0854515021d248db8be101cd017e2c9855700be172c2528425099611145978492972b1514073854115662e543408c1b17c315245dec33b10412e562a08ab315721b1c2a08b611566306451785490a8a2e54550874b124a22c454992270a4a46340598b15085e24fc0e08615075634325cac54115662d843a58c1900ee249465988b115722a4c55884610f7d2d862a08b4a969b0e0c49f47ff8d821ffa5a2c3ad03560be2595c4930aad2c760d68b6694e315948554a6f954e195471a8a4c8deb021c0e48245163a375c5b086f494ab2b5c5619131155a17ac2b58ada947f15047044a0d8d9645c24becd2f121e42241618a60875f0ebc4be4a098546410a2e1c18b006515be2f5843f172a15ba008c0110b8526a68a18a09065a28f24adca23145a28ac4a28a068fe32a045208a7f128a283a33bcaa5152e28645258a33065e25122eac56b18790c761e7831c89ef20dc42243479d861bda009c789211e2bb400941c7999226a43a491db0f462ef452a91810ad617541a68a0d14de19dc51f84f7068e256c429925b038e00f43f887fb105a223c464815f04b2159c53881e3041e06b45d747f18e92476c2ea8a55069a46042b58ca28cef1d248ed8c71135113de33b89f30d1a2834537874923b6175452a91810ad633244d487a30fe22ef421f8c991d0a22b44598b771162204c44988c91e02214c2ab85bb112e496c27b8017092528363a491db1d7e17563a491db0baa361442a89a88bab283452a874923b646042b58cc91c4626a43368761168a29bc5f0925b165618ec51f8d4d15760d1c6458b4d0ba92cae3a491db2302295466489a90f46388c3f886f90cda30ec35e86d10e4e26dc4f984f50ad6017c46588c9116238d45954c3b8ad61d9466f89331162243c16f895897c31d843d1863d06ae0afc61d8f570e6205ec35e84f51f692d16506874923b626a45a28cdb0ca217725a2c74923b62d1452a91810ad626a43d1917f17c228fa66dd25b0e92476c5a28a5513521e8c336895b008e453c51f863b0a3a2ff42a58c5f0e4e13b437b4cc993521d248ed87a30b1e33246c28a552302164c2b58a6f168a317c75f8a3f141a17745f0925b229e256a664c7491352476c42ac7a310a92ec619e8bb1010d30ee15f8f5717060a8c20f4c158f4e0afc28e8d0697e315c46c14bab8a2a2eaa5f0c43f22fe0d648af89ad1ca602cc29688b3160e33147fc4855a2fa2bb442a4bd785862e94642471b83161e9c38d851b16e12ef6345867d15752eae3c890b097071ca444086f6968f1e8c83b4b458e92388c1a3895b14aa460475f8a0d01822d148e78b87115a25625a2ca550e9246042b5834712b616c44d4834112ba28fc60d8ebf129a28340e3925b0182251401e8529014e22dc00288031df129ce01e8bb4868f26a42a48347129a29ca1a3c3470a9242644d44a738e92476c1ac8a7294ef15ac5954a758c9a155a539c74923b626a45398d850f1236da539c7491bba476c711925b1352387c3d18c9f11c233148e7884084970b34125451f897a147a537ca6f155d29c65388abb0d1a2442538c67f0cee2342537c677156129ae2a68ec094ab2a5c33b8a94947f2a1c33b8a84838f071c806844d23b5289e1eb83d90065267e7e18ece931b1e8c66241c7931a496c4ad91db201a) (ReplayFast.packedGroup 6 0xc9c1a08724815f02bc44c40ad815a036c0838ac30a8a26146388ad115ae1a042f58ddb185902b651d80db1572041c5618545130a31c437a8a2115a22b5c340845f02c602b447087f70aa9058e0838545130a2b5c6388ad117a22b0c06d8ab91476076c0f28a691ac22ab463b8899035a02be8ec8924815b2b0c2f58a3b0c52100426d86cb15ae17ac55c8a031306271c5568ddb11322b6c4928929084634bc22c8bc9110e222c0d887af10e61ef416980af015a0b3c1e5817f0b2a058a37acc7115a215144c28ad70d0217ac22f8983138e48ec37a8a9f0c1a274459c8b8715b624943148401087234bc26d8bc908b206b40d8888719a21ebc16980a68deb1a0448f85559b1e2ab2083ca9f01b6155439c891b15ae2a3c4d68ab91476280c4c189c71cda1e8c5688065155a2b2c4898a69073e029c08382cb115a2c645c3410795ae376c1ac85490dea23ec01a8106963317dc2fa8f65115a22cc4588b39102634244928dc30be242fc7988e19112e124c7d646f583923ee417c88fb07062d621cfce6d0f460e7c03586f49597155473689b18f4603aa48dca3b1586036c39c8ddb15ae2a3c2aa85eb1a9a326452988b106a624943a7838317d91ce68168555951e036c55c8a3b14422a7c2aa80210f322b44032860d0022140c561913119322de46f945559362155454f80db14a61ce41a68a8f18c62b0c48d85eb014e0e5c5f6473994a60d3406d8ddb153e208439c45558682155489889b11042294a4d8c2d5004526261c4892c8aab036c6ed8ad7153e28ec5478a21007a15543fd89b11312294a4d8c341065e030407c852f019e22c4002892519da029a4c4c34101b6376c56b8a9f15722a3c5568be10a4a205c4598ac3175e2c1c58e455596ee1fdc29780b30182155452948fd994a29a22aacb4d0e9d036e06d85b10aa9194e0c58b7081b7036c75f8a5282df05bc08e40db81b618ec032854b070e06145348ad1109e2b0c51d8ad7226a26c206dc54b17aa38a406d8a531442011c5348a3b11fa0d7c4c489b10f4230dc3298a9f08a62cf456149b195ae0b544278ff49313008400a806491fb23f456b8021070e019247ec0a714d228ec16a923d0ca62b0c7af91350cda2b445fe8f3f18bd19a6332866909d6125a204c13514610f861bc83e307c200ca0d5c6710101040e5288e51010101965688acb13122494697810314a601940d58a8f23f228ec62b8ac30c6a2e520d5c40914762b444c4892519662b2c80a8a691a5e040c5298c57158601945b1807d03562a7a204c409131224946978acb15a22efc5614409a48e01962048ad7020626244928aad153e294c458830f00ca2882204cacb15a22b5c4c489271a122ae42048d5f151d102620491f9147510260818a5315962b444c48925196634bc62b8ac315a2102480a8a688207262448f89251a5e2b2c56882fd02062b0c47e8ad71ede2c640d68cd1014e26c455c8ad70bda19bc5018983138e2a7c6ed80b9155a165470349b19d72152c89848fd9596040c5618ad1131224946978be3225e2b2c568810315862ab42f6866f15722a7c4b88a8f0a8a2612081c103147626244938d09124a32cc56582fd17422a3c54f89b111fa06ac04548fd85fa2b2c4c489251966249c684810314762e8454788fd13632b4456b867113622b4463a8ab8974318d40818a3b131224946598acb15a24054534854517ed040e60d8b2f0a8218dc5d08c1b165e040c56b4c1b86a226244928d2f15962b445618d7b17c72a3c5dfc659153d2ef60d68b5799a2029a597c3511b7526264c48a9e82d31e641a683ad083210840b48e71032526265658989165e2d5c5d0cba1172b47e45ca4ba1a2f2491c5cac79917422d8c8434b5795722b447b38ad6965f2b2c4c481ab15862b443378ab913a22b5c5ab8a3b165e29a4843903304d6029a5abc1ab0c8245e2597cab90c1a2ab456185ed15a219bc4b88a8f165e294c19d879919561bea597ca3b1586331c46d8b93188628666558a2083572ae456886370c6a409451d8a8f0c1a140c50c8a53210e1e647368341144200f41978c43018222cc45b8bb511261edc0bd846d220e06ac922842f0d62186a50cc6350c6e28ec8128acb15a209ac053903314d218dc87c89849313262456b88fd84121e5c50c85411d7e01f43a08a5314d20d5c16188fc943318dc75f807d210d26c62f98c9f00fa29a24c4cacb15a219c43a5856b15591db60608c82886310c425842fd93621af461389890eda0bf24c4c9b1184e045c4c483591e6d26264d886bf143226c461388b5165e045c35e883d127e3b8c8718b5714c230d4195892d01822622597c6bf1b3d26c6823811715a23b8c8238ad113621af43b68acf149a1954531832b154e195441e80a7128a2a624d8d04715a2045c49f49738be630b249fc34d1e6d17c6156868918e5045e823811680071e0445a80032416484a08bc5f10d7a045c3b6cbcb1a720f7471847378ac63e7a37dcbbf168a0f646f6461f8aca1d2c2c98cd28be31db42f886fb05fa18dc39b86bd0d7e1b2c3648c27136e25cc4f98a33154a22d441e878d1362367c05385031d0a243401e8677208243e453082cb0c3e232c49285cb1c2a16543ee461f9a4e243c30f846a8edb17c437d873705fa388c35f8c27157622d44d88f9713111cde35f8a868df7411c37d8a630be2)) (q (ReplayFast.packedGroup 6 0x26404e85270d7a0bf469c858f13c6158c49e866d1c79183658d86628a4f020c4ff89e7012e27ac01089f71e22242446789e3013202742b185c488d7020c4ff802103fe1d84235810313dd11ae04189ff004227dc3638f1111fe2db44818cb31a5e07fc2f58053193e076c4eb846b13a6046466389db0cda3602235cc931185025e04189ff0a96025c083c98513a5025e2a5808313fe1e5c4278741064e013c028807100e601d402688d103720e1c2934083820e274c75f89eb010627dc04d809d13ce159487488cd1a121c244f389eb1306349c417808313ee026c04b809d130e232446687f71a12226438589ef0cda18344ef826308d610bc31186850c3518364c1882f010632fc31a83270c1a1f8a4c3c9eb13ce15948744983810627dc04d809d1305041e04189f701360274083898392061c2417e86c71146280a083c10705aa20bc39280e713ad26060608c0e8fb734b404b80990a92272c4f1832f2355041e2a2808313ee1f6c4f78635020e06b43f18903105e1c944eb834113011f8e4fb809b013a1c2c3368616820f020c4fb87db13de18d416a81ff013602743f1882f12061c2c384866d020e0bf23f1ce8f064e1d0a3edc09b013a06e43408bc917861c2a341c5eb1a99020e3d180990d06274c63889df1cda272c4f180c113ce303c04189588e4b026c04b83291de91a0e6388c630d051a160d6820c8d071e8c5e8834d0e923afc5b089eb13c643a411689e687c331dc46181a503ee024414c83e08c1b06b47474527809e01d40288073009a01c4488809b013a3a3c416882f17ba240c7b789ff004227dc17e866f0e090d6e4f58b6121d10bbe6e5861881df395c15740ad987e16fa032c0ad00ca1944077406581de1e9403280ad0c6e45440774065958603bc2f5854105de2b4403285270e822a7c54780ef015a0d441ad8a5314421db41c3868115ad17be060856e8a4f2a7c077879714a903d615d806e81df03d40778bd9015903d629380f515a203bc55c80ad0c6e19045618a8f0bde2ab4492889906ae2e3456b4527953e03d456880ef015a294c1a88bcf165e2e3452a42ef929a02b207ac0ad129a03be2a28549151e2a7c55c80ad1306271c5018a210a4e491c0108799158644c4556860d15a2019464c85030c96380c45688b3116e22c42c485eb07e234f422a84571026224c3db8a7d1a8619b4341868508da47ec3ac8a5322920e0c06081b305de386407a80ef0fb615743f189868a4f01240568357153e2b5c6ed85270c6e1c946708a53066f0cdc8b2452795ae2a3c0568ac303ae34dc56841d786ae1e8c15f863d0a4e214c11381a503ad1c964ca8a690e92376c54f863723522884060832b155a1c944ac81ad1162185c492866d2335265616a8345132922462d2803280c7064492f851511021cbc4488f4100c527963d38cb0937b168c3c991df0f2627e479c803291fb1fdc1c4874f11fa32da4d4c78f24b9264620c8fe923d9246e4df897b15bd24563198f569227097c62e804a91fb08243fb838911fa2ab45898a9e91fb0e2445a87f7240523ee16a89a9144a0cac5034239942208e41978a2a84730e2416282ef167e0b544c88e63212508265c887f707120b146f8820915222a8c11c87a5061e284c079842b14b6468451642398e92142c67642099be21fdc1c482d506be23ec54a88fd0c5e205c52c823904122a4a47ec7610e921d3c81a873b0a1523ee3fb83891625012e300804a895712b42558750913b0ae43d3819124be107c7a08fc490e7027c76c8e4a8e7313ec2c885ba8dfb3dec04346698fee3e1a26cc45909a613642ab4395944e3aea0dbc135155502a675f834d020602b40d5918720aa142c18c83950c9602a40db89bb12ee27dc51a8abd0caa2a9c86b85eb21b2328c46488e1126230842b390d31a362bf20dbc2d5026a27bc5518a31136625bc3638cdf0eca0e0c4998931126a41144588cb30fee20fc68480b31daa3cc42ac85571e2e14b462a84251c3102a64bf8a3915822b3c5559137128217ac4998931126a34bc4588cb3121e2cc441f8d09181a47a476a852d0ab2155c4de81b70852134c0548c8c872b02b408181ab0632142c82a9187201a24545608acf15922aac4a08385166224ca18cd055221e1ce409a920883570eb43cc924302c33d849254103863222743348103197e0d0437a4103913a036c3d2850b0cd236c40569047197e0c9c1a081ab02c229140818a4683572a6454b8a9103562a4a0b0d0470dfa1d943b38b0317f205841e282c30e721e54060892d07220e3c2c9800113562a946ef83948e732a9c2c98ab28dfb24cc49888b10fee0bdc67a8a6f15651bd651c8acf14a24654564466986321552314cf49010d035e06b8f688aab18d4241c73d020d0f2e7bc8766862333d455841638a2e112424141078c2e18544a484490cd1036e31a8b96815b02b4083863501b601940b186170c2a112418889490cd10c4608380ad0c6a058c201861682c702b406d816700c9036e6388106815b036c5618a3b015a294c083816315ae0c441978a18862328ec06d8107158602b4529816315ae008456883110796452426dc3cf23690f2e51d8ac3015a294c54f80db020e058c56b8ab90c1a32ac4f243118bd606e453488fd058607944208af31056082c47086fd193d058e55c8aad037202bc568831122fe) (q (ReplayFast.packedGroup 6 0x17524e7c7ad0fa1246e55e802115810ba63ee87d0805700ac174404d809a246a489c04d1225272e0268eb0938f01346fc49c38056013453b49bf805601345064057809a00ac02b485b8056216a1e4c02b009a0f224ddc02b009a2bc224fc02b009a127a4dbc02b23c92686015804d134112be026802b095d241e015804d120d1756015804d0ba926ce015804d17451bfe026802b0dfd0406015804d020126be0158e10935701346d3419d805606724d3c02b1fb50256026802b0129268e026802b2205266e015804d1bdd265e026802b220121b6026886c932b00ac7f34993809a00ac5e6498f8056013470c498b8056013473c40b9809a00ac05c4987809a3e82096c02b025925e6015804d12f11416015804d0a091ad601586b4930701347804971805601344ea44a7809a129a4b4c04d00563af249ec04d005625a2474c02b009a37a2468c04d00563872460c02b11812276015804d1d3122460158dde90fb00ac4c547b980561ee2007c02b001d1ebe01587ae8f6700ac3d947ad80561eb2433c02b009a2b723f0c02b009a1f823eec04d00561f723dec02b009a1ef23ebc02b009a1f5a03fc02b009a01fa3ecc04d0fb1016e026805a8fab01343ea485d809a2bea3e8c04d0fa11eae01587aa909f00ac0268c2e8fc7013457047db854e029a39fc54d23c11cee5608a9d1f56350a392ca5b14be29744b88a568de7419453c46df8e7e1d042a286448d2b2b5453c8abf14ca17ac7004161875a1e1c0b0468394b229b46f189c08c1b061c06e810485230a4476845a3809a1d3c798886c88570e5c17d435b884209c492240318a9a06440188ec084331e4c2d185e2806314747f2889d005f1684448402d832229aa015c9bf085600bc018802b0be617ac4db89b30e7a183431586bd06b6271c36389bb0c5e38bc394873f0432318c016435b8ef21ddc8058e30805b036c30a861720462524333402b937e10ac86888e111d22f743e3860d005a00ac4c9835b1e5e0cbc83b898e805700b4868860d136623a442e88e7112a26fc21586831b1600ac4d14683864e0d14716402b805600c4341402da1a218344d988e7112a26fc215802b006200b48ce89a30d073a6c4d3402d937e265c868860d136623845ee88e90856264c016899b0fbe1a142a281ad134e2cd44d1402d885626fc662898f10ba1f1c017802b005a0cb418b820f05962ef2306c8e910ba1f1c4df842b005e00ac016860d132e482c4c98683041e06b4342899b062e0b2c5ab4685998a0cec5d74683885626fc662898f2416264c193832d0e7e1d0487c899a8c1b23a442e88e7100226fc21589a70c1a266c7168327065233844c9460d937e10ac015802d10fa46844c78993018242d2293cc050a3344347184447872e3c7c7df8e30885710ac4df43ab8692149c31981cf07562cb2215c42b005e00c43d187a5137626bc363862b161e24d43b28593135510ae3c689c686e301342b28d8f0e9e155c2ac82610946049c758435b86b626ec4d989930c8a3cbc663832f0d02263c65589c286b726cc2f5863b0c7a268c4c981b9166a269a174c2cd2325098e4338a4c83b3150c6a2409b8d2a00843ce8b41149e098c0ec809b0eb1098e34a879d1682008455f875716a6119c1758633096e48fa0ecc0210d2a1e74545875900421e7454d843f0bd61a545a08a4f073a29e4162826303b20afc5c38a3711a63282131c021073a29e4175879d15361a545a08a4f058a10fc2f5851b1dde354a0ecc04d00420e7453c86f905d601d43ce8a9b0d2a2d0452782c509360e0c21f85eb0c9625ec4df81d91a422b5435e8e0b170e1cd447088d31022138431286270c1211540cb81bb1c32384c6f4837081370bac3ce8695004214646b48abf013628dc31f8f0c83b30bac3ce86950dbe183204dc1b90bd600841ce8a79058a0e0c5c3884905da4774175851900420e7453c82c507062a6c34a842b05e6287405985471622111a041c63f1ead01d65538021155101ce450849280e317740eb405191322a12027c57d1bed006602680191d6a010a026c07100e6013c03a804d00a227ec04189cf06ae026c50189e7116a3bf43c689eb11a2362c4ef89e3087e158c69d8262813727ec0388073009e01d402680510106273c0ec89ff0136150439d894d11a204d44fb409b83b227fc04189cf13f60d5c04d89f70c7a25343d190770a8a2e7c02481d6813727ac4fd8083139e026c09a86c713de32fc6dd89df06b60ba478241d98106273c4fd835700ea01cc0388051009a013c0109247171a35ec4fb88d113c6279c2a089df03b227aa311c2a1019116f628a8032820f0afc0834527839e0be2235cc15188e1aac175410786aa277204ecbaf0386021a04cc63317c9020e04189fa812f0eb47fd4083810627fc01089f7012e280c3638106812f020c4ff879913c6279c04b89df00e201cc0278075009a014401089f703fe026404e88b51b2e35c44f589db13a6158c34189ef0022244481989d7205e30143ed858f119616f2083c08313fe00844fb809b013a041c23589d30fb64512235c9e713c6025c4ef808313fe00844fb86f31d7e27aa083c08313fe1e6481789d7020e01c4039804f00ea0134028808313fe00844fb81ff05861c94775882d13e6210400885eb11a1025e04189ff08d6280c3c089e7012e27ac01089f70136) (ReplayFast.packedGroup 6 0x3afc5224271954a03ac55182091556045c51690c911a62ce40328d2318de296c0ed8341063908260c98aa1022e28b40758aa300ea00843cb826b074a00545228a91154a06e462b88dd0f6e47441ce91b51ac60f3c1388a5b06b646e450941ab8d9a219a0c9ca910247048c0d58192828b00843cc834d075a2d1472d8145249506ae01085b101d606aa0c9c0650246045c01085b1028605ae3cc816a8247019455580eb1546113c0918a5b022e03ac63887a31cda258491b8b16824716c40918aab0326284c28580eb1546045c5168341036e31c4540843f229e29145d781ad16ce236c5838b93124e14bc263874e836f2aac03280eb08a1064e03280eb1546152470d81350601048e091902d067616c410d8974824729140918a810a8a40ba091c117145a03ac551914f205a284a08bc193004201d454881230ac207fc0758aa312ce0d5c3cc8b8d12ea35247018641014e2a9408b8e231502196433788d317ba23ac48085410cb62c9c55084a1046208bc281857713561c120c9c1230a16064c3288a808327048c28588b500ca2aac0758aa3026a2a9c3d0863d191e117c2ee4123952203ac0918a13041236545408193036e46dc2a4915c84130824180c7a3154d08260db8aab03262a840918a1301d62a8c3408c1d188a2a020dbc799024636f450941938246284c2a781930f2e3a9a0c9c1231426457c55388b500ca03ac0db8aa28247048c522835103262aac1048f27154108260918a4503262aac03a835101d62a8c2f58d7b1502082403286c703da3d8a104c123148a08242c78193155600843c08c8f16ba000a104c2091196064c5558075024629141a88d7b1e1508260c98aab01d62a8c0918a4506a234bc6bd8a81087e31940f6c66d23f5064e0918a4506a2064c54086411e6e01940758aa3026a07b20c9c19303db35f4553419381d634dc551412381d62a8c06091f9150239ec4598b071afa2a9c0918d1f1555048e0758aa3018247e45408e7b11662c1c6be8aa70cb22a945bb88c9112622b459c8b6d087e07fc3cc8387154205ac4518bd3014e17ac03284570c123084363805303663ca457281ec81d703ac1ab8d7b024603ac64d89b1032503ae0c9878d0f46040c075834d06b2008a075c1231522064c3cc8aab0f4a2a843d18aa70f1a040c5408f65154a0824075839f104108260c9878d0f46040c09183cf01d60e5c1f041238326082409182c1869a32fc31b91a900920cda091c1930f4a2a843c68065058216642cb8a9104120d3465f8a810f462a9c28180a70f32142c5558967145a26b418089a10fba219c4928927123e24a443288b11a12218c46785c5060e17c40bd87d1071a06040918a131ace333c52d43079a12140c3438437087612c472c84948603389c6718f288583064c3d28aa104120d3465f8a810f32142c3d18aa70f1a330403242099522064c3d28aa10f462a9c3cc8aab05821c7c2a282090c150b060c9878d00ca1e8c0a142098582064c3cc8aab014e1e942858a4519da2494426878d00ca082449882c507122a443d18aa70e7a1b1c30b81190eca06b48d4919916050b060c9878d00ca1e8c31b8142832b217435a419381b62aa4736922300462aa2042c3db19ee2d545e58e310a6a0a84042416b9552008403a826b1b2e360452280650cda46d41dc83cf14b605ac5528f23126a342418382c3155201d46558a13065646740ca416ba3a236048da83cf14b60ee4336826b148a274c551858922c1038e1608ac70f0e1d6c3ac866d159a05ac1ea83db14f21bcc0718ab503261afc2f98aa90ac219b44bd805502421fac48788f1117a2f147b9884f046208bc2ca8056852f1d640c9cd652495038e1ea83db0de648741ef83dd158e2b342f9892f0b522afc54d8cc31516281428884530a7e038a0b5c7850f0e05ac52787790ef63f74718829720a505ae3c381bd158e15842628acd02d62afc02a86b1028a2a6c20e8193067a3ba20c9c5f314ca0b0c7758a2082d72b1c56686bf0be619b42fe8d650d6e09c48fb841314ca05ac0c98355146e2e6c663416b9fba05ac3be42c18f0e1d6c2b087590cda2d4c6e386a3157e04840a28301149e0b041ea8e890cc21de2160c5eb153629e416083db13be209a160c2c50836107451d89fd067a0b0251dc5eb14ca2bcc510cd59146e0d5450e482791a622b4757899686031e1c3ad8dc7027e05240908b53157e15843ac866d1eb22e743798a9b0bd6277c58488d3115a10e42208b33035a0c041a58349143a28dc29480b712f10ed60a483b505f507b63f0882703d928661968b04941b3bec781856694070bac92649ff846208bc02b46fb86ae3bf210dc0210676025c3cc816904361bea4fdc83b0fc1023e047845c91f3016c44146918fb223e434849f7a28240524a5c94b1b1127ce42e87d5110e1ecc22c80d11e751f0e28187c318e924ee1d68ed287db24ec7fe43eb87d60fb24f7d0630c3527ae2f986c721721d944998931196623b431284d31789279e0e3874a93c70b0c826410f9116221c7ad81b300b6043c3d749df8de62e1a4eec67f0cfa1f424edcefb00ad275e51b911d14c927560e4893880e720fc3fb850b19ea1d2c3a785590aae1a2434381270852134c02d807293a738e431b801086b71e941ac819121ba0d6a417c1e5007a0cb4458882f1966083c108887104ae)))) (q (q (ReplayFast.packedGroup 6 0xe1c17e806500ea28cc53091c7149501d6010854b116a3ef431a8641130a0e1c17e8e2300ca039c5128a23140e0b0c2db854b1f7a18d43208a310cde289451182c3129e008445a87970e820c9c17e8e2300ea117c032859b170e234c42486ef06da2ccc0d9909318b610e44be884113e623bc4708e3b0ffe2c9c8b7849e81cf152c7de86350f2e1d04193898501ce473c4fb8a5e81cf00842a588b51f7a18d43cb8741064e26141c382fd1c4601d422f80650cde039c51e8c570372234c46e8b6d167223ac40987c70ede0c3414187ff0f7616743de8553091e222c26c40e78042152c45a87970e820c9c4c2838705fa01944fb81e5186a3b2c8da858f07a20f4c81b8511006501c603880e71e32039c0388545129a28e4138850b153a055456085eb01ce01c40ae8d59230505760aa8ac104e206e41058ab72412142c54e807515ae25fc0ae88ad11662db459c8813160e346c3b4855916ce056421c86fe84e301c42a280e71a5229420aec07101ce18ec46a82c304e2299a073c071153a0554560820b15ae2b3c0738ab712820c640ae80750a1624cc05490491a5e2cc45b3415d80e215145e78a5102ba299c161820b01ce2adc0aa8ac1128217ac6ff415d80e215146bb40e780e21944105807102aa2b0451c80a914a2039c53382c3226e37d2073d13b00e3082c0aa8ac1151a01c4073815d20fe0c4a0aec0e7131a01c2073c0e702b901c654e820b02ba05547d58a8d15822b5c50f8049066229448d880c10a5622b459c856f14f60d4c0ed805300e22b3a1a9c34506390cc60ae815515820cec2f58baf035a1cec03e850a82bb05742a4815d0a8205545608a8d153a299c1988a39143e25445288fab04162b5c285834d193222cc58388931be62eb43d18e9319f206b43f38a7a86270c4c567433182ba2a342a083df1afa2b3a189ca9d0a1637941ee415d873e299c546815d14720c4c5288b7308262b3a189ca9d041601d40aa8ac10bd62b5c7d58a8d12fe0b0c22388411aaa2e1c470850b0ad2234c8af8e93159e06ec0d987b108aa057a0aeca9d0416055456085eb073e2b5c5338fab03fe07941988a5102ba0ca4189433182aa0d4c19887430f4619121cfca67073e287a0f0c6cf03c232e21cfca8d073e2b3c20983e0888f2a740aa8ac10bd622ba209c3570e821e941ef43e1951a0554560839f159e2a7451c895114a23ae41ef439f953a0554560894d1a5228e44a88a50866f21ac3ee850682ab0e7c3178b47066e2a341f08a39073e18bc7738a1f102e2d3c5338a5103ca2a7428582c302aa06b46ac8e2f0be62b221f0cd7d073f0cdc5468acf073e0f7e55b820b15ae142c9048cc087bb2adc28592090b950e7e2a08eb9066e0d461878022866f082c2a283238bf61c7c08143018f4a1872138c5511f05082e105854504e22cea176c8e112020c3443884cd0f5e3c22138c20b0c6a18ec4518ac10c8228e4567827114ce2b2480a88e117ba315c52882938f1a0d3436f4271841618ec32086350f1a0d0436f41a5834a07da105c855151a22d4486820b1582228c806850b07e22a72137c43302bd082e56786fb1472082c528893f0412410405388a321f22b248198a6684172a3450f86fb147200f44518a39065e0b543c688b5156e02e42858a9d1c6a030437a88b7176a0f6c1a0880302f603e420f841b019e09bc1498322840f2e7c15342059ad61d3a0dbc83710cd05ae33888ef124a2fba0afc0bb0186273a0a2c7dd13b9045e3bd87770dca4872075c2a70a4502e603a88a300ea02e45558781032622d4075811707060a5a08bc0eb1546064c553811700ea02e45558145148a28b45528c5711ba1edc45a816b014e0b140dc878105da0ca40428a5a828b22d40a28160817301d445181b7148a064c17e8aa5154e03ac551868100ea22d43a48aa1022e28b44b390411522142c4e89169017224944938929150234bc6968d09119e15447b7906f14260814103815e84130d343c68446836f064c5528aa701d62a8c3408075116a2a8408b8a2d18ae2c1c49389d08327215403ac193154201d418041438bd62fb203ac1b7014e050c03a8aab07120b1408b8a2d01d62a8c5488aa703262a8403283a514b60d044ae8a811d560cbc2714143836e045c03286f90286064c75f8aa0836f06dc1c18117145a03ac5518337148a06e41048aab03262a843d2839904162a9c3408bc1064e0cbc1948a1314b60c741e782931961082e0db839b1f46064c55087a507060cdc522827104122aac0328117145a03ac55186f904160d44202839f1ba60e9415c81f7063a296a1d2c1b905860ca4176890b17221a3442d439f8f4a1c5c2a0874686a31a5c28d87a5022e28b40758aa3148a06e480487310dc618ec0c58cef083e0d6445c420b9f461a5c1e983d107e61b8c1ad41b7866e291408b8a2d01d62a8c1a88a5b073e19b40db83b917f506de0db819315421e84138839f0d32063c105439f84e20e941cf83d11b450e960c98aa1036e1e8413886e307a6062c105c20b08390e7e0db819315421e841ad820b854a0cdc5228117145a0d4452d8329058603ac55181b90bd60794105884110590d6e80485150a36194c019435183262a840db87a105df0d0400283cf05de3f2a0dbc209036d0cde07581931542045c183c34d072e334483f891684e3064c55082710603) (q (ReplayFast.packedGroup 6 0x29ba0c9c1930246067401387da833b05d403285750e921d3c1c1874b04c2048c05c8593033a040c7108c591e8a38d44568fcb1026332a0cec0b902ea0194186819f1511064e091817500ca1d242ba83451af6064c3a5874f04c2067405c8593033e2a245208a0f0d8e2f7c71a419f82ea019405c85930aea33044bb865514de22b45bb88b116da23244c18d1b051e30843ee419d80ca05d42ba80370a9204d48d98a85221e33020c9c0651252233c0c980370a9246cc91783190b95064e49488cf124a22c403280b914de112c2c98e350b962902091c175024605d42ba8065032624c43fb874b0b2620fc2ab84a30e9e09842ac8127126e233c4998cb3033a17f40cf801f084a016c44184450b9623643df8370833f064c49988b1128e05d20c9c17500ca164c0ce8575033e256429280b3085e07044f48c6303260d6464582f6838301943b286bd211a418439e86150c36199431b8949069a10aa0cfc0650b2615d445688b1102624943a5874f04c21564093866d0aae128c24287690eca0a3c0ac86bd0c9a135c3318910833b067c0ba80650aea02e42c9819d12ae295c52f81d70bd634d445688b11a4a33fc345868d16da204c42e8769051e15640ac8866833b05d403285930aea06744998931126e22c43fb883f119e1d2c4f3874f0aae1564251864b024e09840e08c9912be1f642f5886f121e38041618392833b05d403285930aea1d9435e819d115a22c440989250aae1d2c7bf89e6833b01940ba85930eca1af42ba826f0526067445e89251f010a4e3638736833b05d42ba80650b261d94137864b1a8e0a3c37c819d150a3e1468d852510ce10cc43288690926155c612880f0d1e24a4130874e833b351c2c9828f1932257c2f58d1b033909be8918c991c3d075e52b8c9914bd01462ba8933126224dc45887f7119e1cdc2e5805083832a144b785cb139506760ce87e0835f0cb40dc8722833f05d48fc8c7100ca02e42c987490aea040c054905b1c420b0c0cf80e5006e102419481350d8e079466e896f19be1d9465c86890d0e0e4449b83c5078e271c4488ec4833f1d2482d82c30b2615d462c88fb0182310c6ac8001035e489c49688ad16ee180412f839116da232455e828f136d05d60ba819f156607041b481c10df6075c0ba81c10c6a067c2aa8ee30ea9075e0e0817522aa067c1b68ab2838307040ba81d7033e1d2482a8641052507060ba81d7155e17ac5a5819f0e9241543208a2f15661a0452381c115e629720ebc19f15662abc34081750e9241542f581d714ba24fc3c68a4715e6467451741d7969624fc0e0c19f15661a040ba8a4703ae24943a883890381075e2a28a471a5e331c6bb8a2e83830014053419f98e205d20c9c7a31cdd05d60ba844d02ea15241ac81931a562ae20c9c0b9033e2aca0bac0b903262acc0ba8a470ad6067c55c878d0412029c4518ab103820d8452e9033173e28ba0e0d1a5170246320c9c175148e2854541896b0df2318c6be8aaf15c628bc5a585eb007a46346a183f1115a22cc0d681b10d16224c6688469002e029c4d388a482eb05d40c981d700ca05d43d18a15018225640e088ad116e205c5cf8b390f6e29748dc81ad1c5e429a0ebc85502eb0b54559831103ad001641e878d068247d418e800509e205d20ebcab3062601920e0c049142a2a0c0eb84e6833f0c4c0b2819f124a2a0c7f88e610c6e0704517419f8ad61d2c3408aaf06da0d342b5874b0d022abc2a48a830e8602e45a586f91b5a25ac0cf859b04de22cc493893512b23e14292874b0e9e1d9c344813106620f7443682c70bee1faa137c0b9169609bc1a9852884df18dc51786f91b5a2c3c76a8d091e2e02e45a5819f0b3625ac13789310ece0f74292835391620d4a1eec637145e25ac219843b02be291c0e089250e9e04c419885a284df2ddc3fb883f1f0a14943a78cf5086604c43ea87d10f66225c63f419f8c6e28bc05c896b0e921d944998931126a22c465981c100e634244ac8f850a4a067c5238f1704dd0db61b68ab902aa0c421cfc78d01b50db637c876106260da6081863506d10c4e541831301710da605c91a90df61c7c032831318310d865508a8306262ae41b0831082ab1e340aa431196962c5429488b1114624941884361867614e2189c56b1a6e2abc50a896b0df21d846d6835311620c4c2948b15069a0b04517882f0382297402f874286a71be46d6856b12d624944998f69162633d4798855f0ece1a241c18ab107720cc41bd80a686630e344684313973e28bc06d8a831cda28542b588b1105e14a452e8b150fbe43e48a9430d8b2615ac3638cc10eca283c5148933126224d44588cb30fee20fc68485250a523b547988f17016e26ea0aace6d2445039e03880e71d7e055401142718cb61974246848f091608c4119822f04162e1c456827110ba15b4908427191d2219c2ce85b684170b4c1b487af0ede1674433415d91d62e1c32d865d05a2123c245822f139d05563cb8a3e81cf01c43cb854b0e820d64038854b205e01d63cb854b0e820c9c7de86410c6a22d40328021130a0e1c17e8075077246d40538c35077e298c530919f147a297c5128cc706c2242a03ac0210a9622d47de86410f2e1d041938985070e019403a8ac5146a298c5268d2303ca0b0c69f40758042152c45a8fbd0c821e5c3a08327130a) (ReplayFast.packedGroup 6 0xfac06f85ab16fd05560aa8490817302e4554444f8c4e18ac2fa8458889b1e1c139c9f913ea09ca225c7870d362d4c1758b1b089227ba145c28b0791111e364899a8857140478941d5872e0bfc17d834903a910964c58ae4822f1e4408b8d511c61045e3c8811688270eb44714409810e091491c43678f0e0d9a1f4c4f90d921c021f0c03f0f5e1f321efc7290b9e1caa0bbc7110e261e9c3558bb905d616140c7841d0bca0a8c0bb84f100650f763d38dc91405026615f8098874f36ac4aa80d10fc50e4e28e86310e4d03d63cf82eb1e2a10640c780f486fb160c25f875e86e30f44852436d8d0e0ba21b4c2bf069210621b0c68b10b90d663cf8387168224ec13a8c1e86a72dec1d0861915cd0b8e30382e30e990d4615f925e85e31e3c1784131826221b21a2c5f70f650cee1ea88e486330004038431387ae1072188c31914b20004533802106760c4c081831086270cec18c8a590002299c3cc801114c217cc01083131416039c6798d711b2e2c7c51e433b8676297c52c800114ce008453180e719e60c6451283130a8a0d145308985147a445c5c08c56868b29640008a6701ce33cc52e8a5b06320c4c4c288a3222e29a445682a702b10cee52f8a590002299c0108319062619140458c1086470a441be431994b200040738cf314ce00841ab924712ea297c320831914ae0fc4451919e86331904188c31114ad0c4e1ac8db714b2000424e431194d229640008a670042298c0738a5d19e62fe4660430d919624944998d250b761d2c3a7887d0952261a17bc7f7107e3e02178caed1a9e00cc71883e88433150c0c8821884cb064419c8397079e106c3d3826485df1bac71842ed8586206a149c07f108d09be24585690aad03de1aa80f684c30cd428d8515144e20220fdc543034107e68158d62833f0afc86e4193a08e00847644185851e0f220bacb0f196624d40b5908c82ab1ecc44d40518e7a0702000c0511d7e000208cc0330a2a168485640a985e221244288b87172617fc296405180a20d4400040518002152c45a832300023c6402880a70002152c3a488b500ca02a43288119116a3882054cbcf015101460008f1900021944028407d83f207ec41882a117e901463a48001225e02e42b5854b116a01440e38e211c4606148c4905a80a3000403e8749000244bc45a8e2100ca416c02884090652000445a8065058602e42b581350d8e079465c87a5077239cc060892d015f0e0c1bd4051858600dc50d8abd146a06e42f58ba5237100060288001094a02bc0cf815514c600040288175074e28d40f28193014e0b2c45182fd158a17cc756900082eb05540578a8902ea00dc0cf8a63000202e42ba8abd0e6e35542f5843f11620b2c6a18925014e06b458983831fee48da0aac051114605520e0c087048a464433282a103f5055613081750aea07045438d37157600040aa8050838302bc1308175033e3d9c4938d091fde05d42ba80b91ece249445881c119660984000819f1eca40540078a85074e28a2130c001094a01420ebccb302d5070600f801b0a59003e2f5800e835f132c26b80768337295c5149033150d02be0008051015e18ec49f419380a2082400040af80a2228c0288013014e067c0ba8575015e388c0e38c4d0e4902be631800180a221540578051073e000402888a320390006057819f00a202e40ba85750f1a243445186fb01b623ec0008193128a38d405388ad11662ddc5c983d516723424464876b1f1241f2000c0af00a21bec0cf890d11f61e3406d8175114602e42ba8261002600040538389128a27344ad87f10cee282c06180bb0be643cc66c8d53123e212422a84ab12d102be028878d0382066c0cf8051017205d405781d7150a2af47b281ae83af15d42f581d7124a226453180c51511075e458890f0586075a057d19d015d08b64098558815f066c0e0819f00a202bc52f91cf14622af477581af91462aea057c19f017205d42ba80af14c600dc51a81af143502be2f58681015e278c61641c18336067c028822d038209860098d12845b228c71141c180a205d42ba890f124a004c05383890ea2228c0e3419b833e014405c81750aea28f44a991151492003c5268789002611c461a8536801f15d444c8d370d0202bc49289270fee30b456d819b1966342488282cf0872110400787af099a0bb445088670d7e16542498c24833f014459080510f1a01440cf917b15da1a820cfc19f00a2151477191290c8a38c429a85c6833f0144486805116a2014445180510df605d440b805103263b8c0028b2121f2029c33b819f1eca4074514832f0fe1067e5268e37065e28d20c9c531141d0146028812302ea01942ba8d7d0172164c0cf82a70325067e0ba806500a2048c8eb80b90b2618ec6be87a3102e0d043a48575045a16fc0bd8e67033e069446183b90ed2328c498419f80a2048c3d1868482b3164c5b688130ed20a3c68d855902b20f220c9c0a701720c0c3d182ef07062c4c66f891f16da204c3b4828f0aae15640ac84d707910146091817500ca1d242ba819305aa0cec05c859300be2e9c6bd80a7033e48bc0288d1b0ed208b41e083c3198216fc73a87dd12ee195455e81810fa21a3469a419f8582468202fc33b0152017c4d68bf70fbe4894322419d9482030450741938326247c5b68925116205d403280b91a2e))) (q (ReplayFast.packedGroup 6 0x1c46d78a9514562d2c05c807300ca378c67f830d1a5e32cc6358ea121a6021448f892916da233c3b4856711a1021600280a710ee025442e876910ce24dc4678c2080e7045c001c0231526004401d8a9900e611a405c893f11460bf454b87d3000601c2039c03b08be008c8508a99002200140398071011605a410d82a50d0624d468481ed0e1501ce01187610076117c8508a9914222a4c4b18011000a029c05c922b0c3e232c46486810d121a1c69387f7152a21dc3ea8bc710fe3f3451540239d7e004601d845f0172039c0088593004611a2008c01101ce16c4521803b000a029c0768a9500e601c428588fd0712240404288a3152e071c6af8751153224946978cc71afa28aa042c011148601c409a80e680e700ec0108799153201cc4518e0300ca1584660407380422a6401d80b9152e0bf443a807312960192039c021153221d417e8a970b6240b4508803b08be42843cc8a951b5e001405382c512c602e4042829706220e0c175832b0936242c515835700e6281401d8005014e0b142318b0880e70cac01d8005014e0b14039888d08aa02d43fd885711c22404800870501a60a9418a80fb0772385a05acbdd1722175c37780b518a206cc4e740ed8022039c2d88a43027601c40108799248e03b40cd808502e9066e0088005206905d600280a7058a1c7209dca43017200ec00280a711fa20b444788e1120204d4451890d0df619dc5088a2b1abe00f41978a9904b2205c188909d22de036c108820f036a265209ac005014e23f446485b10076117c032922b1afa0362076c79913a5039e0088a930a821e9400880e7147e03b2073c0e70e9222d43d280050df205bc5cf903481db004400280a701ce290c1628a99040225346d78a95174a08e2008c03b0002039c0388021026a2acc00290eb148e1e640538e6d142a2c542b78aaf173e00445178795156200f419783410be643cc48287f911c203e40769068826b04d401d845f0047243401141358172158c00080710f32039c00280a700ca164c09a820700e904d603285930076158c0008071004200140538c9916ee23242e586550bde293203ac0010076330448d403b800a029c01d8a7f000201c40738021151202e403a8065226604ec52086c7054e38949238134827700ec53f800100e20eb41a680e715060084544807500ca02e489985630d8e040e8b5876480eb00ec53f800100e200844518075000624fa03ac8a3007629fc00080e7121a283c00280a700ea0b2c181807101722a0c2b1802115121e64520819d06562be41c182970df6066a03ac03b14fe000403883110f32021201dc03b00ea0c442a28b2080eb00ec486803b0a8a34ac01d807502ea18ec45182fd1c461e342a28bd10c82001405382cb116a0c9c08182970706069c1318bd70275069e54a8a2b14862a646118a9682070014081807082eb1e345cb41038002267203ac39f00770014053803b0c6a0c04419810318c60a9a01dc005014e151401d894d1a523c64153403b82ea151400280a702de32ac01d898500ea0a9a0bac545068240bc3a2816f80e200048c341678aca20fc3fb8005014e3bc45b5855906ca487c4c741658be6356209dca171bea281a09ac5eb150904b632e89ff0cb5048e2cb8cfe81d3308409640d383d207ac2f980d101a6241c3f18ccd091e10d421688e681b70b2c0bf80d3077a044c18b88590fc901ce3dd8259112a23ca01dc357171900560d38266802706dc11a4005802a01cc06d802100e2071c00080050026019401d8e230622447c5488a9714562a540408c9f1526238475f8c611485036e039801501b61d241ce879901ce0a5a06dc03b00e60014188835f00e2000454c918714562a541048971148500ee01d800100e2039c2c491d080e701cc01d9247063101ce00a8005026a048c0748073000201c4135879901b6008a039c135017200540028311152e28ac54c901511c21fdc09d80710f32365c06d807282772a646d48a92826b02e400a8005062222d4073854100ca00041008a971ae628ac54c911f02ea327a091c021002601c403281231bc63ffa074c30f205a01c46d880011cc22434317807380ca29fc8508a931532005417e8a970172378c605876500e224d46c08d0922b501463cc87a500e237645494015802a0014074805101d201cc00a88b50b6204d40818164826b18bc77340e980e61254073401580e6039c000803b00e6039c0008015116a019482b87a1152a04d45158005213a258c18883071e32290c51f909314fe0b0c19483a514220e441c7803d01d20fdc5f5882b01a62ce449e840080e70014188835f094201c4000803b145601cc54a813b0bd6290c84982c3065225c454c821700ca0e941c7884110b501ce2508071000200ec0b388a300ca01cc35e86c70cca2e2c54c823d18c6074c7174073894201c4000803b000a42744b180b91bc61d944998931196605bc317862b00e62a620b7c4a100e2000401d8167000a07047308483004504ee2508071000200ec1cb8cd1208a304c1bf8379027605ba250c0871b022c045749221027e474224ecfa306f10d4e1cd811c800b001426d83cf004e12741a98022893b0d040388001197e31c48c34495800200ea248c367091b11a4238c593017111a60328ad488af123c24589ce86430c847ce896488a321747b543eb9d9e) (q (ReplayFast.packedGroup 6 0x3cc178800a82832ce480040f3814e03b40058135027619b429181a7024a05040b48005044202e42f98b87101a21244078145050a0afc1d58bab0116487407983cd01090a165cc815a828b1b4c36a864d028a3eb2110c52301da11a41df8135034e39720c2c32b010905060058125034e148c0768135030a01cc71180b90cda05041df8469075e321a0a0c90f12661cd4408867b0cf204ec336814106ea0dbc093811307061f44643842508d105061d2890f126605020c2c92f001505063278ae4824b0bdc00582cb125e0012006c7a7033e18cc15f891500922e0c1508220801704d41f280e70ce619d41658005070211a405c8185028619b40538563001602d400680e7014e04d435f85f301c62d0c1ce808b00ae03b40db8905140a22b447084550a5221c400d40578f0e33dc1ed8c4b02823f4a006c0b9014e17cc0a1813b010a038c5a18383073a022c5eb85231c6a03b44568cf71026015a005c45f061e061405c813507ca039c33a86730286029c48288e10be6243c477880d101e2e1c45685630d7e04ec6a9852907ce16542c883f70016003424784230aba197c3168125050a22721fbc44510f6221422c8ccc87cf155c2ac848f088a049447c41458222044c0a243e587020e9608b8468873f155c78185be80af02e42b1858f1c6215642ab8efb04f6044c02b4381826a06142f98143121e24cc6c480b886bb08a47874013850e004a1abc2c30a4600840764185861e01cc0c280a706ba148c0d38381000a0b2c05c8143000a15d4162808b067e084476784690772164c1ab87688703069c29182c501160dde201809686bb0614187807306ba03b4161808b13aa021a1aec02703090d5e499893111621fdc65185290e9e0b7c0454343804e03b20c2c18501da0b0c04581a70cda0d0c5f4830f00e602e4161808b072e1bf40538143000a15d4045813b016645342948b9d116211a4186c59306190d0e0c280ed061e01cc0d382c30116326c0ad81430cda0d0c0028b4308d204d40f284710f810d0e3a48586830b0c3c0398185066a20820c2c343000a050c6da834301160b142918021060602140a18135017211a416482c7058a001433f813b0b260d5c22b8557107e23244988c211d1606143b44357800a2fc41c8891f0336204c53a43438cda0d0c29182c501162d0c2348335075a050c050875d208e1584053914b01720d36456859316e90d0e0a1839d12461d743ac810d0ac21e1c3ce8469208e02e41a0c59324921d92116c22d11590a6e1e78379063a3efc20c8d9123a900561bf829b00290c3e2fe8169061e0bdc33685230f3a367219cd0f501d90ca66a0814286331e74866430f861e0c642468142863317f40b4813b026a050c2f6867b061e11a4053866d05ee0c64000832901710cc619780848653158c48785b7117a0f041e189db0aad0c6616280a101150c5e0d38b24862320fc77d430f8bfa045c17b4307907e0c1c2478556860f20fc420855905a2263a180c0b7003d0bf63c7877285ef04d4073866f00e50b2e09a867101cd0b06443888b0f5e079c3de42b38f06146467b429f8be61b4c5b44051907e092c48282cf08ae014214cc08707aa361a14bc56b05ed09ae3c38c4884d3301c589410586aa10840a3810484cf0b142064263813e0a7c76740ef81de0aca12fc6bf0fa602e212cc56b195d00ee2bc803a83c30f140f040959eda025211fc38b0661018e3d3806282bf01ac57b401b8036057a11cc33910e5086e39f8478803b007425741018f3e33ea00fc01f0201085e00f89ae842b0f5c61442118f22149a104c01d1225081e19a90c2837b3d040de414185420502100c79f08d507de31c90968097097c02541ed8f0608520f4cbb90d75074e07381431e0a02d20e1c0df068500060008ec8838300044eb40e38002038a0dbc00113bd069e00086f2809b0004026419d80021a520cdc0011dfd05d6000861082e300048f7416f8002478a0b4c00123b5059e000847482c3000481f40078002001a0adc001146d050e0008ab4827700044bd413580022b1a07dc00106b903b60008a6481cf000456640d380021ea205ac0011515029e0008a9a8117000452740858002287203ac0010c9101ce0008abe80e3000432140658002191a02fc1c320bd01462ab855d02b6327201dc68b1f7630944648eda806f02e4718803704860f9c1c18667021a1d3c2428e8d0ab500de71887751b4500d65c580868047145c23e402187ca008419280231b222d6c14c81f7004248c2011c3e500420c9401181a905320ddc1344023822e0f941c0817118f1008601a83e5004608fc01040239fd631e2010c229100e00147188fb70d7a038401986e500022b1c6f08acd19ea19c459140118592115a002c00115a5000e000897b14f22b1c08a811108ad00060088003131a000c8168003000224340b74001800600dc01180110076001401080710002258c54980730f1a01941608a2b00be02e46f186c70d06014449989310d0e32cc76a816680e739b4001402180220d3404583ad117e47ea001c011069a000c000807101160eb401082f90c1e47ea010c0230022000c0008071004201cc451816080e7008c001806500e617e4557910f00e901ce0088003000201c401d83ad069a050a001c03b0046004416a8005014e258c5498a11000600843d18c6310a6) (ReplayFast.packedGroup 6 0x1c2412d8e57052603ba0b4c7a705d60ec41ce8bb907f2146c8188fc524660f720a8c1070c7e0afc311414b8f3e358c2f44145835a0e0c4d241418f6622a2092c32f249e022a08ec00b024902f679e8522815304ec41f83070ab2148c086837e812701b4034858c801b029c49989311162382c294808b016634148de400b814e02f400587a7001a19b404980a90ebe001408e85e504c214540458a2708360c9c19f8085028a148c4a280b8823b024c336800b0f4e02a43af8169017a00340c78191010a0514291811d07b60f5c51383ff07f62e0c28a90090c6613ac110808b05f2167c1f6411d8f4e04740458369038d04760c88085031e05ec3d3875f000a23f43fd81a102b626040a080b48153024c00587a7001a04d433685610296358c2c282bd02a207440bd818b032202141098419064e0cf419a815b01160304142863100e606e405482c50a46047449142138be6064404283cf0a46356c1d9808a83a3002c0a58d63057a00342b080930f4e04d420e8c6d08420f3c045833f0a46357404241518f4e1cc444085db03a1052e0b4809300161e9c006866d029626a410981510e622e0c2ed831282a3084c23485610f4e0a9415f89ad017232b4042815101164564043421388d215843d38633135a32b40428235054a02e410d815182b602d401e81350be60014060832f0442148c1e78959176a22b4459817b170e2ecc20d821305ba054211ac63302b626b465680850ac21e9c10d80c1065e088429183cf083a05ec1424221800a0e24110421b81160cd420182f8829705a405e800b001a19b40a0c6310f4e147439882b9182a300c0238393135214fc1a34093817a002c3d3800d0cda024c1fc816902821474318853f0e62102c2f34141829606841c189ad195a02140a083990752148c110808a8283052c0d089ad195a02140ad80b5135211a400083f9000a15841c181350172086c0a88baf01160edc060831d12b2076c0a088ac82a300f409d8327066a022c060895915f22ed445688b705920b1c59c88031fc61efc07c8151120d086e0d089ad195a02140028383035a086c11a8327066a022c06087c512b108d6037851b034226b465687a7046a0f3c1fa83b70bce14cc190423582b602d44d68cad010a00f43d381c7083e0304197817b1769086e15c840507e6069486d831d076d06865d8833d0c66305404c80491b9a01ba049c21b00161e9c006866d135206840498bb1067a0afc60a8049056e2e0a0d0c3d707e62e0a049c21b001a002c3d3866d03421c9c3948515057210140498032834319b4005800d038e26a41c18889046a0ae415089e5034202141108522846b02f4006800b046a00ca10dc21b070602f4005800d0cda18cc31889ad195a02140a28523046a289c0e3822182b604d42f98220838f1e9c045833504c241c486d81c7034908d63d385150bca177c1fa84070a660c7a110c0c1065e099a10dc0bd00161e9c336816900e60e741d682eb07ba148c045851b0322177c042853f018215bc05a40bd80161e9c006866d017a05a40b687a70ebe358c2e685c903f20af427881d1944e10720b6c2eb0b061d5a05ec00b125e002c00280bd0c66056c0b680b9001a0f5c15c89e5010a1e9c336821b038e09842e4808b065e074210dc00d000a02f4318863302b605b400580b9016a0f5c15c89e5010a00f486d808b065e07442b080a7018214a47e388b683a3022c04281450a462514053416d805e002a05ec00b0f4e003409a866d02da289c05e86bd0da20f7c23482b905f902f6006866d00161e9c0b68a27026a00142f9867d0cfe163c09d85a500660ae44f287310e52021428e82610b92174437380b501160514733841d08d2148c193838311fa2384498829f0ede234405e826682db14542788726828b051405c40998f4e02620a2c66d063200340b4800b02da0c6401087a7028a18cc15f8215170505167d1851b0632051404580050f4e02140ad832f0342071c01785e50bbe05ec29f80b5014e00f4060856b1769071e15c82a10e5906867d1851b079e1e9c18e8325080e068429a85e482db002c00683cf0f4e3f2c1bc81c7057a0ae41248d9105360c94208816d006600bc5b241c7879e1e9c20e818f031604720a2c3cf0f4e0cd41cb87e7083207440e482b904923c3a079c3710835014604587a701da07041958633057e021444083710799003600680b8804709ec11a400d81e60034002800b0cda0e743cf8758801b04d407980a70cfe0514006802302762774402813501da0d7c2b5846902b604ec691805111c1008e0a2846900020b2c00587a7001a056c053856b026a19fc0e3874901e603b409d866d024217cc110806f0a36008c10d86311a462e6405a88e105860b345bb808b0baa0e5c0429095005e42b210dc51b026a17cc3d3815b08d204ec39887270572222401984f109de485c10d80b51732348c16688e1215a2ddc05fc5d50109008e28d87a702b6029c0bd818b03220214023832d017e0a14318844907261cc401182b909de00ca110c1210f4e029c03682bd0b1a08840bd8191010a0cb405f828505e314746804285810a029c53980b484431e9c8778b7117060d6c0198715212217920e6c6330f4e0afc0c58be516e1003616581c70c660514079800b0cda1e9c15f8c1517ca2e0c7d19095001a063c0e641458596))))) (q (q (q (ReplayFast.packedGroup 6 0x1ffc72b81b3093d042e076800300e611a407380f3811602e40a182c30147164c68c408d97ba1fdc17140898f3e099c35b84bf029501a66b1879f0296057c25f806e80ab151c0228039021600cc06681470145000e00180ed03820c9c04582c306560214034846900aa0afc35286a90d4e1a4c002818d042604d4042866d01120dc429188fd18a62fcc49889250ece195c4874089831a0afc336841707061d3448f8b6d00021d9a02ac06908d203b4045832b010a19b402a80050112050c046818d0251023602a80690112034c002808b000619b4193808d12621fdc47e874d0a460e0c079408d80aa01a404480d302860014073846901da022c16180030cda0c9c6a38121083602341df8523073604a66869047010202e2046c08d0285048633683b906e23c8c3b4876716de148c09a85930d9e1f5c433838918a63f545f98d0d101620dc49281290242213470682f2811b11c43b4408980aa001403480e708d203b4045832b010a000c33681c1064e06440448033056a02344988173136a105a0b9c3270cda022c02a8069000a03b419580850322000c044803303820ad4046893101ce11a40b9806900aa11a433680051e820c9c04580ed065602140c88003011200cc0e082b5011a24c4073839b1f46343425f8189026902363fb88fd0e9a148c1c183d1082d02260768055000a01a407384690cda02241c1874d123e2db4046869d1f4605ce73b8522811b01a402a84690cda001404483830e9a247c5b682771e8203b4045832b010a064407381350d72325425f817281130704076800301160cac042806908d2039c02a800501120644336832722220234686806f026a231425f818912621fdc05c8f69014d062664a81738b1e3b72046c32701da022c195808503220704001808d0a8600bc01c8fb30c1902261b8852311fa24c473b405581da022c19580850006070419380550d5e0ec40c481bd0f3e161486e82b5006602240b989190a4106f634d8069000606241dc846901da022c195808500aa063482383b101ce19b40a18767126a34240de8c75016906f6076808b065602140e08327008a18e405180390065062603484690d3603b4045832b010a01540c6904707621abc073866d03820c9c07a841b082e050c3a982a5176e04f201cc0dd007104f6248876480d301a4352823480d3000c90e81c1064e01a415f86a70f2247b2034c0050006487405c80ed01160cac042866d03820c9c0738069028642a42b28d8f1252233c09e858f1c620ad42e580b50c72278430981bc827b062433680e7064e070400180ed01160cac042921d00d2050c00280b91b1e249c68490a9027a0a9415d82b5082a00cc06e817903b2130c0de8c73016907663768d930efe1af40e9413d81ce0c9c0e0800301da022c1958085243a01a40a1800503b204f4019822b026a1ae412f81f7016908ae375877e827b061c68e80dd04ee04f40bc41d981ce0c9c0e0800301da022c1958085243a01a40a190a9000a1a742618135037a097c05a41bd808a18e464841898cda039c19381c1000603b4045832b010a48740348143000a06f40c48f1f054a26420dec0050cda02e46c78929119e159490e858f1c6216b415a8419083e47b40bd8fe90b82029428189d9016a011431c8224831302e46c789271a12039c6d0877c80d306443c9841f037a0ad401985a90312179425f8520800719b407681c1000601a405c808b05860cac0428235000a08ac2d381910f26099c053856b05361df41dc83d50a460e243a8891f10c60dbc11481d90a1a137c33586b88537169c37484e5118a1792133c2bb04ee4372115c0ed0116001419580e7027602e4264814304ce02d405385030aca363c49488cf124a22c449385cb20a225642928eaf1f0a17142ca82e705ca10cc4608183138e205415487ad04561fa2133c0ed01160cac04280b9038218e40228d8f124e342404880c9054a1c2c27a845b0a8e120211ac0550762038a034c0030cda03b40e0832708d201a4073808b05860cac0428235016a18e405382670d3604d48238293808a024422d85470192120415284f50e0e2414480428582924802133c639008a07dc2d8866d000a034c634891f16da099c35c84bf0986227a133cd0d031a11c43b489c10772148c1cd841a846b000c073806908d219b42388ce68443011431c85110a9a373c27687fc80d311a400180ed03820c9c073808b02860b0c1958085032201a402a8d0d000a04d40538221046a01bc462850d1db908d603682bb04263972110c58f017215ac6dc40698286000c073866d00d601a411082a5125e1ae40a1892f000a03b4045832b010a064423485430b421b1c11a83b9077e148c7d1837a846b1d9c85789350ac234242f084f50e0d0886076808b065602140e082210f3e03de1d880f68443000c073866d000a0c9c076806b01160cac042819108d2084c2a185a103221b1c3b390fd215d000e33680ed03820c9c15f86330d4a1aa43538693024204d400182210116050c195806301090886234800503a3074405c421387720efc20b8fa30a45074600080808007132433683270172022c3c886e523da144c397813b000a0ee41ea80b509ea145429181430aca363c5f98fd5124e08cc1178231000604540898867009a10c442e41c7838a186a063c0c705e506862cc85970ec6) (ReplayFast.packedGroup 6 0x342432588711e0a096c06380a706ea0dbc09382e5014a15cc146852e814b26ac8f9869080ff00fc2348009016a03b4001807f07060bac1ce852302da0292063cce50e12096c08e827d055e192c27b8236814b126c07386c70276050c2818e77126624c449a8cb3103a34246b3825b02be02e203fc0030eb2002201fc00900063aa405c80090006029c073803f0286158c05a85030f0e03b404582c31aaa01cc1b380e305d62c6c26089ef026a047448286bf1e5500fe001806903820ebc0a84009801200140738003018e0f5403f80730d0200fc4de80378172001405a80e7028615946ec86bd014a1dfc2c78036807f0014073807f00e61a0400480c707aa02e405a808b027607040ff81351c46439404689010676050c2818565113237646398adb123e1af436286c3055e10f4409877f108626ac2c787dd007e053c2ac407f8012031c1ea8005016a039c0018069038201fc09a825f11ca050a03fc17d00fe0f547188f1f0efe13540c380dd0ee2046c037810b038e021a085c4b5021505f612186eb0cc9042e7a68086818f0014045852311fa23841c48009017202d407380ed0276000c063811d0d0e1a24338815f02fa1af4332822902163f7a0bec52311fa23841c482c310e205f47ef8b8f06e60a1c18283bd106e3c6c433417d8a460e2405c810b902224ac5b5810a82f721c40ba85f50f6505d643886270c4a07ac483415f8226044408a885d0faa26fc43887b30bea115431240c781ce02d4002808b0a4623f44808389017203b4161813b00d2039462983e9124a057c5f98fd5018e0a2413e8d6e818f0454089884d0712219c3f087ed02e617dc0cc8269018d057e0458523000a314c48f8863124a039c47e8901016a0fa44708389017203b4161813b000607040ff830507760ef40ba87dd0fc2210c0af8fdf022a05cc2fb8269014d05ce5af87b282bf08a433286bd1ade093c157400981ce11a43638009000a02e42b580a680b33df43b286b50ecd002600480b500b2039c23480b909fe13e400280ed01160b0c09d815f0eca36e40cd8931071e0e4441f805b243e2284595415f81ce11a405c84ff09f203b4045800500d204ec2ce8543014e05cc0af88e1161e1fdc49a8c6717e23df40ca876682e70c140f590af1f26219c344839110b9057e2c784ff058618ac22984610a7a22b445880cf16da2bac492831b1efa319c5f884a680b303b4045800508d201a400480e703820c9c0c8813b03fe02e40af8059126224d43fb8d091caa1d3a02ccf7d0eca16742cd805882bf01dc85985230ce21a2434382c302760ee41b887671f2613244998931126a0e4442c8cb3107e34243ea805b0e1222844d5827f0636079c90f87b3092602ac2ae407f85760e6411e911a80b301dc344868700fe219c423885d055e0e441028708801311a400280b501ce03b4045806903820c9c0a18503001201642cc859702be219c7be8937119e36d42e2415f81160014234814302be039c05a8503027605cc2bd857910ba0e3c3448d6c82e7022c0028469028607040768069064e002402c815f01ce02d4281813b03fe01dc343868910ba0e446d98f93124e247c6848b6d0341057e36380e680b3039c05a81430a06001409d8db500b104be36781aa80f33df46a381ab0ec9016601f85c11f6a232446386cf0d9a1fdc5b68c670e96351c1b6403f9b6615ec75b400981a6050c00280b501ce0b0c07281ff02f600fc02c83911b6605f4097812b124a249c48f884d10b23424179807901ce2db47be80b50a06165c03f884701de31cc5b68f7d0b2e1f8441187f50d0206fc004819701aa068418d403f82860014073813b01ca00fc2da85990b2e230436783c5215e1a1c34489c6807f050c00280e701ca057c4998931126a24dc69387f71a12319c46780e7016a050c281813b01ca07fc01f85ba82bf3df46a387650d9a230203cc6c703361d941c18935084234241528f04807f393c42e87d50aea271c3e6884510fe01e401f82af20b236fa0a8c79f21ba1d7c15d8d62828f400418287668253054404140b18442015202ec765192e16ea001c00300e603b404582c300ba19b42f58b0880bb0c9c0e080690006017415f80b102e103de15f8bb90f3a03da058c0450c7e3e3413a822680d303b40c2808a80bb04a40018167016202d407381c101da000c039812908d201a40a1850301ca19b40ff805d028e223c480893118ea351c36687dd0f9605c486f4147800602c405a808b00e619b40538171028d01a60c885430112059c3518068828f2f745bb8e9f1d01017633686cf1efa24c449a88ed1a1231d43818143054a09f43cf8b2721ba017409a4129800602c405a80ed01160b0c039866d014e04a46cd844d026904a607380050d6626f48968142821726f40a140b18116000c039866d01da070422f810b017204a40a18147026a388c05880a6821f0bac07140b181ce1afc161813b0ac624145c3880d0e6a2c2450288e111a6203c220843909b205d44388607110e0c2408780b10f5d051e085844d0382000c085812901da01cc3368146819b151c066414781160b0c00280b9028615940a340cd819a373a0a3c5eb185904a62a689bd0111042e0e0800302161534044838702cd02260c880890d6504861618841170e1fac58489011262234c4788703192a2b9430386ef0cba)) (q (ReplayFast.packedGroup 6 0x5261f880b4828f3ea41d18147177240ec09f8014828f0e8c3ac41398be6366c21f83f10c0a0b4c2b6815d11a504ce2cd84d30aad048e1d18d630246021a092cbdd16ee210412e8b34824708ec58591d2819b3b5402640bd86d61562047c0a70c96047409d87eb121e16dc47888bd07861974096856d109d023607683170a450036368864b023a17cc09d808d010a023c05a80bd0ac202e42c18d6307f2029c1f880731e7a148c006827111de243c0d382c5043502f63cd80cd02462ee41d8818f017a022c6a481a718da098415c802f221502f616280bc8247493c18c808b02030b1429140cd925e01cc325811d0be605c4584408f811e192c08e808d010a03345dc83b102650336100815b0f36493c3af8319125e049404583830a463a0c039408f811a0804023815b0a3a1e6c36887610c9604742f9813b0172358c1fc81f9057a1ab4444892f00e6023c2ec80cd0dee09ec151829d04f206b459988d316da2ce44758b870f7e3b5432d8f730f7610a41058f330a4503362778b4908f5023e28e841d1f8a00cc29f91fe811b1e6c2f9808d05d6067c0ad81910da2023c3af92590d4a1c8428a807324a60e5419c808a811f0644080833f069603b465e808a811b06442c181fa80db192c0c9806d01ce02340c8808f0a86052a047c79f0b0613d425f837d249e0e740458523058a0644325811d0be6150c2f1858f120a240449885b70e0a21e41dc82a5196203b2046c14308e2050c3258193014e047409d8765126220fc4768f73045202e42b1884f0ab2148c086839d06fd01ae1cb82ff05f60d24609837e80d312dc24c40638a2a374c594824502720e6c2748bff0bc9014604280ed00d222ec0454049843a087c31f8048801315ac61640038012045c06681c100120afc076800300d20c9c028809b000a01ac1a883cd00c601cc04690090a3614547d185eb01160ee416190130116148c85b8229092e199a046c543079a1b8c3708a090b4a023c29e40638a860f343d382bf0c6624547e88063141200bc22e853c80d70c9c0e08069000600240668051013611a405a82bf011603b40a1808d00d618cc03980b90bd60014161813b0246301c5f841238b2617ac0a38123029224944998a711a8e0a3c17441518d1a06ec3034149858637ea0a3cf6d15b231aa035c2bf00d61caa046c09b0286001435e86e30dc201fc0c3852306e2105c1c180b90aca164c0cd406b8136001415f808b09660234035850f028e148c03f86bd1ba1051e15f83711ba21b8c38c9108811b12cc8b387190cc5014623480cd01da022c00080510a4601fc004800300d20704002808d032205440b483cc811b0024002879d0a46070415f800300d20c9c0a384210832061c04641478286002409a84690002002c076813b070602e42f9859310f224c440e88ed0622359c089812c811b1e741fa903107de1d7c28f8fc480a300240e082bf064e014446b800480a311a40008009001604d4045800301da0234039814700a2050a0a3c5f3058637fc3b383051b6a33a43a5408d8be602344708931028d03360e08009057e01a431f8107019207bc04340c78016074203fc8fd19e10026076808b058604ec001806903820c9c0738009008a01fc00280c708d202e4053856b019a050c00780730c7200e40a49175185a148c08e84d5006905262f9813509aa199401a90ff0446089415a84268073061c01c40cd8a9a06446e780cd0431031e03f876102ce031c823811d026a01fc00280e700d2070400480ed064e029c31c808b058605d40b68142819b052406641758be615d4616416d832201561498054818f01fc3b08167018e002403481c1064e02c42388142816318e40fb8045032215340b180b100dd043e43f80f2818f01fc00280e701da022c161813b0d8e029c3b28933126222c43fb88fd18ce3e1c79887d1100a225c06340f3916238fa063c83f0c9602e42b5921f04b214a203fc07f021e11a40638073038201a4001800900f2039c07980ec818f01fc17581c100d2000c004832703ee01bc0c682850eb901fe063807f00d207040048003064e01ac066840f0eb9057e87f891c818f01fc3c38469038201a4001800900f2050c07380ed01160b0c05c84c10b2634646ba807280ff01fc05c84c100d607040348003001201e407380c702be11340e080690006002403c814308d2164c6ba819c82bf0e746e340c7814e02e42b0849b01da022c1618003026a047435f85f3121e2e1c4778bc5014a3aa41948468814b123c08e865d115a148c119822f003614a203fc0030ead01e63cf815107f23b9428b82ea807f164c2b185cb1196232446388b1107e2db42928557192a1d9403c843b0866135c6f34009807e11a400480b501ce000c03f879f0286031c29180a71bfa140c3638749011604ec03480e501da07040ff85610216046c05288cb1266172c0a7c1a10ecd029636385030236096c782814f1162349c6598e7f1d5e21c406180a5051a10dc1f0846c8237140c3638903121222c46598e7f119e3abc06185cb0b8a166408d414f8a061b1c63a87c3120624242cc88b1196639fc4678eaf0186171408dc17b1032060a085c6c70276192c2f9811d198231d42cc8903120232cc68a8174818f02d428186c70e9203b404582c3027607040ff83bf1cee33944998931126a04744588cb3103a) (q (ReplayFast.packedGroup 6 0x45c03440a19c4604d408e80730286004c0ad805501da04ec04b84690142039c82380a90196069c29183bf2022392486084fb0a0224cc4988c811cca34540d8815481970eb407581ad12720be417f914d17760ff47b080ca81d7320430390f101e902a605080e7014e050c009815b012e0eb42b18593192a422c1c28931055a11044768c890151028605381430026056c02a80ed0276025c05c80a10ac6164c0d38523011a243c3f586d90dae22f41378efb109e155c2ac848f022a044c026897903ba068a050c4130f3a051a04bc013012e02843c380a501d604d404d8467089601d2075c0a10116015407682c30026056c08b8eeb01cd02961ce811701c502860508013014a03aa047c593011d029602a80ed0286022c05380970bfa11a409a80a301ce02e416185630b2600fc64a8933126222c4732883f04963abc292826f042d028e3ce86a51b39025e04b878704e601cc045805501da004c0ad811d1c462bca04bc0970143026c051409788d201cc045805501da004c0ad90f50269015602a8097066a20d405083b5069d025e0a18055012e02e415984690b26022c3ce86a51b3a148c16280a5011f04d400085f3011d02963ce801316a63e2c92082ea812f015404d808b00e6388c04b82b308d1025e02a81430172164c04b85231246009c0868085014e38d42b1822c812f026c005801302b60b145c440578b5e22f202ac05506ee0154009808b012e1e1c1b380e3014e1584175839d163613042918581058a04d402b81650109025e0a1801301ce11a40519047023a04d405c8593192a24c447680071eea061202ac1430026056c0398055017201a404581b9089a0474711860711b62e4c02b80851c6a029a02ac469012e0cd41d680550285025e23480730026056c073808b000e061411480a3208e04d462b90f1164d020e1ac809680d30eb4071401380261e7415f811701ee01a4352863308ce3c3405281010242020a080c79d0d4a459c25e8202814b1e7431984670d4a029448a40f78f3a0eb45ed882880d3042c03480130f3a03dc0908103001604d4080814282432ec40944101814e01cc05a8171138a236c5c98e69017101a603480b881070afc31f879d17ce0bac0418b830ebe222415191ea80d3004c09081391c46040c04580a70286021403484fd0312040209cc2bf0c7e1e745f382eb11c5048608580131c4601cc04580b5014e002c3b680848217026c0094103820601b603684688207004c1c3800c814b0afc3ce817717063c34151851b05d6427c501400d801a04d203cc18b07b2107a034c08b014e388c0768143010a0b0c27e401981820b0c40687351ab22e4c40087b70ae615dc29591b90376141400c80d101f1014e1b8841c8027004c1d680e300a6050c234834900ab039c05380b90d8e164c2b1810280a724bc009879f13e2388c03983ad01c611a405c9047026a047407381230a46014c22f853f0306069c0468b0902da28142cd859d090e08c44fd40538a46029c09d81390169004e02a892f00aa0e1c02a806d026a0474039879f0116029c009833d04da148c1628d9b016a14fc0344013814e01540368469026a388c823811d00e6022c073813b000603b4161890510ae23848f9805310e2366c05a853f00f202144aa80b902da243c5848bd711de10e412987bb178a0e9c24f80130b6d01b6045892f070e019c4728073023a04d400180ed07724874053815d0586366c42b80b5062a033c14a40558116039c02a80b90f0e065413980ed023a04d416185f30d7e01b41b380a701c61584175839d121e2e1c24d88ef014a2f12036c0e700aa1e1c13981350d7e02e42f9808b032a03b4161811d028601cc053856302da243c5c38b09045223bc2208bc51e6a029202ac0a3011601540538bb1026a17cc0a180850312148c162813c80ab048423480a3208e04d408e81430116039c07682c3021602d431c814f06aa01b40fb806f031a01520a7c1430be6029c07682c3010a04f627e80b88217411c09a811d01ce042c2b08c7511fe2db409e412181ce01cc23480a30286029c0ff808b02422ec404281890a460b140a74189867a0e741e7892314022cdc799892122220922090c0e700e611a40519047026a388c08e808b024203b2051c0a30342062400341a18146056c23481430116039c09d800301da0b0c05380b90b2600fc2b186c703ca1d945cc8cb9126624c42fa83c710b232cc41f8f9b0c56156426c813301560b020ccc1e50bd63ab402940a388d2050c04580e701461b1c5d880a708d2021405c834d1c69053e2f586c71a32243c6ac85b3120624cc0a740a3814e11a40a1808b01ce03b4051869b017200fc05a81978c721c3404340a381ce11a4161814300e6028c05c419599ee1e1c1ed877909e209ac7ee86f103860ad4792919718f9064e160844e83130e741e7837a830f098c0d2809e830b0f3c79941758ac623da07acf230d820ee41ae8b2681130e746c38ae71b8245340ea407980f20e1c0444069830a0cf43cf858b02ea177c2c180f5144e116c03484f2830b08540174175867a144428b817483071e7c1d681cb042a358c017924f2396177a0baca2701e9048e3cf8d490b0a048a0b6d0730cb903563d780d482a716540a985be81ab1fcc43380d505d905a625c82ef0a79057607682c31209052e90f83451081) (ReplayFast.packedGroup 6 0x3b042ef818f005e1aa415c82f080f31e9c04c8fa3033d01763d38633057e01e402bc6930049002e00c805d054e022c23480a7028600142ba815b00ae04d4005800118d242bc4928927123e22c465988f116da3abc7b98d1b19160a1c2cc83c9019a0b0c7324057828600142ba813b0bfa015c499893111621fdc3348c690e9e0e3c05440578d26050c00285751a3602ac07682c31a8e020c05c85930eca0a3c35e8663090a0e7c2ab8057118102ae68d83030172164c0ac8769051e231c61983c880bb11a40538143000a022c00c80c7057e050c002813b0c661a4c05c86f900ba24cc49888b11c6a270a02ec5930aea1d9402e86bd052e2322054c6f90c96272c256852481230244370835a814b159426781af1849028e1e780271f960de449082910839024e9188215235901ee03d817f08a21702006c00d012500de0068036814300342c64021801a008204dc00d0335025e0068166811f003408f4089801a034a002c00d000901b6346836080b71e9c02d406b8aca056202dd00906b6146c121849c804b1e9c37187270e52145401240498f4e43540174013831e004a012c2b90065006600c807301ce003400280a7017215ac2f5868101162b6c3a589251a5e22c45e489a3001a001405c8959014d007e782844e8033006400182110032029c04580730bd6007c05a81710092495a00fc02508d200640018143014e022c00f80419762010200fc00d00e617ac2348003000a15d40458085065e056c00f8d588033045c00680250286029c00c80b5000a15d4045807300b60314076405b801a00140a1857500d6016c6aa406b88d2056c06c914f0a46009c0424019814e009400c4041804e03642914019822e003422f8005028615d4045807302761be4234804102b618fc15f806b01da00640428045020e0d5406489e102be07bc89c81ad1f3212241bc8522803301cc2f58019028501ae035808a803f003419e82bf0c7e00142ba808b00e60b1416382c900da26642929051010a007c022824d1f1901b618188ad02b202e2035c00d0df204ec00280730286117c234804102b617ac2ba8bb1010a356402dc33d058a148c02ac3cf12d901062f5857521ae06e486c8055010621043ea885d105a232447089310f9e211445382831d163c84056886702fe010202ac2c70592015400f8d42809f32b45d889ac805b0b1416183430a45009603985eb014e022c01680b502e2009408b9257001a001409d85b10df211a42f581251aaa020c5c38b09115e223c470857d11a61a3405d84e1166a06cc02d40258bd6029c02480250749012616c82db170900962f580a7024a2384270888f058603b416285230df2013c0128c83170a056c336811d035a0f3c1e68048809f003416482c70bd6029c002813b0b62030c17082df1a962df42be89250616016a016c1170059010e00682c506ad00b6045807308d2010c035800d0bd6022c0028b8711a605440068005014e17ac5c388ad009e234c42088e1105a000c181845f01161be403685290ac20c9c2f5802d010a0cbc0ad863f182a00a415f866d0d7a181c6c6840080db17ac09d80c3018202ec173885d0c121f344228861003e010419990d303be0ac4106406b801a0b5c16d82d905920b1c2f580a7000a2e14035801f0d1a3b344cb406b801a0b6c04480048087010c05340559f0e15fc061806d1a61010e234807300d600340458005011e0034002808b0106003422f85eb000a04ec4208b870ff6215c470893111a621242dc8cd7219e21743e6886701fe38cc0768055010a030465480fd0372010a036c3910afe01b4294406b801a022c039800500d6023e346838f03762f02035c0730bd6022c00682c301da0b24163800500aa0214060806b003e02267c3857f187101ae035852a81070e442bf80c315f101b645b88b10f6e249417a86030ea101ae57a88b30cda2c1c60a86090372056a02dc05b0fa222ac3d68509086a115423240538a7e147486585e90ba600ba024c7a7057e0cf403c80490dc607cc2de9008802b43cc89f40138736014a006c015125e01ac00a879f001a27c400980e7026a056c091852300da40cc076406d802a020c006406b802a0ecc006c015070e0034039808b002a388c03680e70026056c09a8c5711a623ac08e9047164e08a4009815b18ae234c57990f301da0614291400d802a0e1c0398e23023a022c00a806b001a11a2035c01302b600540f68af301d901a61b880330316106a02ac33f0061005605c8097075a01ac00a8eed0ac201a404d80e708d2029c0a1801302b60154076813b0b2600fc04485231c0227042fa8933126207943638859196620fc675862b0ab202ac0ab813303250226053805501da050c04b806b00d211a400a8593075a3bb42b088f7048e22b4463882b035a004c0ad85290b7e02cc60083270696079404280f1041d005604b806b00d2005405c4069875a33f4034401588d2015400a81a70a46023c0a14015826a01ac0538143012e237c05180a501ce11a400a810d0172158c2c985591e86325200ac3ad177600541fe87e680d7004c0ad805501da025c1d680730142026c07380e308d201ac0d3819880d702e404b80a101360eb40718469014e050c2b18175115a2c341d6809b01c611a42c980a70ac601ac600810d06961564044883f0772405a050c0970142)))) (q (q (ReplayFast.packedGroup 6 0x50c2b2800b01ce022c09d852302c20b1447e8389091202648ba8925123e020c48080bb0bea17cc2fb886302e61ebc41c804b02b606d400e83730856044c4df404b827617dc2fa87b9104a1ebc002808b11fa24040a1800b01ce07fc020804b0f5603b412b82510e1642dc27d899280870b2c09a804312e501ae6c3814521f5011606782808037029c234800b01ce1b1c045807f008a056c00d80b5017201ac00284690d8e04ec16181e503c2020c5cc8cb90bea17dc1e380790b36219c026808f01763dda03cc0050ad611a4363813b0eca026c0098933071e1a1c65987d11b861f72035c0b506be029c234800501da009c03c80850b361674060803d12b222b44598b6d17661d9c76b83c88037002c073804502b601fc1af80a708d21b1c04b85fd0116001422f80b90ad6006c0768089059604d400990af13d605ac2ce83c919663f8a00dc4690d8e04ec00282c303ca07840418b99197217d42fb83c70036166c3de8867111601ac047401b800a15ac23486c702761d9404d801312660e3c343801b021e1f52044c00b079e021c5fa8d87210a26e41a94079800a15ac2348765013624c41c1883f19963f2a022c07f014e002c073808b000a011404280c100f20b2c91380b880f3029c04280c108d21b1c00280b90ad614a445688b116da24943b38b13077202ba022c1ff014e002c0738097008a022c0728bb100f200b407680b50172001404184690d8e04ec2b580890b36167404989331262213442c8cb3121e1fdc90f88711e623da406a8209182d024e3638f7d0fc2219c0478925116232cc757817a811300142b5808308d21b1c09d87650136004c4998931071e1a1c426890f0faa082460b814a80ff11a400580e70d8e022c00280070a4623f403f893101da1d9c19e83b912d901662ba80c90e9d01160058045000e0a9c0ad846901ce1b1c04481430116001402c8085014e15d4060809306060b0c0f280fb125a32e41c183b9083610644908322812703040a180050aea039c23486c7011203b404980a3070624b2049c5750e6626644568b7716da2ce44648d1b0ece189c610828a80b3002c022800701ce056c23486c7003217f40a1808b02760014072802d004e03b40f281e119720f1c053857501060164660811b0b2e3c5c21582e880b307943638059126624c465987f71daa327c6338f310bea006c06340598d8e346c02c87e1011e20ec035c9251966113a022c1ff028611a40458005014e15d402280850182026404980b91c6a01ac4564093811603040a180050aea11a400580e70d8e04ec1618083018a117c6608e7f01561664481892501250316002808b028615d400580c1058624b41c7808308d2039c00c85fd0276031479880c9924a22c44cc40c78aea1b1c06286870a0201da062c85d0faa016443f80f3126502661628988808b050c00280a70aea07fc234800b01ce1b1c045813b01ca00b40418045016a140c66080770b321a1c34489c710ba171442288cd118e34245b68098808b001409d808b0016039c23481430032029c0168bb1008a03b202ccd4701890116041857503fe1b1c0228901126210ac7be80590d120e3c74882571349011622f80830aea1b1c2fe87f718ce023c79887d510fe01140628933196621c442080f30bea006a062cf7d1a36219a022c0450c720d541e38cb903b6088c058c1c5010d02ae07380b50286140c09d8005126624c449a88590fee34240558db318ce074c21589aa81273df404940ab9afe3692050cd8f0e9615ac549409398ce024a04cc25b01de1c22049cf31011e04bc02c408f98ce3cc47c3885c80f30d540584021867a280401083db012638c47e0405d9076113a02cc85d13560164384404187b643b2008c3310115002e008800b0422000a008c04108d2022c0058003064e016c042832f02b6006402e80a70182004405c405b8062013a020c0190082002c193800301160214197815b057e016c04340418116002c020800280c703940a180050606009c29180d91dbe23f40ff83c1078624c41998d1b0fba217a020c04108d1016e0f889ec8017045c005401381ae1d92005c00b0f4e11a40458005015602e400c8099016a029c02d80850182256445b880300221a4c7638013005e062c0e683d3014217940ad803d01f2033c0478178802300144ac88ad11d604ec09a811d000217cc63d8b870cb60e3c1c882c70021004e3d380130dc6018c043405b805a01e448281350d263b1c08c83d300b501e64708857005a009c03c80ed02b62c1469183b9026a016c3498ec7023102a607083e3063d028638d803480b716940c587a70a86037485685e302f2146c09f80a080271b8c3d3803306e20ae400986a900b5026605686310f4e02a404c80c5008e00c406184731f450316054853f0c6214743d3848102c6116c05080330572004a061c7a71806064484a802e813302a429f87a701320afc01480a1031e47fc00940ab8a46022c05580b9001602b40c587a7000a23f442b82c508d216940618543215a037406285e30a360afc08280a0815b062c3d3851d0b4a43da055c5230032002c05c808b015a001447e885707120b1423480a70ad6030c0628633015503160ad89ad1c5632b407640c3814e00144a28084815b00141c482c50c62029c2b580ab80ae04d408e85f3181102a629f851d0f4e) (q (ReplayFast.packedGroup 6 0xe00480a68003045c00284690172003408e80010102050c09a85f3000603440ad80a70ad6002c00880ed1732348c16688e116ee1fdc47687510cba196c129848b091e26cc4ac40118106035c030400d8006002c34980d101e201f406080868017001409d80b90a46000c234800b026a047400085f30102050c00b81a7036e0234487891f0b3a23bc010812c8017000c068815b0172029c29184690016005c00c80ed034e02d44d6813b000a07941df800d010a0cb450c8ca710ae17dc5bb87f7103a09542ea400d800a1e9c02c8191003a033c06e8ceb0232215c15c87f7241e1082005c13b000a11a400186930172029c2b58143001622c4292842f01c6021a001c0050172029c2b58073000600540148469001a004408e80308023001409d806502e202d4053856b00e6056c2d885eb0df2008c0768025010a00c40368d4b0a4a1a2c167801111650096031804901de1e9c02c90ad0a2a01a2011c083012602a434c8024801b001409d80a700e6056c031835f0bd6147405680c30a7e011c0068135023a000402180ed1a462e6447082cd17ba23b475089c90cba10bc21c847b0056116c41c80230065010e041804e801b14fc056851d00c61e9c077804900a600cc2f3800d08b6063c03784c1243500a600280630f4e0224055819f01b204740c78371014e15ac01480318292029a014c5a100b61e9c60a90cb03d2026200ac01502b602e4291800300e617ac234802901da069c1df81e51082329c42b8327065a33ac04280cf006226b400e4029800a04ec039815b014e15ac2d885eb0df2020c027801b016a05c4042806d1a9614941f882d311661a2c008c8930021005605c8003000a029c2b587a700e611a400a81a70086163c0368029182a432c262805080db03d40534043800a04ec03985eb034e243c45e856b0a4602342ac86bd0db61b7408881130052219c05a806d1985005602d801b0095000e002813b017201cc234814300060d7c03180a702ea22b448f8c691eda1a3400a403b996a1d92001c00500e602e40a1856508d2164c07b864b0df2148c0ce803b000604ec00285230286164c2b280730bd6021403d800b19be243c1b283408007020c04e80cb0006033437080790352026c57f403b827600142348143014e024405a85930aca01cc2f58037001600ec04288b1121e28344ac852505a60b4421c83010f660854346889b0086309426484928123001409d80731cd222c4005407b8276001429185930aca01cc36d86dd01221a34345807b012a1da449889370fee233c0748b6a812b04ec00288d1047e060466a4091800a01cc2c985650bd6363c7dd891f1262204c3b480bd170d01ee002813b00e61a343458095126224dc3fb88cf10ee01ec0484095800a04ec345868d17521da419b809511a224a40c08ec481ef00142348135000204da07acd55016903ce2b5884a80c3018404340f181de102402140898f4e03bc031805b0111024603688668113022415f8069031e1a6404840ef87a2090c06940eb8b3a0f1c3b44003830e000a071cea30005036e8b1800281b30da400140d784ca000a06ac9d50005034e787800281a30eac00140cd8472000a065c99f000503268ac8002818f40e400140c5a30a000a060d1910005001e003886c817707d400140af95de000a055d0e10005028e6208002813f3ebc001406180c2000a04ec09f0005026e387800281332ebc00140938742000a047cc9b0005022e4a18002811320a40014083866a000a03fcae7000501e617c800280d70bfc0014063872e000a02fc1c90005016e1a4800280b30d2c00140578c52000a02ac0030a86073c0c880550d3a186c25d84c10bc2021c017824100bd01560018c41189d01460018c4121ce438481882a30b85013e001801b008e14fc05681f524362d2429f87a7219613440178a271dee021a025c09d0005010e00191ad040d00862b880208073000c19a8538806f07f4001402d87d6000a013c59501b500861c68750803b000c0c8834b0a86042200dc0031aae013a00cc631015a015a00bc003066a016c410400b800e002a00ac007162604c44ac40118362005c0a0878a80171594186400785aa000e00a80030032019c00a80070022056c001832700aa01fa003c00b002a000c5d88027000d006600c80150006006c19385388037029c00580e708d21b1c00a8003011602e40a180050aea018c2c98cbb0109005600d80150039007e1cc8dc4802b02e4005808b000a0cec4de8523059604d41c485f3014e15ac00a401d803602e400281430aca007404580050016010a00ec01b003a0f5405c80a7000a050c2b2800b01ce022c09d802102b600b40428c43115a22cc5bb88b11672342446489250e72363c047866d110e111c0be8e310efe13540a688670556078c00f402d80360f5405c800502861594045802d004e01f403580868043007400d80b9014e00140a18565001600642fe80e7011607fc01080ed058600dc042805109fa016462185f7071e22b45bb87ab037e2bac46480d1103e054c39c82ed0fb900de002800b014e022c00e801b004203b4161808303fe0f5405c81430aca00640738355007202d40258299006e0e0c34389a5041209a2025c66d0d3a34346c78fa3031a249c20b8d09054a31ca01cc3d5007213545fa8086803b006c05c80a7000a) (ReplayFast.packedGroup 5 0x4601b805b009500260008013002a056c0088007001201d40648086801300644de80170012021200cc06305310026002800d01da0cb405c80a70286079429181a7004e00640508009124a249c2fb85f51162216468489591432029405b83bb00990066002832d017215940f2866d010e017c071861709ba11dc2378857008a05a200bc0170d3a1a7c04f401780b2021c02f80e300f211240514015800e004c00b80b5011e148c058805b017226f400a80e5013100560068005014e050c281856b002a02846ec892512521b2436588b1119e25642dd85c5025616544604015801a04ec002856b0cda1a2434384dd0c36232421785bb0b8a14942ca88b1138e249443b401380e60044003813b000a003407680b9137a050c00780a68023001c0418539001a0004002800701721fbc0a1856507b6022c03988990bd624a456d88cf085e00440388005001a02e42b280df01c2011c26a877f0b1e14ec29a85cb08fe02d2008c041000f0004006800508d2025c36380b9002a03b40098001001a001404b8007016a02e400a801900ea03b40ad81e508d21b1c05380110ad6018c00d807f07720f2a00dc057000a029c05a832700b202148a6803d00d606b4107882d16ee1fdc0794019801a001409d80ed08d21b1c0478523014e39dc2b5803f126630ac0a188b119660e2c4388055017d005600080970106001c05c80150032000400282cb018e036c059838318f6029a00ac001010602e40038097002a000400cc07500ad00560028083018e036c05780a701660e0c217856b0f6a2c4a008c001001a03b40f284690d8e025c008832700ad001e000800d000a11a43638097017200540768007002704d42f9800302b6348c0eb803a8007000400282cb011e069c0014007801a0004002801501da025c00b815b03ca02e4053856b08be11a436380071ed2004c85789250b3616741e28cb300ba1f82003c005001a0004003853f012e005c0ad80b9014e15ac00a80ed08be11a4363866d0d121a1c00c80ef005e006c0428047065a007c499801d0892145c01a88f508f5007e0ad81e510b232cc64f862b08a641d4310401d801a04ec3638f7d0abe1d9c07583b910ce007c895885c803703540434019801a001409d86870d1203b40f286c70a46069c73b8c2b173224cc498838d0bea32cc41f885d0c56221c26c401780b6031200ac001000e025c041801b00c1001e000800d000a11a43638097028602e42c9856501021d9433686890d0e24cc4988cb3107e065c0ad8cdf1daa003409d86c70ab2049c0038363131e0d942fa85b6802303b429181a72105003600080e6801700142b58c311391))) (q (ReplayFast.packedGroup 2 0x56c0398009026a1afc2f982cb000e02e422f801301da003c19d90330a45004e0088007011600b407080bb00ce0034002800100e6002409a86bf0be60b2c05c81430aca01dc56d84f5085e05ba008c011001701cc00481350172029c0b8800a801f04ec002800d0286159400780770f922b6c27d85010885) (q (ReplayFast.packedGroup 1 0x1400081350be60b2c05c8003001a056a007c0070072002a006c00d01da1afc2f98eeb193e069c47083d501a623b47ba400b80160004002800d0022) (ReplayFast.packedGroup 0 0x1c004800b001e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h107 h115 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2462266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3437,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z952,Z4012,Z952,Z952⟩,(R u96 Z1622 96),Z2548⟩,⟨⟨(R u71 Z301 71),Z3639,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),(R Z4104 u109 109),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1850,Z2764⟩,⟨⟨Z574,Z3827,Z574,Z574⟩,(R Z1321 u122 122),Z2025,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z752,Z3936,Z752,Z752⟩,(R (R Z1480 u89 89) u125 125),Z2351,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3489,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1000,Z4031,Z1000,Z1000⟩,(R u96 Z1639 96),(R u51 Z2610 51)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3670,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),(R Z4132 u109 109),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1914 6),Z2787⟩,⟨⟨Z633,Z3874,Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),Z2060,Z2901⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,(R u107 Z2413 107),Z3307⟩⟩,⟨⟨⟨Z163,Z3534,Z163,Z163⟩,⟨Z1043,Z4051,Z1043,Z1043⟩,Z1710,Z2693⟩,⟨⟨Z437,Z3746,Z437,Z437⟩,⟨Z1212,Z4151,Z1212,Z1212⟩,(R u70 Z1949 70),Z2808⟩,⟨⟨(R u70 Z670 70),Z3898,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1408 96),(R u107 Z2255 107),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z870,(R Z3974 u60 60),Z870,Z870⟩,Z1549,(R Z2459 u64 64),Z3333⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3582,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1077 6),Z4072,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2730⟩,⟨⟨(R u107 Z519 107),Z3786,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1277,(R u71 Z1991 71),Z2835⟩,⟨⟨(R u7 Z706 7),Z3916,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1430,Z2329,Z3211⟩,⟨⟨Z903,Z3992,Z903,Z903⟩,Z1571,Z2483,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3445,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z4016,Z972,Z972⟩,(R u96 Z1626 96),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z309 71),Z3645,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4109,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1858,Z2768⟩,⟨⟨Z578,Z3831,Z578,Z578⟩,Z1330,Z2035,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z772,Z3940,Z772,Z772⟩,Z1488,(R (R Z2377 u106 106) u109 109),Z3295⟩⟩,⟨⟨⟨Z88,Z3503,Z88,Z88⟩,⟨Z1004,Z4036,Z1004,Z1004⟩,(R u1 Z1653 1),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z376 1),Z3691,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1167,(R (R Z4137 u60 60) u109 109),Z1167,Z1167⟩,(R u6 Z1921 6),Z2792⟩,⟨⟨(R u6 Z642 6),Z3878,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1377,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2907⟩,⟨⟨(R u65 Z830 65),(R Z3958 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1518 96),Z2418,Z3311⟩⟩,⟨⟨⟨Z189,Z3563,Z189,Z189⟩,⟨(R Z1053 u69 69),Z4056,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,(R Z2698 u115 115)⟩,⟨⟨Z459,Z3759,Z459,Z459⟩,⟨(R u57 Z1226 57),Z4160,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1958,(R u51 Z2812 51)⟩,⟨⟨(R u70 Z677 70),Z3902,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1412 96),(R u107 Z2259 107),Z3158⟩,⟨⟨Z880,Z3978,Z880,Z880⟩,(R Z1555 u32 32),Z2463,Z3341⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3596,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4076,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z529,Z3792,Z529,Z529⟩,Z1286,(R u71 Z1999 71),Z2846⟩,⟨⟨(R u71 Z720 71),(R Z3922 u109 109),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,Z2334,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u51 Z913 51),(R Z3998 u109 109),(R u51 Z913 51),(R u51 Z913 51)⟩,Z1576,Z2487,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z976 u52 52),(R Z4021 u106 106),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1630 96),Z2583⟩,⟨⟨(R u71 Z313 71),Z3654,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),(R (R Z4114 u106 106) u109 109),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1874 u5 5),Z2778⟩,⟨⟨Z590,Z3839,Z590,Z590⟩,Z1339,Z2042,Z2888⟩,⟨⟨(R u96 Z784 96),Z3944,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1500,Z2384,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3512,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1019,Z4041,Z1019,Z1019⟩,Z1694,Z2685⟩,⟨⟨(R Z391 u41 41),Z3710,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R Z1187 u32 32),Z4142,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1926,Z2797⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1398 u32 32) u60 60),(R u107 (R u105 Z2197 105) 107),Z2911⟩,⟨⟨Z849,Z3964,Z849,Z849⟩,(R u96 Z1523 96),Z2435,Z3320⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3569,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4061,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u106 106),Z2706⟩,⟨⟨Z477,Z3763,Z477,Z477⟩,⟨(R u57 Z1234 57),Z4164,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1968 7),(R u51 Z2817 51)⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1416,Z2269,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z889,Z3982,Z889,Z889⟩,(R u96 Z1562 96),Z2470,Z3372⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3610,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4082,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1831,Z2755⟩,⟨⟨Z538,Z3806,Z538,Z538⟩,(R Z1293 u58 58),(R u71 Z2004 71),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z727 71),Z3926,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1451 u61 61),Z2339,Z3245⟩,⟨⟨Z926,Z4002,Z926,Z926⟩,(R u96 Z1614 96),(R u57 Z2497 57),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3471,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z988,Z4027,Z988,Z988⟩,(R u96 Z1635 96),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3663,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4119 u106 106),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2783⟩,⟨⟨(R Z602 u5 5),Z3861,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1347 u59 59),Z2049,Z2893⟩,⟨⟨(R u1 Z798 1),Z3948,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1509 96),Z2392,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3521,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z4046,Z1034,Z1034⟩,Z1701,Z2689⟩,⟨⟨Z428,Z3733,Z428,Z428⟩,⟨(R u96 Z1198 96),Z4146,(R u96 Z1198 96),(R u96 Z1198 96)⟩,(R u70 Z1941 70),Z2803⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,(R u107 (R u105 Z2209 105) 107),Z3096⟩,⟨⟨Z860,Z3970,Z860,Z860⟩,Z1534,Z2450,Z3325⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3575,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),(R Z4066 u106 106),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1768 u43 43),Z2719⟩,⟨⟨(R Z500 u43 43),Z3780,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1271,(R u7 Z1976 7),Z2821⟩,⟨⟨(R u7 Z700 7),Z3910,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1420 96),(R (R Z2299 u41 41) u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z897,Z3986,Z897,Z897⟩,(R u96 Z1566 96),Z2474,Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3629,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1105,(R Z4087 u60 60),Z1105,Z1105⟩,Z1846,Z2759⟩,⟨⟨(R Z551 u44 44),Z3816,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1317 u89 89) u122 122),Z2017,Z2859⟩,⟨⟨Z735,Z3932,Z735,Z735⟩,(R (R Z1476 u89 89) u125 125),Z2343,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z948 u115 115),Z4008,(R Z948 u115 115),(R Z948 u115 115)⟩,(R u96 Z1618 96),(R u57 Z2505 57),Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3439,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z953,Z4013,Z953,Z953⟩,(R u96 Z1623 96),Z2560⟩,⟨⟨(R u71 Z302 71),Z3641,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),Z4105,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,Z2765⟩,⟨⟨Z575,Z3828,Z575,Z575⟩,Z1322,Z2028,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z760 u32 32),Z3937,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,Z2369,Z3292⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3491,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1001,Z4032,Z1001,Z1001⟩,(R u1 Z1644 1),(R u51 Z2613 51)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3675,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),(R Z4133 u109 109),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),Z2788⟩,⟨⟨(R u6 Z635 6),Z3875,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),Z2061,Z2902⟩,⟨⟨Z814,Z3955,Z814,Z814⟩,Z1514,(R u107 Z2414 107),(R u96 Z3308 96)⟩⟩,⟨⟨⟨Z164,Z3545,Z164,Z164⟩,⟨Z1045,(R Z4052 u106 106),Z1045,Z1045⟩,Z1715,(R Z2695 u115 115)⟩,⟨⟨Z440,Z3754,Z440,Z440⟩,⟨(R u57 Z1220 57),Z4152,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1950 70),Z2809⟩,⟨⟨(R u70 Z673 70),Z3899,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1409,(R u107 Z2256 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z873,Z3975,Z873,Z873⟩,Z1550,(R (R Z2460 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3589,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1079,Z4073,Z1079,Z1079⟩,Z1803,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z521 u73 73),Z3787,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1280,(R u71 Z1993 71),Z2836⟩,⟨⟨Z709,(R Z3917 u106 106),Z709,Z709⟩,Z1431,Z2330,Z3231⟩,⟨⟨(R u51 Z905 51),(R Z3993 u106 106),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1572,Z2484,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u52 52),Z4017,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1627 96),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z310 71),Z3651,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),(R Z4110 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1860,Z2770⟩,⟨⟨Z579,Z3833,Z579,Z579⟩,Z1333,Z2038,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u96 Z775 96),Z3941,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1490,(R (R Z2378 u106 106) u109 109),Z3296⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3508,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1005,(R Z4037 u106 106),Z1005,Z1005⟩,(R u1 Z1659 1),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z379 1),Z3696,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1170,(R Z4138 u109 109),Z1170,Z1170⟩,(R u6 Z1923 6),Z2793⟩,⟨⟨(R u6 Z644 6),Z3879,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1378,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2908⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3961 u109 109),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1519 96),(R u107 Z2425 107),Z3317⟩⟩,⟨⟨⟨Z190,Z3564,Z190,Z190⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1741 u97 97) u106 106),Z2700⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3760,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,⟨(R u57 Z1229 57),Z4161,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1962 7),(R u51 Z2813 51)⟩,⟨⟨(R u70 Z679 70),Z3903,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1413 96),Z2266,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z882,Z3979,Z882,Z882⟩,(R Z1556 u32 32),Z2464,Z3351⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3598,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4078,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z532,Z3801,Z532,Z532⟩,Z1290,(R u71 Z2000 71),Z2847⟩,⟨⟨(R u71 Z721 71),Z3923,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,Z2335,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u51 Z916 51),Z3999,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1578,(R u57 (R u51 Z2490 51) 57),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3465,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z977 u52 52),(R Z4023 u109 109),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1632 96),Z2586⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3656,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),(R Z4115 u106 106),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1875 u5 5),Z2780⟩,⟨⟨Z596,Z3840,Z596,Z596⟩,(R Z1344 u59 59),Z2043,Z2889⟩,⟨⟨Z787,Z3945,Z787,Z787⟩,(R Z1502 u32 32),Z2385,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3514,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1022,Z4043,Z1022,Z1022⟩,Z1695,Z2686⟩,⟨⟨Z421,Z3712,Z421,Z421⟩,⟨(R Z1189 u32 32),Z4143,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1935 70),Z2800⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1400 u32 32) u60 60),(R u107 (R u105 Z2200 105) 107),(R u57 Z2927 57)⟩,⟨⟨Z854,Z3965,Z854,Z854⟩,Z1525,Z2437,Z3321⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3570,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1065 6),Z4062,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,Z2707⟩,⟨⟨Z480,Z3775,Z480,Z480⟩,⟨(R u57 Z1235 57),(R Z4165 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1971 7),(R u51 Z2818 51)⟩,⟨⟨(R u7 Z694 7),Z3907,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1417,Z2278,Z3198⟩,⟨⟨Z892,Z3983,Z892,Z892⟩,(R u96 Z1563 96),Z2471,Z3373⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3612,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4083,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1836,Z2756⟩,⟨⟨Z539,Z3808,Z539,Z539⟩,(R Z1294 u58 58),Z2005,Z2856⟩,⟨⟨(R u71 Z729 71),Z3929,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1453 u61 61),Z2340,Z3246⟩,⟨⟨Z929,Z4005,Z929,Z929⟩,(R u96 Z1615 96),(R u57 (R u51 Z2499 51) 57),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3472,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z990,Z4028,Z990,Z990⟩,(R u96 Z1636 96),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3665,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),(R (R Z4120 u60 60) u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1905,Z2784⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R Z1348 u59 59),Z2051,Z2895⟩,⟨⟨(R u1 Z800 1),Z3949,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1510 96),Z2396,Z3304⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨Z1035,Z4047,Z1035,Z1035⟩,Z1704,Z2690⟩,⟨⟨Z431,Z3735,Z431,Z431⟩,⟨(R u96 Z1200 96),Z4148,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u70 Z1944 70),Z2804⟩,⟨⟨(R u70 Z664 70),Z3895,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,(R u107 Z2214 107),Z3098⟩,⟨⟨Z863,Z3971,Z863,Z863⟩,Z1545,(R (R Z2456 u44 44) u64 64),Z3327⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3577,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1073 6),(R Z4068 u109 109),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1777 107),(R Z2721 u61 61)⟩,⟨⟨Z506,Z3782,Z506,Z506⟩,Z1272,(R u7 Z1977 7),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z701 7),Z3911,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,(R Z2300 u61 61),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z898,Z3987,Z898,Z898⟩,(R u96 Z1567 96),Z2476,Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3632,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1110,Z4088,Z1110,Z1110⟩,Z1847,Z2760⟩,⟨⟨(R Z552 u44 44),Z3817,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1318 u89 89) u122 122),Z2019,Z2862⟩,⟨⟨Z739,(R Z3933 u60 60),Z739,Z739⟩,(R (R Z1477 u89 89) u125 125),Z2345,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z949 u115 115),(R Z4009 u60 60),(R Z949 u115 115),(R Z949 u115 115)⟩,(R u96 Z1619 96),(R u57 Z2506 57),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z962,Z4014,Z962,Z962⟩,(R u96 Z1624 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3642,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2766⟩,⟨⟨Z576,Z3829,Z576,Z576⟩,Z1327,Z2033,(R Z2882 u52 52)⟩,⟨⟨(R Z763 u32 32),Z3938,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1486,Z2371,Z3293⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3495,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1002,Z4033,Z1002,Z1002⟩,(R u1 Z1647 1),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3689,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,(R Z4135 u109 109),Z1163,Z1163⟩,(R u6 Z1918 6),Z2790⟩,⟨⟨(R u6 Z638 6),Z3876,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2904⟩,⟨⟨(R u65 Z821 65),Z3956,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u107 Z2415 107),(R u96 Z3309 96)⟩⟩,⟨⟨⟨Z187,Z3546,Z187,Z187⟩,⟨Z1048,(R Z4054 u109 109),Z1048,Z1048⟩,Z1716,(R Z2696 u115 115)⟩,⟨⟨Z442,Z3756,Z442,Z442⟩,⟨(R u57 Z1223 57),Z4158,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1951 70),Z2810⟩,⟨⟨(R u70 Z674 70),Z3900,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1410,(R u107 Z2257 107),(R Z3103 u123 123)⟩,⟨⟨Z875,Z3976,Z875,Z875⟩,Z1552,(R (R Z2461 u44 44) u64 64),Z3337⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3591,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1086 70),(R Z4074 u60 60),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,Z1281,(R u71 Z1994 71),Z2840⟩,⟨⟨(R u71 Z714 71),(R Z3918 u106 106),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,Z2332,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u51 Z907 51),(R Z3994 u106 106),(R u51 Z907 51),(R u51 Z907 51)⟩,Z1573,Z2485,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3454,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z974 u52 52),Z4018,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1628 96),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z311 71),Z3652,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1866,Z2771⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,Z1334,Z2039,Z2886⟩,⟨⟨(R u96 Z777 96),Z3942,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1491,(R (R Z2380 u106 106) u109 109),(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3509,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1009,(R Z4039 u109 109),Z1009,Z1009⟩,(R Z1661 u41 41),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z382 1),Z3707,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1176,(R Z4139 u109 109),Z1176,Z1176⟩,(R u6 Z1924 6),Z2794⟩,⟨⟨(R u6 Z647 6),Z3880,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1383,(R (R Z2142 u41 41) u58 58),Z2909⟩,⟨⟨Z845,(R Z3962 u109 109),Z845,Z845⟩,(R u96 Z1520 96),(R u107 Z2427 107),Z3318⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3566,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z4059,Z1057,Z1057⟩,(R (R Z1743 u97 97) u106 106),Z2703⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3761,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,⟨(R u57 Z1231 57),(R Z4162 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1965 7),Z2814⟩,⟨⟨Z686,Z3904,Z686,Z686⟩,(R u96 Z1414 96),Z2267,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z884,Z3980,Z884,Z884⟩,(R Z1558 u32 32),Z2465,Z3352⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3602,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),(R Z4079 u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1825 u44 44) u52 52),Z2753⟩,⟨⟨Z533,Z3803,Z533,Z533⟩,(R Z1291 u58 58),(R u71 Z2002 71),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3924,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1445,Z2336,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z919,Z4000,Z919,Z919⟩,Z1579,(R u57 Z2493 57),Z3413⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3469,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z984,Z4024,Z984,Z984⟩,(R u96 Z1633 96),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z315,Z3658,Z315,Z315⟩,⟨(R u71 Z1144 71),(R Z4116 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1878 u5 5),Z2781⟩,⟨⟨Z599,Z3841,Z599,Z599⟩,(R Z1345 u59 59),Z2045,Z2891⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,(R Z1505 u32 32),Z2386,Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3515,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1025 u5 5),Z4044,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,Z2687⟩,⟨⟨Z424,Z3713,Z424,Z424⟩,⟨(R u96 Z1194 96),(R Z4144 u60 60),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u70 Z1938 70),Z2801⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1402 96),(R u107 Z2203 107),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z856,Z3966,Z856,Z856⟩,Z1526,Z2439,Z3322⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3572,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1067 6),Z4063,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u51 Z1749 51),Z2712⟩,⟨⟨(R Z496 u43 43),Z3776,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨Z1269,(R Z4166 u60 60),Z1269,Z1269⟩,(R u7 Z1973 7),(R u51 Z2819 51)⟩,⟨⟨(R u7 Z695 7),Z3908,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1418 96),Z2280,Z3204⟩,⟨⟨Z894,Z3984,Z894,Z894⟩,(R u96 Z1564 96),Z2472,Z3375⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3613,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,Z2757⟩,⟨⟨Z544,Z3810,Z544,Z544⟩,(R Z1295 u58 58),Z2011,(R Z2857 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3930,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1454 u61 61),Z2341,Z3247⟩,⟨⟨Z935,Z4006,Z935,Z935⟩,(R u96 Z1616 96),(R u57 (R u51 Z2502 51) 57),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3483,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,(R Z4029 u60 60),Z998,Z998⟩,(R u96 Z1637 96),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3666,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4121 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1909 6),Z2785⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z3868,(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R (R Z1370 u89 89) u123 123),Z2054,Z2898⟩,⟨⟨(R u1 Z802 1),Z3950,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1511 96),Z2398,(R u96 Z3305 96)⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨Z1039,Z4048,Z1039,Z1039⟩,Z1705,Z2691⟩,⟨⟨Z433,Z3737,Z433,Z433⟩,⟨(R u96 Z1204 96),Z4149,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u70 Z1946 70),Z2806⟩,⟨⟨(R u70 Z667 70),Z3896,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1406 96),(R (R u107 Z2221 107) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z866,Z3972,Z866,Z866⟩,Z1546,(R Z2457 u44 44),Z3328⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3579,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1074 6),Z4069,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1795 u97 97) u115 115),(R Z2722 u61 61)⟩,⟨⟨(R u107 Z507 107),Z3783,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1274,(R u7 Z1978 7),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z703 7),Z3912,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1425,(R (R Z2301 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z900,Z3988,Z900,Z900⟩,(R u96 Z1569 96),Z2479,Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3633,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1113 7),Z4089,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1848,Z2761⟩,⟨⟨(R Z553 u44 44),Z3823,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1319 u89 89) u122 122),Z2022,Z2863⟩,⟨⟨Z743,(R Z3934 u60 60),Z743,Z743⟩,(R Z1478 u125 125),Z2346,(R Z3261 u125 125)⟩,⟨⟨(R Z950 u115 115),(R Z4010 u60 60),(R Z950 u115 115),(R Z950 u115 115)⟩,(R u96 Z1620 96),Z2541,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z963,Z4015,Z963,Z963⟩,(R u96 Z1625 96),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z308 71),Z3644,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z4108,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1857,Z2767⟩,⟨⟨Z577,Z3830,Z577,Z577⟩,Z1328,Z2034,(R Z2883 u64 64)⟩,⟨⟨(R u96 Z771 96),Z3939,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1487,(R (R Z2376 u106 106) u109 109),(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3501,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1003,Z4034,Z1003,Z1003⟩,(R u1 Z1650 1),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3690,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1164,(R Z4136 u109 109),Z1164,Z1164⟩,(R u6 Z1920 6),Z2791⟩,⟨⟨(R u6 Z641 6),Z3877,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R (R Z2139 u41 41) u44 44),Z2906⟩,⟨⟨(R u65 Z824 65),(R Z3957 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2416,(R u96 Z3310 96)⟩⟩,⟨⟨⟨Z188,Z3550,Z188,Z188⟩,⟨(R Z1051 u69 69),Z4055,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1718,(R Z2697 u115 115)⟩,⟨⟨Z443,Z3758,Z443,Z443⟩,⟨(R u57 Z1225 57),(R Z4159 u60 60),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1952,(R u51 Z2811 51)⟩,⟨⟨(R u70 Z676 70),Z3901,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1411,(R u107 Z2258 107),(R Z3104 u122 122)⟩,⟨⟨Z876,Z3977,Z876,Z876⟩,Z1553,Z2462,Z3339⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3593,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1089 70),Z4075,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),(R Z2750 u125 125)⟩,⟨⟨Z528,Z3791,Z528,Z528⟩,Z1283,(R u71 Z1997 71),Z2841⟩,⟨⟨(R u71 Z717 71),(R Z3921 u109 109),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1436,Z2333,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u51 Z911 51),(R Z3997 u109 109),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1575,Z2486,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3456,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z975 u52 52),Z4020,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1629 96),Z2580⟩,⟨⟨(R u71 Z312 71),Z3653,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4112,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1869,Z2776⟩,⟨⟨Z587,Z3837,Z587,Z587⟩,Z1336,Z2040,Z2887⟩,⟨⟨(R u96 Z781 96),Z3943,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1499,Z2382,Z3298⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3510,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1013,Z4040,Z1013,Z1013⟩,Z1693,Z2684⟩,⟨⟨(R u1 Z385 1),Z3708,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1184 u32 32),Z4140,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u6 Z1925 6),Z2796⟩,⟨⟨(R u6 Z648 6),Z3881,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1389,(R (R Z2143 u44 44) u58 58),Z2910⟩,⟨⟨Z847,Z3963,Z847,Z847⟩,(R u96 Z1522 96),(R Z2432 u109 109),Z3319⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3568,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1060 6),(R Z4060 u60 60),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1744 u97 97) u106 106),Z2704⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,⟨(R u57 Z1232 57),Z4163,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1967 7),Z2815⟩,⟨⟨(R u7 Z688 7),Z3905,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1415,Z2268,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z886,Z3981,Z886,Z886⟩,(R u96 Z1561 96),Z2469,Z3353⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3603,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),(R Z4081 u109 109),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1828,Z2754⟩,⟨⟨Z535,Z3805,Z535,Z535⟩,(R Z1292 u58 58),(R u71 Z2003 71),(R Z2854 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3925,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1450 u61 61),Z2337,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z925,Z4001,Z925,Z925⟩,Z1586,(R u57 Z2496 57),Z3417⟩⟩⟩,⟨⟨⟨⟨Z35,Z3470,Z35,Z35⟩,⟨Z986,Z4025,Z986,Z986⟩,(R u96 Z1634 96),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3661,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4118 u106 106),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2782⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1346 u59 59),Z2048,Z2892⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1508 96),Z2390,Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3519,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1027 u5 5),(R Z4045 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1698,Z2688⟩,⟨⟨Z425,Z3715,Z425,Z425⟩,⟨Z1196,Z4145,Z1196,Z1196⟩,(R u70 Z1940 70),Z2802⟩,⟨⟨Z656,Z3885,Z656,Z656⟩,Z1403,(R u107 Z2205 107),Z3095⟩,⟨⟨Z858,Z3969,Z858,Z858⟩,Z1532,Z2444,Z3324⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3574,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u6 Z1069 6),Z4065,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u51 Z1752 51),Z2713⟩,⟨⟨(R Z498 u43 43),Z3778,(R Z498 u43 43),(R Z498 u43 43)⟩,⟨Z1270,Z4167,Z1270,Z1270⟩,(R u7 Z1974 7),Z2820⟩,⟨⟨(R u7 Z697 7),Z3909,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1419 96),(R (R Z2297 u41 41) u61 61),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z896,Z3985,Z896,Z896⟩,(R u96 Z1565 96),Z2473,Z3376⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3620,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1103 70),Z4086,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1839,Z2758⟩,⟨⟨(R Z550 u44 44),Z3811,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1312,Z2016,(R Z2858 u115 115)⟩,⟨⟨(R u71 Z732 71),Z3931,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,Z2342,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z947 u115 115),Z4007,(R Z947 u115 115),(R Z947 u115 115)⟩,(R u96 Z1617 96),(R u57 (R u51 Z2503 51) 57),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3488,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z999,Z4030,Z999,Z999⟩,(R u96 Z1638 96),(R u51 Z2606 51)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3668,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4122 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1912 6),Z2786⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3873,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,(R (R Z1371 u89 89) u123 123),Z2059,Z2899⟩,⟨⟨(R u1 Z806 1),Z3951,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,(R Z2404 u43 43),(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z162,Z3531,Z162,Z162⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,Z1707,Z2692⟩,⟨⟨Z434,Z3739,Z434,Z434⟩,⟨(R u96 Z1207 96),(R Z4150 u60 60),(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u70 Z1947 70),(R u51 Z2807 51)⟩,⟨⟨(R u70 Z668 70),Z3897,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1407 96),(R u107 Z2254 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z868,(R Z3973 u60 60),Z868,Z868⟩,Z1547,(R (R Z2458 u44 44) u64 64),Z3331⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3581,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1076 6),Z4070,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1799,(R Z2726 u61 61)⟩,⟨⟨(R u107 Z510 107),Z3784,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1275,(R u71 Z1988 71),Z2834⟩,⟨⟨(R u7 Z704 7),Z3915,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R (R Z2302 u41 41) u61 61),(R Z3210 u122 122)⟩,⟨⟨(R u51 Z902 51),Z3991,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 Z1570 96),Z2482,Z3384⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3635,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),(R Z4102 u106 106),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1849,Z2762⟩,⟨⟨Z560,Z3826,Z560,Z560⟩,(R (R Z1320 u89 89) u122 122),Z2023,Z2869⟩,⟨⟨Z746,Z3935,Z746,Z746⟩,(R (R Z1479 u89 89) u125 125),Z2348,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z951,Z4011,Z951,Z951⟩,(R u96 Z1621 96),Z2547,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462266 ok2462266)
