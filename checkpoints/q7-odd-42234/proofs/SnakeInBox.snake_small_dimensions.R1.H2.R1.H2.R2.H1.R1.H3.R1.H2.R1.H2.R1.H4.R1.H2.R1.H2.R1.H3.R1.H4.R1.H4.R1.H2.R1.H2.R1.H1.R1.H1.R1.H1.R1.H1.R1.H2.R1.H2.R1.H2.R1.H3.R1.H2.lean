import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2173072 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391779) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 17046683665) (lf 29140078370853) (lf 29140078370853)) (lf 14161633475) (lf 140202699579551)) (node (node (lf 9961593105864873607174) (lf 3375433) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 131954281152576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 119310502125765) (lf 1044962122311188646)) (node (node (lf 47830836371475) (lf 3482023) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 53331750412365) (lf 140203773452495)) (node (node (lf 1286299) (lf 1105937) (lf 1286299) (lf 1286299)) (lf 102816283967642) (lf 136904298930377) (lf 1843393))) (node (node (node (lf 172037) (lf 3244331) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 139648178307096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 117111478853827) (lf 15101321377)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 125358553464916) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8560262142083443753096) (lf 136904835899593)) (node (node (lf 1261025489527685140) (lf 3309947) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661720085) (lf 14295916691) (lf 1657386792527724592)) (node (node (lf 12819112095) (lf 14362001415) (lf 12819112095) (lf 12819112095)) (lf 4362592303) (lf 14698569883) (lf 3547567))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 105565196386356) (lf 96218610196643) (lf 96218610196643)) (lf 56630151028807) (lf 15772442787)) (node (node (lf 12013756563) (lf 3342687) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 129207851638955)) (node (node (lf 6789122479188201341064) (lf 10201636888) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170428463366166) (lf 14564368533) (lf 16712016057)) (node (node (lf 53330676293661) (lf 17046683655) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866527) (lf 1826911) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3506497) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 119859250413626) (lf 128104447402149) (lf 128104447402149)) (lf 127007486173379) (lf 125909249589412)) (node (node (lf 117108257235091) (lf 3424615) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 15705358438) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 69826438291535)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764056) (lf 999917878962077846) (lf 17114587327)) (node (node (lf 1306066984232058915) (lf 14362001425) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 12953575601) (lf 105785658228184424664121374) (lf 3408153)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 102264782405656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734143692867) (lf 9371954918371161129118)) (node (node (lf 1302663) (lf 3490121) (lf 1302663) (lf 1302663)) (node (lf 1342104577880981547) (lf 117661166649416) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 119310502125705) (lf 136904835916005)) (node (node (lf 87421443301523) (lf 3375481) (lf 87421443301523) (lf 87421443301523)) (lf 7084346957107568115856) (lf 53331750395977) (lf 8855513644349823500462)) (node (node (lf 1302559) (lf 11274616839) (lf 1302559) (lf 1302559)) (lf 35738222026781) (lf 9150593986187843240136) (lf 3187075))) (node (node (node (lf 1220741) (lf 3178801) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (lf 117111747322053) (lf 1843417)) (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (node (lf 3288703013) (lf 136353669906516) (lf 3288703013) (lf 3288703013)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 88520954929301) (lf 3383707) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136010772) (lf 14698569923) (lf 1085498367650955440)) (node (node (lf 14966579355) (lf 15033171975) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 999919527894007962) (lf 3227913))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 119858847760436) (lf 783718705347707014) (lf 783718705347707014)) (lf 56630687883331) (lf 195720318328900)) (node (node (lf 29138736029715) (lf 3473761) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (lf 7315497029) (lf 129207784521898)) (node (node (lf 7969822190145161576584) (lf 12080685108) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 170428463366166) (lf 52232641372183) (lf 1040475)) (node (node (lf 106113677910173) (lf 11274616849) (lf 106113677910173) (lf 106113677910173)) (lf 1144019871287591070) (lf 53332690034719) (lf 3391763))) (node (node (node (lf 1286277) (lf 3391811) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 15704997946) (lf 128104984289445) (lf 128104984289445)) (lf 8486430125394151096454) (lf 196819964190790)) (node (node (lf 117110136316053) (lf 3178861) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 16108044400) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 13503584176538181550126)) (node (node (lf 837756402579759250) (lf 15301910628) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228358203) (lf 136903762043093) (lf 2089201)) (node (node (lf 15235063971) (lf 15033171985) (lf 15235063971) (lf 15235063971)) (lf 869299194036617376) (lf 123710025195679) (lf 3522841)))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 117657945423896) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021443) (lf 53332689952801)) (node (node (lf 1695903) (lf 3293515) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 126457259802696) (lf 129204227498147) (lf 129204227498147)) (lf 128106595131529) (lf 132506789404873)) (node (node (lf 711652314142883974) (lf 3473785) (lf 711652314142883974) (lf 711652314142883974)) (lf 8855301943827363070096) (lf 101553310987325458780586000) (lf 62129856946257)) (node (node (lf 6375612447) (lf 12482723847) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 9150593986187708924056) (lf 3252619))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 3154452519) (lf 123156577386536) (lf 3154452519) (lf 3154452519)) (lf 7822338331541218279556) (lf 15504023779)) (node (node (lf 1234000593027235859) (lf 3473751) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 7315234853) (lf 125358687682646) (lf 7315234853) (lf 7315234853)) (lf 120410416439491) (lf 9150666052579048063144)) (node (node (lf 119307817394327) (lf 3539327) (lf 119307817394327) (lf 119307817394327)) (lf 99517816152213) (lf 22817710148) (lf 15168323762)) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341855) (lf 1794253) (lf 3195149))) (node (node (node (lf 7379454313395251101828) (lf 3277117) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663461) (lf 15704948788) (lf 26940786663461) (lf 26940786663461)) (lf 98531217821735768159698950) (lf 128108474425541)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (node (lf 91277957943850287122169894) (lf 131956428636256) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1679563) (lf 1639371844329504812)) (node (node (lf 50029725442067) (lf 12885991488) (lf 50029725442067) (lf 50029725442067)) (lf 101716973658265) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 123708011454617) (lf 12482723857) (lf 123708011454617) (lf 123708011454617)) (lf 35738356260897) (lf 69825498701903) (lf 3227925))) (node (node (node (lf 1679517) (lf 3195205) (lf 1679517) (lf 1679517)) (node (lf 101716705222793) (lf 109964048269376) (lf 101716705222793) (lf 101716705222793)) (lf 40136939708425) (lf 131407277777123)) (node (node (lf 7822230220957683957892) (lf 3211631) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (lf 13893198023) (lf 132507192090799)) (node (node (lf 1286173) (lf 1917061) (lf 1286173) (lf 1286173)) (lf 11584834534455803985946) (lf 123709622509721) (lf 17114800353)) (node (node (lf 15235113123) (lf 15435874321) (lf 15235113123) (lf 15235113123)) (lf 1450199766641705027) (lf 140202833862863) (lf 3277083)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 126454038577176) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 1585320401457250336)) (node (node (lf 139273) (lf 3211601) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 139651399532616) (lf 129205167055019) (lf 129205167055019)) (lf 7969930299079227113608) (lf 128108608430249)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 8855446076609772716176) (lf 1657386792662171728)) (node (node (lf 6375596055) (lf 13422362631) (lf 6375596055) (lf 6375596055)) (lf 4362592315) (lf 14967070931) (lf 3416479))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 131952670539816) (lf 56628003266595) (lf 56628003266595)) (lf 1630279) (lf 15772475619)) (node (node (lf 14161191059) (lf 3391835) (lf 14161191059) (lf 14161191059)) (node (lf 11611234469) (lf 136353804124246) (lf 11611234469) (lf 11611234469)) (lf 981897982156300482) (lf 9150666052578913616040)) (node (node (lf 88520954912905) (lf 1187845) (lf 88520954912905) (lf 88520954912905)) (lf 828761849185206420) (lf 186922681532436) (lf 3080313)) (node (node (lf 53328528793625) (lf 16107044871) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117051) (lf 1843357) (lf 3326221))) (node (node (node (lf 368645) (lf 3375425) (lf 368645) (lf 368645)) (node (lf 1333091880732508168) (lf 105565599039546) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 118211393167559) (lf 127558718603460)) (node (node (lf 83417800140907063963435012) (lf 3506533) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 15705342052) (lf 16040468655) (lf 16040468655)) (lf 1695823) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 14228168788) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184553) (lf 999917878962176198) (lf 69826438225983)) (node (node (lf 8265006124671490523280) (lf 13422362641) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1441187619047702560) (lf 52232909938719) (lf 3211543))) (node (node (node (lf 385041) (lf 3211591) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 123158187999296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101424440460528091144) (lf 131407143526599)) (node (node (lf 2080579607) (lf 3375473) (lf 2080579607) (lf 2080579607)) (lf 91880723694654925561987088) (lf 16040714439) (lf 131407411994831)) (node (node (lf 4093878293) (lf 16644087928) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 123709622493337) (lf 2040033)) (node (node (lf 55528088969251) (lf 16107044881) (lf 55528088969251) (lf 55528088969251)) (lf 15235326147) (lf 122610245099679) (lf 3211553))))) (node (node (node (node (node (lf 548883) (lf 3522851) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 17046839422) (lf 55528357437477) (lf 55528357437477)) (lf 15235375299) (lf 9371954918371161194702)) (node (node (lf 1302673) (lf 3408201) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 5838659603) (lf 3506545) (lf 5838659603) (lf 5838659603)) (lf 106114751766697) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 10805813397) (lf 1187975) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 123709622395033) (lf 16175079617))) (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125907571876035) (lf 15101321433)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (lf 1663051) (lf 136904835899561)) (node (node (lf 1261021641035644936) (lf 3342715) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328817643556) (lf 14698602707) (lf 16175194345)) (node (node (lf 14966595743) (lf 14362402902) (lf 14966595743) (lf 14966595743)) (lf 4362592287) (lf 14698504347) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3506487) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 109963242962996) (lf 127004935774371) (lf 127004935774371)) (lf 56630687899719) (lf 8634112179769926238370)) (node (node (lf 14161240211) (lf 3375457) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 15705260122) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 130857656139978)) (node (node (lf 7969714099905612644488) (lf 11274616837) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 20804255782) (lf 14295802005) (lf 16711884985)) (node (node (lf 53330676293657) (lf 17046757502) (lf 53330676293657) (lf 53330676293657)) (lf 864796144299262110) (lf 53332690034775) (lf 3293455))) (node (node (node (lf 1286289) (lf 3522881) (lf 1286289) (lf 1286289)) (node (lf 97318121824393) (lf 123157785346106) (lf 97318121824393) (lf 97318121824393)) (lf 127008023044291) (lf 127558718357668)) (node (node (lf 99516339626131) (lf 3457383) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 131956831289446) (lf 16040452263) (lf 16040452263)) (lf 6375989319) (lf 69826438291503)) (node (node (lf 120407194820755) (lf 15033171973) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424494424216) (lf 999917328870719638) (lf 140203773386943)) (node (node (lf 11208532131) (lf 14362484822) (lf 11208532131) (lf 11208532131)) (lf 12953575585) (lf 105785658223678075989245982) (lf 3424537)))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 105563317338136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 55530236715075) (lf 9371954918370892693662)) (node (node (lf 1433735) (lf 3539273) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 119860189937736) (lf 102816082665643) (lf 102816082665643)) (lf 128106595147913) (lf 128108608659657)) (node (node (lf 118207768879251) (lf 3408249) (lf 118207768879251) (lf 118207768879251)) (lf 8855234388183685070992) (lf 62127843418185) (lf 9372026984762365821102)) (node (node (lf 2214846491) (lf 11275395112) (lf 2214846491) (lf 2214846491)) (lf 33539064504365) (lf 8265118743802991411352) (lf 3195139))) (node (node (node (lf 1351813) (lf 3211569) (lf 1351813) (lf 1351813)) (node (lf 25841275035683) (lf 116559507521576) (lf 25841275035683) (lf 25841275035683)) (lf 125907840344261) (lf 15101272225)) (node (node (lf 1543675923) (lf 3359063) (lf 1543675923) (lf 1543675923)) (node (lf 4094042157) (lf 139652204838996) (lf 4094042157) (lf 4094042157)) (lf 129206509478091) (lf 132506789159081)) (node (node (lf 84122774184073) (lf 3408255) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136010772) (lf 14698569875) (lf 1859795)) (node (node (lf 12819095703) (lf 15033491552) (lf 12819095703) (lf 12819095703)) (lf 4228341807) (lf 15101288661) (lf 3260681))) (node (node (node (lf 110512261243017) (lf 3440955) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035920284480454790) (lf 123157382692916) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 56630687948871) (lf 195720318328868)) (node (node (lf 46730922074131) (lf 3490145) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 125359358771296) (lf 4228243495) (lf 4228243495)) (lf 12249124497688531386436) (lf 1071985919098699946)) (node (node (lf 7969822190145161560200) (lf 12482723845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703145) (lf 188022797295686) (lf 1040443)) (node (node (lf 106113677910169) (lf 11275477032) (lf 106113677910169) (lf 106113677910169)) (lf 1144019321196232862) (lf 53332690001999) (lf 3522835))) (node (node (node (lf 1417349) (lf 3424579) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 131953878499386) (lf 101716168319113) (lf 101716168319113)) (lf 8486466157489772093574) (lf 196819964190758)) (node (node (lf 117110136348821) (lf 3195245) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 16644915320) (lf 35737416622121) (lf 35737416622121)) (lf 14027448519) (lf 132507192090855)) (node (node (lf 981871590655615122) (lf 15435874309) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124075) (lf 119311441764505) (lf 2089185)) (node (node (lf 11476983971) (lf 15033573472) (lf 11476983971) (lf 11476983971)) (lf 1597507) (lf 123710025162959) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3375401) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 119856968712216) (lf 99517413499043) (lf 99517413499043)) (lf 46734412161093) (lf 193520556818512)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 15705112648) (lf 129205167038635) (lf 129205167038635)) (lf 128107668971721) (lf 132506789404841)) (node (node (lf 963853893275631750) (lf 3506553) (lf 963853893275631750) (lf 963853893275631750)) (lf 12550840499) (lf 101553901283135817486237712) (lf 62129856946225)) (node (node (lf 2080595991) (lf 12483354682) (lf 2080595991) (lf 2080595991)) (lf 11658630518499585654812) (lf 1794139) (lf 3260675))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 125355600674856) (lf 56628003282983) (lf 56628003282983)) (lf 8412634141899923931268) (lf 15772459235)) (node (node (lf 10134659219) (lf 3490135) (lf 10134659219) (lf 10134659219)) (node (lf 7315365933) (lf 126458199326806) (lf 7315365933) (lf 7315365933)) (lf 129206509461699) (lf 8855486620552901755048)) (node (node (lf 101715094462601) (lf 1105925) (lf 101715094462601) (lf 101715094462601)) (lf 101716973625493) (lf 22817710100) (lf 2039929)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 96114251527134608856825886) (lf 1794205) (lf 3244301))) (node (node (node (lf 237585) (lf 3309885) (lf 237585) (lf 237585)) (node (lf 26940786663433) (lf 131953475846196) (lf 26940786663433) (lf 26940786663433)) (lf 113812943986883) (lf 128108474425509)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702699) (lf 136354475212896) (lf 11879702699) (lf 11879702699)) (lf 14027432133) (lf 1639370194458083372)) (node (node (lf 10404224882845128286226) (lf 13422362629) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280873) (lf 122610110881991) (lf 8523735135)) (node (node (lf 8264866511433774596240) (lf 12483436602) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356162593) (lf 69825498701855) (lf 3277077))) (node (node (node (lf 1679533) (lf 3227973) (lf 1679533) (lf 1679533)) (node (lf 128105521225897) (lf 116561118134336) (lf 128105521225897) (lf 128105521225897)) (lf 44535120453641) (lf 128108608643271)) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 139654620758136) (lf 62125695672361) (lf 62125695672361)) (lf 14966972619) (lf 132507192058063)) (node (node (lf 1946378261) (lf 16107044869) (lf 1946378261) (lf 1946378261)) (lf 105015911276715) (lf 136903762043081) (lf 17114734785)) (node (node (lf 8338730055520019054755) (lf 15436226662) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 13356277955) (lf 140202833862815) (lf 3326235)))) (node (node (node (node (lf 873787397950718084) (lf 3506473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 15704719384) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 193520556703776)) (node (node (lf 270353) (lf 3260753) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 117661971955796) (lf 129205167022243) (lf 129205167022243)) (lf 8560226109437932765320) (lf 136905372803301)) (node (node (lf 13745439023113) (lf 3195259) (lf 13745439023113) (lf 13745439023113)) (lf 12550824083) (lf 14430150867) (lf 1657386792662171696)) (node (node (lf 6375858207) (lf 13422878792) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 14967070923) (lf 3449251))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 136350717116456) (lf 6912532515) (lf 6912532515)) (lf 47833655337027) (lf 15504007363)) (node (node (lf 10403111059) (lf 3211615) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 139652339056726) (lf 11879686309) (lf 11879686309)) (lf 1053955576194228418) (lf 131407411962059)) (node (node (lf 119307817394325) (lf 1089553) (lf 119307817394325) (lf 119307817394325)) (lf 99517749035156) (lf 14295916741) (lf 3080313)) (node (node (lf 53330676293663) (lf 16107233392) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117039) (lf 1745101) (lf 3162383))) (node (node (node (lf 368669) (lf 3408193) (lf 368669) (lf 368669)) (node (lf 1333091880732491784) (lf 109963645616186) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127007486189767) (lf 127558718603428)) (node (node (lf 83418980732527781374738436) (lf 3539301) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 5436465223) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 14362001413) (lf 120407194837147) (lf 120407194837147)) (lf 136901614182553) (lf 8191327264458147414166) (lf 1720444884026638398)) (node (node (lf 1335331) (lf 13422960712) (lf 1335331) (lf 1335331)) (lf 1441187619047604256) (lf 69825364418639) (lf 3227927))) (node (node (node (lf 647185) (lf 3227975) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 125357211287616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477220814650114056) (lf 1071984270166999238)) (node (node (lf 47830836387863) (lf 3408241) (lf 47830836387863) (lf 47830836387863)) (lf 91882494582086001678942224) (lf 16040845519) (lf 131407411994799)) (node (node (lf 10478020867438799962132) (lf 17046683653) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 104466155454634) (lf 136903762026697) (lf 2040001)) (node (node (lf 29140078338083) (lf 16107315312) (lf 29140078338083) (lf 29140078338083)) (lf 13624729795) (lf 140202699612367) (lf 3244321))))) (node (node (node (node (node (lf 548899) (lf 3178789) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 92369177608216) (lf 55528894308389) (lf 55528894308389)) (lf 8338874188302428700867) (lf 8265145767599913156766)) (node (node (lf 1433745) (lf 3424585) (lf 1433745) (lf 1433745)) (node (lf 25841543503907) (lf 139650862661696) (lf 25841543503907) (lf 25841543503907)) (lf 110514274869385) (lf 1071983720075411622)) (node (node (lf 5838725143) (lf 3539313) (lf 5838725143) (lf 5838725143)) (lf 132503030833321) (lf 62127843434569) (lf 9372026984762366017742)) (node (node (lf 1319069) (lf 10200743943) (lf 1319069) (lf 1319069)) (lf 35738222026805) (lf 136904298930329) (lf 1144050660901912768))) (node (node (node (lf 565253) (lf 3391789) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 102265856147496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907840311491) (lf 15101321425)) (node (node (lf 1450129) (lf 3473749) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 15705210964) (lf 3288703019) (lf 3288703019)) (lf 1486230763086635074) (lf 128108474212521)) (node (node (lf 1261025489527685128) (lf 3416479) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 169328817643540) (lf 14430134467) (lf 16175145169)) (node (node (lf 10671579287) (lf 14630469639) (lf 10671579287) (lf 10671579287)) (lf 8523358271) (lf 122610245066907) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3522871) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (lf 47834057990211) (lf 1876069)) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (lf 5436448837) (lf 130857656139946)) (node (node (lf 7969822190145161576596) (lf 11275378728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 20804255766) (lf 972894631594852500) (lf 136904835801273)) (node (node (lf 87045020344130017658339344) (lf 10200743953) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1144019871287689390) (lf 53332690034767) (lf 3326223))) (node (node (node (lf 1417361) (lf 3547567) (lf 1417361) (lf 1417361)) (node (lf 101716168335497) (lf 125356808634426) (lf 101716168335497) (lf 101716168335497)) (lf 127008023109831) (lf 1892455)) (node (node (lf 117110136283283) (lf 3506535) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 136354877866086) (lf 16040583343) (lf 16040583343)) (lf 7449731143) (lf 13503521126143398363182)) (node (node (lf 120409073901723) (lf 15033475168) (lf 120409073901723) (lf 120409073901723)) (lf 1116998273120665752) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 11476967587) (lf 14630469649) (lf 11476967587) (lf 11476967587)) (lf 12953526433) (lf 123710025195735) (lf 3473689)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 109961363914776) (lf 95119098552483) (lf 95119098552483)) (lf 46734412128323) (lf 9371950412022486253726)) (node (node (lf 1695879) (lf 3162443) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 123158724870216) (lf 129204361732267) (lf 129204361732267)) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 3424633) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320592) (lf 62128917192781) (lf 9372026984762097385646)) (node (node (lf 2214846487) (lf 12080021511) (lf 2214846487) (lf 2214846487)) (lf 33539064504349) (lf 9150593986187843240088) (lf 3219847))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (node (lf 2751782947) (lf 117659019165736) (lf 2751782947) (lf 2751782947)) (lf 125908377215173) (lf 1843361)) (node (node (lf 1812111379) (lf 3408215) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 119861129461846) (lf 7315267629) (lf 7315267629)) (lf 129206375243971) (lf 136904835670185)) (node (node (lf 101715094462613) (lf 3441023) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740197) (lf 8043744303020015894674) (lf 1859763)) (node (node (lf 14966579351) (lf 15301640199) (lf 14966579351) (lf 14966579351)) (lf 8523341883) (lf 1843419) (lf 3326217))) (node (node (node (lf 6198790635083801870468) (lf 3178813) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583015338118) (lf 125356405981236) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 98530627489893313900199942) (lf 195719848296484)) (node (node (lf 46731190509587) (lf 3514795) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (lf 14027432139) (lf 62129722662989)) (node (node (lf 1269787) (lf 12483338298) (lf 1269787) (lf 1269787)) (lf 106115288703129) (lf 188022797295638) (lf 745531)) (node (node (lf 123705863954585) (lf 12080021521) (lf 123705863954585) (lf 123705863954585)) (lf 1581121) (lf 69825498701911) (lf 3178773))) (node (node (node (lf 1679493) (lf 3490115) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 136351925076026) (lf 128105521160357) (lf 128105521160357)) (lf 8486466157489704943750) (lf 196819494158374)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62125695688745) (lf 17047568510) (lf 62125695688745) (lf 62125695688745)) (lf 14966989007) (lf 140203907735787)) (node (node (lf 981886983952629915) (lf 15436128358) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228341803) (lf 123709622509769) (lf 2089153)) (node (node (lf 12013854883) (lf 15301640209) (lf 12013854883) (lf 12013854883)) (lf 4765294659) (lf 140202833862871) (lf 3195163)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 123155503644696) (lf 125905692565667) (lf 125905692565667)) (lf 55530505183301) (lf 193520556818464)) (node (node (lf 927837191354318982) (lf 3391821) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 131954818023496) (lf 102816082649251) (lf 102816082649251)) (lf 128107668906121) (lf 136904835915977)) (node (node (lf 963857191810515078) (lf 3539321) (lf 963857191810515078) (lf 963857191810515078)) (lf 12148170915) (lf 114912858317001) (lf 62129856716849)) (node (node (lf 4228112411) (lf 12885426183) (lf 4228112411) (lf 4228112411)) (lf 11658617006051033448476) (lf 6376087579) (lf 3326211))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 6912548903) (lf 126455112319016) (lf 6912548903) (lf 6912548903)) (lf 8412670172895966150788) (lf 15369789635)) (node (node (lf 10403094675) (lf 3539287) (lf 10403094675) (lf 10403094675)) (node (lf 90673421238059478307651620) (lf 15705227350) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314800843) (lf 9150634525732254580904)) (node (node (lf 119307280507017) (lf 1089543) (lf 119307280507017) (lf 119307280507017)) (lf 101167217918116) (lf 186922681532436) (lf 3080313)) (node (node (lf 53328528793629) (lf 1916935) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405487) (lf 1843413) (lf 3260685))) (node (node (node (lf 368657) (lf 3277119) (lf 368657) (lf 368657)) (node (lf 1333091880732508196) (lf 136351522422836) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 118210990497987) (lf 125909316706469)) (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 1712333) (lf 1957999)) (node (node (lf 10404368998033204142098) (lf 13422862408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614280857) (lf 118211661586583) (lf 8523735103)) (node (node (lf 8265006124671624773776) (lf 12885426193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738221944865) (lf 52232909938767) (lf 3326229))) (node (node (node (lf 918828892453732484) (lf 3342661) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160329) (lf 117660629778496) (lf 128105521160329) (lf 128105521160329)) (lf 44535120437257) (lf 131407277777095)) (node (node (lf 1677910035) (lf 3309935) (lf 1677910035) (lf 1677910035)) (lf 62126769446957) (lf 16040714443) (lf 132507192058031)) (node (node (lf 2214830101) (lf 16107217008) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 119311441666201) (lf 17114603713)) (node (node (lf 1351717) (lf 1916945) (lf 1351717) (lf 1351717)) (lf 13624713411) (lf 122610245099727) (lf 3490077)))) (node (node (node (node (lf 1089541) (lf 3522857) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 131951596797976) (lf 125906229469349) (lf 125906229469349)) (lf 97926681079912863791333380) (lf 15101321433)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 8560262138234951729288) (lf 132506789388489)) (node (node (lf 18143619768329) (lf 3219847) (lf 18143619768329) (lf 18143619768329)) (lf 837768498751226002) (lf 14698586323) (lf 13577312605488510795824)) (node (node (lf 10805829787) (lf 14227767303) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 14967070875) (lf 3482023))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 139649252048936) (lf 6912598055) (lf 6912598055)) (lf 56629748359235) (lf 15504007331)) (node (node (lf 12013723795) (lf 3244383) (lf 12013723795) (lf 12013723795)) (node (lf 96768634470564) (lf 123159932829786) (lf 96768634470564) (lf 96768634470564)) (lf 1053962173398221003) (lf 131407411962027)) (node (node (lf 101715094446217) (lf 1187973) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 14295916693) (lf 3080313)) (node (node (lf 35736342732825) (lf 16643981319) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117023) (lf 1745053) (lf 3211535))) (node (node (node (lf 630813) (lf 3440961) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 116560715481146) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 1044961022799544484)) (node (node (lf 86321931657363) (lf 3359079) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 6376005711) (lf 69826572574799)) (node (node (lf 102814874558611) (lf 14362386518) (lf 102814874558611) (lf 102814874558611)) (lf 864792845361676440) (lf 999917878962176150) (lf 17114718431)) (node (node (lf 2617548835) (lf 14227767313) (lf 2617548835) (lf 2617548835)) (lf 1441187618913386528) (lf 69825364418591) (lf 3277079))) (node (node (node (lf 385055) (lf 3260743) (lf 385055) (lf 385055)) (node (lf 8560118005452542083208) (lf 126456722931776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477224663142154248) (lf 1071984270166999206)) (node (node (lf 5838675991) (lf 3441009) (lf 5838675991) (lf 5838675991)) (lf 97318524526761) (lf 8781650092566125297862) (lf 140203773485263)) (node (node (lf 10805813403) (lf 17046741118) (lf 10805813403) (lf 10805813403)) (lf 104466155454618) (lf 119311307448473) (lf 1974497)) (node (node (lf 55528357404707) (lf 16643981329) (lf 55528357404707) (lf 55528357404707)) (lf 14161600707) (lf 140202699612319) (lf 3277089))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195173) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 98966247473176) (lf 55528894341157) (lf 55528894341157)) (lf 1613893) (lf 9371954918371161194654)) (node (node (lf 1695889) (lf 3457353) (lf 1695889) (lf 1695889)) (node (lf 1342097980676988962) (lf 116561655005256) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 128107668906183) (lf 132506789404901)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132504104607913) (lf 62128917192783) (lf 9372026984762366017710)) (node (node (lf 1286293) (lf 10201653272) (lf 1286293) (lf 1286293)) (lf 35738222026797) (lf 136903761928345) (lf 3162371))) (node (node (node (lf 1122437) (lf 3457327) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 105564391079976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 125908377182403) (lf 15101321377)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 131955623329876) (lf 3020251173) (lf 3020251173)) (lf 1486237360290627659) (lf 136905372803273)) (node (node (lf 1261025489527668744) (lf 3359103) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328347742228) (lf 14430134419) (lf 16175145137)) (node (node (lf 12819095707) (lf 14630838362) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 122610245001371) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3359035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 117659824472116) (lf 127005338427555) (lf 127005338427555)) (lf 56630151012419) (lf 59930162274341)) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 7315529805) (lf 130857655943338)) (node (node (lf 7969822186296669536392) (lf 12080021509) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 20804059158) (lf 1761367) (lf 136904768684216)) (node (node (lf 87046200935750735069642768) (lf 10201735192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019871287689374) (lf 69825498701915) (lf 3358995))) (node (node (node (lf 1679505) (lf 3359043) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 126456320278586) (lf 128105521160359) (lf 128105521160359)) (lf 7896134315035445444742) (lf 61029808136231)) (node (node (lf 99516339658901) (lf 3539303) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7449862223) (lf 13503584177088541343790)) (node (node (lf 120409073868947) (lf 15301640197) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 119311441764553) (lf 2089209)) (node (node (lf 12013838499) (lf 14630920282) (lf 12013838499) (lf 12013838499)) (lf 12953460897) (lf 140202833862875) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 116558433779736) (lf 99517145063587) (lf 99517145063587)) (lf 55530505150531) (lf 1843297)) (node (node (lf 1433759) (lf 3195211) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 125357748158536) (lf 102815948431523) (lf 102815948431523)) (lf 128107668906181) (lf 136905372803303)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (lf 8855301943827497287824) (lf 62128917192777) (lf 1974385)) (node (node (lf 4228128799) (lf 12080701492) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 9150593986187843141784) (lf 3227907))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 119858042454056) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 15101272225)) (node (node (lf 1812127763) (lf 3424599) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 123159664394326) (lf 4094009381) (lf 4094009381)) (lf 129207314784459) (lf 9150666052579048063176)) (node (node (lf 119307280507029) (lf 3506559) (lf 119307280507029) (lf 119307280507029)) (lf 101716973740181) (lf 1744981) (lf 1728691)) (node (node (lf 14966841503) (lf 15301927012) (lf 14966841503) (lf 14966841503)) (lf 8523341871) (lf 1794261) (lf 3178765))) (node (node (node (lf 7379382255801213173892) (lf 3195197) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 126455917625396) (lf 1384489) (lf 1384489)) (lf 98531217785703672605851654) (lf 1603340847750348836)) (node (node (lf 46732801122323) (lf 3539297) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 15705309280) (lf 7449600047) (lf 7449600047)) (lf 13758980293) (lf 62129722662957)) (node (node (lf 32437539397651) (lf 12885426181) (lf 32437539397651) (lf 32437539397651)) (lf 136902151184565) (lf 188022327394326) (lf 207816154103866)) (node (node (lf 106113677893785) (lf 12080783412) (lf 106113677893785) (lf 106113677893785)) (lf 35738356260913) (lf 53332690001951) (lf 3195157))) (node (node (node (lf 1417373) (lf 3178821) (lf 1417373) (lf 1417373)) (node (lf 128104447385737) (lf 139650460008506) (lf 128104447385737) (lf 128104447385737)) (lf 1646665) (lf 1612349146650951718)) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446959) (lf 136355548954736) (lf 62126769446959) (lf 62126769446959)) (lf 16040730831) (lf 132507192090831)) (node (node (lf 981886983818403986) (lf 1916933) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228341787) (lf 136904298930391) (lf 17114800369)) (node (node (lf 12013887651) (lf 15302008932) (lf 12013887651) (lf 12013887651)) (lf 5033730115) (lf 123710025162911) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (lf 55531042054213) (lf 1585320401457250336)) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 136352864600136) (lf 129204361715875) (lf 129204361715875)) (lf 8560262142083443769540) (lf 136904835915945)) (node (node (lf 1253401) (lf 3162491) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 4228112407) (lf 12886007872) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 1558297154224209946) (lf 3350935))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 3154436131) (lf 15704850472) (lf 3154436131) (lf 3154436131)) (lf 8412670172896167501956) (lf 15369789603)) (node (node (lf 12013707411) (lf 3359067) (lf 12013707411) (lf 12013707411)) (node (lf 11879686315) (lf 131955757547606) (lf 11879686315) (lf 11879686315)) (lf 129207314768067) (lf 9150666052579047833768)) (node (node (lf 119309428007063) (lf 1106053) (lf 119309428007063) (lf 119309428007063)) (lf 101167217918100) (lf 186922681532436) (lf 3080313)) (node (node (lf 35736342749209) (lf 1917063) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405471) (lf 1843405) (lf 3293453))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (node (lf 1333088032240467976) (lf 139650057355316) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 127007083520195) (lf 128108474179749)) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (lf 1679557) (lf 69826572574823)) (node (node (lf 10404369013426501156891) (lf 14227767301) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288604825) (lf 122609976533143) (lf 8523604031)) (node (node (lf 8265006124671624741008) (lf 12886089792) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1441187619047702576) (lf 69825364451415) (lf 3162391))) (node (node (node (lf 253969) (lf 3162439) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 119859653066816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142154308) (lf 128108608413863)) (node (node (lf 47830433718291) (lf 3342703) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446953) (lf 14966972615) (lf 140203773485287)) (node (node (lf 4093911069) (lf 16643981317) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 136903762043033) (lf 2040049)) (node (node (lf 29139809902627) (lf 1917073) (lf 29139809902627) (lf 29139809902627)) (lf 14161584323) (lf 140202699612375) (lf 3178785)))) (node (node (node (node (lf 73733) (lf 3162411) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 136349643374616) (lf 125906229502117) (lf 125906229502117)) (lf 112713432342723) (lf 1843423)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 123159530176596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769480) (lf 132506789388457)) (node (node (lf 18143619751945) (lf 3277179) (lf 18143619751945) (lf 18143619751945)) (lf 1482805) (lf 14295916739) (lf 1657386792661942320)) (node (node (lf 10805829783) (lf 14228185172) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 14698569931) (lf 3514795))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 102266661453876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 47834058006599) (lf 15772442819)) (node (node (lf 14161207443) (lf 3318163) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 1053962173263995074) (lf 131407411765419)) (node (node (lf 119309428007061) (lf 10200743941) (lf 119309428007061) (lf 119309428007061)) (lf 4228177943) (lf 14564368581) (lf 16712016089)) (node (node (lf 53328528777241) (lf 16644104312) (lf 53328528777241) (lf 53328528777241)) (lf 140200551866543) (lf 1008926177527169180) (lf 3244303))) (node (node (node (lf 630829) (lf 3473729) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 117660227125306) (lf 101716168335525) (lf 101716168335525)) (lf 118211393151171) (lf 1044961022799544484)) (node (node (lf 99516071190675) (lf 3408231) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 139653278580836) (lf 16040452267) (lf 16040452267)) (lf 7449747535) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 14630469637) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120764072) (lf 972895731106496662) (lf 17114718399)) (node (node (lf 2885984291) (lf 14228267092) (lf 2885984291) (lf 2885984291)) (lf 12953575609) (lf 105784551419033653416149022) (lf 3375385))) (node (node (node (lf 647199) (lf 3342663) (lf 647199) (lf 647199)) (node (lf 8560118009301034123400) (lf 15705047104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142137864) (lf 8781695141208057757862)) (node (node (lf 2080563219) (lf 3457393) (lf 2080563219) (lf 2080563219)) (lf 106114751783085) (lf 1712209) (lf 140203773485231)) (node (node (lf 10537361557) (lf 1187847) (lf 10537361557) (lf 10537361557)) (lf 104466155389082) (lf 136903762026649) (lf 1974465)) (node (node (lf 55528894275619) (lf 16644186232) (lf 55528894275619) (lf 55528894275619)) (lf 15235342531) (lf 140202699579599) (lf 3359011))))))
set_option maxRecDepth 524288 in
private def p2173072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dae172809496d318f400d42b5856a2b3a5b3c29507052d9617b8235040a2d8e335825511ba24a44094b6185160dfa5afc5310872101c2024b5d8c6e1cc25adc8d316b324944854b57820a040c5824b55942a03545254b51868619ac5a3c841165324044714b018f76020257dc0c70a651f1e191878d83ea198215acb2915aa27ac4d587c705322d4404a83c10f1a1afc3b285c1168e2bec3b38aaf15a61ce448487a31156153458081ad034606a454f82b515961b0414d829312ca14c4299837d080e031c18986610cb2088407e826d04de050450a4b51968e2a7c5948ad50f8e1e3457d8aaf056a2b2c35f86c105360a4c4f589ab12ca12ac27884b300ea006c0ae831b06fa1cc45a88185030e1d9c1cb80bf15a614c439c84071212198432c87a310760d141a180fd045228543428acd046a28c4136826f02812bee35f86c105320a6c4f589ab12ca2bec5a9809509e212cc2798563003602f43984b53878218043b24b478f1a1f1c14989eb12ca13442de8074965f14843984b298f1a1f1c14989eb12ca1d2455e84af168d20960638326856b151c3e3878d0d7e1b0414c829b052627ac4d5896513d226a44b184d116a201d40b882b5072e0f0404a8b2f09b213c400d80a90ece1da45698ad10a621ce4208841912122ca43d186cf107601841a187af04521e243428787159a08ec00342b58f8e1e3414989eb12ca134403a81810b662af40b88b510d7e128c14c828306ce26ac4f4896306fa1d943b687670ed20c4c2e084f314f22b4c5688a4b012a14cc29887390312033c20c890912161e8c3cc88b7104a165c0a987eb0f121ebc03086cf071e081c17a82b496a31f1c3c6829313d6259426880750b662af43a48ad5160322843cc890b0e721d9c569478d96021cac3c686c2969f105c32488d70f3a229459e4b4d8f3a235a5a5c0fd06892cf620b8530966b08d41a14b2d81fa03542a68533167a22aa594caaf13d226a44b18ad30e76242448587a30f3220ec46983450686192c08181050452077400386850f162cd4566478d92ca26ac3e3829b16022cac55e874915aa2bec557872f052627ac4f489a912c61b5459486ed0dee06241e08ad1159a1d9c1be8ad30186056439c801b00ea2424485890d07d6147c26087a30f321e6c54f88dd114223f429885330cd619a4221844b047608f404087bb0f7a1e243c687af10de225c3c5841d0a22001c38c80cd0d9e0182580c7c7052627ac4b28b4b16022b543a48abd02be2cb2580c7c716960de458086bd0e612c063e389eb12ca0ddc14c89ab0d862c743b281610ece02545808ad296972d344d589eb0f8e2d2c2d48abd0e922b5414989650d861cb458e87670eca2b4c1cb87371212242c3d18799107622841a280f3018a031c0c380750b7614cc54f4b4d935627ac3e38b4b0b522af43a48ad505360a4c4b286d50d7a2ca437b83c1159a0df418d801b0ece2b4c39b890912161e8c3cc88dd114219a421c8405080e135c03a85bd0a622a7a5a5c7c705262d2c55e874915aa2d343ae86c2969b1cb43b0837c969727ac4b28b498b622d1e2d98074968b1e644188324968718e43984b41819e14ca59fc443082e2cde59b8531167b1e8c44f4b3b8cc21964351822096731e8c59bc8ab0a952cd63c6823d15fd2c66003820716312cae295852900351f1e3e38b2b16671cb41c04b2d8b6201d2595c7c713d626ac4b28b2b15aa2cb459486cb07020dfc18c831b165e006a596cb2b15aa1f1c1e0837e96571f1c4d589650e922af436484b70702219e18c831b00351f1e0a689eb135627a44d489630f8e02a40b380bb0636030c0ae80b502c22af41bd8749072e2cb456a83bf012a2cac36284d9095613c427984a30c6618e42b18acb159a2abc2df876715a61ce448487a31076219c45b8343068a165c11d823d020a03f42a48081142a1ef43c6878b000e0fc42058407166e2a323e3c9ab12ca2c743e38b1f00360c6459947c796622af43a48ad5166a2b4c4b289ab163a05344f489a912c606240ac83c1035206941bd8b2b0d8a1cbc18c831309461b5437b801b14962b3426883eb07ea0fec2df85630e6e2abc48487a30f8e22dc46e85970cd619a42ea8549047608f42218081151a1ef43c6878b000e02c406480c7142a2cde2be8544966b25944d58b350632006c58f8abd0e921d9c56a4b3592ca26ac58e8b3386f62cb43624b31830205aa597c9eb135612dc2598abd012a1d241df8ad4965b069c4f589ab05ca025427a8b2b93d626ac4b286c90d8e18fc320801b02ce058455e874915aa2ca637f86fd01292c9e3de8b2580c22c8e3c687b096431e1c0034b1f8c7e12dc3644b1d8c7e190400d4b1b800e2c66030878712321eba58bc34312122c56494883a96271eec48c8896962323743344b0f86260df2586c45d0ab12c2e20b8a8c9613114c583c4b108092c0626c86c30c7e26ac4b28641003618e456686c7050618cc39685c10bfe2abc56580a913d226a44b1873512121e8c3ff883b115623742a6854b01fa04142248a1516022c1611d823d1607001c040878b123a1ef2580c0a913d226a44b183430cd60b3c04087bd0f1a1e2c00381e103ea07fc52580df06752bfe3de808095fb0fe41fa86c295f71494293801a95f3090c3404af7842e0c5c198801b084e151257ac029016a05fc0b4808300e9) (q (ReplayFast.packedGroup 6 0x2aec2b48aaa98ef148c2d48563017616cc0b44c7586ae07440a44c7388b619ea632cc65106131ae396833697c715ac5f14c5b846a2f7a5f5c799118a18525e4c20f0483090413e4bb1910e2f2429a4b9397fe1cd24b1c901110d188646b862118aa251a310c8d70fce24fc01280210c421ce448589110f321e7445088870a6a255c2bc857d12c6254c62d8c3717d625ea310c8d70fce24fc079893912660094010801d0e72242c48687990f362284463853512ae03a4310895b18b625ec5c98147028a31ac5d8805109ae061403a8c4d84320cf25d8c8d7085a2ec25c9cb9317d71da44b94b7986262d0a310c0250042235c39c890b0f32228429a8957121a1e6c46387e7127e2fac3108351128631345bc896a9727235c3f3893f069a0d444a78b93128531c6114868498db2f4c5f24c6b8366151428e862d12be258c633c5c30c292fae3f3893f01d203cc49c8933003a146c2af855d0a8a120c27b83f309ae187c23484330d1a2fac028834d028606146334c5f84520d0a62ec2c707b52fce5e1890a8c431f9c49f80f301d2146c0a2855d036618842e0861512c52fae3f3893f01e624e4499801d01d2146c0a385450abe12140284be1845219f25bcc8d701e62f841148b789727008c00f82f71725235e4bb877b129e0094011802118d62fac4a383271062235c41a4beb92ee1dec4a78c6b18ba1d0439f877912c61f9c49f80f3127224cc0128021003a2fac29a895701d2051c5f9805098bb009401188a1114a235e3cc879d102a235c62e864d12e6259c3518c5f128531ae63589770ef6253c3f3893f004a00843a3857f0b0e16142bb895712a6258c4ad8535113e1e8c455892718da25ec1d285cd12de152c3ad843908861b544b58c6f8c7219ea636c76712ed31ae4bb877b129e1f9c49f80230042007c1aa835b128e250c19388310f3220543bb8c2512e531a63508c3c98cf068c0ea4c65924a20525c3cb870a95318e48788ae98c324a44554bf98a1e228c60c861297e71a8c5fb896712a630bc6058bf297d72fdc34a8bf917d5317e011801f184b0bdc12d4beb8d4230945f54c5d8d3630f2612cc2512cd1f9e07e87e698b71d244af873912161e644508be50b5e255a42ac7c111e62152427c91d109d3166221866898af14743984c3f8c661cc23f3c0f3187e25dc39c895b0fce253c01280230042242c3cc883111420c9c29a894712ae146c62b876d12f5315e499801d0e961d244a5895f12de0c4c3988b1d01ca2eee0b380c48fcf1ce40128021003e242c48987990f3e22843f38535024e255c0e18bbb12c531560118021179d314e10e869f18a318cc32d4c37804a007c61b4c4f86260cd2626c23517c11f16460879781021e5c3e24c3f81fa30fa625c3db18931c5430c4c478a1e1862622c8dd12522202621c72d0d8930fe0798c3f12b531060b385a8981b148c6064c3f8ef6253c61f877912c530fe0128021003e070c09387e10fc61e643cd88a1118e14d44ab8b730b82185261ecc2f12cd307660e8538987722845fdc92511892fce4418815004a008c00f8bfb04ae11fc4a1850f17e530e61f98468986f143c23f4c358a1e170430c4c25984a30ba619c167070520763d0881c902f243c40b4c318ba21d6a617c02500461932616c42d0cb130ae36b86689853110c3364c278dae19aa612cc0b1029308e22e867a98432edc4614c1f85c2025260ec8a31837186c60cc79b118d305e21c8668982b303c42d4c138f3e244c39c4c1180360394062484d909a0e4a5f5c023003e1ab45f54c0f924a20c25fdc025003e2fec23f850f12e530362f2855c981724944694c0986862c544094c079226301646687e698072ddc4614c0197fa1cda42cc83b125221625ffc79b12191fae48c87ea97fb2434487885c97f71a3c3548bf992d608d44a14bf78d5a2f025fac1af07911fb648e87ec97e71aa44b94bf192222fbe594866a90331e7440c4bed8bea12d42d44beb84ae250a5f4c8310f32205412b4be78ad21d1a5f2c025004214d25f1c51b0abd159628d85650bda15725f0c023003e2f7e5c58256973f2e7c40c4bdd8bf2158a5edc34317372e6c41d4bd98daa19f25ebcb7b064520e63d0883897ab14d45e9c8a10f32242c39c4bd197721ce25e7c73b121624944188326914f1e7c4534bcd8a6a2f2e46b8bc9920222925e3c8a7119a20da5e2c883178724944504bc186a61d1a5dfc64d177b2d3441a4bbb8a3615942ae85ed0bca25ec3a4895e977324245dbc929124d2de6012801f16f2254c39d89110f3a221c23d84390d0218c45d8cbb112cd2ed63348bb396ee24225d8c02500462ebe3268bad96b61cea5d5c71f175324345d3c90f11f92e962fb8562974711043344ba1910e2e7e4808910901f241c4074b9d8f46211a5cdc7a31733242439d4b97804600841934b9588ba2df25c9c25b17172e2c40c4b91885a12825c7c79f11112e364438b8b8f3a244439d4b79804a00845bc845d12162df43cc8957114214d25c4c44b0a96139c3344b87915e243c4964b8588ba1a025c1c7bf16ff241c43d4b7996f22dfa5c0c5d50896152a5bfc73b12ed2df628d85670abd2dee39d8b5996b220c25bcc45d0d2a15cc340872b0abd2dde49488dc96eb105c3264b738a3615a42ae4b6b89f22daa5b8c70309f202525b7c29b0d952db612186970d01) (ReplayFast.packedGroup 6 0x28404b808313062df424c8c89080e10b44f7864913ee1b3c3888b4300c227cc3d7866b0f131e2411e8b00982317042f689eb0ed227ec30680670bee1d9c4ff8737121a1e6c4638ceb13b6146c05380a1010e260c49e8c1116fa12640858421003612e44fb86410e6207bc3644c1193fe1cdc4858799106224243d188dd0bee028c05080871306019c49e84390aae115422e81430972031c07480e1139e006c1928c110d4a1db469c4ce7872e0d0a608c9f30d620d5c33489d70daa0e144fb89d316df19045b74b5d8872339a2a9c0c71a65100e072833a82db1da4306851b010a260c032893d02da18cc3988313062e0c542a9801b053a0fd41fd84030cb219845be86f7043a1ada0b6c5f70a36021c041806700c612f42a98b5d02da1d8469d45538a36260c49e872d062e0c5400d84270cc210142a98af696bb260c49e873116ba18d46084d3b810a0194189837b16ba0a7a69cc35f01d20d9269bc1c3138d34ce2038544970734043984b5f840a192a306c06700c618345af85ed0bee16fa5afc60d13be1704033806314062d7c4f585bf0a46166c2ce8b8313f634cc4fb4d358f46249c6974d339a66260c49e87230eee1dfc36189ff13ae1cb458e87351a1a242c4e387990216228457d80c49a67347c36a87770efe27fc4eb8d3197a234be1d2875a9a3f029c05287289707019c0318b5f0b7e16742cd860d0a4627ac501870f13be1704043808513ee2e0c4ff8d1f13b633ac4628799114214c4203841713de18cc32c86c30d121c3268fca030e96274c4fb89df1a4e27cc36b8d1e9a5b029c0508067127a126424f86a115fa10d268fcd2713e615cc05380a11a5a126424f84071a3e34ae69585309a5b260c49e84390aae11544338731163a031406385330cd234ae5bb889e97071cd460c89db0e96274c4fb854712fe025c484890b121a1e8c3cc879b11ba249c45088c70a62184c20385071a5627cc36b875b0cd619a416583b107da11345c180809a57260c49e863908ba1014694c8670e6130666758c190e69349e05380a11a4b117434a8573093d348e2b987469a4303541934d1f8d5a272c67fc2350cd533ae287861296bf280c30685e50e92279a470c92d107f243c41f4847925a1e4648788e08c3b18e4361460d810e020c306861d0c15183604180870c3a18142cd859313be278c4f58ceb0c1a17044c1893d19fe1cb43b389ff0b1216344238791062e006c5af87388f23045c4ff872d0b82028c0508983127a1ce45af886700361e4405e80b702812d7e484890b0f461e6445588a116be152a3c8c9ff0b82021403289d3053a1ce448487910f4623744fb86cb0daa1bdc4f98d1d847619aa423c61d19d6163408b89df13fe162404180870c0a164c4f189eb0b82028c050898300c624f400a81db06320c5407889d3022a050439c8791939e25fc49c80a70142025c484890b121a1e8c3cc879b1076211c45588a110ba231c2a6854b0a6214cc055810508720fb420380d7000e126c3c3878f0f121e443fb87ef1042055468e83cd038a185268ec9cf13ae0d7c1cc83850d561a641a183d706e227ec4f9823d05ea0a1a68dc4430a1e152c68cc8ab0f46230c3094d1788722ce268ac065127a079c1104d13916623344214cff8c1a020c043861d0c0a16742e08cfe9a2318cc4fb4d01802a005c3214cff8e6233fc6804beb97d62282685c3ff07f2126a67fc9df13c61ce44c1893d1212242c3d18799115622842a6853301e6031c0628b1d13ed2da64c1893d0c762da230ec61d19d7277c4f18d0b13fe33fc2e08d11138e33ac39c4d11814602840a18d0f818e33da686c1c30e72185460ccc191219342e04380830c3e1d9c3054c93864e324c41b4d0985ee0962683c0fd038634162a688ab0f46230c30a4d038386185267fc5c1010e020c30f860b19fe34063b389fe99ff03cc4f18cfd98261532306c0870106019c03185990c1a33ee3b585be99f331844844ceb99d624223cfcced116603f41cc879f10860d1267bcbd30a6533d632c89ee99e70354678c533178f2f1c1924cef8106018c061816a99db03f42a64c13982622ca05fc0a30142020c4c18143017e0452675c0fd0f4622ac2a64ce581fa03542a68ce50649100e04380670d8e1b142cd8403097133a617b871a99cf1b543344ce598c220ba671c1990c3133865d6864a99bf070c6234cdd897616a23d0c7a110c5336e07e89c699b3143c38c4cd78a1e1c8266ac4150c91334e205843b08f5334607e8ccf87320d12666c2350cd9332e18a83170035332620c8648998f0d140928cc5907624a43ef4ba7974e1f8a661c5730ad2276c20b89de998306f40688120997f001c406878b923a1e2a65ec1c119772c9c0404cb981fa153a65bc2af05520f7265ac0fd068d32ce6228476962324a45884cb183760e8c1ed4caf81a20c92656c0d50a6932ae0e1861899530e141ec4ca7870a0c8a652c6990cf5328e3d78060994308145ba4c9f8b0e271c64ec0d50a65326e20b8648979b2f343244b218f122c8264cc4430a95325e39a8c9581aa244c649c8a70a65324606a8324991f126c4ed4c8d979614c25f6c52317d9223648c888c99170fd42678434991302f40884c8789a212e2642c5b900e9320e26b843099030064231867b0d021bd41244c7f89ae10d263ec6310cbd31ee021812698f3))) (q (q (ReplayFast.packedGroup 6 0xd5c1f44b69817e148c0b6855d1a92280c0b680bf0a461cd4484892910761564079834501e602fc29180a501460e5c1d683a513a6275c1f48d5b16d20d1a6adc083130604446448d2981760df25b4c93d1306042c1ab89cb046a27cc2318b691a5135260b680bf0a461cd4484892910761574079876d13ae0d1460dc397073211ac4e94b27872e0f6a29dc50f025b070c30d40bf80c6019c4f380bf0b7e1dac6ad40bf9836279c05380a3014216d44f58d6913fe36644fd80bf13c6170c60c87351abe276c48489c7125222ac2a5854d087203cc59340bf82da306c29d89ef1ad227fc05280a1127a260c033851b0ab2157405f89f319de118c21985450e7a031c059890b16d2006c4928731106207b418a81e7025a273c13b8d49064d02fe0b68c1b13ce16d44f58d6913fe36644fd87491406146c2ac84390e6e244448088e30cd21b543b2876d017e275a6d0c205064d367e59488b09b3b029c0508983010e127c250842108d936663b48d989b370c74398486390c6219446786149ad335a44f34d618d1219f229dc9e70a7635844fd4d859826152a29dcd8513fe14ec60d89e702da018c0338d990ed61db44f585bf13ae02fc3b24d999ab6279a5c8c0a701422e426c2c53b1b0a27da6cac71f1b1f240447f4d878a1e11da6c2c08500ca24f404380670c661b1436184b900320fd4200829d1676209618987308a7702140328063127a260c04380671b0a363c41289ff1b2a1d9c38686890cb2196c6c387790b7e109c29d84b90e621b246cbc8670539365604280870ece1c2a412cd851b1e20926c9c7191b232e4c47e4d8f810a021c31986310e1120964f388251ab535662038d7a95ef2fcc29848259836019c031816d0ed616fc41289f313ce356432c868b0cea276c6c08af69ab3306c033806302da1dac2df882513e6279c49e8983085a109c29d89db0e622bdc2ac855d0cea02f432d81e700352bde3b589eb13c6170c6ac48259b0a0214031808700ce19943868cfb010e361404286650e1227ec60d89e702da260c2da89eb15ee276c4128c390a7615644f18d8d8b86346a6c5cd430a9520964ed89fb0e66196433086b703ea08744e787351832242c2e1892513c620c428d88250a892bde05380a100ca24f44c1842d0cb2198424c86a51b0e08846c583fd15ee1cc26c5c93d1306021c236801b0a36362618b87309b0f021c033801903ca12e43644d8593ce27dc3768d5a9b071a746164d818a36156260dc629183535fe318821d0d1a197a6bec4171af72f4c2984d7981fa33b41d28d13068935de00a80190a5935d658a889e9ae71a3432c4d71868a2d5c1a147bf8f7e02025dacbb50e6935be26184a49adb1a1c32c4c1b93ce018c03389eb0b7e306c2b5857d0afe278c4ed89ff0b861d245018d598e76243448788c71ab135ae486873c9837306c4ff8d698ece356a6b3c8c7121e22bc6764d658a9622c448088e30cd1306e3a48a03138e27ac39c8d5f13c6159c60d89da9ac70e5c1a24d618e921da45014d5f921224a44558d5d8b8633b26adc74914052386470834498371da43b6873d13f6275c486850f0386306a6accceb1a971da44fd48cb97360d123d1c8cd119502fe1cb816d0e7224243d1883b115602fc6a589e31a9b35542ae4d4b814e028c05085c31a1a15342a58c19138e03cc21c8b2713b502fe29e851b017e278c4e38d378b863432677c51b16191e6e00b816719b9183624c89da88d71d9c0b6860d08d51e663368b570a9d11ae0b6808501060194031876508d60dec1be879902d633bc00a8d4b0e611e662d081671a9a1cc2235c76b13fe0c4c4e7831b0632260c49e88670e5e1cb40b687650daa27ec04380850106019c032806313d61db44eb8d590b7e05ac1bf829f0d7e1bdc12687371212242c48687a30f321e6c46e8831118e356c21384050cc219640fa8221064e1a9406389db08d61514287856b1a6e186a6adc9f3014a0284032893d044e19ac33482350872272c202827b08421aba6acc983127a219c0b68d579aa627da6aac0f30689354e39784b7163e0de42d44d518cb219d42024d4f896e27da6a6c087010a260c49e8b69163a1c22306c60d0ec9352e35e829e9a9308144e54d478886152c3cec8b10f3a238c3364b27964e050a6a2c0f30a99350e63088c29a831aac4e54d3f846a0d1a306c6ed13ed05b60b6860d010e020c2d785b50c0904b60418983025a02cc0884c11924e23e649488f882db05b46084d3d81d2052a69dc81d04b530463068087010616bc2da860882db1da44fd85ed13d617043b389ff1832276c0b68c11138e3434699c76d13ad30463068567014e028c05081490296155c593c543093105b62e085ed13d61da44fd876713fe30644ed816d0bda27ac3b489fb0c1a1d9c4ff85c1014e02842b384a1093e101c216843908ba27bc4f987371212242c48687a30f321e6c46e88d3118e19a4580c6490e22184a0b6c5ed13d61da44fd860d0ece27fc2e08737121a1e6c4638ceb13b6159c2e085ed13d61da44fd860d0ece27fc39b890d0f36231c67589db12161e64469883112121e8c46e851b1822271c68689d70c261854283850d037e06e458084390aae120c22e8545018e2c9c352816d06c52c9e4f9897f1272025c4f786b1069619b44e7823d064e02041038b269603146c4bf8939014e) (ReplayFast.packedGroup 6 0x231c488890111c6242c49288010892112c08b897f012e24e42e6854d0c26185405581bb03820a144fd86d716ae19aa142c46f12fe025c49c870f0d56144c4e588971132246448e87870f761ec43e780070102018406c822f03fe0a140f04d15817e16bc45188870a8e16b44ff89eb13a616242c6866513be029c05180a10eda280c2e687351af61534485840701e6249424d88a10a66031c0a083570efe1ac258ec531179619324e9c9ef13be25fc04b89390e6a35ec4888909080e104448089290c1a1e6647188ab17121e62451c77713f6274c4f98b1d13de228c44380bf0b5e277c2d689eb010a021c3b38a030e1a173436b8b3f1aca276c21c8d2d13ed33d66cf854a963b228c3bb8887017e16b44f589d313e6151c05380a11306021c58e89db08861d9c5018cf50b9a362a451c7671145323e20b8477178b2f1429849278d9e192a457c1c307b1228e44389d3017e16b44f585af13be1ddc4fb89fb010a24f4043806714061c342e6877b0e7e275c68a892d124e323c4878929080e2bf421888a3115e230c29c85870a9a185408c89c69a2b274c4f9877713f61b5c05f85ad13d6221c665c5cd1a5d327e36b8d2e96570bdc390460d814e028421c84430c192c7635084a1093e108c2364af58b3e1cc24e9c76713ee02fc31c8b1d127a260c595859f17f62bd44e94c8f814e02844968927121e24a445788c30a9633ac21c8c8e97f70a6c3644b1d817e16bc58e8d5713d634544fb8639110e05b43988bfb096e16a46a98da897f727bc4ef86390a8e24f44c1808700ce10d464689cf193e276c23384170cf614c437586f711422fec67a4c9f814e0284250849b0b0e327c21c89c7113e03f449488ab0a9d323649e898319952c764fb8d151ac6355c4f58639017e221c0428065127a260c2d789df0cb2196c2038531113e228449489251156231464686f7140633d42e689db0a96108c21c874b0d02274c0f188671639323631c867d191a365a6b1c0a7014a1bac3944d578b5a02fa6a0c90f114614c2693c90f1145345634a89db0d1227bc3478887017e16b42d789eb13be105c29888a1124a23143b38cf593f6280c661c5cd19d532360f18b2a91ab243c46a4b1d96561cc2443c0bf13c634544ff88870aee148c58e8731130605b467a85630106322258ec9f702da02fc4f185231a2a27fc67a85630e5a03cc443857313b615dc4e385af13be24f44c18b1d0c6602cc4f78cc31aae32345ba81f50676273c06a83451aea14e267ac9e31a2a27fc44385731306021c67a83ff1ab611a267ac0bf13c6148c0b6893d13061cc467a85a91b520de44338b1f13ed33d605f89e30a4634544ff8731110e0214032893d1306021c03383fb0976219c4e98d970ae6260c04383fb08d2019c25d86f715eb1d2c50148879a2a27fc3b388868fc7243c3f14887940605b405f89e31a2a27fc2d689eb0a4615642ae85af01460284042808300ca018c49e898300ce1dec4eb83c9074a1ddc4438af51ac61cc257ac0bd1912052c0788313062a2bd400d83fb0b51221e4fd8a0301e6148c0428065127a260c0438741068a358c443870d1a81221e291843913be24f40338d2708c6276c218850f1082240444384771ac6105c67a4d4f8d8216a2442c90f110933be2b38cee9a970e5c6aa4d419b2e27da68fc0e5066d34564f18d15140602fc291816d1a3e15642b180f31a9e232a422c8651089347e05f846b13f6148c6a58d1f0daa27cc21c8bb49a3f02fc68f87351222240447189f308720214032893d1306021c4fb8d970c7e19b423482351a81365e39886c30d8a12dc0f78d969a9702fc291816d010a019449e8983010e019c2318d4b0e62219c6d485a909761bac36281ef0539352e33986791a3d34562358d4a977710e4079856296d3005c05d8cdc88d702fc2d789f708d62da405f8d150e6a244448088e30e5a148c0b68085010624f44c18b1d17760f2c0b38dab0b512eee3208983010a18e412689f30c7e24f458e872d0e6602fc291816d014a028404180871b5a158c21c84690cda15d42438235139609fc13d876d06c20ccc5dd83c29b5b24f44c18b1d0e5a02fc0b68085010602ec3b685a9078636ae360838088d702fc68a873512222404471852302da020c6b18a030eca11ac36a89f70c721aec4f98c1718ed358e396893d13061d2c4e989f7163a059c2d486c10705356e31c89f69aaf1cb405f808500ca24f44c183971aae280c1d689d306fa0dec0b381f1163a0a7a6abc39708d61db44e9839913ad353e1cb80a501460eb41d289d313ae0fa409b8d5a9a2b02fc2918d150e6205b405f85230ac603cc5b480a50146020c4c18c89026e1cd448489291076353c1a2839708d6280c1d283e913ad353e291856301e6020c6ab8d4f18ed355e49e898310ce274c1a283ad073234cc5014d15817e16b44f589df0a4624f403384391aae118c22e843113b6143c39a89110e6224044438477082e27bc6b186590cc21a3468a4da98106018c6d3c0c102d1355e05f8b690a4605b404180630e6a244448088e30e62369c00b83fb0b52355c0b44da793e610e43998983010e11a42ba8487014a02843368669045208d436b89cb140609fc13d876d065a0d826d2c01708c604442b14da38a461cc26ccc6d50d8935a620b85389ac724f44c18ccb0e61357e6b187649a93)) (q (ReplayFast.packedGroup 6 0x1ed403040078f2a001a3c9c793000d1e3e3c7800687671b5c1d94d518c763542640c01319012d5e0198b56960b00d45824db3807e36ca5c1c0c117052da62958b689b4b004c6d2479b8a561e6a704c6331c11377e1ad8dde96e300fc5b841078066041a17dc09d05f5071604d81c4838f026c0e340db8042036a17cc09d05f1082601182088417008c105423f806a08fa226c0370899114601b8450889f00dc227441d804a107220dc0250835144604f851096db18f45b64047803e011a022c01f0089144e04f85128093007c02440d980420362691c6a11a45379e15c8de69c33029470c4c39807e30e2641c02d190531fe0168c7e991300ec644446d807e11b2233c03f08cd11a601f846880a300e40284519814e146228bc0a70a2d03b601480ec81df00a407740f1805203c2185c0a506150c260528308861f02941874311814a0c420ebc0a303ad013601c804c83b3028c0ec404f8072013a5b5c03f16d5044601d8110822700ec0894249807a092208ac03b022910c60168430861b029418641d581460752125c03d0495093601e824c886b00b421a4433805a10ca21bc02d086d089e0158226844700ac111422580560892110c02b0441074e05181d29bd300a46f447b1899e1ec2645c02d1915386e35187469c330adc1864e178096052270ac4650d0935ae25a86c291c708a45ed486790ce238c1dc8aab133e277c1da83b7012a1d2454e8aa5121b12d431c86f90d8523fe31c868491c71dfc551877b1552219c1dc8aab133e277c1da83b7012a13641cb83cd049e27744ce8aa71ad62a1c4718781153d238e36b850f0e6a24444868901121e23fc471892d0e3e1c64613875b055a08f46ddc5d31b7535ae551886707722aac55386d70ef62aa44cf89df076a0edc04a83970f022a7c6b5890f125a1d6c70a8aa50e9217042e68a9d1536148c2ba845917da158c05d81109c2b1d6c3a485c10b9a2a7454d84591c27148c2ac4e118096052a707c4390d01383648a87389067243c4194e0b8436196a704c6c3099e1962703c1a906f9381606481209c070a4c1bd4e018a1e186a3ddc7bb010137fe26b86609bfb13fc30c4dfb8cce0d0a6fcc2b106450b3e16782cd068537de2e68cec9beb173460c47b780c222fc3db4df391fe24044644df181fa0d1c68985508f171e2c0034bf188721582591cbf10e6d20ae17c8061164620aa6e5cc4306f521ce483887290cf1db45558749153a267c4ef8959154a372c1bd8b1f10cd37be16282c3068537b614c837a9bd7031c1924871923a21c26f4c0b502fe03c26f3c1e5044d379602581409bc707b40f5837a9bc310e433d4ddf8096161c0a44ddd81fa283a6edc0fd024937662c387469baf1bdc3b248558daa1d9232ec2110cb90ece36c86db010221541d94b138a262c4c0404dd585260dfa6e9c29b06f537463a48a9c9b9f11542af4dcd86260dea694c31b1a51372e1498b489b9311542ac4bb38bee1d920e9c19d02fa074a47ccbb30e69237647c88dc9b8f1ab46914dc58d5a1d1a6e1c4b3080922ae4848929115637062e6854c9b7f10ac32c4dbd81021eec3d24b8381862e0a6ddc2f91b7302043dd88289b6f1db45394877923221da6dac6f715490f1e0d581af16e50f161e3808f078936ce23384eb09f21ca2642c5bd0b7601d22dbc5b7190936c6136826b094136be2e586191b5b136c2a54dab8e6e36a65d9866c9b3f00b432f4d9787320d0a6b1c74d158534b6108865a96a308d45a84889911223344728668983f00f460f4d15882e2a4a60dc03d05c209225e3c029005a15124e9ca5d167a296a469cbc70a61228610287bd16bd21ee4df8094907706ac2b14831802e00646cd47bb92321eea3decbbd06451ec61fa84ba8f0f2b1c2bd8a8a850b27bc14288a313fe02fc2d688870b5e277c2a380a701421cd46bd87871212101c20b89c70b1a24a44ed8499115610e465c478793e6221c05f85af13be228c2d689eb13fe1cd46bd890b121a24242038419082e1044492890f1252228441888c7115614cc3d885cd0f0e280a3d8c9db022e27cc4bf80a70142025c49c854b0a9a184c30a84390156136c0c681750936113c34c887910f6272c48e89070f621f3c3fd806101b207143d7c2010f330e3c1914787817e0214032893d130627dc31c86f70d86167c6cb4285910e02fc2d789df114627fc4f7897f012e24e414287351af624444848411120224a43cc4285914627fc6098887087202fc2d788a30a8e16b44ff89eb13a616242c689ef13be029c0508d1513ae1cd46bd890b080e1064492849b114214cc1428a030ed2221c45180bf0b5a27ac2d7854713be27fc4e9858d0b1210e468a89d713de35ec20c80a1014e101c24d8735121624944508533050a280c48489291076243448788c71222240447188d30892112c33289fb0d621e1c2a685cf0f7a19ac60d87af12fe025c49c8351139e033c58247af845225fc05280a1012e24e413b81f50c961b3c3c4c0610f121eba60dc97f012e24e40668b048f7b1cd4486890f118e2174488890111fe242c49288d312fe025c49c86db01021ef448e87b11836186c38887150c9632dc030817907b9306e04b89390c22070403086cf05ea1c823c3c0bf0b5a27ac4438449089625fc04b89390a9202ac30a81bb160a306c1a1428593fe27bc39a890d121e) (ReplayFast.packedGroup 6 0x158c22a85909e1f011423e4b598e722d647514e879c6a3a1a730c6df1cc13c3611a8bda9e17104c23f49cf939e003c009801111e53c26742866a9e0f2a646758af09e0b146c2a2419395461b5c55340af832602bc0aa4f038a0610fc23e4f018336172c57f4eff96f60c9277ec01111713bee0088916854f077c15382869df302ac2a64ef78a0618623f3c021003e1f9c0914ef5885a198a779c47f13b13bc631c867c87172dec1c54eef838a36ba776c0cf06513bae272854a9dd31d2c52b4ee794a61b5c5274ee581a6049a771c7bb15fe33dc29884190822328c066878a9dc31a446114edf81560d1276ec74b15a93b6e41b88a716793b663dd87bf0f1e3b046514ed783d60a7276ac10316413b4e40a82549da30e147564ecf8d361a24578893d15cd3b362ba845d0abd3b2e04c809d04b53b2616382cd04a93b1639c890b17863b12763c7bb1946106429c4ec58f761efc6518ec10f1e3b0e0678cf69d8310342984e51868a0b3c72881069d7f101c3304ebd918a33aa75dc6390d893ae620b864e9d6f1b5c53e4eb581aa35a2759c6610c6625c2758c57309413abe38d871905da38d2756c0d5115e3aae60a83249d53190414886c49d4f0e14752c1bb07b13a8e1c68ea181ae0c9274fc013001e00f274ec6330cc13a6e021847e9d331b3428687189d2f08145eb4e95840a193a749c6eb0cf51f964b187e49d232ef41934e8f8da201844774e8d93e226c465d4e8b840a154a744c1c30249154e6058c0f0c9a154c1934e87838a186a742c233045e2c0a437c7bb10dd3a0e28486129d0306b4304438b871608041914e7f90ee21ba73ec2f7130139ee17b871e9cf3184c73bcae90a1e2a4a73acc3b0a6139ce39c8d17121139c620e80d90faa21d2737c3ad166939b617b83d69cd70eb41a24e6989f2119a733c6310d1219ea732c2f719ad398e31886589cc30bb438f4e5f96f6264a72ec0db0f261f4a72dc50f08f9396604f809b0c31395e5658ab10b862afa4f3c9e70026003c00888b2927b0bdc49e4007883a001c43a4e558e96394e3a68ac89ca31f6c3df4e4f89a2135c2024e4d838a392e3ca87fc9c9310642984bef922208d45f74e479492170c5234c9381aa324a722c86b0949264e1c289929c871d2c3a48a609c8339047218abd0bae2aba721c5c70b9a2ab2720cad51576170c5644e3f851a1b1a71ec54507e6157a71dc5ff0c02004a71cc4ed09ee127a71bce2507fe157a71ac50d0a0e32ea719c54d01fa286a718c0eb066d38be0d4816a9c5b091c3424e2b85361b12714c4f30d85389e27b84f30809389601f803b0abd367e0158d9e9c47143c021847c9c4328f46668ae69c3f180c27d8609011e06b438686750abd3876047860a8c0f190418a87308c07181c04886029c330234044860a9bcf1c8c3614da58a3e344e31f8730990315346898346965f18ec33d49c3862a1cc40f4833480a3028402849bf81fa284a4ddc01903de12e436549b78c7e190400d49b3830e15124d7c317165d26ae18b8d1e934f19f434284870d71268e01580290679267e01f803d0d09266e362866112c307944b049978d2a1d1a4c9c2050645263e1cc83d6931712dc20249878af6260e35087469303070c1ee49618572088249ec399046a0d0c42c83d6926f08d412c8ced008d24ce101864a925318ec64049258a4a369200dc9750035247e4ae891e923b256448e491b92a2246a48cc9651231245e4bc8916921f25f4487490792e2241a480c955120123ce4a488f291d7250447548cd92da233245fc969117d22e64a288b8916f253445b48b392c222ca04ac93d0129226e49e889a912b24ec44a4039804e00e2017c935005d215e00e8856924700ac6f3492185a63862028c02700a10136013804c809f009c02740478132011a022c0990089012604c8048808f00c4023404580620112024c0310091025649b80948027004c04a401180220252007c00f0129006e4dd801a923f268c00d491d933e006a48dc997003524664d5801a922f26fc00d490f9386006a483c9b7003524064cd801a91e7263c00d48eb930e006a466c9b3003522fe4d7801a9173262c00d48b79326006a459c9a70035226e4c1801a912b260400d408b8116006a044c089003500fe01f801a807b00f400d40398072006a017c02f0035215e499801a811b023400d403b8076006a030c85700c1001e42b80068f5b215c3d647d590ae1f523f9c8570fe5020645f8080912322fc44847b591e61ed23cac8f30f291e4e4798792911f23cc44d487d91e621f23d5c8f30f551e3e483878e9013241c40447db920e1f6a3e8c9070fa11ea648387a890072474401486d923a23aa435c91d111d201e48e88068f9f24743e748019232200240fc919103d1f5e48c87d68f97243c3e544cb924a132a1f8c92507e1078649281e0816324940584869924a22e2424c92510911f0649487c090cb24a445b47c390ca1f0a3dcc8650f711fa643287e88f9323343e4417b919a05ea413c8cd11650b4648082d08e9f247c3a7480392361d3a400c9170e9d1ffe491874e8feb24843a744cb912a132a1f8c86907e11f2e43583f08f9321b41f842d1904e0b420f0c80103c11f0e40181e08f831ffc0f0417b8fea05ea058c7c901611ee63e580b081031f0c04047b58f820202030c7b900c11ece3d980608f2b)))) (q (q (ReplayFast.packedGroup 6 0x23ac3bb8965001a002c004801b1e720bdc4aa8f310a1e010c20b885d110a11fa5dfcb2d0eee1dec3bc8bbf128215dc7e987411e7232844aa4fd380d200a4013814b028e3a4608681d499432cb47df89590012002c006877912ca1ddc00d850f08de2efc4a085770ece25f43bd89510a8e1cb449d89351b3e1d1c4b4835b11720bdc1d28e91019e328446888db18162c543d088fb068a0f6c38f818d0dba3942748c2051d223f925dfcb2d1f7e25643968bbf1fa615cc39f89551b3e105c4b44fd38012002c00687790eee3f4c4808f39165a3efc4ac80d50012002c006877b12a21ddc00d86a10d5a1a544b488b9119a081417b8327106a20647f54fd3977e00345968fbf12b21cb4036802b082e3f4a76dc2051db60c9a7f9c06b004e00ac13e828105aa0c325dfcb2d1f7e2564004800b001a1de44b280d50ef625440e1877700362efc7f98954977f003400580090ae63ce435086ad12d222e41028bbe9fe7143c60e4ff1914e14c27f7c2f704a93fb617b8feb846a09527f3cd270a653f9665089549fbf110c666498f85ee263a7edc74b12f92cb63bc8b2c9fa73d344b448d3870a234a596c95d0e5e01a40168029004e0034005800912ca3f4c7ef8b2d0a8a1dec4ac8951134623cc7ee89411d7b052c0a3819f03a92cb67ef895d0ece25f44b28009001600347e9872d1fca25643bb801b165a25b47f3895519d6231c6938feb1fb63af44b44feb8e5a367c7f4cb3d12d13f9e7e9800d001600244cb88eb0ef625444d18fdd11e52cb64b2800d0016002400d89591fa6346c480858711d62cb47e24fe58ece25f4004800b001a3f8a7efc95d0ece25f4004800b001a3f7c7f1c5af1fc31d244594fdf92ca3f4c396802d001a002c004802b12b21ddc3a18741003619844b48f3912aa105c73a8cea9e7300b4013806d093a3ce42504fdd83862fac64e4b2d801a002c0048313165a23ca75ec00d0016002459f841712da14c43478bc31d7a006a7edc00d00da00ac7a64fd9882e3f5e1028b1c9fab1a542334fd38b9a3f463b3897c9f9f2d0410381ff01ae3f3620c841116353f2e17b88b89f9319844b44fc786263f163a5894c9f87069c1e14fc192920c4c45b4fbf8e5e15a45e34fbd834607527ddc0e9066d1e763ce854e988b311423e4fb9846a03f42218043197222c445a88190fd2211412c812507a60d227dbc44908962c0a7dac5c10a95234e06a88d29f670fcc2364fb1868a2d165a2883c9f5f2a141cc8a6e9f5b087432d4fab99d23ea660588fa9f4f0d147c883a30f753e9615a874d14c53e8e15a8a629f4327ac008800f12312c660ff8b189d2718e47494f9f806e2c947ca4f9d869a313a7cdc5ff0e021d927ccc1a502213e5e31d863d120d3e562718f9383362bfa7c8c34505960d1a7c7c43b0a9d3e363528f8b809612727c4c72d0d853e1e008801300753e16375867c9f07157c27b8c389f0313e461c4bbf977e0c9a779c09f01323bca7bfc0b301d93df606a8efe9ef7033c3c74f798fd222d2057c7eb015d3dde17783d69eeb120c1f984328f8b1f142ef4f738d863dc61fd84f108cd3dbe2f785eb1d3d3db620380c70a69095e10282569ed7027c04e871e9ed33b2c10289ec9ecf104c23b4f658b6a25627b1c0370066153a7b0c06111393a5620c86cd1d293c663188f18961b15b45864f5d880e14c27adc8f70dc908ae1158ee89e8b1e9c023823104b13cc60e183da9d9f1b3c38d4eaf845e19aa74bc6390d163cc43624b5987ea133c219422b8e9628f4115877b0eee2a14578838505ee3a5c51e877b150a1ddc57882f7070a2d6451e877b150a0e1419181f515da18cc767865a9d2f2b7c5ac89929d0f1ea43d94b59981e216c4c747fd8f42233a1c5cf4508ed08ae3a58a3d140227044bd8ad515e63d4c555873912162444484891307162d646058c0f10321e8c7578adf040a3a5c4c9832706d62a1406a80cf16ea192c326877f0992104457887b30f2a1ea43c787fd008e1f0412d822b0e2e3a1c7acc6130322186a757c74b15e63d4c39c890b181e3d747574f17829a16a26ffc6331bfe3d6a757c74b1ea63d643228ad5147a2bcc39c8909162a24446c7890b17862aac5ac838b140227044bd8af10a622bb420386331d3a07d44b08bd70d8a0da436a8f5f0f6e23b43698f171d5d3d7e28684c90e313afe0fa8ebe9eb31d2c57987391216303c7ac8f5d8efe2a1465381f51caa2bb42d88f5b8c66198432d87230d3a2bf42184f5995aa28f45798aab0e72242448987a3192e2c545ac838b0f0a2bc41e68a0112f6392c30a86130a1a1e543fe81c5031e0d127abc43b0a953d560e086149ea716bc72a4f518156041a7a7c58713053d3632d86610d4210c27a5c51b0a3a39027a4c42d0a893d1e04f8e349e8b31844404f438aee1d1a4cbc587132d3d06287871e9e7f15cc5864f3d873e3cee1c28e6c9e7313ac28b4f378fa2036a79ac6611e6725843644f3192c2196a797c0d70a653cb628686129e5706341a24f298d0e3c9e318865a9c971854309818d038a14347254f25870a22ba465c0f311953c8e32087309e4307143da87fc9e3f05fc05a80ec9e2b3c5439c4f1d8a1e1c6438f82ad05f1266601b80311cb6266278dc3ad1e193c663458c229e2f06641a24f1592261e8c72c4f1393b232be21c847c871b0e346574f118aba) (q (ReplayFast.packedGroup 6 0x242c605872d005a00ac7e48cc9001a002c0048fdb00361cb4016802b0d9a3f22282c00d001600247ed801b1ff624446c78909162a14147f486231c6a0d147e089651f8e404c49d8935003a1e5465187dd0f7618a43118965205a00340058009165a245c7fd8909162a38d41a28fc70b6a25645db83e50eb61d2c2ed88b7020e0c4c817cc9711e540b6006800b00123f6c00d86dd0c513fa617782cf0e3d14167e089650b6a25641e68ffb12122c5471a834312162f0c7ed872d005a00ac282901f12aa19847f445058c46003400580091ff6242458a8e35068a3f044b28fc70b6a256480980f3122630144858bc31fb6006c397893b126a0074816891f0aba403c2b688eb12aa142c2828aff164a06f4069812708ea14e2816c6231ff6242458a8e35068a3f044b28fc70b6a256480989150f4231844858bc3127624d400e90292056328c3dd84dd1b5940ae2628530a05340441ec81750a6540460bc8532a01f1cbc8074fc781e61cbc006800b0012041407c90109f83404c1e6800d001600247fd8909162a38d41a280f30686188c7ed801b0e5e24d400e8fc70a1e240480f8fc11e8e041407c891f128240962ba855c9f8338d4006800b00123fec48a87a103820f641c483911f81407e114806b004e00ac15f8231047a0c344a2896d0d3209ea7e3c00d0016002459689171ff6244c3d18fc712b2404c4848b151c6a0d1407983431216303c5e183e51fb6006c396893b126a00b40148027003a00ac30d8613036606440e181c1128205048128def05ee0f544a2835111e60c8c0ee8ed909ce172c6c98107203e1f62812c00d001600247fd8909162a24446c78fdb00361cb449d8935005a0074015871f0e420b3c2738aff203f198459286cd12d1404e71a800d001600247fd89150f423f6c00d82f5203e0f5a7e3c72f001a002c0048bc70b5e22cc30d86130386170c8094e358c46003400580091ff63f6c00d83971f8e25f43b2876d0ed61b544a8896520463f1c4be876b12ca1db44a8800d001600247ed801b165a245c397850f120238d448e8bc70b5e159c2be88b312ba34dc4754e359f8e25f431183970eda25441d0893b126a0e8c006800b00123f6c00d876b12ca0e6445b831311e61d9436a8b2d122e3fec4888d8f1216303c396802d003a00ac812871b0cc225a43678e3501ae33da812c00d001600247ed801b127624d400e82f5079e3a8471a502392261e8c4888d8f0e3e0f4c30d4fc7801a002c00483ad116e0c4c47983a507620ebc3a48757116600340058009165a245c7fd89130f463f6c00d893b126a16b42d7896512b2184c30a8cf7192e141c06b8f208c47003400580091ff6244c3d1890918c22edc4858bc31fb6006c396893b126a1704812897d120e188c48d878112ca408c3098ceb0d861b2428386d509f60b7c3ad87490e1a02541d783b1116619942fc87bf0b5e25745bf89590a9614c41f6844e8c4f141c7714623a04a25f42e0800d001600245968ffb12122c547ed8029004e0f341d287850e920d143138623116603cc7e3814b181a23ac6bc895ca04f10445815025801a002c0049025120d408e006806d20454096396800d00da1d74361902389e6166c25c50218366185280fc00d001600241c3838f1f8140760dd8614a0370bbc167871aa033257480bc5c319d5405638180949c0b38044aa43e58e5e0034005800907ca040c07a891f1282381448e856b178d3816006800b00122cb448b83e5015633da314c76b12f90f963148ffb12122c541a2895907ca25f4006800b00122cb448b8ec30eda25244a8831307322532314c00d0016002459689171ff6242458a83451226301463083e512fa1cbc5e3862912ca1db42d7895111660e6445b831311e640542e1891f0ad623ac0e18e04a02b003400580091a1a1534809c9410ad6247a1f2c3e512ca404c4a883a5202e40541a250178e5e00a4013800d00160024079810301ea247c4a085710aba189c0a15015908a24547fd501387ca1e044b25011923e2504807c5710ab90f9659687511fb6183c3c2800d0016002400d872f1ff624244898c610f46403c48e8bc71f7e33ac480856707ca15344ae500f801a002c0048b2d122e1d447ed860f0f0a33dc06780cb1ffb25244a0834d13450f960148027001a002c00480f3020603d448f89410aea050c1f281469fb73ff44ac800d0016002459689170efe254439c890b181e2f0c396893b126a00b400e802b0cc225a47ed88b7062623cc5a08cf70a62035c20c8411201e1e3c3d98799840e1e62807c00d0012002c396802d005619844b48ffd12b22cb448b877f12a21ce44858bc30a62105c480876912fa241c1d28909162a0d0c114822d047625144b686ab1f093f6e3b48fda9ffb003400580090ed23ff2806c2990d893f1e0798b2d0052009c0a18fc706c1402e1149009874a0d0a803c669119940163758ee0a0070c9c800c6470a713ffe0df861a9ffb3f8c4be4ffb801a002c0048b2d1ff31cd448b4ff788ba25b27fac20519c13f960d781a906fd3f1607981b302813efe006800b001216bc2da88b30b8e259279cc1c3177f30041ec4b2d977e252459689a29b3f3f144be4b2d8e862cb2650c67b0d021bd41244b2d8e821de45968fbf12b21cb46cf8969177e2524189894d069e25441cc800d001600241a988b906aa) (ReplayFast.packedGroup 6 0x340058009122e094c4a08029004e1ce44858909122a2f0c58a87a1039a3d966828142839b0f9c4a8800d001600240d98ca9039a22da654c3991951396e16f80950dfa0a7a0e6c253128207340d98c3112b20f9c4a8811d00d200247c783d9068a0d0c81483db071e040c0828def1fa23d941f3811d00d200241e482dd1cb60e027e8c11d127624d40358069001a002c00e80090b5a05ac1be8381077e025414f84d916863b6411d88cc9f1f04740348009072e3d961be8e5b8b5a05aa682c54707ce254408e800d001600240798115034a0d140d5839918f70df445b4c318a5e3d920cfc19f02292f1e34b87468fbf3e3c3c542538012002c00687df122e094c64b895884a7094c2da896484a7003400580090fbe245c18f83e7022e0d844a880270056070c39c89091226245458a8c050f422f1c1a183db04520ba413b88b905ee094c4ba812701aa24742d788b31a1a171c3b4897c978f0024005800d0fbe245c1f389510e72244c3d181c3074a25f4686861b186224742d788b30b86247c28d8bc70ace1da44aa850f003530c6006800b00121f7c64b891690c3172c77b47df801200340058d05123e1f7c2b989551fa21de44b28e5b12b203541f3895103862544006800b00121ddc39f874300363fcc45c82f718f60f6c60288608fbf0f9c4a8877912ca0024006800b1a0a247c72d89591fa23ab41c8838f0ece25f43bb801b01aa070c3ef80f301f203d461886150b82171c2ae8523116530c61f38951127624d400e88c71186233c6938833107e2edc3d08327068630c41ed81dd05de3b627e8c3e71fa225423efc77912ca0024006800b1a0a247c72d895901aa0f9c4a881c302421f7c58a83451fa30e947e84d0587ce25443bc896503860034005800901fa3fec48e85af1166170c6824ffb81fa0f9c4a881c301aa04847fbc7e11fd32f0c64e4fdb871e3e7a76dc5ad1fc10f9e1f3877b12f13ace06a8eda9be3110c6f84949868e2c5446143e7823a00a401583e7067625226cfc2490d090f9e6cf83e7001a002c00488b91fb625a4016802b1d653f6e1b382050e6e242c6078ff5064e0c8c0bc83cd12760074159839310a61edc366877f12e93f261d88fc181f20d127dfccf90a9d0f9e3b6897d001a002c00483e711d60024005800d192e3f8c48e4ea7872619de3ca885087cf1cdc1ab87810052009c4848913162a1e8c75381410366072c1f38676986b2d5c2a64677801a002c004877f003625946cf811d00d601a4013806d005609dc140822906860e5c1be837b02d60b6c14f8095049a12d434c86f90cee255428c8c3509f93a9e48987a312122c541ab878112ca367c399811d00d600b4013800d0016002401580f3068a0d1c1cb822906fa0dec13e8277034a0b4c1838115053e025400d8ea7036604c430d84ff0a1e240422c84989d4f0024034811d06fa06940b585230052009c0a58575187e1cc431c86ae9cb715a471ac51b178d367e3b68d9e9c0b2dfc2274ce3889619a2596c1050a9918a658a83468c47252408e802900560cea282c23516450f9616c830a83a30e74753411d801a002c0048ffb121624245e18b150c4638d41a280f30a0a246c0e8891f0eda25f41f2811d0b6a403c4ac88eb023214ca08ec00d001600247fd8909162a38d41a286230a0a246c079872f03a2247c2b1876d12fa0f940c684390c520d0c5db891112c63f6c00d89651862381408b811d1f821b5c4b6845d1cb625521f2c623001a002c0048ffb12122c5471a834501e61cbc0e8891f0aba244c3d18bb71fb6006c5968941201e15d44b289551862143c67183e498631b746184b2d801a002c00485051236045c3c08623001a002c0048b2d1ff6242458a8e35068a03cc39781d1123e15742b189130f463f6c00d89651f821b5c4b6845d12aa16442878fbf0c313f06006800b00122cb47fd8909162a38d41a280f30c461cbc0e8891f0ac610e42ae8bb712222ca43ad8fbf0cd23fdc2c843e58c46003400580091ff6242458a8e35068a03cc39781d1123e15744888d8f07ca3f6c00d893b126a25040838e51201e15d43ee896512aa1ed42878def0e3d0746314800b001a0024282891b1ff6242458a8e35068a03cc1a18bb71fb6006c08280fd0eda25f44d181d11c0b2504005800d0012246c49d89350052009c0d98f21028208c41ab894493471b742ed875a83a3002c00680090a0a246c59689171ff6242458a8e35068a03f44a0876d12fa03cc48987a3134625646bd8e05120207444b285cd0c290746014802703a2160c0a14e058e5a00b401584171f91268e006800b00123fec48987a31fb6006c3978bc70b6a15f470246299ff6242c5e1862902ee05e47e089a29c0b38144b249a38a662562314c00b001a0024282891b1ff6242458a8e35068a03cc1a18623122630144858c0f0e5e18a47e089591fd20c944a489a306960d3445c88eb046a25b407e891f0ac6049c22e804312a93fa606b80d31ff93f06006800b00123fec48987a31fb6006c3978bc70b6a16bc4b288b30c2a186c2e1850f123e159c4804629801a002c0048ffb12261e8c4858bc31fb6006c39781750a6624745e385b50b5e259445981bf128215f42b5901912a914167fd8e35122a1e844858bc31f8225942da89590c5240a42824fc787b605dc1eb46299ff63f044b285b512b2))) (q (q (ReplayFast.packedGroup 6 0x25740e68965122e1ce44848c610a9a2efe2e185af11651eae0e683e7001200340058095116e094c4a0811d00d200a401380f3028207540ce837c887707344b2800d0016002448b83e712a21ce448a87a112122c541298941063e01a40148027068a03cc3d5843b049e0d7c0a0894d836607540d08807833a31223d5c39103822efa21dc06d12ba0f9c4a881cd12ca1ce44848b15068a040c1a1852f1d42244c3d18c61127624d4006800b003a00243d5838f0b5e22cc2e18e830a962c943d9843f08762bfc11b878e8f5701b44ae83e712a207344b2873912122c541a281031d4224543d0891112c6242c6078253127624d419287ab07ad0256036895d039a2594129894107ce254449d8935001a002c0048399070a025448e88070afe15f448b89550e722efc4858911121224540e081bb181e258c58a87a106460c941a1834507ae02ac12887ab9bde036c3e687d30f761eac43ec0451e05025604a88079fe60f9c4a88385073201b44ae8253128200a40138739177e24240d98b151ec90256782876707ce25441c2890b181e0c8c036895d0732242458a834303ba08a4750852d122a1e8463081cd12ca14bc49d8935004e0034005801d001200ac48b858907ae0ba41548def04a23b144a285cb04f6152c34c844b119901b6129894107ce2544006800b001230c42bb89170e7224543d0806d129a0e641c2874b195225f40d98f0a80db094c4a081cd012a38d4034806d100e05942df480787ce25441298941039a02540868e3512b200340058009186215dc48b89650e72242c607852d122a1e8448987a312122c544888963178615d44aa81890a8e0c7c01480271cb60e5c0d08345068605041af824f1d86201c1c7887c9cb704741be4c3187ce094c4a081cd012a04340478951023a01ac0348029004e00340058009028606cc7de81a1033a158421c8c3112fa1d9436a8e5b195222dc1c18f05053e244437b8b29200d396e618897d00120034005885d17fe396a782c00d0016002472dc7671ff131261f38951023a00340058009195231ea618c3e704a625040e68095021a0024006800b00d2009c01481431f7a30c24bac56b1e0902561298941001a002c00480951c6a247204ac3e712a202544be83a5039a094c4a0811d001a002c00487491166241c2918c490aee1cc47e9863906b6233445c8b510dae1ddc4ba4c4987ce254404a897d074a07344b2806903aa151c1298941063e00a4013800d0016002448b8ec319ee1ce406b890b1222242448989151786258c58a87a30f420d141a1880701e60e3c0a181411fc215d41af83d512aa093c30a85d310f90256004800d001631242fb88b30bfe02540348e2f023a1d3445b862b12e131261f381cd00d207547e88e5b18923fce3b3897898930f9c4a88391071e094c4a08e3512b2151c0e68965063e00a4013800d0016002401587331fc21ce417483d512122c541a2834301e608a40a181410aea0d7c4aa824f04f63fcc459852318913fee74380449fe71ce448987a31222258c4858bc31d8618542e4887c989303cc39c8909162a37bc48987a312222ca408e893b126a0034005801d00121cc42b18673087211a446684d90ed208ec3348ec5003606646244e358ad638d27f0c7330a8e07344b2825312820f9c4a8831f0052009c39c890b1222242448989151786258c58a87a30f420d141a183db01e606ec0a181410aea0d7c4aa824f1d8621f649d8935003a041c3ec87dd164a1eac43e85091d06104c76080450f1611e411d84e308a13f461f381cd00d2075472d8f0a9f97138c3344f0b839a094c4a083e70052009c006800b00123c2c1a280f3028615dc48b8739122a1e844034f0b92a200340058009107e211442e891507ae3fe44a8800d001600242bb876f1fa6006c1ad8fca900f07344b283e712a20f640dd83d70a8e094c4a0831f0052009c006800b001203cc0a181410aee15d42b5835f122e25544ac824f0e723b0c4858909020e303c58a87d906460d0c40382a903ba35f41054edb8e02405272dc3e712a20474035800d001600241cb8399116e0dec72d8764839b0024006800b039a247c3b5897d1db617947f04edb87ce25443b5897d074a094c4a08009001a002c0e6891f0ae21de448b873712122c541a280f3186315742918fe08ff7203c11f41f785ca0f220e6c1cd03ee1dc44be462b85320efc1c141f7801a002c0048eda839b30c44ac860f04a625041f38951001a002c0048917039a160c4aa873b1216242448a8c0f162a1e842968ea10c560e846f783db038e1fe43fd87a903ed3a861d18105068918ae1f3800d0016002448b8253128207342c1873b12123184488896312aa0c7c49d89350052009c75087a715fe10fc2a5854f09ba03cc23e8045049e0d7c31581409d430f9c4a88c3112b200340058009122e094c4a081cd0b061cec4858c0f0a5a2424630891112c6255449d8935003a07dc3d287a90f7610fc2a5854f09ba040c23b841308121ecc3c5838f03f60c8a296c3911d4107de39d890b178624ec00e81f7071e3c2a0fbc73b121624446078963064a0c8c067893b126a00747e8878b03ee07ec022852c9fa3102429847df926a007419f81dd0fbd3c2e59284130a61176e2ed843f0a9514b6592902b1e150736618800d0012151c0e685ad0a593e3e0d98142839b) (ReplayFast.packedGroup 6 0x1bec8064807871e081c19547ff88861f7e2e1854a8c4717e42ae45db9bfa126221dc2f1040609521f3c40b0c990c2627f849a84a7175c2a641cd8386048208ec5c30a99025627d86c280db1bf42fd876480d70f5c3d088a880d3237438f402b859600aa016c1dd064500ae16183d68053186c26e8512804f186c00ec71707b9003641e800b978614c2004c6230012094c4a08027005201b44ae83e712a202544be83a500160d140798143036607344b285cd10c62512005c00900d601b44ae81cd12ca02544be85cd07ce094c4a080690052009c421883f104e21742a680f3005a050a004c06d12ba07344b2809512fa17341f38951074a094c4a0893b126a00a4013801d00560c2439c89790afe161c4ac8955001220f4421883f1786303c41387a310ba24b4814854d0bb63a0c624875b01e60414592814115fe06cc62e400987ce0734034802b0052094c4a0802712a202544be83a5068a03cc0a081d5033a01ac08e800d001600243a58c7a861301ac1f38951012a25f41d281cd04a625040348029004e242448a8b150f420d140798141005b06cc40381d4805701b44ae81cd12ca02544be85cd07ce25441d2831f001a002c00483090056245c1af873912122edc58a8c610eb60d0c36a854b0876241c21c86670fbe25b4139894c80570c24036895d039a259404a897d0b9a0f9c4a883a504a62504016800d00160024015857f0b0e0d6c3a2895912aa22e43ff8343046a25b463e8969082e081443086d50eb624b44b8c8d50c99218633e863912e11ffe421883f104e24b464c854b0eb625b421c86d50d050c26036895d039a259404a897d0b9a0f9c4a883a504a62504006800b001208a41a18843107e2114413892d122a1d6c39c86d512f2152c483835b0e8a10e4637824a80d70f9c4a8809512fa0e9412989410052009c006800b0012218404781ab03420504035822904920d0c1ad88451c1a245a035c8610342094c4a08027005206ac0a0808f07ce25440e6806d12ba02544be83a512ca1734035800d001600243ff830906b609cc48b873912122edc58a8c610eb60d0c2a586d50cce10e4483896d129b18e433f47ff90c206841298941004e00a40d581430ffe0502430c3e7039a01b404a8253128201a401480270012075408a83c90286050416b82e10fff1f7c3a1843b92aa0f9c4a8809512fa0e9403681cd08751f7e036895d039a259404a897d0b9a0f9c4a883a504a6250418f8027001a002c004802b0b0e245c1af873904f6242434c8bb7162a318446687ab8eb60d0c333854a887710ec2c4415785ee3d0204ac76700120034005806d12ba07344b28253128200a401389170e72244c3d187ab012a24740ab814303662efc30a415780120034005891700da257439c8909162a341204ac009001a002c04a83e712a207344b2891700da257439c8909162a24543d087ab128a1ffc630890b181e2f0c49d8935003a14b443083470a9a153c0ab8f010a66033c29887df08263f6c191486180da2574004800d0016025445b81cd12ca245c39c8909162a24543d087ab128a244c3d18253128200a401380f3067e050c4309020928b0734129894107ce01a40148027068a03cc4a681428fff094c4a083e712a200a401383a11bde3e441ed80f31f1d1eae036895d039a2594006800b0012245c1f389510e72244c3d1890918c22c541298941063e1eac4ac87ff049e0d7c4a28d6f074208c41a14d6f87ce2544036895d039a259439c890b181e1ebc2968909162a3a8448987a317860024006800b012a22dc49d8935003a2bfc7628b25045a40ac1a1834710c2184a4a2c029004e172c6d78fc50a991ffe03681cd0f561624006800b0012245c1f389510e72242458a87ff07420d0c3b4901e8fff25141f3895100da25740e68965001a002c00489170e72242c60787ab12b214b42c48909162a3a8448a87a1012a22dc08e806b004e00ac3ff83450686040c1148c491ade08ec4b6869904f61da4490830d077e0dea6b7c7391212318449d8935003a3b142e5854b1f6e32fe2228cbf047d31261c7832318630aa41eb47ff80da07343d5858908de0f9c4a8895d12ca00340058009122e1ce44858c0f12b214b44848b151d42244c3d18c61012a22dc49d893502ae040c19f88610a9610e461888cd08962bfc3cb87ed10d6054c006800b0012245c39c890b121231842a58449089621a45e187510ffe165c6b785309863259401680270d32126c27f861290fb09143414861872e1ce44888b29023a01ac006800b001217042e18549116619b44b687651db61c0c37b8165053e0e0a0abc3e712a201b44ae81cd12ca1ce44858c0f0a5a242458a8ea1122a31845e1893b126a00741a3854d0a9e170c78085cb0fda1efc0ab8b7f0ff614c41f68b05089d1fee06787b88f570f9c4a8806d12ba07344b2800d0016002448b873912122c547508c6104a6250449d89350afa255421d83a10f5621840008103068e15342a785cb08861fec3df48618e7224543d089130f4624444b1890b181e24ec49a88610f4e21f457f48618a5e24ec49a87cf189221846dc8c30989307041e880db064930c63e7852f12760034005801d001230c406d8325071e2c942d785091166170c30c4c3180b60e441ee8e0105f51eae18f83e7049e0d7c21d83970f560024006800b00da)) (q (ReplayFast.packedGroup 6 0x18e031860d850a27bc688865880c7018c200c8a313fd02fe198873080c7355c84889e308de0a144f7873300c61a3434389fb017e27dc2008a03012e18342c44401850a27bc688808500ca021c03386f70d8a1b0c4b081e5053a0c4c2008c3e817f0a144f78d110cc1018e14289ef1a2219846ab89eb2122278c4f984431b5227ec287828513de1ccc23786b7043a1cd4488896308fa07d404380850106273c39a89130f46242c6078733064e355c4f580bf0b5e186c031811f138d36a684889e313e6110c14289ef0d3e272c39e82351b5142462a3888697d3010c5f48d20a11f005c0b44063850a27bc6ab8d110cb21984352826d0b12018a846c0f31b81422e10e834b066942261ad8746a10f0c6c3985085855e0aac12a4cb5996a271a0f6c1ed0491420e12481ed0e6142060f1824897b308a45ec507f83ca088a33bc6770729305e60b8498a0fb111c3344fe387723f8a83dc0c7067941e6074833a974b148c5d250778f6e1fd283ac3510afa03a470842fb87b20f7416282faa0e71db41e14fd383ba192a374cfd30dd141c628386dd1b2541be2648ea6a0db005c076506b908e1d6a834c04303860bdc2878619118e232440b88851b1e096c74d864719ad419e20c8d7aa0cb0ab415983dca0c7131c30d506185560bea77bc5d11ded417e3d38046a0bb078c111505b8d9e328a82cc2350cd6239c4229008a0af0a0413f81e3044d41561fd8468a0a7149c39842858c8a0a12828c6df0e3d413e1668afe8a6f101c29b406381460284031814b029202cc0784e3585de38d2826c0d9038e064477c504b8cb2198413686b696732ce44405049879207ac1c150478a521cc22f0c79711821782775c4e71dd5411610b833a984b010c6125043880e1962820c061118140fe26e84e70e3140f617b83dca0770fdc39850398d0a19ec13386b8a06f0e945a54401880212e4295889aa06b2c545a55033882e2eba688cd11050940c60dc8614a05b0ffc234501f87fe11b280cc2ad07ad4056114827a96b72d6c32650138a62277a807ceaf1641401e0b383809f53093413b4f6182ea3d8428948999132144a5d6cbad0c913c2663087de9beb18242ae4d9d87f210d26adc50f082e1c647d4864899b70fe4219497f981622b2129cde30491029e62f867c812f25fc04b89f3050a1cf44858bc304a603cc05080a301fa271c0a180c70d0e27ec05389db0c1a14cc4ef4b91875e1b7c3ad497f812e27cc6ad828504a61ce44858bc30cb2101c07980a3014224e44ef8535018e050c66d49398b5e02fa129c0850106021c39a890918c2094c6e089e70b5a27aa306c0bf0b5637d44f540a7814e0a122ebc149029602cc08a40a7812e27cc05380a10d162e442508d5913bd025e4bf80a70142025c49c85d70e6a242c488890917862ca45db8c61050a401c4ed8d9d13be15342a584390892112c306849f080e1a9434e8535139627ec77c86d70eb6065c784500798c232626cec6650a8e367434e842d13f6183436b8b108baf17344f58083010a021c2eb85ad13cd3ff63a489e69ff3127c7d984a09fe711b41ff83fb0d853f8e05280a307d13f860c38c831fb7005c0774fd38f2e23da7e8c6ff0ec93f3e14c837b05ca1b127e2c35306aa01327c9c2f70e6e2ea438d4f8f8c6e19827c3c3131f753dbe0be816a9ecb091433e4f0b99de2e54782c1ad02213c0e01280230c9d3c061a186d518e13b6e06b8f55187730ec2994e9f938e0044009800f11d53a1628689509cb72cd45594e37891e320a3a2c27b0e8a09da71ac2f5197538961f6854a801300247b74e1980123e1a706c0091d3d022e004808a9c03002470c40898012022201dc00900750236004808c807b002401e4dfd8012389201fc009007d267e004899e9b73002471b4c85801232122dbc0090b6d2d260048b489677002459d4075801201d20b6c72f02da16a26bcc18106fd34167e7853298bb0024397803b007e317400d85b51232341448b873512261e8c6bc891f0ac62df42e08ceb120135e60048d05122e317400d85b512321cd448987a31212318404685bb0a2e16bc459803b007e00e42e18ceb0c2a24040d98bbf1ade33b44754d6f8afa050a682cc6f1a0a247a637c0090e5e31ba682c0090b7a02242da85bb0ef6075448d8919011a317428b85af1166006c01d803f0072170c6828901177e15ec24f86ad11720bdc0a188eb0386185446787a11e620e943b3890e9a0b00242d788b30b6a24642e18c5d00361cb401e803f0a1e33ac46388c918c6363c64c88cd0d021a1434b86d50e3e22e417b877b123531ee26784b898df15a47124c5d8b5e22cc3b48749121d2efe0c385bf0a86150424c4b1985720a724b6c00912d925663b6890f12b22c643b6890f0ef6245c1898337018e1d2445985af163733dc48e4b198eda243c1a683df0e9622dc0048313161e022444d8b19030205ac1bd8b4905720cea58cc1871fc603ba4bec4dd1f2525e631c86f70d0925b636a86d7133e23324b4c74d116d259619b833b06a6088a4aec5cd1af125663a588b692ab17741d4875a92a3173430949458832104458c467f8c721bac33f4935927624d44a08944929b153c271854c926b192c4998934928b3a1457f8255055a2c924a0c2331d9219aa07dc0fb0a9a0644090493b840624d60fc8b1a90c703f409048618c72) (ReplayFast.packedGroup 6 0x5040be862f03a943ee18b8315121d0a7636386c303e20a727b3d02b1ecd3efe7df87348e4f1c9c15e50f98a5214ac46650f787ae305660a8322a1eb15a46c050f3882e39d470650f199623d1a798c2f71e6143be10783349cd319f47348680a1db013424c4297852e0042875c69908cd43a65bd8ca6a1cf1d2c52f50e58e5e084c19d50e38d0a19f43458466a1ab146c86a8a5f0a3a1d3455650e18e962aea86fc72f0a7a0cea86ec381034e05aa86dc68b0145436639586c4a1ab146c28e8aad21aa435e3a48abaa1ab146c86a85210a3e247c28e872b156a1b144e386fd190d435628d85210a3e435448f4d39866a34e419d50d585362ad280cc2b3203130c61578c30a1a708b48044fc582d601d40d3828f06f5018e0318fc48013018c004401180c60042007c063001d004e03180129c77018c71d45b780c616da5b8c06316e10136031804c809f018c0274b6b80c62daa03ac06300e943461c0837b034e2cc2867c323064e19340bc84c90f654336103864b05660c8a865c063010e003c0098011007e1a0a864c6350c6e245a77dc06300263bea43dc0630bf617f443d50c78f5e2c92642c0631909431657883a51501430e5bb8ccca18308d456650bf8a4e044285ec0630d2a126c24b8587009942ee2ac85630aea04425a4c06316913bf603180131df942e62e08ceaa16f13d485ac5230b522e94859c1811a6542c6857855d0a36149c07750af81660442856c3bf06f60b7c3b24e07835e381a426c235040a193446888db16ee2c5440e88390cd619b41a1834712820954191832709ca065c15583cf02f21eec42650ab8e5a1a0459790a985c609221c5c38b0a9d211e3ad88470cd541ae36b906b184d429e563874915e54296582866aa1471b2436182df05393b3e17a8ecea143018c008800f002622da84dc6c321361b1a84fcb89213b0e646b8509b8c820b7414e509991ca209c2e68c98a12b196433184a10c6e012c110509189e20fec25c47b9803212cc14f414f964a1e2c066814f0f712e1634c8b8491e70c6c18c88f2a11b1c0c3b24d33834a34ca82ac6870cf9406e20b8476a0271a2c33e4fe382be0e027dbc4590ab13e665c48d709f2f141c38c4f95846a08ec104450b8a16105423b4f6d9946406c3dd4f218096163276bc10f011109c6031827100993a361158a3e9c9706ec7a34e3d848609f2716c56f0ab1386626884ba9c1b170c3094db994ca08145124d8783560f0a6abc5a9030205a2699c0bb02d1344620b8d86996b018c0078e18991b13a4266851698e703540e641d783aa075c0c1804b028d307e4228d7097f7110c20b850f17e70e2c64c4b4581fa03540e18b4b198a048258ccb451695280e23689ff893a127c269843493f7012c140470785c6021e03180868e0b1c14049870693ef3964725493b804624ea4a2c023128927ce01b8fb693df026c79049bb8e5a26ea4f5c51f1c79278e4b58e8c93bf13ec71449db8e5636e24bec09f12f9275e01b8f94939718f471649c78c822fea44dc2db1dad222627890548cbf079458c460d81763e62200c6391f2d0a160318011001e004c46640a580c6004400780131235028e63980a180c6003c0098011133d025e0318c1e810f004470640639112018a042c2210cc1020e09080658fd222a2031c40100c6276c14289ef012e272c35280650c1a277a032c9d7012e272c14289ef00c6276c3528087010a020c03289cf1a2202940508739121624245e18b15014607d4140865f06ae101c65689c68147303c0438085010601944e7806313b60294051889b064e271c06383571bca352c1f4489b981e021c042808300ca34844e7460d80c6276c14289ef1a2230b204bc097050a27bc6888f6d0cb111ae2e5854a812f275c3b6828513de018c4ed869d13f61a2c30689f280cb22244eb877b050a27bc03189db13fe025c34e89fb08d6278c4f586d51112275c04b89ff050a27bc03189db0e7a242444d868b13e627dc68886c5162a1a944e5823500ca0d3465a4065850a27bc04280651fc60a740f7806693d7025c4ff828513de018c4ed868b13e61a9428289ca91370a144f7806313b61a2c34e86a5139627fc4f989fb0c1b280c19cc6d70a09025e4ff888913ae018c4ed828513de355c84889e31a66280c04b860d085a108c4ef89eb0b1a323444d834d0e72085c5f983389a6722246994f6d880e42524f5c9ff13c622244eb8d5713d6028c05080970e721634484834d01be3184846814092730eb41a148a3818e0cda444c8891272277a444c889050a27bc6888659114635644ff4889914627fc14289ef00c6276c68886a50d3a1a2c39e89cb13f627cc485891105ee08d45e1881904aa07d43308407085a404a19cc28513de344432f8f6d0671019e10b833480c7019c03184070eee42544ff40679272019a443c443111211da0b6c3190e61019e4fb8083010a021c6ab89eb00c6101c4fd850f110e280c4ef806708de10c41fa909913ce0fdc00c8d1100ca1b2414e873106f205b284cc5c71cea184a443c40113f6355c4f589f7213227cc2878063080e1cd4488896308ee110c443509980c611bc688808500ca021c03386f715fa1b0c36284310972147484c8b42997b06ec65e509983de226c18d829c984330844a850978a361cc284ac9390e722bdc4ef509381920c9a6d4c04304b5))))) (q (q (q (ReplayFast.packedGroup 6 0x47941fc83f50ec6135c21b86ad0a5247445a4877b0792485c7098730a3a314a490991d098833104046520d89ae1d8c90c86510cae483290dc31b0632241a90cc4d70b5e10d2709c3131c25485e16e82d7057948565528c9714351d8e29f876323c216bc8f851e187f20fd429486c9232e2bf41bb85a9035e4782909c3bf0bf6004a908c2930d9147468e885a8a41f35ec55551eb89fa004a3b1c5af0ec5479e1e491e5835e47928f1c73106360c646fe51db95c247567868a369c270c641124c7f8e5a19048f54af78bee384a3b1c53f18fe320c3288483091a1a2c34e87630b5a2bda6f8d19705261b1436484b50e192bde63f840715ee1cbc29585a10b3e16646f89197138e1b0c046870c9be31c1427e8b4907021e1416e828f076e2ffc77d4af7a3de465c71b8af7096a1b241bb85a895ef465c38691d50d891d8e63f8c830d3a1a9432b853f23e20efc1dc830f16920a4c15e45ab86e60af229fc4d723b6194432b91e7232e1d8c8f1853f15ee1a2435186a11e9a014428e85ab0a860f2c0d581a1078e481c0a1822b14c628945378a5b14ce297c50482350b9a37c28f1d1d913be06bc0094af78ec6479c8ed8651232e2bdc28e859f19061b0c345869d23c61c3257bd20f0b562bda907c76323fb101c8fb8d7b238938de2cd86c309f61c3229fc53f1c6d2bde3b191e723b619448cb85af0ca2101c64186a50796481c8fe4763a3ce476c328865709ae1d8c8ec8af7241b16bc7a6520b90b23cc23b1c59b0ec61b0a57bc5ad15ed482648e8d7b122d47e619a833d062e03ba57bd1e723b216bc57b51d98a52476257bd1e723b619446418e3709221a2c352869d24122bda5ffcd7b12392bde8cb876d072e101c1af83c31b0e06840a48bff10ba2bdc52e8a2b154e29cc79d8a4495ef2ffc42e918715ee1ce453691f9147548261cb92090b3e1d7c36152098e62181c18b88cd122e3c3445c52078e62181c18b8088a3b3005c25b91d8a40b2a1c54f8ceb154d480e56a8aab14ae2a147ee8a20a3cf479c8d05201835e17d404b801305ca1a128f3c76123cd47ce18a83171bf9479e8f980170a52479a8ffc1870675478e04891e2a3e716bc8ed86570ca247ca8fed1c5045647ee6bd8a5ca3f32a0c79d8a54a3ef29748fac74b155547ce26b8f4d23e3101c8f7caeb23db35ec55251e189f6004a8edd1e123b6166c84d81af0b5e135c63f8d9d13be004a8edc5af23b547ae062808897ff20fc5ff873714762cd457251e98b9a2ad28f0c5af23c1468e00980112345479e1fa91d8a3cb02440d387b10b5147866458c7f002e14a48eb91e10b51478e04983caa3c31d848d051df954235ec56e51dd91b22d3445389110e6a14c455451db98fe14a4645801723b316a48ebc181034e05a28eac373187d474e35386950e19426e1728e3f213547461ba8730a39f1cdc57951cd95c21b5c5744403862e100a8e5c5630ab215dc30651c98e1602828e3c4cf07ea10c28e2ca6d23871d2c5794e5b9cb628b28e0c7e7127d46fe52f8ced141146f61158a6ea377024c1e151b98f620fd404651b79b7228fa8daca6523671d2c56f51b187e6119a8d7c351066d46b634b8d9ea357003c00d51a98a5a3a3a8d3c5290a5602328d2c0132347003c48351a1a3262bb28c8c0b52321467e294852b0115467624684d3086d466e17b8a7aa3330efc1e08010a32f0b948cac2dd0d89464e3a58a68a32305fc0b44c2995762b9c6148a98a31f2ebc56c518d828e05240c180f0a3173b4452a5189959a299c53e8a4f1e4a28628c3ca6b1502294c5688ed114392d565aa8534a18343045185185845629a28c1c48f090615628c0ca5122ff081451b517d869a3eea8bdcbaf15bd45e61a990eea2ef0d4c19a5169a2d22ac28bacacd0b9a2aca8b9caf1156e1734568517195c6110c54a516f95721734569516d86060af28b5c63d0e6145a62e68acaa2cf0cd419d835101dd25b64b686d7080223328b2cb050685458e03a84af0d85458617083c8a2bf069405d8114a2bb052c70d8050a2b708741a5833ca2b31cac318855f0aba13dc81651578bde17ac890c01122414556183869304fd454e189833aa2a343ec19d514f883e126c26684049c7b083c71e514d8e620c5418b803ea29718c433d86850d1a09228a4c527021e158a8a3c6390dee308a8a2c6310d1a34b26bfc4071afd450e17b9138a087258c8218476a28303a46268c84a27f15642ae8465021a32d289ec1c103863fea89dc0e912e9392e72583daa273364466b51378c621a3433e510588ba441289acc8b093544c63009130a26733bc5ca86010bfe32d2898c5ff010d436e31890daa25f018447786d2a25b05941424fb78ace3eda17dc82d05f503b62a289b301d943fe009845f21fd44ae231803ea253004c48351278aa6242a892cb7f0f65448e231868497d72fac2995121801e004c487511f89f606bc172801085e330c4178825a9dcb06f4772511d819624ea88dc5270a4a243a88cc6fb0df232d288bc6f30dea32d2404c8090f65445625b90a2a227118c232800f007d4446009800f0022247a887c3891e8d44363dd87a5009130066008f30a21709fc13e82bb0619442637e8764a20f18f431d803a980f010c39e8c070245441634c8682a2071c043818cb4a20301442c48146a1ff38ec2928562a1fb11642b0462f828e) (q (ReplayFast.packedGroup 6 0x16bc0068c8b09ae10d429485990b5205945a48437233a3dd429f86ab0e4647ac709400d801a1d9c94c400d8906003421183f307ea14a41f580170b5e166429f84070b6616b42d4814d02d202440479299216a1db496b87650daa1c249728b1f050636544bb89fd15ca2a5c55c8ad31966110c2878d1b0716172c5ab4d95a3f64a1c39a890b122621243d1839906e236546bd83d5153e4b8c30d52d7880e4b5c8f752998906003400b85b307ea14a42cc85a902d2024432892990b5e120c006865700320fd45a480170b6614a42cc85a902d2023c6ff865705421c9a94cd295234149761d68fae8f63014492e448389061d9c24192dd0cae194429f8b490eda4b8435292990f62484294cc53f16924ba42cc92cb0b464a62974c72f0b420df294cc48325c2108c96e85990a7e16a40b3929906321d9404692e781161c22972caef1af62a9a6cac7351af624446ca92e3953e143c54352e18ca216bc2cc84d7080e471c21885290b52060403a92dfa42247ba241d2dd0cae19442d7859909ae120c3508f4d238e14a41f985a9030201d490885ad23964aca95dd1cd15d91236189928489074b7432b86510b5e166426b853f169216cc2d6878525764b8c241848d25aa1c149708423080e1e6c96f52e3a38e10c428c92110a520fcc38285a909fa059400952e189fa167c2d192caa5bf2ffc0b292c501112ffe77d801117fd4b7632b85af0b32135c34e91c7086214a41f985a90302059403a87250e4647ac39352db846a28aa96cd15306260ae41bd52d78dda2bf296ad21105264b4e2d1837ea3d70a2c8f552cf807e00ec2b052cb8b524b141be831b23714b263448695086d4a4e34d86a7086d166604a859d0b36166426b853f25964a4c2fb85f50bf216bc967848f09061a8434a855f1b3a4b2465a52cf8b5e4a4c2fc85f50bee0254965859d0b36135c29f843708621944344801325934a549648b48a52702543b39292a59b143c17b8d9511914a4e96580950b3a135c29f8407169216b42d792931c3a00641fc92cd086e1ab434a8e37259e0a843bd830f25a30af40fa8ad9163a2a92967cb0f23032b64552918116394b3696580950d121a842d68b4925260fe470e8e3725654a4e2ce853f25264b141be831b1c014b2e04a84d70d361a9c2d784369453296c5148a91250629c2964cb612341482616f82db0d0947c60dd8afe812b16bc8f8920907f2166c58f80952486004c2fe85af258e47f281ad035113d4b1e1498b48a41316742cc853f080e4a4c90c8b490b5e4a64962831b24114b1618c828f07054b0e8d686b2a58317d42fc8012a57f13ec38552bd95b22a4c51b8a51154a3acc50d52bba4de01d23b1c76314c94ae6522820514554ade4898c05256b29445528a7f159e31cc50d4e138e4e384c1bd526f851649ba951c28b25460af2608cc111a5d4ace5708aed15262ad456791cd2563426462c52af99fe28ca8e9c70d23a61a245ac4dd38632374a94fc319253d4ab6466850511714aae0b28382a55313dc27d8684a54f0c64950484d9402270456f8a3d109a295a7dccae7147a2a6455d8a851f722882952caeb14a22b648bf8bd6a547098417352a18116023404491c8810703f4041529f85360e0a94ec31322f94a6e1d28a7ea5331944398413f867604fc19a529783d61a1294ac6c324861c32949c00d243138760498e1ca5231b5c82c400d8b5e0032947ca6f15ce2bc451e893d15094a3667f8a22801b00343508c82a51733ac54947b18b361d943d886ff0d7e0c3c15e5289873229f2942c33b066a0d54077400d801a47142d784072509003690c85af19061a9434584070eda4a245368ae514762aa4541800d25054a263b685af23f635ec5518a2b24923c32943cd7b14e54a166bd91f6a50708d46cb52818c52227a78dd23b14d23c6c51b527f89ee11a293ec73517423a6a93dc0bb007549e65c78902a4ef08ac5314bdd8a462f7293aca67073e29f28b7d16f15e549ce3a58a5c9b4f05f46d35271851a49be17f82bc812b12d404a526d94c6173452f4eb79d6e2a02935d0a124d31d2c890526796ee3162932cab319da2862719ce331569498e5318a7907320dc2930c71f055a1c625aacb55153d40f653e903d146932ce54b8ad315ca2ae4577850f088632cc337525f972e251a92ec35f0281496e52f8a750732396a92ccaa3153632645434d3f954634fc51552579cb227a292ad25514da2ae45418a1f07320dc45a5883f109549568fd8735121621241b88d7b2491494e5d786490d9e20264048208a4a30e64540519ba33628ca4cfc0a11396267a927c23d249b040c4f9524b816600ea924c39914e5491e1cc8a7519da282a922c365066d490e36182df0d9149063a58a64a47f48ec36b923d8e9629aa91dc74b14cd38fe37f8e3ea47308340f952379ade051c1ab81d4a46b023c38652338dfe48c614686c4a45f058c044522d8e060914342522b84320cd2914c33704da0cea913c31522d51ec627a87b0a44b0e9452c52238e9629b2910c55f016637f290fc641052e1b12909c64105221b228f2c15b02c6479403a520da36e19328f2cea9011126ae224854a833f052c4d5819f028d478626b8432a3a3003c0b44763873229ea29fc53f0ec6483429483f507f247848f292130cae47445a49217243b1dec1e452138b5e14fc90691e10a52) (ReplayFast.packedGroup 6 0x3a3a78dc31316921c8c1498f1b0d8d4bbe7d1870f0e6a242c488891318162f0c59487a3185e392492b8f610c264b46370912d89b619a27b0cb490a66185430982a31ec13c6e2d183808e4b1c9424c422f97d2433c35a92d1045e48ec5a48293163e401c46686410632384c7e7912d070108be1178f1b0e96289278dcb4905262c7c80388b90c820c647098fcf0702059477e422f8e6e08bc78d92938efe29ca78dc3a51e190ab648987a31216302c0e190630c361314324422f92261e8c2d6822f013e026c30d89e8845f244459492ed25be242c60585ad08de1c3c11782030c9a104415692ef0b9a17442e987bf16fe11343a98668855b242c605893312222ca496f8c2f122a1e8440c8bc31e3640641569293149508be2d6822ea5df1dfc53c422f88de08bc7d1c74b1f454a4e1cb839f14c60c4c7018b48931718fc4c5422f92222ca497692df1216302c6178bc30b9a17442e99293045e1efa976c2330dc619aa975c09d01324b9611a8258a5c30a4c03a52df806e00d433652d197d2433c56b8a330e6a242458a91ed14ca1dfc9418a7aa3db2d241498b1f200e22fc32083191ba6384c8068381034e0042117cb7f045d433e5f490cf25be16bc51b8ae115b225bc4da89f5063e2a9439a890b1212244c48a8c0b176e1e8c3d085ad0efe2b3c53f874b1eaa4a6c3ad86e10dc647b49688ea4a3db10648f64ea5964a19dc7528afea0ff0ae483f52df946e2b845f48ad912de26d44fa86b508de1cd44888913122a20645948b4d114e1e842d6877f159e29fc2e885d30b5e2a9415687530cd63abc1198ee325a3406449942ad8ba617443ac83a71d5e4a4c3df893304060ab415987a904b6260402352938ba63b8a117c005045e113433651a98382186a867cbe90e1e27d44b78ad914a228dc7fa82050e6e242c6058c0f0c9a16bc2648aa51ef60a8c5a44f7b8da223b43db80d7064d3c6e10287371216302c3268ff5099224445948819128224543d08c0f1e361b847bd83a9203246a27bdc7bb11d243343684f1b840a1cdc4858c0b0c9a10444888b29181e3fd475787af219e3dec193432b81ae0e441954be99e36003496f878125a218cc5f4866124a64a4c8de52df9e362bcc0068a8525a218cc5f4866114de07d492990e914ad4b465768f1b97d2488c00692d10c661984949800d25a218cc3308f1b17d24b5c92987810c66258436286d50e6a24441158b2914ce33fc51252dd8e9628fa96bc5ad0f094b465f49192a19328dc67f8ae09e3700348648f1b0c664b2692986609e372bac5f4869f1e3543262d68be90d3e00348c28633219219822adc5230bca15b42ad52c381ce0cf2956c563090e1572787c7a91e1d43e687c8d8911994a660cc81910249476e0de8cba97d312445f486330cc2494c8649181969218cc6f892d4a19318cc34f8723196725843624be995da2bac8c086370c6a476c8e68cb30b5a16bc3c288670e6a24444848b29176e2fa41cb875b13ea25bc5708acf120e17442e98d7b0cd219ac05483ed16092fa6396837d02ce2fa2659d18123b64734659872d1b2a43228c0c4910cc24604949c21b169149e618d92558a561cc28c0c4910cc2476c35b9181042a2d228c0c66124a6258438290070b5a1e144838961200e14a45849181076e0ed400951db95da476c57550078636401a929c21f1691476e3bf869f24a5460611082bb12c246040b291daa4a72b8494d91d4a3fb14a48fdc4b7080a1b0c27c9294a3d70b8c38651df88aa1012864d0c90c6e18d495651db84960b9c0094b09961202328cec4910cc146064b0837e9df7003c77d500d8de2403281ac8890ac5384e25a86ef0d85367625880129b2b059c1be4cb3872e476a5f4c6350c6e241a5aacb0f07020b7414f48d3846a2fa2393c6350c6e00ea1a7c34f066d124626b800d092216bc9644599a4f23a6a29fc6970d2a1a2438592c2892300342cc853f080e12446eb85af23dd1946294801302ca16a2248c5af23fa16bc5a484d7080e12446458d9d25bd12465a485af001a101c328868b238e4b7a241ca9915aa3d04578438b845a3b12006c38b0ece0e2c3bd85990b5e135c0068437086a14a43569293191616a42d98b490032005c6ce8407090605a4048808f252a0c3c15092d0890716bc26b800d086e10d4294838b0d5a322c5a48d9d080e4844398831323010e2e2d7800d1916135c21a85290b3216a40a68b49054616b42d98019002e10dc248848f1b3a3dd4203838b15ee4b7c6998169011e06743b486b123de2bf458f8283056e0ae43b686d5049e4b94393831f049a09dc1a8848315522a0c55c8a1f14da0e6481a85308907477c97291dd0daa47ec39b92870906244461786491646363c32686cd03ba3dac929838924a91c9e8ef91dd01e2050c3938aa91506295450f88d314d91c9e8fd92870e6a242c48889151786303c6c78b290f422d547b58e99090630bc334866b1af6291450783851a1a22bc1c6802b1f3d120e6bd8aa2871716bc0068c8b09ae10d429485990b5216cc00b8d9d080e0e2c0b4809109064a548f744838b5e003464584d7086a14a42cc85a9002e16cc1c58169011e2d246ce8de7086a006420382a123ba1c9c0fa864d23bd0e2e2d7800d1916135c21a85290b3216a45a4919d1b3a3dd429f921102ca0e2c358870509fa004c17e92a28717))) (q (q (ReplayFast.packedGroup 6 0x176e2fb8575259e042c956422f8bb608bc5764be99652363c36d866b05861c6a117c5af25ea4c1c5f485db15e608bc3588af115ce2d24151830325e64c2c8bd8a6ea61f27dc2a64f598db61c447ac8afea2f7295c555873512162f0c5a08c0f18162b7c4e0897b14023a8c97c86cd194645ec3238530a2f7295c55587351216303c56f89c112f645ec191841106d62c8411d81e0a6170a4c7b08b1f121d4bd697a9306a613033c4a24b13831a071a2edcbe90bb62b642ed8be9045e1ac456e85ad16261cd44858bc32612285c52685af193a2a82984d3090f092c4e2ed8be9045e1ac43578add0b5a2b2c56d8785079a045c4b385af16922a84151830325e61cd4248890b1212244c5e18c610f464c4455885231ef622fc7b092408bb7176c5898aeaa5f3192c4a286489627176c58948eb8e6e242c5e18c0b19c219245a089448bb723ac2ed930b0b5e485690a8a5091d7176c9858be9045e1ac42d78b490e6a242c5e192d7262a23ac3a592f1947e327450448eb85262c7c475502f991a145c27786c291d70c0c97988671ec240bc4754f618526401a2edc5db1ec22baa8fdc2db03d609327b0c5db16272c4c9834c1796ae309a589cbe9045e1ac4248874b14da2d2418192f125f218fc8fd45db97d208bc35886af260e2c4c57085ad159a2b8c1e681170bb615d439a8ab3121624244898bc318c21e8c7b045db8b5a2b341ab804b182e45d455987351212244c63087a3001a1534079854b029210e40d985da9ec325ac2d78b4915460a8c9884c178a46012c2488f7b06ae16bc5a48aa306061cd4979890b119a2f0c0858afb028d2c4e7b08b130dae2fa411786b10d5e4c1c2d68c170e6a242c48889091816363c5948c61185e3dac6138c2b159e2ad46e08ce31b7711245ab4c178b5a012c2ba8acf0dae0f3412785b116920a8c39a89111226363c59487a31ed64b7c6138c1709fe145c38f861309b20b0c6dd4f6196262fa411786b10d5e4c1c2d6804b26163d842be85750e6a24244888b29184e08a44858c0b185e244c3d18c6106ae0f3408b8b4905460c0c979827712462c7c989930f262b219c939530f97864c449875313923e401c87353118b9a3704299861502ea27da987c919200e250a7b0cb1317d208bc35886af260e16b41ab804b261616c45a483030e6a24445948c27182e08a4646851704ee13bc49186c696272fa411786b10d5e4c1c9858ae912e627e42d68b131ec215d439a9173156e2c46488890919fa2c44224844b16522d5c3354f61962616b41ab804b092216c45a483030e6a2444594866b0cd208a421c82770932248c646851709de1b1a589c5ad15a225cc4fc846f162615f42ba8aa722e63d82589c6e30dc21b542d68ad106ae012c4dc89f908de16bc5a48aa71d521cd4248890b1212244c5e18c610f462c4c0798dc1156e148c7bd810b00352c4e0a38149018e06cc29c86150c3610642e98b12982f1b5c0068c16a61b248417e86c50d9213d4386530b97d208bc35786b1260e4c24025834b1692086418189d3066a0c5412682db05794bd65f4822f0d621abc97a9309869616bc5a485b323f308648fc52f580962d2410c830325e94c1e2d6822f0f0947ce28b84989fc715d489d917d084247ca6e4c29b03e51aae6e491f2845f1dfc11786ab1692166c2ce8b33260d1aae3bf86aa9c27088c0f481e51fc51aae709822f845e2fa42d78af3155629bc5428adf15ce1aac6be8a988d571cd44848b150d564a0c51e4e13845e384c5765307845e2bb2709cb490e46384a982c3190701384e1498e131d52401c48747bd8f7a1932911c2dd06f947b6145837a9f43004c7d049d38696086413b422f93a608bc57550879a02421a117cbe9045e1aac4e985af0e6a2b644858bc315262cf455249d393a647b49779222a3db08bc98289d3845e2fa48f689d324824bbe5a4859b0b3a2cca4e9c6ab169216bc2cd859d0e6a242c5e189d316670a4c5999210a3db08bc5f491ed0b5e1aac97753059692488c1828e1325f147b68f69240a6070e141eb53019512173454652ef8e6a242c5e192ef13a71d2c4e952ff813e026c30d52ef9c262d24182829325e64bbc803891ca5fb027c04c89e1088611f297dc23d0cd54be6149900725e6245a97bc219189d41ee0fa907aa22b006431f9114a5eb4bcc938834b1f514bce106829105794036022847e9fc73f8c25786c89c2718fc25b8e13201a19427f1c3131fc601d2978c72b0b3e4842977c2bd200e07d4106903312014b461828293219f086415e422f845e2bac1179223045e2d2439182931d522c7c86751df8bf20a640074ce38dc2338a867d007122d3dee31f84b723bd08be2d7822e9e37011c12d49438e96298a35ac09b013a0f6a117d0cf17d21c3c11789f112d628d456b8aa30e6a242c5e18c0f0e9639245338f1b149e08147fa8bd705663dea117c22f17d2433c35a846f0e1e250c4b389ed154216b45658f618e6a244c3d189111652242c5e18d7b0c2613149688f60a52708ac53249438b5a4a4c5158a310e6a242c5e1874b1c92289478d8a2312861dfc5134efd801e3bf24a1c73512261e8c4858c0f181627244c489430e1e3d5486687b711da1b44324864b1d862512949c5ad08de1c3c3a592ef13ba255c52e8f1b148a4ae49498ff50e6e242c6058c0f06461ebc32683910992) (ReplayFast.packedGroup 6 0x43b46f481a70c5e075424a814485432d243b6800d043619843b28397242e0a8417482730ca62e4c534885d17fd2da61178ee317661db42d885b31a961adc8dd8b689a972d243b6821b1a95189e98986b106d208bc313876d0a5614743978f16a13f14ac29491a725cd3c5e5a485b31e2e08648b34f17a13e47ba313c22f0eda4c4c1b48627268e1abc11785af0b6216cc78b90b716d1427e39a890b181e2f0c534802515b227d44da8a51154a4c7453f503595a22a9c5408a5318e62872313c22f0eda189a7b6ca6314b2297c98b8a088c4f189c98986b1169208642d78369045e352c78bd1ef14d21cd44848c61162a2444594802515b22b844fa89b5154a29fc55a8411213d352e5a48bb31dc64a1a66ecaa3133a27746b88a9a8c4f08bc3b685b30b622d242d7931306d21abc11785931a96024c0478b6923de189c53f4b69a55a33742ba8b690221352e2d985b10b5e4c4c1b4822f1a964c6477191ef14fe16bc5a485930c4f189c5284ee3a06a2eca6a5cb490b5e4c4c1b4822f0b26024426c83c3176647bc53f873714d200944848b150c4e293452789cd131a291452384112139189e39b890b178629a448a87a1181e0e1477f8d4b24920e743134d4b994e0e1435a83d902ea2b644da930915492ffe528930314fd0da698983690d6208bc3b68633001a19840fa925312c21b1439b89111652206436a878917fe29f467f8a2697ff242458a890b181e329c9978a4e8f13299c5358a2514b20bdc9a0436986d200341b7d33d16910da62d6822f0eda08bc6a586ff0dfa0da428e87351216303c29585290e5e1cac5a485b30b3e1b24909865f116e022448d885722ce273c1b78ca6875711243c44369845e352c37f86fd262616bc5a482a306d20eac39a890918c22c544888b2926261abc11786fd0dfe1244303836d049a086436a8bff1a0a262c58f843909162484334827715660d4450c8cd114f9341690386bb245d2ffe0078013050a3fcc5ff9111117e247444a88570cd60d14208878997122d5a1b6d2ad06da043c65a43ab8daa29944a5899114ce29ac4e88a6314ba428439a8189121624444898b2317862ca43d1823b047a19a4771850709c6184a1b6cf7b00764ab21b4cb490b5e08bc6a586ff0dfa4c4c3a8859306d21cd44858c0f269e497c1d5839906d9189e5a08f6c87571cd44848c61162a2444594890b17864cd21b6c7351216303c92f89150f42242463089111652363c4248bc305461b541b686b5149a293c529898d1496291452389cf0cd63a645c4902903121e221b7c73512162f0c0098bff117e22540178d0486db4c0c1c28ca705d207d415e82830d7e3c5c1b843699a9608bc5a48491054616bc37f86fd0daa4c4c35787510b263dec95680f3196a0624087803b0e6e076c979890b122224241748bc3181e21249a78d8f162a497c1a283ab068e4924928836906de0db43b180351ed61c7c31392629a9708bc3b68d4b22f71cac2cf86c29a97352c39a4ff3873202926a5c22f0b5e4c4c3578d4b1f333e641178b490b6208642488ea926a2024428b8ff31316022418b833b066a037c13a917aa6a308643b29287a42e0f0a7ccd2ad1766361c5a48219242d352e4848b15045e16bc98986af1a963e627b6d2871eda2902943c90b181e497c4848c61162a24445948bc3250e3db61cc8f6ca50f29ec53e899513aa4a1c5394f999216303c92f85930ea24d3c48a87a11212318458a891116522f0c3b2839726a20f0c0c48b4915ea476404480a9266a3db6151890b181e497c48a87a11212318458a89111652363c5e186b51f3207d49a98a4d149e294c4c68a45148e14c47248b892052191c7b65353922a1e8435a82a3121621245e19303070a0ba41ec8eff057a05d4141837102aa1fbc3f887d10f2a4d4c56b8e4915454d4e4848b1512222ca44858bc325be4d4c760879304760d0a9a9caa1153e0ab406d5351a4be0e5c5a4921703ea3e6499aca7b14fa26544ea8a7314824a1e53a928717124cd27ccc6b5194e2934527898d148a291c7cc8bae9a974ab46a58bb29a0b341448e534f981e2f0c6058a651296274452e8a3f14b21d3c72490cd0a5a1e529a6cae9146e39ec53f534b89f213d4202808ca693329c53f53478122023c38451bb812246ea917c5a9242648ba85bc4f9216d4d1622a90baa68702ec9958b68a1db163487653419fd6289299fc2b9163d4cf610d8e9c95ef116457b46538e5a194c19a53258c664c92150ce9d0cc20a8415e414f829e2bfa99dc5d7034206ac0a4414f829e1b3c67082a90e354ce61a5820f06794cde1a58336a66b10446828bd706d235c2699c7090ec933769568af71a66115466e438d871a3d1a999c30307d14cc604891bb0ec933366668ae4a3a34a0c5724ccda5062d1c666417d833a05f48e8532fa506288a996c1990bc14cae26885a8a6534b6c1a15129802244a2150c63705414c9e3199197264b1b1432f8660a64727c497e89d8a643004400988bea63f2a3c56b8c9915614c766828ca6a6372a8c54d8c59150d4c668e8801319b940d62fb81ab034e40d42d453178386218a81ad2ad20694c561df8dd301154c4e3b4822e9a9f1cac0b38d4f200d2bd632086c50d8607bc57a498b8a52262a988cb29162a31847ccc4111f314c1e1e091990026003c48e52f5821600ea8bdc58d0931)) (q (ReplayFast.packedGroup 6 0x10e427f8496a62703f411a879c9a0b34147984e8780920e1c7435311816a05fc07752e793e6152a956ca851f5e28847688a56a51f16bc03551f9a45e1cac364434f81aa286a125d187154d01ae125876700d5092e2d6806b04961a848fc80698ef61a6c35186a1069e475c94791bd0dae08ac034434f8d3600341a791a08b3f194c964424b8b5a01ac2cf824b0d5a47e639f81de9d1b2a9c8629186849701ac1258e8d0d4e1dec8de91b58456289452c928f2522475a746c06b0b3e092c0ef85771d191aa652b8a99147a3acc510459f80d6167c35686a91f62211e8da91d68b3f092c035859f0d4e47e4947877b108d47e68fc8ae28b3f167c7d850e794f629945268adf15422b2c50b839f1da134ae20b850f01aa070c60e48878dae4ab46958c1f082e143c44390e69a572a346958aaea55b2a1c54d8a9f21324c6a947c22b14cd3a36949822b1d1a29745128a5b1d6628228fcc06b0b3e1a9c8eb459f8b5a092c94991bd0456297c52e8a5b0b3e298a125c06b04961ab48fc92511f61092e1258fb0a4c71d2c5735251a4a21de48dad1b524c62aec54c8aab15aa4a1e2218c8f8a1e323a931c6d70e96297c52d92b114c549463bb925114d547e603583530d5a077c2d98b490aee47e2928c77723c948d636b8a7114ea4ac453c424b80d61ddc359824b15d21dec2d688470a464ab42b982a10ab20fec27891fd8b6212ea8f9cab51b822b3a125c06b0eee092c3bd877923ae211e4238a6f144a4a4452c4847908e43c656a8a31252229e2423c6b3075a31a4423929105ee25ec4e0928f25060e1c1c48841107e363c5f4885d21e22caa634c74b1479211e8d986cf0d9a08d4941893d073220f44208843107e0e246058b290f4621746348c2725be388467f86b5164a13947ac43ad950a29d45138eb7075a173411a8846a3cb1d2c57851dd801e22fa8ebd23d15e146ae170824c82d32b6c36b8ade818316a436180c102d243b604892349b1300fc04691f280d3297c5318a2514b6296422182350a1e0bdc034866e988b00448d5436d988a19a2033c31500cd0d3e319866123fa087c10b90a3096a0d3c8cf8d8901150d3e386932486231e4462c8a9a85cf105c54c424b8d66148c03585730ab2115422c86ab255a460c303873105420db4125924b0d761b041a783c505ce0c4415d833a9a57105c6958c58a16733a446e8cfea13f003c9904fb1a4762b9a682c8592505067e07483550afe067a60fc74b14b52cfe0f1803c83bf148c0ef855c8c4f070c093459f8b9a2cfa1b7c01702210da61d68a5c83bf156444482a080d7077c0358aea854342cc2d4406b80d600340ef8a6d26262bbc572822f0c661db43308a8324a629541c2836f127a28ea035c06b0eda08ba035c1df15d6077c03585290a56245c057cb490b3e484a035c1df06d24c4c3578a6d015e01ac0ef8369045e1bfc37e8efb15062b9452a8fb1157229b45418a55070a2b744fe89bd12ee16bc55483990c4d01ae0ef836926261abc536806b015f08bc3b584910dfa1bfc303836d15722b4c77d8a830daa2b944fe89bd12ee2d2468283eb13160e6421c86691aca239c2e58c1e80d7077c1b4822f0dfe1bf477d8a8315ca4c4c5778a551f622ae45368a8314aa0e1456e86cd0d9e27f44de89770b2616bc5548399173a0a84057864705de01ac2984fb1a6261abc0ef8a6d045e4ab4086876b0b5e287c5698aa91f330e64768436983be0da45754ee38a6637ae06b930886d308bc3b6917b06d12e7608180cf1f61189e67880cf1f31176e8ee92f8815f0e6467882a101ae251465180af103e0a9a1b4cb491d520a8c0ef8a83045e16bc5548ae515ba29b49898aef13fa26f44bb859306d21b0c6b586c5246612dc1418efb122e3b8c054862715720e6452a838519e2035c6f580af870a0e648ee85310c92227c3668b15173a328c66780af06e10da65a48ea90b62077c541822f0b5e2aa43b58ad315ca2b7498986af14da27f44de89770c7e1d9448b83970152189c52a83851da2287c2ed8ab906d23e6667880d725f247746f5c9450541189e11785af0ed61abc7cc86b086d30e5c31f8ea915062aa45698a6d13fa26f44bb8a55070a3b4450f85db15720a840fa8647242e4a1c2988d8723ca22a463f88391bd50a861918b1d106a4c4441741dfa6260da42d68627001a077c39582a1213e2d246cdc2150cc10a860ef872b0b5a189c00692c9045e1d941cb931306d21db439a89150f420a845348d9b146d0a8611783690b5a0a8431341df83be08bc1b4876d14d21ce44848b150c5d3c5e9a48a509b372ba45288f3b14fd352e5398a411a42282a5ffca6314ba28fc52c8c73141112561cc8a6883bf08bc98983690b5a189c127800d092a4d1c3b68645169216c410d86610e5a18d45b485a9029a464419d81de96d313d425d484b95c62a049418a388c5f2b8453f9283146d0b0655a8b4b14350a1e56781c31435077e53f8a6907321cd45c9890b14d2212c42e8c0f14a229fc1c28ca7260630c41b881df0582082c143881f100912561b4822f0b5a189c3b6800d16920a8424a821f0cc21cb431a86370ca61d9419d8365250e037c0444495845e4c4c1b485ad0c4e2da415085af0b6616c43b6835f0d6e003411787652376145c24a91d70b5212ec00c86351b3512561178765002e4d0c25d846d0b52) (ReplayFast.packedGroup 6 0x314404a8660a6d72c546308ea10686152c11d89f28bb733cc5548ad314da2a0c138859323861da42e08edb0bb533ce2d68cf2a6b7314432f86c499e733cc931ca670ece498a679c77b19e54c260078013261133ce13885c10eee33cc52f8a6b14b21d9c53786d713a2252c1d28d2f125a20fc6318ea106860d142a5823d047649329acc10526ab200c57f4cf384e21ddc8fa85c1063e1d9c1158cf326a643843a58ad515e22a645768bfb15be01a49a353538b0e012c3568e390c1606b40d18dde99e70c7c3a58cf29203003c0098011120147d63b391f4a613004448e4e5d86460c940ff8e5ca5f70e14648899314094be65a092f8a577005c00c831ca5670c0c10d89fa84e316b40608a6d1eba09c2956ce49254e3cbc59252a78d9e4976103864aa46f1b6c97d4271818229b418f8270a3f3012c8fc4fc5802a3f128bcc31b22f144f604d913ca2af118c8ab4c7f8c7e31fa8a0c351228143ee38790faa2cb0d14082810322c93a9635a8ea49233026c48c4937993224da66ec95719b948063a892b2a3f315f491b51d3963e47e26c4c0391b113f167e2816ea2f31cb4953515d89ea474a5aac31316a944f600f913c9e9f3d3c8ae4b09a34e2c228abc63b240131fe3958c7ea157006485550b58bee42d2355c72f0d553f8e28d8fe293a70c0c4e950fb8cca4aea7bdc5291ef5439e18a91789f6f146c7db50138c62404a83ec6411c553fc61b3925c9b3718dc6cd4fe18bda455a3dcc0930f71369e2a18fe0833b06746d348f3862623ca7b7c19d1edd31ee1fa8c7a9ebb1d2c3b68af29e9b2c946518aff1d6308e45904b4d8b9e2cb24fdc35713f5211e15482b1196e184439047cb8e6a242c6078ca703ea24543d081d112222ca460583851dfe035c06789a113c2256c01587cb1562314455a47cba19a4be40ff86cd1d8a328c36c907d164109c613880c1251e2aa45698a5515060e1442387cb01ae33c248cc1bb0c224b9a451c5cf203908e636d82390cd51f2e1c28aa90b26176c319865b0cb207d420383231fe220da2edcaef070a2aa455c8ae513fa26f44bb8add0bb6033c1928835105e20dc6078b4d16523184453885b171214d40e887cb0c961b3c0158ec68f97081c3238be91d8d176e1c285db106a20bc41b8c0f169a2ca463088a710b64be45c48e4903a21b3c65187bb00571b6c015866a8bb70e141928323040e07fc98487cb0d9a176a3e5c38519462c944468b2108921f2c42e81d1094e2394336866900561f2636c8afe894f209c3e4854b0b96129a3e5c44918c61e443e58b89094d09c6060928f0e1e228c3b4891914ce29b452e8a6314be296451f8a6f0e72173448589091226302c5e18c0f176e31843d18dc10a963d542258d2b132227444a5827114ca18cc7ae865884e309c4866800102023b12695c3a70dc61d6a48cc0c111461da4387928f238647d448c8c1d8e962a1248ccee9070a1ce44858c0b1786303c6538b97064a3a8c0fa80cf18a21d2c4e08a0104e22b7a451ca69154a29fc5288847070a1ce44858c0f194e0c9429680cf03ea4a3c55a87391216303c5cb890918c22f0c605870f1ec627d41388ad91eba198a423c0c115d509c672490cd1d1e4be2060d28f0ece1ddc9aa877b0b5a211c291827126d2181c69581df0aee1d0c5a480c11e9a246460e8a5d14b2282452d8a65116e070c20b850f062e228a60ec74b1d61246656690f11232086418b83349147228c60e4f4d8eee48f4758d35504e24a3c3bb85ad108e4da469581df0e8615dc3b3877b15562a1456a8af115be2a6420b850f1442070c60e80c1018e43ec19b4d2b8a4615cc2ae87470542018c6468c8b094109c6947877726aa16b442387670ef609c40ef93470aee439c75893591e9a29745318a59141228fc6958a5a8183148c31f84b71b4616cc0604f4d8e963ac63b3928f0eee4d542d6884704e21dec0ef8577110f2aac53792ad15a909c629185ad0ef615cc2ae85590e8e0a8422a8c8d095e221c6458eb102660d741388db116924bcc15e92cf0d8202f46d148878c663d346d180bd03ce0c72423c77726aa1d9c4239353251e4d1c8eb923b110e49029a3c6330cb24d1c32d5353a51e4d6c9b59352a6b7211c3b3877b0eee4a3c9a9936723694d4e42387670ef61d2c9a95359a6b229aa423c76726aa1ddc947884726d24a1c9479355108e4da4237935b26d70d546ec53698c66494c32d535b8ece28843bb8af115aa2aac55d877b269f2b7c743ca85038628044bd8a6f1f5e334407e883d108620fc5e18c0510ba3924092902907b23cc474348478ece4d543bd928f237a4d6c9b388470c664d3a423c7670eee4a3c3bd91bd26b64d9c4238ae6a6cf0d6c6ec430988720c229b2ca4b1bee281a9b1cab7143a45cc6765361953629cc6688a0ea6bf28649aecdbb0cd54d6e5558cf314dd4a1e555928715e14d66540839f049533ce5108a5719e62a129abca2114ae3b44542528795be2aec5738ad5250e2a62759cadb14a6287454a8eb314711aa63548adea6ab1d9c8d0535394c6297c52c8a6f12ba28226eecddd15354d46033821d050209f4180824c86231b5c1884b1981aa2c62679c38519e54d3e32c865b238e086c10890a2a6931b6c57f5347a38e4d06921865f0d914cd67a3861aa65f18d432c53218732282a98ec1e70cb54c6e1ad8f4ea633)))) (q (q (q (ReplayFast.packedGroup 6 0x231c47e89551d0a335c36f86dd195924fe20b820512e103ee51a82f7040a2b9c2e68edb13e226c44b5893f10ba231c74289550dbe1b74656864b11a2236446d8c61114e301440e883904b6368402380d501f6201c7634da193e226c44b587a50f4e1eec59281bb071e40f2656c6cf0e22278c5fdc1bb0c31255649688fd05ee17344aa875b0e3e33a41d386cf1e8d24fe17b820511aa205c4198e951b42096c06a8047218e1e9a3cecacd15ce173476d89b112d6093c3ce850f1142231c47e892d1d0a18640dd88d70dbe1b744f182f50d9e335a46bc75b07a61c7a450c41711aa349c4428c63195a14d423f8f57019e01143d28b2103fe2dd23cecacd15ce17345488dd91cb22862013c73300d20ad412b8f5d0ece1ccc034879d004e2fec45085cd0dae3b6c49f88c724ae2f32450c8d708de22825fdcbe5179630ba49fc8d5102e30bc49f897f9ed2272249fc83f0b9a1b5c7748d6491431e741b3859312f6280451e82f71142217447e897f127e172c2e78bfb0db64d52614d1a916492fee17b871f0c220f6c1cb8dd326162d2249fc2f71142231c102879d1db624fc36d86d917f62d7c74a92a70e222c948f8861897f7234446d8c61103a152c3338254927f3b6c17b88a111fa3eac74c86cf20ed228610288d51a4e205c4198da1255a096c06a905e804f3d7412b879d0ece009c45088c711ae173436b8edb17f6495c4a98bcc91af1e744bd8a0115322fec3f085cb0b9e220c4408c0b17862ddc9568c29209e3162450c8d5110a318c3c88c2f26462e243f08a991b8230ac6dd8c268fc3110c68840279eba095c3ce87670e6611bc450885d118e23f46ec80270b9a1b5c76d9257179a235c6f9893e804f093c3ce897b1402288406a81c31ef2172c2e780270db62bfc3dd87a50092049c3f08ff798162f0c95640278b96070c3ce8e991d0e1b3c7fb8391004d3fde0e180d5164a1e9c0248ff7024d3a1e38d82ef1d0d3de65108e5981fa37ce6398f790a9925fe47e879d21f63dac57685cd1db625bc5e648a191aa318c6178dd9114217346e086d718c61e445c4866912fe39646f98f6a92ff1e44679935e914333cc51042579eba1d9c3bb8ae322e63fec51c820504ae32644bf8b7484af2b448b98edb13f225cc5788ae321122174463892d218a1d6c12b90191d1e131c4a84257840a2d7c45088d111b2236c1c78c61114e207441c854b1c9234843338b2520be095a844c20513f225cc46a883f0f22193467184111d9d3fee3bb87671eba2b448b98edb15c627e44b98af1049e422446390e122e22a542a584171d0622b44588c0b1786258c3248b75195a11ec1588ffaa1c31ddc3b3917315a237646818a1ca11327e44b99047907e318c7f4c54b1dd3112c7744f5d8eee1d9c54d8aa3153e3d745554fab9f562d7a7aecaa70dae173453989dd12ae34bc496883f0f2230ac6718ee988923b3e1d291648107070c4518f4701a6020c2994e87838603547f486150fc231cc0938199221933ce6938c9c8f3b00dc01980350f3918ae679831b02ce18aa71bc3bf23320f0400991dc9bb3161c35690889a5712dc3284cf38dfe0a6498a863f096e1b2a1bbc3770d8d31a61df9306979b359422588c711fa24b47428d2b12aa1eec7678ca2976320fc6318ea106860d14927854a927b18fc82349378d4e3762431cdeb0645179e8cc83c1234901ae2c0898280d301a453691c30eda01a4536806b238509c610e8067050102569299369001a1982035c06900d621ec1b58aea80d701a404a8a5504e201ac9b48aea85030a0413e82d5049909c6034809514aa2aa43b48ad315722b7413885c10b96173c0358a8315de29b457289bd13fa25dc2f38a3b23a224f441e884107120e1c5e18b291c9233fc59293488bcf2a0c536839915de2b944de89fd12ee179c1a88a1f0386334407e82d1107a2104421883f0196034c5e18b29104e2174724854f07b6112417a8f4c8bcf2bbc5418a6d15ca179c06382d1143e218c0258a970886105c5d88d1090c72d2410c8335050209f418a82fd04990b460e18cd1198a218a138c06915ba2ae404a8a5514da1da45778ad315d62a0c1388a3b05a221ec1b5c59b1c7e2d22168ca6d15522a0c3cf8a1f06a22b94035893684e30e6457289bd13fa0bdc8e8893d04e208d4420836b0db60b4249bca6d15061e7c50f8aef17f62a5c4de89fd12ee179c02580c70a66227c5e18b7718c223142a6854b17123d544518613020610e422484ff0a1a3d3424d86cf080e2f322f3cc4d1691176e3198658875b13fc30d40698ef6498c0348a5f14c629644e8894b018217043bb8a6b0ece29bc36b83a50eb624b463187911b82152c225935c80d31d9c87087671dba02543b38ee9075a01a49b491a0875b176c04a80c123ea1ddc3b38ee91c3a17048d991e517f60eb463485e7126e0d5471b872d0c8218fc19b80df1c0124de3a58e871441179e57690fb20b1176e04a87671dd2179c2ed8edc8bcf0d4c034821d066a1cb47d645db818247d43bb876723ca494423793530e964d3c510427185ee4a0c4208843107e2064594882710ba2e2449b8cb11b7902561388cf314da02542f391c2812b33cc5368f5d19e62ae45368ae513fa25dc13885c11506470c1c285fb0bfa21ec15f85db15d61bfc319921f2466445448b80a907324dac417832303ea) (ReplayFast.packedGroup 6 0x1d0424f9201250d33963998069182e009a639c73300d2009c18992550e6601a4013896b11ae31cc24685a1104932b656690f115a1327e8e6875a891b0c4c5aa838100de41fc2464c738e6601a460bc31311b245da4b5c77712d52f3682c8a2a97632a140e18a2092d71d9c3998069004e25ac31f864112ab0c4c5a48f611c06022c4aa496b91ae1ccc034802712d625c614d801506263734873838102be4a146f88e1292d71ccc034802712070c4c4819153066a0d549888731127a2c3c295919f12ab02241e44903862623641118df11c05236610c8b4891af1ccc03487c3004d18a6314881291a30c4c6278337043e039c03a47c386261d9c07d85b31692494c9428c4f0a56059c8038741161e0a2c8f3866281f718cc92980838cc2124432d40278ece020c013873300d21ddc8c08ab48107009c07d8083149e1d9c53e873300d22b9c3e186d50eee47343f3c633258e1b123e1cacd15ce1ddc57185cd1db627c44d8896b19960e94496892f1262349c419883f18c61e8c3d08ea106860d142a58e851892040c3d987c3046e1e3c1f685308f8725ac4d88f470c25020e3998069004e03dc0414329871e3d1a0b4c9631e1e1efa07bc7770ece05a457880f7239905a63b3877701ee43ea041c0270e6601a4041877714fe03de3b3918081070ca43b38169125a1f9c07b8169125a23f404187c30a1e4ac438f82f71479020e07b8169125a03ec013873300d21f0c4968ccb147a0bdc4e0897b153223f4463885d19d21c7c4688a2103861fec832808291a323f417b871f09fe217465886a1022e161c46184071692234415186110ff60f741c88f4691a323f417b871f0a1a3dac11a8edb0a62227c4528b77162a20641888d1d068e3b5410048c3a12a196433184a10572366c31a9007007103de3b380f68ff70e8417783da81ef03dc0b4892d0fcf332c52b47c38eee2bc48b990c50eb503de07d816911fa03dc3b387c28467143c11947c38f86499c44f47c39e5e4ac4221846f18b223944738b8f104e21147b38c991d42172c3bb8483940227044bd8af11c6a120a07bc02701f605a449680f70ece332c98d8a98846738d438f40f7849e1d9c11980d503861f0c44f88a916ee31843f4883906223d8c3f38c73024e03dc02487a5164219ac0ee8d208f873274119cccb144105a6013883f18c61e440b48a7913aa253c3b38a850b9a370464c854b087208cc5138eaf020a08d40818343075e27ca119ca710d4203cc07e8a0b0eee1f0a0b4c02702d21d9c1198a570e1e1e449468c631496173464c8a430d42152c21c8dc101e64d943e1c35b0096161c6ef8f8d093e075c21580910a2d08ce11983298e660ad403442338f2203ec0b48767004e1f0c62c823284031e9465180470402096a119cc631ec6349c5f287910a622d04188832900ae14347af8233120628f43d189508f871e4462c802701f61d9c3e18d2717ca1e444428d1d26364c8c54c85cd074a2ec23e1c7e30f86035498b47c39a4e2f94631883f144227142e68fe88f4f110c71143ab880e11ea194c6451a3a001a188c4490cd105a607d876718c620fc6938be502d10b2634d85da84671e44757883f046a3a843378343074227ca0b4c77713f22bc48b98fe881f72a8c07d8169125a0b245398a9f199608ca0b4c0fb02d22a8c164c6d704671d9c555419583c609320b4caa30ece2aac41f8a7302d24b6c8044169954603ec3b38aab06222a1c6ec8a9f0b9a29cc50781c30c2a34d446141018cd60eac2a640fb8eee2a9a013c7770ece009c4e6898d128e293c5238a4b148229345298a571dce17346b280fb118e3d545e640fb8892112c4a389cd01f5009e3bb8767004e2b7c56b8a7b22d205a4080892d1a5d040655889ed12ce411c56b40279eba1ddc3b3873300d20d9c0138a7d14ea2a1453c894f132a27545408eb70b9a1e9c51382050202231c47e892d1d0a1d6c46886cf032a035c7978615115205dc1944195840a17346b2844908962c943db8ca310a60e4c0ca8aff25da08cc16488df11ce1f0c6078eed164106560cb81951b8222c445a8b290ff6403a468cb5f0e321c6c46888d9058a0bcc63088a71b823cbc0cb8f46820317346b28449089623546938c630f224a9c74a92ad1e5e37049768eaf0f662bfc080878e8f4f009c53a8a7d0eee2a047ae8a790ece2a1475b85cd1aca1124225923513aa253c399806906ce093c3d388c711fa24b4742875b1bb2282c06a893f11ae1c6c36787b710a60e4c67248d7858a235c415493f837e185246bc207254e0aac46d832990720ca23d3c9d5129e03ee6318791182e3702013cf5d0eee1d9c013895b13c226845598aaf15762adc36b80fb0f3b143c6ad86cd04ae231c47e871f0656174c2e891a91c690cae49688fd118e235c30c4257882e350207dc777004e2adc559876715761b5c7ae80fb20b228b207dcaaf15762a2407d892d04ae174412788fd118e217455b8ab30dae26844f0832b03820e4430d8dd914220074743432b955e2aec2e885d3156e2acc36b8e99134227844ad8e350e3e1c6c30886cf1e8e0e9c1ed4257956e2acc64f8aba81f72adc4f0895b11aa205c41992a701f628b410282f71d2a096c1958b250f4e348402340fb95121ab49b38cf31421009e7ae876704ae009c4b589b1159a2b9c2e68edb0f3a28d417b80fb127e)) (q (ReplayFast.packedGroup 6 0xd543a386b30c6602521b4c25701ee03042e0802706da1acc1b4859f86aa3d0a1b4c96b125a20fc51488d506d24a4c20b822b24190db6013857706da0d543a3800d0b3d0db607b8257018217044b5892d107e28a449787a323ae33ac93b436995460da4994425781ee03042e080270a46095c2b98bf7119a3a34443896b125a24c4419883f0f221e844c1897106da30ac21c855f01e626de1a28e6b2449260e5318a9f14f228545258385192125c61b48a73141e29147928a5c92d748fc3a592250eb5233635687bd86b63d0a12bc0f705fa095c8d0479d8d460d4c13842fd9dba298a12bc0f705fa095c060824f0b821e745378faf15ce2aac542897b138228045788a2115322b7c0e184170a1e186446388cf11aa20fc44287a10c920d1468883d907b61b3407c8441071238d2246ca6f1f5e4d5c555436d891a29f217ec6a3268d095e07b80c1049e170401385230aee0d6c7a18e1b04ae2bb446991cd125a2b843c882fd0872157c0798aa5159e29fc57488d3125a20fc735836c84af093c29182570c0e1ef45558ad515e22a6456f8ceb118e22140068d110872157c4c5810b121d1ef64a1879d92aa48ec939923d0e960db2241c4390abe042c01d800d13150db636b8a5b14ca105c2878d2f0656356c49788850d9a1b3c3d188cd08fd095e3ce8a6f1f5e2b9c5558a8515aa25ec4e08a0115e22a6452b8adf04ae1b641b6883f110a0d0c3338d1086db0e1442e88c703a20f5c7418f551c69095e1c28a99082e1ef41038af115aa143c6ad86cd04ae217446388fd195207447aa8483227a11041b6479d9f461e744aac74b14b11e76939923b247a1d2c3ce48cda27a18623cec6d7129626444e88a5b0f3a29923a2ca5b02ae28922ccc0872215123693a8a19149e3b4453341f19c3216a207bc48d004e148c07b908703e215dc2b98aed239a1d145528ad9195a166453f4745804e15cc2bb87450b82234c49787a3119916665748a93143628dc73b84170b32055a466ca7f159e0a1c73b86188e8b009c2b985770a46421c2d98b49119a03bc21c8744919b473453f8ae10cd2300c56782871cee186a3a2c5770ae6013c8e585630222023c0d5837f258a4b644918921049a1d123e1c4fd0b6214620f8c48d004e148c0f887c30b8217e4088855f08722bb4469892d0f22473417e47c38a461574466860d022216a40488e188e0b12741fc89fe8b572b3c5748a93143641a451b41f1891a07c45768a7f239a2b8482c8a3685fb19a457041f1982e123407b802706b63d0c35687050a460bf439681f107fe15649608b490b3a0a2c1c041f18e5a190c0f481f10b5617d42fc80111692167490b837c8b57148c2ac855d08d2043404983c906f50bf6013835b1e86148c39883191bfa1f0c2fc92c106b616cc5a4859d01e207545b082fd0b5609bc0a547c38a460c646fe85590aba0fec22f810d196a2d242d482fd06ea4a8a07bc7c301ee18dc31a848d004e15cc4838b491906401c39f82b90cc524f610d866291c3234c496883f14fe0e941a247c3804e123407b86350a4618dc6fe81670f8617d42fc800f16920a2c80348d3a536327a3e1c5230ab215749a184f10b5103de2468aa5004e148c398831b06321f0c246893d01ee15dc2b988e124364b042e0873f1692167432d8b6103ea0e5c46948e18ae6148c2d8873f0cb246e421885a907e6472a07bc93d004e148c398831b06321f0c2468dfd12aa17049608b490b3a2d8407b839705ae16ac1ae81f51306234e4708a5715ce28f454c88d31441238664f892f11871e8c73c8ace81ef009c3e185230e620c6418d89550bea16c428b8dfd01ee1a8421188c281ef24f402880270a461cc418d83191bfa1f0c4aa92c10b8212342d98b490b3a03c47de828b06fe050c1cb80f3159e238464f8ae7150a2bc451e8a9901ee0d140ab8d8f108125562918dfd0ab2157446683f307f6043432c85a90b6637a40ea87411e9d24f6351891b9c162d22466c5230ab215741fd88b98c1a16a2246c0270a4612341898607127a2552246c027091a2a8c5398aa715561b5c639897117991aa616c827e891b4604013896b0a461aa4398848d0ae6240a354c72d0d52059c5f6838123be353a354c6410c7e26dc45c88cd121d123663985230e623acc354848d06360c6445c88cd923623344b6905898e715dc29189031b4624f43208dfd0216059c2ae8bed23be401a4b5c02712d625c601391810a4625c4396863f0c8231cc2b98dfd02ce401c6a7837d053217e41e44c73804e46044b886410c7e148c0278c730e8637f40b38bed205a157c2ac9007035a0a6465a4c738c8218fc396852318e6059c8038d4f06fa248c49085f922c209da639cdfd007a022c39f910a92e3148c398831912061cfc3a18573009e0a04491822724224c3436284b523d609fa4b5c35b0aee148c3a386ad1206368c49e86411bfa042c0b3855f17da11a2481c52306320c6c6fe848da5de354a013c77b0ece12340138ab491af08748bb4027804e1ccc034877701f6235c481863f12a9235e07d87770c8225c2246c7770ece12343998069004e0c4c00a85b31692084c942448d92d6235c3998069004e0c4c6398d010c860ffc672848d02ca057c942907f044637340398397154a0f2465680930a2e33cc19b80c70a66227c5db8aed0b9a327a679c0630e86) (ReplayFast.packedGroup 6 0x3ba600c801108ce3b7638189ca9dab021c01f890792f2241a763c355132d3ade381808b08ae2cba759c3bf21193a363b380fa9cd7258c7574e019a6a0a5429f908d00250a5638084610cf503ee69580fb052a18ec31e8e0102ca06bc59c41338c621cac22e85730e0a157c3a38133009938063bd8d2b052a10040b3872d18431c9c1e4837c9673022418d837c886f135c21b42958ef60a52481c24925510a563bb82948bd313dc27d867a852b03ec6958e8d24f217a400c831922d6368c2d28295011e06bc94f870b1cd63f5461045e9a4f203ec2f485290a461de470045e99a563a3407d85c11206023c2f485f9035e37c43858eb3235a1a2434a843916713ace07d8e8d120617e42f48d2b24f2022404785c10e16323c33e843908ae092448d8b39956a2ce4757cb091549240e695873124f203ec7578eb30ef2182c39f89029d6734ac07d9279254247242d6860b22ae2d862ce8b6116913abe2d68eae852b004414a83830a7e0b9434a846713953abe305912b04ad3a3607d8d2b01264aa427b84fb0cf61a5c841809301221cbc8d385a5209103ee2d680fa9d0f2aec5a58a208f370a4c36240fb8eee03ea222c1670f350dd62228b2081f70dd40498091243a03ea1a7c34f14a1396604980910791354e18c8b4919970a3c1c0479ba6561e6a5b5ca851cda28f229fc257012e2dac33e43759a56332c07d8d2b24f20dd400c831922d6368c0578d9d1aa61a54233899f0d0a059429f4d5381f634ac1ba831922d602bc6ce867d012e05946a94d9d85ca1c2a6a9cd2b01f60dd418c853f83d60e021bad27906ea14a48cf808924390dd693c8d9d0e620dd42d48d5325420fec29f82e505c21a126a9c3730ef6354c362808903ed367669a85290e620dd42d48d5307f6323a07dc77701f536560ec81b09a6b00f401f868081f71dec07d4b09959e2ba472c8ad88f87118458346518026004460b40fb9a56194429180fb161211942ac85630ae634a469a87c2961316c42918b090c721e6c69a4b09969216c42918df11b461e6c18c9179161244ac9658e87191d34d631d863d182d2c2639883192256472a328cd2b0ca22c24396863b0c7a36540464b099a56194404980911a6a1a5405186f91c3208a4711845b0b66094c0ea92e916da1cc42d4915f06360c4c6ef8b09080e36745558abb144214c407e92809b3b2a945678ab514fe4a6c5288b45143534d632880fb0f8734ac6f88093012216c421b92e90e620c6418d9179269611846ce87c2991f1a0433d82e30e15228634b82450d0119466958ccb114234ac6f892e90e6245e4328869508ae42aa328cdf11a564ba43989179063216cc2d8879b01f6228469a80f100a210dc6478e8707f619442d4808f22be075439f814325793a1e5a492e91be210142d18b610a7d323e6f88d2b25d21cc48bc80fb114242ac21c8acf154a2ba45498c8f15b139e65e28d109cd719f412381eb2556432a610c685133e07ac95548a181f634ac34b88a1184218ec31e86390b62486428b879b007e00e424d4c21914234ac34b92e90e6237c48bc845718421a0412286509be34b545a44b878b9a2e1a450cd2b1142332e31c84010b621e6a450cd2b0d2e03ec2d8843725d21cc418c831b062637c46a988a118432d241fd85a30cf62d8438548a19a561a5c1278651080a091421c867d0daa29fc4508ab715a245cc5c38af091432b644508a9b153e2aac9718c21199522865678a51156a25bc4504b87970e332a450c9b515da2a4c73b85cd199622844964e599a222a4a12bc6810e0e19ea07dcd2b0c621a2407d852302da1cc418d8c1722561a0433d82572156091427a84b70e1503ee69586890c6203ec70c80931c26094a711c4f509e219ea70cc67d09f21a0207dcd2b0d1218c470c8e131cb203ec7114e598d1218c432c92e9084645e43984e2398a2258496986c89c33386469586890c6216c497487310cb210c48d890aa9c3334ac3448e138c62246a6f8c467007a1a026f4c5a902ce0dd46e787309bc718d431b808a9b9f18d431b808c98670c6c6194dbba216378c1264da195622a3c56b8fdf146534d61898b0f06f6057c0b3907f250934ae2d68ce49a0b18cc9084d01811e02446954cf386b6386a672c767180532b62918c3f00da0dd45f64c7392de26d44fa8cba935b259c4d689ed1975305e01f803b0ac5300e3bd800c979b093413f48b994c629e49418a3082db18dc0b64727a4460e02241c55d0ab2042c22a872702da37f2006c77700190db66fe81111b9d095e29191cb0b5103de18c8f228183035409340278a4615642ae88891171003607b8257001a32b40138a6f1f5e2b9c5428af1147a3414510402784ae003407b80c10b8225ac4968931107e1e8442580270dae1d2c1b64369893e12742698516804f2b3453e9275146a3cc450c400d84ae03dc01385230aee0da42418a6f237a2b9c5428af1147a2bb41aa928305ee08d4303874710822064594800d0cda09547bd843903ea48848a8448386d2009c2bb825701ee03042e0896b125a20fc8da83550e8e120c425c84b14d5120e4b589310f4224b43c8883f0a462f3436b836d0c5e148c3038482979b29f493a8a3514ce0bdc73583db01e606cc2af848b0291120e2918483185525c653d928314650db652c905914490da6013857704ae03dc1b491bd15da))) (q (q (ReplayFast.packedGroup 6 0x2f0c4248b1518c21e845f28f6320521ad43da8aff0f761fc40aa8d5706860a9466881dd19450a961c383d7054a0dc20eec7b50fa61ce44858c0f1786017c67b8ed901b207746534ee98d6a38d4592838707ad355e39c89150f4224446c7890b178629ac5328e49164a211c3678ce09023024c2a3870305c20e5c33282bf011e455c045868503b63ba421c846f1f7e18844084b75870e2c92408c735122a1e844848b15122220644858bc30066040c07e90290d6a02043df88110f52011c1a1823f05e23b62199c0170c7621ec34241f3920e17ec2a38247211a0b841cb876d0ed21c0c759809303e6005c05485fd0666423438182dd13973aec57543338e061ce4485890912262f0c63087a317ca152c92b843912f22ba439c890918c2152c21c854d020a244c3d18f55122a1e8458a89111b1e242c6078bc31816199415f8a69068600b456c8e4916ea2a4c844887d0a0e13949a641f38a8e423416e82e1072e1c0c759808f012604548ab86850a7e10e443d854b011617f423388ad116a209c8bc84870916303c3d089130e6a29b45778add14761e7c17b8993143e0f6c52a81b3062a05240a1833303e5241e123908d05ba1c0c75d8ace90f714a41fd8d568bf7091c84682dd0e0616bc2fd45fd8c62438a2fdcebb15490dd617b8f1a848f16bc2fd85fd048e3ef4043800f002200fc1ba89071a5517de344863104ad001e39a8c191216244448489131af62f0c5948c610f4638948c085330a9a152c6768ef90c2a0414225817513de272c11c800686eb091c2fd85fd233a0a1443d8fa10bf617f42fb911100223ef4007889510ae00bc2e08739121231842a5844b089247b439c8909162a459448987a30ea2164c84e83a106e947b63b680a49397040c2258449020a2c1439a89111652242c5e18e4913961b6c335519d848e46728f5c08712f2468a8cecfbd0bfa17ec76ac00f00223b521b5c36b153532fe8ce8c50805b00dc1c28c491e7600b465f8ec4a34b00dc2d38acca33f26445338a5f0a961534225935886d729744ee895724921cf44848b1518c20d0c1a2823b02060414973424786d6091a8b0c3871e8d3ade51291b71fdd091e3b68769048d397e55c8a471cbe28b23e7caa914e629745508a451cbe28aa123c767048d12162d78aa4848f2bac2fb8ab5048e3adc3228485063e16bc15f85c1154a1cd44da89f5159e29fc5708909122631843d1854d0a9632647aa844b08921cd448987a312123184676810502062bfc3e7887101b22f548c0841ca1131cd44848c610a9a040c0828ced1ec6152c57f87bf0f9e2dfc06c844f1c4a2f5275bc5f7156a16bc2e084850e6a244c3d19257121231844888b2912162f0c15f8aa517ca152c2a68f6315d22b3c53f8ae115b23d545c48e491397112408281031e9a27cc36781fd83fa3382242caeb048e121438185f70b821cd44848b1518c22ad453f8a690a96153421c80f31396467c1cc8e33068608a4342872d22ae037c2ce80c496eb2dd421f8c3118e516968448a62890b0efc18985a5161e059c8b0424795d617dc55a8485048e16bc55285c10e6a242c4848913178631843d18be50a963d8c92b8b1514fe2b8453485a78896112484e44858b8217dc39a89130f46495c4848c61048e2b3c55a8a7f15c2152c22585f7156a26d41b382bf0ea2164c1bac7f511460202123caeb0b4e1c0c8f585af0bee17f42fd85c106ea1a2c809863104520914123825706be1cdc8cf8eb712122c5463091b10e62121424080b7017a0d0c0a39247237d0dd62e0873512261e8c92b8aa5159e294439a89150f422424630890b181e2f0c15f896f136a2ad453f8ad914d23c5c797854b070a07fc1038e4919462c940e88eff15fe033c1ba487d8d3221f22d3d1eb0e060efc2d791ef080e169c2d2916102ce1c9a2d3c5a50e5a0c6c18c808b08ae469434285a705b60dfa8f5c5c115d6230e39a88c3122539ae9718aa696cf39ac48845a58e5e16945b3919ea3cf2b345468c99155d479613d8229164535be0258d6ea3bf47242d451dd87821d927c5c57d1f1525fe4bf89cc92e325c456b465d8d4a19728ebc1d307d1472e10d8278a39313c41fd81f09c2f0d5c70b4f8f842e3e3a8e1c3bf23d946e633081f5179d46d621691b0a36718c439851b18d16398a8d6c1b91e8d46a638a83dca34b455c8bb5181898a184a8bcc699048a3adc31e867ca2ef115c20251718d62013424d51618e62455e31d863d0115443610f8e9ca1e3058c2d442c38a1e49847a08b231d3219a41618ca308821eea62ccc59155d438610c827a842b18dc10a865a962f1ce41cc8b16a18f0efc3b250c581d20cf25d0cba108fd42561de80a09b3f02440d381f10b52006431d83fb1b3d42266cb8a78a10703947f947c38c761f0c009505f8632317214ac63b052935260e58d48a09f2bac5678a93228628da824caeb159e30645495047a642282281ed1fd0541403e0e083d89ff703942004ff38626454c15c83809fd3070c50b4fdf8e024cc27eacfb306d13ef62fd85fd00253eae0c281d49f1b3fcc8504f7b8c66058c98e831c9ef3005c00c831d1b491aa62cc87070d513da607085449ecb15ec5fb4f6186a64bda7aec8dd02ad3d0e36a8c589e47110c9894f0f8df63d92776c46704ad34d629484b71aad00f601f803d011634d434186390e15) (ReplayFast.packedGroup 6 0x91c3b4819d0dfe1db443d928f0d52148c5d9839705c20b5c8ec8d3511262b8c39a8f0d121228e458a834501e62e942ae8469091215d413d88d9230d224e790824701260b643b4819d0eda1bfc43d88eb0d522ecc1cb82e105ae476469a8de31126241c39691570a46091c947873512122c547e891351e1a289c1a280f3174a2e0c2ae51358e6a242458a890b181e2f0c89a50cfa19e2d228abc5af205a077c2c8810b174944d62919283068a03cc5d2855d08d22e0c2ba8a3325f60d94511908d95f60cda7e8c523159a29f41a280f3174a15742348b830aea28d46008a189bc71bfc6f14f21848e024c16c8769033a1db437f887b11d61aa45d982e105ae476429185af14c61cd44888913165230146f18893120e1cb484d8c8d19163c845d2855901e6492c085859122e22ffc5a4821906753c8652c8a670a464a3c21c84690cda08d45128b830aba1284079810b00823a245044de3811e024c90f4d358a4616bc9478aa30e723c344848a2b162a0d140798ba50aba11a45c1c575091209fc13d88d906c11aa612382d90ed2067400385af10f64a3c4758a9b155e2adc52f876d14ea2ac4559873512220e644848b1506861aa47868a2d12c63f4416b909b16ce2a242878d11082e11fc8198667008207d48f24b67991632344e58f21092d241e37f91970ec9224e0478d3501151aa604780930d5211b243dc2470ed2067437f908d0c724652408ca711a2229ea381ca431a222932315ca5d14c629946888a5a833b0b643158247033a1db49478523011e024c2d78aa5159e29a45708a7f0e6a0e647868909122a28dc58a87a106860d1411480f3174a157435481f108d215d42448a1b050e3b441ed8a5105d209ec10e820f1706022a354c01710f50cce531839914f10676315852305b2023c04982470b5e4234381876d05c20ccc81e81f1174a15748c8843908ba16440ce8b670e69067631891370e6245340ce87b08c57001c55a42d9912620441238eb30ed21db41df862b011e024c39c89111652241c2918bb3088a0b7c16c86a91bc605b4045934516920af410d86b7218f356432c46a9877e2ecc36a8093048e18ac29184451d66023c3348439174a156485d81110d5e04d409b8cff0d5228da483c0070c562ad2449c2471d6618ac570462f8c562baa138c04b04e1169e47a86e683e7196c10d8074800f1da42d380070eda23ac53f40078ed2169c003876d1501001e2d7854703e6241c8638069048e1da439a890918c23d8c4858bc317ca2c544888b291226169c15f85930c5e1bfc3b68a7d14f2275453d8e4917121d941cb80070b9e1e5c44983450b9e1524081866d094e2c12003c90918c23d8c4858bc317ca001a863c7690b4e18ac317c76d14fd169e2d3862f11d718cc9198b488c5f16bc2a381f3218e01a42d38247251e0f3439a890b1212303c58a8a6911d607d478b821d0c5d23ae4838d590cc5169e48381f30a8e16bc8638069057e1d442c98735121624245e18b1518c22f947b18b9d0b4e27e45718a6b1b2e438c2fd854a8b4f164c3a882bf0b5e151c0f98907218e01a45ce873512261e8c97f8593057e16bc2a381f3120e431c123928f00d21d445ce88eb21121cd44848c611ec6242c5e18be5162a169c2e785cb01021fd4871c5cb073242740018f1a894f104425345a78b261d4415f85af0a8e07cc48380690e6a24246308f6312162f0c5f28b150b4d422639a890918c23d8c48a87a1162a24446c7890b178627c45338ad71c920e646688d97068a2864114810502063c6c2a58fbd0a0e10fc2728e7b0e3e2a4451a82e900960d4413f4fbd97ca3ef457f4b9d8e6a24246308f6312162f0c5f28b1512222ca456689e914c646942a58fbf17124cb2475c73512162f0c5f289150f42244c3d1890918c22c54607802d11d62e74844809b139a32a44e850898b96173c39a890918c23d8c4858bc317ca020457f87f521c6422452650e38e6a24543d08909162a24446c7890b181e3a8c65388471d8a08ec6cb4b9d9ec6151c92b85a78a96169c8cf48eb8e6a24246308f6312162f0c5f289150f422c544888b29181e27a45318acb1496469475183990cd223ac3899302805b27c45668a67149e0e646cb8ea1070a3a8c5ce8f1b005a152a844c3992111431e3158aeb048e431c36a862b21c62ba439a890918c23d8c4888d8f0c560d9c15f87510b263dac56785cf0b964d52871c1f3120e1cd44848c6112162f0c5f289130f462c544888b29048e431c36a862b057e15342a5925715c23a8468e924c99a7091c3b249078b5e36dc3b485af102207cc123928f1552241c55285af14ba4da46288a4503ea43a261ac73d122224245948b1506224272483c5af155207cc4088a5d048e4a3c1e68a9f120e172c4ee82bf133a173c3df87a91546255c2a3809315421cd4552891112121bfc4b18b1526c249249418cd1213a4ca402283eb19a611b4543804b1396426c3b249cb991a44d2483c5af1b6e20440f985af15462aa42a382bf079a0daa408c5af0c562a922fdc449089630d20f9c247211a1c0c3b682dd03e63aec53f41f38e06091c84682e1011e3acc19985fb05ba1da448381f31022272a844c90b122a2f0c3d08e491f7920462e585cf0126151c38182e10bfa0e5c15f8593102202a478d4fbda0523ba278dc5cb0b9e1ce44858909122a)) (q (ReplayFast.packedGroup 6 0xd0c9948345047a040c1b589f30b9633741f884070cb20e2e5508b6708162a1a0eecf8d21424c2400780111f420a14052801b10ae00bc44a87351216242448a8bc3162a31843d0902919a2365c1a2846b169a08f40818c3503ba0e2a050c0dd000e091c05083778d7a3bec68083c106ee4772050c0dd000e091c35e80a122220f0425346bd8dfa2d12253c06d0eca4444680837782ca4a7c6f880890d7a30ca050c0dd06ee1bf436a8247000e02841b387510b261cd41af891112122ca463084a707821f9c14244a7848e001c05083670ea2164c2538b0b0fcf3e840078013002211ac5a688950cd608f49aa44a796160a121bbc0dd0fce091c8ee80dd06ee001c39a890b17862f944848c61162a244c1af83670ea2164c3b2839716de2d1471b8fa12332003c0098e4908d622543fa8d71112211242534b6fa3ba02841428b45896a2d2414986c686ef001c12385af06ee1bf46349309161734040b2929f0112353c6f84377848e001c2d791dd0eca4c2425a8b6f234e0ddc2d440a19bae1bdc31c83c11ad602820cac19513f50a563d98ca30f1e0a540818f90961308f41a140dd8eda03724dacfc71c9523ae15c829e81bb0374575487b843a0d4419a40dd81ba16263b48ae881bb03742d78aa512de26d44fa8acf156a29fc57087391216242448a8bc3162a31843d08b4d08d616245348399186a33441a1909d059e40a41c5800303b911ae225846a8b130d9c39c8909162a2b8453f8acf0ea2164c2c4862f847a0e841a14589921231845a689f5136a4d5224acf6b17ca1c6c38c902b1c6903763b680dc890b3f1c77442d783ea0952160c0370066153c4d040dd8ed22ba457580dd14fd0a563dd8b210206253206ec0dd052a091c00387691fbe0b5c242858907321ce44848b151b2e08a416086d50bce2b3c39c8909162a365c48a87a11222363c4858bc3031240a424a42d78c62003c00880a11c021b5434582d68b13037453442c18bfa14a400382470eca44dc6cf42958ed22ba457585af01ba091c7ef8769000e0a5455291a3031226d44fa8acf156a29a453f8ad907321ce44858911121224545e18d8f12c62c5463087a11c920d0c160902904520e2c43d8a93092a012c34c83512215125653f8399136a25bc51b934d1cda08c48b0438b87320b3c7758fbc852b16bc1238fdf000e0a545288a6914fe0e14952869914fe1ce44858c0f122a1e844848b15092a29a41608f1726060d0c02581f505d240521afc03700663efc4d0429594fe468c0c48495154a2b3c53f8a510e7224444b18999122a1e844858bc30d6a2ad45348b0915b22a4c981843f1c920bbc7de40dd8ed2001c2d7862f072e0f0414a86310ebe028486d84d90bce0e2c1af858911d603745538ad1156e2a045298b45143923ae56988eb1551162602885890bae16cc0ea438b904a469c10b808281bb1cdc4858909122a2f0c58a87a1154a037435a896f136a2ad451b8a51209e40a47508343203208c41c540dd86be01442c48a7516960d1450580f32202175c8c680dd03a923660e18a0c8bcf1a3470942958c5e0f040038cc70ed22ba458587690c5e0f0446c82950b5e001c5528c6d15b22bac18f839706ce1cd44858911122a2f0c6c787a11ed6179c26c896f136a2b3c53f8a371d3240a47c986cf188131b65758b0b0ed218bc1e088d9052a16bc1cb8aa5156a1cd4636890b122224245e18d8f162a31845678a51169a3d8c79792a514fe28dc9a68343071e08c47a34b0b8ed22c2c5744c419d4a19dc17583d696172bac56c8b0b063e1da431783c111b20a542d78397154a1cd448a87a112162f0c605836712de27d453f8a37205239b472486770d9e30c43254b0b8ed218bc1e088d9052a16bc0038aa515b21cd448a87a112122c544858bc318160e5c2f384d9156a4a9453f8a3714a240a4750838f1d2a0b3c6394295800e091c2d786992196028c14a845b16161cac5b38c40998f1c048d144378e5e0c6421b808c98ef031c8a94b3988723aba585c63d04863862483c41717a923ae55c8a8314aa2d1450f48d98b5e2a948f78d1515b1224e2098cba8f8710dc8b5808c886f16bc21b87c285af004416b462f848e1d94380862f0a5214ac003912902ca354c59c487b9ed630dc6888233087e2ad2317c2470eca1c0422286d506ce1da42d780070ea2164c3178165161e2d241518ae923de2a9457580250e6a33dc4888d8f159e3dac7af8a5101ae41da317c70122510b5e3188efb014a3e8400989011dda006c39a850f0d1a244477e8d8f1cf50a8654b841715b9067654f8b0b1595001e3b3876d000e067455c887b0dfe2ecc1508633232d0a86003819d157221ec37f8bb305ba0b5c123862f14da2a0c1cc87690a4616bc5548ad3011e224c46c82a118ee15646468c8b0aea287c8b88ed1219e2952150c8d9048e1da40ce8ad3000e2ae43178a8314da0e6443d8893251e148c2d7843911d6157407982a1191a322c2508041199a28ec0258a1f0386331a475c8d90c5e091c0ce8ad3000e2ae43b48aef150629b41cc887b11264a3c37f8bb305ae0b842ba8a1f170628ec90591d091b306741238007157218bc43d88930b5e1bfc5d991d9011e024c0ef84690b222e94085921f0075224e37f8bb30c72465a43dc19d15d51aa600b93448c5f067431742d98c6241520cec2d90126) (ReplayFast.packedGroup 6 0x7c4688897083e322e456641a186a209e20bec6691545056e1238007005a01a405087690a4603740c485470b5e164c6eb86f70c720e5c8ec83bd035606845d2855d169216c457a843908ba0a8c36284311b46481c9938c170b220a0c05480b7022e1ce43d8890b122224244898915049e2f0c607884912c62c543d187a102b6058c199817d03e20e2c54a8b3d15b50e2e39c89150f421ad44858c0f24be24444b18d8f10922f0c1518703070a3a8c1b881550a621fc47af8794866729e44088a8083e31ad40be81f113722a5456d8e510a06406a0f8c6b50e0626641c28ea326060dc4177871502aa184c3f884e70f6905f65658b3d1519058e3158a6a82b72a7c52e8a73154e2a847358a87148a32a4285913d08f901a6123802d000e148c06e80690a4606ac0d391df174901a6003802d1766091c3b487090eda01a429180dd0b5e0ccc81e81f1174a15740be816302b610e422e8679225616441c580f10e721ec448889630bce3aba1c5c3151b450cce003802d1766091c3b487090eda01a429180dd08c62f74079873712122c545348ccf14fd0b06199834481bb003c32840a18a462d241499007163e02846e98c1680d300b42918007048e111403480a1878246640098c1680d3091c003802d17661da4384806902ca148c2d491c917ba043407985af161e1db495b873680d332d45b88ba4805b091c06e80a1029e037405082470b5e00b403480070c720b046eb8efb23b20e5c37b8a6d0b5e2aa43b48aef094e0e2c52a8a830c720fc41e144a796122b721f8c385181e0c944fe89bd06d50f0e41e885b1b2e3cec1148a3b0cfa43ac342436b9786303c43185308583375c37b9094854b07ac124402d848e0374050802d029f1bf43b69330814f2a7c5398a451e4a283a016c02d0142297c06e8247014e1db43198a750e72242c4848c0f162a365c114814f251e02546288a4703bb07d4653414f9bae1bdc8ec85fc814f02840168007222216bc54d80dd048e1da4558873512122c540ee928f014e0e5c1de8fc323b2396c2368d7d15122d9c3af8b0a814f00b4558824701ba02845578007222216bc3b48ab70e6a24444848b1503ba2acc9478b2914be2a6c3b68a750732396c0a7846d1afa2a243e58b67148e0a9439580a6854b481c29580af123d053e3b286d50cd210e40a741dd94be375c37b8639077a476453a8d9704521a1433e84670d320e2c72f40a7a45e2d22016c0dd048e1da405085af000e029c36a86f7251e00b43b6863318a24d1c32c865f080e3ecc21187390d920774485891103122f0c594853115463474253402d8eda03741238769014e1bdc05082c106be4a3c36a87510b2600b20a7cd59131500b639a890b17862f944848c6112222ca46c7891507e22d341b5802d13aa2a0453e8a7b08d63474188866b047a2d5c724814e805b1cd44858bc317ca0fc41b5890918c22d3448a87a1162a303c1cc8d970d6a22440168237054900b6571908900590dae39a890918c22d3458a8911165227445338a5908d60c443f38d70858316bc39a891116521bdc36a895713ba267452e8aa30cd2112c61a8db6814f028406e8007048e334c8ec836b014e4a3c23682c10c664d6a160c5af01ba091c3b487351222258c050928f0eda001c7e18b0b072e1d442c983f105822a0453e8a7b0fc229c47868b67144d0b062c987510b5e028406e82470eda1da41f8800707863f0c6c3873512162f0c3e78be5122a1e844848c61162a24444b1881906be4a3c585818923b20e5c81486b505820d0c44887928f9f2bec63f4793800e0f0c0c48ae317862f946078593054a076c11b90f900590fc639a8909162a1e4c56642c194c6299c5358a6508d61f847248e3514b62d9c4e58a2500824b92053c0a101ba001c31c80a726b6124499240a781ba0dac1238cd30eda001c05083c30342361c8ec83970c7206243b680a714f229ec39a890b12122f0c58a8c6106860b045f0438ba2f6481a160c9d5129e26541a18345169608a40818a0b0d0a10e423384870916152c34c81430b96289c063822d0462409c29a40a78c721ce44848b15014e1ce448a87a11212318458a89111b1e18e43b687690b260e2c1608d97068a08a408186850872119c2a586991e3637bc11882cf07b628e4308871e85831ce44848b150312164c1608c5f12f10b0639c890b178629947248a6b122a1e8435a890918c20b048148be51222258c40c843908ce152c2a78d110d32172c07e8103144a38d478d8d571e890e2e39c890b1786242458a8a630b4a33441148a150d0a119c243848b15f6050a1b5c24701ba334c3b6800701420f0c7e18b0b094606248ec83970ed216bc4ab89dd153e29cc52e87cf251e11b4551873d1216242458a8d97068a4ca411e823b02060dac4f985cb16ae0fc4203932707152c2e8bd85a88f9f0f0c0d08d870c721f3c584d32709224d6a3e7c6390b5e2974539873912122c549b08d9704521a1433e8467090e122c34c814326761f3c197917b1685224639a890918c211ac4858bc317ca2c543f38343186a08f433390e30a951e268db87888fcf0e641d093548f2729e41998b0917390a965e18be513e229f4533928915ae2f0c81488491c920a942088530854b0d140818793052a1fc40aa82a4894f128c4ab89dd153e29cc5518a5d07321cf44858909162a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c642538aba89630d4c1ad8359159212343bc8ad4894f295c5428a21155603ec5378385192220bc58a8ccf01e63034443448d94ae2a145108aab138225ec30781c3193a480c64988a917861ddc2e488390f422314578852d0ff632dc99a44858ef61232168ca851442070c07e8a01138225ec3bb8af1090a12045378cd105a21e7c41e8843107e031c2e585cf1816301441387a310ba04942a787fb1e620f643df8aff147a05e43d483531dd2012419e906308e207d410e864f15bd12167d784818b5e03ea222c633268e10dc27c86750e1a222492144378c661b0c36283fb1112471c346866103ca25848958527229910c60f78c4287e31d743af81b0878715642af85ff0c0202f401d8cb50dfe26ea1c5c6330cc2087c10b90a309a201d2199c5af0b6a29842e38a6285cf4cfc88a42a182561582125d0110649091e5758ae9048e1e04173824b0b820e2c39a890912262edc63087a32326495c4b78a930542473464f8ae1072e0ccc55a85f90bea2d848d142a18b82001c318868b0542387455a92bf1bc2152a150c00705410ef65a68aba871b035c0bb8efe871711bc8244377831e3caa173caeb0b5a0b9a199cb110e690b9e12385af15d2001c17385f50bf246848d183b516c10b9e1e685c10e6a242c484891317862edc63087a324ae2bb48c98aa5159e2b6455a91f3172233b40828e3305ce29441a6831321190b9e742896f1e5e0b9c3678b2518e61fe477742e7a0e231cc1038ce0854317d422e8c8e8497001c5764247800e187c3c241e7a0662a4a0efc0072341068655582e715bd05f65dc8d2e82db087c32d415b802631120a7c8550cd504d63468fac800f16b400340a18c62453204ac739121624246058bc3181e31848668f2f1c9211ac5a68cba805b47fc942402787f6119a003c767012a091c050814f014202540138ad3005a001c1238efb14da16bc5548135174a42d408681ab096e287c5d9876d06662a0c7cc8a54826b29b409a928f1df616bc55485230eda2a0c1cc815b26d24d1c52a82791da2287a0adca6d0eda2a0c1cc8439026a2b9477d876915de16bc554852315ba056c36a866911ca2e3c6888a9704f2115450f83332315056e536876d15061da409a8439199a28ec2d78399251e3bec5548523176606ac8ec855d169211a42ba8ea90912287c48b824d2216070c5c1836105d20aec18b83db067604de42e80c71fcd04d677d876915de16bc5548dd70dee18e40d584a7174a191421c845d054239e454b40a1804e2baa04ac027000e091c1bb8aea80db3d7467f40698c621a1c33d402780da1db4034802d048e02546568026812b42dc8dd8bb2804f01b43b68069005a091c04885230b5e05b40ad8ba50ab203cc01386a90aea492c30680a0804f00b4123852300d201b40ad8559174a03cc003816d012a1db43b485af004e04d409b810b1b9e02342588b071bd2101c24887391b76242458a8d7b1a7d058e53e8a9102ae28d20adc52309f213c46f48bb2812b1194380914a80db01a40168007012a2fb403686bd0eda3f0a04ac069005a091c0488007012a42dc8398bb2812b02540348091005a148c123815b004e116484390ba804f16bc2c8802682b701a4016815b0aea2bda0adc02d0e6a24444848963162a056c1cb81631aaa2e920b1c5af0ed22ce20adc069005a091c3b480950e6a244459486af0eda148c0038bb30daa13e4570866b174a156467f8229026a04dc8858a36812b00b4123806908ca2e94079876d0b5e02440038fdf012a183485780a18e6e244c5a48c051fe64ad204ac52308ca15645d28091021615d421b87c280d301a41238007005a148c06e80a102b64a3c04a91d903562e942ae84690902176c123802d0a46001c06e8069014202548ec815b03562e94234827908720ef439b89150f42058c36a83330341058e1238007005a148c06e809502b601a45a48ea9049a058c1de80a123b206ac5d2846904f215740d385930ea216bc2a381890ed24a3c1cb8439054612240be92071a1e31fa0bec737122630148e089150f421e8c4888b291032242c6078361049646240d0898322161b6436d92ff0f124b7c3cb88c10bc6184c38a89b51e8e3a8c5204163805a091c291800701ba02540d583bd00d202848ec815b174a11a413c85af0e6e244c60291c1122a1e844848b1512222ca43b48439072e06244ee899d153e29745518a73154e2a840be8d35141e0b3c36c82ad05d2121457f4095848e001c01680690142056c947852301ba16bc3b681630c66314404a93470cb2368c13c842303ce305c7bd85b3021e36520b1c15b00d2091c3b485af005a148c5d986d50eda001c05080dd0312058c8a490b517ba156425b8c8d191603cc086803b0666164439b9171121624444848913122a2d246078d8f162a30143d082a325e6497c4c1903517fe0ba438f81df034200dc1a28ccf068e08f4990838d1481029e92480a682c7056c0348247005a2ecc36a876d000e028429180dd0872058c22a827906661cdc48a87a103410cce29192070c0e1aec8788c1684f3043481241a183422ed40efd289231106865da8a6682c7056c03487350b5e00b45d986d5048e1da421c8911165205f44848b1512c61db400380a1251e148c06e81df205a2224234859102c6005c00c8b49049a474c6d1865f056e0c740d0884b1452) (q (ReplayFast.packedGroup 6 0x3c945b58dd914410c0618d905e85cb20cc6488aaa85bb10f42208b02853b127425084eb09aa145a134c3ed0899073e325871b1fa60aa41288808832b3e9455e413f8916014209dc5eb21f904c65a58cc5262d04561eb83d905d6476a084c535155502fe6df80748077073c0848075017e0d5c02586991c7a10d426a803b01be256422b841f0935042605f8699022902fe0e780bf0aea15f42c1858706ae012c3bf8109091e124c243813f0f9e01d406f813b13a6134c8d58130827f0d5c09f833726720c5c4ac84d1048104fe1ab80df0276134c4ac813f06020fa417282dd076a0eec8d0863f0d8904fe06f84d312b204ec0d58357027e065419a872d0e5e393a0cac76d01221c34039826907d20edc8d084ad053904fe06f84d312b204ec1ab80130952090409f8269032a0fa2120c72d0e5e10120cac39701be256400980c70eda180c72083cb09fa219c36a8533113e2f0c5db890b0eb6473a084c1cf017e15f41ab804b02120c0c18080750076037c269895909aa107c685849b07fa1cc41988280807700ec1ab804b066e379499c83170396114c4ac410980760d5c025827f0aaa0cdc6f281950e5a0c4c0e58241021115564fd820f06ae012c13f80bf02761f9c126445b81be2562229c41f0026114c3c94241817e15d42c1819501260b8c170812f0ec9073e01d835701ce073c6f2419586ae012c0ca827e822b086418189fa817f00ec70b81cb00960d5c0a380df01d2045463a84d312b202fc120855500ea086418189fb0d321ab42eb81ab0eda1822120c45508a604be30280070c1502fe02583570076051c06f80e9022a134c4ac8c75025e115c05f800718062d241178219050102fe01d8e1707c600ec0258357028e037c074811509a625641ff83fd017e012c1ab803b028e037c074811509a6256470b81cb08a6004c180876d1ede2c3c1ff83fb04ee0b8c16d86cb234104be02583570076051c06f80e9022a134c4ac855500ea08644e991671f3a1cb418189fb0d32093417182e10eca0934084c2e305b61b148d0403b825e04247f1810b021a0454269803b08aa149485d812f08b6090435681ab02123f8c08a810b09a600ec22a876d021a012c2eb87810c11175e04984ed049a12644e9841f00e904561ab80e7039e3842084c10920ea03a40e58854821304bc1ab804b0212175c08a81290f1106ae003822e82130904356915f08b604bc07983570096024408481ab039606b470880c701ce04c403987c3203e11b41fd85b700321f2c587853317861db448590a32326473a3e5ca9b1552219c54f8735251e242454e8c6102391f0e0d5813109a6492c2aac41f09aa1262269c20f062a459a120c45b025e0d5c0258241012204340e5935120ea134c00c8a0289a704bc1ab824103963844073810d08b6012c0488ff90502086426a8074848304bc1ab82410fc2134c65a84590f95134e09787e108b60d5c025830113f609fc10787c3021611542aa8557182d090622d812f06ae012c07480df01ce04a4120924b09a6127422a81148483006410780670482004408a845913fd134e925841f00ea0c0c408445b825e0d5c02586991c7a10d42698cb508b61f8424f849d01d2037c92584ef08461c14611811489a71a641ab804b1c7a04bc08481ab03960224708845701ce127c24e84d302634ccc03a412f825e0244098412f86ae04bc2ba87cb8f12045221ac245060209fa098c12f086a1a641ab804b1c7a04c419e87e7196a04240d58089220e0fa422b825d0d011e4e28a849a886b1db421a43098b860c2221ac357025e0cf41ab812f0aea31ac3c98337062e04540d58d4904d21f2c21a4793841e1e4c01d8575025e0d5c02583370e5e04540d58d4904d21f2c8a74793825e1e4a21ac57522be083c10c821d0b0e04bc098857d0b060d5c02587e710220c1c4e588630936101c21a8017022a02440d5870d23de2c3c14e48638aea160c28b809110ab045418b933690232f343f3c093011e0c0413f809707d11f861ab804b1c22127c24e81cf09a61f3e62680748f970d5c02587cb0216116422a810d00762f2465a47cb86ae012c3e5827f13f6078c3e1c24d0126023c3e147cb860e0c0499c87cb062e0c4c01f83fb08a61c347c491a08f970d5c19b47c388da005c08a479386ae1e2618b83368613242c4848913178631843d185310fbe184c20383088e13147c290890e8e073904683418580de3212075c0eb06aa15fc0c2814a8cf308d45b14437842e07d49648ae70d421a6c54c8af10a1e0bdc35d86bd223610dc30d81c3144219e44098fea886f1a6c57882f70c1e1a8454c88c71192205c6c78da902ae288436a90fb0aee10dc36185590abe13cc74046bd8c1e2aec7208d1a8d77087c642467995e2446c2bb8ceb0b82156421c90c28ca322945e18963118a11fc327d13d0c3517f655581a10c9e17f4564464f95e20f3451e8aab15be068454c860f001a193c45285311555193e48686391b1e258c0ab8d110daa10e436286c30d0a45ec90484b7240e021a2feca3d15322b7c57885fd0a1e14c46bd90f3114a2f0c5798abb1b1e258c46281571a223a6c67586d5087228842e085770b3e1564359872b22364a5c36245fd95aa1de42e7cd7b15e5153e1ad8bc68963129c5e38d2a894f0d6425880fb1f5e2a141a98a5715560d6c5108a6f070a) (ReplayFast.packedGroup 6 0x274c888480f8eda44842cc8efb0e72242458a83431d3e0d5c007801100262bdc4598c611216303c44a8039005e021c3a982cf168a020440788f50a96199c4b686e4968b1db489080130022003c01c80870dc21b74142915502b5203e1678343068a093c72887bf000202ac4078327047e07d4332822f04f90f8618182b904ed0c7674f8357001e00440098af71166166477d87391216303c39683e1063a37c48d143e18b323bec0098011001e00e40438c5d123a0f8458c827703561a6434681f5120240cc45f4af78eda2bda58dc0c71635156e0088013001e00fc65a856d0ab615844f387491fc12ce68d1867f8d2619fa598c5990e6a3bea58cc0130022003c01c808704fe09ec1a5835703ea273c6908e9e8b3316643bc8fa0961733d433745998ece003c00880130eee16644808b1916160a1258cc69500792c2e8908665002600440078749116617de2d78d2a8b3316648888011001e004c3bb801b0bee0a1458589b722412c2e008800f00261ddc00d85f7050a143c2cc9111000e279c2e18d190ffd17de58585f722412c2e0098ed48bef0044009800f0bee2474200874918ba315c45945f78022003c0098777003600fc2fb88bf0a1e1664888852f21e622cc00380fb24d222da2cccb0b0e7e2c2c2b78fa10aee3a7c2b989010022004c007877700362c6414285991dfa22443bd80a48b330044009800f16621ddc01c877b0b312cc63a18b0a9633003c00880130eee00fc043803d0d061bdc8944b0b8ece2c2a588cb31161d2c2e008800f002644846fe85231ff92c262e18d06960f1a3c7494a038b6a280a57bc7492241280e216803f0112023404580391f42280c34e849d0af6159c2be877f1df6444474f80a50b5e34dc4f34a03811a022c0448a0315eb18cc8d14a03811a0224045842d1406444400d8fa1112a215c01785af190a16ec4f382a30cb246c46c485c30d421984142857d1df607d410f8e9f139e2e4c39e88c7121624444848615127e184c6078b2918c206e428690930fbe3d1c65184491d61280e2b385bb1b1127fe252859693a7148c60b49cb800e49ac97791a2865332c43fd832907b926ee1d283450eb603cc2e08bf1176926de22190991855267631c86eb0f351c162b6845d0ac1002622e89ff0e0a00641fb8b2f0d022c34171800893170da4277849e8aaf155c0d6825692e3391443c414b81a614ca075c56906aa03ac074814702961dec748496b8c62399c49ed0a90d01247e7668ee1021a445a48bc4d7067647fc2a185be88a728842298a8491c3031c0748533155522e64f280071401224617b850f0086070c30d88c71192205c4428d8f1a1211f43338f40910f1d2455f486387122dd242cc28714fd215684886c2902329e450a8cd114c51f9e3f481248fc318ec1f98ca08f971d24509479f9ba22aaa3c9cac90c871d2c530419d953e0674298460b87020dec0d381f68b073ebc7f8922489a726fc5564487950a2aec51084538f3e29ba1e5c3a514ed043e7f8834280cb019409340ed8ad2146c3b3877908a61d1c3de8bc1021e121c1e585bb0b5e03b439686390c7618f466d8545249648845b984650c12381c8d040ed8ad2146c39884d30bd218240d6855f08c610cc2a280b701d9134e2b4851b21ea2dcc23180bd086603b2254c51b0abe15640d684a88797114c08786310777382c642410f8ad2114c3de877b0ece0eec1e5842d084e14d4306851b190a086c10a865b18a237f4396810f184246821e5c453127a32121ddc56908a62f043de87790ef61d9c3bb851b077615142d780ed0b7632140638f1f002a005c05980b724422dcc3988439212217043218b330b062a1456a8a2114ae29bc0e183851d5632a21ddc4530f7a15a45e087770776134c5be84590ece2dcc3bc85af0c1206a41e384210ef60f2c302c30106f90f2e5b985c109a62df421c83cb0b0725ac496879108531d2c5358c2b14cd0eee2d784530f7a15a45e087770b7a134c214858321ea42447db860d08421dec3b380750776043c05e800f0c161c9c1e243bb8c1a03cc26987670ef21dec2b4851b1bfa484c38683bb136e20fc496860511a5182e07987670ef21dec05e837d1c860eea302c74b0665160e07987670ef21dec2e081ad0222182404983c91a520eec4b5892d107e26da1ddcaf1150a2b5452b8a6f1f5e333c42c83ba89a715a4269848a88a71ddc35186ad0d2e160c8a08c850ece1de43bd85690a36114c2af855901e6042c08685c10c0a238457646058b5e01bc717860909e62ccc302445380e61d9c2b4851b11123dd422985af0c161e4c3e1c78915d91e4e909921107fe37f23c4c74915851c3618c8cca8c1716bc3b385d79c86175a302c51b1ef2484c6fe45d79ca629ba2c1c6970e821ab43bc87670eee15a428d8583091616bc6428f6124561cb42eb8b730abe387c44486c32341175e2c18c850d2e15a4356848b0e8248ac39682190a36013c4e18f610ef61d9c3bb8c89011e093413b930d2341160e34b86ad0d46134e26985348aab48ac03a45358ad2146c7c18b7289a712a404881ad187243d2254c111002e124e2dd84328917146c2a280ed0166005c5b9927f0abd121e7858b9519de043c2d786091c7213ec132910488a715fc2908f68887b1b3482d441f955611bc0d08d4087fb1ffc56443cb9ea629ba1ddca85070a))) (q (q (ReplayFast.packedGroup 6 0x1cc44ed863f021a05ac5aa40f18ece0c4c1aa83351f0e3a3419b80e701be03740f280f1121e446c3988635028241fa06ec31301b90506873890f2236344c57640f18ef21d9c56a83551f0e3a345648aab0eee2bc41898abb01e21dec3b38a850ef22b541898355066e037c0738f871d1a0cd451e90d10b7e135c0f2907f121e18d432c8689086d03c646b8dd915be2a6428790f280371d242998a9c80271dec3b38a850036004a06ed0dd1b99006e3bd8767150a16bc00d402f9c720da200dce8d00271d2453b40119b523afc74d400f805e44840088013001e00fc00d91eb05090296193832302f20acc753403997ae192c5d7832702f20acc837402fa346003c00d8285080200bc2cc8efb0026004406e80a512b2273c3a88039196a1e0411588b70e9222cc6f885af0b660f7c1f1891d01e2050464b8e9e81bb006c14280110026003c01f91a30c7203745988909176e0f340098011001e0f843a4831d116616b47d040dd8daa267a043d1810a61006e00d9121005e3bf42cc8efb0e7624444848b29162a33fc3aa8b348037166477d873b1216303c0098011001e021c45f85991df600bc77e801b139e1cec10283231222242440c8b150eda029411a8343079e095200dcc0b0b323bec39b8909162a006c2cc8efb005e3bf40078013002225640529283116e0c4c8a98d391635006e0098011001e021c45f802f1dfa166477d8959014a1cdc4888d8f000e199401f803903ea41fc111864d00e6101c25c876900361ac43b58fa10a2e468c24d86c712021b540ab4087805e3bf42cc8efb002600440078087123a1cd448589111786206406e82350a66031c0a7895922a602940fa825505ee056a0a7c0110026003c043891d000e00bc2cc8efb1af6101c8d186330232198425c8073044104663198f3481bb001c4f38013001e00444b440878026003c00885991df61cf44848c611406240462e800713ce1dac7d087ff21aa30fc8d1403d8d1a18c4340402f8022004c007803d2242001c4f38969007a44840098011001e001c017891d0b7612e42de816b190a2ccc8d1402f8026003c008802f116e00f489080070e9a279a017c013005e23cc4e7822f014a166477d81190022003c67b8739018e242c4848bc318c214c404388bf082e24048d78e9f19da34341944087939e08748a9402f845e02942cc8efb023200f4890852f01ba0044009800f007e225401c8857005e32d4043831f234625e43b4828500361ce467b8ec31216242448a8d7b192e035c6078b150f42101c74f8343189208f411d936b22223f3484f86330cb21984352826d1202463460c85711f4104660088013001e00f4890800713ce25a40a785991df608bc0528739122a1e8406e83d707b2064401e912119ee05d40d98909162a242c6078bc3018e0044009800f007e225401c8857005e32d40438343068a37bc8d180ab023225e474f8285028208ec1a889cf1892138a0a7c5991df61ce448a87a112122c544858bc3007a448467b80c70022004c00780dd007e225442b802f010e05e40a78343068a468c0cc80ab12f20a1411e823b09c73b6427184e717690ca6888855b1f41053e06e822f014a004c151838f0556273c47983db235e3a7c0e185b71f41037601e9121029e444411780a50b323bec0088013001e00fc65a876b1f420ca448e90d517c6037474f85c11a190ca611780a50b323bec01e91210cfe0e5c3b580070ce21ce448a87a112261e8c4858c0f002600440078fa110ae00bc296880f07a20f3c30d832902b71da40ad480f807a448400385991df619fc1cb86710e72242c5e18531080e14cc60780130022003c44a802f06460dac0fa909f15ea198233fc22f1f1919c64e7800f1621053e01e91210022004c007800713ce151c1cb85991df600fc44a8857010e468c4bc82850e7224444848b2918c21dac7d0812f0fbe170c2fd814e807b2cc44848b15176e2444594867f1f4208bc01e82850ce21df40ad4671814a0e942cc8efb002600440078895005e1b5c1f083450e9206645da866b09c6152411e87c4807b08bc407803d2346004c008800f007e18e44cf403d8ea20f2401e80130022003c338870b0e9622dc3a48df1116500f63a880110026003c01e480f8022004c007803f010e2ce233fc5991df61cd44848b15101e1d541a191a3001e004400987491166274c630803f010e25b40ad867f050a199c4e5854b11e9274e3a9880e91570adc13d480f845e0c742cc8efb17a20f8669780a4863b004c008800f0b8217342e391111166148c06e422f801e004c00889590026003c00887811f421db48908af70b323bec39c8909176e0c7445989130f4624446c7803f010e0f848d1822f0cfe18e4407911101fa22aa407c011001e004c00d87811f421db489083cd049e225442b80870a462e1460b803d120217043468c470a1e2e4445f81bf24c21c7c74c882a845f166477d876d0e72242c60780130022003c1178b49060616bc58c891c87c31db489080130022003c4e9431d8022004c007831d1d3e0d5c4e78af711661db48908039010e203c3a588b706f60f845a4480f801e004400987811f42166477d876d22421ce44848bb7072e203c2e9875b13a71dfc4b6801a901f1db41cb800f0022004c57b88b30f023e842cc8efb22421ce44848bb7101e1d6c2e085cd11eb) (ReplayFast.packedGroup 6 0x2aec52b877915aa19c43bb81d701e6153445688b518c621144638aed068a18541e8874283af161c02586ad231a377c00b81d7012211b41b446718a5e480a32ac52f132e1de49018487932e371c0098486839f4a9c36781ce89870c6c829432b9d1a004c3b3832b10750ffe6e3804e86570cac74681948657195474687670eee1dec009832b09860ffc3388e8d00261dec19587670e92130e2468ac887ff171c5628a1301aa171c53b81c3134a257c2e983cb1d5a0e441c7853311522f0c3d088c50ff64cd2195c65509863a343b387770ef6093c1ad88cd0aee386c5e3832b07fe215c2e38a77158a2a2c56088958dae143c20b8d5b0d9e1b34328853090af2a145788a9903422cf42878b1d169e081c33fc6cd0ca10cae746832b15e22a6420f88c719d50cae3a48a77158a2a2c5608abf0dae143c20b8d410655195674687670f3d130e74687670ef6004c72084c3240619fc5398655153d19fe720867e89873a343b38013098620ee2cc8a48901f2b143a48af087930e041bd81a70791130e746876709861e7a3e5c4d12121130e746877b0eee1d9c0ca835b1c82130c4af89e514ee2b145568ac915863b6c1d287cb1786303c2988407101e24b44978931107e318c3d187a10a9638946758e850c26312426d8ecf224a113a407c35b074a1f2c5e180ef15821a5c4cb86390cb22a2c59e8abe8f972b14462892b19d603bc54589971581130e74687770ece065472084c3115a231486b854d0c2a03cc0d98ddf0e923c1a261c76721ae1dec3b384c30eab1d2454244c386ce3a343bb8767032a2f0c29884071e5e2d045f288691c82004c3a48a0115e22bb43a1838f0986165c0a6853d0eaa054c3f88795098239242df8adf00de18cc59d4755877a350c45144c389860fbc651888d094a141c2708d8b1c191d0e50089c1178614cc607836b06462b7c0fa86a318a11bd63a48aec8de720f445689ab22c91aee6058bc325f119fe3a48671949229dc55e8fdd14250efe1e083bf001d1806300800e8cab283c6838a9a8bd3294c5038a4b148214ec52145ab95aa2a1429d8af08b331d2452b455b8e922b9a2abcae7150a28f49418a6e8aab4304684453d85364c12106c20d115648e2295c4570842125a294c63b08c615642f584e38abe155c2ac44cd8cb6196410f842f00e9119e481800e88b718c434584378bd2095a201ca8d0b8e2a621ffcadf1596171c55f43e18e9a29721e7c3b706f50f1e37c83298df6003a18ec3b7001d0c2e396863b0c7a116c19b428f8a5614a404442638ac6157422e8590811706bc41d40898112022a046c34b1c621552045c08d0116003a01fc77d0d261bac31c86c50d8608bc33d8e2304860fec01f830b063a01cc142889b04c60c6c398911b051e119a18ec6930c721bac361822f0cf60c2c1148af30efe2a1403a879b162e29ba185c0710b664242147cabb0d862bcc03a9163099e13347208e7309350a1637586390e521334361426d8dea1bcc007422f8c723e120adc74b0e9a2aec0038aac829f0adc18540e395c6141451c40bb8e961d3405cca85000e29da059c033006a0d1a031c6a5185900b63a48a488037321429e90e480270c4c3bc877b0ece1ddc0168015002e038c33280bb045e004c29080e502b60cdc4b280630e821d0c0398545210610cc0b08fd501260f22009c0bb045e004c0718665028200b43b3877b0ef2006c189828f262202e405987270e62053c1e480911c0e45242ae8573205903c620b8a0c8177038c3328141005a00543bb87670ef61de400d831311ae09b402680bb050a1c9c58780f10c6630fc00b80b9066e1d043a183c90cb202447ea8c82850b050413680bb0ef2006c3b380e30cca390418988d7009a00b43bb877b02ba02d406183370e821d0c2df84d509ae128461f8fb911a62ba4496892f18c61e8c94591e68177006c18988d7009a09b40a0802d002a1de42938731187e03c40ae80bb016a0cdc8a987410e8619542df84d509424562078c28516a9038e0a0802d0ece0c4c07885270e62038c3188ae70e922b02071c0f1062600b42938731028200543b387790036004c0ad828f018e4c44071831d16aa18e450c8ae715462b3456081c30b8e2faa18ec0730b7d0a3e0a0802d002a1de41898965050b01cc03785be82b708bc016852702821d9c3bd87790626100c2b480ed078e41fc1e48381012602ec6fa40f182821d9c078815a84db00b435d840281e31de43b381411c82006c0788012845f00b400a8313161e02d496c8964829f053c0add0d71559053e72080f1832a03c46838a2081e325743e540ef8eb61d2436b8ac4805b1ddc3b3877b0ef2006c189848121a200b464285bd1ec216ec14982b9051e013419a833b122e053c3a087430a7a056c33187310122381c00983ff0a2e43d424c8ad91c8216aa016c02d03ca0ae40a780ef030e03c419b86350e8240ec32c40ef829e03bc03a833712ca135c3a0932e8283001c24040f180de061c4b2401b86260d5419b80df066a3e1c74680e701ba07940a782b900ea1de43bd876701e20504720815b011e0a7c256863f0d861b5400d875b0e920f2a00dc92d1a4e0c4c1aa83371f0e3a3407880c70035056e189816b0e4e0f24587414f811a022c044859882830c4c1aa833701be039c7c38e8d0aee050404680890c124b3a0a0c3130a4a)) (q (ReplayFast.packedGroup 6 0x136c3fb88b790ee113a455c1770c29229e54a867315de2b8c30785470e6a242463087ff158a001c8b98c989143147c2dd8c8524260a4432a84b89127001c562419f80a203ac0cf4887811e0f22372c7af18ca10ea03fc07d00fe1b923ded34703b519ce3b387bc8c5b1a54766870b0217042c88340eb86aa15dc075862d1a79100620086730216157a41ac63903b51ef6578923d02821ef2418c01908c625aa29fc1af0a7d1e7e0e086188f131cb468f84008eab29041d28a568a9f15fc2a746238a4615dc08686228e17262c61145278e5a0c544e54481950a2b5451e8e6515310e2e5048a6312ba297a15fc463165d076e0ed8007090246820edc7670f8506566b38618805b146c29187670f3e148c0ca877b0ece1cac24285250a4e146c38781db057e00b4307870b0e9228f457391bd15da0bdc1c5829b238e436474e86d503ea19e2385cac9158228bc1e586d716a10afe3aa8a7683b7076c41886890cb60db459f8d611c321a043858439057e1e245788a57147a2aac5648a9912f627045008a8505ee143c82188a5106a217c4648f2f16821ebc6588af719d51e26344836d0f1120c64188dd1005b20c444389ab005a3f643a48a8a9063295c51e8aab03423f5c56f41958ef206523dec7491589065629181948f3b0e9487b42ed85da224c74d47419556324c51044c3993a14c40788a16888b121414b911f1ba50ffe5398c9d14150a5e242829721b10cae37e86ff001d019e05387770c660c04344832b1a56019c3b3873f0ef20cb418b85250716471c74e89610caa321a1c5c52519060462196c633111204647c086c2862f15642af81ad1c3e38a4304406786560c043bb80130ece1d0439f844500ce121461f85590abe0c5c782432b86021a243bb85690a3630fc3b3832b091626cc009838a86571a2431984270a6a02f463781ef02221b24362808f22b90c06053877918a20cac1b685690a361d1c61f832d060222aa1b6c6330cb231449a391c700263cca195c6330cb2314421383f5268e004c45b40a781da1a8c3bc87bd0656029c31a836d009e0ffc3ce8c510cb20fd445b436d8a4a006400b857308aa15642af81ad06d90ffe0768aa501da1a8c3bc87bd0ef60cac695804f0f3a20c2135c6371a59029e35187bd0ef60cac1ff84c3014e03b4695877904d64d1c418426b86560ffc05380ed0eee34ac3bd86a30f7a1de46e38573114218cc628865904d64d042159091125522860768d2b10610ffe35187bd0f3a0d4c1ff40a78d461ef4076877b0ef2029c0fa88f4898703b4195877b0d461ef43bc84c30c662a940768d2b002620c241bc767001920c653f8acf14362b0c5288fdd0b8e1d9c57644c38d46130c6968088891b090c5c2432b891a03b43bc832a891b18c43bd86a30f7a1de407685470eee20dc3408e6711422db4114848513164d1c09a8a7f139e15642b188310112452405e91031b46160c2468bc3181e260c50189d2906f1a8c22e80ed0ef24d1c56780ed0d461de43de845d0c62196c0fa821d014e4d1c41b8d4b114e281c6538a08914f34845284837906e229c4ed80a70ece2bd257bc5c51db12bd62c1874b26ad029e5398a4514ba0e1460a80a694071d2c4edd2f114b9274e63c935714dd123641e90091592123456a49cfa2624afa4e5c317225624f20adc15b14bd12a62ac855f095206b4857854493571d2451740c5818a02224cfc5c7159d265e6b18a68931715cc34a845d1e7e13ec271417f8626454c1c080b502fe0372078c0f1141d0e761cd839d070e443a4b6c6331d3a32fc48b493d927a19ea466c06f1d3a47fc18a88cc92d30d449614965a59a405a4acc615235a184a498d2110f3613d463d492f948e391c2e6800714ad04d63188134925700bc1b485590ac2024485f40a188c6028246cc8d914e124769418ac0921f4d047118c7a844318dc11049038c6235b2480c315062e022247acc51154923ce1cb8c0091af0bdc33c45f3800e33ea2f8c5f10be5234e9888336919b0c4c18b90a307ea022245fc8b70c663a3425c84f5065632ca45bc6330d924d041958960916b1a5c3de45f38be6003a18dc31b011122ce00c863d1cd10eee1dd831f115716bc45543bb8c660eea455c6330cb2196c9a08961113731ec27a86c48e132b7c378851d0e120a6c31986590caa31ec4e34857884e1962378c63301ee30fc32c831b084e0222377c6ef0de2003a3a1c48523651c0e36c912d0e311af63c5840f164919c618983808cab1cac2fec6c509ea1b22243c6f91c2912162938525011111b60ab8a84826700342c5401194ae14bc387860f00222a6400686951d8e15cc22e804d0266262c33d401194ae14bc3878a8508de00442cf86970d1217f457640118a1e11bc2978a85144214ec46388c5102e221400881a10015004652b8a850c62004409a8a3c80230bdc008413185a2390207dcd2b0d790036356800d155615ec3a3800d15561dec54280ed0ef20d6c51085af15aa1c0c55d400d801a295c3bc8ad50a5e03ec1ad8359094e2884542857301aa2aec09880fd0b0637cc7468e4081f714bc006877915aa11b469580fb132e1212236cdc7001a1de4720846d0ef62a12006c00d1eca2aaa006c77915aa1dec1a98dc7157614bc2438e41001a265c168448786a61dec0098a6f090e14bc6958e5488db14bc1e686551b8e) (ReplayFast.packedGroup 6 0x45636a89cd128e2634021873d1222242448a881912c62c543d09009059e3f2417882290d0a10e4231847d08f60c6c26f84c5147e2bfc4318114828329240358a551446001c52b8b6d1492291c39e890914a22c5429186d51482001c52b8639201208a4342846323c64b72035c35d144601ac24581408a6b08ac74682568917281c520848b1486010c3b8876f1496294c0e185e9118e233c3f188170f420494684833f1e61122e34a87470ae616045238a4b12ba14d2035c35d140e29042458d2b149215bc34d8a431a46291c03586a68d371a6c52587710283050452b469b940e29045118a4f091634ac524889114a61dbc2cc456f9446293c1ae8a0714821a6c5218f23148e1acc2b78a4b11221ddc52946b395d61d1a34dca4f06ba290451186b3148e15cc34d46b3891634ac5248a070d661dc42cc46b394821a9e5848a4a8917288c527835d1482122c2bd869b8e8e1a9c52992910a6b1d9c52b448b944629041ae8535149e281c5218f23148e15a424587470d661dbc248883a8a6b293c11a8a07130e290c0218f23148e15a42458be70a6a1a6c0798a530c5318a46844b6d8ea21d547868a4f140e1d243a58a51149228fc31c873712122edc58a83450eb62d2c07985c1148e148c2b18b4908c61e6c149831b0c1505063a4874b1492050412b420d848608325b0d0af06de10cc2a244018e5610025aac74b04ad2be631c91e28f931b6c3e44aeb8eee1aca4c8ca1301aa2a72495c6011f6e09e400746838fbe2ad2310c66d059a19a2300c5ff0c0117ae0ed8aea8bbf066431090410bbd09b62f585ef001d025e13680970d0524362fc85f5001d019606a8064886f20d42af410b906a157c2ac810d021610da41ac72b15f212123dece57263d1d163a281a500291d1693d81a502d518b63098615098e32f2315c6d90e2230a47ac46238316054a2cfc6e117450e2e21c87de84af2dc43bd8a5916c2095c34a8a5b173a29743bb8a6b0d1229945aa8a6300161a5c512894b13a226445c8838b074a217447e81570dbe2c6a1c5cb6104ae1a545ce8a5d14b61a2431142578ef6095a132c963195d095e52c825714122db41c582570eee2d843bc859f0ae61174495804d04ca20d45c2459f84ae1de4531838b0ece29643bb8a6b1412296c29d88cf0f42231c6938b9d14ba160c7988a69144a019c1a98a651d6a28fa1c5c257141229643bb8a6b0e8e1de43b38a6314de160c0e1838b0ae6296c027853b118e233c41f87a11e620f6c51282e9201609fa12bc77714d62e7452e8b6104ae28fc2cf83551d8e297c3a38a5b0b0a298c287876714de25448c988c7268e188e6938b3d14c9095e3bd874516c21d9c53782570c5a148c721425796c21d9c53788b50ef20c7c3bb8a6b173a297452d91850c720c0453284170e922984311890d04ae10e45e2862a8e8b1de4531877714d62e7452e8a5f0e8a161c52d87bd0a1e2994879841714c214c40038bc3174a29ba3a2cb9d14ba2d843bc8a5f14b2298c18f81170e8e0d6c3b38a6f0b9a3b6c0ed86390e8a2ecc6288e970daa1bec5c390811c1d2ece2378b611296297c5ce8a5d0ece29bc53185cd0e9229840ed86390eee29ac51282f7063e274453291b70f3a2c741c7840708321ecc3d485b1008e40bc12d90bd1a2e204a3a2c74706b60c7c3bb87450f7b2e743de4ba5918a25425b6cb6d14bd1d1652d8a6b14be2d8452c87790ece298c537850f0b9a464c3098639118e232440b8d8f1d6e1d1411486d51ee61a125cecb4516e12e4e303808897231b742e8846f18221d125c1c5d317f52dd6344934691b7192c0238d3b11b51c2e34a85230e152dce52f85c3237d252629980c706aa3d3c0a381b301e6252430d4221885a145c616866300e608825b6cb6d12ba2dc63b38a6e96df18d40444b6d96aa298a5b3c74914dd2d863b38b6096c7296c3ff8a5e96c329bc2fb8e42932f390c53741df83be265a5aacb510ed629ba5a8c5ad1c85092e06b824a93771b5c4dd4b458b5e390a59fcc611699002e20b86cf05ea002c47d8cd68c4b1b3c1018eb8801315cc5fb804d1a4a1a5422e849d12560024312851b1c592cee10d85b69673437c10b80e4966717bc086870496630a240f04b2f8ba640c2596c0cf064d1af6325864903fe1af258dc2f719623f1c4da87bb087a2caa58cc63b0c7a492a4e9c1ad22310196032853291434b7c7a641cf80be073a1e1c00707851f86003930a8d5300643f0461d8a4a274a258c007096114a629286a8815f02bc45045218a4a14a20b7c6f70c3902be057828e81cb147c0b7408981ca02220aec15d011105860b0808881c3038404440df81be02220b3c167011102de05b80888187030c04440bd817a02220b7c521011102d605a8088815302a40444017802e05ba0b5c01702d5044e00b8112802b00540b54111802a044258bca3514322a445718c2514f92c4622c85750ac12bde2098d7a95eb13146bd45d98bb22cb24edc78f0e130e843df43bb8e120eea4e9ce3b0ab1273e64c8a8a939702ec52c49af935e3694044411b82360d1a4d5c6d719fd028e78780a2931736447b549838e9646fa1ddc3bb14ad25ae61f831b86320c6a051c00f0df2028a09dc56d027503760c38c850b5e039415c80dc9127151c30785c3112645ca47ac3af059e1d6a0e2c54b0a6218543098e25038a)))) (q (q (ReplayFast.packedGroup 6 0x28f456f800914ae04c4573877b150a2bc4102881d1fd908060988d2b0ef22b545558ae700121ddc5788e550ef62a1451e82f715be295c1028a0112f62704426823516ca106412a86e5102a206c60587a30c562d7a098c7770261061618d87308263014434a80090ef22bb431c81310e6208ac12b80f70636115c49e413182620394397805115da18e43bc80090ef61a54115825705360b82098caed0c722bc40048a57147a1dec54280510d2a2b7c102813108ba15cc6118681127a1be43a082290e0e3fbc08688150ac2303c29f81a913264a7c12b413195561dec3bc8af10012295c51e8a8515be0814028846f15aa28044bd89c1157604c408b91bd1d1a2b247208edb030a349c40b8833168214c47f787af045a3f320c2ca851db628f417b820512f6270442e88c719621854706850d0a0e06141c783d1136a08c46048fee830b28f454282f7140225ec4e08cf116d60dac1d088150f760802098caf1150a295c56a8a2102623a3412b838505ca217473e41319c82480a041c45706350026028813100121dec04140099d8e1ddc004408382621de40288ec701062b541688aba82632b7c028877915aa28f4500897b13822b9c3bd8a8502620c4c2ab8583046a210441f8d8f10322ca442e843b0cda33fc27282c9030a2882164c355126e19cc91b8b1a82631dec542877915aa28f40988a210026155c2c1883f10ba06163bb8f3115e104c60988013107504c61aa8fbb1a55020e55d8e410026114a028c77b150a0b2452b808314421de456a8a9900a22aec51e877715e2061456f813120d106163bb8aed0ef22bc41648a5700262a140418a2100a22a6456a863301f6061426687550d12210c2ab40fb8eee2bb45788a9916ea03ea164caed147a020c5108a9900861de456a832d0eee1dec5788a850592070c44587e9103a1e840938c25064239f2164c08314421de456a8a9900a22aec51e82c915e2143c3d383fd1d350b2651e8a9901062884021805115760db41d582c888db13ac57343fd8b022b9a196ca99147a020c510877915be0814196436d8872110c5838ae6865b2b543bb877b15e22a1461287551035020e3bb8779065a067c52b8a3d0afe014456a8a9915762bc4576850f0ef62a1417b836d15ce08d422183fd15be18cc23686610106101c7208bf288db28f454282f703ea258412a86c5102e1b5447e846c87fb08d41dd8f4b1a8d0db63bd8a8515da2bc43bc832d033e28f40288abb15322b5431c822b04ae16bc5648c8512ca1b543cd432d955601443bc8ad515322aec3bd8a850eee2bc4576850f01f603ac56f81a121e62b247468257062f14c444f88a517862c544b188c5199e34442a48cea86032b9c69583fc81f703ec57340eb8d120db2033c4071d390146028806706022aac0758a570a3615dc3bc8a3d0eee1dec5788aed150a0bdc1968ae707762b7c2d78316877708d41028e8b1da50cb651e877b150a1ddc57882f715da03ac52b83bb040a0cb4233c2570b0616aa196c6390a3615dc8f180f708c643d45f181ad10c2119a180c0670ef628f43bc852f15aa2a643bb8af10a1e2bb42bb805109020c043448ae71a5608d418b8013129235d42ab431786021a243198777065a00b418b44818a5e0684298877715e21de456a877b150a2a6456f800b0a5e068451e8a0112f627044528bc31b1e231423684810d9a18ac5738fd70021019e3bd88810ef228f43bb8a21150a2b540e18aab1532010c500897b13822bc4576850f00ce2b7c0d090691d36220c445888518162f0c3f4881d0f4223f43128ee51d12049c94c8d09184a3cc423680ab059607e42738ed891232b546238af0910322040338aec910316ec440851b0ad243d42af81ad16c1220651e8a210a3615a454c80430ef22b5421c877715e2143c23e88811116258c5bb87e91192388423184330a8a031c09180f32172157242ace8b11bd0eee56f8689077520ee72a825690631b1436484f509711dbe36a81db10aa19ea0f5c68103d624f2170c37b0c160f24170867c827b1a842168be7027a25d22c0c4070b0104be049808f025e3aca3aac7a30a75065655d8e4103291ace04483368d4f29fc5498acf0a76286a34dcfef14fd16ae1c290f68853244459484291c41166634488308b031a24731456f8b562a62275c6eb0d890aa638c872105520b1c41540b98b86173405c4221885a1a842bd84a1093a13ac1104501863646ca178cc85043e0bc419d872d1202122e213866085e3321410f854305e111ee1898c850b5e087c48b833b05e319846cd8b6e828317142808612810b01cc04241159d9a15d4086845b0ab101ae511806b14aa04545278141144601ac52a8115149e281c28286d50ed629545208a23149634342e087690eca23cc52941418eaa3c3208ac11500d6295450381410b320bc41aec76b14950bc652380fd182604720a0c06b14aa281c5208a23139a251c4c6814114a60bdc178876b1496070c600873707460e841cc8911122624546c788190f461e844c085e906ba11ec0bc893f0b8233bc67b8a4488f719dc7a3906316550d7622e9085045225e452842f18b3204520a0c1150ed2166208ac06b14aa292408a8b9b140e001c52b903714810456523806b14aa288c5208a49000e295c5b686d50eaa281c0a08a510c72368c08a8a431dc215b45298c011495) (q (ReplayFast.packedGroup 6 0x67c36a89c50e3a2e9c0934317818e026404d888311162f0c3f48127138a03a46b489dc82d31cdc488881901f61ccc127809d013225fc12c8ecb045207d40b4873b1222258c18b86b906760c4c48089d108ae25e425043178c72026404f86eb0d223c4c3424301884215120cac63908c61a142ac89d30abd05a60638ecb013203ec127897f00aa015c03b807900f6014c4d6809b0e76242c4898c0b1786301409389c501d22774800809d013e326c4ec869107fa27e207dc6890d1627644fe86390132027c39d89111032258c7658ebf08fd00a65c6847c802318e4802400d80521852004c77900122b5407d877715e20c5c008854f178e28840768359150a070c0068a990a1e0652008c41f15ce1ddc004824f001a1dec54c80111576110c5788ad50a1e2a144e08a011592390418087ff1aca06ec0e188b10db61b640b4441f862e03b400443178eee2bc407d8ad50012093c555831719e62b7c006877b15320684542850f167a2d3c005867e862f288418b80fb0012129c3a343178eee002435186ad1532107c463877b0add03ee3bb80fb0af62a6456a8af10a1e15fc510877b150a070c2b481958b5e0652180cad5159239043ff8d43112103ee004800d0ef613ac2bb8301118e2aec5428a9915562b543bb8af10a1e38345648e8d14de03ec56f81a1062d0c0655d8a9915562b546938c63083e0c042c0853089d72a64004858b09d6231c053841e89d728843bb856e899b49ec2b144c5937a25dc58142c985060b22258c63909d512863a58a00892317344f044819222258c77943bb800e2692099c41d1cfe113a091c73512162f0c5a08d7b1e5e3f32008c5af0ef6048c00380091a5612c47468a6f0eee160c2d68a8514422aac578800915aa3b4400881328247001c0048d2b0d2e12c47468a6f02461ddc0ed863915562bc456f85850b0e2b540d08a990a62227c4528b1512c6344421c868104521dec08742a9884241b42a242039b4a02220dac1670701048e003812315ce0eec2d685af1692080c6cd82a9036a34ac10f821b0e5a18d45798a3d1e1a46f41cb816706f90eee00381ab07760022091c6310246080c9644123800e179c2d691bd1692080c6cd812288a70c6c1c043bb8d4606aa154c6630407101c00385ad0b5e2aac101863119ca173a10ac33b018e2f52101c491036b2d2410a80070b5a246c0b691bd02471f8457641118a0e1714309405d8e5e4114242404995e62bc439a89130f46242c5e18c0b0c8a1e1456a864b0c9207d42038111040613fc28785071532012452b8123144206fc30a85c1036a01742d78e4080bb159c02e41b595e61cd43c2890b1786048c510814b1555017635583350696013424c84a108ba1ac2024c1f515e61cd44858bc3140227041028ee3147a0c7c54c8171080e1cd448987a3180a24445948ad51402270455582510b26017428d85670a8a32142dd80c7060606d45108f7f037e24fc5ca85c9024e2b9c0248be91b7906d6229804b08722efa02ec59300ba1cd448987a3121231844888ad51402270455d8e410fbe389430a83bb083606d45f4886e84a316bc564420395e62bc439a89111b1e1c641fe82c700b6242c605864b03ea244c3d18bc3079a28044e0861b0c2606fc0da903f1442020441682f91fea295c091c34d11c20cf2088caf115e61cd44858c0b0c96192448987a312122c544888d8f0f0a0f3456a8a0112f62704088805f081e131474c91810c360ff481f8191058e27bc3df8081105a0be40fc82510f1e03d41a3411195e62bc439a890b1816192432581f51222363c5e18785079a2b54500897b138204441028207147a0aa43d9850f0f5201240918ee31555048e2878a9912f628043d98873080e1cd44848c6112222ca4297841b07da080c06381231442114c1818c8488a70d5c02589fb04ee1a64114866d15cd048e39a8913180a242463081231221080e2d78ac90fbe2aec86a85670a89048e2878a9912f62704091812701e606e43088f471c4a2fa455d8b9515cd04465788af30e6a242c605864b03ea19244848c6112222ca43c28ad514ae114c10183eb08160fb44809151153245f419a808914420d2c710811119722aea088ccef172a06b408842038a5e1cd44848b151222363c500897b138212041a5834d147a2884101893b0f6603d443983470836094489c448183ea14bc1e68a0112f6270419e80c701d2120451087b310e6106c28782a9127603d4603448185463212229c78508a62bca233c1871fb5114e39a890b18161924555841114ae192c5558cf703ea28044e080c7067a0d2c1a68a3d223a288221dce0703610ff639a8ba90e410eee2278e7f08350eae2e4901c86eb1cb43e3436d840a249c1aac7b70f66214c3d4837507250cb6070854485cb00643208830840328745408cd1156d04c635081310402076c168c63318a2258432c82c991361b22100c1310b5a14d2098c00900262d52028c63318a24d0432c8c7b0856108c049865f1061002602880090d422bb4319865b0262004c929883a826328f43bb8af100a200243508aed0ef62a1417b86330cb607d432c842308561de40988a57117e119a098c6330d4230b2004c7770ef62a1402882010af62b7c0988ae7147a002452b8af115da0bdc16488e705a2095c67f83bb0daa1cac71580e485a300243bc822a8593) (ReplayFast.packedGroup 6 0x26c1ad89e90ade38346c688c713b2318c6a281d6813b00a44fe80991a56279403289dd13c2027c04d89e91876383204dc02913fa026469589e50ee21202032c02913fa03ec4e4809b06a60d6c4e689c501da019204dc02913fa03ec4e480ed018227a404d89d5005227f407d89c913ba05744ec809d014e27b20aec02913fa03ec6e389c8818300a43bc89fc813b105c02a805701f6027c3288b3c813700a43bd89fc8133057401489fd01322734009839e813300a44fe87790ef6026c04c89dc813727544f4815d01f6272401489fd0a9e03b44e2895d13c1026601489fd013a1dec4ea877913d2057404d809f013227842b786190922233a04cc0fb139200a44fe809900f601e403b80570136014c02a80a71b8e22d44d689d9138a105c06a8ef30fca049a04ec15d01f6272401489fd013a026404d835306b60d644e689c513aa0e941ed885d0fc620fc81b89e101da03044ee415d805214d44fe402980aa015c03b807900f6014c639802913aa067c3bf89f88053015402b807700f201ec0298029045205744f18b230daa47ec39b8909162a365c2c289d1072e372a0aec19f13f21cdc48a87a112122c54375815d13aa107c1178a0082bb00a4114815d13a224e43b98a0082bb03ec4e48693060e0a1474986eb0c7200a412182450f3601d43c189e90aee278415f9113063605741db81c91dae10ea0cfc737122a1e8448987a312122c544888b2913161b540cf89f1045e280420f89d5140209943ac878124ad099662f8028845f00a407d89c9048a08a467380290eca1dac898822f13d1067e38780290452309c500876d0ed6162a0b4c45d022900a625389e90f0200a44f084a713d2275413289c502d21cf404c809b1226245460287a1024a107c0798565140105a60b489d913aa09944e2819f01f6272404c809b013e277439b84a11222244c4f68963180a00f4093843901aa11e46bf89cc84cb067c01484a713d205a44ec80fb1392026404f844313ba128439c89ed1222099401e444393c215c486a8443074a0e6450089d10bda3acc89f44438ae2027404d83db10ba20fc6aa85650aba13ac500419f80ee01e402a807b00a6015c4f18443033e27e22b9cdfb0eb513ae2f284ea89031d2450044438e7a24543d089111b1e00a44f084a713d2027404d8f6b0b021b5450085ed0eea1d9459389d4805305a44ec807b00f201dc02b805300aa151c01489e3171a4bf2014c16913b2026404f802908861cac07d89c908721a1434086d50d26262c4fc444382d227642a384a713d203ec4e4809900f601e403b805700a6027c02a8443135a120439c89111226258c6028ef3264611f42bd8407087227142bc85730d2627e44c586d50d0a18e44fa457391661a0431d832c888705a44ec8099013e1ce4488896308fa03ec4e48439088600f44f8422f8aee27820b4c22f13f205a436a898a82d303ec4e4816913e21a6403d807900ee015c02980550ae619f2117c05500f6015c03c805300ee03ec4e4816913e21a641178c7282d3161c4ea816914021da44ea858b0b0a0e943b58a008b1727e44ea809d013e161439b8397074a24444898a011b1e1e8c38f86d50eca170492b45878efe1db44fc8a010b03027404f85808b0b1ce45fe86b48b031b5c5d587368aff057403a457b8132026c6ed45778ade3c522b9c63918e515be2e185cd117115a610784848943026404f841717421cea240c9dd13b21cd420b848081f703ec4fe87351222206425040fb81f628043b889e925fe231c40b84a08a7f004c72145358ece2802032c099013601944ee40fb81f617dc275c74913c9128603b807900aa01ec029805701f64bac4f140fb80f601e403b805700a6015407d8c7282db039c0b680be89231e8420fc3a50d690e7e3a589d081f703ec1cf89ed18a207d420f89d50ef627f439b8b9f1d95107e1cf89ed0c7203ec32c8407049e0f3407589fd083e0bc46bd89dc80a33144929816d0cb24d040288c85238d107e12780fb073e27b4075863918a20b444b080070d8a1bac96b40eb8ece107c16885af026203aa20fc6390cb231440099369121d0e7e25089fd0ef6275420f89f9013a026c27580130ef227444f4849107b60e7c29a88b8892303ec31c809d0132217442f88171b1e124229ac01313a2026c04f87670012171c1cf86170ffa1ad2275c0fb094227f43bd89d5083e27e43228639049e27344bf8815102e303c47e89931ed6274436a879b0cf61b0c5a487ca894f1cdc48987a325fd128620f89f901f618e404e80990e6e24446c7881909233dac5ec8258883f1ddc4fe819f8ed21dfc50089d502d3027404d8737122a1e841d283da81f705a44fe868f13f203ec127809d0136067c4bf881b1032205c3d1885f11fa107a0cfc16913fa1a3c4fc809d0132067c11482591036206440b87a310be23f404e809b083f1dec4ea87670ef20f6c7b592570eb200220cfc16913fa1a544ec868f13f218e404c809f033e206c40b8b8f11fa11f421c86850daa3daa0cfc16913fa1a5434789f900aa015c03b807900f6014c07d89ad049e3b2c20f81f5033e0cea20fc6950e5e240420f896311921de44f487670e7e495c00481950921107e18989d113b2026404f847d087225e418bc74b0011067e4ec8639013a026404d809f018e0c5c779847d082e191c21c89dd0d0a))) (q (q (ReplayFast.packedGroup 6 0xb76018802905b900e601480388b0b00a401886e88b0300c40148fcc814b00a405242c3805200c4161457b805220222bcc0290bf515de0148ff6852b00c401482948adf00c47744565806200a42f0436b805200c41b54095806200a404a4555806200a461a4495806212522a8c02922c908ce0188029046514d60188e5c89db00a445044eb805220aa271c0291d1d1356014912e894f00c40148e34894300a40188dea892f00c40148f58892300a4018909c890300a401887c4888700a433b443b806200a449d4429806200a44a2441f805200c477143e5805200c449a43bb806225f21dbc02900623e9a1d9c02913ad0e7e01489f286bf00a47cf4359806200a47624353806227ba194c03100523b62185c0311e8d0c1e01880291ca10c06018878a85ff00c43c742e780622c82169c03100522bfa142c03100521efa133c02900621eea132c03100521e5a130c03100521ed2040c03100520202123c0290f2908be01487b680c300a403041e980521eca0f1c0291649075e0148ca2839300c401483b2836b00a45ab41ab80522c1205cca79017229d20cfc9c709a20b920a6c9010d0a0afc0f6826704c20cf2024c04915bd04e618a821712d9028e34c8639014504ae2438328805f1e040174129839604340a240e78e8a157a059c575123e1174494855f0c7a4bd201dc5750ab100be0a6857500760d3439980e7000e148c3bf80b3033e04e40948ecd035600bc3558561066a10e492983e320fe04aa017c575005e11544e180de833f1dfc19e833724a62404355907f163e091a059c14d0aea0d34399819f066e02cc355419f829a1ccc059834d0aea1aac19a8b490576084c1f480df072e1154465856081671dfc1a68247121a02cc5a4859b05fe426c1f440e78efe05343b6819f01ce05342ba803b069a1ccc19b8335027204a40da809308b22c448408e3909da13ec24c86570d620c2c34241b581ce0d3419b8129066a072c01d814d0eda15d430485610872117422a83e301be0794095cdcd08521cda073c03b029a3f8c3b6834d0e66067c19b833501ce16fc03984d509ae134409581b5039207a406f86350445072694a87c2836b15d401d834d0616026422e905d20fe1a1436483e51b3a0fa2095c575012611648408497093204ac58884fb036a088c35881e90d0906d610b8653090a389c06f419f8aea1cb4397831312021aac22a855f021a18244ef91a0829b1db40a6419d846208f451a414f85a6053a0a6c09f029905760ba81c4829b1e040a6815d022e0f343bf87391212244c63087a3033a2d24151819f0e963e8c4a58a5f14ba173467b861502ea4c3c535419f86263e741498213163e06d20cec14d02ba0d34552874b14d20c4c687833682bb1ce44858bc315da0d344708337067a0c4c1738900829b027c1a6873912162f0c2eb8313066e031c470810b99ee3742078c74d14dd027e1a6857d01d2027c19b40b3876a373416983e8806f2404397857d006d027e480872f006f03a41804031806203c44de403588ba1a6441a8b0c80671a6422e8575021500c601889a1006a00cc3bc89a9068e210c4138033006e154408e85cd07762702018c0b3136200d401880330eee1dec4dc8995013e22d43148988813f1ddc4dc80b31362027c4d281db0c721c2c3bd89950ef226a40188033130a070c4cc87e7111502ce96f88e7108a02ca080cb8b1a1103ee2b38f4881e31cdc4848b150165030677a821b1909027e3b3874913810276395809b8c6e18d419640998d1618c422e8c230d02125c63e81e309de1214271407b8a962ab203bc3c106f60a4c1be815900ea13046e981610c7e0fac032814d1c0e375c00381890d861b5437687670ed61db403b8c8509aa135c39884850e6a242c484891310d231843d1807b159a2b8c5608ab3202e04442e187df089e25c42cb407b8052374c39884850e6a24246308911165201ec54f8957153a2a6c2e181010fbd01ee6e98731090a1cd44848c6112222ca440c890b17860dec14985310a66031c04c9153066e01ec2c68365013608746d8819c813716341b2821d1b621ef420b80f115163574544407b818e0cdc0fa80250e62121408b91af04461914825846f083a21d43d680470136316c516807b145d026e53c8ad10aaa28c204cc73512162f0c29880250a66244c3d1890918c22c544888b29056a00a41af809900f629d45238ab7168234740888b0513b60d0a04cc02914ee29245568d1d168211ac3c787091ae101ee01485c308d63be48524079925e292a03bc3c106fa0dec0328dd302c218fc0ac86c31c0e1db43b587670dda1b54149814d1bae001c0c48ac715062b4c5728aef00ea18fc1f58c8509ae2aa43988485157200a46c68a970b8625dc4de8075098201dc56e8d65089601e491b866b15fe2d5c435854d094a22b4434859680f300a42e188df11ca1e445e188690f4623f42cb8f55092a1294446843c80ef02fc33086a503ea235c51d406585360a4c0b08159095a01d202bcac50eee2b1a02ac9230d89014e300913e803f00a400f8031197500a602980290b5e2792014c02913fa1d2429a4053805227f4029877b13a9014e01489fd00a6273400980991a56390c29a4053879a00a44fe80991a5627944ee877713f201dc03c805500f6014c02b89e300ca278407d89c9013e0c7c04e80d5138a) (ReplayFast.packedGroup 6 0x2762be809c8dbf24543d08909162a0e8c1bb83d88dbb1c4c2f686b587ae063c1ee46898a1218442e783d88ca7242c6078325122a1e844848b1518920d1445781e901563cda316c6ff0c010be63a68a66858f017c0a08e990d9a14341fe86130c360b1c2e481c305f2020441645df967631422ccd01918623382013ce23004d153e5088a2d0a7f08146904173815a05cc0a9418383060762230c16106f9117e2888061113910be42a8cfe87cf0b4c0798cc103c50f8e31c86f70cfa0b6e36282a585b60a92005c00b17861b3446285fa86b70064230914a866718d41fa8658861f0c5482242e78742099a172c62d15110b0e35a8ad084ff033c06b82e6825304a40df876d04a316bc2eb4221869a43120dfc3130b5e32141498e0302fe0f7c06e833682531db43bd85af214e04a43c08fa30efe1dec3c0876d044204a412885af0e6a244c3d18c85101e0a4c4888d8f16521d245458ac11426257c0df850f0dae2cbc38f82c305d22afc35d827f04361ada150c931267909465a28128837f16bc55e8a8b1426143c7ff412984421db452b8a210b5e2b24094877b0eda2bcc5738a990e72244c3d189111652258c6c7877f15e21e0456a850f12f6321460c81110c360a8c14985c9037e094435b8a3d04fe3a6c56f8049082a0b0c0f1849684a30a8c5798ae70e722444594890b181e302c578897b22da07d410d909315be01241f386cd09d908863b687810ef61dfc07082a104422bcc56a8a9915ce2aec39a890918c21ffc12842a1956e229c56842218efe03843bd878104422b345728a9122ea3062110c7810ef61b5c1108a9726022a244a9873519fa24444848b2918c22e2461383110369088636b87810ef6088462c88f915a508864db87490b5e2ab2094c76d0bad038628d876d0f021dec2b580e1061e32142dd85af044204a48de923d0456471452d8a6306663062110c293242220c484884b304423602070c56b0eda1e041728c850b7616bc0ed829305420c6c07092f506f60f8c1ef8144854315ac28d842108aa18fc1aa8975205e0884150849885cb15ac172876d0b5e265a094c51b061e16bc64285bb03b604a47bc80e086ab117c6e1412986ae146c0948f7925ea20c4146800f13be1572187c6330c7e1904372832c85cb16bc3c082e506ae012c0ed830f0c7e038497a8146861f16ec0ed902f061e25d40a3842125e90c3e0708455177d0b963b68781045509fe3198c510cb210bc21385af10620ae4642427d8b7a0cb4112c5bb190a16bc7e2870c813b10b404e8d8283b716ec64285af05220b920cfcf510fb60a120c8d1270e6d04f61028bce826309f415d827e81db2b241d28013158e183c3be8ac505ee1cdc4888909122a363c58a87a107b6064407686df0dba1202076c2f7074a3f1c6748e7b068a406426384dd0bbd015e0098735158d00b62f68e7a80271d9c00480ed145e1ccc0988a9d0ef6015c53b813d1c86004c3bb81db0ef603b40168c85052621840cf830f044a1aea098c0090e66015c01680ed157e28bc4af8e431caa004c3bd8a4914ee08146498fd905ee08143ce8391071e2c7420c8355102a204c5e18b151682434c2c040ed8eee04c454e8ac50ef203b43b3877b157a2ab40048a7712ba284c1ad854f0a7e26dc560453f8e662a2c3c38dc482631de455e8131142600b455f824f0e66015c6ec8a8b082e1d9c3bd800914ee14fc56088b50a6239045fc453f805a225455f4317882e39d429d41318262292400982d184ae1d9c18b413181aa00b455f873302622a2c6b48bc3118a1dec53b80570a761de455e41318ef603540168abf14ee32744548bc310721e84462880714ee1ccc02b895f0ef220dc55e8b2f03860f2c3fd861b0c560c2a016c02d0ef629da075c3fb0e0d00b601687670011029e4b0837a805b14fc39980570ea203ac0538a2f026200b409ed291158104c6053813d026100b631880eb014e0b445178a490ef22af43998057151600b40ab8731120a1e8479e82570b320c6a168c73300ae076c36b8ac10d120b42075c653158218c434480eb0daa076c704876e81d7194c56087510ef239045568abd01d60f341e58d2f170e24b421c883f18be00f2075c65315821a2407581da8ca71ccc02b8653252228ba329c73300ae1b5c33287510ef239045568abd12ba34bc509892d2636318c329470788be4a52120c24106351bce0c3833689ef13dc85842219fca182209ec0ed0eee1de4110813d0099030635280c08037006c07246e98bfe3eda372c5bb19b51af61a88c4c8d770af464246b591262ada029c56b00a51ac6213831a827b04f411046ad8c7645da351c2cf0b091a8631993410cc1021634680848d2f1a7477a4695885a18cc03181188d1f06b4644467f8376129a33bca491b9a2982339caf316462b9a331cad3157245bc2e18007158d197e10b8f9c8caf34741cf86688ca7273c560465190222aba316c53b142118ae1c8900e85cf0b9c0eb462984ce075a262cf950c99048e7e783c8805300a42624031806200a40914625805239321b6c02906d90d5601483548bf700a4018862a8bef00c4014862c8bbf00a42ef45ed806200a43e442ed805200c417645e7805200c435e45e1805200c458d41cf8052073a2e7c02910c50e76018839c887b00a421e45ab806200a435d458b806225622c3c0290de5)) (q (ReplayFast.packedGroup 6 0x6b63bf80ed00262b1c562873512122edc0d6876d1592390407741ad899a2ab40768abd00262b1c39a891116520f344848c610ee615241b381c9062211ac4af8dc1036a19aa08fc013158e23e43bf8ac50eda2b2436b8013158e03b44af866b0cd210e408f8aad1c82112467181b519f9047e561811f0cca04a42a4876d15921dfc08580e10ace015c4848bb7162a155407783970ad20c6c2ac8b7d035a0dba2b4ce03190915562e087571aaa158204ac73512222ca491b80948a93390c266c76d1591125e29492f4890306ac1a344318db2125a08fc11f01c90576189833b066e0d2c11141398c8218fc36084f309e21334338410b8eda2b24561877f158a0f34085866502721d2c53081bf02b904e63b68ac3021604e431c85d7069620942b48c4e82732b0c3b68139037e1e4a09cc013158e0f34561877f158a1db408581390e7a242c5e186390cca2b2418f8a9d02ba10c439884850a66031c19d90e520ba41fc3a584870cee0c7453041398cca2b24076813905e205743a184318626190a0aeca9d00262b1c39e89130f462424630890b178603b455e8aad1c8233dc59f8ced1832057430a410b8eda2b243bf8ac500262b1c56086d702161414517410b8862031c561876d1592004c5638e43037e042a218c34b0eda2b2419b83131c850c56242829b0ca9089608f8ac282fb16f4112411f815e047c3b68a770c8200643038a49015a0614530411f9592047c1cb817d158203b402b8909176e2c54630831521aa3d2c3d543158032175c3208184823f047c2408a490a9229840be8ac100262b1c3208315212e1cd44848c6112222ca455684310eda29dc4af8b890eca1b542aa454985363732240c76d14ee02b46e98a608863374c218817d01da12043ae84fb21da1822240c6ed0f2510c632086c503de1904057873082fb05f4057817f8dee10c45a1417d823e0e5c0098ac701da2b2432080190e7224245db8b1518c205f40c2864282fb43547a5854b0eb610e4780411f9592374c32140ed8ed62b240098ac70f0229dc3aa873712122c545db89111652047c2a3870f0c1e40241d28345045203b4517817d1582152431780ef0ada0664545859f090105f60098ac70f0229dc3b7817f149202b4530811f02fa00d45458d7d157e00f48a2846306361d0a076c17d023e004c563878114ee05fc5248ac9074a1d5439b8909162a0d14079929115821c145618639201208a412780ad14c22edc2a3870f01da34c436a874f224615fc35c831b05361d0a0bfc013158e1e040bf8a2f0e6e242458a87450eea2b043b58ac907962cd23bacac3023e05fc517854700262b1c3c08a770c721dac5bc8ac901da1214698829b1b3105fe0bf874594c21d2c3a2417f838e05fc5618771852616da0e3c2190b6d047e0e38a49023e1dd455f411f823e004c563876f0eaa1b3420c8bac823f004c563876f155a1e0453b87550eee1cd448a87a112123184488881912162f0c55f81c70ee2183c4af90290b6e35ec29982a30822078c0f487f90fa21de451782f707b64134065811f0876096a3bcc90b17861dbc5568533018e071c52485b712122c543c08a770ef208648a989bf199e29823bcc5b70a66031c35e4777838e29243bac013158e1dbc56182a18b6e35ec203910c838f1e0453b8013158e1dbc3b88755155a1ce44858bc3122a1e848148909162a2edc4888d8f0c1e0d147508b4b038e40ac1508b130fee1dac56489a304ce0bbc82842a180262b1c3c08a770eaa02b453081c70ede2ab439c890b181e24543d087711892242458a834502063a845e19029176e302c1ed87fb05ee28bc3b58ac913460b4c56187750c660a842db477592be2afc36685e6838f1dbc0098ac70f0229dc3aa8aad0e72242c60789150f421dc46248909162a2d2c7508bc320522edc307895f03c61fe40e383db094e268c3a24773832e066c2a647718f021dac1e58ac8883f303c2968bc320ce35ec299841f06d633841c784e28edf16d454e47558efa2b122a4c013158e29dc39b8909162a2edc1e586d71a622ed41a289bb0a922ab23a7c6d51de22b0a3a3c2651eb505f63be817d0e8b1dac564417d958a17043c08a7700262b1c0be8ac10dae34c23a0d31122a505f6561874b14c205f431c85f18f3616da2bfc0ef15863aec5604371945e3c34560417d82fa0dc4564417d8daa17043c08a7702fa015a1b8c5f10dfe2b0a032c2990526019400784ab0f7215fa18ec3b506390b26081839e854f0e8c16942719fa60d0a0c5c3510d4a09c20aac2b10e3e19a426d82d2815b0e6402b890b181e329c0fa8385064a24543d08909162a2444594884918161d041b38c4907b20f5c79d8a2f05de077c1538abf0c66314474e868d0d4a2b0454580ad05920dc2056c175031602b40aa87f10fda09842f68ba2854f05d41c2895f03fe1d141538371031602b40aa87ef0fe21fac17f8247087a103c324474592be208c410881f045e10f4324840f05fe02ac6674741958a0d9c3a042b18e3e1c6c15884c703c51d063b485d68e7f00cc560473b921231844888d8f1dd640fc6d68d928e6704141a2819b19f91c764ff874e8e1b0c646e4470b891a117424285628e133c7c1c04707a12e1d9436283730a361b14361932703de222421380bd0ac51ac648089ae86eb1ac41ba46e586161862205c40b0c91) (ReplayFast.packedGroup 6 0x8745098abf0386034c6868b3d1c92186c1ec83db0ba20aac12f41a7807a2b241e587c30bae004c5638a2f1e1a2b0443083c904ba41fa0d1c0c700262b1c08a8cf7153904560098ac701da2af401e8a77029e068c07485411426343439c85c11226301408a80f30aba134a0d1cc85054616ec1788abf0b7a053c0098ac701da2af401e8a7712be068c2eb87c322a64b647f982930f0a07d410c81a702d620c451786ef0c721cdc3638ac11216244448489130972302c40c8b2918c21e8c09c864b12822ab472081cc83472b0c642814f00262b1c0d18a610626454c96c8b4304320e5c1b841a3807a29dc14f8aad00ae242458a81a319a2284a0d1c013158e03b455e803d14ee1da402b89130f46228c48888191b1e0bc45628751190a0a8c55f814f12be1af451781a3080e15142be8a8b082a33ac0ab91430b9617ec3238ec90b09068e3b48ac5007a29dc64286bd145e0bdc0098ac700ae24543d08909162a242c60582f1157e2ebc32481f503460cec4808ccf0732040c1f58fc708750a7e0098ac705e22afc01e8a7700ae24244898b150f460a7c509856b2276101c5d781f5067624044f580f3199d0a7e3b48ac5190a00f453b80ed157a004c5638d0d0a7606bc2e08a8b145e159c10c86ab0675097e0f1889884bb1a1c2ed42258db23e5a0e6c6130a96136c2fb41c5838a1f3476f80d902f2403a0e2c7d704ce3d441668348836b4bd45f1416d95921da4562816d0e5a1cbc48081b505e203e601e8a7701da2af450981c300262b1c1cc895f0e6e24244898915162a1e8c3d08ccf07b61fec1ec80f309a603e417a8389061618642e08f10836b1da456282f1036a28bc10e89690cc210942f941b580262b1c0768abd153a00f453b839907d6257c17b87371e1a242c4888909122a2b045e18d8f12c62c5463087a11b2e263c6588fc7045208c41168387061639ec36a901322461a145458aad08723d9c14a416d80262b1c39e8ac90ed22b140da8a1310f628bc01e8a7705ee03b455e895f1216244448489151786363c58a8c610f4205b455683991962365c6679283131e3f1c118822d02062b041c3830b0c6239ec3988b391dd60ca454e416d92122c5456481b5142621ec517803d14ee0714545891d0c6246cc345816d00b907165648547122a1e8448987a31222258c6c7890b17861da4562803d14ee03b455e895f0a1e055c36a82f10c36184c54e81bb0382170427387650bc60e5c45d88c1117a15bc1328b7f1d82104c36d845108ed06d63b48ac501da06bc517821d12da2b0a0d7c03d14ee03b455e8013158e0e6460041ad8872452c4bc875f053e19da023c013158e00f453b80ed157a1ce448a87a105ee32c448888191b1e07d410b825504b608c411a8ac10e862ab42e582670f4a011c2c2815683471b340c7c7691589055607491ae829f08940724115807a29dc0768abd018e03a40e68a128217460420d40858c621bdc0b788610d8a0a6c8a584f1212231ec0428e0881d718d424540699b960a4c642403d81d62b040aa81b5155a1db456481c500d2042c3a58a610efe1a340d181af012218c43b68e070636118c01e8c8f18a2097412f83e8821705540e28069034606bc0758ac1036a2ab43b6818f00262b1c08580ed157a08ac5308fe51c0e25840a7872f06363ca41b18463158a04540d6406981d62b040aa81b5155a1db40c78013158e03b455e860908ca13ec034845b035a2b120e2cabf01d62b040aa876d158607140aa876d00262b1c0858a491586175c39b890b181e302c72a83cd12be3f94149803903fe081c64280311539071631c80ed13be18220dac15501da151c3b68602834b081401c41558efe042c5248013158e063c3b68ac902aa2ab40768abd12be2b140d281b5157e1ce44848bb7162a23d448987a3167e242c6078c0b12a218542838267038a0c2c21e925c838b22ac0ba8324836b063c0758ac100262b1c0768abd236a06b660c8a8a834b063c0098ac70216292407587391212244c3d18155155a03b455e8b3f18c2242c5e183cd153a33b47978c19038905563b68ac90e960554530414f87d21dfc0a7418f8eda2b2472180ed0b821db47208155958603ac5608013158e03b408f818f08ca118c0aa418f9ba6121431c85590ac603cc39c8909162a0d1c11486850d0204ac0d2810d06fa0dfc14986bf048232148c1859082ab374c18d837d06f6058414c89e681df18e4077411f8c720e5c18e80ef91c6121a075c013158e042c52480ed157a152408f8a9d035a151c075839707720c7456484d90e72242c4848bc3176e2c541a28343047a03bc2e982850fb62d0464b810681df0e5c3bf80ee817f1a9405f40eb9586047c54e80ed157a004c563877f158a1cd44848bb712222ca46c7890b1786302c0d6854906ce042c52483cd12be1db46e98ac9090a1b5c07580ef0cd63cbc165818f157e4a9c74c822f10a60e4c1d88cff17ae13ac0aa418f81da2af40098ac70e6a244c3d1890b1786257c4b583eb0c2a184c5a0818f0a0e06aa075cac9153a03b455e8013158e2b1439a8909162a242c5e1866512be17042e985d1036a2afc4b5863307d603ac5a0856301e612020dac5c10dae2a740768abd00262b1c39a8913180a24445948d8f1216303c5e18d7d18562a2c21c85590ac615d40798a131322048430890030e31))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec413a81f280572884387827d0055026e0638543013646e213ec009253a16d43c2402b80121c3c51085b50f0a03845764007800e00aa12ecfe914f5095e48086ab08aa1a3c5be42038662080a112c3f10655081e0e0867e83cb1564347855e8013002416841cd800e1d3401541af83ca23aa0d6ca751aba282a0d3ca051aba28b20d1c6130c2a143c46c414f830a09248914009829e3a343b3800883370a9460d837e8333375464241919562405c547418f8e5a0c6c1fa921081cf0a4c1bd837f0e5a0c6c9088b1f07f6039a0b6c4d10d8d055e5208a4302ae288a0a7c7670b5e00260048749002504fe19581f681f328b45448157156d03b6320870c815b129c1ee87fb071e18a203dc25714d9011e0048af2807b0a4c07c4013805600f400980ed008e1e1202bc1f51d39011e01587c3007a29dc0238a49015a298403d8abf027e0a4c319805712162f0c6428a9d1bfe14c44b084070d3e196209fc02b0f8618cc009803d01da1b2436284f518f61964391878480f703b401e8013005601ec3c2411583fe00c203dc03d14ee011c52480571216303c3cc807b15162f0c09f8e49153a321408a814f005600f453b80ed157a004c56385670afa39046868a12829f011c5248013158e053c0c8411580561f0c01e8a77008e29240568a61052607d41028114827f1c3c03d80ed157a00f453b8013158e011c524805712261e8c48a87a100562b24042895f09c601847fa889d145e05b450983cb027d05b60e1800c827f03b455e803d14ee011c524805712261e8c48a87a100562b24042895f03ae1c3c545813f02da097c5c1826682db00ac5648057121231845db80ed157a17443ad8eeb0dc21cfc556413f80562b2402b8909162a2edc01e8a7701da23d4317873f1c81021631587571ea901ee0158ac9008e292402b89150f42244c3d1890b178600f453b801301da2af44af8b3d153a1e143878085082a321409f82a300f504fe01587c3007a29dc0098ac701da011c52480ad14c2015c4858bc3167a2a743c28c85052633847fa81f5022b28bc07cc3050579021601e802b01da004c4af8abd14ee011c52480571216302c5e1891112c62b2459e8a9d0f0a1c3c48a87a112261e8c4848b150c9a1924103807b0a1204b44a8861308ee284c55684390ad6155203dc4e30da218ac0e088ed07520e9c77b8080805700ac0c7402d863609f2015c02d157e1d440238a4900ae24543d089130f462444594803d14ee03b455e80ad12be2004401807b1582021421e83910c56070401583dd0dba1c5c33483b30c2d021603d8ac101da2af401e8a77008e292402b8751015a200c48987a31222363c5f4822505a606ec30a805712122c540cc819b068901ee4af8013158e00f453b80471492015c4858c0f005a2afc3a880ad100202145178ac300f6128c0b74085840a3fd409e832302f210f203dc751007a29dc0768abd008e2924056880310022b0c0168abf00ae242c60592a7122a1e8448987a312be01ec0428a8b0c2617046eb83970c56075c21e84150995021631c86f7008e292402b890918c200f453b80ad14c21a6405191470cf60f0455684391f6a375a03dc0471492015c48a87a1007a29dc0768abd12be141c287850d1516075c051862b03120e84169402d8ea200f453b8047149202b45308ac30ed220044018ac5005a0214560402d8c66004c56380ed157a00b4517807b0a1e2a2c03186a5218e2a7203dc05712261e8c4888b2901da2af401e8a7700f6184c30d82ef03760b4c2f68fca80f7015c48987a31222363c0768abd0e4210c438f402d808e292402b89150f42244c3d189111652363c4858c0f007a29dc0768abd12be1ebc016839103ae143459584311cf500b617b802b07ba1ad40e0830b0059011e01e8a7701da004c563831f0346069c3a880f9145e1ce448889091032318408a8ac505ee04fc1b3831322a60cdc0fa836504aa045c1148235158205b48d98047061e087c242807b025e06b20b6c0f9145e00f453b8115158a0bdc0098ac70e72244440c81a3027e454c0fa8255046a2b040d3907f158618e437b86c4827f069c07c8a2f007a29dc08a8ac505ee004c5638739122a1e844848b150ea2068c53081df02da365c6678399035e4a0c11480f307b6284c56081b30c721bdc4bc89a70cfa04fc0a141158ed2069a07cc013158e045454e873912162f0c0e680f90a6107360d3831f007a29dc1cb839907420e8c33b8a6106262b0c530875100ee0a6440189e709b20b4a07cc013158e045454e803d14ee03b455e873912122c541a280f3122a1e8448987a318c2242c5e181a70ea2068c4af81cd14c205b455f87691c92105c5628a8b04ba1cbc48080f906a2012c6f28147036615d41ec87fb155a173c6d7873305a5097608a8a9d034e1d440e68a6102da2afc20b8a8b03be1da45628013158e00f453b80ed157a1ce44848b15068a0d0c48a87a11216302c0d1895f067648a48d781f51426134c49381c301ea451c1ec8ac1071208ec2c041cd80262b1c08a8a9d007a29dc0768abd0e7224543d0890b1786068c18f895f06ce0c4c8a991af043a284c55f81c31c920f641ed82ab088605e467b41a78346004c56380ed157a045454e803d14ee257c56485d70626454c3c2870f0e72242c489891519ee2f0c3d187a10a62101c1e581a7235e) (q (ReplayFast.packedGroup 6 0x251c52380cd148a1ba41df8318819b1cdc48987a312222ca467b8d7b08220eac226831510fe21dc0668265087a2fa21cec76b14961da452983a90e6e244c3d18111000d0c662b38d810c5a01a218ac44d10f221fc180823904c90c2637483bf00d10a76133828b887a335a108c56316fa2f8c2e08a4319be281a069c76901a5081e2428315077e374a069c0d306b9040632c86610d4a2582069c3a90eda29045298a4f128e001c30780d314861cf448889091226363c4b18c610f461ffc5238101024a1b5452890b90c661b1436187070eca0ee48e3828b264d04962878e7b0e3e0bbc092844102ae172414287a90c36081c0e18f5f2019049628792611cf611f414e847682030ea43b68a4114a6034c521873d12261e8c48889631b1e143c092824f042211f423b810124c20a767af864e8203034c52886330daa040444486c28423001c0698a43149e0ea43b68a4114a61cf44848c610ffe291c48987a31222363c21c84410202143c1d489470e3e055c2e08d81148a2bdc103861a82af143c30c8e83040d0406092800701a6290c52783a914a61cf44848c610ffe291c48987a30daa294431981010cc2084424290b90ab1049600380d31486293c1d4876d14a61cf44848c610ffe291c48889631b1e143c2d18157080e1b5452884770c6610e4080cafd0d86471c26790d506b61cc2069c0d307521db45208a53061204945118041149e08d408041258082001c2d0876d0752290402586a5140e070c39e89091226318460287a3024a03cc18c8d0d0b820a742ae43198c1e291c03c87df26321862184c0d30082001c1d4876d1482168424485a90e7a012c4898a07180a1e8c0e1812501e60c246338a4686131db452083a91a1a17042b1829d86321212069c00707521db45208a530b42251c14e873d122624543d187a10b521a9418485750ace281c52281c319ee0eac68681110c36034c2e084ff0a1a126c253845507b60f741cb839d14a21d9451f832b1ba60542184c9130f462424630860f148e01e43ef83090872291424d857d09fe32ac50345a987521db4520860f0e7a244c3d1890918c211bc3228a4f000e16a452380790fbe11242d7857d1a06281a2d7ca470c1e01e41d4873d12261e8c4848c61148a105467b8e0d1af63d5457a81170b5b3be473845a98eda15d4035429d8752168414e8737149e244440c8a510eda29045298a2305ee288c74e81f51fd5168e511876d1482294c73d86d514a218cc4cd429d8c1e1a9414e45a18752101c2168d7b14890bce39c83a885db1c6c263871e80b70bcc176405980b60162254c51b0951095e2b3825680cb41f4032427f8e0209fa2cfc6331199164e2c985be802f164c00b40158b2600520b5c59302d516762c98d76897f164c25f44bd8b2612f225cc5930971059e2c986028027059c009459b8b36004a2c8c5b30025163e2d180128b1b1674009415f82be004a0b2c165002516062d080128aff16bc009457b8b62004a2b7c5f9002514962f280128a4716b400944b5896a004a28fc5f5002512de25b8012895f12bc009428f851e004a28ec5230025120e28e8012839f18ec00c84631279016602c81ce829b1cb40a6436b86d633c2158c5750905008e01182b081c7038c1fc44c39e06179a1e1c52f09850d6e39783c284af00dc12b42c9820a0b22059c03301650aa628f82a883e71a7c0f9427f81260d6a010c02104fd0cb6072832c832b14940ca43cf879e221a2b4c0250b01157e011857a807717fc01d43558c7e0d52028c63300a1155631d9122825718e4095454986260f3a284c51b1255121e31c84868a0f1a9495944d386961f3a18cc6370cb903ee28d80fa82fb0c640be40af815e0392246c63d091900fe3b4803e899b315421244cb94f21cd448987a3017233aa262c5a90025122e1fc84311e820fd2240c74b00f50026004867288f70024331446b80124912131c00904c500a6004802880930024024403f801200fa232c0091a71118600491c488b7002481c44518012269a1b2c00906c910ee0048a3a886300245694425801225da20dc0091505105e0048784882b00242c6436180120d821b1c00906c50fe60048aee87eb002454b43cb8012163a1e4c00915710ee600485908767002455443a9801229521d3c009143d0e7e00486b6870f0024572437b80121aba1b8c00915b90dbe00486b886630394044833084bb2b2c12e861a866347842a2403b88b200ea013c0270cf50b464809096853f18043b08dec85172d4c83e8299001e121430084b309e24bd42b1427d8cd619a468e823d073d054618d84608163302c11e823b04ea0b24225844904ca099c43a889d100a144438c9261087a13140a8841b019a02c213ad2370cad019636280650d850586889914a828b1b9c13288f6807b0a2c338402b80562bc45108047028a2b7c13a8a57031e242c6078161018e04f41938a3d03ea321401e8aec831f1ce40234161944232144ba8161031e2bb20b0ca21190a16bc4ba816107f224c45764161944205f44ba84070b7a16ec0158af104ea05143be851b06ce4bd421980c5172a058457391f9109909d60a28adf0efa011c189913b0b5e101c48b873703ea2d6a0a2c77d08f6011c2b5851b14ae026c004809d0efe1df42b5851b12ea16ec2de8427063605f497a9159018a05847d581450286) (ReplayFast.packedGroup 6 0xbc41b8841b084a10c420b8007011603a464285bb015e4504151843b05ee009c01b857d20f22d0c2a281f505720e1c2108679046a1b5436d86d904aa1b1c40c88170972217c47e84f322120e5c2f040278876001c1fc83f506de18a41e48d8d12ca0e1c36a8639004e05ba314d13b0ad62d6421983f31c7e1872308c16f0dee009a045c52b0bd6105c003843105e2106c1d38c85015e2c241e4808b04ae425c31485e704320d92045c007074e0fe458483c90c2201ec1cc81c307ea013c29d88cf0f423cc41ed843b05d2086435d828d0c0218a448086351bae2494231808a8c6b0dec8fd827a8c5336945c9833a8c230c4c03b91c305262094195800f02721b1a304c4e9000d14ae3b484f78a3e011a1dbcc8506264b4423280dd08d50e5637491c3077e18048998d3285df0c4c8a98ffb0e610b36916836e850f1bbc36342478db22e8a0deca3d12c2366473d413d837a129a06dc497190900b62f58ad91af62a9436686cf12de091c42881e90fa20bbc3078735122a1e844848b1507421fec1eb81c3050e036c016801f072a45046cb8231146d036e76f80da805b2b3c39a89150f42244c3d18909162a24446c786cf0d9a25bc09e8eff146e0e141c88a6903ae078c0be811101ca0edc07982a7068613dc03e82ef0ff618bc16682330e3e06cc1438ae1152613fc2be86991ade14ac2a1802c89ef17dc234c5c905a50a9e1d082a6833f24543d0862b0ca501be630819e803308640379141009e12a427b902d08d2425c00c832f050113de04884f68c07180471f8c848bf3108435644bf89a212fa2fac6310d16117449e45e98766338455045e78e5a190431f86b28bcb1cbc87780e48027178c83e80128b531b541fc85eb0dae16a41c345e3896e18fc36145d78b9e17f42df45cf8e5a18fc00983808b7f0a4c908831d0b1e0dfa2d9c6311ae516c614c86ff0d8916be68e866b0cd208f416e45a990c218e483e86c3096a12dc18e8151001d133e31c86f9099d16062c086c28b471d242c845a18d861e6c2c0c4af00e915be52b851f8e9215fa285c105020600a2274c74d00f5133e25a86c2880b006431d8463090a101205ac16b016909660218258897710b41fc838700c6198421d81f511ad1136432882e86670cdc19d821d06c906a600385bd02fa16ec072850104fe03ac21383bf097a25841bf8d5102d606a43b243058c621a1c354865882bf1a7c135830502be004c31a865909ae07ca182c69f098a16442bd833309762da403a84e9060a1ca21bcc3790e5a11341be43798e62196c33083790d4a471c262449b8c6a215a24bc6310d1a382a220c59108811226988840084f312142ae8279092d113e28e91b2889b004c2c086350e6100560c08015042611062bd8074880319c439381ae873b023c0d783ce807b147418992270e6216442bd863b00ea004c7f9803d01be2c6419f826286bb03548008d2081671a44059433f8ade147c00742f38c7a478a14ec1c1037618a2145c44908222cda108c0cb0ad1065e50e81c315a101ae152897880a71b3c499401f86ba007c1d4800700a6290c0cb86990e6e2424630806b148e1f7c21c8a510c721bdc16d897880d7007c0298a43032e1db41d4873712122c5434c845d00d615d420082111d9a15842428edd0c010846079810d068e440c638419794a2007c0298a43000e18e437b914705e619ec523890908723c22029ca51075211bc3b6860f1482007c3328947000e1d443b48a530a1e1cf44858913122a2f0c3d187a1032e17042e485c5125e375c1cb82112032014c5228b3d15ee186c0e084d480a7007c31c91970ed21db428d80530bd1084639e89111b1e44e466c82ef0b09065e3b483a91832294a0abc44f01b21f5443f40d38a1e311c0ab879f03760a7200fc76b14961da452980d3149a0ea43b68a410e6e244c3d18909162a24444b18d8f149e251c0038197024a143c36a86d9003e03cc22085c1076e055c3cf828a803f1da452980d3149a0ea43b68a410e6e242463080070ed6292c52781970ffe291c4858bc3167a291486a89471222258c6c789130f46049436d86d90a1e11bc10884390a1611f400f85c10aba15ac2f4401f8a1e311c0ab879f0376335c367801e832f113419f86d5032d0cfe003876b14960ea439b890918c224445948a4f128e2c8c334839d033f170c2bc41979486001c3a68a3f0ed6292c528876914a6034c52683a90e6e242458a89111652293c4a386d90db6065c2e4892f0b860a14184839d148a19b419f823b19ee35ec2088edf05fd065e52180070e9a28fc3b58a4b0ed2294c0698a4d07521db45208737122a1e8448987a3121231844858c0b149e251c0cf87df089207f4085818d032e312a085c5ed10e2042c58041fd8e6e242463087df08921b6c48987a319ee38341d58f551df21c4418585ed03fa0c020cfca510ed2294c52786db0db21dac52583a90eda290439b89130f46001c5238309148a33dc1d58d03033d113652180070e9a28fc3b58a4b14a21da452980d3149a0ea43b68a410e6e244c3d1890918c22444594890b10d2293c3a8811d148e0e7433486210daa1b641848a4519ee11046bd841108320eac2e085ed04c21fb443581730e3911061d4873712122c546af439d800e1d3451f8a43073a10e43b58a4b14a21da452980d3149a293c3b68a410752))) (q (q (ReplayFast.packedGroup 6 0x2a1452b808b003215fa0b3c9130f46070c156893f04be186200cc20115761f7c4bd846f0f32319c00c81c109b6097c8c084c70c91049e14985bb0f361b1c31f8fb70971022e093848302ce022c07841678b6a049c28d8f4b01ca1cac0b38047082e2a6455d873912122bb4630829b193211b20b3c08b024f09440b380170b6a15fc28f8a57024e00aa0a7c5c10b92158c21c86690c420512093caed008e2b5454c8a8503861ce448987a30112242458a890b181e105c3878adf12f61e640a78ae70c5e0ab430a87391216302c08b85c905a621b40f186d101a2102c093414f8dd618e401f886120fa053a0b5c5590aba118c17992f482cf09440a185b50afe3214201851f008e2b5454c8abb0e72242463087ff133a2b9a0b1cf1f20da18120aac749008d053631f84ad0d85004e00981650ddd050e2da8416827b2d6466d86c8825b1d3452c40e986a618941679260815f001c2e18a6b1832296a044c5030b8a186201bc3d707b206dc09e40278e7a2424630874915322aec21f85d50a95006e53c873919f206b200bc027002e02bc04480e90afa00dc178833b02aa07d483f812d000e1da42da8c850b7a16ec00d8545080e10840a1803b0a1212e471f4143800e050c3a68baf14c9050e39e8911103201dc33881d522be050c5d7804115b628cc8cd825a825b022400b803702aa02bc07482f1067641fc01385b50afe32142de85bb082e0834258873d12122c543a485568227145c64686fd0d8d038e50e82c31a1902262da8c850afe005c01380890a5611ac12b873d12122c5463086510e9a2dca044c0af03b616d4642857f002e009c06380890c7e038c07c811304ae425a089c73d122630143a68f6c81f30c4c03b832b0f35038e05781db011215042a180c70afe16d400b8027082e059c22a80e300821c9424e40e38e6e244c6028fa50e922a143138a20815f005c01382f1015e03a42be803720f207d400d8545080e463a057c0af0345037606e8006815f100c3b48017190a02bc12b839503bd037625e84f309ea4cc2057c4030b6a009c0638b9918c2001c39e8913180a2b3c0d68a1b262e2ad2047c3971b9a160a00cc2010c25005e01385b50afe32142dd82f1003204b43b4801701d21af4314836f0e7a24244898b150f46023c3968313015e184416840af8b4a07c411486f70cf9023e01382f1025a1da42da8019190a16ec00b86290e7a244c3d18909162a03a435e801b0afe2d0c0478a291096496c80b81f0811f321400b907903ea006c09680191686009c17887690b6a16ec314873d12261e8c4848b1512222ca46c780e90d7a045c0ed82a30b7a15fc03b8e0323863fcc007839702d613640548da119c22ebc0128fa5068606740478a81099629c2047c5f70b86172418380f8802f02bc2da802705e204b43b4873d122630148e087a312122c544888b2912c620646c785bd03b2013c00c8c8503b6006c2bf847308d61cb4480801701ba038c089837b029a023c0c4824d02c643841b2884b067a07d415c8b170d8a1b545148111246e099c0928cff10523c720b1c909162a0ba415b86c50daa08940798345208e058c5388ccf14b5058e4888d8f02c63d04540416392261e8c4848b15199e14ec535414d8e5a3224195923121fd044e480872d0dee118c362828d0299038e2d282c1045203cc11286c50aaa248415c863503e103761e581130a8a089457e40af804e0bc409687690b6a1cf44848b1512222ca46c7804f0032076c2a080890c7e03740579097040612a4197843907f6118c361837b0daa0a0407181f10cd2058a096cc85003216ec2de857f0b6a105c09680e9041a1d24078420d8626380c1498ff3079e39640b584b9050d04b600c820d05ca16d420b8c850afe009c239846b0b06240413d808f03120bf417787391212244c48a8b15180a1e8c3d0874923822a645428a2115ce29bc686812d0c5e171434482d285df2404375846302990b960ed82f10b6a0f2c0b38330841b00641728c8503b602241f58541018e16d420b82f10afe009c106873912261e8c7d281270e922ec430a42e583b602240b3c5b50afe059c64285bd082e09ec0ec83b702260f1400b81b084f718fc37786c30d8a12cc146800e80330bc400d85bb190a16d401384030ed2006407486bd06de09ec89d856b19b610cc1f98acf212e073c2ac83130b821cdc4848913162a1e8c5498ceb109509ee2018769003203a464285bb0b6a14642de857f004e1cf44848c61159e09ec0ef42d19096496c80b8a2884f73fcc96c83bf07821d7c3b0816b097e13f421c8682803300640d1c47303bd006620181a30a82369c01382f10ed216d439e89130f46242458a804f0b7632142bf80dd04f60dec00c86a7109509ee7fd863705a1068e20180af804e1da42da873d12261e8c4848b15009e15fc06e80af0ca2068c2e182e5017103763b482f1003616f4642857f062605f48e180dd01120bbc232837b049a09ec15b86711b9a0f040b54637880a12f404884f3124911ce2958c8488071bd42bf420d809e3fec25484631202022410984650d260832093c739122630148e087a30b8e17242e28403150a288457381c3025a048409380f508e606ac6d5446b88d60cea295c31322a611ae10c846a8403170c2e38aba815f080453540278b6a009a045c7490905009e29583f90bd6) (ReplayFast.packedGroup 6 0x13e4bc86f704860dbc33d402d8b863062001c0190006020c00c8003022603dc02a802d0ad6013c0988c3907e617fc97a855c826315ac0da85590c5a2bf2034d237168e18ba027c56b01ee0cb44d98c8506aa0efc073402d80321da4001811300aa0dec01680f70b6a10c41fc83f50836005c02783a706c20e1c29d88c7102e01a421d823505ee0962034c281044e04c412691ab05c601a202ac76900a9044e01685ea81a33ffc30c81e308d100b600c8003005a020e2b386e9077e020c18480f70eba0cac2ac845502a1020e2dd86e90ed2001c64284bd072a0c6c2108455048100b601680190ed216d439b89130f46000c56c813d010500b600c8769002e16d439b890b181600b461e89130f4624445948003003e001c0688a7114f22a0453e8a7f0a1e091c953813d035a282c91b8fff03c60b4c2e481b9188d034601680170b6a000c00c8769003e001c068813d02262a4a09ec56b01ee32142de85bb0526039c09e83bf06aa0cb2089c7371216302c61e89130f46244459489631b1e2b3c57492a7035a143c5708125048e1b6c0b540d180321da400b85b50e6e242c605802d187a24543d089130f4624445948003003e001c0898a8d152a283454892a703860ab491b81670b921714056839101a216540bd41138e6e242c6058c3d000e1d440898fa50a1e1cdc4858c0b254e244c3d189111652053c1239237035a05ae14e861a829f1cdc48987a30a762862089c73712261e8c6028909162a2444594890b181e302c5688197143a2b8c3178089055a433430a85c907ce053a041ca8f15962b6c287825c805b000c00c8769005a01565a186f706362d4c23182bf0aaa0dbc12286010c3a15ac492402d803216d43b48003005a15ac0b585c1118500b65498ae90e6e244c3d18acf0a1e216430d40038b6a000c23d80190ed20fe41e4841b00aa001c01683870bd6020c4568b810a9a237c41e84250b0e3a84081839703aa09d2041c5b50032015400183c9005a17ac1b8838708f6005c00f876907f2302c953841b0b6a10c4003842501061f7c6b28c630db6231c0b34083802e007c3b48431083610e468383a70afa3a2c2a9843b190a16f42dd81f500960a4c08986bb093e126413985431d7900b604185ea8007015400c8769002e007c00385b50e72242c484891318162c543d1800303b600b453a8ab1156e4a9c55a80831566256c31781678c2a184c088850d0539020e0db8083168500b600b801900061ce44848c61162a2444594890b181e001c92f802d02ce2b5c56c854b08922e042bc85510cd60e5c0eac6d500d1042e39c890918c2152c22489150f42244c3d1890b1816042c3b981bb1895059e1018019005a005c2da87391216303c92f81671212318400380030a96007c02a81db023a244c3d189111652302c1b381f103aa00e40ff92370591075600b87391212318400c80070a9611244858c0f24be047448987a3162a24445948c0b08de14bc0ea41f18a9610e408e80f324ca15f47458553190a07c451a4203803200b400b85b50e72242c607925f000e059c02a800303b62424630811d0a96244c3d18b1512222ca4605846f0a5e29fc0ec8ae0805b006400381670b6a005c39c890918c2000c2a58439003e01540ed89130f462c544858c0f0ed206dc56c8a7f0f32068c56c800718163a84719857d1d1628dc34c804b1f160da420384d90c9200b43668c7282cf16d400b87391212318400c80070006152c21c801f00aa076c08e80f312261e8c4858c0f08de1da44b98adb15021e6457481b715c62e040b38a1d0afa3a2c2a98c85147207c60fa8c670c260a4c02581b309fe1aec0a48273093d06de37b863901db25e465282da800716d400b873912222ca402a80190ed2007c00385c101720b0c0ed85c30b9217145588ab5036e2acc91b87391216302c953895b122a1e8448987a312222ca4237826705a60a145bf801d19c219240fa81ff04d219a46d586d5045203b40f88003081e130c14e83912352186a0f8c95b05fe02a431f819c803b24543d089130f4610f436685fb0c5607041c8801d204506de5a18dd7036e0c6a0edcfa5000d06de2fc84b3077d015600c8769000e16d402a83f508620f241fc8d8d070e17ac31c86f7033b1e6c64240558b6a00643b480070e6e244c3d18fa500aa06745388ceb1501067602a85b500321da40038fa5033a2a3c60c8ada833b015400b85b500321da439b890b181e497c0038fa5003e06745448c19156d067639b890b181e1e6448987a31212318458a89111652302c3b480070a5e1f7c08e81a30872067460c8a93036e2a440ecc44903ab3a84081810b04e906de003863912f2061411483eb1aba3a8408183430a6a0e841e886e4833b2a547ab8e83087e078c27182a704e2067202ac0170b6a00643b487371216303c92f80071f4a244c3d1891112c6363c605801f0b8202e416185c30b9206445448ab50f32143c30d81c100aa2acc09285ed03c606b63668cd480ab005c3b4812f16861bdc31c8dd70f3601541b9830d0d75068e0e08c66833b3a8414a401980320942093c74b24d9022e0be80e48033022c00b85b50a3e011c542841715aa00642b3802b022e15fc64285bd1a1a0aa42e0831b15da0a4c09383cf0ddd006600b85b50a3e2b7c0c789130f462424630890b181e302c20b870f15aa)) (q (ReplayFast.packedGroup 6 0x1dc409140a78c720c4c41280a7090a0a6c3054017802e009e0158046802f000c0158aab1af6005c02780e50c6600ac5788a990e6a244440c8d8f080e3a7432c802703ea18cc2038659150a1a3451e82f7184a095412d8a21045211d42b88195037a03d64808f8f0e8503b6537874d0a45005e0158abb00062bc454c87351222013c072801715ce18cc59480ed238e3d0c36140ed80562bc402780e5002e18cc32c8027873e4cf42db401780062aac00b85231af62aec54c8735121231843b98665122220646c78a85080e3a742d981f5147a009c17b825504b60b2c23a85850e3d005e0018aab0e6a24543d08a85002e4d1c537868d147a3cec1508a56802f000c5558a990e6a244440c8d8f12162f0c6bd863300062aac54284071d3a16cc0fa8a3d05ee096c23a801703790396015800301c7068490740d18cca148c2ec86a28193129c21e871a817b125425386cf016f117c38f40a7904a121414d90d8813710f428884a70e41022e2ee810519f901ae39982cf0e8d013e576802b8e92148a00bc5b70a66087c63b4003802e000c015841b01161da4027842d0bd618cc08086c50daa46d425d404f805616d4001808b0ed2013c304863300d6026c28d81850936029c1cf409b870e0fd41fc8007086236341e4406b8c6616c437b806b16a641f40b0408b805613da027c5eb0057000c00b804f005610b439b808b0c66018c0808a270d8a1b548da8bef14f900ae02780030b6a00ac0038a7914e21ce44848c61013629f43ff90d514fe02f44e5409b8056013c001808b0dee025c0e68a58811729fc027c0170056007c001804f013610b48da8769011618cc74e806303ea1cdc4858911181e20646538a6714d602767f68a248137013c00b802b003e000c045809b013a02dc06481cd0c661cdc4858c0f172e244c3d1891112c6363c0038a6714b6049436a87070b823062064c73712123184003874d16c6299a05bc02b039a02da035c6330dee1b140b786111ee21a3403540b7802e00ac027808b0136027400186330dee1b140b7800714b600b486a8b43257607bc64285bb051a12e4278914a813b00ac3b4804f0106001a04dc02b016e001a016c02d000d022e0ef804f802e00ac2da8003009e022c04b832b01921da48da863300c610b474e81f5003e1cdc4888819012e1d7c04d890918c2363c4858c0f0daa1a540038645187e0614642837507f60a8c92f832707220c640638f490afa038c0d38e7b19d2143426a409b95a228c48608fee8117022c04e800300561da402780c1236a005c0038645190a16f4151809b15c22ad439c89130f46242463089111b1e170c0d188a31702184c574850d12de28dc63984d50db633a204dc01f01f6159c37483bf0136058a027c0030056013c04b86f7065602f4064c72f00ed025e319819c809f022c54985b50056013c04b87390ed224446c7890918c2244c3d180c9162a258c0038ab515c2162461b812518321b542e087650d4e0e5c2b58d4c8193001c2e187ff18322b8a027c02b002e000c045804e812f00ac00b85b500062a3439b89111652025c566809d017a039486a8f4320f902f63b480a7073e1bc2053c633000e32142dd82931a0a4cf42fe8427097102762da8ace812f18c40458501009e109c07586f7011316cc659404f8a02109c2d981a8805700ac28f8a84805700ac02780030286005c2da857f0e9229bc8de869f0e6a242c6078ca703ea3144576402b8006050c00b857f0056360c04e86970e5a022439c8909162a030405383970e923a1a044c0fb01822584384402b8afe013c0a1870f012e02f40688739122224244898b29162a30143d1851f12f62a64573802b0386022431780c901da0e8c7e040ed8102169c2d740c9819203d409040d18e722424630855b0e922a643ff8aba817b15fc05bc5b51f49025e00181431e5207d402780970afe43a45b3409780061a1c24d8f29236a005c18d8c8502fa125c15d82b90e86029c1e78db31cb2025a027c0170add00661cd8f768007006402780030c11013e0018019000e013c057c74d14c9015609286db016d013e00189cb0006005c02785b50032007c00380af00aa3de439b890b122224244898c0b181e2ca458a87a3187a1e647d28c0b0ed2001c3a68a6714d618bc05e80b714b502f628d80070b76159c37480bd097232143018e3f0aba3b5c00740bd8dd2001c2dd84b90ace146c320873103de0d6c5ae86ca816f143c0d6824702d502be0018017009e16d400c801f000e1ce4266890b122224244898c0b16521e8c3b48fa501061d346308b15000e14bc52f80af14ce170c3ef811d08de0762027c0170032007c0278a7b000629941c280550ed22b6c2da8acb0c72001c2978f790ec6034428d909702fe02f405b8b9501da3ce450b40d19596259c55887390b86244c0cf87a31e59013e02a8017000600647bc86390ed216d400f8007009e146c84b817f016e02f45ca8fa501da272c39b890b181e2e5c48a87a112261e8c605879901061d3452d8a09035a0342076c49312e9034628781c30ff60224068404f80aa005c00180190b6a007c0038739121231847d280f70c721bdc3b4800701ca43543ef843901da013a07bc7391212318448586390dee1da4003874d14be02bc3ef8b730afa10e42a98ca51b71020e3a68a6a80ab077c001c08b0005) (ReplayFast.packedGroup 6 0x4242c1800300121c3c0729273063e3e8c3a58a651296299c39c8f0d1212244c48a8bdb176e1e8c3d0823d20ce1664073875b1eaa1b8414e806a81cf17442e980e68213004c33885910af64b82072c017004e00243758639099e1b0c2f186c5120216442cd858f0b02168414882b9051a0f1419d800f01be492c0c181b0804f17ac37a81df0012005c3878aed159e4a6c39c8909176e2c54630808b156a009c0848ae101ca4752084c44f06360394182408b8b9a022c3ad8d851dd60b3c2b9874681ff000408340e58a3a057c19f858d0e4e16442bd872d03e5009e01385ea81a3223c28940b38b2215ec298853300ea0a8c1084085867e04342b14027804e2bb2006c1c102f200341ee83d9112e0b14133406b888608bc17d40278e9229fc0018009010a009c00b870f154a1ce44858909122624545e18bb7162a1e8c3d081df056a3d544b78ad925362b84724875b0b3223d43708f0d045e0392013ca7f15b2013c01380850e7201ac00b870f0012000c485890912262f0c6078bb7162a1e8c3a58f5512de4a6c534875b007a1b545288e490f32402459e84e304522a4c7fa9105146d01ae33280170e1e1ce44848bb7162a318455a929b0a961d6c272806a810b00244cf8a7f15b2000c00b870f004e02cc0688aa50e7224543d089130f46242c2e6875312de29440428ae081a3009c2e885d30166000c0048aa5002e1c3c06880170e1e4a6c56c87391216242448a8bc3162a1e844b78ae10b3241643178e4901cf0204072c29d105a02f2068c31f15b21d642e985d10b9a2b8439c86e31212245458a87a101a2045c0e28cf681a31ce448a87a10b3217442e98265113a020447689130f46286c42c82ad001a1b445a740b395b2034428e85c1002e0024001804f0e72242c4848bc3162a4a6c1a28b3d01e62a4c059826281a347a401340b78e6a242c60592a7181e1d2c04dc115007102165da8c0f1786302c2e89067167a021486681e309c621e4134864881331b143618961238e3a7201ac4cd128d00ae7aa8f2d03ad009e0048ace802f105c004c77d004e00d40158009002e160c05b809901362d445738f0d1479026e00b800901ca02da04cc6330ada3c64345845d01321be46288521013610ac25c9340816f077c01ac02b0012005c01a80b701a243b409f856d1ba616dc2dc848501cd00d65768a7f15d200d400b802b0ada2b8439b8909176e2c544dd4035802e00ac2b680090d16148418d868b08ba18c401a81eb05c1039635285de809f000c552402b804e002400b804f005603945428739121624246078b1501da1a2c352855681db29bc0288c5103ba295a072cb510057002402786330c8a005c237860f0006148c07280b700562b9c5428aab15e22aec52b8737121624444848bc3181e363c58a8c610a5a1ccc3178b8104ce225c47480d10daa125408986d30a224982068c6330be102de004863301ca005c34591b118a2108c2ef831b12c2048a058c0c702110026013800900562a1204dc51d0a4a1562004c009013603b2053c45d11fd026e5a8800980562b7c0538ae7009e02c40018aab12f6005c39b8909162a24445948d8f1216303c60580d108de183c91b812b001233fc68e8059147a04f452b852d028602dc04d82e903120e8c1a280f301fe04ec2b4800f0c9a0a640fa82bd0b6d050e39b8911165219a468e8d8f1216303c5e18703088e1b340109002827b000c5558bc3038e2bec8a9412b80562b7c00b804f0162000c39b8911165203440538ae7246e2aac4bd89150f42242458a8d8f1216303c605846f0c1e1b5436c812b01360e8c1bb86df17b60d141ed82ab047603fc38985690c9104ae0018aab0ada14b452b907d090a16dc30f855d052609e43068670814f00ac56f80031556005c02780b10e6e244440c8d8f1216303c5e180d108ba18e4053803514ae28f41028fef04521a1436a812b19d22ccc1ae8a2081a300ac57840bd87b641841ec40b1816200ac023800315be2bc455d8aab0e6a24543d0890918c22c544858bc30c1e02f439d894d0d9e1b34068413189b613746c240d194de2a144bd85832052334408181e303d21fe43e88b131952036429940bd80562b7c05880d1008e000c5788abb15561cd448a87a112122c544888d8f12162f0c00b846f0c1e011c542897b0b0640a439980bd0d9a1252068c04700062bc455d8aab0e6a24543d0890918c22c544858bc318163bac068409b84ce048402f809a81a3011c542897b0b0640a439982cf0b320482058c003002e013c0158a8515e22b7c068804715762aac39a890918c22c544888b291b1e242c6078bc3181625ec237860f02622b9c0048669062248dc68e8b890af201648338733052a159412580b082630d9c023800315e22aac39a890918c224446c7890b10d22f0c542897b002e11bc30785230bb2392409880bd0baa1cec4a68d85087a040c27087eb02a6165a098c63900062aac29980e501ae295a068c04715762aac39a89150f42242463089111b1e242c2378eeb18c22c546078bc3008e25ec30780d115ce1b6c833873304ce026c125902914ae0e5c1898e030b6d02de17680b682430b4c13381e3087a3322089c4c90a6103ee51592b91fdd03de20f890a806b11742b68035091a1a642f7826d0a4210dc43e831b24f60b7c0fb83828137225c04d40e58626)))) (q (q (q (ReplayFast.packedGroup 6 0x18e437b80070e9a296c8a380a70d320b6a040c73912261e8c1d5890b17862f944848c6112222ca404080830e9a297c2e1811d020607f413a4081978614c420885331afa020c088815b1aba1f7c08e81a30206055a00dc3e1000d005e006800900221da418f800700060c4c03b832b002e259c53d8acb15b62a8439c890b12222424489891519ee2f0c5948b1518c21e8c3d085310756044400d8547053e009c3b28ad7072e3b7c01283ed062a14ec0e285ae804b3b7c5da866d038a06ac0e1814b081a129c1ed401b8a6229ec67b8191156211bc2e18d5d0346389404385ac802f0044004831300ee0cac00b8d7d004a29c439a8909162a006c14f90ad0eca003c1cb8459040e35542b1401b802e00340128a79001200443b48007150233dc063873512261e8c0889153121231844888b291afa29c400d80b914ea00fc08b8615169a29f40ba923706a5009600b800d001200440038d7d062601dc1958081053e009c8568765001e0e5c39a8d7b121624444848913004a10445e18b29162a1e8c2998fa507560c4c26c829f1dbe022c0d5866d0692081c5dd408b86260a7c5488459040e209401d8139143213f40e183ac8103005c00480110ed2001c6be8313063e01fc39c890b122224244898c0b17862ca463087a30a66031c8a9833703ea020429884110a662f947248c611afa192c045808f156e044436780cd0bf62ed2047cc610b8635743ef8e0d03462e2477c806f01b22c8c3e9871101a1022e6be8ae31566044436785c30fbe22dc015408180120c4c03b832b0ed2001c31c803f15120e2c22d407f801a076c004403f80120c4c03b8007000618e45a180a301f216741114017801200441898077001a000c5398017001a000c54f800900221da4553873512261e8c0038111122a1e844848b1512222ca46c7890b181629cc4ab831300ee0cac18f829f0eca0e5c0138aa3246e16640b385e10b92099c402803f0d9a10f40b587171f8d00fe2f482710411009e18982071685005e3b4873512261e8c4848c6112222ca45538a9f12ae001c54d85c3169a33ac3ef811d240a10e408180131546042c13a4013800e2d0c09780a312f21674124401180121da456c800d0012001c0018ae90e6a242c489891518162f0c3d187a11f4a077c1898a7f154a0eac7248cf7018e04448a981f50802249c0c085f300e600448d78a1b10b2052c3fd8c728023088c83f801507823732006c76b001300440aa8009004e003431980170006004c555873912162f0c29884070bb61a7434f8723013100260088155002e009c0068c5300221c3c004800300262a145558ad5147a1ce4485891112262f0c40c8b290f4614c41d584071d3a240c2ed81f515ce1a7411a8a9917be0954238847505d619bc0358612801b004400b8003007e1d34006403f82aa1c3c3a4897b150a2aac56f8a5701ee063a006c01102aa00445b38011004e00240018313001a004c5428aab15aa343467b8a21018e454c8d7907f0702182c0c0816d0b25003600b831300221c3c0048003002625ec5428aab15aa2b7c2e285c90e7235ec67b8d7d1226245420c80c70f461e848a98337001a07d467084e30b32419404781c320fe0d4451040138e92004600984610006005c0138011002600fc03f8c1d0006005c0138011002600fc004807f04561a7c3a58b7b01d901fe0048583004e005c387800314de252c52c8a5d14c628fc39c890b1212244c48a8bc3181e2edc58a8c610f461e84624852d20120d14045822900fe299c786862f04762894040869f0eb64d1c370846f010e0d6412f8b8281031ce448a87a1010101fe37582d8807f18cc028869d1bce12bc8e3910d007d004600880470902004e2bd8027002e004c29e828f00fe02f45fa82990b9e465a05ec37f052600fa03fc0130882131414984b708a501ae2738144807f164403a4011804e005c3878009000600444bd8a8515562b5456f87391216242448a8bc3162a1e8401f8ae700d6160c5378599021e4a0c11d80bd00fe0e141b5407f9c9201fa05ec1c107120f6203fc55f09c63382035c7391216303c5e18c0b12f60d9c0848a571e5e43343fa9067045d00fe0138017001200fc072811523790046001806b002201fc2c1927313961ce448a87a112122c5401a874b14ca28fc53383430b3208ec018407f800601ac39c890b181e302c01a836700fe29cc53d8a410137433404d407f874a002415a8017002201ac38780e700fe009c00b80130e7224543d0890918c22c545db870f01162cd41a2862f01e602043ad86d50bc641f418d828f1a1e0312040c5d10ba6098404087dd105a02f40e1812280ff1ce448a87a11212318458a8bb71216303c5e1803515ae293c724808b06860d147978c4903c6138c3ec880d11e23fd464a812b0eb623d403f80ff047d04ae2e981239ea233da073c009056a009c00b80130022000c0358739122a1e8448987a31212318458a8bb7006a1c3c5508aa3068a2cd42cc862f01ce18542b9875b0376070c2a586d50dc20c1c2f1907d0151039e48a87a10b8217442e685d301ce098454d82ad0fba147408384c50a7a12dc05440118006002439c890918c22c545db890b1786005c013811524e6160c3878fa30e9629940458b3d14be004452d4115804e005c37586390b221682035c027002e04244aa8017004e) (ReplayFast.packedGroup 6 0x1ce44858bc31c923cbc48987a312222ca46078fa50f3233dc1d580611d8614c401884a111de104467086d1022213b44f183a1046e2f6a00ec73912261e8c4888b2912c6363c4858c0f18162a7c5398aa115462a9c3cc8055003a1ce44848b150c5e24543d089130f46242c60581c1034618ac1c8861b07ba04441d187150e2e0a145da864916fe09a200ec73912122c54317890b181e1e6448987a3181604440b385c90036099c185801d0c360ff426183d307aa3b7c192402787a60f540cf40238e72242c6078bc3181600d400f8007004e3cbc3a68ec30a62008c53d84290071008e39c890b1786001c7d285310e9a007c79786f70cca244c3d1890918c200d43b483ab006e2b6c5328111007e2ac43a8873912122c5433286a3122a1e844888d8f1ebe00ec25380ad054e0f440118bd6807f044429885c30fbe405c7128087026500de39c89130f463e941d5890b178614c47618cf71e5e18e460780351c921044214879903ae018401088ef0e72242c5e18e4912261e8c4848ce10da21b14088828304ce08dc3e040278c721bdc3b4873912261e8c4848c61122220646c78035000e2a7c5398aa1154e1d3452e803715362d4c013803b072e375c7cd8601088a061415f8463059900ee37b8b530c722f6c0778229052e15540c240378ed22a9c31c86f7000e170c3ef843912f219ec11480fb17b61a641d08a87087e034a013c0a3014e08a407d40138026002c0068009003e001c39c890b1222244c5e18c0f16521e8c0278be51e5e3e943b48a7f15b22b84761853115d20eac3cc8e490822044427640138016002400f80070026013c3a6876912de2b645748d7d19ee1ce4549834f01ae035448589111af600cc605836b103210641b68a3680271994005800d0012007c0038003154a3e944b78a7f15b22ad46be8cf71af63b0c39c85c301ae10642088429122636145eb87a3071e38340f481311c09004620380568017004400486090016002400983130102081c61f400b8012001c00884e9004e0024040876900220fe41b8838700060ecc00684310026106c212831300ee0cac14f90ad0eca003c1cb80370876002c1fa803f040e00ea01fc43b08360e9c1b28f31026e0cda005cb3d169e002c036403780120204189807700260cac14f90ad001e13643b2839706ce1da400883f906e2000c1d9800d0862106c212831f01060e9c0e1831707ea14a422c803f090a06142b181390c1a492c27e8ff322a613fc28a81f50c3601d458e88c7119e05c446a84190f42192c01b86cf088500fe29e820f0e81009e0088009000e004c040802709d1006e2e28468802700440048007001a004c27480110862002400183c9083611ec68383a70626005c43d83f908760bdc040863300ee25b400d832b03ea0e1c0328235161e09541cb8c088027004400684310012001c00183b3083611ec1b8806f011610ec3b483f900260e1c11a842500d200fc3678167118e349c40b85310c8e3fba01fc38700d20f24145823505ee341c85986d919020414285826703f21e9446d4013802200240408007001a13a4004801106e201bc1fa8431000e000c1e4841b08f6341c1d3831316f200fc03b859d22a6004c22b80de811700441e4800d08620024003841b08f6341c1d3808109d2020e1a88009000e000c1898077235e0cd419586f30b26083c0a680de810300442f5406f802210c4004800700060ecc1e490f30a1e1da41fc402595463c3451540178ed20022008c0090022001c00180170ed218cc00d8025010201bc39a89111212206458a8d7b080e3a740fa821d10961d3452c809d14cd02060048007004a000c008801700361dac3b486450102014439a890b1212244c4348b1518c21e8c7d28cf71af6101c3508e9d094608741cf925b08de1f7c08e8e0d0b86319c1f6818d01562bd42cb8175083a1d340a987f310e902060048007004a000c008801700361dac319831f06ce0c4c2d880f900ee25b4195800f0e72085c10e8cf70d86019425984ab1216242448980a9018e128c587807510d22c543d18333072e05c408b80d90f9a1fac7d280810c2a188c2cb40818b86396a012c0030012004400b801b0ed61da4319800712ae2a7c5398aa715461cdc48889091226363c4b18b150f460094037805114ba49246cb9329043a1a9474e8e6b150e101c23b8667024901be1038824804b000c0048011002e006c551876b0ed229cc55387371212318458a891110322a7c4ab800715361f7c08e85c3170211240378ddd24b212440c58a5d14560c4c17b82d712d9006e31986f702de04d436282a512f2404c1fd91c701ea3dc200bc1df004a005c027801117a6006c00485310a66101c063830f0e86240420284d101b9005e0ef8017004b013c00880090ed233dc39c80c71222454c40c81f5043a2b845748a37046a1a6a00bc011009e077c0048d0f0c621dac189812f0e62454c1878401035e030c00b8dcc803718c4004800306261cc43a1805d030e3e3c26b85f2802f09fc1df40118012001c00b80af002e00340048011063e001c001801b025a002400387691f4a1ce44858bc30a62104448987a3075614cc5f28e49122a1e844848b1512222ca44348d7d0ea202042a3808b0106044417c9237019a0b4c1308669004a1d343f6886b0daa0e5c0b987650b821c72045c0091afa)) (q (ReplayFast.packedGroup 6 0x1fc01383f90c1e10941b385b1000233c406a80cf074e001441e885b115a231447d83ab0222004402f82a305ea02b41eb81b3072e0e8415382850fda21ac3ed81530036151c0118601020e0e1c8848765068e003c36a8235021a0fc4245843b02b202fa00dc05f000e04443078425079211ec80b8e0d0a960fd421c801b070e246422481fb094a0c8c2268596803718cc37b868b194a0f8a008c00d083600240038003076604441d5800b003e009c00986450062151c01183870c5e0a143ed8029020e08ec1a340058012000c00683b30026002c00f8bc3181e14c400883228003005c03f800d07f2008441e885b118a23ec006841b0012001c00183b302220eac005801f071e009c21280130c8a006c00080050062151c0118025070e14340d5861b07a20d0a00dc00d083600240038003076604441d580130016007c1c780270c1e10943228029168222a441c8b2d03ea006c74e84c10a1a164c30d818107aa14f438f801d015100a6006841b0012001c00183b302220eac009800b003e009c32280310046081c1c3896b0c5e0fac01440318c1e10941e4847b1c1a059c2868def059e135438d402180260024005801f001a106c00b838f06ce000c1d9807f004e0fe430784250c8a2f0c5a085310a66101c1908031070e00dc1fa84130812078c11784d50042208c11d81e1051201f42f68cd911ba16ba01bc0130c6619640058009000e000c3528101023217f426883bf1af2164a012c00103c602b43ec82a705a6070c08382370681006e0f1822f054e0b4c40583430462082a00bc5eb001b005c001800b0012007c03f873912162f0c003801b14e614c420389130f462a0408883ff1d86003453e8909162a303c0098a7f1d3a07d4191803b004a04b2016c3010059009639c890b000e29fc31985b106ce2f0c7978c9d129e24246308b1512222ca40128a75005a081c300884f05620e4c53882b3055644e2012c7df089215440e4827c8037002c004801f00fe1ce44858bc3000e006c298840712261e8c1d58c9d181e3cbc92f8909162a2444594800d002619143a880251d3a07d4191838f006e0114088838f19ee033c1d5862f06160d64706861b1a3a0f4418340458e72244c3d1811112162f0c2988cf7019e32744848c61162a24446c7803f0d4600b47af81e2806f0024005801f00fe1ce44858c0f00262f0c003801b0a62101c006925f004a3a740fa8323071e329c3198cf7019e244c3d183ab1e5e242458a891116521d445718a6b0c5e16c401b8d1d065213640a0800f004201dc1f5831a806f01ac04386150c26137c14e40258e72242c5e1853119ee033c48987a30756327479789150f42242458a89111b1e21a4574811115c218bc3a682d304ce1fb40b9803700560c2c63985c30c363d7c264830707a60ff200ec6d515f9006e00980030012001c005801f001a01fc39c890b1222363c59489130f46303c92f8aa3154a18cc55389630e9a297400d8bd703ea3a74628801d0daa1b0c0328afd238e0c6c352837d072e009200ec66b024a4b6c3528a868037004c0018009000e002c00f800d00fe1ce448589111b1e244c3d18c0f24be242458a8aa30c5e2a94553896307220e3c08881670b82170c2e48a9b0616006c14282070c361ea40e183d507a2283c17683fd1e1a0d0c15884c9008a199c23c8a86801b00243b4873912162f0c00e800d0a62101c0188a7e807717241bb8614805b1f6416981071f21003600480070016007c39c890b178600740098751001a14c420380310e72242c5e18f2f005900c600986310016002437b80891d3900b639c890b178614c448987a307562f944848b151222363c3328ae902221a8c2038f5f046646c4549400d8012002c00f800d0e72242c5e1801d17ca3cbc4848b15181e004c33286450ea22b445678023155e3a84016873912122c544888d8f12162f0c39d86a3092900b608984d5071e37e200ec003003a2a94011c0130c62002c00480030dee05bc78c91c70b66026200ec00900062a9c0068a9f0e72242463080130c62001c54d85c3005a152c54384390d1636d433d401380121da40098371003a0024003800d0862000c20d800b003e0fe41c383b3084a01a40138023118a0eac08882670062075c0908bcb1c9100c69538bbd0f31008e1d9802700d210946058bc306d616ac9538b410a620e1421e85690852207c11d8b30803b002400680130006002c00f80170766007441e88ad118a23ec1d9841b0046009e06b839119e1008e21883f9000e04441d580230cca0dc421287510bd61bdc3518e99046603241fa8267014e0e8462f402388620fe40038111075619941b884250ea20f2423d8e0d0a96143421c85eb12f21a8c11480c905ce0d0a00ec37108362f0c7978b3d168214c41fa83710852303c3cc85690bd61bdc31c86c505060784114822d0cfa1a6421d4013801600340048003003a004a00dc30b12261e8c4888d8f03c6006c2f68617004e1c7a00ec769003e001c39c8035121624444848913122a2f0c4348d8f16522c543d187a100460074797803114f62b2c56d8ad719ee0eac088862f1d8614c413082d30fe21d340b98037135a0d640b38ec115ee08ec2e183150cd900de1c78bd703f6211c18083ef0b2d00c639c890b178600747978c0f1c9200c467b85310b56128405d80a48063) (ReplayFast.packedGroup 6 0x1400f8a53003a28e43a4804f004229ac7378ae2800f147c01480070e92464c000802706260f7c1be931125b21102010c51d089e02849138030800f000401480030a3e001c39c890918c200143a4804f08820144886821f12da49c448081ed08460ee41cf8195004100a628f8029242900c62fa83b903c900a6003851f000608ac00080050e921ce44858c0f088200ac512891116522f0c01489ab247500ae31985bf096a3412014c22b003247dc51f8a09003f348406a81f50a6e3a7200cc5910021001e00280010032001c8ad890105e2119a00ec007120200048ad821d0036167c7ed40198006006400e851f159e47a4018401d8006006439c801f1211006e319800100c6036c09440198e92001401480030032007428f80310b8200ac3a4800503be1474000801b0d4a1104135830324de45b4126837907be472a00dc3b9003500c639c89130f46242458a8bb71216303c01880008057007400c80010a3e1ce448589091226303c5db8b150f4600ac2e38031a32600dc433402b800a1a3479380298436110200ec00b0033001400e801904361d242204019800a00a431980031d3a314435283b9238e4a5436184fb09f21d242b0851d003100a600080c1025100762d9849709ae168c03a4015a0fe037c111863f00e61b242c984b68017000c567400580160014920400b800a077c00280150002002c017834d003a0096000834d22fa08842f381292282240483f836f21561b242938f70803b1d2c52e8a5b206641ec4834015800a1cdc4858c0b181e30bc00a8001079a1d2c51f809b14b900565a28005800a2ba40028adb0016000400a802f037e3e7454a8aa703ea40ca00ac00515b625cc1b38001079a294c3a480130e7228e44858205003900160028ad9000a002c0008015004a00bc7ce929d03ea2a4c8198aa4804b0d9c39c890b1816303c6178001079a29448bf8038802b00140058001002a00bc7ce929d03ea079c4334015800a0d9c39b890b181600046078c2f0e9215fc43383cd01362942002c005004a1ce44888b290e9216440088030800b0094005800500023e7483f8dcd0a9219c418e80150e92173c2fe4005804a1cdc4858c0b000230bc3a4857f0b22004400280290056288a014c001079a02da008c0010c72133c2bd85bf00e9002e0089193002248f400580030e6e242463080110052008439b891116521d2c5128749007a26ac7d8403d8a3a18e439889010a4e12dc231836f080a123c0f2402980020f3439c822b121629944a58a3f1b7200766058c0f0071004600e80110016000c39b891112122ca4630851f159e286c0118749007a37dc55a4023a39a432200ec00b0e72004428f8aa515b229444858c0f146e14fc50d40118a3e00443a4804e802f374c00b40118046000c005851f0e6a242c607801d0b9a004403c91690a9e2a6a008c73512162f0c02a8011142e3274526401180161cd44858c0f122630148e08c0b06ce00041e6804500aa008c001800b0a3e1cd44858c0f003a171c1b18bc3002200a202ac0230006002c28f87351216303c00e85c706c628ac00881930a0a2a8a011c00b0a3e1cd44858c0f0e92013c0118adb14722a9c529853f1439013e00083130b2215ec03a82931c0619c41ef88d28047147c0058735122630148e0890918c2242c6078c0b06ce00041e68023009e01540228a1680ab33b45168a470a7e2ac2027c00b0a3e1cd44858c0f06c61d244898c05238224445948bc3181600041b383cd004600440188029008b281c0d28a0480632b5c36b92ae805300a429f802b9dce14145274029993a288a008c51d0002000c31c811f0022374c01484510df60f1c19f816500560542014c25305aa475c0cd40238e6a244c60291c11216303c6058001079a2a8452292b9007100765658a9f142a292c29f8a30802f00041898b0f1c064c440ae400b801601148c9400b808a48f402280030e6a242463080210006005c022801d0a3e1cd400589111652363c4858bc3181600a401189430ba2174c939874b187a29945048a670dae48dc33580590296048200ec045247a000c02287351212007402280030a3e1cd44a189130f462444594890b1786005c014874924e61d2c5328a09127e008c7d886d71a3a02ca011c02300621bec19f4045800200a41a5851f004a009a014c029232600a4574802914a2147c014800110ce00d400083cd016e2b6201bc0351436294447a8f7d1a4224fc157858a8063147424686390e16028c3068ed7005712dc2624029804a147c39c890b1786280a012c7490025005e28f8001002e00941a59193004f0c4c6278489066d009600b91930002147c00b8735121629445e183c310cd008e000834b0c72178c2c8890124561602010c74b24da46fa00fc749002600760938c611305006e28e85590aba222400cc60d0989005e28f874900261d2c5328a5d1afa296a009c0010b2215ec03a829306064bcc2eb40118a3a003631c8af90e62118c0f2400b8b8e250a004c0010b76095c0464007a1160002002caa303261d2c2828a5d10ce28aa001c781000300243b4800d07f2002400380030766106c212800b003e01fc00b800100f60e141cc8cf1000a3ab441e885b118a333c0e8801907ae0444142826705ea1f6c01585c31ea1000600b80130c660024005801f000e000c00683b30836))) (q (q (ReplayFast.packedGroup 6 0x108c480896c801f006c002800f0e6a242c5e18009000e007401581df00020d34220910d043e101c058833c803b0024318801b000a005c51e800f00062bc439a890918c2242c5e18aab000e2b544bd8a21009a008455d83bd082a33b407e814b0b963efc21c801d15321a2c1b4849f0122024c27790da803b1cd448889631032143c021927d00b6101c3c6825a8037001400b8a3d001e000c578873512122c545558009000e000467b8d7b080e006c573823515da18cc74e865903ea0e7c5ef802f0236288200dc00115aa2aac51e8cf7018e0c3c39a89130f4604444848c61162a24444b18d8f12162f0c322897b079a199401f8abb00ba17d454c850f15ee33ac30d85c10b9205d400d811701d1006e54c8a210772010c6578558802f00140078aab001200040038d0f22b500260028af115be001c0018009147a1cdc4888819001e2aac00b801b15ce012411a850515da1b5438985e304aa24040fa86470429006e0028aed000a0004003801b005e288400b800f15562b7c0048a3d0e6e24246308b1512162f0c6058af112f600f455d8ced01fa2d2c724814b1f7e3e44029835e8037001400780e2802f000c002800f15562b7c0048a3d0e6e244c3d18911165220644858bc318162424578800715aa25ec0008b3d19ee392454c8d7b022200bc2088a210296032c00b8ae7009248dc1f286cf0b92162a00bcaed18c228846ae8abb018e03c4000801722a60c741da9081090d003e2bf8005000e000457681bf01e100260028007001215fc39a890b17862aac000834b088216442bd821909a60cd406389010a723f6c01781a08013001c000834b000a00245558cf7018e0cdc18980f080130014003800315aa000400d8a21001e1cdc4848c6115da357409480091575006e0038001000a027c0128aec801f288439b890918c2357455d8aed00020d2c3c485e50c0e1cc435885bb0b7a118c269854103c9001e0028aed000e001400180010c66006c8de87370052242c5e1800f155614c42038e9d0232258426885fd0b260c746bc400f800a2bc4001801b147a1cdc48987a3000e46f4014800f15aa00040708097003a1b548da850515cd006e0078117000e18cc0028a5700062b5400083cd00362aac39c89130f46007c01380290006001400d8ad515e22a649a3868d08821644675933d0b82471c6418afd07ee1314876908e803f1ce448987a312122c544888b2912162f0c578897b1e5e33dc29880cf022200ec20385b30cb22b9c3528a990a1e10246c6861b005a08e41a9400f800e18cc0028a5700060004510873912162f0c607801f155615fc00d91bd06c632142dd82931a0a17f418e84b9033203ac0e982bb07d1001e0028aed000a2b7c52b8003031e242c6078c0b12f600041e68007147a08ac0d240078006001456f800700622aac011811715e2295c0c789130f4624246308b1512222ca44858c0f1786302c56a897b00020f341ab801314de3a8c59e8a99009600cc55d83bd012a39245738699086a00dc01c86cf087a133c3128035001e36bc06381cb04ce37940798f908073242458a89111b1e1cec351871a806f093c1748def20ae0a8c2754033809629bc751835715e22b7c56a897b0aea00cc5738049219a48dc36681e3006a031c7088147036603cc1a286150776186a01ac3270c8e2f52018c57f0047000c0028a57004628f40c7890b181e08141158c0b12f600041e680388047001452b818f1216303c5e18c0b12f600041e6802315563cbc67b80cf1af610a43a68038804700041ab80050006063c48987a31212318456a8af101c22aec100811d01e600742be804b2042052200ec20119d62a62003c003000a288456f8a57031e242c6078bc3000e2aac1ae8048800f15fc0028a2115be295c001818f12261e8c4848c611222363c4858c0f17862b546ae8c9d15762aac28d8007147a46f400585671d15002e28d800106de04a40e786390309001e002800315aa2bc456f897b049e0b1c02480f100020f341b380a503ea3214149916c800b0014003800b003a008c8c9802b80020d342bd88d0804700041a691930cbe0c4c7ce88d108020cdc1ce807101690076003800100160d3400282f10e6a242c5e1874900521104886821f080e0cf4063853924e5002e00e8ae917a200c4005851f005600743a48007000a1104151873912261e8c4848b1512222ca401a8a51154a00dc2e68ab50a3a05a401140378c26185447a8377071a0c2a018c51f0e72244c3d189111b1e242c607802b00160074003811700020f3494585d30ba2294451b8aa51cee398430d835301ae05dc192402b8e92001c0008005004e00748c9851f006a002c000800706ae00743a4800510ce110424b821b060645b48fd82770082294476191cd0e72242458a89111652258c6c78a931cee2b8460c871f08fa34742e98def05b9002e005801d8e920014014923d000a1d24014851f000e000c00e822b23ee250c512873712261e8c0158031067248ea018cd59236100ae01486330132296c9a38cc3073e297c37d8675078e14740424029800200ac220401d80020d5c00e80278a0e110200ec01300024d1c39c868d1222258c60f89430a1e0074220821b06064bcc9388fa8803b0104137806708fd001e0038ae90a3e001c0018a1d0e7224246309363162a242c6078bc3154e) (ReplayFast.packedGroup 3 0x1d242c880110b520e1c11a906b184e2c2c1d783b111be112c2bb82d2801f17ac004c00900050036001802908c1002e3b68000800b00043bf800480131dfc0004005800617ac00180010eda0012003c0070006011c23087490051001e00183a9000e10ec1b88205008e10c41fc842500020f3423080090766002c1c38235184e237c47288e71816303c3d18845254e14fc1938b35068e035c3ab89f68017000c02384610e920062004c00306e210ec1d483f90002146c070800b0ace00341c386d7085d001e0018005808e1d240098480800700043b68003000a005c00480070036003c576802900a211041cf910d043e)) (q (ReplayFast.packedGroup 2 0x14005800c800b0024000876d008e12040078007000a00041898011009e11042c8834d1f3a084c00a833680230024000876d02a9001e000876d0012011c28f80010eda001c004800d8002011c007877f0e920032003c0010eda00241b883b30752001421d84250002011c007877f000e0fe41e4847b08c2) (ReplayFast.packedGroup 0 0x10f02001c002800b0002003c3bf8003008e06fc24040058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2173072 : (runProg 6 (evenMask 217) (s2173072,get4 s2173072 0) p2173072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h126 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u118 := (R u128 (R u126 (R u110 Z3198 110) 126) 128)
  have u94 := (R u128 (R u126 (R u110 Z3200 110) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2173072 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3479,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z4013,Z856,Z856⟩,(R u65 Z1684 65),Z2427⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3652,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z4098,Z1003,Z1003⟩,Z1827,(R Z2644 u123 123)⟩,⟨⟨Z487,Z3830,Z487,Z487⟩,Z1194,Z2013,Z2849⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3941,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R (R Z1479 u94 94) u125 125),Z2266,(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3521,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z4031,Z892,Z892⟩,Z1721,(R u110 Z2465 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),Z4116,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1851,Z2687⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3871,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1286,(R u121 Z2100 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3959,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u27 Z1539 27),(R u110 Z2309 110),Z3339⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨Z925,Z4050,Z925,Z925⟩,Z1752,(R u121 Z2532 121)⟩,⟨⟨(R u65 Z411 65),Z3757,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z4134,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,Z2745⟩,⟨⟨Z574,Z3904,Z574,Z574⟩,(R (R u27 (R Z1343 u25 25) 27) u28 28),(R u110 Z2156 110),(R u128 Z3096 128)⟩,⟨⟨Z755,Z3977,Z755,Z755⟩,Z1576,Z2382,Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3618,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z4081,Z981,Z981⟩,Z1784,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z451,Z3787,Z451,Z451⟩,⟨(R u71 Z1153 71),(R Z4153 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),Z2823⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,(R Z1424 u91 91),(R Z2221 u123 123),(R u128 Z3247 128)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3995,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u128 Z1622 128),Z2406,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z4018,Z866,Z866⟩,Z1695,Z2432⟩,⟨⟨(R u71 Z308 71),Z3658,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4103,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1834,Z2675⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,Z1210,Z2022,Z2855⟩,⟨⟨Z686,Z3945,Z686,Z686⟩,Z1484,Z2270,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3545,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4036,Z898,Z898⟩,Z1730,(R u128 (R u110 Z2473 110) 128)⟩,⟨⟨Z368,Z3715,Z368,Z368⟩,⟨(R u6 Z1069 6),Z4120,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1879,Z2691⟩,⟨⟨Z554,Z3881,Z554,Z554⟩,(R (R Z1294 u25 25) u58 58),(R u121 Z2107 121),(R Z2908 u118 118)⟩,⟨⟨(R u71 Z727 71),Z3963,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1544,(R Z2328 u125 125),Z3353⟩⟩,⟨⟨⟨Z164,Z3591,Z164,Z164⟩,⟨(R Z945 u91 91),Z4054,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1760,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z424,Z3761,Z424,Z424⟩,⟨(R u7 Z1124 7),Z4139,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1924 6),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨Z578,Z3908,Z578,Z578⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2188,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z768,Z3981,Z768,Z768⟩,(R Z1585 u91 91),Z2386,Z3403⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3623,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,(R Z4085 u53 53),Z990,Z990⟩,Z1795,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z463,Z3810,Z463,Z463⟩,⟨Z1163,(R Z4158 u53 53),Z1163,Z1163⟩,(R u71 Z1988 71),(R Z2832 u53 53)⟩,⟨⟨(R Z627 u69 69),Z3926,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u61 Z1432 61),Z2252,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R u65 Z828 65),Z3999,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1634 u94 94),Z2412,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z4022,Z875,Z875⟩,Z1701,Z2444⟩,⟨⟨(R u71 Z312 71),Z3668,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4107,Z1037,Z1037⟩,Z1841,Z2679⟩,⟨⟨(R Z521 u91 91),Z3862,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1215,Z2033,Z2862⟩,⟨⟨(R u7 Z695 7),Z3951,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2275,Z3322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z903 27),Z4040,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1741,(R u121 Z2516 121)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3721,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1076 6),Z4125,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1889,Z2695⟩,⟨⟨Z560,Z3886,Z560,Z560⟩,Z1303,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z735,Z3967,Z735,Z735⟩,(R u27 Z1553 27),(R u126 (R u110 Z2363 110) 126),Z3373⟩⟩,⟨⟨⟨Z190,Z3602,Z190,Z190⟩,⟨Z952,(R Z4058 u53 53),Z952,Z952⟩,Z1772,Z2570⟩,⟨⟨Z433,Z3775,Z433,Z433⟩,⟨Z1132,Z4143,Z1132,Z1132⟩,(R u110 (R u70 Z1940 70) 110),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z587,Z3914,Z587,Z587⟩,Z1415,(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z784,Z3987,Z784,Z784⟩,Z1590,Z2390,Z3415⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3633,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z994,Z4090,Z994,Z994⟩,Z1803,Z2621⟩,⟨⟨Z472,Z3820,Z472,Z472⟩,⟨Z1174,Z4164,Z1174,Z1174⟩,(R u71 Z1997 71),Z2836⟩,⟨⟨Z633,(R Z3930 u53 53),Z633,Z633⟩,(R Z1449 u25 25),Z2256,(R u128 Z3296 128)⟩,⟨⟨(R u65 Z837 65),Z4003,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1661 u41 41) u49 49),Z2416,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z4026,Z882,Z882⟩,Z1710,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3690,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4112,Z1045,Z1045⟩,Z1847,Z2683⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,(R u121 Z1260 121),Z2063,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z3955,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u27 Z1535 27),(R u110 Z2303 110),Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z4044,Z911,Z911⟩,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z403 65),Z3735,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1089 70),Z4129,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1900 u69 69),Z2699⟩,⟨⟨Z564,Z3900,Z564,Z564⟩,(R Z1319 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z746,Z3971,Z746,Z746⟩,Z1564,(R u126 (R u110 Z2371 110) 126),Z3380⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3614,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4077,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1777,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z442,Z3782,Z442,Z442⟩,⟨(R u71 Z1146 71),(R Z4148 u53 53),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1958,Z2812⟩,⟨⟨Z609,Z3918,Z609,Z609⟩,Z1419,(R Z2217 u123 123),Z3231⟩,⟨⟨Z791,Z3991,Z791,Z791⟩,(R (R Z1610 u28 28) u64 64),Z2395,Z3424⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3644,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4094,Z999,Z999⟩,(R Z1821 u44 44),Z2632⟩,⟨⟨(R u27 Z480 27),Z3826,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1184,(R u71 Z2003 71),Z2844⟩,⟨⟨(R u6 Z650 6),Z3934,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,Z2262,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z849,Z4007,Z849,Z849⟩,(R u65 Z1676 65),Z2421,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3486,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z4014,Z858,Z858⟩,(R u65 Z1685 65),Z2429⟩,⟨⟨(R u71 Z301 71),Z3653,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z4099,Z1004,Z1004⟩,Z1828,(R Z2645 u123 123)⟩,⟨⟨(R u27 Z490 27),Z3831,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1200,Z2016,Z2850⟩,⟨⟨(R u70 Z670 70),Z3942,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),Z2267,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z4032,Z894,Z894⟩,Z1722,(R u128 Z2467 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4117,Z1057,Z1057⟩,Z1852,Z2688⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3872,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u121 Z2102 121),(R u128 Z2890 128)⟩,⟨⟨(R u71 Z721 71),Z3960,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u27 Z1540 27),(R u110 Z2311 110),Z3341⟩⟩,⟨⟨⟨Z161,Z3578,Z161,Z161⟩,⟨Z928,Z4051,Z928,Z928⟩,Z1754,Z2537⟩,⟨⟨(R u65 Z412 65),Z3758,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),(R Z4135 u53 53),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨Z575,Z3905,Z575,Z575⟩,(R (R (R u27 (R Z1344 u25 25) 27) u28 28) u59 59),(R u110 Z2161 110),(R u128 Z3097 128)⟩,⟨⟨Z758,Z3978,Z758,Z758⟩,(R Z1581 u91 91),Z2383,Z3388⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3619,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z983,Z4082,Z983,Z983⟩,Z1786,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z453,Z3789,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4154,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1976 7),Z2824⟩,⟨⟨Z619,Z3923,Z619,Z619⟩,(R Z1425 u91 91),(R Z2222 u123 123),Z3257⟩,⟨⟨(R u65 Z821 65),Z3996,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u128 Z1623 128),Z2408,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z4019,Z868,Z868⟩,Z1696,Z2433⟩,⟨⟨(R u71 Z309 71),Z3660,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4104,Z1032,Z1032⟩,Z1835,Z2676⟩,⟨⟨Z504,Z3859,Z504,Z504⟩,Z1212,Z2023,Z2856⟩,⟨⟨(R u7 Z688 7),Z3946,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1486,Z2271,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3546,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z899,Z4037,Z899,Z899⟩,Z1731,(R u110 Z2474 110)⟩,⟨⟨(R u1 Z370 1),Z3716,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1071 6),Z4122,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1881,Z2692⟩,⟨⟨Z555,Z3882,Z555,Z555⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z729 71),Z3964,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u27 Z1545 27),(R u110 Z2356 110),Z3355⟩⟩,⟨⟨⟨Z187,Z3593,Z187,Z187⟩,⟨(R Z948 u91 91),Z4055,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1763,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z425,Z3762,Z425,Z425⟩,⟨(R u7 Z1127 7),Z4140,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1926 u46 46),(R Z2752 u125 125)⟩,⟨⟨Z579,Z3911,Z579,Z579⟩,Z1412,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z771,Z3982,Z771,Z771⟩,(R Z1586 u91 91),Z2387,Z3410⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3625,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,Z4086,Z991,Z991⟩,Z1797,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨Z466,Z3811,Z466,Z466⟩,⟨Z1168,(R Z4159 u53 53),Z1168,Z1168⟩,(R u71 Z1991 71),Z2833⟩,⟨⟨(R Z628 u69 69),Z3927,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u61 Z1437 61),Z2253,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R u65 Z830 65),Z4000,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1640,Z2413,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z4023,Z876,Z876⟩,Z1704,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z4108 u53 53),Z1039,Z1039⟩,Z1842,Z2680⟩,⟨⟨(R Z524 u91 91),Z3863,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u121 Z1249 121),Z2034,Z2863⟩,⟨⟨(R u7 Z697 7),Z3952,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1505 u62 62),Z2276,Z3323⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z4041,Z905,Z905⟩,Z1742,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z396 65),Z3722,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1077 6),Z4126,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1890,Z2696⟩,⟨⟨Z561,Z3896,Z561,Z561⟩,Z1309,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3052⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,Z1558,(R u126 (R u110 Z2365 110) 126),Z3375⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3603,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z957,Z4059,Z957,Z957⟩,Z1773,Z2571⟩,⟨⟨Z434,Z3776,Z434,Z434⟩,⟨(R u71 Z1139 71),Z4144,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1944 70),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨(R Z601 u5 5),Z3915,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1416,Z2201,(R u61 Z3225 61)⟩,⟨⟨Z787,Z3988,Z787,Z787⟩,Z1595,Z2392,Z3417⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3635,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z995,Z4091,Z995,Z995⟩,Z1806,Z2623⟩,⟨⟨Z474,Z3823,Z474,Z474⟩,⟨Z1176,Z4166,Z1176,Z1176⟩,(R u71 Z1999 71),Z2838⟩,⟨⟨(R u6 Z638 6),Z3931,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1465,Z2257,(R u128 Z3299 128)⟩,⟨⟨Z840,Z4004,Z840,Z840⟩,(R u65 Z1670 65),Z2418,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,(R Z4027 u53 53),Z884,Z884⟩,Z1715,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3692,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4113,Z1048,Z1048⟩,Z1848,Z2684⟩,⟨⟨Z529,Z3867,Z529,Z529⟩,(R u121 Z1261 121),(R u121 Z2093 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z3956,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1536,(R u110 Z2304 110),Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),Z4045,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1748,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z405 65),Z3752,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4131,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1901 u69 69),Z2738⟩,⟨⟨Z566,Z3901,Z566,Z566⟩,(R (R Z1320 u94 94) u122 122),(R u110 Z2148 110),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z749,Z3972,Z749,Z749⟩,Z1569,(R u126 (R u110 Z2372 110) 126),Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3615,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4078,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1778,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z443,Z3783,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1965 7),Z2813⟩,⟨⟨Z610,Z3919,Z610,Z610⟩,Z1421,Z2218,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z792,Z3992,Z792,Z792⟩,(R (R Z1612 u28 28) u64 64),Z2399,Z3425⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3645,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,Z4095,Z1000,Z1000⟩,(R (R Z1823 u44 44) u52 52),(R Z2641 u123 123)⟩,⟨⟨Z481,Z3827,Z481,Z481⟩,Z1186,(R u71 Z2004 71),Z2845⟩,⟨⟨(R Z656 u46 46),Z3937,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R Z1476 u94 94) u125 125),Z2263,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨Z850,Z4008,Z850,Z850⟩,(R u65 Z1679 65),Z2422,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3488,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z4015,Z860,Z860⟩,Z1687,Z2430⟩,⟨⟨(R u71 Z302 71),Z3654,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1005,Z4101,Z1005,Z1005⟩,Z1829,(R Z2646 u123 123)⟩,⟨⟨(R u27 Z493 27),Z3832,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1202,Z2017,Z2853⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3943,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1482,Z2268,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3528,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z4034,Z895,Z895⟩,Z1725,(R u128 Z2469 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3712,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4118 u53 53),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1875 u5 5) u53 53),Z2689⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3875,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u121 Z2104 121),(R u128 Z2902 128)⟩,⟨⟨(R u71 Z723 71),Z3961,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u27 Z1541 27),Z2315,Z3351⟩⟩,⟨⟨⟨Z162,Z3579,Z162,Z162⟩,⟨Z931,Z4052,Z931,Z931⟩,Z1757,Z2541⟩,⟨⟨Z417,Z3759,Z417,Z417⟩,⟨(R u7 Z1118 7),Z4136,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1918 6),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z576,Z3906,Z576,Z576⟩,(R (R (R u27 (R Z1345 u25 25) 27) u28 28) u59 59),(R Z2167 u122 122),Z3098⟩,⟨⟨Z760,Z3979,Z760,Z760⟩,(R Z1582 u91 91),Z2384,Z3390⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3620,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z985,Z4083,Z985,Z985⟩,Z1789,Z2594⟩,⟨⟨Z457,Z3791,Z457,Z457⟩,⟨(R u71 Z1156 71),Z4155,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1977 7),(R Z2829 u53 53)⟩,⟨⟨Z622,Z3924,Z622,Z622⟩,(R Z1426 u91 91),Z2250,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3997,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u128 Z1632 128),Z2409,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z4020,Z872,Z872⟩,Z1698,Z2434⟩,⟨⟨(R u71 Z310 71),Z3661,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4105,Z1034,Z1034⟩,Z1837,Z2677⟩,⟨⟨Z507,Z3860,Z507,Z507⟩,Z1213,Z2025,Z2857⟩,⟨⟨(R u7 Z691 7),Z3947,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1487,Z2272,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u27 Z900 27),Z4038,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1733,(R u128 (R u110 Z2477 110) 128)⟩,⟨⟨(R u1 Z373 1),Z3718,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z4123,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1884,Z2693⟩,⟨⟨Z556,Z3883,Z556,Z556⟩,Z1297,Z2112,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z730 71),Z3965,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u27 Z1547 27),(R u126 (R u110 Z2358 110) 126),Z3359⟩⟩,⟨⟨⟨Z188,Z3598,Z188,Z188⟩,⟨(R Z950 u91 91),Z4056,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1768,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z428,Z3763,Z428,Z428⟩,⟨(R u7 Z1129 7),Z4141,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1935 70),Z2765⟩,⟨⟨Z580,Z3912,Z580,Z580⟩,Z1413,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z772,Z3983,Z772,Z772⟩,Z1587,Z2388,Z3412⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3629,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4087,Z992,Z992⟩,Z1798,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z468,Z3816,Z468,Z468⟩,⟨Z1170,(R Z4161 u53 53),Z1170,Z1170⟩,(R u71 Z1993 71),Z2834⟩,⟨⟨(R Z630 u69 69),Z3928,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u61 Z1443 61),Z2254,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R u65 Z832 65),Z4001,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1644 1),Z2414,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z4024,Z878,Z878⟩,Z1705,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3672,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4109,Z1041,Z1041⟩,Z1845,Z2681⟩,⟨⟨(R Z526 u91 91),Z3864,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u121 Z1251 121),Z2038,Z2869⟩,⟨⟨(R u7 Z700 7),Z3953,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1506 u62 62),(R u61 Z2292 61),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z907 27),Z4042,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1744,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z399 65),Z3724,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1079,(R Z4127 u53 53),Z1079,Z1079⟩,Z1892,Z2697⟩,⟨⟨Z562,Z3897,Z562,Z562⟩,(R (R Z1317 u94 94) u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z743,(R Z3969 u53 53),Z743,Z743⟩,Z1562,(R u126 (R u110 Z2367 110) 126),Z3376⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3610,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4060,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1774,Z2577⟩,⟨⟨Z437,Z3778,Z437,Z437⟩,⟨(R u71 Z1142 71),Z4146,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u110 (R u70 Z1946 70) 110),Z2806⟩,⟨⟨(R Z602 u5 5),Z3916,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1417,Z2211,(R u61 Z3226 61)⟩,⟨⟨Z789,Z3989,Z789,Z789⟩,Z1601,Z2393,Z3420⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3641,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z997,Z4092,Z997,Z997⟩,Z1812,Z2626⟩,⟨⟨(R u27 Z477 27),Z3824,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1178,(R u71 Z2000 71),Z2839⟩,⟨⟨(R u6 Z644 6),Z3932,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,Z2258,(R u128 Z3300 128)⟩,⟨⟨Z845,(R Z4005 u53 53),Z845,Z845⟩,(R u65 Z1673 65),Z2419,Z3456⟩⟩⟩,⟨⟨⟨⟨Z35,Z3515,Z35,Z35⟩,⟨Z886,Z4028,Z886,Z886⟩,Z1716,(R u110 Z2462 110)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1849,Z2685⟩,⟨⟨Z532,Z3868,Z532,Z532⟩,(R Z1263 u91 91),(R u121 Z2096 121),(R Z2882 u52 52)⟩,⟨⟨(R u71 Z714 71),Z3957,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,(R u110 Z2306 110),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),Z4047,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1749,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z408 65),Z3753,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R (R Z1105 u94 94) u118 118),Z4132,(R (R Z1105 u94 94) u118 118),(R (R Z1105 u94 94) u118 118)⟩,(R Z1902 u69 69),Z2739⟩,⟨⟨Z567,Z3902,Z567,Z567⟩,(R (R Z1321 u94 94) u122 122),(R u110 Z2150 110),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z751,Z3973,Z751,Z751⟩,Z1570,(R u126 (R u110 Z2374 110) 126),Z3384⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3616,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z4079,Z978,Z978⟩,Z1780,(R Z2590 u118 118)⟩,⟨⟨Z448,Z3784,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1967 7),Z2814⟩,⟨⟨Z612,Z3920,Z612,Z612⟩,(R Z1422 u91 91),(R Z2219 u123 123),(R u128 Z3245 128)⟩,⟨⟨(R u1 Z795 1),Z3993,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1613 u28 28) u64 64),Z2401,Z3427⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3647,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1001,Z4096,Z1001,Z1001⟩,(R (R Z1824 u44 44) u52 52),(R Z2642 u123 123)⟩,⟨⟨(R u27 Z484 27),Z3828,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1190,Z2005,Z2846⟩,⟨⟨(R u70 Z661 70),Z3938,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u94 94) u125 125),Z2264,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z852,Z4009,Z852,Z852⟩,(R u65 Z1681 65),Z2424,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3489,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z4016,Z863,Z863⟩,Z1693,Z2431⟩,⟨⟨(R u71 Z303 71),Z3656,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4102,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1833,Z2674⟩,⟨⟨Z496,Z3854,Z496,Z496⟩,Z1207,Z2019,Z2854⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3944,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1483,Z2269,Z3317⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3540,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4035,Z896,Z896⟩,Z1727,(R u128 Z2471 128)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4119,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1876 u5 5) u53 53),Z2690⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3880,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R u121 Z2106 121),(R u128 Z2903 128)⟩,⟨⟨(R u71 Z726 71),Z3962,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,Z2317,Z3352⟩⟩,⟨⟨⟨Z163,Z3589,Z163,Z163⟩,⟨Z937,Z4053,Z937,Z937⟩,Z1758,Z2560⟩,⟨⟨Z421,Z3760,Z421,Z421⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1921 6),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z577,Z3907,Z577,Z577⟩,(R (R (R u27 (R Z1346 u25 25) 27) u28 28) u59 59),Z2170,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z761,Z3980,Z761,Z761⟩,(R Z1583 u91 91),Z2385,Z3401⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3621,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z4084,Z986,Z986⟩,Z1794,Z2613⟩,⟨⟨Z459,Z3792,Z459,Z459⟩,⟨Z1158,Z4157,Z1158,Z1158⟩,(R u7 Z1978 7),(R Z2830 u53 53)⟩,⟨⟨Z625,Z3925,Z625,Z625⟩,Z1428,Z2251,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨(R u65 Z826 65),Z3998,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u128 Z1633 128),Z2411,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z4021,Z873,Z873⟩,Z1699,Z2435⟩,⟨⟨(R u71 Z311 71),Z3663,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4106,Z1035,Z1035⟩,Z1839,Z2678⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,Z1214,Z2028,Z2859⟩,⟨⟨(R u7 Z694 7),Z3948,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2274,Z3321⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z902,Z4039,Z902,Z902⟩,Z1736,(R u128 Z2480 128)⟩,⟨⟨(R u1 Z379 1),Z3719,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4124,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1886,Z2694⟩,⟨⟨Z557,Z3885,Z557,Z557⟩,Z1298,Z2117,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z732 71),Z3966,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u27 Z1552 27),(R u126 (R u110 Z2361 110) 126),Z3372⟩⟩,⟨⟨⟨Z189,Z3599,Z189,Z189⟩,⟨Z951,Z4057,Z951,Z951⟩,Z1769,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z431,Z3764,Z431,Z431⟩,⟨(R u7 Z1130 7),(R Z4142 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1938 70),Z2766⟩,⟨⟨Z586,Z3913,Z586,Z586⟩,Z1414,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R u61 (R Z3129 u53 53) 61) u62 62)⟩,⟨⟨Z777,Z3984,Z777,Z777⟩,Z1589,Z2389,Z3413⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3632,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z993,Z4089,Z993,Z993⟩,Z1799,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,⟨Z1172,Z4162,Z1172,Z1172⟩,(R u71 Z1994 71),Z2835⟩,⟨⟨(R Z631 u69 69),(R Z3929 u53 53),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u61 Z1444 61),Z2255,(R u128 Z3295 128)⟩,⟨⟨(R u65 Z835 65),Z4002,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1647 1),Z2415,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z4025,Z880,Z880⟩,Z1707,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z315,Z3689,Z315,Z315⟩,⟨Z1043,Z4110,Z1043,Z1043⟩,Z1846,Z2682⟩,⟨⟨Z527,Z3865,Z527,Z527⟩,(R u121 Z1252 121),Z2061,Z2875⟩,⟨⟨(R u7 Z703 7),Z3954,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,(R (R Z2298 u41 41) u46 46),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z909 27),(R Z4043 u53 53),(R u27 Z909 27),(R u27 Z909 27)⟩,Z1745,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z402 65),Z3733,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1086 70),Z4128,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1895,Z2698⟩,⟨⟨Z563,Z3898,Z563,Z563⟩,(R (R Z1318 u94 94) u122 122),(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z745,(R Z3970 u53 53),Z745,Z745⟩,Z1563,(R u126 (R u110 Z2369 110) 126),Z3378⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3613,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4062,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1775,Z2583⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,⟨(R u71 Z1144 71),Z4147,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u110 (R u70 Z1949 70) 110),Z2811⟩,⟨⟨(R Z604 u5 5),Z3917,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1418,Z2214,(R u61 Z3227 61)⟩,⟨⟨Z790,Z3990,Z790,Z790⟩,(R (R Z1609 u28 28) u64 64),Z2394,Z3422⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3642,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4093,Z998,Z998⟩,(R (R Z1820 u44 44) u52 52),Z2630⟩,⟨⟨Z478,Z3825,Z478,Z478⟩,Z1181,(R u71 Z2002 71),Z2843⟩,⟨⟨(R u6 Z647 6),Z3933,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,Z2259,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z847,(R Z4006 u53 53),Z847,Z847⟩,(R u65 Z1675 65),Z2420,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3517,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z4029,Z889,Z889⟩,Z1720,(R u128 (R u110 Z2464 110) 128)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4115,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1850,Z2686⟩,⟨⟨Z538,Z3870,Z538,Z538⟩,Z1269,(R u121 Z2098 121),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3958,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,(R u110 Z2307 110),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4049,Z921,Z921⟩,Z1751,(R u121 Z2531 121)⟩,⟨⟨(R u65 Z409 65),Z3756,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,(R Z1903 u69 69),Z2742⟩,⟨⟨Z569,Z3903,Z569,Z569⟩,(R u27 Z1339 27),(R u110 Z2154 110),(R u128 Z3095 128)⟩,⟨⟨Z752,Z3974,Z752,Z752⟩,Z1575,(R u110 Z2377 110),Z3385⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3617,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z4080,Z979,Z979⟩,Z1783,(R Z2591 u122 122)⟩,⟨⟨Z450,Z3786,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4152,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1968 7),Z2815⟩,⟨⟨Z616,Z3921,Z616,Z616⟩,(R Z1423 u91 91),(R Z2220 u123 123),(R u128 Z3246 128)⟩,⟨⟨(R u1 Z798 1),Z3994,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u128 Z1620 128),Z2404,Z3432⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3651,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1002,(R Z4097 u53 53),Z1002,Z1002⟩,(R (R Z1825 u44 44) u52 52),Z2643⟩,⟨⟨(R u27 Z486 27),Z3829,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1191,Z2011,Z2847⟩,⟨⟨(R u70 Z664 70),Z3940,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1478 u94 94) u125 125),Z2265,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨Z854,Z4010,Z854,Z854⟩,(R u65 Z1682 65),Z2425,Z3477⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2173072 ok2173072)
