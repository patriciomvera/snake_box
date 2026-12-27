import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 9298226494919463764140) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 50583239802900)) (node (node (lf 1695889) (lf 3211529) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 125358687682646) (lf 101716705222823) (lf 101716705222823)) (lf 106115691421873) (lf 423388948615217178)) (node (node (lf 5838675991) (lf 3252619) (lf 5838675991) (lf 5838675991)) (lf 16040452267) (lf 98530627489893313900199942) (lf 53332690001951)) (node (node (lf 2214830107) (lf 15435874311) (lf 2214830107) (lf 2214830107)) (lf 30789681332246) (lf 14027432133) (lf 15839568036))) (node (node (node (lf 172037) (lf 508967238280806448) (lf 172037) (lf 172037)) (node (lf 801734203301724323) (lf 15704948788) (lf 801734203301724323) (lf 801734203301724323)) (lf 106115557187741) (lf 990910679573102740)) (node (node (lf 1712273) (lf 3211543) (lf 1712273) (lf 1712273)) (node (lf 1342104577880981547) (lf 15033303136) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9445602264933595480224) (lf 999919527894007962)) (node (node (lf 31338296188949) (lf 12885426181) (lf 31338296188949) (lf 31338296188949)) (lf 106114751783081) (lf 8486466157489704943750) (lf 1008928926708973726)) (node (node (lf 14832378013) (lf 12482723857) (lf 14832378013) (lf 14832378013)) (lf 66524816023605) (lf 16040730831) (lf 7584145509))) (node (node (node (lf 40134926082057) (lf 2072701) (lf 40134926082057) (lf 40134926082057)) (node (lf 125905692598437) (lf 109964048269376) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 999917878962077846)) (node (node (lf 14161207443) (lf 3162411) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 16912449648) (lf 7315234859) (lf 7315234859)) (lf 14161633475) (lf 68725718556749)) (node (node (lf 101715094446217) (lf 1916933) (lf 101715094446217) (lf 101715094446217)) (lf 12550840499) (lf 972888033719779464) (lf 123710025212065)) (node (node (lf 14966595743) (lf 15435874321) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 123709085573325) (lf 8121098313))) (node (node (node (lf 1679493) (lf 141304224751809) (lf 1679493) (lf 1679493)) (node (lf 96218610196643) (lf 126457259802696) (lf 96218610196643) (lf 96218610196643)) (lf 516143) (lf 119311307448473)) (node (node (lf 117108525670547) (lf 3162443) (lf 117108525670547) (lf 117108525670547)) (lf 15906349229) (lf 117111747322053) (lf 139103322218653)) (node (node (lf 10404368998033204142098) (lf 12482723847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 1053955576194228418) (lf 6913040483)) (node (node (lf 87045020344130017658339344) (lf 117657945423896) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399648939) (lf 6107586579) (lf 68727060930637)))) (node (node (node (node (lf 1204357) (lf 7584211023) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 11275206696) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 121510599237843)) (node (node (lf 1433759) (lf 3260685) (lf 1433759) (lf 1433759)) (node (lf 101716168319113) (lf 136353804124246) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744817) (lf 122610379350171)) (node (node (lf 87421443301523) (lf 1106053) (lf 87421443301523) (lf 87421443301523)) (lf 8781505959783715651750) (lf 127007083520195) (lf 6376087631)) (node (node (lf 2214830101) (lf 917511) (lf 2214830101) (lf 2214830101)) (lf 4362543157) (lf 15906480325) (lf 1892455))) (node (node (node (lf 1220741) (lf 6577340466) (lf 1220741) (lf 1220741)) (node (lf 29140078370853) (lf 105565599039546) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 51682885648406)) (node (node (lf 3422724115) (lf 3195163) (lf 3422724115) (lf 3422724115)) (node (lf 129204227498147) (lf 15705342052) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 68725987057755)) (node (node (lf 252219172996677640) (lf 14227767301) (lf 252219172996677640) (lf 252219172996677640)) (lf 864788446912544912) (lf 360328107062231048) (lf 1843297)) (node (node (lf 8117414157133615939732) (lf 13422362641) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953443865) (lf 14966972615) (lf 8121098343))) (node (node (node (lf 6198790635083801870468) (lf 8389361724) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 123158187999296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 136903762043093)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (lf 4094009381) (lf 55531042021443) (lf 123709890977997)) (node (node (lf 119309428072601) (lf 16643981317) (lf 119309428072601) (lf 119309428072601)) (lf 12550824083) (lf 43435877294147) (lf 141302345490641)) (node (node (lf 12819095703) (lf 917521) (lf 12819095703) (lf 12819095703)) (lf 1116998273120764056) (lf 1008921229322190992) (lf 131407546245323))) (node (node (node (lf 918828892453732484) (lf 141304157634752) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 783718705347707014) (lf 138551887888456) (lf 783718705347707014) (lf 783718705347707014)) (lf 105565935583406) (lf 136904298930329)) (node (node (lf 117110136316053) (lf 3342667) (lf 117110136316053) (lf 117110136316053)) (lf 3288719399) (lf 7822338331541218279556) (lf 8265136760400524181660)) (node (node (lf 102814874558611) (lf 13422362631) (lf 102814874558611) (lf 102814874558611)) (lf 99517816152213) (lf 7315497035) (lf 6913024035)) (node (node (lf 106113677910169) (lf 126454038577176) (lf 106113677910169) (lf 106113677910169)) (lf 105015911276699) (lf 14295916691) (lf 13429734148748914294828)))) (node (node (node (node (lf 1335431) (lf 131407344877774) (lf 1335431) (lf 1335431)) (node (lf 6644129827) (lf 105565196386356) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 121510330785941)) (node (node (lf 1187857) (lf 3211535) (lf 1187857) (lf 1187857)) (node (lf 792726454291169416) (lf 126458467762266) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115557105825) (lf 122610245066955)) (node (node (lf 711652314142883974) (lf 10200743941) (lf 711652314142883974) (lf 711652314142883974)) (lf 62126769446959) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 6241361941) (lf 16912449543) (lf 6241361941) (lf 6241361941)) (lf 4362543145) (lf 5436465227) (lf 495452590436827174))) (node (node (node (lf 188423) (lf 991288) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 119859250413626) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 119311441748167)) (node (node (lf 5570256915) (lf 3211553) (lf 5570256915) (lf 5570256915)) (node (lf 129205167055019) (lf 15705358438) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 14630469637) (lf 119307280507029) (lf 119307280507029)) (lf 3959857203) (lf 119311039013063) (lf 53332622934096)) (node (node (lf 4228128799) (lf 14362001425) (lf 4228128799) (lf 4228128799)) (lf 106115288703145) (lf 1712209) (lf 8121016361))) (node (node (node (lf 368657) (lf 141304224522429) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 12885819456) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 123709622509721)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (lf 11611234469) (lf 97926090784102505085681668) (lf 139103053766869)) (node (node (lf 7969822186296669536392) (lf 1187847) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 120410282221763) (lf 141302345474209)) (node (node (lf 1318945) (lf 16912449553) (lf 1318945) (lf 1318945)) (lf 279256166205636650) (lf 5839167571) (lf 130857723322570))) (node (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 1384489) (lf 125358553464916) (lf 1384489) (lf 1384489)) (lf 1581121) (lf 9150593986187843240088)) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4228243495) (lf 8412670172896167501956) (lf 9298167940976408625308)) (node (node (lf 120407194820755) (lf 14362001415) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 6241755205) (lf 6778806309)) (node (node (lf 123705863938201) (lf 138548666662936) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844221082) (lf 14698569923) (lf 139104127639757)))) (node (node (node (node (lf 1597603) (lf 7584211053) (lf 1597603) (lf 1597603)) (node (lf 12013838499) (lf 119858847760436) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 990910679573217476)) (node (node (lf 663569) (lf 3178773) (lf 663569) (lf 663569)) (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (lf 141300197630113) (lf 999920078253867210)) (node (node (lf 1253401) (lf 12080021509) (lf 1253401) (lf 1253401)) (lf 91880723694654925561987088) (lf 7896134315035445444742) (lf 123710025162911)) (node (node (lf 12684861595) (lf 11274616849) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 6375989319) (lf 130857387475110))) (node (node (node (lf 1237127) (lf 140754200232120) (lf 1237127) (lf 1237127)) (node (lf 99517413499043) (lf 15704997946) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 122609976533143)) (node (node (lf 12013707411) (lf 3309861) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 1917040) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 68725987057749)) (node (node (lf 119309428007063) (lf 15301640197) (lf 119309428007063) (lf 119309428007063)) (lf 417827) (lf 119310502109321) (lf 53332488618016)) (node (node (lf 6375858207) (lf 15033171985) (lf 6375858207) (lf 6375858207)) (lf 136901614280873) (lf 62128917192777) (lf 7584129065))) (node (node (node (lf 1417361) (lf 140754468700348) (lf 1417361) (lf 1417361)) (node (lf 3154436131) (lf 117661166649416) (lf 3154436131) (lf 3154436131)) (lf 4362592287) (lf 123709622493385)) (node (node (lf 86321931657363) (lf 3162439) (lf 86321931657363) (lf 86321931657363)) (lf 12685025453) (lf 125907571876035) (lf 123709890928845)) (node (node (lf 50031738724379) (lf 11274616839) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 129206509461699) (lf 9445746397716005191840)) (node (node (lf 35736342732825) (lf 102264782405656) (lf 35736342732825) (lf 35736342732825)) (lf 279255615845777434) (lf 6107619411) (lf 130857655943338))) (node (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 2066251531580122365960) (lf 136353669906516) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533920) (lf 52233044189211)) (node (node (lf 1677910035) (lf 3342691) (lf 1677910035) (lf 1677910035)) (lf 12819243183) (lf 56630687899719) (lf 6510338139)) (node (node (lf 981871590655615122) (lf 15033171975) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 14027432139) (lf 7315693605)) (node (node (lf 8264866511433774596240) (lf 109962437656616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1548349) (lf 51132995625029) (lf 1135037413930598604))))) (node (node (node (node (node (lf 286739) (lf 1135037413527748780) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 46734747664404)) (node (node (lf 1302663) (lf 3178765) (lf 1302663) (lf 1302663)) (node (lf 97318121824393) (lf 126458199326806) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389105) (lf 414381199000682522)) (node (node (lf 5838659603) (lf 3187075) (lf 5838659603) (lf 5838659603)) (lf 12819226791) (lf 98531217785703672605851654) (lf 6510338127)) (node (node (lf 1946378261) (lf 15436144742) (lf 1946378261) (lf 1946378261)) (lf 34088618868758) (lf 14832771277) (lf 15369535652))) (node (node (node (lf 303109) (lf 811091) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 12080513076) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 1761367)) (node (node (lf 1204243) (lf 3227927) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 136354475212896) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 1810525)) (node (node (lf 252219172996694036) (lf 12885991488) (lf 252219172996694036) (lf 252219172996694036)) (lf 106114751766697) (lf 1646665) (lf 1008928926708908190)) (node (node (lf 12684861589) (lf 12483436602) (lf 12684861589) (lf 12684861589)) (lf 31339638497305) (lf 13893198023) (lf 8121016421))) (node (node (node (lf 79791760533807327459983364) (lf 68726792364093) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229469349) (lf 116561118134336) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 999917328870719638)) (node (node (lf 12013756563) (lf 3195179) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 945866985711370435) (lf 68725718556701)) (node (node (lf 119307280490633) (lf 1917061) (lf 119307280490633) (lf 119307280490633)) (lf 12148170915) (lf 972891882211819656) (lf 123710025179345)) (node (node (lf 10671579287) (lf 15436226662) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 123709085573321) (lf 8121098281))) (node (node (node (lf 1417373) (lf 141304224555201) (lf 1417373) (lf 1417373)) (node (lf 127004935774371) (lf 15705112648) (lf 127004935774371) (lf 127004935774371)) (lf 516127) (lf 136903762026649)) (node (node (lf 117110136283283) (lf 3195211) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486564) (lf 125907840344261) (lf 139103053717709)) (node (node (lf 87421711769747) (lf 12483354682) (lf 87421711769747) (lf 87421711769747)) (lf 101716973740197) (lf 1679437) (lf 6778806339)) (node (node (lf 87046200935750735069642768) (lf 119856968712216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399648923) (lf 14430150867) (lf 68727060930605)))) (node (node (node (node (lf 1335429) (lf 7584210991) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 136350717116456) (lf 3422871587) (lf 3422871587)) (lf 68723570860061) (lf 119311307530437)) (node (node (lf 1695903) (lf 3293453) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 138552827412566) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744801) (lf 121510733439179)) (node (node (lf 118207768879251) (lf 1187845) (lf 118207768879251) (lf 118207768879251)) (lf 1450033) (lf 118211393167559) (lf 6376087583)) (node (node (lf 4093911069) (lf 1106032) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 15906611405) (lf 6913024039))) (node (node (node (lf 1351813) (lf 1728691) (lf 1351813) (lf 1351813)) (node (lf 55528894308389) (lf 109963645616186) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 47834259308566)) (node (node (lf 5570207763) (lf 3244315) (lf 5570207763) (lf 5570207763)) (node (lf 129205167038635) (lf 15301738596) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 53332555816989)) (node (node (lf 88520954929301) (lf 14228168788) (lf 88520954929301) (lf 88520954929301)) (lf 864788446912512144) (lf 114912455614661) (lf 53332690051105)) (node (node (lf 1302559) (lf 13422960712) (lf 1302559) (lf 1302559)) (lf 66524816023593) (lf 16040714439) (lf 7584145481))) (node (node (node (lf 7379382255801213173892) (lf 68726725247036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 125357211287616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592315) (lf 119311441764505)) (node (node (lf 29138736029715) (lf 3211569) (lf 29138736029715) (lf 29138736029715)) (lf 7315234853) (lf 46734412161093) (lf 139103322218715)) (node (node (lf 6789122479188201341064) (lf 16644087928) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 837768498751226002) (lf 1486230763086635074) (lf 141302345490593)) (node (node (lf 14966579351) (lf 1187952) (lf 14966579351) (lf 14966579351)) (lf 1116994424494424216) (lf 1008921229322158224) (lf 131407546245291))) (node (node (node (lf 253969) (lf 141304157438144) (lf 253969) (lf 253969)) (node (lf 1035920284480454790) (lf 117661971955796) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 105565935583390) (lf 136903761928345)) (node (node (lf 117110136348821) (lf 3211601) (lf 117110136348821) (lf 117110136348821)) (lf 4228259887) (lf 8412634141899923931268) (lf 9298167940976811344028)) (node (node (lf 120407060603027) (lf 13422878792) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447589) (lf 5436448837) (lf 13060754226330580041762)) (node (node (lf 123705863954585) (lf 15704719384) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 14698602707) (lf 139104127639781)))) (node (node (node (node (lf 1597575) (lf 131407344877742) (lf 1597575) (lf 1597575)) (node (lf 3615787041520735256611) (lf 109963242962996) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311917) (lf 121510599237829)) (node (node (lf 139273) (lf 3244303) (lf 139273) (lf 139273)) (node (lf 828755251310133384) (lf 15705260122) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197728433) (lf 122610245066907)) (node (node (lf 963853893275631750) (lf 10201636888) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737416605737) (lf 127007486173379) (lf 123710025195727)) (node (node (lf 6241624093) (lf 16912539772) (lf 6241624093) (lf 6241624093)) (lf 4362543129) (lf 5436465223) (lf 131407143297191))) (node (node (node (lf 319495) (lf 141303956054201) (lf 319495) (lf 319495)) (node (lf 95119098552483) (lf 123157785346106) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472885) (lf 122610110881991)) (node (node (lf 3025491222364862709779) (lf 3277089) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167022243) (lf 15435956326) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 68725718605901)) (node (node (lf 101715631349911) (lf 14630821978) (lf 101715631349911) (lf 101715631349911)) (lf 3557187619) (lf 114912455614601) (lf 53332622934048)) (node (node (lf 2080595991) (lf 14362484822) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 62128917192783) (lf 6912811049))) (node (node (node (lf 630801) (lf 139104127525053) (lf 630801) (lf 630801)) (node (lf 2751782947) (lf 136352327729216) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 136903762043081)) (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (lf 12684992683) (lf 97926681079912863791333380) (lf 121510733455517)) (node (node (lf 7969822190145161576584) (lf 1187975) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286613) (lf 129206375243971) (lf 141302345375905)) (node (node (lf 35736342749209) (lf 16912621692) (lf 35736342749209) (lf 35736342749209)) (lf 279256166205636634) (lf 6107603027) (lf 130857723322538))) (node (node (node (lf 385031) (lf 3195139) (lf 385031) (lf 385031)) (node (lf 26940786663461) (lf 126458065109076) (lf 26940786663461) (lf 26940786663461)) (lf 35738222010401) (lf 9150593986187843141784)) (node (node (lf 7822230220957683957892) (lf 3162467) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4058562945784431853606) (lf 1630279) (lf 1826911)) (node (node (lf 120409073901723) (lf 14362402902) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 7315497029) (lf 59930162520133)) (node (node (lf 123708011454621) (lf 98967321215016) (lf 123708011454621) (lf 123708011454621)) (lf 855787295844155546) (lf 14698569875) (lf 139104127639725)))) (node (node (node (node (lf 873787397950718084) (lf 7584194641) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 990910679573217428)) (node (node (lf 1187977) (lf 3195157) (lf 1187977) (lf 1187977)) (node (lf 32438747504683) (lf 125359358771296) (lf 32438747504683) (lf 32438747504683)) (lf 7121298999747529801888) (lf 999920078253867162)) (node (node (lf 18143619768341) (lf 12080685108) (lf 18143619768341) (lf 18143619768341)) (lf 91882494582086001678942224) (lf 8486430125394151096454) (lf 122610245099727)) (node (node (lf 14832345243) (lf 11275477032) (lf 14832345243) (lf 14832345243)) (lf 8120639513) (lf 14027448523) (lf 15503769766))) (node (node (node (lf 1368199) (lf 16711876792) (lf 1368199) (lf 1368199)) (node (lf 125905692565667) (lf 12483166266) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 999917878962176198)) (node (node (lf 14161191059) (lf 3162407) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 16644915320) (lf 1417261) (lf 1417261)) (lf 14161584323) (lf 53332555767837)) (node (node (lf 88520954912905) (lf 15301910628) (lf 88520954912905) (lf 88520954912905)) (lf 417811) (lf 972891882211819716) (lf 123710025212121)) (node (node (lf 10805829787) (lf 15033573472) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 101553310987325458780586000) (lf 8121000009))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 6912532515) (lf 119860189937736) (lf 6912532515) (lf 6912532515)) (lf 516155) (lf 136904298930389)) (node (node (lf 99516071190675) (lf 3211591) (lf 99516071190675) (lf 99516071190675)) (lf 15906250925) (lf 117111747289283) (lf 139103322218709)) (node (node (lf 50031738740763) (lf 11275395112) (lf 50031738740763) (lf 50031738740763)) (lf 252230719546621972) (lf 129207314800843) (lf 9445746397716005126304)) (node (node (lf 53328528777241) (lf 105563317338136) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559987) (lf 5839151171) (lf 1941613))) (node (node (node (lf 9961593105864873607174) (lf 3285391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 138552693194836) (lf 97318121824421) (lf 97318121824421)) (lf 292768064398032928) (lf 51133398278171)) (node (node (lf 47830433718291) (lf 3309933) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 47834057990211) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 15033491552) (lf 981886983818403986) (lf 981886983818403986)) (lf 846777897163456660) (lf 13758980293) (lf 486444291670442020)) (node (node (lf 8265006124671624773776) (lf 116559507521576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026805) (lf 51132995624981) (lf 1135037413930598572))))) (node (node (node (node (node (lf 548883) (lf 1957999) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 414377900465750036)) (node (node (lf 1433735) (lf 3195149) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 15705227350) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389089) (lf 423388398255423514)) (node (node (lf 5838725143) (lf 3219847) (lf 5838725143) (lf 5838725143)) (lf 16040452263) (lf 113812943986883) (lf 6510338079)) (node (node (lf 4093878299) (lf 1916935) (lf 4093878299) (lf 4093878299)) (lf 34088216215574) (lf 15906513101) (lf 129757741613220))) (node (node (node (lf 565253) (lf 811059) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 52232641470535)) (node (node (lf 1543675923) (lf 3277079) (lf 1543675923) (lf 1543675923)) (node (lf 129204361732267) (lf 138553498501216) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 53332555817045)) (node (node (lf 252215324504653832) (lf 13422362629) (lf 252215324504653832) (lf 252215324504653832)) (lf 7084346957107568115856) (lf 44535120453701) (lf 1008928926440472734)) (node (node (lf 14832345237) (lf 12885426193) (lf 14832345237) (lf 14832345237)) (lf 66524279119913) (lf 14966972619) (lf 6913040457))) (node (node (node (lf 79791760605864921497911300) (lf 8389492828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 117660629778496) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 123709622509781)) (node (node (lf 14161240211) (lf 3244331) (lf 14161240211) (lf 14161240211)) (lf 4094042157) (lf 1613893) (lf 105180088500219139439820828)) (node (node (lf 119309428007061) (lf 917509) (lf 119309428007061) (lf 119309428007061)) (lf 12148170899) (lf 972891882211803272) (lf 141302345490649)) (node (node (lf 12819095707) (lf 1916945) (lf 12819095707) (lf 12819095707)) (lf 864792845361676440) (lf 123709085556937) (lf 7583899689))) (node (node (node (lf 1679517) (lf 141303956119745) (lf 1679517) (lf 1679517)) (node (lf 127005338443943) (lf 13422690376) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 136904298930377)) (node (node (lf 99516339658901) (lf 3244363) (lf 99516339658901) (lf 99516339658901)) (lf 1433647) (lf 125908377215173) (lf 139103053717661)) (node (node (lf 102815008792731) (lf 12885426183) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740181) (lf 5436448843) (lf 6778806307)) (node (node (lf 106113677910173) (lf 123155503644696) (lf 106113677910173) (lf 106113677910173)) (lf 103916399583387) (lf 14698586323) (lf 68726792429645)))) (node (node (node (node (lf 1597573) (lf 131407411994831) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 138549740404776) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 119311307530389)) (node (node (lf 1695919) (lf 3326221) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 123159932829786) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 121510733439131)) (node (node (lf 118208171548823) (lf 1089553) (lf 118208171548823) (lf 118208171548823)) (lf 62125695688749) (lf 127007486189767) (lf 6376054863)) (node (node (lf 6241394717) (lf 16643981319) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 8707854109071898132676) (lf 6912794663))) (node (node (node (lf 1613957) (lf 1720498) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 116560715481146) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 51682885550102)) (node (node (lf 1812127763) (lf 3277083) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 136354743648356) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 51133398294605)) (node (node (lf 84122774184073) (lf 14362001413) (lf 84122774184073) (lf 84122774184073)) (lf 1466419) (lf 119310502125765) (lf 53332689952801)) (node (node (lf 2214846491) (lf 14227767313) (lf 2214846491) (lf 2214846491)) (lf 66524816023577) (lf 16040845519) (lf 7584145449))) (node (node (node (lf 7379454313395251101828) (lf 141304224653533) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244511) (lf 123709622509769)) (node (node (lf 46732801122323) (lf 3260721) (lf 46732801122323) (lf 46732801122323)) (lf 7315365933) (lf 55531042054213) (lf 123709890977949)) (node (node (lf 7969714099905612644488) (lf 16912449541) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 113813212455107) (lf 141302345474265)) (node (node (lf 14966841503) (lf 16643981329) (lf 14966841503) (lf 14966841503)) (lf 1116998273120665752) (lf 1008921229187940496) (lf 130307900137643))) (node (node (node (lf 385041) (lf 141303889002688) (lf 385041) (lf 385041)) (node (lf 1035923583082487942) (lf 119860995244116) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 105565935485086) (lf 9150593986187843240136)) (node (node (lf 6641530511650192507012) (lf 3342673) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3154468903) (lf 8412670170696942895236) (lf 9298167940976811278492)) (node (node (lf 120409073885339) (lf 14227767303) (lf 120409073885339) (lf 120409073885339)) (lf 103916265447573) (lf 6241787981) (lf 1876069)) (node (node (lf 123708011454623) (lf 10201464856) (lf 123708011454623) (lf 123708011454623)) (lf 102816351084699) (lf 14430134467) (lf 130307900350669)))) (node (node (node (node (lf 1335443) (lf 131407344681134) (lf 1335443) (lf 1335443)) (node (lf 11208532131) (lf 116560312827956) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 119311307415701)) (node (node (lf 270353) (lf 3260687) (lf 270353) (lf 270353)) (node (lf 828759099802173576) (lf 14630649946) (lf 828759099802173576) (lf 828759099802173576)) (lf 141300197728417) (lf 122610245001371)) (node (node (lf 963857191877664902) (lf 11274616837) (lf 963857191877664902) (lf 963857191877664902)) (lf 62126769446957) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 10805813403) (lf 10200743953) (lf 10805813403) (lf 10805813403)) (lf 8120705081) (lf 5302214727) (lf 15973802182))) (node (node (node (lf 581639) (lf 17181909208) (lf 581639) (lf 581639)) (node (lf 99517145063587) (lf 125356808634426) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472877) (lf 122610110881943)) (node (node (lf 10134659219) (lf 3178789) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 136354877866086) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 68725718605853)) (node (node (lf 119307817394327) (lf 15033171973) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 119310502125705) (lf 436900847076114464)) (node (node (lf 4228112411) (lf 14630469649) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 53331750395977) (lf 8121098341))) (node (node (node (lf 9887797121271134814212) (lf 140754468831452) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3154452519) (lf 138551351017536) (lf 3154452519) (lf 3154452519)) (lf 532543) (lf 119311441666201)) (node (node (lf 83417800140907063963435012) (lf 3227973) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15906218155) (lf 112713432342723) (lf 139103053766861)) (node (node (lf 7969822190145161560200) (lf 10200743943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638464533) (lf 129207314784459) (lf 9445746397716005191888)) (node (node (lf 53328528793625) (lf 92369177608216) (lf 53328528793625) (lf 53328528793625)) (lf 279256166205571098) (lf 5704933443) (lf 1071986469458493610))) (node (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 2751782949) (lf 15705210964) (lf 2751782949) (lf 2751782949)) (lf 35738221944865) (lf 9150593986187708924056)) (node (node (lf 7822230220957885309060) (lf 3228003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702699) (lf 47833655337027) (lf 53332690034775)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 7315628109) (lf 59930162520101)) (node (node (lf 123708011454617) (lf 102265856147496) (lf 123708011454617) (lf 123708011454617)) (lf 846779546229620890) (lf 8043744303020015894674) (lf 139104127590605)))) (node (node (node (node (lf 1089541) (lf 62129722499121) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 125356405981236) (lf 12013854883) (lf 12013854883)) (lf 106115557187765) (lf 972894631594852500)) (node (node (lf 1319057) (lf 3227925) (lf 1319057) (lf 1319057)) (node (lf 32438747488291) (lf 126458870415456) (lf 32438747488291) (lf 32438747488291)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 31337759301653) (lf 12482723845) (lf 31337759301653) (lf 31337759301653)) (lf 97318524526761) (lf 8486466154191170060422) (lf 122610245099679)) (node (node (lf 10805813397) (lf 12080021521) (lf 10805813397) (lf 10805813397)) (lf 35737953542185) (lf 14027448519) (lf 130857387475110))) (node (node (node (lf 1630343) (lf 140754200232120) (lf 1630343) (lf 1630343)) (node (lf 125906229436579) (lf 136351925076026) (lf 125906229436579) (lf 125906229436579)) (lf 7084401006900703232156) (lf 999917878962176150)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 16913350780) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 68725987057741)) (node (node (lf 101715631349909) (lf 15435874309) (lf 101715631349909) (lf 101715631349909)) (lf 3959840803) (lf 7969930299079227113608) (lf 123710025212113)) (node (node (lf 10805829783) (lf 15301640209) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 101553901283135817486237712) (lf 8120999977))) (node (node (node (lf 1286277) (lf 1153060608667254972) (lf 1286277) (lf 1286277)) (node (lf 6912598055) (lf 123158724870216) (lf 6912598055) (lf 6912598055)) (lf 4228341807) (lf 123709622493337)) (node (node (lf 117108257235091) (lf 3227975) (lf 117108257235091) (lf 117108257235091)) (lf 12684992677) (lf 125907840311491) (lf 123709890928797)) (node (node (lf 50031738707987) (lf 12080021511) (lf 50031738707987) (lf 50031738707987)) (lf 270245118056103956) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 53330676293661) (lf 109961363914776) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559979) (lf 5839151123) (lf 68727060930661))) (node (node (node (lf 1302673) (lf 3293443) (lf 1302673) (lf 1302673)) (node (lf 101716168335525) (lf 119861129461846) (lf 101716168335525) (lf 101716168335525)) (lf 292766964886405152) (lf 423388948615282762)) (node (node (lf 2080579607) (lf 3342701) (lf 2080579607) (lf 2080579607)) (lf 11745452199) (lf 56630687883331) (lf 53332690001999)) (node (node (lf 981886983952621714) (lf 15301640199) (lf 981886983952621714) (lf 981886983952621714)) (lf 34088618967078) (lf 14832738507) (lf 130307497435301)) (node (node (lf 8265006124671624741008) (lf 117659019165736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738222026797) (lf 46734814781461) (lf 1067481769849749676))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 7584211047) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 15704850472) (lf 6644080675) (lf 6644080675)) (lf 68723570860085) (lf 50583239688212)) (node (node (lf 1695879) (lf 3244301) (lf 1695879) (lf 1695879)) (node (lf 97318121808009) (lf 14362214486) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744825) (lf 122610379350219)) (node (node (lf 84023517438318590189256710) (lf 1089543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040583343) (lf 118210990497987) (lf 6376087639)) (node (node (lf 6241361947) (lf 1917063) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 14832738501) (lf 129757741613220))) (node (node (node (lf 1122437) (lf 679987) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 138550545711156) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 51682885648454)) (node (node (lf 1812111379) (lf 3162395) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 126459138850916) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 53332555817037)) (node (node (lf 252219172996694024) (lf 13422862408) (lf 252219172996694024) (lf 252219172996694024)) (lf 797232803100295312) (lf 4899528773) (lf 1004422578034032798)) (node (node (lf 14832607389) (lf 12886089792) (lf 14832607389) (lf 14832607389)) (lf 66524279119897) (lf 16040714443) (lf 6913040425))) (node (node (node (lf 110512261243017) (lf 8389492796) (lf 110512261243017) (lf 110512261243017)) (node (lf 6641602578041397330052) (lf 119859653066816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808193998979228) (lf 119311441764553)) (node (node (lf 7748434236364146507923) (lf 3260715) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7315267629) (lf 46734412128323) (lf 123709890978005)) (node (node (lf 101715631349897) (lf 1089648) (lf 101715631349897) (lf 101715631349897)) (lf 12550824099) (lf 1663051) (lf 123710025179297)) (node (node (lf 14966579355) (lf 1917073) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764072) (lf 941365585509941392) (lf 8120770601))) (node (node (node (lf 1679533) (lf 141304157634784) (lf 1679533) (lf 1679533)) (node (lf 127005338427555) (lf 136352864600136) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405471) (lf 123709622395033)) (node (node (lf 117108525703317) (lf 3260747) (lf 117108525703317) (lf 117108525703317)) (lf 3288719403) (lf 125908377247941) (lf 9298167940976811344076)) (node (node (lf 120407194837147) (lf 12886007872) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995733) (lf 5167996997) (lf 6913024067)) (node (node (lf 123705863954589) (lf 125354526933016) (lf 123705863954589) (lf 123705863954589)) (lf 105015911276715) (lf 14295916739) (lf 68726792429613)))) (node (node (node (node (lf 1204359) (lf 131407411994799) (lf 1204359) (lf 1204359)) (node (lf 3422904355) (lf 102266661453876) (lf 3422904355) (lf 3422904355)) (lf 35738221977629) (lf 121510330785989)) (node (node (lf 927837191354318982) (lf 3162383) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 828759099802173604) (lf 125358956118106) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197728441) (lf 121510733373595)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 35737416622121) (lf 127008023060679) (lf 6376054815)) (node (node (lf 4093878293) (lf 16644104312) (lf 4093878293) (lf 4093878293)) (lf 8120639541) (lf 1695823) (lf 56631493189671))) (node (node (node (lf 73735) (lf 2039929) (lf 73735) (lf 73735)) (node (lf 88253503491431971867082756) (lf 117660227125306) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557138605) (lf 423386199232135190)) (node (node (lf 3422773267) (lf 3178785) (lf 3422773267) (lf 3422773267)) (node (lf 129204361715875) (lf 138553766936676) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 68725718605909)) (node (node (lf 101715094462613) (lf 14362386518) (lf 101715094462613) (lf 101715094462613)) (lf 434227) (lf 110514274869385) (lf 53332555735073)) (node (node (lf 2214846487) (lf 14228267092) (lf 2214846487) (lf 2214846487)) (lf 66524279021593) (lf 8781650092566125297862) (lf 8121016393))) (node (node (node (lf 237585) (lf 141304224653501) (lf 237585) (lf 237585)) (node (lf 8412526040113757855876) (lf 15705047104) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4362592315) (lf 136904298930391)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (lf 11879686315) (lf 55531042086981) (lf 121510733455565)) (node (node (lf 7969822190145161576596) (lf 16912523388) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834773) (lf 120410416455883) (lf 141302345474257)) (node (node (lf 8191210140627843104918) (lf 16644186232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 1728595) (lf 131407411765419))) (node (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 1035923583015338118) (lf 123159530176596) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105015844126878) (lf 8265118743802991411352)) (node (node (lf 7822122132367603810436) (lf 3277149) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228243499) (lf 8412670172895966150788) (lf 9298154428528259072156)) (node (node (lf 102815008776339) (lf 14228185172) (lf 102815008776339) (lf 102815008776339)) (lf 101716973625493) (lf 7315529805) (lf 6778806341)) (node (node (lf 106113677893785) (lf 136349643374616) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844221098) (lf 14430134419) (lf 130307900350637)))) (node (node (node (node (lf 1597587) (lf 131407076245678) (lf 1597587) (lf 1597587)) (node (lf 11476967587) (lf 117659824472116) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 121510330671253)) (node (node (lf 401425) (lf 3293455) (lf 401425) (lf 401425)) (node (lf 828759099802157192) (lf 136354072559706) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197695649) (lf 120410684874907)) (node (node (lf 963857191810515078) (lf 11275378728) (lf 963857191810515078) (lf 963857191810515078)) (lf 62126769446953) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 10537361557) (lf 10201735192) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 6375989323) (lf 15973802150))) (node (node (node (lf 1122439) (lf 17181909176) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472861) (lf 122609976631495)) (node (node (lf 10403094675) (lf 3227941) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 138553901154406) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 53332555767885)) (node (node (lf 101715094462601) (lf 15033475168) (lf 101715094462601) (lf 101715094462601)) (lf 483379) (lf 119311039013061) (lf 53332622835744)) (node (node (lf 6375596059) (lf 14630920282) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 62128917192781) (lf 7584129097))) (node (node (node (lf 1286289) (lf 140754468831420) (lf 1286289) (lf 1286289)) (node (lf 6912548903) (lf 116561655005256) (lf 6912548903) (lf 6912548903)) (lf 4362592303) (lf 136903762043033)) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879686309) (lf 117111478853827) (lf 139103053766813)) (node (node (lf 1269787) (lf 10201653272) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 120410416439491) (lf 8302034753247350751392)) (node (node (lf 53330676293663) (lf 98966247473176) (lf 53330676293663) (lf 53330676293663)) (lf 270248416591036442) (lf 5704933395) (lf 129758144315562))) (node (node (node (lf 647199) (lf 3227907) (lf 647199) (lf 647199)) (node (lf 3288670247) (lf 14227996756) (lf 3288670247) (lf 3288670247)) (lf 292768064666533936) (lf 1794139)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 47834058006599) (lf 53332690034767)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 3984911095072614334532) (lf 55531981545509)) (node (node (lf 7084274890716363292816) (lf 105564391079976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855786745484361882) (lf 1744981) (lf 139104127590573)))) (node (node (node (node (lf 73733) (lf 7583965233) (lf 73733) (lf 73733)) (node (lf 12013887651) (lf 126455917625396) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 990909030104334484)) (node (node (lf 1450129) (lf 3277077) (lf 1450129) (lf 1450129)) (node (lf 1342097980676988962) (lf 15705309280) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933595545760) (lf 990912328639266970)) (node (node (lf 18143619768329) (lf 12483338298) (lf 18143619768329) (lf 18143619768329)) (lf 106114751783085) (lf 8486466157489772093574) (lf 1008928926708973774)) (node (node (lf 12684894365) (lf 12080783412) (lf 12684894365) (lf 12684894365)) (lf 35737953542169) (lf 14966989007) (lf 130857387475110))) (node (node (node (lf 1122313) (lf 140754200232120) (lf 1122313) (lf 1122313)) (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 972895731106496662)) (node (node (lf 12013723795) (lf 3309863) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 16643981424) (lf 3020251173) (lf 3020251173)) (lf 14161600707) (lf 68725987057693)) (node (node (lf 119307817394325) (lf 15436128358) (lf 119307817394325) (lf 119307817394325)) (lf 3959840787) (lf 936859236700815496) (lf 141302345490653)) (node (node (lf 12819112095) (lf 15302008932) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 114912858317001) (lf 6778593321))) (node (node (node (lf 1417349) (lf 141304224751841) (lf 1417349) (lf 1417349)) (node (lf 88859811084653856798556166) (lf 125357748158536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228341791) (lf 136903762026697)) (node (node (lf 99516339626131) (lf 3342663) (lf 99516339626131) (lf 99516339626131)) (lf 15906218149) (lf 125908377182403) (lf 139103322218701)) (node (node (lf 10404224882845128286226) (lf 12080701492) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 53330676293657) (lf 116558433779736) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559963) (lf 6107586627) (lf 62129722662989))) (node (node (node (lf 1433745) (lf 3326211) (lf 1433745) (lf 1433745)) (node (lf 92919941079177) (lf 123159664394326) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421881) (lf 423388948615282714)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 56630687948871) (lf 6510338135)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 34088618967062) (lf 15906480331) (lf 15839568068)) (node (node (lf 8265006124671490523280) (lf 119858042454056) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222026781) (lf 50583239802948) (lf 1135037413930401964))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ba439c90510e52216442807a988704043154c4182020e0261fc32f06fd30f60eb845308f5033e0678358971703445c54c3b87f611e261cc3a106620fec1ab48839106015261bc6530cd626cc4cb8c358ba22bf6068860090e321c457e4c3389f2189a618c7b5139530be2088848985b03441ac4c2b8a7e26aa5c3c5eb170d238648188e0888312e42bd84ee887f1104031843e9853179434d4c27817e04425b0c43716c130962c285810efd308e1338796983f307c610c6df0fea215260fcb8310aa215c3708b60983b2cb42af4c1b8b0e13a260ccc1714ba193c52c4c178ca6199453f4c158b0e13ba600cc01182a27e43dc8a5e982b1f143db8a029827027405089b31376193c3ae4c1195021e845414c0198022aaa604cc050fea1fdc6044c0f805600b44938c0d8f7e302e3c1893a98132c1c0348c07886e2162602c85510ae10d45834c03874601040944c0194ca1efc5044bff97fe29843df8a0497ff1e943d389f8960f1b5c5834bfd877a07d40a94bfb88660dd25fcc50d0f292dc63258b7097ef039c36e862097eb13643c14bf3874220c25f8c23f17df0c8c14b4bed84c20a4a5f5c7db0efd2fa6128837c97cf0b740344be584a21e5a5f1c3bb10712efe1dd883696cf2d9c4a4838716b624445f18bbf12592f8e5ad8bd712212f8632b883497b71f6c4104b6792922f6c5b3891897bf1bfc3134bdd84860a4a5edcbdb16b624441dd8bbf9076198c5df4bdb925a2d6c4888bd987762f5e32b883a97ab1b8c42d4bd38b8216325e8c5e510592f3e1a0882c979b10041e94b69804a00845b44bcb868210741b94b5b96b625245e4c39b10612d6e0808b5a978f101c1e94bb18b721cda5d6c5eb17612dae1a1882c96b724b45ad8b6b17530e1c41b4b6b9746193c324893512522dac1c9892096d700940108b6a97470e1c41d4b5b925a2d6c5d186491252193c49a8bc91242009401086070046008435186b9129a21641fc843306be24625d1cb5b10692db625b851a96b724b4012802116b62e8c3278649126a24a422a8b6c974724b407b802500422e8c490886510c224d44a68ba9128a219449a8025003e178c31f84f3175a24942dc852897672c0c4164bad8bc618fc2878bad12792e8e22a8b5b925a03dc012802116b624844328861126a25344a28ba30c922ea25d1c02500422e8c4928ba90b72009400f85e30c7e13cc2944ba3804a00845d48b450a1e24f44038ba296b724b4010801f16b6193c5e3893496b724b407b8b5b12522f2449a802500422eca5e4c021003e2f1e0ef812896b724b407b8021003e178c59c863f178e249409489450f8a2d6c48a4bc78bc600940118021003e143c49e812903be24d442f873f129a251430c84e512721d843ee877a978b10a442d4bc382ea0fda5d7c43310b12eb63d68bac97472d142798baf17452f06272877e977f2e444944bbd8a1e1e525ddc5910a952ee6181808e976f1aa43994bb5876a20e25d9c60316ee173c4988bb18e2218f25d7cb450a1e24f412b8bad922a2eae1df883a97532da44944ba789ca1e0a5d2c50f0c812e8e1be88250f212e862708618914f240c4534b9f839a11b25cec3f910b12e6e1a083f0915324144544b998cbe20ea5cbc55d0d3d2e5621483f097270dc43c24b91804a00845c54b8f84861e025c6c4e700d12e2e2e88602971310044244b878e36156c3504b8589b618625c1c7f700d12e061df883696ff193c5bec86510692dee324883a96f3192441c4b77804a00845a34b758c9220d25b9c3b5106d2dc62f1863e96df194c41a4b6d92422dae430894d16d31ae43034b6780460084197835a96cb1c743214b638aba1a825b0c43500d12d7e430883896bb0ee441d4b5b83be24d4327883b106a0ee442f8919129a104459b4b5990f605825abc6a910912d5643888c1053d2d4e32d883496a3008c010835a969f143c5a24b4d89ca15125a5c7eb10ad2d2632f883491bb240446e4b478ba6180a5a2c5e30c8e18fa463c433094921ee456887b118e0a7a5a1c50f0f352d0647f88c6967f0cc42038356967b161c0344b3b834e1bb42be858b0fad2cb62be8b2c9673178c324863c966f0cbc1ac847902360dfa59ac7830f0216242744b318b562cc2599c2b30fb12cc6183808e965f15fc34f4b2d8afe2152595c82b07c61a6a594c2a307e52c9e082810315cd2c964f280d114352c8e2ff84c50efd2c8605f882c963f17a44164b1d87e2073434d4b1b82ea1a6a58cc7b714b92c5e080837e962b13342ff4b1384ae0df2588c9e5161f04043144b0d8b161f42585c0cd0c012c262f985f100352c1e36a8068960b10b457b4b03868e0d2400d4b018fa61f64170857f00d12bfe55087b51535224655087a915392216448887580aa21d44424afd90de001a57dc55d0fad2be6003805510de240c4414af78fe61fc40344af5868210741f84af38fba2bc6208884695df143c31d4aed899a2972575c50515d3155c2614ae784b60974572c00700f621cc482889095c7224403d4ae189721f4256fc8310f522b761ca8a5095b7098c3cd4ad989be187256bc04705252b5611a837695a70e544184ad184861e0a567ca1f0f52288a566ca730f5229da565c0eb01d201a44cb8393134d2b261c7839514212b165628ac7955a2ad43d08abe958b2b1455387a915552b163d187b51565) (ReplayFast.packedGroup 6 0x33b64e986a319da346c4cf8d1f1a4232cc4d14d218d46183c63a89b30bd618f431d809f013a243c4a98b03097a12dc350861d07c60fa4657849b185e269a68fc60f1a3226ca68ec3c51075346e3078ced194a273c63a89b30bd618f403e89531962309c4164d198bd620b2676cc75136632944e7860f0bd6274c050809d00ae016c3518ced0de133263238cc899a333444e14d1799e6271a652cca5136533ce41687d10fa6157410f8cf2994b32944e54cd18f461ebc4df89ab0c8e3342652c60f0bd632944168c750c1e17ac32188c700fa254c613865519753296652850f1975345603e80571a27030c0bb4d118fd63312687c0170a2a04443214d0d899a181a685c90f12a6311c4164d09877a126a683c111184e341605e83f099fb16e466fc1df0e71231e3e08ca71355183e63a80a1013a015c02d88c70c1e26fc67e86e90dde337c6184cfd8c1e26fc67e8c319862273a681c22b06b534061a5882c98a7027c04e8c5299fb183c4df88c718ea243c02d89cb19fa26cc2f18b39107618ec3d089c3194614542758caf0c3933f667e86db137626dc37c89cb118e1a8c2ec8c99135632d467fc0a10136150a67ec60f0d46274c67bc9bf19eb272c675c7dd10892ece13187968c1f231c307805700b61bb437789d319d631d43518cf7139e2ecc4e18cd18f5e33d25d9c5e313a618ec28789ab176633444cf4bb38bc618ec28a890f12a632cc5d989a299a3274c4e78cd1048633ee3c08cf98fb6211267bc5e301420274676c75d10ca269c5c489a3185e2f3c4cf4ceb98ea0284463809d00ae016c30786ed0eba1bbc67689a710ca272c67589ce99eb2d344d54ced936626dc38385d90c1e274c351867f02ae11c465b4ca78142026c3d48ca70a8533ae65d8b4d8142026c5a64cb589e6189a307c60f196a271a66fc85f0eb932d6040805b0fd61f442af84b90efd183e463807f00b2015c48789530102016c65a89cf19be33ac3bf8781106a33b442f86e909be183c2af882d0fae33ce58182b499d701fc040881499bf213441a4cb5918e31d4050809d0136015c02d8cdf109a1d7465a86e899bf272c46389b70142026c66f89c319d626bc2e987c11356150c279850f13661c1c3134ceb8d461b6c4dd86f9193233aa678c2230f0133be1a2882c99db020402d8019042e157c3eb4ceb8efe13944d54c638bc618ea463cc7518c61ca43a688c71366304c3268cda99d313142ff4ce78fd6271a463c8c7139e318c3348997136e33962ec8ce38e0e2c3a670c015003217d266fc7a9139533761bf8b2706f9224e449807a99a713e462148c798c6015c02d8831118e1bbc32e839b132d231e3a6838f118e267a631c9b700ae016c3748cd318c5336e4d58cd9999a273a669c663139e19846694c6393761a8c63189cf0cbe19244d589b30dea32644e54cd78bb2335637a8b0e98c7184c631864719a733344d54cd18f8e266a631c9bb0df220bc4d986730bb2028404d8c630c4d333e1d38830999b1f044e54ccb93961ed44df4cc98bc62bba62dc01702ea316a663c2230f053316415855d15f60fb43504cc389be1dfa658c09d01360eec3318cb0998317645874c57870e0f0462b837e997f1f6c3c04cbd87c21f5a659c4071091322e2f3882c98eb322c63a808100fa1c9436387269917322c63a8b751966273a65dc7c1135532d64e587c1169a26aa657c07d12a604bc05a8110991732bc63a86a3010201f439f87230d1232d44e7864913a632dc4e5883b077e0ed4243848f133e212442284070fb61f744d189bf07e2322c3c04cb9902e1f4265bc07f00fa269c236884907f21044200899f1736268a65acc75196720c404e809b070e0e3c1cd899f132e192c658c0e902a932be63a808100fa1b4436d8722995b0cbc1ab4cab81c60de2648c3c701d20f3263acc751395323e32b8be298f7090c14b4c75992231d44dd8c8f0d4626bc3798c7a99531fac3bf4ca78a1e270a652c7a9138531ee63d89c3194a273c3e089ab0a1e028404d88310736150c32a8996994b31ec4e18ca3193226aa651c0a10136328628786530a8531ee64c89ab18f61ea44e78c9f8ca620ea63dcc991356327c4cf8c7b0f52273a63dc3bb076a31ec4cb4c9f870e027c04d832f0f52273c329883510c2269c64a825104ae266c1e18291132e32761118c9b81a20d6a64cc5b90e61324639d873f1922325e41a89ce992b11541be4c919922267c649c38f1061324639f8c8f1062231e04f809d070e0e5446389a6875b0eb44184c8f98ea016c02b86f10e221bba63ac08100fa1c9439d8c749913322433583c31356266c646c7c51395322e02c890f0432091a644c9af13661744642cb0f132d32062e88c3298eb26bc4d98c81139e31d43518c85190f2f244cb4c85813a026c0a68c838192317a640cc7d18ff1cfc41a4c7d810201f43924c7b934e31e60ef873298eb26bc3798c7498ef11541bf4c7581ee31ce4d98c718ba218a2637c7b5139d31b62e88b0e98d71dfc4df4c69865e0d62633c5d10bfd31962f9817698c713cc29f4c61877220da62fc5d10c01317636588589763077c5d84c5b8ac21a8262cc5d10d72180262bc101132d315619b837e98a7112422d84a10846268a628c37d04e611da627c5db10e131360808c4b88960dfa624c5d50bae2be2623c343068a006a622c4f30a7e)) (q (ReplayFast.packedGroup 6 0x25bc4d7892b1b7e01a46ab87db108a1a8c3548a6d02da0fc41f9882b1adb1f3434f4d578efe1e0426c82371606355c00d403f807e29e46b68dd09b430e1c1c78da09adb00fc4d7892b1b46108420f806914f229dc3da8d6d14e1368e6d1896f135e24ac6e4c79704ca37226e1c70714d936f612087809b4700fc6c0cacd14f100fe4d7892b10ca29dc01f8a570f561edc5398a711b46108420f80691adb36fc53a403f94ee218453d83bf10ca25bc4d7892b007e29c43d08a731afa35ec6b683f91b0100fe4308a7b135e24ac01f83f90842107c42380690fb6355201fc3bf1aca285464f8a6b0936074401f4d8d92de26bc49588051b7a370c1918a77170229e456687c10f6a295c5388a75050210846c64dc784f61e5a140cd7d0ff60acc19183211b4e0fc46e387990fda0a040348195093d37365c08a789b87373453b88191b85374e1fc88469ba3295c6e7c7c114ed37366de849d077e29e46e5c387106136f653b88051b7a0c8424988071b8a29ca6e4c7970f2a362c6d34dc78fa61e04159827b1b4e1e626e2c96f135e24ac3cb87951b1609ec6d38a570f6e29c46b784b70f05369e28685091b4d36f640c8dbd1b870fe4211884714f5370627187869b7f1fb43e8857b0efd36f6402880714e629d46de886514f237041de83b11b7d3706402880714e629d46de886514f21ed4538849b1aca07d46dfca15199e277a6dec96f135e24ac6d18a7910ce1f043da8a5714e21fac42d87d30fa21dfc2be82ab09b201a45818dbb83360fc26d1c96f135e24ac1df849b0f2e1e546c582651b7620ec6b785150a26368a6ddc50d0a12023c58181bb07e136e60e383f09b6f2bdc42b4db585560fba447c88f00f536ce16a82b69b631afc6d7c419109136b60c883589b4f023c5818da707e1222e02a88f1111536ae38385d90c4d36a60d287569b4f05bc00d4da58d5229b26d1c08f03d219ba6d0cd651429367e1978101071a0e026b7cb030036354c1f84d07852a35b424d826510562c0c68385150f2a190c0e08d6e9b3b1d84538487390e6001a46ac90111a90bae17582e906f9366e06483589b33209c5874d978846215a6cac0bb105920f6335883c9b2702dc0cb80f29b23085c1264d8f808e052a6c6c0690fda35526c5c21d04360fba6c4c0470cd6054a6c3c6a9108936161118356807f0cbc41d866b13be04041c6838104a20a5401f81269b0704044ef4d8194e2357453b4d7f808e15126becb030a121e526bdc66b107535e61f98347056d35de2e287569aeb15fc3ff4d7385560fca6b8c2b307dd35be2d6808e9adb0fc46af849a9ad7141c31f4d6986820fba6b3c4d90efd35961218bca9a0f06f424a8d069a0b0d246824d638a0e18ea6b0c38f1429357e0dd819503f135763ee88469ab715642614d598bb229b26abc16907e13556271877e8ff70fdc1f7819916011fe63fc80670ff5354e062882c91b3240c46c4d51866e116c1e94d4f80ca018c3fe4d4d8bca1b4442c8c291a971a641708199165a01a26a4c50d0f3511ae0e481cd167111a6235808908d1351e5008aa11466351618b844f08ed350e37286e300d1350636f86e100d134fe14485449a7b1bf439b85930c4d34ee0328067087934e61bb8373034603ba69bca390802293a59acb351a6b00b43c14d33865a20b2698c2370f012ee601d8bb89a5f00ec18182689a5b00a4016861c9a5728b45158a311a53174c58a4d278bc6192430d4d258392190a691c01700323402690c69b0d3a13042b04d1f8ec22ac268ac1990d3d223e481888e99e712e42b04ccb952e197c52d4cb7805200b430f4ca59996273a64bc33106ad32261e0883698af0dbc3c14c3793861eac4e54c2b8c1e315c61b890f194a1b4402d85f109de325c4dd8c6b135e174435186ff1396028404d8627193213cc6154c378c1e315c3688ca5192e26ec4e38c6b0c4631d4351882d186e15743508d15198a213441a88370dfe322261bc9bf135e1744487805b09de311c4cf8c37162a26aa61bc0a1013630dc2a24c47921e254c6234c57994a325c4dd89c70c1e31ac63a8057121e254c02d86a313a61bc42f2882d065a347c58189a31a2a33cc32f883b08b6315c65b4cf399e626aa68fc05900b615743508d1510063312652c9c70c1e31ac3518ca513a61b443f589af1a2f1dfc2e88ce896132c0c5844ca59396325c4dd8c6b00ae016c35188410de22d3467689aa969b197c5a64c9798d631d430786cb13a61b1c4d785d10d46272c67589bf194a1d34432883b134e243c4a98845185e1f6c4cf8c970f013296050809d0eba19a44cb8837121e254c30085ff01a21314652899e99e7272c676c6ff193132963c18c9786c608f4584cb09105931ae30789b3194a273c64b86570bd620b44a98c7518d6190c03e8c2698d7183c4d985eb18ea01fc4878953010220b463586a11a2a0fb45818515138e205c3ec4c6b8c1e26cc2f58ced194a273c64b865313561b4403f8059121e254c040805b097a158427489cb18d633cc3f58d1698d7194c4d589cb010212f402d85610f9231aa68bc7b7137d325e63a860f136632944e78ced0bd618ec3688c97109a272c2f5807f00b2243c4a980811a3e205c68b4d1f921e016c6518515135613a4635c7b718d5325e6528c969a37218441a4ced99da32944e789b300ae016c324864f0de1) (ReplayFast.packedGroup 6 0x240648d890091ff244c47f48f9927e23e247bc93b11ed23d648b88f491e7247c47948f1926623c2047c90f011d234648788d0806f009c01b490980563642049c2f51bbd0136013804c8093009c024404b804e012a021c093008501160498044808700bc0214045805e0112047c909011d004e009808e80230044047400f801e023a00dc98b0035259e4b9801a92c725bc00d495f92ce006a4adc9930035255e4bd801a92a7263c00d4905930e006a481c96b003524064af801a91ff255c00d48f99306006a47bc97f003523d64ad801a91e7258c00d48f192ee006a468c95300350216042801a8107020c00d403d807a006a01dc03b003500de01b801a810f021c00d40398072006a02ac8d100a9001e468800680f723c403d487d91e221f2444c8ff111121fe47f887e90f323fc43c48e791fe239a466c8ff11992256480889490ef240443b48b7920222da451c90111452276480889c91c7241447148c3920a230a44dc90511351dae481876a9183240c46048bb920622ea3b5c8f30ed5225e47c876a912b23d43b5488d91ee1daa03dc89700f5222644a807a80ab223402a4887910e015243fc88900a9001e43f800690fb21f4003487990f2001a43bc877000d2cde1c68b36964f00c45934ae780662b9a687c0131a1d316e2f98c5a959700a4565486f804621ba6f1c3c3107936261e18d88972b0d045ca41078062041a18dc0970635078604a81e083c702540f140d78042035a18cc097063108be011822e8463008c118425f8066097a280c0350a01140e01a850289a7009426944d1804a13422ddc0990b75010e00f80428b7b02642de4045803e011206ac02101a936461688d909b2f21846cb4de1876a2f2a6efc09f1bbd35961d88d6496db00f45b64c1b805a306a60ac02d1829309e01c8c268b9702842e54521807a148228cc03d0a31147601e851c8a3f00f428f451b807a146a276c02d09d9013601b804c8b9b02842e645c9814217222e3c0a10b8d03b601480ec81e300a407840ef805203ba079c02901e50c9e04f8326864b027c192432b813e0caa0fbc09d03ed07f604e81fc809300dc02441ff813a07fa025c037009507e604e81f8966300f459841118072044208ac0390229044e01c811284db00ec1364269807609a208bc039022d13a601684e881eb00a407a4329813e0ca2127c02b049d07ee04e81fa84d700ec135426f807609ba277c02d09dd13ae01684ea89e300b4278424d80560932124c02b0491092e015824a848f00ac1234d5f813a357a6c9c0291b2533ce2bd8cf2888300b4220486f8ec21d9c3b48007046221bc48188b49bbf0b3c1944ddd8fda1e026ecc1df073e11e26eac1a70de2372603384469b1b011c0a94b038ab61a6201fca77160600fa584c5170f3d00fe53c8b09007e25bc4d7846508ce36340474dc583de1292584cd8116072e0401f8b03161225bc4d7846508ce023c53b8a791b1b363428687c114ad369e2ad880d0fa1368658789de96072c2401f896f135e1194233808f125621945378d8d09e6145c2898a6b16061bfc41685cf0c4d36366e287949adf1edc52b4b099b0229cc01f8487089229dc3d08a711aca20ec50a8b091a0f1eac52b4b09865e327c3358a6b13be1e661c68b16807f25bc4958d8d007e295c6d18a730f320c2c53b87c10f6e29e453883bf106e124c4328a6f0b7220843ed877f0f0208dc13d8d6f096e1e6a3ccc03f14ae37245c0803f14ae372401f8a570f3229c44b789af125621844328a7b14de341c1fc8421083e01a442488470d521f6c536877f0f02137411b8b089a0f29dc01f8a57077e2194537883b0b72368c539896f135e24ac24d81d11a0e29ac6abc6ff0e6d341e43283bf0cae012c68347998f6e29da140cda714e100fe6d08b81007e107450a8a79071e1e6201fcda1170237744d782811b4200fc4b7849d093e0c846ab81ed011e37164068a749aaf00fc1408da1093e12741908b8114f229dc3da8a710646355c4d7892b10ae216460487f503421ba26abc96f135e24ac6ab4da78f6a29da6d0cdd914f229dc3da8da114e1355e6d38d571b8a37526eeca7914ee1ed45388281007e25bc4d7892b1bba355c6e288151a92098c13e8bf51add37163f787cb0fda20346e283f29bbb0c14180879b07de14245814da19bb229e46d087989bab355c6ea87829b4f08dc13d8da70f3537664328a6f05020efc64f8a6b0dfe20ec33589df161e173c41683411bb228526edc04702a9376619786530cd629ac4ef86ff02020e341c0862d1baf0944566c4f30f350a0656682811b01373e12082969aaf1dfc3c08d5709c60904034428194e60efc4328a7714de1e845388c9f1aca29ac50a86ff050220ea6e6c7cb0f010a06197866b13be0e34080862d0f1a0e0201fc03f0502295c5c08dc99b9e29e26d1c7ab14ed0a06140842314f6107c4d7892b084201a41fc803f14ee2e0453c87b514e2138c3bf8d7d8fb6211a3ccc83114f10a0601f896f135e24ac6d18321064629dc5668d7d07e20fbc5c08a790f6a29c414082b704c608dc3cc87830a1a138c6e2c08f02ca01a2566cacd1b99368e01f896f135e24ac24e83bf14f23724566403f807e0c842498a771b8a368a6eac4e30ffd374627187829b4700fc2498a77064629cc56687ab0f4229e452b8a7110c2219453d8a6f14ea))) (q (q (ReplayFast.packedGroup 6 0x574438889901ae3ad61c483589d0f245c4cd8e869d57176419885f71d56113c1ce83fb1052325c1ac86270c520f4c6ec8023044a029401a84b302b239f2759c89901ad3abe2d585189d573aac2ec862709e61f147578a41149e3ac62728ca89d5f3abc32f8b4d09ca20fc2a083c100913abe5318927135639da755cab914a2272c4a38e769d433a847558a251d163a62755ceab1d5b39045054eab9d5a3aac7284ead9d2a2a8a755ce95066217dc74d8ea9889e0e741fd8dd906b20f4c1e88c9708ee05640ae820504520c3c753c0d716aa2262752c0e70c4139ae2f384df0985394674a8a968eef0f3c3bb8e51155e280c50e83311cd6292c751c44f073a31461fd8c51192d39ae49d89bf1cee2aa2728c3cf0eee39447358ea1944e3a7e5618e979d2a2832735ce971cd53a762ec88289d373a4c5294e979d2e266c48b8a0b140e39dc74cc3ab10613a5e4c58e971d2a294a74bce931d2b0e944184e939296273c73b8aba9ca338f4728892f151627f44d98a1713162914748ce7715093a3e08d87329ca3394449989ff136e286454c898b148e3a3673b8a929cfb035c43c889e9ca3394473e4e8b933e246c7454e519ca23a144f94e8b9cee2882744c15d15f13a163dc8a229ca317641988e51141a3a144144e879cee281a742c959122e24544cd83310bee1d8c3b28a071cee27dc22783fb07a637640ac815d13aa21c433188991072035c740c38706b1394619885d9105e3a0441487650ec61d842ec86270c5219fc33e8b6702ba3942740c5d90bee39fc74086289d07198c6954e81905e2d9c11583310bb21aac353838b161e040c64b835b01ae100c44e88869cff026404a87369cfb2a9473dc9371376280450d898b149239e654f8e7797521b943718e7595ee2d8442b4e7393ea39cc51a4e5f8cfe397c33e4e738f7228ea473c8ad11ce152a738c9b70026003c00888f09cdf189c736c5250e6139ae4f98e698f7a2892733c4d31c9f001c46b45258966164c30085ff019a14942b58e4e9ccb0cdc4144e638cd620d2730c331105122be5c885d1115d34ae1e08838915f1a9433e859511bd1dde4578e3d0eee28cc516891d12c228d45078a31145e1a942e98d2b0bfe317c33f867d0a46132406980cd1cbf189c3148e53036620a40af83331cbb21dc4554e57835e02b40c0815e8eef38f43bb8a151436287448c895d1432285c35285d30bfe19fc33e84cd099e13240ae86270b2a394c414833d11c9394e3b087651ca91dde1988e3d0eee29c44fd8a6b14f6262c5218a6d0bb224a449589af10521d843b1876514ea2ea4351867f0cfa05743138e518f7e39525d4c85510b210dc57b4777866238f43bb893912fa2a6c5408a8f0d4a176441485ff18be19f425680cd0ace189c5d485951c9f134c46988d910e21da42814ba98c4e149439847778662393c2e98ba91402266448a89590d4a20a42ff87771ca12ea611585d31c7a394c72b8aa5137224d44bc833110521d8c3b28ba906620d6c64b80d3019a0fe4201887710b2221c3518e4891bf1d943b18761006a17fc62f84cd019a237a72dc1e11cb321fc4594e578d4a174c198882916ee17fc62f867d0ec21d8c3b284cd019a189c72ac0350b2a237e281800711bd394e11585d314fe25c44d8892d1ca32ea47264e4f951a27fc53e838b0ba208ac4da897512623936198882906b6325c3b1876501a6033420188711106392e35b8e49899e17fa472c54b10ee2392457ce3d1c8229e44a48aa3141626345568a97147a2a2451286a50ba60cc44c5882918be1d8c3b2867f0e66029c0c180d110e2056c45781e09c8f22a45714e458f6a2822721cae311c7238c2a543ab9c860eac1d089f29c8727dc1d28a109c8320c471fc399071e27ca4c5c3fb131538f671d8a8d0e0e29fa71dc6f90dfe29f271cc33706f938de55186a9152d38d62cf85a90a8538ce225840108ed38c64fb87b914a138be15987fa9c5b16dc2d988849c5718a4714c10113d5389e075843106e93896080862c9c470e6c1cc89d49c4307040fc4e1f89ce1e1270ec301060a088270dc2670f3d386604685a51c2f1f644bd82b49c2b16a42d284c29c2700f401c863e9c23072c08a4e0f83be1cd2706c5a90a41382e54f86a9152538260e381769bef37dc55c4d35805634d2703ca37066e116c1e84e058b5a205c701c0890e491c86015802906ed1c7e390808b0e3d380604380830e4937fe0e581169bfb1ee43e18aac9bf70dd41bd83430491013604d804c9bf30e441c989d49bef1f745544df5941628f45128c1f155937ce54d86a9151d37b608089e292d725ac6f688449be337bc37686189bdf18740d28618963f0d1458f4ded908e101c50d86a9143137ae19382db059e1f4a6f4c4b909b6343a4c9c015068a264a6f3ccb3108a37963ee8a1c9bbf00ac014837a9b2300f401d879e9a1f1f444bd880292ef085c4bb4c1f84562cfa4c9c0e306ee0dd416e8248931f17942ae85550d0e13ac30c496b92d621124c5c331073a261e11583569307112c1c8847692ff1574261497b8fa20b543ec497785a2091a4b9c33708960e44589496f95c2139c2af87d092d728cc3548a3092cf218c60f49638bda343a00dc9470035257e497896692b724ac4b149579246257a4a7c94f12b5254e49b8956927f252c4a9490592862412481c9271205) (ReplayFast.packedGroup 6 0x1fbc3c24e099cea382475b83a5073a3a6a75bceb71c1138c67188a4a9d6f1b4442c83f90bca32dc33b8e811062294c64b89cf181208ac5564e098da2216442a85e5196e0f3c4cd8a0b1a9620c41d5843716c22cb42c4869f1c12187a3bbc2eb0cee1ddc506838b14f60cc45ba8a8b1d02295422d837f1d0604044f84e818662113c75b47778eee39d673a89fa9a97216442a8d4b0d3539d649589af066219dc73a8a7118123ae45214e75925626bc4c58a4314ea35365d486d50dae39d23bbc331079e1b4442c8d150eee3a0268ac6d110b2215417085e5196e353468a87eb0fea01a40cc81a30d3e187c777c5a519e53a06368885910aa0b841fc83cf00ae31f421e8c2918a7314c0ab83d29a2b1b4442c885505c2179465b8d4d1a2a068c0348b2d0d3e382605b8e089a2b0b842f286d1196e186c30f865f0b1213ac03484b91a291dde1fc86491a4e20e42dac0c91d010bae3bb82eb0b6a3bbc77ace4114493bbe50a8a1b14321a9437c88350ca6284c64c8a2291cb1a942e988290bfe1d8c3b2867f0cfa1cc4267815d0b2223922dac5b51dde3bce5518e9514013bc63568e489ddf0bac2da8a6f14022a943bb8ef11de62a6c5f089e501a20cc47774ef3940208ac778833106b6262c0688a491dd62792778c387074620e432b89e49ddf0d641fc8b4b153d3a8626286029c9b08ac7264c518d4a174c57e45b585d61ddc6288ea10b693ba635d86b710e93b2e1988eca9d433a5462845b58b6a29ec54c8ac30d4a174c57e8be113e13126112822918912eee3d08a948b6b0cc41e785b514f225244c68a970ba61a9437c882915fa19fc33e815902ba056c2a38007155a2aec75087eb10ae21543eb81a705a60c0437482b50b0e085c3c24007896a262c3b28873000e22c447481e10e6a15945dd45b58b6a1be453689b512ea24c41988835106e195c329838713c6296c068835b06b2300c1128229080a1cac57e8ec38c0e3bb426588828b6b16d47748a8f1d862a4a776c5d50bae21c2775c6571a553ba641a86530f7e296a2dac5b51dd2174c3528afd106a195c4f58ec313cd3ba65388ec314e93b9664c89ec8b6b262c2da8387074620e432b865313be2774764c5d31d8f1a9458a45b584560cc42da88290ba61efc756c8350ca6295a2dacc9708061014198835b16a2208c3b28763106a195c3298e7f1d8e16d40688eac8b6b39fc4d7892b12da29d44ef8a571752032c35188770e6216d44434ead92aa393273dcc9914ad314675689ff13f61a942e98c5113ee3b2441c83c11cf53b2632b8e7b8c0239a606889d498a31be44ac89150662188c22783fb10520f4c1e8867d1bb205740ad8211096a27544398657114220e4083838706fd0bae76482eb154a39ec54d42eb9d921ddc17589f3143a2dd473445e18bc221da175cec90eee0cc41758ee5074a1ef455789bf12762aa473b8c5114953b967728aaf137e24ec5568aa90c9220e473b838714963b9e22783fb08ee325c1398e389dcb1ee45ba8abe85d70cc476485f70eee2834501899b122e27fc5038e7713ee113c1fd83d307a237640ac815d13aa192c1758a0b0f761e8c4fc8ed714090bae1fd833110720e1c23b8c9706b20b0c17582271d4d3b8e4e0898111093b862ef88289dab0fec1ac4ec99d923b545068edf95861f0c5604ed59daa246c4cf88a514413b763538ed89db71ec43d48a089db316d43984ed59daa113c5f98ecf87f63b3a76bccc9169e2ef42d681cb0e453b567208e9a9da71e0c3bf8ed185be091a767ca0b1d222afa766c31708ed3b2e201822906ad234e46c88d29d932dd43bb48a58fd622946a188549cf31cc460ecab90b72298a452c7f710ae0b7416987850fa61f5c26f85a718391dde71e87770eda39e44528a7b15322a945138991129a2a2c3528e6f866239b62e88e6f105122964528e6d151227f474a8a169cdb3b0c5108e3d114a3b0c5498a9f06621db42ec88290c4e00d47648831074a27ec48a8e6c9d9300d453c89491cdb1a947364ea18fd61f4442a8857165a3a82452c8a51d862a12452cec314423b0c54988a5153d3b16301835b198f13146634c5188b63142452cec3114a3a8c5034ec38fd6215442b877f0b0e3a860d386e8914b38f476185230eda3a842ec8331105e189c31484f316ce1e543cd8305105212cc762826890f321e44524ec793b63aec5214ec5860a00d4100821502061e0443987eb11b620542c785029d43176449e8ea10c4d3b0e2ec882f0eda189c31484f316ce3a843ca879b060a3b061348ebf8032085459a4ea1806a0cc453986a51d413af66198a5c9d77034435286009d4339b44144e798eee38f47508e7915322a2c2ec8b0f106a198c4f84ea388b60e2c745c2571c713a1e6198a689cf338f473c89f31436286450b85d91d16284422786270c5226744ae8919106a20dc331865f070e275c50981df01fe13dc399847b08f21aac35382c5061e221273cc3cf1d0e280473c8d4794920fec1ce8d469cf326ec49b8e789d230c5c1ce84769d0f0cc471e8e8713fa3a347518a449d1b26cc4978e909d0f0cc42fb8e8713fe3a345238eb9889e0e7475bc3fb06b20f4c6ec84790302029c0d6816101ae22744554e8d936e24cc7464eab88b60dfa743c3310bee1764755891512b23a1c4fb844f07f620a431383d107a63764259821102b2)) (q (ReplayFast.packedGroup 6 0x3ce63d88a1e96ab2d540388f4f07163ce26d2c6b91b493ce65aa80711e723d3e5008f4713fd3ce65aa80711e72101c64b8c1f04462a6c1e78cbf12d53d363578cb29e732d54038845b1e8e26d44988db10662101c1e78c971d9608944b58cb307a60f442ba8f389e97178c30e4f49834205527a3c6a919653d160d980ad02c106e60dc86fd15c53cde177829e96ab2d5433b80711e6e280422d838b1e7f26e449a8f3b8662101c65988470aea3b2c477c6c5030e0f4a362c6c510fe23ba79bcb550cee0cc4038840708b63cec4fd8999122a3cdc1c38cb31b62211c1e983d10d7a0b04443889d116e3cfc5058f43071a27527a1c66310713cfe1d38f3e9e83004447a4f3f85823d0406b835d040a3cfa7a0c003014e0d7479fc77904613cde48a89990662101c6d88c9706b232cc1e983d1057e081405386bd111621fc46488ad1e6e058279dc38b1e753cf6008893e9e773ccc33b8db11e4e3cc66d88331080e32cc35e8ecb1e622d4464b83d307a2089473f8f3991163cea798ccb30d460cc420386ff16a23cc44d88d9b1a4d3cc66d88f309e4f19dc198840719661af47658f271e713cee78e88c91e6d3ce65a88c9707a60f4444182251e3a230479bc075053d3cd6418898c9e670e2c6d889ad125219dc198840706fe32cc1e981b30d7a3c72798c7050662101c65986bd1e3a0f4a76cc6bd1db13cbe10282bf053d3cb6064835c9e5702942ee86289e5303246934b5b8c92198c4f0401f8042007c5ad81249e4f20c44e64f2589ca1862791c22515f13c862ee80ad0c513c7e26f86189e3b0cc4765835910fe029c45681609de7078469e4b55866201c4203845b1d0a24d44dc8a011de63c7403a8f1f073a0e8c52489e51dd629fc2e88b549e3f0cc42038f1f06b232cc1e980d10bf606cc4f2862917c229fa78fc331080e06de0db83d29e3b280433b8f1c96ab20a4659884707a21b04361821105822d5278ec93513720e2c585c331080e3adc7658cb307a61b0458588a711053a1635c8cb290f72c2c112887a96170cc475b8359019a0582466c5d71615131e386862685d7223c2638ae280e30bac0388a2713e6233478e8e8514393c7648d899f1e360fe46048a11072211dc13b8e389e37216442b87f7160d3c6616e87809e2f02941bf48cd889e233450844c79106131c4394f0b8eca1d8c43948cd933e246c6a68a208eef1bfc638407185d601c45528a010eee29241fd839d1316325c54d82230f021fac54f4777937624dc6a68a9e80e30bac3bb8071141a23344f88ccf158603441d183311e160d62786cee915fa17542eb88729e1703442028f0b1e1a2a2c78ac6ff18d93c361158aaf044625344e88991106a194c5348f0d1e27180c788c4c50f053c3e3ca851516693c3662486b70996181a785c3a301a20cc41ad4f0984360ad2466ca0d0716283433b88cd1c8e2952466c83119122b0a038c77700e20baa2fec7eb0f0115de1fd8dd880e301c42bb85fd141623341d545fd8aee01c41d2839d0bfa294a783c6550a1e18fa2fec9cf1296301c6028af7157515de0388577119a20c478385fc9d730f4c0ab869a8bfb3ae44e6898d139e252c4a483311c9a17f41ad4f07845620c475cc94b139e302455645fd904617f43bd87db180915de03886771d7215da263c5d5098e17fa781c4c50f093ae6723883114a5391e7658eb70662113c1fd87df08ee0f4c1e88c9706b20c3c72345778aee27da038ceb9071601c277ec3f9192d314e3c3893a9147174431380351cd901c675c80710dfe228c6294ef981a23432629cc9707f20fec42c885718563bf46298f071df1314e1988f0306b5228e75c822b00e21bfc38187050de60cc44518f071df230ac4d988590bd60fe4629869a980f1b5c6034f07925e2dbc6074ef998122a04704cb6f180122a64978eeb1225228e75b8229044a0cc433b88a308ba113c49189a7134a25945228ae30bd6352c77e885707f222a41ac48a39d6e19dc4518e091246269c5228efd0bd6352a704c3fb08f211dc04a831713123822451ceb7066219dc42b83f906b20f4c06680d102c222ac451810706fd01c675c833116a23be4038845f0fbe3c1c64b835b07f2034442c88570d4630ac77e8f031cda3c24604892f17c2244a784c9e71dd62a02781c0d11e053c1e22f827496ab2d544414ef988b63be2782c93b0fd6250a77cceb91df20fe413a8c969df319dc75c8ef90662216442b8c2b1dfa09d41ad80d11e063c14605c02b005a302a782cc091802279c1e0883c9e071db43dc8c011cc627b2780ce7f1cb61cca13ac2751c713bfe32985449dfb1b5c77dc92315ee293a77cceb70662113c1fd8477192e0d641e983d1061e0c4c11280cd16b13bde15487d29d7323344fb83890aef0fec2278959122a266433b8c970fbe15dc18d48cd922e266c75c47df87f6075c23c45778806245c4cd8331045a0afc50183d11812113c4fb45498202275218dceb70662113c1fd8e0908ee0f4c1e88c9706b201e4053820502c222ac45688b710ee233443f823109920c6c35b85490fbe16dc2bb4ed18ba220a275ccd4d140d3ade19884051d3f034c1ac4e47819a08145ac4e098662113c1fd83d307a20d6423b80a702c20b9c723477785d61ddc7048e9e9d37004c007803a91871e0c3bf82151da122a645488c3053e0f5c05381609ceb) (ReplayFast.packedGroup 6 0x264716415b91f61fa2003c1e1066201c40038a0d10c227dc227815b13f60c6c37986f90dfe27fc4fe85eb0aee275432b863d01ee0e241bf431b90c227dc1fd844f12b2245419883d105320c6c4ff85d30d4a19f42a38a070fae1fac4728a02863727dc4ac8915133219dc1c4833107f6113c1e88c970fbe0afc18d415b8bee001c03881e1141a21844fb8f7d02b627fc19883fb089e0f4c0ae815907a20e2464a8c9706b20bb410482bf1d4d056e2fb867707123a02003c1e100e232d40038a7b02b6262e52a88db873a3b9a0adcac102b627c477485f9878235ea187c5d10c4d056e4a689d113220cc41d180d1019e0d6c111822b1efe3c44557400790c20c3c2fc8f870662290c523892112ca1be42e986a510522bf47b9867d0cfe151c0ae815b000e293c52587eb05d61f5a2fcc33114ee2a5452886f90ba61a9422783fb13162aac1e8867d05322ae42a387eb0fad0c3e33b85f9061e3e1c1988a4313b6236c37986ff148a17ac32b863d08b603dc1c5837e91b7116c1c58f851d6e3b2c4b289a512420cc42918ea306fa29341288b4311b6291243dc4b30a050c3e1988a7714a2113c1fd839d0fbe11dc64b83d307a23b2c187887a8bf30cc41d18e97019e3df452185f90de61bfc7c287ad1ed917e606883a316a225944d2835b1efe08ac525835907f217e457e86a31b5a293a7b6ca45149a17ac754c65315dd3a5e7be8a50996b0cc42fb8e97196a2a647b68ea914a93db674b8cb503c23db45608ee907460cc422d837f1d4603dc0808ab7169e2a2a65ac5f703c201c44308f751f0632d47c3c44f1d230fec7484cb58bee21847c18331148e116c1c5837f06fa3a8c07b8251149a3e1437c8b4f148a176465a879a9f070cc4528844f07f60e7423c847706b2325c1e983d11d96077418780a71f053dd603881e110c204647be89a700923df45288f751f0b1f145204f758cbe3df47ba4f7b83aa22127baca510f72292c27285450efe15042c28ef38b3a172274bc1e10bee19dc22d8e971ef629547798f6d93e23d863318f27878220ea779cac106620e8c1bf837d01ee040412b8a8b156e2d3c774c7c514d13a5e368807103c221842f28ee91d2e2942774c6770bee3dea74bc7c50f7229045258e518cbe3c92726cd271ed630a2723cf6d0d3107860f08e4114160e2c5518a0b1c8e3d1c54b4e479b62116c79341e19ec23904505838b03c133a63c28c4992ee1f5a175c9770f01078674b8e4114f226344a48ac314160cc475b81e11ca22a5c2e986a518a220a433e867f0a8e05740ad800715762ab43f587d712ee33a43c241e19d2e39045058ac314f207844e6898d12921c0c3828eb71d960cc422d837d04a609545718ee9119a0baa0f0ca0b03c23e122fccc490bf216dc39841e1941629e455f8eb706623dd453c8a0b0cee391c75b8ecb139a25241988e4d14ce32642dc8ee90e6e22c40f0845f1d5706bc1bf4e4d93de1e2433b8e471d6e3b2c4e6898d12920cc42918eab1512236e2e88e4d11b53aae2f58eaa91b717443138e6d10523ba425988b111b63bcc2814f75939a26344a480d106b6088c1158aad1efe13147ba87849eff181c30186b718913a5e74b8f7f15853e167518ab49f0708947534eab9d563c1a7b9c6ab1ee53bce03b8ef29cb31ccc39881af03c216dc72c4f7f957e3dfc5054eab81ee3aaa7bfc7c51bfa299c2728f750efd3df622785769d2f3a5c6678f7d00e23a547bf8a089f031ea45024f7f922e266c3e087b513f2280c33084e50f061dfc16f884d0fea3a940344f7d9d2a27527bdc39d1d013de62dc8c99031a1cda7bbc45b162d3dd63f58aba9ee7056433f4f7186620d7406b800502ba152c3424f6f9ed61a7a7b6c1c70d3d22260f08889116515b639b856d0e653dae0cb80b701d93da60cb861e9ecf1f1c5324405866210127b2c25715653d865518a010f862a82728c6f91ca227fa6d6c7eb10b510162028dac9ebb38b439b4f51939a2d563e189c892d71fac3c240cf86621014067456f8132025439c43af85321f4a038c07116aa27cc50d856f142a0ebc50c86a91eba15bc50a89f3079e28947a8896a875f2d54038856f142a267448c8a1b13e619dc1d78f5d0d7a1afc19b845b1ec6220c45388c11ec20e5c1bf8e391e8a094c12a829f07b13d8619b845b1ec6275c3318f609ec7102442382c107a13d864eb845b0d7e1af44ce89191106229c41f8337070e0f041bf8a111e8a2f327aecb891eba2dd450b8f5f88b60cdc1cb8b169ebb284474189d69eb70cdc7554f59889e3d4a1d7cb5500e215bc50a89f3144a3d6c3518f5913ae0ebc4184f59944a17944f987bd0f8e3d627adca2513e621147a8c7db1ea13d6650e8a131eaf19847924f518f7a1f1c50e8bc1142515be4f9856f072e3d5c512856f14361ae44ce891913e6275c1c88a1110922114204840b1dd63d427abce3f0add3d4e2008f4f83be11e22b7ca1b13e620c4512845b0d7226744ae891910922114204840b1e9e3d4c39987310ade220c19b837f1c72046c1298eed0c013d564cf800f002600444804f53943627cc4188a251e9e1ae4424840b0812116c4ce895d12321c14381833706fe38e407c825304aa0baa7a7c9d70d7221242058409171221144ce89191e9e3d4650b86ff0ba2319c31487330ae621fc45981af03c13d3e5c48eeb1421)))) (q (q (q (ReplayFast.packedGroup 6 0x32fa067c729019d3066068812491f71c343e28c18912b1f1452b467990ca3a0a112c07308b627244a282250716101c65988470d821b0c7658894844b0e2c39489c9128a033e2038cb30cf23cea039c407066223ec334865b0c9e19940678ee708b632d465988471f3a0f441e987e1030e21fc45680730746277c4f086af1be901ce1988407196a061c44588c9110e2cfc1ac8225014e0a7c03a80731e3a21dc357867b14d63dc452b4ee7932a3a9c4d640cf931225144e489ed14ee2a1c0678a6491f7101c19888fb1f0e116c65988471f3a0f441e987e11f820e2c7734fc196fa2692773c331080e2cfc1128187196a222c464829f05da38e247dc407066225144e4845b1966211c7b183d30716061c2ba8895911623ec60f87e8853b174420383311966211c7ce86c30d821f7443f888710ea22b4571882907a20f4c14e81611e8a001431584f911293a562038ee6836f06dc5854df59e8a31c20adc88b02b509d6265840704ea211c3ed838b079e2cfc3e182230f0237d2499c15d02b2035a13acabf074a2cfc22d8274899738b474a84cb126628327dbc1f50eb124ce198893313ee0fec7e486690cb627544fd898b873e30b2499c85f122e266c7d98a0689973a5471684cb1266262c37983cf10be3edc7e4864f0cca3f147e08f8714893f16365885510b234ec170843d0332067c34e875b0b36171a7e0c7071f0e291a7dbc33114a20fec7e486690cb627b47538a76936f0b8421e493390ca24cc56089b710693bf63dc8aae9d3312dc2754c138bca1b1c30d49b78cca3ba2499c8650de61ca474c8efd0c9e24cc609892f1f662a12499cfb71dfa19a443286f30e0e26dc49983a313d6244c7d94fb79f823bf43278a8510ca3eda77ec8651f8a3ec47e749339f8e24cc1158efc9f9f1ee47e349339266317454949339f66216436589329f8f24ec7d98aa89f8b3f044328fb112861c1c5bf8a849d33219474c44cb9d2a38b47e2898b1f8e3e1c7e486651f09033e02085d101a20e8c19888290c0604941ad80cf1d96132c25680fb1e453f3637088589f971d643af859f0b8d3f2642f88349f8f236c5284fc59d2a38b47e28865106a19a432d864f13e229ec6368a8a9f8b3efc600886506623f146158fb10cd2196c4cb89af173a3a9a7e2cfc116fe2a1443288350cd23f044a18fc3998227aa7e0c8651f561fac61588549f7f21947dec66510693a664e589471f662ae274ace9514163a6474a8a0d1c5a281c431891713363ece5d486e11f653eee38c87171d352e0e3fa8b829f6f1bcc3838943136f027405089b70d961d6a4a1cfab1526250c6044fab9f561fac015802d0f093ec67db8fb09f7300a4016892b0db618827dbc09d014231d43af4fb58db63b3e2f1861a9d2b3a547674fb3975236dc21a8d409f630274050875c9f5f1e845394fad806a00c43154fa595563b7e3d38ab29d2b3e9474a8edf1c5a1f0c4e7894b1bfa3eac55d48ed80aa23b27d5cb4b086e259a7d3c44f1f4d3ea62aa85c69f4b38b47d28ecf9d2a116c3e18ece9f4f0fec7664e959d2a2afa7d2c8631dbd3e3e32c86c70bca3c92577c64d15dd3b3e7678a529f1b0ea47ac4e2d9f1e001c50d89f314463e347164fa39f3a3e7c44186bd1f431f844224f9f8d7e3e5620588489c5b01c4716884110d6001c5118f8f143627cc3e28f949ef716e464c8ed90e6e1afc7bd4f9d88123e6e3f188469f2b3e545094f9998e23e5e08d8c5e9f2b116c3d68a1f1f2a0e1c1e08f9713ae094419b837f0f3604042878a169f2f0e1c71c4f95973235ec64f8a1513ae285c35c8e8f98be3a3c6384e2d800e286c4f98071144e3e3c4308a231c5a3e3637986f90dfe286450b85eb1f1a3e4e3e28a129f1b194c31d850f0f5a287a716c9f31422286c1c889f30f8a113c4f9831708f6075c23b83fd07fe284c7c68e2d142a1eb450f8337192a09443cd8b4309e60c3c50b4e2d94260c5c4ce895d12321ee450e8bc10fb60cdc64a882104aa38b27c6c9f31f1a1ee450e4f918752077c23d4f8f800e289471f8007106228927c6c80514420bae3f582ea9f1712e42bd84ea9f131a6c7c1cf6b0c3d3d3e2278f4e9eff08ec3c04f75853e0f427b8c4f50c4d3c0e1118f029edb174c2ff4f3f89ea3a02799c4e51e63178c32386189a8f029408348e58c96186a0f0c5e50da2186a003c00700e207844728aa514022a8422d8d471e610bae17587d29e6329bc20389b9126a0cc4659884707a60f447b186af0d821b0c3ed87dd10fe222c54d8f2d915a23243c0822306ba03342fd8161105201d4788c211053d351e1c58d470bee101c79f8ee7996619e6198867907a5351e2fb8407137224d41988cb3108e3d8c1e983d10fb61f843ee81870d8a221c4458055153619ec44e88c911d220a4108829f00f21e041118b3f07463dc2472ca01079e21846a34007800e23947738e8513f53b9e472800703c2116c5048f4713fe179448a8999080e0cc46598db1108e0f4c1e88f630d461af43ed87dd02ae0a64443887f1116281c45b88ad11921f4c614869f0b4e3b9c0b08003014e08c41ae4ee7835601d4392829f1a4e081479648e5800e239422d8e851e8e3ccc5364ea7874630b2751c9ad0d7215ba472c00711ca078274bc5e30bca38f2472c45b1e8e2392740c5db0c4d32d6010802306b923961c58f308637) (ReplayFast.packedGroup 6 0x1ae442450198c9e2ed64328bb4a02f24ec238800d0016002400d90172022245a80bc8af123624ec6ef8341123e112c1fc8d3587223b3249dcd35127622bc48d800d001600241dc88f5001a002c00487b9003540563b1876510e1404602f802700563dde149829705ee0ca2457c00d001600247bb894f115e006c42f83611a6a24ec3db89030ca6401a457c3611a6a20d449d8653115e249a7fec6571fe70f0c41c4f7786c2003400580091eee0e1c41d8657071a23fa7bbcd3512760d847f6892b005a009c006800b00123ddc32985411076143c47c8ff301a2244c1e18ffc9fe7003400580091fe63ff63d388f49fe70cb41df892308220d627bbc9271a6a24ec457c00d0016002480043619a6a24ec4a3800b001200347bb8901115e40444958ffd11fe03447f9832d06b20024005800d06c2253c7bb8901115e10444ab88651702404e3dc88f49ffb002c004800d1ffa0f0c47a801b1a6a1ee449d4ffd915e19a40048029004e05540a881eb022d3dde1b088af0052009c7bb89130cd23ff41dd8b0a9eef24bc1a0891f1fe60cb47bb4983862e260a808c82b0cb634b27f9c009001600341b088af00be01741c38ff312360d046ef844310ca2ed433488ff072e318448b500991f2400e3d5801a9fe70e1c457838d12263fc6334883a86c322bc497800d0016002442f8ff306c220e433488ff10b20cb47f889230726400c48d8341189a247a801c82b196e24ac006800b00120d34636834b0de62cac38388f086c322bc42f8ff3105632dc495892f06c21bcc6368f059226261e334883486c3002400588af10be3fcc42c8361069600344c38b2b11e1261e1c3800b00120034457885f1fe621641b08901065a0fe44158cb7125624bc782893b2006261c47a50038ba2003400580090786338c47f4ff3915e217c006800b00123fcc7de89029fe722bc36d892b125e3c1449d85d10d462c52457c92f105601740168029004e00340058009115e1a8c801894f1fe6402441c861d10c221444958ddf120230d4489900f82aa05440de81faa0133fcc49789370012002c0069003129e1bfc45786a3201e24ac00d90090d46003400580091af623fc41b88511bbe30d4480500f8cc624bc004800d001622bc801894f0da223c42ec88ff126e403637f8b0ea017218441b4ff3925e24dc004800b001a400c4a786ff115e20ac7f986d11a5a198c4788cc111fd3fce49b86ff0d46003400580091fe620cc00d9007201332644935007805a009c03090058a823bcc2a24ff3926e24ac2e886ff001a002c0048ff3161e23fa782c02b0eda3c143c05003915e20ac02e800d0016018400488410de234b432f89271a6a24ec800c7b700353ffe3ee801a9ffb017c02e83410776110c6ef4ffb899e132457c4ff3906a052609c81491fe53fe618b88f4915f20ac65b892b0012002c00688af129e24dc35c802d0056006c42287db0fba314a457c8af10c23fc442c48af925e003400580091ff222bc4804ff9926e20ac65b892b0ba21bfc587891300ba00a4013800d001600241dd8c7101ee052c0e88ff90e661a9447848af925e24dc4158cb71256174437f832d161e244c02e800d0016002445788f11ff23fcc4158dff022e070c34d4ff9905607ec0dd8feb0d3522be37f85d1120e00743528e6d105222bc3134ff7901a385a7fac5a50d3d3fce0148027001a002c004814d029619ac1e18c0f981e23d27f8c00b00123fbe219842306953fb641586491a593fae0e081fa9d9f19147674fe98fde1fb40344fe787763f9607483749003019403188009fc712fc2ce85209fc313f427f8ae49fbf10e421d8068967b215c42a843908762cf25f3c85710aa1e040d38be69fbb3454368885910aa10ac216858900d13f6e0b6869e9fb303443014fd7896e14827eac2d507e93f4e1f882d307ed36ce5cd83f505fe36ca0ecc41503b211f27e8c37f1dce114c447498f8bca304c3638f6b0d36263c34f4fcf838207da7e3c2430fde1fb41b98377034601a27e2c9bb0022003c4a94fc1882e1f9c4234f718eca0ccc4144f3b880e0d62796c3b317953c760e181109dcf0dfc17883809d97176c27a862a9d4f032c19a8358971b186c30e81a717193a5602385409beb13847984cbf8022004c01c4b0b83ea0552499c029005a188247dc63f0b522db244ac7071501132e2e9867e853b02d407641b79c5a132c0398a0908b606dc48a8999080e0cc465988471f3a0f441e986af0d821b0c3ed87dd10fe222c7968a02836f24544cc8729053a282c0db89fb12b224544cc8407066232cc4238f9d07a20f4c35181870fc21f74362887f1116221c33d815d113e22e44148211046221dc59f835d096603244998d27023a18b44fe429d922a26643948407066232cc4238f9d07a20f4c3f087dd030e21fc44586c5113e22e433d8829042208c41ab835d074e24ca13ac4f70c4d08963da8a02819f081c118407389960cc4716872904ea01cc112845b019e19a432d864f0cca0a7448883a316a10a7619884071dce22541d1895513be27844ee88fb0e1e1c1c14e48958662101c7738895080e0cc465986af1d4e27843878b0a819f0e2c06741b7880e0cc465988471f3a3a541e987e1030e1b12067ccbf019e32cc6fa84070d5e0cc40db40cf9bea32fc0674df586622d4265fc83510ca3e9c4d24cb58446)) (q (ReplayFast.packedGroup 6 0xe24483801d08aa1be44148bf306fe0df4106867d0996247c25a80ad1cba057a7a5c64b1e953d76038892300c20e247ae807112461154047805d03f60184489832f071200a4013814d1f7303dc1bf4f5d9226003400580091e47195c8224f0585220f1a487c64b121d30ee45b8230811f01c449180090016003461d894f08220184489808f12be194419783890052009c22a837f01ee05340e884789d970ac43ec4e9f860e11b2047c00d001600240308913125e188c334808f078623d403889231876253c605c41108aa0cbc1c4835706fa09cc6054cb78d5e30ba61dc92f10be01847824c2d88a209541be4c0b882211da601c32f0712114c082837e845308a47914bf3881e3a7a13bc30b04a2009c0158277204d24be006800b001224fc0388bf31245247e1c4844b187524361f888f2811f00a4013800902a205540de811680c30024006800b20760cbc0388923071200340058009011e253c0dc806112b506e62088c2c80c301c44918c0308a61144004800b001a023c4a78411181624dc1c48061123e197c497892702020cbc4868907003a3a9c1ab83811d96080c43981b915c613dc7124c0380e2248c004800b001a023c4a784111816376449b4947871211e2047c009001a002c7dc895f011e194c493902d181624dc48f892b01a201c449181df1bb20fe460188590d46251c2dc87389807003400580091066404460188f4811f01c44918c0b126e0024006800b1f72257c48f892b205a3764207840d0036077c65b80f701fa023c39986f30df218f42f588f0811f2434483800d0016007400486a511e217ac31f863d0b521bcc38e808f05ca3d72816c07108aa248a80ec30107ed32de6058937001200340058fb912be247c65b892a9f73302c49b800d001600247dc895b2066335c4784fb9820232de0388923181f077c1c480d10245302e197807112460e246078fb901a20d646078fb901a201c4491902d1815303e197807112460e24006800b0012253c2088cb70cb6303a65bc07112460024005800d129e32dc68dc6a3185d32de038892308220cbc1c4802d00521884607cc2d1255302e006800b00120fe4208894f10be2162585c411065e262a4a5c64f1f9101c6006800b001200ac038901d129637844808c0b129e108c43088590d46303c7dc8b0b11fe30d44af864f1a35303e004800b001a302c4a7901d1296218441a893710c2002c004800d196e257c3298c0e996f218482186ff001a002c00481011e2a256c81988f10bb218a2605c00b0012003480e894b1082302c4ad9007126e01843248663125e23fc08086ff207e32dc2e78628a07f21048038061126e192449786ff0cbe249c351800d00160024499cc990035018602e802d0052018430e89330bca1bb2803c65b16f9303e5c08c0ea003095c6cf4c0b9816002c004800d203a252c81f8913200e40044934b0b8cd22c2a803c66b1616401a81fc00b001200340158071203a252c6f08901207e412447a504b8fba251a824c32f071a0344681503f871a0cbc013800d0016002401583bf0526094400d87dd108a1ae449b8865107e193c620892ea07b09a43cb4f9b882e3e6a81ac46301fa0dfa819c02d00523fb63688d2d8bca187a454c251052501c67f68071001a002c004893f129e002c004800d206a324c48040718012002c0068fed129e40d44809033126e01c4454838d207e257c628895b123f1924487c5e31a5922a6004800b001a3fb44a78861208501c6004800b001a3fb44a7903512022184038838b207901c6004800b001a3fb44a788612066243c4788d15125640d4480891f00e222a406890439912244a820c761105101c60058009001a3fb44a7903510c240cc48f8839077e01c281fc91f2073116c761c337162d22a64308ec3122622a41e08861206a116c19b802700560dfc1be80f704a240e481f8491051a01c281fc86110b21a8c62f4ec390c2002c004800d206a240422d833706b20fe442c86a315fa0cdc1ac840306b63adc006800b001217444af8653124e0cdc4868907003a0df41018ec2a067002c004800d206a240448f845b066e40fc8208d1a96170f045854fb9801a002c004895b0cb63ee27f6c91f1fda410c819891aa08f1b044225043801a002c004903f20864116418893ea08740fc22d8337001a002c0048b7d2083193c334892f162e23fa585c029004e2c2a81fc029004e0e1c1c6838f1226252c3348b0a9fdb247c006800b001224dc81989011e8e23c4659800d0016002435c8fed0bca256a819c361005200340058009005640cc1bb8dcb127d40f65c08916919f0414314441b90fe233c20d503b927e407680e8946a07300a401383c1029540ce1b08029005640ca81bc42307dd40d61b08029005610cc1bc5033876a0dda818c41d07dd40be17d83268fbf1f5c482444d889a1f7a816c00d0016002435186cb11e240ae2e98600831711ec0c58476a05340a423c818d0312317a814c193031e317a813c291122d40961f082b484eb1c3413a502386420c22810c6f51931407e431885886c30034005800900360d8449f901d8f6a302a80bc2b10fa53fb6006800b00121a8c35c8cb712b51dce42288290ee617fa6efc1cd1277071c1f948af8392052a1b0c8af12360024005800d1276377c80b89570866253c1fc83611fda24ac80c89372037) (ReplayFast.packedGroup 6 0x242a6b4c4291ad1419e0d28c1b20cb005c077506385661f5a80bc37706e6068c80b506186820dcc82fc425084e01a282ec34306ee0dcc3c087830346162480bc2e100d1270e4e187810f0636445598343068a1f0480b84d914c1416e15883ef060e1f4a34ac3f50d2a1f5a82cc84510921f842058882a0af0ee41dd8048a0ab05b40d450538cde012429f5051860e11bc0458814a09b178c826504f8be61c740b8869aa09b192430c45e18b16069c03445df8bbe1782825c3411fc9410e485843b10b140fe1328796a07733245a781cb022140ce1a2834316c20d0470b9013897a1e52808c0e301d605e27fac5e51fea30a27f7c9970022004c00788fe9fd30cbc1c4837c9fc716dc35b892e9fbf077435d87329fbb15147f185409f8f02ec0784fbb834603b278dcf0d06fa0dfc12b810113d13c365418e8b145d3a0618a8884967b12a4740400980122cf274dc0091fb939de0048fde9c5f00247dd4cbf801232fa5c1c0091705384e0048fe89b6f00246db4e01801239da6c8c0091f8d2f9e0048be6971b00245c64d4b8012352a6a6c0091e35350e0048d4c980b00246024d4180123a6a5d4c0091751229600488a49a73002471740858012021263ac0091c01020e00480828073002401c40878012021a01dc009007530260048e12807b002401e4b6180123642583c0091a852c160048d408ff700243fd4b01801234e257cc0091811259e004896695ef00245b0495180122c1a034c00900d1245e0048b009217002457b412980122c12048c9510122242c022c0d103be248c48b81291e1a2204022493790561a7c63a86a09267069c0cd83f28fbf002401d803d15f223dc3ef879b11f224cc32f87a3127d24ce0048af9007600f43cd88f911ee1e9448148f18b1213aa3efc0090fbe234449b80090fbe20ac49986190b122be4275861b007a00dc0d188590a860024043801b0b92217c4784af995f21f7a499c0090fbe234442688530dca40423efc01b0fbe23c680b893e8fbf23c43ef895e91e30024415903a8fbf00243ef86db0dc6021c2e4803d006e23c4481865f0a8523c63ef86d111e21b6c4a986f50d4624ca3efc009105600e401e885510b63fbc81988f10fbe217c81f89530c861be44af85d92086240c8098626a087002441580830072234432f861b0c32068c1b384e100d207ec48080ed0856362400388f2a027002401d803d09f2404a3efc009010a216c81290331fde255c4158087127e410c30f87df209315ec2af502585a64092822c2d9065140ce004885510b63fbc4ab80832066411442f8745127e410c60950458012020c42d903310aa3fbc81f504387f20cb4064836712020e841ac503f801220ac041808710da1c9481dc6491c2540ce415869b165640b60cc8176a04f0b4415a4f239e46218449f801b202f002401d803d0f52404e3cd88f8a02336dc4824f2388663c8c42b4fb3834207e27aec19b02f13c8e4828c0d981a24fc3f58f0591ee1ed400d4c5386ea0de41dc8248981b002401d88d115ee10ec00d87f30fd6021401b8c0d0652314c7828373052a0922782c01b1e0a23da629c00900361fac4688af7181a255c47b8c531e0b0ee48094c53801200ec00d87f3010a11c419488d115ee10ec3f588f7006e314c1b4828d2025314e004803b006e0a546fd4c0d801210ec0418085181a24fc1da886110b206840d2849f06ea0d042374c0d8f6a23da493c009124d2be63f58904926f2bdc482492f8dfe1cc2425c411109524ae31585990c51249e4318fb29247089c199835a82470404091491b901e405a48bc40d045a0d7a489c4f9121b176437a8626920f1c7431e481d8a36190a390c7a100350c962ec832486c30c2c23b43258e0e18a2178c5d90dea18a2174c6b918cd09de2e8862a82931a64047c5ad0fa1017617c8328805b1a8c422402b83da1d5a00ec2f1003900a6105820306ad00761748476801b029457c400b903a11f2004c05d00520fe4004800b001a007448d833711e6023c4a788470fb600b4015814918a500a600e891b06c200a4015837882930024005800d003a246c19b88f3011e253c8258846811f0d84014802b00e310a41bc406182020e0a02ed02d00ba007448d8361070e1c8202fc6af109101761be801d123601c44918361005200ac1bc83f904ed009e2e986af0c010076038892308aa2434197808f00c2244c038892300be007422a838900ba00a4013837f01ee052c0e8890703f5017e0388923071200340058009208a01840a48912803b01c44918455065e0e245f4801d037e01844898027005207240a5808900e2017c48b892f0649245e00e81bf00c2244c01380290392053448b814a803b01c4047801d00c2244c02e8029004e00240fd811708da05340a582f90606245e4958917124d24ae038806112260d34013802b0cd63c1248bc061122624ac48b892f878624ba495c02d00563032486c08f00c2244c197807112460e2402e8029004e0dfc07b890d02990b0e2068357058611da487c2650f3924360e881fb037e241e0dd890684ef09dc23b401d80e2248c1c480611226003400580091e460072483c07112460e241b0800d0016002423c891f07f2243200ec07100c2244c0478f5d021a243c495893700120034005805d004e00a40a68feb0c7a17ac47886a50b9e07440d5832f1246))) (q (q (ReplayFast.packedGroup 6 0x2444df882d010201fc03e8c8d21963d5484c84df002e047c4dd8057108a1a8c35486190c3e39c4076869b0c9631f284cd0c913460d2484c50cb812226fc62384df15a143262038846a18f090c862c3b106e5430e33190baa1030d244164c8d9336323484089ce991b266c04889bf169a32344d550c188aa3fa285fc21d04d142f610a8268a1770f0c41d50b9877620ea85bc217049142d6330861aa1670acc3e950ab802a03ca62ac44b18a941fe1db866101d2376a643c11f137601fc03e80810d721aa464389aea0eb005483a507193661744279811f137601fc03e80811366148431384bf097a41c283ac21516013ec62f785ed11a13ad619783809bd30d1c1f74c3188de126a048c091186133fe310861b0bce13aa048c09120ea26aa642c32f0f3131be00b80ec812332144d78091134e2e641df8c6e990b047c4dd8cff13a632146684cff8122269c4308b8118dd334635c88449977198c41d4caf8dfe0c3a643c5e51ce132163ee89ca98e7047c7164091812231be4cd87b91395024604889ca98d70a5c14a82150499267e25e851a8d2b17bc416460f8d722e22048cc6f0eda1a544cf8091132e0f0c32b8b5d215502464cf876d0d2a26bc1c987b7023e26ec13889ab0122194c307499f8eda1a544d7811f137626cc37f85d1190a0f0c83f866b0f6e26aa34ac11f13761a544d585b9133e26cc63589970cc60f0c83f4c6b8dfe2b2e0ef8736933f30ac02d904d0bc6192469384eb096e18fc657883a8d2b30ac22a807f00fa015c040865f16ba3d5441d8389065e0f0c4cb8b171366178c693852981da0eb605c882c823f0eb44e98c6b135e31cc08f89ab0cb214a44e78865169a269c4e589bf0f72266c579860f96ba267a294cc6b135e047c4d586590c1e02740508757010201f465d87270a52143c668452998d626bc08f89ab0cb233fa08fcc87023e0eb4238886918e5047e1d689d3190e1a544d184010c1e31ac4d7865b1396113c75a89b3209a178c69384c5066e2b2c71990b506fe11e407b811f0c7e13cc40f8528959711c403f807d00b2020402d8acb1bd13ad634a89a3190e027430780a118d626bc32d8757075a274c040807d0c461c9c60980c9080201fc19b8fb11d6a3d527d8c47100b2016c6588acb211e265a34acc8718d626bc03f807d01023ec44e786950726265c6588de987123d5234ac09d0c1e028463589af1f62273c32d8757190e01f40408695216626cc39385e51bd220b2859c60f18d626bc7d889cf075a274c643807f00fa020469380c9216631ac4d785e3179d1a561d689d3010201fc03e8c6b135e265c6588f550822015c02c8471088e272c04e860f0142196c3ab8af315e226fc3ed89c7216a188c39385e51826186406480dd09be0d64468832d05661a5285ac08100fe01f463589af132e32c47aa860f1366349c1978d9aa1673d5483bc41118d13ec663983ad190e11c441788689bd30cb48474cdb89be37a2653c8170fa5321e63989a710ca3362639cc6b135e3ec432d89cf0cba321a307cc6b135e1b1c3074c6b98e6329c050809d00fe01f404085d10ba626cc6358e710ca21c443ab4c73994e336c63989a7194e0eb44e9809d013601fc03e80811f6221944e789cb20ee31ac65d8e710d5e18040648155077a1f0c4cd50b1882a42be361884898e731cc854cad3139d31ce04e8ca70cd2026c1d689d30bee30ac05087570de642bc1dd815301ee42a463950af80fe01f40408f5521560f0c856cc0b133542ae04e809b00ae05540a980b501e542a604e8c2b0142329c33487570de60eb44e9847100fe01f4040871108da39c4357805f185e2e2426583f9133e268c0ab8b9a9d030c4474050a784a23fa266dc6690cce336a852c67d108a151c3ed87d099eb1dcc2694ca7932e329c5e489ce994f329c67a899701420274615875b0de631b2850d09f1ea933d66538997075a274c2fb807f00fa015c0408cf50d5e39c464389cf10ca269c4e5846d213e267c85083f90802268c1a083f107de05d40778379042e2344851c5f11059428622a8393108e1f6c3ee89bf171e3b344cd509f87260cbc84740ff81fe1c3c3144b1b8be62c6a67bc23d06f133d61d689d319ee329c2e883ad20f2274a653c3ad13a6028404e807f00fa02044d98c6b194e273c32787570e2239c43578cf5137e42762e9909b8d5e41e683c85fe97d713145f54cf5875a33d44e94ca7939626cc3e089ab0c9a329a84cc34711a1425e2008846a12b20ac2f780ef06f1231e2098476875b231c42f83ad139d423e22a8b16994b157434c48c7918e423c6524ce7856a1f62463cce7118d424e18b847ca12312ec416508f9f6219944d588c719ce26fc83ac7b71395231e46388549977028404e8cbb0ead231e365860e875b272c1d688c7132d32ee3889074918f231c4d990770cce32ea463c651118d0eb643183ad134d002e005873683ab075439942c7858e11da846c6d10c1d23b60ba83f48b7b23b42de508b91d616f2838c6f30dea41c2844c7230c79421e0ba869ea10b362c134508381822c82840c7c3139541fe04e809b00fa41ca83ec5e71e3d41ee128879aa0f313145f58844a0ef188c83ac831013a026c03e83870736265c839c15302aa02d408b50718d3239c2837c0e90c3541b62a18fd70a8941ae3f684dd0fa216ac2615069886e) (ReplayFast.packedGroup 6 0x1b5c73b8db6a087015c8218854a21f06941ba4d4380ae21846a1510d80ae1394792877f0f0637bc2c582df00d1442e3d58a22a2131bfc61951078b4612f42af510580ae155403486cd02ce1a6a881c2371c3944061a48347120143fe3ac875b0c9a171a7dac1c31f6943f60ce81f6a1f71abc42250f982da0fd287bc2ab0fa543d60239072a1e71e8450e48bb917622d218ac413062a11da878c1cd0eb543be08780828b7b072406344cf8d721bfc64085d118ce317c3138845109224bc267818f09fe1f9c2de428b80ae0a2c02450ed8786376a875c45b066e0e12874c1090105439e3dc89f2a1bf38b450740af815e057a86ec7a1143d436e3db8a12a1af194c4cf50d384c60a4a866c64f0c7542b60518870853f083c14f42c5858a2082854d097141d425619b8a0ea11f15f42b0508d8dea1cc2625c389189541c651d8a350f4228da835c6a10d32066c0bb502780c61bc2812cde514453f8651d87dd14693ed605e81769f6328444eb8a0f1eb30e4c7ac4f1d8f4a1e845324f119446287c787c7ab142532fe02b800f197d3c263d38ee38f4228226d2cda514de1abc5464e5f821603cc0aa4e5986160a3a72ac59b0af21722729c4410d421a6470cc19b0b0e1bc26a0c1d11b11345e0fd81fd033a011c0a84d0b8346111a66cc389065e2c5a666c0570022004c007894e994715042a1858109dd31f653087b7156531ee023829698ef011c14a4c73860a01fe02b807e988f1ee450245259046149246fc5d111bd01ce1388072800f0d3400348138726423a408c057032e01a2375c811011a204a373c6e700ca1baa615c5d91cbd2fe673f8e58977300d47f04b4d86623cea0dbc34d036d15362a6906a9113025444449d3977a3c3a4e7c93d1dc506e61cf81b8937f12bc72a49bb896a394a4d7c5ad1c3126ae3228fb4934f0b0478849a385fa3c224cfc5a3133d266e10f9024932f085c8134445817a3c72050c0570022003c00988f8813b015c008800f0026255a04dcbf90123015c007801300222d82040c057177101fe0088d4080fb29ec3bb8a8a80af02848548091137e015c11190e680af020403f807d00ae3d5404889bf088a26ac5a689af065e02841c4809d01360d6c64d80c9132e19ac0a680f718ed047e3ed87810446271a050c08100fe01f402b8f55023e02841c689968143047c1c38445135602846bd89ce823f020403f807d00ae3d5404889bf088a26ac05089cf169a26bc4d3899b0782265c197811f13a631f43ed8c9d0f01047e05089cf134e047c61588611366268c02b8c729367108c42c499b8142273c4d3899b2016274a4cdc445188e26aa08fc091137e11144d580a1139e2d344d789a7077e327c4d985d1010201fc03e80571eaa047c4dd8b8110c235ec4e989970d722bf2050c08100fe01f402b90cc813f139430f40578142273c02b899b00ae0e1c04889bf013e026c63d40a180ae0e1c22289ab193e0282623cc9f19b226ca02dc45b1c710166064837480af02444df84451356016402b805b1062273c5a68ca31a2e13646238d0b193e194c41683bb106a3ec411e8781199a4252685c831139e02866518091137e11144d58b4d135e30ac050809b136641c42a1866b1a15345e04889bf088a26ac5a689af1856028404d85450a7e194c8384ca3888a26ac6518d1699b331f43ed8445135602444df877f19b213944d74d179366345c6bd8d0a9a2f26cc1dd8d0b932e02444df844513562d344d7811f1e2a26ea66cc091137e047c4dd8c7d0d721f6c68b4ccda1a6213c3ff4cb1802a08f45804c378df21cca618c411138f0e2465649378192181a468c4bb0bc613a2222c091137e436c49b84df21ae1114291805900ae271c846885b186e1e04618882d1a16086421e834911a130c62f190dc93970d1c41649c7926e272c4e98445023e21ac4dd89a70b7233344e789c7023e26ec03f807d01021cdc0ef89971962430c8568f54938f047c4dd86ff16ea26ca49bc9c700fa01fc040811f1376436c4e585b9135e435c02d852309d212e44b78e710976006402c87d7056a20b41f6893692df1be43528730888b435c4e390e900fe01640408445102e25bc3e9821f11a20d2415a496fa1b643a402d852309d2020403f8445102e02444df808112de20b2222d0db00b6148c87484e9012226fc66c8781186217a44168c2b088a218442a4c31812226fc615805711a208f486f86491a4e20ec1e080ec888b027c04e807f00fa016402b8c470432091c46883bf0692111461850e9812226fc66c90db013e027403f8059003212e486b90e9138e1f5c15a902506820f9c3c08247077e126a874d09121b5439e86b878092df17944b750e58bc620b2871c6f90d521cc2870c38f06b1437e0408019042a14643cd50dd810217a42f3851911a208543cd50db812226fc86b877ea1b30da441650d7938e434e04889bf0fb61fac86950d5802a03b2869cc7d13a5266e1cc899aa1a3365407750cf99c220b2866cc931ea9432e068838d06b14266200898298fb31f44d7811f19a226ea646c38d1935321e07483b706ed31f663e8c87108931f6646807f00fa020441690cb1eaa426400b8019069602444df882d010201fc03e8c8d21963d5484c84df002e31f41f183e9010201fc03e8f55191a027c04e805715e221144d386a30936187c1de80ec98fb)) (q (ReplayFast.packedGroup 6 0x3f92909c6b90bfd48461dc8fa6a41f0ee41b9520d955e2adc3d38a0ca4172a2c37f8aa4a3f747ec5405209953a1bfc5415207950e1bfc5505205956613e453252039a3e2aa2900ca890dfe2a8a8ffc32305c547f642d8855084621b28fdc6ff153547e635c8a9aa3ef0dcc1bc83b701dd47d65788845148647ce35c8a48a3e310b403445378a6e47be2c084e8a3db453479251eb86823daa8f4c16d03460fd2620c2571881479e573837c8e431c8447b51e5a0be43e28f1c1c903860fda8f0c30308d9477e0e180bd022d47763698d26a3b72adc3578a90994b17c46524fcd84860ec41bd496790c63f344b34071868201c28ecc5e51fea33cc34f51d78da217946a688550fd62e0c0cc81a31fea1a7c679861ea3ab319c2ff85d314f9474e26a853f0af2130a8c1c0692302460a8e8c23521a5473e32c910ca39b20b41a183450079472e0648154a39308dc59a51c38c96470c074861b0b0e2c1c73b91c7847e0dea8e2c64b20dd470e0748f4a9d13056474451c18a1e1e728dfc4410a7d46f630e8def01d946ee3a2873f0c3146e6190828ca36f15dc4f451b581a228a45a68a54a367145401e51b198e61e6a8d7c8dd110d46b628a879ea357171c3af51a98b5a07341838010a34f203c4068cbea34b22dc44351a38aba0ad28d0c5150a2e467e007803ca33b067c0fb519b8026003c008895ea3331f0c5025197834a03ba16bc29505260b5c194519580d2139c30c519180ca06748c85193833e069c8c8c5c70ead463e16b8326a31b197488e861aa31708f41bb51058a16190245dc71522090afe10182ed057e22ea8c4c21d04320a428c3c58b10c2461c250849d03420f0403482d507e60fbc6af81bb06921b2c0bc51878b160b6c034893305ea0c9a8c2c3bf093a127c19181a100d1460e07283748d071abc3415181886210bc034517f9a4e41340d1858900d145f60738068a2f345e434d517b8bca30a48bcc69902da155403442738822007423b8357058609cc45dc25f117608c2006c4550ece003266ec8290ece33728bbc7d922eb25ec4d151738be217cc47c51718c92318a6dac42b1b6945be1cd839513b53f3e3af8fcf0ea945b642b88550dc639da846c6a5211900362088389065e0df41bf8c2f15e20b0c1ac8029032215d4006516b85a60ae28a8c2370f05182622d86089d1b218470046098bc618245458e8d148a425c3ed85cf0bc617947468a450c122a2c5c484010bd2179c4af8201066e29f435a86b3136225c449683d107a620a47b1829902ba221c54288770fae1f4c3b185a722a22a02304c5e31d1a29142f2914d1512182432d865f16b629fc71e8a5903be1cdc2dc8a868c1318242f1914d10762a228b4c3171f213e9e11a83728c13178c7468a45229a2a247d38a1707760ee44f089fd0c1245a47e48a7ea2d33e4418b8a868c130e1c2f1914d1512182432d883310b229fc1fc8f4e9f4f0e1c2f18e8d148a453454483fb1f4e45a432d8b5b1e9e29fa7d3c3fb070e217c5438a7f1f4e3d3c4fe83c313c145a62f1914d106a2a22746c5e3229a2a24746900714fd3a362f185e514fa453454485e90bce257c4158e8d15161aa47a38a17076a45a41b9823d150233ac5434e8d8bc645347468a889d5f1e5c757879a9d1b2184746516987f2178c2f28b5714f945362f1914d150d459e11e8780a29b178c2f485e712be1ed43e18a8113fa08dc8a65165855e00428b1c299044145861c78a16a2bb20ac11c843906f1387e8ae84390876387a8aec82b06f245743088b8310b5457e1fa81c502f1457641580eb06f1456e210841f00d1456642d9157885a45562158068a2a710b45c1514d8bc61f048a64e1f80d22e0c70f5151a0921dfa8a7cb330fa604a4170857f100532461b98c9106f145365d38a58a29708dc5d342c7859a0b1a8a4c3910672094c64a514787d64452834caa30d4a2a5a02bc05720d1178602b85e0a0af015c82b501780ae405a830c05720c1414e02b9052a0bb015c82e492780ae249a004c05700113a6e02b8e9a9cef015c73b4e2f80ae38ba5c1c0571705250e02b89429c27015c7094db780ae36da700c0571c013eae02b8faa9b23015c6c84be780ae2f9a5c6c0571719352e02b8d4a9a9b015c6a64efb80ae3bea68ac0571a29301602b8c049753015c5d448a580ae229269cc0571a71004602b8010801f015c007401380ae004a583c057160d2c1602b8b048ff7015c3fd4af980ae2be24b3c05712cd2bde02b8af692a3015c4a8404980ae0122025c05700952cc602b8b3080d3015c034491780ae245a485c057121504a602b81289ebb0fd41f781c51eb945162ea85d715cd450e02b86d30d9e01a28a0c82b0bce17a41bb8235007144fe074819f03423f94415861aa27b0b74126513b80ae39dc42b913985be0de279ec05700263cf289bc057160e1ffa89ac5890b16187a899c05704862e3c3c18589202d44c622a8a50a25f095c54e512d8bde044282fc05720bd44ae17082df06f544a602b853f0a7619ac024512780ae242c3e9512580ae10b421583df00d225442aa869c9e83015c0098f40a247066c7da5121816a04426dcc1cd1b71447e3cd8795060a09a288ec0570db21b74034511b8d9e1a7a88cc7b913e90ad63eb87d106020ad288bc7a11469226e44d88a0a22b0bfc15a51138f7227fa888c0570daa) (ReplayFast.packedGroup 6 0x1e7a594c42b16514f2e1a382a707ed4f26331906ea78f1c6c38e8012a78b16b440a53c38e261c5400953c194d228343df8aaea4e749cc54f53bf868210741da83ef05ea12729decaa914c64b863df8a06a05b40b497053bb94f2174454453b9942a08ac4fd515590b6136c8aa53ada75a298a9dbc3e310594ed682f83eea66b107c1519334a767115452953b1948a290c9d7cc6d13b54eb653a8ab119022a129d5c395073227da0a4c5f11c8e05249838012a7532a1c53b8c6d13d94e9e5428c6d13d535c61a38d70994f021465353a587ca1f5a9c9c34727254e8e0b983f6a74316a42d6879ea73f0d1c919826700214e761538220a7370d1c9cb539994c6442454f5397810a021c041926ca72b11545265361a6c229da9c5c82b2715424e55c8a4f2126281a9c9c2b307ed4e461a0841d24294e3e22a8a4ea71b0d0411a826324654e2e008826124654e2634983f6a70f05cc38a869ca70b48fc15b5233a46600429c1d063010e4e063e89307102d380e0468e02a6ff04ac24d537d8bca4b8c30d537b810a021c0418720a6f33e2c9715377a12a41c49bac1b7143e27cc4eb8257072e116c1be5373947206dc50f89f312e628429b8c5e525c64764679936f811648a265cd307029232e29b6d21b14e94dae10c882ca003400451153699932298a9b3c00f00220d2a9b2d30b14e54d8e98a8a8aa6c32b0435c8aa0a6174c2c55b535f86f20dcc1dd80eea6bb20ac34f8e471a25498e93b9263068624fa9adc82b25554d66424929f141e30bc5145357a53e4c8c5075355868a24fa9a9ca39157a2a7c5278a071f1a27aa9a8ca2b089e29029a7c65d20dd4d362d4851aa69717ac3888698a6930e3c5105347947606dc5115345817a00e29a1ce2d14652d962f58b64a68328fc51986b914594cfe51b933d889e293299dc1cb03861a7299cc7150d3a06ec3ad533781ce186a0a4c55b02914cd618f82e2811f156c0475333880a1b12998c1991a253bde2f5808b1dee1c7434d532f8ab61c4c34c532d87a206d40b0532b95062c3c4f453299c562a12993ca6f14fe286c5c589e49e6f0f5c79b83d2a64b28bc98a8cb2a6471044514532196a2246298fca2f148a112c786531d94e629ac6198a56a63720ac70e923ea63339fc4dc531795a6290a98aca7f0d7229aa117d1a5045d48de91b8a029c37024470d8b60a6270974988c10317714c3e05a8038a61b112c521400b83be002a97ac71525e94c2e35c8a9ca6130ec41bb52eda5da29c2983c7d106021f5a982c23305191c8600780a100221c82981c26104414c068708a22a5ff2a2c53d8a27171627c297ec23304413bde04488171ded4bee0448816a5f328ec6598a22a5ef1f7486452f58d3a1d5c0dd8176a5e708fc1b952f18f422942977d0c914354bb67d78a76a5d7115451452e9880e0f5a973c63f016a3022972c2a90fad3bde0b381711dee01a2971c69925ba1a7a77bcef701054b869148378a12b0cbc84a52dfa3b2078496ec1c724514b6e22d8a3ea5ab4b5451a52d9947e113c52a52d79472113c52752d58896292a7d8cfb114354b4e1da8374a5a31c4c2d752cf86920d1c48252cd871e2872965c2ab0fad4b262369295839a4a52963c82d06920d1c60452c595164b0e5138c8513e14a261a09288a58348bc15587d30fae156c40b52bf8fae0fac35052bd839232fa95dc9510856353295cc6870fa216b440b52b786e60dec1a280eea56b20b45b5834501052be64308af8a567295c5378c9914ed4ac63668068a55f1c6c00852ad94f6174454552ab86860d1460452a999662882953c1a5034e0de2949c08b25254a96517810113b14a8e8c08fcca54328b40db8a14a53f101c2008a1087570eac6fc8a528f632adc56187b114194a7651a929b9712292a94cca9f0dfe2a1294bca3f14aa2adc4b98a0ca4870044921528da4624a3294ac08b038a33cc3505293811a11ba948c8611dd5340673b8d00a51f34dc424475d8eba121441c528d908a2af2945cdad085610b41ee80690af61f5a944d05f06f14a1e5048a511816288a581c5f31606003a942c1c5010617cc34d52838736279a940c3070fa149fe26f91d902ea241293ecb1b249649ee58d92530d31421e2f9908684e700a413952799562201c55c5277a30232ae1a28caaa4eb2124939c6b914e949c6321863b0cae1112937c5cd0b5d49b640a8090a4d715ec25c84e8a4d31ea45605267947a06dc5125265865e2882786cf0d13f9498e8c08378a4c328f4512833107a5497e51f81b7144d497651781b7142d496e00f8910a4b317c42f98904a4af0cc41fd83d2a4ab28840db8a38a4a733cc25c8086a4a328ec79d8a22a49f12dc28c524d876e0dd2925c5f112094926564838914a5491e34c92458be217cc0435243801e2412914c0b72451490605e84452452055291fc5f10be6021291ecdf7108d110e0328067088548ee5258411143940065598a0913da400454352398c66146291bc317149548d61a3830324670ab411052319bee2af2917c30705fe1f4a916c1cd038a1a72915ce2d20e148a60cb8176a44f38b451f4bc786622f1a912c15102a606740795223953a28dc52691b7143d488651d8a5114462a842bb89eca43f29dc2e88a86a25f44bc500521d9c5a28e290dc5d11509486657b885aa42f28bc2e88a2ca3f347e453852158766))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b34079553383ea19a40a990730392127aa98c21500754a6e8fc929aaa5317aca94863caa5f005c088552d88b628b2a95c64f0bd62eb4a94c63b133e448aa93ca690f662832a92ca570f6627eaa57c7f5295d548e1c58a24a2471a6489186a0aa43090417152e592a21a2c3f992e4aa3f040c1bf551d8d162c34687551b8fee08ec3c2551992a221341228784aa2f290c5088c9b13b554562d38560aa2734b4a078b8317272e4c42d5511aa1628e2a87cab32a1b29444b98a08aa172ac45278973140d54265428b1713d5541e54f81df13d554161ca8a4eaa07353c42d45578116005c2ab81770d412d666d6869b05cf0b740cc8068835b11dc23c82e7035a2d62a80ca1d0ec2287aa7fca5107f6288aa7ec5ab0b4e130c04354f99c261f2436694f8a9f74ac445d8698a9f3059c34e54f78ece134aa7acca5204e50caa79c2d115f553c69928a16a86715746529433234539d61208e74a9df156c4bd54eda0e653ae0df81c902a54a76a75929c9f6b1a6c3ab8fb503e21112a75c84510923f843ee840114a153a6a6988449fff003c0088fff11ed539e1d8823506f553965598aa726ca33aaa71d21f1cc92c362aa8b0ca9c30c8c24d54df80ca162c63254dd94f62a2c61a8a2687ab17cc1ea54db8afa1a82a6cca2d27ba38e21d7c401212e0f443ed83aea91f1774a4754d78022004c47b54d1a9a2297aa6ac0170ac1534e9398abca99b29545528a8b299a27c2a68caa714e2320454054cf946e28bc5159217186553360ef8122a8cf0ef4251541fa53e211a0a4c55d0291503e031940e86cb0d946454bf994d2507ca33497f8be225fa085c10b0071078e5fc8c70835f06bc0f154cb8da2179442c8855085239dc2c4857f29934b8c69654c792161b5ca62c12910b1530e2e88e60a983186ca3d94bf9ed64762a5ec86d10a952ee72a85c90b421f42a5cc2ab11d952de36a915710ad52d64a8884d06461272a59c2fd043609baa58c457063552be36a8854a16b179485a54ad8aaa455aa55c0e7182552a6485885a863b1fcc049831d224e1f5c2d38816a94f10cc1b9837b068610cc42d87f112161fcc6b680df25c615747914d6d82da35b48f252b7876210cc36889510dae08fc95b54a58a9e154429054a38cce0edc07281f11bb54936926885aa9430d042148bc5249b4934072890aa93f032489d5111a222410aa4ec7a11541526e13091b8a93324241465497873627b2a4ac2b304414aae0ce819f06e9358e6b192aaa9271e8453b54918f422a1aa47c25b10e141be330906ea91b092410b9460a73b0d1c9ce548b868e0fd2a44c2ff07e1319634c8c650d39490e9e192429f8b004c7e25487a2b61194250548592a21a1c965548394660cc450d548194b21bfc52e547f89f23892a3ed15b289d1f9635e87e5108951ee2f286188fcf109411f834106e510263f38409108d51e642290c9268151de7e08882a34700648d15475871e286aa39c5cf0d3551c611982a905c551be1de81f5094951b62ae897aa8d728dca34cb891499519e5158b89148151960b692b1284a067c3ad54638aaa418aa04c95b0d72254a2dec349281216f40075461a3ca15543eb510fa21e01a28f2c34123ca01a2a2fc68b259551761d48f4ea8b70cbc41454598bd605d41a49409170e0fdc38e82b1001d34e61a38d38a8af418c6b8855522b50f561a49408853f0f5414f83d2a2f7450c8bd540d8aba5032a2ac095012e11ea7a0c00f1e8147c6a278db523e1514e73b885aa8a3417c1a0944f87e20fbc0b6944aa89b1f9c2098846a8970aac03454498d92163285bc95122f1231e2aa858c86270c4c46350af883242ba312c2d1216d16662cc862509621402a23c1bb032a07daa22c5070079510e2aa9218a883038c696543fa87e09144a88daca87f0b743f5823d1cee155415a543d92a2216aa1dc39b13ad50e604587151a4150de36186c1110550d62ae9415194a50ce350819b1c2550c6072837a9f0750848a18f82a85f0e3c509542d8be633ba8b9d17319de23e2a07c5e501d6503aa15c40706620f42a14ca39080e2882a13c45514a950968bc869d10561f341fa5423883e0b541f75421a28630a2a0fca6914ae1ae452e541d87d2155c35052bba5762152476c34911d9506e5e2824512a150662f89414a82f17cc49f54158aba130c3e885ab2701504e83182b30442156c3e99411860a205aa07d1430c3d4fd61a0817527ea2c6aa06c5070985502e2f8869b0d3205b42a88068a81305d458d8fd307e21a848a192b1034e15f43784aeb95d6021aa03c41f1b164e72a02c755092a1d5a9f5c97727d6091a8c1c3b323053cf60078f3ca80717c42f98082a80320ac1fb53ff92661bc2958c6c925614ff60098cbf10394fee20b8848a7f3186430f80e90ce54fde2ab8012a04f019c81353f58d4215f482f93f397360fd49f8c2ff056d4fbe16e8446a7db17ac3508175054e0a8c01e851127d14fae16e83f2a7d317c400981730d414f9e529841114494f96415868d1fa54f8e53785b914ad4f8682f834126bd4f7e9ed8abca7bb095c4fd53db944230bc52753b5a5120d0416893b4a7b300f401c8640a7971a849e58fd30692494a9ebc2d30fad39ee73d8a6ea7ab456c1f953d394c62ac46408a74a7a328ac5168c81146d30164308c04a79f28ac4fc8a6112e629029e6c30105fa) (ReplayFast.packedGroup 6 0x4dce3348be2a66703445c58cc706bd42b64c589ea823f2f3414f909526e6047c48e89a1146e258490b8a292bae283a08fc677253e047c5268a51148624844d28a451422174422d8f3b90921b0c3608f9b2b6a432208fd29f215a3cec50b811f212d42b694f909514e6287cad581b7071227a4a718669078603dc4e38359044603243c0814f03e2384a79dd0950e5219dc99985d11e76288c48c895d133a25cc84b8b8913e61f6c3f087e30d461b0c4148781194a220c3b38769046e42b44804f3b8cee1ca499985d1212a3cecaf04eb997121a8c75c55e1836e5774aefc91112aa2654aebc00d10514cce94f8929135a285453b88490712425c2ba87e326654dce5279373179a2a14aeb95dd8cd242eaaedd26b18913c3684a8a6b145e291450b929f0896262c1c489e10cd23fcc78655d9ab2e0e4c4eb55d7a8d6572e507909f13b151ae62689ea979b2f34a3595cb1582574e7c68ab6ab972a2c52a8a3f189a56ec4f8553f87f656a2a35cbcd144e2adc52a958f10762b0451f8a8b089633644f8866b1f1b1eac5344bcda8d63e345e68a2d146628bc51586ff19012f36ae5886b179a3184a9f4bcd9f1a574c5378a6b14ae44242e78bccabab49ac3bf4f3b81a20e7c79d55d38c1e574aae5d5cb1f1a571c52e87ab1541574e52895d18f562902ae7c23d166957361219133171e2cd441587ef2865572e7c68da2ab9349acad7d307132e1f5a6d1cda314ad55ee1e188369f1b0a7cabd95c91f1a4d0490b90789f1b55ecadd829f2af657244358837077256bc7c685d120f15726add8fff145955eeabd8e2d10d6378cadf95c1212a570cae3c6b926b155ee9a09358979b29bcabd86a317995716a4195c3a53e29244c58a1aab83279430789daab7f29bc5218a152b7b3df44ef55bb877635eaadcc7ad13e956de54282e9264d56be35c953ea9f706840e75493871627daa34ca49189a27929bbc3c31af53ffe9868a4313be0e4c63e4ef799b2283a63eca6f14863d4c4ef429faafa51a463e8b7f28d231f42f5907126ee24e455589bd14e2292c20092d51712425c35186c30d821f6c6fb87e3194a4cbca7d888b1dee3ffc34d88c905ca055c14f5377ab5e31f42f594690c9e18f407b94930f4229449bb89ed29c6554685c8a22a9c70cdc6255377ab56288c5ae87a7141131f6a3494e318fa2a9c51a937714be1eac555537795562194332883f076a0efcaa84c7dab6e51a4a71937718f934ae43286691a5556de78e946929c64dde4328665107e0ed41df83c126ed538e97694e3150217445538a351496100455589bd127219dc96a909717121f843f186c32b6b21fc44588ad119256ce19b8d5110520f447a289a704ba43aaa71d4e320e156c61e18c00a9c7538cad7cab3149a56b63ee9096ab571004ad4c3311315313619b83931899569e332883aab4b1744ad1d0951051568627985b10a75567e4fa87bf145522a611188a8ab2f0e241c689da91df3d8c477558f94aa2a9451f8f7d13e20f0c94b557d955e565c55b55538f56297a879d0f3144555369b68828a8d35534acd84432b365274a348a3f14aa4b64abe95532b1e289aabec3b9241951a6acd949d222e51a4aa983c32ad21e84ab25469870e0ee4a34957caa9b5534a4e559d90d620daa4eca9b293a2a72acdc3b5077e48aaaa6d54d29cb539455b554daa9a566655795978f422b02ac9d4c315155536aa69592ab2b0cc41c68f3aab27445cac886b925f3379c97c554daa9a564c51f8a7b155e2a2c3b09536aa9b20ec329954d2aaa17ac5b590272a8e468c677937aab27102c88b5591a92629c2a35d36528d5563e2bb83c313e15636aaa869b0ca6111431e54698d722e2452587a713ed110e9b2946885cf56241ba837708860b9aac5c2dd00d12f3634d81570d72290c98683371799562605b819701dd561e32b90baab0b1e945345583944e2e245084ef994823be44ed5581951655fe61a89f0aafb4c34a6c557b94f655e65c48a42a8d328dca348ab6aaef1ecc5015575909229eaab9ca2f14fe29142bb89e0aae3287c50e87a5142554e6a9c8ab2a1cf439c50e556f8332067c690869d0b361d6aab6cd4d295e39da603cc5d0d96301c57b8b2d0b0a4ce463251b7943e2a748db8a4caad70fec59b5569a2624882ab3c4a5252606fc0405565949628d450e8a9b1efa279aab1ce2d146d558642f86cb18ba215473b857f0b0a4ce4a6f555f980a21841da8c0708662ebc4a88bbf2ab30b7c895955906e5557651a87a713e9556e54d87a71401556605c80eeaaaf08d45805375a12a4dd450755558bd61a6c34c899f24e1554e9a39551222d54e6a9c8aaaaaa31e84aa7c1b71439553678e8aa8aa9719a40a78751107105de350897b018605dc97dc08b25f5552651f8aa513e2295451392d90aed5376a6e89f0aa8f162c4015545893621aaaa1c5e50d8e196c30c554189f21744621553f940225cc524553da53628b2a1ac5eb2a5250d495a882d0cae4734613864299630d0c658553b87763fc2a9cc7a514c953ee03280670aaa1b24a7d8c64a9c71d843d094e2a9af003ca6b55378ba2399294dc9fb12e6290a88bd1171475102e20595372535102e238953712722aac5388a9b23f247ec54085d1108a21243f1840b161e078aa9bd49129261e844a289c9099e2a827c6ca7f13fa29147c689e0aa6b)) (q (ReplayFast.packedGroup 6 0x217cac6845b1572312c2e8950b26ee4e62625d09514862854a4f87ab1896247c52b80f71a815636704958d2b1d435e31e90d70c85563e51c95f91c12047c603885f10c2116cafd9601148a29fc4f089012b1e45a41fc89fd04860ee4aff5601823e301c42f88612ade27ac62681010eee29226e0c84f1b8239daaffc37306f620acac4869aabfb286c78a89d6abf7487c54389ed240e2c3aafcce092bf256362f5958cabf3047c603920310c228e4ab795edaa6e2a12ac7ca4514fe27841c98f4eaadf29ac5218c4d13bd45ae2bf87fc9c13047c6038951109a38248b583bb17ae558c51c920314ea559ca9b8a82aacf0eec55c8d7b2aa71e84aa9516b9c12301c08f884d12a245acab1c2450f0155362d18542a2d73824603811f0d46217c430916b1472116c55c8ab1153e293c4f5946983be45a439c85b90f42280c52f865316b945ae351885f10c228e48b58a75150a4aa6a3485d10dfe2c3c954516b954229444f6920718f13b462278ed11201382608f8951180e213442f8e0922d636f490e549f948628541c494d8a2d748741e18bd720a7480c84a954c9c13301c08f884d12a22184704878104825442704c11f180e217c4309562980f047c70486cb2ac2317442a82e1180e34ecab7843c9c13047c70488551a96216441585eb106e414c57c94af2ada2e0c0cc8d21011a49148b5949f07864872a4fd095070e0f14a95823708b62fa41105053823e352c41a883710aa216417085f10bd6353c3fe8b2d0b121614632808b0a42527c69d83bb0772414aa4fc3c1077e414a704c11f0daa1b5c7048b8317cd38267048bbf2af64872704c11f12a21b54351956718c23824a4f5573949625cc501549f94ea480c54285d110521804196949eaacf047cab1925512a2301416d82df0daa2bdc1df94b52ace0a3aab1d565147255a422d87a1244554ae5198a2f242e57b2954c9e91b071e844f34901aae6285a221c5f10d410a7e6c18a6a823f047c2f584430c9e0a7c480952a9f6b56e451d429f823e17ac221864f0c7a03dc14f8b7f219a4aa4a95882d017e0d2c10c87830f0214ac3f792b11f694aa684a8a39149e312c5104443a552110ca7ac3b5077e1e66ab193471c5a56e2221d2a9023e17ac3cc8443106654a4480cd631059110e3cc811f106a194c95483b92b8a110a3ccd2a9023e57e440e8799106654a240ed58f144d1e6608f829f106a195cafc92a9070e17ac3cc94f5105a2cd440e8223043223cc59f89008f331e6453a55f9823e57de329943590d620d26bac77f1aea130a954d2a92bee2ac2954c11f053e4aa464f85eb29ea555460d9434abef047c14f959d255220ec32b8c9f009655d4ae2d5c52beb1ecc3d58a08ab8b29943d689f8aaeb2da4121829705260c8413752a9ab8a2af4ae29575153e4aa451c55c5823e0a7c64f85eb29ea20b459a8219069620762f580c3017e2e1c40e52a98d724aa2abac11f193e28b450a84072aaa1a8caba4799ab8e28ccae289e483c729440dc89ec823f047c3cc81e32be721945b955f18afe1dfa0f1c799023e0ed40f18ab714f62a2c90585d1186629a453d85d1161e35ec4f855e98f5a28320f1c29f0f32078c5419363150e575e42287db171e1eb44fe41e3853e047c3cc905d076a57ac0f18a330dfe4f466bd93d083c70a7c08f879920ba575c14f811f0f320ed482e95e92bd6046423881e31af657be3d58a5ca0bb0ed482e548f9b4229aa82ed48f14d5313e2ee8c4e96d308f482e41e39f3a1ae437f8b691f3e078aaf5c5d12bd628ccaf6d00d13b157ae2e895eb24124caaaf5c3370ba220a4a8689e508b60404315878f070957a6a868aa0a91f28b45398929135a29bc53b952d0dfe0cdc7d1948f2bcf1eac6bd8a56abcb1eb44fd548f92da24a44ef8e2502022c3c27e948f0709578e2c3877e96074d946594799823e2c0c695879919a728fc5458a2713e20e3481c47999a5642543cc8a6b145e285c4f0840721951e664328799146e28ec3d58a2b0cca20fc5dcc3bf2b711e6669595930ba21e6450f89d726ea2eac3328cd314251e666959593212a19dc5dc85d108b61e644f4899512223ceaac9ca15244f54b4876cc8513bd2ee64f6845b0f312c0e84a811f053e1db48768a3f156e25344c889d114f62a945458a270ba2482c913959325b630cc1df87691cda2af453486a3190a01f431389f101ee04140818bb90cd6011c6c482e5244a07a458150ed853e43b45168a332bc3543451750eda1da4d8c6598a16a1db0a7c8768a732baf543454e50ed853e19dc87685d12a1a24d44dc8aa114363cee22d84071e7554362e894738d7241e2876c677125226b45378a1514ee54b420395750d461afc8648fa31aa2229c460815728e656ca5e6c66b21d9047e5e6811f147e2adc5458a552a1a5736626897313e22834a8fc66916b9543608f8a8b14aa28fc51383fb066229ec2e88ab71322112c1c4951f00e620a464b82c310dd3ae63348ff2823f0a7c5e6811f1d7228dc51d8a392b9a56e275cc29f179a047c75c8a4d14a2293cae687ad13ed3ae614f8bcd023e56acae68eb915663fe684c8a049d733ae41c38ff11bf13ae619b8eb90be617c422d8401212e1f6c3c0950d08ee08f47fc4eb988b6100475c55cd87725734adac66516b956ae84b87db171e542aaa0ca4d148629144ed95411481) (ReplayFast.packedGroup 6 0x5636ac68aaaaa7f0d34ab295f9149e54fc4f555c1869a38b441196230de65704b0d8ebd1046587c8848a68ab8320941a696112b82587cae15623945a29ac5378e2d2b7e586c8848a56ac432be46a19202ac3f0d34ae3561d98da27c2625cc4b29e32a0c53985d11cc228da625c33d069a312cb0e8a8729e22a2c57c8c10ac3b1bccb0e961f2c420f049e8562198da2762b0fd4c32c3b0d3453b87ab14ae4a84913d61b244d583e00780132c1d312e19e86f3189628bc90b93119452268448e8ed1865e11541c48c0306fa0dfc313825d04b64c42625c33d18960d347168ed12c36530c52c87ab150d586e33580471c6a1c940e581c11b113b461a68ed0ac331e8452556179cc655ecae25615801e004c0088902ac271fac5f3561194aa54fc4f84c4b869a290c53b844f189656fab07c01112b539f61c489c706b2089c73e5585ab0a2abab06c7a7140d582e00b8019069556ce2c285c8a82f21049b18b8914890cf602c8ab5067a505cad98abf147a19dc3b08aad12862b0c5448a790ba227344a48f3aac131eac53356018646090463d4f0381a22e2c781835ca82f0cf402c8ab5069a580436595b30ec22ab455d85fd1b5a329469d926716b208dca0b56078cce07ac3ac560180b256cc561960114a558162718068ac071b34709560180b22ad451e8a79131a27344a48abf21621da43b387612c021f8c84b560187f60cc461795ff8d825766441888710e222dc066835906ba0e74118433d80b229e451e8ab5069a56cc3b08aad15760cf460388410fd617f4a898e2d0efe138c12089512431301e6038aa2ab670164aadca792a3228f2aa9c0d30d761802a8cd4c315110cf602c8a3d069a0cf2a89cac321162ab2a5ac45b2b6541667ce9058a5171fac945539baa32544a8e1c34927354646368919090a7214c6cb517f876e470a341c5d30d0530862f0917e914b475c452496790c6259c6108af6a3cf0dfc082810323cd01161cf80449a03455c6804d6d9ada01a22dec1750b794bd69c392f4801b00cc0064525806a1492a32c06328c9270e12189c289ff196c7e444c789fe131aa03c5e129694fce1a093f2a5bf0d1ca035241838649028c8d2df26611c860098720a29f0acc8a75187834a4642429c853230d44ee033913a9b670d046d94073869a01caa7cc71529f15466a8c956ca77f11949df4aeba48a2baa9dac06727694dc630b9370a50b07349425233868e48caa94c0192391470e2f191c2a957006488f4d639056358aa3dc65d295550362f8940ca5d30cc49745211868648428bfc2e122fd44de2c59136a237179488d494390c6250aa34c4712bb14cc6368947aa4930d3492452398b5248e28c5c3432315419e30b90669f57218c7d5510187c64cc2824c3412201361625c90488bc30b842f04c7b877a31ea448c095012e11f219ec89100b22894529833d1b0a492451253178e023bfe0eb87329b0b0fec1988ac50fd636143c0489180b2224451b8a3d0f5228ea448c0591dfe224498b8acf1d0a45ce9348ab69dff29e45518a25180f3a1456148f39292263455a8a7915462a245128a532402174419883fb089e20a43bb87670ed249847ef8f451e42397219ec05915750a2e564883082ef029c79b411f9ffe29ea02cc11f180e554c19e85eb051644447048b6b1dfe54a441995550d462144426817722e628b45158a3511e613341a28058a2e7047c6038d432aa60a2c704833d0bd62dac8888eff2a5220ccaaa895110a221340bb95ff28d2116c8b95469953a556c4a9823f068a0dca8b9d5550d4654a432b946922e5016602c8606a8d31e84525946913cd57fe08f8c072aa60cf41458e091dfe54e2891cf1d15653bfe2f586530c7a20ec89190571caa11042a2428b823e301caa9833d1a860a2ca94908b0cae5594ab48eff26a31edc51541778bd632942ae91a31a321b5c0bb51b7a6a229745208a130aee277277fc11f180e350caa9833d051654a432b95692116559422d87a1236d0a2e2f595531a86194c31e863b107620d489185071caa57fc2208eff026e0f14222828b0d362544428884d28e24f6405f8d18abff1fac3c08d19017e08641a555539a86217c365956118ba215469d890b0332067c41a869d0eb61994829c55b0b8d0cf608f8c07067a422c82995ff023e301c19e908b2aa6414e8298ab2abff2984ae4c7b7154d56366088f1d14e247ec954cc8114bd422e3f587998efe57243c0433d8f3256ec08f8c070f3238242918d43067a0cfca9544fd94e62a0c90485d126550cfeab792a918210cf65508a3b128a26245598a77243e2a1c52889ed240e2aac3b081df1052392c313833d067e1cdc69e84fd10e6422a3ccc11f180e5634afc93770f3157e63f5877f098a57e45168a2f13b22e2c50755f98fd61dfc3c08223098a350cadf845b120257f45c589db2bcf0fec4e3558dab1a4ddc915558d823e301c6a1958d2ac93b461988ed129862912ac6d0952a56116cadf89010ba220a43b092229c131faca1f8780980f047c603885f2b1a38245eb949f87860eec90e50539542487c543910914c93826558958d20a656eca4f90531c12579c12195c4abcf563c34c926b0f05563e2f88b34aacf0eecaf3549fab1a559c829ca39180e047c430905308b61db4a4f8a4d143e0fec0398fe9138e381e15f8e06a93f2a14603811f10c2))) (q (q (ReplayFast.packedGroup 6 0x3824a868ac297d70cfc51e8a892a6e29e24a1c2430f062da489984d926a9183e1218b6908170a5c14982f704dd0cfe19e833f0c1e208c412962108162a745398a8326162adc3b982e919a22fac553440b867e0cf44a183b50c1e588441180590de61d84701840b15162abc55e8e051d0e2da46df89af23021c940e681c1093637ac587961b13e1102e19e833f0c1e250c3b0840b145e28b4519950d1469102e02c8e052c42380c2058c1126c62a1442287db0fa6265c3c04c11a0ba0164379950d19022974add95ea9287183cb108823142a286ca809473144d183e60880590de6183c1da955f128628bc5168a3f27a257ac88b4943aabe01643798943151629ec5528ac10ba244245348b0f13e2586caf44943aabe250c54393632922575c5404943aa6e4172477d5372b21183e50b95a514290cfe02c86f3067a19dc4778823067e260454e8a73127a27045418a37149a287c55987770c4e3f8c7ef84b30206128c5538d07140a45244c1887707fa221a251c765202a21dc44188ab07fa3d146a8433f91de208c19e8761067e283c5168a351472382451f934120f10cfe47787611046016419e894309460cfc7048d072a150cfe5408aab1536442452f833f2ae5128e02c8e050ec21bcc2518e4f1c1a183c524950d14a9183e435882508b6183c54f83af1549183e22d88251046183c4a689d113223a1c2638c6d19ba27c41c3883c9287016450a89431c5a5404510908b2c3657e2727d417151538365578a4b0c1e2a6a477c8ef182329cc5419537146d23be4778a2f242e01643798a3b161e533c4ec961b2b7123be19e88ef142e2914543897313fa341c60848efaa6e23ba683c3b900b2380c1218b6904de0a3c19482db171d0cfeb0d833e98832c3c4f34c0791320352581cc4d13e1250e50d8a270d72560a479d09723e62112477c33d142a29dcab3956e894729ec53b8d071ffe4a6c3358b5c867b19dc2468a79151225244e68ab5147a1744251833d2a321d84556894315863cec55f433d891a0cf42518a3d066229e454485d1156a294c1fd8e610ec21d9c3b48aad157623bc42086cb0fd6544c0a488551c1a1d143a481b70a86011c78189ee91df294c22783fb066226344e689491586425c5c485750d863d8caec44a3891a28f455a8a79067a23bc3b08aad1576128c7018c070fd6023c9c092b9288523be246955a8947123451e834d0cee23ca246c33d0de62c0c2468825094628bc51b8a2d0ec21d9c3b488ef10ca32045158665179a34ac41f89f513b20e1c62048ef946a28e46258a3f145a268448e8961145223bc51d4c4b8d96217c3f5885491df104457890b1185e3e6c2ba95d889471c4c37988ef18962a0c53986f30945312eb10834d1c9e312c87a92a9080e34ac9d388470fb657549c050f58ec2208c87a8a809897219433281b7179b0efc41f48ef904a1c4c379834d11de1b2c42f8c5d10aa0fe41708d3b087a067c5e68a73149a06dc4c589e90cd2378c8d54bcd90be20944118761179a312c2e3875f0cd24c4496a87eb1e194b563b0882321eb30cc52f4c4b90be312c3f581b71bc64e9a625c1b71bc6312a5e6ca750fd629c2477c8250e261c54394867711de2f3449e89c10142293455b82e5267e2e2484b86c10d863d8ca158de7911623244d34bcd8cee1bcc39488ef10461c4c3b08bcd1bce43d4954ca8b190229a287ac34d283e1f6c3bf926b27022a14786cc3314c5379e9548a80979b1d8433b86f30e5223bc1a6843f104a208c38987150cca06dc5e6874b0e7e1d246f38f0d14aa0fec4c589f1078643d2786c34d080e507c3ed877f0f02138c7eb84d90446090411b854306ba01a401b80c902d606a26f3c7690ece1d84412834d155e4b5452589bd12fa24e45558de7080e42bc7b195fe979b19941a6883f1bc60e1c5e693251e1a2a2a992d61d080e4cccaef89da979b2abc2038c4a8baf1d2c839400d801a3252246c48d29e1128e6958c6d13d112362469217069a568a246c33d16061c4c37984a30d96217c42a8859179a350c57b858514ea175c332875f091a20fa5e6c85f0d96215442c82e107f20d3469d843d033e068c5e692270b8e1d7c33494c326230cc4522898b13c1489e42f8fbc9d7b0f1441f4bcd948629dc7c389fb1a0e2f34ab745d7950a320453144a3867a2c0c1a687150e26175c72788651a5606dc1df883f0e8e199402594c323360c8425180810529393e5358d2b2b25175e19887290cee23bca6189b1125a25c45228a8b1712113c1fd86c10d8620a42eb85d50bf63d8c1e8835d110e081443b4c4b9496262c4f348ef8662290c4d6892914f60fec5c4844f212e15d44774b03867a1bcc33b8c4b104620947278981153a29cc49e8a83146e2c0cb108a4d07f64cfc7ef87770c4e0f4c1e884b31e423d141088e5c9607393c51b8b03156d393e41286f30ec24c44b108e4f12c228bc48e8a2d14664d047364e4f9c9e4c945454e4f90461d841a68e2d244e1da43b388250de6393cb0d94d11d0e543475e4e8790463a1a727d3991c9e57ac5524e4f869a3a144a6899113e230cc73686b725fe1ddc26980fb1c9d489e3798a6b244e4c729cccaaf23f232ca988c8230de64e649888a2ea733380c3b08e052732505c5408a8515161fac2fe89970fa54e661a68e2d1046588c3b095c12a7e586cac6908b2731) (ReplayFast.packedGroup 6 0x47cc1ee8b0d10d60acc11a8239291a4794aa3857f1666381434e81731d3e35c41b58836961b0acc00a8341085235a490883f502da242c9af92c129190f76417833f00520d04a4883dd165e0dcc1bc83bb2b120fd45cd82ab056211b470a808b01064a1440b80df161a01a2597d05f084a155470a937b0be605d459786a1011e4e021eec82f067e0d041ee82490c4a0b7c16e92c107dd0f76417833f06820ee411f8e1526f617cc0ba8b2f28c20f740478725270236e42aa905e965f200caa38b2e87bb05d42f9834122f20f5435083dd0aaa443a70ac55d0be24ae440195470b1232947238e150e494ae62f8855d1972505498392b91ca552461a08429292201c41b983bb2b1220b48518b950be648fca50c08308d952461a0949104920b7c9608db4a92310a41a083b9047e0dd44a894a1178a56243f88d6d172a17c491f928508d9496692c823d28354fd603293f4a8371e043c1858927c24fd603187fe9c230d0411e949486db0d049fa81751c224fcc1b680c6a577417c034816d27e547ce8f9882f067e00a46078a7510d64aec6309491149211546fc941aa923174495d86ff26514aee43583bb107a2a7c37f93d2a3e700a4417833f0682303c8f992baa83744bc03089e4a5930eec96454178fda1554983938119724ae42a686a102ea4e0aa04c3b922654b261a0905f20c20dd412280e500d14aee41690a30b9e17cc4ad894f281241e28f9c341047a0acca0987ef1a7b1fb48f24c0f868255b42148475181e213436b895128364d7c2f9817511da2e5415192c90f0d303e2148bc517061fd43fb816d23ca2e546d982ad08da07340458d2088eb1faca0d8780805300a450b8a4508ea2a2c9b18c2e88eb00a4607882f067e2a143f584752576214440fc95105564b2c960878d8d1e0fca23ac7eb1b5a05248f991568053303c40f878d143e2a74526882f067e00a423a943d156d11d640292790fd61f443e985550556505a014ca9d00522adc9b28c2e80532acc37f8fdf1382260449e85d108aa0cbc1c48c031fd20dfc3138fe30586040c443802904b20c4443b94430952319a014c9c1127a221c3138981139e0c6c27d8d3d0e6221dca218475005151ce59e83338666399aa21c6a308ee11ec1fc872f17b6216aa1ec6b9185d505e8ab943ca7a33f4c15b539993e61eb45115375878a20da9aad5e915814036228831108f51e3640f878d201a27dc3d68a50a01b40343d58a50a01b29049bb8ed19492174480689da8f1b207c2e88c0f1da21e3450d86ff0eee30cc31380f7142613cc3d689f326ea57f23c6c81f0ba21e349aa876728b54dd61e180470cd6362474a85431a2e138c04585c8a6e730942e4478d903e174419783890dfe32543c68626a6ab26e449a85d1098e479a768ca23103e17445c88ed0a66705b41fb532598f2275a006c32f07120034a2d4ed19392481c7685313842a09ba40fca77148629bc53987ad13f61eac52b86ff142a25b4494847d26ee277a23ec39f03be1cdc40f847d08f61034207845929614c464fd839d27ba4c2e1978c94a5e352bc8ab4c0f9e064bb46078a4b23f62a042e889bd12723b445534c0f981e4b569788a4c83b71aec0ed8732981f303c94dd491150547ce2aa9463210e257a607d2ed23e64a6c62387b7153a29849bb8c0f13d14aa62e8945aa5371e848f94c0f8202303a8f9d2ed240e2acc4e489450ba23b428f3c32f08aa0e248f351ab9ff22ae282ec317140d3fe63d08ab09eeb52dc42a4f03a1e6287a743c55d27d1393e2ae87d89c1b409caa34d0b869236e47e98d0b018d379e1c48c031fd20dfc98986269a0f02240b9869b0d4215f46ea90270de20fd40d285bd12e6158400c82b692e7157415980829233290c6178a7a91df016438a87132abe0ed443286f30e4223bc5398a83154e2adc55985d10fba2c3c42389e907f207d425282f9093d23be1da8c112b22174447790f51cc923be432878f8cca20fa1d7c2e510ca01643798a1f142e28546408a130cca2f34695937485cb016438a82e5146e283c90b8a2d20e21bcc5178a29147632045158665161e27641dd93730e9641cc1d78047104a27d412b839119290ebe414832d226656e2172c91911de0ebc1728a4d156e425c3ed8ab30f02090c7fc43af90be55b2172c97300b22094389871508b6341c1d789b1125a2914545919b1712425c20090b11ec60b943608de707a10ebe3898e0d075e573452a43af88b61bcc4128f63075e1da43b3892112ca2694528878f020621c443b90590d821b0c443478f90461e3a1d7c82510461bcc5c4909708020ebc35187db07a6205c0a493810f02055c3488555048a08f4034808501be0d1406380f70f1f18bc3c790ea9c1b293cad58abc92e7341ca9b8a451516425c4b987db171e27f2683d56f2a3e54f2477c91911de29cc5418a4d0ba2341c55b86cb10be410c9018e649a0f2a9c84b87dd156523be48c959111de1b2c42f9043240657b2477c8ef1823524454048efab2219dc2e888ef104a1d845258aaf137a24e42008b89212e113c36086c31ec6220c45388c129692fae9788a4a9233016438987151232267450f8a1514223d54172844f17d620943b495011442312c5138a2308022e2484b87e30d821b0c44188c11ee92fae50b953714290cfe19e833f14f22a2455a8a2515462fac3b08aad1576)) (q (ReplayFast.packedGroup 6 0x4fc44764d79aaaa17ac6bc90d70d4205b4034858b2bc535e62228111105a02240e48d78a57f1114847c6a1211e1a6a4e0c47d286923fe510841124e911f60f180290bd623fc84089c108f946ae5278a9f2a0e307439b49c18052194c597493d8d3216bc36a85cc88fb078c47f80290bd646ac94d86f30e3a044431f84f31e1209c45ae92ed24f2480c23e92bf0a4624f43c887a10066294455089c9128a288c02289ec927b24f44c089c1153a29344f48045143d4afe78e8ab088fb24e44be8a4b15362aac50e847d13cd4a6e2f5863d221e111408886a10d36022c84751ab83c623fc7f58f099e122aa282ac389072227ca784cf0915613faeac38028987f0e2461f4d6784821e1a680c0411831303e19789d6973b068c07a48ff805217ac4168349068e303c0f188ff1a02195c32980f11fd61c740fe92cf1ace2e0c36b8b9c9acf1bcc4ab86a31acd3fae32985eb2aaa1b54769925309d21a8425b92709a0323fc6078d011a39359e73c8a9e9a0300a40f188ff181e17ac41683470692415438d8feb0dae2e0c6048d671a013fae2f5882d06920d1c6048c0f12ae2e0c0b6869f19e63b4a680c8ff009a00a42f5882d06920d1c6048c0f20aa4f1c19686d50dae2544680868901e63fac15183f31076053422483871f7141562f58c090c76412625b8ed291ff00a42f5882d0692303c8d586570ca603c447f89532aaa1c740fe895717062e76216905492af1dfc42d84dd22ad254e36b8951170636f247fc04b06920d1c59a904912a600ec4ab808511fe090422a82d71bb225444198b9ca35717ac4168349068e20ec41a8c09078603c4887871d03fa044431f84b70efe2e0c427884d20a9443e2f5863b0c7a12f418ec4450d41078e01485eb179e078c18e92ec91ef0b74127431d83c60c7401485eb11ed424e2f5863b133e1a6247bc8f71396424a87cc2fb0529424e2f5908126f523de420949d25721f6c66848f585c2111a40fc58909e10c760f18029063a483470a85eb105a207c1a4834711ea23e43d388f6863b078c01495872afa0c7470ad4c71ee90c7601481e30bd620b41a3894f1066194c025840b1212093403187f325960c74893855b28220a524a7c5eb068e0d24604881f8aba207c485884d1fb5207e0a494851989078e01485eb105a0cb440f886b03c629cc5218a1514f6104422a838906fa4f7459b957b13bd078e40f886b005217ac416832d129e078c50d8a4908aa06e41c4837d13ca55ec89741e3903e21ac01481e317c24dd20f1c94f103e21ac01485eb105a0cb4138957b106e20d41c3865303c6293450f81b913d1078e35c81e31422288c5098cfd13ad078e0f18b511c2a1154ae84e158d721db41be803304b641e477688b5185e3e6c1189516929f207c43580290bd620b41a4834723e6253c55b855d19721a8c378816d0d42585c513883513e2034430384c50c66130a65cccb9291a1a7a40fd1f30fd6455c40f885a899f1e349654029899e00a44afd29b1501023e25284671f6500a6267802915f229ac9b1882f067e2a1457c8a8b12be023c70a495f868e0d244af8cf92125023e8f98a7f28fa43e423384652336156c9228cd10fb6023c95f44cf899e00a41da882f067e0d0420e83750192443caaf91ab25da4d9462f51aba21e00a426792ed293a0ed4417833f068210741ba80c918b200a4267955f221e5662267d10f099e46ac918949d25da3344a5051ab899e2a7c2678a75005220bc19f8861136630144a882db099e46ac1e086ff0ba24ca28d5c86113661a8c21184a503a21bfc39944cfa21e00a46a1949d25da528435c85d1099e287c553832f0ee5133e8d58aab1392251426751ab8dfe1ae43d0893912fa46ac50e54a1aafa443e014910f076a20bc19f8341083a0dd46f08245047a2be4a508a7500522be4417833f221e378411e8245076a0d0420e837529422af40648c59153d5286064841d068247cca2780691022119c23281a5292233347e28c592c1d52462ad92450d3d505e41b8835078219ba887d10f14ea00a457c910f153e17443b686ff17223eb455e86b924ea288462f834f1cd9443e417833f0052443c539803f2827579453b510f80522be43b6910f127a260454e8a1f26ca48248d5c32f1cd9443e417833f005247cc8ad91ab289e0d244158d71221e504c4a9855d21261f6c709816d005a1a7a8d5c82f067e00a42328467089246ac2e89413143624d44bc89b914023f14197838b0b1e33728f9d1f3282d504ea86910ea35720bc19f91ab06920d1c415910f2a1a504c4a986f30aba424c350948d82da384a8d5c82f067e00a487c910f2a1a00a457c882f067e504c379941722b6513c23384651f8a156c92291aaa82f1fb42aa9417248a4e02a09c029077e17446408b0f14ba35ec4f251f38fda518a87cc2b3046e504c6ee8e1322b643e28d5c6990d4205b4378510f8ba200a457c920b186629a458785f913e1424e2ae8cc51c0a1f421eec243241d00a61ee8a8318220f74417833f00520d04a048e1593fa2a0c3d68a869adb293ca839092965f2aa47fc953887bb0f748f991ab15512c361a08429161a52e46da808529412c364a88bc50fe235b21eed1f3105e0cfc014834107ba0acc5868b2f044238541368303060a1fea70ad2ed105e0cfc1a083b906ee0324a4e8c592af92cbe417833f0052) (ReplayFast.packedGroup 6 0x1d544158fd325624cec597c7570af250e23aac66921761a8441689cb24d60d0476941f78116022440b91f30b8e1d5c36692b11c2643da0edc85f0d9631747ba89b3085a455c2c28b2d0eb61d549c3866903ed023e0458d068053076c0148b2f011e3882597cb87165e023c5c380590de6076c57c93f0970f00a404781db170e3886a7a8c9e970f076c6a18feb0052023c02c871d0e3617ac97687212b36445c5b592b9170e3884a084b87868a2e1c9bd4e2186422daca4e90a326f64d6c35c8849108a0fe43ed837506e6037c11f8e2100d2126c2aa9280a6b7561455b52b9a22e3fac0ed8d430052023c32b8d19170e4d6a88bcfeb03b6350c0478f03293a4bb4a0386b929ca32cc88b4feb8052076c04780590de6350c2f5882d25724d9ca0c834516d60ed438d883b0c663fac042855d12fe4e0426e877d23020dec83392e2a8330ed45eb5367a542497c9a38e2d26861ae464c8a2aa573076c6a1832d011e016401483bf1076195c02594b725720c8414a825105fa0c143e987db26ce211ca0c8407294328546688a1aa8334d044225367944e27c496d838d06f94ae638e871b26cd2e1e2ae92b91c1a4d7431ac06500c6200a047c0290c6a1c7438d808f03b6194c2f58c9f139617e46b58835069205d4007848f235518d6014808f0ca62e1c0ed85f90639023e31a8b87011e1bcc9f84885928226144e28884a67f24e44be89bd1109023e31a80292aaa409c5c3808f165e4abc2f589cb105a0d041238780a55f162c3ff4d75807a00e43214b878052076c31a8b87245635d438e86530bd6272c2fc8d6aa457194c2f5863b0c7a142c28389cb0bd64f64987945908ca16f26bac71d0e365164232800e970f18d46ba81db005217ac9768b870e361c744e59418970f35d431a80290bd6272c5c34d75805218d42f589cb23e620b41a48d750e3a1c6c1a0832d011e076c915844908ca3d047aa80a125370e2c589522b805218d42f589cb23e620b41a48d75011e1c6c2f5882d06820d244e58ed31fd649ac1589381197224cc7094d75805217ac91595548c6b023c0ed80290bd621846a188531dd6420423384650c6a194c6b592af253518d60ed8af91a862cba047c1db00520efc0478635083a35949088c9f165e4cfc5c348ffa27a0fba31ac02903b6023c1df85eb193e23fc38d871d267e2cbc41d89cb0cae18d4319804b081609046ba8905069205d400791ab018e108407a5489944e0cbca444d75a78e11942f593c71aea0c8426e829522b601a417e816d07e552265138c8d13e14cfe01481db0e3a1c6c1df8c9f011e00fc2f589cb267e5066a4e872108ca0ac4a2c937b15f61f6c6689407955e2b049fec7b714d14cfe01485eb1396076c1df8c9f105a20ec1a4865723e6012c8ad840b048201a40b68feb08ca0ac41f94feb8e3a1c6c9e396152006028247fc02903b60efc64f88ff165e00a41df8c9f2aaa023c2f58b811076272c32b804b1fd6119424490d784de0a527f5c0290bd6272c81383d51fd6044486b86430d4200f40b684b70de24afe2c5877e9fd7022c044817301064fa415b857d27a923fe01481db011e0efc64f9555204e17ac4e58feb257e012c47f4b87805217ac72981db2aaa3834a0c937b28b205d42338465170e4ff295fc0290bd6272c0ed808f077e20b464f83492aaa47cc915c6f102da1a8486b855d0071023e1df8861180a108c4d98eeb12a2501c191808e90a7218442989b2a3eb136476951aba9120fd26b5cc09022235aa887c5eb24e21a8247fc24d081520764ef8a7b142a11f62088b36863b17ac31d863d221e142c95f41e38bd618ec31e899f0639076e0ed881d08fa078c7fe89c12aba1e84ab9481d83b611f401481e311fe3ff44e0881d0ca620d44358e092a1656e2891c5430a8216042e449c1953a293499f8a0522d227a247fc9c126860f1447f8c9f2b8911f6014865703b6078c23e90b924553ff6a878a3a88fb078c02c881d03b600a4add8e6310d6495438d87eb0bfa34649c08219048e1a1c23e481da822076e0f18029103a194c5ae90952b0e55a45fc81db1ffa55920edc1e3005220743298b5d2b0e01643798c9f106a0e1c0ed886a9ffb1e84a504fb186fe3d6c97541dba12a076c5fcca3314de29244f28a1b07f6262a0edd56917f2076ca968a4313be28542bb8a2c83b727ac52781db2632496c84a81df0ada1cdc2d98a3908b63df423d895d206a3a025fcc5fd12a6088c6d683f9212a545c1ab8a0f1e9e275a40ed1230052078c02c86f31ffa012c40e949d10d62fe463094b10f6e55a240ec86b296e20dc1c3881d26b23ec49a08b3f196a47d27fec86b1ff9448e0f180590de63fac8d594b503c601643798feb235652c489194c71e3a29345d88a60a98f3c744f454b1955652c44f351aba11646aaa61ca430726277aa5bc3b90c1d46de8db8a2aa96b2a7478e8a9aa963292c5d88a5ea94323fc5265485948630fc50a4d7980fe0b5a4e0ce2d145123fe99f89e9143e15dc51b447d85ba36b20f1c0290bd6078c23e89c10cae35e45e788fea7e32a7c9f88a74a82357145598a050f8a29829f8cab9157a1ae49b448ff91fe29248978a1b1bf24c2a47fca4f11fe2af26bcc1e30052270432986571af24d9637991aa9af311f4435802903c627043298b2f106e0ee432b9555204e37546bc801507aa)))) (q (q (q (ReplayFast.packedGroup 6 0x136427192cf010e492c3c09281a73a1ffa925c97726664fba921cf5501423d0404e838908aa0cbc58950018e2a05cc74381eb165e4ac49f293cb03ed09be0148665008e3ae41e1885f04de0224839874b07aa045c912426f85ae09bc11b8d8b208a0a5a5ffcbff20010f9615683e5270a1a7a800d00114bd43d682f83df0bc215fc34e50a186822e6c1f7816d02ea18949af5001aaee2a9a7d4ca7314864c4450a4f0d82da23d26f5c2df27c124160b98b1b270e50e44b987d291df0b7c12647418202276a2ebc2f528021a6a242c089011a0c0463983f707de0a440b693ee863f006476942f596360ab4151940b01090b1e04e919b21423fba07ac029105e03d424682e5075e0b1c4779070858f00a4417848d05ca0ebc1da886500b21c5438986f31a56012c65894b7275a0b1c18f82f505f248bc25281f31c250bd624f849d03e60bec17a8e130fa50c7e23788171bd61272163d181085e15543f682b481eb00a407a87130e2a0b1c43285d70e821b24958831f0e4202849408484863f0c7ca4345d7805203d416386f30bae4bb44af85d11a562c3c9b345d78bae147a481c7150e26490a2ebc029058e21948f9915b0bae0d046f083b51aca4efc122918f06ea01a40ce84a48baf00a4163886523e6456c07a8b81009a175c8008f0d0d22157441689cb069224144814f0da3e6456c389908719724e0407886931c2607cc0d445d790ca0f04a9942c7805203d438a87130de6175c35186890d960b1c390935b10923c341fc834123550b1e01485d70d964ac407a86cd0d921a1c34487150e261db478882c724960d0482f91ab001d3c461558e130fad175e07a86f30bae3c449e9895e9e2303d437985d700521704976935b1e1a257c2e88b0f2a764d9a786d2ed12be1744788832f105243d45268be3954e2bcc55945c190be3852163cabd27be17042ba8a2110860cbc527845518163fa41c489c7040611e4a2a8b51058e08c40c691a48baf00a407a87150de6175c7d48a75150a1744786932a8baf00a497880f50e2a19a4a0290bb009a2af4527941917c60eec2eb54199442302c50352f190be4bc442c5405805203d438a8fa9a80a20b44e58cb9069215747d454058be217cc34986911f522ccc74f9392a7e321945c05383877e0c8c1208d2b00960a5a95cc1f70efe15fc03440f581ea147e558848595721eac53140f581ea00a40ed92b9090a4d6c35186c92562456c28f8cf92581147e95894b91ae24f9428f448580524ae407a8865163632949bd83472706112423384650e42156c34e8b3307be16843ad81f5090a56249b3837512be3214ab85383963632949bd834700524bb4a3e94571ae216141fc841d280a19a49b38f1121970cbc865536793d24cee6c189eca57300a407a886523e64a0465284e9250a156c2e3875b03e607dc0345285994a2c6c9c1948d0d394a068f986cd2562384c15592c125961a3c9ea45c18b82293a925c0290d461b2436692b127be461e12293e0a0134ac48bc4fa9a012240a482c7ab11f114762ae8ca52562178496540f581ea00a40ed851d26b63ea4918923d108a0fe43518b1b120a2f3c925921128213ea69ad8fa9105617c42f9937b0566461c74f846d0fb2453c34b91aaa30f17cc2f893931ae21a5c1fc8d7d270543de9ca913108aa58627d4c9cb2102147e9bd855d194a1b242788d0f12fe53f428f4f759e222bc4653cbeb1499147607a80290a3a4ac47d4846d194e48fc11d9234994f00a428e8ca70d46076c7ba4fa98052147495886a3194e076c9f28f75905a0d049ef451d8052076c65380f516363dd42e7851d249611b491a823d157a2ac44a089c5149e00345104905949e2af42e0caf1144114767ba85f10a3a20ac58d8ca70dd603d401481db120a3ea40b6869721ee0fbc15382ad00d200442e092d0a1ef43dc9f7911791ea1e0287bc23d2b1d3ea634e8fd307ee49ac156821700221e142a787fe9eeb329c4e5927b163624140fb940a994f00a40ed8ca70d9a4ac4709945f25960aac96089cb0ab615743e983d5010a205a653c029163632946538f7502da1a5c70993829eeb00a4653882b23e6329427480f503b61a747d491e11d3e11b4158923f044208dc7ba4fa987ee1f343bf4ca7994a2c6c997869b22f2272c41683ed0fde329a0fbc78305be1dfa07ac02903b605cc0fb935b01ea37dc901923d108a0fe43518b1b270e1a6ca1c85510b9e20ac032808307ea085c9af8829065e3c42597c173165e4e1a07ac1f70116022440b802903b638847438fa921ee547436486cd2562272c155937b11da16f482f80f4a1ef38840b98b1b245a1a6c94289731056453c1fa4fa98052076c7438e2103ee4d6c0458089102e19a45c386a32a3a4ac44e582ab26f623b473ac3f910912e1e0df808b245a3ea43ab475594a233ac52541f78052076c04581f71cea550455e8b870ea939d601481db0116022440b817323e638842748e751eea020c7f5c5f321013dd61a382b30fa60fd43ed83f9108e549c55b4e879c4205cc1ea9393010539d67108b351cea08dc9588b1b01053886044808b1d0d2e1e35186c90d9a4ac4617884918b603bc51083f9068209141bc475582e64e1ca1c926b2be107de04580290cd207ac0fb90bb009a1d54a7581c9077605348c380f316361b2462d4755805219a40f58173039e) (ReplayFast.packedGroup 6 0xf7c4ab890292e7169c2d1879492af1b548ab908492072c6c34c85f12a62563a476c7970b561e6a390cde922a61dfa1efd52912a6491458d869b0d3205b42ad925325710ebe02c83af11da0f7c23a872087bf0f7c4a881f727ca13643c6d1c310590f7e246816d17061dfc1ef885a8e4338543f585fd0e4221444bb878d0fad23b64a98721091a05cc0b6926d170624143bf89cb24f51c863f58dad0efe0f7e2719156875f01641d788ed0e4211d41ef48ed80b21b544a881f70f1f13a492794aa8e432c6c246816d17061e043bf8957249e1476a98879a891b1a74690857b2be10f7e3f585fd2bb61dfa1d7c0592a52254c58d836d28161fdc4ab436d8a3200ec3cd431d8d420b961f4882c84df0f0c63b41e3a5aa48ea07ac0670d9245e202cc02901ea1c44327805903b609bc4328eeb03c648ac18e426f805203d438880590bd62f3c01480f50e2201642f590cd04de141c84089cb007909be07a80290e2201640ed864f21261a8c9ef802901ea1c4402c85eb219a267c35081750c9e424c95893ed03b609bc4e5937b15f61f6c7ba935a84df17ac38890cd139609bc2839081007909be2f5871103b643343279093133e1a8c36692b11e224f7a07ac029105e03d4137848d05ca0ebc195c865076a1e3a137c02904de21947de80f484df09bc1ef836d06563c24137836d065603d401492cf0e424fd428e905f0ffe461c16a88ec8a3b00a407a826f06da0cac39086c90afe421c28e43e5940e1eb455c432b805217041f2832b1206417c4018063297237aa481c6c90aaa4e1c74f846d05fe1f621f2d1f306561fbc95891e505621f349c3846c865748bc960832b28c211b495885f312e64e1a1b6c3df04de00a41b690a107f210a482f920d247a1b249068d7d0aaa421ca31814926f50db613780f507ca0db2390c7810efe08f412284e325751bae3d68a0686db0d0401495bb2b4e147400a85f302ea3f4c1b6451d80524b3c1a0925910590f968f9945087bf09bc01495b501e90cae91792c108da4ac438a917884df03d4014826f0e420f9428e86eb0656217c365885910aa240c215915707be15fc127869f246a48fa375c02901ea09bc1f2851d0e42170437592ec87cb1c841f24751a1ba288a390c26f00524b3c3a88b2f0e423ea45588a21243625044e2800d149d1c8678691f30e412cbe9aa8ab68ea300a496780f504de199428e8ebd0ea24f6c3518b2f08da045417f8905275e0d240ba88ed173a031a597c715037e2cba3a8c02904de4b3c07a851d1d7a1d44786c30705fe48bc3ec87db1c2615740b68dd3197346ac476834701092416044808d247e08dc9c54751a3e600a413792cf01ea147475e872188da022c38a8173102e1c843ed87ef2562374ca1247218e2a4b0495889048a3b199402383c329d611b4046851c865748c4906884724764b5420890e7144509be195826f07cb257c9b390f7190a3c0a195c32b0112023413780f500520f94976851d0dd7257c2e8920d250e1bac3ee87a1108e29342088a1e8dd7292c5538939137a003450e451d8cca011c75c83c320da1d4c83943e584de00a407a885f1c2a378c784432b805203d41958cb904de19941f286eb0a3a1c8438985c307aa1d449bd83471e1a0fc41f79447054e4ac43ab4f0d87f246743ab86a310923af652a845525891d462e1850527ee4b4228eccb90cca022c38a817307aa044c0e788350ea21d4c34e943919e6490a1f2c02901ea0cac65c826f07ca1c84389855b07aa14749bd8d7127263c34831451d8ab600a438980f5197209bc65286a325624b2c3ed88452af90cae13780f50052240c9768ebd04da48344af85d10656480c9438829065e439a195c32b07ca1c8438983d50a3a0d1c6b882b32496088228ec71326f6092c652851d0d464ac41558cf905c53af601486652175240e42f81db1c2a240a65cc66510be1b2c42c842d22ae17147e7426f805203d433292cf04de32e40248ebd20020234836874f0e922c6c88b5001997209bc01492cf01ea40041369285058e1c4c1ea9280a00309bc01492cf200132e61378029259e03d49c28089022a32e49d785f3069205d40638b9d23554ebe044808d275e0214130823724654ebe394867709b21dfc0fb87db2562502c3ff86f30ac62af4423884503264eb449489ad1486104c36253ada73a2bc450b8c6d13ad4e769d78a4499730ac4881923f19722f0c0424cb98aba1364a0a96031971440e1a391031a714e1607a802904de4b3c8009285058e1c4c1ea92f1270a08dc9fa93330f06362c271939d00d14e1669892f0a6674fd447a52f195d613640435285a59e199438a817307aa044c0e788350ea21d4ca1c938709c6490ea52853aa0030f94163871325090f9638a8e8684df00a496780f50cca09bc8009243011a4bc488b8017069205d48d58fd307ee111c03292b10ac20f9288bd385068e0ab41f783f7249605b488b52f1811a0ac4978830526664e145e1c34917854cce9998d70a70b3b4c26c8084a5e30ac43fd834925e14cce1a3924b24654bc61588d390fb23b4c25c8084a487490c73152cf8d964bc2921c26d0cca217c80092430e260f5494092858ab64a143668f1125614a0699992cf1bd21364271877d2502021a6f4c7831da625dc6f452cf8efe1e0426c8977259e0fba999d3330f061dfc9fa93eea667)) (q (ReplayFast.packedGroup 6 0x15f42ae86f1127a06941a485bda35616f2575c26f00b22bac1a3882d16c231dc3cb808108ce05cc60a4c77860e205260ac05904de2bac1a3882d16c2094410d83f50852454a5b0c347224a4b94159885b07ea05b44854aeb9fd624f42f8882d05ea0fa436b86a118ee2baa277d20b0c4e2a2a17ac6990d3605cc3c784bd007909be02c826f12060f5417a85eb09de022c28b863b0c86195c08844ef85ea17ac4e584ee92af37a455c44ef80b209bc48182f507aa13bc5b085eb1ca640044ab4b618bd60f5402c8cd91c1a1a6465287c91a7235d2277c5eb12060f544e584ef23661a6c86e90b685eb0164137890307aa0bd49218b612206491c4768019182a362c131915b0b063004925c50d2251491e02c9245272e394c574c51315d12d86046902711da2d8495787810efe08542c382b727fd2d864068d390f2a144c5b05243a486246402c524385ea0164137890321ba383470d50dd9206386c3f68e1328fa05b4499882b0f9a1a82481c8530f1b21845c042f584de016458d82c70f1a0bd486e9397120648ae91891f3a9d22af28f2c8ed1b16456c2c685a1233b16743ca4903a1ba2c6c02c88ed12e654c46c589030f06138c8ad478d80b21e3448cd0b709e624624d9d20b2c3a2a2a48cd19d14e91e363c6826f058e2c6c02c8e871f9e17c448c80588f1b016434c89b315d61e328ceca9f22f332bc5424aeb897a42da4d9c26f163601646529179083e35c449ec03b007a1e6a163c861136509be02c82c704de17ac575893d07aa383472991e51b4e46728f2c05904de17ac49e83d5058e394c5758e0d19b246764e59001a04e4e5c8d984c30afa1bc449993cd056d33661ea85eb1d0e246c00980111ae924f602c826f15d617ac1638cd90a2e18ec329893c99b31b542678d1918b60d1c8d990b695d717ac58d89578d3613be4168347236649c2137c26f011a022c16380592002143404d85a109de255c1ea8aeb00322b6c60a912895d749147298aea92af13bc02c826f011a022c800809b101a23b44b986d712a2255c0fd93e5105a1a848ef83411b1233628c3d469192933665428a4f271e288466c89ea89df09bc02c808d0116400404d85a1101a23b4128850d058e2c6c86e80871b162b6c1fc912909de16248a98bc5157a534c42451539442445e527910fa71e3fa2800c26f058e016480086a322064a3449ec0592206023404586d512a213c49f2882d068e0d248e194fd0a264fdc49e51039b4e133c706500184de437480050f795b6300286ec08d011617c49fb8698a003016413782f516360b1c8008086a03b0cbc50e500191da098c9de436d8f72281a17acb1b101a329469c808684df09bc1ea82c700b20bd4706836d1c3642dc28491c3272e20b4594868d203a205270dc3d51d0e246c595c0130022246601e8e1a86db0b1c13782f51c1a1a8c1b6928c8baf246450a436d87aa0b1c02c8e871236004c59542f584de0f54435805920020db441b90b70a12470c9cb882d1652205498d85d705ea05b41f7836b27dd42de3cd8795060a20521b6c36d0a3212f42f8869886db172c13782c720021fe41ea805906da17c434d8173002652ac850c2650f350db602c91c3272e13b4416836d102a175c17a931b02da1a5c1f7858d2b1540061ea80591d0e329470d803d1f9f34e440780109c3746c470d4b2b8a32386c40780112c1e3f1466694d70036267e35c8cea84df09bc02c899f12a2133c9f2882d23862cac70ac50929552cae163826f1801267e13782c700b22c6c595899f105617c49cb8b29102a0bd498d83ef085635a41274b298f2e099c10d93a301210db63cf8e1b04364e8a137c36d00b209bc4a893e5105a133c8e1850916521e6c13293e8899f1b548ab89510dae242c15584ce84df01641b68b1b1656267c2e7882b0be24e5c56d826309e61e5c40a808905ea0bec9c683ef04de0fe470a8ed09f532f7c50b8f7595fa2782768ca431da22912786ca6b17be29ba70ace151e1329fc50d909f13c938565ef8a1713c211546ec4deb907614d414a499f905a1a6434d899f23852cae595882b23e21fc42aa885b274a1a72595c82d216e2cac5cec7f310b50db602c82c7173a1b5c36a895109e24f94416834706920db463b8deb1653254425e868f0f2a2ca440a4deb898613cc6f48a87243e481c3134de995521edc5314d2194e22a048fd830e98ef242c6624b9d96360ebc2f886990d36267e25e81730f1f1e6c6398794875f146456d836c858f016416385eb139620b41a48d7523661e6c3ca910f295609942d3855d10290b1e02c83af10d60f5441b82c70116023447689730f1e143473192f101362b6c10a880d28360f123c7c837106a19bc48183bb2af6375484242c780b20ebc435883707aa147473182c7078a0d0441685f1118e51443c784e3257d231ea0d823d272d1e3ea2884e30fda309446342c7875e21ac02c83d50a3a398c630878f204e375416392af0f021dfc11b84d9272d0b1e1ea8e871ae20b1c04289058a1213644bf478f87aa01643c7848d02e60b1c482826513961a643cd84bd01091e3e1ea8e87194a0b1c88180848a3b016441b88350cde0eecabd83df00323b4c26e878e87bf146428e8b34875f01641d7808b011a23b44b983df0a1a026c2d0899f12ae44a458d84e325e2455c6c5499f92a6098c92343df811a) (ReplayFast.packedGroup 6 0x51c047805903b620ac349847f090602240e683f72726086c242c8150f2d120e00882ad182a0fda23fc1db19b201620edc9cb03b50bd63198515258d076e0a3808f00b2076c43582f5105a0d2449e83d50e3a147428484d912fe42da1eac72523661e3a17ac1db028e023c02c82f507aa1c943c78c1528b246ca1eac2f503b601645e7808f02e611fc49e805910d620d441b871d07aa1424ad8866e87ab01641ea94aa88ff072c0e68d0a87ab1c74379855d12fe391c35185870bae13c4b0d93a9075e560451343af908a21243ee923a85eb076c0a3808f00b242dc17a80891c060a8c60a8bc323650bd602c8147011e49b40b981cd05ea470c17dd3d107ed0bd691884bd157a00b472341db80b22f3c0a3808f0e221c543c78c1504960b8c15181db178600f441684b7065a3b4c3c1877f04461f6c17a95dd1d790bd637982fb0cd21d1417a883685f720ec85d82f5870e0bd2171c80f05621f645e1855d0079092e38a93c3001e24f20edc059028e023c38a8c150f1e2f3c93682a3178600f425b84bd05ee076c12587f92462023c55e8845247a1a8c1fc869f05c605b4034831d0b190bde17d82f70f2d0c763a1874910690a8e17e83010f2d076e04787110ff248c402c8715028e49b460a878f179e1bcc132879705f60c045e1803d096e142425e81db065a0a8c34f816d07c60ebc41b8eb9070e012c75e831d05210ebe38886f30e8a1d2441d9449070e0f0c0348ebd05c60c7611182f5aa2e4eb45788a1485471cec63f41db860223fc1ea4147811e016407ac5a90b5a1e52047c059011e03d415181db05ea0c740a38865068e006402c88ed106e20d410a821b0cca563c27687f9090a11fc24182e307ea4ac40b683af00d11216476821512e64b7c95891e4875f153c5e94147863a0bd41a38019002a016404780f50546023404581db11da098c10a821b08da0fdc6c5868d028e231c9998780828f3004332850d0b8620ec6518757028e012218ec9cb05eb023c07a82f5248a023402c88ed12e61a6435086c9256205d48ad80870a26130c3ca85a1075e13c418e938321090ebe69588650cca150c5e6804885eb023c0ed805901ea49145e7808d011623b44b986990d421b2495881751b26021c17a851309861e542d082690d46045c5c38ebd075e13c41208cfa875f19942a1828510750a8e6f4855b101a53bc92292b10d3103d6047805901ea0a8c00c83af0bd6121443290b7106a199428c448585460d1c07a8059090a1a2c9cf808902e620541fa821b0f2d1a2e1a38215042e1e5c63b83ee890b0ebc02c808f0bd60a8c00c80f5216e1464332883b002a076c345848520be109c1b590570d9217149cf92f519e61512242c48511ee4e7c04488150f2e09448a94485868e098c3cb881505f6387463b828909091a2e0478665003200540ed8059118e4ccc3c0877f04764fbc29592b1033e1d5a1d7c9cb05450bd68d990cc854703d404781db00b2336485b8bcf136646cc01e82f5096e12f428486c90d9a4ac49f486a101e6022460a83af03ee1fe41518865266a456c8c2824a8547023c0ed87f9246201643cb82fb25620a8c36686a319b22f3c34582e30496477c5c388451d792e1e1e1954a8d1701643cb8089179e44049f78c0107ab0bec242828f0786012a1d7cbcf04ca3b4c60040f580b2023c0ed80f51aea0acc1a383d50bd63054233817307ea0fe4706868b075e43d4a31905e875f016460a81bf0392112400c8015075e199441d8387170e3a1c7688d5d14393b467688d5d9aba4a1a768ca4b1816280a743cac1141a3b3452a4b8784c636241108ebd0446211c6569024875f06fc0e4844900b20ebc0268e870cd22e1ca9a814c9d0f4f0494388470fba386e5408a1d190a279a345c05903b635d460a81bf0bd6006400a83df29f2199483187810efe1a2c10a87570a561e6a706c2b3068e076c6ba8c1502e60fd40df85eb00322ccc3ca8797229e1a2c28c82150f0619946e4c52b0ead35d67438fce87ab272c07ac08f03b6016466c80f5201235d460a83d51c3624f43f7855d0026203c6874d7580b233647109081010526ce0ba89b316352bae0328dc884df29247f48a1a811f023c5758d7504de383402c8de90bd6173c046808b11da098c10a8de11e123004286809b0b423b448944f098bd6173cac787831da317e42628a8525fe4c9cadb86ff291d37a62ad8de89c1b272c5754de9901a2cca6bacaeb068e20b413782c70d1a35d2137c26f011e3756046808b08d935d61a386d512a2455c62dc2a707e92bae1378aeb011d2d8628984c295d749147f5882d283a021a4d9d4db18b5023e137808f068e00645758059182a119c0b9886b16c217ac41a89b318ee42dc3cb85190a5a085410d878307ea341e9188dd3157926ce02c8c1502e6119c044834708920acc1fa9045136648b42f087d6936721ac02c8837070e20d42f585cf003239542aa905f1a0e11046ba84f30a3219ac7688f0d13663c2435c8fa89aeb1e6c56d825122520df480e832f21b6288a683c837106a006400a83df1cc60f1456d8263046e14d41484b61979e341a047c26f00b2023c2338c14811f2bac1378059182a2d8485b808f19b317c42f9893c811f05cc02c8bcf011e1a8425e91c296c305cc71080830be62d8260ac78f01022cc43cb4b6180b22f3c34d86a11baa))) (q (q (ReplayFast.packedGroup 6 0x475c70193c510620e1c5b4903d08662b446b28fcd12a644cc777882b25c5464621993d315a235941218fcd1dde563c4a992e29d57324c51041b183623aaa816cabd25a22f7481687c10bca20c41c7839b285e4b044eb502d8da21794219939b10b6139c26f8eef23b21df45c192771e46391c0b6834320592f7655d8bdd23222b7c559519197ba1ea48e14bdd95722af49688abb23221f0c3e0943b0e221c4c38a86f315a602749d889f7148220c41328047070e2f74564543b90da55b414551d78e36143c85b51bb85162aea8c8c5e523ae1b4443687452376464427391d902da3c629dbd3b714f150e61c989eea86f1f0451550478fc2411aa12c1e928cd35b66fc8d6ca83b4a9c9af4d6f94ee35bc538541baade28b2a0ac4c50c0d4cf681395472345488e99e9222a1eb437487a5407a75a28eaa02c7d913461e5a82ccf9d286e4162a01c21b04d150065378a43142a15dc4ef53ff8f6a292a989d31318f54fde1c78a22a7bf221c441887727be040c77353ed82c20f5a9f2c23d19b14f8612183b706e509de01a803104ee25c29efc88f10e2040c49553d38f821f0c4fc53d183be27729e5d0dd15714f060648070a77f098c47641238246277a3dec225157e1ef455542259bfa089450553bda1ba2afc87acaab0f76299286ed0f521ba299a9dbca67099a2ab2576ca6f15da2a6a9d7c7a915054eb69a88a34a74b28cc2258a48a7470c0c3cb50f58f6a43d29d0c38f159d4e361ca8a4a919f1ea455c47018e02233a8dfce55237d4e2ea2a8e8110ea0ff423b538987fa21d29c3c7a9146d4e169d58830a707425c516411f823e28b29adcb0f13a94d5618b8a0ca66b4f8c53b49b790b226dc42a5333953a29bc52e8c8114fd4c9e5378c5f14fd4b9697286a08f7b1ef450451398bc244e298dd2491592289297fc38f28754bd605c87dea5e3308c04852ef868a0dd2972c5a3097a423a96ac38f250136361de8d8ca5a32aec967cab90f6a2aa2091c1df0726048a960c66122194afe5608a23080e28ea8a9d153146d4aeea298e77227115c62b8856b0e614a1628484c2a503288c3da8a1ca4db34ec42d5259891e12548394f898bca3e22923cc4f1051490e41383d2a46f48dc92187a914c9490e3d7923794c21f045594fb78cba3eda881c7a92205373e1918dce996b507c65a8b3e9e332e0c0348f1910b548b6074837aa3cb0edc89951c395a629328a9ca1f080e2ada8a7c7a91561449655991038f5e29924dbcd4f136d05c60b8908ea20325cc679877f27ea4ae287cd16f106143d63e08a5ea1bb1edc5565081a5de28ca812c0e3084940265748012a0070d1c3ef500189be272c4168349127934260f48d089fd7142429d4fd781720d2a0eec1dd08f110961a09289084a0b441fa4fcf94961edc5204fa98a321e525e9cac117a629427c1cc9914253c367eb91229e130e744ea4ed18bca3e0a0fdc1fb033a068430d4ebd956629943d98a089d0f1e845574e0da23228d26f4ca051b8f1ee45534d93abde2a726c5ca371aeb1eac5154d5d802e00641a58c8a9a1735e463990f899f7198c85c4c7f8cbe443263ac65f16b92f4e4f68aa11eb228ea5e1c0a1001e004cb0a801120052e5e8c4882c970f3e2c3ec4b298cc63fca581ce9b266126ce2f286d12996216474d8fbb0c3d25fe32f9122923320d432f941091ff203c81f48c78a321e3a3a3cb351da6091c03384e88e772c0c5454693945628ec346c7c513e91a2e4b984bd0f1d175e3ed877f2461170641d8745106d153e40787d889e31a8434c819b0aad133e4fd8a570f7e29c217aca8529a6317a125d23708ed076e5969086828f023c0ed8173039a092c9c99403011e051c0ed81cd02e6092c9c98af50382072c38e871500b20bd4416834918ea15747238905099e12dc3c1877f1da6384c2f083bf1266126c3e58dc6899f240c3cd94ab09860efc26e883b22b61bc4337849b034a0a0c0a542f5811e076c38e8147039a240c38a808b0de60bd427884f30a3212f472386a3099d13c604781db0e3a0bd40a381cd02e6092c9c980591206072c04487950f3609a401f854f01060d245e180c71b721f3c06483f91c8e1a8c42484f08a9f157426184831c8d0bd604781db0e3a051c0e6817304964e4c48181cb05ea020c1a480c71b7251f406483f90aaa391c351884914f613c662f8a8a899f501c28e8ceb1a41120e2c384f085eb092c2ae808f03b601640a381cd1206391c351817315ea1c7404486f30a121e6c26184c50b0e456c84285f9007e4ea463394dd05c733ac540424b811e076c38e805901161c5448c41db811e01640ed82e30be217cc2f5824b18ea37a439242e383b6023c02c824b01ea1e3c17a8724849701643898c150f1e3f3c38982e3049511fe13493a083b7023c02c80f524da305415181db10564e220edc9cb00b2023c07a8c1524da0a8c5e182f70f1e051c01e83d5097a21940ed84a10e8e20d20edc14722b61b249db869e828f023c02c814703b60d1c4168693090602240e69393102a2ca20edc05903b63fac047847f0be217ac9cb85c118e911fe0ed8feb028e023c23f8173039a020c2a784cf172d153e0ed814708fe01647f580830112205485b87970a1212f41348e4712a6255a28eca87243e189a23fc059105a3fac047893d07aa1e3c42f86cb097a3174880869e83b7) (ReplayFast.packedGroup 6 0x3024076861b10a2316c9774b218bc62c82682c0f710be218432485e30396448408887230c360234428846d1a0a4bbe84a8fb0a37f19248df80b4a583286c524927788aa30fa62dc34718b546fe8df88faa47b4bcc03451f7873e3b527b7c1e10da23dba47dc6490bc623ec59c51bf8c92178c5a7903b8116072c5b69170969f4484088861b002e1b8c27540b58bc618748de80b5002e2ce49a6863e821f40ec5a78cc9016a043c0f087231c6a16b414291c0a33f21643f98b04a2db21ac5ba5105842a3aba801c349200541a6111835e9e4741a453c4bfd94e22a3c3528a9a9663369454c8aa50d4a29ea57fca1d151e314454d490d8e2e441228ec85710aa10ac5824499a02a1fa2248c5e122d9122633b866b0cc6299453b84cd0d4a475208bca2f141e367c4ec410992e61582060c1cb0e490246b0096048077011c1de94570122198432a8667007502462a194eb0a12467a01dc0390122011c1de9457018201fc0e481e9029603240e281cd0912378c248803b034a14248df90b70d3a2ea408b810915fe324c50a44818a3a1ed469040c1852a0a4c191824c8123580402383bd28ae0304048846709310306b008047127e12241de945718ee243429f84c509c601a401d8295090212645a58467007e33347e282e9233500ee03f80c1007524361de80470f262cc414a846706461266023893f077a515c23781e9039207340e2814b0192020c06c806909aa138c29f84f309c61dfc95c8e130b161a7454f8aff14d624345364489808e0ef4a2b80390912122c14a8c7b00fe53ac0e4866b0cce19840a588670932093426a80c12a6224fe28484d90a7d13560348b831aa91266031849181e602ec1d6410994f241a409a860081830ef406c92c0807304243308f2317fa515403480390932011c1de94570cce03041a280db2582003ca2f8d8f0a1a518c8df858909220a5426a83f9083a268c49f87d521af48f455e493f808e12641de94570182036c960800f28be04243338f230cc2203491544d5877a030406d92ee892312441ba40c197fa51540348499077a011c8e881090cd6135456880c10a1224fa26ac4e309aa24fa060cbfd28aa01a424c83bd008e4744a2b81090cd600e4568893f018249dc084813f17fa51540348047093214fc2c285b10cc2199c56891bf1e460ef433587950f36201486b837104f6521a86bcf2328aa12641de804723a231ec5e5830b056a48c44108ab89e472ff4a2a806909320ef402391d128ae435c8fb80db1e46142426a853ea4b320ac26151f7886600e41de804717f6363ca73834503d2030479150d78866160c2c2885a9e0b1f746c3493f9e0a24fa060c4d5002614140604bfd80720ef407281ef1b1d16fe1de804726260a5224cc047077a5144084c039008e2ff424c91230072363402383bd02a2036c5fe91f701d20424a22849903d252342df803d0a1212f40098321019241b420582952aea08fc63982fd00d216143ea82f525d916fe320850727b11266a228039220a12648fb80470a1a150c2df94668933023401c8d8d03d20ef402394491bc6496424c921121ad512602383bd2aea2b12a22c0471c6a00e46c681e9008e0ef40a880db17fa1c94a469445008e0ef401c8d8d03d252345fe8725289251f2a46c23529360042a3ec047077a00e40a880db01d200ec5a195751945512639285ed0c7d0426a248039008e0ef40a880db01d247dc0848f23097e436402383bd0072054406d80e923ee04247918d8d03d21414009832118f5512602383bd0072054406d80e923ee0424791944928cf01a4a2ac23f064631eaa24c4d50a8150ee2c586e8a3ef0ef407291d383de376a57fc1352892180209ac5d30ba229f208bcaff1545042611a8343086647da01cc10900720ef4023957516ba2b12084c039077a011ca2b8109197e1434a1d854301b616845de811682130ef402391d1007204240e481e90106376c28480e50a8615042c08131a30253840344039877a011c335866702621984a2a91d128be00e4045947d07f210cc8e991808073011c1de945528ae04c409a86550cce19ac65f850d00724604a46946706f552368c08117068a2feca43c867094900e6a2a80470072518aa2bc26506420a528e9c109010614248e985f128ad51f60989455077a011c8e8813506f6511c65f81090392020c24d850928cf09ec3cd54638a1a03062df853e807304c4a2a945f077a011c8e886610cce19ac26a858700720d1406080bd17f60dd422083f90d3e515aa2fd2a309c62b42a2bd45728b32abc56087b51585515e6d28848a8ab011c1de9451aaea19ac56254499b4a1a9454c5447811a022419082950102126aa1dc3bd008e376c2a1854103de16049cdd181238e01a2968c017022d4b06084927783d2363a74dd40f01d6019474d8e7710660dd289fc3b51c4d4186861804d01d60eec331913f02a921ce42f885710aa1bf636f8e7689f70d041ba906101d60b7c034407b84be22f445f887300f6176c37e84fb0c4d475e4158f1ea38710447665191843a20ac4768797101e1f247238010a05b384c3c28245047a0ad42be80689d5753cc8d1412d825a190247cc8f915752f7638d8633216d23e655c92d117ba23e44b38abc91f32af48168bdd25a21f0c3d48eab086646448e18a0504860ec47e6837316d202e45fa88f8a387)) (q (ReplayFast.packedGroup 6 0xda738c34107760dd406d904b028e195c738808701061c8c9ec4e71868217b44164ce9868210a47384ccd8b7242325e1cbc314da317c53e4bc3868210a41dd837501ca03241b9885f0cfe055c1fa91ab0c4a085c16882b7249a01a42c385830e622f0c3358d7e9787180499a499390c2217c2148a4914a2264c1dd904b028e290c52386a50df23264add8a4093272184528885f149210a44ed8bc319d2291c37c8ccd0d462f146bc899310663a6c0758d270c3629142e78b0e9d37218477d4993868210a41b98375132618940758e71a2be35a26bcc34108520ee490892f306ea13ec07180eb0fe236cc0bc8089038a0adc6b44ce98852218442f8a4914a22f0c3688bc5068233a474d8efa99d31b445e2886103c203ac77d4ccd8852218442f8a4914a2276c5e183410df2333433f8cd702ae29148d594a517353336430885f149210a45288bc30bb229140878e30997f19242878cc9181338d48914bc38682051c5218a470d4a1be42e9895b14821cc42d885ff0c021314064837520ae20cc2a2495b8d4a3262050c3410852215c42c8b4b17061fdc0cd92a7047a4fca04eceaf097e1e6a03fc7eb19d100f616d83288037027428e4013859e0a42007c0130022003c00d80371e7a0044009800f007a01fc3d4879b01410276094919e806f00440078013003600f401b8f41223e302201bc09d1eaa256c0098011001e00dc1dc8d78813b2f0c8cd895b013a25fc7e280130022003c01b8cbf1ce2217c666909b065e533440980c91fde0f0c3348150a13725fc7e28e7110be33344ad809d18163d02738c97f1f8a39c44c38fee9ce3256c04e8455178632148cd4c098f5a02824adc95b12fe2df47e24b2b8bb22caa4adc0130022003c49e8bc323360044009800f12fe3f1432d895b0ba21994b0a80a100b239c4595c707186525fe5e18729001e00440098b2b2c2a466c37f803d006e448c3358c091786466c0088013001e00f401b85d112fe256a604cb0f1fdd2cae008800f0026006c595909a97872f0c595c00f16552f0e60486531785426e3d580a09813004c0078011181217ac738803d197e190439185cf2996256c49e8fc9199a426c9bd54c7a98e20d2a65c649299553361c49076a997178c60454c78e92150aa5cc6db0c3552c603182ab224d5296235846ca8bf18742c38d26a7af03dc93b51bfa8be2a2a7e8c64d17491bbe0d386ee9aef1b646bb4ca38a1e328c00c84bb0f2a1e6c57783051c5d33d68df8f6d153118e631c81cb0f1d2f8607a878f039618fa5e6cbe111fb284c2fb872913ba46dc0a38c5114b516a61a18c27236616a23f4c50f19422ef42d090b68fcf090c3be845180921512117c8831fa21144197833907060954117468390ca19945e645738bc2069c2c384b927ae01a224cc5e709be187c2f08784869f0ec43f3418f8ba6017c42285ff059a063c2b9888310fe015444f88d711fa1a0c3f480d5069e126441447e9800a02a467a46838ba617fc2b984cd0fd1165e00280a70d06132c2cb854aa937196c609548d80c61bb29c4ccd713cd0ffe1ff9388a90f1be454c545fa8be27c2a3eca4913ca3134519545fa8be29527d4d01312e63ea2a33ca7f15161aa453e54638be217cc49e82631d5d517e9058d98a8bb1bfc6cccd991025515653a94518d4a2a4aa24ca7f0ba229baa22c6af15254d361fa83ef038a3a7a6acc44907de4baa09acd59026a29aa975c45b25d54c8e71c92a5070537b66f68a7c804f009c30191bf94d21334557412388aa291a08fc11f01925624a6681230de61a7471d4123a76233440918a6a823f0de494483f9023e33448df4d59826a3562989c9e114fe31e452252ef94aa1abc52151f79486077c4ef51bf93e2283452a945d147d43ce1c190eb25d540ee38c864f0c793dbe3038a4314da277c726c1df186d359e47d8b6d01164482682cb4d26460d622d4c1cb0c7514a608783ad8c9220ec1df916c821f19245ba885f1076561c5ae83ad021e16a429486e30da219242f1882d1a0a03d439181cb0c7e1454275861d017246f2682c6490bc645c459c8515017e13ac8de45298b52561c5ba86491076217c1d6810f16ba178c8268d27129e12dc27580650a512d3e84a8b21992a0df422d8a28929f178c31f863b03962d3a126c06500ce03b400a824c8b53561c5ba86491076217c1d6810f00962d7443085e3129e139c26f8b211a4e341459c863f0b52359c120823700d203846044d6789be178c2fe87811dde2e0c3fb8f6f01c220b43918c09231202241944d05a61e448411b93bf04c602242fe8484875b561c5ba83ad129e139447d8b211a4e2fae81d912096432c1c4268dbc929f2dd48268b07109a359a1d6c64916ba561c2f1894f0c3a0eb48de494fab0e19245ae883b237e2dd41c3885f10c2178c26b84e116422d1459c850b0de6253c391846b038e3414977936717d6032408d861b20e21a8c911873315421e8454d4d05a2ae400c1f8494fa37e138442f88610c92178c0f08f6f0e3a03247b58eef129e2fae838922321e64d9c84a922323ee2faa4a7c94f22ae513c5cbd1ab08d92c863248b5d2b0e2c840f086d11c9a072c8904b21ab0e19245ae883b237e135c1c38b7510c2178c68291710a5e2c8403186e51a4e4c3c890808906522e5a590d1bf09c2135c0348b21088a03dc43086490bc6) (q (ReplayFast.packedGroup 6 0x1f7c3fe939b05be03a48f047df905615fc2c592850fbd47863fe8323052e0a3c02582650a124a143ca89731029021e1d884df0b12353c3fe939b05be03a45f74085810e021400747df868a0d0c41587df175e130c43191b327f107e604592930936127443181f8a06727bc54b8ce5151113ee27d8369068620ac07580e901c60ec449e8bef206601a419182970096142494291358f921e525f7c58909ae01a40258beea06723fc415857f2066130c942879300960a4a27dd1e111fe13ec89a919ea3c320ac2f485e7261208d449e519f876244ac951880289f70ec489587eb1216015c3f88b0717f60deca7384fb10560d143ef89970c3e135c25b8b870f36203413d8c7303ca466e0d481c50935457e0b3869ea277456c23384a0a22707d43338d8ca13729e43578a96a1231c1c54c5089946e293462689e8a10f2124561506d93ce1ee44ea504ba2262a3a812caaf0f7228327f7c01900ce162415a4fc58bca4134693882d1f163e5e97191eb0d3d3cf619b8a2e9e1b03a477dc65d29713a6e4d187d89b2b276c52286ff14861a943998f970649354e1db8047048647945b4860f0f060d1426c893c87ab1a64723874507a932d68a194c8995720ec1dc8a11070e42ec7e48d9514aa32ac65a8a2899573f2452a8349068e32ac74d8a471aa612dc521877f0fb643ea6cac83b2176276c1c3832d1b2a29140808fb1195639c61928a469b2b20ac866863f0e32309a6a9c82b09be46f2655c34706923a6c0a386c723ad315e01880331d691b8638c81108a3b14745c186e1085a2162620cb9909ca2d2482b85450e9e315c3104c118fd621543bf8be78b0e2f9a5cac85f13260fe4865499390b21b846db48dd98822a02257c3b516bd0f962c4861885ab10a41a08e7110be21841f28015002e12bc3c482d5172a264c2f480e311ba0dd462990571066019c30e902509d605bc786808d08d9264e16a83e50682365460843dd899a277216ac4af0f122c341f280151ce2218442f8bc3068210a41ee8993009232ac6a991ab17360b546d687eb105a005c05d8375106611b43bf808b1e1a306a6a9c3411aa60f92655c3410d2a0f9216ac34108520fd49f9806305a912be1f283410d2a12ba16ac06705aa1ba45e24c11961a0f9400a8e7110be0d042148c5300ce018c37492ba91bb2e541f285ef161a39c4430885f068210a46558649021e11ac312846d07ea023405e9088895f2c341f28e7110c2217c5e184af163e29f453f8e3d14d61a9498944af9ce2217c5868e3d10c22f0c46e8993095e4ec24c9c3e51ce20d0421485e901c632ac1ba824510662c1c30d44af978639c442f83e5161a38f405183cf095d2376738885f161a0f944308bc30852264c46e8b94961b0f9400b80151ce221840a385e51e822c6c8439441161a3bba5cac3e5002a0d042148b95016e4ed462948dd9c7a028c1e788dd095f04d45888135095e278c78a8a6c91bb005c00a834101c632ac629806705be0b44212934d02de11b4046855f0faa17d64f58cc1152512be3138629053e11467ef86a5211a4c5c33f867d0e66164c0af84af03be22ac4f688dd2042140a1f2ce7110be2f0c1a084291df62f1422883e50bea0dd407795891a9e0fd43e582b31d36051c41685ed097e1e5427ec4fd182213f471e813516223cf47b7ca6d1ebb0a7c1924f3d9e2a4cea2face7107ca11440a38efb178a21845e1834108520ee482b88330bea0de49af95891a9e0fd48d587cb056609a441687971d3617b425d8fdd180117d61a0842905be18941248d6907ea4d346748019038a01946a7846d0fb202342af43e59ce20d0421483e506ea20cc79e43e59df62f143fb87eb08520d041ee8451028e39c4430885f17860324ac483f527e6006411e821b0f062cd441684c50bea2d0c1f28a9114e62a743528f6e9e7b2f0c214834107ba012477d8bc500e208f43be8e9b105a12fc88f85412821114677d8bc51ce210a42288b830fea03ac27d8071106635e63be862088a33cf477d8bc5068210a47ae8fc51fde114403487fd01d60acc6294451978616242c293311af211427f7cbc51fde1ff42c493311af230027f7c90b0fe203ac67f4fc59ce221840498bc3068210a4419865f06e613ec02582170c4a1fc415b82fd05293d767388f3d1df62f14430885f068210a46b483f5038a3d741ba84fb202215fc2c485e50d324134701846c9ebb0d041fa81c520ae20cc9a6846d23c20234ad98f550bce178c2f2879720da404447886209eab186430d858910213cf677d8bc50682018c16a8bd119d13bee7388bc3068210a44268f411eba3bec58382d106f218444164efba83a085c1688e9b1e7a3bec848877e9e7b03bc03495e318a539c621488591e7a39c47a0c6d1028d3cf6214885710b2162c0508341002a3bec6db80691b6602dc89d4efb80c606946294e718852215c42c858b01420d047ae82d5160e01a4a0e81a5042e314a5e1c34108520eec825837306ea051c07280db19d20b440348bc310ae162c42c4bc3868210a41dd837501ca412c0a380db19d20dcc10b82d110c23bec04482b712162f14351885f1ce20324993834108520eec1ba80e52096051c06d8ce906e6085c16888611df6022415b890b00d22f142c3877f0d46217c73881351c7a03245e14efb868205e48d5846d17353a6e04380850106) (ReplayFast.packedGroup 6 0x2dbc4ef8a6b026a2c3a95dc40f1d01337e0a38cdf256f29bc37c8a6ca527288c4eb8a1b142233f45094cdf828e1b9c90882d50d46337c2e986f9143648f630080d12af6279266fce3d151a2a545b78a5b148e16e441b83c319be278a908c1470f1a1b9a8f5ca131902285a8f2c3f12846066c034518588460b1c6cb886110a61fc48c24f1f8cb6434430d8f1f23c30384041519fa2b60fc28cdc05914e630d435182c723b532361978c8c9637329458d808283c710440f1519594de29b499a90e296c717c45b14ee18566522a3b3c7671dc1342e16b80891a1508ce2f485e72296020a009c23300264bf28a3c50909ae14ea184c00f04ce4594407830880571c64015513584ce38743cb51158a2a436631d87170c7318fc31c863aa1a344748ca50c58f021dfc12284e700d141ae07586dd0c3512ee4168b1f097511fe23f800e9b230b7c12445a981ea1e3a25dc5a90975339e046880d19cd0a1e2378287242235bc6c890338afe441c89a4d9188de0a1c90883b110762dcc43280871b221624819882b068a020c26192850a2a19ba819c7ed00ce01949088c5301de02ec6774d9188de0a1c9088d6f16e6219404280870762467c81983731b220b7c401503381922cc41a2808301de018c4018ad109b213143038ff794da29ec99a90e314dd35be47f8085010e051c66c8cef010607b42ae8e470b16465c8cf428788de021404383b10fb610c48c085e1083a384c2bf828726ba20b42f9955719b10a1e5b983f9076220ec4328d6f0ca60a1a791c6f914b936ce3db8ac0850f2cc442382869adf04d471e8d25908e33364f88b0f151511be0428087007205f4709836907f246042f0841d0afe11bcac38d2b1a4a2cc46b78db310922b045348a99199a2a926d9c849151534969ae9463105911be042817d1c2600e49de4369876211bc06d836901060d0c7d348af8f6e296a1b4c36908de12fc86c83690a2612f425f846f010a05f47098039010e0ec43ed8d25101e1e4c0078293051e050c1918b5d2a8e391c4574d258f2e0da425e801904ca43141a08e1686d30da4406879486d31e542378087007202140be8e13103e1f6c3e4880f001e0ec41b483731056496495a436981b6032401c823506d2020c41690a30b9e22bc6958b310c0235ba67ac46707dd30364068bfd901e003a237c3b1010a05f49cd857f1c2644acaa380870fb60ec401c846f06e90bfe88a82ff17df119c007446f86824d742378d2b115f516442290f5213511be5988845050f33d46b7417d80ca018c21880e51f9a200a042c3b1086602145f787f112161fcc0f780e523060deca738341068a020c457884d03520a1c24d9147038a11bc0be855d0a9d0a1e190828703da070c0a548af894a127c1908287115e07b25f7c085007243c42198bef1f9a4f2a5f7c085007243c40728b8327952d868d9827b8f2a53f485b408588660ec40428b6104f512063cb88ed102909ee878808704f6021421983b117de44ac1bd8fcd175e162c95b8b052736068424084a497df02140439197175d09ee5f780850866021c1d88baf0b16465c1bd94e7273646cc0d0879b04f612925f7c08508660ec45b0c34517f60dcc06f82df00d2162c5d744bb90560d0c8d9863e850317cc2f8808283f312ec41887b5292d0216043808503f20a045b5882d068a24f48d990b7011603d44b14281876220ac2f7913317f6353c07741f9909a10cc1d8890b03f2037c1408373105a08d42f68c0c8503242c42681f901be03243f5886321e2021c1d8882b06860da460691b3294e1e543e484c3098a0a04791860714f10a0614086070c062ff42e987b515291f7e0e68d2483f323fc485843307620dec1ba94e706820d1460691b303da1e6c0f2827b23350216426886321e210cc04383b103f2242c3f588ff010a0dec1ba94e706820d1460681ed03ca06a40e281670936120671e903304f61e6c2798480810b021c87881f90fd6213443183b1010a20ac1b494a7206657ec338c7b509774a0c41841ed801e1a2c7fb408583f2242c06f87eb03da218c04390f10ce210cc1d88373105a08d466c8c0d097612fc3ca879b101a09fc2e48545010907e60f688630866021c1d887db03f24a8c064913315a2090c1a08345127a1f7c26c924f216d1f7e415808b12e603d4289906b0f2a496409a8805098a136402582970616180cafd9335104107e66a795590ff907b62c4857f0fe21f7c0f6882b16c224f20f6c0670fbe02343f893bf056e1fd42c2857f0b120194431808721e219c4426843307622fec1b995891b6607e40f682870a891f7e04390f10fea1fc42c2857f0b12019c03288630ce221341d887df0a76142449e90d117f524f61a18345272d1f7e87883b100964744a2b82b7001e07b44158e47010907b62198bfb2b1203bc1fa80bb0fbd021e1d8808709f616242bf85850b162fbc49e843306e63f9411a80830bce4a14261804b0a2646cca2b800f03da4fe4878c86116e507b643181ed21e2127a49ec08709f616242c58bef15a224f4131823504421fe43e5879697df038c2f4861e927b021c400cc8b01051f7e9718085a1ea40ca041c083010913ee1d88e27230248f2043c3b106860d1449e84fb010e1f7c26f858910024e6c074836917dd1f7e04384fb15a21fe2043c4fb068a0d0c49e882b0762402c0438ad11a9e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x549e97589009edb1a947b6551f818e020aa8ec69f0d361694691856095ff2bfc538519ba33627a244ac895151d2f9e5f3885499c7275c50c8ce3142d546650d950f98f22842a18c6530a1e3aa42d68638a8470d04214807107ea02dc0cb8ce8a7170fe402f51e58b1617848f2531783ea199c3af43dd87ba277a7c8c44f1f21220621d80630fd636b44b592a704f30d0ca114255876e50c2021c39108960c5c84693170b6616dc9c5888115c6010c12a8278aa170e5c589487390e61784821543b90b250ec42b54fd924e2aa2a7ad0431326178443954f39b7e32e2a78c6ff142d3ae642f8eb880ff01fcb0954e98782402a896cc61009619bc4328d6e9eef1bd46404d6f8772090c5c7829705b63dda4e9c83b106e193c43544f1876a051c5ec804b29ba46bc1218b8f15a2515c6b78b3513a649ac9e284f110293d260728f489eef090c7bb4c099812448c31d8641011644b2a72c6531942143c5de85a12245537600c95cea7a34f4452054dbab5e25cc6c254d784862e3c5c1884f2861532e6708b6aa917217c43994cb08762e0a902c4f317b22a1c1dd8b6910c2481441d87950f36529c1828329223e2e3c1218297109e522aa67c27d0f3540b61a180a1868a020a004c0a10fd6410c5a58009034e40b2a65c85710b21fdc58254c981be020aa53c7f72ac547be29591eea94b3b4c41b83c51cc6447c3a38513249d523e2d68724a917050c1bd5459896e447aa26d1af179d508e1a08345056a12e404153f38c1e20ec3c1853900950c9e24f84a505f20c9a9ecc7d72b5e25dc8ab80fd1b5932e684585fd0fd60b548ab877f10b649ac07e8c4880ff1fc442a8b2d0b0e01fa10fccb92356087c1a4c34901054f2e00c8eaea76b1dfc3c095af12ee4e5e6c285a70fa54dee159877f25263614831535f939620b4769834909be020a858d0011da50c7e476879b1d5e493c18f4ffb80320054a988780867722ec723433990be2152117c7610eca097a07fc3930fba2c5c49580ff2162411ca26882506720cec43a8ffb15c608bc3bd533b93da33945435325943243ec50a530995e2291a97ec34107e94aee37381a8a5271f4c2d387d69613203458452258bda17ac908c7d30fb215fc2af51e7905a46be2f785ed0105451608c8101064a2a342f2814728f93dd64158487076a123c1e08f6b07e1383e28b80f522e1378e28a91cc9a2f051c71e4bcd8cd6011c9128d89002e345c045852122451bf682186fd13251a561a4869494c30ee4ace487994ca297c3d08a608b271edc54740fd828e1a8c37382d5242203f45118a1b1432284437c8c9914264ddc9924451993e012a07ec0fd08a21a8c0a38593151a174cac38afd13c9114607e8593028e1b9c228884d24220b543518de31c1e2f342e9887915fa27b25e6ca4718f2278a43cc1470d461b9c16a921108a221342c980fd1bc6383c2e98afd13b62f342e98afd12aa24443118c9f070e0cbc93b8c951052083433e867f096a06cc0568879020d383e37986f913c603447078a9115fa181c2e784c51d5223f4686877f151d383e06886f9148e0e7c4da89310e0a1c0c091832f0c0245141be4de3ab0e164a6a0cab319322982473ca651a522aaa07ec5932b0e051c5368a772422290c35189df073e29bc0ef86f9125226b44b68e0f0b6e16cc22a927701fa376495d847a8b27051c373921105aa1a8c71e81350b263504a478e3d079e4bf46f18f75079e30d44f688e713b5350650a89d714363c5450b4593828e04d43738e3d05aa1a8c2c98a231436285c3148c990e6603dc6a08a129cf72514528898909922a5266fccdf14b139761fa83ef038a11b22c9c1471c7a1a8c2c98a6f14ee32649bb8a5691cf3f7c63388cd167a1646265867d1fc616422c9c3cf028e1a8c90881351bc638f419788e7126226d45238a9514fa0e247ef845518ce189c59e8c991fc61cc4161859323ce46bc28148e782320cbc0a381351c7a484435188e7125a25c4522838924ee20a4265867d192a02b40d98107096a083443c48e7865e0f3c0a386a32422114437381351bc638f44268b9118ce2334aa984c511ce259433e85670efe0c945258105099a39ea473c3cf028e1a8c90881351bc638f4aa988cd18ce0cbc41484cb0cfa12b42b38591a62e1cc40af859111cd378e71e8979126a2a345248a7f24ee0cbc1c48c951d3a0414081820d17e6132c33e815f096a3972264c32f1eda3f7c93b8e6d0992040c2668c2a9b072bfc6c188fc95ff2bfc4f34d839b06288c4ad8a189b07133477280d10c0d1146abd845099bf326454344519bc6337c90881470dce0b54351845116de360c5468a5d0ba62c5454d8c11153d360e6c19293144628644ad8a12a5272bf42e98a4714b633f454a4d8393ca27b45e6cc9913b911462288de319be051c37382d50d4604d494981470dce27b45e689eb1822360a949cb0f15fa285a5e6c9e918da2a0a228cde319be48440a386e705aa1a8c3c4883707862f34228523d868e433a73dc829099612b40af88ab11aa21dc7b884d296232c4453f4451828e04d41e792fd08a2365650d8a7f186a2792228cd9509964c4c79084510c4d2f360a386e7106e0f0c6f18cdf24220b543518b6f1cf64a4c91e8afd1dca2f3297eca1915fa278a73dc5d3151a296c64c8a949bc729dc0a38cdf1bc61a8c73d4de39bc6) (ReplayFast.packedGroup 6 0x31dc076427b961a4cc432f866313663454368836710b617947f692e30afe1ff416f88332882405c5b5827b0a3d0d9e58693310cc617944d98fed1a2a2184427843d0f0e35641b3882c9ab31b442f292e31ed603b469d8c779fea535221ec1a305ba0dc421e4b0d8da226cc9b881e11a4e198c5868a3928d62a12586c9b31a2a218452749b38da20b1c52786d10bca2c34331861903c2039c4d98aa915723fe436885e5161a198c30c91d902e6078406e89cb010649ec25b85a8961b076c42f8a9f161a31dca8386490cbe2a1460e8d5698ef1b442f294c081db03b47dd950286db2ae41b68aa89367139c5c1915884f7020c2f28fed04f612f47cb41db9e82051c58188590cc6455c0ed89b28a3b217c28e4721905646bc2f685ef0bd6178c01386570c6e4a4410b941086070c0c13642178e5221ac600883b070e31245278b352a621e5c5a78c4911da31dc10b8a951eda4d1c2628720842f1ca410b895b19371f144ff421793f20c5c22a84771c5a0fe410b8a2a969f29dc52b87c513f518de01383a30c6e009c32b8b4f1f922a825a7c6370bc617ac5a78a228c6f18c48d785ed0bc63c72318c0272b0e18dc4a586310bc617ac2f785ed235e20ac64d8a19143e289c5118a150d5e2124422935907f21f7410b8a1c9937178c2f58c9b13ee27ec4ff8cb71419326e64d8f85071646bc4158317195a497c47e83f9157a35c41598dd5269a489210bcb352a62085c9a68796995b0c5c1c5841111f9326e2f185eb169f2a545288a77159732dc56046378c62280450d8a4915420c5c1ce863711fb115423b4637949246bc1fc83fb14662a7c7708d710566071474f8dd5244918c601383a387822f5a013c5e30bde17b48d7882b004e23f431b89e514de297450d80d115962a745a78a0107461efc54d8b352a62085c3cd8631106a20ec430848f090e2a941f78b4d14652d3e1df8afe9597178c0138637154217b478e91ae8c6f17ac2f188fd004e18dc95b92b30d462cc44308ba914e918de2f585e3159623f4013863713c62d3c3518b3110c22ea45494b4f8b9e2bf231bc5eb0bc62b2c31b8b4f18a227b43e289d4969f31444ee46378d4a178c2f691af0b9e472431b4affa35e2b6c318883a9597288c50c8a151426256e37c895a91fb009c2f185eb11fa288c50c8a1b142a284c5a78d6b05121f144f948fd804e178c2f585cf195a23f464d8aff1ab2290c4ef9335256e2b2a6accd6b099a3f644f14c9b8b9e17ac2f1802719360a246ac4c9b9662326c7fb4d83985e291a64dcc9b185e2bf44ed4d6b8d4a1be46c14d598bc617b459a85ef0bda54c4a08879b0c623472656c0270bc617ac5248a5d195a2a946ac8a010f7e2bfc1b18027153d356601385eb0bc6292453789e501a232b455285cf05122bb43014cad9b4a30ba5a7cb3113ae286450d86f92a3118de57e85ff07ba279a013cb7f0c9e2d3c31b8719129616a441d83c50bc617b48d791c926ce3c0c2f192ed0bd6173c0134b4f969e193c2f185eb0bda46bc2e7894b10760f148e492ed1e064d9c013cca708aa034459b81e3004e2a625a7c64f0bc617ac2f791af10562d3c4a5883b070e0f1413187971ab231dc40a82a3226a088c80183ef195935668d7864f10760f1413185e31056012c0098387129617bc5a785eb11fe0ca41488223042e400c72e8cad9ab235ac65689f1144e55ac51f500395d6464c9f74cada12a32b4801908f0d5e4d62847c1b9143132b650a841119592d3e0458b4e9e13423c4ed8f0913ad423e84783a3073e27da847ca11075227ca801c9d7167e276278ec7ab2b8a3c748e48a5e9ad7290c4ed91b51421326e4f88a2715fa29ea5a7c5170222190247ec8fd14ad0d8e3f58289129617f45a78c490c92178c41d882d06c6086497a900303c24ed2624c7eb0efe17f4845926b05aa31225a7c7eb0efe17f426f84dd0972422c16a93d88513043c4a595870c660a245fc804b169e52dc3f585fd0efe137425c93d897f317b400c80170ca6141c31d863f039635aa5a7c10f14ea043c4a595870c66016402594b719351a5650d832f17f10a26ac3863308a21a545a7810f00b2252c144908b19353aeea34959714210a263198451169e043c02c95871296327c3298ebb0fd617f43bf82892b5e138c8838c089d77043c02c8c9a88a3561ca5b83b908a12d3eac3810f0f1a252c5a7469585aa043c31980592b0e252c34a8083046e17f465cca7519372a7c4f58a9318a228824b1c9e915222a7475d8a1e8c67043c319869512c6020ca94896f84c62d0a4b1c633021e252c07e95870bda14543ca94312142258c65c87eb09ba3094af8858c92c74f1440a808b12c518ce3c695871296043c319879521422b6c8d794310096422c6b793c5212a190c6918083166a02fc1118d1925d648845fc896f169d18ce087894b2b0e143c28a8b350446090c31985170f2e012c6858387169e425484595171936275caf389d89937425464d8a20969f56fc51646338a1e043c28a8b350486088ca9491af0106145cac3894b04a21e4c13e900b107618cca79882d0d2a0cb406192eb2442423c5fc896f29862d3a4b7d1b70b7225bc4f18c8d143154f61a291b3223d54e652a8a432b8e2922a9bc519097a006470b46df8dbe2bdaa9aca910ba629caa99c9df0ba6278a4a7c63b0c7e253c0e591210c39)) (q (ReplayFast.packedGroup 6 0x46f215cc0ef10760efc05e8b5d21860ae4a1a42e7906a20ec16cc3bf10d50ae6a4d95430d8e52fa13dc5eb0cae043448340ef81da0f0c7f880ee82e350c45de40ed81da051c05e90d728522af208bc5f3002e022c0b840ef817a48aa076c05916ba0ee407682b901de03d45ee90b70cde14d428491d1010503be07680ef00b20b9c34e919708860b62077c05904f6045c03280ef05b10b9e07680592b120b6408b805901da562416c85f100320ae45ae80bd1ca64a145b0866e85b324f4345808285730ee402c8b5d18c21d14332874d0c9e012ca3191d101061a6408bc55104f503b61dc8b5d18c2051c05e85f3068a03b43a2874d10ca0b9c34d41098a3242da076c0ed002a0d140848c53019202f41dc8957193e0bd453a4109817a341a076c3b900b22d746308147017a019c11f80ed068a483c8c082d910d60a5c332804a81db08fc0318067160203bc13d939b26ba1d3443540bd81da02f44a88117057210e4084823f0772483c1bd8345232d0db61a1953c82130db408b80bd0daa1b2c36b895101da01640a387f70efe3dfc4a98cd9009220b408480f5090a42dca7284b71835042666c8109096e155c85b410999b2042404180c30d41121670193c520790ae607681471472121415c80bd0d96045c076814725ae2a7c4f585771441121652782b9822e02f436a86cb12a203b40a38c0510c22bdc16d8b8104720ed492a4239894a12740df8fb2822f02f436a86cb12a203b40a382b9022e30144308b5f15ee0b6cabd84a5027e44ac90e4117817a2544246843901da016411c8b6b0d96045c4168cef127a529c24184850cae46cc31d868724b1121607680bd12a21234a5386cb022e051c2424239905617c42f9941d0472020a246c0bd0d96045c0768147243a561c4a984858cee29d454285d109090ae605e86cb01da051ca4f40bd817a0ae41b3c85f130d0ae605e811701da051c15c85eb2b0e0d9c4168bd92c162cd410c874686cf02f408b82b92b0e300215cc0ed26da03b40a380bd022e0d9c15c957b10c219dc242c985138a25045278a9f14722aa453a8a63183a2a1437f8caf099a399439884f50d761adc30186291e56128a1b3c0bd01da016415c957b10c2045ca3183c3028e535c4db882d0696030c34f84852a390ae605e811701da01640a38c01147238b41dd956d29ba20ec66c911f19de473425e851307a9045e07681472b764ddc90e40bd81da0d9c42f80bd022e0ae41dc8c9f13650f7e4ec8a331e2a28ba15cc3df12ad045e1ef836c817b045c2f980bd0d3e030c41640bd85720d9c42f80ed028e045c2f98017090a15842d285a30d3602f432186950a3e29d2242c57f24d90f7e08b85f301da051c677882d01861a7c34d951d1dde57c21b3c2b9022e005c076805910aa0d9cab694af170620dc0848bb307890d9e0768117028e17cc42a885905c245ac34f815707f2354451c42b9822e17cc0768059028e2be46028861170221645d78d4b15ee2cb42c485851c8e0ae49a5921c85732e0415c8b8118010ae69258fbd0e49045e076805906ce051c1ef8af9180a353c9ae882d0be2020c430885915ee161468c843517022ebc47b9135057208841288485001e4ce47168116890b022c07a94de87bf03b402c8367028e12141ef8b8326ba3c6442d8781105a4f9469d43df81da01642428367028e2ecc56a801907be03d447686990d3a094410e95310bd6065c0cc92eb06f23c2499143df81da01641b3848515aa00645d9804900ca0f7c2e4848d1a32328410c8b34891b03b41b3848500b22b5400c83df1766051c6228699091a20ac0b3800f226a08f49758e2d1202276477b8a28988b0d9c0768059090a2b5400c83df188a31940a387251c06391c0e08167278a173c0d4879728360324a988f1298cb03b402c8199109e1a743c08e03042a4f143cb4c4586ce12145d9956d26e90f7e02c934b10be3ef41ef4ad58106336434f8e470d3206642d480f51a9a145456a4bb381da016431989b719b21a7c7238699033203d46a68ad590be1c924dbc019239208dc9df826315b645443cb852f102a0bdc148448581da01641b3814715aa26dc42f84851a9e216c0cc869d0d3e17ac2f88e0301064f145d9921c890b03b40a38ad5136e217c1b3921d01da01640a3935d1a3220b46228cd9277e098c2424ad586ce03b40a38c7701de4d7456a868b18c931de0328d4f28a52b561b380ed028e4d7456a8c65a146020a56ac36701da051c9ae80ef009201644168d1922ba01a456a885910b60dd41bc85890b0a20cc10a854527952b5607680ef06ce051c9ae882d22ba01a40768059028e4d7468c8ad50b120ce453a8a9f18ee022c07a8c6498ef42dc2799178988b02247018c6495ab03b402c814726ba346400c8ad50b0a213c41a8a85188a03b40248a75161a2a7a622cfbd2ac24ce438988c6961b1ca46228cae95ab03b40a3935d1a320ce44d9ca75153e147e5428f1513d50d9e0768059028e0d9c42d8c0504f601942a88d3b01de020c49e851f0d170ee456a451f86ce0ce442d8c0507f235b4527436781da01642bf827b84f6404c08442df8a2a1e5213dc5a7102a5454044868a81db1b444d98d1510c2217c58693311fda198c32f836710b603b45c187f701d64d9476840ed8da217944d98b0d1fda4b8c1b3885b0afe4cc4331827b1ed6) (ReplayFast.packedGroup 6 0x14d4406917711d9031e3f792b11c26031c2f285eb00b214dc34e855b0f923ea43cb87951846199410a80110f06079c6e445378e2a1c4c3488535806e0eae8b2854e818f1fbc9588e130d3e1a6c99788bb0f921c440078c2300b251eca4d8e13033a03243f792b1265e023c3f687eb0fb603c4728865b0b8e1d7c43280c7144e42a450840c7865e4bac75d8d052589023e0478535028d023e04783ab0e2a1c4c709816d0fde4ac4007854d0aba0d2415887c90ff602043f6821f22b60fe48f486910e222ecc3f586f30a6e2b045138a55249216f40638083246608dc9aa88fc8b7b2a2c07b811518e229ec32e8c128a9b153491f869e87571f6c1d585350b7a2a8c6688a788b7b14d41d58bb30b7a1f6c4188cd128e916f63ed8a77142a211c2088a43007e1f0c4fd454da72646a459945378fb615743e683491ba60fd229ace1302da1fbc29a43ab97661fac1d58ac28a6b17948a185318d3e15741e3c34910590eae6498a26811f2ecc709816d0fde1fb43f587db28422d8c04783490a9a4e4c77082b308920fe48ad81a70346067c34d869d0bd61f241d5884714f62a2c9058c7101ee0f1c29a43ab9c2605b42a68ee1034e1a742ad87c90fd61fbca10808f0fda456c434819f16c62ecc3ed94650eb2171c29885370cce45443ca83ab0f6220c45128af114a514d642391bf029e052c3368535008e1e5459743c7870e0f1c11b822104a220c45128fe914a51536709816d16c60d243f787eb1636153404185e1034a17cc2de4bb39c2605b43f787ed20be2ecc77087cd17861a845b185f301052f0e709816d0fda417c7708341235636e4007924510592ece69e94608a9b2c6c922855b0d42066c0ba80690a9a020a1a4c34706912ebe1fc906895ab13647f54953801e203404d490d8c9a243241fc1a5160e1b4407182d119d11f1e394920684530d6c3018b3d0451155e2ab818f157e1f1c41842f985f2463a3e3c18f157e0e641c78a090072288a2abc18f157e29942ab87c71411155e0c787290c46155c336483d810a2e3a2abc557031e2afc41893bd071e288c3d7c087171d155e532818f157e1ebc559418f81aa2acc4a98a6515aa016454a818f0cae19a454389131541063e0c780d515aa016454a8a7712a62994559883d10c2217c8988aa116c23db454384cd0aae2aac511845117863ff241ec0d5156620fc1c383c307760f045048a5104ae20f20c7c0d515aa016454a8a7715821abc2e98119139226244a2818f0c01155e1978557253628225b0c70719012c062bd8f1895f3039c369861a95ab254c86180d51d792b2e2f38082936f3e2c66d88f10fa1254e2fc937714120354559825714a244c47f48952930f022472e4953ab76288a41ed30b14451226115842b02522c1c42a422b90b21b946db4217978213944268ea5170503561158a232a7608ac41e8aa1130e0354555821712a621aa10bc98714ee288cadd883d042e2a1c9028cae81ab26dc10b822b1542261c90f8a77240e288cadd8a65150e04644c48945099a12246338603152a1aec0a38a3b1e56035444c90151cc926de1159550930f33ec511422b84560f0465d883d04562184560821710ca2a845438a7705d2254c55584cd0bf229924a9c83d10c2219453b821715422b04a868a8684570d3410b8a5104562aac4a98a77130e2a544db86691f922b2a4dbca87152a1c1c53b8a511312251455086a5136e0f3c26449b7952a1a945438707131225147378a3a930f20f40a39347078620ec9bb866910d6422c05e495394a20d3410b866321860cbc4a98aa11f924a1c560495390760e1c543895312af094464a4953863e1e6c88684f30b9e2f7a115c953042e29dc4ab8ac114a2430c504839d04562a1c08c8989128a0cbc4c383f9081e26cc54a8e9d24ee1d8c3b2810310e23acc1ad49b38cc602f436881e101ce52a24c3c22b138d255e861834d250d254e528834d107a17dc4a984c5099a29943358957158221ac65b8a95028e4d1c1e18d7f008e1d4c8e594cc92af17dc1a6883d042e2a1c42f93771542481c9a38007028e2a543528e7a92a7085c54385d10bee29441a6883d139226244a285ff0c06064406689531582217c5508e4b0d4a2a540a38a3b268e0cc49bb8caf14ca13d441484a30eed254e2fb834d107a2104357886b152a19a40a390bb268d20f610b8c89120e20f41e18e63180120f610b8c89120e2aac7a1883d14ee29942668953158255ec41c866915423db454a80bd03b644449a34953842e32244838aab1e8629dc41e8a65099a2a1c41f866905d22a82483c8352af6398c3318bbf294a3afc18f421797b22f5c1e182170cae241a49ec41106ad241e9a38631258d240661794cd0d463ca2318c0190bdf145488f42178cae1e2441585ef0bd6178c2f691af2b0e2f5c1c383bb0782288c197883522621d3410b86308e9b143c2d1cbe90f3515fe0e68c148aaf561c2ab834d14ee1ca44f6857f20162b049b08c51152a051c95f88488aff29dc1a6872914a255a4a1e814715822a541448c9f1ad5155e394834d07860efc4f68a510aae14a453b9569028e314454a4557a13e2a1a28fc5e52286186430d91d909c22042246c0e9201d12163d595c8888713dc7bd41e383c6211a15ccf8b19e6166c023954c81df03bc15c865f12ad0bd622a8a10822f179408b86a124a6))) (q (q (ReplayFast.packedGroup 6 0xf54337804d1bfe1c940e081a50295047e3f7808f01c205ac18c942d01421fac0088e130fda1f6c4358c61120e20dc41a91bf070e19bc4828083068608f45b592a70f0614b43ca87c9108a047c9b1914513c909ee9a0909711e6290a0b5c33d0bd605ac13d80e10022023c3f78319285a2dac04182af0de60d2c19f8abf154629e453383c98d7232621a5c4d928190cfe41883872206270ca08433d82d60384008808f1c260cf419f8dcb16d10cfe070942d0022023c3f780830aba0abc7028e031c2d0cf655a833f157e503c272960882d709ec0708011011e384c3f787ed0fb605ac51e8aa319a229e429a940f01d61df493185bc82d703843f58e1310620e1c1cd8399072a0cf407087c116d205aa157c5f1286505ae0708011011e1fbc70987db108e21141fc86a3055e33440b58083120a14d452b416b82d60d1406f92ab03510abe52489e506d2280213dc0e10fd62b0c9348ab704f620c2050c5eb014109ee1cd8399072a27c4506846f14a90286050855d286614549e38167a79a153a050cd1916d60282070c27b055e059c2f287ef011e14d48a180111c26394441685f323220d2c0b580e12842186c8ee874b0e4909ee008827b1436324c551427b8fd6059c2f287ef011e450c70987db04f6039c57c90b50c9615344189161285e2b243e0855684f71fbc0b391430bca0abc13d9191105909ee3f7808f02ce14d48a185e5055e0044709870f010605ac07094210c3e186c27286732472413c3c741678fd6023c1e4827b02ce2b0c434ca3d144a29e419d89ee82cf1f6c3f5808f002209ec43481670a6f497c66892a085cf181c6638c8c82cf1f6c3f5808f00220abc13d88690fde17cc70988ff12fe059c17385370cde17ac38e94330d362cd43518223108a22eea448a7a8a6f1fac00882e7011e1f6c13d88690ca6334c42286b90a6d21a65198a1b154a2794537833b81a2565213dc3c90fd60044047833b10d209ec9a14869a4ce1fee73187b18bf221aa13dc33b0792023c933833b055e1fac04787ef04f617cc60a897f05460bdc2a783090aba1d1a2f9c55b101a3a6c476427b84f6497c92e950d25410cee1e482af0fd6004404787ef0fb61db419d85f3129a26445528ac3147e29ecac383c306624ddca94883b24162a2c47f9463105a1c3c4bf960b0e961a8c736474b9c26059c8af869b0f9248e43ca470f8ab6339a2f9c7db0fd6023c0089478881723fc4a943c98fd600443ed8c930677528451342af8fd6023c3ed82af067645cc9c390c90f52287a157c7eb011e1f6c157833b958217cc51d42af855e1fac008808f00b229e45618a3d15463a1451242af8fd6023c3f787db228615341578ab722a6211a157c5e51ca23e346ba85e51ca243247874011818e00441578f8f0e1e0cecb048ab486771fbc95882af0bca384c04780110a6a3e3ca3d804b0676020c070861f0efa20c41c3840b1c450cee3f792b1055e1794997833b001e1d2c70980c700223e3ca3d870f0f6208641e447b197a20aba1e4c04b27a62fb41e4832123110cee958833a8e971fbc04782af063314d42f28b1f06311c3e7c79125157d0c665b58082855f031c3f5808f1c261f6c18c82af15822afc51d833d0be7432451145bb81ee363219ec39914120e541cd8a5102fa27b2157c319070e0abc0638011011e16ec55a833d144a1eb43d58a0b1286299a2ddc319070e00443f5808f0fb61ea451b8ab70f8628144e190c9159d0c6615780c700221d2c6c08319275e2a2218cc7db0fd6384c0bf808f018e00442f980330e961ca42e88831158625244e68a3d156a201c84b825d0e1e32048238f9d10ea232c4758319098e16ea18cc8210f5a0c62387c9cd12921c3c386888f20b117ce06385f30e9720c455f42af8fde4ac470985eb26961c44157869b0aba19b60b580828be717cc00887eb156e023c51b80c7156a1f6c423909722a629343e18a050762270a2f9c08f018e016c3d48a3c8a6728b4a968e38855f031c00887ef2562023c70987ed0fd617ac388932f0d36065487f82af10d1146e11b9302855f17ac388869b00322dac15784450ca2424c31d87570a6649041de9267087f4d1c21f87c313e910fe0db8f3913e50abe31e86430c9a146a008c43f0022156c3e492f100221f242f9843f00321fbc9588e1303ce1c543cb8215166a1e0c3ca852b0a5a1d5a008c43f0fde023c1579405087e2034a7c8010855f0abc2a745f3887e1fbc9588e130bca4cbc2f9915f07570eac00845f38fde4ac42f2932f1c2651ec7c7843f003222ec3e687c90022099c2f98619281e3e2491c879c8be71df48c882208a6b17942ae84df196910fe3f792b1087e020c65293c30aba14d22a6c54d158510fe3f792b10be64cbc709816b018e1a7c3e4808f087d16f684b8a52887f05ac95885f30d361c5421f454d944a432451e4537945a432450a443f801e17cc416903f068a390493340c78fde4ac40478e130fd6031c00a80170be605ac34d932f1e3e1c4438a805919de231c4168fbd017221943a5843f0351031e3f792b1018e020c2f88ca50aba4f0c78f80590a6b0a8c2a740c7811e384c3f68535018e0d0c11e901707760ed4234853700b203aca4d4537847a0d0c41691351a32179429b958f0226254c0f381ce8a6b1fbc958808f1c261fb44088167293601648c8882d0d2e) (ReplayFast.packedGroup 6 0x1d2e311874a91fb0e2447e41ed803207b2611c6ff0c59306e0718f1e97db20bc87a4be9873a470a387c0e30e1d2f764158f96978717aca314bb3a35e4b9a58fcd1106910bfe1a182fe95f3179457c468b86861a2a574c5ed222917c62f89008959317c4574497f998a0d222f4cc4b017903c66a180bc81c7179c078408381c6020a0b4c1690105058e0b1808282df05bc04140d981b2020a06ec0dd0105036e06d808282eb05d404140c38186020a05cc0b9010503160628082817f02fc04140bb8176020a078c5e9010502de05b80828147028c0414017802e03c2079c01701e505ee00b817a82f3005c0bc4113802e044a00ac01502f5246600a81788223005408848eb93fe1abc4fd46e1a5de291a285c50b0caa1902274c23d235d08863528efe823f004470987eb0fb6037c1ea834b023e08842748a27156e2a6453d8a8b0e0e3204534868314aa509c93b92c501ee07c46c444e989d234ac37044e989d21a0c99288eb15e2276c5238a4525de30d2475caf1148513a62748f6f14d513a607090fb17d908865988221108a29ea110cb31108a289c4bf8a8b26ee55fa08fc34b07aa037c00887eb2b0e088408f8a27153229ec5528c5113e1047e3f58011069608843ed811e84430f54ac3834b01be00443f587db16fe13a441591af046e0884370d32515e22c7a110ca2714aa27c4a13832f230e094459b822107f60acc51f44e987aa1fac5bf958701be13a45fc83c725d61b8451f8a2714aa55ac4f846e181be0f54ac384e917f20f1c5bf87db159113a61ea864f06961fac5bf80112b0e037c3f687db09d21e0c11188bb264a20b45788caa89d3193c2748017096e4334370863e86970f5406f8e1317860d2cac38649016a23ec29486dd1d9e359c890871922e10d2e1ea90c317d20f545e180df00221fbc70987ed0fd61f6c60d8bb30dba196c387861b1eaa03240d18ee11d760d2c84a8d0511d62f742ec8a168deb1bd42dc90210e6e1aa448c4c1b87aa2f0c0088c1b151a2a7452e8b2b14fd306e3f5801107aa2f0c1a587db1b0e301654a8bed95221eac52d4be987aa17a42f38083046e1e0c305883b077e430c2f185cf1786037c00887eb0fb60d2c5eecbdd142e2bc45224bdd8e961c1c9848a18978708cc63f4b97943206dc5184195833e06547704533831e27b2237c9dd13ca14cc77243d587aa50445e187db0022037c3f583d508de50445cb8fbf023d2e5e5138ab7172e283229bc96314e511bea0883d50bf2037c1ea844917d22fb45ee80110fd61f6c29b866508dd2fb63f6915b17d914de5f48bdd08920f5406f853697ef1abc61a45378fd61f6c41d8835091e2194716853717db35c441691f506912fa65ee844907aa037c0088e130fda1fac3ed8be916fe194c64f91af1c5a20d42478d710a6f14dc5194be98bf23f1c4158ce11da6136404180c5092e19948cf846e892f20ec41a8497091e219495d4bdd87aa50445e1c65f09ca31fc2fc85e300923f725d9c8650dba196c0f98fca87ab0f54a084b97865e4a6a58fca4725de2112565cb1f15810f563f580df1c262b2c59783d5163f063c51189ed14a22c2c53b43d58fd6037c7098acb0fb61fac00883d4959713945cc8b490cbe0f145fb886a95934d5c42348d18f062cd44688d22938706fc0d449c1948e174c521497f956e2a645528a8b1eee29a248ccaa514aa077c4f849059866296a479c165272523ae50c8b4d1461232e841811290233e4c4f9480181ce198c0a6474ba65618a4619810113b91c3e36e8f1e8be71eb451b45bd9bf2276c1cb89f68aaf368c539453593fe1eb454842ff847a088217cca7b18fa28b2157cb1f1001037e06f82af068250243f692c920be004470987eb0fb605aca2682f905fe14d22a6c75710661d6a29ac0e107ab0f543d684bf941a27ec87d89fe87ab2adc53991db1089079e0ca81e7172d0bfe07586dd0cb635e494442f9855e1fb482f80df02d6513496480110fd61f6c17c82ff163e2b2a17fc11f237d0be65e782ae82d70d04159823d1ae248d472e40df855e0d04a0487ed2592417c3f580110fde384c3ed913f076a37849558cb106ea05ac06f881110ca020c1fa83f10f9a1f2c17f8cb1179e12fc8d7871f0b5e16c471e8b31023e29ec5528a8b13e23e6439a42af8fd6384c3f687db055e03ac17c913f076a4604951882b17320dec830877d0c3e1a8c42283d485f30abc3f582f910d6318448c434593822aca19fc3171f210be632d8c41068a5042157c7eb00221f6c19f82f910d63184157883685f30d1415782f8868b0ee41218ff127e50cfe19f8343068a020c253832d0fd600443b683b50a6a25345608991156e29ec54c85d3106e21945988aa5290e20a433f867d19321cc430085ff0ed2029c2b28e668a6b1fac00887db076a20dc432811e8a67279437c89e2867f1fac00887ef0fda1f6ca0482af106e0cfc8c1886508df047c1eaca3f156e28344f892db066e542a1a5ca8b156e2a645958a68867f5024157883710d60be6ad39410855f0e1c1da9297108a0abc17c86af067b028454a42f9a7ba14ca157d1db14e505ae25282f9093d047e598884481c34cec54a40a18f5a27fa008c7ef011e0044070816b01420c6401440a182d60384008808f0fde384c0508319285a17cc08f8287076a2dcc41d8b6919b2020c2ae8905055e)) (q (ReplayFast.packedGroup 6 0x96612c8a35147604946754259831a28b412c8d2b078228cc5eb95e084b30d34580418d831a283c18c8a29024a096451984ff11f9096651d8259136601244fa849108861ca44a38d229367110c18c8a2904b227645be828913652e9e119910c96fb063451f8319160304949ac444386320634092844326b228fa221c443063228a412c89d9021e26ce51784ff28ba28ca221ca3504b2063418c83c51732567a18cccb104b2063451f8a3b200e110c1df8b9916f60c62221c4910886401c12c80490d26251e32f84e50a8215142868d3c888728ec51f8259031a38341df883b1732196c3248319888628aa12cc18d141e049418c85f91452096447ecc2f147d114e1118ba6842f2d2433182168633430c34942598cc6430c0c68a3904b217f43f593b52b5e1dfc3688af9160109668618e72831b33ec0c682590db62eb20c6c259031a0ee4739838506321fbc51c4319831a0ee412c8e73070a0f7c3c184e70cb61ffc18c8069146241ac2f18a2f254a0c921efc65b06de09143be911d0c410e163c090c5048a08f438741d388a6074c23d4259831a0ed451483b920ae2764519849128ba28bc65f8692831b2e645158a3b031a28cc2dc812504b227d45ae8649125e28ba12ccb9914561f1451d418d97320f7a092c18d024a28b4351825910be219451f92eb14520e1450794cd01923b3c61f92a51816430c4fa440d8cb631043a44385824a28b40c6865b16ba27d451d840d18820e12206c18d024a28b41efc65b07bd09660928a2d16a606360c68a3a8327198c637418d9466063412c86a71462049451686bd147e3454206884f1366276405e801101e228a4351819328ba27d45178c2d1f8910360928a2d092228cc0c682590d7a28fc3538a310bca02f40788a290ac61a8ca298a0f25d6064c4fa87b91fd228d41288e51058b0d8c18f41939466430c2948ce8831b049451686a302fe1afc355818d032628fc51885e501e202f4514890b105a052481692eb128e283a12cc40d1452096451f88610d462ea451c425984b228cc0928a2d0d5228c42f282c513ea049451686a31ca20e163dc8a34858b1a4c12cc40d145228cc0928a2d077e402c51f86a9146212441df8b992186012ca2b900b147e28ac2948a2f13b228cc48e89a112c24a94221808704b2201451c8da72a6e1e5212cc5b90dfe3cfc316862909ee209c2ee82c5110e3dec43b846104b20e12162c7e3058a211a221d2a5145e28cc37f89d9123a26844b08a0f212a0e34773862d1f36110a206ca33024a28b45be8a2b081a276461688fd13e930b651989d9092209c40248cbf19cd10360928a2d17320e1c23890c32b7627d4507909525d60c5c61e840d0b66202441087b90fb62f0451a440d824a28b486189f5062e24744d0896108ee103443a8c2d15c52df60928a2d16fa430c3464c03842a091a5bec125145a28cc4ec868d11fb14a467343df96ba1a4a092c6a30bee049439486a5268228c405e8a3b07be422c9d643df8e5228ec47e8a3507be4ddc88c43df89222b5c39483de95af17ac0b848fd892203c405e8a3b0bee36b470483f911fa18cc9bb952a91fb283c51489f5062e23f2092c5f7092228cc0928ad72b7619947e48b5d176a28fc2de92eb0d5e28c44898a2f242e4a949918dd70c552b5e5be8ad6977340b468c4bad90be410c51c4b7d89220494519864f12962ba451f902d0d5e34645184ad7892228cc09285f70d461a4c5ae83b918c219a43a2885f009644b451f91d10d5e28c40778281194a17ce816882c824b283c5198125145e193c4a58a3f0d5e28c45d680f716fe28a49758c3e824b17cc56b866916fa28a44328a0f13b203440808a0f071a28ac5c089f5008301040924b7d95ae19a4ae54ad78be617443118a0f092224744d089611f9228fc36186c116fa28a497590951a0e0e2449e825104063abc60184a705864f7a2f9c5f31f7e28a22f9c6651f9217cc51f49138a1e17ac388863a8be711c450792eb212a0e247f4893d0372094411189d9181627d41e18ad6892341c46778a2d00b228c424886af0d4a28fc519885f182228e2248ccef00b228c44898491146617cc4ec8e4d1451124651d8491146e19945dc87ad16ba27d25dcc913092219942f98d10922712447df8a3b146e2ee46778a2d0be62764519849100b2327c5178e3d1d1d17ce51d89130be627d2688c9d9141e20d442f8d1126ae28fa6a1c223191934f6ad98bc099df28dc6778fb49a471f145154d0794524bac7f44cef99de0ee45078d07145e043c51f83bf26ae0f0c4ec8d1194524bac59b4d0799de0ee484a83c313b20efc4098a2899df2e64248cd8b147508ae11584912085304e2f28c132a861b1c9bc4ce993b2339ea2e8a2e996321846584cd9ab5e1e02489ccd9146257745198a3726ee561c5158913145d33661e18cbb00b1334e67d8058998b1b4490c94bc996b145c31d4ca3a05a0de23a4c65316ba01245b78ca10a1e15046048ca30e92178c86645978ba619fc33e859702be01dc2a54cb19c0228e2655c2411609324e70f823d01c5322638c810d1fa1075638281d4866b0cd4066835a917f22fc12f4c819c26431263ec5890ffd31de0e591a698cb197430d907d01b9314e2e3859d0e2e318a625c0e31059311655285b91581128e01884a284f7210413d4c33a44628da46fcb9111bd) (ReplayFast.packedGroup 6 0xe1c1dd8a21065e2f9464a4571817a2a4c404880b14ea359c1b38a9f1ad62a1435286f90ba627144c28f6d064a15c459e81051c8619f26b5ca75017a2a4c93c8d6706ce2a7c35286f9100a2ef49b44d67817a2a4c53a8d59149e359c42f8a9f2a0e1be435287329acf02f45498a750ba6359c54287072651359e41a80bd1526193c5b78a9f12b6298a6acc0bd1526402c87883c1144227ac6ac8a751ace2a145bf8c51153d359e2e987071c553566430900b078202f454984ff16ea38f47e18a8491cf1a944734d3d8a662a545508cd7150d08e658385e105b608e25dac65b1769348e52386a914a917b642f801a89e3193c2f690cd0c7e1c64a9740ed8b72438a061c64f0c92194c32b80c31b4a051c07f80291a2238b2061c8410d463694076804b26c249cc6d2814701fe00a42f586a311fe3464425869b2c16030ca94821904c647e414987dd077e507a076c02900960ee4630886b28ae13c442580ed194a2ee2688c36d1a31341ea64951e963b2c748d5869b0d3e16940074b1d82e62c725c6c82b0c3112661bb8245171a18741ba84df20590dde1bb849906f505de06b800302ed1676272865f0a8a15042ce8d3c945328a45224c4396d60aba514c6ff1492341c5148d1114861744691883b0cd2276c6218d4d8202350e279907b21d5348e1c383bb1a2b40e44ed4d118dfe29246838a290cb633ec5ae89db0b7a40e2683c34117a32f440a34499893240b25c9cb930dcb2c1c21c86e49727324c5c98b8301d610ec30f877d09be328a5c9cd111a0e2e4a688cc930c3e341e27394528dcb1b945838b83048a341c1bc902d09be1e12683cb07048a1b945c186170f0933be35493fa89233c1c32a849096db2db477a4ce99c5a339e0a380fe96db28441e289f313ae2db461eca130f8a288a5b6c83b0ca6199450b945d143517069cc8a1e84772a542998c511445004e11d804b0222022c5b6883b0f020f1416d918904c6004a14ec241052109362f187470c9e30f45ba824d0e7e1b6436e8b3922e20a7474c861c849b30f45ba885f10ca178c3a3804b209a3b3c0648f6b19ce12dc275806500ce093457590d5261e23ec81d91a10b8223fc1328ebb24620a4402e809307e603fc84a941f144e3b5452a45c1a09a339c25b8ecf0e8e30f4275806521aa4c3c5ba886516720f142e04ce78e8e3b3c2f1864f219a18fc38c9120996b1e846234bb398de43545d94cb1a24254bc275861c987b193c597cb5d18011d1e5ec87468dd71bac558474782661ca431b864f16fe252cac38747165e2eb49064b2f8c9e1ca431b813316fe252c0c795870e8e2cbc61e87a119622eb450f4cb1965e2bc45d68ca6987b28745258af1155d2cbe5d68b2f0fba30b650187ad154d2eb657492c68e8f063c07f925f283e1f74aa741338e5218dc0c7864f21762dfc4a5883528224364574851714661d1c09986a30e7e447431e80f7021a042c7bf823b0fb64e7c4088bad108a29525d6d4e301fd04ce4a5864f10762ba4394863721b2145c1c38b7f2176349c09980c901ce037438c90d1001e08ec89a939f065a204497580ff1a0a29547488a0c8e8f193c85d941115d21ca431b874726d62cd25bec1a307e504ce327863d02661532580c7ad15612bd635a888694770c1c95e4a358de62c3a519cc250b8d28be3d989fc80ff1abc5c44009801201fa516c31f145602340448267118e41243c74a2b9d820c7a507c9e301a229b24ecc8f72465274e0db8a10891b0edc24649b38d6a36ba48ed11d1f6d23f60b98af491a31c5c38c800e90e70c94549484b8e3a1c6c007473d9c5a03fa349c2eb0c7d1a36175863f092318ec08685a885d72b6c8d7425984b2070c48c4259a68a070c0bc418d8e7a1864295924e824b191465a40ff81fe04942488b72824b0634516825913b20bac5178125186a283a248c25905d64a9451780ff031a28b4432877714650bae07f825909220bac18cc65316de143c4328c0917560122175d40701fe09642488b7f03720bac51f878d0d250bae248825901fe2dfc0dc8a33031a0bac18c84f1171e28c4264c7db1b0d0c6624880ff04b22dfc0dc89d9031a28b45078d430f061e042c488d085d703fc5bf849104b21a4c0dccc9f29ca0efc02440ff84b204942488a2905d628fc07f83190372143c0b8879b088746bc42287db1ff506e61758259145228fc07f831913a627640c68a2d024a28ac83c818d145a28a451d88270372283c1dc868c863328ec0928491146a3f844258a0f0e924d4207fc18d145a09644ec8a2f254a485c1758a3f145228ec092891d1342258497580ff20f228d2175ca2904b227640c68a2d05d628bca2e8a3310be28e44c98b9510e6283a175c31904b212444a582eb0ca6143c6048049050a2d0a175c259129628cc5148a3b13b20494175431984b227645148a3b031a049441d883710be28cca95865305d733f451542599476049412c8a0f17b20eecadd8a2f107628ac3348ced1465096612c8a3f29d20bac5148389065e1244975874d2b0e1a4a175c18d145a049451782eb0cd628ac18c8a35099a319a175c18d145a124412c8a3f06ce485c5178a2914660d34092891d12c220ec1e186ff099228c405e8e730bfa0bac4078bdf217a2b3218cc18d145a28bc5148259147e0494248891d12c2422c48380bd10be28c471e84c91465)))) (q (q (q (ReplayFast.packedGroup 6 0xdac37787830f0247bc3ed8e13033e15343798d2483cf0de412295af00d21f9c3a78753035105ae09b80490cca17a41148147179e173c82f816b223e51342798509017603140f345e98b8a138c2a241e79ada417c21289c523560fc4034826903ce1e5c0d487cb0d461dfc26285e923aa370c53545e9a3aa29ac4ef81010c5d08a61ea87810efe091411e85e909c601a426c8dd50452417c0b48b9a845304dc02182288bd301646c29380845303fc02c85bd252e4bac29782291ff914be4fb8e8b149908a6200898311d62e2209bd5bb0086142c09b87fb0452170c07a89730a1a20342d74229826e010c114850b031e14bc3cb88c30bd203fc92f81b713a64a7c4c189f28bd3051c91e8d851d9609a2297c1370086142c11487fb043a14246bd8387031e19ac407800f03d617a40a3852f078d17a607f925f13a64a7c5d8452f99c202ec76990e90a5e053210ed11f0f361e543c7821d1ff653e486742298a162dbc4358bbd0a1e322440691b0826f010c28583d500b203ee3c0877f12ee138c26c85a68087010c2f48d9501f608a450381371602063a09bc137193d08a69138d95197103ee02185e91b2a489c586876d0a4604d471e8d8b1e123624a2a89b9126a25e45468a0114de279453f8a1b164a0c9435686b101f608a4a398b8a9b1717a491380431b2a074c586818f1b162a7ca288a4313f6285422a838b062e510a6c5d227008617a46ca8d8b153d36562fe87eb12ee1dfc9cb87d69b1719ac2f492271c7a29d45428b3d98ce131439895a1061d0cce6338b911fc62cf446683331cd9362671e8135009236246ca8a6e9b134c4c39987310c4e16c4279853f098a17fc8fb4b0d9b12489c2f4804310c2365c4298423058e30445b787f71706112435181a1026a38f419383c116221cc42d88b0d142a43b45354b0d809247542628545161a2a126c4c04301fe33a69138e2c8bd3010c2f48ce880870b540218e090179010ea5384d50876010c16a878309b240b41b983b506f253246c095bb0092522ca6594e52a21010ea5384d502fe088c6c490f129160b546c095bb0092148c6c581d301fe16f40214d8b8ca6141c6044d8985aa529c6c0823d09aa10ec0bf95bb0a4640b4a6492d306ea0e1c11e822303a60b5407f948b23ce010e97580e1026a38f4588925b2ade4ec413b80430d4a510c18b89fe808738f473f87332626077c9ad804313c536062fe87eb2b5e1dfc6c284e309b202344cb85a69aff0a044164d799d621ec26bac5e302e135b670a902c9ad7137c1e345e78bce186c30c80e7121645526b3c14700221e6224cc0e9093135663f68e13230234dea6492d299db0ed44354cb18bc619248b8863f039632c2656c0dd0c35002642f8008983b071448c491786820abc15989171dc12f964328e2c8b4f1f4c3eb85a70abd2ec622781b71d9a27ca5a6ce1d102d2c0e65a8a02957b1e6c10d911e938b0fbc9a693a31cb9261658180588e4f023404487269033287c17a8b1313e5142e40c85f70a1627142fc93772b7626124e2c66b1532051cadd8941a176497a40ccabd10322504695866b14ea31045cc83c3130b506452749418f6229ba40cc7290f6229d2285c50b0e521fea285ca9f157a34ac3578a4f10921044add8a20826f143c3f490b7026e03d428547b196921ec45a48b9910d60efc024859c8ae313945bd81411e950c568108a6285c70b8c54541d994b227845d88a4483ab0d245e841d3957215c40e981d514ea32ec33188350782206443541d5862a2a140ea883b0ae22af40ec8315150a074c0ea8941140e0f04527938f17d1250685c8a209033074c6958a4f24f22014a9d879714420944887431583b2281c0e98571157a2f6432b8a21195a3c9c52741d983a60f0c5eb81d307862a1441d81d58bee074c2b8866b0cd2298c54f94d319d9074e2b88abd03aa2a7c40c8a751282074c5038b5d0cca193c8968aa901de511467541d383aa2a7c4a095f3149e202c4048571157a27ac40c8a75271e0ea418b81d303b20c5482388849283206453a81d5153e27ac2b88abd144225043578a93028e03fca1495a9149e21945c092549283206453a89eb144203442b88abd1282075454f8865106a075454f89eb1442206453a864f186a2a124a3c865106d2506a668a4e9033075454f8571157a401c40c93db03aa2a7c32d883b0772281c4c281d5153e196c41d83b9140e31046ac481983aa2a7c32d883b070e401c52789eb0ae22af4404880b10320ee49c78a07062e0c5423b81d903a6221469b86b306822f44549481983aa2a7c8038a4f144215c455e881915e107562b88abd183a28844f587291012202c4a08a7529a603440ea838d1092251c20c84170fc222124a3d0fb169a339c54949419282281c0248947130b1ee45544947940e1ca493c89471ab1250660e8a2113d62f9452787290ae22af44e28941130a202440583bf0a522e645428a630dfe3e6c7bd4c1d93d62f945278571157a49e44028d67183a356450390e3152603bc5688795048612dc3d78b349acf2f9452783b510761ca42b886530cbe2a1453a94d30dfe3a3a6acc7c514c52f962388be5140e4e3c8b44be58ae21ca4238886b157a3184510943d14ea2dd4a2e8a848ae33564527857109fe2a7c5f289eb271e517454291690a52281a5f2d2790ae2356452788051976) (ReplayFast.packedGroup 6 0x354422d838d28562cfc7538f2f00eb01d40b04779908243243ed8407109216d403f83cf0ef229245258d230e76293a3bcc8410b6a0d343bc891f08b6001c7b083ad1c35247e20390c90fb61e041118c97123e0e34299491f8b6a101c86487db0f02088c64b833106ba008442486bf0aea17dc3ba8f9b1f4621fc460889f112b0e340bb4779a1921f6c2038a9b0f023d8411189e5071a325a2dac40706620d341e788950b6a1de448f8e851536432454f87db0efe1e0411195af06ba49ac2fc8b24923f16d497b884126c232ca3bcc5b5067629bc3bc840710921a8c86487db1b621af4494877506620d341e78a710f02088c64b835d14ee49d47cd8149254221fc11b889f0146236e1c680d68b6b225419d8059069a21942da88db14e23efc5c08b7f1459236e2da8779a5ee29da2dac895067601644a3840706620e1c1df83c1167e0d642da822301a2279c3c18fbf0ef1225603f8841069a0f3ca9c889525ee294244ac407079e292c86487db149e1dfc3c082232b5e325c93583872b4d1de659a801928b116d6203833106b22cfc1a68c1f1cd24ee219dc07f0b6a29b452387791a560cec4f1477990822cc465945b580fe101c1a683cf1e9a290c420884925424fc4598439d907616d430d407f985e113c5e3818715e215d4a1583311ec61dd4203839d0042029c4458887110622e4464889d114e1de444a8af311b6325c1cf80d700fe17ec0b08075134e20a246dc20511b608c244aca77131614ca3bccaf1185e15d42278bc7030e0cc47b18775080e50ac1ce8021110e227444588b91106029c06486a30bee349c06b839f167e08140398231019e1f744c49247150d0e761ac835d073a0e7c01182050a66222c57988948eeb27243ba89ad0ef2273486487db0fba26f43c38387071a32ec4ca477980a6013c036806f00a201ac48f933f21920e3c3bc8b3e923f43243ed838f0f0f33c459f477599661ae44dc8775139a025419d89951a56247c4d24775880e0cc43ba85fb21c11dd65808331080e1abc86487db10522c34066835d04461dd44de8ea10f0d2c361988829219201b4035804f161a22ac4628161134e4ba2586c3311052014420388b7019e0e3c64b40cf8eea033a580c6af219201b4035804f080e0cc41d2845b06b250ac5e380cd0bf6058441488ad1682269a469c8631c01159e256867d061e159c4dd859509a6234c2814a2989ae31bc30e499b9236003a4cbc28124fa3bbc34f46f78b661bdc3984973905633dc8d749539c8e1c9434c48eb8efe07dc3ff46fb80221e02110c6fb0441225645c823090e7531442a47e98d8e05cc38a8c288ea700642d3474f85ba068c034473b8f023aac39d81e18bca20b410c80b903c250d239dc6490e762f043c095af0ab63aac28c866301fe15542f2874f0fce06dc5b68245047a1d4a3f3c23704821d4e034866d28411d3e3c095af0ab63aac7018725132e1f4c40b88370f364ad413e83c48e772f04331804b0f0256bc2aa855b0bca21ac41986d1287e2d644168f1910b6380c19682191336018c3e982471a16094475d8b208ddf0a040ba869f295a2c7227ec66b1679079e1b5822909fa56ec3a481e701c303840a384bf82c603fa0f3c4fd045256ec3a4836b0dce079c25f89fb0f7229c225fc6eb0fba1ee425f46eb912a279c6368a8083cf1b9c2de814701fe4bac0f395ad0802092a373ca5513e22a2c08083251532313467344fd845213f47d28a0889fb08a46f482290f421eb4501436b865608a41da8c9f107619ac1b5805909f90dae1da883b0cd6327c11490f11ada57ec1b591fb241638f43ee8147108a03fc9b186ff14023d7c4f2436babf60ed43738d7f105a41d42e7879b199a13cc69086270fba0daa373cb31026a57ec37380c925a60fe44248ccc8dcf2cc409a8601264e29ec5368f0514e108a602180c701f6142c11483b5193e1b9c1958e3d026a4ca2373c229018e0ed45b4804301f601647df883b223e14b42eb91f286d74c544224229818e08a402180c706d6219407d850b1971125e54a86f915410dbe11d8aa086d7010c07d850b16de27ac542810110e503ee063836b01f608a60a3822901fd03ee06380fb06d70ed45b4836b07aa1e043bf824509c6136413c91811a6e01a21b5c3b516d235b441d911f0a1214b46ac877e81f704dc06385f900860c6411480ff01f648f47098ed3223e136429683c702d220d441d8f75092d08a67168be51f7904de1ea80fa818f031409b8043078a20dcad3886a818b04dc02480430b7a03140638059028e1fa407f92eb02c6079c39d8401043b417423b41e780b228a49d8416393da29446268a86818f031409b8049018e1fa43758ab8818f03140638a930e0e2a12063c0c5026e4e9c53a40c5808604dc02482291ada031c43594e5106a20dc0b586e702c603fc5e7923d223e1424296836f018a1dfc3c18e1306d646ac1f881a9037e254a0b1d1bf02c63ffa0b5c01122ce35fa0b1cb31026a41e2063c2291ada04dc2de80490cca05ac0b1823d226a254c04580c70f360874a63864104a203dc87940c7847a1e04063850f2995058e021816b01fe04dc02486650bd208a4ad38fbd1ada35fc88f85090a1e143488386ef06de0de40f3824500d2058c007880f0f2e09442de805a86df0dbca648e130f01079e02485e91ada079a377c13507f2)) (q (ReplayFast.packedGroup 6 0x25438789d0812f02544e880c5133211744e680971372193c5ae899d0eea26b486190071d760e944d2477588ba27340628999012e26e43278b5d133a02544e88b7f2b0e26945858994812f02544e8845d139a1ca407d845d139a03144cc80971756269204bc09513a203144cc845d139a025c5ae899d0e1f0e241d2409788e21ca44e8845d139a03144cc8649135a2984a1e899c812b11744e68097030e26e404a80990e1e355c4d8470f818a266422e89cd139201bc036806b00a6013c0288289193e1b1699f87b71351025e062899908ba273404b8095070e0efc4d2845508f519ee8d784918a1e12422efcffb235d15d6372861f09ce137c73b8ca28adf090c1b98bf5205911d602383bd03ea444c83981cb03922474191942488bf039c868445d88ba20c21ebc40507ad117622e83951349117622f89c9018a26641cd845d1329117e1c7899c88bb00e43e089a8880b321c11a80e287af03a4643823f23190f4e1919304818b01ac036805100de013c02980c5139e1eb44e443a588222242062c06f00da01ac029804f00a2031444242c589ae18620f0c51509e103ee4dc93190ade1bfc06189b0818b031407d8b55139a57cc0f040c59ea203140f0c1e113a227244dc87b90f8a26f44d48d791d45031607d827113921ee43e289bd135203143328c4081f701bc036806b00a6013c02889c901f61ee499f40fb858a272407d809701320e943c0880517b50e9607d8781002240cc3ec42c584e20a8c16294030f2d0b166e680fb80de01b40358053009e014407d83a5267d03ee4e4899d04e225dc07d809701321dfc46187db0f2e201441040fb8efa27243e189cd04e20f4c57d87d7058a179407d926a858b0f1c16243d38fa61f5c4068d84858b06dc4d041e1874a26f460881e1134a21847a841e1874a26f43f5877f098a17f423881e1294e09e416283a708522f1435186e50b0e2c144d686e918ce06944d8897310590e9e2fe82c5294e1fac3bf95af1b0215ec9358b0728a50b1623a943e83c309c41d289bd001230443f5877f0bfa26746ca89771b4e1f4c3eb880f0af601cc436800f13421b2c38a8b1f251647c2004c7eb0bfa00241d38d9512ee0b1457d81e1018e31221d3c7eb0efe17f416a8e0929b50b163f585fd12ee1f4c40790bd0fd61dfc3cd852d05890e963dc89c886ab135c30e42ef8a2a1e7c31d8c770c7d0b2e81684fa85830ec45e5422fa286254a102c069223a2e820dac8bd045d061e42f883682ef1dfc3c084e7046e09043878068823b08dc1208c1a819f157472381ec815715741a440758c9a244a02fc65d0ca24eea000c00100fe017c55f4001880e01d402f8331069a262403980ab019e2a8408e90af00020d54980411d80be0d348648407109215d403a82cb00461dd419886c503224c02067c05f069a432420388490aea01d416580cf0232008c3ba83311d0a36c443f888b113e23240bb9300819f017c03f8abf0163333c4f6400186621dd403a8023080e212486485750b6a20a4165888b11921ca41ac85fb0d8a02ac33d80011e6d02ae03a90c90596101c424857500461dd41e98af480eb0cc4203835d0042017c3ba90c9109215d40c880750eda056c198845b1ec501d6198840706ba21240c88021192e01d42fd80ab11b6101c42490c90aea1dd41988899113e229c43f82c11ec60f5c22f867b02c101d6198840706ba21240c890c90aea008464b807f0eea20a403a83a701962634556901528ed01d6198840706ba325c03f834d00ea4b345564075880e21240c890c90aea00843ba83311f823dc443f888b115a227c46481771e6e1abc03a405f80fe1dd42038331219221247cd857500be17dc05886770d6a033c64b835d0042032443f888b113e23240bb83a7023a38dc4a383251511033e058840700fe3e6c42490c90aea1dd435a802311162324177867b11720cc41a683cf1052033c13887c324cd02c602f85f7080e212486485751f361dd41a680b10bbe008c0c38271074a38b420287290d89061e05885df21921f7420388491f36061a058c07f21921f6c3ee84071092017c2fb85751f361dd41988949155a1e041118c9706ba064443f888b113e232444a405f8eea01fc0da894914f2416446088a7215e017c203884921920cc403980b108ba0d720dac05f21921f747cd84071092177c03981878162061c97482ef040a30ec46240b1804643243ee8407109215d47cd8775066221fc44585b5115a22e4464882904620bbc0588205265901d685784071092432419885fb019a20a40b081b500e9177e2038849219215d47cd87750662325c1ae83a70042064443f888b115a227c464817708bb17ec066882900ea117422f89a727d901d6a158bc700ea269a02fc40700fe212486485751f361dd4198867700be1ad484d892912da21fc4458887113e232403983d3192e0d741d3817687a7101c42486b5219215d43ba83310bbe262a177c40706620f4c97482ef1e5d262e2da8828928f1a8c767909a923f1f74538478794e21abc54747438ec22a020c6c74303191afe4c6894915c9177e33d85df040a4ba22dac2cb234a033a2bfc0f50afd01fe2da86bf200e16d435f865b00fe294486487dd0fb6292c5d187868ef30e347ad46bf8eea101c86488490aea1de497b8fc1154214cc4a28b570d7e222c43f88c9115a) (ReplayFast.packedGroup 6 0x27365418a2f14b1272634181e690e321c444149bd8202427c1928a189373277c84f8a14936b11546718c8513c62d844ee49b19516533450b49ada0b639724d4ce87156d1afe5418a9119ca27a2027c04f0d7d16d602785b482b7013c0ad4333809e396a017c02f06650ffe02783fe80f700bc027807a934f00bc02793de934b00bc62749a1809e379a4cec02f1cf9128e02784a2808b00bc02780449333013c79d400d809e00324cac02f009e3a0220dc04f08352646017804f1d1126360179014931700bc0278cdc9313013c7d14985805e013c7bd4981805e3bb24bec02f1e1522260178888863700bc18d487d805e21f243bc02f10ed21c6017887092f300bc0278ae2912700bc0278892911f013c017888e90ff013c43f488b809e222a02ac04f00a9221e027888690eb013c43a4883809e220a4bac02f185521be017886e92e3013c593496d809e2b9a4b4d45d13ad25967718a0292c3292437f8a4492bb2904a2e89dc92b351fc3d289e692ab03bc600494799322acca3f8532923b0ed471649138f6629a213dc27b1089238e831857d0ea5236e88e8ece919314cc5438cd5154123160e3948e913f0cdc51e4895947a2ad455687611cc922463ec85a524211dd65848bfc894b0ec42b7445183d204340a7435584b218fa195c10b0c7900d6330803482870f441ec81851e8900c60188830806b050c90a4031873200c2019d02d1056198401a4031807200cc0184277894a0b6c1934143a05a20ac01ac0e906a900ce5048d6d1f0100c601c8031007200cc1d9837306ea08f412280db230628243d48a05184a24fc0a18ad4806700cc8c08039086235547098a06806700e4018ce45140500be017898d0062259401a803304ee0e641cd89590072255213bc033005e1dd44c64033805e3cd2018c031065609da018c02f131a0e5401980311a660e02195c02f131a45342e78fac84ef00bc4c682771792255213bc32b12b225b4017898d08a226044c487c112d2049c13b4775871e2572387cffb0f350cae017898d0f86262216cc50f05d62bba093c50f0caa1a3201ac02f131a25a43e08988805f1c3c4b4802f0062049c4b280350d060cac8038d2b12b225744b689550716306201ac979024e25943878969006a25741da8b99112225b201ac2d912e225e437f812712ca00d43ba830f12d9224616c89710dfe00d4187477585b225c40198f611b3e2552093c70f12d200cc018877512f2049c4aa95bb12ba0cbc1c48380824f00bc01881df024d1dd638789690cca3f2446d895d16ba26244ac81e718822312387c2d912e21c3c37f89790eea196c4c487b70f8a401c27f897d12b225944c881770fb6227a387c2d90e1e25c23bac895112225543ba8965078234ac46489788eeb1dd44ae88db806643023bac89112aa54ec1dd898912f2232445c8774919325b416c8971201654344c848b987762efca9d94d710d5224629182d90232012c4488387112a20ec41b866f10ca25941d4839f12b235bc4ae4895917225f2448c5231122259408c896d05b222544ae83b52be62266337883a9123148c08c804b12da11c445c897d112a25746b78890912b00bc0188c1885b322544be82d916de25a444c88db1192255416c802f006231844ae8b751d7630644b648db85b22e044ac889505b22dbc4b487bf12f9232616c8b6f12d222544be86571fe622663df8958824f0e4c09342d985b221844b2889508a2260401888c912d2236c3a4889891b723244b482d910c2259401895bb1131232646d898891731edc4c442d9931222e4464895911b625a416c8c9e91b722543db897c91932254462c7b912f90c662fc8318917322544be885f10ca193c4c4899112ca1f7444f87b912b1227e5ae8af112b9226693b895c912b22541c38899112a0ed44b28387006600c422a83829133315c4ae4895806600c45bd889512ea051c8758960912b20ec327897917ae25545bd896d193e25a435285d318a217fc4ae84c515a222464c487758f8a2562228c89108a225f43d0898888a322543ba89710f122264228895c91331dd44b8828913221e2444c896d00b225d4357889f12ca2dfc1df89791312327c37c8c9912d1227e1448c2f132122665bd838718ad22564ac87ad131122464c687a913111dd601a877512ea176401887070c5d1e1e02786a91b0e212433e867f059a15a40c2815a8eeb26243ba87a913191dd63c480590bca1dd432d86c70f0e2622442c0590cb6217c4c247878f421eac4be8f2512d11dd64bc86ff0e1f00c401a862c83d703a483f83d7008e0edc0f5902d25a2054229dc50f177a1e6c29d8783042a16848d786388dd712ac47146e194d61a9453f46c5a9e2286a360d1071a1d13be0f490e91b19117678286ea874b424454540fb954a03166758a9a8133124c14a829704c644f204bc3af0dc22bcc3c34095a55a13ba037c7931a1501b648488ef0fa501ae3c184b71669014e3608e4880a33c0c63a8878809f03144cc845d139a02544e88099133a2d7407d845d139a03144cc8099133a27245ae809700de01b40358053009e014433486650cb644b43624099812a2744062899908ba27341d289a5077e026480380fb1075026604a89d108ba27344d68099136a051c03f89a08133025c4d883a5134a02544e8845d139a02643578c35132a34ac84689b8874b))) (q (q (ReplayFast.packedGroup 6 0x3c224816503ca073a2d1c0410142291c43088650f6214d43248c05063e2e5c461860b26bd14d602080a1148e2eac41d83b5090e123c5cb8a9326be35c4071445383ee1dfc2a28453184a1ffa229c77f0a8a15043f68ef2873f35bc45c804a842f0d246254123824627fa050c47100820284435839f042e27fc0508a992a76302c50c439f842e2a5429a821713fe2a541cf822902450e7e1cf821708e2196c41d8453070a0f12229c39f0cb620ec10b89ff13c60ea423883c518820f7c3c184e71526320436e906b01d6349c04e92891bda0944879439f814211c44358040842f11c410b839f1432114c23ec04b1add114e1cf8a1916ba028423880410cd221aa1cfc39f14da028454c8453217619a4a1e8a8c88a70e7c0508a99141e53321cfd0c301422a641cf868714310e7e4f1909f120229f210bc0a115324ddc4f1821714320e7c19794cd127a114c5074217a6ee278c05083b918ea569c64f8a8d166238f463c40a18142085c12185fd1525028623880a108fa15c61448571018d11f60508289067b27fc54a81238f8a296a050c0a11522010442f8a7d14322a3410b833d218604d42388123065e0e245ef84f30b450cf6020885f151a51744f142178082217c54a847113fe1f1452d80c70b3a085c02440a1952a02843c4804110be38f453e8a8d28ba278c9bb90c3026a2412020c041148e11543d98633152211f419e828918c237b461f8a1888fb2a540208a47153218cc54887b313c611543d689ff18c211f450c46338f66278c0208a47106e18cc53e945d151a3ef452d8c9b137918ce0208cd50c6600245494cd5808220d43278a8d16ea29b45b78a5b106e291c54c943d1432326e1dc8c9b15291ece02087b319aa2a423d9ce6314b655ec3d94cd5906a195c4834041952a01045488b8101411ece3d989fe8c6314449c04041970220dc5b983870782278c0208e2d01fe18c45a48b6f14da29f471e8c6c8c632e045b988370782278c50c863116ea29f418f82511b3d18c65c08b73106e0e1c1e08041282e009c31883c6808328644f189ff1f7e401c5bf8a5b141e37b40204ccda4b20d22107c3412061082e105820f05e532d6882878099472bdc8ff4c8993ba29747ac8a40990f21847414c778202204c7384c578c922dec676883497d72fac47d4c4f9c1e098c1328e2f001e43bc59c4c4989ca3f748864c3d86820acc6254c3b8cc60eec24c499789ca2e647288fdd0c4208cc4cb4c2b9bbe1c8a2b8c10f244e16742b88048985303a4583885117b5307e071861e9837095c64a4c198bc623925fec06729192fd60088cd897b70edc8e34bd78106186a24cc0e90932462c0714bcd99f6178c32484ba979720343ec48c7811a02244634bc790c20f125d8c84d266e242a5d1c08d105a42fc4764b61a7122a3a4b4ca1112d2285a5acc9e514fe04049604b578c421874583951b01c515c62b8859c82a303a41db8661008e41bc8a08150880b20ac20243ff87fe25e25aaccb516833b7c5044b3f93ba1edc2994b218a2a39aa1bbc0e9076e090c1bb4b1f91f2038a585ca590f8a2a1a4cbc1410091255652e8a010f8a2a8247ecc3d13e50a7616d829c91f3098c9e547e9a21a20ac5e08ac1144e384c6bc81a3032e401c1fa8a5525b23a4451f468784862d741dc8ad10c2a0dda17dc10b02990b3e07381a88583072c61342b782ea265a04fc233013d051611a82c0811f17945e782fb02e6023c42086d1017a23e4614408f85f62c2c00c808f02e617940a28b21132e18620a2c2fb02e602244aa82cf11fa045c3f4808f0bca198c8df82b7028a391a15bc2fb1616022c2f2868719e6187c15b806318dd25560b982fb011e2c8461448fd8bca212c9729170859f0b3c17dcb0b0bca38842ae8e4722860aac96582e11bbd0b3e08b91ba828b1a8c58e411796160064047817308ce23f458f814518521a8c36882cf03d2045c4aa82fb25fe2aea593d3491575255632f89549213197c60042fb963a20c456142cf88ce23f40478173028a30a436793d5121250841678b1f011617943508cf3083e2c2c00c808905f60cb40e7913b093603dc1c38139022e232c323883300960f2c1488251070104e609c812f0c39051658f846711fa2c2c00c81730bca07045938e47132e154430f8619056e456c9ea8063059e31bc0a2849a964f2c7c04786d116431a8c9464b1f88ce2c2c0b985e50aba391c88d914305564f5258ecdf710892c2e2f283c6811f17941e38b0b011e2bec0a482ab22852c2e26f8019161605cc04482fb068207dca1082b7803202242f29143056e391c30f8ddf0aa2455c0d1915b088d2c362f28d6a961705cc0e69421161607dc0b981cd284207242f2929509be023c1a48f7f2a3d2c2e0b981cd1852508430b81f696030a040ba869e95eb38fca918a0a95cf179458e4ae5847a3cb2571ca4b28ba2a6a488c65f0cc627744f289110d5217643808db119de3b747804a2f8f6208a246fc82f1c7a04d456a862916ce03dc414818f145e4c749998627120a1a9481086f71426237c4514905920a2a42517c18f145e031c6168761188d2b5671e8a7f14fa2a0c5358a45150e285c62886a508aa30fc3d689e119be03dc4fe8a2f87862f32501d089150525764ae8a5883bb103c0ee49ed942e176450c49d195661d8455549cf9b3a29ca3a1c7431505) (ReplayFast.packedGroup 6 0x44740fb8f7f0026185c5ae836d2271061e5ba8b7b00961cfc38b8719030e003c15182f704ce0bfc1e291890a3502fe5ba8649017e1cfc693907d0a1702e462540bf967203dc52a8649284e0284574930f017e3b3c46d8c3f144e44e41c240a19582574c03ec07d0ca6164c03e8b6f0ca618c44358a55193e0e1c3b6894d14f608a413893770772509c513832f00ea028428585d30d621ab41619489110e22dc1188207105101d603a80588a1701f464f82290772289c53d937713e20344329863114aa02842e98605198e522203ec50b151608a49bb89f1020218cc7df807d154918cea1380d32589142e32f8b9909ca2e9c31887b103ee1e0c5068c41223a25dc1e286210fd2142a318cfbf175628ba2d1c65f132d164e2f1910c85fb0bf4a014543993e415ca72453d9f1a2b0229cc7c5141914d67748a0c86870d0c67b43d3805244040a38b8f28122b449fa902d09ba1bc49ae43739d6e220a1b5cb811c590856008929882d7272c85840118de638f40b585e506d6004437d83d31d5656bc41680ff0aaa40b43f38e2c82d738f40a380ff06e6481c3798e3d10821144816816b23f61f746e9821488a3051c2968b63194a004470c877e86d747ec71e86f30bca20b490387dd06d640b40168ca486d747ec1b580ff06e70004362436b9c7a1bcc0a3917b0bca0aac1b592090f42481a1b5c3c70aba2f2c2a793e8842b114442086f3253200a40a383b50a5a40b41b9882d1afe08d410a836b013914b699e8ca48a57409c8d140d384862d746b787830a720e7a066c0cd01a621c2228c451108221aa245c87d117d1146245845112c2425c07f451180221cea245c6f31c7a051c90385e5106a197ca40929922f6272c58d861303ee1edc8fd44518de61f6c2458aa10fba2a7c54d8837106a1e043bf84511c7a1cecad7802924d6031c29694ce89171f6c4b087c70fba1bfc5428a81091638f407f873b262a2e22245c6f3150a114671e83d3828e17944bf882c86770ecc91640718866234c7008e8d068202ac03891fd160e0aac6da9423090e20fc5fd4071868238043f5890b0fe2389c07584fb090e01c43128d688157179436894a902da3f6c0558ae6854b3a341e993bc825b178c70088d31d1a192c5d8812d0a222c1c37186d110a20cec15293471c5a50dc933433b85564b2c2d391070ab230ac631412d9c02178c3258bb111a63a3419d91fd08462c1c37186d1050a0aac096834901ba042c1f7848b090e053a096c64b0bc6135c28384511e9652ec615812d0a79144670085e31762234c74691fd06750a961de85e31c020a9442d86190c36124c57b84db0af603743eb95af04360a3a152c52b160e1b8c14282a51aba0372228c5111ab50a961de85e308a2357408585a7054a003c4d7863c8387039c0e1452b8da22be49be94a90aaa2bda286ccc90a1e1c742d4448d8866021442d433b9d1a0f4c3de93bd077a00e4330833a87a7234c74687eb0bfa1dfc27384df15ee33142d38dad05a22c1a19dc04711a638047468ac528ae026419d8545228e150c270850d001e13bc0f4826307a645f46ed433b867614ac28690052b662f5219dce55224616845e591750f390a163718b070da20aa43a941c3877a474a0e0c047076e3d2424641538376070c0a940c19c6a030439281c102a5048e7fa8724808b215c6a7943a80830104022904b1529011629a8a5b26ee278c0228a8d0b26048c5368f1514fa194c64f850f0d260bac604863b03960a1439185ad23810116022812314da0104547885f1f923ae47de864f18c2278c52d8a7d143213345c540458246011459893f100822a3c54a8123008a2cc419d8a1916ba1994457433b948e2a540208a8f15e62a62091c1230675061e8268beb1a4d048e0918a19077214d40c341238082168c53e8123151e2a54a2e8a47077e1edc0c345a3808a1a8c08786491a4e2a6406485a28b27164c54845a390760efca668a46824701045478a8d0cb62d4c42f8865152a2a6452387dd16ba2bc450c4045808a29b40918b2913c62dd441a883714fa196c1df8a8d28ba291a091c04514da048c54c885f021e21845468a7d148e517419dd0c313c5061e4178ccb1075011654a804513c60cec9bb8a5a808b011450c83b902462a642d181871519168e0228a1902462a6454a83b900822a3c41d90f1148e1edc52d865328ba29f22c9c04117762a3a29aca95067701042c9404581a2010454780451a1a296a022c33b15321e34523833b1532148c0208a8f04e224c461a8a7d12960114546433b986a29f464f83bf1b05048e0208a8f19d62a52020c0a1148e0cec0918d651432010443088650a6a2cc453685a32b0e278c50782e6824714d454a822902450cf625e8630867701040508a470676168c19e860f876a327c43082432b0e012c14b860f06462b445c7828718f90cf60508a4706760ed42d18c9f0679168e02080a1148e219453e88610a6a29b4546950d15310cee07f80410142291c430853515320cec50c453580820284523886110ca1ec45468f610a6a20cc3248a7d180a168c3438b691bda447c2798c228b47286431980ff0b462a4a319c0410142291c430807f1531168e02080a1148e219443087b10a6a192460285a3163e20cc7b0804b28ae286438f8a7d13c620b41e3832d0226137c1c6877f1c2640cc6668513162e)) (q (ReplayFast.packedGroup 6 0x3c14532415b94be24e464c815a817f03140dc80bf0bee016402086f910821ae411481e71e060cbc19c8119031e2c0c1c58dc70f42095c60d8845127221241be87e30fc21064230846306660c6c39a43398ba61ae457e9366817f210405f85f7018a0ce40dc884103ce1cf40a38041042a1ae41d6866b031e3c1459e8a808437447c3ca879b068e086c4068c731cea33d219cc1b90bee08a20dcc339018a17dc27e8147008206e49bb83ac867303142fb84fd028e010419c81b906ce31449bb936689fb0ce422ec07f01fd0ce60dc85f7018a4ddc19c8059028e03fc56b82150d7211742e88c6d13ce0cdc3b9445d950e267c5404339a6ee06e4062804106720efc64f83ad8bee1174afd433980824ddc06286b910822984173c6f92a1e275a0dcd3771082031435c81b910d62dbc630821512d230bc9ce41b9a6ee03144208631077e194c10a85230bee0c349d481b905cd0c362b78ad109c64602173d50d142d06e63b686b90372034401789e083731ae40dc8c5f13c106e635c82e6818b17dc0628aa106720eb450d822926ee2794592832f071a5334524830d0372512476243ad867203142fb884103ce318412183b90ade21ac6e891808673527419c80410ba6031442083ad042a1fec58843ad818a0d9e42080be8673031442080bf0bee051c5508a9b0fba031453f821518da4204add89e4818b2a840628b191535031654f85f7154203146b38040863b051c02c83b51a223464630860f28ae40b4425852c818b1abc84e80c4861b27942fb805900821abc4208d93045218c460b8c351092286c1fc84a483ff07fc1c9844b1ea6004c2e98a6511920a247648aaa83ff077c35281ff1e461cca0ffc6a519f9076e4ee89df13ce54cc76389e4822f06740ff407d802601f408b81db061a13fc1b3831d142a252c50b85d10672338a1d2c99508ed0ce61b389d708e2217c3658885017a317419c8d3b121606640cf83a5075a1d6c829869c875b0a0438987150d220eaa1d2ca351a950c7642f94f506ce27ac07f885f29ea0cdc05e847118ee0c72186c1db022e004c03e830d01fe0fec198847106ce13fc1d2908b215a55ba1d2c0ff051206da186c11703b6004c03e84ff01fe0c3405e833108e20d9c18e8c7713d50c764a58a84861b03fc4a5830d01fe0d342388367172a3aec4f085d1063a22144da89e8863b06dc42f899306620d342388367009623fc47c9045227a255c148430d929611c41b3956e83b7004c03e836710be0b542f681db0a3a13fc0208a211552298c4f58a75099a03445a342f78c9e3ee431f41bda7e2401c5164117802601f408b81bd12ce53f400941bd924e298c42f8b81124e4b8208bc85f022e53d4527411786ce293c50889db09fe2e54521407da44e004e0de8013155e2b0417b807d022e02fe18c95f680fb06f417b865300fa2d74513868314aa02fc53d80750082174c0098aaf284e0cbc1c490410e9a2ada17bc2f7017e0c340a38a8b037a0c740f3925e863b02fc0a392db037a19945ae937725850bde05f830d028e016454581bd154a1fec4f8810105ed0c3654580bf037a29ec1d2830d00fa1a0c5528b3118da13f44f8416f82de0fc2186cac1002640940de80bf26ee1b9a17fc6b10c02060c33f41bd94d2004c6d98aae817f004c0de80bf00fa0eb46ba824c85e732fc664831d194107561da8b7a817f2b04009902503aa196c54580bf13e22d748038a27284e32120eacac100262abc0ea8a0d05e60efc5cc93fc85ef03fc6a18c2285e702fc8df41d59582004c77e41bd9582004c4d441178f422ada05fd0c300f902866ea9210812b222439b407d95824094009c07d002602fc52a80950142045c0de953b2186289c18f9427214d045e08b81bd958201f45348013017e18cc29c4117822e051c04a953b0cd2250208bc117017e004c5458a7b0142025452a83a5061e13cc3cd82510dce3fa4a9d8a26822f02fca134095817e004c8df80bf00262a9452a8a8b00fa29a422a81bd144e045c50690c3255a025488484f3156e429c3cd41bd817e21ac5df4117817e004c08b8ab710d6241a08bc07d122502fe03e8a69017e045c0208013151601f453493f115822a9417b8f6119ae27c208bc1bd05e62adc7b089f100fa012c00985e5151604040ea8687077e515c5138779147e2f4408b8349200217c20eac2f3156e06f47b089f10bca004c5458a0d072e07545e780ff25b63b0a0eac01300fa0c7c461925f09be0752179c07d0a7906f60098a8b00fa29a453d81bd27e22194af98d2b141a20dc51389f1070e040468041bd80b229ec0098a8b00fa2a940de8a2729ba32bc279911f171e0a1c1e941bd80fa29a40098059188a2b049058aa5028e03fc9568a7b08e206dc5d5866f023203fc198807d14d2004c54582750eda253496d8caf114613cc35b86bb0f361e5439b870104a220144448333061a0a6c1794013802606f417f95870a36051c29a80d32a9114d603e801305fe146c0a392db01fe561c0258a7b1702183c1df89f1144e0e34a4488a91c71146e03e8a691582004c0de82f685ff2b0403e853485ef2a945989487193106f60098ac100fa29a43a3864f01422ba459a82230a722d7445d401380fa29a43248013175602fe29c8ac080271924a1a80bf00fa1d1c5bd8649030e2ce48b88111011606f40508a330a9a) (ReplayFast.packedGroup 6 0x20c4544413d90561f6c351911d0bc2066c71683f5108a28fa09dc60d046613943c1854d12ee20ac1118bc102760d9c3fa84ab00923dac8028af50a8a0fdc4b3909516da03241ad413b8c1a08cc272854d178204ec2298049028235ec0738e130b3904ee306854d04662f041848631173204ec1e28141027a04bc4008e12861313940fb82330f0615346018797205e03246a480e310562f0457a854502761fb470983090e9e039c0ce88f30796425492f849b1a0a2db209dc60d046613940fb87830a9a300c3cb8d490bc617940718bc1102a4fd4475872721aa17a409d8d768b3b2bd44188aba8a8b1834308823309ca07dc3c1854d18061e5c6a48bc1182a0c1c2ce85450092039c70988148b3b07140648af512ee30942e4874f07ea4254234901f24be499c92887c30a7227d22a6c4e501c608f43c1428787620a1a29ec23721a514e60db89f289c3038c30c861b09c24784034453581c62f5a0a4c08f02920d240ba83f71fea0ac400740ab89121b4405583490ddd14b629a8d2d09ce137c8ad8349289e0fbc1f882b712ee05b429645359a5a139c26f915b0692513c1f882b702da08dc296d2df00d114ae3d7837722dd149664985750c2a1e1228ed02d055d146e0248b990cbe13943188c490a820f142f18507239913f6420807d0b3912ae5cc8bc71691059e5ee816681571b44055884f029111be8008ac90691118e5618bc913e1059e2ae8ca51a5a26bc25b8167001d11461db8ddb1b1e195407b82f115110f768d783c685272a5402087c1152d0a1e6b28243171e44cc3c187db0b1220ac196902d2546136426f90650972562402590672aea0a4c34f848d04a24fd4143845108c654b453c83dd13bd11464f88ac308a228fa231d0fb152e278c518845188b60f761cd837c87a70cbc77343679706039c5ab434ba2ae36b465585fc84af0ef46e241b98c8e47b20bcca51108200945218a4d00ea329c3d895d080eb06e41b389f70716293412b832f00ea196c1a68841194e06dc1be80ff089209b4527834b075e038c62583c723ae137c36e911d0f0a0aac9f587d325f605e21d7c2b31ae22bac3a9439f95b20f1a1b3c1b900ea329c1d68a4e83730d9c5f181b906ce10441cf937726ce115459b439f80ea0e7c1b3824d0cb60d341d786c7131e03840c787a112710ebe4af882f0082176493b8b6700190e7e1b38df715e10d9e208807506ce430c1cf83ad869605da1cfd38f166e27aa1b3c1b9156628149ca8be884db2c34aa141b980ea196c68d83890822115407089451d9a2452070d4cd001a03242e7861a80eb0094521805914e64c440128929069a210422a800d026a561c40e402583720094af981b900ea0094070864f04da2cba070c1b9004a54ec07042e3948a27f42008d3481c303841368075108217dc1b380410d5e0b8c192810113ce0f748ea436780ea03841368fcf0bee051c07f80e104da0cdc84b87dd13ce204c54040e18bee063c070427d9eb603fa136c1b900ea09b42fb839f29ba09f41b691e6860b305415183f284fb009403a81b92a7617dc1cf85bd213a01040a38d6701fe4bac19b950884db06e403a839f282103ce079810a837300941368865170206e403a8c0084db06e413688410bee2b2c13e814708b909f642085f7012d09b60dc8a1d108217dc56587dd264a051ca0f80fe837300940dc80410d5e0d9c9f893db04da01d413e80250e8e0d9c9f887290c6e06e402086af060a4d62136c02504fa193c2fb836727e220ec03a95290e5218dc0dc804115d243641368793075a1dd4877903a875b1abc9ed436780ea09f4012864f0e8e0d9c0de8d1c86cf01d4a084305823e0f1c19e84f084fb17dc03a81b9008209f4516941084fb00949f895dd060906f65bf81bc84db1e5c3ca827d00d506e62fb814701fe01d46b3807f144101d642085f7004a199413682290c624ddc0f381b90082051c03a80ff00fe284450b8c4d13ad06e642080250cca09b431885f703ce08a49bb86770d5e0c145fc9359108a1f6c9ed81b9078d0c1633b83051422285c4de89d6860b0c1465b89da860b1abc6178c35148909b642085f7004a19940f3826d01fe0c141b38a1d144656b4508436784da1172182cfbf00490c0e0db80fe84db00947df826c807b01b43e8803d052d09b601288410bee19940f3814700821abc1368a23185e2942136c6af075d09ae135826d06060c1469c43398cca079e5ae81e6863b51341598e110fa60c14136423bab123b820dcd37b235d060e5b08a8082b70c3c5c885252119031664c8a59005e284a05fc041047611bc37c8c511f0500962fb80bf02b6031401280411ace01640a380ff10821ae40c1884907f2101c5108845251e0f4c1b685d7076a0dd4262893683071ae490d9078804b031435c88450df2174c33e856910920b3433f818502b61db40c180250956015446b81b909a5060e06285d32425029e053818302bd06e664c878682b703140dc8041017e056a18dc0591a2201640a38bc3050e20b4816852b029106e618d85f7028e03fc0dc80bf018a210435c8845163a1f7497c818f00960c74afd431b8bee051c07f80bf018a210435c8a5f00fe2c7450e8aab19321bcc10a8451177106e605f80c50d7206e40ad8040837317dc0a3929c82b71ae44248845059a174c37c867d0cfe15a40c2815b1a52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7341a4834100ba34e40ca82b10556038c0f184ff091217c43f5890b0fe20ca438f806d01ce0a3492c85af09ae1732146c505096e144c0258619296620cc146875a83c702ac3e687db049e07341a483410026336c6668513023e078c781425993622912127c0ab039a0fb41a4834100ba34e40ca82b101c63a34803871f049e198c46582590c2a31bc032819d039e003c2ac87d1199a144c08f8d0e84b3073402e8d3901c602ac15581950692401c127866311961c7c1f682b104b2187c16487d10aa6156403494fb006d0b2602e8d3901c6096430f81cd01560aac0ca8349200e093c33188cb0e3e3a341f682b10f9a162c66680690342073c0078513023e551a12cc1cd06923a3466d424f9d1a336c10bc6191be2162c2be87d0839b017469c8c4a838b196c080891113ad065615882ab011e45ec8a1800f0b4a3fd458083ed214502ae02e8d39015606547278348832b322c0ba83f68157017469c80ab032a02de64580b707ed06560ca80ab00ba34e4071834106921f6425c86190cc631bc7b58b7c832b02ac02e86a31266185c0e280690fa60b844858e1307de0fcc00986ed068209647b587d90d8219e45b887548157065405581c58b1615f43ea40ab80ba065449980aa832b017469c80e30c36187c32f8d6b170d02ae02e8d3901c60f1c8938cdb0c3e187432d86ec80bb01741f48c4b00ba0fa464583eb1396179460e80650b4e02ac746854d032a203408f8634832b272c2f180ab0bca017460e83e90a9a066c0ca80410b9e322c1f58157166622442a3859b0ed203e671e8684815701741f589cb0bca0fa464581c501433a7c050405d889202ac1b880f913960acc77085e3030207343a99063216648bc94980670af615e48d4800f0a9a06fc57587691a7a017440b877f042e093c12887932252204419790c129260df210bc9cb0bc6006456d82630a3237ac184865f1a7d07ee6c3949c839b03e477081290fb60fe4423801283030acc2f088e281f30dc405580e30796085c64583e701f219242358e9f0fb212e425e8559209a37bc30e91710c7e2ecc391873f025e20e207cc21719160f9c1ed832d0796038c1b880ab008211240e684ff091238f46ea81fb01f21a8c426922f0fa61f5c40b8547097a19f42ec89ed148a0e2483d8c9481f313fc645832d094e0f3ca548dad03520b3c0648ebb16b203e44b4835906b60b240c0931283f706fc0fd866303f903e60bf81a9059e032475d8b591c364c841bf89690d4e0d64491835b0592221c43b810301f227820e6c21719160f9c1e580e306e202ac02080130ee61f643eb8e9f0fb6022c0df81cd0eba2114351861909ae136c2e387690e751dce009821719160f2c07183710156010425c875d171a37bc35187558a8e01043aa8a1713da1c1c33e4755985e4ae43aa475d80260f3c32d866300223aec5ac86a912d24c4c67781808a6330bc0bc43cb81c60f1c74680130a9a02ac0208c8b0ab20f9c3ec87d717960f2c2d087db023e361ca4e865b10ca1d72213c64928bd0dc61a08c8b06e210749698ee101050dc6055804105aa004c5e785cf01c6178c61e8ee107f2417c213891723523a7c0df853111c6418c1b885470af21da4008867d0d5237cc42387dd15411da632d87568a6335f400940ab8bca272c05585e50a9a52442ad91430d420f2ca7740ab8bca023c2368e9f015614c210fc0751e0502ae2f289cb0156004c351914328da39d410f4447834e111a1d7c8f5075d159607186631959060637c85d90cfa19fc192925b0e661cc40c08e570aca229c441424f861223dc5ce824e8eb72d546168aaa8e77361c4238a1b0822292237dcaf121cd1bc603a8a148ddf004c373c02514e91b760a3923c8d772a1c53f86e119322962348cdbb28750dbe1b78a76817f010437c80bf2565199609a931c88b3075c22c847886bf0084011835e8c6718640c9861e8c231edc4ae460f8d4a29d2306c0ff14790b1658382c4881f103c1ac45758c3e15d4273877d28a502a60548f168be3122442687d305562c1a124c41d06820de41ba83b1049117a64d288b4850b1fac142823d28a6139c4b545d79ae24e4c0e38199123117261558b0488c7118c0d74371a0be139c3c2823d06e2307a251c76309451386032865d01ce18842f384ea858b038c16284e08b3b038c162853484e710447f4832f04e50f2e18381cd0b5a003a020c041079515362328bee82d305a41f8454587620c32231c87f11650e6607483d7105646342178bda8527038c5c285348083010454b8293073227fa149c4630a8a0a4c52d454580822a5c1ca839b148e00e44f141c18072054633081c102a1118e0208a97071e2862229c76910ed0f2e0208831152d0d9e1de80d902950c261a3949483ef25bc28791af0c8504f675d82f92a92009475d883110d104ee0128012813f07dc5e08141027a384c3f5813b221a198432f87db229647841b3809e827b04ec0fb83c7027907de27281410f061424184827f0f3504f60a084e515a2452c5e081f7226e027c7eb813c86cf1a8c4228462828305046b6813c861304ec8e784e5178224fc942859b2b65050627287831da6086409ec82d027713940fb8783178208cc2a685e512ee04ec0a08b570c4244742c5813d0dd9050611984e503ee1e0c2a68c030f36197c57a865909e6178c2e78e970c4e) (ReplayFast.packedGroup 6 0x49c409a80f880bb0cb40a383e900ba06fc3ef81a9002e1e5446f405d865a02043cf803d11be07f400b81a8807b18ec3218657184d00b6008814700320acc0168129121635c4770819b02ca0b1c050402d8022051c4e58ce105660d1c16a80410ea6418c85992931b2e36142bc802d0df2286c5248637065e11541c486530e9a0df45a6912f1a7e327a016c011028e010415988e310aa418c2a389cb252642cc67085cf05aa1a140ab9393245e46a451d8817005a009c3298ba4805b195cac386410a1e1c82008c05d005a173c2f2804101c635c49c9819902ae00f4008890b1d2e01b48314011807a017401680e3272617946b8815707f201042e780ab002635f4831801100db151c342403d80ba00b407193930bca35c40cc8919037606042eb865b09fe1d5c3ac8865007a417c2c2857920c500f69c98d7103320eba016c3c7016e017464583ed005a1f5c25c803d12663da201ec0b719160fb401687d70972151c4e581950682055c01e8633008202ac3518e3d0d0100f605b8c8b07da00b43eb84b90682196c30e80c9022631ba016c05d016e322c1f6803d1266242c3ed802d002500f66458341016e00f430f8619032e064a01ec7db19160d044e584db09ae137c477806d121601a416d803d0c36032463788351ec20354435403d99160d0405b83e3139602ac01e805d0cb6198c6af813909420524047948f16350526009873b008104e60258833052e3002036c03d0f9202dc1f68341015601740318fdb00da196c33188031d1a2d640c1895d0f6e34f205bc03d00ba0f1c6458341016e1f2c1f982e10bc204a409c84db09be200a09cc61f0c32068c0c940b780ba0f1c64589cb016e05240c2861d0c3e067432d8663027106760ce8488830b136c09780688273197c0ca8041002602ac00888cb191600f402e86a30c261bb43bf8553260e3334279813903a236ac3998a7e8293272c02e803d078e065402080b719160d0419684a70156032463786630226078c00980110292079415587cf00d2158c26d8ccd0c321dfc35184f31ec21764009882f108a212441482cd247618bc33f876516ce040c0c2887083cb0fcc3eb8b3b097218620cac19515f5052602e86630292078e24485e7033b21446b98b06829302ac645834113623d8452241139916035633183410226035485d905481ab044c33c807d0cc60d04196907701aa42ec40c40d580fa430c06a816b1bca1bea089c67900fa0d041968a1100ea430c0b589f714960e2c68140b780ba00f41e38c8b06820cb44e580ab00ca02dc0d181a501ce06741f9814910b6232c15887cf0226135c26f84b70c2a04e40e293810b8e1d7c4328ebb20f6073664a83810e8229120e2c5ad0b421d5a09cc01300221c7c0e78037101a1afc4af895910f1044e02e803d078e322c0558ccd1bde16ac32d82c9001d02de02e803d078e02dc25c87cf1266187a05bc0ab00ba00f41e380b70cc6232c32d89cb0fae06540208c8b07c24c1c1a0871f1c7a044c42d81a90c3e004c0e884df0272079414641398026198c32d803703fa2034238895f0257071419241138c26068466681cf0b5600da05bc9cb00ba00f41e387d7032a4c1c03180ab1bde186c1cf84d70d462c1c88e81a10026004405b871f039e00dc406895f293a251c43c40b78156044c8618c00815700f42f180ab078e178c3248def00c6019426b84df096e32c431f863b15f2039c8c6810d0b5a1c8a055c5e3078e178c05580b700d2109c64584db0aa60d04666877f18de141c28a958717fd02de05585e31396192402e82ab0256186469380b7025f0d2425c92ca825701742f18649015604ac21582ab00ce04bc7e9834925962bec2b984bd0dda18fc31d84f102721cfc41c412f80ba178c32480ab02560f8c64592c682570aac1f783f306924b2c57d84bd06a902ae2f189cb0c9200f402e81170f961f246108c4b179e0f1c1f9806d00d2242c70982db002602ac351812b199a187428385151ed609345fe8f030d122ce4298813926fd04ae32485e309ae12dc126863b0d122ff2055c6490bc6186469384d7096e3dac126863f025e04acaa2883880db018c4998f54807b017469c80e301560aac15881cd069200f4324806d022e01a46f784d709be12dc31f863b1962072cac3847f17fd045e2c583e480db1f4457085531bde01a201ec0ab039a0fb41a4805d1a72065415882ab01c600f43e88ae10aa6156403480371bde196c33188cb0e3e073c0d0819d0c3d00f605581cd07da0d2402e8d39032a0ac4071806d006e00f425b811709fe17c4485871f0c3e078c0ce88cb039d045e0e68349007a12dc05582b100da00dc12783ed00ba34e40ca80e3042e187c30c865b0cc6232c08b82c8842f07341a4803d096e02ac158806d006e0fb402e8d39032a0aac071911d0b16085c03486630342232c164403d81561f340e683491cd6496426b803d136d0b2638f81ce851b2edc5ac403d839a0d2405587cd1cd60aac92c84db00d2135c158806d006e093c1f6834100ba34e40ca80e309fe12242f8871f03c6232c02581cf033a186c419803d29561d6a0f1c6630bcd01b603687db039a0d2405582ab00ba34e407181e3096e187c3518b07108a004a0f1c0ab0f9a07341a4805d1a720654735925909ae136c0f18841136d078e03e871f24dd01b605587cd049e)) (q (ReplayFast.packedGroup 6 0x13a401340ab806e025c0088147008200b405f883b070e115403e806d0f121db401286dd04e628545e783b9015502fe03e80250c9e02fa04bc02d00fa00940088a73282600dc08f802d00fa0094008803f171e1bc201bc02d00fa009400892ed005a01f40128011006e00fc0a385ed01b6285404b8a7681b700b403e80250022051c0208bcf07722d7457f80bf8cd23d7453540ab84d2027201bc02d00fa00940088a7113f61ee453b402d802200b40098025006e00fc4fd80ab017e1e9c53840bf805a004c0128011006e00fc0558789028e036c0168013004a004401b803f01561e241ea831d028e0e8c05f8137004e272a06dc025256e04d4114931c817f00b40098025002200dc01f80ab0f120f543bf8781235e0c74416812f048d02ae0168013004a004401b803f14de051c598804114e602ac10d80bf101a361c424854d04521f6c1fc8d710efe12dc1ee924e817f1e5c6df82fd220e1f62055c011005a004c0128a71002200b4009802514de051c0208d870fba29da036c2b1123640cc2a7405d9136041a01bc02d002600940088a4314de24a40a3804116620f3c95b8d87109230bc1fc8413082a28541a08037026a532c535867f0cfa335c0ab856913be0fc48d58883077611b445388e106ea06ac06d815f094e040c2a585950c5d00de0168011028e2cc40098025148630bc50a8a6f10d629dc64789df19fa3ab2016c01100ba01b401691af006e365c05580bf10b603f441683c7065a17bc0a382d506de0f3c41785c101f227045248a4d193220a452087610ae230b207cc041010243042e993dd2a6902fe02e802d235e00dc1e391570aa632f441640ab805a01748d780370022051c02084970df202ac42d80fd14021eb454e85ef078d02ae01b8d970022051c02086f91492115416a8a1b07120cbc49a870b0e12125c95b83f922ae158c5f983a480db017431180371b2e0b54008814700821a8c42d83f922ae158c053845500da29bc50d89352582432c358832f07120b0c231847880db115435586a512522854a42832f07120b0c59b835908b221d44508d4680bb00dc6cb82d50022051c020805d00da1a8c42d83f9014e115469e80ab20aa11dc18b8a010d4a27ea055c041014e11540558a1b16b209bc4e383890786094411180bb9cb211da055c27100821b8409a80a70c52040c082882f16ce1a9450a832f138e0e24a2d90c1007a081c00e807a814f290c3528a4880db017400880371b2e0b5403680a1828e04d402083cf105e0dbc050808114360b9c64c9377142502865218a49273a32649bb8a4080db01b402e8011028e04d402083cf105e02040088147008201b4197805d026a00dc6cb83cf1486291452489f7119a24844148c672aa61314256877f14961efc4ba4081865e0e2493b945b192a2d9c106867f0cfa02b40d984b510ee22ac053840f02bd01b602e8011028e04d401b8d9705aa01041e78a151422285c50d8a231b560c947b682ff020612a42c8405d8022345a01ec78900da010201bc011006e21cc07e87eb05aa00b409487f312161a8c0d0819b0156051c01e8691235620b42e791af07ea1f2c0a38d3d008201742a680a101021e542e08c2d065e311c036c76700d902063cb852080bb38f42248d3d0116375419383c11622386c05f809b0f4214da01ec90b006e21cc0cd87eb025220ac02e87cb07e60c1c05d8081011616b42d5803c81031f2c3e483490022051c40b8c2b010102ee008814700820174485803710e6066c09487cb07e60c1c22487c90692129c19681a101fa1a8c016817f0fe61fac16a83cf026a34f471e80bb101a153487380f91cc6044c35d84f31b5503e633f8ebb26262c4470d8b5119323c844ba40bb828e04d416a806d102e0c9c1e0858f10520e1c3a1950116a2262c8cd405d8692129c196803710e6004407e82d5028e017405d806d0692214c1f3854d0ab21f6205dc05d069200b40948011006e21cc07e890b033602ac3f582d5028e1e7c25e87d907ce240c050405d869200b40948011006e21cc07e890b033602ac8d6805c81570bf469783f280bb0d24008803710e603f416a883700ba12f43ec883507ce195c8c283c480bb0cb441587eb05aa00440a380ab01761f7c02e40bb90561c8c01e40ab80221fac0a38349065a0b542ac87d907ce01768c280aa806f00b43f5801100ba0d2407c805d0692129c1968011028e21843f5812905aa1f243e580bb185600dc055808190561454754881f24b100de008814705aa218402e8349094e02ec3e587c9065a0104426802d0252242c3f58e3d00da203c01b816507e606fc0d480170102044e92c881f26ee447a05dc32d1056022c2d685ab101a00f4036405d90c204a402e87cb269901760168129121620b48d788610fd60b54008814700ba3754050816880bb213448587eb025200b4008805d056200dc0b280f906920f1c1f880bb138503e643082d5028e02848d7882d065a0b7c05540d58ba64102055c36f015602de7d78a7081570dbc02085d3105254040558aa70a6e1ee4ac38a0481571d8452583890f163252050c4a7008238f4050806d065e1d4480e40a18f2a020627985091b561aea036ce3d026a237c75d853724b62b540e68629098e25c202ec011028e01044268861121604a416a921118561f642a384c1097a20b402e83f302ae) (ReplayFast.packedGroup 6 0x288400880bd0082176402184551c7a20bc1978fe9187e096c5b389a0808b11540448045006e0cbc61783890822302c7f48b5118620b0c13986a3166e096c006823101c217a45ad4045808a02240088df71082009c61d812318ea146a091c045011200446fb8c3b004e012ca5b9410823f257452e4045804a004453a8847108a0fe43518af1108211c4021803706823f9c022865b0cbe0854ace8043004e0e1c1dc89cd08aa1d2c6cc882713aa2c4c4f440459076010c01383b9023e168ca0840438022010c5548011004e2ac402280112c19047e0088aa8822f004455c41078022004c6fb802703f50116022810f0026009c0218107002237dc07781fb0081041e0878013049a148c341807500a101160168147008200442e98025002601f416a8a21153e1a9457e958713d5010e0838043008a051c0088117004a004c16a8cb8822f01140164107808a02ae00886e700f9010e05586572176011402180bf804e5042055c04500221bba044c02500590116083801909be011461d90c31da5011632481070bc6137c30e8def179e31ba01bc0111441009e02280ab01121f6c01b8027013e1dfc26f80bf020f0d2487240bf996a0c7c4638268806f00dc04487db015600441e7882f1bee004c03e80bd1b2e216c51080410d462a7c37c8107150a17640408a4e806f004404480bf1bee004c3ed802722ae1b8c03e80450156365c51083f9022e00dc0c78cbb149e0e1c22a821c822f0cbc2f18649073902fe04487db01560114013809f0efe1e0427384df0e9e0b74123915b22ae32d42238d2681130224013809f015601140b580e30bc6027413388c309ce182c41a883b017e456c2439084817f022401380ab008a05ac04f85e3013a230c305883509ce0bf441580bf138a455c43541139692300207cc32f1339022600880f9017a010408380bf0156011401383cf105e38f460084ab1ec2063c54290e70bb2293c0408107017e004407c80ab008a1a8c1638037031e439c197938f180200440558045004e2e641c3837d04a223b43cd84810a12022415183490aca27644e240f9817e02ac02280270022004c07c865f0226179428f87fb1396019c0318b1d0092401451486a3056d044e05f80130022382c58e41099ed6048a083c0270bc605c407cc045180102fe00880270cb602ac02280bf013e06f441d83c502660c7c128911711f9036e0088a4e817f0044013807d0cb602ac022883b200e0f140c786fb149d02ae013801105aa0d0400980ab01f2036c05f40f98fb60e146fb40db8cee02ac022802719f62ed42de82d50022074c32d8013069a0f3c08988450d461acc35a810901b603e408b883b20fa0e1475783df04a21e0c27387ff108e0aec08389210835041e22a8383020214cc4ea8317020d045e02281131801042616a8013022e009c0558bb50cb633ec008907d0a6a03d40c38108822f374c0558027176a09343938b9f0cb601145cd81c708fe404448c806519fd044e00882d5004e02ac5da8677008a33ec32d80131882103442383f91c62044c393857f01ea120400782fd1275044e0088ab905aa004c008802701562ed40228cfb0b7a196c6208455163a1a8c0e9905d020f208423d85b103a21da207cc04501b62c2c4fe40db804e02ac67d85e303c247348b840ab868202ac05fcbd1008102ae33b802705aa004c67d8c57002208542fa8a8480c308546608a7e808b009c0228b5d0c9231d458f8bce808b009c8618011008a11c4803878d077e2dec5cc883b00962c7c03091011b9e02845e8846f045d02860088013042a01040958a8480c3009c02283bf16f600443c68013200e085441d8471218603bc58e80410256519a022c027008a01846ba80270c92178c86180110096028412681e1189e05dc08b829d0ffd02868b68026812f19242f184270c3a13ac25b8cb080db1cc439985b927a10186013801100c220d432d806d01de025a036c045004e018441a865b1692430c0088a8500963aec5ac8969065e0734128879b09023abc66184f31c060a746d592af28160102030c045004e430c75d801100da196c050809f02ee012c58f93f521a20a7412881cd065e285c4eb82f500c102860088027008a004c6fb884707f2028441580e3138a098c1568480814301b40088027014201140098df7108e0fe458e86a30082196c8618ebb0c3618640648f6b04b2176438380bf21fa02ac25b8795038a1e3a05fc08b011242dc24084f304a218bc0e68101181d02ae055808d060902ae1a4846d07e10286013801104da03ba04bc045002600440208df70e7501b64358045804e430c27f810f006f004405e8b5900822a1466b89ea804f00b4012801305aa01f40a38011006e01b44818861084615340228043282e2e8c775802680db0044527802d004a004c00882d5028e01042e983cf105e01b435286f901022882036c02d004a01f40088a9e806f00b401280130f1a0044527802d004a004c3c6801100fa2a7c0a3802500260b5403e80410ba60f3c41786a50df231e405080812b0e275a016ca75002300440a3802d00fa009401b809700da02ac01f88651f7e2dcc5bf8a2a815700440168037012e01f401281470bda01045218455017e20ec1c380ab018e079c9bb8a1513720cbc3a68a6a815700440a38041005a02fc01b809701561d1c5748bad166a))) (q (q (ReplayFast.packedGroup 6 0xcdc7ad8b67053e040408285d1061e276c29989d5205239947f19149130612cc1fe89a680130144004801f0bca004467d802d0dfe188c07f807f16d620b4816816301021a8c3688c9910d62d2408f40818aba1794723816680ff007c07780bd10d6044a028c009002233ec00f86870a2202f49a94009802233ec016801f01fe0104028807f0d0e0504004801317a61bd4644407f802233ec016862301fe058c0c18611008200b466b8cfb18ea41b2028ccfb1c520104178802d803e0044016811900a251f453f4051803e2924028802d14020ea400880ff066e01fc9d2874d12a901fe8978c9480eb178c32482ef0be5014600f8a49005a014408c807f00ea327ca4e8393002203fc19b804b153e23fc4ab82d680eb00b408c83b90022007c02880750026043c34a4075803e004407f83b900e901fe028801f002203fc1448013004a29bc3248b5d00eb000450d4051803e29fc0168119002251f2016c01f13ca01449bb807f218600b45768a9b00ea29fc00880ff1492113ca248a6f126a2a7c633860311fe1a8c0c88081178620b4044902d1d5e094413740898022033a040c01101fe010471e8dab1e5613cc3cd82511cca43044c68c06805b007c01689e500a200449bb90c321162a7a03fc01f005a2794028937700222a7ca5a90c3211501d6028801f2b0e2792028c01f008a007c4f295bb12a90116008873c805b004c00f89e5004a29bc331801101fe000485c8a1a803f01f4012801101fe007c521802d008628540698a772b5a29c2021c07d006f004422e402d802203fc03e8025003e00b403f8a14805b007c03e802513f6210419c8a570f8a29da013c01101fe0cdc78d8f5b0a924c7a00fc65b002203fc03e801f004e00b401b90c31d76010c03f8a111c660c2c5d3804b008a07840bb8c4f053a0a4488e811c808b007c016807d002203fc01b807f075a288201bc01f004e00b432d801101fe00dc41d92eb212a0e1c3048043049a143c17b404380fa004407f807f142d00b632d8b5c804f196c00f8b5d003e01f400880ff21864bac84a8ebb00fe2c5c4eb401f802203fc01681b711fa007c00880ff008a113c021802700a200fc29980111d8603fa013cc3b0cb6275408083250082281c2f2802680a3004407f909900f9007e028801101fe01f4016807f142e007c5104051808630ec00880ff008a113c2de833700a22824543837d179a3d92028c02d00a227f400f8a0680a3004407f807d21320116028804500810146021865b002203fc2f281b7142241ac6408a4e808b00b4021865b002203fc0228a450bc61d1c97585bd0a5e06dc0f090d9239a2db2022c01101fe1c1c2ec89d318762c3c4ed4043805a004407f824d008629144e98cfb13b6339432d801118260102021c0450086004407f807d0802113c84b87dd04950116016824d031e0112021c01101fe014402189d280a3004407f83910a72010e67d85bc805b00b41c38b98807f14cc1d48a08805b196c41d8043007e415c1dd802d155601141798b40808b004425f4043802200fc97583bb01fe01f4022804305c5011600880ff007e415c016807d05e6329c84c8b028087345484c903913a900fe03e801101fe4d5c9a38b99070e0c0c4f98d45142100de10f807c805b196c03e8c41013e01d42e0401f8bc6193c126801f004f41ac640401f802203fc0db88fc8023010c0288011022e2a1454f80510102004c02280110086009c10a80371b6202241a68f9b011e1a8c35e802d0d52010401f87b10a5a032400f8f6113d5007e197811902020e3400f8e250e960e041ad8887096217741018876807f02040098011004e011401b8f9b011200fc1979203160620a47b0838b0bba176c9b38b510202221c1c0825310ed00b604786a30102004c0228089006e11242a68c85005a01042f282e51fe9023e028808100260044021821501122c7464c87b114c500b60288081002600440218045042a022401b802d020e1aa4488863106290206022803f00a200dc19780270086004405e82c710c2214c02086a31c7a112454285d9190a27ac4148a9f1d0629d468f815a807f00b40088a4f00a2020407e803f058e04ea040c051006e0d3401680270086004404086630cbe012c05f801302f20efc05085e5011e03bc6e789cb228649fc8a18d2d02123b4205fc0810cc601440168011149e0efc43082c70472365a040c02d002202040098a4f01570efc5af4081806e00b40138bab02f10146013807d006e01d480380aa806f00dc0088045144201f40128841004e2ed401f8a7313925492022c02d01b500de0168011149e004401b82d5144100de00880371bc20114121810701de0102022c3b51076004c0128027008a24249764045817e00f632f8228805b0114008802d004a01f40408051028e00f40218a8525321e9453193770be900b60168051808a00f43b68471004e0204070807d00ea1e9402840e1807a01143d08043150e2a84a2e85328103009c5aa803c808b009c0088ab0807b11c4013804300220114009807d017a0b5471e8081026a2b5431480e111be00f44b1829e81c3011400982d500224992040c04300222a14022801300fa048c021801108aa02f471e8041079e20bc2ec8c8501021a8c0708043004e2a9c4f485a321865042070c045002601f4070412385aa00da070c2d50022) (ReplayFast.packedGroup 6 0x45b201fc009003e004407f8e2d007e007c294403f80224bac00f800901fe38b4ac38049007e04f42b895648093002400f801101fe38b4ac38ebb25d642543a6403f8022007c00480ff25d6425402c804118660354a00403dab7a290a014c44f1bb1009e00880ff003e38b4004c0292b76009c004802d007a0164020860f001200f402c8027005200b400f8bd91c7a39e201eccfb005300f40048029077200fc0248b7b00d9012601e802908f900fe0148074807b00a40049410805300f40148009077231d4630856f048601646e08050807b0124014803d09fa031a01ec01f0f62031a014c0270052010401e85d30012480c0088e6501fd00a60138009003e004401480bd18ea4d4a01ec027007a31d453a403d80121d6a013c009002203fc01e802700b2010419b807f007e022404780a114e64c344e78e9d14d6194c5ae94d88143002401380590082023c01f803d00fe02242e9802d0d4a004407f833725d6399461b89d10c022ddc2ff805b1eb606c437b80a9023612b44b689e8811f00240138059007e00f403f80890082007c00880ff070e530c2e98c9f1c7a399446e8761265500fe047803d0096009c004807f06c652dc01f408f8012009c02c8041011e174c01686a50142290458a8a4a8143007c004803d004e016402080a70142023a053c1db0081028600880ff005a007c0ff9410811f009c004855680ff004c03f8025298501b602c8041005a007c03686f90d4a029c4ef8a7703be023a036c02d00b2010437c801f014201b447340a194ee4f8c398408980223602028c01f00262cc401280112af203fa013c03d00a231d42de8089001200449758026811301442f18c7f0111025e8168d630a0e0b045a24089802203fc19b803d00a231d42de8009003e4bac1a2852f18362592028c03d00a202242f1836316d6025c5bd83650105022601e8075802203fc004802d12ba058c3d58a0280a3022403a8c6100a102265ba8075803e21aa028c009007a00fe00892eb0b7a009a01ec03d0012037c5c78c3b2b762d3c008802d001200f4add8c3b01be2e3c6b3818f00821be43528c99279d00f6004803d19a64ddc028807517b200fa03ac0e916521a2c61480e3279100fe0208135007d0146016800919a6010437c93770776004c41d80250cae198c332403f805a1be40c7931d29a21a943d08d40807b00440048bd901fe007c1dd802d19f6063c02c8041026a38f473280b70e861a9464c832518be1ccc9e780f701920744335814e8013002401e801f007e0a241b68543172653748f3403f801200f40448a5100a2043c01f8ab90bc601d4128882d065a325204ecb6b0525014601e8089031e00243a4804b0a662944016801f002203fc53b805107724bac19b839303fe0df40208251017a23fc16b40518012063c028408980122f6401e809d017a01040048749011200b400f8a4f0df2023c03681df0d4a277a04ec0090e92012c044802d002203fc05083b915fe23fc41692eb05ae0cb481682510a2a07b41be94c321d603dc3218b650de6027402040a180121d24044802d1a22010437c80a0817f18ec160863e811300f4004810f19f601463a48c008013002402889fd01122784add8b0a811329140168a8700220cfc07f4051801229140168a87002203fc496805114d60224add89e11e7a077c05f87030e0a030c2db86b70e71030e1c981df201a0ffc7a740bf8726077c81a87370ada40347a785b307fd0226004805116ba2a1c00f8a590cde22e43db8a8080a300f4004802d19f631d434388f900a21bcc71d80ef0da20abc652902c80a30224016403d801200b400f8013004a00f40288a6b042a33ec044c1d9150d01fe0098025003e004407f930d05f101460098025003e004407f886b106a2dd40619578807b007c2a18013004a002400f8a6b10d62d22004c01f002203fc004807f007a004c59880252af100f63118009003e022405f94a7019e19bc26a843b00a215bc01e40bf8c46002400f807f026a010446486230012022403f8135005a1bfc6d08009017e148c311801101fe01fc0208135005a1bfc3c4882f0d4a0c945b381031cca159c7b640cf80a220ea05fc6230012007c044807f008200b437f866f16ba0286267809d8d4a01b2044c009003e188cadd818f00fe04d4020802d0dfe004407f882f25d639946d58325096613cc5b38103020a023c3cd825100b6022485b858f149e11cc04e85b70d4e24ba04ec3371aa20f44108887713220a6c4494089ab7601fc0208009003e188c008832501ee00b437f818f011e07446d584f3026a11a438f809d29960224416409d83a2004407f801f013a1e54128880d18e6016c0e781570cfe354423980a681130eec008902d223e2d7447f879b03da02240a581cf04fe05ec21d837a811f1cdc39986a527c50226072813f02f6073a03fc00900fe063c008801f0c460224009886b004a09ec483891e811300b437f8011003e002403f95bb017a422c04485cf0502189c27990f6811302f488895bb16d620b4816855d011e23fc04486a312a221449598c8317b5023e311911f174613cc4a9830f0d464aca03fc009003e188cafd8623001219dc01686ff002203fcab793b1004a2e442e88c7118da3f8c7ef80131cca040c25180bd074e279a028c02d0dfe188c00880ff105e0e1c1dc83bb25d6)) (q (ReplayFast.packedGroup 6 0x2400e8025000e148c0088cfb009600fc1da80ff004e14cc543802d008a450c0808f5b072e2fc4504402d9572009e01680070b720074012803d19f600fc0048029076a1cc4351804515521a1c5b4911f09e61f144fe802713a9012601287db198637da022c0250bca0074008803d19f620b45b58081205900f601e803f15060074012801101fe33ec4f480450d0e3d7c5024045807a001c2428ab280530094004801d076a2dec004801d004a2ed410a80291c79010e012801d0012218421986e510b100f601e85330f56001a01ec0072bea1e2400e80250d0e00f44af803f801200741da8b7b004900f63c4801d001200943438bb5000e13e4013949c805303c400940278202308a012c009003a43c4013818f002600a40128a71005b1edc0034029805a004c0128029000e148c99a8a6f21c601046b38a74805b0024878801c804f002400e802d003a00240138029000e148c8ca8029000e148c004801d076a22644208029003a001c2918009063629d2014c0092be60076008802900fa0074012800910ca00fa014c00900521e340224029803a004407f80510025007e03089e4803b007c004801d21861e3480380290025007600e8037800e148c600401f803a001c291801101fe093401b401d803a001c2918009002203fc0de801f006f14a4716401f8012007c4308013003a3d840038523037a00a610a801d002203fc0008a1713ae3534712401f801200745c080070a462dd418f8251106e0e1c008805b01fd007600e8007003e442c50f401f801203c401b401d8082007c37c801d003e00a401e801d0052285401bc037002500f6003800910c229dc53a8ba90d463262014c029003e0104003801101fe00f40098f47142e287c4f69108807b00a4020800700123a3464386bf16562a12014c01f0e5219240208009002203fc0148c8700263d1c5d590de8053004400f8729008219240038523001203fc05a88fb01ee2eac01480131e8e437a014c01101fe00245af83871eb5007e00e8029007a29bc00f801101fe116c32494831436001c29189e5016a0e347dc88fa807b007401e800910ca004401fcb81254100f6004886516e900a6014803d0086288201eca9f0053010400480290086285c4f68d2b0e0e2c3c4eb4029803a002400880ff14de286c7468028803b0024012801310c201f4008836b01fd001e004801101fe001c00e8a57004a004c03e803d0f1a38b201ec009000e007452b802d804a009e8788012803b001c00e8229002203fc00485f9077e1e3464f8013004a277c14f8779061a285200ec007003a0024008802700260094538802d0d062724950402d800e00944948a6b002203fc22d8337001208545378f9f1ec61f9444388830bf223544ef829f14ee18b458790eb0fba12c441189a509a2080c3bd40278012004407f92270f1a43c4716401d80120c64329801101fe007405584af19d10076009802525d9001e013801d14b200240ea801101fe284c004800710c200a60008012800f004407f8a130052007452c800916f20efc0034029803a2964004801101fe01f480c8028803b002400880ff003a009c52e807d176a00a60008a12804f197c004883b077e0ed441a800900222f9407f401d803a007e7b08008803b007400f87290012004407f891d1731007e00e89f913ba04041cb801104f9007600880ff066e1bfc00483bf17322774532892502020bc402080f10026116c61190eb0c5217742ed89891f3e229c46c89a504b6082428183d900ee0582004c01d007e291400f89db0202002450880110ef203fa00fc01d004e007c8618a42803f00b401f801d148a004407f801f14a2009c0048a1126ee29042dc89610e6e3de49758119124242542e88fe30e0209d4199888908060a6c1e8401d807e007403683890012004484a8c9504a203fc1fd8c970446112c013801f2a4e0f0c05d401d80da00741c4801101fe0fec64b82270896002484a8359015232541af802d004e09c437f802903ba012401e85f7133a176c3b18e60809301b41c4801101fe112c1fd84770616325c0049095192a0944111802707860a3a00ec049005a01b41c4801101fe0fec225802704e200fc0049095003e2a04555893915c63d6c64a89e7020a040c1e8801d04124ddc52f87ab00f5012603683890012004484a8c9504a2012407f83fb0896009c01f801f2a4e0d8403a4049805a01b41c4801101fe0fec225802704e2002484a882f0dfe3d6c5b38105020632540008251003a0f44009847704120c2c03a803d00b201042ec8048807b0e241fd801d1eb6040c082844b007a17440244075802203fc1e1828f0446325a036c027007e0024016801f0022288c362807528d201b49bb8a1d1426430c2dc8a15004a004c84580bd0e621a940204075801200fc50b801f0d8a00440139095005a25a464a90c326ee094450a91eb061e2b3450f406d8012288c013946926ee436a02cc01f0022144405e4049934201ea01fc027009200fc0048011005a007c07f92eb00b2004c14495871d765594a00806d1242284452089db099a034477c86032196248c35b898108060dca036c011003e002401f80590026561cab482892aca436c00880ff003e00b4004803f25d601640099587051255942bb8b3e80b3004407f80490012014601280011429012600f8027021e) (ReplayFast.packedGroup 6 0x47632a8d8c81eb0c8c170946e80bf043c02f80f500860e3401f811d00c2011c0b5813504fa1f6c668806c823b03d4021807b00be1f6c08781171c261fac036852304ae361c42281950d461ae40228001029e09b4306409580a21c0404a40f5a7ee08a4046838f25fe017c3ed8113021e056c09a81170fd63344513405f870e044c087805f071e286c97f81f527ee045c7098229008e170c3338ddb1c6a36a202fc05f011b384c08b405f8112044c021838d007e07d403d808b0fb6043c1c3806500c6023418589670ffe01b408e8051050641cc32e866700be04d403082ad01ea00f2156c081165626640d681b7032a0af2141c0470506018447682578f5600f208ec113021e02244b3806d00860e3401f81f50ca21c5c08e803d100e095a151d0fb0269095e42286a30eae16c4410411d8a2e1a32046c043071a00fc0878113011a218c21b8256811b0194031807b0fb61ffc036811300860e3401f808d021e0a8c08e80f581ea2034021838d007e043c160865d0cce04d487d82ac858320340898043071a00fc0fa88450d4646743ab42a3811a1c5c08e880d054504762df811c857b04a40b6860c8577014442383f906a6101c62c860d108a01140b686a3059d0ade6d6812b031e2bda157c06902da077a156cfa911f225ec0c6824b02550a8e32882df0f2e098c8d7832a853f092c0c6829d832a06dc09542918ca22ba2147c18f02550a360898927022d0a2621b84d482d719842c9816a81e742ac07942818cc216ea13fc1950fa109f63f5811684df218c582875e84db05b402042298f8204e2048c04709b208a4048409b808e515c262830f09e614fc136808b0b42026a136c72926e509a63d687a9011d096697f8043071a00fa129c253013e2ac2129c8cf0039004604f80470021089e0ce8226849f1a8c815819c849b05d40ef424b833206b403442478a9a127a11cc17303720fc441581de846306745e2422f8c4218640648c930f0a216c0218113175d08660448c7900fd066e3c0877f12ee2f9c2c3885103ca018c0cd824704320fd2114c1ef06cd089e0c6812a844b02240408051020e228a10fc0e902dd08560ea8214843b05d4020421b8cf6143c3874217830e20b210ac1bd00d1064e0dd8193001d084642b8855037a2bda104c12b25ba0102103ceef19e64dbc0ef42058086044c63442038cc22e820accf7302b2490a0ffd3d31ece28220ebc56b03ae1cbc39689790dd619f20fec6450c760f1c83e84bd03ce44720fdc6af0ba642920f6c3950722023a0f5c5e3129d070628a833c8067191c019416f992605ba0b4c1690381049638b812483cf018c78841e58cee1ba200ac6770029078e33b891883c319dc2af40418d3e01020efc69b008105d60ba804083bb19b402041db8d9e01020ecc6d30081075636b804083a71a3c020416d82da01020b9c1730081073634b804083871b4402041bf8aa201020dec6d5008106ee38e804083731c5402041b78e2601020d9c711008106b63668040833b1b2c02041998d9201020cbc6c7008106562ad804083271c6c02041918aba01020c7c555008106361408040830f17ac02041858bca01020c1c6af0b2d02663308474812f123c04c40338066025a0c0c5d305fd05fe2868ed682f7167c0c6417998a617320bbc5e3097505c632c820482df1b942ba40cd80ce328a010c021019905ae04f8c4882d3199c0f5416799ea261a098c3b10261058e033842482c3188c0dc415b8cc2070a0a7c5e3163d008e01185b4824b178c092414b8af63fba0a4c6591aed051e56e807a82831b8c6fa413f8fde558a09ed281008504eea82801c827350bc0304137a59a00da09acd61008904ce5678042825f136474a412b8d320102094c69d0081048e3508040823f01ec08ec03d02371eac03040ada12a044c3068089008601fc1fd9277192a02f41e881dd08ee02b415e82090359001e0038450822f001c5934113800e4c6a087c00715e9042600387bc820f001c90040ff800e227a027c007009d017e003805e81fb001c44a40fb800e421a078c007277903be00393b681db001c86e40e1800e089206fc0072a25036e003894281ab001c9d940d3800e4f9a067c00727f1031e00392488187001c56340bd800e498205dc007192102de0039266816b001c8fe40ab800e37f2053c0071d25028600383cc811f001c5054089800e2a8a040c007129101fe0038a5280fb001c436407b800e2afa03ac00710cd01b60038ac280c3001c5334059800e19ca028c007151101260038674808b001c53c4043800e289201fc00713dd00f60038ab4806f001c556402d800e2b12014c7a313cd009e3dd8a40804b001c8b7943914a5007e1a4816e803b001c55d4013800e293456f8a52802319846244009800e2c3c5444007801200940138e8d00260044020801d19f600fc5da801f005a002401280271d1a00a400980110082001c3548cd7193214ca016c009004a009c746801d176a004c0088041007e001c53f80ed150d009e00e802718c200b401b4027805a009c00880410012218400992311b0d00b6013801100820074012803d00120ed4343804300262da488f80e3239a01246c34027803a00940048bb5153d004600e802500122ed40138a9f004a002400e8bb5004e004455080f10bca011441686a3205a15745fa80fa804f)))) (q (q (q (ReplayFast.packedGroup 6 0x4f4a5d800f007634220a5c0890ba6079482081ef034a00f46c781270295047608980cd15ee0234087825900ae015403b8089070e580403481ef023a07540d28ddb1b1e19540a5c0f705e2014208ecdad003903bea59949881db19540238e5f02390336033806500aa135408980cd01da019c087825900ae0154023838718d6124c42d40ed82260234087825900ae015403b8043065e1b8c0de85830b0e04d42e980ed007a41043bf803681db023404486f9026a09640878047024e14fc02884f3061d03360468113021e096402b805500ee022402380cd0dc6160c2c3813501da049c29f805109e632ba076c0cd0dc604d40de85d30b0e019408b80ed011a015c3bf80fc81db044c2118db6819b044c5d4811680ef218c0b586df262e171457b4055811a015403b828d0111010609e818f056a010409581c7075501de02a808d00ae0964089872900ee011406680ed030a216c57b801d025a063c3e88041118a04aa076c08d0e52015402b8077008a033405a860d04b2044c08b809580f61be422d80610b72010c1978081023211c4096885b00a20fe47bc85d90e0209d439b8edd07a2025414d8332819b01540468077008a01ec03085b904b2044c351801d025a24bc0284077811a01ec03b805500c2256c0a581170226043c04680610086256c0ea81bd00d21a8c2fb832f00ae04f40e9860d08b6033414c8dbd01de181c1a983d0819b015c0878113019a090407641d385564b2c2a681d327a9052e03b805500ae043c08981170bee1ca405a813d0b96216c57b8435031e163415a814b2a5213b204dc0610f5601ea03bc08d023d015604d808d00da018403d805704b2043c02a86a30f5603c401e8229026a1abc087825900ae0234036804302260e1c00080770c1908a632e814f0c3636f422f40778272045a02ac08d00860964089809b00c201ec02b810f070e1eac07887b7022e00f40368cb30c1a0cbc04081391236074407d8845082e10643f0887f00aa22b403b41d1846e098c184407791d200f40e881cf00a2176433e867f105212d42a5889700ee000e001815e839f194446881ce83a31bcc38380510ca2073e8d7829106550526191841f0556548209cc1f50146153409c841f29c104e60fa824b021a063c8ad812f00d104369839063001e06340dc812a814706540f39063053d026e046806d00c201ec021805704b2044c08780890b72026c028814901461bcc37c80010c1a1ce435186b9008a04e4078401f9236007c406854d001e07a40868173039d007e48d90b30fa206540c8818f0a9a003c8ad801e82930144044806d1b620224036807b0102046423880a30e561c1442287e10fc60cca051c06d00f6018404485b901e2438c39881870d461ae4022864b1986186c69880dc813701ec03085b9065e020408c86230dfe3de40788c9921c61cdc76c86b903a201146618f9b1b7a34c43c0877f0146221c11184e7113a01a406b82bb10860d72046c09b011904f6406827e81b305243e8409b871e043c9d0825902260e1c04d8a1b01e604f204dd3a1071e026c114813481370e3c12c810f2742049c50b94f102264fdc06c8a27070e1ae43da81370136319a123c047024e199ca7640f383ea199c0794229813e04f206cc38f01b2288a0b5c86328de21741918b048293063c0344099a0e6072c0e4814900d2026404b94e0827306146618d31049903663e0813904b2043c023838f00ae044c1c38133027a05ac09396010a7a0a240f78a170efe136404880d901ee477c19281d5035105ae9fb838f04b2043c08987c1027a04e4b0084d480af015c12c415789ee18b207ac7170a2e2c2431d8263235d013e0828103009d02ce422806c80bf01b46c3808880af017c078810f0452017c089838700ae199c059892702d6030a059c1f501ea1fe202bc113021e017c09b822901660e1c016812702ae043c02f802d024e0144021832f026e044c1c38829003a1dbc485805703de056c09a8c670c061a8c0648d8f23be06a20abc051008e173c2e885d9008a070c0ad86610c32242c06082b9025502ce04480470a46010c19780810fb601b4061812700a202cc66888291f82211c3f28db10bb601541a888d709a21dea059c05101120cbc040838710461d8c3b2876f1b0e0ba47e08845108e1f946d88045110e1a8c1a98661030a21dc06081df0206055c059422980be4b520b5c127008e07d4333911320e653ac0e5816b0bc25384aa3416b8eb21d5c04b85c529c2200a07ac86301ea1ff42c2826e825f05b477081a9031a03640c8804081e7011c6ed8d8d0a7a4c3c284812e811b08a49fb405f822e017c09a808d25fe043c0898e1327ee056c114405f811a0e3c08792ff00be1f6c08983870bee045c70987eb27ee07bc51387c1027203cc023884521f61a8c35c8a1b0f52199c8898a1f20e6477c0e5853d031a077a079c655008e04740b58155001e03cc0d19446811b010c1c6803f0226091c0f7808c848f09f4141807500da010c02f87db02260e1c00088470c1a0fe412342a3830e077a141c27d00da010c1c6803f00be1f6c0878113070e07d4141800f06420004423860d07f2119424d428384fa01b43ed8dd3011a044c021805f04fa01b414187db02cb010c1c6803f022607d400088450c1a1a8c0b28239059e0a8a141c54d04af0004306416b821a) (ReplayFast.packedGroup 6 0x70c30d80c90409018e0c8812c802b004400a80d680bb1be403f860d089e010c1fd82051efa49dc0ac80a50152113402e401580fa1222008c09500c6004405380150039029e36d8c191e62135c06e80e7028201a42f1865d014e242c15487d70fa64a4c0f081b31992077c97d9228802b018c36d80111832025479884d701ba039c06481410bc619740b0814b002a054a0b0c0690692455c153816707de06cc6ea85610255004604a806302f201ec0b0809f002205a601e87ad011d058606b809d02f2010c197805100fe015401b81610b9e061464a904104a200f45668daa82c30274021807f012a018c32e86db1df6029c064860d07f6081206bc1790039029e24482031762456204ac09d02f2010c03f806301aa015400e80950c1a0fec197807b01e2029c41580e3192a09447c3808f07a208dc8b140a7813a0fec19780551b363bea04ac65d0db6179c04a80510bc630644e580dc812b01fc32e809d00aa1b6c04a8dad0fd6455c273822e812b122432e86db0bce010c1978081023217dc01b84e12952242c1fc9157012a3a7493b8763020603e41ac818908f102560c780d720c60372031c0950cb2027436d90f900fe035401f804302c201444d58f6b014e018cab5860c814f3ccc79884d70282178c053956b14710586021832f102600fa0a9c09d02c23cc426b81410bc6015451080a7212a28e41ac83fb27fe53fa053d1570692029c7ea885a80c73dac03181a3085643541624063a9523b8403182c4812b1b6c04e817901aa071c2f1864502d218640a9907d09ce00746d687eb030602520a9c5e30c320274021803f00fe054c42d83f9166d071e04e8043007e3214028418385a61f5c94981e082f302740b8c055106105a60c286db135606cc7b581de829706140b4861a813b02740a5883082cf0a9c62d816703c505be37c873082d3061410482070c3105962c0817882a723c425b81ea81430a4c034409d82a605a404e81650211027600e81690db601fc01f809d0cb216740508429087210ec07f860d02e2204c30440a1803240b4a5480eb06f20dd411a80a0813b00fc00e822b02d21b6c0a9816f01d652a42148e77013a01440808325030a063c104409d8bc6191404e416f8db626ac0288101064a0614a5c861f0e8a3e2c0954169803a01f41154165880a3c320abc5e32389054e372801d1b5a1fac0b78285085239dc21e85250525016602c861a8297009409b917f02d22e4c0784027872a009c525413783da4eac03f408d80aa10cc046885a826b1c340ab40d7830a186c30f87450af604aa054c0a901ad029e3fe809580d22c1c30d81a310b501963238ba680771b8c01d8185003a019c03294a91216108c020403b826a1b8c032801d014e52a44858495084602dc306803b1eb60a0404a41358dc6019c10f8433076603a42468dfa825b135c942411d94c61f0455c4117832a04aa087c50f223d03be01f8c51008503365f0863a818340b47d380828133063c3eb408d810e0234047882b072e2dac01f8d91067502361c380871fca023c1cb803e80f3107409e891b0a9a003c0b98b9a80ef06443e840578cc2056c093804703ea02648894055822e023401d806d04b2043c02a804700ae044c1c380770de601e435180c1178204d435c86af011204e40fa86672226033492082a300a1030603c86a300ee1bcc046803b00da01ec12c810f00aa011c0898387026e030c3ee8127020e07d433382470eb21d5c83980970b8a03ba03cc08d007601b403d807919d604da03cc07700760154046805704b2043c0898387178204d403c812701e6041a03cc76d00da01ec2918043010200f4403832f1f3642bc82388491106221c1a988d911aa03f42cc88231302096c3c84077811a00ec036807b00aa148c021832f0102015c12c810f02260e1c03b8623024e1954061803d0eda2e9c403813500023e6c85790471106221c45388c111b2238446a80c101121ae407d835306a203f441185d51302096c1098791054201e428040fd905253dc30240c18c1a04e42e986af0ece060c3004077811a00ec036807b04b2043c02a804702260e1c028807703ea199c88990730392072c06086a32c0e1d5c2e280cd026e030c3ee809701df53840b28068819b015412c8667011a00ec036807b0086020402b810f02260e1c0798ba7007a04d42e886af133204e430640c180aa096403b8667021e011c1c3811303ea41cc046803b00da01ec021805701821f7401b80f3174e4bec09a8cb30c1a07ec09c40c1811a00ec0594077811a00ec036807b04b2043c02a804700ae044c1c3808900ee1984008813701861f74a2b80c1108a1a8c3548185027a077c0a9800e80ef02340448051007601b402181350ba21ae43008353109100ee02b8113019a2bdc42d8259021e0154089803b160e0c8c03b82d118f501de089810f04b2015401d815b023a04dc066808d070e03bc0f480770ec200748938c0d007901de046811304b200ec0e18043065e01dc74e805081df2c1c3308af7008e53846c681c920e601de096801c807704d408e813702260334046810f04b2015c02a807700860cbc1c3814b021e096402a811d0076049c04680c28077044c08780cd03aa01a4191811d15ee096402b805500ee011c046838700a2174408b9471007603f4077816ba526074a01dc04728ae)) (q (ReplayFast.packedGroup 6 0x48a042c11703be05cc0074077800e0ec42198085091a01dc0ea902d25e60362054c187000e02142468483105a40b40c381910382130a053c44502450296052809d800e108c04e94a901ce0632052c00703aa06f44858069055605aa04ec0070846216ca54826d032206543e683490a9a40da04ac187258e20b4049c515017d018e0c280628067001c0a0803309f501f6152800680e7001c21990c680bb0ef4079404f907a001a010c0730042016a00dc967000d00463b384531051001e049801b00fa3044016801b012601f460880a500ba010c01b8789000e0044022807b0036022403f80950d4a3b24628804e812b029402e801b012601f4053807f0c1a113c05640078126006c03e88050152001a02ec789000e029401b8011008a01ec00d808900fe024c03e9043013a1a8c37c8ec90432013e030803f009e049c02e404f808a174c04486f90cfa132c764808100a2060407c822102de36ac39985ff0dee3c844ca89bb03ae26fc41484570415001e052803700f62014403880b000e035400d80a5007a010c008804500f6022402780951d922ef40304095814a024c00d807d014e02b2027c0510ba23dc404a40078126029403d801b100e00f44058809100a00dc0088045011201f4821809d0d46174c37c8ec90cfa08640308547007e1f443ec890b0fe206940d080070c4a0bf494491c100a204dc02740a98fd621545a581a70fa61f441698b2d00d1029e43981d5037a455c6db40a58126006c03e8c11018d027682181d5037a39dc6db4093803a2b4c527408b82e606e40ef401b812601ec00d808b007a02740218055065e1eb4047801d0fd617f405e822307f20d5a04ec01b013a1fac05283a6813b024c00e408b814e006c04e80a901ea022a049c093014e006c04e80dd01ea044421f81110126027400d80a701ba03d43f5864d1a6202f42fe8c110efe34ec428843d09b23c640cf811d01621ea450f8ccf13d102c60588a22823b011c17d41118036024c1d380dc81eb1fac3268bbd0a1e14ec40685fd15d201bc27181e12b5d037604992eb014e006c3b6809d011603d413880dd00aa42540998ab90f52293451b837d18720fec70340f59ffa3b6c8cc40dd813a006c6a990f8811719345de850f0f36436485b91af0bbe022c48681110fee2e0c58281f10389024e0498ab90152453a05ec85b19561e02054c09d014e193400d853b15d2138c1a491570a1e02f455e89c4814f006c04e80a700aa00946a98136814f006c3b6883100fe014406a80a70c1a03fc00e80a9192a3a7462a8103074e010c1fd80730586325c1e8886f057d02a600d87eb00fe02740ce80a901ae39dc02180b7190a00fc2fe8f190cce011c21e819f27ae053206bc5c509c60562053c01d0127006c3f580a5013a1dfc2fe84e309b2455c1a5834912ee26b2037c187036618ea00dc09d014e006c326802d0212143c07a82eb0c71006e053809d0022006c063804500a2174406e8387006e01fc00880ff00aa00940f6882901ae199c0238761121600f404987d30fae11042a0929300dd024e0498295052e08fc4d140dd818e01ec00d8051002201142e880370e5201fc306844f010203fc1be88291f62204c10687610ec6040c4be88b101ba1ee424540dd862240340c581ae809f03fc4148fb10eca013a06bc025294607b2027c763009d031e06b8ad314950086106825e803700b40a580510036010c0088045006e01fc053811d018e4aa4412876f01aa008204ac5d100fe020406a8c3f1fd21ee4a2d81030129006e0a58037014e014406e8707003610a41a0807b00fe029442687b9011e49346cc803e82b3063c2c6414b8516029c1a08429003602944268109249a43e206bc7b501ad0376214819d04620374a5487cb02da4bf206ec4290682067411894a90fe605b406e91ab1b7206dc0074129830e2bba05ec50f0c9a0b644b7871911a22ba4349890f06924d141808e9f07ed029e967801c814b0d042148bc50b9226b204ec0a701e2004404e908b002202949358ca8814b1fac3eb81e720c62c148f383e11b59027605380f1013a01fc00880d5008a0184028908b0ba21fac05e87071b56060427a80a50a4e319c3568043064a020402a832f28b63fa408282c3041a269a010c7630eca174c30180f90586008208ec19d025204740dc81b729620364007842d02da0ac48d587d903220d2204ec14b013902960528bc4823b203c406811d02a706e4007414b81ae029c07887eb0f8220c40ff83a1171e284a094c19d023a52c406e411d901e203400781730252063c3e4915881f3174c77840d99216036206ec19d01ba063c0c8915700d20054073c16d1dc10376599822681af051c41840bd8fd6028c0ce80a9021a063c8ab40a9833a216a053c11d00390296582824f048a4f0200ac18d04990046008801501ae01f4452409d94821f0452840958ec6122a02ec7b9011d005600a809d002217dc02e81850bc63a5c145808100fe010c01b860d0112014422783fb06623df474e81590ec6495c0ae80f880bb0054008809d0bee05e404480a50c46025402a805c812b03c40528647013a05e4021807f002a0252052c09d02f2010c03f80150c1a0fec22783310022022401b808101e217dc08380511bb200fc05e80a51d3a05640ae876301f10296330809d008601fc04ac60d07f6) (ReplayFast.packedGroup 6 0x5c4044806d008a007c083805100ae1ae403d8043005e148c062401f82e2007c05b808f0112015c036804500ca021403d80ad20360fe400e8089008a0334030804912b60252066cbbd021e30342338d70815b05c402b807b015a1f1403040ad8922061c264821a803f05c4044805700da011435c80850eda010c00f832f0449007e032808502e20224036804500f6010c00f80ad00c2256c0c380cc815b010c0228089003a00fc2058c51037602b200fc17100ae010c000860d0d7201ec093806112b6007403e819319f2007a036c065010a05c403d809f00c201b404bc7c5011d01b60b8808900f60214032809f00c216e4021808100ae11c40368051020e0cbc6d88f9b0e6e3b640d88333020204d41e9898480db027c044807b00c216e402b80010c1a438c04f814f01b201b404b406582e201ec01e806504d1034635186a9030a3d5a032c17100f600f4042876d0112010c02b806500a2041c3d5806100021834017804504a608cc5e087db1c26361c210816d03b209b40ef81950f9a377c392402f8d7200ba032c17100ca011406f803f02e201ec01e87ab00ae010c04486b901a20cbc4248417215e01ec01e80850eda0204823888711aa03f430385d509a5037e0b8808900ae019402286b900f63e840b880570102010c03d8089007a0194022832f023211c485786b91f363344441881b01be0ccc39a8703111e0974230837c81bf1c140d8873480cb05c401e807b010a019408d40dd83a2319488e87ef1b7903660c383c703222c82054c5d30151022e045829d001d02f632c8ba6816b0ef40fa81390fde384c1258421025d02ce0c3828e81531abc57e40a5807e3394028409d81f2092a04bcb21078d02460ec81db00d102360c2819701160a74046800e808f006c09286450bc6011a042c831006e021403f804300ae2bcc03d40859062010c00d8091021203c403b860d003a030c02b803700f61f74044807d012e06140318349108e21141fc86a3010a36e43928c0d032a2ccc10e409780ae00dc03d87dd0d52001a048c83100360474061408d8562153c0c883c680fb099440784650562408a03bc00100ad001e00380b280bf001c02f4075800e03ea039c00702f901c600392ee80db001c880405b800e01d202bc00700d9013e0038a54808f2ba447f834911a2003c31e90ef0566478a01dc13d133500d6045840a8067006c1de8056803705c4061800702e200dc036807b0fba006c010c04519a2022200dc05502e20114021803700f603c4003806d0fba02048578fc1208e43ec441801b00a217441978829131a1dc419a40118ba6004200ac12b0322005200dc1b30251001e023801b006600ec07780d9000e008401f4007800e10cc01a807c804300cc01d800701de0364038860d17260084016845b011e03fc1cb8b1700a218241b68c42807700cc02380ef022e03640228033008e001c07785d3086636b435187eb164500ce019803b008d00ce023876d01b20114021832f0112020407780b500a2041c01986a51145011e010810880670364010809d016d008606c801d01b2011c02280210eda00cc028807b000e21047d587eb0112041c3bf8d310eee31b407b803f0122018406f895b0149011e010803b81b2037400e4021805a036400e80f101b203d40448007004238040278039008e00ec330815b012e4014485806909ae0c8ca3884ef0815013e0198051000e00fc080804f038602f40468f5b0c19013e019832500a1008607a80d901e2148c019810701121e2401b80510102001c02285d10eee31b43138103007e00e40218055065e013c052860d08b639943b2876312fa21dc45e805b115600841768142809f036404086a5105226ec33e4033800e03640768433021600cc252801d009e01ca019c0d9003a03b4003807700660a9203bc02d01b2011400380ed0216022424686a3015200e403b896f168600fc2e991af04a22f3c3068c370c02048402d40a981b20114085808901da01ec030895b0151042e07680d9000e218c37e801c81db03b407ac007124e03be06c801c819b0114197803f0092033464e806a81db036400e80b581de1fac06c80ed01ea02dc04e819b016903d606e80ef821203b606c8133008a0224021807b000e03bc01e802d0fd6042c07a811b000e03b4b00821481eb011407a803e8217256c030877f1a62314426c803f02160242077c13301b20224021807b000e05043f58dbd11fe34c48d780ef042a064c15b40ef808a256c077867b00c105060a0812701e1050606c8045011200fc62880f301e104ce06e802d01ba04760bf80f0819725f443a80cb045a0d6a08bc09d074d03961d981ef01ca0552088c4df03b903b600383bd0422216c21b849501d903ce056850f037616a206cc0f302e2001c01880d903fd013e5c98007086636b43f590c7009e090c6b2882b205a09544b5926b09ba2b849c081e525f616b46898122813b1fac003809d042a06f407c40f581a2432c64683f901e903e60e9819503cd03d66d682230d4650544b540f381b2039e711883081b3036400381710866013c252923680e701cc816800708663f3412180dd1102419206ec7eb000e2f0415240bf83f202fc0b840d982e207e400380bf80622fb205ec1c3013901de03b80ad101e064a058c671292d02b60c3896f03ee102c22290ef0322))) (q (q (ReplayFast.packedGroup 6 0x98ca4a4025830a016c02a80270196029c01281db01a2030430a81bf0b1a130c096812b02f6019a051c465056202fa012c0a3019d004e00993850026004402d8025019a031a03cc05b030a20b2000c07900010306060800081a30a4c00040cf84920002066d1330001032e0a2800081932b9400040c597b6000205fc20f000102f61a1800081770f5c00040b992e6000205bc13f000102d62028000816735b400040b186da0002056cc81000102ae816800081534bf40004087810e0002053c4fb0001028e1a78000807300e400040a1979e000204ec1630001026e06d8000812f38440004095a7220002049d34f000102369448000810b02ec0004083a302000203ed183000101d682f800080e73594000407197360002037cad1000101b6075800080d703a4000405d86ea000202dc3410001015620e8000809f08f4000403184860002014c2350001009e1d88000804b0edc000401787660002009c00100220d0420e801327c200a2009c109000200e407840119062005c9d5801710620094000801710620e1c0278013004e00c41218d5322662e3c568806b10561f6c935879b04ca2114351827b0022016409540319062005c0a387b52719009e0008831002e03a4202802700ba0f5a009c831002e0e540094029806207fa00cc80d032a25ea00bc0191062388c00c801703fd00664188019292e01543da92828033000400c802900b600e40fa80f1000200e45c78ad1048601ac02380730b121e54828813080330004014805b106214ac03680b0800b000403685e30c8a001488e86d9085e4bcc04982ca8013000442288470d460fe400494e700320302036c3990001016e0008831070e016c01480bf0a8a14ac5c78ad104862cd402a804700e6162425b806923021e5419190510939006e000808700c6006c1654029906201b402a802880db000401c923680cf00042c18581019d0196683800080bb1974816934f231a18745ed85730275013e1ca804e804f0004418802527560ddc0a8802680b306dc0a94029873600a44f44055850e0002008c0111089012e00081f3035a10c41d9918301ca09dc415902d0e8a01b2023c0011c2610c41b48286808700040c381b3042e378c021902d0c86064405340438002061c6f1865100dd0106000864502ed00ce00083b30cba1262015c001030a384c075861f09be1472007c01b000206143c0877f1986431409f823d04f2020c0ec91e723060162002c0010bc619148358005024a0ec40ab861900960594015800f04ca46e2017c001042e0db400fc12701e5006e0c2806703b6010200bc0310001004603886af270500365c78000801700040cb818503e610c407581a90c3e0d0c0884009800219642ce40078d863e52002c001047e08d488e80a080030154003876d02e2001403f804300ae00043c480d504e5001e0b8807b000a01fc021805715e600da000c005000e05c402b8081008601fc069803d0186044c06a832f001a53348608001109224f42fd8251003a183459b86a30446011401f83090065001e002817100ae0204021807f01a600f4061811301aa0034a6688490b9e03242fd8b370d46011401f88e500f6022402b800501a601fc02181070f56212403080d1007e002c578400580aa05c403d80430102015c00880070eda005c01783cf003601443838005008a007419790af0005001600b8171003600bc0038011003e00740b88057008601444d9807b1f36027c03087070bb20f3c3c4832f001220a401f8005108a19f43ed854703ce418c88e8032800b17643b6808100ae1a8c359803311060804453876b000a13d425a862f0d0a04140af403381c6319200dc1710036005c0038011003e01ec019809700c1000e35785d30f1243ec3f087e3111621fc41481fb115a132c33e8c0d096a06ac001888c8067015c04f864d0a1e011486c879b0d5e110a00dc02f002e001c008801f02e2010c00d80510bb21c1c0198061001200fc02e8045008e007202ec70700ae1abc187852718cd012687d8044808f053c06e403380ae027c02e804517ee00fa00dc171008600440178017000e007c00e805700fa074446891af039e07f401f80a90089005e0b8801d000e004400f802f011a01dc8ad8017014600ec2a6809d0471005e03b915b0fde384c12581f302da06a40978016800f05c400e801b02e2020402b807b01c2007c008804301e200dc019803f25ee183419787dd0156011c02880070202176435a86b310520f4c75a80cb0369006e0b8805700f6006c00f8011008600dc97b860d011a0072008c17100f6010c0408057007a0194022801100a2174402487070d5e007487d80750fb61f843f184190cfa220c2a388e127020cbc2c787670a9501260b8803d0092026a03bc1990fda063c051810c809305c400e8171008601ec03280770c1a00f4061801f009209a2011c1990045012605a80490496008c8ad806903e605b40d480179dc23f1c00b80b92356022a011c7ed01ad00460b8807b007a09a4017817100ca01ec01e80c3003e010c00e80450092008c138832f0021008e0c381b3049602cc157401180ae1abc2e990af010201d487d84170fc220a44438023066a0042036c1910255019600f806502e205a403d406582e2030c03d803d017a046a024c7ef029100be0b8804304ae015a00fc0850eda) (ReplayFast.packedGroup 5 0x2540044001803a0044009800f0016015402d800700ce000400c87db0fda384c3f78089011605b403e84670a9a3b8408a819500ca144c735801a801f002c02a805b000e479c41690e50172032411d400b80f6004c008860d000a023c005909900fd002e007800b002a004400980450d5e174c83c8006802b004400e8007006600fc672804100a1002e00e8011001e18340038005011e010c0288015009a002c7af803f003e1fb470987ef0095007e3cc80068017001c00580ac802b004400e8007000a023c01180b7016601f47af803e801f004c03d80110112003c35486f9002a32640304015802200740098007013e4274022400f8026004403d8089002a018400780450d72007c0838c98803f00740028086801f0074003800f0fda384c041806d03b202f40154015803a00440098007013e00bc022950d00a100361258014800f0424002c01d0022004c01e8005001a00c46ee8e13000e0284046806d0091001e00e801100260014006804700fe1834200803d108d00160098011000e00f40248011000e001402d803d21ca014402f806b0013339401f40058022004c003803d00920074008860d000e00dc01e801f00fe009c004809b011201ac00280a4803f425c00940098022001c01b80110026009c01e809b00120222003c0f1000e007c00e8011007a00a401080450026004400e8029031a00f4668884501121a8c01a4021803a018c285817500e20274048401f80f6004c008800700fe00dcad6860c800f00740088013003e00f40038019004a008200dccd10089001e008801d005a004c00f8051007200fc0808523006e183400d80ff008a1744414892b0c5621ec46c8053000d00f603d801300221f6c3ee800d006d00b63c4801d802201ec01e811b00220074008807b007a09a4016800d00de1f6c26c8013002200b40538045012601fc42290970d5e183404c83c6814f004403d803d04d200b40538011023d029e272806e813701ec7828012812701ec008803d0236004403d803d018609a40088027013501ee008807a810f02c410b40818022004c0fd804480e30614040817500e102066e98012804b021c012406b80d602d405d865d01264634055861d0ae60312039c0110039001e008801300ae00dc00384091105015e00880808027015c008c01301ce004c00880a700e643e2053c01303f101c602d91ab00e22e7c0ef40a383920192050c1d1031a028204cc05b031a025c159826b04c2026403980751cb902663f68098811701d402d807107de05b4a2540198146016c03380010116479412580190a99019e02a818d05663b846b881cd17961532014c05b0052)) (q (ReplayFast.packedGroup 3 0x3e008807b000201fc06a8005026e023c18b847707f2002c02d8007010a013c625400d8002002c02d8007001a1fb47098075011605b48d58ee101522e7c0c687cd0245003600e8011001e0114003800b0012000402d803b123605cc00a8061002e01dc02c80751cba3b84155818d0019005e008801300f6022408383c8802b0074005803b02e6016c003877f016e1e0427184d900d2013c045818d0145003e03c800a8013007400880130002002c02d8007042e479c872809705660114133938b1cb9000600980110016016c02a800f00a200043838009008a1abc636803f002e320c02e40098022000400780510016) (q (ReplayFast.packedGroup 1 0x7402b807b00160f3c003876d000a023c000807f062e0024028800d0e0e035409b818b0626003c02280810d5e411c60684cb10fe000c0d588ad015d) (ReplayFast.packedGroup 0 0x3980110026))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h113 h120 h122 h123 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := posOk (f:=f) (i:=191) ((endpointIff z 62 (by decide)).mpr h191)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u5 := Z3893
  have u69 := Z3894
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3403 u207 207)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3479 u207 207)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3540 u211 211)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2804,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z792,Z4040,Z792,Z792⟩,Z1485,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z3352,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z4125,Z982,Z982⟩,Z1615,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u27 Z484 27),Z3854,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1152 71),Z1768,Z2389⟩,⟨⟨(R u6 Z635 6),Z3967,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u70 Z1944 70),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2883 u64 64) u184 184),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z840 u113 113),(R Z4058 u53 53),(R Z840 u113 113),(R Z840 u113 113)⟩,Z1510,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3424,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4143 u120 120),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1637,(R Z2328 u125 125)⟩,⟨⟨Z539,Z3913,Z539,Z539⟩,Z1194,Z1798,(R Z2431 u127 127)⟩,⟨⟨(R u70 Z674 70),Z3987,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1388,(R u71 Z1994 71),(R u52 Z2648 52)⟩⟩,⟨⟨⟨Z161,Z3158,Z161,Z161⟩,⟨Z884,Z4090,Z884,Z884⟩,Z1530,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z409 65),Z3517,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),(R Z4163 u120 120),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1684 65),Z2346⟩,⟨⟨Z567,(R Z3929 u53 53),Z567,Z567⟩,(R u121 Z1249 121),(R Z1849 u116 116),Z2465⟩,⟨⟨(R u71 Z721 71),Z4003,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,Z2039,(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3303,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z925,Z4107,Z925,Z925⟩,(R u63 (R u27 Z1552 27) 63),Z2264⟩,⟨⟨Z454,Z3661,Z454,Z454⟩,(R u70 Z1103 70),Z1730,Z2371⟩,⟨⟨(R Z602 u5 5),Z3951,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1296,(R Z1901 u69 69),(R u57 Z2490 57)⟩,⟨⟨Z760,Z4022,Z760,Z760⟩,Z1459,(R u57 Z2083 57),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z2814 63),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),(R Z4044 u120 120),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,Z2144⟩,⟨⟨(R u71 Z311 71),Z3376,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z991,Z4129,Z991,Z991⟩,Z1622,Z2306⟩,⟨⟨Z501,Z3898,Z501,Z501⟩,Z1158,Z1775,(R u63 Z2396 63)⟩,⟨⟨(R u6 Z644 6),(R Z3971 u120 120),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1376 27),(R u70 Z1950 70),Z2594⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z856,Z4077,Z856,Z856⟩,Z1514,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z376 1),Z3443,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1037,(R Z4148 u53 53),Z1037,Z1037⟩,(R u1 Z1644 1),Z2332⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3917,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R Z1213 u120 120),(R (R Z1821 u44 44) u164 164),Z2435⟩,⟨⟨Z682,Z3991,Z682,Z682⟩,Z1392,(R u71 Z2002 71),(R u52 Z2652 52)⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z188,Z188⟩,⟨Z894,Z4094,Z894,Z894⟩,Z1534,Z2252⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,(R u6 Z1074 6),Z1701,Z2357⟩,⟨⟨Z572,Z3933,Z572,Z572⟩,(R u121 Z1261 121),Z1853,Z2469⟩,⟨⟨(R u71 Z729 71),(R Z4007 u120 120),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1424 u91 91),(R Z2061 u120 120),Z2729⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3312 u120 120) u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z945 u91 91),Z4111,(R Z945 u91 91),(R Z945 u91 91)⟩,(R (R Z1582 u91 91) u127 127),Z2268⟩,⟨⟨Z463,Z3670,Z463,Z463⟩,(R u7 Z1116 7),Z1741,Z2377⟩,⟨⟨Z612,Z3955,Z612,Z612⟩,Z1303,(R u6 Z1915 6),(R u57 Z2503 57)⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,Z1466,(R u121 Z2100 121),(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2853 u120 120) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z811 1),Z4050,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,Z2150⟩,⟨⟨Z315,Z3384,Z315,Z315⟩,⟨(R Z1000 u116 116),Z4134,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1627,Z2313⟩,⟨⟨(R Z521 u91 91),Z3903,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1172,Z1783,Z2409⟩,⟨⟨(R u6 Z651 6),Z3975,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1380 27),(R u7 Z1962 7),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z4081,Z868,Z868⟩,Z1519,Z2198⟩,⟨⟨(R u1 Z386 1),Z3470,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1045,(R Z4153 u53 53),Z1045,Z1045⟩,(R u1 Z1655 1),Z2336⟩,⟨⟨Z557,Z3921,Z557,Z557⟩,(R u57 Z1223 57),Z1830,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3995,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1412,Z2011,(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3200,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,(R Z4098 u120 120),Z898,Z898⟩,(R u27 Z1539 27),Z2256⟩,⟨⟨Z437,Z3613,Z437,Z437⟩,(R u70 Z1089 70),Z1715,Z2361⟩,⟨⟨Z577,Z3940,Z577,Z577⟩,Z1280,Z1883,Z2477⟩,⟨⟨Z739,Z4011,Z739,Z739⟩,(R (R Z1450 u61 61) u157 157),(R u57 Z2067 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z951,Z4116,Z951,Z951⟩,Z1587,Z2272⟩,⟨⟨Z471,Z3756,Z471,Z471⟩,(R u7 Z1127 7),Z1745,Z2381⟩,⟨⟨Z619,Z3959,Z619,Z619⟩,Z1312,(R u6 Z1923 6),(R u52 Z2545 52)⟩,⟨⟨Z778,Z4030,Z778,Z778⟩,(R Z1477 u125 125),(R u121 Z2107 121),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u52 Z2860 52),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z826 65),Z4054,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R Z2164 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3412,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1004,Z4138,Z1004,Z1004⟩,Z1633,(R Z2323 u125 125)⟩,⟨⟨Z527,Z3907,Z527,Z527⟩,Z1184,Z1794,Z2415⟩,⟨⟨(R u70 Z667 70),Z3981,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1384 27),(R u7 Z1976 7),(R (R Z2643 u113 113) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z876,(R Z4085 u53 53),Z876,Z876⟩,Z1525,Z2214⟩,⟨⟨(R u65 Z402 65),Z3495,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1054 u69 69),(R (R Z4158 u53 53) u120 120),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2341⟩,⟨⟨Z563,Z3925,Z563,Z563⟩,(R u57 (R u27 Z1231 27) 57),Z1840,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3999,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1416,Z2028,(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3207 u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u27 Z909 27),Z4103,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u63 Z1544 63),Z2260⟩,⟨⟨Z448,Z3642,Z448,Z448⟩,(R u70 Z1097 70),Z1722,Z2366⟩,⟨⟨Z590,Z3945,Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),Z1890,Z2484⟩,⟨⟨Z751,Z4018,Z751,Z751⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2076 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z972 u148 148),Z4120,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2280⟩,⟨⟨(R u27 Z477 27),Z3774,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1144 71),Z1754,(R u63 Z2385 63)⟩,⟨⟨(R Z628 u69 69),Z3963,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u70 Z1935 70),(R u52 Z2554 52)⟩,⟨⟨Z787,Z4036,Z787,Z787⟩,Z1481,Z2122,(R Z2800 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2805 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z3372,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z983,Z4126,Z983,Z983⟩,Z1618,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u27 Z490 27),Z3866,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1153 71),Z1769,(R u63 Z2390 63)⟩,⟨⟨(R u6 Z638 6),Z3968,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u70 Z1946 70),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,(R Z4059 u120 120),Z845,Z845⟩,Z1511,Z2170⟩,⟨⟨Z368,Z3425,Z368,Z368⟩,⟨Z1032,Z4144,Z1032,Z1032⟩,Z1638,Z2329⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3914,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1200,Z1799,(R Z2432 u127 127)⟩,⟨⟨(R u70 Z676 70),Z3988,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1389,(R u71 Z1997 71),(R u52 Z2649 52)⟩⟩,⟨⟨⟨Z163,Z3178,Z163,Z163⟩,⟨Z886,Z4091,Z886,Z886⟩,Z1531,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3519,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z4165,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1687 u113 113),Z2348⟩,⟨⟨Z568,(R Z3930 u53 53),Z568,Z568⟩,(R u121 Z1251 121),(R Z1850 u116 116),Z2466⟩,⟨⟨(R u71 Z723 71),Z4004,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,Z2042,(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3306,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z928,(R Z4108 u53 53),Z928,Z928⟩,(R u63 (R u27 Z1553 27) 63),Z2265⟩,⟨⟨Z457,Z3663,Z457,Z457⟩,Z1105,Z1731,Z2372⟩,⟨⟨Z607,Z3952,Z607,Z607⟩,Z1297,Z1905,(R u57 Z2496 57)⟩,⟨⟨Z761,Z4023,Z761,Z761⟩,Z1460,(R u121 Z2093 121),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u63 Z2815 63),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z4045,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1491,Z2145⟩,⟨⟨(R u71 Z312 71),Z3378,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z4130,Z994,Z994⟩,Z1623,Z2307⟩,⟨⟨Z504,Z3900,Z504,Z504⟩,Z1163,Z1777,(R u63 Z2398 63)⟩,⟨⟨(R u6 Z647 6),(R Z3972 u120 120),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1377 27),(R u70 Z1951 70),(R u52 Z2598 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z2944 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z860,Z4078,Z860,Z860⟩,Z1516,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z377 1),Z3445,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1039,(R Z4149 u120 120),Z1039,Z1039⟩,(R u1 Z1647 1),Z2333⟩,⟨⟨Z554,Z3918,Z554,Z554⟩,(R Z1214 u120 120),Z1826,Z2439⟩,⟨⟨Z686,Z3992,Z686,Z686⟩,Z1393,(R u71 Z2003 71),(R u52 Z2653 52)⟩⟩,⟨⟨⟨Z189,(R (R (R Z3184 u58 58) u64 64) u190 190),Z189,Z189⟩,⟨Z895,Z4095,Z895,Z895⟩,(R u27 Z1535 27),Z2253⟩,⟨⟨Z424,Z3546,Z424,Z424⟩,(R u6 Z1076 6),Z1704,Z2358⟩,⟨⟨Z574,Z3934,Z574,Z574⟩,(R Z1263 u91 91),(R (R Z1875 u5 5) u53 53),Z2471⟩,⟨⟨(R u71 Z730 71),(R Z4008 u120 120),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1425 u91 91),(R Z2062 u120 120),Z2730⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3314 u120 120) u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z948 u91 91),Z4113,(R Z948 u91 91),(R Z948 u91 91)⟩,(R (R Z1583 u91 91) u127 127),Z2269⟩,⟨⟨Z466,Z3690,Z466,Z466⟩,(R u7 Z1118 7),Z1742,Z2378⟩,⟨⟨Z613,Z3956,Z613,Z613⟩,Z1306,(R u6 Z1918 6),(R Z2511 u53 53)⟩,⟨⟨Z772,(R Z4027 u53 53),Z772,Z772⟩,Z1468,(R u121 Z2102 121),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2854 u120 120) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z814 u145 145),Z4051,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1496,Z2154⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3385,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1001 u116 116),(R Z4135 u53 53),(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1628,Z2315⟩,⟨⟨(R Z524 u91 91),Z3904,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1174,Z1784,Z2410⟩,⟨⟨(R u6 Z653 6),Z3976,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1381 27),(R u7 Z1965 7),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3097,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z872,Z4082,Z872,Z872⟩,Z1520,Z2201⟩,⟨⟨(R Z391 u137 137),Z3472,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1048,(R Z4154 u120 120),Z1048,Z1048⟩,(R u1 Z1656 1),Z2337⟩,⟨⟨Z559,Z3922,Z559,Z559⟩,(R u57 Z1225 57),Z1832,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3996,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,Z2019,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3204,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z900 27),Z4099,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1540 27),Z2257⟩,⟨⟨Z440,Z3632,Z440,Z440⟩,(R u70 Z1091 70),Z1716,Z2362⟩,⟨⟨Z578,Z3942,Z578,Z578⟩,Z1281,Z1884,Z2481⟩,⟨⟨Z745,Z4012,Z745,Z745⟩,(R (R Z1451 u61 61) u157 157),(R u57 Z2070 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3319,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z952,Z4117,Z952,Z952⟩,Z1599,Z2274⟩,⟨⟨Z472,Z3765,Z472,Z472⟩,(R Z1132 u151 151),Z1746,Z2382⟩,⟨⟨Z622,Z3960,Z622,Z622⟩,(R Z1317 u122 122),(R u6 Z1924 6),Z2547⟩,⟨⟨Z781,Z4032,Z781,Z781⟩,(R Z1478 u125 125),(R u121 Z2109 121),Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u52 Z2871 52),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z830 65),Z4055,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3413,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1006,Z4140,Z1006,Z1006⟩,Z1634,(R Z2325 u125 125)⟩,⟨⟨Z528,Z3908,Z528,Z528⟩,Z1186,Z1795,Z2419⟩,⟨⟨(R u70 Z668 70),Z3982,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u27 Z1385 27),(R u71 Z1988 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z878,(R Z4086 u120 120),Z878,Z878⟩,Z1526,(R Z2217 u123 123)⟩,⟨⟨(R u65 Z403 65),Z3498,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1057,(R Z4159 u53 53),Z1057,Z1057⟩,(R u65 Z1675 65),Z2342⟩,⟨⟨Z564,Z3926,Z564,Z564⟩,(R u57 (R u27 Z1232 27) 57),(R Z1846 u116 116),Z2462⟩,⟨⟨(R u71 Z714 71),Z4000,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2033,(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u27 Z913 27),Z4104,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 (R u27 Z1547 27) 63),Z2261⟩,⟨⟨Z450,Z3644,Z450,Z450⟩,(R u70 Z1099 70),Z1724,Z2367⟩,⟨⟨Z596,Z3946,Z596,Z596⟩,(R (R Z1293 u58 58) u154 154),Z1892,Z2485⟩,⟨⟨Z752,Z4019,Z752,Z752⟩,Z1455,(R u57 Z2078 57),Z2753⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3324,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z4121,Z978,Z978⟩,(R (R Z1612 u64 64) u160 160),Z2283⟩,⟨⟨Z478,Z3816,Z478,Z478⟩,(R u71 Z1146 71),Z1757,Z2386⟩,⟨⟨(R Z631 u69 69),Z3964,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1321 u122 122),(R u70 Z1938 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z789,Z4037,Z789,Z789⟩,Z1482,Z2124,(R Z2801 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z3373,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,(R Z4127 u53 53),Z985,Z985⟩,Z1619,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u27 Z493 27),Z3868,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1155 71),Z1773,(R u63 Z2392 63)⟩,⟨⟨(R u6 Z641 6),(R Z3969 u53 53),(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u70 Z1947 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z4060,Z847,Z847⟩,Z1512,Z2181⟩,⟨⟨(R u1 Z370 1),Z3427,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1034,Z4145,Z1034,Z1034⟩,Z1639,Z2330⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3915,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1210,Z1800,(R Z2433 u127 127)⟩,⟨⟨(R u70 Z677 70),Z3989,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1390,(R u71 Z1999 71),(R u52 Z2650 52)⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z164,Z164⟩,⟨Z889,Z4092,Z889,Z889⟩,Z1532,Z2250⟩,⟨⟨(R u65 Z412 65),Z3521,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u6 Z1071 6),Z1693,Z2351⟩,⟨⟨Z569,(R Z3931 u120 120),Z569,Z569⟩,(R u121 Z1252 121),(R Z1851 u116 116),Z2467⟩,⟨⟨(R u71 Z726 71),(R Z4005 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1422 u91 91),Z2048,(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3309,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z931,(R Z4109 u120 120),Z931,Z931⟩,Z1562,Z2266⟩,⟨⟨Z459,Z3665,Z459,Z459⟩,Z1110,Z1733,Z2374⟩,⟨⟨Z609,Z3953,Z609,Z609⟩,Z1298,(R u6 Z1909 6),(R u57 Z2497 57)⟩,⟨⟨Z768,Z4024,Z768,Z768⟩,Z1462,(R u121 Z2096 121),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2844,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z4046,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,Z2147⟩,⟨⟨(R u71 Z313 71),Z3380,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4132,Z998,Z998⟩,Z1625,Z2309⟩,⟨⟨Z507,Z3901,Z507,Z507⟩,Z1167,Z1778,(R u63 Z2399 63)⟩,⟨⟨(R u6 Z648 6),Z3973,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1378 27),Z1952,(R u52 Z2604 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z863,Z4079,Z863,Z863⟩,Z1517,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z379 1),Z3446,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1041,Z4150,Z1041,Z1041⟩,(R u1 Z1650 1),Z2334⟩,⟨⟨Z555,Z3919,Z555,Z555⟩,Z1216,Z1827,Z2444⟩,⟨⟨(R u7 Z688 7),Z3993,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1394,(R u71 Z2004 71),(R u52 Z2654 52)⟩⟩,⟨⟨⟨Z190,Z3198,Z190,Z190⟩,⟨Z896,Z4096,Z896,Z896⟩,Z1537,Z2254⟩,⟨⟨Z431,Z3548,Z431,Z431⟩,(R u6 Z1077 6),Z1707,Z2359⟩,⟨⟨Z575,Z3935,Z575,Z575⟩,Z1269,Z1879,Z2473⟩,⟨⟨(R u71 Z732 71),Z4009,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1426 u91 91),(R Z2063 u120 120),Z2736⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3315 u120 120) u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z949 u91 91),Z4114,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1585 u91 91) u127 127),Z2270⟩,⟨⟨Z468,Z3696,Z468,Z468⟩,(R u7 Z1122 7),Z1743,Z2379⟩,⟨⟨Z616,Z3957,Z616,Z616⟩,Z1307,(R u6 Z1920 6),Z2541⟩,⟨⟨Z775,(R Z4028 u120 120),Z775,Z775⟩,Z1471,(R u121 Z2104 121),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2856 u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z821 65),Z4052,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2158⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3386,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1002 u116 116),(R Z4136 u120 120),(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1629,Z2317⟩,⟨⟨(R Z525 u91 91),Z3905,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1178,Z1786,Z2412⟩,⟨⟨(R u70 Z661 70),Z3979,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1382 27),(R u7 Z1971 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,Z4083,Z873,Z873⟩,Z1522,Z2203⟩,⟨⟨(R u65 Z396 65),Z3488,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4155,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2339⟩,⟨⟨Z560,Z3923,Z560,Z560⟩,(R u57 Z1226 57),Z1834,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3997,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,Z2022,(R u52 Z2658 52)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u27 Z903 27),Z4100,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 (R u27 Z1541 27) 63),Z2258⟩,⟨⟨Z442,Z3635,Z442,Z442⟩,(R u70 Z1093 70),Z1720,Z2363⟩,⟨⟨Z579,Z3943,Z579,Z579⟩,Z1283,Z1886,Z2482⟩,⟨⟨Z746,Z4015,Z746,Z746⟩,(R (R Z1452 u61 61) u157 157),(R u57 Z2072 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3320,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u52 Z955 52),(R Z4118 u53 53),(R u52 Z955 52),(R u52 Z955 52)⟩,Z1601,Z2275⟩,⟨⟨Z473,Z3769,Z473,Z473⟩,(R u71 Z1139 71),Z1748,Z2383⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,(R Z1318 u122 122),(R u6 Z1925 6),Z2548⟩,⟨⟨Z784,Z4034,Z784,Z784⟩,(R Z1479 u125 125),Z2112,Z2796⟩⟩⟩,⟨⟨⟨⟨Z35,Z2875,Z35,Z35⟩,⟨(R u65 Z832 65),Z4056,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1508,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3415,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1015,Z4141,Z1015,Z1015⟩,Z1635,(R Z2326 u125 125)⟩,⟨⟨Z530,Z3911,Z530,Z530⟩,Z1190,Z1796,Z2421⟩,⟨⟨(R u70 Z670 70),Z3983,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1386,(R u71 Z1991 71),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3103 u116 116) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z880,Z4087,Z880,Z880⟩,Z1528,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),(R Z4160 u53 53),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2343⟩,⟨⟨Z565,Z3927,Z565,Z565⟩,(R u57 Z1234 57),Z1847,Z2463⟩,⟨⟨(R u71 Z717 71),Z4001,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,Z2034,(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3210 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u27 Z916 27),Z4105,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 Z1549 63),Z2262⟩,⟨⟨Z451,Z3645,Z451,Z451⟩,(R u70 Z1100 70),Z1725,Z2368⟩,⟨⟨Z599,Z3947,Z599,Z599⟩,(R (R Z1294 u58 58) u154 154),Z1895,Z2486⟩,⟨⟨Z755,Z4020,Z755,Z755⟩,Z1456,(R u57 Z2080 57),Z2764⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3325,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z979,Z4123,Z979,Z979⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u27 Z480 27),Z3817,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1148 71),Z1760,Z2387⟩,⟨⟨(R Z632 u69 69),Z3965,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u70 Z1940 70),Z2586⟩,⟨⟨Z790,Z4038,Z790,Z790⟩,Z1483,Z2126,(R Z2802 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2811 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),(R Z4043 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1488,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z310 71),Z3375,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z989,(R Z4128 u120 120),Z989,Z989⟩,Z1620,Z2304⟩,⟨⟨Z496,Z3897,Z496,Z496⟩,(R u71 Z1156 71),Z1774,(R u63 Z2394 63)⟩,⟨⟨(R u6 Z642 6),(R Z3970 u53 53),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R u70 Z1949 70),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z854,Z4061,Z854,Z854⟩,Z1513,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u1 Z373 1),Z3441,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4147,Z1035,Z1035⟩,Z1640,Z2331⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3916,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1212 u120 120),(R u52 Z1802 52),(R Z2434 u127 127)⟩,⟨⟨(R u70 Z679 70),Z3990,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1391,(R u71 Z2000 71),(R u52 Z2651 52)⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z187,Z187⟩,⟨Z892,Z4093,Z892,Z892⟩,Z1533,Z2251⟩,⟨⟨Z417,Z3522,Z417,Z417⟩,(R u6 Z1073 6),Z1698,Z2356⟩,⟨⟨Z570,(R Z3932 u120 120),Z570,Z570⟩,(R u121 Z1260 121),Z1852,Z2468⟩,⟨⟨(R u71 Z727 71),(R Z4006 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1423 u91 91),(R Z2060 u120 120),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3311 u120 120) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z937,Z4110,Z937,Z937⟩,Z1563,Z2267⟩,⟨⟨Z460,Z3666,Z460,Z460⟩,(R u7 Z1113 7),Z1736,Z2376⟩,⟨⟨Z610,Z3954,Z610,Z610⟩,Z1301,(R u6 Z1912 6),(R u57 Z2502 57)⟩,⟨⟨Z769,Z4025,Z769,Z769⟩,Z1465,(R u121 Z2098 121),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2845,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z809 1),Z4049,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1493,Z2148⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3382,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z999 u116 116),Z4133,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1626,Z2311⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,Z1168,Z1780,(R u63 Z2401 63)⟩,⟨⟨(R u6 Z650 6),Z3974,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1379 27),Z1958,Z2610⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z4080,Z866,Z866⟩,Z1518,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u1 Z385 1),Z3469,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1043,Z4151,Z1043,Z1043⟩,(R u1 Z1653 1),Z2335⟩,⟨⟨Z556,Z3920,Z556,Z556⟩,(R u57 (R u27 Z1220 27) 57),Z1829,Z2450⟩,⟨⟨(R u7 Z691 7),Z3994,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1395,Z2005,(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3199,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z897,(R Z4097 u53 53),Z897,Z897⟩,(R u63 Z1538 63),Z2255⟩,⟨⟨Z433,Z3602,Z433,Z433⟩,(R u70 Z1086 70),Z1710,Z2360⟩,⟨⟨Z576,Z3936,Z576,Z576⟩,Z1275,Z1880,Z2475⟩,⟨⟨Z735,Z4010,Z735,Z735⟩,Z1428,Z2064,Z2742⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z950 u91 91),Z4115,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1586 u91 91) u127 127),Z2271⟩,⟨⟨Z469,Z3746,Z469,Z469⟩,(R u7 Z1124 7),Z1744,Z2380⟩,⟨⟨Z618,Z3958,Z618,Z618⟩,Z1309,(R u6 Z1921 6),(R u52 Z2544 52)⟩,⟨⟨Z777,Z4029,Z777,Z777⟩,(R Z1476 u125 125),(R u121 Z2106 121),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2857 u120 120) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z824 65),Z4053,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,Z2161⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3388,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1003 u116 116),Z4137,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1632,Z2320⟩,⟨⟨(R Z526 u91 91),Z3906,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1181,Z1789,Z2413⟩,⟨⟨(R u70 Z664 70),Z3980,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1383 27),(R u7 Z1973 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z875,Z4084,Z875,Z875⟩,Z1523,Z2207⟩,⟨⟨(R u65 Z399 65),Z3491,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4156,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),Z2340⟩,⟨⟨Z561,Z3924,Z561,Z561⟩,(R u57 (R u27 Z1229 27) 57),Z1836,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3998,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,Z2025,(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3206 u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u27 Z907 27),Z4102,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u63 Z1543 63),Z2259⟩,⟨⟨Z443,Z3641,Z443,Z443⟩,(R u70 Z1095 70),Z1721,Z2365⟩,⟨⟨Z580,Z3944,Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),Z1889,Z2483⟩,⟨⟨Z749,Z4016,Z749,Z749⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2074 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3321,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u52 Z958 52),(R Z4119 u120 120),(R u52 Z958 52),(R u52 Z958 52)⟩,(R (R Z1609 u64 64) u160 160),Z2276⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,(R u71 Z1142 71),Z1751,Z2384⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R Z1926 u166 166),Z2551⟩,⟨⟨Z786,Z4035,Z786,Z786⟩,(R Z1480 u125 125),Z2117,Z2797⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u52 Z2878 52),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z835 65),Z4057,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3417,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4142 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1636,(R Z2327 u125 125)⟩,⟨⟨Z532,Z3912,Z532,Z532⟩,Z1191,Z1797,(R Z2429 u127 127)⟩,⟨⟨(R u70 Z673 70),Z3984,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1387,(R u71 Z1993 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨Z141,(R (R Z3104 u116 116) u122 122),Z141,Z141⟩,⟨Z882,Z4088,Z882,Z882⟩,Z1529,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3505,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),(R Z4162 u120 120),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1681 65),Z2345⟩,⟨⟨Z566,Z3928,Z566,Z566⟩,(R u57 Z1235 57),(R Z1848 u116 116),Z2464⟩,⟨⟨(R u71 Z720 71),Z4002,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,Z2038,(R u52 Z2663 52)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3302,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z921,Z4106,Z921,Z921⟩,(R u63 Z1550 63),Z2263⟩,⟨⟨Z453,Z3651,Z453,Z453⟩,(R u70 Z1102 70),Z1727,Z2369⟩,⟨⟨(R Z601 u5 5),Z3948,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R Z1900 u69 69),Z2487⟩,⟨⟨Z758,Z4021,Z758,Z758⟩,Z1457,(R u57 Z2081 57),Z2765⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3327,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z980,Z4124,Z980,Z980⟩,Z1614,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,(R u71 Z1150 71),Z1763,(R u63 Z2388 63)⟩,⟨⟨Z633,Z3966,Z633,Z633⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u70 Z1941 70),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z791,Z4039,Z791,Z791⟩,Z1484,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2803 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
