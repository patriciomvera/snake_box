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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201464856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 120410282221763) (lf 9298226494919463764140)) (node (node (lf 270353) (lf 123159530176596) (lf 270353) (lf 270353)) (lf 837768498751226002) (lf 186922681532436) (lf 3326223)) (node (lf 101715094462601) (lf 855787295844221098) (lf 1810525) (lf 3375481)) (node (lf 87046200935750735069642768) (lf 13624713411) (lf 8302034753247350751392) (lf 13422878792))) (node (node (node (lf 1122437) (lf 16912810024) (lf 1122437) (lf 1122437)) (lf 837765199746654370) (lf 14027432133) (lf 1728691)) (node (node (lf 1220629) (lf 15436824678) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 119311441748167) (lf 3424565)) (node (lf 120407060603027) (lf 139100906021037) (lf 123709890928797) (lf 1089543)) (node (lf 12013838499) (lf 125908377182403) (lf 131407143297191) (lf 1106032))) (node (node (node (lf 7379382255801213173892) (lf 14228602964) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8707709976289488486564) (lf 14966972619) (lf 140754468831420)) (node (node (lf 7822122132367603810436) (lf 15705358438) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953542169) (lf 123709622509721) (lf 3178821)) (node (lf 12684861595) (lf 532543) (lf 6510338079) (lf 14228168788)) (node (lf 99517413531813) (lf 56630687948871) (lf 6912811049) (lf 13422960712))) (node (node (node (lf 253969) (lf 126456722931776) (lf 253969) (lf 253969)) (lf 1450033) (lf 1008921229322190992) (lf 3350935)) (node (lf 963853893275631750) (lf 136902151184537) (lf 9150593986187843240088) (lf 3539287)) (node (lf 12819112095) (lf 106115691421873) (lf 1585320401457348688) (lf 16644087928)) (node (lf 127004935774371) (lf 40136939708425) (lf 130857723322538) (lf 1187952)))) (node (node (node (node (lf 1204359) (lf 12483625000) (lf 1204359) (lf 1204359)) (lf 828759099802173604) (lf 129206509461699) (lf 7584211023)) (node (node (lf 1319057) (lf 14227996756) (lf 1319057) (lf 1319057)) (lf 1387139475112755220) (lf 119311307415701) (lf 3408153)) (node (lf 119307280490633) (lf 855786745484361882) (lf 1567303803253391388) (lf 3506553)) (node (lf 123708011454623) (lf 14161633475) (lf 9445746396616225063072) (lf 14362402902))) (node (node (node (lf 73735) (lf 116560312827956) (lf 73735) (lf 73735)) (lf 4094042157) (lf 15906480325) (lf 141303956054201)) (node (node (lf 83417800140907063963435012) (lf 2064602) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 170428060712982) (lf 122609976533143) (lf 3408183)) (node (lf 120409073868947) (lf 139101174472885) (lf 139103053717661) (lf 1187973)) (node (lf 801734203301724323) (lf 125908377247941) (lf 15503769766) (lf 2064519))) (node (node (node (lf 630801) (lf 15302344804) (lf 630801) (lf 630801)) (lf 7449468967) (lf 16040845519) (lf 210014103650366)) (node (node (lf 1237015) (lf 1917040) (lf 1237015) (lf 1237015)) (lf 66524279119897) (lf 123709622493385) (lf 3178833)) (node (lf 14832378013) (lf 106115691405487) (lf 123710025195679) (lf 1785989)) (node (lf 6641602578041397330052) (lf 127007083520195) (lf 8121000009) (lf 14362484822))) (node (node (node (lf 1302673) (lf 16913006656) (lf 1302673) (lf 1302673)) (lf 97318524526761) (lf 14698586323) (lf 3547567)) (node (lf 18143619768341) (lf 1116998273120764056) (lf 122610379350171) (lf 3375457)) (node (lf 14966579355) (lf 141300197728441) (lf 141302345490653) (lf 1187975)) (node (lf 1035920284480454790) (lf 110514274869385) (lf 1941613) (lf 2064529)))) (node (node (node (node (lf 1597587) (lf 117659019165736) (lf 1597587) (lf 1597587)) (lf 828759099802157192) (lf 1053955576194228418) (lf 13503521126143398363182)) (node (node (lf 10403094675) (lf 123159664394326) (lf 10403094675) (lf 10403094675)) (lf 103915996995733) (lf 972894631594852500) (lf 3178785)) (node (lf 7969714099905612644488) (lf 1423172670715166748) (lf 123709890977949) (lf 3416479)) (node (lf 123708011454617) (lf 46734412161093) (lf 15839568036) (lf 15033491552))) (node (node (node (lf 1122439) (lf 125356405981236) (lf 1122439) (lf 1122439)) (lf 12684992683) (lf 5436465223) (lf 16711876792)) (node (node (lf 99516339626131) (lf 15033303136) (lf 99516339626131) (lf 99516339626131)) (lf 3825639465) (lf 999917878962077846) (lf 3277117)) (node (lf 1286173) (lf 139100905971869) (lf 9298167940976811278492) (lf 12080021509)) (node (lf 55528894341157) (lf 8412670172895966150788) (lf 8121016421) (lf 11275477032))) (node (node (node (lf 1679505) (lf 16644522104) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 53331750395977) (lf 141303956119745)) (node (node (lf 5838675991) (lf 2064496) (lf 5838675991) (lf 5838675991)) (lf 106115288703145) (lf 119311307448473) (lf 3424597)) (node (lf 8117414157133615939732) (lf 105565935485086) (lf 122610245099679) (lf 15301910628)) (node (lf 1368103) (lf 118211393151171) (lf 8121098281) (lf 15033573472))) (node (node (node (lf 1433735) (lf 125357748158536) (lf 1433735) (lf 1433735)) (lf 7084346957107568115856) (lf 14430134467) (lf 3195149)) (node (lf 10330428900450345582600) (lf 105016045559963) (lf 122610245066955) (lf 3514795)) (node (lf 8191210140627843104918) (lf 141300197630113) (lf 141302345490641) (lf 11275395112)) (node (lf 22542605918217) (lf 972891882211819716) (lf 139104127639757) (lf 105563317338136)))) (node (node (node (node (lf 73733) (lf 126455112319016) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 14027432139) (lf 131407076245678)) (node (node (lf 12013723795) (lf 14362214486) (lf 12013723795) (lf 12013723795)) (lf 103915996881045) (lf 188022797295686) (lf 3309861)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 139103053766861) (lf 3473791)) (node (lf 8265006124671624741008) (lf 117111478853827) (lf 1892455) (lf 15436144742))) (node (node (node (lf 40134926082057) (lf 136351522422836) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 14027448519) (lf 141304224653501)) (node (node (lf 117108525703317) (lf 15705342052) (lf 117108525703317) (lf 117108525703317)) (lf 4362543129) (lf 136903762043093) (lf 3440961)) (node (lf 6241361941) (lf 9298023808193998979228) (lf 53332690001999) (lf 12885426181)) (node (lf 125905424130211) (lf 47834058006599) (lf 7584145481) (lf 1523857))) (node (node (node (lf 1417373) (lf 117660629778496) (lf 1417373) (lf 1417373)) (lf 16040452267) (lf 114912858317001) (lf 141303889002688)) (node (lf 118207768879251) (lf 136901614280873) (lf 136904298930329) (lf 3408215)) (node (lf 6375612447) (lf 11806208975238779568176) (lf 1008928926440472734) (lf 1917061)) (node (lf 6912532515) (lf 7896134315035445444742) (lf 131407546245291) (lf 15436226662))) (node (node (node (lf 1695919) (lf 136352864600136) (lf 1695919) (lf 1695919)) (lf 12148170915) (lf 8043744303020015894674) (lf 3162383)) (node (lf 119307280507029) (lf 105015911276715) (lf 999920078253867162) (lf 3342703)) (node (lf 53328528777241) (lf 9445602264933595480224) (lf 141302345474209) (lf 1523847)) (node (lf 92919941079177) (lf 972891882211819656) (lf 1135037413930598604) (lf 123155503644696))))) (node (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 101716168319113) (lf 129206375243971) (lf 1135037413527748780)) (node (node (lf 401425) (lf 125358553464916) (lf 401425) (lf 401425)) (lf 1482805) (lf 1531274456545656852) (lf 3178773)) (node (lf 119309428007063) (lf 855787295844221082) (lf 53332555767885) (lf 3408249)) (node (lf 106113677910173) (lf 14161584323) (lf 9445746397716005191840) (lf 14227767303))) (node (node (node (lf 1220741) (lf 12483723316) (lf 1220741) (lf 1220741)) (lf 1053937981860438178) (lf 14832771277) (lf 1720498)) (node (node (lf 46732801122323) (lf 1917146) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 122610110881991) (lf 3506485)) (node (lf 120409073885339) (lf 139100906021021) (lf 139103322218701) (lf 1106053)) (node (lf 11476983971) (lf 117111747322053) (lf 15973802182) (lf 16643981319))) (node (node (node (lf 7379454313395251101828) (lf 14362820694) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 16040714443) (lf 140754468700348)) (node (node (lf 7822230218758660702340) (lf 15435956326) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 66524816023605) (lf 136903762043081) (lf 3162439)) (node (lf 14832345243) (lf 4362592303) (lf 6376054863) (lf 14362001413)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 8121098341) (lf 14227767313))) (node (node (node (lf 385041) (lf 15705047104) (lf 385041) (lf 385041)) (lf 62126769446959) (lf 1008921229322158224) (lf 3416479)) (node (lf 963857191877664902) (lf 136901614182553) (lf 9150593986187843141784) (lf 3178845)) (node (lf 14966595743) (lf 141300197744825) (lf 1585320401457348640) (lf 2064389)) (node (lf 127005338443943) (lf 12101424440460528091144) (lf 1071986469458493610) (lf 16643981329)))) (node (node (node (node (lf 1335431) (lf 105564391079976) (lf 1335431) (lf 1335431)) (lf 792726454291169416) (lf 129207314800843) (lf 7584210991)) (node (node (lf 1450129) (lf 136353669906516) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 121510330671253) (lf 3424537)) (node (lf 119309428007061) (lf 1548349) (lf 123709890978005) (lf 3539321)) (node (lf 106113677893785) (lf 945866985711370435) (lf 1876069) (lf 1785863))) (node (node (node (lf 188423) (lf 117659824472116) (lf 188423) (lf 188423)) (lf 4094009381) (lf 15906611405) (lf 17181909208)) (node (node (lf 86321931657363) (lf 125359358771296) (lf 86321931657363) (lf 86321931657363)) (lf 1396149973103722518) (lf 999917878962176198) (lf 3424567)) (node (lf 837756402579759250) (lf 139101174472877) (lf 9298167940976811344076) (lf 10200743941)) (node (lf 1351717) (lf 7822338331541218279556) (lf 130857387475110) (lf 10200743953))) (node (node (node (lf 9887797121271134814212) (lf 15436562534) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 8781650092566125297862) (lf 141304224751841)) (node (node (lf 1677910035) (lf 16644915320) (lf 1677910035) (lf 1677910035)) (lf 35737953443865) (lf 136904298930389) (lf 3342673)) (node (lf 12684861589) (lf 106115691405471) (lf 123710025162959) (lf 15033171973)) (node (lf 8412490009117514285188) (lf 118211393167559) (lf 8120999977) (lf 1785873))) (node (node (node (lf 1433745) (lf 116561655005256) (lf 1433745) (lf 1433745)) (lf 106114751783085) (lf 14295916739) (lf 3383707)) (node (lf 10330428900450345598996) (lf 1116994424494424216) (lf 121510733439179) (lf 3408225)) (node (lf 12819095703) (lf 106115557105825) (lf 123710025212065) (lf 10200743943)) (node (lf 1035923583082487942) (lf 119311039013063) (lf 139104127639781) (lf 92369177608216)))) (node (node (node (node (lf 1597603) (lf 14631108648) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 1679437) (lf 131407411994831)) (node (node (lf 12013707411) (lf 125358687682646) (lf 12013707411) (lf 12013707411)) (lf 99517816152213) (lf 990909030104334484) (lf 3244321)) (node (lf 7969822190145161576596) (lf 106115557187765) (lf 121510733455565) (lf 3359103)) (node (lf 7084274890716363292816) (lf 55531042054213) (lf 15369535652) (lf 15301640199))) (node (node (node (lf 1237127) (lf 126455917625396) (lf 1237127) (lf 1237127)) (lf 15906218155) (lf 6375989319) (lf 140754200232120)) (node (node (lf 117108525670547) (lf 136354475212896) (lf 117108525670547) (lf 117108525670547)) (lf 3825639449) (lf 999917328870719638) (lf 3350935)) (node (lf 2214830101) (lf 7084401006900703232156) (lf 9298154428528259072156) (lf 12080685108)) (node (lf 88255274378863047984037892) (lf 8412670172896167501956) (lf 6913040457) (lf 12080021521))) (node (node (node (lf 1286277) (lf 2064570) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 62128917192781) (lf 141304157634784)) (node (node (lf 5838659603) (lf 16913465464) (lf 5838659603) (lf 5838659603)) (lf 106115288703129) (lf 136903762026649) (lf 3490133)) (node (lf 1302559) (lf 105015844126878) (lf 1008928926708973774) (lf 15435874309)) (node (lf 3154452519) (lf 127007486173379) (lf 7583899689) (lf 15301640209))) (node (node (node (lf 1695879) (lf 126457259802696) (lf 1695879) (lf 1695879)) (lf 797232803100295312) (lf 14430134419) (lf 3244301)) (node (lf 88520954929301) (lf 103916399648939) (lf 122610245066907) (lf 3539297)) (node (lf 1318945) (lf 7121298999747529801888) (lf 141302345490593) (lf 12080021511)) (node (lf 3288670247) (lf 7969930299079227113608) (lf 139104127639725) (lf 116558433779736)))) (node (node (node (node (lf 172037) (lf 15704850472) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 13758980293) (lf 62129856716849)) (node (node (lf 12013756563) (lf 16913186902) (lf 12013756563) (lf 12013756563)) (lf 846777897163571364) (lf 188022797295638) (lf 3227943)) (node (lf 102815008792731) (lf 103916399665325) (lf 139103053766813) (lf 3506559)) (node (lf 2617548835) (lf 125907571876035) (lf 6912794663) (lf 1916935))) (node (node (node (lf 79791760605864921497911300) (lf 16912908340) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 14966989007) (lf 141304224522429)) (node (node (lf 117110136316053) (lf 15301738596) (lf 117110136316053) (lf 117110136316053)) (lf 8120705081) (lf 119311441764505) (lf 3506497)) (node (lf 6241624093) (lf 1564735) (lf 6510338135) (lf 12885991488)) (node (lf 99517413499043) (lf 56630687899719) (lf 7584145449) (lf 12885426193))) (node (node (node (lf 1679517) (lf 14631305280) (lf 1679517) (lf 1679517)) (lf 12819226791) (lf 123709085573321) (lf 3195139)) (node (lf 118208171548823) (lf 136901614280857) (lf 136903761928345) (lf 3424599)) (node (lf 6375858207) (lf 11806208975238779568160) (lf 1004422578034032798) (lf 917509)) (node (lf 6912598055) (lf 8486430125394151096454) (lf 130307900137643) (lf 1916945))) (node (node (node (lf 927837191354318982) (lf 16913072200) (lf 927837191354318982) (lf 927837191354318982)) (lf 12148170899) (lf 1744981) (lf 3211535)) (node (lf 88520954929289) (lf 105015911276699) (lf 999920078253801626) (lf 3457393)) (node (lf 53330676293661) (lf 9445602263833815416992) (lf 141302345441489) (lf 12885426183)) (node (lf 101716705222823) (lf 972891882211803272) (lf 1135037413930598572) (lf 125354526933016))))) (node (node (node (node (node (lf 1335429) (lf 16912678936) (lf 1335429) (lf 1335429)) (lf 101716705222793) (lf 129207314784459) (lf 1957999)) (node (node (lf 663569) (lf 126458065109076) (lf 663569) (lf 663569)) (lf 1387141674337476644) (lf 119311307530389) (lf 3227925)) (node (lf 88520954912905) (lf 855787295844155546) (lf 53332555767837) (lf 3424633)) (node (lf 106113677910169) (lf 13624729795) (lf 9445746397716005126304) (lf 14228185172))) (node (node (node (lf 1351813) (lf 105565196386356) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 15906513101) (lf 2039929)) (node (node (lf 46732801155093) (lf 1785968) (lf 46732801155093) (lf 46732801155093)) (lf 170428463513638) (lf 122610110881943) (lf 3522869)) (node (lf 102815008776339) (lf 106115557138605) (lf 139103322218653) (lf 1187845)) (node (lf 12013854883) (lf 125907840344261) (lf 15973802150) (lf 16644104312))) (node (node (node (lf 237585) (lf 1786042) (lf 237585) (lf 237585)) (lf 7449485359) (lf 14966972615) (lf 139104060407996)) (node (node (lf 7822230220957683957892) (lf 136354877866086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339638497305) (lf 119311441666201) (lf 3375433)) (node (lf 10805813397) (lf 4362592287) (lf 123710025195735) (lf 14362386518)) (node (lf 125906229469349) (lf 113812943986883) (lf 7584129097) (lf 14228267092))) (node (node (node (lf 647185) (lf 12885819456) (lf 647185) (lf 647185)) (lf 62126769446957) (lf 1008921229187940496) (lf 3449251)) (node (lf 963857191810515078) (lf 864792845361676440) (lf 9150593986187708924056) (lf 3342685)) (node (lf 10671579287) (lf 141300197744817) (lf 1585320401457250336) (lf 2064517)) (node (lf 127005338427555) (lf 114912455614661) (lf 129758144315562) (lf 16644186232)))) (node (node (node (node (lf 1597575) (lf 109962437656616) (lf 1597575) (lf 1597575)) (lf 828755251310133384) (lf 129207314768067) (lf 7449927759)) (node (node (lf 1712273) (lf 16913170516) (lf 1712273) (lf 1712273)) (lf 103916265447603) (lf 990910679573217476) (lf 3490073)) (node (lf 119309428072601) (lf 35738221977645) (lf 123709890977997) (lf 3187075)) (node (lf 123705863938201) (lf 1613893) (lf 130307497435301) (lf 1785991))) (node (node (node (lf 319495) (lf 14631206964) (lf 319495) (lf 319495)) (lf 11879686315) (lf 8707854109071898132676) (lf 17181909176)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 1515577) (lf 999917878962176150) (lf 3506487)) (node (lf 981871590655615122) (lf 139101174472861) (lf 8265136760400524181660) (lf 10201636888)) (node (lf 29140078370853) (lf 8412634141899923931268) (lf 130857387475110) (lf 10201735192))) (node (node (node (lf 1286289) (lf 1917114) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 53331750412361) (lf 141304224751809)) (node (node (lf 2080579607) (lf 2064618) (lf 2080579607) (lf 2080579607)) (lf 66524816023593) (lf 123709622493337) (lf 3375445)) (node (lf 14832345237) (lf 105565935583406) (lf 123710025162911) (lf 15033475168)) (node (lf 8412526040113556504708) (lf 127007486189767) (lf 6778593321) (lf 1786001))) (node (node (node (lf 1695889) (lf 117661166649416) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 14295916691) (lf 3211529)) (node (lf 10330428896601853558792) (lf 1116998273120665752) (lf 121510733439131) (lf 3440993)) (node (lf 14966579351) (lf 141300197728433) (lf 141302345490649) (lf 10201653272)) (node (lf 1035923583015338118) (lf 119310502125705) (lf 130307900350669) (lf 98966247473176)))) (node (node (node (node (lf 873787397950718084) (lf 123156577386536) (lf 873787397950718084) (lf 873787397950718084)) (lf 102815948431523) (lf 6241787981) (lf 131407411994799)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 103916265447589) (lf 990910679573102740) (lf 3277089)) (node (lf 7969822186296669536392) (lf 106115557187757) (lf 139103053766869) (lf 3383707)) (node (lf 8264866511433774596240) (lf 97926681079912863791333380) (lf 129757741613220) (lf 15301927012))) (node (node (node (lf 1368199) (lf 15704948788) (lf 1368199) (lf 1368199)) (lf 11879686309) (lf 7449731143) (lf 140754200232120)) (node (node (lf 117110136283283) (lf 16913268832) (lf 117110136283283) (lf 117110136283283)) (lf 8120639541) (lf 123709622509781) (lf 3375425)) (node (lf 6241394717) (lf 9298023808194401632412) (lf 9298167940976408625308) (lf 1523717)) (node (lf 95119098552483) (lf 1630279) (lf 6913040425) (lf 12080783412))) (node (node (node (lf 1417349) (lf 109964048269376) (lf 1417349) (lf 1417349)) (lf 11745452199) (lf 62128917192777) (lf 141304157634752)) (node (lf 5838725143) (lf 136902151184565) (lf 136904298930377) (lf 3539285)) (node (lf 2214846487) (lf 1581121) (lf 1008928926708973726) (lf 15436128358)) (node (lf 6912548903) (lf 127008023044291) (lf 8120770601) (lf 15302008932))) (node (node (node (lf 1433759) (lf 15705112648) (lf 1433759) (lf 1433759)) (lf 864788446912544912) (lf 14698569923) (lf 3260685)) (node (lf 84122774184073) (lf 103916399648923) (lf 120410684874907) (lf 3457383)) (node (lf 53328528793625) (lf 9445602264933595545776) (lf 141302345474265) (lf 12080701492)) (node (lf 97318121824421) (lf 936859236700815496) (lf 139104127590605) (lf 117657945423896)))) (node (node (node (node (lf 303109) (lf 11275206696) (lf 303109) (lf 303109)) (lf 129205167055019) (lf 14832738507) (lf 7583965233)) (node (node (lf 14161240211) (lf 15034171488) (lf 14161240211) (lf 14161240211)) (lf 846777897163571348) (lf 188022327394326) (lf 3375413)) (node (lf 120407194837147) (lf 103916399665309) (lf 123709890928845) (lf 3539327)) (node (lf 11208532131) (lf 117111747289283) (lf 61029808136231) (lf 1917063))) (node (node (node (lf 110512261243017) (lf 12886425664) (lf 110512261243017) (lf 110512261243017)) (lf 15906218149) (lf 16040730831) (lf 139104127525053)) (node (node (lf 117110136348821) (lf 136354743648356) (lf 117110136348821) (lf 117110136348821)) (lf 8120639529) (lf 123709622509769) (lf 3522881)) (node (lf 10805813403) (lf 4362592303) (lf 53332690001951) (lf 13422862408)) (node (lf 125905692565667) (lf 47834057990211) (lf 8121016393) (lf 12886089792))) (node (node (node (lf 1679533) (lf 123158187999296) (lf 1679533) (lf 1679533)) (lf 16040452263) (lf 123709085556937) (lf 3219847)) (node (lf 118208171532435) (lf 106115288604825) (lf 9150593986187843240136) (lf 3473751)) (node (lf 10805829787) (lf 11806208975238511067168) (lf 1843297) (lf 1089648)) (node (lf 88859811084653856798556166) (lf 8486466157489704943750) (lf 131407411765419) (lf 1917073))) (node (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 186923151433796) (lf 3244303)) (node (lf 101715631349911) (lf 105015911211163) (lf 990912328639266970) (lf 3482023)) (node (lf 53330676293657) (lf 4765294659) (lf 141302345375905) (lf 12886007872)) (node (lf 97318121824393) (lf 113813212455107) (lf 1067481769849749676) (lf 126454038577176))))) (node (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 120410416439491) (lf 7584211047)) (node (node (lf 1187977) (lf 15705210964) (lf 1187977) (lf 1187977)) (lf 1387141674337476628) (lf 121510330785941) (lf 3375385)) (node (lf 101715094446217) (lf 846779546229620890) (lf 1567305453124812828) (lf 3449251)) (node (lf 123705863954585) (lf 14161600707) (lf 9445746397715736690848) (lf 14362001415))) (node (node (node (lf 1613957) (lf 109963242962996) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 14832738501) (lf 25233924152)) (node (node (lf 46732801187861) (lf 16644784248) (lf 46732801187861) (lf 46732801187861)) (lf 170428463513622) (lf 122609976631495) (lf 3359031)) (node (lf 120409073901723) (lf 106115557138589) (lf 139103053717709) (lf 1089553)) (node (lf 12013887651) (lf 125908377215173) (lf 130857387475110) (lf 2064391))) (node (node (node (lf 368657) (lf 15033909344) (lf 368657) (lf 368657)) (lf 4228243495) (lf 16040714439) (lf 1153060608667254972)) (node (node (lf 7822230220957885309060) (lf 16913317990) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279119913) (lf 136903762043033) (lf 3457353)) (node (lf 12684894365) (lf 516143) (lf 123710025195727) (lf 1785861)) (node (lf 125906229502117) (lf 118210990497987) (lf 7584129065) (lf 14362001425))) (node (node (node (lf 9961593105864873607174) (lf 136352327729216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 14430150867) (lf 3514795)) (node (lf 1253401) (lf 1116998273120764072) (lf 122610379350219) (lf 3318163)) (node (lf 12819095707) (lf 141300197744801) (lf 1585320401323032608) (lf 1187847)) (node (lf 783718705347707014) (lf 119310502125765) (lf 130857655943338) (lf 2064401)))) (node (node (node (node (lf 1335443) (lf 116559507521576) (lf 1335443) (lf 1335443)) (lf 828759099802173576) (lf 981897982156300482) (lf 7449927727)) (node (node (lf 10134659219) (lf 14631485526) (lf 10134659219) (lf 10134659219)) (lf 101716973740197) (lf 990910679573217428) (lf 3522841)) (node (lf 6789122479188201341064) (lf 35738221977629) (lf 139103322218715) (lf 3219847)) (node (lf 123708011454621) (lf 46734412128323) (lf 15839568068) (lf 15033171975))) (node (node (node (lf 581639) (lf 123157382692916) (lf 581639) (lf 581639)) (lf 11611234469) (lf 1695823) (lf 140754200232120)) (node (node (lf 117108257235091) (lf 15705309280) (lf 117108257235091) (lf 117108257235091)) (lf 4362543157) (lf 972895731106496662) (lf 3522871)) (node (lf 981886983952621714) (lf 139100905971885) (lf 9298167940976811344028) (lf 11275378728)) (node (lf 55528894308389) (lf 8412670170696942895236) (lf 7584145509) (lf 11274616849))) (node (node (node (lf 1417361) (lf 1523824) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 62128917192783) (lf 141304224555201)) (node (node (lf 47830836387863) (lf 16643981424) (lf 47830836387863) (lf 47830836387863)) (lf 66524816023577) (lf 136903762026697) (lf 3391829)) (node (lf 14832607389) (lf 105565935583390) (lf 122610245099727) (lf 15301640197)) (node (lf 8412526040113757855876) (lf 127008023060679) (lf 8121098313) (lf 15033171985))) (node (node (node (lf 1302663) (lf 14631370824) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 14698602707) (lf 3178765)) (node (lf 10330428900450345598984) (lf 105016045559979) (lf 121510733373595) (lf 3490145)) (node (lf 14966841503) (lf 141300197728417) (lf 123710025179297) (lf 11274616839)) (node (lf 1384489) (lf 119311039013061) (lf 130307900350637) (lf 12483493912)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 129204227498147) (lf 6241755205) (lf 131407344681134)) (node (node (lf 10403111059) (lf 15705227350) (lf 10403111059) (lf 10403111059)) (lf 103916265447573) (lf 1761367) (lf 3293473)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 121510733455517) (lf 3441023)) (node (lf 8265006124671624773776) (lf 112713432342723) (lf 129757741613220) (lf 15435874311))) (node (node (node (lf 1630343) (lf 12080513076) (lf 1630343) (lf 1630343)) (lf 12685025453) (lf 14027448523) (lf 141304224653533)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 4362543145) (lf 119311441764553) (lf 3408193)) (node (lf 4093878293) (lf 9298010295745849426076) (lf 1826911) (lf 1523845)) (node (lf 99517145063587) (lf 47833655337027) (lf 8121098343) (lf 1523729))) (node (node (node (lf 1679493) (lf 116561118134336) (lf 1679493) (lf 1679493)) (lf 12819226795) (lf 101553901283135817486237712) (lf 141304157438144)) (node (lf 87421443301523) (lf 101716973658265) (lf 123709622395033) (lf 3359063)) (node (lf 4228128799) (lf 35738221944865) (lf 1008928926708908190) (lf 1916933)) (node (lf 3154436131) (lf 127008023109831) (lf 131407546245323) (lf 15435874321))) (node (node (node (lf 1695903) (lf 13422690376) (lf 1695903) (lf 1695903)) (lf 12550840499) (lf 14698569875) (lf 3326221)) (node (lf 101715094462613) (lf 103916399583387) (lf 999920078253867210) (lf 3285391)) (node (lf 53330676293663) (lf 9445602264933595545760) (lf 141302345474257) (lf 1523719)) (node (lf 101716168335525) (lf 972888033719779464) (lf 139104127590573) (lf 14630977560)))) (node (node (node (node (lf 565253) (lf 136350717116456) (lf 565253) (lf 565253)) (lf 129205167022243) (lf 15906480331) (lf 13577312605488510795824)) (node (node (lf 7748434236364146507923) (lf 15302606948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828761849185206420) (lf 1540282755446259734) (lf 3391797)) (node (lf 102814874558611) (lf 139100906021045) (lf 139103322218709) (lf 1105925)) (node (lf 11476967587) (lf 125907840311491) (lf 1612349146650951718) (lf 917511))) (node (node (node (lf 6198790635083801870468) (lf 13423296584) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906349229) (lf 13893198023) (lf 140754468831452)) (node (node (lf 6641530511650192507012) (lf 16913301604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120639513) (lf 136904298930391) (lf 3547567)) (node (lf 10537361557) (lf 4362592287) (lf 6510338127) (lf 14227767301)) (node (lf 125906229436579) (lf 56630687883331) (lf 8121016361) (lf 13422362641))) (node (node (node (lf 918828892453732484) (lf 125357211287616) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040583343) (lf 941365585509941392) (lf 3227907)) (node (lf 711652314142883974) (lf 136902151184553) (lf 8265118743802991411352) (lf 3490135)) (node (lf 10805829783) (lf 11806208974138999439392) (lf 53332555735073) (lf 16643981317)) (node (lf 96218610196643) (lf 1646665) (lf 130857723322570) (lf 917521))) (node (node (node (lf 139273) (lf 14631469140) (lf 139273) (lf 139273)) (lf 12550824083) (lf 186923151433748) (lf 3260687)) (node (lf 119307817394327) (lf 102816351084699) (lf 999919527894007962) (lf 3252619)) (node (lf 87045020344130017658339344) (lf 13356277955) (lf 9445746397716005191888) (lf 13422362631)) (node (lf 101716168335497) (lf 120410416455883) (lf 1135037413930401964) (lf 15704719384))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x276c3674a37822e1eb251ac2bf0c4d26b6167817d0c4e158c4d687049227244c23f4a3381a205f424d86d70cd61ba42b14a318f7a05f42b14a2f86820a9a516c96b0e0128ae2e187e49453163c3ea4a2781a2126a512c6cd01a219ac36b849a94470a1c4b5869c944311dc0954a1f8616191250ec2d90c59286e0ba85649433143c32146bd882213fa334c6690d79285e1bc83190f711c3e13c827b00291a9e35387150d0d0f8624e83e101d9196e387865a8ce319c40334a1582ee0cfc1ae4a1385b20842508c0a5090119be337804a941f136c3d68a0d814a11fa505c3bb093128262e187e0940f0fd43e0498788de261a502c38108360ec2501c46909f1280604c80de92cb0cb44b249ff884a10842c749fb93f627f629185f50c7d27ee4c2863f0c8214944b249f9925a103a4fbc427075527d621383b093d327a44fa880d0b8e21c24fac5d30b8a205a4f4c9e9117527b616285f50bee27b24f9c025004e1cf44f8c5cd13df164c3a849ed9216017c4f5c32d0c850b1631f86410656242a01cc2c5007203c24f4c8770b9a2072485c51b1215279e16e8191022d2796194829c93c70f342d149e18736164a4efc2c30c4d2776137821093b7198c375856293b3067414d46c78dfa1b1a4ebc1d10b5927561d3849493a707441524245848a0d724e8c9590e05273e11d805e939b0b6c31649cb8bd2187a4e4c9450931269e38386da9227244c24c496b8e2a1b5a4b0c2db12a7131c318466581a219923a1c5270c891a7e23486228ccb19943af82bf0cca1d7c3138743003e007400d87030cc61a7c367828909021cc439f84670e6a1d2e13b86228e73007400d896a8d0309dc189829a8cc3019c33086808ccb034433246678c920d7430dc61b0ac91996064874312c21994333874b097e18aa38fc46f134d199e332801f0036006438f84b90e7e120436786630d1203c40be86670e711c7e315866592be1ce433289530e95199638f801f003a006c00c801702fa03c4344868b0cc6199434f86cf0dda0a2424087310e7e119c25c8939095e14dc2b18501091a123c1bf80b5002a271e13c8622935f26bc24149c58d9e252e38886ea8ccf262c36986670d46252a4e1c37f07b527064848622937f0c7c32249bd82520c224ddc3290c85258615682b912c21ce24dcc53f0c9126de1d3858e936b0f3c2d149b392aa1ba24d8c25b00f526be3688567135b199437649ab8d6e26a6388869e9297007400d894a934f151425649a585be18c24d1c0f10e121a36378868c93430e9c2c9499f879e12c24cec3a309191ad635387150d69266e3328704933305bc1a849978616190a4cac2770605264e26786309323103427e498f863e0c0a4c6c2990b29262e00f801b090126260e28590930f153c20584fe873b0e7424649858bee017a4c1c2df0c59260625f897f8ca218aa4bec9550d3925ee25c863092f312e4315497785aa18b24bac4c30c5525ce4b786a692e325a4142496f8cd61c04313496d881a13fa352c6690d49259e4b386ce92d70a244b4c69f12cf198c381862692cb0cac02f49638cce1b4a4b0c62d12bf19343b1495d8da6256e37886a292b31c44367495785b218c24aac7150e25254e325876292a3132c315469b8dfe1a6a4a5c94b0c59253e1e78942929b0e9c1fd494b85aa0a2439849498bd619024a3c4cf0c55251636d87070e2d250e23384b7095d249e493869e92830ca41bd493f879e16a249ec42700bd24ee0a78531083a10ac2f2492d883a24b249cc467097212b249bc5930b2210a41d54933888e24ca49ac21f0bcd24ce12f807a9263107c119805e8cf719ec457492f883e13f2496c41f0c7d24ae31082f509f124a61098304924f1c4438146f58dfa1bd2487c47d071a163a47fc0990c4519ee45a890f11fe087410f82190fa21e443a6867b113a10342058405121a005403d805f025209fc28d8922924b02841444923860605bc27c4921825213e248fc34b0605243e47f821f0f221d34487890d1139247606882a692370e4c23e491981a2029424d847f1227244c36b49178856177a487c8ff121e0bfc311490f91fe087c10c889d0fa21e443a684fd116a243c28d805e922b198c34f8286922719ac36649118cd61b5c24c490f8a3213f4486c47708ea0052485c51900bd241e19188f691ff23fc3e887910e9a22d444e8907081a19ec183890984fa09fc00a467b916a0c8c33d49078bca23dc191851b060e188427e48ff8fa21d3447f81410cf622d447b85e4920b17842f3823f083e017a47fc8ff02522272480c8b10b8622aa47fc74d0f2223fc13e8015113a1f443a6812311f623dc45a48ff8e9a1e443e8830102ce23fc2f085e7083e240400a889d0246102c02f807b047a240e12d81a89203103444e48ff82ce1f443c8874d04be01ec22185e5116a227409188f691fb07440d581a88cf71f443a688b5113a0c84202805e8ce319ec32ec04b0cba19c247dc40d0bc923e638a86a691ef17cc2f8805e91eb09dc189830291e70f3c25548f1878a23be203838a91db07640ed88eb8002019c32d870f0cf523a633d806691cf0e042ef48e58c4e16dc471c2bb10c923860f085a891bf0aec31348dd838a164a46dc8330b6e20da46cc8850b6e222246bc2b50576209246ac8d5117a23142d788ce91ab235445b85b7117523562d885c31185) (q (ReplayFast.packedGroup 6 0xf1c2574aa984ee0c02553c39b0b1d2a960e28680950b09fc5424aa3878e12aa550c15d027a065254fc4090715047e08f83028e1b0e942c745fb86120c040a089048bf317e402e85fa813b027431146c38e1a1b0a54bc05b00b217f253ec4690a2a190c50184f7047e0504496805e94bb0f342d4434f82d605bc49c434d869e01d41a64a578a52149c02f4a558a46149402f45398a7215942188498948f016c02e8332926f24dc51ec0270b2528c60dc8590936300d44d84a258046009c2484a0f846e0cca503c4670972123a4a5c011002629621c4c4f909f60e242084715828213f233cc70d0cf11c4e1c084108e23229c267886e8db7008c01384928daf03a4367ca690fc903a63f086cf0fb229540748a290f9a1b5c28787d10d9e1f6424b808d010e1da40368501140e1f041dd8a570a762972368c2e10c5903a62808a290d9e1b5c3e6850f0fa214543e287dd0fc201ac394806d00a2186429d894b0c6e19343de8a250e2e1c4c38887070e2a0e3447383ab0da21b6c374848309b6126c2b180e90f59270629d855a92971b3c3ec87e10c0e1f3436b850f0fa228a429d85010a2a1f144a587bd1282270450787b4929728a436b87cd0a2a1f14280850f0fa2252c3da8a25141f1c5c38987070e2a1b443748a0f14ae1f02512ca290d9e1f6436b87cd0a1e1f4429d87e10c0e156a4a5ca290d9e1f6436b87cd0a2a1f1428787d10a761f8430385010ab6022404387170e261c1c38a86d10db61ba423f849b0ac628c405080e90192043c3d646d78fc228a424b86cf0dae252c3ec85b914fa1f024a5c6d70d9e1f6426785b90f811b5e36787d90a660234044804d00a214d44a5858709aa1b5c3e0494b94521b3c3ec8497011a021c3b4806d0aea1f844a587c114aa281e1fd83f907360f724a5c6cf121b1f6436bc5b90fc11b3e3ee87cd0fd21b3c31087290ed2243427584ed0dae1ee2388c08d010e1c5c38987070e2a1b6c374849914920ed450346d7843e179431e83068d9f1f343f485150e2228f43e887dd1452125c29985010c461b3c20684ff152e298c31b862b0c5a14ec51246cf8faa1f14394805107621c3c3da86d70f820e4c23e86cf1296295a36bc08d010e0fec1fa84db141e0ed43d686cd01a21c5436b849c8e1f1ca43b4870e8e231f7451e87d10f9a28a439487690a021fa428a85eb0f8a163c2c8838d08fa1b3436787150e221b5c3758a570a761f0424c839b076a16a43dc819d1212291a54cc4cf0df928f651e87cc94f71c1c3684a578fc214ec5244a47921a188a514c7cd0f92295c3f28a47098e11bc31187690a6628a42598069140128a63e687c908de14cc03587290ed201b43118a2909fe2a5c17f890907aa1f7430c85e694531f343e4846f0fd2295c3f28a4709861f0428a806b009e1ca43b4806d00a20e1420883ab0fc228a453d85eb153128a626187c10fc201b41c280510822175c5144a998b8a1f52345c7070d15291e29987cd0f92295c3f287e908de12ac28a8a470c6e1f84237806b009e1ca43b4806d153e186454c4a9f8e52014452883d50f820eac514c5c51451291e52b8a46953b0b943184a9b88de188a533c4b714cd299619d8a64953329ec3ee4a5794ae1f22357c6bf0d5d29ee31185df0bc210340d38a7a94af1f843e6846f14ae188c29987cd08de12cc4a680690ed228042628a5a94af295c1e78a5a952f01a40268a95813604aa549c5eb14c52a460528482951f12f452d4a8d80220f5406f84b295170e4c2414a898e521da43878622950f0b741b94a37855a0afc51b4a85812e0c0a541c455150305f42b3494d8b9e25343e04a7f94121f9253ec08d010e1da403683f907f60e641ee4a598502188a4a6c08d010e16dc52c83f88dfb0234043894c8df71bf437d4a7b9212088253cc1190f59297652e849892b7119c25546d38da6256c1434a778bd61f7253ac0d10572289c1a08a39054d2506045808905aa2502539c8f90d9919f633e806694d729ac3f24a7194d61f02537c9b30ac529b61648626948b29141534a6b8b9e1f824b7c6d7057625ba534ca690fc11bbe37886ee94d3170c3ea4a6788ce23ca35ec01102521af2532c0c9054d298e310840d11f60bfc27f4a6181d20a1a52fc46b0c4529764b586e894b7173c3e04a5380d21da407b808f01bd290630c85de8a671fa4299806d00d2145428f8556942f02d415045338a661f824e0c08b0112192419d8a168cc70714108455b86821922299c051009a290429684e70ab611bc3e885330a021f1429b87dd14a61f944e087c114921bac33186cf08fa0e341c987d50bd6163a4e0c7b90986023404383f90ed21ca41e389c094ab16bc3ea4a538b9e1f0452a85b714a629661e787d894ab173c3e087b90e06198c367847d071a295452bc5b70fb129563b48729079e0e2c4e04a53811a021c31382bf07f213143d64a51811a021c527c3cf09860fe2526c4c30c6128c616d82d514621eb2525c0a50511292622a8560948f18ac3f24a458e2e1aae38386aa9487259c23f4a418ab615143e64a3f859e189a299c55b00a2013429a85450a65156e03680690ab2156c51ec50f0fd119ae1dd845509321b5c33586e90ac1289651284db05c61f043d885d30fc128ee1da8910944b1f143e487ad09be28943da82770f7128965128a0e94731b7c37886ac93b7) (ReplayFast.packedGroup 6 0x1a5257ac5c310390b1e16382cd0586201a163c80b058e2092579c2bd056a201a578c89d0a76223a577c43b088a0fe2576c21f0bf52bae229844f0ce12ba624d80d10ffd2b9e05e832705392b96068849e8fd70afc15e87ea95c30ea42ca4adf84b209740d44adb83ca16b256cc5e70f12088256ac44508820e2a568c037006612ba55fc16d01c52ade0b4812a947b009451e4ab188921864546c0750ab115560128023053d154e2aa80770aa527ee039806f0ab1263e0b680e491cf171c2e888bc8f530a7415182790395010e04380428f4b03443fb47a18922053424647918a66144c3c8479d804a008c1514799806e00d42d647958bbe1e243014781833e1e023c8c4e70a2e1e2402f478d881a0e2a3c4c5df0466179a3c0c22f03911ad635a83588efb239c1d4840f0bbd1de632789fa8eeb11c44c740158eba00523b8c7450f011db63a0877c8ed31cec3bc47658eca1dd23acc74d0ee11d263b0876c8e531d643b446ff8e7a1bfa37bc7330ded1bc639686f08dcf1d5437346df8ea21b7a35fc72f0d7d1ace39b86b28d2f1d2434b407b8e5201ea347c7290d1d00c601080308f0b009455f4723849a2ac2021c021008500fe010803e80830084020403b80fe00a401d407b8e4601ea006c00d00f5002e005807a8013002403d40158f4200523c0c78900291df63c280148ef31df400a47758f5200523b8c79100291db63d280148ed31e7400a46ff8f02005237bc77500291bc63b680148dcf1e6400a46df8f2a005235fc77100291ace3bc80148d2f1e3400a468f8ed20052038c071002901be0378014806f00dc00a4035806a0052018c031002901ce0398014806700cc00a404b8d66012a342c6e70d2d019e37b80668cbf1bdc32f40018dfe000233fc6ff0d0919de35f868e8ceb1bc436f40678cfe019a025c677009519ce339804a8cbf19d402540018cbe0002476c02d11d9263e0068a8c8d7b11dc35e463385c618ca39cc2e3156d0f0e13b898e83670ad439c417f810205fa0c0c0810301007600e81b283bb00b40ee4395805e0f0a00fc01f0729115e04284568077006401d40a9803602a255fc22f157d2b0e3268ac2958f0b543404ab181162ac2552c2d1154925063268940938700dc4e149f7804e27da4fac02713e928060198a0088c7023423143dd806e0f721ecc03707b10f6e01b83da875f009c1d740438062010a232c08d08c91186046846088bf023422f40bf804602fa061c0230185030601180c0818b008c0624273811609ca138c08b04e1064e0448192833302240cc403f806200fa020c031008106560448194926700dc49940df8066037a071c03301c5038601980e083d700d40f541e7806a079a072c03301c90eae01383aa818f008c0634275811609d20e7c025039d065e044819683d300d40f441ed806a07b21d8c02707610eb601383ac8767009c1d941cd804a07320e5c0250395072601281c895430224550471388361c4a502c02714092ac61168274921305f4160835a91b3053c29a805d067104f601e8116813b222446c888b121202743c287c506920d2c09e807a92132b7c46cc983013a2b4457087850f8a0d241a5807b1112222c09ec13d079a173c43545a78816184c2ef413d958e168a08fc2b31239027604e886b0b4e260c04e886b15a2169a08dc90911050276558811f130602743e288d9023e04f43c2837506ee09b408d818900f62b1e3098886823704f446c811f06ee0dd41368983111622242e1888304de046c3e287410c82190c4f685f5029214b208dc7850f8a1d0408d411f9562047a484c5c31111047e56d8ad482372b1c08f811b15b1027644588890b86220c46c813d0f0a1f143a08909023e046c30b8a5d03c207dc4f0809c823717bc2ec85ed0c26046c182490984ba09642d483010792242256dc64f11192b6608f8adb0b252b1e0dc81f5158e16a256acad1111622242e188830f0a1f143a08653023e17ac4434ad3807a046255ac3b50b51236657088d88e0f1c2c313411f8b1e164408f83a50386017a09ec707027a21ac4c185a795aa222a09ecab10e0e1e143e2874115a609b4137888911b22ad418183011306222c2e18883027a088c0f081b90b4e164c1e683a5023701ec08d805e91b3236456c4ad38e0e1e143e2874106ea0b7c4458ad311b12b6e1d285fe95af176c27e411f8b1e16441cd81b91212047c00a470795a2222c56b8ad10f8a1d045728317062a2b6c02f46a18e0e1a82382c7070e0a189a56dc88b1112170c56d888295cb2b843c287c50e822b4e2d281e315a52b8e0e1859095c32b4456fc8d911152b760d5897095b72b3c4434ad18c9a22320fdc1f50b4904f655a85fb043e09bc1368ac706062b442d385ed03f6017c09e837695b3260c4454ad790d62b562e7888895a716942d18abb158d2b462f08591043e07d42d38ac7879a0f245634acf8bda177c20d858e959b05a41814acb91ee1902564c219060119e633c8066849708cc1114249849609241524ac780f62424181812500292b1606882b3055228e424f409d9212005404e83028cb7196c0004ac386321902560c0950c4518ce26d8632957f067c0e64abd807a043a55dc1a503460c0255cc3b50b452ade01e84db022d25164a28a26956b24241e485a29567136c3184ab186322232557c41f0bfd2ab610f83009557))) (q (ReplayFast.packedGroup 6 0x4ec09b847e97d7082c3974be985e608825f3c64f0c85015e00380050006005402b874917c3170c4f74bdf843a17825edc1d117ab0d041524bd182de05a41824a3d82d6043a4f9c93f13e51d4602a8021004a04361068211049e09d202bc007000a000c3b28bd1002a192c0868a3d0ea2171437f84c300ad2f460868a3d0c561d442618bd10e7918be171862e97a3001c002800317a904360028003000e04343b2498f8b8e1afa36dc6e7051b16e400a410d821a1d1400380050006192c4c7828d0c5e136437886430db62f6c39946db97a21cec15c830b0c421b6c3a08007000a000c1418a23050214dc5ef428d821a192c4c786430616188436d87410e8a001c0028003055a0a3437b8be10a6e288c5f2c72d17c713643154a23814a288c5134be180060014086864b131e190c1468281000e2f7e4958696931f04343cec003000e00142878696821b04343a2874d0006001400387650a76263c2808bdf0e8200543ce873d14921bb453d8a3d12361d423cec53b0a02001c002800315661bc4316864d0c761cec3ce89db0ded2f7e0018007000a263c589876497bb1934316410d8e8a000c00280070eca263c0868b138a2a1a5a086c74d0a7614040138007000a000c0128741021a18dc31480150b2a1d4402b873d07262c4c5244057804e008402b8b6d87ee2db41fd49db82fa276c506410d8e9a1d0429d8501000e0014001810d0de22f7414082d514ea1cea5eec007000a000c13b89190ded2f562e28014931f000c0028007131e1d92086c62b0207040c0868bd4931f263c3268bd10c852f6e13b8736931f1d143a6853b0e7629d43968053000e0014001869717b62f54310898f01ca059427c4bdb8c42065c0ae8bcd09f12f663098ad897af110427e4bd58046008400380050006044408784db05c62f4e4f986be97a300140018bcf86520c641404bcd82c6065a5c6c4b517192f2e2f785ed00bd2f2605d829c8c03016c02c8600978f0e1c21c83dc978b0efc1e088ea97870cbc198805e927b190431f832f066224f24e7c6410c7e16440a789ce97830c841918a5700be10a431f4bbf8e2a1454321863f06420c8c214805e977b048c27e4bbb814a1b4c2404bb986fe0f7248ac9150d512ede181823106112ed64ca830704ae092a5d9c16303252ec633d8846975f1f4400580090eb12ea6017865d17512576143895d08fd2eb616986809757059406f4ba98866056c4744247854e091c1544ba7807a0fda5d2c00b001a00ca5d1c4af088a270a5d0c08f017d2e7e0528a6d124e0a1a5cec5c3102d28b624d8a2d0c4d2e6e05280ec973319dc3704b978b8e22fa5cac37f07592e4e234850b091d1a6629286428d0b192c315418189aa18aa00ec01d03021a1434c4b8b95f214945c54b8f871a028424049858bea2612479c8f30bd6009401385948b0f2e3c2c34b918046009c3a0851f09292e3e044808d0a6616225c6c467091d2e2e57c8acb065629522c3c089011a161a5c4c5af11092e1e017802b093923ce4a4832d0ef11be625e88f28c231be43084b85859605f41ae4b838bd62d7a5c0c38108360eb25bfcb5709252df60de8590965f06ac5974b7b874e119c25b848c924b06ac4924b7988d214542474b5f96be17825bbc46708d22bc25bac08515d52dce1708ab296e3130c4794b6f8ba621525b6c43908c12dae26982e10c612da62678b4696cf281c5ab8a0296cb10fc20846958d2a13da5b1c59516c31e042f24b5f8f0216425aec505014e11fa0aac155054d2bde2b1856102aa05fc2298af696b716dc40c4b5996ae13f234ac16909f9019e0bf80670d2910562b284150ac52d5e09f8091017d2d565aa86268bab175443b4b558e121bbc5844b538bd619125a8c7e30ba21f7a5a7c5eb0b292d362688b4696971ed4004800d00161bda4b4c467092119964b48286889b002c3a4401b889a159200cc01b003219940764b49874e165a5a3c3a709192d161d0848c968705fc29c438f8cf20e3c474466f8c8619042fb890a8cb708ec2c8438f8cde0e3c32d4b41879e12ca59fc53b09352cf65908a0c9677181c4684b398346088259bc1ab166b17ac2c84b33898a0f3c2574b318c4e1c0c4ac86790cfa23a43378b21071e00040518a42871f0e3c23e4b2f871a1652545c0a5151527ae28d89ea93df009401389ee965b130c1fd4b2b8e7623dc4314b29814a2424593c9ab050d2c960538286964700340048034962f164c2c7819d162d2c162f7859494fb2be428c851b16091c5628a86430c7e08fc23486db14fa1c542f585f500be05040a584fd09262ade22087128e2b1454321863f047e11a436d8a7d0e2a052c02f892d09fa024455b4715847e11a428a86db091e124c2678429075a017c1c0871496431414281865c963f16bc45244518a06114258ec4c715f52c6e3eb87970ce1114622885609633164c2c78b17847a07220d6c1ad050927e62f589f914ae18fa58ac5611192115443a49f98bee190411d82310b2a17842f283a1088627e2589c9c508f924464888700962317ac31f86410b1e109c0a7852c961f004c0ce8936961b111c1ec4b0b81721252584c08501021592583caf90a52149c582c8f712ca1902581c8091092171c4274b018f9a0034004800b0d2d2bfe2e5881895fb136c3154afb85c218ba57cc63f0c860cb447b4af78cbe) (q (ReplayFast.packedGroup 6 0x1cb4010802307c21d14368873b055e0d0401382a7019204440b9833f0196028c3a6853b0e4e1c840038005002e000c32482490d3a1d9434b86b90d762ffc35089a713361bbc3a089df0ec214e42b182e311d21afc0d68b20804f015401383e10e8a028c3a6853b0da21cec1a080390e5a014c01180210d5a1aac33a86b909360324081811080ab0f843a280a30e9a14ec368873b068200e439682af0e4e1c840118021002e01540f489df0ec2134c26d87410e7a090c35486ad0d5625644d486750dde1ae438b81370936033422882270c92032406a865d021e23a40b982448487028c01c872d0da21cec02a802706820abc029802300420a9c064810f02e6065c0ae82710e3a19a412142718da2028c0298055004600e4396802107c21d1439d82af06820a9c064810f032e05740b980d3054a0cfc3a681e913be1d8426d873d004e14ec02b87270e42001c00280170006192435982490606090c18586b90d42269c14280cd0932066c1db41e9804e1b4439d8341014600e439682af00a6008c01087010e1623e433482a70192043c081c1730d36065a02ac3e10e8a028c3a6853b0da21cec1a082af000e001400180550b3a00e4081872c80ab0f843a280a30e9a14ec368873b068200e439682af000a074415286ad0d561abc33a87170e1619244ef86050ec2126417183b50b4607a2013c6d10e760d0401c872d055e008c0108007000a000c1dc807502d60584087802703a2079c15282e30d5e1c1c3a440278772058401c872d0042008c0b5810f00ea1b4439d80a307c21d141a0874d0a760abc02a8007000a000c013827105c616763a486270e02255447c896b0c920a9424c86050b3a0ed42d68754804f0ee40b080390e5a0084011816b0222009c08743b98da2028c1f080390e5a014c01180210006065c07283510222043c128825b004f0ee4013873c87731b4401c872d0506008401284db0771009e1f080a300721cb41ef80270e5e0b8c34484dc804f009c01289f08d3b028c01c872d0da21cec15780530046008415380c90d3a04420d6c30d0359089e1868285044e0d623a8c1e30b551a760b9819702c21a6e0ae82428d13001c0028003180e1d920a9c15306b1090e368873b055e015c003800500060d6c18582428a8712ec4b443e18006001c002869708de2fca1dcc20b05cd028e0018005000e1d940018007000a028c3258bf48147000c003800500721cb40518771098218ac5fa41dd8d3607721c7c25f06a1028e003800500061d94051864b00722f92051c0390e5a001c00280030e92028c26b8c00867f0abc19f80d5054d07ce1878b2482a709840e88021004a07cc5f540cd8a860ee424c40a385061b4401c872d092e032c1738007000a000c3a481ef019a1d0424b80390e5a1b4439d82af0e4e1c840118021002e000c31387030e021c2c4d488f912d619a41f08111019203941c782470552126c24e8153061610cc14382850cfa028c0cd869b178a07721f0c1730da21cec1578021004a1db4152835d03a20984105438f892e015c0038005000603940b2816b04870c0c35940cd80721cb40038005000611ec5c887648197008c0108003022a04640af80e48073000c003800500722fd203dc2670eb900e6003800500061d940018007000a1a243b8807b09861cf43b683e10e9a28943a080a50da21cec0be82af0d3a2ca406680cb06160c3418780390c8614043ae84550486159a01cc73b000e00140018629002a1d4435f826700720d7434686ba80f71b4439d82af07c21d340018007000a1a243b88a250e821db4594830f061a0054052817d0d3a032406680cb00f6090c2b1853717c212b2121c6d10e760abc3938721002e1bb437486f314f61a8435589550cd20a2415289b906ba066c131838e80f71c9c3908007000a005c0018b210d2e11bc25784ad088a14dc2a8807b04862bac4748565136626e23b6c6d106821cea369c25906111a761f0874d0006001c00286890ee228943a080a50da21cec0be82af01d63024343468987c21d34003800500061db406886d10e7605f41578727002e029407586890d0e25644d488f912d6283414382a7048e126c24e85030a0a0c345d443e18da21cec1578007000a000c5e9874501a21a743258bf9014a1e7451186d3050e0f8429b85010d461bfc34684d501d605cc2c1479d8d3a1e74602469d800e0014001876487c302945dd82870d3a1a8c4b5868d07c11b4e05286d31419302647c8a2e980b001c002800306161d94325864297c311bc34b4bd38006001400387650e6f12fc34246d1800e0014001873717c21d843b283190c9a1b4450c86968da31cdc0018005000e1d945f087610c9a18ac3a6864d000a000c00386d10ee2130c5e946d1863219343218501000a000c0038025158e1bdc3688007000a000c602876d8eda301e5ff869692ff132c4bf4bd393062f4a1ddc1d507762b12602c53b1231300e0f385a493df1afc2e589ee98031cf42e7875c97ff009c0118bfd8a2a2fee234849291d70c4432f86b0876f0edc4754b918006001c002876d099a2e42512c4b908ce2892368c6d10e592fe6003800500061db42658b9097ef035424d4bf58e922f865f0875c97e7015c3114bf186320c025f7c25304e52e7e1648b9e937318244dc4bed8c9e286209bc13706b604d4099847e826f) (ReplayFast.packedGroup 6 0x2d2c1fc8631055e0ed417187ad0f9a1f242338a07129b02fc490c0930c451f3629d891d14722b9200ec01d0fd11ed64ab87b48f3b18642f041198112021c0268119022e023c06242ab85760aaa367c2630f39161e23a86228aeb18145af87dc898311dc49041f396a61f7200ec1f30c961f9400e8a6884cb103427b41f383e6099436741f394ee07ca25ac3830c4509962c384d50f8207cc53b87d50b8a1f820f9c5750c7d00760448575011a130429b85810c9e1ef400e87c5099a12d43d68a3f0e0223e43d682cf0f9205661a0891c803b130432787e10fba15d43de855d16a60c2c15d83410c4e1c0c380870b135223e4334835906b60994133815905760c2c2c5806b00d201b43dc831f17aa2d2c0038b9f12e207cc00e44c18c9e1ef41a084c08aeb143c3e644c194121f543f085750f5a13043e486d709ae296a260c4c1129915d6046808900d601a403685750f9228a454785810a8a2c022bac64f0f7a0b3c035806900da1b5c2ba8a3f0e061c0438589a912d619a43ee8b5309361ee4185831f06b629845a54b2591f22472591c5150f992c4e094830685170c2c1454b07825213f257ccabb03cd2bb63d88ad98ba21f82568c089010e01a451b4a79868e182c3244a7188d62d1237ec1d10b511b5e53886fd0dae2b4424b808d010e0fe41da8a79122324443134ad1811a022429b853b0b021f4253cc089010e01a415682bf0f5a28de08b8119011e039237ec08d0112021c37e83f907f61f141da838d146e1b6433a89590e12120431380a1055a0afc53c4a37811a02240438499093a14dc29d80c90fa21604280847d12b21c0c51b8626959702ec2474a7d83c2082a52bc3f917720fea52ac5ed073e177c223838a944b0cb41db49fb863e2aa24fcc21f0bc927b614f829b029627b24f9c277053627c618d831d00bd27be13c829f053616442c9814b085227b611f805e9207175c11e89030bf5277e10e830104be17824ebc2d905b600fa4e7c317138b048c0a849b388ce12e4246498f8856053c02f498584ee2f224bec3b70662190a4b4c1e30b492596533894f02da037a49ec27b04f21c1413b8ad9070a168a498c2a50c0a275a485c0b5017a04b20bdc46917ae280a053c0a702f6271423f4907855e0a92229c4530a06032a0bdc17b0a0a158a482c3fb178e0fda47bc14b017d1e7613286708f330df424c4003800624f23c8c003177d1de60018bc08edb000c5e1476180062e923aec00313091d560018bca8e9b000c565474580062c1a3a0c003139d19be001866e8e7b000c53e42c580060b1239dc00316451cce0018af88e5f000c4fc472d80062bb2038c00300e11c9e00189fa8e43000c3c8406f800601ba019c003006501ce0018072806b000c01a470780062b4201bc003006d1c1600187988da3000c52b46bb800629522fdc0030bf51a7600189ec8d37000c3bc468980062592336c00312151676001893080bf000c02f4533800624121dbc00311ed09c6001890680a701f4392803b814a05f402980f1167a19b401d41e98c4213f429984fe819f053c0a183048063000c01a8037019e1b7c01885a90dce07a426785b10e9107a600180cf006a00dc2d486e70dbe16cc37f40cd88520eb2018c00303d21a3c066800303d21884138848d0852033c1d6848f006e00c40a5864307f2000c039801508c2192c1db40cf819e07a2138c00303d21a3c31b863d0a5209c21dbc3b70e9107a658981e90d2d114620d840e852308c45f44237846e09d20f4c0030c7e19145e78769002a01bc22885370b3a192c2b68749172607a41a0829112fa19222cec00300de1914228863f179e1672148c30b01420a4437b82c3050d1676001862100de01cc32c855909722b422aac7050d71114631084f9125610ce0a0812a87c31c5c15d8704877308bc11041e9800607a20eac1d50c9a1d2400a83b7800600d401b85b70b521b9a138cacb0e51075619481d50c8109160a481948487050c09641d58e52040e08181d50e9107a630286070f321b9a0eac5eb035b1b7c2e1801482a70a7415082d90395040e00180350d1e23dc19880150be617ac0388031020609d40a981ad0536083c0e541ad802a06b436f4153800600542f5868f11ee040c3b486df02a606b616c898e82a7000c01a80150be601c41aa82750d1e23dc19885eb0dbe00c40a98293040e263a0a9c003006a00c410787a88207000c198806f00e2040c3a482d50c9a190c0a4814d06ee0a7413b83528207170c36f40578006015a067c5eb0e51033647b8728819714ec2b040a3893a10cc24d407b819e126c0ac80ea80af193c5c540558c2a2f7a029c30d03620a2a01cc3db0965009e287863e804b16bc00a402382fa03aa010c4f7002f11242ef400783360a12002c31f0541000e3b68003002e1ccc02b82ad0aa9000e00b87330da21cec02b8023000e00140018025004e1aac35786b90e16189c0108760804f001c0028003004e1ae44cd80390e92005c39980570046001c0028003004a0a7c029872d05ae27ba029c6d1147e1cea01cc2a503a20a9c00b873300ae008c00380050006009414f82d905b61afc37881d501a21d544f98770804f0a9400b87330da21cec02b8023004a0a84185815280430a7c15082d906161afc03d8358802f1b4439d834100aa009c00b871d0cd21a7200bc0550072)))) (q (q (ReplayFast.packedGroup 6 0x11823beca0509fe13dc0a184270a69008e05282c100451cee0cb8199028a00f408a46a782960ce2075c2af01a202940be891d0d4e03aa387c91512391b5e00e800b001a00243b2468f87ee0fe421083b08cc700f4108458b807a083a2bac25d009f0074027452f8b8e20620acc2b902b114ae00e813f00bd0ff6295805b0a5d0ee65848af685f300bc5e2429187fa295208cc2b31445019e040806681d31d4c58d408d84aa2ce2045c43f0b1502260cf83b8810f025c5d5406d803a002c004800d0dcd01ae4f18069803a0024006800b0e09014e00e89b0809f002c39d404d967e226a00ec7e9011601b4035806905222d2c02987d5055e00743f286270e0625644d482f90f8a2eec1c6847d0a022f0c036806b00d20a445a580530faa06ac2c6804e803b014c3ea801d03562f0a00ec01d0fa2022c02987d500da01ac0348291169601343e08a990f8a0abc0468087160202243d680a502fa292c35187b90d1a03ac06887c909862a6c1fd827f04fa0e6c34740898116022438b801d0fa2014c3ea804d0f822a6414884db02320b8c3d880e90fb229443e483410a7619243ee8b910ae90226036806b00d20a445a580530faa01343e08a990f8a022c1578089010e1a843558289149602843d684db0222032451740e98b761f82045c7e901161f943de80e90c9a1ee40f9c3190c85022e3be806d00d601a41488b4b056a1ef402987d515b21ec43f4806d00d601a41488b4b0116021c33185010c4e1c0c4ac89a903e606ac108859305ba0e3450887ac83e701b4035806905222d2c02987d5050a0c2c0f9466380a61f54036806b00d20a445a5808b010e189c381870112b223e433181ab0422164c16e838d15221eb2331c9a900da01ac0348291169601343e0808b0112198c14482850f5a028418582dd157a29941b94667965e120a331c9a900da01ac034829114962d2a19bc3a709250a4619b87e505222cf414882ad00a61f5404580870cc50cde33383370f79199e50987b1056e0a4633387bd05220cde4a087e885231f9433387bd009a1f0402987d5003a0cdc3e486d717760e9c1cd87c50f9a1384387868f05a6189c0df89d105211f363f287c90cce1ef400e87d10112021c36b862709c21c0416980ad12d62c94087433780a61f5402687c1066e1f324b3c96708f91f3602687c1011a021c3e6490d81420a723e6c3fb07ea12841e38a88866f0e6c387806b00d201b419b46678fd2199c3f280530faa1f343e286270e0625645dd838d08fa14045e180530faa1634322831f0f711f3633387e500a61f5402687c1074e164c0e28aec8efb0be43e24667809a1f043be87c90f9a2acc33347cd8f920b6c333c7ad003a1f443f080d102fa14ec3338b3e8efb014c3ea804d0f820234043806b00d201b426183fb07361c3c19bca9b16010be602987d5009a1f041d38bb88523014c3ea8593171e0a7a028c2af0509013e50f8284809b014c3ea8bbb00a20e845d2829107be013c02687e916461914486859105f2188c54481a1066609fc34742f988ce2efa0f4c27d0c4501463ee806900d601b45dd8ba500a20f7c1d5838116020e0c009804f0bca088431182ff03d10a465d287dd052201ac027806d05f2186419b85e1034e1a3c13f8220866f2eec148805107be0eac036806b05f2186402987d500da1df431142f9977601441ef82910756014c3ea8a6b0b220cdc236862301d20be4326863e866f014c3ea80e9009a1a3c0df8bc10972281c31882e1017d0be6045808900d601a4027804d0e1e06840e4868f05be09fc19b87cc8523014c3ea8a6b1776022c044806b009e004c1c08ba5178e1f742f28221052209dc17c859103920b7c1b94bc7896a2eea5e1cba50b211df6234877c978301b4009819d07b216a25dfc06d08da11ac1ec868f033a16a25ddc0530faa2ee65d2858e97530a4c3114ba58fba2e4602987d50bd61fa25c5c00f017d2d7e26283fa967b0af43d84ac195820302592c0c9167d2bae05282b3050d2b961598a4a9427014c3ea808b010e284a568c0bb05ae0a7a509c1c514252a3e2698a6094ff09fc3114a778682241a534c19d03cd2986171863094b70b6c3184a53833e072a51fc4d1091d28e610f85e09457004c1d84a2984fa0c02504c53b144d1f361a9837280a7014c53f47b5892a123c23583ac8e4b004405f40538fd2014c3de864d13061c9200dc53f00351d9e0ce81ca80a7014c392c7b10b8e1f82029c0530fc11ba6108820f033a07322c5c38507b501f6239862280a728ac2c586e90f9a014c3d682e3098e255c08c40538f9a162c37487c5068200743e8876700fa1c940be82b9141214fc2a080530d721bb41ad835d0452098c4748b210ace115457587c1061e1ed2029c2b90b8a1a843458a7b003a1f440f787c100a61ed626187b494130ae400e87d102fa0d04504871b0e3a1bbc33485650c3a0d72504c34100d601a403686490c0a181c3dc8b010fb211bc2d286230b46078413f83d50d1d199e1a086e1134e19a437687170ccd1f3600e87d10f9214ec3e68a750f591f361718ad109b617143e046e9803a1f443e687c108aa28243e486e90f5a134c1718ad08dd314ec1a0817d05722c943748564941303a402889b308ce12e450383ad06fe12bc52986308f9b03a41a0801d0fa20234043806b00d2013403684cf12ae) (q (ReplayFast.packedGroup 6 0x32e62d7886497132e244444cb7868220f265ac2170bc932ce27b8cad09f932c662a82a0995f226c4638a0b10f532b60b48c54995706bc41d4ca98a8e112a653c27f04fa1ca2652c2190bc932161a8816f1909328e311827f04fa1c1a63fc27718fd328662c82190bc217942058618993f05ac3b04c9d8cda0c843374c9b89ce177c22486188d3b193434e4c998a22017a64bc54f0015325613c827b0e0d324e0a6814f0541320e03b8c829923210c06887ee991f2fcc34d4c8d918e234c2df8820991714ec44b4c8989621f0427f4c87801a31860058c60990b01dc0b3871309fd320e03c835294b31db452c4c8196a60c8419182ef00be106c2f24c7f93e20a8263ec16700de11dc27c4c7b84be177a634c4c118d231e62608c6f09ed2c1e23b8b0698ef230430388c8942f2fcc13d8a1698eb12cc25584c7010d31ce30b80688e57106c1c083aa803300643954c7188ea11dc3944c6f8e260e0403947c98f92208a636c37f07b131ae16b829c98d311d43944c6791ae0abc4334c6589ee318e23a847700e53186004872898ab024462a4c5f88ea11dc03843bb9186207443b88010776226262ec27d04b6316e10d81a898b3097c12b85e098af05bc0b384fa98ab04fc0954c53822a045c0a280c498a31a243224c4f85a62f22586c2d91619313616c829a989722fc46385b51041312644d853b1169310e6218892988f226429d88b0988b191431f83190cb1310e29d88aa98830a6c15082d7018130fe191805e87df0fbc21083aa987b20445a34c3b84ee2d5a61cc12302960c1a476c8ed0549009601286de93a327c44e84c3784b60d4261ac165012e0392132c47504c91a6e0e282d105451a6632786990d35001613b8004986711a40bd871309f930c624980a10cc930be02f8bf317e930b60db87e09857109c5f94c298992288a613c1b9126d30961c688dc984707041514c218176150a60fc3cf0b55307650283f4983712443d080be983315b42b4848c982f09b41034c1587aa00da609c5750b513046224816f04be002a607c6150c261d82606c40d0441302e0048036981305340604c07841e083411a8274980b017c1d4848c980308d41394bff837e0a7a5fcc3cb096106960d281a1041506c648c80d1149604642828503004606c44754aa1885619345fc837906ea0524170805f04660c141808aa102ba09fc287812c97f310ac11c805f019e09341394bf5816e0a725f9c327064a017a5f5c0b900bd2fa627c84f70246101402f4be58f1202324d5c35913560a125f0c4b912b52b261908ac897bf0afc15d87f0976716245d9857e97af190431f85270ed92f4e0dc8592979f19343a24b8584ce2e12586c1b7053521b62d28b0d0b512046233889908ce11b423587710b8617444498811037221b25e2c62103760cbc1504a89978a0cbc1988a88978b18841508bc5090e2f2e3ae8644978f0c1c0b3812c978b188405e82a097870c5c18a805e9783191457fc3230642017a570c6430c7e0c8c3ae486d88ce173c4364a8980be1d7457049a1926a1784138823f083e180a47ec8fd054921b64d0886c944b06e44d042fd85fa2a222d8c5b1102e16fc45b45b18b622bfa00ec01d1449263e00e898e93af00744eb49f3803a27ca4f7c01d13dd015e00e8056800700740014791803a1e423bcc01d0ef11db600e876c8ebb00743ae4755803a1d523a6c01d0e991d1600e874491e700744794741803a1d02337c01d0cdd2cae00e8b2a8e2b007438a473d803a1cf2162c01d05891cce00e87328e5f0074397472d803a1cb2005c01d0015002600e8008801b007400646d1803a1b4235dc01d0d7517ee00e85fa8d3b007434e469b803a1a6a344c01d0d1119b600e866c8b3b00742ce403f803a00fa020c01d008124ce00e893280bf007402f4533803a14ca1dbc01d076d09c600e827084870c1c180816704852efe00e85170a26017a5ddc23b03992ee600e876d0c822eae11e82a0889b0074006844c974b007436885fe972310a4215849293db00740e289890b2610a44f64b8f868221925a5c47301bd27c600e89f0967b08fc11e82a28f5302dc16987a8967300741fa83f109b600fa597c01d076e1782592c01d06460c84178805f0cda101427d4b2382861f0258dc08f01bd2b360b78acc95ef16a42d1825d03cd2bb600e851d0a42017a54cc51309f92a46454847708ea1d9253ac53b14e9295600e897d153217ac31e83b70be6050c0a68a9104ee295418382a10bb2087c0e5815303ee17ac2d288d495b3171c40442218bca177c12c82209533190418f8a9192fa29944224a8984ae0882535c5c71025299600e85190a361db43a6497d803a25f431f4a55803a0c7c3a6864314a3053414e4a2f803a193439e4a23803a0e9c5a3858f0b261e84215823d00bd287e21f8385081d284e0dc8ade8def09fc13e86f68f8305943e049e38a8223a24a0c16f128127460918306936316bc418494182ce13e248ec16f0b0924560b5809e840b0074102803e92070b8c56947e981ae01ba3f2c4c301151f860f0820c8fbb12fc25547d9803a103420281230252017c48180708fab107420847d1909e1f3642485af10951f2642481af10111f1602c85348f83025c09547bd8b6616bc43b4761803a00243b047b98b6a16bc40e47b18f5a13fc27b8143084614d23d6c4370832) (ReplayFast.packedGroup 6 0x332404485e49bcb0b8c3164de385b62aca6f0c5bb1011377e5ba85669bbb0b8c5594ddb8b6a207257dc65109b22bea6ecc2e313d1375e26a86308b9b20242e6883e9ba722fc6e988c69bab16e443849b1936220da6e9c5af11a1374611d805e9b9f024409f80c09b9b131c5304dcb8b6621ea6e4cc4910d2276c4024caf989232ba3c4c789118528863378c950ed90576325850f143218fc3b6841f084a05745104dc79abe359a4f5c2c50c9a0b544f58329137619b44e68dbf847a2cf46df829a902b22ac2da88149b8b099c4d54dbf8126030235ac6b5120d32f623784f909ee022c63a47899b7e22ea095c6071175026e27f8789013604ac03b8cbc9b4336844024dc38856180a6e0c4690a16132c2464dbf8b6621da08bc19109b2045c51b816b06ed36f60ce80349b7711bc25684ab01162c8a64ac5f5192936e61588838964713dc59184fe996b19b427585f3196936de2fb81bd0b2936d63368637038e16525fdcbfb1a6e1d744c6c98d0c8936ce5a984f90476050402f4db18ba2206a6d7c44708860e2c0394dad8eaa175c288811d09f536ae20e84f89b531f1427c4b0583862c1219ac40b0f1108c629982310669369e0b0816b022d369616881b70545245e20289169b4709bc1b94a2180b610ac5104da1911a283441d46cb88ee1b2a618cc311069367e4258843141620fa67fc40d19fd34de02c8d368f1b11d43c640d981b200ca1dcc3b90935367628a84690c8618fc18f876d0852107c6598bfa9b370edc28d8d9984e2190a6cbc48f1aea2d5c6194d958cb218fa6c9c7ad08c210f42ef42c990460b243f74d9184322c4a6c7c51915fe19026c6c66d0c6e09bc1ba4d8b84aa068c0f64d8986862dd264ac5190c7d28fe2348a3e9857101457f4c21876e1912134c5f30e4609a459785e50886186260bc32905360a8c13c83290c8a17c41db85f315ae02c4659840d03a92b5e0918ad713a10f761ff840107b9299613b831f137e31ac05b83b68dcb29944be4507898a308428383991929141e6108acb1856313a0efc1df182d012e02586e50a0d081e3c282069b0f0ad41534d85954632526c1c5af11312b2e2688aca9b03072c0cf8d6c99e709f46794d7f84fa0c1a6bec2570605288627b8a2109f531866868c60975f00345d74d7b97860d241bc4d798cda139c6524d779786358a6bac469091930360098c0c848306d410b82409ae70b740c8837a9ae310343c44d4b824632646a581470b0935be20289f89a6710140a6805e922b09fc6998915001135b64e884050bc92946528805e93a309dc4e8805e9ad713ac6524a1b88de04a413f8d33130e0c242a8821d00111cb613e872c8d9709fc699465d8096197436588e908ae286a6b4c08101060d7261fcd63159230fa6b3c76d0c8935964f882771ac70c0c18081230432017a6b0c66d17d1357e202842c94a708bc5294d5d878e00da6adc0b517f535666ac81c70cda2d4a6acc23b0bd606fc3b684050441355e0e38d558cda19126a9c2bf0fd9354603b85490711353e15a88269a6f11a405e8d369a9b0d044344d4b97d213ec31085db060d352615a883a9a8f2efc5014d458d56241a6a1c2fb080e13fa179c23b19420bcc5a94c9d993a18fa589c27f162535064df81c70cd934fe23a8d3d881a0e2c2ef844719b534ee4fc821f0352102c2f08d3984ba186269bcbbf0925349613b81291a4a130269ac47509f213dc091840100bd34ce09484c1176e0c0c27f8bbf1932053c20e853491e323c40394d318afe0dbc2c04c2f85a630ba226c009089934be23a847700dd34b631083089a57033c29a4c998a1a326201cc00d0ec200e2694c48d092602ec2714d27880e00323e2c05d0f89349627f841d13e2348e4ca830704ae088a690c23b0671347e23a800d024e13fa689c62109da2eda681c9f104ee335263fcc7f04ee08bc68142f3994a0864277840b1a262edc17983049a3b00dc01984b09a3713fc6898bb704fe31ba68cc2310bc9345e5e18304858b19341624d1584b209542d64929864224a2689c27d042a0c22688c54f0aa20032687c4490c2d34362a385490019342e43d88210b9a22fa684c27706260b54683c301049a0dd2658c8b910ea173440d4433886632c2682c2f50c45340e4f883009a030aec15e880a99ff11d434a802119920032556c27d15590bce13f82f30f3b01c43ce4cfd85ee1792676c27d19d933ee093830899f30c843224cf7888a11242d64cf584fa316c0f2800a99e708540d44cf184fa33ba655ccab104133be038807300de31ca672c62119c933b610f830899d709dc1898c4e99d30d044314ce784ee06dc0f08c5a99cb002c0ef8c5a99c713cc1844ce1824e152427d4cdf98be088a62dcc5b001533764fc807319b7177c6648618951b01e45464cd980e201cc037802499af01dc62a4a419992008452043bb877620da66ac2a105360b6c06043db888a0f6a669c2b51069025e04b803282bb152427d815d0b09334605c848e8043102c01040178816005a54ac1411529333e205854709ed2ba65748896999b188456f8c5e95b701a456d870485f3034c17c4ccb811e00ca5c4c2d1053d220e5c488829993177c12c85e4998f212c303884e998b06d41034025801201b400580249987077c0d44cc1911a20ec5088804997f06d40d44cbd80ea186265dc1c10535))) (q (q (ReplayFast.packedGroup 6 0x13bc18240078bd62d4c67f814115fd0006011835f05e620cc430862513d60004463860518ee17ac2ef85e1080a08643374001915a231c461853b014e1f5c3cb875313820d0415787170e321c6c38e8a7b0d421aac4d386fb0dde19a419f8907054e1264229822701a619cc00381d704c600041df837d08f9001e3eb87530ce612643cb80e916ea0ef429c856100020efc1ab8006877f14041ac835d0616157c4e5864485e718944f58023077e2cec3028c770bd60bcc6f685de877f008c31289eb077e21a443288631bd60bce2f58b350b1e0e6c1d282f30cdf2bfc6aa43bf877e189433d89ea8cbb2edc111461d9bf6234219ec33d04c60d722cdcc47171e19221dfc3bf0e2e27021dfc9a7077e166c40585bb10c9166e2cd85b910c9166e42a8ddd10ba28243f843bf934e008c1df859b105e14ec59f8a0b0932032441383b50b76201c30e8e188b3718944f5859b0cf51876171803d09b61ce45d383f90e760e9403b84608b370abc4d386ab0a762f542cd8498877f20dc1af89a70d5629ec4c583be8c1b048c18443bf8fbe311c1df435f910a2224303888910ae220444285bb101e270438e86690e361bbc2dc886b0a7620a43c1873f068a37743f94345858205f42b2861d06be0d74186830f068a36221e0c66f0257325457f40239362008c45b885f188604ac1e087170ab50f0644987d30e9e0f0445b452f8d9e19a41ae4023804632e443041798a0a05e42b14023804610566c18894828310146b78b070ee1008e4418141082a14bc2e288ad0a7621cc6ee80230ff910562d78140804703440118b99093505064618ddb110622c462380a7118623b435c86ed0e2e1ef462388c302821e7c3ad88b107be2e3c324860d1bba20040be8909082a0c3432e48ed8fbe1d6c1e0c6ab134e0efe24c83c1077e0d0415788ec9c3f23246f4c5af1181363e6c7863e936326c44194de1881a347a6eac7c51b85372e13f8acd176e1a9c04f4dbb80ea049c27c84ff083a23643e28535060e053448a8db50822004c1114db5881a087c037463589aa18d26d6c8230fa2214c3258a209b3f360c44949eb93d621426c6c1c513de3616108820d049e07b24f5cd851b1a208c4f588529b1b212c421883d013614dc42786070682192438b89a7144e367c3f78d751bc136160ec8850974b0b7c31a42f98c960602152c2e50c69076e505887483b3212c0ec8853145e21320eccba50a6e210c427883d0c0e1edc39a8341055e156c38b86ab134e0cfc15282a70932076c0ec82f89aeb136c01e8aef0ab205b40b187389a972bf46f28e029a470024006800b0dfd34262f587409a0f372c45f4cf1884a1182644c26f03860a2a640c3a500bd2fee2888754974b026c4284b098bd63202561cba517f527f613f8cf08c7b18f456147a9864e1ea234cc64f0d3227f434448ed854e035406988ec80770b0401d465d961219720d8c2b30361296657f8a5895af2b5c02f491582522452594c2c116511ad615786b498ff01646a54c7d89961a12633c3431b19316e1a48d06981b09dc6914aa188de3222012c00d0049268610f89a08c7b18f455047d98bb61f625dcc05d17711ea602c87a8814f14140534bb584ee2ed25ffc5491b592e966da8a20965b0d2468448f198c623c2591c05d18fd2c460b78c7c961b09f462d4a998026309a54ac01315ed1cbe3978b10940b18846c2450788ce141a4f1c2791619263e2158ba491e711a454c48158a2a35d237bc28318cd1b9613c8bfe8cc7193c47942f585ea2a52307c2770ded11461c08450868708fc4c7428b85ba198a0a0c3430c1e1922080c99b11ae189a04dc853109a28bc0a0828b08de04043728e1d138e278c6dd84c70c5232f4280866d0c7618dc04d8a05102a210441e87ef107e2124359817d0726115413d8b22902b22b440a8759038209ec14d4b23921a26ba502c853109a050414581011c3a1e244f1c46f098612b43188b2313ae1eb450283fa8203214c4268141051604044a28849109e08162e2883e82bb2c844f1409b88de09942068c0d1536146c04d410188de050451784c3095a12ac318862b16460f1c3d6815d140a2cb408082e5010e081427c866d0c7618dc1208d1d01322a6a0aec5eb0b222a6c04c81a105010506517864b0a1e057450c863f148e0edc0a081470c5613ec2c284d50816117a145c853109a0a2c4a2884f1bd2214c426828b128a37544274de990e6171445b49458bd6163c6f4859085170a2c6f18853109a28bc427884b108e210c41e87ef0c0e14ec4a2855a8517214c42687d105163774705428b8bd6163c2c881ab071a28bc4208847108620f43f788230a7602941608a1113b61b5428086a505162d4a709c84d145e384a70ec5eb1ab2164270dc475126d1f9625687e5096538664178a090fd9385e20f85fc9bab16bc6ea4e15838e1642709c847108620f4708ca750fdd383e2d787fa9c1b0b7c705c84b1c1337844274e079c06231a702c6570c552abe2c78aaf0715380e70185c10b722072701c8770b762032700c9ef038a0844106826d03d937fe32889769bfb107c2c74dfb8b7620824f7c1bf13dd37e62dd880e9bef109c2c74cc19982105c025470f814a0acc387490389b6240a317c4d90c5d37d626a89569be71cac5b04df1918e37be2dc887a9bdb1cac2c74deb8b7221526f4c72b1bcf) (ReplayFast.packedGroup 6 0xec70546a187f20fdc210846088cb00ec42787cd0076000423284c312ae026c29b8a4d0c560ab435086568e3b32dc15346a18e36213459a86f103562d4c18586a08e37331c38d46a18e2e1a8414288228e3732dc324446588ca00ec42944658076119442487bd109511964a2884c88970b646c64141809e301a01dc141007623320ccce03118620642e9887280770504000846f033229fc01d800109860bca1a2c4f708961464232403b8282066400087710dbe14dc3b481ef03ae1c5c38d871d14f61a2c35086ef0cd2255c44183450f0a0f7c3a985af10ca22c43ef875b106e00ec40047538ea61f5c45688610ffa00ec41947858f7a23021a2c74f0f26217c45588bb10620d143fd46df88de12b436f808701be13fc27c80770fa91dc60a081990c1e1da645c87b91181183e6e680008b2f0abc15344e98386165a0ebcce90b0d06660a08887000211bc311827f04fa075c0a0860f0ee2131c26180c30f1215440cc8ca71a2213a43ae851b0ed113a629b87590a0219b4274892906761e123c4c4c308de32f428c8b1918de0eac27f837f18e91dc630781d70ee22a723c2c5870e361bbc58a88ae8ee300040a0860f03ae11bc311827d04fe1dc42a787890a361d743838aa70f091e26237862304fe09f438381d70eb21d7409184fd0e262c623c2c60f00860004237862304fe09f438381d70ee2344429b81410a32146c3368a5909d203145e68213060a18c4088833b055a032452285868ee311bc38384ab06fe2c62307c00108de188c13f81d70ee2131c26180c30c1e1bc465e855103321d643ae8769864627123acc58f0c8a0e7c57f46f18a3619b43ae8ae28c1f010413f827d126e183c3ac80350ed201c437881c30682301c594866d0c52265a3b8c46f0c4609fc13e86310c561c1c17180c30dbe15440cc80df095e0dfc2c7875d0c7218dc4e246df88de12ac2568385010e13fa0a0c00108de1d2c0a046bf88de12ac04584f68b6b094c1074269847e0ce20a0c141000209a42da8c4a8ce708ec4ef45b58e7e11bc311867304fe09f435f86e70b6a1b7a134c141000237346e982690e7f366c6c7426980020504237862304fa1b6431484c3008236143c281cd00b217cc6528269165e102c69c820e8db311bc13e827f0e0e19ce2068673076e18dc5de467399fe35e45314141828222340a08657000211bc311827f04fa0df43b288c7116a234420684150a0214d409184ff1a9620ec434862b100a130c052817d10f611544d7838d09460e2a20aca410e7613f20a0c37d0bd62bfc0a086448293029c6524001829200041abc415112509161bd834b048900060a480010d3a226a0d8c7e7036220120a4c1490db222bc000862513d619340f982c50cda08e436c864d03e61cfc16f863d06760b8429d83570ce51cfe32681f30a020c641ba837b067605cc29d8a6f0ce51b660008a2f029305246e941b1944e1b6437089a90cee06c20a4c0010d3a18944f58149158e06fc0e382d504ee0c4c14e88cd062609dc1be8d6300be14ac1a58349029a1b5c335c40b18c613f20a4c0010d3a233431289eb00020524442809d1bf222220a4c0010d3a0524463437d8cd60df239dc1230ea90df62f6840506fa318c66d466b8bda35ba0a4c0010d3a22d431289eb16762344624883b0b7620840a4862104fa09fc3b2840d0e761d5409184fd0a02246433588051bba21ea39dc40d14c62ac42ef414980021a74624862513d61cec3aa85ed062e048c6b183070676087c2ed8649152213f438b8501029a052453d89a71b42240c657473b8b2206e40e18a9106fa2f0c02f8d6313be048c1a586d70816005c27f46cf838a3132179c8b91bd21e22000c00105e6387c45c46738a76161e63b8648863709dc18f831b1b222b2403886ce863719b44df85f115ad0006179862513d6000418d8dd3043e003c13b831f13f6278c1838123076e33546508d80863718944f5800104ee161c39d831b05360a8416d8dcf060e265410c821d06a219cc03b806f16221864058891700bd0c6e4f8831b080a19cc66c847702521cfc27f801719b51cee31289eb04ee1cec0e58a53047a08ec65083008e7718944f5827705b207043398cd908ee04a439f8d6d0e76005c2ac8cdb159a10144f8473f8c06370c497473b825211dc13b8be90d9613fc177840514a119ce20684750ce6180c6e1842904ca1a5456a85588ce711d42068a411a7a332464d877c8b0f09dc18f8673000a0a6c16d8dcf0c46161c1e1847718be1b3e03783508ce709dc33981cb047a32845644673863e09dc16c81c1053a19b453289bf1b9e17c456b83c308ea317c58883508cdf31c40df855e877f016c1df455f8b22164c2148d03077f01642ff429784ee34940948abf181a0a5c04f43bd93e2017c0918c0c85e70bcc31289eb0002075c46643578e2e269c57442f3800218944f5827703ae0bcc1ab437d8bda10146648cdb1482326c14884ff025233721afc27713e227cc14e81c7016e017a1abca910c450bce13b81bf043e34ec2f782638bda27420ebc27714420c7c00380230c6e146c3368d4119aa11dc0948b130786084c642859680470c7c4df875d0bea17dc09189d107862ed410d835102de01dc1c440078bd635042c840018002226c00080230c4a27ac44b85eb000e327431d81418cda08646528ca1014f)) (q (ReplayFast.packedGroup 6 0x9417b88cd043a0bfc62f83dd0e7601c21eec40d073634f45fd841485ff09f4509872c85ef00940008187025607b407086d70a8e1b2c0b882ff03720efc17b859315760e94679805e85ff28c40b842f7877e09a20b8c8f1073601ca070c12b09aa152409386cb01c205c431585790afa354467083a507ba0fc20f6c1ed0dae151c2b541ed8a9215fa0c3c0010256009426a81ed030e15cc03c860d0326004413f81290ee22edc184833900b6326420882f683271ca413e821b06020c240c9812305fd183603c821d0c1a097437f87290e7709fc4de46ff8dfe2ab2394cb19073601c2306c21d0bf609fc30646ff84fa064c586460d843a1cb42f38b19070201c22b9c57315f904ae287812a8ae707ac26a864b030e1b5c2a386cb077615ae205873b0a220d5c64c43bb8ad615cc306839b074a16341dd80728c1b164c58c8781145115ce2c7859107361e0465383008ad715ac2c9858f077e34822b5c39b074a329c03981930b220eee67985fe83271e043068d20830f1524093857f030e064c64c8d131a361b7a0f6c00109aa00f431782e30c9607b403a8a370ae61b2c0728c5283db301c0f681b9157608dc10842f784360bdc66f84fc85e727c41788343083e13ea109c277132a0c04091812914a633520edc23d1a05076608b8d2d09f1063e44d888d10761c3c402414580262c6208bc4c10436084c69a8070804b00043128025008707646d6402580020bcc2a3854903b61944021856b0a1a326408b802500da1ee43fd411784d635ea021c00103b619440f986710086202a061c5490a8e3182021c00103b619441be8bc3008609dc56382d5154a2cb40e38c01053a017c0a2837a808700040ed865106fa2f0c17985371306010c08b83bb018613c4206862303d209fc39486fe81870df45e18547160e105466d80c309e61d540c78150822f1944170811683b700040ed850f0ce200040ed850f19320bcc28884e70db723341abc2190eaa17920edc2f30a6e1b6c42a835703b6075a42ac6db000220a433841db8e2e269c0ed48298c961cfa0edc1db11811b6e000812b0db62332095c64b0256190a36dc00105e61524414862303d2105413f840d0db520a623a847709e613c436d8935071e33b2407c6df0b1e107c02f42f385e6202e46087fb919216e443a42f3800200ec17986708fcb383c40042f380020bcc328837d0f7209941d5873b0816117c2c2818f0dbe017a39dc2650982337439d84fa8f730df42888c990eaa08646508ca509de345a3cec1c71a051d3e64c8be88db71b6c37f47298b721b9a179c00100760bcc338461980762332179c00100760bcc46642ff84d21642179c00100760bcc2888c990eaa35ac6528219194207a4205840d0bc21b2c038861885e70004260826505fe0bcc09184f50eaa3372179c00105fe18841be826507560bcc01d84fb0e5230dc1a8821d18be06a40dc8e068e530c242ed858e85ff09942608ccf09f22fa40f4862305fe17bc3ce46df8b2608f42c742f3800200ec17986708327049c0c98ce085e7000401d88cd000200ec1be824507560bcc703469d88ee29fa2bfc245024e1b2c676806e85e7091449b8b0503723264260806e848b01d403b8de08327160420c8d508077192c2878a191b1e07cc1918aff084a24b42c2857f19c213640c9403980ee36ea000c03b0002091401c86de848b0914179824500761a7446646df9c1a2932338cd07118d091601d8a2f10a600e612280391199183e3ab879b0fb619c2252c74f0f261f4c33844659a4e13fa18bc42b0bfd0b1601b8033096500e6000803b048a00e418b82c50aa2130c23781e916e61d6a18bc4c308de12ac25683cb078e07a42378d1d1996286c1a48914858b15442a78a1b0692002201cc2450f9a0004122846f03d20df4311827f058a15442a7803b00720d2436b40398002091423781e906fa188c13f82c50072153c237862304ee09fc0f48b190c1e1cac10e8cdb082a033c3aa42c5800211bc1628cbc848b00e401d800108de1934517863d163a29fc1a58349048a130c3ad8c970dbd091601d869d145e0bca01cc03b00020b7c122831706262a944f18a4d05e61ee401c4317800200ec12282df08de2934232854f0aa21ee4179863103d2131c25284a3008236140e187e50e5209fc09480090ee2027c18b80c68fcb34441a4846f1a222abc136839f041e2f0c02f825502460c123eac83b15ca20123dcc00100760b7c52682450f721f3645f88d10f7b171443d47b9800211bc0f4803b05be2934311863104fe131c1be8041178636140e1805f0246183c1a4821d0609183e2a8854f1a22348c146806c88cb000401d82df149a1194179800105be293465e824508de260c31881e9098e0104307834906ca1e260f6820e8c1f000423781e90f8a1b2c30780df0fca12cc27f803702460dfc29a87858856163a307c07700ea049c0378d1f0446107468b4465800200ec12282df149a32f43e2846f03d2183c3c2804108c900e6000846f0efa00ec65e8dd51a7e336450d812906960d244c380388f0b000423781e90076091416f8623149a09fc65e837d058b14d409184ff0fca1034019424585be1934162831903e62c743368c6704de091231ec64d0c7a07ca3b8cd7d060d1d6e38380df15551d4e2378c7509fd11960e68d8481e30294078403b88ca) (ReplayFast.packedGroup 6 0x13da14bc0010086022c260809b00e603840f08cb0822f171c40d408b8982184c132872d00e5010e02186cb013600040458dd5022e0a5412e83c913fa33bc31183bd09da1b4c30b42958d9615fc02a81d9801a002c0e7c037052d045e04d80430116375446686cb000215fc02a800d039d022e02186cb0cae000421f808b0c5a09741e489fd19de188c1de8617199a076408b812306020a54690425d8b52168c12e86168117022c1ec838508ea13da045c4630086026c21f85f90d960004045847509f2049c0068a95088f078c2d4408b800227f467783af0c46022c30b81d9022e333409184f5060210b46e8443f8d9600042bf8265052e00dc1dfc72d0c2a002a14bcc1315b5073e1ec8adb0c2a1b5a021c0430002073c33681491a26188c4fe829705ff0f2454a42978136010c4f441cf8086026c00084c105fe0a5c310847519de0ef430b8117199a0c0419089fb039d0ef62d281e5034633ec034408b8b5a2b6c0d18cfa8087022c00080430cda344c311814913fa0f241df85a903c6347a0a4c51915fe19b428d83b704320522021c0010116130417f82970c4211d467788e103c20ed42d286050c2e01d408b825319ce0c04021830b077a105642b885910ba20943f8853b02310ef61de83dd90fa0eec44043bd877a224441787f906821c3a1dec3bb10561fd41a08b28877714ec1dd42978c4613dc27c829713f90bfe17f8621187e17c4202864519fa13ea17fc6231ac224ac2f986448117000404d82ff0a36146433683b31a26188c13e827f01160df41de83bf8cda0e1427785a31252185a1dec0011a3e0e2c0f183b50b4a18144318389113222c462383ba87130e2445c43bb939227021c4c5c510e90df61db8a6285ff1304095847509ee13e414bc385024e05c62d485750b4504ae1ec88e10115026e000809b08de07a4311827f058a30542d485a30ea62a540f18443081a185a04dc0010136195c365862d025601dc03c80e105e20a5c1e68afd02e201ac470819d0c26157c17242978c5a18ac26f829705b6379446c8af88257000404d86570c5a1b2c1098afd02560b9413b862308ea0df46b282ff074a1e121bec55f037e33ba17fcd65074a17b44ff8d5e8257026c32b80010d96084c50e812b0f8a236417f83170b22163c0dc839b19dd0bfe365857f155a1b5c038818f87920e6c3c6412b8d96000417f812b024e1b5c0c781e303d213dc2d4838500e10bfe365857f04ca1b5c17f807084270004316862b09be0b6c6f280a700262c641cf8212830f11d4009826518f1029e1ec8187126d026e000809b00ee01e407082f1014e0f34035843d06fa0a9459c84c1074a05c457f8aba86fb1bc40f08c64814f01e405382a5052d0bc6221843f0b450a9628c8aff15f10a5e26084f708ea36f470d40e18b4a111c2d440a795321bc463184c109f213dc091840b18de203a04dc00101360a5c0708007014d0386070866d0dbe344c1cd825793fa188a070c12b02461d742c780e10c89029e39f85eb166a095c31d8781014e179214bc6f104ae04ac093812318e61d740c7858f03d231e212bc5eb16a607ae2c780e1874a2bfa04dc0010136095c0f5800701c1095e00085190cda1b7c109c3ab18da2a520f5c4c10256048c3ae85910b1e1d6463681879b7a16a2095c4fb0712106c6fe40e18bd62cd46f9858e8137000454c86f10982022c69a85f70eb1022e1ec80350b51010e171858a804b01742868be8800300040128545013611bc3ee8043078e29fc0f48036808700040128545013600ec338846f0a8a1f740f48043078e29fc01b404388de151401d87dd097e1afc04585110db63262012c0010c4a009402140c38ca20b5431a40258002030c32881810049030e061818703d603843b480c303d60384012800102560bc41df821313e217fc3ce82331625084e0008025018607ac07082f10a1a107c58382a483b7206c2dd88c881c30004414821301c2095c4f8860300b236440ed42578a1a1014670838f06a2095c2f3421386fa03842f78c9913a208742ed8ce106a1038662c8ca101c235b41a88c9908ee36d467041eb830e030c0f58213063e312a0f5c0c3004a07ac14b42f18b22163c0df81c7074a0ef214bc2770002378c6eb82a5001e11dc0948bb7052d0a96000812b04ee19bc31141eb86fa35920c3c0c3000237d401240e198b232841a88c990a922fa2061c02500020384152818703d6312c325850f0c8618fc061832115fe0bc420f81cf09fa317462f418781c20cec01280010aba061c08f42a5800204ac15282f78c3a231a152c00102560094070833b0aba07ac08f41ed8ee22c4c13e8070831f01d403c8c5f0372339208fc89b0ec61f9c434883b100a063c08f830f061a1aa44ac8cc11b4107ae26a803d05c6369c1a8807905490386000802501c207aa0c9ca7302b103860c9807500f20384012800103da312c152c4d5007a18bc1718a570afa28da0f6c0e100020094325873f0c661da20c7c8690682063a0c9c193000200940f5c18701c2374a0c9c0e1004a00040618c4b0002135453040c38c9600ec39f80c2830f1354325850f0c860c8c57f845d17650386000802509aa04ac0c382f7007e0a94070807914ae15dc2b884c10325038617b8187000204ac01281ed03d6038436b85470d960eea0f6c001025607b217bc0010256))))) (q (q (q (ReplayFast.packedGroup 6 0x23d42a4816d0a6e047c037827f013e2b346bb80a10296101406386951aea14044fa842316720ed444689131135047e075840d004a01542a48001007605bc0cb8695024e23d42a880750a6e0f242d4838b084e2f0c57c8b73013a260c33d895f107622fc0d8889a81d7009402a816f04ae00ea02ac025000204ac08f847508ee11bc075872700aa156208fc12b004a0004075803902e2084c2ac40eb8002151c17d8171077e151c08f80ea82570094000803918e60bec021812b0c42338a095c1e90002009401c82fb18e6010c39d80a702e200ec01b8253070a194409583790ade18aa095c03b1786143468284fc811720ec53b886880770094000803b011609f431184f3043601d40b78ced0c2e0ef2045c00102561a74012808b08ea11bc67788290e4d022e095869d00760094127812702de01bc04581491321022e095803b049e000434e806f00ea185c12e85a507920e140f386950de2022a127c0010c461a74012806b04a605c4325850f070a286417a84fc825700ec012800102561884279824f043601d40b7830919da068c14ac6170b49086e005821b05f60c22127c12b062a0002095c1e90255084e25183d5194504ae01d8025000204ac32b824f0c4609fc03582530aa2084c1e4839b0f1a0972129c559182a05c2127c12b0076009400088cd049e15640b882fb14363052127c8cd025600043a58025024e094c03580010cae18ac3168551049e0f246ec84de849f00041278a9484a705b40b78dca849f1544206878d0d2a1404213888d076635d445a8dc91075058632e83088257000401d80250a9205c417d80eb119a047e30a821d0bce1cec206803681d71524686800900d5029e129824f0b49010e12a82590b4900ee01280010073111422485a2804b00e401d8001004a233402a840b0c260cd46318c9909ed0096012861900710096000803900760094075821f04fa010c23782fb0696049c183830b052a029c08f82f31ade27c208fc00105f605840b5833b0026003c2ae812b09aa18c4156811f11a2208441d88bf10d232ac6e2411f8e72047a095c0010256342a053c001007603ac17d816108de004c00780a717fe13544fc85910b1e13ac0ce858107ca16a214ac21f04fa00ec07582fb024e0c1c0b0846f002624d42d185a5134213ac1ec819d0b2613541f2858081d715fc1df404383d2009601c803b00020c54012874f00860bec365829500d617bc206800d0c2a1e52021c001062a091453f806e807300e407580430002233402ac40b0c2624d2021c0eb04fa188c021805509da0a5a021c04300720c5e03c807706a10a5e13e85190cda2bfc11bc215060d03ae02180eb007104661e9838a81d7318c34e86231a8601ca01cc043007209f4075800105f60d2c14b88cd00020bec093834b00ea09f419d821f060e08dc08c8c570686179208cc30b0cae0004315846f002610144f88317134218141a283b507b2136c20a811907b90d162d488e103a2234441088690ad620ea18bc62d0c56004c00780a715fa0b9447081e103720fb410542978e9636ea01cc043000200e41a582fa807303ac021800105f60a5c12e8039062b11d423b806a8073049c000874b007213fc1c289fc852f049c122806f08ee0a5a17dc17100a624cc2d2429780021d2c27c84ff11b21074206853500d6053413f81cf8ee22452075c043000203ac13e8623039e0b142d280530696049c14b42c584be185a14bc001008603ac13e8623039e07440f081a3060e0c2c18f8572839f09f45928cb5043e19141838123076d03ae34e806b08ea188c0e782fb0a3613fc1be80ea839f13dc27c812702e20e1401b408b87122322021c0010086065c365808b039e0a5c2af82c501c2004c4fa8abb03c22f0c21189e9079a2ce2162c00118c633bc3be82a587a623ba14bc0790f8a038414b83170b22163c0ce8427044634aa14bc6130e5a168c1e98704839f073c0218257832e23320e7c08b0002010c0cb81cf1baa0a520e7c197052a17b43aa8d770246033c31085db09fd065e31e809b8c9a260a045c0430002015404d808b1199026e04d804300aa233208ccc491136201408c883a8137026c0218055098200042bf83bf08ea073c000409b800213dc04d825701d70e1412e409b80861304000826517d20c54556806b806a00dc2d440558c9a07ca021c0010136010c237806b01d61b2c6ea877d00aa169c0cb40558002010c23780eb0d96026c3be806b1baa01540cbc1e90f8a33bc60a838b083a14d40678d1504450156365846f0afe0154006800b058903ae000804300d611bc04d80eb07ae12ac261834481d714640a48a9b0d7a09f460a825c80d711bc26084f90c4609f460a8c748087010c03c80770136000414b83cd00d610f41d880eb0d96065c00988e113ea2ce20cbcc630efa23c2075c3b10002010c03c8077052e01ac30980e105e2146c33682a5032e344c31184ff186a09dc39c8887115e225c4318ce9106a03ac3ff43b18086000403c8077052e01ac21e861301c207441e6809b098210fc0398abb11c20c2c59c83b1085215cc4df88cc8ae720d443188c919d2206c2b5c2670d690a5e021809b00020a5c2af88cd068b00042af807900ee146433683b31a26188c13e827f13fa36bc1e98d270689157e2d381491ba90a5e0218297087f01e403b84751a4e) (q (ReplayFast.packedGroup 6 0x6b413d80ad0d9600243878abd079a1ca42e584290382083c0ea8313011a108401e80e505ba1cfc0d680ad0d96002408a836b8c2623320eac2dd035a02b42af41c186d60a720d6c0f901fe017c07282dd007a30b406b84db03aa23740e083c9035907561d283970359070607282dd007a30b406b84db11ba06b406b803d01ca134426b88dd0b960f7423a88a9022b03e407f805f01ca0b7401e8c2d0e7e070408a80ad03aa0f241cb83f483bf18841c54115865200cc16e803d13ca2af46d2827b030a04540ea41c18652108c2128644835b06b43a44115872e00341e2872681f300cc16e80b703162af2072c03d05ba1bc406bc033007a279c1b786a1006604f401e82dd022a02b407280d701f20dbc0c281df06e200dc1e48385001a09b452b8d85041e07042ba825500be1094210c5e311990dc625883c71a390dbe07c803317f20dbc072803d079a0fe422c842086df01e4019813d030a0b7401e86db0c660dbc1b889e30f111b6e01e82dd1c02235207cc03d15de00cc09e8185007a0b7408a80ad13ce15640ef8d5d007a0b74019813d030a077c4f3855901f21b6a0efc1b703be002a36dc03d05ba00cc08a80ad017600d449f8e010d1d03e62ac8471095d035e07c8033007a0b7408a80ad0176039406b81d5070e2ea401e82dd0066045405680bb01ca035c0ea813d030a0f14006826d051503e601e82dd0066045405680bb01ca035c0ea80f90843017c07fc1c104de0a2a07cc39707ed039616e80b703162b4a06bc1b704f20ca4620403381ae00cc16e803d1c02255c46a40d780660b7401e873f01ae1d841e686db07f202b421e89b501c9035e16e803d185a00cc06b816b030a01bc56983c9016e0fe41fb842117e6368c02f403389b603e4387803300ee1cec1948704806700f416e86ff0e7e03e407f84c509ae136c3b083cd00662fcc3a7873905451d3e5f980e504f62794329837a80671bfc01e80330e511cfe0f1826d041d1cee07c86ff05ba00f461680ff05461b9c3b080d702d601bc1b983c90e7307d42d44729879a1c9e22c83f4806703e437f870f05ba00f461684db072e00cc13d89e50e091c3e64783a511b91c1645f88d10b86234a37fc03d05ba1bc670084db11a91b9e03c807504da083c02983728db70b7401e8ad307f20fdc0c584210da72fcc611805e8d97035c0c28abc8d7f34dc05e805b0f221db4314829c89db192c320863f0a461db2219c277053a27cc05e823d00bd10563aa8595038e06fc110841d00bd0f06244813f16ae0edc6e341578a2a2112080c0f50961008e46588c909da008c08086991199040646683c1004613b42e885b7082a0ca4219810110320714168869b053627bc04989e10dcd04060808a8d1a1e055c15689ef18060ca446e8aa50d361bc44f68ab70c4232ca219c3290c7a237455281c50d362adc70d86f1196510562db85cf118221d441a82b502af189c380896b0a6e040454688971a1e2ae424c415582ae05521e0c8cd09da008c21985cf08d210543138703135220d41e08874882b0ad415f8d4f082a1fb2219c51508d20ca4561864507520e8455b8c330b1a1d7450b81d50d2a048c13c843287830e9c2c9892517f9008e46580230a6e0f0446181d70e2e266c47243c1804614dc2db886107c2075a011c8c9119a008c42641018a9e0f3c12e402389da0f0432c85690a8a151c2a48023119614dc46b85d102021c5c4318897190e206c2ad86270c0a1c0451d87508c3705dc30d8a148d7b0ae440146a98b9e20fa34ec7ef15d6208a33dcc9319a9120e1c684828c1b0d14306467190ca170c42f4535922e14d2337c2b5106d197611782228cb700bc015849d0f0d18f62e785d1101918d61a288c88c3b0784070457d8c3a233c2be88ba8c3b239c5ce881e8c330d14467860d91760de62e48876868b0de41a28878840b0814424425b84b616921bcc5c306f117fe2db88c88a7b14f45fb45cb8f5a30722dec84f0b6b170c424458b871a1e322bfc26710410b1e16386268afb172c40e457986862eaa2bbc6f711ae20e22b9c02d158a1e1a2b7c2b51aa515ae04980308abf09ec14e44f3856a0f6209ec2dd027913b646584eb9192128e2e188b8882b1344511417582ea2dd21eec3c907150f6641b85c310610dbe1b4836f146d0efe28a85f319f10ef61de83bf0b6e21da1dfc5bd077b21cc2e788c287671d7402f865b0c890ec605d82a287570b5c4f643898b6e23021bec7790c850de62e78870868b171445e42f591a2170c45f42a5854a0032179c27d00610a5e1d081e90c4609fc035428d830a2a1a140c5cf10e9095e1e483f084a7024c140424f8b5e22fa10dc84b0b7220fa0a0c1410aea16d2109c4d314b507f60368009001a348c005828c83f7069431141b19702179a0cbc7911029063e23485151b3a190c3c888f70925052630a8968825724dc58c81c900ba0eaa08fc83f109e03ae2e98808819f0bc41c28170818f18542f34055925a2c1a01dc02500aa049c0b780eb19da34bc012803b00aa05bc09380eb19da23d40b1816d0aa2152400080c70c4609fc393840d0d2a063c08f837f0b26163c58c875506860b7c06783730bb207ea08fc1970b522a541c582df073e18c45e1853509be0dcc0a681fd021d031e0128055007605bc0cb87cd004a01542a8803b02de049c0758ced032e) (ReplayFast.packedGroup 6 0x764311838715ee0fdc0cc4153848626fc048831f02a61d742fa80bd08660014314858d0929054e25a8243137e09dc18f852b04aa157c1df805f0bfa02f410f8152877f100c2148425102a0efc1fa455f937e157c2fe8429102a0efc4f4455f876e17c405e87b484ab02443268723080609dc18f8629099e0a6c2198041033e294c2f8822304aa083a295c091096a090c4df864d0c9609dc18f89fb060e059c295829d0866242c20f842908d213dc4d98a8d06a114ae13b830702ce275c31481d506a230dc03c8cf1098e11ac23384690b4a295c48580cd0929131e246848f085214aa25ac243137e09dc02c82330d3e1132121c091080609dc18f86370ace090c25a86d1045e0a842438622896b19ec0cf822f03b2131c2af84b50b1d131e060805f1bee054a048c31f0c86024426385678a2a00ea048c31f0c82190c21581cd04ee003c2af874d00be2ed40488bb88abf01640a68152898f0c7c32086430856073413b824304661b4402f867b029a067c0a9440384ee0c7c16d898505360a7401d80b7015a1134117805f080619042158642880709dc18f82db053a02b414d8985007602dc226819f03b208bc02f864b0c9a131c578856700ea088c1db84030bbe18142af81c10c91157e38b8a7b04ee0c7c16d829d016e261401d80ad089a0a6c0cf822f0c9a159c03a8223076e26fc28080a10abd159e13b812d0ee20d444ca41d980e601c403781d8898f09dc16d829d015a261401d84c70ace01cc03785571a39159e13b84710c45113613b831f0899157e23f887e83fb19340fe885a889b2f1c4fd43bf84ee0c7c16c89e319760a7421980b5017a17c45da812d00ea059c11189fa83fb19340fe8515137e09dc1df86bf16550efe28a89bf0c9a2de405e8b2a84eb12e41e78a6704172bbc35041fd8076216a0e6c277063e190432189490eba17dc0a18c93037e3032036c32f0c81013e2f58b62806f08e413a4015839a0392005c22d04150026006800b001200540ec844d001600340048037009e16dc2d4806c839b09c40e641d983b22ebc006800b00121d9434b8c8710521aca0ecc1d90aba1564004800b001a01ac006800b00121d9434b8c870d6600042348515077e2fa20ecc1fd001207620fec55f098607f22afc00d0012002c383846f160113a628f848e8453132428f8b4682bb016410c8b2e8037006c1a0835b06ba08a419e84550aca05742b34295852a226a254c4bd133d1166254816d02e1111641f803b10dd1086600837287eb00fc1fd43e99c22210a1edc65109aa2e921b7c343029e109c1c08d1900bd0d3e2658b9285e7287c2ef4295900a29d443441d5860e0c040b3838e83830d0442d4157976e1a9c18140dd811e02fe25c863105be0702047c4b912f2192c3188dcd12ae023c06e80bf02ae149c28a84b908ce188c0ea80390aae05b425783d5075a12440498c1a83ab12e42338be112720f5404c83ad1835055e05f8dcd12f212e4318864b011e03744ab84671366281c0ab837f075a016c4a6415788ce12bc255816d03a902fe6e68979097218c4325808f01ba01044ab864d08ce02fc1d483a102ae281c14a8939095e111417981c30372017c059870685e70e842338b350b222adc3ae85f706de02cc31185570e0e069403a8274852b332c58d81b90c3a078403a8b350529023e6e68979011e02fc1d3836102ae281c145c28b1635055e368863715c502fe4bc89b30da218dc274408f8972255c6e68467011e12444908c1a811f373425c8957011e25e43258399074602fc4a189390796055c2ab834f02d221140fdcaff035a0c0a0abc08f0746193425c846716f20dbc2a88b57156e1f4436c8aff1ac61dc41a840bf8972255c6e680bf16f214545b3816d163502fe6e684b912ae18c40478399055a25e4326846705e62f841f480bf00b214a45038ccb163601d413a81fa817f023c1d1839900be0f6c04384b908ce1c1c05f848f0c7608dc0ab43db88ce23fa179c0c90c96193425c84670a6e05b458d80df0aae123c03c863b06a22a1438d87170d561c72047c4b905e6023a1e2cb8f10ca165c41b423784fa08da179c2f306c10dc665d805e86df2de428a8b5886c312e42338ba312710bce25c846703aa0a2e03b816d13862f820eacb1b01be123c00885270759023e23384911836023c008893907b612ba06ec965129e299c04780dd16f2155c577844903fe307a0e6c6430be61aea0e0c65712f106b613f82f2822b25f432283290cb10396320863f06421aea06bc34317ad02360b6855880d332246404035807a0b7439f806909a2135c01a406987f2369c1e48c0a806b00cc034803d05ba1cfc046804f02d60614087816702de039406b8035029a0f242e5825d09f61ccc454408d841e083413781cc80d3322401e82dd0e7e0234034834b02290236644803d01fe039416e873f058a06b41fa83a500be00d41078361022a25241a586d6806b013c0468034835b0b7401e85a11266083c1a5826f022b00f407f82dd0e7e0d4c0c2816b021e01bc055805f074a163c3aa884c81cb00f416e873f00660d941b3820f0516013c6d3816b09b6135c268810f0ca603940e680f9011a36f407fc3c907360fd207cc05f0eba1c32072c05901af031404a8920811b0b7405586ca8067035c268811501f203fc02f803301ca00f416e873f09ae))) (q (ReplayFast.packedGroup 6 0x996238846f0bc2179c20f840e841311cc238806e80fb09fc03e42018b8a227a0f1c03b07fa001441681e3007622720f1c26500760ff40f180050a02080413688a50fee029442d82c102fa1e2c3a3854103822ca4187830d08fe1b544ac86690dd60cf46ef42019b9a00ec1fe81e3000a1404578820105fa215c104888085fb2bc41364293860e0c040b38350840300ec43f803b0a0208041fe889d05c62bc431b829312b211f41c682e305262564559858f10de246c44f4293914a1bac5248ab310dd080601d83fd0c5a0b8c132820103c60014280826d905a216c44e89db0fed099601d887e84131fcc519887c840300ec43f803b07fa078c002850115e220b444e85410a7e216c15788a5038225d4437885b0f161f2c3a384550c5a0b8c3fb80a502fa2ca454089af061e1bcc1c8852e83c700ec04d83fc8233132c08c848f168a02ce059806e83bf0994260806e836b11d44b641b1843e35fa0a0cc0700ea05020cac46d08d62894037400b836a002c65f418982be05420c1c3c907320fc20a4c3d5025f12ac2a5811d895e1164255411995da3012081c23d0395031e01c81708183046444f40b183be0a6a04ac34b060101c61a5800880630b441948031012a17c41db85f3031602dc61782a31b4a09dc13d806f016218dc0a8807106e60bf40b38353025e1034063407184da08040388165021d02c61bd837704da080451e8070812b00c401982090652025434d8634812b00c40198209016e1d7431a406b8b4636bc12e403186520b44035809500d60ca416880310d3626ec21586d314aa2a5a018c06b006230244dd409584f6279414d80b1047a017c21589ba80e711dc23a806e80d700c403580730182271c311827b012a305412e807700721dd2067c4b3095a0f3c27240c185a2188423989ed13ca2a5c06040738c6e0ca416883b700e602c4067829b0c4606dc2388102819f18dc03982d1019d04662e188a480e705241db832905a20a8c14e8da504ee09ec0818c1500e216a40c181f5096901ae31b832905a201cc1db814900d60a746d2827704f6040c038818302a20474422406b80e618dc168806b019f188413b8293182e2112038c009019e2f62035c073076e02c42f5806b0c9e00c410484e106520b4414d8623036e0c540818383070e168c2d4861303f211841fd807080e701ac194803105a201cc4f68277109901ce54b8dbf0bf901ae214841f0be201cc035862102320252035c05d00e601e42f8861d044617d4212841f0852016c32780310412138431b832905a2279414d8dcf176a0654035820107f501ce01882090bea17c4212841f0852017402d864f09c218dc168807307e20f2404a8ac113c9025613c827b19dd01ce10482d1008230b439f8223001201ac310869500e101ae19489e51b9e0304183809500e500c6168803100d610a420f84250856078c0d8832905362f240db806f08d60f741c5804107a6305439f8009031234a4104c64d12ed06263278189123a0dda0d8c03100d610a421581e311ba06c40f081b7035217e42ec85a483c702d42368492836300c452f806e80e732cc038c60d114d01be037807080d70b445738bf306e100c6168827904f601ac0d8803100e60e8421486010da602ec149852a80e700c40d888dd0bf100c60d8827b04f201ac31082d117ba01cc46e8a97006217f4369823d0176078a018c621083e10ac1ee803083c717f41378211041201040f183c907ba168c178861680e70b441d08429152e17f4369823d017614aa038c07300e20022018c27b04f2188401889bb0716193c60a8d28832b01dc641837306ea193c0ca41b183620a4c13c8621017a02ec05a82d100d614ac292805f04de084402083c907ba175c2d1452b88520e6402f804113b914960a48621083e24f41c583dd0b42010410641b18a5605240d88b910a4914ae310846d08d62e240db806a8a4b0b4459e8c8f0c0506c61688b3d0bd60edc00e85f10da227941518da50866188413d80310112124c1cc837f036216a430981f50aea060c25ac15102ce0dca23cc19109ae04f2226ca6b113d100e45f85c710410fd61168272877f004c02e842904410eae23489b3140e188c5c0831b996630ec27e42d78176095626684e884872efc56541fd85ae00f40e283ab13de36342c9827b073601aa0f3c02b005a0aa2072c0e50eba1494191864283b717ac31f858f084e1d020ecc2f90c96054c185801515d61a8c4b180a5107e0e4c24041538c8614943a6409188521232002c00504ee01f40ec888f0122192c0ec840302a607f20ecc0050022003c048864d007611a42b384c1160e356c18d8ab682a7227453a87f6800b0244325840304ee0c7c12189bf02a600140fe81db053a03046e78a97060e176410f81d90076188c23883870b46079c6cf81e7113a29d43f241e784aa1ff20edc091000a054c01d8243137e19342018277063e0b644eb862903b60a8466a8dcf152e0c1c3b885d9043e079c31185a503b211c41c1890513d1095644a8a751159076e13b831f047a294c0e589fb060e0754226801302ce016c54b83510bce01e42074005812209dc18f81db053a18a400241db848626fc2fb85eb063e09dc36781530076100c6e78307181a004c0df81a3126e188c23c893f03b62282002c403063e09dc367803f048626fc00281bf0b1a) (q (ReplayFast.packedGroup 6 0x16ec40941cf8b6e212a090c12100dd05560dc8cc2813f213c029c5d11011014601285eb10a5009601281550075009601280510a92151c3aa81230bde326400481cf081a0cf410e85d70bf6014c2f681a717860c2c61c84f10a8a098c2f5853711a220ec46988690dee077c04f806f161a06ac0dc857f051d077e44d80c91459073e0bb8c5f09f905de6768c11126905563aa81230bde0552028c2630bd600943aa81230bde234445a88d300a222340aac469177e13f4206808b867a188a028c7e70f4e20ec3b185370262014415a86270e061c04384870b1352255447c86ef0cd229e404585010a0605541a0830d0ab626e4590861b11d105563f38763026221a40aa822b11d5055641d82b50faa0a2405083528117158c2b08155089e2dd4186822b15ca019a028c5370fce1e9c3b18131056a01445cf862710d2201438187010e1226a44aa88f90dde0a1c53c80a106a614042b1856102aa113c03340518586189c38586690e0223e44aa870313520d040288a79120e26e41ad8227033605dc598402584c61d5409185ef0bda17ac6a381b5004a0cf40e781b1043e2f0c0a7814b028e13e427d846f0bae0b9c434889b11a6312415d8a2d0192022c0ef42e78eaa048c0e781b1029e13ec20585d70bd617bc6a380250bda2f0c32a8147036a31fc2c1845f07d60fbc5e985a31919077e0cb8113021e13741f6803d0b460bda045c2ad05ce06e40d481d10116189c469408b8e0223e404541cf8eaa048c0da833d0bde17ac0ef839500de0d0c0a68477039d098e3aa81230bde17b44f882630362176c1cf84ff036a11dc037439f8eaa048c2f689f1036209dc3b88acd0012318c311426384c635b21cac1df18c6102c27f81430252017c148806e867b09f419e42578736095a1c0c05711910d1e1a382490c9105fe24c847d0ac615843cc817f08621a44361839484a309446004031806226221a9c18b139d0cce20d83b2863702e428b848e853301d41494271852a0c8413886d10c7d0a5632185290e9909fe4db83a70c6e2c2c3ae427b928a0152101c605076a0eea0f6c4d300aa14545bc80b9184104ae3158de515fa134c4e6812b161e03820d7c1ad00a9065e14a88b4831f14944da418784f209ea0bdc64b17c505863f78847022f29d4421406b829608ec14c833280ab228c426803b00d6134c2678055101501ae45188cd109a159c002803b08d212345bc8c3302462d5c0358a611192045c45c406b87521d745e040559146213401d8469119a159c0028d971146213401d8469119a07a402a864b0ace12e40b0806f0c4601ac1bf8c6f030e1a54063406b80de11a45fe806b070a0c6a0b0c469025209fc260817b151a15644a0816080ab159c01d81970c86134c57f8055031d006e00d8dcd04061cdc0f6846f105a11bc409835316de0ac42338471041218841338853035e0a3c18588cd155a087c18b81d504c906be0d581af126e22fa1a9c46f11490a3e1a089aa83db006c17089528037006c237886f114a119c23882090ba6204c16f8c2703da14ac44f41ed841223842508630803711bc416846708de07b4222828f113e21fc1c988a50e8e1e2c3e5885b0fee0b040be80a509021b544ac86690dd6006a147c46f115201f42338471126e11cc2388dbd033216a42508a9c83db07b4101c46f113907b639b846f115106b62f5807d0e6e2cd40f682030972119c3188623051e06842b581ad16f20c52101c5eb0b1e2cd44a2872b000a2d820f6c5eb0b1e2cd41d0839f07022514002835280fb023c39b8dcd003201f4101804103da112c2f58b350b1e0e7c1c08352840711c4009801109860f1c25584af02da1d6a0f6c08f003207b203ec01900fa023c0008203128a228a101c019011e00046e68737149a130c22385eb166a163c1018de7074a287c1e94447811e07b600088a280fb023c00c800100fa01bc0dc8099966a228a00cc08f003201f404c806f153205060f0893e81330064047873703c6373423883d50b461494223809903da17ac1cf89ff1bfa10b204ccd0f0c2e01dc3ba40198136373404780190b46111c47082090a4a01044a2810d1a1e12cc4a5806f01322a6c4224019879e023c39b8945115e023c6e683cf07aa24dc0d581c509c20f5c2d2804102820ab4420894500321fbc52588348033218c1e786a30d1a00644d486b70dde210442787b70eee20fc3f7817d003513861e7808f07aa2a6403787370b42138403e884c84f709ec60a8af68a47148c344453f813e01ba297c69d108114ae45085b310dd149626183cf16e2112408e44ed8322135c2c441758ac605d42b044e589da0d0c4be44e1959e07b225ac64b0c5d013e0278d0888b30b845ee410d85b207144c482110472043220ac72d041104360e2810c87a7082c35084ab096201dc5a543918986293c1e789b5087a1a82178cde705e211421c3c27904f601ba001c1cd0bd625f44a48003029e10521c1c5f71c2904ae58c862d05ca2bf457b812b07a631b21bacdcf05390dc6224855884e70ddc1bd825104e50d4e2f28de70f022bfc0f18b5283db251459a85eb000a2bfc2c786450e56078c5b0404f8be218fc4968427009d069e0f68771034e0cf613f806e862b163c2c88de70f02051622884430bc1038607085a910da31b40a2430f8c9618fa17ec277060d09b62f084430bc9) (ReplayFast.packedGroup 6 0x153458d40f7897e255c4f4401b92c203dc2ae801b097e1cdc6e680191896052465140f78aba006c25f8a610e6e18c40cc812f02920f5c02788a9097e151438f80fd01ee0a1c5c98c9913ee1b7a09ac25f193d013e4ff845e8007000c027412d824e23d208fc54b0a9a002208bc5510a9e002206ec0a3095d032e05184af018b12ac06d80c681472384104407b80f60594007407b812e0594096401981ba006408b89768033031442080cb0fde047c4218c910032086c2cc87b70eee208c05282b3141a1b3436a88f912d619dc35282a9048e028c076807b15ca066c33e81f103b9045e08b80dc823f0374065821b130204d4429809b023d04d6526839105be00fa06ec853107a032c3f780c5108203744218a75108e1a1432584d5109a25140a9884903b2139441140dd81ba032c10d8737026a130c1e783d3007e07fc49f413581961cdc42380dd107a213c3f78019107e2a0c37986690dda29ec0628841196e2e144268809035a0b644248a8b1045037606587ef107a0ae442780190c6218b43258847196e05f40b084c3107e010454186ed0de61aac3348b8506ba20241308bdb041d032e42780c51082006406e882312c2273416d8de3108618c441f84d9108e115409a865701962134376894514f6246c424413597ba214a06ec85308b2037410d8135031e11bc42241359b9a047a06ec85302f6211c42780c510820064421813b09b620fc09a845510920e4c23e895901b904ee10d885302f6210c41e8847050618c4171805516062cd45c186050c2a0eec5348ab4826b031413d885281bb1bac06540c5818a211c63e8852818b213c06e813b007e202410d80c50aba04d41a7413b818a04ec41e80dd0fde214c03e81d2818b214c062813b107a03743f7808f03a7210c63e8a75108d031642480dd018a04ec17289930b9904ee1878852826b133c1d383f707f60f341b440dd81ba214a075c94709a609fa06ec4d3151e031442680dd166a17ac18a8de70b1e145418d833281bb2a3c58140c58426009c06282d5107a0b644eb87ef108e086c53a884304ea047a062c62d018a03ac40480dd107a045e326885281d7264c41f85d3109d03164c980ea8033031400c864b10a503ae2658204803300644208951018b213c423884500322104429871501d618e40f687ef00aa0144062883d0a02037453a88091086045c1d540eb8032210410d813501d6214c422846900aa031441e84130a0219146b3830b104632dc06e880904ce171c35a884903a22da409cc1ad01c103764238a8f01ba0fa209ac019108214040988135027604e4429884508d2031402a883d076e188c67f8387196e208c1578b2706b503ae075883d10a619342808733109903ae423801910820d54075883f099e18ac32b81d30fde045c14a8808822f211c3f7821b03de00fc13a811683a700644208993055a0d545478de31012208c65b8267067e074c227860913721c6437d861f0b8e17a44db884883a700644208a8f1012099c3db877703a60d6418581ed1089074e35c86ab17aa074c225433f8436285435c86ab17aa0cfc0e8893f108503ae00c884108d62a3c07541c9833a0722235c0191082211c3f780eb052b037408b420592ae047a00cc50108f60a54429884500aa213c00c8945040900662ae884f003221242358ddd15b111ae10d828f0aba384a147c46f031d006610d80c5107a01544278b53166a3874185828f003237740b0428f904606ac41e880904ce0a3a218c3870c450e561e7846f0a8a12aa10dc21b000221121b4ccf1136d086e425821b1c110d3e2e9883e8437086c421808f10a5086e10d82e30fde0b7c41e8a75052b009c423421b9326086c42740d7852a035c4be430f8c9a10c2013c853109a015c1a788450a1e009c322836910460c3c70e8848861f2114287834f061e0e521b4c283148e0da2013c34f004e21121a7c5eb10920d3c1cac39510a10d3e1db85eb1092213c325815314aa052c41188450b8e0d3c404884103b237943f7436990a62114287830f10a2359c411884d0c9e20f416183690b790e562e1884e86d3143c59a8b5303560c2c4b84115909e2134422885308d2145408a884700ae11cc322863f06d216d459a83a91b6601ac2b684e886d314542348bfd102a3064266857b072a13e208ac84510a61454234884f109a18942ae846d022a2ff4659840508e60b2628a846a822b1454427884d0c4a11cc08a86450c7e0da441182c9061619644b8868906da06ac1d183a9008208443e4447380a216d2236c55d108a214c28a884f109a18942368a3f0d510da6322863f06d21962236c51508d202e465983b7080a11ae6288d94889719e43718508888f25ac29e4445870e0a82218c74510990fbe0e186ba87db2a240df80b487d7153406d84a88783028429f439f816a188a147c2af051d0e5628a83c0823302d408c435395260cf20d4c27903510c6e234831a829311c40a4424388d2090a152c475054903165178054816b11ac062406f816a01ba092c12500dd02ae055806e815f02bc03740ad815a01ba094c12900dd024e049806e818b11b4037401180220312096c0110259003e007812c81bf003c06f430d8796131425842f7817214844ea42e7941621ba08cc521023106a60df81a8850f1604314858484c717ac02888a884a30dec128837683bf)))) (q (q (ReplayFast.packedGroup 6 0x18e1e780a30df100be1e784c5019500a608e802912d6196a014c0850efe00a4015868700c61dec01783db018625fc57d876f0ee61e0c3b582b1173500be08e87870f1e14ec031877b005e126437086af0f4e01945ee40638d0e02143bf811d0f0e00b401580e90f1e03b43b58de30ee60abc15486ad0cea018a076c029005605f407740e9810a1dfc26a86850f4d02163cf80e901da1dac547808481db04743c380ed0a761e3c0748c7d0f4d03b608e87870f3e00ac017849f0dba1b1c0768773021a1e3c2e280f10f2504363cf80e90996255c04240ed805e04742b940e981da03a43b581390ef60b8408641398f3e03a43b581390f1e05ec3d3413980021e5c074876b023a0d540958787005200bc2ae845502720f8c1c6858f0cae17ac3cd413980561b144b58b3e821b2f743d340e987be0474073804101d20ab407686310c5a137c328877b05960b043b7810d0ee503b6090879281d30f7c074877b01ce1e0c08e878701da1dcc16a8dff09be18c2074c3df01ce010408e87870f060d54090879301da1dcc08680e881db00a401580a501da1a1c4b58b86823b04743c980010f2e1e7c3c5828f0b8a1dfa077c2b901dd04862e2879e823b1e2c0008797051e06bc3d340f1805200bc3cf85d308aa1dbc61283e281d31e7c042c5d30edd019615681e680030004032408385761e8a000c0010f2616bc3cf40818a66087c1184001810200043c3807d0f4d02063b785bb0f3d01fe5a481c30da101963d185b70f3d00063c5879f000216dc3d140018b32000423480650996142c3cf85af0b721e4c5a3877e80cb019436e86f50f3e00b401786070b3d01963c780638a7600ac017849e80c30f3c4da85a907e2164c0ce843d04120472024c073024214fa023c58f11a901160c287e9027900161b6820f042207845dd40038fce03a43f180030f6600143db400381d21f8c03f8bdd0f760abc07487e300fe2f743dd830f0f9e020404280030f8e14ec2b281ef0de5000e00187af01d21f8c3ef806500c601840248045008e01f452684a50b8a1efa03fc0030f5e03a43f1808300fe020415682d905c60b7c3d987ab0f760d041ae86b90d161aac0ac87c7011e03c43e140e9808e0124030806300ca01141ad806500c601840248045008e1f7c09c85b701d104e63ef82cd00061ebc1c889890f660bc403f8081136e1f0c09c87ab14da02944d1413980061ebc1c889890f660d640f081d105e20f9c3e38353069e1f3c38088f90552032423c81390f750f9e10483cf01890e461c887da82730d640e881390682351435c43ad896e0e9c0ca87a082730bc409c435986b21efc2e787de875704ec24983a907421db4222435b894a170c3ef435986b61f3c1ac87d7127e0d4c3e3435b80ca018c0308049008a011c30787df0b860d6c3e9439180a21f2a1adc2f107220d6c3dd43918cc61f9a1adc34106b50da60e2829b13c20e1a1adc5551ad10d662db87de86a714ec1788b54869f189c178c2f105761eea178c34f0fbe000c3d782bf05e21eaa1a7c2b50f650bc601982cd8b9e1efa123cad1036e02d210dc26f1989000e0308063008e01940228049000603a42dd87de8007019403180610092011402380030c1d08161cc848c83df19a409cc3411ad1000e3f3834f0fa6076c00187bb0c9a2d42001c34f0fa617ac2c7838d03de0d5400187e3059a04e400389bf0a0204ec4b387c2800f2cd400383830bd6163c6f3820508361cac3688d66800f001c6ac413983de0d3c3e9800303b617ac2c78b3504361e042d385e10bca185420d865900121edc287854906a62c2461f40038bd62cd400182f104361e0409c88fb048e04ba178c5eb0b1e2cd40028e1d05e104e62f58b350f02178430a8a690bd6163c2d483e702710d3e2e387de867f0e642484333881a33fc6528c98863701444db431580be2bb44ce430f8c9618b208cc58f0b220ea40dc81c30232017a17fc40d06790bce2db88a485b7193c3a2429582520c1a13fc07318d22adc27e427b8f8a10fa13ac127123d099e05e875c84c3366431f425b80260772125c23b0296017a123c4690c4606840498b791c09084e039812909fa30ac0cd412f825e214c097803b115104be109812f00aa086e59a85eb0f0205162c781450bc9084e0028018840b2cd42f58de70b1e11441d2839b00f202240ee418f88ce063a0f8c2ff070d000e325800283db087c29981b083bb17842f28443081d0766302805505e6168a0d1c5a903462bda0e9c30103aa096c14941bd915200ec4294107874e25ec0838542835b0cf40b0419b83361dc427c84fd088200220cdc12712450666125830482cb0e9c26783fb07ee10e41b441618d3e00ea0a9c15302771b44197813a82a70fb40a9875d017a0cc4249858d074211120a9c16102a626320b0c3ed0926054e1d48d66827714a4368875d038e04ec15083870742165209dc6d1038e14a43ae848b0b29031659984c5018903f607e8839100e174441b412f8076006207ec82505ca201c3f680fd104e174c41b40fd8c62130c26a882b14ea20ba005c1bd0082037c03b89c30c6216441728239034a078400540f788ce006c25f80f712f203f42b4851d0a4224e45f08ba1172a124207ec0f712f2192c00d84bf13662e3407e837f075a016c5c58ccb0e3e22a207ec01b171a119c25f87dd095e) (q (ReplayFast.packedGroup 6 0x11a026c387009902264e3806780ca019c00f850700660b4c310820905360a740df80890196030c05b40cb8c4a194c12840c3879e16c2044c209033a189406180cb0111030e2538471098a041434740898aae33dc2d8407b803e0b4c03d862104120a6c0dd8c2e80f7019400f84c501ce03b403d81850aae030c577407b81ce007c26284af01da039c00f806500ce141c1fe84c500660b4c06d855715de10ec07a83f1054601ec02f808902a227bc1cd809680f70b4c15180650066016411a8b3d045e01ec1b980e9060e320a076c0e7003e131425540e7803e019403384c500660b4c31283cf078e0f2c07680e70316017c25680f301b206ec15140e785a6039a076c2d30aae0614065c16f0ca60dda054c9ef0736034a044ca2b0395019600f84c500ca02a4502406585a602240658bf3003e131403380ed01de019406980f10012042428380a901f5040e5fa805e81f703bc5f9846f05a60a746178c551b5103c626285070a9e281413d8c2e80cb007c0658bf300660b4c13c89ef00ca16c2077c0db0aa212c2076c01f098a00cc16980ec819702240338625003e131401982d300ba194c05482730626032c076c3cf078e039e2d889ef01a702b406c81128197016c23784b115421f046d540c381f612ba05bc4c5140a12c4079829c8113007c23780670a0e02a43d88089098a12c407d83f881130b4c00f8067011202a4262846f00660f3c1e385b10dca036425640a9803e045c03386250ca60b4c429831304ee316a044c46f0a0e131401982d3020a03cc599808904160f1c05689ef0b61022623784c509621ec41e38b5f015a27bc3be4067803e131401982d30c4a0ca4033846f0112062c054810501e62ccc05b8a05053603bc2d840b7898a082c1e389c7015902a623783290546279407789c7070e2814529810311f6008a044c01f098a00cc16986250152279450280230112146c07640a9803e11bc19484c500660b4c31280b70112281414d80ef0152191407684f7047a385a054c32905a61314502829b08de19b40dd8aa30159022619482d30046045c07683b70cda139c1358c7b06e5019e019801f065213141698067031602243108279070e03a41e3875d095e040c07982a28113019c00f84c505a6279408280f301122bbc186408980ce0b4c4f280f306520a6c0c28033003e13142ab84b1079e0f1c05681bf0b61019e03380a880db01e4641842080cf0b4c0198067003e0ca4262863701da01b43108277070e28141e384af01b6155c56a8c8308520e6c1b982390bf901b601982d300ce18dc076801f0652279414d80b7047a1d7461787670852109403685b1079e02242d640a98066007c283832905a6191407489e5053602dc296805d0846109c20e806d0152189402340a98652131401982d300c20f3c3b38a530b5a1794044cbef010b0b141b9406d898a0f2c1f84067865209cc061806c809b02b414e4029849a0fd200fc085003e1344121832501e1007e04280cb00520b4c0738089003e0c4c429401f911a000400183df06aa189c38486ef0e0225ac47c89550e062564141810d11362ec44298c49009a140c2828447068e034c08e80a909021e64090867900ce1b043648565003e170c22b412184ee09d42178539001205cc084411d8002000c341867f0cf21a4c5a1410d90a6290c13b890c811300a406580850066039c1aa83290c4e1c04384896b0dde022439e80ed0a0218dc3368225021a2ec439a8843108214ec521856302660ee4427410d84ee2eb410c81bb11f60a52076c32918422d4c3d44089810a0ca416988c9109a09dc5d689e5016e03bc25140858052021419280ed09a203c2042c0cb005203b426880bb19d602140448c2f07461254215841d19922132076c2d311520ca4422827713ca028405b810d0a0203b2086cc21114503b6521887e81130b4c26880bb19d60214078829f13ca30bc04483a3092a24ec42640cb81da193c06540ed9152135c0c8810d01da2fcc5f688530322043426b811d006603b45f98bed0242002422d858119320b4c1af8139027a13bc2d883cd06d632a209ec23700e61194056413984ee0a8c0898a53186a0c1a090cbf310a609dc13a411d89ae064408680ed17e62fb4169819109ae03b45f9810910a5043631285470a920024011805710a60c4c1a4821d155104261a48aa9049a0dca078c085189d032e194803305a606440654029857a00a2077c75d1aad03b622e850d0b01020e26b819105a60a6c14e81c7037e02b46178209072e0f1c22e838b083a1602015c3870c4213440414029806600ac01440e9870e07c455385b081971904061c37b047209ca042c3870c42020e05d833e805720740f88b5a805300cc015802880cb0f3c4ec85a8805700cc01582d305360a740df81c7015a30bc40e85b7103227fc07f810904ad00ae015802d97e600cc193870d0eaa206a015c03300532bd440b400180521e8c041877b00021dac16786270e0223e4016802b00c9020e04280830f2502163cf80290b861e8a041c083010a1c02000c08300521e8c016802b0e0223e4000877b00cb0d04155400180021e5c032876f0e0225ac32d802f0efe04843c9808591f202140f3408380521e8c3cf86270b861e4c041877b010b01943b780290f460ad43bb8aa50ee5020e014808280cb00a43d185d10f3d) (ReplayFast.packedGroup 6 0x18841a18143060e214a01fc485032a0e9c2c980a70f0218840d589b701da013c2fa8093007e2d5c5b6808901660c2434c80fd014221441448927058d02ce2428487032a0e9c36f8593014e07242d28a5d136e0bec12f80b307f600fc05c87550c2d02ce0b3878113fe11841258307069a2f9c42940a7874e02d40df8592814706e43f0409b816a123424783a30166017a037c0b500dd01161388515008a0cf4109409987da0eac24485948127264c0818946808b1454022863919fd01d6247848d01720ea41d9406591a628d4402404f8eba02e407a404b95fe2d4c1f78b34808712dc61e401b86d223741d28bf2801706f4005804b0036010c05f818f01ed006e027804b1152015400d8018809f234400588bf00ca208402782df13261ef2027c04f032d0196468800b172d012e468800b0095013e547804391a2002c201401b9b82142c2348023199e022c1bf817080172344051887b0132002c0de811901b622a2005c01b0016065c0218821151e06f2021c01b0016010c46386570255010e0518064803722a40de801b118e2dac051804108d2010c16f873f10a6058403a833d052e0a92021c01b118e06f423480430e960062021c00b0146038458b8853074206b200dc0a30135002e0de80a310f612e400589a501322342005c4b91c0a024c051801b12f612e4021893917c2037c03b815f01b2013c1438aed0dbe2df4005848b12ae061c2bc404392f225ec02085690a96153407580090086029c0f281a905ca06940aa409392f212e40778569140e29c4049839e81df24e425c80d90292332c5c988a881b323446f880a3837a133c077409b9bde234204cc5d31041021616983b0808b11a428a8c2102462ef417f808480672f3c0228618800b119c3a282db179e12ec07d800501321b4429385150c7600cc42786a910a100ce10c8ca503ba287c204810712b500163a28467097603ec16d8bcf000a311418c86d10a4e145403e821900660cf405780d906020d9c1b18112806712ec2338399078e00cc2a18d93020e04041f940998e8a119c07d82db179e3114002403387a22a7a002cbcf008a15f430c82dd00661344002404585b62f3c2f58b350b1e0ea41d08689059207745a9822f0da1001601e82db0e8a2f3c46a873f000a02641fd818307f20e8c1e68009008a06140f0821b17d62b4a04cc09907ca0f345b68cf10e8502663d686a1087a04145f285aa811f00f453e407d8a4e1b4428a821704b5005600a807d089a229203ec09910de37743fb808f113a026c03e885b14ea223c2618a4d079e037405183d3095605b40ff85570892307a047c07d10b622a4047887f002a227c3258685096a060425f8a1d0fee21bc447882d0726064c508408f811e03ca075c9b30212281a047c015011e223c085889f114a29d442d82df0b8a03aa047c08f1151026e04d88a0821722744a8864b115103ce54787f681d7189438886308137005458f889e8133229400a820080fb026c4544015802a01f442d864d115101f6454807d01d6020e0e2809880fb020c085807d01e604ba085c08300fa204c45285d310dd020e04188a10216181402a8acf0bd60762085c083114200543258af1111e20b444e835503820abc2ad83bb0e2e0ed435589d30b5103ae00a864b114a204c2e9886f025e0594075803e810722940ef88a50c0e166400a864b15e2223c44e8a750ab61fdc38b8ddd134e020a00ac6251152229c0858055002a2112085c8a700aa2294397884504c209c40f1844c82130a2c1b0410797a2155a079c08f05f20594079803e80ff2dec1d6875d00fd01be037848e820b184c2f341038c9a0b9207dc63719a20eda07ac49509221b446db80b481e7041c0b240f18c42091a077ca2301db11a445440e981b20442073c06b0b29036e02888cc81a7015446540b7832a0cda011c0b7024e034c28a80550046280a069c8cd016f02dc2348245081a1a545df8219194a08fc5e840cb99a6232a03ac12700ea034c501407581960d2c09680b70026049c234816301a61a5413f84010926123403a8bc31a2e0164116872502160dca069c0cb0a2a2332065c34b016e049c234840d0d2a23cc5df80c38432345a05bc469011501d6009807508d22efc111869509262f442008aff02962f0c19c40b1856a25c2054c073025213f2044caf31b72207a042c4690335020e17388a080f7277c149404b849e231a000c00102e9000e001804a80db0004001866080cf000c32f40658b8221ea026c16906e100b620a874a803f0b441b4400f803e00b4262804d079e0fac0078bf308ba0194698842707e101961e780c6801f007c016804d079e0fac06383cf07d613141ca82d3032200cc50284ab095201ec104829b0f5206ec0078a530ece0c1c2d6806d17de303c042404d803e00b40328067009901ee2628a050105019e5f98191098a00cc16985b113de034c1cd86df04e6040c2b88a04809b00b40c8801f098a00cc16985b101520132032c02d003e064401982d308ba16c41d2804d898a16c44f783f1078e034a016c01f098a01940268bf301820e94030802d0ba216fc461404d803e0b4c0268067078e02c2033c2d3009a0a8c033807b003e131425780f5011202c61c3829a81130e5c1f9841901610136033807b00ba007c01982d30c4a02240e583e7074a01341e3838b083e))) (q (q (ReplayFast.packedGroup 6 0x1cc28084ff001a290c0b683c08023008c4298bc3080a24d40084051801621a441d88d30616008c429833d1a9a01440328081029e2b744298ced043e31744cc805509f1019600588d310a60cf4039853f019225cc2cb40518296055c13482ef0bc1008e0058853067a0144202840b0bba175c184830718b20cec038813501d60c2c4f88009004615dc02a84f90a02053c04d8d2100ca14fc050883b12ba2232032c85319e6002c0e8857711a621a44b98bd480ab002c2bb807311a620ec313870112e223e447e405190a6014427f84fb00e6087c2f2834303610146429833d00a211240bb80730152140464c8bbf01d60c2410e8117011a019429f405184320c1c11f85e4802f103423a801709f901264298049002e04a2024c00b09de214c469821f0bca014417a400d802e214c006812909de24d2006c853002e0cf402a805b029e053428b87711ac606c4024800d062e002202ac85303da002c4298017067a14044698073002221a402a840b130e13fc44d85370a8e22d44d68805015a14fc064896f093502b6057806480ab005c4298009043a14cc0d340178016214c00b8045808a1c1200bc055113611d420680130a02214c00881b510d2005c011816f0a92223445a80b706060d0c1b785df04060e2a00bc1b510a602b46b887211932005c2ac40ad86e232646868333043208fc12f830480ab1034009885300aa00440da8551022e087466485e706860e3c182405590a60064022c127024611d4206802506ae332402f82910011006600587048023214c0088019008a003200cc0730cd613f40388405081a0cf46bb400d80160324039885311a6003400c80710696102c4c380e309fe226c4688537145a0ad42e7883b001e21ea00cc00b10a60cf4064807311a623d41848d771076087420e84ff0a6e045c44d82b514590036429840d036a005c0b68071017e0032008c85300aa01140088018808b2efc0228513018500462808010803301cc429801900aa14044468853081a06d400b8071015a02fc08b80b7113502fe10e8cc90856345a056c85300aa005c03881b5015a0c2410e8116816f002c4698277067a20ec0da82b50a6e24444b383b50b1502b6005805500e6226c42988d30a7e10340da8537002e01c418188f506de0e2c1da80b31221005e0da8547002e01446ea401190a6053403281b5002223d403880eb0a8e14d2032c00b111a234c050847f12b21c0c52180b3015a0192059c00b1a92234a02ac00b00e6214c46984fd080a103419e853f033602841858bc313e221a441d82c30cc9006619e853e8017002c00c403b833e1972005c055001600ec00a402988d200a2053cbbd0029024621580908017002c00a404588d201c4335840b177e13fc0758334801711a40f480450015026e0a78338810727c421940778032214200dc6d101350056451801b10b600544538077105a02cc44f88a901061c0c4d482c3014e0c2c59b8284814f228c03b882d108a02cc44f80a7043222a42f580830e0625645a985010da2243c43f40a79152228c2f5814480ef01dc454408b863e1db42f8884c810b124c1d583a90b1a359a041c01501c2229a03bc0b3113e22940538083102500e605d8c6a8053021405a401b915202dc450808b017e223c06f8039003621140b1816f00ee0c64566833d07aa16a412e8b3503ea07dc1b9401b811600e40b1816f016e228405f888f002a229c00d884506322f4456680290c420cf417583d5114a031406c4039816e228404580c10072155a05fc08b0182125c2a9408b802a229c45280d5017e0054453801b105a02dc15a86270e02228c38486ef0116223c060889d088e25ac3818959108a0c641aa887f144e2d742e1889f16a614042e7817e8117022c422402980520dca05fc845018214dc578808b91460c6405b88a1002a229c00d882d011603bc1eb83d5017d03be5568209056a12cc06486270e0223e437e82a8817f2ab419e83030602049410e8b00811701c430983d70b45021604288a280fb17ac03e81bf1ace0ea45a74085817e22a4077833b002a229c0608013010a189c380895511f225ac079808b108903ce4088b77093219241da8930810b005445382bb057e0af415a885b0fee204c4168329036e0212077c8a9002a0304422827d043e09c45f8865881db086435d409b816a081404d40b381662292037c0b5040a01ba036c06d0c21030645488a3108a229400a88a70ba2173c0608813009621bc2f5870c81c3038431340eb84be05bc224800881c3005415a88a681ab035445085cf018200fc4374071869201c206fc0150182229a00dc8a5002a229c0608015114e17442e7881310de0b4400d40db816a0e7403740d98b9e21ba06ac0150b6e229a05fc8a1016f005417988a6816700542e188a6814f00542e888a681270354153815b1459013e16e80ab021d00fe4db803f0bd60c6c454403f807e024c045804e81270e9c04985930792029c0fc85a8809f024c1d388dd144a26dc36f898f016e094c0274093812607c402740a7807e30a41d389b701fe0f7421b8cf081270e9c2c98b190342013e311803f874e1b7c2c989b7032a029c2348781007e024c07a849515da10ac0278530812726dc26780ed0bd6232c26783a70b26065405386df039216a404484d1076a11a440886270e0225ac3d2849c809f) (ReplayFast.packedGroup 6 0xbc01580bb00720214067402f805e01540178c21017a017402d8493073210c202dc62100fa02d2017c11700ba016c037802e8113005455b812680df147c264808900de123c24a8bc5074617f4322405b80b6045c017408987da08a202dc05d0a3e132402d8083805204cc097848c80b7147c4df805b00ba132403780bd0106021e01480f28107004c1c381bb042a0254149807919ea008202ac51f00a9017602e813b0189017632280c500b7099c04240498eda0c7c1f685f50752039c2494035806a016c02e8049019d0176069805b0a3e0174264806f01060c7c03b408380260e1c61080bd00fb0a8414e81b7017d017606980d700b6147c01a805d017a308418f876d005203dc099405d8a3e00a427484930ada2e0406c405b81a6015604680d6809b021c0c48a00809303c416b40358276034c5a985eb010a01f418f876d00d6026406d402f811a190a012c0b71a02026a00ec029003a2d5c00a81270836306200ec029091e124c2b6841b01b100662fe805f0da2123c0a586448017005c00583190229002e00b800b003a045400c80250b0e232401f84a2804b045c3228029184217c408d80a7088203f403881fa8033045400e81170c8a00a400c8023184217c408d80a701fa07ea011c8750b9e2322005c1170c8a00a429b853b01b2049c011802f112e002c012875c8017045c014812701b2005c54b8b810b3a123424984bb00162d5c4fd8114805f045c0148c2116a604fc5c084928047045c014812700463084012c11b0229008e44b804314ce008200ec11700521914093811502361d7461084ea8033005c08b8029022a03040388441014e1d740624017822e00a404686430c7e0c2c045811501aa0df41308c308017045408b8029018201c41a481f306c6002c028848f0122020c5ab812708820052005c1170052040406c812701fe048c08d808302121d745c58018800b00bc00b801d01aa0124344864501aa0224024812100be09bc02a8689004a00740028023007a00bc156800b048200d403b804d009f09b40754035807a1cfc0278d93001200d4146405581aa0124344802f011200940028c8900be04845a980d2809b362c103404980ba016c00280f901aa0124089805d0112009400e8005007a0ab4374836d0c89012608980d50e66002a011c64f00aa148c276845d0d11001601780b3000a053c0564005816600bc00e802501aa1574011804901c200a4322868901a6001407b85df002a013406c40e1816600bc01181170091008e01180b301c2002c06a802f0242044c02f801d009e01dc075c219194a01c408e8d1681c3008c059801d01120354005847b0aba030402784630c8a1a2419580f7085a08840758a99075d019e28285030622019c3584023805e008a06fccc913f20024039810f01b102ae081812913f20412027c613009d028e29b80d8808b01142ef402f856a20ec15a802f106d01563278d730c8e09bc35d404581ee017a017c5cf00aa0094044803d056a007406a82ad01be03840aa802f1912028c034818b0b1e0e6c02280ab186a04840a841558cde0ad4012808901aa173c0708055191203e200ec02501aa055400680d300ee0edc00e818b0242055a0aac15509e5055e08d81b102a201cc05580fd00290556131800a820b04140398103021a03620a7c0d500ae002a034c32d01f1013e08185de808b00f41cd804f00d100962b78045056600920a1c143007e23020a1c5ff01a504960838142821304940934105820a042402f414d820e26fa0a2c38516c9013e0c5804e828701cc06c413d95c219040898afe826b048409a403b9b9e00ea09cc0f50c4504d6089805e80770bf43b8803a820304440808008826703646568014825f2adc3898cd7024d04b6268899c825718f42ea881c816f0aec15b80b6810b0fb4042412980b20d5a00ac4fd0029049e27c8014824b04a400a4123880e0052090c51b0029047627780148237048c00a4119824e005208bc5150029044e28c80148223154400a410f8a920052086c5470029042e2a280148213144400a41078a1e0052082c50d0029040e20580148203153c00a40ff87fe005207ec40d002903de202801480e701cc00a40f588de0052079c4c90629021609d8084812b025414c4043892e010a077c4d105ed03ae20d83be80cb238c03240e382360122070c3d9008901566a78054815306cc05440df91b60112045c08b0019036627b8014819713ec00a402380ca008c2dc80548017002c06540d5801615da044c00b0111033e005857c819b002c06740478016011a062c00b0c31030e00583448183002c62240bf80160bb205bc00b103d02b600588b28153002c3af409b8016219a046c00b0cb1020600582e880cb002c4674055801621e2028c00b09c50126005888a808b002c41c40258016200a011c00b1189008600588d48033123c24984b7019900460058bdf0d7a219a006c8cd1152214c006812700220cf4094821f0032179c2fd8a390fb2102c038835080330034429801102520cf409381230092006401289f909ea35bc010805f001219cc56f40178016234a008c00b10a60114006c01710a60cf4011801106060c1c0d8821900e6066c006807302de05ac27f8d330a7d004600588d3002221a415d800b0022234c0118853067a01444f8831d080a23cc04080a9111a)) (q (ReplayFast.packedGroup 6 0x9c00f800900a200a408b801d091d009e0008017022e010c095401f8056005a000c017000600041948011003e0ef2000c009004e00c401988af19160002019c031002e050c1404031802e00ac2f5800315c6005409a8945005b01a45a9402b8bd6000c4db8032804f005c013802b006200b40008537039e03d40118035038604d201ac0f50016008c31b85908047000c18c8023024d000600286270e121bbc38088f912aa1c0c4d48003109a000404e4031805a001400b80270062070c09a88350012005c3138031035604e407a870313520a14144830b014219143ae85f5009a033408880c7109a0514053403181ea16442c985f70eba04d4044811b109900be0008886805b005c013807f050100ae0128027802e17ac2c78ae3166a06ac01380b106162d4c213812100bd009e00a8822804b0024457402180060c6413b8a5500260484089805f04322b2417e836306e9005e01084ea8003005c002800306aa1ffc41a8347173e292c0bc822b00ce0002010c0150b790066001832904ee1a0401d89e4802b0054009c0030632004c610803f00e50056001812102260edc02f8219009d004e00183190c8a308405380fd0206176c19e807117e1002600186990011004601880028013000c02b84a30702000e001801100120234009807680230024001808d03b60044010401384c204840898aff0e9900460048003011a076c33883e10026002400880191092005406a86270e0223e40618bdb127d00662e180128023004400980030b86310c2ad40118026000c3028009011a237c380801111f2170c52a883114ee074460f80c4802f02a439840118026000c3058609002200dc004808d0e061c04384870b12b226a437786690b86224c1a082bb088e114c09b8a55094a089c418401387c222ec00480030026213c2cd8041002a1c0447c8b8f078a192406485c901ea14dc5a088768027004c020870111f2181445d801703a2307c1bc40178012213c53b8015106d004e2cc8003188e226403288df12221c0421a88f9006900460048003011a076c00189008013034c4268003011a13ac57080090c8237dc57f400980060234275800915c1002e570813d001304843ae40038006002402280d28007004404f8027002200640048003002600942f584bd001628c400b8b3503b6163c1858a470c7601ac1cd83b3028e00ac01685b7110a20cc5cf87fc805b222441b8b9f100100ae01e80e8804f002400880070025009625e83cf008d004e4268011802623240088388802f19141f785908023006400184bd001201840a483a5067a2bfc1e780390346074a001c0090032000c002801103fa0092001c00300ee004c0694003804e000c009c0090bd600b400c858f166a0e941cd8aff00960cf43c0807a8007218c4268009003203942ae800b020e004c00b875d0c7204c408d88350eae221c44b8ce90c4e1c0c380870b12b226a447c8669044e00ac0c68151014211fc24084170005005e0f5802e8027041c13b831f0706005c0a683c3181a1dc42fa8999062e004c20880ca808f03d408584aa8013002401340378016038a004c03700120082020c0650c4d00e61e784bd00c605042a6811f029203743a8833d012e09641c78308806f13ac069402d84ee0c7c4df80ed00f5006600c80c5001600dc4a2401584ee0c7c3a5802d0412087c0ea4009820e0054020810f021a057401c80090646046c10e87710bce03f419e40418c2a184c020810f0011011601b8026802b041c020815d0029010630a86130012046406580f70bae2f02016c74b005a082418b821f04c900e61db8044802b041c01c80f701fa2bfc02f8015007f046c0d84039926a049201bc5eb0156041c01780df01ee2bfa01ac093049201b2017c1070c89008e08d8bca8033008c06940178032053200ac0730211002e00a800b00ed005608a800b802a00bc0698015005e00d400b801501aa189c380895519d2002a01ac015176100be0468270803b01445ab80890919006e08d80890926123405c80508033046c3ae4015803a0064014801b002a133428f802f00ed0076069801980360054266851f003a006401a8029099a147c00b8255025a123405c805f0732308411d80af141e008404780ce806b00a4017c271025a03ec5e0401d807e0e9c077875d008d006600a84cd0a3e00bc01480170036005426680050a3e0954096848d15fe00641cc8645047a08cc19e80af0c4e0254149870100f2255467a87130146075a00dc015099a147c062802900e9005600e8017002a132428f80d3005213a403b8b57006a052c1908b8b003500d661081b100b2006a00ac037003a132428f801700521234274839916ae00540938103021e002408a8035067a1dc201bc01d0992005c28f8029091a13a45ab8088803b007400b851f01a603145a9803500ed007600b851f003a00dc01c8b52806f005c01b8039806a045201bc01d0a3e190c61081150052029c08d8b811832049a00ec017003a00d4426401d818a005c01480410102147c3218645003a17dc01c8b57098e124c2b683a10b1a03642088079006e084409540398052049c0448c18806b00a428f8aff003a24b43bc8b7f002900ae41a87ff01a233a46c34017806a00ac00b402f8052020c247402b805600bc198832f010d00be015876d0a4e0124062402b80ba) (ReplayFast.packedGroup 4 0x6800101a6000400a8076800300040028003001e04ac0008003000a003c00b80110779001600388c9000a001c6d84005800e21340008003002e004c6448135007a0b74003800500120c6400580c10eba189c0c5811b0e061b9c0a889a9014220d414481ab042208341b28abb0331004e1408007802e004c427801700260064000800700a5004e2f58003002604d40898030800f000c00d8c89000d006e00a89448033000400b8029022e2d3400b802b0012000442681170052030403a875d0976006a003c1350059000600088c9000e000440082bf0c4e1c0c4d489591112005c00c88370042213a00cc0a515d62b94185801e800f000400b802b1191000600b8009003a0004003884d00060ca40e6801904ee0d8c1818dcf02362c8c3ae81350181001e000801d002e00840034001803a00043f586270e121bbc38088f912aa1c0c4d48027004a00bc6458025003a00043f586270e0626a4380895511f21c243778027005e14dc00b80f5109a002c01185010c6e221c41a87eb0c4e1c0c4d489590ffe02943338ae4804b0094013c001003a000c00b85eb0fd6189c38189a9004e04d40898053006303ac0818128804f2d4c009830b0a5d007e5a981ab0a02120c5a7401d802e054c00b801f0286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h113 h120 h122 h123 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4028 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1883,Z2804⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4115,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1263 u91 91),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3390⟩,⟨Z561,(R Z1476 u125 125),Z2329,Z3858⟩,⟨Z761,(R u65 Z1673 65),Z2483,Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4046 u62 62),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1051 u69 69),(R u70 Z1944 70),(R u121 Z2944 121)⟩,⟨⟨Z421,(R Z4134 u45 45),Z421,Z421⟩,(R Z1320 u122 122),Z2198,Z3566⟩,⟨Z613,Z1516,Z2368,Z3897⟩,⟨(R u65 Z826 65),Z1727,Z2639,(R Z3972 u120 120)⟩⟩,⟨⟨⟨Z189,(R Z4079 u29 29),Z189,Z189⟩,Z1105,(R u71 Z1999 71),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z469,(R Z4153 u53 53),Z469,Z469⟩,Z1387,Z2256,Z3632⟩,⟨(R u70 Z667 70),(R u63 (R u27 Z1541 27) 63),(R u63 Z2392 63),Z3918⟩,⟨Z882,Z1763,(R u52 Z2657 52),Z3992⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4096,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1163,(R Z2061 u120 120),Z3328⟩,⟨(R Z524 u91 91),Z1420,Z2272,Z3724⟩,⟨(R u71 Z720 71),Z1615,(R (R Z2456 u44 44) u64 64),Z3934⟩,⟨Z928,Z1803,(R (R Z2748 u113 113) u125 125),(R Z4008 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4034 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z999 u116 116),Z1890,(R u63 Z2814 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4119 u120 120),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1293 u25 25) u58 58),Z2158,Z3433⟩,⟨Z568,(R Z1480 u125 125),(R (R Z2354 u45 45) u62 62),Z3863⟩,⟨Z775,(R u65 Z1684 65),Z2487,Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4052,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1071 6),(R u70 Z1950 70),Z3097⟩,⟨⟨Z442,(R (R Z4138 u45 45) u62 62),Z442,Z442⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2214,Z3574⟩,⟨Z625,Z1520,Z2374,Z3902⟩,⟨(R Z840 u113 113),Z1736,(R (R (R Z2644 u113 113) u116 116) u123 123),(R Z3976 u62 62)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4083 u29 29),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),(R u71 Z2004 71),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z474,(R (R Z4158 u53 53) u120 120),Z474,Z474⟩,Z1391,Z2260,Z3689⟩,⟨(R u70 Z674 70),Z1562,Z2412,(R Z3922 u45 45)⟩,⟨Z892,Z1775,(R u52 Z2661 52),Z3996⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4100 u62 62),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1190,(R u121 Z2096 121),Z3339⟩,⟨Z528,(R Z1424 u91 91),Z2306,Z3758⟩,⟨(R u71 Z727 71),Z1626,Z2464,Z3942⟩,⟨(R Z948 u91 91),Z1829,Z2753,(R Z4012 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1003 u116 116),(R Z1901 u69 69),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z399 65),Z4124,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1301,(R Z2167 u122 122),Z3469⟩,⟨Z575,(R (R Z1505 u29 29) u62 62),Z2359,Z3875⟩,⟨Z784,Z1704,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3964⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4056,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1091 70),(R u7 Z1965 7),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z453,(R Z4143 u120 120),Z453,Z453⟩,(R u27 Z1377 27),(R Z2221 u123 123),Z3602⟩,⟨Z633,Z1526,Z2379,Z3907⟩,⟨Z863,Z1744,(R u52 Z2649 52),Z3982⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4087 u29 29),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),Z2022,Z3309⟩,⟨⟨(R u27 Z484 27),(R (R Z4163 u62 62) u120 120),(R u27 Z484 27),(R u27 Z484 27)⟩,Z1412,Z2264,Z3710⟩,⟨Z682,(R (R Z1585 u91 91) u127 127),Z2421,Z3926⟩,⟨Z898,Z1783,(R u52 Z2665 52),Z4000⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4106,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1210,(R u121 Z2104 121),Z3373⟩,⟨(R Z553 u44 44),Z1457,Z2313,Z3763⟩,⟨Z735,Z1633,Z2469,Z3946⟩,⟨Z954,(R Z1846 u116 116),Z2787,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4042,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,(R u70 Z1935 70),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u65 Z408 65),(R Z4128 u120 120),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1312,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3495⟩,⟨Z579,Z1511,Z2363,Z3884⟩,⟨Z790,Z1721,Z2594,Z3968⟩⟩,⟨⟨⟨Z161,Z4060,Z161,Z161⟩,(R u70 Z1099 70),(R u71 Z1991 71),Z3199⟩,⟨⟨Z460,(R Z4148 u53 53),Z460,Z460⟩,(R u27 Z1381 27),Z2252,Z3616⟩,⟨(R u6 Z651 6),Z1533,Z2387,Z3913⟩,⟨Z875,Z1751,(R u52 Z2653 52),(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4092,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1152 71),Z2038,(R (R Z3315 u120 120) u127 127)⟩,⟨Z504,Z1416,Z2268,Z3718⟩,⟨(R u7 Z695 7),(R Z1609 u64 64),(R Z2433 u127 127),(R Z3930 u53 53)⟩,⟨(R u27 Z913 27),Z1794,Z2730,Z4004⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4110,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1251 121),Z2112,Z3382⟩,⟨Z557,Z1465,(R Z2325 u125 125),Z3825⟩,⟨Z752,Z1637,Z2477,(R Z3952 u29 29)⟩,⟨Z980,(R Z1850 u116 116),(R Z2800 u120 120),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z991,Z1884,(R Z2805 u120 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4116,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R (R Z2143 u44 44) u58 58),Z3412⟩,⟨Z563,(R Z1477 u125 125),Z2340,Z3859⟩,⟨Z768,(R u65 Z1675 65),Z2484,Z3957⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4049 u29 29),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1053 u69 69),(R u70 Z1946 70),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z431,(R (R Z4135 u45 45) u53 53),Z431,Z431⟩,(R Z1321 u122 122),Z2201,Z3569⟩,⟨Z616,Z1517,Z2369,Z3898⟩,⟨(R u65 Z830 65),Z1730,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3973⟩⟩,⟨⟨⟨Z190,(R Z4080 u29 29),Z190,Z190⟩,Z1110,(R u71 Z2000 71),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z471,(R Z4154 u120 120),Z471,Z471⟩,Z1388,Z2257,Z3642⟩,⟨(R u70 Z668 70),(R u63 Z1543 63),(R u63 Z2399 63),Z3919⟩,⟨Z884,Z1769,(R u52 Z2658 52),Z3993⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4097 u53 53),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1172,(R Z2062 u120 120),Z3331⟩,⟨(R Z525 u91 91),Z1421,Z2274,Z3742⟩,⟨(R u71 Z721 71),Z1620,(R (R Z2458 u44 44) u64 64),(R Z3935 u62 62)⟩,⟨Z931,(R Z1821 u44 44),(R Z2750 u125 125),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4035,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1000 u116 116),Z1892,(R u63 Z2815 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4120,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),Z2161,Z3434⟩,⟨Z569,Z1481,Z2356,Z3864⟩,⟨Z777,(R Z1687 u113 113),Z2541,(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4053,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1074 6),(R u70 Z1951 70),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z448,Z4140,Z448,Z448⟩,(R (R u27 Z1347 27) u59 59),(R Z2217 u123 123),Z3575⟩,⟨(R Z627 u69 69),Z1522,Z2376,Z3903⟩,⟨Z845,Z1741,(R (R Z2645 u116 116) u123 123),Z3979⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4084 u29 29),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),Z2005,Z3302⟩,⟨⟨(R u27 Z477 27),(R Z4159 u53 53),(R u27 Z477 27),(R u27 Z477 27)⟩,Z1392,Z2261,Z3696⟩,⟨(R u70 Z676 70),Z1563,Z2413,Z3923⟩,⟨Z894,Z1777,(R u52 Z2662 52),(R Z3997 u45 45)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4102,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1191,(R u121 Z2098 121),Z3341⟩,⟨(R Z550 u44 44),(R Z1425 u91 91),Z2307,Z3759⟩,⟨(R u71 Z729 71),Z1627,Z2465,Z3943⟩,⟨(R Z949 u91 91),Z1830,Z2784,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4039 u45 45),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,Z1905,Z2844⟩,⟨⟨(R u65 Z402 65),Z4125,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1303,(R Z2168 u122 122),Z3471⟩,⟨Z576,Z1508,Z2360,Z3880⟩,⟨Z786,Z1707,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3965⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1093 70),(R u7 Z1976 7),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z454,Z4144,Z454,Z454⟩,(R u27 Z1378 27),(R Z2222 u123 123),Z3613⟩,⟨(R u6 Z644 6),Z1528,Z2380,Z3908⟩,⟨Z868,Z1745,(R u52 Z2650 52),Z3983⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z4088 u29 29) u62 62),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),Z2025,(R (R Z3311 u120 120) u127 127)⟩,⟨⟨(R u27 Z490 27),(R Z4165 u62 62),(R u27 Z490 27),(R u27 Z490 27)⟩,Z1413,Z2265,Z3713⟩,⟨Z686,(R (R Z1586 u91 91) u127 127),(R Z2429 u127 127),Z3927⟩,⟨(R u27 Z903 27),Z1784,(R u52 Z2666 52),Z4001⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4107,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1212 u120 120),(R u121 Z2106 121),Z3375⟩,⟨Z554,Z1459,Z2315,Z3764⟩,⟨Z739,Z1634,Z2471,Z3947⟩,⟨(R u52 Z958 52),Z1847,Z2788,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4043 u53 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,(R u70 Z1938 70),Z2869⟩,⟨⟨(R u65 Z411 65),(R Z4130 u62 62),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1317 u122 122),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3501⟩,⟨Z609,Z1512,Z2365,Z3885⟩,⟨(R u1 Z795 1),Z1722,(R u52 Z2604 52),(R Z3969 u53 53)⟩⟩,⟨⟨⟨Z164,(R Z4061 u62 62),Z164,Z164⟩,(R u70 Z1100 70),(R u71 Z1993 71),Z3200⟩,⟨⟨Z463,(R Z4149 u120 120),Z463,Z463⟩,(R u27 Z1382 27),Z2253,Z3618⟩,⟨(R u6 Z653 6),Z1534,(R u63 Z2388 63),Z3914⟩,⟨Z876,Z1754,(R u52 Z2654 52),Z3989⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4093 u45 45),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1153 71),Z2042,Z3319⟩,⟨Z507,Z1417,Z2269,Z3719⟩,⟨(R u7 Z706 7),(R Z1610 u64 64),(R Z2434 u127 127),(R Z3931 u120 120)⟩,⟨(R u27 Z916 27),Z1795,Z2736,(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4111 u62 62),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 Z1252 121),Z2117,Z3384⟩,⟨Z558,Z1466,(R Z2326 u125 125),Z3829⟩,⟨Z755,Z1639,Z2478,Z3953⟩,⟨Z982,(R Z1851 u116 116),(R Z2801 u120 120),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4030 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,Z994,Z1886,Z2806⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4117,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1291 u25 25) u58 58),Z2147,Z3415⟩,⟨Z564,(R Z1478 u125 125),Z2342,Z3860⟩,⟨Z771,(R u65 Z1679 65),Z2485,Z3958⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4050,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u70 Z1947 70),Z3052⟩,⟨⟨Z437,(R (R Z4136 u45 45) u120 120),Z437,Z437⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2203,Z3570⟩,⟨Z618,Z1518,Z2371,Z3900⟩,⟨(R u65 Z832 65),Z1731,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3974⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z4081 u29 29) u45 45),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1120 7),(R u71 Z2002 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,Z1389,Z2258,Z3652⟩,⟨(R u70 Z670 70),(R u63 Z1544 63),Z2409,Z3920⟩,⟨Z886,Z1773,(R u52 Z2659 52),Z3994⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4098 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1178,(R Z2063 u120 120),Z3333⟩,⟨(R Z526 u91 91),(R Z1422 u91 91),Z2275,Z3749⟩,⟨(R u71 Z723 71),Z1622,(R (R Z2460 u44 44) u64 64),(R Z3936 u62 62)⟩,⟨Z937,Z1826,(R (R Z2751 u113 113) u125 125),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1001 u116 116),Z1895,(R u63 Z2823 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4121 u62 62),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1296,(R Z2164 u122 122),Z3437⟩,⟨Z572,Z1492,Z2357,Z3866⟩,⟨Z778,Z1693,Z2586,(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4054 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1086 70),Z1952,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z450,Z4141,Z450,Z450⟩,Z1375,(R Z2219 u123 123),Z3578⟩,⟨(R Z628 u69 69),Z1523,Z2377,Z3904⟩,⟨Z856,Z1742,(R (R Z2646 u113 113) u123 123),Z3980⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4085 u29 29) u53 53),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),Z2016,Z3303⟩,⟨⟨(R u27 Z480 27),(R (R Z4160 u53 53) u62 62),(R u27 Z480 27),(R u27 Z480 27)⟩,Z1393,Z2262,Z3707⟩,⟨(R u70 Z677 70),(R (R Z1582 u91 91) u127 127),Z2415,Z3924⟩,⟨Z896,Z1778,(R u52 Z2663 52),(R Z3998 u45 45)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4103,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,(R u121 Z2100 121),Z3352⟩,⟨(R Z551 u44 44),(R Z1426 u91 91),Z2309,Z3760⟩,⟨(R u71 Z730 71),Z1628,Z2467,Z3944⟩,⟨(R Z950 u91 91),Z1834,Z2785,Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1035,(R u6 Z1920 6),Z2845⟩,⟨⟨(R u65 Z403 65),Z4126,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1306,(R Z2169 u122 122),Z3472⟩,⟨Z577,Z1509,Z2361,Z3881⟩,⟨Z787,Z1716,(R (R Z2592 u113 113) u122 122),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4058 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1095 70),(R u7 Z1977 7),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z457,(R Z4145 u62 62),Z457,Z457⟩,(R u27 Z1379 27),Z2250,Z3614⟩,⟨(R u6 Z648 6),Z1531,Z2381,(R Z3911 u29 29)⟩,⟨Z872,Z1746,(R u52 Z2651 52),Z3984⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4090,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1148 71),Z2028,(R (R Z3312 u120 120) u127 127)⟩,⟨(R u27 Z493 27),Z1414,Z2266,Z3715⟩,⟨(R u7 Z691 7),Z1587,(R Z2431 u127 127),Z3928⟩,⟨(R u27 Z907 27),Z1786,(R u52 Z2667 52),Z4002⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4108 u53 53),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1213 u120 120),(R u121 Z2107 121),Z3376⟩,⟨Z555,Z1460,Z2320,Z3789⟩,⟨Z746,Z1635,Z2473,Z3948⟩,⟨Z978,(R Z1848 u116 116),Z2796,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4044 u120 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1045,(R u70 Z1940 70),(R u52 Z2878 52)⟩,⟨⟨(R u65 Z412 65),(R Z4132 u45 45),(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1318 u122 122),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3563⟩,⟨Z610,Z1513,Z2366,Z3886⟩,⟨(R u65 Z821 65),Z1724,Z2613,(R Z3970 u53 53)⟩⟩,⟨⟨⟨Z187,(R Z4077 u29 29),Z187,Z187⟩,(R u70 Z1102 70),(R u71 Z1994 71),Z3204⟩,⟨⟨Z466,Z4150,Z466,Z466⟩,(R u27 Z1384 27),Z2254,Z3619⟩,⟨(R u70 Z661 70),(R u27 Z1539 27),Z2389,Z3916⟩,⟨Z878,Z1757,(R u52 Z2655 52),Z3990⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4094,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1155 71),Z2048,Z3320⟩,⟨Z513,Z1418,Z2270,Z3721⟩,⟨(R u71 Z714 71),(R Z1612 u64 64),Z2435,(R Z3932 u120 120)⟩,⟨Z921,Z1798,Z2742,(R Z4006 u53 53)⟩⟩,⟨⟨⟨Z315,Z4113,Z315,Z315⟩,(R u121 Z1260 121),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3385⟩,⟨Z559,Z1468,(R Z2327 u125 125),Z3830⟩,⟨Z758,(R u1 Z1644 1),Z2481,Z3954⟩,⟨Z983,Z1879,(R Z2802 u120 120),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,Z998,Z1889,(R u63 Z2811 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4118 u53 53),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1292 u25 25) u58 58),Z2150,Z3432⟩,⟨Z567,(R Z1479 u125 125),(R (R Z2353 u45 45) u62 62),Z3861⟩,⟨Z772,(R u65 Z1681 65),Z2486,Z3959⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4051,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),(R u70 Z1949 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z440,(R Z4137 u45 45),Z440,Z440⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2207,Z3572⟩,⟨Z622,Z1519,Z2372,Z3901⟩,⟨(R u65 Z835 65),Z1733,(R (R Z2643 u113 113) u116 116),(R Z3975 u62 62)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4082 u29 29),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),(R u71 Z2003 71),(R Z3210 u122 122)⟩,⟨⟨Z473,(R Z4156 u62 62),Z473,Z473⟩,Z1390,Z2259,Z3656⟩,⟨(R u70 Z673 70),(R u63 (R u27 Z1552 27) 63),Z2410,(R Z3921 u45 45)⟩,⟨Z889,Z1774,(R u52 Z2660 52),Z3995⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4099,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1181,(R u121 Z2093 121),Z3337⟩,⟨Z527,(R Z1423 u91 91),Z2304,Z3756⟩,⟨(R u71 Z726 71),Z1623,(R (R Z2461 u44 44) u64 64),Z3940⟩,⟨(R Z945 u91 91),Z1827,(R (R Z2752 u113 113) u125 125),(R Z4011 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1002 u116 116),(R Z1900 u69 69),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z396 65),(R Z4123 u45 45),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1297,(R Z2166 u122 122),Z3439⟩,⟨Z574,Z1493,Z2358,Z3868⟩,⟨Z781,Z1698,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3963⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4055,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1089 70),Z1958,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z451,(R Z4142 u53 53),Z451,Z451⟩,(R u27 Z1376 27),(R Z2220 u123 123),Z3579⟩,⟨(R Z632 u69 69),Z1525,Z2378,Z3906⟩,⟨Z860,Z1743,(R u52 Z2648 52),Z3981⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z4086 u29 29) u120 120),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),Z2019,Z3306⟩,⟨⟨Z481,(R Z4162 u120 120),Z481,Z481⟩,Z1394,Z2263,Z3708⟩,⟨(R u70 Z679 70),(R (R Z1583 u91 91) u127 127),Z2419,Z3925⟩,⟨Z897,Z1780,(R u52 Z2664 52),Z3999⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4104 u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1200,(R u121 Z2102 121),Z3372⟩,⟨(R Z552 u44 44),Z1456,Z2311,Z3762⟩,⟨(R u71 Z732 71),Z1629,Z2468,Z3945⟩,⟨Z951,Z1836,Z2786,(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z1037,(R u6 Z1923 6),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u65 Z405 65),(R Z4127 u53 53),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1307,Z2170,Z3473⟩,⟨Z578,Z1510,Z2362,Z3883⟩,⟨Z789,Z1720,(R (R Z2593 u116 116) u122 122),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4059 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1097 70),(R u71 Z1988 71),Z3198⟩,⟨⟨Z459,Z4147,Z459,Z459⟩,(R u27 Z1380 27),Z2251,Z3615⟩,⟨(R u6 Z650 6),Z1532,Z2382,(R Z3912 u29 29)⟩,⟨Z873,Z1748,(R u52 Z2652 52),(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4091,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1150 71),Z2034,(R (R Z3314 u120 120) u127 127)⟩,⟨Z501,Z1415,Z2267,Z3716⟩,⟨(R u7 Z694 7),Z1601,(R Z2432 u127 127),(R Z3929 u53 53)⟩,⟨(R u27 Z909 27),Z1789,Z2729,Z4003⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4109 u120 120),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1249 121),(R u121 Z2109 121),Z3380⟩,⟨Z556,Z1462,(R Z2323 u125 125),Z3823⟩,⟨Z749,Z1636,Z2475,(R Z3951 u29 29)⟩,⟨Z979,(R Z1849 u116 116),Z2797,(R Z4023 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4045,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1048,(R u70 Z1941 70),(R Z2883 u64 64)⟩,⟨⟨Z417,(R Z4133 u45 45),Z417,Z417⟩,(R Z1319 u122 122),(R (R Z2195 u44 44) u59 59),Z3564⟩,⟨Z612,Z1514,Z2367,Z3896⟩,⟨(R u65 Z824 65),Z1725,(R (R Z2620 u49 49) u59 59),(R Z3971 u120 120)⟩⟩,⟨⟨⟨Z188,(R Z4078 u29 29),Z188,Z188⟩,(R u70 Z1103 70),(R u71 Z1997 71),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z468,(R Z4151 u62 62),Z468,Z468⟩,(R u27 Z1385 27),Z2255,Z3620⟩,⟨(R u70 Z664 70),(R u27 Z1540 27),(R u63 Z2390 63),Z3917⟩,⟨Z880,Z1760,(R u52 Z2656 52),Z3991⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4095,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1156 71),(R Z2060 u120 120),Z3321⟩,⟨(R Z521 u91 91),Z1419,Z2271,Z3722⟩,⟨(R u71 Z717 71),(R Z1613 u64 64),Z2450,Z3933⟩,⟨Z925,Z1799,(R (R Z2747 u113 113) u125 125),(R Z4007 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4114 u45 45),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1261 121),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3386⟩,⟨Z560,Z1471,(R Z2328 u125 125),Z3854⟩,⟨Z760,(R u65 Z1670 65),Z2482,Z3955⟩,⟨Z985,Z1880,(R Z2803 u120 120),(R Z4027 u53 53)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
