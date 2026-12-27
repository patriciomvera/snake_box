import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2462629 : Store4 := (node (node (node (node (node (lf 286739) (lf 846777897163571364) (lf 68725718605909) (lf 3359035)) (node (lf 3825410069) (lf 8389107757) (lf 6913040483) (lf 123155503644696)) (node (lf 14966579355) (lf 1026937276964839618) (lf 1135037413527748780) (lf 138553766936676)) (node (lf 12550791339) (lf 15101206733) (lf 140754603065566) (lf 12550791339))) (node (node (lf 1695919) (lf 828762948696850582) (lf 139103053766861) (lf 3490139)) (node (lf 10404368998033204142098) (lf 1564735) (lf 127558718357668) (lf 2080894)) (node (lf 1335331) (lf 114362498449544) (lf 1144045712428351662) (lf 1335331)) (node (lf 15906218149) (lf 1744981) (lf 3227907) (lf 15906218149))) (node (node (lf 7748434236364146507923) (lf 136901614297241) (lf 8523620447) (lf 3457393)) (node (lf 1946378261) (lf 140200551866527) (lf 7047274597) (lf 126456051843126)) (node (lf 55528894341157) (lf 981897982156300482) (lf 17181909176) (lf 55528894341157)) (node (lf 16040583343) (lf 794709) (lf 3244303) (lf 16040583343))) (node (node (lf 810733705035423890) (lf 105015911211163) (lf 1144037465621381278) (lf 3391869)) (node (lf 8117414157133615939732) (lf 14161584323) (lf 15839346858) (lf 136353669906516)) (node (lf 100617059360931) (lf 6375989319) (lf 141304224522429) (lf 100617059360931)) (node (lf 12550856883) (lf 121510733439179) (lf 3309861) (lf 12550856883)))) (node (node (node (lf 1597603) (lf 846777897163456660) (lf 68725987057741) (lf 3375425)) (node (lf 101715631349911) (lf 103916399665325) (lf 6913024035) (lf 138548666662936)) (node (lf 8191210140627843104918) (lf 13893165251) (lf 7449927727) (lf 139653412798566)) (node (lf 3020251173) (lf 6107603027) (lf 141304359002361) (lf 3020251173))) (node (node (lf 1812111379) (lf 3825655861) (lf 123709890928797) (lf 3375461)) (node (lf 102814874558611) (lf 8523341879) (lf 13208364209916567371846) (lf 119858847760436)) (node (lf 2886000675) (lf 1663051) (lf 1007715) (lf 2886000675)) (node (lf 3288719403) (lf 121510330785941) (lf 3449251) (lf 3288719403))) (node (node (lf 46732801187861) (lf 136351858475160) (lf 8523604047) (lf 3424627)) (node (lf 6241361941) (lf 1144019321196298414) (lf 136904835916005) (lf 116560715481146)) (node (lf 125905692565667) (lf 14027432139) (lf 8389615675) (lf 125905692565667)) (node (lf 1466419) (lf 794649) (lf 3227925) (lf 1466419))) (node (node (lf 3691192343) (lf 855787295844155546) (lf 6510338081) (lf 3539325)) (node (lf 6375612447) (lf 945866985711370435) (lf 7315693613) (lf 125358956118106)) (node (lf 100067236438178) (lf 16040730831) (lf 139104060407996) (lf 100067236438178)) (node (lf 12550824083) (lf 122610245066907) (lf 3162411) (lf 12550824083)))) (node (node (node (lf 1417373) (lf 11437233557518980268054) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 720660063086346376) (lf 139100906021021) (lf 13134568226422340206628) (lf 1523770)) (node (lf 6509830169) (lf 14027382981) (lf 69826438291503) (lf 6509830169)) (node (lf 7315267629) (lf 6107586627) (lf 141304291885304) (lf 7315267629))) (node (node (lf 10403094675) (lf 8120639543) (lf 139103053717661) (lf 3359079)) (node (lf 120407194820755) (lf 69823216705583) (lf 131407277777063) (lf 136351522422836)) (node (lf 11476967587) (lf 120410416455883) (lf 1666398938913718322) (lf 11476967587)) (node (lf 4228243499) (lf 120960574963860) (lf 3178765) (lf 4228243499))) (node (node (lf 117108257235091) (lf 94905178124558541550665754) (lf 123710025195679) (lf 3408249)) (node (lf 12684861595) (lf 1441185969646010416) (lf 136355080093924) (lf 126456320278586)) (node (lf 125355869642914) (lf 14027432133) (lf 2072701) (lf 125355869642914)) (node (lf 3557187603) (lf 1794139) (lf 3195163) (lf 3557187603))) (node (node (lf 100615582834835) (lf 4094124085) (lf 141302345474257) (lf 3441023)) (node (lf 6375596055) (lf 15369543875) (lf 68726792429613) (lf 139652607492186)) (node (lf 1400875) (lf 14966972615) (lf 1720444884832075838) (lf 1400875)) (node (lf 11363446580124630417428) (lf 999920078253867162) (lf 3309867) (lf 11363446580124630417428)))) (node (node (node (lf 385055) (lf 105015777091751) (lf 123709890977949) (lf 3424597)) (node (lf 1269787) (lf 1135011022429913260) (lf 128108474179749) (lf 1867876)) (node (lf 123705863938201) (lf 14027366537) (lf 17114718415) (lf 123705863938201)) (node (lf 11611234469) (lf 14295916691) (lf 3162371) (lf 11611234469))) (node (node (lf 12013723795) (lf 66524279119897) (lf 9298167940976408625308) (lf 3285391)) (node (lf 981871590655615122) (lf 105015911309487) (lf 130857454854310) (lf 116560447045686)) (node (lf 12013887651) (lf 14698520779) (lf 206716307046456) (lf 12013887651)) (node (lf 12819226795) (lf 680007) (lf 3293453) (lf 12819226795))) (node (node (lf 99516339658901) (lf 103916399648923) (lf 140202699612319) (lf 3539321)) (node (lf 14832378013) (lf 5570601027) (lf 16040681643) (lf 119860995244116)) (node (lf 56628540137507) (lf 15906611405) (lf 14020088513050138345532) (lf 56628540137507)) (node (lf 12282405043) (lf 104576584825608357357961242) (lf 3277089) (lf 12282405043))) (node (node (lf 100066162573463) (lf 68723570860077) (lf 1153045214564941984) (lf 98966247473176)) (node (lf 12819112095) (lf 14295867589) (lf 16980484301) (lf 138553498501216)) (node (lf 11611234467) (lf 1712209) (lf 141304358887647) (lf 11611234467)) (node (lf 103916265447589) (lf 1810525) (lf 3359031) (lf 103916265447589))))) (node (node (node (node (lf 141841429446674) (lf 846777897163571348) (lf 68725718605901) (lf 3391803)) (node (lf 88520954929301) (lf 8389107741) (lf 6778806339) (lf 125354526933016)) (node (lf 12819095703) (lf 1630279) (lf 1957999) (lf 139653278580836)) (node (lf 12550758563) (lf 123159329751244) (lf 140754603065534) (lf 12550758563))) (node (node (lf 13825851550) (lf 855785096552431766) (lf 139103053766813) (lf 3277149)) (node (lf 87421711769747) (lf 4228341815) (lf 129757741613220) (lf 100067638165556)) (node (lf 2617548835) (lf 127556637982856) (lf 7449976881) (lf 2617548835)) (node (lf 15906349229) (lf 51132995624981) (lf 3260675) (lf 15906349229))) (node (node (lf 1220629) (lf 136901614280857) (lf 8523604059) (lf 3482023)) (node (lf 4093878299) (lf 140200551833775) (lf 66527500755045) (lf 136351656640566)) (node (lf 1315079681447600162) (lf 1679437) (lf 16712007864) (lf 1315079681447600162)) (node (lf 401455) (lf 991317) (lf 3260687) (lf 401455))) (node (node (lf 954848893111279762) (lf 102816351084699) (lf 1843297) (lf 3416479)) (node (lf 1302559) (lf 13624729795) (lf 15973564586) (lf 138552693194836)) (node (lf 127005338427555) (lf 7449862223) (lf 140754468831452) (lf 127005338427555)) (node (lf 12282388643) (lf 121510733439131) (lf 3162407) (lf 12282388643)))) (node (node (node (lf 13020446866) (lf 1499191) (lf 68725987057693) (lf 3408193)) (node (lf 88520954912905) (lf 103916399665309) (lf 1876069) (lf 139648178307096)) (node (lf 1318945) (lf 15503777987) (lf 8523735119) (lf 138555109113976)) (node (lf 7315234859) (lf 745555) (lf 141304359002337) (lf 7315234859))) (node (node (lf 1812127763) (lf 31339772813337) (lf 139103322218701) (lf 3391845)) (node (lf 120407060603027) (lf 8523341871) (lf 13208364209916567371814) (lf 123157382692916)) (node (lf 3422871587) (lf 50033081294923) (lf 1007667) (lf 3422871587)) (node (lf 3288719399) (lf 117112149942421) (lf 3482023) (lf 3288719399))) (node (node (lf 10182836931263069331474) (lf 136351858458776) (lf 8523603999) (lf 3539315)) (node (lf 6241624093) (lf 1144019321196298398) (lf 15638257893) (lf 119859250413626)) (node (lf 125906229436579) (lf 13758980293) (lf 8523833435) (lf 125906229436579)) (node (lf 3691421747) (lf 991257) (lf 3277077) (lf 3691421747))) (node (node (lf 3691175955) (lf 846779546229620890) (lf 6510321697) (lf 3359103)) (node (lf 2080595991) (lf 1613893) (lf 8389501005) (lf 126458467762266)) (node (lf 126455515504802) (lf 13893198023) (lf 2089087) (lf 126455515504802)) (node (lf 1482805) (lf 122610245001371) (lf 3195179) (lf 1482805)))) (node (node (node (lf 1679517) (lf 11437260579116744491030) (lf 123709890978005) (lf 3391811)) (node (lf 828746454143238280) (lf 139100905971885) (lf 13134568226422339960868) (lf 1736788)) (node (lf 10625756950164884652056) (lf 15637995717) (lf 17114718439) (lf 10625756950164884652056)) (node (lf 4094009381) (lf 6107586579) (lf 141304291885280) (lf 4094009381))) (node (node (lf 12013707411) (lf 66524279136281) (lf 8265136760400524181660) (lf 3408231)) (node (lf 120409073901723) (lf 69823216705567) (lf 128108608413863) (lf 138550545711156)) (node (lf 12013838499) (lf 13893214411) (lf 1728691) (lf 12013838499)) (node (lf 4228243495) (lf 117112082825364) (lf 3195149) (lf 4228243495))) (node (node (lf 99516339626131) (lf 94905178115550791936065562) (lf 140202833862863) (lf 3424633)) (node (lf 14832345243) (lf 1441185969646010400) (lf 16040960203) (lf 136351925076026)) (node (lf 125356406513826) (lf 15906513101) (lf 1711436586065690716) (lf 125356406513826)) (node (lf 3959873587) (lf 52233044189211) (lf 3244315) (lf 3959873587))) (node (node (lf 100615985504407) (lf 8389107771) (lf 141302345375905) (lf 3506559)) (node (lf 6375858207) (lf 117111747289283) (lf 16980484325) (lf 125359358771296)) (node (lf 1342097980676988962) (lf 16040714439) (lf 1720444884831944766) (lf 1342097980676988962)) (node (lf 11363464594523139899412) (lf 999920078253801626) (lf 3375413) (lf 11363464594523139899412)))) (node (node (node (lf 148439304618014) (lf 105015642742935) (lf 121510733455565) (lf 3424599)) (node (lf 50031738724379) (lf 1135011022429913244) (lf 130307497435301) (lf 1884262)) (node (lf 88521290514584) (lf 15637979273) (lf 17114718383) (lf 88521290514584)) (node (lf 12684992683) (lf 14698569923) (lf 3187075) (lf 12684992683))) (node (node (lf 14161207443) (lf 8120639513) (lf 1826911) (lf 3375473)) (node (lf 981886983818403986) (lf 105015911309471) (lf 127558852591782) (lf 119858981978166)) (node (lf 801734203301724323) (lf 13893198019) (lf 141303956185273) (lf 801734203301724323)) (node (lf 16040452267) (lf 778311) (lf 3326221) (lf 16040452267))) (node (node (lf 117108525703317) (lf 103916399583387) (lf 1144037465621479630) (lf 3187075)) (node (lf 12684861589) (lf 97322144410151951708749891) (lf 15973843146) (lf 123159530176596)) (node (lf 56628540203047) (lf 8707854109071898132676) (lf 1711436585126035516) (lf 56628540203047)) (node (lf 12550840499) (lf 104576584825608357357895706) (lf 3293473) (lf 12550840499))) (node (node (lf 100066162565266) (lf 68723570860061) (lf 9445746397716005126304) (lf 102264782405656)) (node (lf 14966595743) (lf 15369609413) (lf 16980484269) (lf 139653010145376)) (node (lf 12550774955) (lf 6510223437) (lf 141304358887615) (lf 12550774955)) (node (lf 103916265447573) (lf 53332555817045) (lf 3408183) (lf 103916265447573))))) (node (node (node (node (lf 1335443) (lf 828761849185206420) (lf 68725718605853) (lf 3522875)) (node (lf 84122774184073) (lf 68723570810925) (lf 6778806307) (lf 126454038577176)) (node (lf 14966579351) (lf 6912794691) (lf 8523735143) (lf 136354877866086)) (node (lf 837765199746654370) (lf 1728595) (lf 140754602934462) (lf 837765199746654370))) (node (node (lf 1204243) (lf 855784546461073558) (lf 123709890928845) (lf 3318163)) (node (lf 102815008792731) (lf 4228341791) (lf 1892455) (lf 102266661453876)) (node (lf 2885984291) (lf 127557309087880) (lf 1657385143260479568) (lf 2885984291)) (node (lf 8707709976289488486564) (lf 12544200348022960848916) (lf 3285391) (lf 8707709976289488486564))) (node (node (lf 46732801122323) (lf 101717040857240) (lf 69825364451407) (lf 3359091)) (node (lf 6241361947) (lf 140200551833759) (lf 8121032807) (lf 138550679928886)) (node (lf 1315106069726666786) (lf 6241755205) (lf 8523849851) (lf 1315106069726666786)) (node (lf 401453) (lf 696345) (lf 3293455) (lf 401453))) (node (node (lf 954862087250813074) (lf 855787295844221098) (lf 6510338141) (lf 3441021)) (node (lf 2214846491) (lf 14161600707) (lf 1941613) (lf 139652204838996)) (node (lf 127005875298467) (lf 14027448519) (lf 140754468831420) (lf 127005875298467)) (node (lf 12282388627) (lf 121510733373595) (lf 3227943) (lf 12282388627)))) (node (node (node (lf 1245321) (lf 11437260579666835947558) (lf 68725718556749) (lf 3440961)) (node (lf 101715631349909) (lf 139100906021045) (lf 59930162520101) (lf 1474612)) (node (lf 6509830175) (lf 15503843527) (lf 8523735087) (lf 139654620758136)) (node (lf 3288703013) (lf 680003) (lf 141304358969569) (lf 3288703013))) (node (node (lf 5570256915) (lf 66524279136309) (lf 139103322218653) (lf 3424613)) (node (lf 120409073885339) (lf 8523341855) (lf 13208337187768711561254) (lf 125356405981236)) (node (lf 6644129827) (lf 1486230763086635074) (lf 811091) (lf 6644129827)) (node (lf 7449485359) (lf 121510330671253) (lf 3547567) (lf 7449485359))) (node (node (lf 10182981046451145187346) (lf 1531963) (lf 123710025195727) (lf 3252619)) (node (lf 10805813403) (lf 1144019321196232862) (lf 16712016103) (lf 123157785346106)) (node (lf 125906229502117) (lf 14832738507) (lf 8523833403) (lf 125906229502117)) (node (lf 3959857203) (lf 6510256153) (lf 3277079) (lf 3959857203))) (node (node (lf 10256632915856673923090) (lf 855786745484361882) (lf 141302345490653) (lf 3383707)) (node (lf 4228112411) (lf 55531042086981) (lf 8389500973) (lf 136354072559706)) (node (lf 126456052375714) (lf 14966972619) (lf 69826438225983) (lf 126456052375714)) (node (lf 11363464596172608782372) (lf 120410684874907) (lf 3244331) (lf 11363464596172608782372)))) (node (node (node (lf 1679533) (lf 105015777091763) (lf 123709890977997) (lf 3195211)) (node (lf 828750302635278472) (lf 139100905971869) (lf 130307766132933) (lf 1785946)) (node (lf 123705863954589) (lf 13356277897) (lf 16040911055) (lf 123705863954589)) (node (lf 7315234853) (lf 14698586323) (lf 141304291852512) (lf 7315234853))) (node (node (lf 14161191059) (lf 3825639449) (lf 9298167940976811278492) (lf 3424615)) (node (lf 120409073868947) (lf 69823216672815) (lf 131407143297191) (lf 139650057355316)) (node (lf 11476983971) (lf 120410282221763) (lf 1720498) (lf 11476983971)) (node (lf 7449600047) (lf 990909030104334484) (lf 3244301) (lf 7449600047))) (node (node (lf 117108525670547) (lf 105016045559987) (lf 140202833862815) (lf 3449251)) (node (lf 10805813397) (lf 1441184869865881632) (lf 16040960171) (lf 138550948364346)) (node (lf 125356406571173) (lf 14832738501) (lf 1711436586065690684) (lf 125356406571173)) (node (lf 3959840803) (lf 51133398278171) (lf 3277083) (lf 3959840803))) (node (node (lf 86871620378770) (lf 33539064504349) (lf 1153045214564942032) (lf 3539327)) (node (lf 10805829787) (lf 125907840311491) (lf 15906676941) (lf 126458870415456)) (node (lf 11745468587) (lf 16040845519) (lf 1720444884026638398) (lf 11745468587)) (node (lf 11363464596172608667668) (lf 990912328639266970) (lf 3391797) (lf 11363464596172608667668)))) (node (node (node (lf 1433759) (lf 855785096552530086) (lf 139103053766869) (lf 3359067)) (node (lf 50031738740763) (lf 1135011022429847708) (lf 129757943210180) (lf 2031736)) (node (lf 123156108132508) (lf 15638077577) (lf 140203773452495) (lf 123156108132508)) (node (lf 15906218155) (lf 14698569875) (lf 3195139) (lf 15906218155))) (node (node (lf 12013756563) (lf 101717107974297) (lf 6510338139) (lf 3408241)) (node (lf 1286173) (lf 140200551866551) (lf 130857387475110) (lf 123157516910646)) (node (lf 1351717) (lf 14698537163) (lf 17181909224) (lf 1351717)) (node (lf 12819226791) (lf 778263) (lf 3162383) (lf 12819226791))) (node (node (lf 117110136316053) (lf 105015911276715) (lf 1008928926708908190) (lf 3219847)) (node (lf 14832345237) (lf 13356277955) (lf 15973843114) (lf 125358553464916)) (node (lf 1324087980348203042) (lf 6376005711) (lf 141304224653533) (lf 1324087980348203042)) (node (lf 12148170915) (lf 104576584825607806998102042) (lf 3178789) (lf 12148170915))) (node (node (lf 1253401) (lf 4094074925) (lf 1153045214564843680) (lf 116558433779736)) (node (lf 10671579287) (lf 15369674949) (lf 139104127590605) (lf 126459138850916)) (node (lf 102816082649251) (lf 1513262256791076940) (lf 141304358756543) (lf 102816082649251)) (node (lf 101716973625493) (lf 68725987057755) (lf 3424567) (lf 101716973625493))))) (node (node (node (node (lf 1597587) (lf 846776247694688404) (lf 68725987057749) (lf 3350935)) (node (lf 101715094462613) (lf 68723570810909) (lf 6913024067) (lf 136349643374616)) (node (lf 14966841503) (lf 6912860231) (lf 7449927759) (lf 138553901154406)) (node (lf 1417261) (lf 696403) (lf 140203706269886) (lf 1417261))) (node (node (lf 1543675923) (lf 1515577) (lf 139103322218709) (lf 3514795)) (node (lf 120407194837147) (lf 8523341883) (lf 61029808365607) (lf 116560312827956)) (node (lf 6644080675) (lf 127557309071496) (lf 1657385143260479536) (lf 6644080675)) (node (lf 1433647) (lf 121510330785989) (lf 3293443) (lf 1433647))) (node (node (lf 46732801155093) (lf 136351858475188) (lf 69825364451359) (lf 3391859)) (node (lf 6241394717) (lf 860289795624386718) (lf 8121032805) (lf 139650191573046)) (node (lf 99517413499043) (lf 7315628109) (lf 8389615707) (lf 99517413499043)) (node (lf 1450158) (lf 991329) (lf 3178773) (lf 1450158))) (node (node (lf 954862087519248530) (lf 855787295844221082) (lf 53332690051153) (lf 3473789)) (node (lf 4228128799) (lf 14161633475) (lf 8389501029) (lf 123159932829786)) (node (lf 127005875364007) (lf 14966989007) (lf 140754468700348) (lf 127005875364007)) (node (lf 12550824099) (lf 122610245066955) (lf 3309863) (lf 12550824099)))) (node (node (node (lf 147339658756124) (lf 11437260579666835947542) (lf 68725718556701) (lf 3522881)) (node (lf 101715094446217) (lf 139100906021037) (lf 13134568226422340206660) (lf 1490998)) (node (lf 6509830173) (lf 126457663250626) (lf 69826438291535) (lf 139654889193596)) (node (lf 4094042157) (lf 679955) (lf 141304224751841) (lf 4094042157))) (node (node (lf 10134659219) (lf 3825655833) (lf 139103053717709) (lf 3457381)) (node (lf 102815008776339) (lf 69823216705591) (lf 13208364209916567142438) (lf 126455917625396)) (node (lf 11208532131) (lf 113813212455107) (lf 811059) (lf 11208532131)) (node (lf 3154468903) (lf 120960574963908) (lf 3383707) (lf 3154468903))) (node (node (lf 99516071190675) (lf 94905178124558541550665770) (lf 140202833862875) (lf 3375481)) (node (lf 10537361557) (lf 1144019320927797406) (lf 16712016101) (lf 125356808634426)) (node (lf 98967590576290) (lf 15906480331) (lf 8255135803) (lf 98967590576290)) (node (lf 3557187619) (lf 8120967193) (lf 3162395) (lf 3557187619))) (node (node (lf 87421443301523) (lf 1548349) (lf 141302345490593) (lf 3408255)) (node (lf 6375596059) (lf 14295802051) (lf 68726792429645) (lf 138553095848026)) (node (lf 126456052433063) (lf 16040714443) (lf 1720444884832075870) (lf 126456052433063)) (node (lf 11363464596172608782356) (lf 999920078253867210) (lf 3260715) (lf 11363464596172608782356)))) (node (node (node (lf 13691617436) (lf 101717107957927) (lf 139103322218715) (lf 3342673)) (node (lf 828750302635262088) (lf 851282596235411612) (lf 130307766132901) (lf 1835104)) (node (lf 123705863954585) (lf 15638077637) (lf 16040911023) (lf 123705863954585)) (node (lf 7315365933) (lf 14295916739) (lf 141304157634784) (lf 7315365933))) (node (node (lf 10403111059) (lf 8120639541) (lf 9298154428528259072156) (lf 3457383)) (node (lf 837756402579759250) (lf 69823216672799) (lf 130857454854342) (lf 102266795671606)) (node (lf 12013854883) (lf 13758980291) (lf 2039929) (lf 12013854883)) (node (lf 11745452199) (lf 120960574849172) (lf 3260685) (lf 11745452199))) (node (node (lf 117110136283283) (lf 105016045559963) (lf 140202699612367) (lf 3473785)) (node (lf 12684894365) (lf 1597507) (lf 15906463915) (lf 139650460008506)) (node (lf 1368103) (lf 15906480325) (lf 1711436586065559612) (lf 1368103)) (node (lf 3959840787) (lf 104576584825608357357961290) (lf 3178785) (lf 3959840787))) (node (node (lf 100065759912082) (lf 68723570860085) (lf 1013431976714698912) (lf 1245208)) (node (lf 10805829783) (lf 125908377182403) (lf 15906676909) (lf 136354475212896)) (node (lf 102815948431523) (lf 8781650092566125297862) (lf 14093884496544365527102) (lf 102815948431523)) (node (lf 101716973740181) (lf 999919527894007962) (lf 3424565) (lf 101716973740181)))) (node (node (node (lf 1695903) (lf 855785096552530070) (lf 121510733455517) (lf 3391835)) (node (lf 50031738707987) (lf 1135011022027194524) (lf 129757943210148) (lf 2064508)) (node (lf 123156108132504) (lf 127557309087940) (lf 140203773452463) (lf 123156108132504)) (node (lf 12684992677) (lf 981901281160872082) (lf 3219847) (lf 12684992677))) (node (node (lf 14161240211) (lf 136901614297269) (lf 69825498701915) (lf 3441009)) (node (lf 2214830107) (lf 140200551866543) (lf 1908841) (lf 125356540198966)) (node (lf 55528894275619) (lf 14698504387) (lf 140754200363192) (lf 55528894275619)) (node (lf 16040452263) (lf 1540282755110715414) (lf 3211535) (lf 16040452263))) (node (node (lf 117110136348821) (lf 105015911276699) (lf 1144037465621479582) (lf 3375485)) (node (lf 14832607389) (lf 13624713411) (lf 130857723052202) (lf 126458065109076)) (node (lf 1324114368627269666) (lf 7449747535) (lf 141304224653501) (lf 1324114368627269666)) (node (lf 12148170899) (lf 122610379350219) (lf 3227941) (lf 12148170899))) (node (node (lf 2214797333) (lf 8389107765) (lf 1153045214430625952) (lf 119856968712216)) (node (lf 12819095707) (lf 125908377247941) (lf 139104127590573) (lf 136354743648356)) (node (lf 11745452195) (lf 15101206735) (lf 140203773386943) (lf 11745452195)) (node (lf 103915996881045) (lf 53332555816989) (lf 3522871) (lf 103915996881045))))))
set_option maxRecDepth 524288 in
private def p2462629 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e42d345a38c72168a2d0c64d0b41177e32685de8b9319342e446158cba18522f5c65d0bd517a632d85e88bc7196c2f145c38caa170a30ec6630c8d0b6e33182da8c27198c30f46038cc6180a2ddc66d0b751846336861c8c0b184430245c58c4e1882298c64b0a61170e32485308b77191429842db8c260b6a00dc5c5003516de2e1801a801f16ec00745b58b6a003a2d3c5b7001d000e2d380028b47168c00145a18b42000a3e5c4c10f950d7e240835e90c7078c43147b583b61ed239dc54d0e7522762a28736913715142b845998902121c2448003028a166432d85dc9133044411a82d2912f005414f4895867a0fba449c33d09c1224619e851509b5223e19e8376845708ac3b945f78caa17da446c4430db1222e27a84db06961272444c73f0ac9221e0bd82648b7b16f400d48858666136a205c40b050e155a441c0c903dd16e600786250b7122061fe86d890d321a4292487f8a8a15522cec59d000521f609b813504c921ee2a383fd0aa5198633186610aa921e60ac8489095521de0bd826890eb060c132487383b60992438c3cb0cf921be2a284e70aa921b61c586d890d7149c434c5550c7b1e9c31e486784da0994068875690cb074c157825090c705941124861872a10742b387f110bf0fbc0d180d10f06005a165c30d09750b26165801d059121762258572900b078429a826504d60aec402485b8bde07b242cc431085e005a42bc42b085a005a42ac2050402036c03146478c8e14c2429c1cd03961ada2dec65b0b790d7e254835f091d21462cb85808b9b105c388406d803601b42e186390b99213e0e681ec909b16242c047ff8a8a1ffa425c5450aa52126260848e908f07f425046198caa1862422c5130b0118b632a862c90870aa4420c1cb0fea08a442047cb8a8a139c3e586310aa5210633285fd041d17fe30885fe907f00f405b483d8f3a15ba41dc4cd0a7920e60f08534906f13342a148358f5e1ea429c483385420872418c4c90971190e1d485348c83190c320482f83b614d2416c1df0a6920ae1538570873f0014004839e8b83170400d48298a660cfc3a2826307ed209e2a482770aad20961cb853490470e5429a47af8a921eba410c2bd0b05194e39484e70ca518c6318865e903f148426d481d83b6099a40dc05d012d20663ef8556902f154c3ef856e902b194c29c4813839607b2408c057040d203e123805d04912036272848e90170aa43ee820d0ce217f632a85fc901319c431ac6550c69201e0ec8534900b00fc05c4803873a02da3c0c781092120060b284bc8c1f105c2b345ad8b5a183a3ffc4410add1ff603487fb83a6083a397c72f0c591fe603482a3041d167632e859c8e931d2400d47f78396083a3a3c27105a51cc611b81cd04e207b22d8c5b1001d194e39886528b37166c3a347f584fe155a3f9c04703dd0a6e16f834b06010a6614d801105311fc61ca83f08fdf058c25c47ed8f060d023f5c35506011d8e21187628fd30c3425b47e780b610a41db47e58cae14e23f1c2fd076d1f862a987df8f36197a3eec2a90ae5186e32a861a8fb7090c2a046298486150a1afc6310c510d761ae835e8fb309dc12847d7847e150a3eac28d0ad11f4e05a826c8fa3143c2b747cf85fa12723e6c72f0bed1f2e282848109511f262408505098212aa3e3c4410ae51f1628e85808f8706f401147c1847e15021afc35f0add17d633185f48f7b1ef42b7462b8cc618aa3cfc72b0a0a1e7a3dfc2f9075d17e62fc866d0c1116a62d486528f7b1e7439545cf8cb6173a3ddc57306c615c22e8c65d0ba11ee627384c10f211ede19f83f48f6b0a3413347b385fe005a3d8c1d9047e087a3d7c2730aad1eb617983ae8cd713fc00b45af8be616bc335856e8f57155c3d4c6510f4f198c33047a3872a1e8a3d2c33f07ed1e8e20983f08f4316bc33585708f3f15c43cec64f0f3719b433545a58b4a02823ccc3fd0aad1e5e2cd85e902e5179632685e48c0316bc300477f899214f22dfc4f30ac9167e00d85bf0b3e17ac0b945ef8efe17d22d2c5d50b4a17bc0b9479583b208fc1104793839a09dc0f646318cda18c23c8c48109211e3e06f8435069a0d64270478d8b1a15023c1c34d0f051e2e1b987848f13147c1b980228f0f060c27147858382008a3c1c34f0ac50966299825907e11e06315877f8cc6194231bc6430c6d1df609e84a28ef700e429a4779873214d23bbc0df04cd1dd6133810707e118be05a83f08b5716ac317477380d2083a3b8c2630a691dbe22c876d88ae008a3b5c14f09451da61fa8767873a1d961cd800a8ec7108400b476185221cfa3afc2910ebb0a3c00b475b83ce1d660f4800a8eaf137427181a3069e005a3aac73f09b91d4e056873e8ea316242c2474f8672005a3a6c51b0e97146401147498b7e16ce007859f0b651d1e2cc80028e8b0cfc27047438006003c2cc865b0b611d0633685f88e7f13ec27c80168e7b0cf422b83ee8e770abc2b8473989ce1cde13f85548e6b000c00d859d0cba16fa399c5bf00351cc62a9872f8b521992396c2df09b51cae26285388e53131c29c472785ee0eca392c2fd09411c8e02e83b28e431314357471f84621a3a38ec4c50dbd1c6e17e83ae8e3308c411b86a28e2f1c5437f84c10e091c5626384c50df91c4e1e386f28e231c441e183c70db51c4637083c10ded) (ReplayFast.packedGroup 6 0x139c20885a70b720f542e585e10b8604b40a2879303e6020408549658d2609dc2a681cd08c625a42b9843b12ca197c30082510132110c3d1869492cb09dc2a6855507a6139c4b2869492d309dc0e686710cde17dc3d38603104e15544ad824f04a213ac27380c50b4e16e420885cb0bc20f542e1812d028a07b40f982390215259e263869892cb254c34c4127824e05124b1c3c30d251e863d0865e920b09dc2a681cd0f4e180c413855512b60f4c12884eb0c0b031420843d3888e111413b854d039a209c4ad83d30806101412885b30c0a1ccc33a895e91cb139c29247f3827a0bf425145d78806101447245998cbe18441eb41898c0a19a2085c09f0136013203fc1af00fe1a7c085843b0b1e09342ed84430d29044e11a87f28217163c4828271054e15340e685730cde180c128824f0cea16b433885f70b1e118c0f7884f05a60b4402180c1005204940c4810b01ca070c4b08693070e011c2e186770226166447085d70d1e178c0af880a92c3163c21383b708fe0c5c29e4957870e1a4a2edc41708f2158c2b380d703460a5a2cfc39508260ec203fc54d035e118c34f869d11a20a9c03f857312be15c43dd85030a0a1a6c2cf89570d31167e13881cd0e5219442fa86030e62093c128813f0282167a03fc271039a19c433786750bee16a430185ad0e6207bc394824f04a20b4c09281890182039403f81450226176c2f0495f8a9a0ac428685708cd713f43354275884e159a024c1cd04ea01224aec42705fa1f3c1db84fd09fe016c00b459f81de167a4a9c41312a511ae23582d2926f078c49b495b84f225662768554835f06bc346495789e6132c49f84dc92ab24d41da41af835e1a824a9c3950e351f1e20e83ae8bb3176408941af835e1a5a21fc5d50be2252409e81f3008a0e8c05085c3003205ce0968172881717dc0f741af8b8e06bc153854d087e102c3e3494f8f4e17ea205c695072a09dc0e686710cde17dc3d38603104e102c2aa8251049e24a41fc840909ca139c04c81710b6a169c2ef85d509ba1fc41fa836f129e0284000802912a305140f9494f81c611824a4c4cf093d1f363e681ee91d70e5446648e387fa209a0d7c1af0b8f0f0434941af88820e84471869f054e15340e685730ce219bc33a85f70b5a252433b88eb0d2a06bc4a7868e835f07342a68271054e180c128809f0136093c114880b109e07bc0d781290312171a4a7c241106e188434d869909020e2c30e48eb8cea16b44a48677039a153413882a70cde180c128809907420f441ca841d11d60fd41d883af04520b7c028868f129b2504005494b84de07ba49dc93b07dd24fe303849e91fb0e7447e43ff87fe24fa4a4c2a7128f09c444c4945855e1dca4a1c935076125060f1853491671534459493f81360f6249ec61307b924ee08083f48bb316dc2ec493982ce12f249bc161043924d6067803100c124ce06783b491070734441493189e615a2441c275110524be1a385b2925b13cc251492b82e21372494c2790aaa062c127492784e6044416946498c9214d2440c407110110fe1fe843f104e1f7c2b949258a0a1b7a491c0eb00560282311c1b102e5104620885a70c452486092818902e5247e3978554923b0bf41d9491b872a0ec248cc2f7075d012602481f285db0bb43a449178a0a1aba48ac5670aca13fc3b14913890a120c2ce4911826a0612487c2a30d8d24360f1890b83ca002a484c25101320fc2234c46905a5241e0bc84dc821b09c408682d2920b089c2a048f58942127409788f4920713dc251490181b60ec2475c6750b5a19bc30186710bee0734153827111d5217e2b3856310be0fc2430c41d0ace158c0d1839510c223fc06d80170f060fd401888b091ff0e5420e83b091fb079429a48fb8726168247cc3910c3920f641e853891ef128424e88f58342053a479c8590ac523c637d83c10dc923be175813d094123b6267853c91d707bc128889905a602fc01480e50ba7028402685c90ba523a626484b68b8f01343cb85c691cf193c3cd88b291cb0acc158874891c7230434e45a3809a168c2e548d383a6234a470c2410a81237e04f874291bb00ac1ee48db839a187246cc6cd07821b2246bc69311ab0f0434b445f88be234e30e866e91a308dc34648cf8a9a152c36548cd919a110422186e6919b1bec21e86f09197074c10648c982ea137a463c6f707fa1bb2462c36706e20c92461c18310cd23061e3869684671a3c1198676917f0bfc25148bd837606fc09d48bb82c612f245cc02106da22de271861f030901e60828078916b0dc418748af915e22ce15385729163040405b48af8fba1ada22fc2af0ae5116e22f801f08b522b62a485450dad22ae082807491470be4190465b9146196a454c1dd0a69229e347822f0ced229637983fd0dd1228e1e383cb0d01228644f8435075d227e1d980dd075d1de60ef87788c8b106c322466d8a8e1524365466385be0bcc3264639800a077c31c465d8a92209c2a984e70d59196e37b83c90d0d195635583c70d61193626d861f0a01181e09886068c9719e412086a28c93137424f81390c0d191e260869a8c8b0f7c20f861f002d18e602b8627840a080c0cf81508c4b0cfc1744621899e150a30fc4db033a138a303c199029d003e303800e8037189400d40038c4a000a2edc6250bb516de31c85b68b4f)) (q (ReplayFast.packedGroup 6 0x158a52dc2fd0e361274250889f06b229660d0801694af0dac171834094ab0ce400b8419014e0fc2529c1e70015147e28f8586945f03f45174a5181aa046a527c4011095293626584b8949702b413545e382f613722eec5e30bb91e5e14081c505a104a632c85ad0c9e1d0432886030f4e152413981d30f5e27ac4ad88cb04a2093c1a380c50b62262c09487969493040c0204213855e074c1094a4780de002a40bc545102d29162a2884b0fbe1f72521c82b0fbe27aa0b3c167097129064f58a3f8fbe22ca51ec6a503a61a8a51dc38712c2154a51cc2290d1d28de08182c6946b0fdc1f780d3016d28ce00884389463139c3674a2f806e02da516c6a30cf21a94493c22f0546249a440c481110128ae24088489103130425446e791021b6c20086e694530a6c1fb83ef01a60d5421c4a2781b60a7a512c26d026a05aa510c2c31441288e28c85809443146c2c14a1f837e008a00dc56b00351dce117877293a7033c00b401b83d6006a494c54912510cbe19789d292b715244ad43ff8a9e0ffa45cc375117128562a48a148093152c02448658a9a21920c5c513097905ce0c58172922306dc48849ab826226aa3f4c7e90045267601b899c943b090431048138452204a50dc1e70a6928660028060942f152413b82b6942b09dc2aa4a13826e05a2508c4c90a85283e2a48738941b04c40a8489b830613723f2c05d040d16ae2d587e48ff70014033451185461fea0d9c511113606cc503422b839608aa505c00700c128262fa81f4940f12042554a05848201d2501c12f02a11df6272877c9403031c16949ff84fe072c0f749fd880a100c2d9466385ee198a4fdc28313f3103c2ab49f78482150a4fac243106d27ce27681c50a4d27c6167813504d927be1cd8534856b143415a889a8c5f0e7431749ed8296081a4f5c54904e615523b9c2a90ee527a619f83ee91cf153447342e185c214d24f3c205005e21524f2c58b0acd278e05a826a93bb139c4ee848e93c318d4254498d931a0b4a4efc0b507e927762d586670aa5276e30e85fb0ee51dee01d877a93b30e5c48c49d780ba0ec24eac3250ba20c9a4e9c4f505ea136c1b982e893a309cc35b4873851a21ca4c7c221131e087a4e7c18309c12726102820101b627224e6c1db0402272e144828b002d27260d18016938f060413281c109b909ee2a9855709d609ec2d84673848600322e2c5c50ce527161ac80df002d23ee1c888fa9387076c3d949c18e7e0a542b3446988d211942ab44698cd216b423449bf8ae21eec07481ad0e6526f602b805f017124fe1ca893f0fe122ae01d88aa9377072c114820c937314cc10e8221020601d21b2c32706ca0c8a4dbc03500c926d606f80d304d126ce2a584430add26c62188888935f0d2c1a049ad81a202da4d5c199030926a606980b890b708b40e5885b0a71269e06e89a582a2081a225c44b055a15d24d1c58b0ac5268613f855a92db145c4b6499f8a26160a4cec0fd00e9266e2c7853c92ff05ac0df897e93330ab43a449978a96110c2b9499587de264e1ba84da9323146422b858681d3039c0748572931f06f40b5498d8f4e182a4c5c1b3131504ae095812303d9262e0d582d09313009c3a14987851a081a13ec4010a8e155a0c6c27d03da06341684985830209b24c1c5df028926061b084a892ff06dc26e497d8302138a4bdc1c1059d25e60c082bf04d9202e2a584431015256613f82d08e8f08a41518746856f1f342aa40f1856e083c0788572850b0a144ac4977872a0ed24bac40d0aa50436152810c8893142c224857492e7162c2c049718a0615d24b7c44f0b0925b60c084dc92d70aa4106482b8a9a20aa4b4c5450fe91e063c0853892cb041c080826890d71514282886a8127025c04980f7023925862dd865e927f0db41fa490589ee13d400b47cb84861ece02e820286cb0b941b2830e8e6b0c1418387348c930a4c14a80168bff0a3c14886488a6317fc298464990b2005c1ab85628c2f218420e85670ac60a3c1488357002d17be05683f48bd70f1434545d185ba0c3a2dbc27f03dd119e133819b04d910fe07a8476877714bc0f640f3884e158c2b381a301e6005c1bec35306bf11d423f80fb023503ce06b80db12c1003e2a284e70902130428280f30ade0eec254835f0f9618cc31a83450c561e9c31f87910aaa14940658193001e0d74233861706f90eee282854501e60eec2b7412d847e0872079c4c10902151427386710cde18b431a87a70f22123c3e485530aaa064c0918345019616e42f0889d028503be2d9836101e61cca03fc3b10766037c3d94049888a1f4200dc1af00fe0a9c13b854d039a006c096869d01de15cc4af85710f76140c282869b087e199432f85f70c02093c0248250887f09dc2a6855509ca139c34c84dd099224fa077c277039a19c433785f70f4e180c413855512b6093c1288401081a103c27284e70b4e16e421f8698809303bc39985d10bd624840f98049008a110c05043d38bde07ba096c3c3003709dc2a681cd08c61a4c4b2869d025a2414337895f0ae21eec28185050d360f4c332865f0bee1804127825101de16dc00d85cb0be224843c981f30052030411a804c87a709dc2a6855507a6139427386950d320e542648648825b09dc2a681cd0ae619c433785f70f4e180c413855512b6093c12880c509d6) (q (ReplayFast.packedGroup 6 0x70458e474b858a0b0c3a5888f00452c962a48b238902277258ec2c7146e2c72590c7af0d9d2c7e2d485390d392c7607c80910cb52c4e14d87eb0736001c585cb0b07ed2c4637183c30e152c2e06980ff016d0cc65898ad516220cc4585810713be2bea58ac9cb040d2c4e5898ae316222c5456a89df06620bbc0054b1b87961a2a58acb1316221fc412f882296272c44198829b159606345898b1509b62c661ba8022962f13342904b1583821cb40054b1387e609842704b1195aa0cc45858b0f91722c36083802296172b5419889e91612002c44ac39d112a008a584c0ff00160e741f84af1872a2bc41f84b078dfe1c34385800f0e09277e011836d031b0e744ef412b82560632408c1df10212a9e0e68aa6960b2b145804b038a0a1b42580c6d30e1a006c3584aff8daa1c3c00d86b295fb234429c4afb85e2002a57cc3cb0cf52bde01082c695eb07641024af380ae002a578cac907612bbe54983f515db02d40054aeb846e08a43614ac980622b22574c01d00421182573c3c30dc52b96009801505392ae613f86ac86630cc455c8ae315aa008a571c10701fe1fc2570c5930a812b7e0f381bd15bb05f409d4adb857e0b040114ad9878a1a1a569c2330a712ae6198831715a6133c56a802315721c4256bc8ad0a9a1b5236dc5730ae2141436d4ad5838206e426e4ad386620a6c565802315a3070426d4acf87861b92565c10701fe0fca3e2c7c5035e1b5c367800f0da12b2606780b68f8b06bc36a43318f8a0cc400f8005127e02dc067891a8fb307343ec47c5867a1f12528c201040e08f452847c5959212644a483310f8a2b2a566c3870d912b2e00f800507e602dc066831708ee1c42564c3310042007c004800506020a6c00980b7059a2b1e22b83f2958b1c6429c4ac1878e1be2198c1e710460cc255ec70f08821be236dc4410de90cc619884cf0db52ade0b7813a8db70a6c4e7433186620bf43e286db062e273c3888abd08e90cc655b893f04c2095c4e7836b066202b400b836f09a22b0409784bc9587110437b4ac180422b02389c7130dfd2b060e381a4956f1f1455b4abf8b2a158a55bc6db00120c041a88abf0e22164423a47c5889a1c4236dc7c5099e079c411800908ae1f1415e81e700420c0414d801506a20fcc56084cd04c215ec55b816f027605543ed86818d0219f41e486da8d030f041e28680957f2afc1988a80957f0fcc12b85688f8b2afc24c8457057a079c0108ac30f8a05bc09d826107e60dbc2c04ac388ae15ec1898317111d2afe22b8abf0f8a134255fc457001215ec55f8ac187de0e54180835106260dda55fc1e710460a6a55ec33103ce002429a83950602133c540859095770a4400b4ab988a203e423b4ab783821e1423b80f900460cf44e74ab5815a036c1354a4b9396292a559c10301fa09b2558c1bd059d00de07e803700f52abe38384010dd527a61cd89e8930f076c4c34aad89e6158a46fc5130b0d026e04d88de849701c41254aab858a11542c34aa98996296a553c277142a2a960c4825095470b0c550c2c5004501861d9889f00c111b623683ae953f114c4b94a9d84fe0b4a3c2c375020e1e1254dc5df0b692a6619f8184952f035c08d4a558a32161a4dfc01705fe0eba4c5c425076126260a5820492b30b0c10e492f857a161a3a7c45114a917762ee83f08c1b0e543f885dd87de02b43a7418d84fe262c0f6818d02be17740a244a78a8a0aa425384871311064613f85450c1a1994338895905a622743fa8191137e031c4974a9589c6187c4884a93873a002a548c2410019221e147888693cb109c4f24a8f8aca158c2178648931309fc11481cb0ae219c433786750bee17f43d385ad041a083c3fa8737031a07bc09580c9068e26224fec4f5099223a425c8a57026a138a4afc4c909391eee0a584a28baf153c328864f0f4e1e6c4af87bb0bae142c222856e8baf0acc4ad854f0bae16f413d47bb8c9e1e6c4af86510f4e256c2a785730f76111c2de873313fa09ea118c2a304612a360bf80229517109c4d148bf95160a4c14a88be951714cc1038a87075219ac2b44a8984d603fc05c4a878a66017c10343a789460bfc1d38a818ebe15a245fc0170cd622fa53fc78709ba1d840d1834f0a0122c617583b6901f080440782068c970ebc17c83b113a629fc177800b00b601f404c86a5017602dc458885f003e007439f81790ad21374137850315022a1c35885890a421ad441b882b0c9619bc3018864950f14dc32a4a818b1e2a043584a858172005c07f828f02ee0992540c42714fe0ebc1d8871b05de0be402d89d30d5a002c540828f15071cfc2b44a818d4a22c405d8a2f016e217c07a858b08ee1ad418c873f02f2131c04a84dd044e140c29c879d8f3a20aa53fc03f14f91e661e8866d0f3129f602883b0935309ac13280ff135129ee24084c3091d29e620f841b002d29de02e80d701b21ecc29983b094eb08dc3954a738342081a538c459004508c611881290a7129be0cf80df053929b60d181a1041129ae266831e94d30a441478257002e1d8c19c83f294cf18f42924a65897612dc531c1bf02d110962128429002d15d615485748de3298c38785470de1298e2a2854b0ddd29860c189a48f03131c3c0418589c2136c0dd81848db30f0436c4a5f8372061252ec4210846192444449c19382) (ReplayFast.packedGroup 6 0x54009829b062e1fac41f881f09b60614270839d112210fa0a8c175171a0c043f5829b02a12c8e00d868c903f2d7c4ca881e929322a4005483f82ea2524266883e929305d42c488610ac615943f58763033e252241fc69f107e2e3459182eb0d221a6c25f868d0d3212042738b5a96471a7c17584bf0d222e3c1fc869b0a922c8c34c4b8f872a2c961d88ae591522bca46cc51b004520fe0c4817505d612fc5c6896f107e236446a86dd0dc62c9436f483f92de1a4c34b84070d3d0546009883f002a14d41ce8ae502a204c42704b8d899e05d2572c01315ca2d5610382010486018a41fc53307ea24ec41f496f8b1a25ba528c41d0e2105d65288175049710742e641758496132c0ba4a3f947e1eba125c24b14a20fe45aa87050e1a141438586d317171ebc3ef882a96ab05d417e896296670f0c364424b82ea092c5994b318aae09cc3fa86a4893309cc13f86a4849729440ba8499031212fc34e83550832005c5aa841316ce071c0d2817912fe2cc4468853904961a7c094c3c30251092e486824a9663002c1ce8b30971315243484b5586aa106400b819b16aa0a625c3c22701292d5627083e1166129460ba8b5514a215a417e82fb0c922c725c2c5050d352e0e1e18ad0810f0874043822497030e745b7490f921e1b5a5bfc2a70da12df60828b7c95872b0c3864b7d81fa0fca5bdc3870dc91ffe41586d50ffe1b3223dc45107e603d423d4b3b80b60ec24cac33d13292c160ef8b1c94a305d417e871116aa294434f8591097e2cec21d8451089a2df429a8b2f160a2c04327879b16f52df61f38b7996be008a4c9c33d132529465bc8b5502ea126418b82fd0e22164423f847508a22c740ec8a5096f722b44578b7b0dad2cbe0ee8b2e96f708c43634b7996aa16440ba82fd0e220c5c14c8b3b08fe035c14e819b09c20f9c5984b77921a14d25bac33d089a0fba5b8c24f01da02825b7c02316ea002a5aacb5508b22dbc1ca8711062e11dc08b874b8e9621c61e188708c47094c3118250969f15245a74b6f96aa11641f880b1014e05d407e80f516620bf4033831b062e024423b865a96ab05d417e817509320624388844f16aa0e742c38b7116de0fcc1b7802296df02dc066831708ed2d56388844f07e20c5c23b80cd16a904a636486b916de04a25bac53316e705841124b718a6622f43b341439536050a5b7c2a30d7122ee01188bb00150f4e1e9853896bb00bc005417582ea0e541ce87eb06020c5c14d8013002a136c2708185087e209c448c45116b9209e1ca8710887f02dc546837507e505d6448882702ea11441f88317087d05d60ba84d096af1b745ab86e296bf136c0dd84e082eb22445b7844d104e2d7c17c80230a2e2d3426e817516920ec25b7c891104e0fbc578829a96db2d340054b6b878e1af25b4c01d0a41156e2ad85570a9228c25b3c51b02ea13725b2c0b100152d8e36986ff0e162c943824891831213441898b5f16c6224446f4b6396522d82448c891133e11642bc818b09ba06dc0114b61835e1a425afc8910fd60c0414d801509c224ec546818496bb0fcc23b80f5016d2d6e247872f8e5e28525acc00f0d7d2d5e00786de96ab20fc29a4b538b2e160a5a8c2a90d6d2d3e13b8252969b2a3426e4b4b82f21382564c0a701622b2400b424b844a0874125800a9693005c5a3c05500152d161f78b3f07e92b26483800a947b2b24103485390a628f25a1c533044a087411e88aa96830874005816100452cfe0808ac8967b20242bb4b3b862e11d2593c2a70d9d2c6615386d4945b10743f5482788261faa198ca2d0d5506260c48b19104e0cc424c894886630cc41aa882703120c4c1808a79062e133458f82bf05822c9c01148278312209c58cc2df0736138456a872d04c20fdc0838b18967305ec27048278312209c59bc395166b1d6c29a4b2788ae14644474b1583b62c52413c33103120d543f584cb104e1c4420c8017163f2b540bd8b0f89ba138457ac33d0a41242e0818022904f0cc43f5849903120d5415f81c70e22106400b817b104e13841f08534904f097412a81a483130cc40c48ad51216133c413490b80122c3c585482786620d54413839507c213843b38179002e1064388482795ea209c5988b1c91270f7c26d83750a41209e0c483311126133c413489387be15fc26d482786620d541fc84bf16162cd420c8413082e005c18d8827073a0f8427081790015209e00b8b3111262c9c08180f9048e0254453869f163e199448583c30d92209c353490b8da6209c358489395aa0b14449890b0a692cd60c48b3385fa1c42585c39b16152cc629a88a9165f077c0054b0b800e0cfc5854b2d8832005a595c2430d012c7656883c316012c4e06e80df040d2bd617e818895b307042c04ad18d921b9400d86a68e972b6437042cd847a2bd20c4c33103120f7c56881070e960b342bf864493bb15244ee474b8fd6002445c802283130cc45898395075a0bbc0c482c90e9628de56a82cc912705e444980228e97250408180ff00160794020418986622c4c17783ad062e0c6c18983950e962c740c481c10af60b1c51b854101f202441228b2991521de4005418994f210741ca83f90542241c2c0853b164e040c07f800b008218e40e484dd02e21a7c346869104ee209c2a48189049d2c9e56a82c6963b107420985970b02)))) (q (q (ReplayFast.packedGroup 6 0x994056817b002d27e632c85ad0ca21e9c1418a010aad0d163d3862b09de29ec1a2884a93331d8c2ee480d850e27e201bc4bf05d6203401b497f83322832438c9fb13311b6e07a80cd0235061611d8676820b1a7424a86db09e6128c08284f31466067c3b185630b2a254c5c1819f09e6052c324833903091f1e41586c88f430e543e341058db613cc08246db8db61a823b8c40f081a16c239dc3f701a6241236dc69d16f225fc39d81d90f42125425f86db0a72089c5d2895310e22c742518771029a052c56a8a5f030a2bd426e47718ee2128c0b0814b04462e9e038800a974b1c44391865a8db72b5c327879b0db61c1c282856f157a1e764a98ae68db7193c3cd86510f4e12543ce8ba71166128c0a6850309b60ce400b814b0ee210ec2b686db0b9a1d9c5d2800a974f13944f54b798f421a4239dc97f0f4212fc348873b0a7208cc24a872312c52c7624b84f513911cee5c2864f0f361cec3474b0f890e12a2391c3950e4525fe3d08691035e254c58e416192fe2de40b08b0e8efb17d43d38a150efa1e4a5d2c0ab07e10c5e1ca831696f304d44bf483f84ee07341274495892a00da3d0c4bf020a139424b84f5120a13dc0568ba50f42078441f8b7904de1a7457e86a10ca21e9c43f869e907f107c41f4ba5815a076c4e58b1316f309ac26b8ba48f43041448284f709ca2de4382870d0e161ac428287a096f3139425f8ac50c9e1e6c5bc86a1015a16445c3843b0bba0fcc5cf853309a6135c06b886714520a8455e85450db52de656286510f4e0fe45bc884b0d3d1e86386854516521e8444e4ba5831a0fd4299839b04d62e8e0c1800a973f17741f9853309ae09aa5c3cb870a8a1c1c36285050ae92e1e2b9856f0a0a2e3a5bcc70f13421ad25b1c395100d2cb61ca83ae96532e7c3864b0d94f21fc2082c151020a128c3b88b0d0ec624c4148801706722ca2586c19f163e2de44984ae985760ae40114a338ad2245420b859493c707a44f149938faa05343b1410582a2264c082477187362ba2082c1050ee1264e0f389cf030628cc19c833d09ba052400b8521015a2b545b047718ece2ba43b8800a820b264c0828ad5161904164c98175067e0f9c1ef8339020a2e8a3b8c1e9016a10e431783f7163e2b5419c833d002e1dc40114ae9867e0ba426d837302e928ce4e7818302760cf426e81bf0a4128be3f08570866b0e6c1f883ef015a0cd400b4439816a18bc233826707ee29e42e680df069a10e2514c5cd08f1277e0a884a2907f173438847718206037402047518bba173620a8b2c862f104c1d74301802a28ca0c4c19f053d054601b84cd006e277c0c488df02a1092e1cd802301660fda0a8c7710496277c3b88ae906020544003839b05be0fdc06980b701ea0bbc18b8a290b2211f2180c77103122ebc53c830105be2e92180cbaf0ee22ce453c403793be062451785cd0ea228bc4ef883f0ee20d54574830107360a6c1fb8423000e2e9c4ef883f0ee20d54574830107361734517841705360fdc211876306360a3c05988390aca047401b853b012a1a022e6c83f0ee21734517c77106aa20fc57483010736277c0c48a2f16c625bc5144b63976a20fc3b8835515d20c041cd80070536277c51483f708322e9a517c83f15d21dc41aa83010736001c18d829b13be0fe417584bf14520fdc20c8bb5145e02dc07a8b1116c62ccc3d786650b5214e45c3874a976b20fc5d7c77106aa2ba414d83010736277c5148419175d2ece13f86b0971b0a9c4874ae995d20bc45c64bb18a660f8c2334baf9672005a5d6c9cb03b62d52574c9df0ee20d540c48ae9002e02b406f82670a66079c0f483f717530cfc0054ae983121dc41788b78907f2ea4574883e9757294c29a4ba993be1dc420f839515d2054400382df07ee2e9e05b801f02e92ba63b8818914f22ba40bd874496f32de459c4ba582f62e92574cae9174b29e42708b7987ca2e92574c17b14f1277e4ef845908ae1dc41ef8b78907f0bbc41f49df93be1dc45d38ae9099a224a5d3c77107be2d7c5d04ba5974a1d6423349df8ee20f7c5af8ba10e220bbc4ef4ba583ce05dc13647718ee20b7c4ca4ba1889a28f62288022935b26b451e475d8ad20bcc3ae4b9f85521b0a5cdc7dd0d7d2df60b48b92932b0e6c49d899516f11dc65be81510ee22e7c4efc18902a2277c5cd477182a2062443a8b950312054443a8b7d17420fd43b884e097430fac3ac826693bf273c1f58b6090eb079c43a410597420fac5b0875904da05ec0c0801701b6002c08289de974705d41f5875b04cd2406480801697430fd412dc25b09c12d860f38b60820b04140204b9f84b214d25cec28f0ad12e6e5be8b9980162e5e0f48534972b18bc0054b9386e20dd425e4b9192da008a5c7c2a90d812df61ce800b02a206244e7853307da2d860c1826c9653063421f4add816611441f94a2d87861b7a448cadd004510fe4e7800a82eb136c5af852082a305d441f8b8d02a228b42b1858f16c205445c68a2d02ea15a414a864906960a4c41f843e82a305d426681508f8b2df403a4151907e22445c687c502a20e545944b5b801e1b3a448c83f11222c8e3508b1796461a42448c1510b3e015c3f5c395129105465c6883f02ea13340a887eb0f8910fe2668b5f103e136c0c284e1073a2c5c00f843e8fd705d45c684cd0602) (ReplayFast.packedGroup 6 0x1adc4fb85870d4e0f1433c458793ee006c2c346b790ca22b442989150da22b3436b86a50d6e0aa44694923893e04f4409491591b61a32484c82b171619bc1fc86031211236e00d86a091a708a40c885fd0b86129c4dd48658c0a235a42acb5f13561382314c6290d01213612186208ff3287434047f1847e1882355c5f9045d00f601e869e8c0b000c2d2403d807a1a62109c5fd03a621942e1824f124605cc0ad8212807b00f434d422f83a608bc3fc45a58b1a14f201ec03d0b4a163451b45a5800614f2203c3c50cf50f361e28682825b24a43028250807b1a7c01e8b2b025900f6096869b0d2e1a643498481007a0904429869109ce15242d2403d8902101c01e86a50d56197201ec407079a19ec2a481cd00791bee37c86f30dea003c37d45e7976e1b722edc5c30321102e2058190895b0e1c23dc8b311b619ba1dcc1d9073a0e6c4dc897310a904b60018542807b2cc45c186648007000c01e8395083a0ec43f883af019e1cfc0a8403d807a000c09685890772235c20b860f1346068c14b80d10b1221342b184d307e50ee6001803d025a162452e412d807a133c096438f922a209c324438d81ae11e2096c12d007a000c0d5858f0bb506ae56881af135904b601e8003071a04b40d5438d8b1e105c30785630c920d3c1a9847b17c107de2c787c0825b00f40018a5d0a7604b434886a10d32255c347854d0a0a20ac24088d2825b29740ec8807073a0e6c096800b09f21cfc2af89c9040604bc02c89b88007000c34d41ab8dbe0f0437a4003807a133c0014037878a1a22001c69f0d3207dc55283950902139c00188530d22152434689eb04e6199431680370766010c51c82b6800707dc348820b09ce120425f854913d61994333862d0c6a06ac3dc868d039a04fc2e1838d071e000c2f3815d077212b2552c1f70d3e1a643498691070e1524273848113d619942e181cd0d191aae2a4866509020e1c2e183c10d55299e282870e9477007c5b4463197be1a222f5c3590a01161e2f586e483ef00f42678a3b03ee0e54454858702a20be4177850103460684408800a8b0f0e5445483af07660fe402b800b161618942c383030a061a7c34c8b89110218c432a41f794760e540fb815105f20bbc28081a3034220444a441f7807a0e541d98057062e22a4005882503ee2b8251dc03d099e28ea528cb5d0c4d28ee34f869911ae00f425f8a3712de16343e085810a06146c16380f908f211f41fc83790d2215242738a670aa528de00786a0825b07640b08795025a28a60818a36935b0f043664973825e002a42fc395083a217a413c4fd178d00f601e869c90071d8c1f084fb16951e764f48b6507e116962038a3a8af7074c2a4827313d60a8c552449589fe052425141f18cd615a4251819f052d04a600f8af6820b0b0c2c3403d807a0414094858b082e11e44b985190a362f6c1f984d3134504a6413812903e20fbc2698151179106a616882d3035203942d241f194a200f2099c6ad09021aba094c03d0e220e5420e83f115e227a41f780a706721cfc564403d89a204cc3ce8105007a146c09984d11006254c24a84bf004604a41cd839d001608b4251814b03e108b648284d3083208b20f8c39b073a002c299851b097e128c09e89ab029204bc27085cd06720fb400b8115145215ec4688afd0532194407085f5008626dc043885303e21a32094c5350e7613dc4818199029a1d144868ac50e3204a201ec105026613444d6803d0d3d26b624a801d17ae125c48284f70832029c39d89e907e614cc1ce84d715562adc005403d820a04cc2688803092a12fc2c38bd917c61f0c2728497083227a45f4803d0a660e744d683f309ae04ec005403d93d214d41f8803d12912fa657e86510f4e27ac34848038a320cf45f285cd10051cee2e6874f07dd08b605383f282671c44560810509a212545f484bf0a32146c011873b072a14d4486822d171219443d38beb094604cc005803307651cee1ca873b09ee240c5f6c1990e892fae272890509a6154c05383f907e51cee19f89e90e762a625f4c85102092f9e0a5800a97cb0cf430f4be3920a2f625b5c6cf04621afa563c4e713d519562a9855704e628c2116c539174a19541168b6a90070dfc00f8ac71006033423b4aa78a922a9a5f0c01306b2200a5efc3c50dc52f76160800b15770e7455d4bdb81ea008a41fc549107d2f6656a8bd789ba26ac25149e193c219925dfc33d177d24ae13985490f4e180c4f5824f09ca24aa5eac2bf1186002a4cac33f132918961cd862497a7016c48d41ab8c6e19042848a070356149a4bbcb4512ed2f4639f8423179f1d842b34bcd82f6278a5e5c4210ebe15925e4cb2d0e21236e2a688da978f10842b14bc586721d7a5e1c05b0b3d2f061e186a694bb29744e04bbf8c3e1832536ca6d14f12ef61e586849777060c09d43c7878e1bd2082c10509a12ee606a80d704052ede00786e285b70c1416d4bb583ce09aa5d7c1b904cd200e1f7880307e52826504865097070e1c2e146ab8d9a0734355427989e209e443f4a9980122a625bcc33f0c3d292619c89ce887307a421c8a4900452bd6525833909c1292e0ed8a4b002d230e0f388c2957707a421c4a018a8a19940c88871855621c2183c50f060e12a2306ca790c19221e5008887157528ce3248568941b272c0ed8a0184ce)) (q (ReplayFast.packedGroup 6 0x2bc43e9c1e90fa52246448887495e32bec47b48678302219c0f48af09123079c0eb889095e3060446184e311ee0b7c0054419883223b2204c417081110662c78ad70046113419e896b08322b242e641d78c0e075c0c44ad788a20f0212bc9cb04ae1adc1a783f2959b076c40e8265015a02d44bf8b54959709bc3efc5450ae61f7c43f4a1783422eb2317c62f15ba075426e48ab9156285a564c17b120a138255bc58f0c7510262c784090acd2ab62a28a2e8d0b1a14007868292d727a4317843f12d60fca502c33f13d2173435b8b388c7f0784136817d026a0c1c502863e954b07844f78a1b001602d455d83f7067a2ba24cec53316822dbc120899c81d303a41694a938942068424e4a858f8a02cc3178acb07e229740ea853314ca09aa253c6c7094e1b023e6c1cb04521f321e0c7c501662aec1e047c5803a007c1254635816600740f082bb060e09b42338abb00e617340ea87c48c1f163c20b860f0c6a1d7c1a9847494ff14ec193470389ce1c0a1a8c01300221402192cbaf04d50c8e192832306a20e0a528c2290d191fde11487f6946f067c0aa4a25830605844e784dd0c7e0cf40e08520935f06840aa49938aa2151440c8b8692f3068c14f496187ca2ce23e6c7cd0aad207e4b0881e92d702b4482481f8ece207a4b0c4f5149115d62b785450ae901be027806f008115d62ba86c489d313a4011444b88961b7a49bc1db02962eea449c2431255207e27a833916be05d440f8893065e0fdc05a843e9257076c4e589cd0406053402c8016924714d44f78a92904f13cc4c987f18946054424f43e587ca09a2292c4ad1322149231fc1e1043915d63878abd0ae918f61828b0e83af02b41364141839608a40a081d68aef116416085848a4b15dc0114409904e1d7a1bdc4eb06f61024292863d134118ee5e886359796158a2f9c0230bd70b042bb45e795b615dc2edc023095b12b40f480b512f115de0598b6109d3007422c8bdd04970cfc12544ad8a3606044d78407867e138a1e0cb6100150e3e37d88f107822d5a180c3010bd50c1e0f08a2504490b6e2fb813e855f15cc2b782a10427140c46141d78a8a072c15482290bb5075619f8ba2834f1a44346821303aa069c34d41d58b1e0e3a0d3c7f103aa00f41578693089e117c226869f128e10ec459866f0c061e9c29789290f5e27ac13989fb125610341278521034e101a0eac7f1007a10ec157844f089a1a4c1c388b30cde1e9c22f83070c3a1b140eb81d50f5e27ac4fd895b099e103427285b5093a05d42d082eb06520b6a157c03d089e1a82109c68d042612b41578706895b1bf401e844f0e1210ec2738a4084271a3410982af882e163c4e04213807a113c22f869308760f441c382af0a5e1204380870304e628fc52082a71166103420784e50ce219bc3d386031252093c2d881710b9e17a4270821307ce201c35f445f8a92153438742af8d260e1c01e844f089a114421d845f095a1a7c0ec823f004628fc52083f909ca0abc4ca81bd03821e545a68a50895b00f4227870f146e1c0a22fc45f060e129e5ac86c488bf1c3c38186c704e6139c0e989610aa9112e2f386e4860f15340e9845e855f24dc3b3880682270abc21d88d7089e044c294852f060e1b44240848709121b3c23d86d50dae1b24282856f0ce219bc2fb87a7089511ee20b858f1559112e13f889d13f61fd4142834709d1101e2dc85f102e50c1e22788da85db02ac0704141894e25aa089c2af11ae113c21d81130dbe1b44256870882270abc46b844f089a114421d8113159a008c0d386d70d9207ac20384170b1e158c2b381a3052e02f406b84e50b1e1b5c23f83790a0a13cc36784c10a4a18fc31d862d0c6a1e6c2478141060e112c17644078daa234c0f58b5b0a0a133c2b786710b86214c4fb840682270abc46b844f0876044c2c7857708f6006c5bd45778a9a1a8223dc693039a16ec30e85f30cde1a8453f88e1128e14142bb4113855e235c227843b022504b600689d48227118c1e8812d070e073454282770a9216ec32f85f313d6139423d84e702261c0c3458a1d099e248c363412d839a1b9437182710a9a28fc1538a4111660d1c33787a70c0604b22d1c58911d904fe114881303de04fc2d14a85895a1c3a53fc271039a044c33b495186a60e0a3c8c02303c62a8c5b9459b822e11e2274c5b10b6a166c2ef804512a10abe01e869c828313a40a0879084270abc109427b92b609ea05dc005017503ce2c780f292bb132c4ae4a7d8a2616342c0844f08a6160c08387c3097a008c0dc84e315aa0d3c52b48718a8a21c213dc54904f510e605a843881772a1405d464b93ae192a532c18314fd06ce26181b2845b11441164a5d820e2c2250bc39b170122460f38890938b002453249b9839a285a20fc41f17a526be28d8bd4935b07345a74989961627a23ecc5490fb1255e1cc8a7c928f09345c6490983ba2622469c56b15ad219616f89ae8d6f068c4e2467989e6127a283c5070e6518a6014862283572584598403d800600f44cd80030c5221940d54605928e17e411545878d22083e4f586650bfa083c347403d8d3e000c2c387d70d22000c01e88d70b0e181445686a10d361adc33c839d0736141452184e517ce127a35bc1d30d1d19e6153850504e624222c3c0030d6e27dc2c3867b078a1b222c3c8650006) (q (ReplayFast.packedGroup 6 0x1494075815308ae2b6a075c43f08722184346869f10a60e841e882a111da15043488227048a01f434c84e7154e26e42c380c1005203ac2e94439887210fe2c285831322116446c4439872a22a4430853d000615fc32283af0762198c579442393d626843524421872a018220cc6170f41105e13f81ec882b0e6c19f8a348813145c27143e9807a05f41f484590582237a1f4c17d07d2115c2ed43e982fa00f420484cd07d1102615f851e87d3008c01e817d0a3a1fa21f2c3010a3e008a1f1ca7d00790a7e2a288190add0a464bf826a84b70aa4362421386e20dd425b417d80e200f412d821303ce14d41f4817c84270a443b2829f0522096c03883e30166041c00582130f6d0f8e0388ab708c10a7e12d8071007a0f8c29983e9053e05f60be810716c105f6011817d04da133418043e394360a7e01e84cd053e0c1a1afc55709ce2ae214fc03d04b601c42288301147a145c0c084e30fa62ea20ddc1b7037612e212dc071007a00845c9825b0a6a20e4509425b8042007c299876707d205944f8422b8d6a1b1c115868a8227051c4e94071807a044c038835f067a14545f287670b9a0fba089c03d099a00f4038860f0226096c0c181e7053e0c04059826b04de0f8c28183e505421a7c34c86a10a8a15c433787a710dd0f9601e860f04b60c0407c822d139e127c24e83e1025e11dc18884ba87c7060c0f3860f04b60c04059826b01f21e1c25b84b914ca0f8409784a107830c4423b425b8782096a14fca1b022700f426680710c1e00f43b381130ea20f8c1808abb053e002c27b833f0046145c32643e38ece1f145cc43b98026225a1afc33d0a2a1e1a19ac36f06d620020bbc17704d501c601e84cd00e20c1e2c9853c860306343e1878b0971069e192843880e301c40d381e70a6a079c5348803030615a43a9826a834f0a443b282910a6a097c1f88423034e002a148c39d172d01c6038803d0042007c26681d78a2a1fa2038c1d700e200f41488301053f0f045c8429183ae2aec01e83c113d2002c12dc8c304b3145c01141d78426075a12bc30b1389084e210875f0ec6108c39f817b12c1075e0eb8533110e13e419c856904b60fca0ebc535133209640eac4fb0ad1069e39f8828831b12ec50f84b680e301c42c9818c834b0c2c1788624831b1dfc01e416186de0dac25b4071807a1324413863b09e619e403885610c0e0f94270407189e624c424e82fb0ebd00f603888d7089e00f44b7858d02a7160428c8ada8277090c3c64113802a10542ee407191ae14dc0388113034d020e342868880e301c4041813b11ae2adc0b08153031a272c2808011179a285a0c6c41506722b744bd82cf0372138a0b0c81f02a613dc2e68a4b0302135c56e82ce82a72b5458f815315ea0b3c2e6839d03aa2b7209dc08300e2235c0b08acd04de0a344e58289082a1a7c19c818d034a139435084a70a8a0aa409d85550876197c19a879b0016084c2b841a586720634524899500150586038881f1419020e03888d703ee18d40b08ae906fe235c226823f03b6201c4f7833d073a0ee43b3843f0306095c100826b040604bc1f18795010611da0b0c8d7047e18840ed821d043e2b344e58289082a0e0450189e7040a020c23b844d0522008a0a9cad5163e0b3c2e684510bb904ee15487de80e3235c038816102760a8455b84a708961a7c3508545070e0a7c0d2830702a6245c39b81cb0cca17f42e181d709021a6a183c4e515a9069621d86a10a8a0a84167801f0a422a141fc85cd02f606940a98917077a210a0d2c4e509b904ee0b0807111ae102434f86a10542151409d81c103722b5427184e509ee241419f85cd015a071c13787df10fe10ec332865f0bba17dc3cd87670ae22b7c48b813d060d04ee2a282a1059e05bc00f845101661f1429081a509ca13dc2e6873b12d62e7c52e853309ae09bc09d887f027a199432f85f70f3615c448b830790261a3a0e3c32513c6294a0d2c451163e1734317416180e2235c15d82b9038e05841838023089a0aec15c802303c20a844f78aa5067a06941ce8767043210fc0c189af02750c1e0e3800d00e20ae415d84cf0c4208640f0853513de23f41b2802300160cf40c1813b0936273a0e3c8d700e20ae415d82a111c209042c78023089a0696552833d0ece1e1c512850309ca1a7c35081538a8a15c433787a710fe09fc346407182a601c420c88d7034a112c253869f0d420aa41c3829f0876071a14fc4a70d3e0aa45c386710bfa075c273800f0fbe09fc35741d78dfa050435641c78302151455d81c710ea0994005833f13d220a427183f909ca140c51741c7957606040e385cd0d6e2ec43a28baa838f2aec4f482590016075c45e88c2834b2adc46b415380e2106446b8ab7094e05bc34f86a10552071c56b8023089a2aec0a981e710ea060c0eb813a82a70dfc22685450016054c18489e9111e28141fc85cd0a0605ec0d2857109ca1f82038c8d700e20a4600e802103c206044f7826d016a26745d541618b1e105c2b382910ebe0e041af407183c201c40b08635004611341bf8abb00ea0c1c11280ad0db605ac43e829f08ee2ec450d41618c1e113422888ab107101c60f088e10482163c10e821f0c6a05ac43e80710c7e02b44bc816090cf0dfc23b463588a218d220cc8d70812133c56b84190042060443381bf1122) (ReplayFast.packedGroup 6 0x27944d180db0cd504465f68a9880f32b3c001c0790222000c1f141118d3a000c4b141058a360412072c8df0586044205fc0e5017e17620d0c4eb12e9063636486b90dba131c118416b909a1a020a9cb1316a905464ad877104f5047609a816882232a8446f40fd8142094a05bc1d900e6054a058c9670d39025636682a30d790216264818c80f32354001869280df13cc4ef867880af007401083e480832a34271402b8e2a14e2001c003089e1e8c01580310b3d00ae1ca8003089e104c4f489490006113c3d18953023a0e54209873d13d2010402b8023001603d423b83190006113c1ca84130f4603d401580fd0762250449a82470129015e18b80028083007428d84230aed000e015839500060bf417c80b7008204440ef805705b201e40428151016201bc32d41518046225428c81e514f1021600182f9016e044402080570056146c428407982d6140202bc005072a10743ce8150808302dc00182f900560e5422b84590222077c02b80230a360544125808512ae01e402083eb0156005c464816b83460684408408594f20f7c04288c882a3015c20e8a330c92255c08f82ed0e7d044600182ef0fd602de05b88fd042a00ac001816b02220bac17e8151016e0b641918717072a083c28c802301620fc41fc8ac50ca21e9c0f442158a36083e0a8802b02d62142088c3950222237c289873d15c61f0c1808313097905ae015816b0cb5061e273869e82d7115c05b84590046146c322895682a300ac05b841d042902de11180b7072a083c0b540b7872a000c17781510016250405b85eb04460adc015818686471bfc38584e7078d061e17e87170d3a2b1432887a7030e010c48d83f903d31a4432e869e830f1c64429868d07a61a4413b869e82a30cc400182f9083e005c01582fd016e088c15b871705de0bac1ca85db0016008c4a0869d16ce2b1427286510c561e9c0f48a7b0e2502de015800304460adc1778395083a0fc405b80b3014e002c39f89410ad2214c1378943072a10741f882fd0e2e246c325804315d60f4c34e40b7872a088c20e83f100060be405b8011083e054205bc017030e02da15bc2ef072a044446f85130e7a2b8c18083131175088e19884e90056000c17582fd05de088c15b83230e2e116422b82f9072a107c48d80170086002c01189410d3a2d9c562871909ca194431587a703d229ec35686cf13721c021e3c6b10da61bfc38587050e5e28aa191c4ad0edd0ade01580030cb61074177845908ae107c39f85630af22db2111c45908ae144c45d876f00160c4c3f740858d6e29ca001c32300050186273848113c2154a001c02b072a000c15b865a80070e54030851f165a1054088841d083629e40158395076610840018a5b010a05ae00f833d1469021638b80030706275418f8085011e0c0c1878009067e26240b5861f0446140c34e8ac50cae0f1c38986371101108610785f2882b044420d8021095a0e0c0018415000e156a20ac021003a12b42108003072a0ecc18f8051082a0c3a2bbc01d095a02da2adc30f063d147e2748b2c8a3b2bac38c86b089d31dbc28d86448847004c008864d0a020cfc5b6432186fe0dac23b808b0641105e2658a92866300ac32d432380562e92125c2c316a507a60f48706842f0c2c174421592ae196a0f4c6af0da2283c37e41e5920e008419e88b6835305344814187883a13ec5ce4153847a087a01cc237007104ce2ff85668223144c2c0802b022104762c5885e822310742cb40c185ee2cd201cc27f07a500ae01584cd0a7a16242c68395155220dc11383d10182144c29a84b709720c2c1868217026e002c019877900720ecc1d8831507f229e4322818711be0a843e180f90122085428f81530d2e108c32f8669082e18042d6833104fe22640d4867a81d724bc0b440c1872a14d450d84ad03d2083c005876f049500be0ed8b1505120664135402b805603ac2c4858d072a03042748807005e089c120853b1522047417581e50e7a264419e83f905421a7c22b83f70132044435786ad098204ca088c27f0ab6197c33486010b5a1f6416986cd022219ea0f2c5d106450476015802f04821472017c0eb0b1a00ac1ca88071282150c2bb84590afa15e408e857f005e0bbc47e800a805f0ecc03081e5005e087a2bfc57f05de0c6c0058051012d15fe1ca8645075d147647e83950a3a01822bbc839000504ce352813313ba1ab2274c2bd095a286c4c884e88a3b2d8c01542db84fe1f32015c02b01d6162416cc5e7041f115c28c8bbe823b047406a80d9076106a613f8a9d107e1f640878125005206a20a8c395161a29e44a1402b81d616242bb869f02a201f41d0868d00560306267851c805728e442986910a921a3c151869b0d32120427387390af6083c332802b0c5a170c06082d910910ade02883b2818308a41398549142a0adc2bd866501820b6a0a8c39513ae01741218a6d04861c8c0a885428aef03ac2c6853f8d2e14961e486768a3f28c427386f30d0610fc35f451d872a296a21fc6ab124d10e6273886888472c842738422882f214c33286690bee16b420b8330842b1b5437c86c50d12181435941538846214c33286690bee16b42db833081d703ac51081530aee0af44c8802282a70e540758a2102a616144c88a7082a728840a980030a7e085429a4153858a1db2075c0eb0c76))))) (q (q (q (ReplayFast.packedGroup 6 0x17c2cf40dd8296077429a84c90afe037c03b81d7022a0422053c4f70b9a01c448284f513a6029c2cf803d099207a429a83ed01ba145454a82ca80cb13dc2e6890500ca0e5401e84c901be0fcc19e84d3106223a405a812f0046128408a83c081bf114422683e701bb008c546840880cb13dc2e6890507ea2dd43a784d3004602d401e8bc300ca167a05ac1631499019627b85cd0e360192038c071016a0fa2038c071120a02b400184f7034e1734228844d0046060406f833f0eb62ad406e870d0786167c37240dd80e2069c228844d120a02b427b85cd0046037c19f875b03022ad4279843b01ba1c2c1e1859f0dc5037e06f8768834f02d438840df96c21e143c340dd89ca0cfc26b875b04da09ac1508aca816b241405684f7072a29e41fa833f09ae1d6c1358ab500fd01c648280ad000613dc58680710e22241405680b50b6e037c00184f309ee2c340388591071902d648280ad0b7e1d6c27b84f30ba202d400586b701ba0e740d340b58ba21d9c19e83f701a602d400b832f0015075e0eb802286b713f417f842f06b5190e1cb800a859b0174166420f841e26ea31fc567051e1d8447945679362159a2bbc513133e29f442283710c4a0afc2bb82d906da1e1a31dc241106d024e02e80928c73247c249463585521ad2317c58f107518b606d819f03fe0a5a276c1bd02dd020e041868a850313b4140886a86e3267c2898845020e0b6403188b906e22002298c2a30a6118962c181070b01185e22186ea8c1f110c374407390a601cc34d4605888622ca123c9c102fa1adc12346018b8a0f5a2b2c39f1151114e2c7824708a60a5433544ff90ae268a219c0030b1610ca229c5650ace13fc42b405380a6002a0e3c453038d17ce1cf8a1a838f11540114139838e0c9409c87588bd721941b784dc8bcf002400289730962127a2ccc58f11c1154e2cc855282bf1204242815e80b3007c02c453183a614c446545e389ba0dbc27045dd89ba138c1a7834085730ae44c245db84d6099407f82ce8bb314144d945d3873e14d22bec57d076224645a345d193d22e522dfc39b0f4916de0c18bb48b0f121c47c457f82c622f425c457d884a26fa2bcc05f08520ec21ccc399072e002c0a587248aef2df4011453b8d161f7c34442598a2a0962257c533075d0fae1f5894f13d50dd6442802285eb1b8420086ec85c3131c36e429194f225da0dac56f036a15ca10ac02308a6288a0cec4cf0c420bf44768673064e11c442383b68333148c16a417d8ace10b444440738b86120434c40638252160c1ba858480b30084167404f80c601642c7804f0ef21a02031c05900c6163c027868080c7018c3ea80730cd6017c4c3815389360eda039c07300c61f540ed828d02a605f400b805f14c105f602c804f06ae0d4c3d0800d14fe15e20a9c05900c61f542c4858f03b60a34439826b01fe054c1018215137a0d5c3d0415383b609ac07f823f0ce614ec20f82cf156200844a884b913a901ce03187d503b600440ce88230521018e02c8589009e076c146855d02fa26a403188590332190c103406382a604c40cc800b00c6037403982030a760b8424e406380c6005c10189a506aa14ec24e4059851a159c17a8059000605f620e817c85eb0a342b384af03b6001444480738022269a02cc28d0aca159c1ac84af03b626a40ce8859002e054c06e81311349013e0ed828d0486270c100820307d2016402782910332005c039856506b2159a039c1db051a090c101805913860fa40278291040204c40cc858900e60bd400e873f0016005c00f833709b61484508897e85eb076c05c8325059e2072148c1db051a15da039c5890b1e0a3412189c311e2076c14682430406016410089c307d2013c17a858f0b122334148807312fd0bd60ed828d10e609ac15d80b880e7076c14682430406013c02c89c307d20804495814b0cd6002c3ea82f5069a1274264898f00e602e440e82a112e2136a148c243051a270c2c787f90b1e1a5c121828d13860fa42c783870b1223342be86d90a960a422bec1db051a090c101805907f21cfc3ea42918cde184c0ed828d048608041ec8099052115e60ed828d0402080c31c897f00be15de5448872895f0a342df436989ce21ea1b0c7d10a1e0d8425742238b16268c1118564823f047c1b4455b846e064208fc761023d0cc6154822903960cc228fcac9002d13ee2c688ec89d3279421381a3134512b61c088a288cf109c1d84461884e1c6a22ec4f70bc510de06f843688b323a453184ba8237126c006832681b311d423e80d90235115e3d58538889f0e5c17b83b50d6e128a215cb7b00060e1a211c4e510fd10864e886c4883f09ac13280ff12f5106e1508265082b243c4a38b5088170aa435d4387870e21b21fdc89f002d0fae4a388ca87cb119c51382668267109c09943e3864a0b3a1efc82b16a215c20bbc1e702ed047e2b384fb10ad03de07b811e878f1b9c37786f907f61b8a1b4c5650ac60a3c42b433184fe102a191c6b7151d0c063e5805d0ac21924176c2f9076d0ba629982e885b31174001846080f7001c03d42b78996127213dc56306a611fa129c36906ea11f2125c3970732002a04bc05f048629dc04b42478b1e15942b182238856192210ac1db0406273402f8a58841f17f40c841e9826e14cc16584b90a2e134c49d802283cb) (ReplayFast.packedGroup 6 0x13400086288277176440487c8825b15ac4cb8443055e105208cc54b0a16111441e40df90460fa206cc44f165d022642c829308622164335814d0112081c59782f70945022642c814d086219ac1d684a280f706bc1f4869080df003c34d400789f6001a019c5090a0d001e037812d00de03640e080890b1a16942a0807b092e0e3406f82c7048a03e42cd847d085a109c18e8091000e1fec01980350a6901ee1c6858d0a82089c2d284bf00de03640e085030d32000c06f82c701f211f41bc869f0cda01ec3ed8499087103662c68584811301bc2c680890b0a0704485408980de163400f837f04a60364044854080df0d9c2c682bf00de1f042a0813b0d32089c03d8119048e1b1208cc58d057e01bc3e085a50a82133409d8699044e01ec08c82470e0d0466240858d057e1a440e982a10b1a1504113813b00061a5433b84b70716276a03dc69100f60a841b3407b958e19942fe868f0ffa19da037c58d0a82134c27b832f0c4a2a7c011824503721694001817d00de1cfc35b811901b611fc18e809100f61fb427144f78b1a13dc53e82bf0d32000c346869b0d3e1a54240866d071616ec32f87390d3d13de2c682bf09a6214a15fc5830b020afc0e344d38b1a037a046c75f076e023413d44b78a9e0e3434844978b1a091a237c4010f5d0ab60f0883912da092c4e78183066a2ba40118ab310c503a615680e888bf08f43d94447931a155a214c7d10a1e26021e7c2a90ab5044622382ad0ae502ae03880ab0222127a1b1c23f03b2059410e87950207040c03a43238b1220ea0a7c12f029d037e06f83668477159c19189c080df05f427f819b09b901562a688cf11a614ac2948395083a0d8c36680550ad208ec037862d08cd08ee20e856904de0e5436784c711fe2d141e78339046e08ea1e7c043168a0f4c19c823b94661a9202ac4e500aa1cfc3678bc3098e19ec11d87290ca218ac24782eb0f410d8e46788d30a9a15ac20e84630a6e0f3c47f867b00b61cfc55f41ad86c606b42de441b965e081a1fbc8bf0296092a1f9c34503661d221f1c2ad10b90f0628682ab0ae10e7611b87290f521ce21cdc58b01be28840e385848707131c35f437387622764028432f8b12160a18fc24b0a69083e114820e861f15ac2ba42b983a625120f2c83b0e2102e621381e4815f078415c40a98a26136a005c0a90015028e051800a80cf02bc005405180a2002a019c033001500fe01f800a806b00d400540318062002a01dc03b00150096012800a800f001c0334005800a02e203ac00500e901de0028076858b19f433f827d0d1107d6200869283d313cc023870b03d20f2c34441e989e6011c38581e915810416010801d05b204120f4c4f3008e1c2c4828ae703bf016c21487e28263110c35d404783d2077c02340b58ade22cc581404789e61a7c05a868d026207a434984cf143a01c427984e500360b1431082270d2a0b2c33b84010cca011c13f86190bee07d447783a4858b0e141c488390d9504c609886a083d304c416281e884b7096c38742c5842a1a82148c6350d450856154868e83d313cc05a8131120a07a403886f109ca0a420f4c2fd0c4223b412287e70b2504c609884fb11ad04c609881df943a133c17e800d02d70d9452d413189f602d4038890509ea133c31082fd14b6091447b84a1072e016c09883b70d6e034c2db832f063e295c187837309c504a63bd807681bf28841628214816b02d427d80df03ba077c0058533120a05ac02f872681bf02d427a81e901be04a44e5838d07360e0c0a5893711862b7c0b7439b8a36146426a8023058209921c6c58d06ce0b0415f82148253133c094438382a61a021b3c58d0b0a160c096c51b038d04a605a85a501be07a405a84f5065e0d9c094812c86cf13d405a81e9065e037c0068367118a27521b3c0df001a02d452a89d4865f0e0c1b3812914a9054e3bc88250015037e12180de816b02d40ed815303d308fc58e87d682a702d40ed84f5112600344e5807109ee241427984e503d2054c19782a1083620740c089d3014a008c58a849b092e0dfc193432f8de20a4635082910a0a15c433787a705971a7c3498a4f0d290a4638386c10dbe2abc30b8a44819b033408a83e282a7017c2148153162907a605a84f51396069c44981e90d021de432141e9905e02d20d3c1db0306052c43a8adf0bb502d605a84f3033a06962c988ec816b13cc03884e5099e02d42a140df963a150a05ac6f1047e1054350869f016a037634984010d2902d65c28a2e815723f44a640798b2620ea038c4f700e20e5453c871a80e3235c02ac95300ca000c02a84f300e2139405a805509e601c4516807915ce2ccc27280aa816b1c2c38686d30e0a02ae2828a42814f117c45686d480ab0154053833d09a602ac05a80228157029c269805509ee1734482811508a2293409784cb09420f0425b40a780aa13dc03880a70156138c4888a4c815714541168022814f05fc204405589ee01c448280a70156002c02a859e81570e5419f82f70521029e05381a50015029e032807100060e74582853480cb13dc2e68071120a13cc0328005073a02ac1f8857d007a20b429a883b006611bc14c80e080cb13dc2e6806500160e6c4f4833f174215f401e84c903761022032c0710006241427a80a700ca07740a589c9048608fc16480dd007a)) (q (ReplayFast.packedGroup 6 0x2014c7a70a9209dc2ab8405142a0d1c30181cd013602ba00cc6030bea1e9c2a48277039a28542ab8347012208dc3c981ef110606542d385b90baa172c2f880bd00520064050827d012a042a00cc019054a248441f40cd810a187205ec54904ee073412889ad0362248204ac3cb012302543d3854904ee01342ab8a1500060bd427380910dfd025602687a70a9209dc2ab80030dda101450a8347050a16e42f885a70b9609f430185f5039a08d400081f3012a02be051861c8157139c36e4095812a118c001804d01561e9c2a482770aae28541a385f5046e1cc4441819507161042055c38b0dd9029e021838507610256001804d0f4e152413b8557118e02544528551078e07ac468809081370f5447d8125135902563d38a0e809b013404a87a7142a026c00384e70de6238c37440a3832a2a6c042404d809a1a8204dc04d00d9025604a87a70a9209dc02686a10aae0fe4003855100060f1c4ec890d142a0d1c272824d03d60a6430185f5039a0a145bb824b020a048404d8227048207bc441877d008616e417f85f104ea188c0b8813502f2026412780170542038407b82248137092c48680030136178c13a8aa105fe087409784a2813705c409a8833049d025602686030bea1e9c2a48277039a1a840368a150aae001c2728347050a025451c81ee812b15242ab8551078e0fe44ec824d008603241db83b10b72169c17f824b0be2175413a81210c4605c4014824f012a03b43cc80a080d30064050404d8f4e25a430182a70fb2031444e8347107e073449485f50a9209dc03480290b7216d42d885e10be217242e787390136213c11a804d08de0e8c050801902e6187204dc125028901a60f981250b721ce4034409185fa1df2042c48d024d01ee17e83b707f20d9c2514071880a115a036c0030d4101a62f0814480cb2f3c2b1404b801209d201fc76715da0fd45e2817c807b120c04f809b12260cac3994037806e00841c780370b26079201bc03d004227d400684cd0fae20ec12b803f0a0612e401b83e912460b2429a812902c62a540eb829b07da0f9c1938473021100de350803f0a0600f401089f5099a1f5c0178693006e1a4c1c3804b097201a4221806509ce2e6a034c3c50cfd01962218401025a22bc2a9816906520604204403f807a00844fa84cd0fae00bc3508631007e014c025869280a715bc01a8570809719bc3d383cd09ce0b2a01fc6a10c6200bc1f4869107be19bc3d38ac70d3100f601780210d4200f4225804b170a15bc33787a70d3e00fc34c404b80421a8401e860f0c2e110c00786ee807f003c2738aaf109500be37883e9014d009626780470831008601f802f004201ec2678025007a0fa403880ab05321fc415b89b70ece181c0a4885505f6137400b83ed07c2145c0708079022a075a012c02f00f61a84012869115fe2b4400d86a90802110c51f402580f61bc401f820b004200bc26786a1107207841cf841911ee1394023890505e2002c012803b015e075c07182bb04da099c26a826f01ae23a4084830308761a4c1c3804b0ade06d401b85550cca186c1e283bf0a1601b2025c66f0f4e15545ef82c4807f00bc01082450c4100d6221840a805f133c03d8307005e133c0a5849f00ca1592017c4cf00f61f5c01784150d220084006804b010a188429e8257114e1a84491845906160c3452b803f00a6081c01a814d002e028c0118517037620c426e815709ca01a437786c503a6202a034c8a707d604c4520405383fa014c482849e806b00340258257006900fe350826f03f210dc250849f0622139448280d708ee10ec3ef8bdf0a7500d6103814d10aa005c08d847108e60382017c4cf00420034025807b0fae021435083e9105e0e144e581a708b20c0c1858025006a00fc017404b87020bec193402f8de2095c45381eb139600bc099832504ce005c0b482a1019a02f452680e10a0613541fc82b705d618c42b886750b5a19c430d8619155a1e5c275806900962232034c04b0cfa1ae403483be80970e942d385cb078a012a042c047099e127c24e814d0296024417d801705e2016404289cb00162072042c07b0109024601e886502e90216348803d0d421a7c34d80dd0a0a2e2a010c4cf010a27d4023803d093e127417d82f1112609d442a89ab00422192042c07b099e107c03c808506fe084c0b0830d0a2a0dda042c41f143a133c042883111ea1a8458b83e90be621944be8168810b107c2678a1d00f601e4042830b0a2e008c08b8b2307d22cd41cf803511ee291c18a8090810b116425d88e9010a04dc2f3822d0ba5107e2678047007a106620f849e80f7133c20c807b0cf213cc20fc607093a17ac270407b883211ec03d4419909a114c34043e5896a29aa12bc1d904ae2cba1c6c24315c10de61cb83b1075e016c39f875c80ff017403f436789ca1562028c0510761094e41c81e1104a092c0c182750bc6094a18ec0ff00090b1e0ed815303061d5c2db40df83c2037a13ac4dd09c20dbc1a042538772025a104c691000e24520dec8bd0a4104ce132841f0bb606f425c40f3883200f204bcae904c902362c78541084e04cc13a808d01e5024e1218097012507065338706823f163c08f417d82fa0c941f883f506da008a0bec0b30ee9036649a83e480ff03640a6807f0766080c17b8b2e81b3081406c82088003) (q (ReplayFast.packedGroup 6 0x168205dc431017505d639f855f150d052e2798179029628cc17f892c820321d45b0810101a200120a8c9cb05fe128c0a581ff02a104ae11e807e803303ac00c404d84960204026403f8496020401f406784fe083c0e5812a801706040bd806700460ccc19d800a82d30174176414f84961eb401f412d890210a41f94123838e165a07bc1e71775034e2658a5b05fa105c26584a10f9e0e641ca814f0c0e293428180f7025a0edc2128359086a144c29984e507f2109435b80d311d606bc13586d7102e1b5207bc4cb0f9e03dc29984cb05fa105c2508399029e2934303824b143224d406d826b0a262c8a07bc05b120903b627084dd14760dbc50f404d84960ebc1d882f9169100fe125804c805318fc20e80290eb600fa014c41d0052157c4ca40e78a4600cc16880e705a903664f984ab0b6a048c4c140c18cea16b423540a78cd6016c09640a181b20ec41d98355086a034c3bb406f800e05a2010c18310ea0ee4025401b814e006c37e800700de1a8200dc0070d42029c01085510036129c05084130181006e00386a100361a44053802103d6154407683950496094c0c1835112f22012076c0070d42006c41c869081831a841548695071603da053c021000e1a840f58551014e006c34880c102e9029e01080070d42006c34880c1014e1a6a060c0c1062d029e00386a1004209fc34a80a707f2110c4c940a78d421a3c050c2a90662029c07b40218142001c01040a1805e1544003844a8093044402485bc806f0714140402f8742235400380210aa20e8446a8007006e1a3446a8007005e236c348402f91aa001c3508551074200dc1f48695005e03b40f088d5000e1a841d083e90d2a10041c48551005e028432f879b0c22110c4cb89b307ae0f6415085030652026426d826706a225e2076c4010142197c3cd844301d905b60b6816f09da06fc46141918652273a08fc87503060c74135402580060092057c69f0b1e18bc4cd84cf023e1f6c2cc868d000e02bc0c886a10d1e1a6434d82a903961204282801b0ae21a44338808d070e170a08fc69f035a07dc08f8208835b163c2a08247048905a63108a9102d104763a385f90a21040e0db811c81f70af446140eb83ba27b202bc4c90a26237c02b88e91062222c52b84db0c3e138c4fe80eb14bd033e001869481731a5c05c84410d4102e634b8003087a1a52014c395083a2a0c05685ef0052040a045c55f084e036c0d1801704f60d4c23a80fb06ae0ebc1cb8a9708ea03ec06d801700ba022c14b84ad057e1e2445a407780ee2304213856880ef02e4460842700ee0c5c1d7824b079623044f2873f00b6033c092867f0d1616dc394844311ce19ea03bc8c109ca02e44f2842705d60eac177873f0af2016c5a380cf01aa04942db84c70e521944327862b0f361d04247852916ee10541648077045622bc1ef843b0a0611dc3d1810906fe2a342ee40b9918206b406d84610cd602e41ca824b07ee0eac50c849d097e14e40bb864f0d521ad43cd895d0363245c4d941ad9182109c2b483cb0cd6016c33b4177825a010c1d484a30ad204f41378a090a7102ee2178859083a1d7c05d817682f310bc42c841d02f2012a0d3c24b0761064635086f1023e233a0bec50b0e6505a601084cf02d105d6023825282e70ba43ad41718b8217940ae416b835a16c206ec1e301b905a617e816a82c7076c0c1831e82c31f6c0348300811f0bf4310871b099e0d9404783b682b7021c1db415184960ed20a4c1d908bd01fe02e807f1212092a0a2c80706c6092a0a0c51509c504de2ae8b3b0e7d04c616c802315b21612096c3b70766216424a824a811f023c00641278f76092a092c3cb0d05046e59b83950f8a0cfc49d8a7902f62ce40d18964822f0fe404041158e2a2052060c395018103ce110821f02ae03ca085c90d028e08f45d3898e820b1bdc561843d00061bb2081c39502f903f61c586a881e70a8407940f7845206442fe814081e72cf4503400f8d36003c34c40ed842a15ca070c9cf069a012a06ec22102060872066caa304390316271836d0bb902f60ad869a80d32cbc299805d00d102be2c780f2814b12fc24e871680cf060c0bd8067014a0cdc00b40a186be212a04dc0151221025604483b505fe0bdc324841a8017002c00b4091921a0bbc257408185de0eba034c2ef0765013657983b0808b0cfc4ca8b390b9900b600b84250f7d00a619f875a8033092c4c540018c0617d43d3854904ee073450a8557050a0d1c01483a100321014016884f03e6169c2dc85cb0be20204000402d8032180c3d382770a920a142ab8a15068e10142dc85f1017a0f542f081cd0199006604a824d03d6013400c8b0080531e9c026809b00321b840a885e90b9e1524406870d005209dc2ab8a150c0617d40e6802d03e60e8c02280690c3a0244128409b805202563d38a1509ce152414282770aae180c04a802d018a26b405e8125130617b2016c7a7142a139c2a482770aae0d1c1428603039a169c2dc80a30baa17842f8861d028a02f4016812516e101a63d38549101a09dc2ab8a150c0607341d180450c3a02840768068812b09dc2fa81eb11a2213a048c2b1056605cc07e4069907e1f64034817280531e9c2a48277009a155c50a8347050a180c2fa81cd07a209f420282f50b4e16e42da85cb0be200a442781f30472) (ReplayFast.packedGroup 6 0x760038013003a08fc347824300361a4405786a10cee1a6415c894f158d007600380131645006e057819d01a6006c3464013803a02bc01780130d25007646b801380a2004c0148503006a0e141ca8695049621d45b080d10132011400e80790e7e1a8447589cf0a96014c194893d0cdd0076009803504960e5401080450d3e02e401a83950d2a151c009824b16c221d404c826f02020e14014850300a200742c286a1061e19bc3d3861300de06441ee401d802600d41258875139601141ca80df0052014400e83570b26144c1db81ff02da03da00ec013006a092c5b08395139e21d40688005003e219406f801d005201441db81fb03fe150c07b84b102dd0116009803504962d841ca887501a2001407a80df0202023423b802113960d4c1a489ce80432d8443a80d1004100d659a804b00262094131803509c20b7c02289b512650116025882504c600d427082df066e0ca450d8047013201141d786950052140c1fc843500f21a84466854b07b617142b7404580962094131803509c20b7c1d98043008900d6025882504c600a4281801300a2139404089b506b21cfc02b869f07f2013c003859f0d42205c01a8aac80af004c025882504c602044da873f06b21394014850300860eb4027831700b1013e34f83f9017210d440b806c809700a40098b350096135413481a30d6e0ebc179890080972cd4412805700960ecc179804f002d012e50d801300522cd4023869500ae20940ed81c905ae140c028868f0086282c02280650d3e02e42a3804b02f6136400b834305e605cc1d7876b06060fe4047851305b61ab435784c100c1023e18185030d421a3c1c5869f0a8e0c3c338866f102e0a7c30d85c30c26065c55c83bf07b2121403580c30e85012e13484e10f1e012a023c0470e89019631f83790ac221dc42c4045904a00a4281804500b31a5404680070de21a8422185af03b601443478a51015e076c028868f13fe1a3202bcb3505de227a027c75b05be2ce2014c029009e1d6c00988c302f6092c02b84db0e5a0cdc1fd40578052013c131875b0026230c023818104960144032802300b20b7402b808d065e06b439f845b076a0de406a81290211015e027875b00b20b7400988c304960ebc027875b00b20b7401480131186011c0bd824b084a015a032c04f0eb60c2402cc02909ae013c3ad82ef05d1015e1d788a106b20d3426d404f8026230c18f4047830205ec08d860d14f2008c1b6893f15de098c4f740298026230c0148047080e1d6a023c82515da09b2014c013118600a40238825006209b2023c0470026230c125875b09c6012e16f83ae808f00a402186950026014434783f9136a011c00b84dd03461cfc132869f086a076c00384e30d42028431a80ba808f0d641a684de8053004c02389b50051011e00988c3034d00a600988c304962cd43aa86630765004e014825f063e00a41308a1b072a097c412831d002609d407f805100ca1774062805900f2011a014c029009e023c0c185b701be015c02589cf11362b542f1834b06922b6c1dc852112be0f940794057811e16dc3b084e504de060c004804f00520a844bc80e101fa2b6c28c80c5008f0d4402b804681fb1a7c05c87df0d41038604785b70ec2013c4bc802903060024028800700b217740328a3b01a60d4206fc1830d6e0382047c08f104a097412a80290d2a0a8406f808d0c7e01e446686a10a9615cc337861301fa0fe42ae84e106520e2c1eb40fd950603e6008804c81bf023c412825d04960a84028869f01be138c270850300ca139416086a1022e2ab206fc69f011e2094125804f00520a84028868f05be0cec56d86a1095e0ecc1fc804301770ca434a8547014203f42218601132d02862a382da811f092c59a40798b1218fa027c0290d2a013c34f85470542014441783850496058c2db826f13960a2c16385030f0a019407c82c10d4215c433787a70c2601bc07089cf02a20ca41a4847701720f5c43788a480df108c34f40658e9a25ea014c3950236000c1508051059e25ec01483f5067e2cd2014c0030d420e5450d80290d3e15141fc841314f22de409c826f0aae197c3cd806480a3037c0284065817215ca028c1b500a2092c41c405180a201bc15e8007036a078405d887503061e3a028c06f057a0784032805101f621d45b081830e9a034455987b1004325e40104051836a01bc0f0882500ca0af4003824b00a2201c050406f836a0784037831e80a3092c028406f80de1a7c0da81e1017601e4069808e80f301e40da81e100de1a7c05d804f01e703dc51b81d502a901e6037869f015e1a54350854b036a07840b281350a6a0e144758079023e0abc076866f0ec2184c43a85b70436086404c83dd0652138c281869b01e61a6208fc6470d3101e603781b503c21a7c0b280bb011d01be03c806f0aa21a8408f86fb0b2623841e48684823f154403781a480f3154403c806f823e01bc34c80d3036901be0378699023f1a84245800f09ce122c0da86950a96078408f87d7028a12fc22f82cd00ba09bc144813d0c721094458411f8aa206d40f082ad0a6a0d441258979023d06d60da81bb8d3e00bc34941b785ca12cc01d8224836b154405788d680cb1624032404d90b2013204ac3b5012a0bfc24d8a3281830a9c0608465116506b631f855d09ba05ec42c417983a2)))) (q (q (ReplayFast.packedGroup 6 0x109c00f80910a690106150815a807706c435a401f803e162c21384e913ca033c026808b076e002417c85ff00c6005c08280d708f211543a68040803f00a4350801f0022001c21380530076012c429841500ae02ec023899680af109c233804300b62a0c137807907a5012e008800706f21d6c02b80bb0496152c2218183055e19c42fb85a90a7212fc04f811f0266072c3af804b05d9015e31f87bf026e2a0201dc01f00a601f40088007084e118c35682910e52194432786590c061e6c2d6803b089202ec23387bf00b62a0c39f826f0ebe0394169869110a60f0405f825080a70044003846101a60bf40ef866b00ad012e021894b00ed011e33885a900f214e201dc291132d007e0088007003e014c03986a10096072c02384270ee617ec2fe85f50ce2265c05d84670086022401d81ee803f0044003801f08c2034c17e84f300af02040bb868c803f1a8400880570c9e007c3cd842701aa10544cb40d58a9602241d8824b08860aba044c9350112036c1478a190099022654185b701f1007e3a0879b084e004405d83af08ce0bbc49a810101fa035421d80e30046007c0348055115d007e00f875b0649015e56984c70149007e05d84270ebe048c3c185ff12aa0402008c0570c9210bc0b480570022022429f40118a7e007c0ec80570c9210bc14a829305f200b40a783b7104a13e40fd801102ca04d4076410d8cf61814345401f8a7e007c02b80898c9210bc14a858b06fa088a00fc057051a1054324842f025200a4086801f0d42265c33880a50b521ca2034c68b01121b1a00fc649085e0a3405d80c3003e01a2044c22f0dad01a6217811c80af00a402b84271181015e02b806900ba081c09e8089005204342b483b709ca0bac0a2405780ae109c29f405782722a0c02f856909ca24c411d8029021a015c23383b702ea0bac09e814580f2050634c85ab092504fe19a81408273279429f4131904a2b9410341298296053c324410d80522304086842702d20614014410d805204343248149030903760b280dc824702ec08e8935020203f41a5846c823b02ec1d8411b85de085a08bc50d02f9038606a80e101fd044606f810f81761c6a07ac01d00a21c1c04987bc81cb2a0402a40a981ea03f204dc23d125500ee1388690804b0194101401f81fe2cfc080401181ba00ec110400389ca1a340ec851309ba000c0b382c3127205fc0db85348007139428980030022208415e800b0f6a0092008c51309ba02a40ec80cf06e2009429a82e700222a8c072810501362d0a008c51309ba02a40ec836d14aa0ccc19a8a5f1466054c00884328007139428984dd015207640018aab038e007c011892f06d60cd452f89ab097a066c10c82008007144c2c58a9f0006267a086c71f0051042605d80df01fd022e0458a8a820f0db4190400b9136002a044c3f7011100161e88004820b0f441a0410187ea1a5207fc3ef0d2903f61f8869481eb2bb434a40ad815a1a52059c0b30d29038e228869481c3113434a40df88261a5206ac33d0d29031619f869481870ce434a40bd8ece1a5205dc3950d2902e62a8801d0ca502c62a8801d0fe9022e04589e48093152c024409596d600f2044c089012902be2a58110812f078404b40a5824a00f2050cbbd008902160ca8084813f0e0c029404f85c2013a04ec71d009d0266390804a81271acc11b8050811f13142554007800e1472046c0070209020600380a480f3001c0584073800e2ca2037c007176501b60038b0680d7001c5804065800e0922030c0070b21016600386f680af001c2ca4053800e1b0a028c0070e15013e00386e08097001c3584047800e1a1a022c0070e0900f600386fe806b001c2684033875e0bac53d402f8e2a2bf2001c003108a041c0e387c30372062c20482e30bb900a6003869c804f001c3a54025800e165a010c47f1181002e26e800b09b5007e003899f0246237a00ec01d0d2a151c34f401d80061a842a2869e8027001c588400f901e001e01481b50042034c00e868d003a004c348801f000e000c007868f14a20a8c34a854f10a609c4012810d05a202e434c81c503860e2c013869f030e0ff40d5857b0aa6121401e4027803e00842c48576804b008400986910c160004191869e80431a6c00e80130d22007c0018695036a0e84347800f094a009c34f843f004a0082013c01f0d1e1294009869100061a542a7801d000e06d41d08853001e16242d180630262038c312868d0a06294434c838b07921204013861d0a6201ac3198159017a1cd44404027890209c4151854f0fee04742fd810f0bea18742c38393027d008600f868f001e007452880130d220a8c2a7885309320ff43cc868d1082111c16d8665004e043c34c85f700e60e4409f401f8042007c4fb88e10052000c34a85890d361a7c00380b9001e0ff400986910f5e197c30886670c8219942a784bf07160ffc1ec809d013e00bc0e685c3090e12242d0859d00660dec4f985b4805f0074346402980261a44003801d035d008631d801e803b007400fc525001d0076121801d003e15042c4805d0486150c0038093002601a418d87b3040a29bc1db401f803a1f6c2c481ba803b0074003838c803b003c0b085c680372b1c379400f8d2e001e057802f0d2602bc00386a100360074113800e803b02bc00386a100360074007c837001d) (ReplayFast.packedGroup 6 0x9cc06080db147d00b61e580bc8027000417f801509ea049c0164011802202cc04580af013e130c29c864f0f3622cc0a2843b01e2004c00080bb01be04240628b2480231a8400886fd164e04e2008c02f0da22dfc38a82730a7220d400886510c9e00cc06087a70f3609e44f5899709de1042017c481098614e432886570c9e18ac3d386370f3601c40178039166500be26185390c9e1e6c24086570c6e194431587a700e200bc01cc04100aa00ce15380f2805f000426185390c9e1e6c24086570c6e06cc328862b0f4e01c41a2812d0092015405d828302360fe44eb8af8804700fc000401184e614e441a86510c9e1964079840d0f4e1e6c2d68279116620ac035816b05a1002e05c84e707f200ca003c1eb000300a41e1869300fa034c01480770d36002c346827f0002001c03e848b019e131453a80810236194432b8659080a1e9c2fa86410c6e16b406a80cb0b6a004401181ed01460362011c52f005e0c142544001805200040098001145a002c067868d0ad610ac13f8237098a29d4040811b0ca2195c32c84050f4e17d431b85ad01aa032c2da80110c7a00bc04480c88003002c346823700fa033c01c80010166022c53a8271039a0e2c32880c90bea07a43f983ba8003002c346823700fa00e401186d100021944026402380161a3413f823700fa033c2628a750102046c32886570cb210143d385f5010e18dc2d680d5002216d431e80228073078415e80cf104a20e412580fb10ea2d8428c810d01a2041428f400b8052002c003807d091600e405786b50e121b1c2628a7504fe072c32886570cb2046c42d80530f4e18dc2d680d5019613ac00885b510f2260a01cc00b000e048c0ad807d0916011423180390d822e3c1e785f70bfa019c3fb80730c1100e613f80070a0a131453a8037027200e4076811b0ca2195c155840d081e1e9c2fa86370b6a03bc06585df095202141dd403984fe001c2628a75006e04e408d86510cae193c32c82a90f4e18dc3cd85ad00a213ac065400b80161a82011c02f007207b4021813d00f500460cc80e7018e16ca005c00b016a002c025800b0416004429c83c301390046011804508c628b432887a701aa19642d6864f0f36195c31b85f50b52131413f80b101960d1c02880e300222802011c0990d5e1a9c29c803702720aac32886570c9e1e9c31b879b022e038c43885b5026e04742f2805a802304dc05183ba8017011401d8093016604cc03e81390022039421d81e1088602ec06f80ff01fa07a40708023018a02b400589c7007a03e40de403b91a2016435780990a7204e432782a70f361a940f0803b00db02ec29a40598742082c0228463046e013432886570c9e19643d386370f3616b406a80b101960d1c34d805184fe01ac0948505098a012420880530a5e073c047813702e1011635088c100da235c022850500b20144037808d021e0a7a091c123029d056e3578291027105661258372821f0fe41fe810e82af0f0c08886de82ab2b3c08888c0809b1cac34d4023809a0384011414f827202ca0a5c6cf06d21b320a2c0e5132d03d60698026816b0f0c05a4011802203d2049c011012504560088350803b007408a413b803a205203dc01d00f504e600e879e826f00742144135802229ba099c011038104b600e83e2825300741e040838022020a091c01104b5047600e83608237007422b41198022108208bc01d0341043600883b8820f00741574103803a1952080c01d173503e6008818881e700744fc40f180222af2036c01100d903b600e883c81d300443ff40e580222c62071c01d13f5036e00e846881ab007414240cb803a1cda064c01d0c3902fe00e88ae80c3004403040518022014205ec0110d1102d600886e28167004438340af80221c3a054c0110539029e0088500813f00443804091803a1552045c0110da9022605181ec810f00743304071803a13c42aa81930921012600e85390c9e1e6c02485b1050601c2040c01d09d6100c40a407d8d1a01dc34c801d073901de008869e80e71e6c00e83bd0fb9019e154806680c7007405c84e70e5219443d385550196193c3cd82b50cae19042638119080601cc00e80b908061ca4327879b056a1d0432b86410ca2184c27384c70326063c3c085270a5a14bc24180f100c6170430a89130bca0cb40af820d042215b446e4073815e16cc031406b803a03a2031c01d0e66045c1ae88e480b712240ae4055803a04b2029c01d050e115c06483d280270044009401d8022007200fc0bb003d013e28984dd02062932026c0b301c603f2025c2371781011e1e1804e802300a41e180110d2501062a683e2807b02f4054402f839e05e2008c0110051007e062811a8023230400f839b003e109c0088091008e092c01782fd076e125401e81df014e07c400b83a7070204bc1ad8087020e2ba201ec427005e0bf41db80470496004450c80db126100be023824b0176004401786a100d600f40088427003e0134022813b02ae03ca017c011008e092c05d801f084e014c02586a100aa110c02080b50ce216a40174041888602440b2807911a22bf441e864f0a061e6c25e84b9132e0c4c020404b80a6011c00880bb11a2012c327879b00af0f2c0864053808e1a84008824b0176007c213854b08860abc33885a9005e0136008816501e5012e39480a4808f)) (q (ReplayFast.packedGroup 5 0xbfc01d4039806200240298003005e004401c871f07f200ac1db865105d61e9c048826f0092015609e814080a7258c01984e70d3100464608011000501461e180aa80731c7c01c404185760102026c02f00d900060988000804b0094000404b81360002024c7e50001011e0a8800080330064000404582560002021c2c70001010605b8000807b2c54000400f801e000201dc9cb000100de02f800080630174000402f83b60002011c28b000100860fc8000803f0534000401b8002037c05d89d6802300041668149033e0a2c01b4003800606144b180010006006c4b1800100061c7c0ec8011044e017416681490c4e051c5018135015225640668bb91182071c433401b844e01fa008c9630002000c38f818502920b340cf80a901ae04d402e8061044e206c1db831900410026262869a8007000c03b40078002017407581588007004400180d312c5000e00f80cf0006001c01886510f4e040c200818c800f0004001801f0022144c03c80950a7219443d3810307f2008c0048b2f09ce0244137800f12fe051c26e84e3069e029a001c0070022007c28980cf000601e429c86510f4e024400d826f155600bc00081d90a26054c0a4880100ea0c343c8401f8076007c03c84e70129007e00f803d0063011c29c401f8076105400f8079012a14e4328864f0f4e1e6c2738091132e046411886d6803f0004008803b0176007c5978079012a14e4328864f0f4e1e6c3a0810307f2275c032806909ce02fc048843b04de03fc07e800f0406030c0898030807b19443d3802e8077258c00080790a7219443d3803b0c9e1e6c01e809104de052402b403d802201e429c86510f4e040c1fc802302ca139401e803f89ce029201ec00103b208f410e8a29044100ee05d8807000100e603c813a806f00042128169002d004603b89630002004446082fd006e1c6c1db812700be241201bc00103521092008c011019e047c29c86510f4e040c202840307f218ac0118121006e047c04a8ac7007100de08f85390ca21e9c08183f90046048400880cf080a100c315803700720f2c56386828073001c08f86d10d9e12043dc8071028500de000802300122cbc1668169021608f44bf812f014e178c066403380020bf402e891d076e092c09386b701d5006e081814b07fa006a017c9eb1665004600880b3015e039409c40118002004401780330e121b5c2628231106a1b1c20086e502562c6a019c02f00661b442eb804c806700bc2628139010200dc1558048805f00440aa80110066055c01740338066131429c864f0f360f0c49287c68067004426285390c9e1e6c088850501d100be3688b7f0dea) (q (ReplayFast.packedGroup 4 0x3d400240018012258c0058005000e000c01788c1001a003c01280370026005c00f8000801f00bc15e8875063d003601d80230025002e00580070309002e002800701ea001c58d8007004e001c05085390c9e1e6c00288c10bb20442002c005000e00b2002c007004e000c005800d019e00bc0228513063e0454461804305820012006c007004e002c003800d0022003c58d4011800600bc003831f0306059406e813f01ee008404b400f800e0494003823300c61a3a006c04d0005002e00880cf000e002c0c2805103ea0072000c02f001e0af443a824b0001002e01a8007001a061401586510c56005434c8007014228ac00582eb06c90056003803e8023001c1e58082800f01dc4b18007006601e2003c96300220054001802f00621c7c29c813b0ca20fe43d383b701220bac1378049000e0152008c01112c5005601c88c100061394020801b009600540278ace802b00c400c8015003e00f200cc019084a011a025c0030072006c2728703008a014200dc9630082139c00d88c1000600c438f85390c9e1e6c02584431366041c281824b08ba262a025c44302010106001803900821394029804b12da09641ba405380220142022c02f0a26226c18f401b8786230400d86928073258c0048053000600c401c80450e3e04ec1fc8007076e) (ReplayFast.packedGroup 0 0x148001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462629 : (runProg 6 (evenMask 217) (s2462629,get4 s2462629 0) p2462629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h32 h44 h53 h56 h58 h59 h64 h84 h96 h100 h107 h113 h120 h122 h123 h125
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3905 u20 20) u84 84)
  have u66 := (R (R Z3906 u20 20) u84 84)
  have u3 := (R (R Z3945 u20 20) u84 84)
  have u67 := (R (R Z3946 u20 20) u84 84)
  have u8 := (R (R Z3981 u20 20) u84 84)
  have u72 := (R (R Z3982 u20 20) u84 84)
  have u43 := (R (R (R Z4038 u20 20) u84 84) u107 107)
  have u117 := (R (R (R Z4043 u20 20) u53 53) u84 84)
  have good : Claims4 f s2462629 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1317 u122 122),Z2335,Z3589⟩,⟨(R u44 Z543 44),(R u32 Z1496 32),(R u57 Z2490 57),Z4024⟩,⟨(R u71 Z727 71),(R Z1744 u66 66),(R Z2805 u120 120),Z4151⟩,⟨(R u117 Z1045 117),(R u100 Z2048 100),(R (R Z3258 u123 123) u125 125),(R u117 Z1045 117)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1372 u123 123),Z2363,Z3739⟩,⟨(R Z602 u5 5),Z1534,(R (R Z2591 u113 113) u122 122),(R (R Z4047 u20 20) u84 84)⟩,⟨Z792,(R (R u100 Z1847 100) u108 108),(R Z2857 u120 120),Z792⟩,⟨(R u70 Z1102 70),Z2117,Z3321,(R u70 Z1102 70)⟩⟩,⟨⟨Z417,Z1411,(R u43 Z2388 43),Z3829⟩,⟨(R u6 Z638 6),Z1576,(R u56 Z2648 56),Z4071⟩,⟨Z863,(R Z1900 u69 69),(R (R (R Z3101 u108 108) u122 122) u123 123),Z863⟩,⟨(R u71 Z1156 71),(R u44 (R u43 Z2224 43) 44),Z3385,(R u71 Z1156 71)⟩⟩,⟨⟨(R Z468 u66 66),Z1468,(R Z2433 u107 107),Z3874⟩,⟨Z682,(R u65 Z1675 65),(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4120⟩,⟨Z935,(R u7 Z1976 7),Z3200,Z935⟩,⟨(R u121 Z1255 121),Z2307,Z3495,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1321 u122 122),Z2343,Z3614⟩,⟨Z559,Z1512,(R u57 Z2503 57),Z4030⟩,⟨Z735,(R u100 Z1773 100),(R u56 Z2813 56),Z4157⟩,⟨(R u6 Z1063 6),(R u57 Z2070 57),Z3291,(R u6 Z1063 6)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1376 32),Z2368,Z3775⟩,⟨Z612,(R u32 Z1541 32),(R Z2615 u59 59),Z4054⟩,⟨(R u1 Z804 1),Z1852,(R u57 Z2923 57),(R u1 Z804 1)⟩,⟨(R u7 Z1113 7),Z2150,Z3333,(R u7 Z1113 7)⟩⟩,⟨⟨Z440,(R (R Z1426 u84 84) u96 96),(R u43 Z2399 43),Z3837⟩,⟨(R u6 Z651 6),(R Z1582 u96 96),Z2675,Z4079⟩,⟨Z878,(R u70 Z1935 70),(R u57 Z3112 57),Z878⟩,⟨Z1216,(R u44 (R u43 Z2230 43) 44),Z3415,Z1216⟩⟩,⟨⟨(R u43 Z484 43),(R Z1478 u125 125),(R u44 Z2442 44),Z3879⟩,⟨(R u7 Z695 7),(R Z1687 u113 113),(R u56 Z2766 56),Z4133⟩,⟨(R (R Z945 u67 67) u84 84),(R u71 Z1994 71),(R (R Z3209 u122 122) u125 125),(R (R Z945 u67 67) u84 84)⟩,⟨(R u121 Z1261 121),Z2315,Z3517,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z1346 u59 59),Z2351,Z3620⟩,⟨(R Z575 u108 108),Z1517,(R Z2563 u58 58),(R (R Z4034 u20 20) u84 84)⟩,⟨(R u32 Z758 32),(R u100 Z1826 100),Z2824,(R u32 Z758 32)⟩,⟨(R u6 Z1073 6),(R u57 Z2081 57),(R (R Z3312 u96 96) u120 120),(R u6 Z1073 6)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1382 32),Z2374,Z3784⟩,⟨Z619,Z1549,Z2627,Z4060⟩,⟨(R u65 Z824 65),Z1880,(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z824 65)⟩,⟨(R u7 Z1124 7),(R (R Z2166 u108 108) u122 122),Z3372,(R u7 Z1124 7)⟩⟩,⟨⟨Z451,Z1451,Z2412,Z3859⟩,⟨(R u70 Z667 70),(R (R u32 Z1609 32) u64 64),(R (R Z2695 u84 84) u120 120),Z4084⟩,⟨(R (R Z894 u66 66) u84 84),(R u70 Z1944 70),Z3158,(R (R Z894 u66 66) u84 84)⟩,⟨(R u57 Z1226 57),Z2276,Z3443,(R u57 Z1226 57)⟩⟩,⟨⟨Z503,(R u32 Z1482 32),Z2475,Z3883⟩,⟨(R u7 Z704 7),(R u100 Z1722 100),Z2771,Z4139⟩,⟨Z1004,(R u71 Z2002 71),(R (R Z3233 u59 59) u64 64),Z1004⟩,⟨(R Z1293 u58 58),(R Z2325 u125 125),Z3524,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1353,Z2359,Z3710⟩,⟨Z580,(R Z1529 u96 96),Z2583,(R (R Z4041 u20 20) u84 84)⟩,⟨Z778,(R u100 Z1838 100),(R u117 Z2846 117),Z778⟩,⟨(R u70 Z1089 70),(R u121 Z2100 121),Z3317,(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z408 65),Z1391,Z2381,Z3823⟩,⟨(R Z628 u69 69),Z1571,(R (R Z2642 u113 113) u123 123),Z4066⟩,⟨(R u65 Z835 65),(R u117 Z1886 117),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u65 Z835 65)⟩,⟨(R u71 Z1150 71),(R u44 (R u43 Z2172 43) 44),Z3378,(R u71 Z1150 71)⟩⟩,⟨⟨Z459,Z1460,Z2424,Z3864⟩,⟨(R u70 Z674 70),(R u1 Z1649 1),(R u117 Z2742 117),Z4114⟩,⟨Z913,(R u70 Z1951 70),(R Z3183 u58 58),Z913⟩,⟨(R u121 Z1246 121),Z2299,Z3472,(R u121 Z1246 121)⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1490,(R Z2484 u108 108),Z4016⟩,⟨(R u71 Z720 71),(R u100 Z1730 100),(R u117 Z2787 117),Z4145⟩,⟨(R u117 Z1037 117),Z2011,Z3245,(R u117 Z1037 117)⟩,⟨Z1306,Z2329,Z3572,Z1306⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1318 u122 122),Z2337,Z3591⟩,⟨Z554,(R u32 Z1497 32),(R u57 Z2496 57),Z4025⟩,⟨(R u71 Z729 71),Z1746,Z2806,Z4152⟩,⟨(R u117 Z1048 117),(R (R Z2061 u72 72) u120 120),(R (R Z3259 u123 123) u125 125),(R u117 Z1048 117)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1373 u123 123),Z2365,Z3746⟩,⟨Z607,(R u32 Z1535 32),(R (R Z2592 u113 113) u122 122),Z4048⟩,⟨(R u1 Z795 1),(R (R u100 Z1849 100) u108 108),(R u56 Z2863 56),(R u1 Z795 1)⟩,⟨(R u70 Z1103 70),Z2124,Z3323,(R u70 Z1103 70)⟩⟩,⟨⟨Z421,Z1417,(R u43 Z2394 43),Z3830⟩,⟨(R u6 Z641 6),Z1578,Z2649,Z4074⟩,⟨(R (R Z866 u2 2) u20 20),Z1905,(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R Z866 u2 2) u20 20)⟩,⟨(R u56 (R u32 Z1172 32) 56),(R u44 (R u43 Z2226 43) 44),Z3386,(R u56 (R u32 Z1172 32) 56)⟩⟩,⟨⟨(R Z469 u66 66),Z1471,Z2435,Z3875⟩,⟨Z686,(R u65 Z1679 65),(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4121⟩,⟨Z937,(R u7 Z1978 7),(R (R Z3205 u122 122) u125 125),Z937⟩,⟨(R u121 Z1257 121),Z2309,Z3498,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1322,Z2345,Z3615⟩,⟨Z564,Z1513,Z2541,Z4031⟩,⟨Z739,(R u100 Z1775 100),(R u56 Z2814 56),Z4165⟩,⟨(R u6 Z1067 6),(R u57 (R u43 Z2076 43) 57),Z3293,(R u6 Z1067 6)⟩⟩,⟨⟨(R u1 Z379 1),Z1378,Z2369,Z3776⟩,⟨Z613,(R u32 Z1543 32),(R Z2616 u59 59),Z4055⟩,⟨(R u1 Z806 1),Z1854,(R u57 Z2925 57),(R u1 Z806 1)⟩,⟨(R u7 Z1116 7),Z2152,Z3335,(R u7 Z1116 7)⟩⟩,⟨⟨(R Z442 u2 2),(R (R Z1427 u84 84) u96 96),(R u43 Z2401 43),Z3841⟩,⟨(R u6 Z653 6),(R Z1583 u96 96),(R u100 Z2676 100),Z4081⟩,⟨Z880,(R u70 Z1938 70),(R u57 Z3117 57),Z880⟩,⟨(R u57 Z1220 57),(R u44 (R u43 Z2233 43) 44),Z3417,(R u57 Z1220 57)⟩⟩,⟨⟨(R u43 Z490 43),(R Z1479 u125 125),(R u44 Z2448 44),Z3880⟩,⟨(R u7 Z697 7),Z1693,(R u56 Z2767 56),Z4134⟩,⟨(R (R Z947 u67 67) u84 84),(R u71 Z1997 71),Z3211,(R (R Z947 u67 67) u84 84)⟩,⟨Z1269,Z2317,Z3519,Z1269⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1348 u59 59),Z2356,Z3623⟩,⟨(R Z577 u108 108),Z1525,(R Z2567 u58 58),(R (R Z4037 u20 20) u84 84)⟩,⟨(R Z761 u8 8),(R u100 Z1828 100),(R u117 Z2843 117),(R Z761 u8 8)⟩,⟨(R u6 Z1074 6),(R u57 Z2083 57),(R (R Z3314 u96 96) u120 120),(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z402 65),Z1385,Z2377,Z3786⟩,⟨Z622,Z1550,Z2630,Z4061⟩,⟨(R u65 Z826 65),(R u117 Z1881 117),(R u121 Z2944 121),(R u65 Z826 65)⟩,⟨(R u7 Z1127 7),(R (R Z2167 u108 108) u122 122),Z3373,(R u7 Z1127 7)⟩⟩,⟨⟨Z453,Z1453,Z2416,Z3860⟩,⟨(R u70 Z668 70),(R (R u32 Z1610 32) u64 64),(R u117 Z2729 117),Z4087⟩,⟨(R (R Z895 u66 66) u84 84),(R u70 Z1947 70),(R (R Z3179 u58 58) u64 64),(R (R Z895 u66 66) u84 84)⟩,⟨(R u57 Z1229 57),Z2280,Z3445,(R u57 Z1229 57)⟩⟩,⟨⟨Z506,(R u32 Z1485 32),Z2481,Z3885⟩,⟨(R u7 Z706 7),Z1724,(R u117 Z2784 117),Z4140⟩,⟨(R (R Z1027 u5 5) u53 53),(R u71 Z2003 71),(R (R Z3234 u59 59) u64 64),(R (R Z1027 u5 5) u53 53)⟩,⟨(R Z1294 u58 58),(R Z2326 u125 125),Z3563,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1365,Z2360,Z3719⟩,⟨Z590,(R Z1530 u96 96),Z2586,(R (R Z4042 u20 20) u84 84)⟩,⟨(R (R Z786 u72 72) u96 96),(R u100 Z1841 100),(R u117 Z2847 117),(R (R Z786 u72 72) u96 96)⟩,⟨(R u70 Z1091 70),(R u121 Z2107 121),Z3318,(R u70 Z1091 70)⟩⟩,⟨⟨(R u65 Z409 65),(R u32 Z1394 32),Z2382,Z3826⟩,⟨(R Z631 u69 69),Z1572,(R (R Z2644 u113 113) u123 123),Z4068⟩,⟨(R Z840 u113 113),(R u117 Z1890 117),Z3096,(R Z840 u113 113)⟩,⟨(R u71 Z1152 71),(R u44 (R u43 Z2175 43) 44),Z3380,(R u71 Z1152 71)⟩⟩,⟨⟨Z460,Z1462,(R Z2429 u107 107),Z3866⟩,⟨(R u70 Z676 70),Z1661,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z4115⟩,⟨Z916,Z1952,(R (R Z3184 u58 58) u64 64),Z916⟩,⟨(R u121 Z1249 121),Z2300,Z3473,(R u121 Z1249 121)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1491,Z2485,Z4018⟩,⟨(R u71 Z721 71),(R u100 Z1731 100),(R u117 Z2788 117),Z4146⟩,⟨(R u117 Z1039 117),(R u56 Z2025 56),Z3246,(R u117 Z1039 117)⟩,⟨Z1307,Z2330,Z3574,Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1319 u122 122),Z2339,Z3596⟩,⟨Z555,Z1499,(R u57 Z2497 57),Z4026⟩,⟨(R u71 Z730 71),(R u43 Z1760 43),(R u56 Z2811 56),Z4155⟩,⟨(R Z1051 u69 69),Z2064,(R (R Z3260 u123 123) u125 125),(R Z1051 u69 69)⟩⟩,⟨⟨Z368,(R Z1374 u123 123),Z2366,Z3756⟩,⟨Z609,(R u32 Z1537 32),Z2594,Z4049⟩,⟨(R u1 Z798 1),(R (R u100 Z1850 100) u108 108),(R (R u56 Z2880 56) u64 64),(R u1 Z798 1)⟩,⟨Z1105,(R Z2142 u58 58),Z3324,Z1105⟩⟩,⟨⟨Z431,(R (R Z1422 u84 84) u96 96),Z2396,Z3833⟩,⟨(R u6 Z642 6),Z1579,(R u56 Z2652 56),Z4075⟩,⟨(R (R Z868 u2 2) u20 20),(R u6 Z1923 6),(R u57 Z3106 57),(R (R Z868 u2 2) u20 20)⟩,⟨(R u56 (R u32 Z1178 32) 56),(R u44 (R u43 Z2227 43) 44),Z3388,(R u56 (R u32 Z1178 32) 56)⟩⟩,⟨⟨(R Z471 u66 66),(R Z1476 u125 125),(R u44 Z2436 44),Z3876⟩,⟨(R u7 Z688 7),(R u65 Z1681 65),Z2753,Z4122⟩,⟨Z939,(R u71 Z1991 71),(R (R Z3206 u122 122) u125 125),Z939⟩,⟨(R u121 Z1258 121),Z2311,Z3501,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R Z1344 u59 59),Z2346,Z3616⟩,⟨Z565,Z1514,Z2548,(R (R Z4032 u20 20) u84 84)⟩,⟨(R u32 Z749 32),(R u100 Z1778 100),(R u56 Z2815 56),Z4166⟩,⟨(R u6 Z1069 6),(R u57 (R u43 Z2078 43) 57),Z3296,(R u6 Z1069 6)⟩⟩,⟨⟨(R u1 Z386 1),Z1379,Z2371,Z3778⟩,⟨Z616,(R u32 Z1544 32),(R Z2618 u59 59),Z4056⟩,⟨(R u1 Z811 1),(R (R Z1875 u5 5) u53 53),(R u57 Z2926 57),(R u1 Z811 1)⟩,⟨(R u7 Z1120 7),Z2161,Z3339,(R u7 Z1120 7)⟩⟩,⟨⟨(R Z443 u2 2),Z1428,Z2410,Z3854⟩,⟨(R u70 Z661 70),(R Z1584 u96 96),(R u100 Z2681 100),Z4082⟩,⟨Z889,(R u70 Z1940 70),(R u57 Z3118 57),Z889⟩,⟨(R u57 Z1223 57),(R u44 Z2236 44),Z3427,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z495 u3 3),(R Z1480 u125 125),Z2464,Z3881⟩,⟨(R u7 Z700 7),Z1710,(R u56 Z2768 56),Z4137⟩,⟨(R (R Z948 u67 67) u84 84),(R u71 Z1999 71),Z3231,(R (R Z948 u67 67) u84 84)⟩,⟨(R Z1291 u58 58),Z2320,Z3521,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1349,Z2357,Z3663⟩,⟨(R Z578 u108 108),Z1526,Z2579,(R (R Z4039 u20 20) u84 84)⟩,⟨Z769,(R u100 Z1829 100),(R u117 Z2844 117),Z769⟩,⟨(R u6 Z1076 6),(R u121 Z2096 121),(R (R Z3315 u96 96) u120 120),(R u6 Z1076 6)⟩⟩,⟨⟨(R u65 Z403 65),(R u32 Z1387 32),Z2379,Z3787⟩,⟨Z625,Z1552,Z2639,Z4062⟩,⟨(R u65 Z830 65),Z1883,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u65 Z830 65)⟩,⟨(R u7 Z1130 7),(R Z2168 u122 122),Z3375,(R u7 Z1130 7)⟩⟩,⟨⟨Z454,Z1455,Z2418,Z3861⟩,⟨(R u70 Z670 70),(R (R u32 Z1613 32) u64 64),(R u117 Z2730 117),Z4088⟩,⟨(R (R Z897 u66 66) u84 84),(R u70 Z1949 70),(R (R Z3180 u58 58) u64 64),(R (R Z897 u66 66) u84 84)⟩,⟨(R u57 Z1234 57),Z2283,Z3446,(R u57 Z1234 57)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1487,(R Z2482 u108 108),Z3886⟩,⟨(R u71 Z714 71),Z1725,(R u117 Z2785 117),Z4141⟩,⟨(R u117 Z1034 117),(R u71 Z2004 71),(R (R Z3236 u59 59) u64 64),(R u117 Z1034 117)⟩,⟨(R Z1295 u58 58),(R Z2327 u125 125),Z3564,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1370 u123 123),Z2361,Z3733⟩,⟨Z596,(R Z1531 u96 96),(R (R Z2588 u113 113) u122 122),(R (R Z4045 u20 20) u84 84)⟩,⟨(R (R Z789 u72 72) u96 96),(R u100 Z1844 100),Z2849,(R (R Z789 u72 72) u96 96)⟩,⟨(R u70 Z1093 70),(R u121 Z2109 121),Z3319,(R u70 Z1093 70)⟩⟩,⟨⟨(R u65 Z411 65),Z1404,(R u43 Z2383 43),Z3827⟩,⟨Z633,Z1573,(R (R Z2646 u113 113) u123 123),Z4069⟩,⟨Z845,(R u117 Z1892 117),(R (R (R Z3099 u108 108) u122 122) u123 123),Z845⟩,⟨(R u71 Z1153 71),(R u44 (R u43 Z2177 43) 44),Z3382,(R u71 Z1153 71)⟩⟩,⟨⟨Z463,Z1465,(R Z2430 u107 107),Z3868⟩,⟨(R u70 Z677 70),(R u65 Z1670 65),(R (R u117 (R Z2748 u113 113) 117) u125 125),Z4116⟩,⟨(R (R Z919 u3 3) u20 20),(R u7 Z1967 7),Z3198,(R (R Z919 u3 3) u20 20)⟩,⟨(R u121 Z1251 121),Z2302,Z3488,(R u121 Z1251 121)⟩⟩,⟨⟨Z527,(R u32 Z1492 32),(R Z2486 u108 108),Z4021⟩,⟨(R u71 Z723 71),(R u100 Z1733 100),Z2796,Z4147⟩,⟨Z1041,(R (R Z2033 u8 8) u36 36),Z3247,Z1041⟩,⟨Z1309,Z2332,Z3575,Z1309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1320 u122 122),Z2341,Z3613⟩,⟨Z556,Z1500,(R u57 Z2502 57),Z4029⟩,⟨(R u71 Z732 71),(R u43 Z1763 43),(R u56 Z2812 56),Z4156⟩,⟨Z1057,(R u57 (R u43 Z2067 43) 57),(R (R Z3263 u123 123) u125 125),Z1057⟩⟩,⟨⟨(R u1 Z370 1),Z1375,Z2367,Z3763⟩,⟨Z610,(R u32 Z1538 32),Z2607,Z4052⟩,⟨(R u1 Z802 1),(R (R u100 Z1851 100) u108 108),(R (R u56 Z2881 56) u64 64),(R u1 Z802 1)⟩,⟨Z1110,Z2148,Z3325,Z1110⟩⟩,⟨⟨Z437,(R (R Z1423 u84 84) u96 96),Z2398,Z3835⟩,⟨(R u6 Z648 6),(R Z1581 u96 96),(R u56 Z2658 56),Z4076⟩,⟨Z876,(R u6 Z1925 6),(R u57 Z3111 57),Z876⟩,⟨(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120),(R u44 (R u43 Z2229 43) 44),Z3412,(R (R (R (R Z1214 u72 72) u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1477 u125 125),Z2437,Z3877⟩,⟨(R u7 Z694 7),(R u65 Z1684 65),(R u56 Z2764 56),Z4132⟩,⟨Z942,(R u71 Z1993 71),(R (R Z3207 u122 122) u125 125),Z942⟩,⟨(R u121 Z1260 121),Z2313,Z3505,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1345 u59 59),Z2348,Z3619⟩,⟨Z567,Z1516,(R Z2562 u58 58),(R (R Z4033 u20 20) u84 84)⟩,⟨(R u32 Z755 32),(R (R Z1798 u67 67) u107 107),Z2823,Z4167⟩,⟨(R u6 Z1071 6),(R u57 (R u43 Z2080 43) 57),Z3302,(R u6 Z1071 6)⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1381 32),Z2372,Z3780⟩,⟨Z618,Z1547,(R Z2619 u59 59),Z4057⟩,⟨(R u65 Z821 65),Z1879,(R u57 Z2927 57),(R u65 Z821 65)⟩,⟨(R u7 Z1122 7),(R (R Z2164 u108 108) u122 122),Z3341,(R u7 Z1122 7)⟩⟩,⟨⟨Z450,Z1450,Z2411,Z3858⟩,⟨(R u70 Z664 70),(R Z1585 u96 96),(R u100 Z2687 100),Z4083⟩,⟨(R (R Z892 u66 66) u84 84),(R u70 Z1941 70),(R u57 Z3124 57),(R (R Z892 u66 66) u84 84)⟩,⟨(R u57 Z1225 57),(R u44 Z2242 44),Z3441,(R u57 Z1225 57)⟩⟩,⟨⟨Z501,Z1481,Z2471,Z3882⟩,⟨(R u7 Z701 7),(R u100 Z1721 100),Z2770,Z4138⟩,⟨(R (R Z949 u67 67) u84 84),(R u71 Z2000 71),(R (R Z3232 u59 59) u64 64),(R (R Z949 u67 67) u84 84)⟩,⟨(R Z1292 u58 58),(R Z2323 u125 125),Z3522,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1350,Z2358,Z3696⟩,⟨(R Z579 u108 108),(R Z1528 u96 96),Z2580,(R (R Z4040 u20 20) u84 84)⟩,⟨Z772,(R u100 Z1837 100),(R u117 Z2845 117),Z772⟩,⟨(R u6 Z1077 6),(R u121 Z2098 121),(R (R Z3316 u96 96) u120 120),(R u6 Z1077 6)⟩⟩,⟨⟨(R u65 Z405 65),(R u32 Z1388 32),Z2380,Z3789⟩,⟨(R Z627 u69 69),Z1553,(R (R Z2641 u113 113) u123 123),Z4063⟩,⟨(R u65 Z832 65),(R u117 Z1884 117),Z3052,(R u65 Z832 65)⟩,⟨(R u71 Z1148 71),(R (R Z2169 u108 108) u122 122),Z3376,(R u71 Z1148 71)⟩⟩,⟨⟨Z457,Z1457,Z2422,Z3862⟩,⟨(R u70 Z673 70),Z1640,(R u117 Z2736 117),Z4089⟩,⟨Z898,(R u70 Z1950 70),(R (R Z3181 u58 58) u64 64),Z898⟩,⟨(R u57 Z1235 57),Z2297,Z3469,(R u57 Z1235 57)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1488,(R Z2483 u108 108),(R (R Z4015 u20 20) u84 84)⟩,⟨(R u71 Z717 71),Z1727,(R u117 Z2786 117),Z4144⟩,⟨Z1035,Z2005,(R Z3237 u59 59),Z1035⟩,⟨Z1298,(R Z2328 u125 125),Z3566,Z1298⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1371 u123 123),Z2362,Z3735⟩,⟨Z599,(R Z1533 u96 96),(R (R Z2589 u113 113) u122 122),(R (R Z4046 u20 20) u84 84)⟩,⟨(R (R Z790 u72 72) u96 96),(R (R u100 Z1846 100) u108 108),Z2850,(R (R Z790 u72 72) u96 96)⟩,⟨(R u70 Z1100 70),(R Z2112 u107 107),Z3320,(R u70 Z1100 70)⟩⟩,⟨⟨(R u65 Z412 65),Z1405,Z2385,Z3828⟩,⟨(R u6 Z635 6),Z1575,Z2647,Z4070⟩,⟨Z854,(R u117 Z1895 117),(R (R Z3100 u122 122) u123 123),Z854⟩,⟨(R u71 Z1155 71),(R (R u43 Z2196 43) u59 59),Z3384,(R u71 Z1155 71)⟩⟩,⟨⟨Z466,Z1466,(R Z2431 u107 107),Z3873⟩,⟨(R u70 Z679 70),(R u65 Z1673 65),(R (R u117 Z2750 117) u125 125),Z4117⟩,⟨(R (R Z921 u3 3) u20 20),(R u7 Z1968 7),Z3199,(R (R Z921 u3 3) u20 20)⟩,⟨(R u121 Z1252 121),Z2304,Z3491,(R u121 Z1252 121)⟩⟩,⟨⟨(R u44 Z540 44),(R u32 Z1494 32),(R Z2487 u108 108),Z4023⟩,⟨(R u71 Z726 71),Z1736,Z2797,Z4150⟩,⟨(R u117 Z1043 117),(R u100 Z2042 100),Z3257,(R u117 Z1043 117)⟩,⟨Z1312,Z2333,Z3579,Z1312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462629 ok2462629)
