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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3211529) (lf 286727) (lf 286727)) (node (lf 11476983971) (lf 12080021521) (lf 11476983971) (lf 11476983971)) (lf 105015911309471) (lf 9298167940976811344028)) (node (node (lf 1433759) (lf 3359031) (lf 1433759) (lf 1433759)) (node (lf 7315234859) (lf 119859250413626) (lf 7315234859) (lf 7315234859)) (lf 13356277897) (lf 1876069)) (node (node (lf 100615985504407) (lf 3473761) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608667668) (lf 14027448523) (lf 8389501005)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (lf 94905178115550791936065562) (lf 8120868889) (lf 8389615675))) (node (node (node (lf 73733) (lf 3391763) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 15435874321) (lf 125906229502117) (lf 125906229502117)) (lf 175926021685280) (lf 69825364451359)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 1486230763086635074) (lf 129757741613220)) (node (node (lf 88520954929301) (lf 3506535) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579666835947558) (lf 15101206733) (lf 1135037413527748780)) (node (node (lf 4228128799) (lf 15033171973) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 121510733439179) (lf 139104127525053))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 123155503644696) (lf 127005338427555) (lf 127005338427555)) (lf 14161633475) (lf 1843297)) (node (node (lf 29139004497941) (lf 3342663) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318457409680) (lf 125359358771296) (lf 97318457409680) (lf 97318457409680)) (lf 5167996997) (lf 127558852591782)) (node (node (lf 32437673631771) (lf 3424627) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 981901281160872082) (lf 140203773452463)) (node (node (lf 12819095703) (lf 1105937) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 53332555816989) (lf 141304358887615))) (node (node (node (lf 1679517) (lf 3522857) (lf 1679517) (lf 1679517)) (node (lf 1342097980676988962) (lf 136351522422836) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125908377247941) (lf 141302345474257)) (node (node (lf 7822230218758660702340) (lf 3490135) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 16913350780) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 16712016103)) (node (node (lf 120409073885339) (lf 3416479) (lf 120409073885339) (lf 120409073885339)) (lf 466969) (lf 990909030104334484) (lf 811091)) (node (node (lf 1008894837821505680) (lf 15033171975) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4228341815) (lf 139103322218715) (lf 3162371)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 12482723857) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 1826911)) (node (node (lf 1187857) (lf 3506487) (lf 1187857) (lf 1187857)) (node (lf 11068532865973856059428) (lf 15704997946) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 14027366537) (lf 59930162274341)) (node (node (lf 819742003801809030) (lf 3162467) (lf 819742003801809030) (lf 819742003801809030)) (lf 103915996995733) (lf 13893198023) (lf 13429788191944442740780)) (node (node (lf 12684861595) (lf 12080021509) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 52233044189259) (lf 2072701))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 1026919682631049348) (lf 16643981329) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 12013707411) (lf 3473729) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 15435874390) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 56631493189671)) (node (node (lf 101715631349911) (lf 3211631) (lf 101715631349911) (lf 101715631349911)) (lf 11437260579116744491030) (lf 6107603027) (lf 7449927727)) (node (node (lf 6375596059) (lf 15435874309) (lf 6375596059) (lf 6375596059)) (lf 4094124061) (lf 122610245066907) (lf 139104060407996))) (node (node (node (lf 368657) (lf 3244321) (lf 368657) (lf 368657)) (node (lf 1035923583015338118) (lf 136349643374616) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042021443) (lf 6510338129)) (node (node (lf 83418980732527781374738436) (lf 3457359) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 138553498501216) (lf 3691421747) (lf 3691421747)) (lf 6241787981) (lf 7047274597)) (node (node (lf 50031738724379) (lf 3252619) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 46734814781461) (lf 1144045712696787118)) (node (node (lf 1318945) (lf 12080021511) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 68725718605901) (lf 140754603065534))) (node (node (node (lf 385041) (lf 3260715) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 116560447045686) (lf 102815948431523) (lf 102815948431523)) (lf 56630687883331) (lf 1153045214564942032)) (node (node (lf 47830433718291) (lf 3391835) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 139654889193596) (lf 12282388627) (lf 12282388627)) (lf 1695823) (lf 131407546245291)) (node (node (lf 120409073868947) (lf 3359103) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974297) (lf 52232641470535) (lf 1728691)) (node (node (lf 2617548835) (lf 15435874311) (lf 2617548835) (lf 2617548835)) (lf 4228309039) (lf 121510733455517) (lf 3227907)))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 1204359) (lf 1204359)) (node (lf 3557138469) (lf 704529) (lf 3557138469) (lf 3557138469)) (lf 1144019321196298398) (lf 53332690034719)) (node (node (lf 1187977) (lf 3440955) (lf 1187977) (lf 1187977)) (node (lf 11879686309) (lf 14227783764) (lf 11879686309) (lf 11879686309)) (lf 114362498449544) (lf 13134568226422339960868)) (node (node (lf 1677910037) (lf 3391845) (lf 1677910037) (lf 1677910037)) (lf 103915996881045) (lf 16040714439) (lf 139104127639757)) (node (node (lf 14832378013) (lf 12482723845) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 104575551798932480008470554) (lf 1711436586065690684))) (node (node (node (lf 73735) (lf 3227927) (lf 73735) (lf 73735)) (node (lf 3691372583) (lf 17046683665) (lf 3691372583) (lf 3691372583)) (lf 6644359235) (lf 140202833862815)) (node (node (lf 14161207443) (lf 3391811) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 17046683734) (lf 16040468655) (lf 16040468655)) (lf 120410416439491) (lf 13208364209916567142438)) (node (node (lf 101715631349897) (lf 3375473) (lf 101715631349897) (lf 101715631349897)) (lf 105015777091735) (lf 5839151123) (lf 69826438291503)) (node (node (lf 86441664369572614550798358) (lf 16643981317) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 999920078253867162) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3162407) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7046897701) (lf 102266661453876) (lf 7046897701) (lf 7046897701)) (lf 14295802051) (lf 6510321697)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (lf 7315628109) (lf 860263)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 3825655833) (lf 12544200348022960848916) (lf 1657385143260479568)) (node (node (lf 2214830105) (lf 12482723847) (lf 2214830105) (lf 2214830105)) (lf 139100905971885) (lf 68725987057693) (lf 141304359002361))) (node (node (node (lf 647215) (lf 3522863) (lf 647215) (lf 647215)) (node (lf 129204361715875) (lf 125356540198966) (lf 129204361715875) (lf 129204361715875)) (lf 12027736550504854511622) (lf 1153045214564843680)) (node (node (lf 30238650327059) (lf 3539291) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 7449747535) (lf 130857723322538)) (node (node (lf 1286173) (lf 3473791) (lf 1286173) (lf 1286173)) (lf 101717040857240) (lf 6510272597) (lf 141303956185273)) (node (node (lf 2886000675) (lf 16643981319) (lf 2886000675) (lf 2886000675)) (lf 8523341855) (lf 139103322218709) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3260687) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 15033171985) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228358201) (lf 52232909938767)) (node (node (lf 1204243) (lf 3277117) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 126458065109076) (lf 15906349229) (lf 15906349229)) (lf 127557309071496) (lf 130307497435301)) (node (node (lf 18143619751945) (lf 3359079) (lf 18143619751945) (lf 18143619751945)) (lf 846776247694688404) (lf 6510223439) (lf 1135037413930598604)) (node (node (lf 8117414157133615939732) (lf 704517) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 104576584825607806998102042) (lf 1711436585126035516))) (node (node (node (lf 1122439) (lf 3244315) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 102264782405656) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 1008928926708908190)) (node (node (lf 1220629) (lf 3293509) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 15705260122) (lf 12819226791) (lf 12819226791)) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 828746454143238280) (lf 3482023) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552530070) (lf 14295916739) (lf 131407411994799)) (node (node (lf 14966595743) (lf 17046683653) (lf 14966595743) (lf 14966595743)) (lf 4094074909) (lf 1810525) (lf 14093884496544365527102))) (node (node (node (lf 1286277) (lf 3375401) (lf 1286277) (lf 1286277)) (node (lf 10920940896786177097736) (lf 123157382692916) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 125908377182403) (lf 123710025212113)) (node (node (lf 117110136316053) (lf 3359063) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 136354877866086) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 8121032805)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 121510330671253) (lf 202317388120144)) (node (node (lf 123705863954589) (lf 704519) (lf 123705863954589) (lf 123705863954589)) (lf 1135011022429913244) (lf 105181121531399715726917660) (lf 141304291885304))) (node (node (node (lf 1695889) (lf 3424565) (lf 1695889) (lf 1695889)) (node (lf 1053937981860438178) (lf 138550679928886) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 84022336846697872777953286) (lf 3342685) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464596172608782372) (lf 6375989319) (lf 1941613)) (node (node (lf 6241361947) (lf 1105925) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 6510272537) (lf 16712007864)) (node (node (lf 6644129827) (lf 17046683655) (lf 6644129827) (lf 6644129827)) (lf 69823216672815) (lf 139103053717709) (lf 3514795))))) (node (node (node (node (node (lf 286739) (lf 3227913) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 12080783412) (lf 12013854883) (lf 12013854883)) (lf 140200551866551) (lf 9298167940976811278492)) (node (node (lf 1695903) (lf 3408183) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 123157785346106) (lf 4094009381) (lf 4094009381)) (lf 15638077639) (lf 57731139264549)) (node (node (lf 100615985488019) (lf 3490145) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447603) (lf 14027448519) (lf 8389500973)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (lf 94905178124557991190806554) (lf 8120967193) (lf 8523833435))) (node (node (node (lf 172037) (lf 3490067) (lf 172037) (lf 172037)) (node (lf 810742502000967812) (lf 15436226662) (lf 810742502000967812) (lf 810742502000967812)) (lf 175926021652512) (lf 69825364418639)) (node (node (lf 82814444134824463330082835) (lf 3375425) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468971) (lf 14630469718) (lf 7449468971) (lf 7449468971)) (lf 1486237360290627659) (lf 1062977070777794724)) (node (node (lf 84122774184073) (lf 3539303) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 1008921229322190992) (lf 1957999)) (node (node (lf 6375612447) (lf 15033475168) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 121510733439131) (lf 140754468831452))) (node (node (node (lf 9739988966106397196292) (lf 3522847) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (lf 945866985711370435) (lf 6510338141)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879694480) (lf 126458870415456) (lf 11879694480) (lf 11879694480)) (lf 6241755211) (lf 1071984270166769830)) (node (node (lf 50029859676187) (lf 3473779) (lf 50029859676187) (lf 50029859676187)) (lf 3825655861) (lf 1744981) (lf 1144045712696983758)) (node (node (lf 14966579351) (lf 1187975) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 51133398294605) (lf 141304358756543))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (node (lf 1342104577880973346) (lf 138550545711156) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 7822230220957683957892) (lf 3211609) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 17047568510) (lf 12148170899) (lf 12148170899)) (lf 15906480325) (lf 16712016101)) (node (node (lf 102815008776339) (lf 3441021) (lf 102815008776339) (lf 102815008776339)) (lf 991289) (lf 120960574849172) (lf 811059)) (node (node (lf 1008894837821472912) (lf 15033491552) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341807) (lf 123709890977949) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 1204357) (lf 1204357)) (node (lf 3557072931) (lf 12483436602) (lf 3557072931) (lf 3557072931)) (lf 140200551833759) (lf 53332690034775)) (node (node (lf 139273) (lf 3522871) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (lf 15637979273) (lf 13134568226422340206660)) (node (node (lf 819742003734659206) (lf 3195235) (lf 819742003734659206) (lf 819742003734659206)) (lf 103916265447589) (lf 14966972619) (lf 139104127639781)) (node (node (lf 14832345243) (lf 12080685108) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 52233044189211) (lf 68727731888189))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 14161191059) (lf 3506497) (lf 14161191059) (lf 14161191059)) (node (lf 11142328850567594852390) (lf 1917014) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 120410282221763) (lf 13208364209916567371846)) (node (node (lf 88520954912905) (lf 3285391) (lf 88520954912905) (lf 88520954912905)) (lf 105015777091763) (lf 5704933443) (lf 8523735119)) (node (node (lf 4228112407) (lf 15436128358) (lf 4228112407) (lf 4228112407)) (lf 8389107771) (lf 122610245001371) (lf 1153060608667254972))) (node (node (node (lf 630801) (lf 3277089) (lf 630801) (lf 630801)) (node (lf 1035927981061849222) (lf 138548666662936) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 55531042086981) (lf 6510338081)) (node (node (lf 99516071190675) (lf 3178833) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (lf 7315529805) (lf 66527500755045)) (node (node (lf 32437673615379) (lf 3375481) (lf 32437673615379) (lf 32437673615379)) (lf 466999) (lf 6241820741) (lf 1144045712428351662)) (node (node (lf 2214846493) (lf 12080701492) (lf 2214846493) (lf 2214846493)) (lf 139100906021045) (lf 68725718605853) (lf 140754602934462))) (node (node (node (lf 647185) (lf 3309867) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 12214517814) (lf 129204227498147) (lf 129204227498147)) (lf 56630687948871) (lf 1013431976714698912)) (node (node (lf 30238650343447) (lf 3440987) (lf 30238650343447) (lf 30238650343447)) (lf 12550824099) (lf 5436465227) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 3383707) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297269) (lf 47834326425623) (lf 1720498)) (node (node (lf 2885984291) (lf 15436144742) (lf 2885984291) (lf 2885984291)) (lf 4228309023) (lf 139103053766861) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 1335431) (lf 1335431)) (node (lf 6778363941) (lf 1187926) (lf 6778363941) (lf 6778363941)) (lf 1144019321196232862) (lf 69825498701911)) (node (node (lf 1319057) (lf 3506491) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 119860995244116) (lf 15906250925) (lf 15906250925)) (lf 1044949476048404616) (lf 130307766132933)) (node (node (lf 18143619768329) (lf 3424613) (lf 18143619768329) (lf 18143619768329)) (lf 846777897163571364) (lf 16040845519) (lf 139104127639725)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 104576584825608357357961242) (lf 1711436586065559612))) (node (node (node (lf 188423) (lf 3277079) (lf 188423) (lf 188423)) (node (lf 6912598055) (lf 17046839422) (lf 6912598055) (lf 6912598055)) (lf 6644392003) (lf 140202699612367)) (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 123159932829786) (lf 11745452199) (lf 11745452199)) (lf 129206509461699) (lf 13208364209366475784230)) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107859607) (lf 6107586627) (lf 13503584176538181550126)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 999920078253801626) (lf 1720444884832075870))) (node (node (node (lf 1286289) (lf 3211559) (lf 1286289) (lf 1286289)) (node (lf 1333096278577676296) (lf 116560312827956) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 15369543875) (lf 53332555735073)) (node (node (lf 117110136283283) (lf 3375445) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405347) (lf 138553766936676) (lf 3691405347) (lf 3691405347)) (lf 14027432139) (lf 8121032807)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639543) (lf 121510330785989) (lf 202317522370664)) (node (node (lf 6509830173) (lf 12483354682) (lf 6509830173) (lf 6509830173)) (lf 139100905971869) (lf 68725718556749) (lf 141304359002337))) (node (node (node (lf 9961593105864873607174) (lf 3277107) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167055019) (lf 126456051843126) (lf 129205167055019) (lf 129205167055019)) (lf 13893165251) (lf 1153045214430625952)) (node (node (lf 47830836371475) (lf 3178845) (lf 47830836371475) (lf 47830836371475)) (lf 33538930286643) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 2214830107) (lf 3506559) (lf 2214830107) (lf 2214830107)) (lf 136351858475188) (lf 8120885333) (lf 17181909224)) (node (node (lf 3422871587) (lf 16644104312) (lf 3422871587) (lf 3422871587)) (lf 69823216705591) (lf 123709890928797) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 3293455) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 15033573472) (lf 99517413499043) (lf 99517413499043)) (lf 1441185969646010400) (lf 69825364451415)) (node (node (lf 1543675923) (lf 3162431) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 15705210964) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 129757943210180)) (node (node (lf 2214797333) (lf 3408231) (lf 2214797333) (lf 2214797333)) (lf 846777897163456660) (lf 6510223437) (lf 1135037413930598572)) (node (node (lf 1302559) (lf 1089622) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 122610379350227) (lf 141304224653533))) (node (node (node (lf 1237127) (lf 3277083) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 116558433779736) (lf 56628540203047) (lf 56628540203047)) (lf 14161584323) (lf 1144037465621479582)) (node (node (lf 29138736029715) (lf 3342661) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 828750302635278472) (lf 3539313) (lf 828750302635278472) (lf 828750302635278472)) (lf 828762948696850582) (lf 14295916691) (lf 140203773485263)) (node (node (lf 10671579287) (lf 17046741118) (lf 10671579287) (lf 10671579287)) (lf 8389107765) (lf 53332555817045) (lf 1720444884026638398))) (node (node (node (lf 1417349) (lf 3408169) (lf 1417349) (lf 1417349)) (node (lf 1333122668064718856) (lf 125356405981236) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 14295867589) (lf 141302345490653)) (node (node (lf 117110136348821) (lf 3408215) (lf 117110136348821) (lf 117110136348821)) (node (lf 92484965266054652776169490) (lf 138553901154406) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027432133) (lf 991337)) (node (node (lf 120407194837147) (lf 3219847) (lf 120407194837147) (lf 120407194837147)) (lf 3825639449) (lf 120960574963908) (lf 1007715)) (node (node (lf 123705863954585) (lf 1106006) (lf 123705863954585) (lf 123705863954585)) (lf 1135011022429847708) (lf 105181121517887267174711324) (lf 141304291885280))) (node (node (node (lf 1302663) (lf 3473717) (lf 1302663) (lf 1302663)) (node (lf 1053944579064430763) (lf 139650191573046) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1035941177349128326) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 3162463) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363464596172608782356) (lf 7449731143) (lf 8389501029)) (node (node (lf 4093911069) (lf 1089543) (lf 4093911069) (lf 4093911069)) (lf 94905178124558541550665770) (lf 8120885273) (lf 140754200363192)) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (lf 69823216672799) (lf 139103053717661) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3293449) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 12214255633) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 9298154428528259072156)) (node (node (lf 1695919) (lf 3424567) (lf 1695919) (lf 1695919)) (node (lf 7315234853) (lf 125356808634426) (lf 7315234853) (lf 7315234853)) (lf 15637995657) (lf 59930162520101)) (node (node (lf 711652314142883974) (lf 3514795) (lf 711652314142883974) (lf 711652314142883974)) (lf 101716973740197) (lf 14966989007) (lf 68726792429645)) (node (node (lf 10805813403) (lf 10200743941) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 1549304248956256280) (lf 8523833403))) (node (node (node (lf 303109) (lf 3522835) (lf 303109) (lf 303109)) (node (lf 1026915284114751620) (lf 1916945) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 175925887434784) (lf 69825364418591)) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 15033172054) (lf 4228243495) (lf 4228243495)) (lf 113813212455107) (lf 1892455)) (node (node (lf 101715094462613) (lf 3195245) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 1728595) (lf 8523735143)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 4094124085) (lf 121510733373595) (lf 140754468831420))) (node (node (node (lf 684626317392527492) (lf 3178785) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 53332690051153)) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879678096) (lf 15705309280) (lf 11879678096) (lf 11879678096)) (lf 7315497035) (lf 130857387475110)) (node (node (lf 32437539397651) (lf 3506547) (lf 32437539397651) (lf 32437539397651)) (lf 3825655861) (lf 5704933445) (lf 1144045712696983726)) (node (node (lf 14966841503) (lf 10200743943) (lf 14966841503) (lf 14966841503)) (lf 95509714816837451367415836) (lf 68725718605909) (lf 140203773386943))) (node (node (node (lf 918828892453732484) (lf 3195179) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082665643) (lf 139650057355316) (lf 102816082665643) (lf 102816082665643)) (lf 1630279) (lf 141302345474209)) (node (node (lf 1237015) (lf 3227993) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 138555109113976) (lf 12550856883) (lf 12550856883)) (lf 15906611405) (lf 136355080093924)) (node (node (lf 120407194820755) (lf 3473789) (lf 120407194820755) (lf 120407194820755)) (lf 8120639513) (lf 6376054855) (lf 679987)) (node (node (lf 1008894837687255184) (lf 15301640199) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341791) (lf 121510733455565) (lf 3195139)))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 1335429) (lf 1335429)) (node (lf 6778298403) (lf 14227767313) (lf 6778298403) (lf 6778298403)) (lf 860289795624386718) (lf 53332690034767)) (node (node (lf 270353) (lf 3359035) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 138550948364346) (lf 12684992683) (lf 12684992683)) (lf 15638077577) (lf 13134568226422340206628)) (node (node (lf 1253401) (lf 3309923) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 16040714443) (lf 130307900350669)) (node (node (lf 10805813397) (lf 12214255621) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 51133398278171) (lf 68726792364093))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 3691307043) (lf 16912449553) (lf 3691307043) (lf 3691307043)) (lf 6644342851) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3522881) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 16643981398) (lf 11879702695) (lf 11879702695)) (lf 129206375243971) (lf 13208364209916567371814)) (node (node (lf 101715631349909) (lf 3309935) (lf 101715631349909) (lf 101715631349909)) (lf 101717107957927) (lf 5704933395) (lf 8523735087)) (node (node (lf 6375596055) (lf 1916933) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 120410684874907) (lf 2089087))) (node (node (node (lf 368669) (lf 3178789) (lf 368669) (lf 368669)) (node (lf 1035927981531652230) (lf 139648178307096) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11953868503918561476612) (lf 53332689952801)) (node (node (lf 117108257235091) (lf 3211601) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 7047274597)) (node (node (lf 50029859659795) (lf 3408249) (lf 50029859659795) (lf 50029859659795)) (lf 3825655833) (lf 6241820693) (lf 7449976937)) (node (node (lf 2214846489) (lf 12214255623) (lf 2214846489) (lf 2214846489)) (lf 139100906021037) (lf 68725987057749) (lf 1153061708313116862))) (node (node (node (lf 385055) (lf 3457325) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (lf 12027664488512300269574) (lf 1153045214564941984)) (node (node (lf 47830836387863) (lf 3473755) (lf 47830836387863) (lf 47830836387863)) (lf 12550824083) (lf 5436465223) (lf 131407411765419)) (node (node (lf 981871590655615122) (lf 3408255) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 52232641372183) (lf 2039929)) (node (node (lf 3422855203) (lf 1916935) (lf 3422855203) (lf 3422855203)) (lf 8523341879) (lf 139103053766813) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 1597575) (lf 1597575)) (node (lf 6778429477) (lf 14630469649) (lf 6778429477) (lf 6778429477)) (lf 1144019320927797406) (lf 69825498701903)) (node (node (lf 1450129) (lf 3522875) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 123159530176596) (lf 12684992677) (lf 12684992677)) (lf 127556637982856) (lf 130307766132901)) (node (node (lf 2214797335) (lf 3457381) (lf 2214797335) (lf 2214797335)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 14832345237) (lf 14227767301) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 104576584825608357357895706) (lf 14020088513050138345532))) (node (node (node (lf 319495) (lf 3162395) (lf 319495) (lf 319495)) (node (lf 6912663591) (lf 98966247473176) (lf 6912663591) (lf 6912663591)) (lf 97322144410151951708749891) (lf 140202699612319)) (node (node (lf 14161240211) (lf 3195205) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 720660063086346376) (lf 3441009) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 6107586579) (lf 140203773485287)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 990912328639266970) (lf 1720444884832075838))) (node (node (node (lf 1417361) (lf 3227943) (lf 1417361) (lf 1417361)) (node (lf 1333122668064718884) (lf 12080300084) (lf 1333122668064718884) (lf 1333122668064718884)) (lf 117111747289283) (lf 6510223393)) (node (node (lf 99516339658901) (lf 3391829) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691405331) (lf 139653278580836) (lf 3691405331) (lf 3691405331)) (lf 13758980293) (lf 8121032805)) (node (node (lf 10404368998033204142098) (lf 3506553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 466997) (lf 121510330785941) (lf 202317522370640)) (node (node (lf 6509830169) (lf 14227767303) (lf 6509830169) (lf 6509830169)) (lf 851282596235411612) (lf 68725718556701) (lf 141304358969569))) (node (node (node (lf 1302673) (lf 3375413) (lf 1302673) (lf 1302673)) (node (lf 129205167022243) (lf 15704965174) (lf 129205167022243) (lf 129205167022243)) (lf 15503777987) (lf 6913040483)) (node (node (lf 47832446984211) (lf 3195229) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834789) (lf 6375989323) (lf 129758144315562)) (node (node (lf 1946378261) (lf 3539327) (lf 1946378261) (lf 1946378261)) (lf 136351858475160) (lf 5839167513) (lf 140754200363192)) (node (node (lf 6644097059) (lf 16912449543) (lf 6644097059) (lf 6644097059)) (lf 69823216705583) (lf 139103322218701) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 3326223) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 15301640209) (lf 125905692565667) (lf 125905692565667)) (lf 175926021685304) (lf 52232909938719)) (node (node (lf 1812111379) (lf 3277119) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 136353669906516) (lf 1433647) (lf 1433647)) (lf 50032947060803) (lf 129757943210148)) (node (node (lf 1677893641) (lf 3424615) (lf 1677893641) (lf 1677893641)) (lf 1499191) (lf 12396644407632502292496) (lf 1067481769849749676)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 122610379350219) (lf 141304224653501))) (node (node (node (lf 1368199) (lf 3293467) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 10201251864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13624729795) (lf 1144037465621381278)) (node (node (lf 29139004465171) (lf 3211591) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 1053962173398212802) (lf 130857454854342)) (node (node (lf 828750302635262088) (lf 3359091) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552431766) (lf 14698569923) (lf 140203773485231)) (node (node (lf 12819095707) (lf 139271) (lf 12819095707) (lf 12819095707)) (lf 8389107757) (lf 53332555817037) (lf 14093884496544365527102))) (node (node (node (lf 1679493) (lf 3424553) (lf 1679493) (lf 1679493)) (node (lf 1333122668064702472) (lf 126455917625396) (lf 1333122668064702472) (lf 1333122668064702472)) (lf 15369609413) (lf 141302345490641)) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 139653412798566) (lf 12282405043) (lf 12282405043)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 102814874558611) (lf 3375485) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 120960574963860) (lf 1007699)) (node (node (lf 123705863938201) (lf 14630469639) (lf 123705863938201) (lf 123705863938201)) (lf 1135011022027194524) (lf 123709890978005) (lf 141304291852512))) (node (node (node (lf 1433735) (lf 3506485) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 116560715481146) (lf 1417261) (lf 1417261)) (lf 14027382981) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (lf 11363446580124630417428) (lf 7449862223) (lf 7315693645)) (node (node (lf 6241394717) (lf 1106053) (lf 6241394717) (lf 6241394717)) (lf 94905178124558541550665754) (lf 8120967253) (lf 8523849851)) (node (node (lf 11476967587) (lf 10200743953) (lf 11476967587) (lf 11476967587)) (lf 96114251522628260181950494) (lf 9298167940976811344076) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 3178765) (lf 548899) (lf 548899)) (node (lf 801734203301724323) (lf 12215001142) (lf 801734203301724323) (lf 801734203301724323)) (lf 140200551866527) (lf 9298167940976408625308)) (node (node (lf 927837191354318982) (lf 3473719) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315365933) (lf 126456320278586) (lf 7315365933) (lf 7315365933)) (lf 15638077637) (lf 55531981545509)) (node (node (lf 819738705199775878) (lf 3539297) (lf 819738705199775878) (lf 819738705199775878)) (lf 101716973740181) (lf 16040730831) (lf 68726792429613)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 1794139) (lf 8255135803))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 1026919682161262724) (lf 1917073) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1597507) (lf 105784551419033653416149022)) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 15301640278) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 61029808365607)) (node (node (lf 88520954929289) (lf 3342701) (lf 88520954929289) (lf 88520954929289)) (lf 11437260579666835849238) (lf 5839167571) (lf 7449927759)) (node (node (lf 4228112411) (lf 15301910628) (lf 4228112411) (lf 4228112411)) (lf 4094124077) (lf 122610245066955) (lf 140754468700348))) (node (node (node (lf 237585) (lf 3211553) (lf 237585) (lf 237585)) (node (lf 819750800901554310) (lf 15704719384) (lf 819750800901554310) (lf 819750800901554310)) (lf 55530505150531) (lf 53332690051105)) (node (node (lf 83417800140907063963435012) (lf 3342667) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 136354475212896) (lf 1466419) (lf 1466419)) (lf 5436448837) (lf 1908841)) (node (node (lf 50029725442067) (lf 3539315) (lf 50029725442067) (lf 50029725442067)) (lf 31339772813337) (lf 51132995624981) (lf 1076488969238724782)) (node (node (lf 8191210140627843104918) (lf 10201653272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 51133398294557) (lf 140754603065566))) (node (node (node (lf 253969) (lf 3244331) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 56630151012419) (lf 141302345375905)) (node (node (lf 30238247673875) (lf 3359067) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282388643) (lf 139654620758136) (lf 12282388643) (lf 12282388643)) (lf 8707854109071898132676) (lf 131407546245323)) (node (node (lf 120409073901723) (lf 3539325) (lf 120409073901723) (lf 120409073901723)) (lf 8120639513) (lf 6376054807) (lf 1666398938913718322)) (node (node (lf 1335331) (lf 15301927012) (lf 1335331) (lf 1335331)) (lf 8523341883) (lf 139103053766869) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 3293453) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 14228267092) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196298414) (lf 69825498701915)) (node (node (lf 663569) (lf 3391803) (lf 663569) (lf 663569)) (node (lf 15906218155) (lf 139650460008506) (lf 15906218155) (lf 15906218155)) (lf 127557309087940) (lf 13134550210374361710628)) (node (node (lf 18143619768341) (lf 3375461) (lf 18143619768341) (lf 18143619768341)) (lf 101716973625493) (lf 14966972615) (lf 130307900350637)) (node (node (lf 12684894365) (lf 12214902838) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 104576584825608357357961290) (lf 1711436586065690716))) (node (node (node (lf 1613957) (lf 3211543) (lf 1613957) (lf 1613957)) (node (lf 6912532515) (lf 16912621692) (lf 6912532515) (lf 6912532515)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 12013723795) (lf 3547567) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 16912449622) (lf 12819243183) (lf 12819243183)) (lf 129207314784459) (lf 13208337187768711561254)) (node (node (lf 101715094446217) (lf 3342703) (lf 101715094446217) (lf 101715094446217)) (lf 105015777091751) (lf 6107619411) (lf 69826438291535)) (node (node (lf 6375858207) (lf 1917061) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 999920078253867210) (lf 69827243663455))) (node (node (node (lf 630813) (lf 3195173) (lf 630813) (lf 630813)) (node (lf 3825524773) (lf 100067638165556) (lf 3825524773) (lf 3825524773)) (lf 13758931139) (lf 6510321745)) (node (node (lf 99516339626131) (lf 3244369) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 15705342052) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 8121032807)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (lf 8120639543) (lf 5704818709) (lf 7449976913)) (node (node (lf 6509830175) (lf 12214919222) (lf 6509830175) (lf 6509830175)) (lf 139100906021021) (lf 68725987057741) (lf 140203706269886))) (node (node (node (lf 647199) (lf 3522861) (lf 647199) (lf 647199)) (node (lf 102816082649251) (lf 123157516910646) (lf 102816082649251) (lf 102816082649251)) (lf 12027736546106338197510) (lf 9445746397716005126304)) (node (node (lf 47832447000599) (lf 3490139) (lf 47832447000599) (lf 47832447000599)) (lf 6863008549520194945170) (lf 6376005711) (lf 130857723322570)) (node (node (lf 981886983818403986) (lf 3441023) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280857) (lf 12617996332616565440534) (lf 206716307046456)) (node (node (lf 6644080675) (lf 1917063) (lf 6644080675) (lf 6644080675)) (lf 8523341871) (lf 123709890928845) (lf 3326211)))) (node (node (node (node (lf 1335443) (lf 3244303) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 14630920282) (lf 55528894341157) (lf 55528894341157)) (lf 9371806279240076607646) (lf 69825498701855)) (node (node (lf 1712273) (lf 3195197) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 125358553464916) (lf 15906218149) (lf 15906218149)) (lf 127557309087880) (lf 128108474179749)) (node (node (lf 3825410071) (lf 3539301) (lf 3825410071) (lf 3825410071)) (lf 828761849185206420) (lf 1712209) (lf 139104127590573)) (node (node (lf 14832607389) (lf 14228168788) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 104576584816600607743361050) (lf 14020088513050138345532))) (node (node (node (lf 581639) (lf 3195163) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 100065759117336) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 1144037465621479630)) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 828750302635278484) (lf 3457393) (lf 828750302635278484) (lf 828750302635278484)) (lf 855785096552530086) (lf 14698586323) (lf 131407411994831)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 4094074925) (lf 999919527894007962) (lf 1720444884831944766))) (node (node (node (lf 1679505) (lf 3309863) (lf 1679505) (lf 1679505)) (node (lf 1333122666856742920) (lf 119858847760436) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 125907840311491) (lf 12986944728738600452128)) (node (node (lf 117108525703317) (lf 3424597) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 15705358438) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 860261)) (node (node (lf 87421711769747) (lf 3539321) (lf 87421711769747) (lf 87421711769747)) (lf 3825639449) (lf 117112149942421) (lf 202317522337872)) (node (node (lf 87046200935750735069642768) (lf 14228185172) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1135011022429913260) (lf 105180088500219139439820828) (lf 141304224751841))) (node (node (node (lf 1433745) (lf 3391797) (lf 1433745) (lf 1433745)) (node (lf 837765199746654370) (lf 136351656640566) (lf 837765199746654370) (lf 837765199746654370)) (lf 15503843527) (lf 6778806339)) (node (node (lf 47832447049751) (lf 3277149) (lf 47832447049751) (lf 47832447049751)) (lf 29140480991253) (lf 7449731147) (lf 130857655943338)) (node (node (lf 4093878299) (lf 57349) (lf 4093878299) (lf 4093878299)) (lf 136351858458776) (lf 8120967255) (lf 17181909176)) (node (node (lf 3422904355) (lf 16912539772) (lf 3422904355) (lf 3422904355)) (lf 69823216705567) (lf 139103322218653) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3358995) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 15302008932) (lf 125906229436579) (lf 125906229436579)) (lf 1441185969646010400) (lf 69825364451407)) (node (node (lf 1812127763) (lf 3326271) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 50033081278531) (lf 127558718357668)) (node (node (lf 3825410069) (lf 3457383) (lf 3825410069) (lf 3825410069)) (lf 34638307581975) (lf 15101206735) (lf 1135037413930401964)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 122610379350171) (lf 141304224522429))) (node (node (node (lf 1630343) (lf 3408159) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 119856968712216) (lf 100617059360931) (lf 100617059360931)) (lf 14161600707) (lf 1144036915530023070)) (node (node (lf 46732801122323) (lf 3227975) (lf 46732801122323) (lf 46732801122323)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1679437) (lf 130857454854310)) (node (node (lf 1269787) (lf 3391859) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 14698569875) (lf 140203773452495)) (node (node (lf 14966579355) (lf 1187847) (lf 14966579355) (lf 14966579355)) (lf 8389107741) (lf 68725987057755) (lf 141304358887647))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15704948788) (lf 1400875) (lf 1400875)) (lf 15369674949) (lf 141302345490593)) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 16644915320) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 15638257893)) (node (node (lf 120407060603027) (lf 3391869) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119897) (lf 117112082825364) (lf 1007667)) (node (node (lf 725166411895472272) (lf 14630838362) (lf 725166411895472272) (lf 725166411895472272)) (lf 1564735) (lf 123709890977997) (lf 141304157634784))) (node (node (node (lf 1695879) (lf 3522869) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 12482953274) (lf 3020251173) (lf 3020251173)) (lf 15637995717) (lf 13060754226330580041762)) (node (node (lf 100615582834835) (lf 3342687) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 100949364644900102929465414) (lf 7315693613)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550600218) (lf 6510256153) (lf 8389615707)) (node (node (lf 12013838499) (lf 10201735192) (lf 12013838499) (lf 12013838499)) (lf 105015911309487) (lf 8265136760400524181660) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d40ac801d16b22dca5a2c9a313c6164413a8b5d16ae2acc3bf8ac90f062b2c3b48b6114361ba45a287a5080e1f441cd80b5003a2dce29c8aec96e313943774b5d8b222d745b7c3970ed52db63d28b638fa22bb25aecb6d0b222d845ae85b715661e0c565877f15922d8c5b7879b0f8d2dbe3778b6d93c6286c2c88b6116ba16dc559878315961dfc5648b6304ea09b43ad89a30e461ba45a28735080e2b0c1cd82e505be0bb43d28a6f14b200743e88ac706861b3c586894b0ffa246435584650886138403285fb15d92d8e5b187a90dd21f3a5aecb610b2209cc13a826d16ba2acc3c1877f15962b245b78b6d16e21f0c3d34b718b2209b413a827316ba2acc3bf8ac916c21e0c5658b6f0dde1c2c56086f916da1d6c1cd87c905ca0b7c3e88a6f14b22b1c1a186d5161625343f989110d1611142ad8aec96df1ba43df87a496db1bbc3cd87c916c70e443b54b5d9436278c4d185b516d22b2c3be8ac916ba17b40324b618b2209cc13a8a1b13c6268c1c78b6115962d8c564877f15662d5c2db8b698c6a18cc0434b6396c22b2c2c8838707160e8c13a826d1436268c1e783cb16aa01945b1876a96cf1fcc43b82fa96c712fc52c8a1b13c61bbc3918b450e6a066c5618b630f461f2c27081c316da2da452c875b16ce21d43fe89190d5a08ac19f823514dd2db61a08343067229ba5b5c2230d412da636386c90d362b025b3c75f05f20824350821515812d96363877296c7268c4f18aa50ebe1d6c50c89e113421f445638b070d9e0d644a5894d0ffa1fcc48c88770d5a1aac17c82fb045611ac23481e916c6007404c80b100120cfc3f28a6f0fce08ec58a4b63841228644f089a10a7210ec54a86a1018a02fc5608b378012085c59b4b618b220e3c13a826d1436278c4d1877d0f062b2455983cf00ca2d762f585b516af14fc29e801c968317ac03245918b22286c4f189a316822b2c5ae8b450dee2d841cf839d05d60bb45ab801c96c3278c50d8b4115962d745a286f70de216444d18b5516a22b243bf8ab3096a021c2028b4d07412d765a08acb0b22286c4f189a3080e0e741d0876905d60bb400e8b510dea2d54564877f156618d42db4b55879e2c9a5a8ca1b134612dc2568ab30efe2b241e783cd00c92d062c88a1b13c6268c3be878315922acc5a084b716920e7c5a6c2eb05da00725a4c77d15920f3c5a44b418dea2c9c1e785ed073e1da42da45919436278c4d1859103122d040b38b47168a2b2c3be8b4915922c9c37a4b478de21bdc14c84d900c92d062c881891436268c5598b4d0efe2d022c8ca1b134616440b482ed02ba2acc1cc877f16a22b2459386f08fc311142af45919436278c4d1859102ce05845a3801d05d60e645a886f10dee2c9c25a8ac9010e1df45aa459196ba2b1c4d189e30ebe1d6c55987830efe2b2c5648591003a0bac1cc83df16a2100c3788a6f0df21c2c1a78ac10daa2c2c4a5894d0ffa1fcc440891106422d3c34645918b2205b40c5818702e22acc3bf8ac916ba2b1c09f87e107322d445ab86f68fc3109c3af875d0eb628644f089a10ed20b9416f87a914de296437c870b06922b0436a8b0b129625343fe87f3103e2444346868b041e085c2228561152a112c02888070fc61f8400480bf014603d4552459195661dfc564878315962d7456389a313c604fc3af875d0eb6286c50c89e11342066c0ac8407164e0e6437a86f10ed20b9417582df09361c8c39a87a914de007452c8ac30b72135c213843906921b3c2ff876f154a252c3fe881f11ce24642c886ad0d5618642b68239047601cc40a87e70fca00240518b5f8172157a5aec9a313c62d741758393003a2d1c5598b590f061dfc0df8acb16a62b225a3ca1b13c6268c0b38161167612dc59386f715921df45a34b5d9346278c50d8399037a2d4437886f709b22d5c00e8b5902c212d40328087052e2d6e15c820696b32acc0b687830efe062c5658ac90fa21e9a5abca1b13c612dc2598ab3010e1e0c5aac40515952d460de8a1b13c6268c15e80870e76143456586f50efa1e0c5648ab302c22c9a5a6cab30efe2b243c18acb0dea286c4f189a307460e240c4838d079a0f2c0328a59095a12a45a68163037e007437887230e6a2b0c5a88ac716a71f443e54b518ebe1d6c1ac86cf0ede252c4a687fd0fe6246443b86ad05f22d3e1158209040d2d3655987831596286c4f1808716971cf43784b499436268c3be878315922acc1e684af00c92d1e5658b458e7a1cec0434b43902a202602887e710112d065938ac8967f1f8c05f8b3d8fc2002259dc4b70de92ce60048b3780a21f844ac8806966b002446589590fc12cce1908b3192962cbe4b58880965b1b543464b299652204a595c8c3165325644654b278e261c440324b25896a18cc2d74b2387e61ed2590c6fb163f0eec3c84b1d88e62c6e2588442963308e411d8b17801201cc3f2895b10292c5640a807296271e3c588c7f512c52c3e21c86ee961b1b3c3b74b0b8daa1dba584c4590abd2c1e1b18b058db61dba581c45f0d3d2c0606c855e95ff036418b4afd8d9e297257dc6cf15312be65768af788be156a57ac34f06b2293a579caf115a21b2456c4af18daa1b3c5664aef954e15dc5604aed95da2bbc548857715292bbe2be857315492bb654e8aad0ae22b1a575c02b014e061c0b5807500c9) (ReplayFast.packedGroup 6 0x2614012802306de0db44c4898d05fa21d443b87fd0fe625a442d88a5063e26e43be83ed136a2f843eb822b046a26844d486bf0e461eec3098998976f2edc1aa8c7a990331f43c74c7f86821de263ecbc312b931ee4c48bb713620d043bc86c701ca095e0128021069626345d0822b04ae216c3f9891118b531ae3928bd098b71b1c37186e118bd2ede4d88bb7022e261463589890eee0094011836d131a0b2417e88770fe6216c6048772976f26c462d87790d8e1b8c37089a513522edc6188c6498f3258442d4c5b98d6262408b8985004a008c1b68771131a0b2417e887510ee1ff43f9896910b6229418f89b907da2f843da822b046a1c8c35f89a8863f00940108253063e1f4462d841c98ef184c6384c7597920c02639c96b121d31c61f687b698df254446e4c6d92d62362635c117130a0dbc0728779183f1b8460f89a9045608d45d0898c98d30dbc3bb4c6786de1de2632c0250042318e368825c98c30a5418b4c4f973a243a60fc6c70dc61b846278c1e98bf317c4d44c4f9352313c4d24c5f976e269262ec8191256227244bc95b112d316e1dd89b498b30eac1be4c2189de308262bc7fb12ad23ee4ac88fa903b23fc3f8c0730fe2207262ac3b106f9314e297860b0b2530be16482fc97630dac3bc4117822a045c4cc8c2f0af615e45d84c5187961ea2627cc31176d31360b483a090c31fec4304c4b8e5e1eca624c95110b930ce6218792976326c44d08bb11865311e30a87ba976f009c0128bb6988b117c34d4c43962221e2620c725187f19d43554c3d8cea1aba61dc6750e4a1b243564c3985ca100c1cd4c378c261eda617c0ef131a039401280230af615e42b381171362268461987d7185e26d41ef8bf513120eec1808c3590ee1fcc45284249867009c01280210ee61b1c37086e31352269433a825d0d1e30c660d885a985f1f544dc87b7185b25a43fe88a3084530ae39f87c698530ae40434c2788ca1aaa612c36b0eed308e60e88a4984313c43d94c1f804a00843638258983b258443b4c1198221eca60dc961122130665978858978f2c343928bc6982f116c2ad4c15910225ac4514c138fea253a608cbc5161920d64ac8834981f253c4a888a6981b071420a4c0b8f6e13f43da481580e6055440a883792b620da604c6c7180f0094010825c980b1bec3648b9897ff2ffc43a4c03896e16d2600c72b0f652ffe3fe89690f6d2ff61e5839a97f7254c5fcc91f0d592fde230806497eb0b741b5833897e70eac3c9485f8fee217a5f8c4b50b6d2fbe22a855a97db1c5c0324beb90ea1ff44b487b297d31e4c5f3c94d17cb25844af4be38fe6257c3c94be1804a008c16482fd06422f7e597887497bb1fcc48d4bdb8c1e1eda5dacbb510bd2f6639186be97ab14dc5ea4bd7896e16da5eac5dd0b612f4e3fd887e97a31ff44b487b4979f25344b0887705f92f363f989110d1d23564b088d497971a3c5e4cb7f10f52f1e3da8bc592962f0e4b5896897831bec4d24bbf973a252a5dec94f12a224d25ddc7ed02a92ee62df8792976f19d43474bb59272254a5d9c7e310c609825d8c7d50fae26e43be89b4975f0ba4173801c90ab252442a4bad86f622363fe888c9757009401182fc9753117c24c4ba78dba1dca5d2c70b0f492e8e40b88bf929222fa3f3c073102a1f9c432826096c716e42c7486996c621da3f6c83b0fda21a41304ba185ba0dac19d4b9f85960ec417c4b9d92d624625cdc4e100c92e6633a868c972f065c30184d709ca1bd25cac7d50eed2e0626b8b8097270b244b4896f0ffa1fd443a88a3110a0bec20f810f06452e362888b8c97231d042888086971f09d437b4b8d857a021a5c5c4d9051e01922c8c59115892e2613783a0970f13642da4b8586861b243ad8235042a1ab45c1c255123225ac42c4b8189b21e8a5bdc769071a16c25b6c91116c725844a64b5d81ee03d458c4b5186421ab45a4c887123f24e448f4b4584121a822c8cb491596286c4f1859104e62db40438407168a1bb45a88b5d16c62b225b6cb5d15922d445a48acb0b222d14375826d1436268c2548065079e2db25bbc0af0ed52d465ae8ac9168a16441368a1b13462d4426b85fb00c92d465ae8ac90b222d14375827513c6268c3d48b51071600745bac53b0ed52d265ae8ac9168a1644139827504da286c4f189a30f062d2455984b7096a12bc5ab801d010e01940b482ed0bda2d825b1cb630f912d765a2859104e609d41368a1b13c6268c3be877f15962acc25b84b5095e2d5c00e808700ca2d740b482ed080e2da60cb839a96c30e6c0e285b096bb2d142c8827304ea286c4f189a30efa1dfc5658ab3096e2da400e8b5982d216c25a2c59104e609d41368a1b13c6268c5b08b5d0ed22d5c55987830efe2b2c5648b450dde1be4593870b15822d641cd84070806021c5378b75003a02ac29d83df0efe2b243c18acb0df22d8c56087c70a1e2ddc5bd8aec96ff1fdc48a4b7b95821d6c4d1877316f61a341128b7e96eb0f7c3b4875b0a7210fc5ba87a7032a2bb45bb877316f61a341048b7f8632085452c4b7b921e1ff44408b7a96fb03bc1914b7b8ebe1b843bb8ac306822de611a832096ef1b1c36486bd15852dd63e187d10a2a2b1c28b86d5160e2dce4a787f5126a1d625acc9a313c6164413a8b5d16ae2acc3bf8ac9168a1bbc50d8b2716c2)) (q (ReplayFast.packedGroup 6 0x16e42ee8a170efe1e4c4af87f3129a334c6aa4d458df61a2a69fc79f00ae014c3038d530c0534f651588d98aee284a3fcc7f9142635145158d3d19ce27fc46c865b0af2286a46cc8d9140e34f46a28c25145534f646c8a071a7a34fc02a805314060f746a78a0b18720b942cf8d5d99ae1daa6a7cd3f145e0eec46c8a071a8a28ac50985b917e60b2c4af89630fe61fd445288791a9e286c32d877706820db417d89ff023610926a7c093012215e44ff836d027a349605c8c7986aa0bea46cc7f91a8a28ac69f8a2f1a7a284c2dc807900ea236432d87bf143618e429b859d0af227fc6738a0307760b241a18c7912c61fd443c82f905f602e42af845f042a287a673c09301220dbc6924c799a9e1e6246cc5b91a7e28bc6a28a2b0ee61ddc1a088d913fe31a450183bb0d8e1b843718a23143e08d437d82150f32095463c895e91b31b1c5098d45145634fc51787f90c1216e404b809101de15e450d86e10dc617745118a1f142e1bec33a852f0efe1e3c4ae89630ffa1fd446c89130ade339c3454d5b8df21a726a8c78107621e4a6a2c7f91aa2257c3f9894d1a8a280c1ac8d55961635526a2ca131a7a35146a8895f0fe6253469f8a2f0ff216e450b877f19a62c4c6aac76f143e337e3638ba899a70d3c1b28cd3140e27fc07f80d919bd354669f8a2f1a7a1fe42dc807900ae2fcc5058d510f1e328c3c986f914060e8c51382df1aa635543778d598972355e29c876a9aab0b7c3e2876b19ae34aa6a9c5370ed5354669e85b91a7e28bc5f98a0b0ff201544c1877f144e285c31585370b3a167c50d858313fe35443cc83a30776280c06c82df0abe0c641cf845f03fa08926a8c05513061be437d8a1f08be1bd42af86a104ea03641114bf38f022fca6a7c6f919e535363c08a0a9753025c0488ba89a97100c3e44d498d8e351e1b1876e9a8b18ac6a1c577143535063f9895f0f1d34fe3fc807900ea179c2f886389a7b1fe403c80750c7a177431f4d3b8e4a1eca589cb0b0df62c4a69ccb9d12b934de3c982151a6b259c5e982f89a6725a4698c96b126134be3a586ee9a5b281c519877d00ee01d420a8c7112d21ff44ae879307460eec1d58a03141634ae16f839a9a53025c04886c70db21264693c45f143d349606c813c9a4731f43c94d218f1e347e63e87b29a3b2c4c3b74d1b8ab2124268cc2c905f1333e2328cce8fc302e43f04d1787be1d4c39187c89a2b034c18c4d1386e603641ba4d1183aa27fa639c2151731220663988809a1f08543474d0d9416281c172839a9a171be43454d0988da2e8e5d180729a0f030c17e4d058d8e1b8c50f86751a0708d43564bdd846a1d9c3568bdd127d34061f68c7119ff0c8467ec96f19f725444424cf992de33de4a8891c99eb0bf42a7868e99e71bbc5134cd985ba1daa669c09301220d041b2813b13fd1fe65078a1319a6283c04887f90126336409d8cf193fe15d45094cef87461e4a66cc7f91426283c049809100a6260c671865b19b215d44ff813501c600643b98097012201e44e1805713061b8c23186e108f61242676c215060133661b78cd899d70fb41934ce9846a096a673c44519cb11942484ce3941e337450947f99426283c3fc8cdd8ae2286a3fcca0f1426334c50786090cb633745098cd91406024c048805313061fe407f836d01c604f23fcc0e5141e284c29380970126024403a89c300ae260c503810b0592005c00c80a5015a02bc09e834119c622243fc88e10ade119424b86e308c61242671c07700aa0c94191823507be0fb41f08a231466282c3e483a10e6a09e266ec093012201d44e18cdd19c228ac612810906de04f2670c5731425337e049809100ea270c082810b06d204f266eca1300ea270c052810b184a334a66dcc6d129533662ba89fe99af01d40298cd5816a05b2669c5731455334603b8075079630942064ccf8e461aaa666c53f02d5332e39187c699932db43464cc784861b12662c2430d81330e2f087a6998312ec2db4cbf87ce2f6a456c41f0ff71fec4564cbd8c261eca65dc2d106452c46588891299730dac16e8312996f090c1034cb581de32ce1f0832299631be43d447e592b61f925a1cb4300e532be1648322995b073c655c3eb084532a606082fa994f0e9420f4ca586b22cf616583a505f1201e403805096272c4c4a747e38fc62cf2651c3bb0f25328606182fa993f1dac2208c950b421e8a64ecbc90d191ee61f387b89187256446143d98872135423143d787b2017c1eb433383f60ccc18b4c9b8a6e16c264cc4df09b61a6a64bc2410d7d32565c084b8992713842314c91954e1b245544c8f8d3e269a5a0c5ed1681323623b86bc991731e443b4c8981ae17cc2b14c8792a61dba62bc0d9026d21fe43f8c570edd198e3318562990b156424c4c838f0631c263dc573132931964ca85731331307e2f88c0988be158a5f0c3f3186d2ede14a8064922b0fb43da431f84561afa12bcbb504b9045e08b825706aa262212bc9b1022e0d040728be10d8e095a08bcbb71362045c4c2831f0ebe0094011877318d2262417e88770fe6216c60447f786de1dd218fc9b1176e1d7c3ad8027004a008c18f86c7122a262417e88770fee21ea48ac9b1063e039460f47f78fe61fdc42d89150d1e269436e8c6513510c7e4d8831f0ef12f863bc89b0863f26c45db875f022e) (ReplayFast.packedGroup 6 0x1cd43e34d418efa35025abc95112250c16182821f16ae1daa6c2c3ed1b030b2465183431b01343e33a86cd1a1d360e5d7876a9a731df437d8c411a721e3a6c0c96319f60c8a445c8af111535f634d8a1e9ad31dac37786f1096e08146b44d6580ea014c6a7c0b302d534163858d62975f260c4e18bae99e71c8c3784ce18ebe1ed2668c3df084504763fc80970126014c02b811d141e17fc3028d6512d33384515411d99e617c450d811d1a79237604b8091138601e424b849908a211ea46ccbc50f6521de6a787b690bb0bbc3b5411d99e621dc3fc88dd023a28cc3e387cb0eee1dcc46c8a230e460f7c02a805312d21be43d283a319a20f5442e8403114e281c4a8891d1a0925a651187730d8e287c4b489511abb24d43a949698d8e244c48e8c73140630946828a06823b33cc2f88a1b11ba21dc50b860f0f06287c6ae83a3023a281c1f68c7112d225ac451877710bb0d0420e411d984a1ddc3b98a0306820db436389ff03aa085421288a712a2217443c825d023a0c026aeca170c1e1e0c50f87a50df235f41f68d5c9afb344451186c90e4a1edc4b88939126e1d4a688c6e10ee5237646e8a12990b1b246208cf90f6d23766be8cf30be2286c50b87d11466183c3c1879f012e024c04885b90a5e36044b7896d12d225444b0896b11ba23a44518593027e343468884650ade03942bc89ff027604d43b88c849a23025c04980910922125c2ac84230ee204f46884d81942e1e0c61b8c771ab935fe172876a9afb33cc2f88a1b142e1f44519860f0f0621dc6be8341012e024c04884910ab204f41b089fe9afb287c2328d7d14461b243928c4119f21eca6bec3411af31b843bc4cf390ee285c3fc80970126014c02b85b90c0619c46bc8cf3145535ee4ff8ce7140535e650980931af20d04048857b13fe04f406c8359140533ce6798a129af31fe404b809300a6015c3018671142e28bc3bf8877143e16e45098cf3162628aa679c52f145e1dfc50f805500ae1f543908a330df6186c3c7895d12d6239c4b4858f0f66126c3918cf29aef2fcc6b9cbe70edd35b639187b499bf0f7c19b488592ba25ac4b4896312a222141f683270f6a08ac39187251446253e36e86be90ef1fe404b809300a6015c43b86030ce2181451785b91ada28cc3ea87f31456282c66f8bf312c625444a7876f19a70d646694d6d942e014c02b88770c0a16e46b98d6c9aeb1b8c5d44d738746284c30d8a2f0efe1e4c4ae896b12d21ecc5d486df1ae31c945114d6d9426285c30d87ad0a5e014c02b88770c0a28bc3bf85b91ada25bc4b6895112c2253c4af88e90b2604fc6968bf314160b946518a031ae228ac6a48ba89ae30dac18a8d6f8aaa1daa686c3df07da0f9c6864d6d942e28bc3bf87b718e235761ef83e7140e282c1728d5d0735353e5e2876e90ef21dc6a78a269ad725c43ab8d67927224da6b2c7d70ce1353e03b8055130601e402b870b0de21bbc25c801b0872110413b8b6b193f0b7c3b548778ff201dc02a80531306270c03c805710ee28ac6b28d67193e1d2c36e869b0d3a1dcc6a787d70bfe11642a984b90ed61bd46b4cb4d04ed327e02a805300f21f443d287cb19a20f541c38385193e1bd26b3c07700f21d243a387d1174d359603b80790f361c2c5d3874690ef1fe404b8093012201dc029807900ae21dc3cd870b0ce21d1c2ff845f0dbe126243bc877144635646708a0e9ab31b7c6224cd399a6280a43bc7f9012e024c03b805300f2015c352874b10ee17fc3e9867090ef17c443b4d5585c61daa6a7c07900ae006c0fe84b90de934fe1f387b4984f005c00d854096bb1d8c190490386462d741904817902e01ca46cc735144d1fd648289028fe71fd42018a070f8216e403c805700a628bc46c8a170c0618143bf87d514560d3c6aa894d0fe6257c3c78ca3144e1be450186ef05be356246cc7f50f82270c4c188d90b422d5c5c78a2691b31fe44e189830ed62d341c98d4e8ffb00640b48cc08feb1fe402b80531a7e1ff43e887d50f9e180c3038a270a6e28bc3fc85b91386015c02a898311b20e6416382e5169a0b7c5038d6314060d0c37c8721077611643cc89630fea21e45af82fa91b3270c4c186e90ed6358c5a6487791b2286a3fecd3f0ffa0e6c6ae85a30ed51ff63fc87cf145634fc2dc82e505d60b7c1768a0714060d243fe87d3145e0eec43b8a2705be280c1728a070692270c4c18b4d0ff216e439a8d6314461be45868be70f3121de03b807500aa014c50b816d0efe0e74651827912be1cd43f98a23129a2c323feca2b05be280c1728a0706920bb417589c313062d343b482c70ff21f3c3918d3f00ee01d402b805500a6309c3cd8d650bfe05b41ce82790dda1cd45118b0d129625343fe87f3123221dc6b384590d4208245af82fc9acf28ac51186cf143e19d4355846508a2110a6b2c9c313062d343fc8a271ac71da425b8b3b072e16da613c2df14060b9450383491386260c5a687690e461fe42dc805700aa014c51786070c06289c39a84b7144616dc3678b0d072e252c4a68b3b0ffa1fcc37c87211232257c22c878f08861d6c6134d3f80aa014c3cf8d3f05be0f726a7c5b7096e289a69fc79f00aa014c1ee879f074634fc3ea8d4e9ac317746afc573141d353e6a7876b00ae014c30289c313062d5c2d183a104ea289a6a7ca2f1456))) (q (q (ReplayFast.packedGroup 6 0x239a155c8af05550a264578288836322bc0d8481b915e206a44ac8af1129208648288209033241440c4873920a23ba438c90511c113fe49c84fe904724e44114767928e1d9a437c9450ecd21b64a08766908724f43b3484192861d9a33fc90b0cfd20fe484867e904b243433f44ff919213fa21ac8b108690b6e43982da855721c4155428990de0a22411c86d051106c642181b0904321040d8481f907e06c2051c8210145206e41280a29033208c0514811903e028a039c81b00e5203640c807280a32044028480b901601423f7c80d00a100263f780088fd71fac00447e98fd2002269cc6c91a712e4e1a38b92989f19d46274b19806a2c626e2c0b31b891ff629f87fc95f31db457c433385ce0cca3dcc7850f712f863c28be09b5b00fc6d64dbd8dbe1042639c2e71b792ff616f8bfc97231b346394b23807e2e4207dc03301f5075e04681d68193008c064451d8f0a2c8a10cc025043103e601980f8847b00d411e446d806e11b2238c03708e111be01b846e889b009c2264043811e1472010c0210085031e01180c69c571df458f4c938efa1ed2291c02f192511ee01f847a8587025c29140dd80560372070c02b01c1037e01580de81c700ac0714095812a0b0a162c0950589077e04981de83c7024c0f14045807201120f2c09303c92e3601f8b8c820b00ec082410980760422083c03b020d093601e824c848f00f4123410b8076042a160c095058108a6016822883c3024c0f0424b807a092a124c03d0491118e0178462844b00b41124227805a089a111c02d044535a626a8d6887b300bc1ec4e2983aa0d5c20f4e27832e181c712c06307b9388e25a85ae9c4312d437a4e1f9a661ed270ec4b50ddd386e25a87370ddd386661b8a909c2f12d428a4e158c262a42709c34716f93846374869c9c1f1bac2da4e0d85f221e64a888789c17186c5494e098e1a1bbc26a869a9c0f062c1cd4e05837e0e6a701cb270f49380613683989027204c0394dff89521bba6fec28f04f137ee2e88df987861e4a6fbc2a9054e0c826fac6170f6d030606083c305f537ce0c082fa901f014447e880e9be31be435049378b7e2a4a480c937127224026e6cdcd0ea137be3be87909bdb19d454b4c5d98ba01ca3f2c7e5001122e647e88b8916f252445b48b592b622d26f5c20304020e626f4c77f0b7e1e3a4afc96112be1e426f3c28b0731379611c867d0d59378e290866a96532ca40394de184da0e726efc2750731377616f83989bb711143474dd788ca375a6ecca910af628ea6ebc517092137563be8dd38df61e42698c6fb1b9d246669889189ba314bc5494dcf8ea637363c88dcb97ca24ca6e4c45d0d35371e1d0839903122d1a38dc70b0de11c6638c80630e35371605a876a9b871a343488677089924764a8891d0d59370636b87529b7f0b441f9837c9b7b090c19f4dbb80c2017c38e4db98a6e179c3d38c9b1b6f16bc14c818917020192208c4770d81103e2088081081d36d61fd8db38c4a1eda6d8cacb150636be1f3841c99ab0b943b58399073e100466a4dad88022e326d5c86905f136a62fd85f900c9369e2fa85f700c93696030806307a9368e0e284129b430c5c189819301bd367e1d58a889b3b00bc34f4d9b869636661688d9787c20c8249fc93f0ecd339611a8ce50d5530a601e8c289b2b00ac017855e9b27102c3e54d9185960b245334d7d842a35f46394d8f93e6021a6c6c5b10b66110425d4d898cea2b5a409c959102535f65e482f89ad310e425d4c4f8d56313c3454d65805600bc2b04d618fbe1f1a69ec3051456284c08e8d3d1ac2286a69ec3051a792ebe5098baf023935362f08aec906701cc07c8819125620ca696c2cb05f1349e201833e975f179c5d78a0e99cb2d241904cbd8fa21f1a182c11d060a179c5078a13175f178466e48dd8efa32f2442c77d0f1d0c1608e88850a6e01dc02a89831386015c1828723144e35d43908d688fe71be43ac4305860a288c517888511ba35d450f86750df61fcc5d7844512231a2c4888961122724cc3a947f3945e1bec1828a230cea16e444288dd0d5634e448d8a3312c2257c489878f0fe6353246ec6c711b92ebe04b809119c92d36364868a922716e45178885169a244c3c786fb1a4d2d36517811d110a14dc3fc898313861df43c08a331416289c3e5876b169a0e4c5eb4913975e244a671c30f0d3d2ebe3c786fb0dc6287a489c78f0df21bec6be4885945e1fe404b809300a6015c3038671060a288c04b8091138601e42dc87d514661df44428a1f0cea1bec3648d390f1e11944b1849112a21114489868a910b1b8c24c849708a611ea182c11d110a179c1828ce291af3624509488591ae0c1450d86e1144e047450987f900a6260c4e180570b7228bc30385370ed636345a68baf1aca1de44428a330c2634b26c6c05500ae12dc2db8d650e42358a46bc3051436047450988d7145e179c6c4c571141d235e182805300ae1e246ba8606910b0474513805300ae0c1430385370ed61fe403b80750e6a1f1c3e787f306561032182c6e1144e047450987f9012e024c048898300ae16e42f085dd145e283c2938d8914661df424b849908ea11142318779060a0d044b1895111ae15442ba80b913fe04d41b680e5110a281a182c98313861e3c65186f914060c1434e4d8b92a2235a6c4c7d51b0f) (ReplayFast.packedGroup 6 0x1f8417e4f258a662322791c233045e2c5a46cc8d90edd3c861ac876e9e3f111478ec69f0d363c6e14b82229e330eb478bc21105f13c5612e825b03d208f2788c70b1e2236a43d14f138a6a14cc0a78b169e231c5c3d28295051a1a8437886f508b2143464a4f0f953e3c365648f0b8ae22aba784c7a30f4a2e047674f0795963c16558857115413c0e54d8f018ae22b1277fc44504121a7a74dc34106f20db474d8efd87ce0e9477dc9751df31fec20e4ef78e161e8c3d2869b09c23b3e0cb85fe97ff2ffc7798ece9deb1fec4ba4ef38dc61dca778c35508393bbe4b7896d12ea21e444787fb1ddb0bec1be8e29083e05cc04e819d02aa032441588389dd70fcc1914ee98dba1af2767cc411d9e3b9e5738acb1dcb15dc5584ee392de3b866098b049d9f3a5476c8ece9dbf0d745824edd81ae158a76dc53908b2110a5ffce951d622ffc52d8ad51cca3b664ba87fb1daf0f9c76ac3551da70e9420e4ed192962f0c7324bff9da22ffa75fcac915ca15dc5574bff9d2a3ac475f8bff18813aae1fb83f516852ffe7558e951d622ffc2bb8ae69d573a547588eaa9da33a547588ebf1d623b4455f8bff14ad3b462978ed114b215e451a8d1114ba19d47668a651d62293c76782d11d4d3b4629782cb1d623b444e38875108619d46888adc9da33ac45ff4ecf9d623992766c36d0eed2e8e0a88b3888df00dc1fa87b309f62e8c2374ecb95822a9c3058ab49d4b3a945494a17942e0054008801311e93b267578a969d8f210c43a89c69d8b0e944b04ec38e6a2ae2760c2cb11913afe5588bff14a93af62b88ab29d772a0c53e8eb98ae229fa75bca531d6b2964759c57114a93ac63c28787157d3abe5608571154d3ab61fa8832906320c440b4eab97fe2b2a754ce5d1d4f23244b64ea595663a8e2b88aa297f308d45fc4ea194ae182c52a4e9f95561cd45544bff87ce2ffc4e34e9d918a128274dce991cbd271e1d289c69d331e143c18a809d2f1e1472f4e959d2a3a5c559861b15493a5e307861315453a565658ab10c162afa749c2d106413a4613386f29d1f2b1c2df8aba9d1b141428784969d170f84744c3ab08393a1e13a8dc69d0b1dbc36c8aee9d07146c28c8b429d030d4c1b38a369cff06fc0b64e7d959616fc55f4e7b88c21a8273cc2b70576081a73bc2410d8939d6042850b1ce71bdc4be82769ce31e045444e6f8a1e142c221410983860422736c1d50cad39ae287847a9cd31dfc55c4e67958a16fc55c4e5f9cbe39961f387b69cc7397453a4e61837e05aa72fcc7114cd36760168d9c9cbb0fcc3db4e5b8a261d2c040863c8c7700b401583168c6f18ec04186369cb301fc03d863c9caf1e043be8a8e9cab070c0824e5388b61242728c451092135f671b8d7c9c9f070c0854e4d8dae1b6c5684e4b85c21daa724c31506360b841124e4786c20d2c51b4e458df62b3a575c53708b212dc2b086ef12fa16d43868aea9c872a2c53089fb15a1390656085bf156938ee53889db149d38de71b8aa50af629024acce3912b238ec3c74e3f9c7a180c2ad4e3d8abe06542ad4b7585c62dd24e9c7f90bca274a71dc791076229642df8a569c731dfc3c08a809c6f15dc2c18a3c9c6b24f42bb801c9c6723d42df893c9c6310e422a89e6939f005c17189ce9c5f1e046a8878f1c5b1bec52d4d7d958e2ab42bc8a489883296452a857714c127ee1d887810df6276c621879093ef0bbc01d803d067927ce030816a93df00b4015831a93d700fc01e86c48ad719d411a88c90d5e15ac19249e78dde25f439049e38d4225ae0fe896a93bf28d41b68a4e93b708545cf49d794e20db452149d38b3a17a44be8064939f034c4e5c317062a0a54112495992b22a043bf878e938f0b2c1aa89c3842a0be24e0c3e1136f0d2c20e499f896e110a4c1c6e30ef125f6377828f0ded25e60ea8361084925ae145822292c30b441f0834b046a0c844adcc150839256654185bf150125461a5823504b615e4010494984262e62480c65712021d624a3c6cd1af925163648c40803b266c00e4943932e250a4a0c98f128124fe4db893e927b268c49e4939936624e2495c9bb125524964d78924921b262c486490b930e242a484c9ab121124164d3890491fb264c47e48f5933e23d2043c983010d23be4c188ee91d326044744039805200e2450c01f1141011601480448043022c0188020810f25f40434015802a021a009c013010d00460088086803b276c00e494393ae00724a0c9cf003924fe4fb801c927b278c00e493993e60072495c9fb003924964f7801c921b272c00e490b938e0072484c9eb003924164f3801c91fb274c00e48f593be0072477c9c3003923a64e0801c80fb01f400e407b80f6007201fc03f003900f601e801c807300e400e48a192f2007203fc07f003900ee01d801c80a3228402840099142002244fc8a1113d01ce47e8072900b23f4402483d91fa20f2406c92b10191fbe49587ee8fd724ac3f547e992921fa2472c94911c920c64a488309057252441548039292200a33fc95b0cfd239e4ad892491c3256c47a48c592b62312432c95b10c9213e4ad884e9053256c414483f92b220fa44dc9591135218e4ac886290a32564428486d92a221b2464c961127d10d64b084348147258405148b192c223a2447c961111d210e4b58842902325ac40848af92d6)) (q (ReplayFast.packedGroup 6 0x21fc5608fa91aa23e9c43a888d1f493ea64ae8bc31d2a1eda7d3c3b1059634b4104837912b2354437c8fa70ede1b1c34e4fa7929a252c4478fa597860df42c587b69ddb223c7d64e9b8fda0de447f8e5707ce3bb47da899d13ba28547db8abb1d3621d45e98bc312ce3e943db4e9b9f6a28544ee899d1dda0b2c1d883791a5a3c641058e9b147e3e9c3db896d17ca223c4ac8d5106fa0dec2688fa89d373ed474d895d178630dc5514e9b9f6a28544ee899d1dda3e9474d87769f6f15dc5514fb58b7e183c6a88fb398fa1eda4dec7251531205625088c700a226f400447ed902a1fb47d8c34506ba0d6c53d8ae71d9a29327a3c1a5013e0552687c5b90ab91fb63f68815154214dc16588ff0762343c4b1887905f6276c56a80b91f3a2a82687caa10a6e3d7457383b11aa23d1c43d8b7f0b722a842ad844515ee344456a8d0f15b93ebe33a86cd0d1d3d1e2dc8f469f57069c7b64f5d95420b2c1d8887f15aa3eac1d8887f15aa3d745504f4785963d1a7d6c09d070238661508260902b1fb42c3837911fe395c70c83e706aa28644d089e105960ec45d6896312ba21e44468bc305f60df43da87b7181605d404e872d035220525d6c2cb076235443c884d1175a23dc0bc818106fa0bec43c889091ef175c3f788f69f57258c43c82fb01723e727aecd510b722bda70cc7ed11fe0f9c1bc8e5706aa38627a6c0131271386670c85370b0e0b2c1d88eed1f560b2c1d88d510b723d747a687b69f53203c7d44eed85960ec47764fa99eda21ac7d44fab92c6257443c888d178634b478c82fb06fa0dec3da87b704160274151861717753ea603682609ebb190c6a84e1986aa3862776cdfb12c6257443c888d1eb938662c38eed1c313e9e30a861705960ec47d2896312ba21e44468bc305f60df41bd87b501763d2a7d2c6150c2e0b2c1d88d510f22173c5d68809162a1cb43da896f12da21e44478f6d06f92eb61658bac84ff07ac13f82609f472c443c84f9984220bfa575ca9d0a6e28ac4d98ad11f322bac06b80cd0ab61bc449c846104d601927d0c20b04c13e7e514857714213e7622f855e9f373d6c58a4f99953a3e5e29b855c9f2b34b478c8f9384162ce27bfc4590ab53db61658f1905f61fbc04e883b02a91fb63f68eb59efe2b2a3f6c2cb11fe0ec41bc8e5707ce1fb44d08a191d6a01b455285270c4a3db43db4eb58b0e3e4c1aa8a1913420b2c1d8872d1d6a1ed27c9c5871f253db64b7896d10da2f944478d510f220dec2e985d503f20a047b64f9393c2268450c83551f230b2c1d88f8f18163ad64b7896d10f22f944478f611e3235441be85d31d6a20d44034f8f85960ec4406881310763e3c6a887910ba617544038bad9e320a045d688749f1f0b2c4b1895d10f2223475a837c8fdb0b2c1d885cd1aa225744468bc306fa0dec3da87b70c2e258c2c383b106aa0a8c43c87ec9f1b031417f47ed9a5a3c6475a820b0fd93ad61658f6105f602fc0aa4bff84c20e0247fc37917fe23fc5018a631d6a36e45294f8b88962d0a7c4c61314a93dc63928a5c9e7f15fc51a4e158f4e1e9438b8b40967b19e433b87e491ff2ffc1bc8b3d1592286c47f8db9152923fe5658785143227842c3837907ce0e941aa8f7111fe271c6968ac1041238543da89750ff636c270acf3f0d3a1c2c56248ff86aa0e941f38785059621d460e888d178622941be837b0f6a1edc20f81a9054613f40b988130fe2211447f81d70aea189a59ece15167a3c2a7c3c6131a753e1610082769d5b0fdc7564f8390b6095259ece1517fe2cf43c28f7e967b2cf47bf4f818a4e2ac27bfc57115613df61f08a7a9ef7210c487868c9ef30b9c174892a9ee7022c12e4831854e095207dc3231bee20c407d4f718a862bb277ec3a30f4d2cf61aa8f711dfa3dcc3d88b3d114e3b4a7bbc64b083d3dce77e8b3d12de399277ecefd042a399430986171ee62a9c7bac70b15553dce3d283a30f623dcc60e88a508393dce3d283a30422082c16585871ec20bec05f872d083a2294447837d17760dea59ec87916793dc677e8d3e9edf1fec7694f6d9766201a7b5c9a70e1626ba7b4c7fb1ecf0f9c7694f6598460bea7b1c26b0de13d8616583af1ddf031417d4e1597fe0de470a878514663bbc5744f5f802a004401e4f5d85f605d41be4f1b8d3e1a6c0fd8f1a9eb720dc4328261070202740aa4f5990ca2c527abc70f0d413d5637e851b0ea121fe10a86d910fe34b27a9c1930ab93d4660d8f4f842a1a427a6c96f10f23d1e17d80b90ab938565ff85871c2a2ba47a38613155d3d1e1aa8e651ddb25d43fd896d111e25bc43c82cb07ce0e947764e1586f238545198eef9b722a8270acf471c2a3bba7a5c2a3102936de3d387a31b6e16c2777c2cb0b0e0f9c1d283551dde1eda7a3c3791e8e36e27a4c50b1ad13d1e2f387a70f460a641bc805307a93d067a0837c9b73179c3d387a3053214dc6b28db91e8a064c0328b810b6a029c7304f458a6e179c2ae4f438cf619f458b4f41912a25d279fc6dd1e7b1c945614f3b8e162b8a79cc57f14993c661658f188a930bf43b085490d1d3cde174876a9e6b15fc51f4f338e4a14725efcbdf138d3cc65e482fc9e5f14ac29687e28a6b14d43f44f2d87ce21de1b188769e5728844f48b429e5308543f04f2792f22704526836d14f51f8660d8c1d0d1e) (q (ReplayFast.packedGroup 6 0x3e262e883b50f251fb61738fc481e703cc3f68f2f8f121f6a741c3b311571c0c3c8424f8df61d4a0a5c57114a503ce4558a6514b2298c80e8f8901e505166b587b481e72964810834114b20f9c3c287b712ea1fec4b88d6712da223c4b78cf716ae25cc50089c9131235e44c18ff914ba296c3929023190a19d47aa8c3b1b821d5c12782330dfe14647d7842901e6294c0a281cf08420ea44038f2f0fc60b6443641458a3208cc7418f230752051416c837c81e728044e4898914b2150c2268a551166204c3f181cf029603cc410502187ce1e143db89750ff6108c0e7841d074e0ea481389711ace25bc6249021205240ae7598a52a05328044e4898920521d5c28d8e8310122004010825b046208cc4ef8d7914b940a63c28a011392262436886d714ba296c6bc8d5913be1be41688d010eaa08c47415021940227244c4872d0e56408458a8fed14b6202436b86fd0eb1409e1b081d50845409611a8e92a04719f411786aca0431c8c3928a5f14ba3f7638586df1fba1bc280fc8b51012084c6e1501d9156310273ecfc30ac1276e1f389da91572eec45583551cf93b961a089829cfb39f44fd8ad49cfb2b2c7728bd312ce35442dc8e7d0b9a2a8480dc53715ed3c16130837a9dcb2b2c7828ee515ce2e7c80cc2091ebb1b8c5814ee587622b2c1ae887f0afa2b545508f5d1aa2258c43c8c13173e08247724f5d95960d742be8aa11cfa14dc7ae48ab97761fb45749019159622ac1aa83a520363074452864b0849406e56588ab06aa0e9416582fb01723c147a28e9491570d541d28a31137222ac56a8215138e1b5c43d8c1d1ace217c452825d12f210940e986550eb2008437e86ff1006202a793c5e70ab522ae78283a5115630744528f2691570d541d28a3113f226e416582fb1a5a02e41058f451d622afc60485b90f363c9c45288a31156223c45887f52036074c0a480bd1fa2195c1be85330a320f8c1f28b16a0370d541d282cb05f6150c51889f91372406c80e4f279e4e260a80ec355074a34b4105820905960bec45788430b26163c0a884330d3a3e543f586c70a361314416890103aa032280dc0b90a4a3e72483c7fb120d40665dd8ee6a02f19d456e4fc98a6e179c57b4db19f92075a5ddcbbb1b6140560fc8260a02721e417d50118ba61754755854d07593e86407886b07620b2c7d0500f87621e1443a8bd31786259c3d98d510f221cac2e985d50e063aaa806c7010ea136c650c89e10f0a0b2c1bc83e7074a0d546d888a7114a228c43c888f17863c64696837d06f61edc805cc0b0f6a082c0d482a30fcd402626a85b4a00f2f9444150058dc61a72621cc431aa132861ad8ca0a0071734548500198860bea7d5c983152d3e865cf8fab1f413ffe29b8e949fd71c0c37d8feb10113ff638187529ff7008c01282fe9ff31b1c3bc4ff79ace1d527facc6f0add11be3c287b707ee39742378ead0add3fce2df8d509fe32bdc4f24fef84be1c8c396826110d6203c3788a249fdb023c7414feb934a1b744d44fe99e162a7a7f3c527155d2eee3c282cb17760f9c1d28355083a229c45288a310f2223c5e182fb1a5a3c641be87b70f6a302c0ba820b0352183c39689dd142a3e6a5ddced90b0e1e141658e650c2e0f9c1d283550f6a107439688a7114a21e44478f1905f634b41be837b013a05d41058bba9f33140c16143ad85960eb47cc4fe587460bea7e5cfcb0b5d3f8e5f38d509fc31a847efc96b0de93f764b5869c9e6f14fc79b4fd18b823f4227fc809100e2c543f1872b093e13fa7edc3e71fb30e947144fd787e62df27eacfc30ab93f4e173876a99630e8c6584e658f0a39927e8c1490b25130e2c984c30b313f3e07c856e9f9b22c42cc4fcb837e16d27e4c80d10953f1e12286c49f8b08fc19b4fc3830e029c06e4fc1830e15827dcc88f11493ed636982350ede2cc47494df3859637ca7d0cfa107013d2e16582fb06fa0dec05f81a91e953ec638587a89be70ebc6f94cbf8e161a82654c2cb075e32a262cc38111ff097c3784001800209823f6c37911fe395c3f68a6514b2316452b85bf197e3eec4b64cbf94b232fc52b4c598fda23fc1bc8e5714ca29642c38fb11f7225bc4b6897519f62f944478fbb1f6a293c16883f318b23efe1d9879105020dea62cc3f30ba2173c5008989100e20d43bb82d106820c8c7a38c589f6b1fec7668a351f6a1dda7dec3f707ea2c527dac3411f693eee5f28bf29f731fb447f83791cae299452c8f891cc93ede38389489dd70b447754fb587ce3ad27d8c7ed18813ea636982351f4f2ccc3b74eb58756276e0ea841e92b3280c0088015002624323f6c8ff0fda25647d883b11cfa35444ae888d06f2395c16589db157e0df40a481511d6a259c3fd88af12c621e45658d2d1e320bec1058e9512f228c44fc89b90192209c4168ab10fc61fbc2978fa5893a163a772c76f0d8e2c0a4edcacb1dca2b9c4ed8a4d1d3715e455849db9d9a3df24acc35512b124de2e6893692b31fb416588ff07620de472b8e9b15660f9c4ac887517a622345e1896706fa1edc2c58d5092b30f9c7d283b106f2395c6968f1913b608241058ac11f522acc50c89a113c20b2c1d883791cae25646a886f909a2172c4058e95154a1edc297896f12da21b4447837d0d3a054436e87e90cf62b0a7d2cab305960ec41bc8e57158e) (ReplayFast.packedGroup 6 0x1e1416580f30c8203040fc87b712de25b443c8c1317ca223c6a887911d060dec1be86f90e0209440bc82cb07623fec3c28379173e2c14104820b1452390c4048807119a218c34e82610d8e05120fcc1f904a30d7455641f983f225bc6098b05155907e62c687850f662844556872b0e4a3c641658bab07ea0fcc1d887850db62c144a6895317ca217c6a887911be61c044058eab10aa00c478a40c181e631ac1d8878505961904060835d06b60d144d889f1145209443db896f12da31bc5f2888f1aa21e44741837b06fa1be438086fb04be05e4404880715be20bc41a8863075a23dc7a386f10a4e15bc37a850d10da10c40fc883f04c21a9414e874a875b31bc297814f02a221b407c81f90ade10c43f1425181820d741ad8a49145227c44d883b10f0a0de4128887517a6403c5e189670f6635443c88e830e461cac56f85b90df21bec27f8aeb157509461fa80c106ba0d6c51489f113620d141d887850596127454e8527075a25bc4b6897118de2f944478d671aa23a0c21685d50ba61cac3f7880f107621ac2a685c505fe0b2c128820b04c21d5c1c084ed1e8e15ba1d6c5270f0a0b2c3d987250e560eb405f8ead085a258c637886d0ade10c4237442d8f0a35447418828875b3ef41d8878505960eb417f820b042a20a46a889631b1621b42a8842d0cfd20a62ea85d31d551276060835d06b628a44f889b107621e1416586410a86127455d882912da2f944478d510f223a0c2e485cb0df21bec40387ef15a2218c4168f5b05fe03240018fac9eb70824472c45f0d4120a61fa83f70f0a1ecc395881711ca161227fc5c90b963aaa24ec35d20a202e417f821520422b42060c3b10f0a0b2c2c682fb018212743db896f12da304c5f28b051aa2153454e449d9f3620a429784ff093a25bc4b68c1317ca2c146a885c5153913fe5148a0d160a17147f1449d8f0a1ecc3958b9f04163c6416583b105f62eac4fd8fbd09fe2c1454e8f61017e171475587e51aa21274776c95d115e163a27fc7850f661cac7de88650e4a0fd41fb82cb07620bec5d5894d12a62f944648d510f2219fc2188df30b921d3c77684fe90530fd478c82cb17561e14414896f12da304c5f2888f160a35445148a9d0baa174c7d0482987ea0fcc1fb8f9b0f0a1ecc7ad872510513e6e4f888538ae62752414cb9f04163c64514905b160a08f44a6882910a53d6e3c287b30e560fd41fb8b9f04163c6416583b105f62eac7de8829129a2c1454e8f6120223d6c66dcd5118b322544b3482985960ec417d8be5111e35446f98f5a8b1b0ec43c282cb10ea2f4c4468bc312ce255c3db87b31aa21e447418b050e461cac56f86f90e0226c44f88a291d5605e462c40c187621e14165837917560bec05c905101821edc4b7896d18262f944478b051aa21e441bd837d13e228a47218abb0b7237cc2e486f904be05442c6855d0ac62b7c7ca886d0a72118433d86f50de22b6439b84b881830b2c1d882fb01720de4060896f12da304c5f28b051aa2390c2dc8c0881830fd41f98b9f04163c6416583b105f6150c4fd87850f661c9439580c11f3614bc4148853047a416c7de8037006627c42b78cdb1609416e0458a2920171b6c5828bb504b520a6414886504c23e941c08891112621b4439867f086616627d2c151029203227cdcb9f04163c6416583b105f62aec7cd8b051be63f8a060c7850f661cac1fa83f7173e082c78c82cb07620bec5d580c101763e6c297900b12c6257460988af160a27c451488171d561fa42e48fa4a0170b2c060872b0e4a0ec478c8bab13f61e146a887910b921be480589e5143a3aaa805cf1907ea0fdc1658bab1ab23caa7cdc3f507ee1e1455d89dd142a2c147de894d111e3d6a76fc7d70be2158c33984870ee531ae76f8785059603cc8198c6b13ea28b41f383a506aa402a635c7d70c120de482a835518d63d6660e88a51ecd31ae7cd87d718d63d6482cc9c7154d3d66310861f1e321f5c3c282cb174e0f9c1d28ed31a5a2294451820b111e2f0c1bd90410f6a1c9413089e914423d62635c78520520f9c7698ba7114631ac55b4f9b8f0a0b2c31286230c36277450a83e7074a0d5476988a7114a228c43c888f178634b417d8f1906fa410410581751f35415e33d88c8a0ab178433687a30f4e063c829c29907a9414629b85dd0ab9207640e8626a09f186c555504d8f66412e3928ad6a093232c021500ba0163b4a823cb7f10814116018803513ca085412c5043811e1d5a820c78507ea1cb43da4bed8e2a2fb2818cf73042a28727eec70b005a00bc35047f98ff241027b7c02b005e265c2f885628ff3024c04b87f90ce53b7e1aa8fdd1dbe0f9c7b74fdd86aa3f741f39030a0670d5481950418126025c338503f8be21e9a81ec81320771ffc0105039808601444684f8d8b32163c0a881490b862ce20a2c071008605121d7c2cb075e3e3259fcb3f100d40de22586fd1e9d40d62f8845f188a158c38a871701ae0192819c78507ce3b4c77a87b6a0633074817c8a51da93f761f387851fba1ed44ba902d8ff63b527eec3e70e461c947b78b0515be2b644e38fdd15a13dbe7b78956a017229c45288a310f2223c5e18f191a5a0df4805837aa053271c55a50218bba406a76fcedf15c940762bd8aae8ca3194420f41458e5a05127e2ce831f12201c2e787010f1d))))) (q (q (q (ReplayFast.packedGroup 6 0x36544a150b78cee19e43f150b3846a0952857c6c70faa26ec3be86fb21572c7c8318962a1371df43928dce803f003c006800b1336426c4cb801f215d27be0e4866a803f0034005800f003e24fc015802921860db4859877313de072409a8e4f021607043e58ef30dc242dc4dd49efa1661dcc006800b001e42ac486801f127e0eec4f782c7084a229c43c82f9042a1b8c4d350b3801a002c00790ab121a007c49f90c307760db44c790b313de1f543b889bb1b3a0fb44d386fb217d430e859800d0016003c855890d005600a45ca813d027226ec0ed810b05ca00044c950ab803e430c8558986a187426c4cb8575133527be00f805b00b20d041aa898b05be27ba85bc9a70607093c484401fa1661f5c3bb90b30fae007c3d383a30f461be4163800f001a002c1a08303121a42dc4d38947218334444d550bf842a1b5c82388a7083942f630d8c82a15f15d4485401fa1661f5c4cd800f001a002c2f885e1132e23d485e8341216e269c3b98d110d8e242433a90bf003e11a42ba898706da0dbc4c7890d046a08545c186ae803f19d41a08527058e0034005801f0aea261c1b6836f131e0bbc11a90af13761e0c68050bf805e00a400786591cd6124200fc341058e26044bd801f0c32186c4dd87cb215e0f7c1958993131e1e1c8418902a17b42cc3eb8776a17704f409c81b503c142e624a8f99093142de01686811ed6401285ac70b200942ce4cd89a3213642b2858c6e10d7d42be3e887cb197a0af420380870e7626ba856c571132d42ae02d805905be0dbc4f7c3db13dd42a622584491671429e37c86fb214b1a844d350a390862572850c76903c206cc84a85b0a13f142c2da509d837a103284dc7691b2942660db87caa12f1f443bb509583720782849c707077a1e62848c70f0e1a0192847c2350cf60c9407a87e8a11b0dbc845c0d90629422621f850308f5421e234846b162d42161e883d300c92e6e3d287a307a20f4c5cd4bb78f4a1e8c34e8197176d42061e683cf2101420e4458766a10336a403284e30f4541fe6dc85e70f4e1e8c1e683cf09c6019283ec3a1073241d614a9074a0f705842da50798aea293283bc43708f541d60c483dc96cf2d9c441507387760bea838c39b051a0e82837c2c90776251a836c3ab12c141ae3a88bbd0edd41a60d9866aa0cf34ac1cf82b51bf9419636d8756a0c70eec1aa8215208d417636b86fb12da25c45f28d6720ba1d62830cdc120bf306c499501f8086407c46641d1877e0744212505d8df61e441de83bf07561e3c82d84c900de13ac27684f109de23dc4038dc10a5e20d449a893318de22c42cc8153013e15ba82dc7910f1e0efc1de84c92071411e5ab88790d1a40463b182f8a01f1ee46998dc09dbf17c43d187a705323b7c0328ffb89be3fbe33486730372077a76fc18f03263b7a7f1c36b17420cdc052840102093ef61b583691af93eb620183989f4313042264f9b8b221e1c5414f91a08e1a2a7c7c7811ed316445414d399436004c008893c989f19e4166886c966f083c59b48b587821c1c3c8454b8cf20b34464424f8efa1bec33a86c90e4a093c3d9854b0d56313c69c891b19ee009c2668c1b17ca24d45cc879120861d440c1828300a2308432288d10085152e392877d049e1ecc36486750df613e47b4893512662d5c5f2868b0f1e10a42a588bd0aca11b22a5c4cd116a152c2264f6d86d60cda7a0c0371e813da63be8725049e1ecc27c80370f6a3da40d786c90cea1bec821875110261fc446588c11eda1a2c5bf89650f1e132432280429edb13e421484c708da184c021424f8e4a1b244b88d67049d3d064048f409ed31c9436486fb054a30ec7b3c9190ea53d6639f87ce9e8313e478cc1af16293ab605d82cf05f52fde2ae855f032e2fda721c013002a00ea635c61f189521fe1ae887e97ff117c57b85630ed204bc091833897a315ec5534bad805600bc2b14aeb888a156a41fc2fd17923eba414c61b154d1f9e29485928b1b2af430d8aae893b25343b7446f8be2177455e40c190d20bea000cc6b01e6030481983e7000110b65e8895c80030d5400041f982f223da000c58d093a11bc3f3800110ea07e2000cd510baa1e1474185d3101e21ac1d885c5059622345e1842d06f6410400041f988de07e46a8446f8fce163423747e785963d645d5458d93f60ec43c28a1d0b1a288436e8f67114e229443c8be5173e1e4433fc2091ab5163636887251c3e410a237c64108de12767b4896688df1e145d6861b13b211ba218c0bf0fd1094633d886c818331ac07980c106aa0f9c1288a2913e226c41d88785059610c430f862108de258c4ae8879111a2f0c5cf8f1906f6410410587e688df188430f83b10f0a0b2c6a88e830b1617242e5837d1012225458a8975208110c61288a2913e226c41d882cb157610c44b1895d10f210b417d8a9d01724142218c251145227c44d883b10f0a19046a88791175a1c042ea842d10ea10c43128aac88630ec43c282cb1f223db47a09040885b0ec43c282cb111a2f0c1be9041181606a47c743ad8df61d42128c3b10f0a0b2c1ae86db160a25344a9894b17ca30744478d67178635443c88e831ff60be48208df30df21c04105825106f63fbc3da42519be60b2c1d88ffb0f0a1ec482188071f42218c2c58bfe83f30b2c1d881458a9a0bea060cc6b0762) (ReplayFast.packedGroup 6 0x44f639187529fd7434c4c783ed1fd626ea89dc98f07da26ec3ea8feaa1a7434c880c5411316007c1a0863aa1a715044c5801f005600b48698cfb114e42b2874d1011215434e007800d001643a44538c1321a624e4881d0f50edd434e4c783230a82262c00f802b001e0034005802d062e0dbc86950ff8b8a1dfc3c950e9931e0c8c2a0898b003e00ac0168319074643a2868c5411316007c015802d215b0c6484cc3a3083915064c7909913760fb487f854112ea1fec8684541931e266c84c89bb0a82268c007800d001631dc3be8783215a24fa87fc99b0a82268c84c89bb131e0fb41a1800f001a002c67d913712de24fc63b8783215b23d487f90aca1a3263c2a09103130e0b241a18059005600a419180e521a204d278bc3b71e2d44e62028398a25b0edc20e511f817e206a868c1c903c206dc0d990d0a133002c007800d223e250c4cd854113464264893c577127142662a09103130e01640158029001644443e890992259447e4cd85410ae2268a868c98f0686007c007800d0016107c65383a321a1438e3bf8ca2a18309cc1d050b589f21aaa7b5c8a517ca328a2a0c00b001e00342a0801c9b030acc3784b5184e61bda341c2bd082915064c782c9001e0034005802d224e3dac4dd87d51b023fac2a087c716a2438c4d390b512491506007800b1ed626ec341862b0a813fae4c7801f00b2003c006800b07be0f843e587c911fa18bc318862b223d021e00f8059001e0034005862f0c6218ac73f808711ea1e1c49288fd1c9f09cc20283a096a31f543b986c70f8e1c8c5a890c09b03449c7b589bb0faa0bc402d8059001e0034005893f07ba393c6c087810efe23f449288f50c561f1c3e5873b0e7a101c0434e4f931e007c02c800f001a002c1ef83e111fa1f2c1cd862b1cfd36061dd91271ed626ec3ea800b2206261c4c782c9068600ac0148feb083e072409a80e51c9e3604895c5b90cd93fae1dd802d114e229443c8be505f22c7c10a86f9200a269a7b5d12b001e003400591270d06265c4c782c906860bc402d805907da3dac49f83dd226e3fac190513799f64486453912e9fd7440c4c3898f046a26ac115898112f61df41f69135181636d458a87b50e460eec1648343005600a489081350392107c45388a510f22f947778e2b0d7e1c047f5513587da0d0c899c97522331fec8974f6b801e002c3418f6b0a83150400f876a9ed7449c3eb898f07da0b241a185e122321e8c37c8f6b064208d44d58ba7217e269a7b5c7d70bc21e8c88c8883183a0be410a8f6aa257003c006800b224e263c164834307d208c41908cfb114e44ac4dd912f127e44cc47a85e122321072899c98f06860b2411891318f06186c680512f87761072895c98f07d20d0c164800b2206261c8938231064233ec453829d005600a43ea912b225b04d40858e4f03821f2a895c7d5003e016c02c800f001a002c0e481db0836021c1d183bb074a18bc49f88fd0f8e330c39d816d225309e41cf51278d06265c007800d001644962b98938a2470b241a183eb01ee0c8a7c9c2111f253bbe1dc8eee994f0d0c1f08ca6a243263c1648343003e003c006800b01ca042c0dd832303820f84868c39b11f91a0e007800d0016150c7b7893f175a177447a877f0a5e2eb42dc83bb131e0b241a18c330d060be2647c1b502151a0e4c7834305921a0c4d983bb1946258c4b38cfb0ff6323c10a89a6991f263c1648343005e003c006800b005a1a7c36e8909046a109486883248d070eec017802d1946258c43c8c1310da0be43b786c70d06323a88dc7b718162072881c00f001a002c88d91031271446e005800f001a446c00e511f9cfe021c88ec2b70741446e88d85791345446e4cd911b0aea3dba88dc00b001a003c49f805b00b20bc41ee898f133603bc00f802b223616e42ba894320a223d43bf8d8107be0f841f688fd13760e6c3ea8e7f0f95446e4cd802f0056158c2ba8996a233003c006800b07460eec49f87d70f4d445e37d8798a22b242c2ba801ca22715c400e511180b200bc015805d0abe2eb429b860286071b84181510fa0021e42886c2470d89442e36f869ea21300bc01686c70d3d441e45987ff0042030c22651059842010a1fdc3fb064606b43db48ab8e0a3d3c266878e87830f044555103801e003400591018af600726b2c00f001a002c4d18d651c6543fe017802b0bce43f629b856091331fbc44c50fb8ba61e3a6b2c00f001a002c2e68d650a6e250a87cc583121543de5978324a1eb1b1c017802d0daa323a7e2c7811f8943ce2bc890a99df33bc18c50f19086252a5fdc23506a62fec5824b51846a2d4400f8341068a43be31d898a85830ac416050ed87be18243e74df58f0a0fdc6fa4c478e56311a875c72b0c461eea874d0d1083d439e211817b083943963e987c6a1c7003c006800b0cea249439a89aaa1c31cac30a87b2a1bf1c8c3dd50dd9bee1d4a86dc62b0f95429e017802d214d43664a083e705ca23f286bc2730de13596007800d001616e42e68d651285435671a8938a1a7242c077801ca1a30724072802b0052045409a8986a19f0fb41904d3f8f0a34fa6cac1a11685007e007800d00161da400f8d94a19b1df465150cb8db20854664ccc90edd43260e290c7837e0e7284cd0952132078200fc00f001a002c00f90c59272430e2b9801c9b2b)) (q (ReplayFast.packedGroup 6 0xb246d5876e9e3313bc78c50af8016111428b803f175b00e42484b37975a2cda7b7c195134d2eb600590af0e1624145d6893911de2c9c1e991151616002c5d6893911de2c9c3898f6f0016255c3fd90af0e1624145d6893911de2c9c1e986f90f4e1f4c49e913b128243e4874513b801600f401d833f06760f7c1b490f5a04e242a59bc00b11de2c9c1e98bad127242bc3859115120a00f401f892b16162cdc39190f4a22b0d041b2831501aa242a59bc92b12962f0c59b801ca1f3002c8578bad12721c2c48288ef164e1be488a800b069e2c2c4a68c1b0e460f4c3d386d5007a00fc3e9893d0d8a24245cc82090632035487c511580161c8c01e803f125643d639286c5121142be0058bad127223bc59383d30e16241416f82dd11fa250485787a721ea24ac3c283f3069e2c2c4a58bc30f6a4446391872513d6242287ac7d31c6943a61a790c59616254c6b38dc0a15f002c4778b270e263dbe2fd8da7128615f449e4bad801623bc59383d30e162414389803d007601f403f8ba112822eb43e887a70bf62d040ca894311ea325429489a7058e0b7c73988fd0e461cd43c389090cea1b245ee4bad801623bc59387110e261c2c5d6800b07a600fc01c807f044a0c6406d819508c61e9c3eb8c43858612425d6c00b0df21c2c38988ef164e24ac1e9890500fa01fc3b482df175a23f41838c430f4e369c5a0893d11ea32543078e730e46403a621c79b0fae24f42ae801d0ae2250a5d6c00b0e2623bc59383d30e161ddc3eb893d1c92035406d890b167315fc4a14b37801623bc69f88fd05be0f2c492870b0e262c9c59b87bb135e182447a8161073e1bac5a085b2966f0f2c16f83df17fa061c4d3c2250631268e385892493372c9c492498b8c4a0fc43dd463b8fa61e8a043c3bb0f3100b62258449166d003e5cc8949001d00a611988310d59007e109800f841a2ce2006c00b007a00ec16382c90596250469388fc8017021c007800d001600a44c5801f06d60da48748938803f007c014c355001e00340058029218a00a431d802d134518ee007800d0016444a016c63b005a269c007800d00161de43bb87d7215e24fa31dc029010e003c006800b06da4452014c02d134e003c006800b12862eb42dc8029127e266c2ee88f50efe18ec3c789b3a1ea258a4cdd11100532eb4007800d001617c471a899b005226ca4c3cc43173d18ee005800f001a250c5d6802d134e261c49c86d90ede25345f2863b1c69261e005800f001a00b44d3899b00523dbc37d893e822304442b74029810e268c2bc898706da00a286bc73921ad442e39a87c8a21313c402151038f221d6c34651018376041287ac6d720c543be3eb8772a1a71f4c3e550d1876e085c180463b801e003400585b90bba17c431d4c5d98ba0ff2853c5b919454296109825489471a2c26284a29b3b0e9416589469b0318843db44938c46312a02cc0590491007e00f898a80b30aec6c0402b8a2e124a014c059005600a485d49bb87e22d0a4d7c783132f186c3db463b927e438c47a401f803e18ea4c9c5af12f7144c377405d8e7618cc3e7405b8342068c3db402d932e00b2017c2b9049100b6006800b001e25ec4d9805d121a24fc01689bb135e367485386c70dba242439289aa805b00b41ef8992805b25ec4d9802f005a016c35049ab8776373a02ec087003e00ac016836b062d016e6ce86dd010e007c02d805d00161c7c3b589ab066e0cfc1b687711caa1f2a4d5c00f001a0174124808505760acc3e789ab0ded264e005800d001e24fc8538087003e016c02c802b005a100c1ed899306321e044868b1f1fd740b44b34fdd883a1e446e9cbe5114926ae2d384b892f725ec4d5802d005e442a4c0c22b067d25ee017802d1be2003c006800b22123fac3b789570ff6254c6b3894d17ca021c18e898112f6374c3a98425083a1c943938729034224944068fdd113a24fc1fe87810f21374e007800d0016007c015802d1ba53fae00f834106ba43ba4d7c00f001a002c3be89ae9ba70e8c18c890d077626ba677c2a5083907ce0f981e905f126be49f89979fba26ba4c7c2d50a5a23222a0c09b1671021e043800b001a003c2a0898b131e0b4447e8feb127e33bc2dc8bad132e173486890d30746002c006800f0a82262c4c782d111fa3fac49f875f0f221be4017802d1ba64292869c5411316007c015802d0631374e005800d001e15044c5898f05a223f47f5893f0ebe374a7f5c01f005600b46b2c3cb063133be043875f220215044c5801f0056003c006800b005a1e24677894322220c641d18feb0f2533be043875f0a82262c00f802b005a359467790d1934644047f5c96312ce304c3fd9103136644ec8684d658016003c00691010a82262c00f802b005a35944b18c13220626cc87a83169acb021c3af85411316007c015802d19dd021e2a0898b131e007c017802b001e0034005802d21a60f8447e808706320e8c1e5893f1aca45043cc8feb0df242928a0c0870a82262c005800f001a263c86983e111fa007c015802d06320f2c888899713460c5c88089631826440c4d990f586de15fc4854feb8746445a043c98f21a60fb44dd800b001e00347f587d3127e429c007800d001644ec49c9101220625345f289530a82262c00f802b005a0c641d190f51ace263c1f689bb07be1e44043913f8f9e) (q (ReplayFast.packedGroup 6 0x46ec5178093023a025c4b48a0f0cd61824048807700ea01e4509862b142e334c3bf852f23d611948f484990d8e1dbc4a6894b17ca3074636856f0af603944ff8135017203644ac83bb16422c7c1808a1f23db1be45a251e98ff2024c08e809712d2283c335862b0f7e46ec03c805708be11448f451eb8ff2024c08e809712d2283c335862b0f7e46ec048807900ae1244728845f23d312e44f38a26a3cf05f420f51e581720bec06c8a0299a725a46698a0ea3c70eec8f0c2c905f5477e2e585c9101138c622c8e30a3bb1d2c37851db802e05aa08ec969141e177408e519d877e33c62ea879297531fec212496992d228cc6788ba9145533c60498cf1237628bc2a1896914660c1404b866b0c12476c1b787f923aa288c8ce8983143d476e3be807700ea01e44ac91d906da281c89a8c70a3b3024c0488053027a04ec05280e2a3af0db43bc51d586de35e28e9c34f064d25a63fc87d512d147162c7878f093647128e8c41504020e828e7cba10829473629e876a96cf0d3406183bb05922d9c8dc51cb8e5a0fe464951c981860c025acc53f16b1471e10f831883630fc40d851c58df21bba8e1c78123830eac3c851bf877a10728dec4ef09fa1d428ddc7f90fae1f4c8d18a2aa3730fb45be51b7896e16ba768c7851da1345e68b841ca36b10ec3b551b38db61d4a8d8cbc3165e1edc3af8b7ca35f0c5c0528d1aa35b1f4c3d351ab8df242643d451a98ca610928d3c1cd083d46960b4839ea34728cc5d4cba91425465e37d91970d15468667b86aaa33f1d7c590519d8fae1f54517824f1465466e0b485b4a33333e43da519796fe25943c75195868a251a8c9c8c911062df26afc52f1d4e26ba694cdeb048d2dde0588b769a1b04d42ae80b102152ea66af8a230ae615dc5078a1b1752287c69e8d291a1946461dd910e97531b7c5d442db8fd60b6a8c5c5391efd461e09e813b014a042a6afc7ad012e024c03a80790ae615dc5078a1b1abe287c810863f023a19aa686c7ad00f201d404980970cd618fc8c385730af6283c4ff85371a1a280c8c4c0d90ab934363d6807900ea024c04b866b0c7e14dc4a68c1d18360d646868a2f1e8a156c05c8445042a1a3c3b182fca30f024c048807700ea01e43b783410ae615ec8c38a0e9abf462c8c48d5ea3171db48c5518f892e41dc24c518d88f610f4377518b92a6247c04b8091128a11948c584969a1b0bc44a58bc3129a2f943d68097012601d402a805300f21e243be8e2b219a0f7437c85b9144e19ac304863f0f661edc3918d0d0b561bba8c5c6a50d021b928c4c6cb0126024403b807500f21dbc1a0857b230f27fc09e80d9230b0d644ac51838e1a115c37785110885460616f82dd22ff0eac5334ddd87963772017c33b005e0ce28bec01901bd3ee61f082d113823ee41bd517b84ea1bd28b9c3170626064c8b9517985be0c4c8bbc3c7079201928bac2e1062e0c4c34e869f0326138c8b9c29900c924be3f8892e96b71b9c14b8b5b1b4145c617582ed128145be202873d0f9d45b61398399057a1bc28b5c78f0f261c041da8806a2d30dbc022516790e625ca5decb05177a1d4a8b2c53f0a7a250229ac4e5032e0192299c5330a69458e16f908aa2c30f343d2515f964e0f4c3d3515d96ae21e4808868ea2b711d43605159940e004c008801512813dde7bb86430f253dde4b387fb1eed365e5468d9714f1455e01380250d21455635f86bd08ea090c01f498f931e0b4c3f4515381a6036c0b6509f8a6e427c64d5151816239528a7c9ff00260054008890aa29b0b241a18320a2971da419b833b03820412844c499211212528a4c0ab01c1451e0c980dca22b3b5453f50f3a1220c84191823501de291286cca5d149e258452850919552409453f50858f0e23225cdc3170156346a005c00b173541fe005907ea103002c840506f80164212721c00b1c852fb60058beca06b002c8484e038016380a7afc00b20692ede0058bb697ef002c5fb4edf80163b7a6dbc00b1b6d38560058e149e23002c7af4e8780163c426e3c00b1d0d01f6005807c93a7002c4e9407b801601ea01dc00b007527de00589f680ff002c03f403d801600f201fc00b007d27ae00589ea9b53002c6d44da78016369a6d0c00b1b8d346e0058da09683002c5a04b8b80162e2a5b5c00b16d501960058064968f002c5a34b2780162c9a5aac00b16a92eee0cb818b0739268e1a2906e9337002c5dd88ef1336002c5dd87691a36156c27189a3088a00742ae89050df200fc01c80d701b6064c485890d0f4e43cc24b9115122e1fec2bd89390fa21f5c495893d21b2409a88ac6c71e9d43ce005807f05861f5c87989389347268c5dd50f98f06186c3d950f3924a002c3b4801d1a362eec4778b270aba035c2bd890a9a37002c5dd88ef0f361e842fd90f8977700740058bbb0bf601ec2f885f903c224f403f82c30bce00ec01f80391a3604d48794bbb8f461ea488a87d10fae002c495876911de15742ad81930612116c032890d079a2eec47e51158f52445449c514589aa12e288ac00b0ed200f401f855d061245144868c1d06b2253458691150edd45161d182c701720c24486914386b20bea72cc00b1cb145060c4816aa1b30fb486c4d1b832a346c2ff513b851609da888c00b2221445636386c1121143e67018924a1d3062c0b64dab8692) (ReplayFast.packedGroup 6 0x3c4250fcc1d114a25e250dc36d130525a63ad87b291af082422286a2823b08ac749405380a6287c08e8a1b12d228ac6ba88d699bb0b7418a8337074628ce1ef841c945f005c10f8d1a944f0eec511c3431a31283e1f682352299281e175876a93ff02ec17e49b3888212e23fcc2e508060cda184c01701b90c1616e8d1b235e005c01740978f020ec4887409387562702048c615189502261dd8d3480f30ec43c840778506095203ac203048d015e1158bd880ab1b743bc405380ee01d403c808914661fe44ff8d430612024c3e88a2f00aa339c4ac89b300f201dc03a87f913fe350c02a8ce712b2022451980930fa228bc184805319ba021a02ac7f913fe350c182836f011228cc04987d1145e047450d8a0f0b9a1a0402a80570e420c24029807700ea01e40488b7f18362594499878f222e37043bf83a3144e1c8c3b58a1706261bc40fe91ba8123350c18280891466024c3e88a2f0ff227fc1b787790d8e047450d8a0f0b9a0c24029809112662f943c791170eb634f2048cd43011228cc04987d10ff227fc1b787790d8e0244340805500ae1c84184809700f2370439186e1144619d43458a27088a46342484305811228cc6a180930fa228bc08e8a1b141e173418487f913fe01dc03a807912b248448ec409380f201dc03a910312b247d451783091a860c143fc89ff24263b343b98777140e024c3638341059202e41dd910f23ca08543ad8c9ca42747d4517807900ee01d4881895906121fe44ff811d1436283c8ec85cd24230d041dd8087042a1b5c8238962a3eb01e403b8075220625646a1808914660c143d383a30612085436b91f5068247de82388a7126a345a8fac7771a85440e6a187f918d227fa505cd670eb10c266a183050df20c2437d91f68613350c0448a330fa247d2029cd43060a014c881830914161be43d491f58df628ba505d1f500a60b7c5058a07011228cc6a187f913fe31a43e88a2f241f0eac8e1920d9ba62702900c43d1ce5440e3fc89ff1a86014c1b7920080a7440c6a18305011228cc3e887a707461e8c37c807900ee01d44ac91f5140e0b1c340805500a6015c1a183d5070a251c511910b0e39440e51786fb00f201dc03a895923ea281c16383430776085417c887b10f22dfc4b186d7220547d66a187f913fe01dc03a807905ba0b944ac8a0b23ea21e44b18ecd1a86022451987d1145e34363c08b20913307f411243c591320f12049c093012201d4686520b84ea1bc2904c75b0d15337666e876aa40f036418c52058776085483189632206321e5bf8c86a407005c07152018126024409e51ff87c232ea4d1c6fb1345337608e8a1b00ee01d403c85cd0b7e337450747f9823a1fe450d51fd802e07ec68d51fb85920c928fcc7d10ee507a633c81e90d1924be4978732a3ef1e8c51751f580ee01d403c82dd05ca25644e38a0aa3e71cc464982a5137d47c660d868a9c270b2470951ef80320372509ccf90f7523be69187b4811302244778a131a8547ae37086bc9ae330741804a13823a286c509857913fe0db46bc8d709dfb200401048ef8dae23bc6a149bf8cea1ab2477c11d143626fc1f38a0b07be23bc46b4cd78452081a477c08905ca1dac17280750a6e14ec29c8cd711de0e841008337067e35ee1b6810499bb14dc50b49bf823a286c4df8a230cea25a45158a130c261eec4b7897516ae33dc3fd86ab08ca04745098a230cea286c04b809119ba283c24884450d1e08548138d7a9b070b747b649bf9b0625c46b389bf145e387e37d8dc09a7b1a341d18209062533860fd8224937f360c4b78c13175e28ac4ba87fb12e2359c69e807700ea01e44df8a0b19c20e8c1e58ef112b133863d48cd38df237025d7c363161526fe04487ad137e280e1b58d78937f0474079497f8dfe201a44bc34b07da19d436682350d5a248c48f888b12e2338486740898dae25fc50383ed023a286c04488a31786334a044c97f23de2ebc3c48a0706960fb408e8a1b137e02248738423083a073c1d187a90df21d4c70f893512621d6c3af878516ae33ec5e1868d219e311c109821504620f1444b8b1492ff1c9451186d723de047450d8a0706963bf44b78c13161628ac4ba87fb12e2359c5d783ed137e25fc39691ab204e439c211841d0eb227fc0e78fed076e47545014efd8e4a288c03a807700f2047450d8a071906285c8f787230f5a105477e8a2723e247ac3c28a0b1bba0b7c13a91f4a3e347bc5d78a0706960fb403b87ad00ea105403c89590002282c8f891f30de21ea413a838b23eb46ec3b551f380ee1e7469490b0a3e31e8c3d386f9074642fa77eca07023a47bc5d7834b07da1eb451586d90ede255c3fd87dd1dfa10728f5c11d23d6286a8f7ca2f0df6047450d8a07145e1df41a583ed0dae47ac4b6897112ea2f946b387fb110a1d6432984229c3f387c6e051eb98ee284a8f4c235123946ee29f853d11dd468e2df8c8318fa2212641c60f1905360e08e8cd31435337608e8cdc9a8725a45154cd38f76184c5094969942604746a147f98af2284a08ec097012602244bf8641237628bc4b48a0f023a1fe4335860919a628ac3ea8d751466287c3be8a131b06281c82e8c709b0725a45078093023a025c33587f919a628ac3ea807900ea46ec5178d75143e28cc1278a230c7e14dc04886e1093211446c14cd3a346)))) (q (q (ReplayFast.packedGroup 6 0x243406b810d027e29440b7816b1cc236dc04180810b5e35a4593826b0f521bc41d1872325a64b6453087d10e9629946bc8d3f13be25b44478dbea5b31db462052d38fae4b4c53052d782da01940de83cd25ab09a41cc52d38be24b3c2ad855d15ee114422d80d70e86296c48692d3079a1ea45938a5ea5a72944730816f244e05ac6db8083036616bc3e9866b1ad229942448b2704d61b5409d86f106821c8c3b792d1978a34fa967c0b525954b361ca92769773161c71c8bb8a59703342ae4b5b8db22b4a029c05316b514d60298534a2d3014c8b4517380a645ca8bcc05322f145d602991748017014c005507f80a641fa840c053210141be029906e97db014c5f6503580a640d2701c0531c053d7e0298f5e976f014c5db4bf780a62fda76fc0531dbd36de0298db69c2b014c70a4db980a636e2743c0531d0d371e0298dc68027014c009401180a6004200ac053002936a60298da89b5b014c6d64da780a6369a6d0c0531b412d060298b409647014c5914b8b80a62e2a5c6c053171901960298064968f014c5a34b2780a62c9a5aac05316a943a61cf8399037a43a2361c4770d854b2655e89af15d14b1e0298a2b00220054009803f0d854b1633a86cb0d154b0e02985e90bca0192960c0d9031e064484587690ab94afe1ac8b0ca1e30b2c1ac90f116194aae06c92aaa57b0d5c75652bb80a641bc3d292b9852e0c627a6c053002a3d326c7c0530c6618d46c752b78fca20241668f16a56b1f2489d833ea567014c6d4871ea56315cc55852af94de08d456152ad869e07c43b7517780a645da955d08b062e4aa614a819707b54a9e14c829706354a966e991c2a5471b8424752a187c207c294fc053164e1bc294ec053079e0f341c48065168212bc2d951b980a60cec36091b90d7d4a6e6e58750a533062c9135297880a0e6415b87ce9c0b07147025295868a08d43668675042a1a3c949c91710c20952948c6c10d7a4a3e15d8246a51b014c2f785f300c9263e8138a4b06de1b5c20e83a321ce28b44fa89b50cea08d49468a8d05be458c1898a9f0412095442d885918362e745978b990d1e1abc19086fd0dfe10a4405875f131d4a3633a8cad083a439c74983a7110e359c48f86af0d5a13ec3948fed162a1d6437e8808a5170ba400b8ba106d602944e54a138e4a284c61d528987da1eea943d2830a7e14f449f877d12554a0e93a8ae90efe2afa93ac77d0f062af23d0c05322be4a0c38587a1164e1c4c0c5819524ea0b7c1cf928584ea269a93fc75b19931b54664527580a6457c9418b270bee17ec93a927ea507014c93a915f0f4a0f441e58da91b4e49fe53e927f15054a0637a86ef056e09da93fc57d0afe2a2c6348a38a4fb15fc51c527b80a6004c008801511f949d6029915f24e61e1c93a83d11b4e2acc6d492799d462a4a93bc2b504ed49d6029878722be49cc70185f7156617ec549857d15761ddc3c3836f1e6949ce02985eb0bda41bc701515f80a6457c3d1527180a6117c57b869b0d3e38f4272829700c949be284843d097149b600d84b304f149ae02984af00ca178c0ad85b0a4d30bb4175890ca4cf006408252658e821f3a913c1bb244d498e0c681dea4c31714442525f8dbe1afa92ec161073d496e13686f09767102c204895883e3255c3fd894b165e25344478be50f020eac1688bf323863a0c749837d06f613440bc880719de07c45d95259838202da022c0530089495e4b6851ca4ab1bb42db525387e60b44194525181fa01ea690c77d1a41493e3be888518fa31c2926c1cf1fd9492e69f8c7d2385492612286bea48f0a541cc41f783ee0982922c053096e12bc0b0816900ca2d6c03e5243a386490663e8e64a47f1cf452f523d94a20b44527523b89ae12ea659c343196548e62939237a1461e3a91aca85150e268c5335233842a2a12918ca5107564362917c1c1081948b62db85af031605aa915c05f0c0d48a637d8a84a44f02b40b55225949e28d45289223869a0f8475a4e4380a6004472152218cea48825a6c6751699488636486aaa43f24dc54a85c5156548761378398a437140426982c2a4330f642db85af03161384303521783260f7290ac3a104020922769c9c718463b4a8fac40923e9484e20383a51519484639d87c6a3eb1cf43e451e5857a1d1a8ecc05300260054008893ea377125424b84db08c546e60e08b8ca31b1cec5555183954e0eec37d8355128d44ee15d8a2aa20715fc51e4a2b80a628aa880c9370f1d3e363c38f8c8ad71b342b550cb8f5a432a3a2c34d23711d0e029818700c918063a180850e8917f62fe80610c01407e047901e9f1b14a47c6498f8ec6263a85fc355217d00063d68000803f009400f402d804a00b25fdc6d317f5421e01b9086a1970bc40004fbf8f023efa791c0351e45398e3c28e62894b12948c14fe385ca3f8a81bc35d21953cae4d48f2a9d2f0de474b4d9d86aa367278bc3551e2d3e263c08f88a02b1b5c81b4e838f023a0a7e8c7871fa1252636689489ceb144c73a40798f0201e27dbc6cd1f6d3c660478f1898d71e0c6354e5d8f0a39726dfc7851b7d3eb639a86c49f4310ac7d04f8585ca3eb2788c281202935d61598f849a8707f489d4d3d80a6004c0088015121134d61aa89fa991b32346734d19815a4402673c0530022005400989ea9853014c6144a2b8026) (ReplayFast.packedGroup 6 0x1142484d178db60d8c6b98d16a15b0f849564d17955209ec557811914fe0eac29b8aa30f0e1e4437c86fb1ab22a9a66eccdd04f61db43ef4cdd86c609ec557811914fe0eac29d8539003a14dc5518cdd154a2ee44b18c131a2e3dd65868aa89a2f1a9468b8e9f0f8d345e68b8639010a1cfc28787c90d8a090c2064d178d4a071474f87c899bb0d8c13d8aaf023229fc1d5853715461e1c29d8539003a337437c879112c6259c60987fb215a345c5868aab0c5e2aa488586311ee942b613d8aaf0a6e2a8c08c8a7f0f0e0eac37c879112c6304c29d8539003a1da49468555052e0a3c14c820706324b8c7908a5499bb09ec557811914fe14ec29c801d19ba2aaa7bac013081227045354d178f961f1c15e8d170026141c3344d17836e19b266eca111332337439e873b1d3e004c36786310f960f7c20592ad14d533763e386f10c5e18c45edc271002522e62f8863a84f7046453f827b156222e4496d0cb14a9239612f82069173046453f827b15620f9c45c88e5154e1b5429b8aa30f0e28444ec89990a4a24b43b7894d1296255c5e18b2f0ff6399469f8bdb2082302c7ff86210e4a204c58a85f115562aa44228cdd14d60b4419188c9167a108c87380e703ad337629d8539003a1da412190ad0a76036406d914b164e0c343d4427b91722394553811914fe4be452a827b125b1da47ba427b823229fc4728aa711724be452a86d50ed21dbc4a989571ace1fec49683a307a236a413d831719ba2a9420e83e114d60da44bc8a3c99bb1f4c31d86f91a2d09ee29c853b023229fc4728aa711724be452a83d11b5241bc1d1876d003a1da406c8d7d0fa618ec8af84df04f619cc0e4841e925b046445c8a7f11ca2a9c97c8a550ed22d3c18c85550f522c9c55548b991ca2a9c08c8a7f041222e452a8359194a30744a68b0a917314ec29c801d043636a40fd820911ca2a9c36a811914fe14dc5518a1113b226642a1836325f62c2c104894d12a6255c60d8d6710be1fec66e87a90df21a346e087590d222e6433b883109e2131c399844d117224b266ec3a306160c444e08cdd14d54bee1b186d50f0e0f9c3b78f2d129a254c4a589570c42187c60d8d6717861fec820841d21ce204c8d583a7100e1d642638690a5f30e9443f52ed8ed2086c1e883189eeb0d041b2831701b228f2472c11914fe14ec29c801d11ca087c52a835d041208746d48f750f520e8c6968c1d25c3253458248e59eea239265bc7410f9109ee53f83df07ce0f845588a6b0f921f2c73c851304f632dc3a34e7ba5c20f441e98e7aa5c31da418c8b4f0aaa2fb43d44e7f873e06f40b64b4f8ed2036c18c4119969e2a9c58389570ff6252c597895310be253460e8be506c614ec29c801d0a6e2a8c3b48e7f25c22abc3bf811925da1be43c883a325f24bec3868aaaa5f7019438f8275040e0e641cf8f8504560f7c0c38a6b0632453452a52f980be09a41cc839f080e05b2976c5370a7614e400e8363160e25345f28c1d12a6217c4ab87fb169e2a9c73f92e1155e04643508461155609d4378917b0e7612e208ccaa314222664104821f14aa1b6c3bf83c1163e0eec651870104ba107421283010b7e172c3f781a10232212c0eb52e19cfe2d3c5538b0712ae1fec4a68c1d06c614ec29c801d0a6e1da497092ed154a4be410481fb043a087c6d48a551eea1ea41d183cf083a25e451183df147a29ac1d0833f020205b297ccf7525e94bde36f8c8ca5eb1a84230855325e71ea4978c3cf25df0f3403252ed8fa617c4975c7a70f460f3c5f64e7f9cfe2aaa73dc06517da39ea73fcab10a6e2a8c3c18b4f154e2c1c4a58bc312a6217c4a68be506c614ec29c801d142227644cc876904ea39fc1ef87b518161edc39187250e5a18845c786f11552204c37c90350e161c340b88aaf24de1e4444286c50b9208ac9718077100d39fe00e827507320e846d083a3031205b481a8083010206ec8bd874b228a31cc350869b14d6082410f86c71b5629525a7cb0712962f0c29d8539003a14dc55187690d024b845a78ab10f0639fc555913f0e461ed41ef83a1031205b4041808103761d2c639927f87da29aa89fcb8f0de22d5414c84d90e4139fe29b8aa315621e0c29d8539003a1da41cf8399037a0f7c0b687b500c21c8c3928aab15522e3c93786c51cee090c20a4b4fa5d62abc9708b0712a6247c29d8539003a14dc3b486d5169e1be455586f122f61c8c39e873b1d3e325400989bf0f8208ac1cc83a11bba081c1d181bb14aa082419f8dab14d52d3e36a92e10ed24bac5578b0712a6359c29b853b169e0e641d083cf1cfe44fa84cc0b90ac52d3e97092eb155e2c1c4ab87fb12962cbc4a98d67129a22c41b183df213214ec29c801d080e100c53583df0daa1da434083630a6e2a8c29290e9073e1ea43d3813f02da36ec3e987c1171e2a9424d92ed0ebe49fc5a78320a5db165c2cc86450eb14bae9708b07129a2f9460d853b0a6e2a8c3b4877f0daa1bec3c8878f074616e41cf8399037a05b40c38b2114aa0c64104869125d311142b152e18a7614e4970801ca5cf0c4c972cd1306314b8e363853b0a7200740fd86d916062a9a970c27515554b7e39f87cf0a1e1b127acc62f1eb14b761a78a6aa5b70d6452a52d9850e1072969c28308394b3e1a582d3045a433a4efc55b08b615743a192cf08a2)) (q (ReplayFast.packedGroup 6 0x4de423f84870dbe4e9c9c08aeca74f45ec3008514a7034e043345391a722427c1ca8389274e1424253816100ca143437293a903f61b129d5caad0c262b1a9d4c08527454e9e9c8909f07121ea40b083950a6e4de4042844522f616bc314845b00ca2b84722860907be1b1c9d182091dce1df43db896f16ae1a449d2caef15a14e8e04a829aa7234e149c853a18fba1e8a9c8d3790036118c26d9391273f2bb49cec7d90cd14e6e3098ac0a70b18a457653838b9a2b029bcc63327224e0c37182eb1aa6006c31993912706100c175808508c60f6403184db0b664e1437083950f824de4126820704524e666349395a72a4e6451d857915294e662b893978aea29029cacaa522062a429c9d0270ff6245a9c8d38d094e4bca9c6c5b307121ea29c1d3830d2e18cc20182eb010a4e34615824d040e0e542d9850d0f8d4e3634b863308060bac04283df0d8e1f043ef847f090e1b7c22e866b0a2a09340e484b5040e0e1c1348065031a077418c938b271a2b9453c8adb271f0d641648fa8a71b2b7c1b1876f12ae1fec997538b946a29542bd8a60a7131ae410353838c664e0c61586e4a70f1a2c56753838c66006c3e09383270b16bc29b846309b611fc28a538385d6354c1ec5381894e0bac00d876b26ff14dc23186e325e61f629bec3cf00c94dee31681b70cd54de615e93250cd619a40db87c10026180425a917aa6ef0d041a4833b22b14dd626488f6a6e705840c9839ea6e3017c0c88195002a004401c8e43026a453c2c0858312864a3449e536f849e241292ed17724b94db60e081bb07414dae15c8414a6d306ec056810aa6cf2b6c2e28ab6a6cb08541aa8258a6c71b2c4df9361977e1dba9afc57d159546de29e91b6a64f004c9934d6585be35929aec6f907b21bbc571535b8a6e427c6b485b4a6b3179c29b8e150f461c2c5f681890326427c2da8d690ac14d5e2bb8a6aa6ab1cd43e7524da49a108a5d1c14917454d4e1b1841ca6a30ae4123534f81fe0dda9a6c051124e1c229a5c2e905ce266a9a4c40b0c621f3a9a3c6df24e14d160808376a68706fc17283a11c0a0a3413c534198b20df299fc2e700f54cf61dc8424a67710242058014a673157c71e80dca66f196c2ad53358c5e4392472c8e506f51b0e39f86c2a667102c080833ca6630054492532f8776107a996d13b0d814cae37d878ea653126c2c753278022005449553258a26071415e8012a64712dc9405321831e077a98fc0150022004c00e51158fbe1f2a75ac3ab1d6a4454452531d8232157298dc73b0f9d4c6603284610ab54c5e68d80df262b017c112531397ca37a2988d28d0ab94c3e10f8316a61b2f9c5f9530b848a102419b5309844245cc350530788061f3a935c62d24d54c1606a8314a60715cc55353018b8a165a353c6a70b614bfe29b8c9b0d4f16bc0b084af00c907ce3be83ed0d4e19ec0f9512b8776229c4b1841f19460724895490399f621b433d8902a5fb0f343b487a5051e43a405a839ea5f71bdc4be8d74a5c714f429f8908a55b107461182f8a3830db40224e01879a38028d6c5f1235915063d287a30bf241ba0f9c3bb06860b243da896f12da25d443c8cfb17ca1fec190832319462c7c89682fb03e6060426885409a2f1024932489583b6102c08081c6853f32b47f6428187ce14dc551878702322ab429d8539003a149468b8aaf07560a043da829f0e4a225455482d1059629ac5018a54912b1be455187870f6e18843da8723181628444ec899920821c9458a8aab15523eec5538791112a258c1be886d02a22cf27ddc70d0dba3ba435f926f04021bda14fc53715461e1c14087b51a2e2abc1d5829f0f0e1ed460587230f0e28444ec8999112a2aac47f837a853f046455682d1059629ac52a836b0e4a35e455442818a4a14dc68b8aaf07562a8c3c38119155a14ec29c801d03ce28444ec899912de25b467b8be5111e470437c8fbb0f264ab4310861f0b92172c2c5876305a20b2c1bf8a6b14aa0a041b588090ef22c5436382a3053e1bec3568aa700aa2aa28e0c96d17ca47027ddc5250a6e345c557896d1f760eac08c8aad0a7614e400e81e70ed2490c95682d1059629ac52a836b0df62a9c10f86a10aae0c5a956caa30b9617244b6888f17ca25bc3c38a1113b226641bd837d10da3efc12f815110162aac3f486f50de219dc33d850d154e2aa48a291df8dba1a6a88acbe51771345e68b87ad0a6e2a8c3c3837902322ab43bb87d71d2a1edc4ba87fb23be445452a51df82322ab43bb853b0a7200743b491df147a423406c906f0f3e1e7418b856303fa135437a8aaaa3bf1ddc3eb90271549345e08c8aad0a6e2a8c8658a5506de0dac51e8a6b1a2e2a943eb836f1dbd345e6418cdd92ea1fec813427b843e1a8208cccdd156209ec557811914fe14dc5518a1113b2266436d8d4709ff1e1c4a6894b17ca2f0c8208d1709fe1cac30f87b289ff0fdc741878709fe204c8b54d1792962f0c820894d17ca3a0c3c387b7181618844098b1523be45aa44ac787111e22544b6896720821edc74187930c4217242e58b4299bb09ec55785371546046453f87870a7228444ec899907560d8c66e86411a2e1a94586894d12a6255c5f28d670ff61e443c98e830df61c042e58aa70fde201c425841d07c60f9440984e90e4e11ec83284250a2e075c086845f1ae7) (q (ReplayFast.packedGroup 6 0xc0c371813293e72a34574892da196298a43bc92d14fd04ce4f986090266501c1ef86c715c621dc56f544f92de51366098d46a87b114c03e49f3a88a04cc20980851ad24d74a0c85ae82675114181935d07be50f422c853726b604fc9ed89f30f8618cc31593590ed6508c16380b302d601f449f8039007623f449e8185081a0eac66c832b06fa2ecc099888f229e2294714543d86061b8ca1e544b8a7a14fc492543da7da50f2a24ca7f288f15ec51c5445810635a49f2544385960e941be4331826a0cc409e544181e62a3aa1ed35d287a510429e853f283201ec20654418b6216bc0de8d69287f0214206543d86061a5c9ae840b13e61da429e853f007a00e401d943b067616cc9ed816b031206148028319026a0dda4f9c76b0b6216bc059943a86070c0c29b89f326ba4d6c0b4943b0b5e500ca1e943f082a114403e543f880a50bc998543d87fe100ca1e8629266150f62288e58a87735a421c807ea8730b7418b5437a4662942a18ca7b06922992a14c55d174246240698104a7e7034c03e538da7b61572945c3bb217d27ce181935b037a4f6c7cb4303a6ba0f644f98303271a1e8c3e1928b0fae4fca945c9f307b20c0c945935d271a1e8c3e193e50fba18a4a1353f3a85214f49f9542987b24fee9fd853f1cb14fee2da81691cb10c0e94589f326ba0f7ca1894290606182422286c727f550d601d802e86070f645ac85af0a7a24fc4958303120950a61ec93e528522d642d794338a7a2492a18c3d927ca50bca13528b93e60f649ae83df080a50642da85af07121ea4945542b86b20d0c53b528b888a1b1c9ea86e127f927ce9ae928b07b24f9420983d9285e27cca15542f8c6616bca16c53d0a7e01faa15d3c5284d27ce00a801113e6118aa14d385284f0054a10c01112494a2e1ec935d283216d494580811b8a506e8a087a8a80f2b8c3c28a88a5174d7494553fb8dc24fea9edc0a727b54a2e1ec94190b6a16bca1080810916182415c82bd07be1114363840f284e1b849d78ae3063a508c3db896d17ca2b84a0b9407074646041b58ba125160c5408281212835509e23f94258d8a1b92a10d42328321b1c3158aed0dc25082a11ce7115c1508657093af088a3914a0fc76b058e3b24a0ec68b1f222dfc9e589652385506e056810527b604f2a0cc53d0a7e01f2a0bce450f2150560409413810a18f2a08ca9f0afa2b22a07ca9f281b15cc557540b95be0d8c3b7894d18364f0aa04c57315354dee030806307b54d769ae937b0a6e281aa03ce4515c61edc4b7896d16ae2f943458791280b0eec52d53bd98264f029aed35d26f6500c9de8012a80707140de8c9aa7bf1f6c3bb53bda7c602049bd8537002e4f7c9ad537ba6ba4dec9de8697277e50040098167038a16cc6b482750de21b7c3a5540185d60ae49ffc26f040d4efe202840700254ef69bd82eb26ba006c1ef84450d8e118c1ec806322f611fc9de81c5002630a41378405277e4ff46288cd6a7fb18249fdd391275e2b8c56787b712de2d5c34593f99c8a2b829fbcaad0aea29229face810edd4fce3d483890b694f4e9e98a9aa77f1b849ea53bda2f64e342d9816700260af42028e7727332b8c5678ae1049e2b5a9c8d391277d4dee9ae84870d8e4e6434b86df0dc64ef46b493e300264dec57653eb9cae1e1454653ad8f6e1ed439293aca7c70af415a86f0a77b0f7c9f193bd0c120714992801318521bbc15a82070ed20b1c17082e70b6a06243d493ed27d64fbc3db896f18264f0454593f1800229829f7cae714ca0d7456e8ae71f5229ea9f6c62b15d94ef62d9815b002630a415a82070ed216ba9ccd35d08fe006c222846307b24f9403093e30412018c00b86c7002605ac15e85b30dde18249cc8e770c7a1b94114840f184a1f5c9f593af07be2b8c3db93bd12dd4fae72b93bfa77e2ba29f4d2b115414e6600b816b0b66004c15e87c30c5639dc11493990dc94f9e3458f91122e0b443fd8a6f204e28da9f1d3e327cb07140de85b2a7c7005c0098c2902d60ad42da8769040d4f86205840900254f7e9ed855ca78f4f1c9eec0f3151e2a141278a86a7b7061c0b553c781e62a329aed3c726ba020c00b909f02d6061c7cb4c55859631529e4c6c504061daa9e3d3c70d2e4f2425a93d9a00a4f529ebca871daa2972931c31306320da493153d595362b7c9e9c57315554f4609c813b031a038a9e4d3c70d2e40149e453cf81e62a229e6c52715554f269ae938527914f2e53f852714f94f2604180170b6605ac0c284870cd62bb29e3d35d010a020c00d801708c60f64030816b278a104a9c1d383152d4f1631985b2a77b2d5c9de53c3959e4ebc347821514bd4f0657a876ea77f1df457053bd8d1e2b3a9afd35f15414eee55793b98aee2b229dbc57d15314ea69d78e4527222b8c9d4904ca6bb0bac6a9935ca76b2b4c56d8a79252a298a9d9cae9155e184c56453b1a75a093c9cdd39b154d4eb6561861315514e0656a8add14ca268c53d535da7021b8c9ae5379849a081a9aed38126f20bac00d83df088a1b1c23183d900c6136c8bd847f0dc218049d386090c524eb45708c510f5208a41d18387040e08ac9ae8acf14262b5a9aecad526ba42fc53253ada75e18249d653af9b122b3a9d6d3911c8a0f7c78387b7275325bc9c3cb57270d4e463be8ae2a7034e4422f93852722) (ReplayFast.packedGroup 6 0x53562ce86ef0a261d2aa68c8dd14fd40969ec8303026644943719024a99f48c453154a19ba61e4a892c59d0f8a1bba812d3d9060604cc27085b90d8e520ca6785e30bba1784032848b0dbe409429f85a10dea09aca33502580ca4f8c1ef94d1224a52840e081b706e604ec7238fb5204a258ca6994a914fa354452954d3951635445305125a7c6102c710876b290e0ba498f91251285534666c94c90819533e18194cd88be2bb2a41c53d2905532e1a98fa8a9931dac72582e300f5520e00c84b72905531e5658f39154153162f18064a9870dbc9ca54c1a9564fc42b9887727d13f9e7f38a9ea97f4ac4573547580fa51d2a5ec31906260da406f54bb832a065c18c53d9a7b252e622f8302a96f25345f28ae1296b297c6a88a88a9670c8ca58ca7f01de28e2a57c2bd0f8d52b66a785b6a7b30c0c34b93d8a95729f455090cb14a552a62c0857314794fde16e8318a45f4fdc54e4aef86d250e2198c51300290c0e57781330662167418181c5245e104c3e289d2a90b1e048cb522f8a46006c73a801486632bbc09994850a6e15642288331081e48bca53d3e3082538861358e210025522e09e8d7ca45f3f4c0e081bd00f6316617480b6866304cc577948508a21564243848b08fe111496185e70bd2177429b833129161b8462c82bd0f8210349178777036e04d41b88e4b16ea01ea62cd2c30bce14dc2dc83df1ec61f1c3b894a1038206f403d80b7139e0b1c378825f18b252965468a6329470e94a4d4c59a46248d41d88d510f0231641bd54a1a7c61032a45c5e70bba1f7c3e382bd29150cc62dc86c70816102419886e129461cec9f094a0a947385c7b194a1a3b2004493d8d3d120a527e3c0948d8cea465aa45c40d245e527a7daca8d14f22b6c7da8ae4a7cf2fcc542502599f6304c3b78a8b15b2409453b4aefa91a0714577813327ce1774a454fb3a7f23ecc570549f836e527609a8d7ca92f2b14a48c61315552bbe09993e70bce508c2ac85e90bba14dc2dc84450d8e52340e287c30f8a18cc23f8c2929222bbca4b80150022476400991971209525e3bb840903c211442459496a9372a3453c896115b552669fc94230f1e50a44b188a516ae1a2c542809314e1525e3b5949716ea02bca4a549780fa042c1709495826a0dc2a49c0152843004ca1054918d8a4ebaa46d3e70a6e04cca4680190872520aa46d3e70a6e523c099948d292210343b5948785ce0ba403f4aefa7f2521c577868b16fe25943c793baa8534fe4a145491a91e35a40089482a91f020c0de8d690b6d0cc620581e1066235f2a46c13327ce17a429b8085010235a42db8dc502d5521e568919715c94f9e09984e107b2148c00c853d20124f9c2f085b7038a521ca45c63d2913021420954878a7a006c00c87c30c664cec3d2885da0de21729f3c13309c2122c291847f07b211149f3948728462b8430485b907be4fe47d9c78f1f662b8aa43c133290b0f64291853d0032520e80485b6a8fb367c3c9547b95c24fe4a0fd3af283d51ce54f9471955e15cc572541f8f1e4e1e9c38962a7cf508c00c90090a7a0f7c36385b7038a1f14319862b18524cec30386c5021606540c893af026a4fe4a0f8a8d15a62a7c557852727cd51ae4a6942997ca1e3c5705009831606f40b54133a012117c099535d9f620f341e7838700ca135437a4133826640249f1942926ba51ac0e2946d0dc6114ca33546b826651c480450f5a2ee0c62804d42928e614dc87a87a9079a0f3c1c4900900c943d687a9473280650a4a3d946b28da4d741ef86c708a2241403f892b127e00748c286e128f94616495893f0efa01fc30485371e9a1edc4b78c130ede15ec4859189230943d6a399403285251eca35946d0a6e04cc9ae844508061f0c3e286330c564564587847f18523eb469e87a3120a19d469c83df0d8e476437d89a30d16256448b91890ff643d2a40cab128ff15ec526547ba8f651caa3ec24f1a7951eea148c9b0726354aa3bc34f0edd51cea14813326ba0f649f2919b28e651dc37787c50a26005403f946728f31b843a55477857a2c3c03e54738b660e5437a5429a852117c099942927c64d74a398e750dc60714008801528cd51d6008945d1e9951ce099942928e34f8c9ae91b70dc65114a338e238a7e388c0085445837a01ec29f85b0a85304cc9ae9445280651aca1487a3271a1f0c2095429a8d64d7409994452806104ca35935d02665114a018537164a47649ae8133288a500ca358537164a00540088905185249ec9c687c30c5651c449c8777068227ec4ac9429081951c600a80111c694e3629b938d0b6151ae9f18132a8a32b445738ae5049e2b62a22c3d927ca0c0ca22942d1cea16baa22c3d9002a118c031928086070af43774133a6ba0c0c099944508b24d6c0b48924a88b0c0c371935d06061a5c0999451288a50cca36946b28cd50ce5ac943328df2d64a1d85aea8a3021415a82af283235a48cd85b500fa0e240b0845728a151b6008850b233551ae9c28014a8d324948cdc53f2335519e49c90c3a186250aa18cae728621dba68ac2e31a2951963c994638b9a2a6aa30d3c127e1517e5478a7b05a24fbaa2ecaed0c520054008945ba63e51662b98942a8af1d24673492d925a2a32a2ac725150d4fc654593f115cd42468488a6aa8a72a2c53082cb06f9514614d80648267)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39de1688a7690ff339c73b89ea84cf09dc9fe8267090e1e8c43f87dd0c5a41a42d8487f84ee4ff41338fcb010635a423f81332a8e1b92060c0c10edd099e372827727fa550c3d493932a1a4e34828951d095e41bc31483a304ce0044009927b12b23d3443f8904aa874e4caa186e4aa1b54343725563814a00eaa86d39304ee4ff40998e1b2a864e3423f95470c794e4e13b93fd29fa4e4c3148d690b6a542c231806127d9398e7318a88a727543413bd39304ee14dc29f852308c6121c1ec806100c61bbc37a92812a625584aa0c62d2a81558629b8aecaabf1734561553182d62f6c28985b284ef54c471082770c5a16c4243906884ef09dc372555d8af628d2a99ca972a662a7a8c2c6ef056e1bd213bd3932a625574aaf86291c421b1caa1845b04ce0044009931f24f64c9c8c290cb07e6243466c894084cf1ce4a9286f104ce09dc2ae555faa6238842d7938d07b15576710862b0b5e16c424383d90cd606cc9c6536f8e4a2a1c72e8a72a02f00449b74d4595aa405c6a2536fa3b234f4009936f264d556e0098e34aab329c452d834905f555560089554aaaf549403e5555a3b234f400989050df64b129abd35714dd554e040874b2a31546e2d784b50aba4e34a8d955181021d2aaa7c7990f261e04914554d8e7a099c378554b82ca01eaaa4ca8b15a22b94a4f8ad8a67f0ba499f5531a72604cc22286e508fe550ca989547aa924d52a98c6c72a62551aaa4ce1b221618d43df8fad0de20acc673554793e603cc9f88a85286e2944914869106ba55165b68b04aa87386c291846307b2018c37a8fcb17b64a029c9d53f272555062d9866b036605aaa9fc53727a954f6345953b962201e2a9cc7cf2a5a16baa9bc24f14e154d603c8a58aa67093c54c549d94d215f453753838d164e0a9c9d393293a0cc471093cf2a63392c5ba90d486630cc49ad95090ab954b62868d68a93b148c23183d900c216d47e593ed9a9e1daa9c9c48b0dca04cc9f6952d0bd21564710876b2a5e1d0439f93931ad216dc9138d4f03665272a97c7df0f9154b6198935b0aba18d49ed53ed8a460f649f685aeaa5754747a2552987da299aa93c3b1070154965ed86f0aa4709ac37a551982b60594a8c8064aa43225c8ac534f867e0cdc9a7803aaa3f33e469f427780ca09dc068807caa3b16bca8485b4aa3716c49c68743014e54667b1807a9f53242447e893912820d3c7d45517a7b60c627d4c3e11f5148f61f08a789b23364491e55158ed20cfc19b836922a1544e5558ac529de30daa88c339066e00ec11f8e42aa1f0fcc534550da7fa53f49fe950b15d9276e77a89daaa174d6c7a29509837e4f6aa83ccf90f7954163b7950386a629d2a80ca8d07e629e2647c13d139e323c09c54ff890e19a2a7ec5af06620f62a7dc3e7150953e61f38a8ca9ef46246be54ef87ce2a22a76c21514c54ff62f38522a72718cc912c63529253ed6008816a9c4317742914417951a2b9453c835307c23ed2198c5af271a0c0e0418d68855f489452c41339c42114c1818e21066214f4a458439082e04cc27084450dc21b1c29e939327fa16e41578fb2a83f18a428a42af9afe0f3420a82af29c61daa9fec3df168201940b093fd0b6d4e4e29e94ef29d9388620b8e210d2e4012710d41f0266138420b8303088a1b1c23f84630bba17a42ac85e72586122c24386e129ba0f7c202840729ca07847108d3d002234e472191d9120a04d437d86750d164e4c8a7541f882e1b8ca0f54f580262492a79c2ed05d62492a0fc13309c2105c18185b9088a1b1c23185370bba179c37093f9193e507c20193b5270e021c52f5387a75e4e1aa0fd39127f20f7ca14896d275a507c57454e385be538a157c2b5055e0a6a894c3ff05ca44a220bc303082e0cc422893d4866310e429e86f527c62c3c1ca85b7038a0cc2a78c573153d53be2028633002953b62db94eb87261daaa4bca710692296aa3dc26d0de9351656a8d4515d13ece9c8947a882f105c22f8fb2a91f1054a45c1c5291d3ece0998303082e522c2dc85dd0bce539c29b83df0dca3ecc86b84150ed60bb4175807a9f672b8ca4b93911f6553a603e8414a9cf14dc6bf53ef94f6299416493eea9c70bac113548b8266105c2ee83030bd2101c0f0840325861564270848b29c60a54145948b05be0c541cf837526d204d2a71d0f529c55396319873b1c2d538e201948aa24f4c7c8938d38a9c32534a5cd1f1159d522e1b9948aa1eb0b7c87a441782660c0c27085b90d8e148c36f841715da178c2f0806529ba52e43b4853f0b46517c0329177073e537e1348924a9bb4f8c13694db8de21bd4a6cc4b50e9552e62f085b9193e517e56f83630ede25345f28a9b0ae62ac452a90cd155d4f660e08e42a04b2d041e68e14882f04cc291848708fe122c34b830309c2101404a902515da178c032826d082e1bd42d0876aa04b100c2028095080e1384576862b0bc6019420b876b0a7e1684085902506e64f440ef86710f82145456f93bf28b540968bb829b04d2519a20bc391070a0a6a181c13306064f649f190250dc6105a812c01b290639d40e28014882f40949ec830327c604cc27084170a6e168437786f50dbe1d2ca16826b00ca178c5764417a97240949ec830327c60f7c36f94d9082e5324a2f94ab27e215cc43b54d999b25302a6bc8771561) (ReplayFast.packedGroup 6 0x57041eb8537088a27dc2dc92c318ea34d45429437150e48a45288c051622021a69ac781297a258c5ab88791a6a4f0e56689c714b934d6363948d2786548c3b582e9120a271c4864c75ab66089c0ff876a93ef570429b84450aba02e44fb8a85286e2a1c5288c0507760d5463a49f793ee2b3469a8a5c93ef1b1c4fb94cf2b8a19d437d953cab932c4434549f78ed602a4173890513ee24341a089faab83436c29b95c1151a2b4c5648adb19b229e46cd95c387c20d2c67d88a7131d570629b84450d8e570cae085b919b2523456695c794e6483e37d920ea91b1e04a4695c5a0da29c2ae1c6c7150a2a1c91486750d16306c4998dc10e461f243b88e4b139e23f2ae0c48708fe14dc198855d29ca392c069956300fa01ec4848bf52b7f41b48ac55b98e7a004aad9c59d0f9e54b439e86ed2745557e1f08a72a93f0f8453a549991fa2504484906d127d51960998267088a1b1cada852308c60f6486d946529323c2e75d8f0b152e2a7ca4f8a989e1756e478587810ae22a9ca468aa8a933519403095af21b6018c3b5853f2b6608940fe81fb0dea4ebc7b68ac529323fa2a32d0db2b0e5194aaf8a97153e2a64adeca532b771bec6ce555faabe56e42e68ad31797298c33a82151796271aadccac9158234d452c546580c256bc86d958700c61dac29f95b3041208940fe86f528464ebcadb8a97153e2a5434783ab16225192adbcac50b9a2b82adac6e304cd400e8018aaeaabf557c56d55b380c24decad8c31906260dbc06f55af8ed216d47e58d4ea1b71f5486d53ed8bce2bb2133d3ed04ce55d62f38d4c91d3366c534426791d21b7c1335241a4822fca474c8e927da16e4aba8ad915ce1c9457295ad951656ae5f98c7d1a7d55d69f6957504cd56a63928d3eaaeb16e4363845f2ae9568e72b879307562a3c8668a50aaeb503ca66d4c9261b4c346a354c9ab3a29f2474c26711d253326cdc2351b3552f63c983ab19462942a56c3ab07762942474d3ed09c2099c34b8133088a1b1c245847f090e23a42f180650bba2a74556852715ca2a2c31585b927262b7c5f9954d29ca258c3e58d8b0cca154491780b9026a51360808e4291d313842f180652aea16e42ee940f0bc618ac474942328fa51344b148e9aa9a539404a829b04d6016447483630ede252c59794ad082e07c42b99542a95b1f3c9a786ed0ed24cfca5648e9a97a23a429f94c9002123a603d88e8a97b0b7466c853f297955d631595750f95566e3ad8781150e2fec533557589c2178c032828d0746177431585b9088a19941eb95752846566cad18cd90b6e2b849b4879312c6304c9fa876f2b4f0d0409d55a38a4a1da43e794750e8e50b4103824d1bb22bbc05c95a32b4b25346a355a391aa2f942a88793153d566e2dc85a11ad233640418ae10f26258c60993f50ede0d048c35575a9ca1bd42d08cd92aea1daaa30cef51a7d4fb613393ed28c2566c3d4534ba6961daaacdc6c708be1b7c22e906f27e20d8ca55876f12ae1fecacd95a10e4a56149eb55a186c61dbcacfc94b178634fcacec57314fd566e95894aaab330cdc092833eab2f05f421255919456390c19e5461a8c256441335577946226e4547957715d156565e18a892b27147453a559188be4f52ac7d04b11b1563629f956aab1702b401d558981e62a0a7becf7d151d561e5468a830b9a29f2ac2c3e7150d560e0e19582a7574eac5735583837616ca7c0cf811541534669f8a8d29a22a0aa30c2670dbe5182ac0c62d0b6606cc337557981ae15724c9c4b5132555c617194c0a8c3099c22f8aed27da55c420b8e570fb21b1ca7f86090c5a18a4ac0876b2aea51849f8894b1786397c5189578ab0314fc2d3918511d125ee25a897aaaff0d645325571aae24fb41338697090e117c57687d90ce619a431694c124c70b74931557d86920302abdc1891a9d55c613386df2ae155e672b8e5f137255dc547557585c20b8ca649574aaef42b453d557580fa23a2ab8d3ed0fb255c4133845f2aea2bb2ab6ca8b2ada2b62abac48707ae53fc339818f07b60a3437a85a70ed6392c16382e31f513de67bc876aaaa755cc31695530b613de67bc82e705d223f4865890caae712d431485aeaae3099ca6693ed0fb2099c1eb86970266121ca7f86730c5a18a40c783db1fde0a3457783690de2048489d833caadf16c42da86331ad14fb613393ed0c765332ab6c96114ed55ae3b4833f145654fc01e55678f9e54b42d954a992f228ea9f6d3ed0c6a559c29b8aed090e19ac0ed922e97532ea44ab522fa45e3766a548dd89c330e0470c837caa4f1e04a93556994fe400c6a85567a7da18d42d8816502b6099c0dd81b32992117c071848b090e04d43358d7c91d33d34009927b23b2456445088e9215955965d58988a7db099c22f93ecaa8729fc535909187c242429f6c2670d2e04cc576862b27da1da429f87cf28ea550c2d9850d0dbe44ec0098e4324f634f48ec833f075625848b2554382d60614243866aa7db2bb431585b1090e19ac0c293ec83e328344ca8a7d14d209dc0f8553f8ed2543611f833ea8eb1da473c9418a7272a2c56c906d14ed400e8018aa4a0d318cca3a427787c229a2133c27727fa099c29f8537090e0f64231806120d25504576506984ce14dc231806300c20f6429f827727fa41a437786f52a624a02834d53f04cd)) (q (ReplayFast.packedGroup 6 0x1dbc46c894d0eb62f32af4cb8904ce1a9cad7c3cd0f513d469a795470dbe099c5c48de7088a1b1c7a886092b5e5786176876aab5f24e4486892b127e4444ac1c77d06ba23627a8cb5912722434482893f06ba3d445825547826611fcaa35567a22254c29a7cb8904ce4d3c9ad8169274f281c492537f8a1e144c362534f8dbe2e241338de708c60f64031919b1f9616bc1148925270a4a5617593ff0482004a8b2c269040d3d6617594f49713099c6f38133088a1da429b853f17121b849a783d91eb245ec8c2890d007a00ec482807f00f64b8c19f929522b13d669a7853708c6379c5c4848b00c20f64370853f0ed204cc2228f590f461dc43eb937f2b0645929bfc0e303c204f4082916586722b5c5678a5f252a29d27acc53717121b847ac934f08c6018c6f3822900c211fc1ec84870a7e1da4133813327320f741cd816722c93d665c48537269e122c231806300c21b841338de70266559c86d82290a6e14fc071876922263d643b881e1027a4e529a7c6e3171145963b4839b1bd616a49d393fe9ef32a6c5558575148d3d663e587c90c6639e43a34b899eb22e243724f598a6e2e24231806308fe0f64243853f0ed2099c6f381330d8e08a47ac87a907463de49d0937f22f624e4486803d120a4d3c10a8dab22c94dfeaef853f29ea56bc314937e9ef314dc23180631bce08a423f83d90a7e099c09995471ef224927accb890a6e118c0318de7045211fc1ec84870a7e099c0998f592bc257a27a8c6fb1ea22532af4c53f0ed253d4af495af0a6e2bb4314939ca9eb01f403f807b28ad3d665c4853707b2099c0998f5915d94e261f68a72a6ff4dfc3b485b30a2a0e3c9c4537f8ed21adc2898207071e16ca7bcc7692ace3de46f592df27fd3de63b494f50742081c2d486b70f9d2e2629b8aed0a7e519c22e84870ed2099c09986c71ef24dfc314862d0b522e24009537f890e099c9bf86689ef31da4315866b0f9e07247bc917b0b660584032826907320e8c56f836317521dba7bcc7692a5a16b4731c2750741379e133813305be398c7bc84e10ab24b0c8bb8de721e957ae1f68a74abc71c8c46c552b92962f0ca48cc7114e93de609982671cc614dc2ae80d301b60b7c22d917700ca3de41cc4e6384ce04cc73184e10a4645dc69581692921398e13381331cc6466c62884450d8e54ac231848708fe018403195e30dc257ac889917b2bde0e8caf6d3af27f22b3c3458b7f12ca57b457055ef85be0e640fe95b0abdb505c3cc94630b21559e0b386352acd444e4a19113127957ae8cd8c5105be436caef939922f64ebc9c88601283e405c137839907462b8c162904b15ae0afc115823f0d5a574c48d8be5282d57a6041808102ce1d241d082010d89579e1048690abcb004c11f93feabc7099c0998e6323364f54af0d17b28cd577e0b3862d0b65577654c95db8ae62aa2aecd303152d53d61c7826f2ace4f14a7a55d7a83209e29ffd3ff002556be43f947528ad54c63be88d8a9eb18d40094f59a33618ac7ac85b326aa49940b394f4aa57099c0998e6323365242a8dd17b00fe537e37791850e95524634b82df08ba45dc87a83991a561d0c7bcc26d29bd398e16f84d507b245dc34b83991a5643d40b4874304da09a4a1d4267888a099c4fb95b51ef24ff43d187a90ee21f5c1d18e631b4a118c29b8f4506621b84a8e81932a36142c032949121b203cc5428a87252a299aa48ce5b0c7a3d8c99f81c3005d398e7bc95b527fa1ea483784d51cc614dca954e639ef256d49fe82670f520f4c83784d52b5e0f441d187a30fae27dc09986c70dc257643b586e12bae1494a989407275e2b5ca488e6312de21b454482d114e95246a488a8312c229baaecd5af17ea3db4913822b0b66182472d92fb280e4ebc783904b153641344b78cf70d5a2b14a4cc57115513de613386e11ef14ec6ac18104a7532b8c57093b127514e6603e807f00f6405a7bcc9f71ef256d49e389f71ef2099c9cc87db184a14dca4c55d395b62b4c53c95cb8e4a225aacac24f15095406a9e8ae89ef3099c3708f78a91b091419b4f79ab6a4e648288e212b9e27dcada948d2b2a4fac9cc845b1c4214dca8d86091ef2397ca80896f19f6572c5e5559595aa2a3c5748add2aa756ec532548da732414406985372b6a388422d89f72b9e554cab98e4b00fa405a9ccd5b513ee099c3709399291a4f1aa98c6e1230a34bc37792810dea14fca3c80832a6152369cc82672b6a1b84231806300c20f64243852313ee04ccaca948d2ba5565669786ef25021bd429f95412a615236a4695af0672560c91385b30b6a18a429f9510a733099cada86e108c6148c4fb83d927315196aca895ca733018c030937b28ca08940fe86f52731575e5478add12c229eaa80cd91151a2b6c5318a792a0208d4392851d068a33fa194ccfd065157566818a4eaba72b84a9e8a8921960eac52e95d192c2293aae7c5372a3a4d6c6b495cd81064f6aae5d0cb14ba366c52755c194ea258456b4d2fa30a264c697553d951e2b748368a7aa9332dd47259498a91b1dc41b68feea8cb56bcad883190a7e54724fbc26728ca1b844fb546584ce1f446dc87a30f4a148c5a09005852a401269acac9155e31d62bc8a4a979748d452849f7ab6a04cc13394652b82111436389f7151a2b4c5e58ada93ef099c09994652b6a) (ReplayFast.packedGroup 6 0x3c2e13693969cc3037429b81330d8e11641338de71e1639849cbc5dd0bce4b0c37a85a51e5a41c41ce82ed2bc6007449e861312553c2e22c92c30a6e09b4730d5e1274d38869cb8aa493ef0a3437a485d9692366a2cdce6101ba166c27081331c42436c7858b410bce1f443d283cd13ee006400d885d23bb3b349ca4f0b9c4218d431981331cc2436c06e859f0b3a13842dc84450d8e545c303805f032a065c8ee84630dc200548c295b71e16530c72455b787360b7c17295ed276a0eec52f55179cc21b8471091dd01ba4b0c099859f2a2e54c622889f6aa2f41c416f82e51e5a0bb42289269128224fc9fbc90513462422710ce6101ba38842f085e7282a1b84a6a93dd958a4e0e54d90698ae22aaa710ce6101ba1824270813323ba3884a0a906908c6181c00d86e100be396ca6a827917764e0a834ce2101ba4b0c22880dd0b3e04cc8344e21a3ba398406e859d0c1216e47109413230a1b845719391209a50a44b651dd8dc63982834c2671e5a41c41768e589cc341a49ea8e6101ba16748c2941315da41a62288e6181ba167c2cd813304ce379c73090691682179c3b58f2d05da519a834c4e10b36182436393dd08c61dac36f82ed05d6477403d9068a7bb167c9618f2d20e20bb44924f2d85d609a41d04e6181ba04cc133859d2a62398417686f5230a24e403d826d25865172730c59b0ed5037606e80190a7a10e47968e610b5d42561b693b09e5b1ea42da8fcb0ed60e348a04e6181ba10e459c8f2d0a7a006c00c8133088a1b1c84a93dd21b655bc31a951d1cc2450402f818508a6122c22886e1044a545c9fb93af27f22b3c345891717a63c2cac395b7278636745295517a6d257a29eed09501ba10e459c8f2d0a7a111422986e128461824363941b15c6413466c9516a70757cc570801b27061b841248d8327b957ce00d86dd04924e0c6c193ceaa8f144c3a454138c5218b400a5095aa8e037421c853d0b6a05847e58b391e5a04cc84a94130c660054228845300321114363848b089e1b8403295ed04ca0e8c1cc8f8505be4da407195e9826a4e52a09d54701ba10e429e8fcb1672504c29e860908723f2c00a85132bd235fc9c155e9886e006c22286c708b235fcaf455f194de17345345463a8c62b129c1c437003644345719391088a1b1c826896f12da2d5c5f28ae108a64fe49d79383110957a688693a8aa8f037421c8b3902663cb429e90db088a1b1c22993910c1235fc3b582df2a2e54aea488ae2aa2f4fe44b78b5728f32b3c7a78a5ea8372b8c56b8acf049e574a9c2c2c9128d3cb606e84390a7a3cb42d7521da282545a796c0dd087214f400c921d1e5a16d47e5941a9e5b3cb4315938501b951a61f08a849e5b037421c853d0b6a487400c8e61030a2ce430486c70fb2121c22886731536508c5718adf0afa3cb454153fb842a294a977c7a908aa4bba90ec0dd089e037421c853d0b6a058490e92ef0f51487606e921d0c564e162288aeca43b037421c8b390a7a16d40b08fcb08a2113c3639385002a04cc032826515c6487416f92d5a2ee0e6290ec53d1afe2b7c9c886092a564f02889c3ed14ed42866388a709713091c9bf4b398a7a3f2c4c99185002903765c4826716720374af84bcd9ad61eca06ec26716722e2406e8f490b6a0e343b54b6f94be2b5c56789a314e92ce606e8bcd1712099c09987a9167251bcaf782eb25a92ce67a4919b1f962ce4319892505d648740094b399e923f2c22286c728d20bac6f5839904de004c28785130c521b1437193a881bb2e2413380dd2be203745e68267026654c459c83cf079a1e8c03287d10fae13549fd4b398266099ca9880dd07462f345c48de7088a1b1c59c90db2a8e57d4484890d127e1b8c0069113120a19d437d868b122e2f4c2ae80b9042a0bfa59cc267171257ec09982672a622f345c4850b0dc20e2c3b540dd979a2e241338de70266377c3d48b6f16b216c4353807d00f600e403f816104da0e6437882e528f2436c3e5893d21421dc48c380dd1216157459c4b6f8266099c6ef8bcd1712379caf495472bea2424486893f0dc62dbc48285ab073630e44d19170abd304cc1338ddf179a2e24af495f316df16d45b786f4abe716ac1cd86e105da4e62af4c6e3179b57a45e68b8904ce379c09986c72be657dcafd84d525e254c49a7862b2bea4352afbcbcd0266099caf495f32a622e244c995fd233657dca6f55fdabd22e244c98bcd0266099caf995311bce1b1c2d587a90736559c17695f78c564352a98d17b0b56398a6efc2eb1bbd4d3eafd85ab1cc6264c304838b074209b4139806503264774afb946ca3bb24e44868909125624fc9a787252a610e2e176838b00fa4772ab3c60929be16ac1cd82ed24d224e4495893f269e559aaf1c2ed05ca0e2c49c892b127e2bd4378877d2bc53d4e7a98064abf716d4afcc38f0de9398e1758e62abef070c05b55f58c6a0bb40b48e4f28d957ceaf98bcd0dc957ce13395e917121a9c13686f10d2e57cc14d82b1012957ce1338b892be32dec3b555e984ce2e2450395e8abdf16bc2d884d502c20192af4cb8904ce51bca34cf4928d14d3e01d803d06820d2419e8940979b099c099934f1c36435c5e682eb04ea004c7a8c16707412f369a795470dbe2e241338de70d8e3d44af48609088a578449c890d12562414888821506ba))) (q (q (ReplayFast.packedGroup 6 0x9d4a2e84af096a1bc410e80650e9605849f18e62a187430c29e853f1271430eadb94e51271429e14880dd214e0b7c3508221043e430cadb934f12f6537c257859d22ee45b4702946d1cb24084a33534fab6e5394353951b00fe01ec03e94c5258612bc9b88606a14f0a4436390a712f64a1c9f181c51a7a1c94a8b528792f6537c25b85ab0b4e16742578e63269e559a853c29101ba1b1caf68953214e247c3ad877d15b61c94356822b2bc614f429f92872a3609d425a85ad2be5578eadb94e52a3624fc25784b505d609d4af18206abdb0a44363876f2bf614f429f951b096a16b4afb95ecabf71b1c3b7829101ba56dca7286a12bda0874ad986a6abdb0d7448650a7852203744a58bc30d4257b4adb94e5214e24fca8d8adb04ea087425787250d4e01943da83df177557b629e853f2a3612d42d695ed2bef09d4af9ce630de24f8c3a555ed8a7a14fca8d84b500fa1d2caf4c96b0de1429e06e82910d4225345f295b729ca546c85384af096a09d4af1c21d0de21a9c032874b27c62eeaa72c2ed02d241f45ac85b729ba4f8c25784b500ca539400850a781ba56dc486807f00fa1d2c378826d214e1a9aadbc4b708861bbc28894dea8bb45ec13a8207096a1bc415d874a975b32043da429185222eb456f80dd0d42087c64f853d0a6e14fca0c807b28b92eb614880dd0d422b7c10f8221175a430e29e85370a7e430a5d6ce61175956d696185609cc30b7c0b48e6116b12eb6ad985b10b5e058403284ab09a600fc5d655b3a58654c2ad6c5771555569e29e85b10b5e05842558064a0fb05a45ac9071073616dc96194c5032e135c30342918d8e2d4c06e829102ce1a844b5813305d60e825a9cb5315bd0a46aa486c701ba0a4411182eb12d641f283ad0750741560e29b92c30ab555d6a62866c852325ac3008291052a087456f933196a60e643b482ed05ca092c15f9331163b2c7403f554981ba1a82a98d4c515d92d4e1ef8b52826725ac0998222aa2f18248ec958312b153960e094e49e9b00447a654e5832a02daa71d4c50d4d53363b483a0a2e30b948b854c58bbe5312923d2470445519616f8537002e05a45ac80d31cc2179411090f4a8b741c496153d58a6e03749c7c5dd0ab54b562588014a457018c9154f0b95be2d4e1b18d4718262d4a730c5b709ae45dc6f3cd2b073e0ad413c4d418ed61a8429e821f12712d4e52f912115c1166e56d8ae514f24e3c5314267852a0f72099c2950739037634b86e10d2e166c06e81331a824d5413385e727a9099e09986970b3635049aa87cf2a5a1cfc93280dd0b722d4c730826708a2379a730cd4d0a4614dc2db81672925353629e801502ce16da6a0c0dd2aea166c06e8b531a82099c00c853d087216dc0c5816b0366114424392190fb219c26a0c0dd09c2166c09986c71a9a14dc2ac92c325aa350421c85a51e164e9a6a0cd4d0a6e03742708b5302664b0c2ac92d50b721b1c6bf947b15c64fe456f93c1129a35045704d4d96a60374270945a96a71b7c34b491394d615cc53446978b3604cc4898d4d16a6244c2cd8e6101ba138434b84630a7a0f642db85e10bda0064a32816b0106537c9ee54658b36398406e84e10d2e118c29e8d4d122617841ec85b70bda2d0424583cd02ce35fc3d281e126d21dc409d93949a9b398406e8d4d122703742708e610d2e118c29e859b0266533448990db2431244e4898e6101ba138434b94cd08c614f400d8019090e0f642cd85b9026648642db85e3244e05ac04180810366537c1248671280e1dc4571833d15c2412ca32947c9227398406e84e10d2e118c29e83d90b3616e436392190bc60194a3d93f927222b8ca14904b12255336730869701ba1384231853d0032122c1ec859b0b72111436392190b6e178ca66922702d606cca39954929922fcc4b18c130ede569c9174de78d8e379aa66ce6101ba138434b945b87b2118c29e859b2432178ca2d545f8776298292ac3e71ef91a5e34b84532b6945bead68ae69bcf51cca668ade8d2f1b8c6f3869701ba04cc8b78b41079a4954ad9947aa4ab04cc06e916f16824fdc2cd93a70b4a49529fbc7690b4641c292acde708a6166c09985b702d21dac17587cf00fe01f43a3516f9bce39842cd80dd09c204cc23f848708a64f54a72916f0c0e05840cb8bbb07361f3c3b49254a2df45bc2f1806528f61694796907105da4fdaa2dc06528f64f526f3c6e31bcd50ee8258ae2a81745dc16f95b09bcf03746f38b410bc20f343ee8e149bcf39842cd80dd09c204cc6f3806502c2065c5dd839b0ed20bac17685b7287612dc25a827327ef01ec9fb4de782660374229838b1bce39842dc86c728bd4fde7a693a98026516a934c23514d13ece57190cd14bd39867d9953101ba138473081330bce4b0c2ac8537088a4b54228926902d21daca7182eb071a0e5c03e93a2a4d33cb4838926905ca0bb48b893f727694e5e43c8a269f67166c06e8e610bce17a429b85b9088a1b1c9cb8267003210e42db816b0106537c7d9539781ba39842ee85e70266111436393a925864e5c1368b3a9cc31b8c73052d5a1ea0b7c14592d49cc303742ee85e70b3604cc88a8e60a47b48f45465397a5860e2ea3d826d0b4a12d4796907107160e72730c45101ba398409984450d8e099c6f3939728154e9e2db8f2d20e20bb4a1d5397a586) (ReplayFast.packedGroup 6 0xec406090210ede52ac4a680c5017e2f9460e87911aa21c042a390571f294b461b3829315ce1b1cabb4fc5a3da25326d7c5d50ba6201a1c1c5b7031640d21b3c29306ce2a2c57292d112ea1fec1c18341075636ba1c1d2d112ea1fec1c1836705262a2c8658a6105ba3f142cd8f3326e21a84110821f250224e4257853f00ca033c0af8315016e0e8c07f8a4907ce53061b0841ca5a30d9c1498a8b2b522b627e2c36715bd0fd61d58dce87070d9c53b8ad90e4a1b1c1498a8b0a3a25bc67b8de512e2359c4b68be519f62b9451489f113624fac11a8ffd24a61ab4358867b155a11ac07a87e50fc623347e2916b0ea61d5c268804286cf0d9ca60838305ba0a4c2cd86c707ea1dbc1a08909204237641fb8f330d424b44110821f27c649dc94092e3a9b21bc2968d3710d42536c10f833d1b2b03fc01d490995da2c046be43f7a0424f4a1fad3eb12962f0c1fa83f715b62abc39287b327664084a7843f792962f0c4a68be50b364b441fb8e650d42088439186ef095e019410f93710c121ec49d68725298a4b8caf6890887ef1be48e143f592962f0c8358ae112962f0c82683f707ea412c4a98d670d8e410ca828d9515ad54164a68be51d06254c6b3904312962f0c6f788850ea246f41da84c90c8a441446588cd102625dc4044d95929a2f9474183f707ea252c5e1870113da26b4555861309262b144098eab204245ac2ea8a9a86cf0a4c54694c127d6166c3638d950ede0d9c51c8a7f16023d062b98a7c9b2b2a1c3928a091322166c363894d12a6252c5f28d6717861ecc3048a8914fe23742498a831b2a1be482d87509b2b4dc43508221043e4a04a6288fd095e14fcaf680648707530414993eb0b361b1c6ca83830ede3a0458089130d8e51da799c6950e1a45ca1c1d3eb2a0a252c5e1838315b63ccc53c438392962f0c7a0936f09fa1ec41c18cf38e4a29ca1c1c72312962cbc5e1894d111e2f941688fbf07061be481a870f110a05c4ada87250e5a2a641a985d307f63caa1c1c2d112962cbc4a6888f18264dc435086f10dde33cc110821f04be350c25783a30706506403e8065027e0b8c06780b7062a03941a08eea9e83252c5e18953123e359c4a68be50a3a1ed43d989cd131a281453983f51ffa408c7a08def110a1d448de83b509923aaa7a0ca73140a26344e686f90e024dc43508221043e4a044a084af013201940b8880b1e821fa48e5c67b0d5536565468a8714ce36543928bfb0ede1d8c4a9894b123e2f0c59791caaa0b2a24ac99504960314dc58054c1852627ccaba80f320425302abac6c72bf5536e02c9575047e536aafdca870e4a29441ae876f12962f0c43b88dd150640842b994aaa39727445048a8714ce1c945fd823523960fec3d9867b064a1ac42b684f91a1147b660e8be500f247b45cf5593a096252c5e19592abef0b44a6555f3a5c6355448455b58a6e036cada55ed82be16c29c7c537271d33ce448896f06f61ed412f8cf2aaeb080402c553187620b2c1bd5467902e423e33e908ea7df08cc12d4b45968a0bf2998c5370bba46226cac35314cd166e3498696885b2a241d88a5e85271b1c14886f90d2a0a4c38690350e1e05c40b09331085a0b949f7859b0746365456c8ae721362b926cac3631a8e25344a9895717ca30746b387fb28ce28c44dc89f915ba2ba453287990f221d649a984c90ebe1d4c2128f1705521c9c6ca546792a6359c4a68be51bde2b6c3928752a7df17a4a98533182c20b7c8bb94bb0b370e7c3759466885b0a4414990350e1e1be42cd8ad915ce2b9453087250859166e0b886f90d8e4f044a6895312962f9460e8d6717864cc42cd9575146226e44fc8ae927de299453d83bb14461d641f583e90ea6084427884c9168555d60b087d9273e182435385b32bc61da437386eb031e3684aba83df27661df49d65331a78225345f285b90b374cc44428a7907da166a216cae70efa444c2168e2aa8cf466c2da87690a7a14dc1cf827528cd578e35385b30ed21bac1cf556794c60d2453c552b8a6e4fa29cfd39d0efa2b6c53c872525114e763db87b30e4a4e22998cae9010e2992984c53719b10a4e14982910d261b1c56f939126121c7c27284df1e162b8c825939f0c120d8c46c530985be4e440319309078e0a3c1a0839907be2b8c3b78bc520d7412c3da4f0b8a6e156a149c2910d260a4a5a9cbc32a550a4e9c886f90d8e2b8c82582930e3e139426f8adf06c62364304939d27220d8c3b788d9129a2f949d9906b1f662c7c3228a5885272d4c149828f05320e6417286011e162d4c889839d0732059c1759330a227444c5735517a586326aa72c4bb233551b6a368b58858b0e4c25885b68523037414882c50d424dc41c58b411f620f3c03284af2336546a1c5c29529ba0e2c7d85025a04a1e8a162c2c515bd4a1e20083ff00250b1614880dd0d42429c30086c712d6539410e81fb16824e843d483a3079e0d8c16280650ede14844ab84e70ff6129c94383df26a5539635090a704460a549a7c7a91c2a17843ee528785d60e8415f91a582ce004a861c2ed2349429e628822116810a4606e86c705224d3c86190a726e224ac176853f02d253944bd94df095e4a1c9f181c5264d4dc629e95b6a187430c4bd94df095e16ac25b893905da4dc4943d28722ee0e6a9b8d3e3038a3d329a7c2eb22f6)) (q (ReplayFast.packedGroup 6 0x14f429f807b0e7a1c8c36386a11a86087437a94c5095e01940ec8d4712a6359c335851720c907c63b593570e1e3d5c145822116764cfc9e08af5129a5b049e08af50ae607c29bcc01500224ea27d4c29105261b94acd93791f521f3cb578416a6f3166c040968d0d2a40d438785e302b64d5c8db85b30ed214fc375934926f201ea7d4c29105261b94acd859b0d8e1f3c1ef968f2d6630a437c86950bc646dcb4d8fa90ed214fc799921d068216cc3b786eb129a081c5f291c311f93ea68db876b0b620b1c0598e4b05ba3ea2b4dcd47129a255c5f287fb238629441dd9352ab371cec25a96b5298a5a6a70ec73b1c394d5ea62926b0b5d38de0ad85b285272bb4b5d82932d7a1d1c15d808123ca508c372859b0d8e59f42f282c32b3612ec21e8ae10a6e5adc4b18c1326ae1dbc71b83410abe1244091833cad7b5aec37280830a1a2bb4acdc59b0a6e16dc9ed855e85272bb49dd82910dca166cb5d86c70e761cf414983830a6e1c8c3b5933f26ae566c4a68be52d7a1a840ff807b0152157ab61d0b314cd5b0653f91ed14a90e0e29b83830e1e3d5cb5fc28b16750a4eb3e927b25863d5c149822112b15af637c90350dce1e3c0ad85b90b650e0e25b91b707064c8ab5dcd6105215ae610f807aad6f16e4961878f0df21a8411094b4ad6b12d44be56b3a06a5a3ab52c7cb057a4cec20596a4ad031f2c15e9680ad6312d44f356afa69210248ec56ada8ee4562b55cb47051a0f6ab54c9a5143a2a148568a70ad4f1bec8e156a5a4f65a848e156a38f1e1e4c1d59228ad43004400986fb12092dc62578b70a6af1dbc4848c4106924d5a47cc5dd11f22f52b4fcb7f2d3b254c95f48f9ad3a06cc47c569d8bba4e32b4dc51f01064f1466681850cd55a6603084e519995a5e54f8575155d5a26b448ad8ad2b101c03d96178a7e585ab49c1b3030a3ed2b48c4d70b6d54c63c09530ad1f4f8cb46c6f11a861a82b45c2ed28b546868d08962ac8b12d4b22519585a20ec48ca56899b3629da47fc3ab0f022f9444791c306f61be447f568788123d32b42c013002a2412a2dc59f28b5518ea318ae099833ed400a8cc0ad0710243e4568188164762b3fc4051b8e01f2b3ec5370b624f6c2b0567b814e157a59cc4b7167156d602f95b4933f14f44cf5679955e400c5f98a7eacef18d4a225675880e4efc00a801112854b363e192cd0b6d59ce06b8f96ace3359cb37c7290ea559b62f385370f4e1e8c1e5906f09c61364b35d51d21f900b633a802cacd32c9c2f6966796aa1e9a016cb99005a1a2ab32c5370aba3c2cb31cfc326b5598690d82c30a0e1bbab2fc26d218559762f592f10f49596e7858aecacb305a403f4ec18f0a3b02b2bc5eb0f4559563099288aca712bc978565181ae4142b27ca532c9b15cc52a564b964e1ea2b24c4450d21383e0b08e0f24b9591e25384ab08f549ce939915eac8b25f497f52a7a54e4b0a34bc5372312036458086972585590e522857b1551560e22d958291f319ac243938e8bb3014447c85d8ac8309d4103563f8e02173c442563d958615dc554429185221b92ad4d5a9151958ee0c6818f062958e62ef85210cd158de1278a9eac6b093c5574697a54e1a5ab19c22503fa5862b18c22b26c5459617591648703000c16b81eb06f60e041f28154ac5f11a421a562d85d60e7a5e4c68f1792288ab15c2b5073533362d78ccd0b6558a61328398ac4f504ca1056259ae2253269cc0151a71152660d8c1d0a922322b11c86d0a4e2ab2b10ca8305962962b0fc9bf054a1ed21d9c707076637bab0ec07f09754c8e00d9322ac3712dc4be5259895e45ea83ec2ed20fa49640085619a4ba12bc37a525d85be49740324dc785d6371ab0bc2ed20f958563be8963224226ee1f789baac271cbc23586aaac2310041ff8f4cac1f073c32b560d97ca2c7a97fd2c325fd582e06e855aac1314dc06d855cac0f008412e56058b0628e2b01c08d0845580627686aaa6fb57b4700937cabff41bc3d455fd941a15cc50855fba2ee0b7caf6c39b07320584abb457d8afa2a627b4c7851ed115f62be8ac28c2f1c1c1de8dee8c2b1df430a8617162a20242e883bf0f2556861198731137d564e268868aaaef09b403255758bbe139a8f3c9570ff625345f283bf23ce1e4aa82cbe518361c1496284cd110953c601b80350d5d53665a086a699e30f0c6784d0b8d8e1114685869691330a2c44c49bba33a26eaa3fc44b0e0a1a2a7e2c0c510d30ee41804367836606140ef429386ba3f143b7429186ce2b9c56e82930b3651fc38582910d422a3c1048d4914ca4afc4348ca4a8ff0d9c571534f81a643f26a4d47f29e10d9e149859b06ce352438586a129b22b643928a8b0e164d3c69f83e728fe25d48168a60a9b3166c1498d490e161a841b386c729b153c61108b411f615366385934f052a2d043d187dd204251fc4b594ab0de21c8cad0547f852a1c2c10f906f095e4a026a4cd4915bd4b465a087a89a934b444b78c131a914dc669f8a7c9e4f14dc79352d186ce501ca77906a9f2b1fec9a94bbd810618b46c6436785260a4438586f90d8e2b7c825836317790a4e968836705262b9c56e86c715c63e54558937106d251fa9b8cab105ba166c79986a10442087c94084af00ca56d482bc57315413e565748a8f0f022b9c4fc89b91462299407982cb06ba) (q (ReplayFast.packedGroup 6 0x2fc69ed8bf0a32b528c5464bdf99ca5a046c896ef232a2a345698a7914c60d1411a8bdf1b2d4656ae281f117961b1c37d91952d4a1f2c3e383df0e465be2b52c7d52de5465653e8a53232a29a2b40d6ef03e23394b7a90db0faa0f7c3e396a5151a2b4c53196811b3a1cec9fc56a58e461b1cb7c8a8514b61e041fa8ed51c8a22949088be52d495be637d96f925162942b7cc781075634c2763c2cb1d8d5bde0088904adeb3c3c76486c72b7a1becb79958714a2418c4b18086ade71bec8e1878112c65bc48c1ca550596460ab78c6750a4e21b42b89620ab7b56f453e56ef99ca554ab76c34513f5554e4f996d12dda554c56a56ed849e5bae8658a5aadd31c9457456e78e4a2b52aa8c0832aa15b96b4b8a4aadc7139439056df95425b0683c8ab0a7534ea45704ce583e21b8c6724f6780f601fc03e8cc099cb5b7cb60853703e25b8c672871901ba56d49c78b010ab6157c02285e501a63d9c7258c42a1ef1f2c3e3943f23c93d9e25882c3092210f43b585b72012353c9ab87ce99cb14dc3638e4b19ca111406e845b08a2122c37c872105320a5c6478d15003a241448588fd128219d4345835101de0b4411a90f7121d339629b8e4b271e2c042ad855f008a17940698c431aae520c4cf82c70f9e11943918f67151a2b4c5258a790cea0d441f08ce49ecf571491086fb1ecd5716ae28a84988700fc03f8c42adc75b04b70c5372dc2037422d84510e420a6414b8d151c964e62b70c1f10a6e157c069938f1c964e646ab830727bd5b7e98496c0adb30dacb6c56dda0da29bab6dd6c514f95b6616e859b1e663364350853f0a7a087ca1a53a9a7522a22b60c1f10dc65b02b6bc6e303e15b562cd836b05ba3364799853f0a7a1a84a6d821f2da700ec5d056cfaac6272ab60c1f10d8e5b04b678a8d15a619d4b6987d50f8e1c8c6128a7910bb217468156d395c22ba43928ad303e256a4ae989711ace370437c8f6cad9f5b04b67871901ba5b54b698aceadab07c486d87d50f8e4d5c8f28b8d0a0e31a46b956d3ad9e093c57156cfad8207c4b678a852daa436c3ea87c70e7a1cec1d596d312c229c2b6acad50e4a2a143c081f10d8e0eac1fa89610df23db453856d3881644ec7218ba0ad9f19d4b6081f10d8e5b3c86d87d5184a1f1c391873d081a06dc33686710b72145cb69922914ce1d4c48cc9191a055b4e3c086fb25374a6c3c756cf83e25b0436396cf2da3565454756cf966a35161279500966b395c33a864119b2149429f853d2732079c7b686f9049e26e44fc8aa107ea470c393896312ca2d5c4368d671a8a51fc16c875908922cd40214f6d85ba536c5d08f6d2d9b0704a5356c19e1e5b049ee56cba0d22b12b42c0112d095b06b608ebaad9315c454156c78696229c49a8963195a37043ac911721261ca41df8fecad833b243c096c12d8a1bec8e1896319f65b1caa1834b14d55b1e33a852710da0b442b88a6ead8b41b453456c183e25b0478386c706d6336429e853f05ba1e04b629679003a1bec4b183f516ae1c8c60287cf04124f84189937b2d615b16b63853d0a7e1e0437d85712d8a24f2b63c53d0a7e1e044a186fb2d8b0fd439187cf2d76102c9f084b52d62018466656c399b20dac634853f0a7a0c148a581fb27315b061278ec8acc330546cd4c8f81b20dbc647565783f600f2a87d50f14f9566e04180610bbe129c6665345911653f26dbc5370bce36da6a0c7152cad07c60f88d4115bd4a662d792990b6d3506372859b03e22a2c56c82911a821c2c70e86a11a9229841d2896b12c22cec37886f514ee1cf42578f4d08f6102c99f87cb0ed61f4c29f9661127235cc0fd8101067d3506372859b03e20a443638ae52d821da429e853f1272566c391873b0e7a3d34545878127260fd420586f90d4235040fd8337268a0cfab60c6e50b3607c4148959b0e761cf47a696c1236e16c42d7816502b612bc49c8065043a3d5ab60c29103e21b942cd8ae52b361cec39e8f4d2d822a743918a8b07561e0456c8a2913e226c436385b90f26258c4b2895d10f233dc6b38ffd155a149c9c98cd907ea408c530870106aa0b2c7b082fb1086202c05f867b0fd15b061c19393267e1daaacdc1f115ca0a449c98d612b365a1ab5ecb410b421c4ca91554ba36e552c2d856bb8b425ade5b889e6a473173491c534185a21e041d591c307c24d02b43cd6126925a1c3e74af98e5234c2149c717043a1a820f8c29115f214dc0f882932ac22bb2b59c50d097553f656b8d9b14e94fb65f687a90d420a541ea4af983e24fb414882932ac22be4a7e568f95562df4523565b958a075452353ed852207c414993ed2ac31f4c2f090e526ae558429f8cc30f964504b2d91e4aac317843e98db6a9fb5584a7e565b8a1a16caa7ec2932d1e53f4b2d543f810650fab57c4090f9d12c60418019096205ac2db5693ad862a1a149c1f105220a4c3e985e10cda439439d873d2d2616ccb4dc6e70c750a4eab082932d1e16bc37380dd2cb55a3e9f681f0ad1b57fcac9c4af0ddd4e36266959287ef296c33a8a5c852707c457685370bce16c49c691b70b5e056c2578b272a3107c614986e503e20fda9d4cd9f2b814d5e04180810e8d3ea642381d683e31b9414981f12042503a0f8c2911f521cf414986e52b3640842cd86c726f207c49ab8e37a06a1b9c2f18e36a6af) (ReplayFast.packedGroup 6 0xc140a296ef98ce4e520a2c145294530d61b78982828b3aec61a81452daf286c9ca55c786d6260a0a2cc35060a5b144c183412b8e56ac8b494cf1b220eac3c096d711062f9460e814529795b5eaa196618ae25b72ae3cc990586141ca8f55ab892e126483b85112a3f50fc3e754c387c228da760cc151969351657496e92a3e251261acd45153e2abc2938adb15a619d45468305186a2ba4ad4896d1d82298cb6b8778986b30d4895c3052c6d3516a618d45154e149c5668a8507561e0450e89a5186a0c142c3912b0faa2b54b7394fb0f6a492cad5896f12da1c0438185d5111e1fbc407883b10d6554cb308a70aaa733ec1688dbf10da0dec7a38f110476494a895ca8507561e045668c35060a1dec1a095c5063a526caa989d714b6436c1658ca107be21e48954d45986a0c146a28a872c6e5b42a4dc36b0ee93516182949b1a8a475cae356e1812629caa4dcc350f02530c6a28aa9148a1bec1d5879112c621e467d8cb514e6526c3ea8add2b0a5a0452e836b1a363362b40c3ab05965a02a4dcc25278532d6168834d1969351661a83051a8a526c3ea96618ef2554e1b59552ac6f1f543b94d45986a526c3ea8d44a98730d41828a7d15322a5cb1b87810d9219d437d8aa107561f543e387910e46258c4b28b5719ee359c34586ab0ea211142328517091d526e1828772a47329fc8c1c5751471440e5538575148507e67df81f906f930d68c18a8d15b62a7c5649103186a298c1b5836f14f2292c1f09661204d30d65648a8d074a30d4525836d293530d61d282cb068207540618c3505f5460e8c194c32205460e881918306822a1c56689fb14b9460eade91832dc22b028c1d5bd23062a9c2ba8a4306da57128c1d5bd0cea5bbc1b68d9117961bec3c0923923055bbe33a85cd2dde294452a8e2f0f025bc44b156ef8b9a15fc51c878105964362aded5bd152d5b867c79621154a296433a852721462c82b6bc36b2ba55b265648ac11586093c56556bbac6e2a5ab52c86d22415a061ab80c32027404c89055618a4e452e7328ec112d9346e16e853f0a7a452cb2b8d1aa9fb029c0c380dea3bb33eca7e5103860a1de286cd4bd12c621b4293910290f715c453543839c422a52182c38303e214dc2f3855d1936156c0c380dd164e573a0f8c1f10dc607c41c1887b0fa20c1486c85e1198618ec14c83d52ac20624b4050d9870607c443d87d123ba43dc3e58cbd057a10340de90d92d031f4465e87a30dce16ca86cc1f1070621ec3e8877706820c148ee87cb21ee36441ef85ed1c060e8c86c9681286e4ab2b40d0d91b2258e49ebd3d72cfb308c9e1563992c229c4b05c2152559477643d838303e21f448ee55f39b8a23e2ac0cdc114b523e600c853f2d6616da182c38303e221ec3e89273197a1f2c8f2850d11f2560463490f706d60c1247cc7d10f961e8c6dd88f8ab0317ac5a0906f052e1e92337c189031e36342d985010cdd21ee0f886e310f550d670a8d4120dd28be2cd836b05ba336429f853d286a0b7410f8a2f261e1a8406a8beca0ab063c336487b90f607c41c194a30fae4152a51d4ab01e64f46b648a7e9d8f19d476353c78596297a43dc1f10706333443d8d0a999b1f5c2f08cc30f4641bc26c84df2b025a6247cd3e5199921ee0f8838310f623e43eb8cc32c7241ba43dc87b03e20e0c9ee933f8fae309243dc1f1070649cc3b887d710f623e647c8a8f24632a14ae58a6691f323e4887cac11596572c53748f9a21e23e455895cb14d5443e56a939b14e21e14168823517e30d2c68048f991f208d46cd8887123e30ec78348f98ae229a243dd27305ba336429f853d1eda2cdc3888b270f3a45cc18a81fb01aa452a1c1c87b15b6443c47c859b07062b5c52e8355150e0ec48f688a517e22704539438391f221ec887859b15ae14dc72583832be523e643d8adb150e2b3437d88f914ba48c403c48f9a21e4cfc0f8887b150e2b6c47c8ac3159a1bec3c086c707ea470c39189670f8e1f3c3fd877107be409c34b8a44a67f5b5c43d8add150e4cfc8658a5ca67f5b84887523192c621e49e1510f83e21b8c43d8adb159a1bec88781f1150e1e0436392310faa1f1c39183f4a46321ec685519f8ae22b0a887c87b221e297443d8add10f6432c543510f90f62b5c0f886e310f62a1c8878a7315b6483c566510f90f6342c43d8adb03e25b5456686fb15ba2a1c3638cd92b0a0eac92591c30e4625944b396bb1ace1fec3ac842113df145c4f74d0b95323396a4c8ac297e314dc1c1876b05ce0ba499f88fd121a59f41aa85b92586261c1048f5692b7256c8a64bdf9c8600449e8487b83e21b8c43d4bb38aea292a43dc1f117be339447c93c717662a345698a6329da46541658ac915a61b1c4e383551b3a0e94956887b183a4fe41ef885f114a01743e587cf04aa25e43b8873d0456292c99991d8976733940f88bdf11f22ecc52d8ac12b8a2a141d882cb0a6e0c74a51896312ce0d5443c87fb05f610944bc80b90392290c4eb855f091604f25d9cce517be14dc33a86fb176636445e587812462470c1d5896316ae342c2af80b906aa443a5d9cce517be23e49e386fb0d8e2ecc52883550776418c4a38963233d2ece37d86750a6e1b1c8e1896312ca2d5c6b38d0b0abe2e443a9872314be1f3c2058bf11765528e542853727ce01e42dc86f92c15))))) (q (q (q (ReplayFast.packedGroup 6 0x32cc5538aab194e4c7a659c7d10cea44942b88ac1158a329e385873d27c61f2249cc8d71d7619f433d87630eb60bc42c39395283a26644ec8aa52cf20e944b1895d12ce3b1443c8cfb111a1fec5358a231966329c1f0834325a6074c7a38938a83b4e54adc86750ae2507456051258ae234e246bc6350c6619d453e8a9b152e543439e939511ae2a7c3e8870b224915162a28d0aa24b1f2489287a2a28316d46e29140aad315c498f550d80220054ab44ec586da286cae045459d760bc407981f12a1a15143198635272a56f455787d1263e3b1453591f5155556f6ade95b92c731f4477955bd85e256f4b1c96dd8fa23b32b1cc36d2b835bd43bc55bd874a56e43e88961074a0b2c8ac963907be1f2439e95c0ab7315c4564550d8c1254348198aa0aa1b151454f87d11de64e543e8950caad3004c4a1550d85963b3413b9638a1232abcab08ae890cf0bc407945459d76543443385452b7255a44b18cfb1436260c5358341212156e6293971d283b286cb6e45458f020b2cadc8527154e324437d8545283956e63c082cb2e3a210c560895d16415436178939511ae56f28bac4df0585436600982e727c2543246bca1b2d89219e3c082cb0f120bc4433852720064364552486787561e0416588432e3a21d48ba41f1ae4a07c42f0800115be0ebc573957b0fa61cf439d8f4d245e13f60ed866c875f432c54541f180022b64b948adf0cea2b4433e867b15162b943c09725155a2a7429381f1245e219c27e8171018a17548ce903512c6362c43c855111ae0eba433c2cb1d06258c43c8f1689fb2b941d282cb13e228a44d884fd15ce1c949258d3f0e0225bc43c972c89fb2b7c5688ae50f020e9416589f11362161c27e85d31946258c4ae887919f622347a3886712723864659813f14ee2254adc84b51c3a16cc2f19034ab735a1c39e8f4c9e8f5cac3f449399072219c7a38e1889fb2b7c5728781074a0b2c4f88a291362161cb9687ef100e21d443c883b10c61f8c597888d12c6386404c879117e604fc7a386f90b7232cc70e91b714ee24e4b4388952b7113be27e84ef0ea95cb640387e32e5702fc63c572980022a2c5728781074a0b2c5568a9d0a4e210c4ae887517e6153463c572787ca510ab92c00115d95c8e37f82171731554e1f99552931f0d2c4c75639874a58e2aaac6fb2aa9003e366800e866314dc198516b9d0645aa75ac3791d6948161aa9204a6bb1c2c9ae52d7802e4b5a9bbce4326ed43161b190c49abf1e0c6af4edf8fae3b7a7acc2ed1eb1542e2f3950aa68707149a1405385d6014a7afc6df1ebd4c062949300a23f0b3c88f4e87a6b23a1ab63c7350faa1f1c315862f0f92071461486c519ce0ad437b93e309b249ba7a5c4fd1e9558e61aa9638aaab1b5cb6349bb8efa26ea007d157001d407e8ab901ea0b7023c82d43318662156aaa0c0152aa945ae3c0916a9c1f383c032507d82d241f29c3ce45270d51f6aef954083e700d40f952058db248126e1d1571b85256e1a1895a988700e462143f58f020fd2738ce7128f94b5e96b816ea6ef28ac9bb49dfa312277a57cc6c915f159c636496709bcf0b7c6f3550baa163c9a80bc015202d44fe13a913ea68702049a152458dd6491295dc0632575014e13a8052a3e71b2c8f9506785be419a11bc67d046d5a8600a96a09c6f18b471b4b1da85a2c72ad0c6cd2b41573e2ac95cea88b0714a22558d8a7a5632af2c2e72bc94ffe17593fea6031dfc980572180364a4204bc2cb012d32ce1648cb2a23f14b488f4ef79d0e3bdab39c5e92ce559fe39e967ea8771a94a1d55f5abea2d62a93c2cb2a4d520ea4191b698ab1e0462a48958c622252965c53b25954ace27292b2a4ab0de492a557b8c564392987c2e1261d49b6042926c871b0e34abd53eb8f5a4faa8a2c439228914d614c8534ae3f20244038b15046e1f8ab8ec2cb0b9a1e048518d50ae3719342115719811a1092b8bc70b0d3908de39482370d595c563948cef0d595c263938b14addf0fbc39887baa947027470c4001860a000487783052dde5c24a5157138e16352434e48e999f623a2015c4450082119401557118ae22962666c4d90e3919be2f08ccd19861e8c14c8da50cde0f52b87c57914695c3691c8a7cae173f6460a8e12ae13000418291f89fd73fac53383bb046a256a7f5cfeb23855a062bf8a46a2eb3284520512b89b21a6a6b6c21f22e92ece5d98aae828b15fc5414001860a05146b68a8d15b600048958ae92dd234fc4b78cfb1b362ec453c40019ada05145468a63225600045744d6d860a5a045d881452256395c6b68a87151e299c39283ed0f6a25bc67d8cf72e0f1b44b81c23506962d765ae8d029adb0c140a2912b1cae5bcca8083e72e0629cc1688093114a228c47f8bc31ad95c0e63f9702ae0b11a453557038e4a5bee1f383ab2df33bec69f56f395c6412c69f91dda3ba25bab40c3052de65be48eb96812df628e42ba8a7cadf75bcc18296f923ae5a04b7d8a532dff15d451a56fba3ae432c83cd07915415be6b798e571b225bec4c88a09150e27449e58a8f14a2299c1f696f8adf75becb7f57018d3a082451156ff94ba5bf68658adcadf70eacae8953da19654f2b7cc343224233ec43681f322995bce8958144ad032a4453f8a55156228f41f39680828b3c3c0a28d0aade346146a186f4828b) (ReplayFast.packedGroup 6 0x9d403d43af8dc61dea14ec0010c560a745438a51151e0ebc3de93eb2b8e182439287b312de33ec533883d0ec608d41a590ce907b33dc3688d02875f00043158a8f150e2a1433a83af0bc21f5c75487a314ce1be43928918875f2a1cb688a8c853b0004315860911d20ebc3de8b35053a2b7456d83e724861edc37c89750ff62b5c7b696e08f7b1f5ca1a429dab8e329c00086090f7a18ac732896d111e2f943b18b350c5218b492a8bf1107a28444cc8aaf263e2fcc8e183ab233a3efc14e85d316ca0dea41ec6090c5639944b78cfb166a18a4b7986e3107a3b666cd8a78907b49543048e6512da25bc6378cfb111e2f943b18fbf0ec218242c38bf323860eac8ce88ff0b72174c37c837b06fa1d2c59c94df0d3a04fc14e85a7095e088410f8f1100ca01f44358863019e026417180b7107a03940aa856f00ce1aa440392531319329eae380010c121ef43158e6512de33ec3148bf1194e3b642938e6512da2f9459a85451192263450289cd14f20b6416b8bf32386467474186e30ba61be4405869b29be1fa4222849b2c5d3b66293854514e92fc6b6d8a9e8f7b0004315950106d62b8cb6a8cd923ae346a1d7c8e9000218ac30483af15322aa456e85270f7a2b6c2f087d71d52457c53993af0a891ef656680010c562b7430486fb24850ebe47480010c5618245f883af0bc21f5c3d1915f0df24ebca038ae320963aa43de8aaa9d531f5c2f087a720de2e04000862d06d63b3468d91408f7b149c92a87bd12de21b4168900f14e10ebe000862b075e2ac46a2d635154d329e6cd8a6a875f00043158b3517e218242c38527075e1d8c33a93af15a62b5450e89a50756490492183e71cca174c2ea86f912de25b45f2888f1f7e0dec403825f106a218c37a95530b4e33645384b358f021e1457443af97e2149c000862b0c5218b43048641194e2cd4732896f12e221b46b382d905ae0ebc4da89f515a65ba46a286c908d611a43f288cd1b821d5c37e8042875f39944b68be505ba0dac80b83ab2482490ca0b85b90df20ebc59c82b9057a2e84a9296ce966b00043158ae915aa1b2459a8ae2994f329c2a28e55aa6e29e2653cae915aa29ec1d586fb05a2428c3c84bf1800218ac3048aa1152e2fc42f087d70f461be4392900e97e300043158a13ad762a82474c0010c5618a431686091312280452e8a5312b2299414e878507ce23a43b1867d07ee297c6598a631ee20eac92092430f721c0c2e985d512da201c44788631e0923a6000862b14ca295430488e914a6149c2a28a4f14365bfa474c0010c5629941f3878514ba182452d824f14c617843eb87a30df223a43de89711ace5602474cf7114c90cce1998aec8a8b1e141688ea88a5742243b543339a163aec0f888e90a8a000429594151b46396c0798d8317ea092400b82010666395406a8c250fb64a7c9ee454583e223a429580010c1215145588a6b0f0a4e744b78cfb1b3515160f888e90a5600043048545159629bc957878505a22fc22a2c57111d114ae29587d10a8a29549398aaa8a8b15c452c9273158914ae00086330c6a284c2958a550a8a4c7a295c0010c6a18ccb88836b0ae214ac69c4a139e1a59848368a6a91d3000430481f114a6329ca0a8aa11cca25bc6d18a13152e1b8c474836b1b0635b41244a13a82a368c55083e70c12284c76c822b1b053b6655083e70c123b169348a12994f329c54f87d124e62a6a48cc6c912323702653c0010c6a18cca8696c50a8b0dac295c409075f1fb4a0c8cd883e307e40f8852b0c560ebc573452b95da07e60f886090a8a18ac295875b0ec607e454386750cf619f45428a8919662a345478a7d141226444e887250f6625bc4b6887917ca329a659c5e10fae1c2c3d14ca7877638ac8ce8ca307821344b9641f98c5607e42f087d70f465bf433a90cb11af3cec56a41f98ec61d6c31586290c5a1904304858703f2235c4d48a211a7a2b7456d829d2b0a490492187b70ba617544b68be5111e3efca988b65901e21ac78848d78cea18ac86588d69273057c0cc48d795622ba456a9079143654f20f9c1f3219d14ae0f885450c5618242958a9915522a1cab08adc8a5707c42a2862b0c5218b4304852b14fe4f2c93d829d151e29f417888d70bc21f5c3d187a705320f540b8818f0df21f5c5478a091322274433985170e4a24e4a03870b150a1b243a8893512622d5c67b8bc30d165c8cb09898b1f1524e63d989711ace2d943a848d7951a4fac17895950e4a1b8c3d9896f10da3644433d1d7230514ae0f885450c56182429587d70bc21e8c3d383a30fae235c43390cb1f01235e37c8785280e1c2c6ce8ad490cf235c16588430ece232443a888b12da24e44338ecd24aa329a433c2cb0ee61b8c4e3886692730b2c49c8ecd1b3629ea653c7250f79235e550878507ce1c9476c87bc8a5707c42a2862b0c1214aa296c045231d14ae16586410b0e07e446b8a11156226644ec8aaf0f0a49041f383a50ba61754732896f12da21e44368be5111e14b429585471f7e0dec17f880b03d61fa249ccca11499235e29382cb21220ec43c0884312ba21d48e186f922961bec6508ad5149a286c371970114f5219e6508a4283f30b2c506899515422a7c1d2878524820f9c9218e6509a225b45f2888f03f115160f885451a163aec43386350c6619d446b89390fa2)) (q (ReplayFast.packedGroup 6 0x574c5744b7184ea005c16f83cb1bba0e7c0b08b272b625374b19497b8eda0ccc00e82df1e0244148b8897b06260c641b794fd073e34ac1368273082a34bc041807b288a1d2c0678b7100c925ee8bb83c7095e34bc9cc853f02d22e1c2db897b29bd45c63b6833305be089444c8297052a53741cc4b878e425b8c5c34d2f896e14f469787212dc6138c8db8fcb1cde18f2697c53d096e34bcadb918529aa4862882c2df1e020f2c8828d6506260dbca7e876b239a2ff429f941900f61052882c2df044a0a5ca6e8e009e033cdc8e6803d2da524f631a9694875f1db4199801d075e24f454d876d066600741d7893d1e0135b60308d6ca14f1a7434f84e3281635b602f871e927b393c6b6824d127a409616f821f2c8124f616f893c9adb0dacb6c8d6d2049398616f8e6102d204246f3830d016d40f68bb806502c2379a812c36b05be35fc79b802f0a7a00ea1d7c76d0666007451793950fb60dbc1d74fc586de2ca2754c70d095e4614a6f8d2f29aa12942db81692a352ca616f917722f20c5411080d500c924f63b591cd0a7e250c2b8893c8fef0dac66c8d1b0fb65b543fb4a2f85be50d41e58b29089a28bc754879b0bd617b45a090a72b6245e429f816921861dc45fe8265291e1a8a754c3cb18a22fb438a871702c249745fe906704de10540e280831b1928be22683cb05be0dac5178d6d0626429c5f6816120cd113638590a707171a8406e869c803b1db4199844d071600745948ca79556393c6538407263e18cc70e84b50e761f1c3878fc4994f393c02e8f3b263d00761c58a5515521134558801d0e4a2abc80190cd12ba2f0c3be87b507da5b5c535401d871611343b6833315561c2c00e90250f3e2d04136947b29ba124e2d2839c803b1c2c7d88b39003a4bc21c5cca70716467a218ce4f00ba3cec69e438b994e11343b6833309260e2c7548a590e4a2b2c56483bb143227844d085910e4640f43948727158a2c7c4b1895d10f233ec2188a6f05ca100c79b91cd1b8e24f2218c52705920d0c891884305f6205c33d867d0861349e51580151c8645648b88d2687172ca41c5943a9f8b2e3c37b942d25990e2e3858b290dc65c5c34d845308ba0e2c97892d089273f144b78963126a11347548a590eda0ccc2c8849315962ca4564903d163d124e4c5876d0666164424989e114321ed41f7881311961b443a98757099644128d4d07104f1460e1dd8978a2971d7c651514185ca0cda848cae927664a227e2cca72e22424467d844d1d522b2cb6b835514de4abc7e2512588d2472a883c7ff100e0084108825ca123329cb88876d066611345948ca72b721db4199844d194e15c43688b29207a16444d5503d8df22b147278e1d1f1634e2754c571194d1ef60b083a083e70b241a181f30f79372e31a84070f95329e226876d06662a645298dcb114e24d44b1896f1d521c945508b29194e2a7c04386d1152a0eec1aa91a90eb13aa654a86d10ea63aa450d8a69194e59545504ca79652329a754ca950eae146c3a98a530d0252a41db83b907763aa26e5c44d1532294c6248cfb1b961b4454c87270e524e54086835513aa283450d8a6924d2448c81e825a9b9711343b683331532372c5508cfb14a65b5c83cc35514d249a47e2c2c9219d3aa650689952699372e52986d11652329c54f83bb19ee2a543a989ab12761d6c3fd86ad2952286c9344ca78df22a6c7278e1d1d523ceca864b298fa23854459cd4125e121a6380851b0b9e1d446e58086889b3adc2268eaf10d22aa483c8ab10e4a1b24552844d194e1db419988b3114e24d44b78aab06aa225c830875714d61be417291cd16520f7cb8d87ba965338049be8b41003b12bc92c919b003922ce5548ab10e4a1b244ec8a1113322d5c624887919ee5c8c1aa8215202a408c7d7825d08923f14404880710021f8c01082cf1a0d21a6226919f089a149c83c876d06661b2445985911342278450c8acb0e4a418437e86ff10d224d44b7875713164eb4249804307de2ca2434c21506aa19d45ab8c4910f221b46278faf04ba0b3c22487e3100e441c43448b38ae2113683c8a911532265450689d5152a2a5c55086c90c261c949fd835520c21bfc01488a7126a25bc3ab898b2dde3fb40e9933c80531c9483086ff0dfa0d54364867516ae312467b868f00522514b0990230852113445988bb10261f8c02883f1059e0ee49565061a0c22e4283ccca70eda0ccc3e88ce52cd24f727f4c57115353396b2e87a2994f1db41998ca714ba296c531824f14ca297c7278f0d1f162562653cce52d92329c7f44ce58eda0ccc6728ae11e1a393c8ec8f8b880e3cea672c76d066633945678f0d1e0b3c1479d96851c9f3e2c17681691c9d3cee0b38e63201d3c1620293bf080e0054b7b4ce59e0a339437d8f3b12c62c7c7c785cd010d403e04086351a9a5a527a3cb571721353625b8d4c9e0b1db41998a9707762a6c7868ea91e8e258c88b85b92bea3e2ca86863502ce46dc7824f8b8e7a09ccb3f8f6d896e1bda7a3ca991e771b2437d90629e1b18cc02e84b50e762e3ca16942f0b6e48acb7183950de53c1673189429d531014b3a4ca7ad923c1c3be95330b9a329c566939b2dce347c8664ca7a93215c4b1a4bf1a4565b8a5b2c2e5242a0cfa474c7b70f660f7c41ec7231b8d1ef63be82c907da0d0cb52477b896e) (q (ReplayFast.packedGroup 6 0x1be49298add15aa29ec532921586964e128a8c51f08e64b54a0f4c81824e199400e8367142639541268b8727020fb46a2877d0a4e320470bd3af27f2412c835896f12e221b46b382c92b01320604a95d7202e18a4b0b8c8105d6377c13a87bd040d320628f86290efa4e641138473236e385cb1985b9298a1c8c136829b0f6a1be464043678fae33946979626824f199400e812701020d9c8a88f370209454604080852b1a35fa6bdc081010a0b9413991cd074205a4ab58b67940e01f23f6c7d70bc21e9c1e792f10a423fba1b3c36d0fda50646bf412785ca049c5b393b1202e18a428f9617020a2d9419f816106ce09246f583dd0cd64fdc5034b6799ca18a431691511afd049e1728ecd23ae0db43eb833706724ec41248a2b1bd603fc6bd86290a3e0e8c50381610b463c3433594db01ba049c9fc8acf27222b8c248904b08ca2b843c8921512c5199600e86e311664e9c02287730cca02148c786610cba2d64a1e4665a74e007445986e328ba574c126866516ce18a4b0b94f2aba722cc9d895d32c2e18a400855d391664ec46bf810516ca56341b385a30b52147c33553b18c5a4ec2a2ed3a7003a22cc1d795d72db235fc172853f2ba657b46bd87bd02c240d4a2e56e3adfe2952b23cd6d1e192ef658e845300fd199645986e30c5a059cb0b8107038e1dcc3328667177a577c22e9647091d5b66aeb8b670c525b62aebc62d2b714e9e00e88b30dc64e9cb7180852de650f400c82ed02d2507483883a107ba0184a6284bb2bad50f6a1e82eb04de0e641d087bd02c23c3434e56f3810a09ccb7982bb2dea50f4626c2ed18995bd6b7a8ddea87b50f478e56f384e6368417696f2adeb0bac3de93feade709cc6e386f71e3a10e403e56e3adc63bca459c5e111655b8e50d824d0dc61f5c9d396e30c52585ca7996d9896a28bc2f19679298953ceb7a94f32db2114c22e86992de601fab6cc69f1e3a25acb6c54f38d361a74229896b29e60e62b7ad6f50d3e1a6c6b68266adeb114c22e94f300fe1ef434e96f3a2ca1c7a3dec96b0f7a099ab71c959264e34f48ec915906aa1df41f682c92db708d4acac72516e14e9e31681672b72076caca94c527ee4e9cae055d784de0e3caeb85b4adb30bac1cc56d5a2ee0e2429a84d90b655b4e16f8d2b073205840b488992b6141e654c907914a55b161d196c38efa1edc63e8deead7709cc6d056a59a320e82a05c29728155a560b38b592bbe2ef43bd86f091df1df44775681a98a569aa66d67f299a16c2b3fcb5904de0994ad3807c96cf476498f950d264e45648a78b6712b145468a8958cac4f18b43149626acf309b481a86f4aceb1f5c697566190ea288a459c7d711661e9ab2ed5c10d361364032565b8efa2eb26a2cd4515515956522824f148528be8db8b592a3628bc2d956358442502ab19c4b7236e531429a947a9af70b941d0826f04022d946bd9140ac5f0b948e68a07273205a4b0b85b7096a467aab5c7692a2255ac1b68d18aba714f4a1695d2ac57063c33555f580b6107aae9c03b2ad5570634f82970d3524568258914ab2b059caca95dea88b56dc0b38b5927ca16c4a22877b0ed244fc1cf4e5594f6395453955bd85920d0c5ae55b9ab6e059cb0b8e6300f556de04080831a99565633584d317794ec60b3808105ca10045b283a120e2585c1cd8101298a569c9d8807b0ef608045de8d8300c20f72672c7d70bc2330c67292f109be19a2ab0c7710931554e37d8ad4aa7b29745328a63049e296aa99c06100be1c82a6ac9ad13da28945a15499934a279450e8b42868f0d1c683548f99fa397aa1aca831b3629ba76cced9151950be2298f1ca83b58ac1cf4a0f95b6298c5078a78a7972a6cb408ac489b7125c24a84db05853b16a878ec5152d4e6e6cd8a70912f2a1444b8a66a6df0fb4191533da6de3a5ca9487baa5a32e846148bf4a59b09e41ce523b8b6e48ec2d8521599ee4852929cacf209629d444b8ad6a42b488456b4caf868632ba8e7c4150731472e1648a5e9cb757ac72d519f87fe100480b5171852a08a2882c27529b645ec3789141096a0af43a55091852e08a279dc7890efa348c9cf4f0d85320f72754c29522d934beb348ce499ff00ec01e833a994f124ca3d4b7199fe1ed25aed0010f251fde25a942d0b690ebe1d787f6945f058481a47f78e1a12bc754942d29bd0ebe3869258803b1db4199801d075e1fdc5178aab1c9e34bc7868e0f201e4c7a517c3af0eda0ccc3fb801d145e329a3fbc3af15560ebc5588aa9003a1db41998b711a8a0ebc558876d066600745b88aaf0efa1fdc535834b07da2aa411a93ad0e4a1b444b78cfb19ee2d725b8c44d220a11345b84f03acb61092780c2d50fd10ebe1d78f029cb7412c3dd48dd8f661df446e40fd819603f405b48dda12229e21d7c3af0eda0ccc00e88dd1c9e34bc7868e0f201e34e42b8950c9c1f393c00993bf1e7534be3e8927292f70b7c1e5897b2cbe380401e807d00f600ec8e7497b968231443888e0e91bb0ebc3b68333003a0b7c4bd827516e21f6c46e82072d86093415c82bb1b41284e5098a9891bb1db4199801d075e25ec5b887db2d9209d4104821b2d8658cc92e86f92dc613645c787231cb616cc0b386831bbe0e8c18587750d8e2e1c46e8def0f32173455048dd92c625745ab8bc311ba2b745cc8ad4970f) (ReplayFast.packedGroup 6 0x1dec208446396ce000404280830dc2323428387370e461044115847709262d648538f5900fe3f8c6f583a32546118c271911d18a22b8c57094632bd623ba88ecae3220b297c53a95eb12b5429e04280830a7a4b542d7509594b60b245384fe38486331c63983370a1a42525b3cb672c2e124c0008fe317e21b84848903d08ea3d64a7a876b1af6168c88e8748a123585cadc90d7002a3986009803f1cc13f8e5b396170fb600047f186e10eea40f423a8f5929ea1dac6bd874928ea5334b3f816107320c2c133503d8d821af415d87489fc7585c00095b9236e1b84730803f1ea3371c39c80129cc34cb443f4b6780022d9c5a08ca727ee35fc3b58f590dc2385e23a97209b0b1d248864b7b87da2dc25b3c49300022d645bd86e116ce1da429e94f51af61d24b3f947507320f346ee82289af71afc12082011ea24b1a653c5eb25e22d042f68b2704da329a5b3c76b0b5e16c45b38f5896f72dec3b4937d0e2212bc3d495f90b652dee3b594d916f634a638987a8977b2c9c6b14b67887a059c517c6c122761af2459c6dd214e087ca7a449389261f6c459491588ea114c4cf48b3974e0002249c0010dba124c0418085082211dc97b85070ef64a8c5ac845d177a4bc46f5483d8a1a142435e477b8bd62d0497893f71afe34a2249c0010dba1dec22684928ef71b743bd8b412b824fdc22987ed9eb21daa3bdc12102c22fb434d86a70f51124e697870b2e2e1dec3cf896b09261bd23bdc70b1f621a6c353c45d25e104862d98d8d09aa44aa000c121003a18ac00090db080e1f543e38b8d0e4633943b987770dc6180428f873b0cd219c438c85e301ba077c09884908c03101c2028d272d0a34f48ec86750df624621d7d3bf284d0d9e1b78b94853b101c20283df12b2349c69e909123b107e603185df0d4d048600e876d024207e414e4127acaa292a090c01d024e04841b383af0c02506c3eb85e107961e9a300c12702420d9c1d7801d116618046b6877b22ee1c7cb1a828f21851dee00e812702420d9c1d786010dc6177c26c919b145d18063718d7a875f0074b3a83af0c021dec8bb872100be597ca05477b8bbe12bcaef8683082a0ad437b43af875e180438794c524ba09cc37595df082918069f194dd0fda586420a94c50a7e1decaef43678242049c16f801d0c025b4c1d183cb22ee0f1c72a8b8706ce4e44a0b895d1786245457143678bbe2e1c72a84af23362d9c37c836715ba2b5433a89190e46371c8e6892a86cf39543be83ed06ce1e44304895d2b4e2f0c9cc883d0f692d9e257919b24b22ce49cc46018242049c3008b669af71a7434d821f0442117481e4d1b8da21d4a5b3c6e305be30d44c18a2f002e14fc0b490711cc128be00e88b305be1daca25821f214d18061d795fa8243049c00e933f06d64ec44c18a2f07be0ffc8cf86290a3e2d9c30093f9272245445708ae306d60b7c835896d17ca505c44283a30b720c4c18a946d0cd6595c7f1812117412d9e00e862906d60b7c66c91cd096a14fc68d942d2a3609d4b6a8313073e0c540fd85a3174204843354a2f803a0dac4c1933f05be0cdc19c96d322ee0f1c2ef852119c246bc18b80ff024219ac31490172a2235ec22784ab0e3255d23f6d3e329ba1054a62862d0d4d0d9e1f696c2824f007409383df0fda28bc5b38367141e44149c043678fae17843d387a306ce0f34978838909b208a42da940128312d9e00e81270fda28bc1ef96751caa284c50793811a8a1df429393851b0a494c70b8f71163e0eec4b1887919f6288c10a8b66a4a71be49f14d858c124e043be83df082a020c3a594450b72531413690791c2e3dc42b38d84a0f31be43784a2f8fda049c1ef801d1166283c929877d145e41ac4b78cfb20f22b5c53a8a5f279a26b451281f2a4a72b7453d8a6521230eec11a895a945f0f7c3be8a2f057a0ad49f186f70df240d425b816121223a9a517c77d075e0f7c20a80830c5a059c3a58a2f0df21c3ca6295e321230e8c4c18def068225744b38bc30ff61ed48978f70941f2b6c5748a7914c6283cb74834b0592221c3688235123e1ab43ad8b709d4f507486182eb00f928be31694dd298a5a523f6c12707be007420083ff24a61fb451790170c523a9c8828ae29d4f10041ff901705ca0f7c8e6962f096a3a9c29f942d065e546c13a9091040d28be00e92530fda011409383ff08021b8c4c1832f1ef20b943b591cd1e6e42249cf92e30df21c3ca628a2f283e4c9a517c629096a28baa0fc77d12b234f40099111274f1b444d552e38d3a546c4b592e2a73f476449f84b504ea081c34c917aa4a7007409383ff08020f7c50d8ecd23ae0db43eb86c7202e18a475393f92722441456e8ae914ca50ec4d55105a7f2412c70b87bc9d4f58bc25a942d171e441439186f90f7a385c56e8ad520c2299270bc77d0f6a32064b6897117ca359c6f783bb2b011ef656d8ad320c2298a332c2c91d4d049e64081270cca00749298a131caa2e1c9c083ed0efa351429393850c121ef470b53859caa2e1c1f6939f12de33ec5b386fb049e5b0c1dd8a5c96cf2b344d28a1d03e6296a3dec2730efa585c3de8ddf07324e6425b91b71ac61bdc2dc86f90e462eb23ded61704e61ef4a62853527ee2cec5b347bdac2e46dc5bd807d0f7a39e46e35253824e199400e87d70bc21e9c3d18d2f0746)))) (q (q (ReplayFast.packedGroup 6 0x36343bb8c690b360d046c894cf0172573c8ca855b0b720eec5ae4d8d881214dc3b587770b360c1c1b84d7b8e460af415b87cb1b1a35ec712d07f1e4d35ee2cd80cd0eee04bc05c83411d9a31a43b985370ed60b1c77993f90e321ef406e855b0b7217942cf82c309221194735801b05de0e741d18acf0f32258c43c8cf705f6488452e459b8ee614dc7a2855f0b3635ea6c6c2b7057a14dc6c68e250ed63bcc3b987770e32037499c83070abd389629b85e72cda1e9c83f91470ac1363629b8c4d1b721dac5ba8f37058e02a40598d8d0b72508c5448ae114be52f44b18cfb14ea0d0c1f0968e9b1b14dcab790fc8b3714dc3b9859b0abd35ee38c80dc994f1cdcb58466f8fae19ba49ed317139517b629e84b724590ebe39c86f683cb000415683af010618d420381671b964d5486d87d12c2e17b4175839b0742363410083c91b0647540f245ed82ce101c31a8081010624f4158853d05be16c46c6922b25990ebe00086e1055a17b431983af000235ec712801905da05a4008941d080a393c65b87d1194e47549ca4d7b85d6004c9df87411af5389e2028cb69c4b0ab42f686330002330c00a8fe299871d0403e84750d7917b61d782ad0002348c2f686e1198517b600082ad1a46005c29f816916b200442db873f096a129c65e85ec9a4710149324cc39986004c00082ad0e7e3232672d4a91529330e1568cc30001137626e82c299873f8c6618bbd24ca0052661c73f08f21af21d7c2ad00025b1c3ea862b21b630ac20283ae994f2c6c71394e4980733ec65747ed8efa348c3d945a991320e7a249c3ed14f10e3628785130d790ab60fc80010fda0ab4175876b0b52389404081c51cc61d243708d7a855b000415690a703f20e3429e94f52cea39621c6c001055a429c3f681f9071a059c0e2807b18061b842494c03994e300a249c2ad0fda0e3400090a7092601ea1c6c1f9071a59d431e438d800207e4853876b29ea18f43eb85e119864bc41c684ab0b690ab63f681f900020ab43b485a919ca389404081c50742398c100874921613896009826f0742384e3708bbc99cb0ab400086e120f90ab650380010dc20ab48824b538f261beca0242b1a3520e82156c001193e1fb40fc862d145e2ef41588b5311660ab4626803f086e3c725a9c73904e61bdc62684b7007d0ac6316941300223f8a156c0010fda07e43168bbd145e327ca2b88b3189a00fc21b843d055a089c6bf871927f24e440fc860916a62b843c794170b720e8c2da829b02c2019467284e6855b0ac415686be99cb19743b94b5396a62572459c2b3056e1afa3f6c1f9000202149bf87ed0ed635fc03a47ed810a020c3b4942d0b52090c8e8477b954e29c47098a428b472ac45328a7b1c262932162c21b0e8507e600086e10fda1dec175801b002e000416281f91c4a02140418ce50822090c0fd8201082a0e846f585a3227e22ccb23869ca27f11dc28f8779237619ac09880448fdb281c3bdc00103f250b41628e2519ca44fc36e871901ba1dec3f6513f800207e4a168085082235fc1234f519b822b52712c463096a1cdcb5a942d298a16ba0fcc0010dc2389417581f900023d4489f92950102059c3a4839f04021afa89fc2eb03f607f435f8d8507313d4600082c51c4a07e481e8779002e33947a8913f22ee0f2418591690bbe148494a947d1ad2126289fd3f907460d041758017272245c494a80810e9235ec8aa83df1fba467a848cef912cd3d46162801b002e339400088b32c8e1a7434d821d04ce11f4a62962a9c4b000437081f9000241f481e87fd08ea00fa0fcc0010dc200041628ce503f23d4413a82eb21222ef42008167073e0e8c89f872322a23894b6a925922ed38961ef87790682467c7128a652432296a712ce25235d48663be87b512da2f946ea51af95aa29c43be8606a33f29e45318ad329da0b249565151800233947a88bbd036e38dc8bd869d0d3616840fd866b08fa1b0289fc27505d633947a88bbd02ce0e7c0db8b8f0d7a1afc89f85a103f61a7c861c47d0cd53d46adc8f50a123281c0fcc0010dc20b14672800120fa07e4a7190c3177a585c8488fe30e1e12dc00a873913cd430e000907d2b6e578403d4e258df642fa3fec1690ffa2d626c6ce271b1a2c6e0308e248c0f44d43da45eda456181c13c81972185118e25a8737171d0b1623182c5000217b40428083082a090c58d512b8a1a1424663511d84d20e7a162c4630bda50b4853876b058a01fa3fed6910ff917b600086e10bda44163ed8772a0fb14f429f8fe2977b28bc6148b8d0d7d2d9ea0e907c8bdb00043708463000217b4175876b16ce361435f8c2902ce2ef26c2c2bd0e912ef600084630bda0bac3b58b67250e0f7c1158201073e0e8c1e5910514ca256c53d4b6785d64a74b5e82750f520e7c0b08b268bdb429c5b385ed0ed214f4a0c803b29ea00f403d8d2f082a1dc419d45eda14e1dac6bf83930b6216dc2f68bbd29ea10f46c282bd05721b125dec391177a4a7c03d8682a14f14fcaf04b679fc614f43b58b67072617b42db8bbd087a40f20f2c10703ca071a7f1c03d007e1b025b3c5af0b62059c517843d007d2c6e37084108ef711e458d449388ea40f2231cb67010a020c24980010dc211dc646850708c61decb0b8fe30036148c9514fe3a85a486458e477b88c600045b380850dc2) (ReplayFast.packedGroup 6 0x2dbca10513f95a640dc531507f8e6a1f1c01e82ae9fd7020c83f46938d2603726ccc7411ac135363e98db69a5f2b445728a8b14ee5bb45304cc39b3229ba492d53515051dd6319863519cd1b0e202968b00f9166e175899a86572dbc49242af8bce1f7a059c459140e02cc3b5429d8a6e281c34d95c10ed64accad380b385da3f8a057c3bb018100f614e86e10ee61f443ea8537268e35e41a08cc301661cd43b586bd0d7e11d423b832d040600f40548b75015e157c2ae84810b72274c9aa83df185206dc09a859b1a5e259c3fd87748167330c14e8d790dc23534059873f201e1b0c19787ce8167353414e8537268e1b843b987d127f2330c3ea8d790656114491d82af01661daa157c5370dc235e49a393f90656573c2ae85b908a248ec8c38d690682488c916876b1fa6080c0d982e10d82120409a8ac51fd652d44b387fb055e1dd41dd842503aa530c51c4d4d853a14dc9a386e10ee61f449fc8cc30faa35e431986350f7e4b1c19584511a9a01f43b582030d7d353629b86e11af24d1c9fc832b2b9e44fc79b86e11af21dac5178b75015e1204a4a432b868214dc2ad855f0b72179405c82c3093245a48e0812f06563faa661c29d0dc21dcc3ea8537140e35346618d230ffa1cfc3619299a60e091a3fec5370ffa488e9118451007200fc26d52238a6e156c2f28c43058611d42474cc39a9a14dc14e8a070dc21dcc31986350f861efc9638cc305da05a4a2d935b0ab546a653c834b24b9461e94c84bb247601849134d4d853a14dc3b58735140e393c176919f13d62dbc6a650f785be43d41e3828b073d41fe3e781bd247616dc21e86bc9d830f847609026a01f1cfca8f4d8da27e461a68bc409196d257e68b895f0f9e102c9168cc125aa44acb0e495f9a2e1cfc35b933319810a764af829d0fa21f5429b90f71b1a41fc66c91a906820db43b891c1201e111483b8b2500ba12d42dc83df24ba18cc2db813f244549765698a8d1da6298a912c2cb2559488e911890d94ba296c364890ca4470eecaa7895d12ce22343fd8c55083e2a0c0ea8a38a0ef41dc26d500f92be46a41b6900ea3530a743ea895f21ee14dc6c68cd91fa61de48d486330c6a1f0c3df913f2b22488c91284511e6e01f2929cac112f2290a912c55f26720ba40528338a447488c228848b00fa033409e52238a6e274c2ad4d8d92be0a743e8853727f2488c1b6836b244a11146bf95cf0aba16e46c68adb15a62a346ce8a629b1b508c9d78acf296a465c4b186c910f2363291acd19067d488e14e87d10e32257c29b877901ba156c8d487c3242a48949118ae0a44b257c807cf370a6e403c99c5223a7f21de429b871901ba156c2dc8e711512258c43c8b571fb22b3c9e18b9114bd4856172945aa35335fc182490d94a20fdca428a5a92172414485890d11fa0d844fd507f863a100c7278a0700ba41fa807d30912bd2dbe31986350029257e14e87d112be2dbc8d485371c9e281c807919f23b146a614e87d116de2b82800c3bb2b793c161dd808705920d0c8004b6f8a6e2dbc371927096df257c14e87d10faa14dc5b78e4f140e403c91191a90776467c7828d271a7a5a8490a522392be14dc64f4b6fa3a23f645b7521996ae30128e8cac5235f291c2bc8aaaa353403c7278959233f18cc39d9644a2a3004400a8038a27f07840c681910ab9403e041900ea0ff403c693495fa27e0a743e88fd9299e46544af907ea0fb1b5c8cb495f92be0c1483e51478a6e545c9618fd4a27f257c182829d0fa21f5429b8045275256ac90d85af0bca0b0ca1f805ca1fb006400d82ef1aad257e14e87d112be43f47ec94a4a1fb3f64a67907f21ef1b8c83e507f97960eac83f83e112c24f5a83fca732b7629c2839c0cd0abd3f6629b918901b20dbc953836f160203743bc495f853a1f5429b87d10f7e41cc4af89d315ed257e69a8fd912be429c4af83ab20fe29144b08a36a0ff41fc86dc57914d53f6691486fb1582290c5538fd914e1257e5528a6f15063e3c5208cb50756257c44150a794fe15e451c507fa54a488a83ec53724e141ce14e87d127513fae5468a7907c2166a7eccec1244535ee98f85791a7134be9f386fb19b51dd689782ae8b372a345648a791496298cb858aae8657336c6c8896312ce21e43fd9073055d0a762cd829d063a47d41958dcb08060174693432b8a6e166c14e8cd923ea3b346dc832b0f961f2402e86350e4649ec8ec8d3d12b21e0436889ab1de65a82195ccd923ea34bc182877506561daa697c40b07be18cc31587c524f6476469c8959229e3f64165843191fe229214ec59b1af6372c6978e4f1fd60a7402e84311a4e47644ac89a31de63c1214ecfeb0b3635ec697907d0f8e1cec14e507d8c660a727f5c537193e35ee6dc859b20fa35ec6dc94cf232a0f7c7798777246a0d049eb95c50df63faa6bdcdb90b3635ec83ec7cb0f92017431a873d23b234f4adf927a9af714dc2cd8e4b1b721dcc18286350f8a10344e9855b0aba38c49f94cdba386021c528459b8a6e166c31987cb0f8e14342db94eb0b3618cc6db85370f8e14342d785b7027e16e43e583df21ee0c14a4d8a8915c2297c66d8c548b37166c3a392250f8d30561918c15265d166e6bd859a9cb314dc99c4d8da7862a1a6bdc5370bba4e3c3158d690b5d166e29b8d7b0f9210142048db92846)) (q (ReplayFast.packedGroup 6 0x463c2478123025e119423d801b096e520c124897d067a1c8c69793c112a658f49d2891f24411ff65428ad3076255622f6c0ff233e383c7c58b6e897703fc83f85e5010a393c16183050bda006425d45ed81fe02140408e4f1cb20c1429b855f091e03342f6847a8f9b0204727816a897711ec24743039e160c0c2c84485a8562bd453043038bca03fc29b855f019a1214177c73d13a50abe030805f13ce1c8425b955681ff14dc07f85dd0c562f548108d4d0b5e1c641578d6901ba020c28f85090cd6125c0c281df02564142157d38f01fd099628f85090cd604ac24840ff85de099407f84bb0606117c22d82af0a6e1f34a9693572be648b2181c53719b200f422f845b055e36642288537060617a43fe900f1ad11ff629b85b70ffa059447cce4b00f51ff629b85b7201e3ed2181d53929161032157d5cf0a6e179c2d885af06060aba3e6c03d1ac112ee19582ef807a2b7c177845f088a099407f803d0a6e12ec3e685b90ffa4ebc57988f91ac23cdc9ab952d245923e6a119429129a1dbc9fc8ae1292e5724a5a47fd8f9a17a425d82ef08b6114413280ff007a14dc6cc87fd1ac21cfc660923b230e522c0b28c731ecd1ff607f803d0976366417787cd0bd2099422d85370ffa1cfc660948b22291ff601e82ef08be12ec13280ff1b321c6406e85371fd610343e747cd84ca12eca1182ef08be4fe4222803d15c21f345799387282e24946208577076229fa3e6c53701fe16bc1778d690976117c38c80dd107912ee17782650963573c7a243318dbe5702177cf0b04ca03fc29b82ef060a0cc490d85a5091e142421e923a866303fc29b85b72cf614dc13280ff0b6e00f41778f0b0bce48b480493570f990bbe07f8537066216dc01e8f0b0bce179425882ef11f23582258c01b09765acc28493c885df03fc29b83310b6e486c1328f0b0bca17a4b0e84b108ea1dac177855f1ca24ce4911812f12bd0cc629b967b1e1603fc13285e7007a402488a429da6ae06f43e7426581fe0a74198946504ca117c16f92c30bca0f1c3fe8c59163a4b345b74331807a2b7c14e80ff0662114422d8d130e323134961855921ee43d40b4821b1c69313622d917705be14dca3795ef189a09a410d93a29a270a7401e85370bce53da62cc4052c513136b3f9138866300f4484829d81fe0cc422f85370abe0a7458e8169019a16dc90d85091ae52f3e5e7876e96df0054621429d81fe0cc422f8f0b007a179c14e8d6123ca445258ec45f0a6e281c58e429d88be1b7c14e4331807a0cc456f47fd880e059c838433184ca179c07f803d0662100c88a4331807a03fc13285e706621c6406e87fd15e64ebc22293f929c24f023fec03d0a6e348c6b0952d0e7e16dc8d287fc866300f41988d7c8b2300f46be433184ca179c07f803d0a6e157c19885911ac22dbc3a347cd8fbe1f325b7c5110a0e4f322c8c0ff04ca0cc42f3803d080a16446b082e5057656622c8c2650b72179c01e8af327f22b849de89630f1e56b42c843318bce179401e8d610e7e0b0c19887df1b951b0e5318dab14f10cc66918b2300264544248426581fe14dc7858a0728dd03fe01e8adf01fe117c01e890904ca00f419885e70b7203fc29b92710d8e52dc3b7835d1881121631a863316de004c621426586624b0c07f845f0c6a18cc29b8485292610141328c4d26711216198848508064852242c33101fe18d4319949308be14dc2af859d0c6a00f420286c324e23b6c2428d131b190cc680d80ff807a03fc56f42afabfe36ec38e8d4f27cd03fe31a8633254e00f407f87bf055e1f1429b874115e60cc479084511e9237142da85b918b2508ca14894d0ede0d046be92ab05c60b8471a4dc59b8a392c03e4f2186560cc262cc2df28b50cc601e80ff0e822bcc9d782b70f7e0abc9fc87c50e460cc42dc8c59088a1144361942328351b0e2cf92c31e5a1b0a62cc5b915e64ebc15793f918b23104790942328d531662ce859f258616e429b8c4d242a3cb41ce8af500fa0e8c3b78443129a254c2328be5123e1e643558ada866300f407f874115e64ebc3df82af1e161114ad293f929710abe2f387a30f4e4ea414c871c81ff18d431992a701fe00f419885e70b3e16e429b82af2846316417180d3016e4fdc08492ab068250a49704c598662179c157942301fe00f49fc8719258616e462c84512b9e037403e82e10436325c18b8af3068251ac3b74c5981fe0cae01e890881ff0cc42f386330b3e16e431a803d0a6e0cac00b801900221b0c6be80cd27e603fc62c432b8c6a18cc19583310bce00f4157940aa8374e948cb913ea81716e49f993f7881254ba9f9d423274a2bd45898ae0855f00f420282af0f914f9eaff906f257134366868adaa7af11d422153cd8dca123a9e1d2cb1af91dee53894690ef54e7e36a8a5a86630cc431a8633254e4e7c202803d2a5d4e7e9cf93b18f524bc41e69582a73f1c6431a8633273e4ea425d92f123364b3403e53a988b63c9a9cfc4511e4d4e167c58f4c9a1b29745438d0d159939ce7b18085096a39ca7abc2211ead4e0603c8d510df216e437791b70b6212bca8c53338bce1c4cad7532d86d20ce298bc21d0d394b8e5f680650f520a5434e4b8b871e2e2c3d452d586b202ba966c2eb002609bc9df83988657004c19550539b76414a666c29919994b1e84087a6a54f) (q (ReplayFast.packedGroup 6 0x35066e08a84999b0d2c74946b594ce453452845eba97656c2090c03d055e000424487d1197a1f2c61587351ae606f42f586dd1c2a35040908535176d17ae6b986b5007a0abc0008489197a1cd43e88c2b0f96363429e8ccd0bd64ff416192a29b1b122415787d10f9635cc0de86b5007a000465e8735291616dc90d92a29ae700f41578001091232f439a87d11856277ca4946b5807a0abc0008489197a1f4435a8772999b1e8c3d38ccd27c9358644794429a9f50d45614d4d9d0636bc8b54b378e522cda697c201048d345690e93c49a271cd492f4ce7a6aa1cd42058ce69a1b50dcb494cc3863a100c02e95b91a4d3306205933b002233fa64bc35914bd31662058b2a989b336434f821f28592dbe873924c96db0a2c13c4b37847626fa595c2dd02024cb2592c57313b12c76a348a7095eb082405c8d6493bf021401e82af0002122493280811c25274e54c8a69152e1b2ca3b495f95060f8453749398d9e2b0a492c3a7101118ce36e8a2e8913122431986351a7200f431986352ad254323e6c729137d122601e84bb1c9e1cf415780010f9a442c3e88489124a4f4478786e111661bc437c91c312ce1fec43f8571012629aa492c03d00021cf412290b091f30eac9064833806620ca43fca6f05a20f84218c4310125122625d82af007a00043e6910b0fa21cf47278a7d153e21fc12284890d7e294c36e835513f62a5a43fc03d055e000425d87cd2216393c53e87d1153e0eac39e8a6904ee0b443fec43113811f3601e80010c6a18cc70945918e165524b8b44bbad9600f454d448986d60b74985437399862a0a181cb2b00850bbe1d18a22855f00f4576416b8f4e414c3d14165810202145de935482472f6c37b410995e21dba07fc409047e0b9c19f40fda062280201ec0fd0c562f5401e80a720a100f607f853701fa18ac2ee85af095e00f48108d4d17aa46dc5928123271e157422288f9021228acb428f4d00264f6c01f95fb0daa3eb4201954116da5ab2091c0ff01fa18ac5ea90211a9a14dc2ee8b25236e042401e8123088a059403d81b30cd6122407e862b0a6e17745ea81b3007a06ec2ae8fd31f860dcc09d416592b228ac7a68013007e3eb469e969f2a81048e9c780fc8213020439e82af0f9903f607f803d0a6e048c22f845b02d6042417782e3060612ec2c887fd10fe059407e8d7c90ff0044711873b1ce64b0a3fec12308b605ac17780ff02120c0c01e873d1ac1164643f87208607005c29b85e72a960c0a177c12302d6114429b88f9024605ac08482ef007a03fc22885912ab63d32177c0ff08a2116c177859108be14dc0408e4f0e7a01f4a9282e10e420a6414b921d063215642d842ef807a14dc2f395ff20de46245938b3701b60b847e98375062904260b5812308b603fc01e85370c6618d417782e301a6004439e830327ee1ff49658109016e16ac0af80651d2221fe14c82971a291ff6961859d06563a42181c0d30bce57fc83792cb03c624e459342ef8c6a18cc0918451007a0bbcaad8d8e85df03fc091845108b605ac17786350c66117c01e85370e7a01f4a9282e11fa61c8414c829725ca45ca177c5370bce57fc7258b3682d705ac79b89d3007a048c3fe8925088a117c17780ff02d612ec43f8af30a6e257c39d801102ca16c42dc93c1129a306c5f283031a19274e07f873d12bf0bbc01e87fd1ac112ee72784ba924b03fc29b907f26aa1cd4592940318522ef423f86c48ffb00f46be80ff0c6605ac31a80110e7a274c96542ef807a05ac2f393c282d703fc177859102d51dd67d78ad28b2314dc8cf892482d700f46be853701fe048c228859100f63f4c0b58f8b05de1dd401e87fc90ff2b4457286fb16dd1ff622f8af308b6111429b967300ca34bc9e0894d18362f94686887f0e461ff405c8f970b720c0e18186750d1e50dc71794ec8ffb4f044a68c1d1b22257c3fe8a5a92bf4f044a9891f129a306c57a8d910cea575434780c1286e0ec4a76487f9ec61be49628a5b150a4e0456945918b22048c22d967300ca00f422f816b05de1dd45798451088a03fc29b887f060a41dc01c80131fa634bcaa693c10df2253460d8be51a1a4b149d2487f9c9e383c893416b807a048c177877508a203fc29b85e70b6205ac0b3815b00f62c9c7e987a91b220e8c7ea85370bce16c422f8af31f2e277c05c942b018255b20b5c53705de179c2d8812308b603fc0b5805f2ce6451a3bdc77b14b505ae032933302d51dd622880ff0a6e41fc9aa8735164a500c5de847f10fd0bbe01e812301fe11442c8877521aa18d431982ef00251dd601e80ff0246111422f84510eea257c58e8af30c6a18cc22d85372ce63e5c03280b9189a41dc01c80131fa634bcaa693c115ea1be44a68c1b17ca34349628a5b150a025c5694c4d824600f407f845f08a21dd43724b6f94c22a2c5688ae515b254ec5a64b1d8c66393c7078e351b1d257e01e81231afa179c07f84510eea18d43199673164e1e8c06e87bf20ee549401c47758c6a18cc39a887f0eea27ac23f8c96865714d495c41238656048a2f6c6fb0cea46843c745e595a630fc56d4123807a14dc09190731af912ee8cf8f8b0021048e29b812326710c0e5428e2f15a5048e1818f0b097603fc83f85e70bca4b0c01e85370abe17b418292710246249604184b52459048e57983050586) (ReplayFast.packedGroup 6 0xa426ccc57313fd345629485271545344e50996c919cf15c44ffcd451561042e00c810a86bf0d7c16789fe999b1b7c34d4cc38f46137c3394ca78a0e144c338492b8a7214ec495413d81b60dbc960813c97070d2c11a8b831a0531662948abe989b1f5c3d287a3171717d483749df8af229324e9c2df062a45e406d829700c924e61dd8f6b08391eae1f690cd2232259a337c2030ed2104435f87390dce3f2c009462b9516025c530459b8f7e1f040e344bba06a1a84110821f2502135c0324489a35a18ec0c98bec83e35afc991419f95c201d429b85e70b5e36dc64d803d0fba179c01e938f1e8a35a426a84512b9e061c0538083010a4bc42cd8b8b239d04760d0819f064501d656f8075023a2b840f886cf09124084aee4489807a1f7449c9359276d07c63048489289e396a03acadf023a2b843048075159e10c472d896f1826274c585857325b901d601e80750bc22bcc3048f27088a07c203ac075293a2bcc30484891cb625bc609947680eb00f43ee85e700ea542a244c03d15c510c601e93e8823b2b7c9e9811d2a162b8208ec11d15c2177403a862d0c52177429b803d266e3d249ad90512336114422d8f5925e21d0c3d4828f052e0e6494a94e8863f51dc5e2928883e32b8c53a8acf07da2b7ca819477129a252c4ab8c1b17861fec63891ab24110476570803d0fba179c03ad2c71e4d017637086c0807b00f403a963700b900f608e81f1007a01d402e80012d8e0794315866f0faa1f1c39186c70dba4fe41fa41f180ba01d401e800103ca5b1c544411d80ea0174315803d00020794b63866f15c1017603a862b007a12ec02e811d0106021439d84892af61f3cacd840d063e0c140f88a61189a5ac218fc4bb00ba04742448a8b00ea1cecabd8ae50c56021468a89670ff61f3c041840d07be329cb5a94c51daa3664530411d80ba047403a862b0976361c3e387cb0e7a3d34203840b0f564e4c572411d80ba01d43e9811d007a12ec315831f2d0e21fc47f87c11e9a07c45308b2b245d0c7e03a805d0fa60474572831f27250e060c996aa863f017403a87d3023a2a2c5728a7709760b441f087350861047602e84bb1c9e4e1202ec4bb00ea18ac02e92110976017408e414b84421a7208ec11d13be330c03a862b1b0e0c1401e831f23ea052ca6487cb2a1a004c69e8381058e0b2c660834118b1277e6d8811d80ea18acabd85e124e6277c39a87cb07be04743d5927b12b234f495f83a51f2a255a3d5c0750bc255ecb4d93e4823b59a494e87aa80bb12ec08e8ce700ba3334689894d17ca34568e186f91c39344e3678d46999b12ec08e8489007a532202ec4bb023a01d43e9803d2bba0214244808300ea18ac39d805d081a4bdc6534cc3807a503a626c48900ea18ac39d805d2906521c25a808319b23874b5a8c4d0a7e1a64a628d14891312d439d80750c562e3ca1694e30b6e586cb2c411d80ea18ac25d811d11fe1f4c244887f060a00f4a648ce71a26383c1c082cb06c63166586894d17ca470c37c86fb0ae64c7c52a8cc3154d0e0670780750c5623fc1c0835906ca15cc98f8a5518b228f21c0c6cf1c1e0eac3c080750c5623fc2c38b0d129a255c5f28c1d111e1fec8e18e83233a5c6437c86fb199a066c2b98999154e353441a88631986295406082f9017e0e040aa8e189c1f01d431588ff007a54342058e0f06b20d945298b2b1475383e01e8a0d132a01d43208587161a25345f28c1d17e6470c74184d10df21bec47b8a971be6330c5294d1380ea18ac43f803d2bb9339e01e80750fa6503a661ccd90a7a14fcb5c869c91ff1cf4b57487fa6aa1024673448980ea18ac7278cc2823b12ec08e80750fa636c401e831fa81e244c43f834f1b5e255c3fd8e8b2b3a21fa08ec03d122600f403a84bb0fa636c4a07803d023a0b44a64411d869e01d4315935507be1cd408e85731332284453f88ff215a220c363831f1d2504761a780750c564d541ef8735007a29f424488ff1a26220c08e4db1807a393c7c59378833b06740b98db09b97145c3ac4dc588061f2a6d7c5731ee9366604180750c56403c66c82dd1e6e50b410f912b1a29364e38090fa9b1f03dc1934cdba0b61d62666c573263d2fc61188db108452efe18f832093bf01d4315957b057a1f2a469c7410f8d21fe4ca8a0d14fa29a457d90ac8d6b0eac52846358d562efca3b44bb95be2aac01e940889132654157ca0d14fa29a454b86d52159052e31a8d9280eb00f424489df055e000425d873517e23ba40a58ce700e9052e01e8477000101d61578bf1007a01d4090cc35272901d61578bf1007a000436e84bb0e6a079424493550d7e277c12381fb0d3e1de41a0844504021bc481a86f900ea1dac97d85a10a4a10340db909d04560f7c09083d7033202e446986b5199a400cac3887f012e052a666c55114fa1e046b948d387be29e4531921312b51ad64698d8b165e258c8e186b497e300f415781e513be122400084bb26aa1cd40908ca7081a4274a4183df0dc21afc1158bf127ca16c4b3b84af0ed214fc10081fb0de21be4390805f053256c40f28d91000246a466d95872be223fc4418ccc99b746a46bc83411b1e258c66d4d8f90f233ec35a8ccd1c752fc69158bf11aea1bc2653d35519ce102c25a8e1b2d32329a6c6d39712c535ce54f8a7d14d20eac0498dd30f29))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x34444828d3d0cea04ec8ec93992d4200f450b877f03c234e47198de920fa25948578a0a83c307848a786410276476409c800d1de6005400980111a224e6401e8a170efe2414b508e43263e34f433a83411886228448592d122b208d407789190e461c9c3e483df064e220c4438be51ace336a485c015002600441b8890b063a349a0f0c139001a3bcc09d91d91a2234f400a801300222414766836f22b2268c4ac413b801a23d40098015002200fc01c8e430276078447e91ad179a3b7c978906f0aa60f520f0c13b001a344469e80150026004409c8ef3120a19d498f8c431a7218e42bc8cbd229e1c8c766836f22b2256410a8b82827723d40068e251a2234f409c80150026004477989050ee64c7c993863f0e4a04ec69c8579229e3b34a90413b8be219b4a7f8563025a3b7a09cc0150026004400688f5130624147218a2b027225045d08cff067a25644cd83df22d6476209cc015002600440068983120a35e469e834b046a04e48a7813b2b964c9a09dc00d172a35ea09cc8f5001a005400980110072390c09d81390392063406c81e112b22e541649327219e0fb467d88a7084523d60068013002a004401c8e4312864c7c2b885751a72453c47a813b17be072496891d522b200041b38a17264e0d2c30d878307da30b463848f58026004400a800d12864c7c2ba914f18860d041b6836f22b2256416488f50dc61b844828d3d042a08d433a825510b6306c60e8cf491eb003400980150022250c98f8575229e0db48ac836f12b20b241a08039007e15c469c91bb242a000469e8a17046a44c499386638faa3bca006c8f50ed2004c00880151e9a310c01c8e43263e38d42b9857b1286453c29b8a170aa60034993861b22221e0c3d9896f18261dbc1a09377027203644ac455381ae077409a400d9e9a004c008801511ea38d498f8573128615ec8a78039007e23f43b48c431c8601942a98491179a476400686630269003600a8013002202e406c895926ee00340574bcda35a17c414c863a8aa7004c0088015007e00e47218a2b088a117c2a98557120a04e41a08b0b129a524c60d8fad2a822c9c31d48fd8a42394a47acf4d1b92004c0088015263e38d42b9857b1286453c47e88f512b123f600a80130022462499880d90b7217c450b855f23b21dfc22f8b13120923d673091591e9a4c7c2bd914f002600540088573128638d46e48c430072390c164876f129a255c5f287fb179a241447e8135039224fc8ec932f16420fb43bf9327007a23d249fc5f10ab923f605c80d7018202bc1d183a5127e23f44cd85f1235a1ea420a8b271bfa0e62730cf4d263e15ec8a78013002a00442b989431c6a3724621803f007239841b489590ede25344a98c1b17ca359c5e68905042a449c24a8497088a145c7d787571a7a1c8c8aa51278026004400a89051e9a449c391934b218a5a848ec4bcd802a004c0088bcd15ee40848ec85b921c6285a893c0130022005401f8a2b284939867a6931f0af6453c00980150022372462180391c8628ac09d833d03920f7c3b789570ff6108a6e4c013002a004401c8e4306820d641b28959229e04e498f80d928b1310e62186d11a79310e3638015002239825e6c45f007e01ec03f807d0072310c81085f1142e12542488563263e1b1c36f8517091234f499387830c361c945e64c4380fe01ec03e8c4300c2018c6e486e3224d310e22f8c42a45b17c457b522b80be09b494f52238e1e496a2cec55b0b3a110a90ec723045642c2302c1970c09378e2f78de29b2f365c54682d114f12cfe1aa821507da31c41648d0112de4ab41168b5710f221b41db83b9202a0bf433b8b3e9d174a9474552159dd24a3c36052138d32011424c520d8cd219c4904c19103bd2fa65f4876e93ef14d40cb86a109c210e44fb8064a39f14e422c8561235314d435051a5942a00f451851a189ea12828c3c77f230d467e309860b230f29ec01e8a6ca2ff29cc53d87250c1e1e0c3d9516b8df64a2a86dd0db146d454602f860293d71edc3d98e5f29220f7c39182df1b8e355c5ba89eaa28f15e452349258752249289ccae90c1e2af288eca6f148232d4541493d954a2abc2df8aa2814b272c052893c9f033e0488cc03d1a29445637c8deea1f7171455c50d5a2fe29e284ec39f073206f43414dd187be0e647be4d159ba23454548507f8e463f527becf7d24aa54a283bce9329620c9a839c5c51535414e1f68a6c9ba334546e850479c7a0192709ce13155d40c692a8e92a0370eac3ca5013a5062ba4b7487b2a01f41c490b839aa01317c49634c0398e20fb4601896ea00729bc3078a6c9fd7507420a4fd59a7e54a43da4fb594b229bc1f68cae9f2b03747934f8b8f062ae27bac2eb2239333e4cf8ccf2c3525fe37e897e9ed71e9c3898da683c706d40f14f67844201927b1c45f0ac602e434f8f5984120c02796c2150dae1bec8234f21821a5b7a785c4950932140c64c82c29db72b0c5598f9b1a762b2a748ca97156a16ec5604e73a43e2af456485bb153d396e3eb8e598f4a1e8c1e68da69ca33074464854b06020b3c3f183b9100d393e1dd90128a8314d42a04e3ba11a03643cf8e23a0de387622d85629c2b1d4c6998d3e9c2729ac9a08a7e9c1f070c31c4dc980ca2fb46e44db78ed2110a31ec4730c7318e401e863c9b6313942ff4291807a) (ReplayFast.packedGroup 6 0x1b3433a8c1b183a2e4434790d105fa133c224875f0eca3942993c7d71d99455600b8cc522aa14443a453238fae1e8a0dac1b7036a0cfa776ceed0f1d4c7e36487272c021d427a8c6811ea213c436b8758920b229c4b191bf233a241206fc08301bd4c6652b8a65149e2954529861b0b8a493a440c3451101111e3f28447101122061648b9111022de2841c2df073d3a4e16890831d254b965f28e2aa5bb1bc428686f4a5a31bc437b84d9097119963328c70a59b07140064c31980a30c496551c987764722860c3ff21814b2e36b8254a583020ca444e9b949a3a6c56552bba2be2e2c50542f785ee154295cc39f073206f420a52ab8e4a43e2953c4d724dd4a96613876aa53b36ec3d252959e6a2aca947c407080a00328f4c5e900013dfe8f4855d1efe4a2e068807a868f0b241a34b59a36e2d6403d528585660922809d01315b549ce56e8a7b1b362a3a932c2dd15de0c544e5821b07b5496e16e836b005e02040e082491b052f5e29e8bd6a49b09d4b16523b8b7e3bb46f44f258cf63c92908c47508a2123a8b7d16f15c90afe006824117b61ce415f5209848239e435f51d98dbe47628f4d28d263147669178b03268d46ee34e869b0442118403251b581b617cc2ae4b038a7614e403d821f1605466e6d3866922be1e8c26f871c8a47148c32c849097132e24006516b949a5b0c5254225852e08925cdc7691735458e36a8ab4a02f13649379016a2b30a5c390514f8f1e2ba2894c60f1529449e8ab89a4a2231cdc874c7390019437e2e28aa2a15f1afc2088748a0cf14fc29e807aa0771da42ad50178dce1af27f1d031200e470a7f0c15b0b6937fe6ff800c9edf2a742e28aba8e0b1df45f286d9162a2024382878f099313243ac4f6b807a2a8a7b4ca8714e632d45224f4d95ca1fb45734efb8dae290a73fc6d71581398636b8ab49c871b5c5694e358daa2a5a719ccfd135d379e90486689b93036449f4d7b8a5248da6b7d2c323113586457895c9a7b4b0cb354d3b806600d48fd89cc9a731ecc15487b69a4f00343179210907f08542f8893f0ab602e4222883e99ff39645f685f7079e1e9a67aca7b21f229aa671ca7b21aa3df477d8fd49887186c4f54c2d8dc6260c22f8ef322d212643308ce30ac52ede38587a30d3613845db4bdf8f922b9a515c40b0019282e3d385f71c05274ea1f87c90a261f2a4e7cda90aaa4bb206fc085082901fe39287ba80fb037c03f87d700fa2dd49ca49a786d60c524d1cda90ab925ee4ef8aca92b3037c00c801700fe1f44156853713362d648cd934f12f63d2222bd1471589037e03f80df0fae01f49ca40df81be314422b8bed01b635942f5c6990ac5115e22b80df18a20b7c1e585eb12b2019438e80db2509256603f807d09c6137c79380452ac225624a1c0db164d17ae03f80df18a21f443eb82df079637741cf81bd0bd60c544e9915309c63c9a2f5c2df073e06f41b591690ee2427420a936b010a45d435f918e8b53156c2ae84e30e85115e06f8c5105be017c1478d530b51037e03f87d100fa0b7c1e5879b133643a406f8da9051635bc18c40df8bd607f4145807b01be065422b83150ee246d434d40df81be019418a89a709c21dc434d407f87961e9c4a1807f007a266e2f382ac92870f2c3d287a709ca250416f801708ae380c0329067014e4aea22bc05f1edd01fe1e587a50f4e13944a082df21d20a3c6d480650bd606540fe89a680fb0b7c1e5836f22c60c4c18a81e501aa032c2d4828b00ca01f43d284e50f4d01f616f83cb06de0c5406a916303ca032c2d4831303fa0a2c3e8845700fa020413c8b2700f6019404184ad0dde1d2c02a889880fb0b7c0b6941d082a34aa03dc07f00fa01ec00645a985be0f2c4a144578fa21f5c1e5836f22c63c1c16f83cb06de0c5406a831322c60794065899b0fae1f4474a85a908ae22624cdc2df079637741cf840102d9115e16f83cb06de0c5406580d522c607941898b29043e08845f68cff18a2115c26b869b0dba00bc080816d1a5644a41ef90df0ddd16a61b783cb22c61f5cb6b87d706de0f2c8b181e50fa20b7c18983151d2a03544cd8f690b5216e46288b27158916a60f28ab312da22c468a85a893370dbc1e5916303ca1f5c68a87d11d2a268c93c87831335268e16f83cb06de0c5406a916303ca16e46288b2715720dbc1e5916305be0f2c1b7831501aa268c2dc85bb18a22c9c54d49a38f06183c16f83cb06de0c4c4d189cf135e0f7c44c8ddc939f1e0c30791d51a762aa24d1c1e51a2a266e4b688b105be0f2c1b783130b53164c09f85a892b30b7c1e58313062a273c44c80db128739fc6ee494185be0f2c3d287a7174a2fb438b818b2976087c6f3490b8df637a2482cd93101123d63b182cd059e1fa479188170e621ab2450c7d30c762e2c3d2487d8e163f820d5c94b165e08d41a98953123e1b4c3568763064a0c840d5867b0d62408c42f80ef01ea421c3f1903b27dd136e26d8e58903f0d6489048198e22564a26dcb551ed5078611a87b516e204ee4b7876323d104e63c3814f039a0f9430e80ed1ac2207a05dc2cb0a5e054407480bb1d5a206443e403f8592210c4ae8ca280730fb41a182c91c9d0046b3c8064801b23d40068013002a004401f8039027204ec3b8849509b643bc22f87d51fc6405a09dc00d1886005400980111de6)) (q (ReplayFast.packedGroup 6 0x19be10f82e10ed61b749049373020e53340ec81c682b71c3ca6281f9206a1c343a1815b20a2000436e866f0ed616b4935873725f61042070c70f298a40d4070853700021b749b985b3096a1b9c4a78ee920aa07ec009869f03b2430a9b9c62d0c52169c935c00d17b60eba070c70f298a40d42da957324d61b9c0069055000259440709050a0ab090492f40e18e1e531457b80e096cf1c6c53241f983f22d9c0f241f983f240d40b0803d0e1e5364a62862d0c5200341399419096e0bb49b9905515ce2ac42b99051154141560fc94d90c5a18a481a81610e1e53140069419096e0bb413993730e16182482a8ae5155e15cc8288a9ea83350b4a0c85b4a9b32d9c576542d9cc64c945c750558df212dc37582ed07420e7c1ef96c496cf40d40b0870f0a6e4b0c2da84b70dd60bb41cf937317ed07e681a8161007a1c3ca8b81f915da40d40b08b67249a065c01e870b0e1e545c0fc87d920a92d9e81a816117ae0bb4387870b16b250b403d8535032a14fc5b3542d96b250b425a85b7031605a403284a500f50bb617582ec9eb30e8c7ac54cd801a1cdc64654c38e2a11842fc84e68bd3035c2f4855ca97b14e42fc8da90e26548c13592dd097152ee09e8064a97314e403d54b781b22bba7facff512dd52d61648675068a1b347944d37869634da89bd137229952c63fc84030faa1f2c3e486310c5e44ea34bc697000152a667e8b78a94b0004793949308b64bc2645c3551e2e322c852549d9c060f345aa8da90f45380e3d385fb1c05526e3c18664a92f356422f879b1dba2fb2a4ac3d31c91524e15685e71e8a035cb25546f8592085442196609ef70b2410a8f7a97131cd488596c71b0e513ca018405171218e42858b8ea82b0eec1648c329a6f0eec1648d36986730cc17c4e0da2420eec70653cf8efe02260448ca2a76307145de535b86da35e285dc0d921754bae22d91769f473e8c348519f87da2992258ca6f233e29aa156c2ad096217849ee42ad8962000401e82ad25d64d6c3eb8ba718d205aa9add2eb0962000401e82ad23aa4f3a975c4b1272a0004798c7d71a2112c62588f2692b3064c14a831107a912c625885e70a6e25642ad8f4501ae5254567844529261f5c562803d15c6266c55586131e624ebc8268ad712de1b245ab868b0df24ec2798c5e70a6e25642ad8f45019a524c3eb803d140e01eca378d7f086e5054aa3910c92b325642f3966493374bac01e9391280e266c03e81e50a6e156c7a2844526b602e40b0949514be1d7c3ad8acf042a1b5c34783551e6152562308bed25e5524e71281e4a5d7521c73487d11a224baa469c7cb1856234ca44c407001939a67348ae0a5d7521cb1c948715ae4fdc3e880ad14ea01f452f8acf22c308d436883430ebe08545c282550e4621643e48b2f07be2de238bd2eb1b521c5c8b040ad85ca100c6e287c90a264d5c3a392b5056e3e141d083cf015a05b2a43cf8b15c5521615c824ca90709d43b482070d2a4b725bdc72516f507863528a651ee20fb40f047ab86aa1eaaa3ec2c907da4ab2a3ac35516420eec7968962a8db56a456d4de7994e141c6f3546b914a3b5a35ac6b51a62296a093c127149951a638183bd213551961b083551469518e51a8a4d28bb432c51c545b947e51662bf8a92a8af1cec39e800ca89f442c39a8d87038a18e44e98e750a1e331aa25c8610ecd33069f08cc09d270f8474954458a864e52894d129152550f655b8529153150d655a8529152d50ae535852f14d950a6558852f157d509ea878aa0a84b4ebc9fb88c8a847299456a8a8f15ba3ac47635421954e29fc52a8ec71551507e54b8a7d15323b1c529541b8a5e2ae2a05c3e7150150264d78a54816f02dc03d54038f9207143e3420583162eec1cd820504f1040e54782cb14c900ee081803aa7ef2a243c38ab898b3316455053f394ea2b146418ab8a7df2aa430d8ab6905320a455a49c3949e270c53853e78c36399281cc4eb20714f9608681d6a7b751ec915850d22894f363918b469b631e9c6d887a4a53b0f4c94e53c9a2be282c29a8c4c9d4329547508613007a29929b5d36b20094f165658d3f15054f0e8b3858ea7835bc441e9144a77b309c72553b78c362ae29d4c7d7189a4e1c1e98bec9d9f1e8c76787a4a74b0b84171807aa7334e641e883d317da4e5a9d1c04109214e663e99386928303544a053979b4e18ea4a0c369062917fe01e87d30bfd12ee4a0870b22be2e94005819709754e1e3d287a70e2e369a067c0cf00f54d3e317934ea70b309c503538186de01529bcc7d10f961f249ab93778a2618e27b3cf6706254c161b79304a00b1c2c5d287a3032e40140324fdf9fbe079425c850d2bd14dae38887a31702138443e535980361104940534f8c620032753cea7283a0814176c2ed00f54cee0e1800c9ba7374c212471ba4e22a3c29b8eb105960bc438d8ae907624ce437c845f0d3e082499d896310f231fc17c533b8f222ba299cc69b0d3a5bc44b5892ba28a1434378471b8e165c5c34d96f112d64514286871a91af0bc456a90d10a6e24ac998933311ae2ba2999c2f121a214dc4959331157e0d043bf932ca66309d434d92dd228a45ea996c3bb0df240d458f89670ff610741ef8ddf0312398a868ca070ed63c74176845900f502ce0598f1c9ca3006c00b96570d6e1a72267c355042a) (ReplayFast.packedGroup 6 0x1ea071c2e900f502c6058807a8133026403d40198032038a0b7c01902dd05b600c816c802f005c0b64105802e0412083c017020d47a61b08254a32b28ec51f90ff1495379e3e98de721c9463e76a8a3898131c2c557865515ca30242bd8a4a98131c2c32a8ae518124eea89cc085010218e447f4c098e1619545729035281e17ce06b85f31811022655f8a7b154217141648343011141b630d8a6ca0272a7c3bf8a929db344e48094e1585da1daa5b3c8d716cd195632a8eb5024119be52b90cb150114163d98e6528a9048682a870b003a141437c812115b62af4b7486d10ea624c45e190f9155d048682a801d02421be43378a5714ba3dc452992611db22592337d0550caa141400e870b0df2286c3718e1520da50f455b866f148a4984061835b12c6362c43c8551088a1a7c10491c8a0db007438586f90da21c9494189aa9c2b4154385801d0a0a4a0c37c8e151531415632a85050242299438dc70b15d21b8c644898326661c6a644ca1b2dbd2ddeb6d8ab68cab14143858121003a40d437c865516ee3224249c49315d132267a19283191238549c44f43a33e293a70ac725274d32264fc89b914622b745328abf14f6316455085c50da20b2480083eb13560fa491b80bf0e4e3d0a5bbc70b0242141481a8655003a4a0c37c8a0f1c2a4c6455f8a7b154217141a589388cab117c4c18ef306e232243ed4505a0aa195437181210ef2198c38594cf232a1be400e85051ce62ddc1a0896319f61d0c6a785712a85363653989c1150d34ee0db81988cab1b8c82a85050cc6048400e903502e21c2c37c8779068241b43b585251b1a39cc7878025231e19540438de914ad195681589651ace258c67d8025077634ec32a8571153229a436882111b9a0b2489190dd1fd919564b387fb12ca359c55484250caa37328c7cab313c23e6c52c8a19158629bc5528ca305921b4449c89ab12c648dc1f583e90e4e33eca334d8d9ce636345598f9b14b22b24a0a8a6e9b1b39cc8c791e91b1948263688aa8a3d33c3c6f4896310f215c45358a2714a9363652b8abd14da3634043518f953e294c5498a6905924f3a836c12105d650bc17650558cc65b5c282ceb50a093fae0ac8e629e6f31d45644eb594363746371845f008a349e84492708a0b198c090801d206a1c34371898308be49c41b88f1d0d3e14e406b81fd0ac614d40c5924d0a0a123c937847b0a221bda5bbce39295a1e52584cb77020d14b606b813482b747d42058d268243056c331812085c717cc7bf41218a5a0b84171807b0ed240d409080db161135ce1f08eb48e872a7c71c8d728bd329ac5578aa920da29fa296c15b0e1a1d0c2f4852d22ee3a3479b8dd1043e40946e3940104993cde39e873b0dd2003420383989d1b1f545ba8407080a349a296c6e30a5937462f593949aab087c1034b758faa1f2c3e4873d269d14b60ad96370bd21d0c0ad870d0a0a2dd4a1f852c96eb1c340ad87430a0a17a40228b751d1a463a5bac5e9008a056c98d918e8a0b0b0c282943f263517ae5ba8d5700f517a61b785e882b7056c16f85eb0e870dac7998bb08bd7056c16f870d1f8a01148bb801d0e1e40d438586f91aaa17ac79b83df1ba234ac139874302b2003487a86990d2a3faa803c61b24fd3fae28f84989e6f4a0c70a8ae915ba29ec5508abf149a2ac407782351c8e171419390070f1d385670a87250f6a25c476ccd671a35385656d8a7315324d9c9f7924e9b9b1b443ac4185830a07647f545eb81b617cc2f590f49aab056c3869177175a3f146aa939516ea52e26aacc9f02b52eb616f8275043e377ca0092b882b7056c3858c2d12131f6c779415b8e16007437c86e302b61de22f4cf330ef1056e941834106d63df4a80857d0bd219bc0ad85c50da224220add26902b5242654087251c2919be9b38a988bd31e3c5d689670ff61c94b708a868afb2b6c76c8cfd28d9007681a8915066615f42f4801d23d258222f4c57d0dba00f43858915220915f6199891515da117c4844333866607e401e89152b1215f429b90350bd200f40fc8915288219bc2c193f081a301ec068855c9a7b3cdc7e9807a8c9303cc53343338e16245401e83330fb62e9a2bec57d06661c2c48a81f9007a192459ac7db1a21192601e93f08afb1db448a8aec866700f4385891503f21c3c1998b350afa4d7ca08853f0df21c9436794ad0f2237344ae8bc30f6619249e243338e1e0ccc59ac53725862bda199c91503f20cca48ad02101c200f4009870b03f21be459a80130e1607e4aee8431281e532437c8914966b2b945738a8b122a2b620afc15f00f52456392924a8cbf13b4358453f966a395c546415b94fa2a84a138a6915322cd416895948027056c29f84b50dce197c009466fa8ba28d2009d0550025197e29f86e702b61c3ca62903503b218b492f81fb0dbe1a7c86186bc8a7f056c38781f90a7e197c37b8d7524bd197e0ad87371c6e004a29fc271075d056e38781f9206a056c29f807b01a2414229fc537096e116469e415b82b6245403d415b81c207e401e853f2ae21daa070c70f298a07e481a870b01c2005c29f815f0b623dfc0008d550ed63444054865f07ae0662070c70f298a038403d853d236e12dca098f7f00021b7445983ae81c307e401e90350e1a056c07082e1043e45cc1b7836b081e19bc00080db20a1))) (q (q (ReplayFast.packedGroup 6 0x2a3c54396d1151a2e14541860f0f06161c3928a850d92264450489d10f4225bc4b6897119ee22c46b38f550ea6568437f875714fe1464327852f224a163c2c984a1118e01440a187f097f3429c5414b8b8af229fa5c2ca870e4a0e0476f8a87264e225a1c0d70d07022a1c53e8b8514ce5b44546932727a12e165438381151e0c74918438180022a0453e8b85151a17142338a87150a19d450489d117162e54541877724525a8c364919712c625944b3844919ee359c3fd875307021ca43938a67069608d465685711a1230f25c5c001150229f45c28a8d0b8a119c5438a850cea28244e8834117162a0c3ea87730d8e48a4b518591232e2a244b1896714a2112c2248b7516ae33ec3fd836706d60f7c5cc8a6721ce43cc16a801e97172e1453e8a85171616445284b8b86de49f25c2ca8514fa00045408a870a523aec4aac7d10cea004c54494271416299c1d1946f14a22e2c8af46a98ec61aa4192491586aa0b241f6823516f22dc4443875b17f11ebe368867522c23dea3d0ce990c1e14122c8ca8d08ce51d22a4c20f0a92152a009c4670026160ea2093f688cf2a3429f803d1c71004e0098591151e1f4ca1387a114ce29442338a8b0f465b1c2c185f5150e1c8c8028b851509119e2c88a8f0fa600f400987af1b4e17d42338a85174a160c14682950e761bd44fb84b888cf1ebc2f88a7d0b222a3c3e987a114a2509c53383430ebe1d6c4c88a0913a21b54585894d12a6255c60d8c1d123e1fec7778a0b0b060e8c39187350e7a1cec6d580c1150e49ec10780bf0d5600b4b8a819b12fe204c23387e28f5f164454780130c75164674c85e100264c8c2c88a8a8027004ca138a8f1d321ebc54587d7264e36e4b8648f394fa15d453f47af8026509c547859181ce5322009c70b150a1be43208a670b222a2c36a834f00261f4c47940139616252c5e189531ace299c54780130f5e1d4a479c6f90e162a143ad859115161e8481b8a508b232c9c3898da70e162a1437c87d714161e841d1818f14a216445ba8f7d217d164620785830f8a19b22c1c03d1c722a340f486f90e161f241ef803d1c722a345428a0b07461e8485f8a5083d3282c9cb828d0de1039e3c287ad280e3a649f5875f0eb614dc2f380e7150607a43d485830b22256449f45838bce1ea41d18537150a1b547a2951d11e612bc1ac858291e702e4a8e80c1095e160eaff8a5083d31be448a8b27150a594436a8a3906ca2c2c4a68c1b0d16111479340e79d324fac3c287ad280e179c320876d0b063d1451c80d7164e4e82009c3ed0026294454193eb1d3217843d69407069e1d7c3ad81e901ce2a120f4c5911f6208241d192ac81cf0fb458589570ff646ac81b401395064fac74c85e10f5a501c1a7875f0eb60c744c88a0913a23df499e92890e461cacb4686f900262c9c54281710daa2c2c664894d1296255c60d8b2f0ff61a2c9b790cf25a611140f495b514fa42a407380f117e1176e40988f30bb505ee9d28318805700f454286c902f600ac5288955151a48a471c8d411b9e24d41d18b57182630145d7820919722a2a4aaca5105ba1b244c889d10fa61f445418a8b175e0d8c9b1895312ae08ac1198d670ff61d4c3ab86ff16de0f7ca33833680572a1436486750d4a0d54919906124522a343e88a8b0dca2ebc4a689531836359c42f891f0d1e1d5c12e802b0d5505ee01e8a810f5a0c745428675132228244e887270e520e045458baf12aa255c3fa87fb18ba0e8c0bd83b9077640dc4bf8a8d0df21d3c40987d30f522a0c2dc86112c1d05ee393872907022a2c5428baf12a6359c4a68be5007a1b2433a899102f619043e98a8d245238e466d417b94a22744504831d0f5a2a2c5d789570ff631741d189550fea25345f283630e4600f4540899115061f7c485947d19921be437e86ff0e9e1ea41e285b902f6439c8768656a8fb0b744e88a09063a1eb45d789570ff631741d182090626519e1b4960498bb0d8c9a98425034231721c0ca890e4600f45408a850faa1f445418a8d121638e44b1947516ae2944602836b041232e41c09438853f359c3fd875903a20a7a73dce7b043e038a5a1c73128cd2cb6a8291f31685085e37f83b7042e40445964db387e236caa36c72d28cf0fbc3da545586b22c2c5f38b20a88300f4a03542f859e02fc17e45498eba1d843b28548a84f1f4ca0cc15b23ea4d3c3e54447967a1a34345820f088d505637f86fd195a439c5a154018dae32b48738b6f102625fc3ac53cf8daa29c29e2d28d0ab54e9e2ae918b01994dce3e887c8a6bf038c3b54bf186962fc27b0d4f12e3d3d2e7b08f4aa26f0d0c89b40ad807a02b260ac2c9182923763d688dca11f1d8c8475333868651f298fc675263d167629e859c923319d448c4f7f81c63dfa49cc355127140c618e9030853b06fc14e5319a74a5b3a171c0e305c53f5e1688fd6a3930d5c8e4501b8f02406a93fcd1115d9492e36497229a0b34141764d5585c23552174c2e92979250616e89409adf14dc6b744898be2122259bc6c9166d358e6b182eca1830b948604cb38e6a1bba29dccb305590ba6b5e906681c714e417440d385ce038a03dc0d300f505760ae807a82af055c03d416382c601ea066c0cd00f5032e065807a82d305a403d40a9815201ea05ac0b500f502ae055807a85d314ec03d40a7814e) (ReplayFast.packedGroup 6 0x470c320802b2dd6432c52a86d7140227243c2895d12ce2f0c44687fb208252b435a83e71b661cac20e842110262c541b0819d108a21941be837f03ae01340fb4ebb85ca35fc86b80e322f609d48959287001a4db46394eb98ea634ce69990f89bf31abc15386aa9b730fc4afa4d6b86d2422a4cbd5eb132d324e2e58df8915b0efc64988ef12ea05f44564d418b2614bc5554d3d8a1e14242d74d37a1fe2ae2647cc8f148d34365558579158934262bd8a46991f15ec5554c4b99fa2f825cac0f3005523ce47981bb002d23ceac581bb02d91cbe625872f2169219e8dc8336903f29440158a8b14ce3644abe45c187da207a2dec62107e21eda17ac67518362f944648c0505ea1e422c8c3bb21fd05163048670805716442e08a8d0b7a119c0a292290f1e258c43c802b11e6299c9ad8a390dc229f45d88a51286e47222e0c02b1e622e520a2c8f314ce164453e8a1b1472219c2e087d70289219e0158c8f151e219c664c7d51a21219e4798a671436219c51c4c8f8f5a119c54688f314ce286c51c802b0dc2164453e85bd13062ec41a08a51295a568c061896316ba362c43c87650aa2317677f91c883e3007469e81f10d392f2e3eb92ba91e723cc370802a91e7164453e923911e6319c52848f391e62a348778b958b223aea479c59114fa23cc9e84867950616442bf8a7c8b2300ac2c886dd172a28e44338a5106ae16f45e58a832c6e43bc5478a8d219a52b44b1887908be3d8c198928c97972e54022802b0b2219045e54bf986e235e22c8ca8510ce29442c88b9500561b848778bf897971b7422f8495093211dc1c04b9580564d6c4338a510b7a299c6c88345172a2a342338d37295a2a1480c8c32972b00ac68887d70fa22a0c5478f7d174e2a145ca86d70a321cac6b58c46974f525c6884b9594ce0fb44338a51068a36444c88a0913a22a14a1b933307460edca498a811d32320c307897112ea34046b387fb04625002479c0130b7a00ac69b87ab150a2a3c3ea8ba690cf00ac8ea886717f217c4479486790ce2e541a08bf9151a30b45e54c01a51a158a171c69d2376088410f82e29797004c3208a3914ce150c2de8a8524521b5cb51896312ca259c5ab8cfb1ace1fec3a9875903a213c45e48bcb203e16f4263907d0ec652ca5e5c4f114ce00ac3528a0913a20fb41f4892e97930fac0e68422972b35e40154b8b86d60b7419b8ba10382499a5c2c36b05ba090c19b8ba10bb7070408245bd8bb616f4433ca03005516f62de8b8b14fd16f65288b8510ce29f476f85bc9717219c53e85bd0bb62a34a56802b14a2004c2dc899114122744a3a8a850dba462cb1b8a8f171651b46d98b95150214dc69e4b958b72172c2e490f90e461cac4a78b150486202413e8f7e971700ac36e886714fa2e1451c83570b7225bc43c8f62970b16f42ed802b0026475c99386dd151a51d454245db8b7a219c53e8a670b821f5c3ea8a8d151e3df42ed8a51007202e48288a8114fe2bae89a89ae8bb700ac4338a7d0b7a17043ea8a8f0fae2a3400986410b7226445048a7f185a2a1482e8a891cbe310c3048a810ba346dc29b90510b9f392c03d45c19a2200aa2deca8315d62a3c2e085db0b7a2a044338a7d0b9e2a346dc85d10f3a524c85345d190ce29f45418aeb151e17042ed85cf151a16f45408537055a1dac26884bf0b722ce43d495ff01a60e8c5288f7d217e2bdc54245c190ce29f42dc81710ba217040be818303022a345408537055a2c9c3b58b39058e034c9d28a671efa29441a18f65083d2bae0158a83007a2a042df8a8d0c8f1f4468845db8f5a2a0c01586e10ee61f6c853802b10ce29f46bc83410f5a47541b68a511b22299c7be8aeb0bb614643958c4712e2359c3ab87550dae1be46ac8a848bb7219c53e8789132228244e885db0846107432383a3076e524c4048e99162a08c468045db914e228c67d8bc3219e320c11885da95d732b44538cfb224629fa4aac1fb0445219e75c802b10ce475491c48f38fae457c544486780561b8454190ef151a29fc009886711e524563118c0091e71714540803d151e29440158a671efa44dc11586bf0e46181a44bc6d102772de43b18d02805723cc01586e3112e0004540813b122a58dc547861b14fd245644b8eba8277225c53e93d10056286c533834b150e08d436886e3002658dc547872518e204ec5bd48f3947223cc44bc02b151220fe32a87a18dc631120adc15b16e90e068ba8c4485df1c94368891480570e043d0802b15060bbc76f87d5150a164441f8c2514a120fe5438a67046a2a141c087a100562a0c1778edf151a2e541a08013132248a4544891916ea1c9c1ef90771106221c5f28d6720b63732177c3810f4200ac5418b9506821f540098a87150a1b3433a83671d9a29446c8943714ce0bbc546883f0a4a2552177d4ad1a6e51bc5e485b90a4a2baa015ca87150a1b341c08b8b147200ac3bb8ecd18d20d045448a6714a250dc686859110b6380c60e82ee80572e2c51c8a87150a1b343d0803d15020e043e8802b151a299c4858bcb046a0d2c4b18c4904b6010464745419c0615048af47a1951e2a1cb688a8d0f422a0453f8a870e4a225c1c08537055a3f4c6dc87d71506179c2a18a85132228244e88f271e8a3364228928b14a250dc066964b005228e41d188a712f1225e44b8a868f43)) (q (ReplayFast.packedGroup 6 0x1a82339c4db14bd006600c938a8ce303cc331c1e5005500661b88d7900310a7e3c181e08033293c52e8371146a0d2c4c18a5b0d9a08d44c489c90eee572c532803d00321f4452b8a5914c6242c61886fb12ca259c1099671053d078652e87ad0da2078232cc3bb15362ae487d865928762b8c82787ec8cb31e247348a9b21f624e41aa83bb157243fc4b387fb084a06843688be915be258c43c9475159e257429489ed144a26b40f493cb158a074c50d8a75059240045138f17108602fc105867b07765cb43f2816b10d11806574947515a917de571852394ea57ac825906b12de33ec67b970715ad12365748ad5241e29ea20dc18711e510369418c0286cf0a3c1ce41e194ba293c1a581e0860f124c5074131873204c41ce41e98cc600620b5c7292e1104c60b682ec803307a400c934f0e7a04c452f816b00561f543bb83412c6e1b1c0f48019269e1cf43a093af133618bc318872308360d9c6129169192a196442e8edf189a4a740ef83070f4e369c206917d06560b1c3b34307a0de14d4661416b8faa1ddc0f48019269e0adc3a087c50c5e18c401e816b060e0d9c8b482df07320e848bb83c9264205b42908673081b11ec291430783d200649a78131247d05ae1bc813103d200649a782b705761f1420d8b1d02d63bfc531416b8faa1ddcb1b836705be0e641e3830b07924a341838fee82631f543bb83412c6e1b1c0f48019269e1cf43a093af0e46106c01e8215081a14943b28d150fc2246c0b5909502622aaa0b5c03d081a345417887d52c6e1b1c0f48019269e1cf44cd8741083600ac85385f102d510360f48019269e1cf455582f10faa1ddc1a096370d8e07a400c934f0e7a1d049d7899b083600f4206802b059642440b585f1091a3b3410a82f1275e210ca0f88751a0e291a246c2cb0ecd10363ea96370d8e07a400c934f0e7a1d049d7899b0836425420686f91cb24fe2206cf7b14e9056e05a876a826350ac2978d03156d00660f490ed057a2dd43ea96370eee344430087470262329c0ad840d06e206dc27e86710bee17c424681350032480c05480ab0ed5329e3ea91e526ae50fc7668de6826343b40f482bd0c021d1cb1b86c70faa34443bb841b007a1eb47468403080e396c58e899b23ca4ebc1b88b8d0df23e0428f8ca70cd204c46d3849125fa11143b582c71f211806b1b86c70faa34443bb90ed03d21c8c20d915f1d1a100c300840713364ebc28f8ca70a2219a490681310b7231a42488445232e4ed28afc7d50eee0d04b1b86c71a2207a48768723083600f4015915f02b6325442eca7915b619d442e515f8056266c8f290a7184a50fa876c7d50f952dd60f487d516ea41e43e550a7955642469e3915ea0f30af49ec4b7583d21f54041851f194e483409487768cb300f468a8edf155e14bc55e41e983d21f543bb8341184a0d9c89a841b192a19645ba8cc88cb31f5489a81e9184a1ddc20d8341192a196453c93c914e919663ea913503d23094b1b87770dc20d9c20d8341192a00ac01e82d10cb22adc5548f6915b614bc44193c9284919663ea913500560b4461296370d8e1ddc3708367068232543e3934f056a5214a1f83df22d200f4664823521e6221c42f891f187a11949e48aaf149647a42ba8209153e0c1c24891450ded0c1e32c84870ac6156c183820701c5389e297919299932aac5238ae10aea3b7c54d4c95805632541ef8b75293d3256b5383ab212107a63ea90a721da332489a802b0f5a389c0f4899b275e05ac2f88f810ecf4d143b341e98faa1ddc8538e2726e6500c99a800d06e20ad4b1b803d141607a4593853503ba064c339848d026a042c64a86f69c4f1f543bb8341199244d4015841b22ea2dd43e3934f1c4e1f5489a802b007a41e48cd8e3928e9466e6ce8adaa0f32dd43ea87c7269e0ad483c4e2794c61bec7135175ac6e1f543bb83410d8e332489a802b08364ebc9fc8a5f042a1a3448b8bd3173e2b828afd3f9275e457a853d0ed19921f5420d803d02b6429c4cd93af2c6e1b1c55593f922bf297ca0d8843121e25743468b2129d943b63ea913521da364289ac7c90f8e10149a750ed8faa056c84a93c70055429e99a94032d06003220dc7d50836056c56750958faa100ca588dc50f920db4318934f0c5e0adc8534b1d8be21f5481f8edf0eee4024469d2f10ac604b4661441ba26a2b3c015803d156a4254469889121da296c58e944302a2053c0a483a5114e1f543bb8a71068626944f286412d8e2b348af867b0cfa1f94423837127ca106a8afca71159a43b452d915f068600f455a8f7f212b266c3c38e8d0025234e8af90ed212a45d44698e8d275e21b28baccfb00564e6c56696c7159d457e01e8ab50a5e2a9a876d0ed226b3a3456750eda1da2b4c3ea8c2514e20d9c521802b0126229c67d8cb5154d43b61b38edf22062a5a3a3c07d0faa30944e98c4d269e1f1c8cd8f310e261d1a85fc76b13962e6c055931522f942d62e28bf2897712ec9b550a785ca5a9495a50058456253a7bfc2351d25389e2048e8b149d234e3ea88d31c4e4d3a77fca550d0229443c48eff2a7a3a3452f4f65a2e24ffa77fc64114a21b8468896371eca297c77f876905da156c33092109ecb190422882ed14be3bfe532877d0a8628044c4876b0a6e038c52b861b20ba23a235ac02b0f5a27ccb7586fb01e6) (q (ReplayFast.packedGroup 6 0x235e24686e121de327453d448d95aa1b5c37090ef15d22b8c53291d517622934246802b05be1f849418f210bd609d415c83a307924f34698471b8e3629946168aa1186a5b0238dcae311ae286c38d8a4d0f423c8246bc6e121de2ba41dd8055068229ec46b82c900563df4745867f2559235e57186e121de2ba453d834505e23274340805511ae0dc455081e525062afc04485c50412400434e869f01724cb481a8453242a077470a8481016204d264ecae915aa180410a86fb0dae1d6c64e8a269a671bc437a850d097120fe0f48ae314ca350441f8d329a8307a4758928300261f5ca4e4d3383d22b5456e8ae30c021f5ca4e802b28523b1a691cb1b0f5d33e63b986e30dc200ac0f483410cc633e43928d2307ce5be2691c3a3141643a2331ceb10cc6343662c9422994339e43a54c678b8a186c3f64bc99a661d5a15cc399213a4ae415c86be90bb389400047af873210041ff800c8cc7432c0f045f7810a020431f45238f5a0c7452e8a5514ae3d0ca5489ae88af198c2a184570f5e2b8c1088a1b133617dc8ea85228bef266c2fb47af957a00040f291d513e5198e570890915c6084450d899b153630b4291ca752bd6181c52f445795c6084450d899b15c21714af588ef0776297c9c0852281db011428140e981da03a458b4211800e4254555821115890d6e9c282468423115c7f4835b04221ebc391899b085a4754567947514bd10b6216925e8cb3021404086391a450d6e3d78ae123f20d6a216d34708be038c0fd869e86b7001c5714211800e3dec10887af23f22b82108cad7000e3dec0f48ac5007a399c3d7899b06b6297c10883bb1946291c4b18879085a1de41b68a7528ea288c80c8ace885b001c7bd803d06b6196452f435b8f5e0d6c6338a4686b7001c7bd81e91a190a267338ca28423297c65180eb86ae259c3fd83bb03aa1092003c99b1dfe2b84003821128ea03ac56742118f5e319c52f40eb800e1ebc77f8ae120961c8c9c0894f23ae297c1158a752bd644da003c7af04222ec45238361000e2a6c77f8ae1144a26b44f6872b0e5a266c53a95eb04c633ec14488a511462f945e1919d1b265244075900529a903ae31080eb15723bac331428994ea1cb43958eff15c2291c0038a9b2bd60d845e4809303a246fc01594d503ca1c042e98ab9209e493a131c361114e24145e48b148423001c54d8a471dfe2b84395872d14be08442e28ab903ca00ac21682cb01860d5c6508097183a22948044211800e2a6c3d68a4714be030c77f8ae120961ebc391899b06b63ecc1dd803928ea258c5ae8a75159e362c3b2894f0aa2090c78f40078e561cb44f68a251dfe2b843d68a470f5e1de41a0821114be001c7d989670ff643b4406883b0776258c43c8ead12ba22bc4cd89391dae0dc40e894ef0f62054c17287e11a822ae2108c7af20961de41b58a752bd6001c1a08a471dfe2b84391899b0d7e08ac10893f9159e1e3c36b89630227259c6248cfb0ff6096c1938113084508468d78c2d1589001e3d791af0ef20d042a18a471dfe2b84395872d1336001c1b58a752bd6084445288a317ca2f0c131885d051240161de87031bdd21760b883bf1bde505c37c91ba851328944d6909111ed098e38085c91bde2ae442e8d9e842346fc20e81d1179253546cf85c905be1f8455c40078b721ebc8d78ac50ef20d045238eff15c228944d689ed0e561cb452f83bb200a258c4b388790ff63ab480490a71572172487685cb29aa01cc58a91bf10d60f9c95b8211000e098c14450ed87e2073499750a7a71e598c82850098e021c0c21281d1039a5352802ceff15c20eec825899b1c56505c37c8d589dff1ebc8778ac5235e0ab455c904b0f5e43bc562860f0e561cb4391899b0ef20d041b6836f14ea297c77f82c9159e401468048d38fae1ddc2f89009207e234c76f4eff86aa08543208a25135a27b49f98a752bd625c44ba93331ace1fec1db94008f5f1ebc370904a8f5f1b8456b8ae303d21c8c77f87d1280632f431c90bb26e60f7ca1f807d14be29d4164834316f23bfc3918ae326e642ec0f487d1280632f431c943f00fa297c15683df14ea0d0c5558ab90a5e28944d689ed158a1ca42748cfb114e429ca0a87aea1d30e9452f50bb95c63bfc3e88ecd03d24742853c6e3159d42560f48ae2a12316f4a6a413d86de04f485d4f7ba8762b7277fc6e327f21b8457093af20961b1c5718acf15ae00f40f48ab9158a242c4b1896716ae1fec3468b910412297c77f8cb9074625e452394b727053bfe3708ad70dc62b3c01e8ab91216258c4b28d6719ee31240f48e67275e266c3639197088a29d411a86af08ca0d2c6e6825b0a2e4e8a746d3d50ef13966b748ada9bcf142c37b4d078fae136a67cd32721de1f5c99f86e314ba5194566821515ae282c26d83a3005656149124ca788921a3a5fbc0cf016d2d865b0941d0b6216d4285800c96c3059c5b047c59f86403a18dc31b04422fdc2af831508b24e9218dc3170f8a0c6a64ac0c90006528a626c6190c3a205a5bad2ab19f230ea281c45f0dc6126424a850307012c767318dc708c6059c8744a0f8f5a26bc30d8f7d11d252424d3c7830e56187c46c485d85be1f866a981e48fab0b744d347c5a39e4e923a3cda907a217ec6d48bed04421d1c18c93a50ecf116435047479b5208842fd8bed0ab2) (ReplayFast.packedGroup 6 0x8ac37c8e130ce22af453c82d1226119c67238fe320da490a187c30f019e40d434e4605808a06144bd867088fb02241d1830b0c0a1a7c34e847d0df240d40c7866b0c125b0cb4b916a8ce30c6411096f100ca484c33086670331031e3718203008a061427d8bb10afa02240f28c9f0a4a45dc5d6921508ca11d423b8099015602d406341858a42117424c40c7a5060de44bd8e4705e245dc87b82b9283a0e6c0328247001a0f7c0c2817124be066c0cc87230dd216e466684452dca1ed44ba87fb2c0625b4458896f18de362cb2d91bf0e0219c43fe855100461fbc41680c70236108a3fece0b152119c63388a91147629a4077856e8ce3154401187ef107620b40a980c70fce18ce2ba8aa28afb1954371869d0d36088410f863308ba019422980df0afa45dc0ae8d2a8afb080c27d86550dc61a7434d8221043e18cc022857d0de2144428384968c6700048a294de8afb00ac000808904be35d493b8d831c8e15f494183ab1f7233cc671420389f61b8c22b820323aa1954000869d0d3611742298fc51a665bc46a180852289080e27d84570dc619c459a82030a3e0e3441e84770e6e1452101c671143613ec22b86e30406253c78d80890c6600ac4f98d911efa432c1d587fd149d18ce0f29385228a2d4412342038ce21b8c50d84fb08ae2cd410184751af20d043918739001a076c61881e50c663852618c089125700acb7d89f28c67309c0558f1d24a2120409a4203a42a1b0477486330406394471b92a48ce313ec22b86e30caa000429dc92b0d3913ee33886e309f614ec9ee8947ae2e1c2c495c96b0d3624ac37a46718dc643ba29dc4fb0a7619c246bc00700561e148ee8fd489f730d49d4939481a35c5c38596f10d36451422e8453010a350c699408981122b2c0688ae3040e2a8427d8c351e7113ee06886e315c613ec34e82090d36114c22e8089040e29947ef83550056040c99c83a5255a00047be935b298d1806833876a89f702240688ae320aa1c2c59a42078dc624243858c4481a3251c56a820715ba19d436684fb14ca085457186011862034448b892317223ebc37c84451a1a00ac6918a7b1a06235c391920b01c5348e1728c590f52156c8b883cf01c609d45a392dd194131662fd8da9079a3162686c4fb011203ca068cad509f629941038add128e2b8c3008c3106aa08544308bd32596271c1158235005629eca4e80d10bf636a43cf8c5984da3352068c0d107464bc4180845b213103461728d570f52592c389822901a2590407140d19fa60342618c6cd042a14dc79388d7088a29ec7d794e7122e00ac5e989c6865b30c448542078dc213ec0448c59128e35e4103876b065a03cc0158a0705da11d4948432da6960cb48ad4207928e316457180890dc213ec5328ad515961da4071820726b6090c52684111a1a00ac1d28a1f138d343613a8ebb16aa1eba103c94701c61da4571808909f6316468886e101e600ac13a82b90f3a4bc48b8917b0de2116c103921b0d771aec9514c5981122cd24efc47505d913ee27d808923aa3a6a4bdc2dd1c2e4e9227dcad501122b2c51889b913f22b74366867512f60b7416f8a7b24e63df411a834b110e33ec6b3885f123e229c85286af1a0613ec1a58b37280125ee4ef8a7b06962b7411a8ad50cea02244bd8c592852322403e802b1d623a4a644c36f27bd318606c908b25d6157a62cc36f000235bc06c8c612115277e044836b27be0224558836b15961ddc4a38e3b13bd30c690c896292f72ac4044897a96cf14e42ae855b01ae2c9c977494781123c1a18dc0d90635235e11a8345042a52d47c147978df21e5a331ca6515aa1b745b380548a5703342ae44bb9afe0b946ab80e304ea34cc96e8d22891b21240eb42618fae12ea0a0c36b05ba2e1485f40898c8228c44dc89f9091a2b740448ad50cc61f5c574860115c629940a082df04c24a0c000853720a246d49c78cd908b6114403295fb00f609b4a42821b040d0986331808915aa1f5c57486fb091a2b743668641137209845bf8c1b12ca24cc7a88cda84c3123456e80890cc61f5c3008a6513f226e4518864115aa2ba40a082df0df61b3433a8c051f6e1a2c104844504c21e441d183130ee245a4295426185be2ba437d8ae315ba1b3451889b913f225944b38d670ff61d4c3ac8f510e461ca42638043119623344098809033605c40e583bf084a10841a0836106960f7c18b8a4d14f6360c6e380d901960924000816d2181050637d86cd0cea00ac29f83ab23860fd457c896312ca25743938b571ace22346028fb70d161d6410684c70086232c46688631026202413083e502820dfa331c0890cc6299457193c9091a2ba456e8c2514f608d456a834b1862082437d89190e4654045718c69149a235c0008aa106962ba437d86cd0cea28c44fc9283157e31642e2914f232e48dc4b189670896112416a8b570ff6074400748d785be17ac13a8dc7290a081a41fc1bd002d1c6e16f85eb04ea2d1c926466395c602242468add05e2180442e8d0700561c6c41f86628e37123456e80890c022b8c683885d05e24c9c76f8d0c8c030d5456a8ae90c021bec1dd875f128d022637187730dc612343eb8ae915c6415434d87a10d3a11740008aa104124a0c6449501011229947e296c0891b1c6c37090ef15d2123446b86011cae4a0c64ec2e50fc1))))) (q (q (q (ReplayFast.packedGroup 6 0xec416580790f261344660835917562e7c17d8df3050a1fbc407883b105a21ac08d82a1013a01b40aa90ff1f4a337c548406d80da0f9413f953082372f943c083b10f26307466083591be61a141658bab00f213445cf82850a86203c43587ef105a0bec4478c9502362ea458242a18f020ec4165837d2a4e0a8413f4cdf8af633061aa8be50f020ec433f879300f200f47b786fb1ade2b4263cc57315452ee637d8a96962f19d4553482b93e226c458b47b9817214942ae467f8f72078c5f280790cfe07a437d8ac11fe62ad23dcc179011119fe0bc8cf284830e349d841e38cfe2f943c083b102f202243c985b903d21e2401e8e732316034c03c84d10df20de417883d70d0a223c60e82cb0782399c12080e32272079c3dc834106da2eac17d8df323da02e4407846110d634cc70c825f040209ac09f837b00ca0f7c0cc81e3067d1ee607180d3007a1ee496e8d331982118419b81fb0d411ee612f820119be0dea33fcc1d17ca1ee43bc834100f219fc5cf47b982f21a144478c1d17ca1e041d882cb0dba022468980790f2607a437c84d1078231e43c087931cce1e2473985b923160de401180b90302158c2ae880f0fde1184071886b107634cc0f38e1904be02741bd895f034e2ee40aa435780da05520bccbe5219a223c1f38c5502f238ac268953105963efc3428c1d0f020ec463c8023013a203c405880710d620ac41a87b91a5a0d5c06490b50a8e05540368f1111911ee6866817907ce3b5413f88a300da1cb45e181550b161ee2342cc1d17ca1e041d882cb011a354450686851452382c1f3842111462f0c6928d0e9c1728c48d281e91fe62862687ca11186e26bc50c905114291a1660e83b105961a1405c91428d0b0d645f28d0f142a3074025804700d201ac02480671c1652643c082cb173e1a1470988c88d0b1a1403c4d0f9aa228345f28781076214dc68787929c170d747054e138a5e2842705cd51141a35be22f91ec9aa32f946a885c5219646923cbc45f0ac616e43cb86a09a83172c5f44d379aae01ea689c03d01120a42686c03d16a233ce01e808899c7435c0064c7d98ba29925a8cb5115cd3176044835d15cd30c60448ee6976702245734bada98a3b9a5a8c76d007a2d4455085dd1dcd2d4601e92b09443419ca198f490b69283e7e586390b5d24ae34d95c10e3d21de36f8290871700741c544f988da13cc27c858e906719e416b88429053599c3d147fd8df64812333c80b1006581a300d067032e064c7f084b7016d15f6a46944d06710f662ee81670c5a326a199c01b1a65098e14a819300c902a629b803d0ed607fc0548f450abe1f6c06e87728483034c3b54143a0ce05a42da965316c1044e08981151a26044c3ed927e8227050c08a91d5008a1b845d88d1112f602241998723000e1afc08981e50c02103c3b58b0904824beca6683d90b5a169c24c8667038d044e04483330e561cb40038723028604548ea86e117621904101857d176615f468a86bf0456391c08987fd12da25c45f28d6722061bec930899d1cc2336a089caa7133228444ec8a3d154629ac37d86d707da498408982628ffb1afc414861b0ffa1bec85048298aea28fa3fec61b0b8a283c72f8eed048e126c13983ae8afb2a7c506899515222a4c54b8a6920ba42f2199c143022a47543708bb10c82080c04496e5066618142be8a0d132a2a4482e8a968c0b1ecc07087b48afb25c46b38e1f22050cce04496e51c8e080c0f2802b1efa3f544ba87fb1d11050e3208203022a02240008a130c0a0ccc3d9896f12da25c467b8be51162359c2be89b513ea28b45698abd15b6390c2f287530ce21d5c37e86ff09da010c46588cd102620242e381430fcd15f68ce8d930afa287455a8acd134a50d42e286d128d21d5c81c858e8667284c72c8725287a4d9c55b89a9144227a456686fb066615f2338d5a10e620fbc8cc4605822a022400085a193fe20a49f7861b049e2af22bec24f0df64d9c442447d910a0cce776895d115e164c37d888512ba2f0c4b18d8b0f661edc69c872b034e2c544628333098211242504333a0fa154404e8b3c84074a0c0f2853e83e343e455541578dc6195429d41158406031ca3284fb0dc6022408a800702ae079457081f114bd0c3e63e926083e307c454d830f12ba2f0c2ba90f9147d0c3e1dd8d3683e334545488aa3147a0eec87f896310f2317423e41578112001c495411582ae031c10184fb0dc6045400081e5066607c41eb838b199a4524833896b043a5bc422e86f100ca16b42d0873903322cd40ec94cc822b031c27d8089022a00ac4f994ab10ee432c52b85c50c36490208ac4fb2506055c18e8203018e1b8c0448d7f05ca309c29d8f1d0df2195481a844508a6057404c80b1218253340cd840107420e6c37483a3031e3ba40e384650c123454a3281152dc6345418787b31a7215f208aca9f152228ec3c8896312ce31bc3fd856f022a10922becbb30f22258c637847d13fa28f42b7872b106511f66c580c30aea437c2a8430f92da2f943c896972329055e063820306e2260a070d00720a5031e06382031ef1031e37184fb220a031c371821f0d3a03849de40c78dc613ec5d880c71efa00ac1018045030a15f44c1877312f6391c0448601242a11d423b926f08fa0c3c18c8605044204fc0328157001a1ce4459894f0de2) (ReplayFast.packedGroup 6 0x1f4c103939929320d8c5d78c0f12a60e8c6b387f30f49081e5008789040d113650c80fd1f3d094e42f89531619081e07e8a2906c6019c034804900d6011c02580571e561b4c046808f257e254c4ab82611ace217c3fd82150eb2094cb8c8423074a1c241fe889f124d03f62268a2d040e28c43e8803d234a11e450c806700d2012403580470096015c79586d1011a023c07e8723042232f43048657141a16ec48086f91d9e2e043774657889a28b41038a3101fa1c8c9b983df04221f44035806900ce012c02380491de652742a08e030eee52645048a0107460d04165960a81fb1134516820714621f440338069009201ac023804b00ae3cac3689043126a312467b8ef3293219d46818a051d9a27f4612836101f9081e23c8a1900ce01a4024806b008e012c02b8f2b089a28b436887ad0e4a410c4988bc30cae287408a8fc9040e28544cd860f2099195e0338069009201ac023804b00ae3cac2268a2d0e4a1b448218931178624d467b8c490d0219d461d8d030456281432b8a0106aa03f232bc07d1b0628241ef87850f6911e650881e91462113451687d700ae217450a806700d20124035804700963cac39286d1011e2f22226c06700d2012403580470096015c79587890da211345008a1108f207a45188113049e30b450e44798f12019c034804900d6011c0258f2b143211e450a91a5007a093c4848a1c88f3023404785bf0c16240437c86fb143a1e8464a444d889a2874371806700d2012403580470096015c79586d108f2082432b893b0ff6260c1a083bb2e31195e0478d5b0eb111e62268a1d0dc60bc40338069009201ac023804b00ae3cac368808f08f2312449a87590eae1be41088725146200f429d447998fe3dca226c06700d2012403580470096015c79586d1011e085437d8c0520be1d62129c06700d2012403580470096015c795808b068a33a202bc06b00d2019c02580470092015ca6a41ff83fe089a063c4510ab5015e573805714520d8c0638a1d011e1b6c2268b050412254c34e8d670fe5031e02b8c5d1451015e02b8253143247544fe8579142102a62168735040d015e1298ae703d231fc02b86d7143a30b4063405784a607a45188ae7015228b402b97192c060e8c1d583df07da28246ef8a05230217ac3ea91d729fa34aa129c0a9145a01ac03480670096011c047804904a6526437d86d70eb202a45168a010092012c033806900d6011c12994990dae1bec32b425384a602a45168a0115ce023423c83a30d3a1be400e8a150efe1e441aa8dd288f311e412980a9145a2804573808f0d0a1a7439187350df2007494187552c1a24ca351c08b06ba402a342c25315ce1a7400e90170ded11e61298a01015228b4573808d11661a8c35f8201048e0eec1aa8425114a015c34286db141228a423c842d18720452351c25315ce384223cc6bd0d4640d40ae815908f20032351c6a30dde10dc26a816924dd19fe1ae8b0a8caf418c49a425392d608240548a2d14022b9c045808d07760d5432b84251452229c4528c4910f219fc1298a2705f228241158a05058e1afc20886c10f5e36b483a465786ba113636d82618ede2ed47b940a98cae2874573870b015228a413080d118a21d1cafe40d1ae2e03442268d4884c32b9c32b8a1d01522edc385869b2e2e28044a3896b0b0e00f470d86f10dea469439c84d521961f740068a090bc218b4682935d26f902a65db870b2e2e09843e88907128e25ac59d80a90229241e385869b2e2e01f4b8993c08caf2b9c62e8a2918fe317451486d7011a2d0403e8bcb1412286402b84232e320f9c1d186572349015e573808b114e22a46248d6700ad195e03e8a09011a023c32b86f90eb224d449d8c490ff63dcc211820907c2315232bc07d1412023404787a90f4a16e43e880890c1e0f9c32b89072c052d0657386d70d02023c50080fd10b6217c6248c1d115224d44e397190eb2410c50483a30df21c8c91587a90d7a1bbc5a092a69983135c37a4c5d8dae2b9c04583631616254c6b3885f00af410c02b825a95cf31741b18ae6992b15c45064ae795ce31763708a2898ab32e45024a0b8fae282a573cc5512a6217c5734c558092012c033806900d6011c36f8b0b29312b9e024804b00ce01a403580470dbe526436380fd1ee608245738c5506320e8c607cb0b181e5c6262ac769274a28442b98a0d175311442af4ae78d8e1b7c07e8a110ae615ec50680d913f920b64ee90f913b112766ca80b686af01b41ae849c85ff01ec2ae42a1a58610c2142c4b7167251eca6241a7803a21dc622415580ca4a3460b411f95420224a5f411b896e0bb203cc0e3262101b6342888f183a2f943c083b1059601e43c983c109a2046c2a181550b9601b469682ff00461fbc407882d10d6047c64a406d97ca0ec4036878100f2082408d86fb183a0b2c8658c5d15aa0bec05c879682ab046c2a18be50f020ec4036879300f213441e08685183a0bc40aa8ba9004a0d740798df30c8223da0aac37905e219fc03693f0823719fc08d806d21962b9a08dc28500da046c5d4802517ca0ec4342888f183a0b2c6a6883510c60a848a18be50f0233c41d8879300f2223c1658547017e23240aa81a706ad2ea61d88c1d06c634b21abd53118aa0d5c788428597ca0ec403690ff0237432c550406d8d0a223c60e8be50f02)) (q (ReplayFast.packedGroup 6 0x1fae01887ea8fcb00c43f249018062011c78947e980621fa23f1c0310fc5237e01880471629205e0188047102d204e023803110251fc601880470fe120360188047101901ce018804700e51fbe02387ee901f011c4074051808e0142405c047101520260238808900f011c4034889808e3c8a42ec0471631214e2f395ff12863d12416c02b24aa3b5452747ab94aa2abc3d58a6a8d67296c53887ab15a50b6e01882da8d0b07f466083328bb745ec26b833288fb0cec2ed833688cf2e846c1840b02090ca673b8a8a84b34f8419b42538dee142c96840698d0a119a01bc77d230d00d602380310b8a14a43be86fb08f900ce9d2876901b22ea2018c03313e200dc4e6834f160a2ed401989f1006e27341a7803500621b6c12d4037806627c41b1825313d200dc03480e3048600cc4f88119006a00c42bd89c504b21b6c6ac925f04b61be43918c491ab901a601989f106c601a44e2825313d200dc9a38259806e00cc4f880350062279458586d912a6217c822825913920824a5b406993b200cc2bd89f0806f27540198b2513e100ce0348c6d13b200cc01b832913f200f44ee852f0d6615ba194c25313d235e41a0832913c201a46368b2f0dc2276401a8033006e184c2b785790eca271419291d713990ca60348b2f04a627a43708035006607a487789f913ea1df46bc834106522794a3a89c9176233ac4e6432984a627a419481e913f201a45e186e1204210b4391882c865327640f489f904a627a40348c6d006600dc4ea85270ade15d430d89c513ba47540f289c921962742034c95d13b2094c4f48035006600dc19489cd00d227842bc89c523aa27241648343064a222467d887112de344442989f90c2631dc3ae856e90a700f43e889dd13ea16fc87140698652273442c825313d21b8401a80310c8207a487789f913ea01a44e491d51c8e044c12d8c2d0dae2792034c04707da1df44ec88751146257401989771806433471582c906860eec034861b02fa4b6426882fb0a9a23da194c95d04a627a4370832910a607a487789f9176227d44e4811510ba38aa429c32913aa27642b889e08653094c4f486e113b2475c5d889c513920ca42bc89e08653094c4f48d79068221d44ae86e103d23cc44fc89f50efa51d41dd90cd13ca16e47b1425384a62762179cb4704ea5aaa129c6d10652277429786a5006a00cc01b82f313e2094c4fa86b30ade236c46f88b1123e30f435889e50e4627b432a88530e4a27e2429c77f03d2278437785bf26511ace30d860b011207a44f0425385e627c4129832913ba14bc01980370fae1f444fc8e951fea4aaa129c2f313e2094c3b942f38652277429782530d4a00cc01b8b2513aa15dc2bd89e1138a214c48d8921123e306c43889530ade182430d89f90d66279433a8901258a111448389f50efe2f943b783410f2223241d182f3058e422c4e449078fa617c4336855b0ac604ac84449018df2217445c89f490bb1bec4f246b384a61a04359485384a600d401b8c3d13ca1ace22f890724e10ca619489f10d6615dc4f046b3865227c442985dd0a6e0ca44f88035006e40844f286cb187a247c4a9857b138a462433f89c8865300f44fc86a5000214dc19485dd0d2e27d41278ff08d2f1f5c42e4329807a27e44f086130652237c637891f12de00d401b872512d21aca194c03d13f227843098253006600dc2b7875d0eca15e44e291d7139a27e401a803318e20fb41944253806e00d436389fd13ca30f449088711202272412989f100661a5c4f081e913f2093c4fa8bcb055a24ea34bc037006a1b1c4fe89e5187a247c4b8892110e224044e4825313e21a940198a010ade15e430589c513ba0dbc34b4a018eba14bc4ee803d1f0e27e24fec2530dc627c2480c6c7006a00dc4f28c3d12462184480493b93ba14bc30d856e92032794363803500624d92129c6c7006a00dc49d857b138a15cc4ea845f04a6240249dc9e5187a247c493c953175d240622f85770af627844e285f312021a82129c6c70412094c4e4821f01b2038c2af4253806a00c41ae825304b1241e35289e521121a6c35289e5008a241c4f8865513d9241e2b9857713aa27842f98901a06a27b244fc2d31e01226e2158e9c82830dac3b48141014a00ba426c57115251fce54885bb15491a8e94a8a928d0b38e43c38abc8caf1d6c3bf86ab156d11e67508a58889b101c1cd839902b22c9c3d287d30fa209b43d48da915d90986363869b15e508be13a826d02c605642568064840f020404187af257105ee93789e681fb2d4c442408f956615e4551408d955e15e4564408b80c635d2035c6fb158101a61a18c1480cf1d1c2b0846108b241bc0bd405782ba0192025d20101a5012606984512075011e07e8a2906c6022c0338069009201ac023804b00ae3cac07e8a290da61c94821893518262c32045ca3100ce01a4024806b008e012c02b8f2b01fa28a4369808f040e28b40458a0106ba1a8c1ab8b0d045608d45048a2512a6281420182e51ace1d5c3ac833f0e461be437886ef260e09cc285933a81170bc407e8a29040e28b40338069009201ac023804b00ae3cac369808b011a023c1b18b0d04c2254c4ab8d6710be1fec3ac825b2e32108c37d822f046a0eac10c83fd11362132103ca3100ce01a4024806b008e012c02b8f2b01fa28a4369808f089a) (q (ReplayFast.packedGroup 6 0x3b60768661157a1c8c3928ab70dba4e0435f91d714ae08ac5369053226d181e07687ad0cc24a0c3038a1b16ed181e33080ed157a1eb494186dd2702475c52b8a6d20a6181a330c7ad008a198473bc1151ccf1b8c6934b77956e1c943688a6d20a608d45bb891d0f6919863d681151ab2023c02a86f90cc230b41b84661811e015436e8ef3147e0d8402280ed157a0dac52b83bb1c56258c43c845f1ec6198424c408f811e28fa72bc96b248d2e9e32a84ba81db3bcc076807d28161f5c5598e99154630dc4ba87fb204e30d451f40ed81da2adc3d68ef30fae04542818ba7008903b63d68ef30fae295c1778a6d022a286c0764e5181623852727cdc51c9d287e1d28a1f2051393e8fa87c708fa1f2a71dc7a30f4a065c6d283d51d9e0a3487e8d329c73255c3fd90e69c6f36dc1764e1f8e82497a70dca3f0c1629026d6ccfb1fad11f66d6873b14550b9e173847c9c2f0dac9874e1380f6496c9334d2788be349a705c2df04ea4d7a6fbc36f063537ce1b7877908b6122ca5d4c7f98fe12826f6c7230e4a4dcc0444dadaaa2104a6b7cc691abb00cc71d4c6d88be260c57b86e3211231b42b14d5b83d24de43e8863923ca500a6a8d5990ac5353607185609a931c9475c49cf939e038a692c06322a1344e16e8d6a9a1f100c91a8c388637036418d930f01c5341666c8b8501c533ae39b86f699bf1e6cabc8b2685371ea414d8da8930b1be4af343a79fae41dc4c28a3f045608c44e086bf074e1c8c5008bc899830ae413a828f0e39326e5208aa514de03bc7da46398c720034a5787ca992b00ac1f38fdb231d320e2b1855f1b520a4c0714c7f918a237a636c12f0089198e6418cfd219d10b69a38537157a10b43918769155e31145318681206a1cd43318193030e43e41cf897529f240b45464c5d988a4a3405492b2945710245154c5584f6038a626d6f10d41303e409904897e325643504bd188be21f2510c169144118f61088ade8b3b06f40c4838923b511665e88a4287b316749c7863c86cf060c47b40758a6e327c62e84590036059c1b387890bce0ab464d934300e90d9e62e845900360d9c0b38537007a31341ec8609268631544b68be5181e4e442dc8bf098ab00f462a808887b3059c62e8c4d07b20d9c0418537193616dc2dc8d691afe2b8401e93910d2625745e18e45011214dc2af80b918da12c45188c771e0a2962636c03d29220222626cc4d18bb116429b95b7096e3f2c961826d28f60a648644c4d88b2006c0b38081189a0b9420082b0989b00f49c883d906ce116400d81670102121456f8c4d0562071464d85b927761a4c4b18c131d09313601e83d906ce121422c8167010614dc1638c4d0c124ecc25885b71ad23b9c620855f07da02e47274c4d95be4eec9c88c4d1dce31569c89490989b25b45f28693182b16e40634c0f9442156a5f8c69315c121de5788d1c8d2739143c7460182ce0204838839b056218041ee445985da354a1b3c5371c2a0d9c0fc8b3b167209b4961436788b2006c43b869302ce020415882df06ce545c00d80810a6e4b0c13c8fcb0ac2432425592f1242d21de0b380810a6e281c43b92c32a2e3f2c5db85611c2a12ac25b806504f2064c8644bb78a6e2eda43bc53710ee2ede22c8e1486cf04cc350829906cd21de37195c08d2714dc43b855f02ce0714a8b81c10a6e1a4ca45845903f20bb498b80b690ef059c0e28c9b2a2e156443b95c08a0314dc31485af0a0219aa44fc33b067208ac44f48bd8e7a1ceca44485d84562174b208098828f230445e924b041e01440a387e4976b419c0b485b49753034c10d83691b2a00ba5d1cac7155a4eac305803d15752dbe29b8b60968337944e28c3e86a71d8c4a58b2f06a606ac4e68df7102d2cfe2bc8ac095d7022474a939d12de34544368089022a0a7c573867515d52cf67b48aa88fd710cc3f5883a965b29542978a56964b37b454c4b198dc63bda58bcb171551227e1ef889e82772e74597813a83e70d0c8908cfb03e52c563f1880695e7204c4034aeb9a2a26a455b93ef15321e0c504429f853e295a573cacd05de296a518caaf0072295248ec96f0ec62472516d38915d62ada44fd507137d20ae0778351064d00c6018889e808f011c4154667808e199a514c031008e3132512c04726e903a6018804701d128760188047223505ae018804702d5111e0238031088d2866023803128012856023803116592496023892492ff011c4bf4905808e2412508c04700623e4a267c031008e133a382c031008e1c120d5c031008e06aa47ac047006223d2497c047006224ba506c031008e42a2504c04700622cfa0cec031008e0672502c04700622fc2500c03116dd27f60238d4c93f300c4023972c93eb011c7b049f1808e4d324f6c047220d00a60238031005107ce02381f293d300c4aaa45d9808e1762016c047006200b24f2c031008e585240ec047006220724ddc031008e26ea30ac047006218524f0c031008e2e8a4eec031216d240e01880471205276602390ac89ff011c01884fe93ab011c95043c5808e0f12299c0310a65007e0188047003d27460188f18801f011c018800e939b00c484749c98062011c7c649c5808e421a4bbc04720b925a60188b3c9287011c0188f4a9277011c0188eaa91ef011c47b490780623fb207dc031008e03ea004c0310011) (ReplayFast.packedGroup 6 0x307460d83630eda35f40868aed017203646208215042e0bf418087630772199c37e9036840f002445d4141810e2aec047cc791525021e55c809503d22acc0438abd0fa203ac55a808f0a8252747018a5700560e8c10a8355143e0b2c9568a3f07c23b34536408f812a07a45598087157a1f44075808f0f4a1e9c6d88713032a050452b807d0faa39240158a6d06de28fc7608aa28283021c55e80950fa2023c3d381e91b62062c0b887a50df22a4c10380eb156a267410a835523ee0e941db802b187229b40a08b57189221e480a83470ccd05060438abd012a1f4404787a703d236c40c580eb156a081c55987a50df208541aa91f7074a00ac61c8a6d076e05c44ce88a7126a32b43a98759120e1ca45c48ab6811f02540438abd0fa2081c0758ab50746023c37c871120de295c10a835523ed023e1d1809503d2021c55e87d101d63b3c5c08cb3156e023c52b807d18d200ac4b08a6d19b2309c0a0408f81d62ad404a8087157a1f440f48ecf170232cc55b86750746081c10a808f14da3b34351408f86aa0b245c192ad07be37b2043c095157207a43c48ab301d6023c0348087147e0a6c8c18979204e295c1d183df05be0e6c1cc8ddf11320c6469b94fc8537021c51f809503d22acca2c809503d22acc10380eb156a1bec4548d670eb2146c3a98723011e229c5ab906314ae22945f2878900d22ae44ce82270c9e1e62043c3d7114e081c0758ab50df602540f483d7126a1d6455980870ca6023c3c587530e460a6c3c4806915721094210834b06aa0f7c5368a571b8e038c66c43d785361e2404780690eb603ac55a86fb040e2d5c831868d14ae082416f836f15fd021e3c4808f00d203ac55a86fb012a07a4559899d12c6021c3cc8a5707460b7c1b791d506262adc44c89e91f0a29b214dc09503d23a92047c09503d22acc93c80eb156a51d452b809515721e240f4808f027a03641b787790066122c84683170ac622645cb408f812a07a4047422785be355c2a183a3077a0efc40588b71b86082418c80db00f61c6c41f8dde840f03ac730409587ae28fc11382070056025455981ff011203ac55a940b06c22ae4505829a87af089c1038095156602240758ab51572282c55e824f0cde475455b429b957a0eac33042278746081c0158095156603ac55a822714da0a6c4e088a7157221e45e589c714ad0a6e1138a6d0696081c044940b0746025455981ff01d62ad43308abc844f0e8c10380eb0c660f5c14d82271b060a546704633840e0224a05802b012a2acc0758ab50fae4c9c51f8361083a229c43c89c714ae4f2455c429b840e4b041d1802b01d60f5c9bd82dd06d6089c44c8959052a272c670801b174212e483c80eb156a2af43908e610df61bcc10883f4844f0dac0448abd040e502c04a8ab303fe03ac55a94390cc20d8451f80d90225081e1138abd01d62ad404a8ab303fe081ca3a8a56840f081c1b78a3f053618cc54946618df63f7214dc0eb012a2acc55c8ab5044e2af40ff829b1cc21bec70583448537081c55c809515660dac1a0808905be07fc5bb8e0b0dc20ae2103c0eb012a2acc55c82df156a089c55e81ff05361de436386fb1c160d1418a9083040e454a1a2c3a307924f346e7429b8226089e04a8ab31a0e2ae20ffc08913364a0c6838e98812b02240758ab51d462a4c0ff875b13364a0c74c807d1cc2295c10a8095156e572c3928a6d20c20b9437c884d1a46111422d868f25e2243c3d48bc31b5201fc1ef8e00812b3a6403e899b293a03ac50c83451b521e6c3cf826d21ae176c04a8227053507fe320808901d62ad40ff8abd049e2cd455b44958e56237a0ffc0eb1d462a4c55a81ff14da198424a884d1572286455b867514012866172807d1d764d7c389824304ea335a500c0eb156a01f452b82151cc2022455b872520c21ecc37c8ab912de348c5ab8dda909b190474a466186c20d5451f8a571aba3b3224ac089281600ac0ff8a6d01d6398455a899d092a2adc39286711a7e25c44ba8d670ff6346c3ab86ff14011256044940b005603ac55a8a031da6295a0ffc089063a0d2c5bb80eb07da2ae47518a93092a36a43898661204e107451f83a323aa19bc915826d21ae427404a81ff05351256044831d06962ddc1f684950cc3228c5e18c771545125604480eb15723a8c5499027083a28fc1d187a92c961c4406b855d0ed2038c8ea86e1198219ba1a2c0eb1cc229b455a899d0eb61d7c74c807d14ae414c10a834526660e8c1db87a90df21a34487891718362f0c59787fb1266311c86e8a1882430ee448340ed9006205a075c0ed011207a40758a570dc630d4022812108be3c2a1add5c10d3612641ad8c990e3d0d6e34d8499092a1c347cc412181da02240f48ab301d6295c61a945a81d73bcc07680890fa203ac0f48ab30cc22a4c79a899b00d20bc43718a1b0a76048439a865906b6253a330c0eb13363bcc07680890fa201a417886e30c0f43440718539266209d432a901719d61cd496840eb954603b404481e91566213477980ed01121f4455e83bb01d629b4303896310f2406451146079de603b404487d1157a0eec0f48793163e39cc37c87a081d72a8c3038a9308be3bcc076808903d22acc3e88abd0cc21b748ef91d70df228fc0758b1e8cc3181c75a8a928c0f03b404481e91d7903b60768ee50c0d)))) (q (q (ReplayFast.packedGroup 6 0xf4043860b0c121f2c3e38407231a18e2182c3050f121824370835d1d2a5b240f28537158a1dac32a8d6286bb18243e587c7080e18e439d8ac4860b3e3c304802b07560d7474a8089060a0f9c36e8ac101e619841a58c2509610d7601583ab07aa0d7456143d5807a3e3c36386090dba3b2c6658d3086bb1a941d58609158a393c4b084b0823714dc2f3964b02c241ec08d8b6e83733ac474c8a8e833f1e742f881930532019466184df0cd206e4271855b0a724c8433481b90326019406c812b07aa23f489a8b231cd5041e083800b0be21ea2083c0af001646b42f88107271e40ec2ad811901c6067c5718acf1a12521c585894b17864edc82694910f6e0cae12183df2b310a6e30d88d8833f15ec00591ad164e035c0c38459147e29349268b0b0c363b4451c410780161be405791ad0be211142ab8451033e2c9c8da80d72516061c0c68459249a1b54585894d1296306c5e18b2f0d161d6c9a58f7d081e041c2d18e5f1faa1824391866b17aa071c28f8bdb25a1067e22884e30aae1114005829b0df202bc8d68dbb191e1c746e480cd051e0cac0cf8a8906ba1dbc4a68c1b28f1067e06685f10f121db47ba82ed25ae067c3d786291a7a14042d7812b22560a4424b432b88a246b42f885170a3e19746b485af06563dd417692d686572a24195835da73e432c571432b96e61dba14dd03f001502be00580af032648b45f684890a6e04640718e7b0aae0c2434d86c70ede0dcc4a58a5714ca2f0c7af81a79ee243e2057c00b015e48b400585f11f6204642ab86a10af62fb406b8a46815f002c24485f1245a1da408c80e31cf61ea42bd81fd17da035c0c38a35149a0e7ca2e400b8eda2bb46be800b0aee02bc620835d0db60a6c560845f034e320c3b7894d129630745e1832a86e7320c05c85550d421ea410483a32c4a1dba195cfc91566117c05c80d717da356456192ab15960cac2aa86a11eb21ea2195c45f15ee36a43508295041225ac17e82c92c423e1453741a78eda2bb4005857705362b0422f86db015e31041ae8d7d27763e3c1ab876f150625344a58be5183a2f0c1b98685059229bc3cc85b90aaa199c5f4934712d60e8c5628f85034e0caa3ccc0d70172117c57b85370f321be4350820912d60c041d18cd48f333e3c58f468588be0dcc06b80b90ede253460e82fd04121a8481a8ac48ccf16e46f88d1c86e73e3c2b1855f0b7214dc0718d1d0df22b1434286a08537002c2bb86db0eda02bc620835d15da0854aa2829b06e64eec7c786fb16260f5c34885b90c9f02e497443738536002c2bb80af0d021db4620835d042a3a144a68c1d05f20dcc1d28a8286e7002c2bb876d015e31041ae86811d0a253414d8aed07ae02e47a28ab306e619d45618215183a0be40bf894b1786254c42f8d7d2a8a2b1436d89a1021a193c39a922b1e2e36a433385630dfa5922327c00b0aee1db45768f4515663e6c7738e9521f223a439180e32456268a14dc76d15da002c2bb80af18820d74aa28ac5042a1b6c3b1868d0df64eecb10868f088a3c9c1648a6f1342316414d85628c6717e46d485e725e24b5c7ba426b8bf236a42f3826b06650f5e1ae863286e714bc7cd88c886573a5476d428b81c61572057c76d15da35f406c8033001615dc0578fbd1ad62bbc1eb831b139614dc14585630a6a1a14562428b801615dc3b68aed1afa02bc1eb853715663e6c7de831b15821b6429c80d915de226410480331ad60e8c222845b20de4eec1958fa2815f1db45768d7d01b200cc0058577015e46247cb856301c614e4222845f08b62b0436c8ab31f360d8c742894d18360a2c10488990d220cae37c864e8517252c597894d111e29bc18c90f507460dcc4af8a8304560b4447240af8eda35f457680d90066002c2bb80af1602157c4e780e327760a2c560821f23520c62145cab31f3616e41b18b12815f16e400585770eda35f41b18aed01b200cc22f845b08a202bc9dd906f1e8a36a418c832b0516193e6998ac4815f2b047c78b1280171db46be8aed0232002c0578c41068f00cc3b540af94d60b241a480af154e18cc36c8215017236ac3cc8aaf1e8a193c98e8da90bf62aac59393db068d1e6653582c9069202bc55386d9042a0eec6d546a3955e2a9c4ff890b1ed5193e53582c9069202bc55381190abe02e4319c6d9042a2f3a1a3c3a514fd02be08c845f0abe38f405c8b05129a30740578b4480170d8c3b68aed1afa04641eb8c41160a253460e800b0db62664319855f1c7a156c05c829b154e02bc1a38fc91b520a4c066816d0d4208244b58295194a0bf453f82c7073d18ce1b1876d15da35f408c83d718822c144a68c1d18361b6c4cc844508be11445558aa705361ff44e38f4f263a2abc53f86f927fa4f6c6d443d7a3123ef418d803301b2422c57789cb0abe065c10d845b00c90d1e22f8aab034e34943508685044502be81a8aaa80171b6c3b68aed023235f41b1800b08be4d1c57b8aa90abe38f42dc80b901b2310495f894d17ca30741a38aaf229602ba1a3c0d901720d8c6d48bed05261a841048ca505fa29fc16384011cad002e3b68d7d02021b6c576811913322a9c14d8347188246247de803318c2315c845855f2c76499429a879f00150d1e5d7894d183a04643fe89c7155e2aac53f82e5080215747008da885372ebc4a9885f129a) (ReplayFast.packedGroup 6 0x2042277c6e115b607a456486c70dc62b4c1538a7905fa13bc23c82df0832263c1ef8dc71396036478740ed8696248c43087fb12a232b407644b1869619d4681892319ee21843fd893512a2263c65684b089df2abc0f482a714f21b8456d86e315a619d43638ac90e461cf439d8d03001a248c67b819b10c21fec49a8951131e12c63ab87ff07d21464409447994f20d2c11a802b2b86365a17eca7906962b6c11a8ad30cea2b244da8a6329da0b245c192cb19161c9c42d885910be4ed460d8c1d173a2cbc4548b9114460bf435791fb195a1bf41dc8429013627d220cc771054e29e41a586e115b608d43718ad30cea00f404381e9155e14bc69a836f14c653b4164916128964b2a153cae10dc22b6c557803d010e14bc15387710dc62b4c0f4913907fa298c20c802b00d23b1a20cc1e9227200f420187f904923f4c6138deb1cc612ec0c48f0c87fb00f416e8cd907fa32e418b837f0326100c3fc8bf5049223cc73143fd91320f546c187c10dee1bc426c915887ab07ec124437f85ba00f465c831703264decb5583db22e61cec14689b30de90b862018dc6854f3b34151caaf03d23cda144c4390d3507de17091c68167281c36e80b281531e242d180870efe02a449a896303ee24f42df861913420a247658e7f0df6336a144c2a30b46021c0fb85bf13421e2449e86190c3a487c2e585c90152258c453877f08f20eec1aa828907822c7c20e88070df2204c1f483e3096212ec01542a38b4607dc3c4921f1bee0114371845f06b507de2d180870efe02a44b182a3194611e461a81f685474cac76541f78152258c2d180870efe1b8c3c786f9188a4e52054c5a31d2a021c3bf860919f60f5402681f70c1618744d081650a0202a40b587230f9e0f7c151893908f20a9c1d583bd077e106c015880909624abc25f882b1f8a386a153c5a31d2a021c3bf860901521c8c3e783df054624e423c804d03ee0dfc45294c1054d0dfe3bf8be28547168c74a83d5009a18240b2865501521c8c378825f0f9e0f7c04381f70c3218742808729102621140b5860b13421dfc90f858b0b92172c40483bd054622945f2888f07820dfc23c8e0b00550a8e20e842102e70d840eb40a98c12168c74a83d5009a059432a80a90f42487a0b2c6dd0e6a4d540b28ee9129e382493786ef12fa1bdc7dd929924ed02a62d183d5009a3a54304817305461b1c368850101521cd49aa8165129e4ef497b840b048d0a8e0b981f7009a168c1518361054f30d470d42a382e6168c04381f707aa013474a8cf719f61dfc30482a3054e0e8c1d5841b005612c416f9297112e140439a9355060b101c97b42a7a9421072151c0870c16268430c861d1d2a18241ef935526361f3c28086550e7a0a8c00684b119b2360c92d81fb277a385c2ab86a082e7168c04381f70c16268430c861d07aa33dc67d8e950efe1eb4304847907760d5449c8ca307be25944ae896726aa359c44687fb0a02346c21286d1224a1c0c3809023054605cc11985650d6105ce40b8813101a01cc3f48807113a21ac16781731c320ff2151cd0307d2273440b41f787aa168c74a80870efe1e24552893d03ee1c8c39a9209054611e41dd8355194625944b38d670ff61d5c326842485470a8c2d18e9507aa07dc39a92091d3e1c8c0438aa50c1a18443c4893d009a1a0467b8c490efe0bc415383bd0836106425882351bca0fa412a8219109e237a153d4a112f230d451e42a387aa168c74a81f70e7a1cec00683050e6a482474f87c10e461e2449e8aa519ee33ec043877f12725c0c23c84b11656106c51e94a112f107de0fb85a31d2a021c3bf8789127a18243e783df154a5284325842083ef168c74a80870efe1e2449e83d50c121f3c1ef893908f22a9402683a30756106c01584b105be4a5c203834b001a192c21188a517ca37a437c86f10dde382c2548fc5272901362d18e95010e1dfc3048ecb28ea1bec36b8479054e1e3c4b289671ace1fec6e087590e461f3c1ef804d154a1934210842308360d2c258404d8b463a543048ecb0df6021c3bf82a70f1e25946b38dc10e461f3c1ef84ef12ce1fec4ae888d0c3a1e9c3cc804d077e439c210834b02e612c4983802b06fe0df415181f710ca237a3d3c5a31d961bec043877f054e1e3c4b28d671b821c8c36b875907aa2d5c3c484bf098e2d34280817b23d51e662d180870c3a182c76586fb0dae1dfc153878f12ca359c3ac84ef1b822d5c8ab804311962334409880905460ef41098822854f168c043877f1d2a3b2ca3a84790dae1bec5ab915719f61e2430485b9243e24f42e485cb0f321c8c3e783df054e19841a083611c3603643bc813d0d0b122c2b142a78b46021c30c861d1d2a0e8c1d583bd083600ac40384b105be204c84682a70d091e662d180870f1224f430c861d0b96172490f877f1d2a51d423c86d70df634c41fa83a3077a106c015880709620b7c409908d04620fa4342c82b1c35199e0c488f28c730cb4552441b87460eac3ea802b080630e420d8bf48c2702fc0628b148bd34c2400045a3807a3cbc182450195860d745544497803a1e821eacac506ba2aaa182c3050ee50d76309860b011200f40434305860a0d7404486130f121b844ff878912110d76182835d007a021c305860900561eb436387890dc21b8c55385e90df6393c85d83f486bb)) (q (ReplayFast.packedGroup 6 0x171429480fd12c6362c27b87890f561acc30d80348a773cb4521424b84960934a4282bb1b8d13de01380230aa113be24d917a868b377c13a8213907e0e7a076c4eb09ee4a6a050c1c9026d00fe01f80a1186a5112050c345007a084c050808701da15c45358aa913322a9c58b84ee89f31b8c01e80870efe055c1088a750592328c1dd89651866359c104869d0df2346a277c77f0a52173448586fb0d920cb44b18965246e465c0f68cf71ace59c416a8449089600243f2931f118e237c30884a1247500fe27780a104260d1401e80870efe14a407685cd0ae229ac52a8b17007d13be2778213068a055c55544ef8ae203b2109c0a1068a03b437082a720d10286050935b288902860508345015200f4043877f01da17341d1821305b652b4a028c39027e1f9c457895d12150b6e01e841a81430284109c0ed0afe15c40a3ca1b14790286076842f068a00f4043877f015214a407685cd21fe25744578593108602840a3858f12c62d5c18e8eb317621b1c2b88aa913322a9c31c86fb169a51fc109820d0856278416d4147868a00f4043877f015214a407690ff12ba0bc4217971d108600ac163840309de051a217c571162d051e3bf85290b9a43fc4ae88af0b26163c4b18cf716ae0cdc1158571162e2aa44cc8aa7192230f4a3f832d085e051c27c44ef86da51941a2803d010e03b42e684ef12c6259c3fd8f3f07763cb492944ef8efe2d4c6f44345868a03b43c48ce70a8604521a2c6e10f12441214fc09d02ea054a0bdc2111a3e1a4a076c17b0a86045414f817b01da2b140abc03d02ad03b60bd86e301da05ec371854323ae4e5214fc17b186a38820bdcf8f0a861e2456086fb02f61b1c370800115865b2490f829f09de29bc1b5841b0f1e34c44b18723158a2d5c66c8c05041232e41bf83c9068a0bcc94287f889df150c0bd86e10002021c2948ac11586487c29d429f82f61b84560829f158505ee560854302f600045618087243e14a42778a6f0a771b2433a86fb1f1e26843c79197246e258c4b28449089600c467b8d67119e4c7c0218dcc89df2ec414fc6fb1f1e296414f896316410a7e7a38a5882f71e2459a8ac11f1e03b45d8947514b103b61538ac4812b07a4044808d0fae3cc487787770dc602540868c69264e03b457389d681db07a40448697053e07a404490cb0056341c72d821115ae1be48304095811a332404a933f0fae1ddc798869703d202246838edf19f102560f48f310fae1ddc044837100fa4f2446b408d81d202540f2808d022627ca04ac08d15d2163455780e9153e03b456989b5012a25bc4b68b5702f62b6c08994ed14c63ebc2a784ce82f70234574858d155e02544b780e9153e15d45258c4923aa298c370808d15d203a47f38203153e03b456989b513e653b4504835514f24b2c1b682e50456219a04ac08d012a2ba4074820301da31c473290f90f6e29e454687231cb208441ef82e511d21b8408984ef249211d40bd8c8d163614060b1839a89df1c8c35e44798b7a34e446f422d845a075a216c72d04622dc220ccb8b26310c1e4ee868e845b203442540e981d208b45018306845b11e40748ae10dc202342498a79045a292c1b08aaf15d21de41b8842d05be1064705858d057246c41d188a3083910b6046849314f22ba41168a4b005614fc65a8cfb12de26bc4f592c908de18242e841b198963baa074c08d01da2b4c5748adb085a4a0c33880950d9219d472c822d149626d42779023155e16849558bc91a92584c8928975099603a42bc80431196204c3f1814d039a06c2277cae915b64a0c33886c91cb2247c67b8971126a3b6463585bd1b821d5c40986fd209112c6873805180860144468442d885a11e61168d34885b0234076938f08a2111482885370b9e27cca7393b4845b03b4046822d06da3b34216847909621f6c72c87bd0df23a32258c0ed15a611e4a768a63085a150c046809515b62abc0768ad3011a2ba44da92ab005225ba23cc08d045a0db407682dd01b252dc4e5821b27be37cc600442da6b608b2183c0ed011a2ba435a8ae105ca3aeca998f0d26be1f8413a8cd4845b08b4076808d170d08b63708aaf0ef20dbc3b9834114f2298c16480ed15a653b4046849315d226d492e87db15c20c1c99983b9083202542c69283259244c46af8c0312de25c4116867701ea33ec5df8d670fc61c8c4bf8dc088334e3c2ee853700ea55cc70a8437145d10365e190f881db023408a840d01da1b8c0468d7908be2424198869f185a4a344b583710ac610b422b440d81da1b8c046898323820dac206845f12120cc434f8185251a25ac495842d0ac51036046811481db03b404682a39306470473b40ed811a03b461a830681db29e45578a4b01de02345748d352dca30b48108a630b1a1032046c03d03d20a8c04680ed1a6a30d45708c090a750bf661a81e9007a31b43038d2525663112046cad305462b6c36480ed03d210640468a4b0ef20dbc17e408d83d2023220cc0ed03d22b2455791d718e90a8e15180ed26b62b84153c03d0e6a1afc35e847708ea4b44078c2b31a5d03b657081e91a6a00f40438aaf0a5e07a420c82a714f20d2c3708adb046a1b8c56986750d8e2b244da82fd08f20b7c25887270e5203b4357846909de229c4518c4925962544104820d0ffe200418b87e5102602e407882d5029a) (q (ReplayFast.packedGroup 6 0x1eb43d08a6d22fe25bc67b95a112ea1fec4b987f52006115c0f18a37131a1e9c2dc8da904fa1d4481389791cda01f41f889070772293a3d3c4cf0f3229e404a8a6f0f5a1e84536917f12ea1fec4b88d6714e61c943b98a710d9a078c51b8753196225e23d0c4cf14e61e6453c87250ee629c422b81e3055a3c9c22d8853149e0dc483087790df203723ccc4cf14e654dc3b9c457099e078c6e846498f12025428144cf8c92133a3a8ca7b03c628dc5338f7d19ba3a5a267c4cf14dd192604a803f14d207a453d80370c82078c4c686e11af229ac1b88c2d12f629c44bb8c431aa6021a08dc5e702361e7459c44cfa1b6078e0f18649149d078e26781e30ee2115c06c8fd91bee29b453891d514e600cc6b7831714f2395410481e9065a29ba324c4cf03c61dc44c181e314e21d443248a7883c7115c0f187788ea3133c3b88a71042a1f4453d87d714de0d5422b8d7914e61c9483086f90c9e45fc7ca80868c9f19d439286d712de25c45ab8c4919ee359c347825d128a1d5c22280411bad133e22b8c69149e3bcc5388a750c9229e4a4e84ce8c9300dca3a44cf88ae38946888a731de629c46348a4f099e299c53a8d9d0df238ea267cc69149e1dcc04a85d1006e1b74a3a8a70892f112c2248c1b099e492c309445794d200fc04a887b14dd078e1b78a4f0ee6125c53c8457007a1f6c01e8a7b006e51d453881e30c1600aa22bc49714f200dc1b78a4f28ea29c432496370ea2115c2f990348c930dbc527849714f200dca3a8a7114da0eec1a08a6f0b7e1e4c4b18c4910f2140c7b180411a4a3d7462e820918c629ca24bc773092e1e8432444978bce125a324c77323f229ec53a90ef2006192432787230e4a29cc35f80f10de1193e877877306de293c8fc8a7b14e229d4801864914da1b5c10a83410f320e8c3cf8cf512de21e48ae864f06011e6653a87a904d6038c8fc8a7b21de400c536836f14e21b5c5358799179203cc28b876b0056484417646498f3a0dbc8fc8cdf0e221da40718799198219223d0c7a10e1629d23d0d1f90ea1125e29b855d007a0dbc1a082ad2926337c1d18b39019a281c6c8882d092e308c4e147998f120254537877923f20dbc53d8a4f206600ac3cc94a5010d1e665358a730da229ec392898d22fe3ae44b786f90ea229c410a857100511d466228114844f00f453681e914de00fc534890b12ce1fec4b28d6712c62d5c37d80370f122634a3a8dc112f2373452787230422435428d82268e9f12dc29b91b71cea283a35aca2b0f950c8611d83e90641195e352816b11be1d4427686568d67255c3fd894b165e0fac08e841e8d37021c63c8aba8d2f05ac0d0c41d03421092328c3630da608d43b78b3123a50aa61b189370db62c144a989571ace217c3fd8c07099218e4154841d237e1e3440487530eb2233488442a986c62c144ab87fb12a6359c36d863905521d4c3c684250342132442f8c071ffa202442389370ca2075a31cc3bf2b2d0aa636d8363160a254c6b3885f180e255c3fd894d17ca24dc154806f034210943c6878b19b5132638084c885530aa40478363160a255c3fd89531ace25345f286db0b8a18e4328c10d1bb118e649b87892026265454985c90b9618e432587590f1a1c0c21288091f51192e3a784f10f22204c1de88068c733ff43a988090f1a211c30fc1d70849184638180770f2118361a783ed0c0e190c638460792ea1fec32845d1800e02522d0d2cb183245322c6c1e91a150bf617e8a99007e58e456d42fd85fa163452242fdac7207a4561803d156e2b6c2df877f1bee297465189670ff60eec3718a1b05fa36322c6c1e9158615e455444bb97da035c64142a38f8a15742af84e10c06062c5b441f183d20a8a075c2751bbe2c6c1994007800e03ac56681e901121df4a3a40eb83d20224003858d0f1203ac72a83550ba217740f840eb81d607a404490cb0056001c2c682f10f12168429b80e3097609d4a998f0d19a916860f48089219635fc01541f181120fb43c48d450efa1db404385a10a5e300c08b81f281d72b5c0f48089000e3914715896316ae2e4456740078b1a0eec0f480890efa190417887890c0e1834865802b0c1603ac5d38007135a0d54368946921361c040f8896d12e225d45f288b11ace1fec7d98757084a44bc2e583f107de1fbc40594d51076212c30f84eb03ae25bc43c8cf7204614cc2cc92bd02a51836303858d03d20224178878903c600ac3058ba715ad078e0f1946a8c0f16340f48089219600ac305860714e628b4554460b976e4e3a303c1e9011216341dd82f10f1203ac30385b91e76186c3d546078112432c01583550efa0bc43c4918b05da174439286d1135629d437c935f04ea0ccc3788b1b213917461dd82c907da174401292ac8ba30fb401c87b903e516362d1858c8b9b0fb489b45a383d204522c6c03f0f1207a4509458b8b7a31ac40944f7861e26ba101caa714d60eac1a58660807f150c01f81e9022a1e242a1803f03d2044c27b802b04060224a56858b2a7a296c37083e70ef20d04330458b807e07a427b85578056432c04444f7807e07a404487890a86044c0f28087040613dc172803f03d202242a181e5010e17142948789040603f44ae8bc3115e153c30d89af21f205ec2c7859307be1c8c24d813f0dde0e6ca998f0c8a9f2954a3a8aa689ef) (ReplayFast.packedGroup 6 0x2a8c333894b15720a9c3048bc31cca2a04099922b1b4e01dc6e38aa31afe29b4829893f236228fc5b380cc8ccf021c55d8aa30ae62c2c5498ab5015e24fa32bc08715761ccc582877d010e2aec5518077026618244a58bc31cca1edc5408ab920a60b946e3876b0c7f038c153450f85ca1ebc03fc667074101de0e28077010a18fc03b83df0f8610242028a6d1502021c55d834f0c820b0455e8657156a2c2c4ab87fb26a60e8c8d6814080ef07141ef934f142e368c285850f010e2aec1bc81330c121ccc36d808715762afc4ce876f129a254c4a589571836359c42f8bc30ff61edc03f8ab90eb64a0c3be8ab70d8a08ac37786f9164e1c2c3ac935302e22ad403b868b206e131c1e241338a261eac09987a7157d195e9cc8cff0373295c0478a80826704cc39186090cae021c55d86db06c61eb446c81b909b63e2a32bc08715760d8c391860924ea1ecc46c896f0db2304c32b8ab48267021c55d83630f7e1ee49418abf1f1606e43af85130e4618243b9894d129630745e1928914da0b94244874b001a06fc0e18e0517fa398c099833f07461e7452b86b705f21a7410a8ab48f731c8c0438abb0f7e2afc30487b312de304c3998b048f570af496647a7a69e1cf455c45318a6223223d0d5771a6508be15e81c50a26003202bc27304da08bc00684a924da015a3c5c7330ee7021c5828aba8da7021c55d86d30db22adc04b8ab48a5b14b451f475182fa23da3a4c0d91c391d060718bef02851cce043836315751c16820881313f91b3633a872f1429195e0438abb15460d8c2b9876f15261b4c04b8ab68c574d3c005461581ea27122aac087124e2aea0f6c08715761b5437d947712a6359c3ac81ed010e2aec36a86fb28ee253460d811d12a6359c48f931f258a59c44a58b2f17ca0d3c4ce84c70aaa445c84983bf10122de42ebc3eb11bd155637d808715761b54a3b894d1836047496284c70aaa07b44a9967112ae1fec48f8d67069e1e2c359865711c205042a184250c72194c2eb459ba69e1f7a2aac99d010e2aec36a89d9150251dc4a68be50df62c7c52b82df0f220e8c1a78b1318360c743158b99023b021c55d86d528ee254c6b386fb1b821d64278811c83db021c55d86d528ee25345f28c1b069e0c7437d875f058e1d8c1648b130f221a3452b8183074608240f692e7220104760438abb0daa51dc4a58b2f1786254c6b3894d17ca306c4ce89d915020d3c37d855507760efc1de8a5705be04743be946d18e222142cd87630d1a4e3430a81ec8b371df41a783fb0e09047636a947712ae1fec4a58b2f12a6359c1a786fb0b362c4c3af90dd125e0474655459b8daa0d3ca3b8555077a0efc1d1894b165e254c6b3894d18360c7437d859b0ec61a34315c20925ce0aa22cdc6fb21ba1ccc49484c9101107b60438abb1616253460d82830df61b544ce875f0ec607b416a8b130d1628349c683668aab252c59789531ace25345f286fb0f2237bc3af90dd0d6624ba296c087157615ec55144cf87320e841e788f289130b9415b82bb21820e64333833e8703199c1cc43718fa6509c89a80ad0f961d049a7408f86f2023c4a6806d157a0dc4a0583e1157e29b41ad942715710dc6047902d12ad023e0438abb06b22c2c95f8ab5156e025c047435b810e002c55d43318c82002a161c67d0fd10b061d58781010e2aec4ce86db06c62fa43b782a9129a254c4ab854317ca359c3fd8e8309920afe31c88f6854f15cc549418585be0c74352812d849640942f5412b956a00f456a412585d6590204bc6df012e49c2074c6df08be1a7c10f8097066231149598d6d0ac259749eb807a812f117c19886df0d3e3114581853712aa25ac92f8723012e320c2b1928d2566139430187350ed21be42dc928d0a6a062c7ff80f3073e2a3c6908a8c812f117c19886df0d3e2c0c4aa925f1b7a1da46228125012e035cacc90351456361204bc7690dbe311422f83310d3e2c0c4aa925f024a133c05c8dbd12d614dc071804506123f0c24c8193073e145c1c080971dbe0dda04bc3410e461be46b687350256022407480870056025c52a90f91fee25c2095d3f129ae15eca31412588be1b7c34f8b0312d61da4622812509761c545fc80451f8642e424282c30742122405793f0824b1b7c22f8c45024a0d6c022812f1306035c81a8554824b1b7c5818c45030a07a44c1812b06e204bc09681250a5a40d20c2c45f06621b7c34f8b0312aa497c16080b91b7a14dc0718769188a1be424282c3054e4a0c0959035057e035c7f58d9113e6464400c412b88be0cc436f869f1606255492f8dbd0a6e038c62287491ada24ac2fb8309030a04ac6f142a78dbe117c34f833112aa31141538e1f1ada24ac1848c99093204ac2aa934f1bc515560058ade8587155405c845f06621b7c34f8b0312aa497c6de8485188a1be41208bbd057a06dc16184990cd6011425d80d7206a1d242038ebf001618aa161c1b7037a41e44b58c990586098c336839f0b36103a267c6df10ce1b7c12180e324e1115e37a86f12aa2143489d42ff81c6156c2ae845b251601920a1c0e305fd046ea4e85e702360bb40a14227996e4d3a0f1c75114f6115c53c8773099e29cc53886cd03c6089c51b44578ea229ec22b81e30fa21ddc1b8854114e91e664e98d5a8ea3133c539877314e21e6453c809514de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fec2c9813f18724d6c1d18ce48c6b00a4046803f153500a63c4809500522b140148a9b005241a2244c7d11b890aae1ff8488805300a48eb82aa8c67309c7e94607a6b64e52014c6e1005113767038db0899f10fc35c80b1067d0aae3c48095272900a60f28789012a0b943b58c27005200bc1b69394805307946138789012a02c421f843b00520aac1b691c10ee2499c248882901061372014c1e5184e02c420080291d9a499a155c1e505ca133c8a08273049100a60f280770fa202243c18789012a3a5461380b1084e181c3638d1500fa0b941ef840107fe4eb4006896f12da25c44ba84e916ae22c46b38c5b1a161c9401482ab0b26166426185c70fe63a442508eb9118625fa155c72509d20f7c3c1813f0c66097c1c382ab0b1e16e43f987a90df23ae2319d2dd16aa0e7a155ccf720461d4c26284a1118e2314004814d11be08cc155402994a62a5c54882150051181e3c4809500fa079417293851632251c3b5870b0ee21b7402c833b0162110421d887c815b1f4441480ac8bf7008c01283008aab0ab43c48095015a3a544cd876d176641344b88d670aaa0b949af856d074625d43fd8201070e0cdc1a0836d1e0515b610887a90df2346c56b421384260e622aac2e503da4d7a056c7d1015914c62dc807d10521e8c96386f91b7615540f182e51d9a14c42b145559a221db45d983ed275e1db45d982110f06161c18e860512e2359c55595810592357a298c30926bd14b60158a8a854f36a4153450da2da1bd437892b90a1a1eba1dcc3b905f505fe10a903707ae0be40bf897e88df0b7419d91fd005d019e2b0806708c21a64aff446d938a0b3c298444786d20b7483789411ecd0d6e1f386070c86399218fc6db04b90c6e16f83690806250461c88f306710b06a4e879b05810bfe3d482c18de209b46d4428f859e1fa2135c6ad0d6219ec23642578a3640320f6c5fb0c6506e6593879d169d0616385826b043e57fc2308cbe8283377c73181bf023b062400b407780ee0d6a087c26d1b4d01de34d8076813745dc23086a1043e0c446a6408f86d20c6a043c94b165e32bc16489570ff6253460e8c1b083e0bec359810f0136075c223884680f307dc03c40779526047455b808f010e2aec536834f161a252c5978141157e06e403b8d9b150101de0438abb069e2c343918ab915461ca439389570ff601dc32087cf07be095c07b80ef102621148728abd03da38e455a81d7030a4cbc52b4257810e194455d41b9810e2aec1a78b0d133a06ac5514141810e2aec536834f161a252c59786cf20a61c945e3831f0eb61d7c31a83230ada2a8a047c11d1526023c55c808715762ad455b807703722af437d824f157e05045409307043b1c8c86241b9956e2ad412b81b9251a012445c82a7157e08745408c5104ea115c66b421d810e2aec3c283e7043906e6031805f051e2af4237964b2bfe0f340dc428f810e2aec03b8733049e2afc0a08a8105ca4c1c201826d0e461cec287898126c5095e55a8ab905821c4c14c828f157a093c12b42c195722ad403b928d00920b0455e8721049e378c55f814115024c1c20194570dd206cc1d042c18df2021c55d9427157e1c9486242a781c6031c17f421d8e662f1a047c11d15260874047870f1571095e55f81411f0a2a02047ca93023a087437c845f156e4a3457b80e304ae023c52b94b70a59023e0438abb0d9e023c95f8a8112a6359c3a98ab90e461c941708abe84af021c55d8363156e1b3c104821f0d2a295c84492bf0082095a10ec45f156e021c55d86cf043a4a3457b856301c602e41b186a10412087c52b92bf06e625341538abc843b117c55b808715760d8c35080871576082410e822101c6295c9168f9d257e2af405c894d054f0eec6b8411d823a2a4c04b8ab500ee021c55d9163054e0b042f8804906c62c2c4a9894b12ae359c5e187fb0cae1554333863f1502502c69f84230e46072436284830cd518fe099801b0092021c55d809722c6314437c87530e462ae431f86c508ee4a1a333c66f15721dac071812504ea45c4114805f19a9195e0438abb06c6025c55a8b0b12a6217c1158243259604cc10a8a568aab021c55d83631616252c5e189531ace01dc5ec875320ca34fc37c851715022ae433590d7036a5332160c0871576025c8b18ab5154619044ce8abd24ea1ccc37d85550ede359c4a6894b17ca2f0c48a8cda854f01dc55f82a7157a05045408ec3260d0a9e3e98c2b0d6904760438abb14da0d3c5498097156a1a9416083df023a2c2c55e895312ae359c3fd82a726a62afc1d191ac858329b45498097156a0b040f68abc8583021c55d8a6d069e025c55a80771616254c4ab8d670ff60a9c8698abe854f021c55d85f10da629b41a7807720a64d4c21183a303921ea433586f91b9504ce07180c7028501de55c808715762a8c2bd8a3f0ae62a4c1538abf00ee4d3c099864123ea509c32d8abd0092195c1608a808caf0b84071855d1aae03320a0c641058101de0438abb14da0d3c1538abf269e01dc099899d0cae2af43c589d5150205043b496bb157105065368657157a07b455a82a7157e04cc03b814115ee196c3e44657854e2afc03b81330fa61f2231fcdc71c020bfa153c2a700ee1ccc0438abb154604cc3048b0512962f0c7328a811572371c31f42a78e66195c55e80871576) (ReplayFast.packedGroup 6 0x2fac01481e3069601dc0f48089012a0b7c163802903c6478c29181e9011202540598e2d02ad094e28985070cd5084e70a84511c790636176843928f502b6056821305da01746e3826d01c606343778b0f095a411a0c6c0ad04260e5c176805d1b8e059413980e300520ccc006828b086e094c469937305822c9c31b856116ce063458481c684a7084c176828b086e01746e380e30ab6084c176828b086e02b402e8dc702ca09b4071928d04a50cce10982ed08e60a2e05686eb04260bb42288db684a7156c71f84e509ae1bba109c05d1b8e4d7a0b2c27304da01d497f92c3001a142c84f8bb5072e4732056c05d1b8e02b40b28f6d05d905966ab8169074102b602e8dc7015a05946ab80a7074105960b2805d1b8e038c17686f7036f10e42ad4165815a02e403b805d0052078c2dc8bbb02ca01943788299164e0e64046860305be07a437b80890c6a467c31f416589ca135c37940ad80ba05945dd80ac82cb01746e3828a815b01746e380e31c2a4a7c718855e80bb01741c9935f00ba0e5450385370726355c41f80611a6606f4014821325a2094c06f848902c9017605681b700ba09d492683850ada0ccc8bd920b27c64b7426a84d3277e2c6c3a591df0d7608a22b6c05d249a2d5437c83a304ea006c0db80ad07be3c342b685db277e1cec1298165aa66059432a45db811a02a4b6180888adb01749268b55036e3c340568275003600a40f480df25a2084caa880972a650e1613a85350bb501762b68d5707220e1416381b7015a01dc1ef802903c6190c469949d09123a5404480df0f061edc4b688b10cae16e43cd93e30de21bd43a5849b087a163c2978b2d154a0d0c331822b00b9195eb25865180be0a9a321c56d1aae0e4407183df0052023432186f70dea1c8c10986f9080e022460a965a8c8702342b68d5701c606dc05683df0052078c21c84b3251e022481d855f0b7202e431fc49b00ee1dfc31a8a55165a186c9e189ae8c6b1dfc800456d81c63852244c7d1293906de056807700fa02343bf83df0052327c29280e31c1649341d1917707921c6c3919325042606dc20380890f6a25b45f288b10546176c8bd809b0936134c33580a90b1e375472042a3a22a0232109d4570d0502b629b8075007a0f7c01484150d0602b42da84b71c29046e003953c815b00f40448537140e046c046877d0b721774961961b1d4e0e8c3c9895d178602b2014cc9d005102b605487b6805300a405680e31afd02b60568213080607a401482e503da349415184890ada18cc61c829d0316005a319c19707b915b6109840305ca360c2958bf48547377c13a8b96815b084c20182e5015a15b415182e11bbe398c13a945703124db45fa80eb9e1a03aa151c02904260b946ab80ad080607a407182ab19b20a8a2b6c02905ca4d7c10980ad08060b94244856d067e03fc6f58b6503120a7400b456d8426100c172852b0ff20db40828555a6ae070c983452b840201fc6f54489842607a403b808d08060b9463982430ff2360c96f8e0f06820db42878dc51a1e07f43b883a32c8e1a747228ac52626229478140ad880607a401487d126e61224056949d0e7e4ddc7078c732685084e01482e504264d7a155c0e30a55084e109808d00520b940f682ab012e31b2155c029042602342aa8a0714320aac370915508220ffc459850f2a7d1556155802905ca084c04681ed00fa0254044807704522b143078554845304948b88d29045115561558213011a022403b87830c6615b431a85548adb25c46b3802905ca07b403e87a90ada1c4c11481248c6b0b941e7838911e60cfa319c8e9209915561558213011a01f42aa924d22e204922aac213011a01f403b80890f060b94826897112ea359c3fd856d074615541d083df1de2297a2aac555005115b601482e503da15b2155c213011a025403b80890f0600a4172822b048608043b585251ffe0aac2e8863311d2115c4b689710df22d544588d67249a04fc2cc849b227a1bda319c089159e2aac5ba8ad68ba31b5c3688acc8557084c01482e5011a090c0f68c6c84270aac109878901121744b6487db1d9a59542bc8d448ba31e241098908883737a43c883bb14b10d1652c90ab15810aae3c48b3504271e24044807700520b943b6841b055618cc2e8834506d63fe45538eb90e4618f475d8e0b26be54cc5a38212868b17441a24633812e00a2155c1f1000e106c3c4808900ee296c5668bb10d8e0aac6a489fe855700a437c8e4519b2038c705920b25ba0aac3a545d180521be475d8e4488371bec044824f0d0200a4320878900ee1e0c2a1876d08362aa42e886d727de26a475c953d0c7a3364071897711d1106e37d8681005201dc3c182e5068a2ec468286c71ad652dc06c83a3078e08247d1928d25d10d163c480770f0600a4172876d0a9e055c31e8ebb0ed654cc0718f0d0689055e64090f8805300a4046803f0836055c319863514a518ce0ab841b03ca18cc1b5925b08de499c7284635811a001c9ca415782ae00a40f28077011a00fc3bf8d7906d6294ca3a8115152d106e1b68d7902ae00a4046803f022a284a0abc1e5005202340f48e73007e106c31a840300ee1dfc31991390c7e09246c1815714a651d454b441b807e01dc3bf8ca30f26106c529463f805202340f480a9007e079468a8e7300ee1dfc4ae8967115e)) (q (ReplayFast.packedGroup 6 0x38a2007c00f011a00fc02e899503ca01dc3bf8e730052078c1bc8d1501522a440558a530592328c1dd83432002258c4ae8c3319f621b4457912303de164c2c7809d0fd60a7a055c05d001e023401f81e5152a2a442bc8a3b05be4ef41b780ab0196260c4e540ab80ba079468a8077001e39cc04680a90efe00fc05583a30f262574457858f093625946b38963189245dc54a8029152215e451d836f0bfa327c21f843b1f5600fc54a8a910af228ec05686ef09ce1c8c28b86d7075902b60f184df23aa2a6424892690dae01041a5825a81570174007808d007e079468a8a951ce602a4548857914760dbc9de82df015601dc3bf9305062a0c4c0658c9f088202b44ae88af0b2604fc1cf839b04da22f403286ef0e1a0892056c00f011a00fc02e8a9503ca01dc4858faa8157003c046803f00ba2a544ca81e500ee1dfc739802903c60de40449129234631c44b7896d18de2f94458879319460e8c1de83bf14a60b7c68a93bd1522164c2c78579027e131451d839b283a201c1b78415106a230c18a819b0196054c21380f5094213cc2b7400f801e01740f280770052078c05680ab0b721ea441483a30fa202243c183ed18e225d43fd89b68157003c02e81e5015602cc3e88d0b1e1232ca059c0b3015a01740f28d1500ee00a40f183790eda0224063c78305920d0c6388c03293634044b7896d022e07d443c88b10b26163c04f81a508661fa441c829f0772054a059c05d00fa3ada055c05d03ca003c03e80291d6e078c16480b30fa21e941d180aa815b01740f286091d2a32f43e888bd0f9502ae0f182c91a2a02cc3e88b19015a02ac54b40b38d4a031a056c1e305921a9468a8b19018e3abc0f180ab8cea4584a37400f80ba02ac414870b00fa02b45aa8b270b720644014818b016607940a084dd283a1dac292839f0dd2037c5c485d1251e13a465e8609089a0f7c0ca81710df201dc0f18d0b01d6109c08580e11d92003c33a82d510da21047c888eb2ce2164c2c7814d098231fa075c02903c6017403e80ab105216e40568b55164e05043b5870b0322062c05981e509ba5074292839f0dd2037c5c48cbd0c12342c2e883df032a05c437c8077013202c400780e18ebe3e6c0708aa714b62cfc1a1823514862de4443813510be010412d40e1910240aa007cec90cea003c5ab886d224e2d345cc82d327f62524506400f91d6163c075867510863e44487842b0982003a06fc1e5005201dc0f180890f06037c070815d221a078416480c682bb42c423d414180ba050459380ab1052062c5aa86e9073a22f4163927f03ca01f401480c682830b1c055805d00fa07940148141018e1f2465e83911bce4a3a0a0c2ed005202b45aa805d015620a4593818b016601f40f286c5087a1bdc139839126e60382059c0f126a20e72055c02900ba079403e87d101560bb416380ad018e11d4370929081571f445aa802901561ba484e40ab815a2d5459387d100fa01740f280290156021406f80e102ba0e6a055c79b164e2d54056805d016609cc006815902820bb470a839b015634ea0a0c7d100fa079401480e183c6038406380eb85923ada070c4752219031e03b80890f062bac0f140b380ba079403b87d101121e0c01481e316aa02b403e92d10dee126c220843d0ed602cc1ce813f1a2a3a542cc88b112da31c2059c2c703ca01dc04487830052078c0598081221a2baa059c2c700ee02243c181e318521b1457540ad80ba07949c2405d8052017405687230166149429b807701c6377c7318189027e03840638489164e02247ff917b0f06181424d8fcd12d9031e02e80b301c614dc06380e1011a02a4059853700ee1dfc02e80e31cc6377c09f83a3028214940568723005203ac3e5808911ba25b45f288b1054613bc2cc40eb80ba02cc0718ddf22ee038429b8385015a00a407584e30fb61cd42b1831104960492075c05d0166038c731853722f6377c0c48017010645141c28081015a00a42b1830d06221de409286b70499038602e80b301c6398c29b8ddf0312005c0d983850282234c33580c722ee137c269917a818f398c6ef818901d502ce70a817700ba355c1cb80b30dea10e40638bbb1f81031e0bb8d57072e02cc37a8439095a126c5038165027e031c2ad8077015a1c8c2dc86030912022474a87830b2a459c3d940c782ee355c1cb80b30dea10e42af80b9050902ce0bb8d57072e02b4391805d00521be40638bbb09ca2c9c059808d0b7206340f4905101123484070965a816701740bb8d57072e031c5dd82df164e139437c80ad0e4600a40f180b90ab206340f4938f0165063604685b90152180c6908cf282ef02b402e8e1502ee1ba41ce82990a6a156c22a8f5282ef38546ab821302ee157c22a818d00c905de503805d015a38540b280770426355c16f82c7084e1c8c01481e3017247bc142828b011a02a4160877f036e09b43768065097e115471b855b16d611942dc81770e6a400452d8a5d0d9217b20bbc4650e4602240f1852f011a1dfc3b688dd12de25b469087ed18de21b44588287280a15bc2c98679022e03d40bb8b14836f0e7437a8b97036d05960b28b3a8583355c16f8a5500ba0a2c046802903c601dc49e8634851752745b3879f1bc236a2142cd5705be02b4391802903c607a4469828501670224518807711a607a494180890c36) (q (ReplayFast.packedGroup 6 0x260c0038ac301ba003c015803d00ee1e1c089806b06c2043456086751d8e296408d8f7f03c6045c0a0823f0eee0ff4562414185ba272c709802e82371f4461280b281bb001c54a803f01b9045e5d084670831044e0038d7915861d8403583611342003c01586d1022602241f38f3d1a7e25bc4b8897519ee359c3fd86ab0d5a346c3ab841d084608cc27684cb124a073446f4113800e00f403b852f1549037684b808c8167003c015803d00ee1e1c003806b03c60d34168895f15862a943e8805d16322b0433a8e2680d701ac06e87d1000e003c05980e11585037600380dd001e2e52085c8a712de439c2118c0b0b7a08b206ec0071482475406e40e1a89e2b1206ec0e100d6037400380e1152a000403b8529001e00ac3c3806b15861b44520836f134231a456087d10cea022488783e70e4a34fc33882dd12de25b44b98aa51d2a33dc43688b117923524642889f224a408cb0982d909961bfc07289e11392271440a81cb104103860358007148235bc003806b001e00ac3b68a5901c22b0c03e80b3176501f603e8ed681c3003c0038a4100d603844af800700d6003c015810b15821b748fc80f28217001c52c8355001e00ac1d296212c150386007802b1d9a1f44079406b800e2904007802b011a038403588a51586475452c83550216078c1b6805513f62b02085c00f012600aa035c0071482023401f8a950d4a003c07088831a9e0db48eb80eb0d8e003c0158781000e260c035834481d7475c003800f027a0364a5b87d525521a12070c007148200fc54a800f00562f940368a591bee0326b538ac08167001c52086a5001e02cc44196dd1a9d02ce60e87d10d4a001c01e800f00565b7402e8b1918d22b044e38a58812b1f4458c4007812a00fc003800f005602cc52981e9011205e4a3540b3812a001c0f4878902250276007802b03c60b44879407d8e4a5182003c0950f1207a4007800700fa02741a08d7906960d840f1812705ba52dc6b580d925520a546f98562813b02540f48089000e02746bc800f00560eac1f387810cc22b3420e96e728c10276007802b012a0eac0f4800f00fa0dac7be81e306de001c01580950f02022410187810cc2024c5218dad114d01f6003809503d20224007802b295a01f46bc83410aae1e0452d83e70cc101f604a878903d2046a003c00f005602543c081e9011230b404b800703e2078202ec00f0fa21e62014c1fd16d9003e00782110166027402e8d890d0200a44cd81e30dae03249fc82ad00fa01dc5558a5f0a5e0382064c00f042202cc02e80291232078a059c09d001e2b5a02ec09d0eda02cc5d9805d05fa2b3202ec76d01662ecc0f4800f158a042c01481e306961db40598bb3007a01dc02e80c9011a16fc075809d001e37dc27c8a5e8193003c3e88717159d01763b680b3176607a402e8eaf007e58e404640b3813a00a4007899b03c61eb4064808d012a0ab403e80b315d60324046807d001e00a48e581e28167003c555876d06f200a40f1800f019202341568077013a02543d68e950a5e02cc06385b918da2b3a059c07d0165032601481e307da05044ba87fb019202cc1a1912e8193045c064800f1c8a02746fb8dd0822f00a40f183ed022e050604e800f133641aa08bc03f001e2a6c4b68be5110a16e404e8c6d01d7003c56740e185922f7206ed63909f5032601f805c8167003c52f409d81d6032404e86f90166003c01481e306f21db4722808d012a0ab43d487a514be01dc2dc87d1158a02243078aab0a5e031a064c6e1001e02740758e45011a1be406492f10bf21e8c01481e30fa202244cd8211055a01dc04a8ac50c1e1ecc4ba87fb07461de41a083ed08390276075809d0c8e003c04e82ad00ee084406e80b3133600a40f183790eda022474a87b312e2359c55595810a5e031c01480dd001e02741568e951336084404487b312e2359c03b80b30192078c2dc853101c2560416483ed0112003c10880b30192266c01481e31af21b841a08b710456104436090af08ea020445982ed05563d9415c409d81ba027401e8b34813b01dc0648d790682037404680a90166003c1088543133600a40f18379158a2aac20d85bf262614bc4b1895d114a24cc91d8879115e56042c982c9175621b41dd8f05013a289a06ec0c9012e037403b81e90112003c10880950166055c55540dd8192234c0f4800f0a6e17749c7860b140e50cc51087190c5210dc06e903c81670324007807d05be02340598141022e1f8403b41418df2391436e82e2822f003c03e80b303d20224014899b022e52444b68be50b0e02343708791074605042fb8241071a42bc00680f1218d050603e808d001e032405981e9011200a40f1899b022e52448ea8e47185a0fb40bd85b912ea1fec4b88d6704221d5409ac9ef0845045e05981e90112003c82740b3a3aa02cc085c00f235d03ae04b80c881c300a43e88089001e0844156899b0c0a25bc67d91af19350326064805d007e037e04687d1012a49fa064c05d007e023401481e30112003c03e81e500ee14a41bc876d019216ec30780c714bd032602e803f012a02ce0078ac480bb2a6c007c05d001e168c0078095007e017454b81e903ca07fc68394750226294a056c27321ae405c1d740ab90da165c0f784330fd102760ba809d03de10cc3f487e31072209c14f80c907d6) (ReplayFast.packedGroup 6 0xa5c8b28b8d045630a4231850715b60a4461d891b18361a2c222848e80bb059c0b0853d096e07e4b3c918500ca12940064055800200f429f81691672007437c816720ce1d6c572804d153e499c8c4913e809b0004a38403f800251ca015c7830b31007e80e8a4a801f000456f4007a5ce00060528007003e025c00f804d0002078c1a5800f14b6022404687d11712297a007c00f005600040f183a51382007c007802b114a01b4323808c803f007c026800f0056000452e955f1daa0bf4b3e401f803e00fc046401f8002078c352800f0056001c3e8805d1c060e8c4b04007803e0154003401f814a037c052803d003e01da003c0071a150156007802b014a00f403b87870f5a3e0402680550d4a027404a94210ae2507a04ec0a5007a01dc00f808c812b00f40008007012a0172044c00103c6003c01583e1009a1e04a568660807f00040f1804d001e00aca568960803f00040f1800f00560f843c3804d00aa00fc2df893914a50006026800f0056007c04e800100ee34543c380a90112286ca0f4089811202a4086800f0056007c04e800100ee1e1c68a804d028e5082054c01f0165027600f80070c0d02262b88054803f0134007802b013a02248eb8ecd014a00f403b87d1011a007c52e82fd06aa27ec566401f811a001c054804d001e00ac3c3836d003e260c2a7401f80aa16fc007802b17e6257445789651ace258c5ab87870d8e14bc7e885930b1e316c0a78151003e0b2c436867b0cfa1fa43f2816b10d23ff4405401f80aa16fc026800f0dc6296c486832d098210ac00f408981c20154026970f00aa03841ae80eb00aa003c01580891cca3bd464a40eb81c2011404e800f005600f403b87870a5e399c0758a451d8e290a075c57900a90386022809d009a0154007802b14aa28f41d28979114e399c43c9058813b0274052c00f0056001c02680f2813b013402a800f005600f403b878726b6344404b87d1011a16fc2a7800f0056013471789670ff652b402a809d12f228d204ec04d001e52b40158e2f12c6519402a85790a750136026809d1ade045a04ec09d00aa41a408d406b807a01da026c04d2b8e0114026809d00d60294324805d02290296052803d01c201da052c00712110136035809d15ae01ac0898077009a150c075836b05ba11bc05291fd05cd044e04e806b000e00f415693df06d6044a026c06b013a4ebc4cd8055000e003c015858701d60dac08d8c2517621b1c09e87d1011a4fe42df82db0f2a258c4ae896716ae22bc3fd912724a61a343458209088a50e465c80db26f60f6c71f827d0a4a038c02685930b1e079c21584c113c104f604e821106d601ac9d7899b00aa003c044860f0a0a25bc67b86ad04562e846c181c1020a050208dc09d153503ae0f1800f00560f84723800f0056078c168809d00d62de4443891f275e08442e88d02813b027407580b2813b03ac035800f008a399c04e836b184a050417381fb040208fca1c8cb901b62d1c23e8bf5020a55443e883fc813b01ac07580451cce044c0758e4700d6001c007802b0a821f440448f7d0f0a02749d6411380aa003c015808d0f02044c01e80770b7e046c4b196a28237078c007802b19f6366c59e4113800e02a4007802b0f0202240078f7d1c8e044a04eccfd0139044ea47809c81d70dbc07581130eee1f4408bc0d906de1de4003813d001e00cc245908b062e4aa42b1411381d600f403b836f00d60154003800f130631a43e8858d011a39cc01f8a970df60cb43a1820906fe3362075cc3501120dbc0358007001e044c2f48e9501d635bc06e93bd164e016492d94a71b0503ae003800f005602340758e732481044e08980071911044e00781e300d600ac044800700aa35bc0008d151d2a15142178ec51531037602f80d5292901ae06e876d02262ecc00387d1001e513c0358aaa822701ac02a811305ba475451e8b8526be15fc548411380d6044c8ea8a3c82270154007802b03c60d2c1f387ad204e229c4518cfb178640c490e851c81c3023402a85bf03c6003c01588f917e503768ea808d00d60154003800f005628f46bc8d1106820dac3ed81e3007a35cc03b406ba3aa01ac059c007272901ae035803d000e14dc00780b31c961dac9d2874f0bce2cd2059c007007a0ab459a406b812e02cc035800f01ba15043e880891efa02cc0f18055001e00ac5f0896f0af225d43fd8cfb23aa1b847238efb074d037605981e3001e00ac03b878700aa02342df88f92d4502ce8ea8d0480d747548a38055800e003c015806b021a015455280dd06d6078c88e8cfb114e024c04681130fa20384059411380aa03741b581e3000e003c015806b021a2a9488e8cfb114e024c046896f01121e1472e851d2a263a54391881910a64e5206ec007001e00ac079800700d604345528361008a0374281838281bb00f403b852f001e00ac3c38a59074a5884560821528ea4ab4562808d07be1f448858ec71585015600380dd0112003c01583e70f0a01546bc93ac80ab01540038e7f001e00ac06e808915822a941f3806b06c204344b78975189221e467d87fb138e447420e8a5907461f5465c820904aa08ac5d08b8b05ce558a02ac0dd0112001c007802b07ce1e14035836113421a0402a8ac31e7a4eb4368897112ea359c3fd8d1b0eae107487392d909960eac4f840dd9af2)))) (q (q (ReplayFast.packedGroup 6 0x1dfc941801d0e6a2b6c0349457080e29e40528001002a4a0c03b877f14f2007457280b328ad037e000801500ee1dfc941801d15ca01a4a2b8407068202b453c83390167040400f40ad80020d3c57240a98002005403b877f15ca113c2218539281d0296000872315ca0ce419f83412c610236000801500ee1dfc3409283003a1cd456d8ae50d9e1c8c2f2891f12a600da044c089002a01a416f82e5011a38da04ad3610bc9023634080152506007439a80770efe11149da408980021a0400a80770efe4a0c00e873515b62b94367806928ae101c0cd873b0e4626d43af875d0dda4514220808907320e747c282df027e29e45318aaf069200dc9b1895312ae08e411d891f0bca2d0430a911f10362d7c54f4089800212b400e801500ee1dfc941873515b62b94034875f074645dc5318359257e253460e94ed05f1015e37880570ddd0136445895728ed00de00080770efe2c2c572401d8002005401b80690de201341c880770efe0074572876b01c6503a026c01525061f3c000801500ee1dfc5728069250600dc37882730c5500de00a80770efe00dc00086db15c900de000801500ee1dfc557928300d201346048075206a2b941b18171006e1b7c0564037800201dc3bf8ae50ede255c3fd894b165e29e494180690ebe01741ef8407006e0c8c5be800d0aee03dc2748a0480eb0b9420196bb00b90136000801d002a01dc3bf8ae500d24a0ca99804d08064c1c6a5805d0fbe020413990c10cb63e140b6829900ea0f72026c089002a01dc3bf86f914f2013402e92828113005403b877f0df229e4026953300d202041398b47026101d60a1940e80bb00043e4859b0f9d0156000910b0b364d52026c001002a01dc3bf8ae516b62b4c034928324ea1d7c1ef8405080e0034274834f28ee254c4a58d67165e43741918aaf01ee013449790c4809b00043af94cb15c900de3af834f1f4d0076000801500ee1dfc57280690eb62e3c90586f909b200749269177227e005400d806904ea4b445c792831b8e007492680770efe482c26c917714c60e8c28483df05c229e46048fad0456256a00ec001002a01dc3bf806925060b8453c8ae51b8e0d3c5c7801b04ea4b4428483df24161d7c00e8c091f5a08ac5998b04803b0054a99883e802b00f429f801d02ce0054176816904ea00dc37b8da12416491425a9287082900de01e853f003a00dc2c3801505da05a43be804d011a1bec39190c500a901360b381611a1a013201bc01d007a14fc00a816905da059c0b08089006e01360fc917b0b5a017201bc01d011200f429f8167002a05a41768161006e017437385af264a2c746ef82990b52013202ed259132601940068ea91cf100de01e803700ab00045d9877d15c900de29b80370efa503a01bc03d2a55005603a8001007a00545d985870a7e007402e808d096e167c59c86f91dce504c139821d0ded00560008587007a14fc00e805d011a14f425b801b02ce1d6c3be8ae501122d6459c86f916b600dc4a689531836247c3458445088639bc2328015128a09cc1d78ada806f000401e853f003a0174572808916b6006c5ac8055096e059c3b780370682018c136961b0a2608bc00a913b2bf60ebc19e953d06923952046cad30efa04aa026c001007a51442188a130efa013203ac001007a007425b853d0b5e02243be8b50806f000401e853f006e5a0497f8aec806f000401e853f003a0584032805d0a7a12dc0b3859f1672138c737801504e60ebca2880370efa01341ec8a9e806f019459c84e307b210c200ec03d0a7e007425b853d014a16d43be8bb305422f5c25b808c803b000401e853f05da00741cf924d04da419cad98b60803b0004054803d0a7e02543be80b3007a14fc05480950efa2ecc1d18a6501c22e3c90580df096a007401b807515aa082436c8daa81c300f429f80a9012a2c6c07082ed01d62d643fb8113218200340e281c30c01044e00087f716b2419c01e877d14ca2ecc1d182ed0b0e1d7c01b811300ca064c05b80e50386003413983a107be32bc441888b183a255c17c943104121b641c5812a822709b414c86f081d702543be8d0c81c300f404a877d176655fc000803d012a1df4054853f01670f1c8bb83c9095e0bcc5d68bb4812b00f4054853f01660f1c8bb83c9095e0bcc04a8bb481bf2e3c73184b5250d02ce054803d0a7e0bb405980de80eb00f429f8e63024a01d461440df80022b94a079051277502ce0c9900f1e1a0e1c37840a9807a14fc17680a9096a1bb437383a127c6003403ac075000200f4a39877d023d02a601e853f015216dc2d9906704ea1bd429a924c8153000401e853f05da02a43918609285a2ed42dc94c5045e0e6c1d1800b1e9902a6136839f05321bd2052c03d0a7e12dc29e8bd70b6a0254046c08d2c3502560008ae5298a4b0ca08408d8a2609b4a3d8299073a432415e8014811300f429f85a5011205a402e96b7000200f429f808902d2017456985a502ce2b945ad808d002a1ce415e918515b61be42728721012a14d4af695fb013b1dbc1729566812b1d6c4a689531836247c3458445199d0236000803d0a7e02240b4805d15ca2d6c3918ad30b4a05843ad8511133e1114270806528f61be448840898002169401e853f02ce0584574875b15ca0bac13a8b8f0dea1be42728535003a0194af68ad316b6) (ReplayFast.packedGroup 6 0x349a112c7830b7908760128a108427009c5064211975e044a102c34323c5080e17287ae83ff116406641ed85d607b20fcd64301bd07d636d811283e3244c08b414b8e1e052a0f7c6d9176507a617480e283cb4f3c08b41e39c6a03fa0edd39f01d5073663d811c83972bec07f41c595fa03aa0e1c5b300ed061e2db807682df297c1b28a3500020d0401e9457081604040ed889506720b94069816f030e04da0ddca6306b20452000c001090906de0008ba28367000419440478002011a0d2c00104c10656000916e832300045ef418d800239320c5c0012c2105ee000968882f30004b1141778002444a0bac00128bd0596000945082bb0004a29415b8002105a0acc00129a5055e0009392828f00049f84143800231020a0c0011af904f60008374826300041bb412b80021f62094c001158d047600089b0823700043ee4117800229da08ac00115c9044e0008aac81ff000454e40eb80022982070c0011491037e0008ad8819b000456840b580021b92059c55b088a4b12056c00115d902a68498b111f6d02665788d46811b00045728a8d25f22b4a03fc001007a2b945458e8f003e35845f94069807a361c0e2934f18520ad47d683af087a4b4200fc001007a01dc556852f174600145728e8f0b1d007617295990f89005620182e5007a00740408015067e03fc15983990742056c0c4816c802b0b9400e876b002a00f404284030a1e0acc3fc834104de01dc071807e803b003c172803d08060074034852b0ff21dac00f8369011a309a00fc00105ca00f4201801d00d214ac3fc801f03fa0ddc08093ff25be0262052c00b001d026600a93f9001e4ebc567903714bd0236684811880d30ac40348380803b0b943b582e508060cfc01e808d0492080400e829d074102362018c7301c6100c17283390682005401e807700ff4fe40028ae10002393454d800f0b8a347200ac40305ca005419f807f1bd63e1461c82b31bfa00a43b586a1087602d203fc2e50806005419f807f04020acc1c782b080ff0b9420180150672023414c871f09c6026463980a500fe1a7a046c015011a0264052c2e508060cfc35b824500b90266000801505ca100c1d0818907460ce41a0833f15c200f414e801d02da092405a808505764ad498387df0cb62bdc04c4095800248ba046c2e508060e8400a8339007a025414e801d0119026604c800e812b0b942018015067231cc046c69d00ff0c2c72b401588060b9401e801500fe0e6200ac00105ca00f4201801500d20adc6a582b3011a0e6c1d187f9260e2b843ef865b00020d0401e80951b2a462c56f8099800a2c144a68be505521e4a04ac0010102499c1bb8143245d023600a803d11e6062cac5813f05ca100c03482b30ff20d0415b93070c122b8403b87ad000a462c7c0800f160a253445882a90b2501a6158827900be23ca00ac40305ca00f400f826f0029007e9b6801c802b0004172803d080614ac3fc801506d2007c8ec8554803f0b9401e84030a561fe400a83690209005600f934f260e09a4172803d080614ac3fc8069020204a400a800c80d30004172803d080614ac1bb87f8803f007c6e2803780021f7a00fc40303864ddc02e401d873204741d0401584a618cc1028017187100160028e69007a4e42002c0010eb6005403b928300d21dfc572801d0e46515c39a840715b61b3c0028ad31812007c01b82e50112298c046833f04561ab448f969c811b005403b877f250601a400e9457080e0014569801f006e0b940dd839b08a6005403b877f2506007439a800515a63024350801500ee1dfc9418069003a515c39a800515a6302400f80370112006c14a822281130b9400d840719b22cac21d86a100b21fe41858d0e806f000400a80770efe038453c401f8002005403b877f155e01a4941801d28ae101c00f8e6305da41c4572857b1496503c00580e3019a4c4200fc01500d20bb4941801d28ae06ec0b18001002a4a0c00e873b00d201dc3bf873528ae101c0028ad3181245ec8a28ddf07462b6c57286cf0d4208240fd821f067e1b0a002c001002a01dc3bf9283003a1cd456d8ae50d9e01a4a2b840703361c8c4da801f0df21ba4044936d014a29e40568095155e03ac046800508d600dc3ad894d12a6306c48f868d137e082442e4095802a01a4941801d28ae101c00f86e901120e6434095330532019437380988113000400e86e70df2025400a80770efe4a0c39a8adb15ca1b3c034875b011238dc4a6844523e1007e00080950d020054941801d0e6a1b9400f409d85da140204cc0a9012b0004340801500ee1dfc941801d0e6a2b6c57286cf0e4611942f2891f12a6022406f8001002a01dc3bf9283003a1cd456d8ae50d9e1a04391846501290226000801500ee1dfc941801d0e6a2b6c57286cf00d20b7c04e401f8002022400f801500d20bb403b877f2506007439a8adb28ae101c5728099014a0d3c53c40998112005403482ed2506007439d9457016602640b1815922f61e848a284d3091d026600a806925060074a2b84071cc60264075c001002a01dc3bf9283003a1cd456d8ae50d9e515c0cd8723136a2abc9b080ea803f000400a806905da01dc3bf9283003a2b94a2b936d04ea494400f40eb966e2d02044c0890166000400a80770efe0386572875b2506007439a8adb0e462fea059c01500ee)) (q (ReplayFast.packedGroup 6 0x15040f485f10fa62ecc0bb823101b237242b18769053a06340898445135e25bc4ba8b570ff610741d187a9130a481a118c00f0a8207a43e98177176617c408b80e1026608c41e583d107a606cc296815505020a7471987448463006c9d2964b01b60dc20f4c00f0a82061421c811b028208c40f483468463036471180d90f5a04a406681170f521be401992070ac6063410484450d22245c60d88610ff624cc9658cad0eb2370411882350a3224ba21ecd570b9e0c620c2c747001e3ec40c2874120dd10e61b1834b06c20384a5b80d91a260a548378da91c3910c62f88bb308622b54585894d183610dc3d486f91e9d10de60e83a319da02e42b1845b25e2271c547443185e22b8c63e8bb30e16117c1b9442f84860b9a216c29d08363f0c03b82e309aa4cda20dc29d0ab910661f485d6882f11449eb441185461bd2205c5c51af5102615486ee87fb01b492b43f984e62d2a128c53304a21fa2001c00302a50fde30d8112872f46148bd800d05420af4174431b855a0c6c8bd839687bb1cb424a43a78e6e0e9a1edc6ef054601921ecc0f701ea011a05ec11d1026011c05e8806877348dc2978112814704fc05143af85420b8a1d3c2ad0ddd0e763808808872f0adc1508395855a0aec174439385620e4614e8af6871f001408a8adb037630421c6d2f301cd0e2e3f488ce86db0ad41b6438782d20b8a1c2c36916510ade15982b700c90e0e0b382bd07361da41714381856a3142131c29504c630021bfc45f01be1a840d2820917050dde3d489590ac10dd61d2852c86e304f418a436d85420ba21b5c76702d100a6841941d00510d761e58ddd17fa53f444c8318866304c419b432f8ae2044a138c2e92a1201da113cf491ad2573417141d381d6045c00091e0839f14cc405414983a6073c57940e986aa03aa052c14915e5017e113805f01d228ac39f93350149089e074805f014a1f4c11340e980be058c0748271044e1f2c3e4937716560502138cd171456102c39f92f727f103a602f80e927f2102c3e0840925ed091617380b1067503a60b1805f01d20914138934f006d09c6074824319b2038c3e7873f22762cac04a40e984e203a49fc427185ba0cdc1b4809481172c144a68be520e639c202fc6f902c60b7439a86f100be49242048fc704e2133c3b5405f8df21cd4197805f1a96100c02b8bfd006d017e39a86f119660b74035944f006e1dac220805f145621fc17e808b2a29017e39a86f119660b74285931b095244ac93b95ff0bd6017c2ff432f8df21cd43788cb305ba01a49a4934f00aa00349838509225649dc6a186c5051a0cbc1894227844e1f2a0b1c16314b603ac03a816f812e593a0b1c0eb0662296403a86810daa05bc1b88b0b129a254c5f28d672b021d6427881631312001482d8a6282df0cc452c807514be1bec0348a6282c7297c034c7350fa64cd4034910a828703c412386f10dee006c388850b05f904be26381cf0ca6193446f889b0b1d01d60a18a5f00ea296c07581631616253409783f700d6509c0b78a511b2242141ae806a82df04bc3e9867282c704bc52f80eb0002509c005412f81d60d8c4c4807501d6297452d86cb000a298c37d806b052216fc585894d17ca254c6b3891f263e336a03aca5f06da03ac52e80750002293c5868a5501d626240d54075825e29441ba8a63000a0db41988a5901d6071452e898900d6100c17280750e76515c0b78b0d129a254c5f288b11ace3ff40b18a531aae38540718ddf1fd62c6c1ee903505fa51ea0b1c40300d614a42e290ff233a364c1d188071872377c461813f02c6164c2cb8427234104be1ba8a6301d60714035812f14a61714986412f93120dd453181c501d60cc452c8a5f06ee0dc46bb8a5d161a25345f291c30df216e44ec8a4f11fe0de4035845f15ee01241b5918b0d42158c62683d501c64b7423d82fd04b21484729812f02610dde1988a5906ea298c52f898901d607144ec8a4f283218bc32d87c30cba462c23d845f09222ffc02243758662296452e8a5f0fa64e1c1d18cff14a2509cae8437186c603aa1b6c36d14a90dbe2e2852917ca22c48e2436d94be1c8c1988a5901d60db481a857314a617ccaae436d81d61bc41b5857314a50dae22f89e286630cc4075435d8a5e29521a9c0f706a50d3629490a321fd0d2e1b1834b022d0d261218866868b1d4c26587568687077415b866a867b0a7415882e8804f009c24b419f833e22e2199c6d11a910996285826480af482c02b40679cf6019a194c40306e10c6e02f9678802f161c00b416d8b0e05b218bc587184d0bf62c384b885d7161c25e40778b6a01da174c5af00ed0b8e2d8807682d305a403b415f82be01da16dc5ab00ed05860b0807682cf059c03b42c78b4e01da160c4ab00ed0af63168076857718a403b42b78bc601da15ac5e100ed0ace2ef80768563177403b42ad896a01da155c4a700ed0aa625b8076854712bc03b42a1a0ce01da14ec53700ed0a663c4800516410a5e3c480051bf50a463c4800516250a2e3c4800519450a1660389ec83e70fb40f9426f8f0611e2134c3f90859067e0cf91ac84c31d8c5bc425b8efe3bb2129c77f247509363c1858a849303dc30a421786b2085a120d13f022908feb5480cc84774d4c08b423998ca0472033c74700cd00f601e831a8467008c309422f812e) (q (ReplayFast.packedGroup 6 0xe7c04c8bb301d6037c03e852c81330a7408c8ae30b06186cac7407783a6038c14e803300ee2ecc0898147019a00cc2f88019001e035c06f8b75045608a2041c2091bb501de01981d301c60a7429280190be2046403b80830132299463e8ad502062a3c58586d5074a1e1c4a688c9183a10c434390108133039c30d81070a0a25bc6098098820f186c0248243031a0d8c6a388d912961c8c5e186c50d7e26bc23f819e810701dc0e98119053a0d8c0f0894b178615ec0dc407783a617c401980770106299463e8ad516161b544a6810715c5020e08c803301c60a7400c85f10f06186c04188e912de304c04c80d78066090c11440838c361e0c04185d12096035a041c08312de304c0c68d468107090c024812321f2158c39181a680ef074c08c80e3053a17c400c804900660d8c0ee8a6515aa1b545718077010507761b181e112962f0c3c1861b11d207720f0cb0b03fd07761b181dd0ba2563a0eec01b048604c412241d38be20064024876a834f331c23f86be833f0f7c6a841238c361e0c826832b135d035e64b88d8815f0f9c53f4087935e1e0c5e38aa880cf29940d38a54803300643e985f10c762f348d6806b054e067c2b1801b08be116c84089d300ca1c7417e818f0cda18c4a2b8122809b1e1c00940198066013408b8bb301d6006404b82ef01bd00660438033009a03ac08b82c902262ecc0bb811d003204343208543019a019c14e80e30f06186c6af81e7180619dc07a87e511c61612033c03301d62ecc00c85f1127e076c05c80d70a5a592c0aa8785074a0a340e9929f00ce21d2043c00f009b006401980010be201345328a7b0592021c56a8ae303de2c2c4a680af020f10dc218964b088a3b72057c1e1010f48b404b845f0be62fb40d28372809b006401980010be20774043804d020e36447be81e1053a046405789ae83c317c449f80b901ae592c1d1818d0181041e019800116ce0bb40ed829d01c604643c1861b04ea23a44b7887918261dbc36381e50ba20ae416492f1020e38720edd49d182e337c979404d80320774043810d006600042f8864114b6076c7a18a55161625344a58957111e2f0c3fd804d21d60a7449f8c170172035cb258b2707464bc41c6841f103e3644a36819d06f907760198001245a025c22f85f317da0a740d2878306e60782043c033000217c404381dd015e0a02083c0b91fca041a043c0330002021c14e8231015f25bc609818d0edd021e01980010be224fc60b92f1020d019e5e1907e809b3d0ca0440198066000400c811702ee2ecc08980eb059203842f88745110633ec60e896f135e003c14e893f017201dc1ba82fa803300cc0008067009a48b404b845f0e1606941b98018809b019c01980010be2077c4a58b2f009a299456a819903de01dc2ae80838ac61114218404d8066077c4a5804d12ae1fec5978bc3129a307460d8067000217c432080831b223df43bd9565030a26bc36a8a5514d629fc10b91ab074a32a404340838f0601dc2ae931d01c6186c47440779f8601dc0c983cd06120a9a03bd64b249a1942026cb2f1786019c2f88033053a156c49f84511f8601dc17182ad0c120af4006804d0332039c72f404d809a0bb4a0e4067806600042f8808300ce117c057856280cf019c0efd3f50daa07fa041c5f1053a156c49f8fc308a9019e4a58bc304622b8a026c29d0be24bc42168b81210239f403b4033806641bc2fc8749006601340338140809b050402682dd006641bc2fc83d307a2116c0aa80830e82158c6ab8711061a0914121820108ad06e651e8a3927ce29320c2ca3d135e2932026c141009a00cc033d06f0bf20f4c3e98ffb114101360a081b900660f2c7be906f0bf207a41e983d1030a10e403381550232077c56a8a7b033207bc02641df935e25bc0ff8c1316150666526819914f5019e83785f907960a74151827100cd06e60dc814083bb0a74113855c8373020c0194199951e32d45584083a0de17e41e983d108b605542908741053a3fbc00d879d09ce0bac285808303be378a033c5f9083500ce01991ad08c900ce0c280330be2002a019c1b90066036418c8209089a019c6898541030a10e48c487a92c96158c099931d053a1be422281fb0236063423781dd15aa06641998eb926d22b34391855309021b120dcc1b90be205020dcc44f0371076617e86f683731134b2580db0f521c4437c8fb10a82061421c811b127e158c099931d053a06e42318445087607f4104818d03b211bc56a8333159911be643869083b3119c17e926b03b2066468c81bd18e5119e8958cea889f46b40a0444d889a0364227846580160612226c44d089e0502231c76906e1115603b8f4905c5113e2f8844f026615742b192ed08b61c743d4444f9cf648b2113c29d04e2089c2ad444d830a10e40834443880e05b21a3cae305032aaca7789ae84632aac3c18996830b10e40c2800f0a8208c4837879f0e920a04a138140850341bc2a0879f0e920384089845b079614b43ce83d307a20e8c16e8bb3050204a40aa81330ac64d6418682451aea090c22b428187ce1e144ed8c368463003c2a08185046217c4a1387a92c963ec45d98133236a1be4388801b053a06e40c6889902263ae4199872301be1bdc89582fc84630614689814083d341bc1e58e7b0e2a11845f88560830b10e40c280cd001e) (ReplayFast.packedGroup 6 0xf2c30d8527023a0de40ae83f10aea03844a080d5022e359407b820906461d8c346415d8f061cb439583dd102620dc0ae844b0b86130c14f855080e7186c3c1801901fe149c0668225135e31c4137807310260f7c0bb88570ffe0b940e980eb031a08541aa818510b63c549658021045604341984185823a306c60e854b285e25a4653804680fb0d5410a894d12a6152c42f823d2595009e03e930303ca01f40c281e10c821b54111894d12a6252c4ab8c1d1ace247c5e18573133229541ac80270eb61d7c3c18eef03262aa435581a309da41920d1c7fb04020fc43dd81a3084508060f796ef2ce2189c47d897e804f266460d86d50f661ed4a36854907e208045548215004e3eba100cc1b183a085c46a86d50d4a064c29489a711be1fc440b88c108e208043b189691dde50bc05f88090d0e170c2a842018a52235460d88c90132112421a868f0b120bda0f6c2a309cd079603e818503c20064073896f182607b498140e781ce1e0c16f87b507be0fb47008cf51b4e074a03ec18503c2190400c899503c62a5c54881e514a60d64585894d12a6252c4ab8c1b183a359c48f8bc30ff6085c87c898b03262c9454c86ab2c2601f43af81ef07de1d5c1a284b083df2c2c4a68c1d102605fa03ec7b328da15a403e418583c21c94395872d030a07bc98187250446252c5e182010f06064caed42238ae64b6c58542018e4a576c36a81930a5208941ee8573133229541ac8b0b129a306c60e854b042a50bc4b48ca70fc907be00c8a971522294c54c835903262c2c3c1861b0a5e25344a9894b0a96217c5e1822518e201cc42b823d27f64b2a0c2c1e5260607940f080e70c82043c00c86f9164e06144b78c1303db15cc108418582e20f2c16f872d0e56089440981ed06820d9418a80d5030a0f7c1ae41ed8daa14a4585894d12a6306c46a8d67224e057422585c308de2bd42a841e583c2136c0738019152e2a44087879b03ca07a64b78c13175d079630d8783135e31c41ef81d314d1039e1e582b50702039cb2586e902c2420a073c3cb05be0ad41c0964b0e260584073941d1c0a0aec00641e1801e077600c93d282bb232c0ae410f85be0f2c628810f0a19067e29682b5074e01dcaff83a307a60f441518411250249ac12f82bd1f72070c08b92270b3a31ca0c9c2b5033e064c15e82bb2456048400683cf02c209cca0e86f705520bb20edc7e90919074e17283cb06ba2504b2541938e721cdc0c981a7857a00320d2c70b08120484150815f05c501460288756833f0ad40c9922b01cd064e39c8737001a059c0e182a30dce4bca009c7850025050e320881d028628720aec97f00861d620a7c6251b66050e732801282471e146d94121964e0f6a073c2b501ce0a8c15492f100ca00cc0b0924c81cf2e3c1b640bd8e160c6c15a8077072e0a8c9784077856a1ea2025c953129618846b38bc3068a4194a368c0e809300c440b403385420e1a00cc0330032012403b80eb0252012c22f8097001e1c2c7438cbf13c60824378872328ae1cf43e0835503360f540908117017a1da419b833f020204c205ec04b00d601dc00c8049006603ac007870b08be278c37894571d0e025c65f873d07aa1f0409482090e460d540cd8121022e039c2968787074a044c29781b717a2126c0d280df0ed63f4c1bb80d3044616e4213827d0b1e23ac47688f110f233dc6b387fb20220c0435590232e2a0d1423580bc8243025c22f81a501be0474164837f046a095442d885918923074597893520223c5c19081210ead046e284910c81cf0b949b6833e81330b34147404980ee033402480df0cea00cc0258163013214b41d282cb00d61e1c00c8129023a174408981b70a5e2324437886d1082246c499887311222dfc7e880f32496039c1f18df90e5208dc0ae84691eaa2782073c6750a5e232448d80e681e71e1c0a7972681cf241c07386fd12fe2024409816b08d630fa073c675119224cc3ac40498066012c0b18355003201dc019804b02c6026429680e7114a216c06680f3001e1cd489c82151daa4b2c1ef822b26aa3eb49bf8e0f00921da419f410787c61072079c0770066012c0b180990a5a039c45283a51382045a073c0330096058c03b80990a5a033460e89c6813300cc025801901e6038c04c8077019a039c08d810681cf058c39a80e705c2371c5c7811707be4a3c2848fad045608542d0411b84ea006c1708f850e764bc45aa847b08b645ec90d80b5091d041e0f6824b0451040e59b8b49064103ce0258033003201dc0668103028203cc06f85d1001e19d4a4e8cdf03b61e7c6d4826d1f0a045c083891b05fe1c8c68141078066058c0ed949d0f3e36a41368f85022e0b2406f86751e5103ce00c804b00ee03ca081cd7f000103ce00780f313be1daa079c65900d603cc6bf873502863eb2079c76b26aa0bb420b84b3251d039e1aa8162809700cc03b804b0a5a006407940d78552105a025c0190096026603b800e80fb152c23640778032002a025c11b293901267e9804b0ed5006601985f1003201248d68329179a18eca138da500ca1c740c98c1e809300642f880330092074c071807708be158c149807d0be612ec9f6806525ea14840fd94c32b320994943407d8be201dc22f8563012e074c0718019009200cca328131008a3f0c18482e7045e064c10086c71f62))))) (q (q (q (ReplayFast.packedGroup 6 0x13c013804b1766044c015852d001e02bc06f87251a7e25c44ba8d670ff6035407c87250a5a0f9c08e86810f120344363833321ce0d1496c89f08057006402580ff0226149c5d9811d009e009c34086410f12031c38580bd00e2043c30d80df0da203ac039872525560ccc4b7896d179221e467b88b10996449403b804309d213ac3a5802b027e4302063c00f0097006402593e8815f03740694077919a233c47380991e2e1c22025c02700320774025801300ee031c06e8daf12962f0c04385050c3602ba06ec70b0dbe3334b8b845d08a65bc441e82fc818f2a4453e861b1dc6399203bc04b0026009c0ee870b009e0ad403b80c7074641bc06e80d31b5e25344a58c1d111e2f0c28280e72b3e36ba073c7250f623dc44a18a8681a70ad438580c700ee1b7c666971725c6114cb78818f01a61dac15082c72186331206ec0192955012e01381dd0e16190400c80bd00e2043c039872301ba36bc4a58bc321f2012a06ec7831522072c14d404b8f0607d458288d9134e012a042c0191535013e1a58027009e2ecc0898177010a14b400780dd135e25bc67d80e701f3432c07540e78a5a034436f817a81bb009c06ac70b056a01dc063906f028d031e290845d03d9021600c80ff0a4e045c0bb8bb3023a009c1bc800f0e1602f4038810f0f0626bc30d80df01d625d460180c70cca19f433d87fb01ea171c2e1912d1629013e00c93e91dc6013c009840f1efa009c0ee870b1faa397c39186090dde1bc406a80870dbe5c5c70482891a86021417e40d58e161bc437782b500ee0a8c156828d20de01940d289e3031e0624a9281fd038e5c5c58484870685013e00c804f27d101ce385922b0de2369c4f186a71f61013e0ee8027017a1e0c0388019009e15cc5358aa907da2f1a038c0270e16043c36f8ccd2e2e117422992f105da25ac286404f817a1e0c5488a690c360fb477187b6804f006408f81e10c8200640138013009e047407f80cd022614b429380711a7e25bc4b6897119ee359c0398341069606340a383610ea61d5c1a280e10df2035406f8675224a408cb0988c900860b641c540d585ba33640cf83171396032c9ac844107a25bc41894073809e009c0388113003203fc293852d1a7e25d43fd89711ace25b445883e7019a04740098641031a1d4c3ab841d21ce1be437f83a300a201dc3d4862309d62d8a038c04f0226009c00981e100321c8c392872b0e5a037c038896f12ea1fec039834106aa03ac1a58cd906c2038406e8b27253e1bbc0cf889908820c5c0658aee80e714b41f38113003203fc29380cd00e6051c16e841d074602541b480dd0626226494f407399f606cc08b886d26de19e4039407183c21c8c29683e7135e0ad406a835501d601c41e9834b12820d8407040d58e5a1cac0a7881710aa14b4732860907ce26bc3928723019a078406a82b503c2037c066831d028e336416e807105420f4c0f38cc7048608f435f84830cd607240da9263084608244538c4925950356396872b029e204c422852d07ce26bc15a8723003203fc29380130c82051c038817101aa228c211857503ad035608b81b30a5a2cbc419884326de01ce33b83d8809f009c02780192bb200640398a7f1a7e25bc609821080e707a42b99370809f0064aec80270032013c548836316162f1453f83e70e5a1cac00986411616255c60987fb00e6050c2c0810a80e729fc1f3805b0845013e0f48019009e15cc0f1404f8032013c30d8e651e81013e2b9804e80e32c9c09080632bfd013e00c8a7d1cca18241b183e7056a2c2c4a989571ace1fec8d581350eb1009e01380cd022601cc06a80eb009e01c406f80e9042a193a038c027022601cc06a804f01d6006406681e10c82064c0c680ff0226149c4b687830a960d5404a810d0c361a944b78c4901ce01c407c831d042a4b2c12e823d0042201442b40f98a4e0474504811681cf25d43fd89711ace044c08e80e707e23ae487380f881cf04744b88d6712ea1fec0ae81130f0625b407f852701cd05761f790e70ea603e637f805081cf057446f404f81d6006407f80cd03c243e40c985d106aa43e40c980df0cea262c293811d0c821e24073875f009e188cb09846b2512246c4908cf71836235460e8871126a15d4925856f03a63bbc40485d9105e03e4a1780bf0aa21a243a9404f823a43e40c980df01ce1d7c3208185114a246c4998c3b009e0fbc67790e7076e0142027c75f1316204c027891717a63bbc4bf8d1a809f204c46586412496068c02780430ead06164c58c1b183a492c77781a32dde014449a8cf70309074e22586fd0d1501461a280508347237c409880912fe112c5a640e7931643e43d9946d122a039c48d81858aca30fa073c8df118a205c33a85271836152c464846d01321124251843481ab01cc00c8027019a078407389711ace334c08740738032009c08980cd03c21c8c392872b0e5a037c0c9922b1b4e01cc06a80eb06aa063407f81130a4e25bc3c180eb189e25d43fd8cfb18922d5c392872d030a0fc48918575042a405487392cb050a214411e418581d625b408987830e5a1cac07f852707ba057610a818481ab078401381130e461c94395872d01be064c9158da700e625c46b3896d116225bc67d8d8b16ae006407f80cd0c820f2c087964b0df2063406a85750682037407040d582e2) (ReplayFast.packedGroup 6 0x7f6002856a83eb004c4f341ef800a21b20f6c005108507a600288c883cb001472f41e1800a36d20eec00518e1074e0028c20839f001463b41b5802626d20d7c0050f6506b600287b48257004c09541a5800a164a0d1c0050b1d06860028598833f004c53c41158026045201bc013006d065e0098a4a8327004c54f418f80262b6a0c2c01315d105fe002837a82f7004c390413180262b4a03ec0050f1d01ce0028790809f004c546401d8026001403e801d134a2b4c52d8acd0ba22c344a6895312ae2f9460e891f0ff60f04027806b029e324c40587ef1012212c0398641280a1a5c553852f224a026402680fda57a02460d0861e80e7004c00e807d159a2c344a68be5158215dc351404f8026001400e8ad314b601f45668b0d129a2f941e089570ff6252c5e185d1134a013c2a18ad52dce01cc07e946d1c561c04046c0e9057d01ce0098005178e2b4c586894b17861ecc0d7894d17ca0f044a9891f1ace26940488577052e095ca4c880b054a22fc135401d801601f402785430c8201cc0b1817f0d961dbc4a68c1b18be05ec03e807302c605fc365876f129a306c4a9885f002619d40b1804f29da090404692cb0eea4fe41158235088a29e4a0c840305ca1fe400e833f026204042b194570cb61f3a0bfc013000a515456d417b800a19d43b7894d17ca22d460d86fb05220bd46028791271a083c0c181cf06cd05c600287070f220a0c3464103800a1b2c3b7894b1786254c48f894d02060ed46a04103800a2f941d986cb0cea1cbca828a1512763602039c0730ffa004c03e953c81d300143b7894b1786093440383bf1a8101ce009800500fa2b6c33a8ae929da298c4da8af1021225344a9894b1836247c5e18faf00e61cbc72c9221178e236421481af11ea07ba03ec01301d22b4c03e816302065014002801315a606343b78357129a255c5428be50ff61e449a986f907be435c02a4103959e03a6002807d02c65154585895310be01f4009816329da2b8439a808d259608ac7d6847508ee0bb494796bb00a901f60098005018e01f4574945515a901f600580e9009e01f414e80c70c820ac40b88005031a1dbc4a68be52196040c5428027023e1be458f4103831a1bec0814171802600140c6876f129a2f941e08c1b009e150c9fc94170d26449c1b384cd28f103a60098aaf002603a49dc415d80262aba074c013009e01f41588ad31616253460d8e43053a031c496802715c2047c37c801315a6013c12080e91e9d053e00287010b92347209ac0050c3625344a58be51786324c1e08791122a0e74137407d800a031c0c6876f134e25344a5895717ca2f0c3fd807d19260f043fe80fd280a06842e4946d293101f60098005031a1dbc4a58bc312a6217c4a68c1d134e031c35289b515a653b4a368225102e097440988df10062154010835f12d205fc3b282c900f90486013811f874e338a07dcbc3000a0fb463887b5181606b42b380fa821f0fb4897408d80260232081c76f25ca2532074c76301d103e615486f681d3111484c83d681a706040c18300818f004c00280c7149e299452d898914c6013c2a186d9161625344a9894b17ca359c5e186fb0522039c3c881830c2e1d6463886451449031e009800514ca296c53186fb05222c2c4a68be50f220e8c0c180d3295a031c52f40d3802600144a58bc312a6359c4a68be50daa262453185c90c2e51b4112880901a5039e00282910df62c2c4a68be50f22060c36a89a71216172458589531ace253460d86d5203e1d6206ec1830d1a4e3414188f681af0fdc01a404f802600140278115019a51d407540d5800a36e2069c00511be0f7461083ac809f004c002804f14a62a5ca2a8a9e818f35fc1508ddf04ea119c94340c580263662060c0050d9902f6009940c810b00141e185d5018a2d72039c0050e62587a034c00507862fa40c080c0807f004c01f404f802615ccb268359007e2a9c4cc80050db2085433f894d18362f9460e8549116a33c4455942f100e084c183404385d20aa4019402d80262b82002c0130009006614e80d680270064056802d017a004c03587d3270e013c6d2804303c1013e01680130fa633fa021c70b00e618ec9cb873b051a010a016c02d009d013679282c3119100b60098085005a509c007402d802601ac00c808501fe14a4066811d017a058c08b80010592034c03480c70ba2037c296804d020619d4421886d07c20e94487887511220bec696837b1dde02fc13f802d10c625fa069c00f010b004c05e816300d61eb400c808503ba031c0268f8101a615cc53f8aa9162e43c2069cb25153243c453e40c78fa6136a042c013010a15cc0348aaa810b004c0348084817b004c00c80bd018e003a068d0c5152d031e009801903ba02f605687d3257502be39a86f101e2497a050c349054101de07f832f025101ce38587a3174a065c37886ef051a2e0403240138026013e00c80ac8097112410987e913c2171c51487e680871bd417e829513ed00ae1088aa6804f059c15e82e28027009c027802b009601cc0578043176614b406f801307ce1c943da897112ea359c3fd81470e160d0406886c706c203843ab84470a2e01842fa845d2c9632fc13d84e707460c4425684211b2a0282039c363001d01c61ac964e809700ac013804b0e16043c1b180e88097003c021c3630057)) (q (ReplayFast.packedGroup 6 0x202c02b88471186449404c8005257a01a60a6861e804f004c03a8359003a01ac0088027031e013c0ae92bf074a0b2c297894d005a07a460e8c091eb64042013c01300ea0d6400e8011004e2a1c03692e0804f004c03a83bb06b2007403586cf257e053c176894d12a6255c2e58be5183a01b448f87fb042e17ec53f805710164494038401185ca0054201806b1aae35fc07182e11bbe398c39d82b903120bf400840138026045408e80eb02ea037c5d981650e4a009c000811702ee0b240f980390b9a0ff40d688ef1c1a151c115800f0a5a2e4c2dc820901fe0384092830e804f004c07583550026037c01380ff0da2004c0898bb301be1c9408a817501d60474034896312ba21e467b8bc3224a0c1c4c58365102e02640bc82fb0cfa02fc3f440698026045406f8bb328d2044c392817501d6047411e82c7050a202c033896f10f233dc892809902f219f44fc4067860e262c1b288de804f004c5d980df0e4a05941c88113028e019c4b686d1004d019e87c8392804f150c07581150c822f9460e821105161be400785b900ce0dec069829d06360ee410480272bca0dac8604067822a03ac5f282110e020a2c60e94690e4a05d408e88f71012202c29792ab11c625bc67b91250132001495e85848027004c0008067030a299456e89b914f61b3c95f83bb059225344a9894b12ae1acc176806917ca359c48f8b2f0ff6085c10883210e02015c40488df046a197c8324067826a004c00083b7079e0e443208067153229cc9c482c90b8200e42c08cfb017e043c65780fb1145019e1dd80010e4a1b3c95f9469065e023413e82ed12a60fb41f785d30baa359c4c6880900cd04d60098001076e0f3c1c886410a8602345398ee10b8102361dd80010d9e4afca34832f05da25344a5895707da2f945e187fb131a023438082108027004c56e93e918fa29940c283bb0d9e0bb495f89570ff62ac431c8a65257e254c48f86cf18fa26e40c283bb05da255c3fd894d17ca085c108870100ae449460e801d101601c604c92d505f202e4104833080af109434b817d1011004e00980bd002601c400980570ede36bc0e5405780ae0e4432095dd129a2f9410b89570ff6252c5e189531ace3074392832f035e0eec1458211063217ec268808d050a019e4e8906480af26240e28a5d1ee2294c3b79469065e25344a9894b17ca359c5e182c7137600ce0e9906480270e4403381bb031e0c4400e832f0026099430482e502ba186c14e82b1005a0ba41718c09072a0ee4154816100ae45b401982671941019e1b1813514ba07143b7832f12960f9c5e18a5105ca019c1e8c29d0ed504d62a183910c820d641dd8b05129a252c4ab8be5183a2f0c3fd8217051608442fd84d1011a2aa421281350ea1023618386cf01190e46618800b02ca02b406f8725025204540ba81b707221fb21dbc2f7076d0f3e52e8f43065d0ec66f283b0879b0454075852d1eb6261a1e5c86304e10c3e07193a68007171429486a5061e06bc380870312de25b440787ef03de22c41b7883b042a068c88884330336000c412439785661c34151831b072d0ec612486b0872316e42df8390852f0b2c1d882be848b085c14b824511be58fc4044353934e053c5794325846a25344a581ab03d22cbc393835306490f0e2bd815c834315cc1c98a98804b09b415b402380460094617898c829b14bc037861d029a12840d043c19562415c1c9800a850b085c163828510110ee6013839500190ede197818e834b171403e895d115e06921daca8512162a0a1d9cbe51f1237d406043ad97ca43fc17f439f94a62a44534861b07da44cc0ee439d84ca26bc0ae42ff85fe294a187c30f035d0e3e4d78112871b025c04a41939cc60a8205ec0bd03250bfe0c9806d14f9094e17f80cc81db16fc8de80ed04a50e2e0d481a2870f0074026c0cd022a0bfc0754005800a0132025c00500950e06002840a8027004c1c74251800a09421bfc00518a50df600283b886f70014649412f800a04ba1a6c00506990dbe002836e8377004c0dd407f802601fa1bbc0132479007e009801e802b004c00a405d8026017202ac01300a9042e002810a8157001405540ed800a03b21bac0050c950dce002860c86db00143084269800a09a21b2c00512290d7e009953285e7004c179435d800a21da1abc0050cc10d2600288328687001468e4331800a1e5a197c005178d0cae0028cda8653001450e4323800a1cba18cc00516850c460098e58861b00146194309800a36ca183c00528d90c060028b7a85ff0014a3a41278026049a17bc01309250bd60028f24832b004c0ca42ef800a2412176c00517d10bae00990d485cf004c4ff42c7800a364a161c0130ee90afe0028b5c8573004c58d42b5800a4002153c01314250a9600288e88537001457c4179800a05e2149c0052d450a3e00290a084cf004c133428d800a479a144c00527390a160028cf08507004c9d9416580260592140c01327f1056e009815a84fb001446c4271800a3862137c005282d09ae00994d084cb004ca7c425d80264dea12bc005120509360098e42848b00148704241800a3ee211ec005233908de0028d30845f00148cb4229800a3dda113c0051355088e00283fa80b7001402d4217800a0f0210ac0050fcd084e002905a8423001458f420f800a25da100c0051815) (q (ReplayFast.packedGroup 6 0x317c4ab87fb007200ee08183b30076048c06083e7051900ee55283ab07ce03540a1403980021b2c3b7894b178619d44a9891f23e6253460d8be502e2317ca828a7f061203a4060829d077e0bb42dc9189288d009e0998000803b0eac3b78ef912ad004e156851480230a4437d85b9016500161788001802203ac1aa8011022a05d4075811d00262ecc0358005022e0b2400e8379000203fc29490ff0b8a02144b1895d12ce0ad41868cfb115e1fec06180bf004e19040899123084a075c4228849106a0a7c05540278022000403b401d8022001408b80eb022a14b403683e1205d00060008097004d00160088013176601ac08a817501d60474013801d0a5a0b2c03688a5020e044c297800501fe43fc2e280850aea257414b8987111a22bc05f80f30416109401c864103ae211440987e30c32127c0d1401d803a000201cc0010022004c5d98037289e003a013c0110099004e008811502ea03ac00087ad070e004c0a3809701fe02b401c896d12ea2f943fd82110b2244bc21286f9001e0f7c0e4811f057a009a01cc011022a05d43d6801300020e1c04b80ad0c8203fc0a3811301d604741848365060e237c142895d12ce22bc3fd912f084a0f7c0e480390c3617142ba819d042900e600882e5000200e40d78609001e009e17280272222059c0e38e63074200ec15086ed08a64f5a01cc0110e46009c31e40138022044c3d680eb023a045408b81770072448467d912f224622944518be517860844145821706ca0c1c0094027a4465aec6e382b700470a841dc40138e020604579401186c600440b1800102de031a008c013002202f200ec2e500e1004e36d8011003a0eec1ac80010ede0bb44a68be504221be4011806b0b8a0eb454d87351966435c0094023804600449f44023802200741ac8023114a043c0f84023804e004400e835917ca30741458211042e1c043a680230b8a0e7a011c023077607c41f6820506e622b42a688f6804f004402b8026803b00040088069003a0b949f480718806005439a80ba803b004400e83bb06b20eb49704069803a1b6c02bc3bb06b21dbc176894d1296255c2e58be5183a2f0c3fd82170bf60354019c30706a5007636d801100d60eec1ac80010ede0bb44a685b917ca084437c801d004e30c4571811f0242059c2008192804f00741ac876f129a2f9410b83bb05da084426886f9183a17ec4ab87fb12962f0c4a98d670b72304c000912101aa0c1c1ef8245004e0a144f283dd0065009e54d8a95023e04840b38192803b0d643b7894d00da567417f401380aa482c08d928e80230d6400e8005812e0006009806b00ea00440008005022a04740ba80df022e0b2401380ff0b2217141a68963056a19ec33e8cfb017e1f9402b86d104c2089c393841880af1c043818232804f001406f86d1002601d40088005022e0b2406f8115000201ac089852f004e033402b896310f233ec0f78a270412448c1648321023a045422f86a10df2089c4e68727102d015e002801300d6045403a828b0022037c08b82c9022614bc01380cd0422003c2dc86f900ae117c57b8c4513c640ec8c580e30496520c37a928f05fa0ae41cc4057800a00440ab8114804f19d403f8298800b009c01f8005004f0044000801300ea01ac01381b5031e067c95f82c902ba14bc19240278db6004c03a8011004e29cc16483bb00020074a3b8dab25aa253410480b917ca0cc2013c01300ea0eec008800100d61b3c95f814f05da25344a989570b7e172c5f28c1d123e1fec10b80231012202c02b8847004e0bd417c80fd0439009e3b182c901325c143554011802601d41aa802701be1b4403480270226037c08a8175002601d4035801101fe16442e2896312ca259c67b8d670ff601c4296840305ca02ec3919457224a3ff40cd80d3069a0afc33e83450465034e8928763059a0b3cb8a86ab08d6011a05dd6bb00b901c6009806b004e04542e2811300ea16444b1857512ce1fec4ae888d18de14bc06f8175023a0c74165829701e6041c1a680bf0cf619f412889c50fca28a44178fce80d3009c00740118026009c08a807500d200441294069802601ac01381130a5e037c08a8175023a01d429682cb00da229446d891b020e01a407080bb027201c44b1887903de0bec33e8251138a28a40884071804e044c06f811502ea0474009807500d6085c108828b06f61c0402b8809100e449446f87e308d619f43554069804e045406f801300d6044c297852d00ea0b2c04680cd02ea01b4452810712660474034896312ba21e40f7888d173e19ec33e80f300e23ff406983cd0df21d4a069c5c90b96201c4f083ca80e30454393816b008e21940a8827f2a4d01a60868027022a037c009806b022614bc03a82cb011a0334036891b114a01c43208175023a085c108828b06f61c0402b85b91012201c892830f108e218c46181e713c21f8c138889310e601a2046c6752d4e01fe0f6895c80e3004c0358027022614bc06f811502ea01d409483870b7e00440ac800f0a5a01fc4b1896512ba259c16589870936359c44688af0ff6117c0f7820901e60dfc0838c4d0d3e19ec33e81510df21b1c0768046804f009c01f8027000b5774009806b00ea1eb47c083bb06b21b3c95f814f05da25344a989570b7e17142e58be5183a22c448f87fb1522265410b8809100e) (ReplayFast.packedGroup 6 0x32c0004147a74a00020a1cb9b000104e68418000826b2cac0004133a04a0002096cf330001048e8c48000824343d40004007800e000208dd30f0001001600283c4823345dc0004111a2e60002087d179000104164e58000820734ac00040db81b6000206cc0d90001040616e800081fb0c4c00040fb800a086207bc2df000103d61e3800081e70f2400040ed86160002075c221000103a610f800081ab0da400040bd80ea02f2067c00105be04b2050c00106d20282064c00105620a748c44099800252dc68982950792026200cc3630031030e15982bb0556070a05fc2e70ae60a9a02fcbf70001013e1a7819e803b0aec0d34019803a030c05f801902622c2c4a6804f003a017c0cf82d100d6057429781e90cee252c1a489570ff62cbc0da85770af60ddc8ff935301ee03d41d481db0845017e002805f02621eb4352824d1616254c4ab8d670ff61d4c3ac80c9083a0e8c000815d007e15ec6898196819313c41f283e3125d02fe00c801d017e032400c81311616252c5e1839d0309032600c81311616252c5978bc3030a013c064819f1cba3bac2b3815c81930064063803e8187006405fc097017902ae00080d903ee0c3a045c22506a501c60008c551eae4f1202bcbc1224d006600e8019012e015c035808b00d3000403586df0e6a052c704925f0d7a35d423b847503b1015e00e8019012e4f4c00e8019012e015c582894d17ca08e405f90b52991015e000801d00321b7c0a5809700363df4582897b1296255c59787fb00d2015c37c80ea80af000400e80190dbe333434e845d08a6087c03282a1019e057c05b805701ca32ea034c2eb0475015e00e8019012e532200dc0010dbe03041508243043e497c7088d54803301a400c806b00ae006c055894d17ca08e414985c5055d006e00080570032007439a818d047e1dbc4a68be5052616e4013801b274a1bec03983a3000e226410d86f10dee13640bd4057800a007400c873500d6017c0c6876f129a2f94039807107464d2402b800105ba1cd42f58d13198e041423b90d880330064034c18d018500660348019031a1bec11f4019803203a4055c76f03c62c2c9814019800201a47be8019015603640c6823f0ede25344a58c1b17ca2f0c14985b90df64c748938073135e0bac4ec8a8e815701a40ef894b17862cbc0dc81990af62664055401980020074034829d00324e940c6823f0ede25344a58be517862cbc14985b9231204f40cc86fb03ca01cc30483a305d20b8c003831505460b14053406981aa03240c6876f129a252c5f28bc300d20a4a06ac0c901aa53241d5818d00ed035606480d501d72c14074c94d17ca015a06ac0c90df20254000801d074e0b741b4857d160a4f8c6d1894d08262f9408081bd05260cec2dc8243075d0326063818d0ede252c5e18347000206343b7894d17ca031c4a58bc31836032489380730746344c0dc94490af613fc55840c9803a06343b7894d17ca0a4c2dc802704861be406480d38df607fa064c00105ba0da419b96cd0675031e14e80c08187367c03b40c199b20002050c0a119b102fe55084ff14f902ce0c68342815713fca24409980024a343a4806480d317145508a7d27ce2a4200ec01d00d2013203fc469138a22243e64069803a00fc000800b003a063c03a815b021252dc689894d0412097460d82c3088a098a00ec07f012a01fc00e806b021a2c144a6895717ca1fec0558099216a01a2055c00100d60da4a6490b500020b740358a9b23860eac3b593530df20c5c1ef8059066d01a60348a9881332c144a9885f129a2f9403f8a87132229f453386cf047a0b1c674823506da02164048efc80ff000403f800b08be2c144a68be501322bdc2b18c5501b640d40428a88813300042dc928d1eae39c2042c001129a2f9422f8af723861be462a407f8ba21dbc4a68be51836254c48f8d670016190403f85d1047e5a9c042407f801617443b7894d17ca0a4c2dc801d1836254c48f8d670c8201fc042809901565a9c56640ab8ede253460d857b023200445534099ad4e290a042c5d118be2a1c542922901074c7c195407f8002009c00d93a50ba252dc689874917520da444c81fb074605ec12c92dd00ef1dbc5f3826e80eb000422f80d91f3a158c0718c550a6a07da038c293076a16fc064406994d209dcafb4057a386532200ec01d031e0614132832e803b000400e805700d22b744dc8a8f0d9e27646bb8a7b0b8a2a84047948080d3015c03489a9150e13fc582406980ae01a44c886cf065e053ca3483ef01d1015e00e83c1003a01c402b81a1155101c603886cf0ede252c5e1807500d2567203ac9bd26e101c600e86cf0ede252c5e183930e4a09aa036c3e5234d01a61f3832e80af2a1cac28ac307560d6c1149240809b0f0c0cb403b80021184031870d18aa055201cc7251ff9007600e818f009e061409886cb0ede252c5e18e65073a1824141802d007e000414e82b1067a0aa42e7855c803b00745589057003a2b5456e86cb0ede253460d8a8f1aee252c59785b900022b743658675156215ec52680d924e6158c0418aee803b007456694fb065d007601c8a872b0a2bc400e40398cea1b2c3b7894d12a6252c4ab8c1b17ca247c5e187fb18be05c48f98323007200eca6440398d961dbc4a58bc30cea254c48f832323e6253460d8be502e2)))) (q (q (ReplayFast.packedGroup 6 0x150c0af820908de20c4263812f203d016e3d683e907d624ba002c02b005a013c3b7894d1836252c4ab87fb0082254c6b387590ea613c40ae8b2f123e04c40cf81b5046a2e6400281fd187a08341f582d500fd01260cf818505ee0c1c18481cf21ce08b4211400592922d342638004808300ac016804f0ede255c3fd894b165e254c48f894d0262067c0da80190df20a0437e86ff000a0f7c17b83e907d601040c78675046a340c61e815d0e4e11a402481fc8083435c02a4005805606d400c837926a6439c002402d8056006402d804102c60d8c3b789531ace1d4c030803d062200b40c0870d01f5018600c802b01ee01ac18886df01410106015803f00560104016405b8056016c047803e80b700ac140803f0083006406a802b01ee03640ac80f3008200f40c28363020a1dbc179894b0e4610340ae40418192002a015c6db0016190403c802b008202bc2b981cd14d251dc4a6895317ca359c8d9875909e2084a020c02b00f2016c005801901ee0d8c3b78343129a254c2dc8be510be048c03980e30746057c0558209113204e41cc9369037a0c7c00b80410aa500ae02d8019007a02649f48019010e060404c802b02c601840578573153640d407d40af80f2016c05f8a908057016c04c802b0ae62a5c1b180e68057026403c802b152101e6043800b00321be405980c5021601e407e80af27a503f604386fb20ae03f203cc0d900f2018c075812080f301e4946809a8217006404386fb0166031407e86f90502554c048811a81fb1be45538aab015e2ac2062c0b30e06016c3d680fd0216073430d8363160e09f44a680c50e5a2f9411e808a823715cc5dc410b8166016c0058641021a29ac1a794771296304c5e1810a81fb02cc37d805b00161904086801901b20d8c3b7894b18262f0c11880fd0216186c87c82a50e46038c9119310821729ac18383ed021503f6553861b051d02ce04c8019010e060437c80b302c64f4c07dd0d7222237fa059c0990185024607b873524164d7a02dc6db00160324035864106c62c1c4a6895317ca359c11c8091068601cc05992b100160d8c048834301922c1c4a68be500e619044a98d67047202cc163818312ae1fec4a58bc3077a20248d9872b00b60f72059c18309920ef447b40918122002c06480b3160e253411c89570ff62f941b1801900d6021c320810d0df21c0438180c501f62b8c11e8397023e1fbc08c819b02ce212c08181d719a103ee035800b019202cc1b18b07018a15cc37c800b01662c1c4a58bc3010e190400c8aab14d60fb4183811f03360ca2062c7030e0208e44a58bc315222a8453483ed060e0d94184828d15e50246035809100160324061c199177102ce00c8087001603dc06a8181016603040b182a101d2046c12195e501fa56641c480c281670064043818100d6064c048c091256202442b9802b954e26640158363052225344a9894b12ae174c2ea8be51ace2f0c3fd861723661d64183872b06ea016e4dd805b0845024600580c900d619044ca8363152e2a845828343129a254c5f28d6700e6185c2648366810f002c32080190db6021c04880b3018a26541b18a9115320674582803d129a254c5348be51ace06ac068c7270655031605986db010e02fe2e28363068502ce048806b01662c1c05f83630ae605e455840bf818a2a82059c019016602440058163072e4f4a059c0910db6021c0058641017e02cc58385c90b9617144a6895301a22a6454b8c1b1ace1d64393901e807b03dc06a801508060ce409a945705c201746ca90c1007a06240b640918db6021c00c80d901220d8c1a185b90156158c23081188123036436d8087003203dc04c80b306c616e40848563129a254c2228be510be01cc1d1815f041211bc56690b314e1021e08680fb010e0d8c583894d12a62f9442f82390e021c0c04881f12bba021611e80848123021c1b180fb034202441768b0712a6217c0868196834303ec0438b0706c601ac9f480c50ae605e65358aa907da0cba062c23914d22a4454c89bd0355021e07d80c50df2006406a8163097e05e43818087002a1fe46bf831700b1021e0ce92b106c6067458289a7129a252c5f28bc3047226ec043419d86c62a4454c8aa10c361c9413e4179803203140b186f9001603dc03582b302561174290817909ce19a415082c105b6032c24e40fb80ea031637c80190502031407d80d50ff2100c09a94572416016207dc0bf021a0d8c084894d12a6306c42f80570df61c0c5538a71159a14bc6748235064a008412a82d31002213c07d40998016026400c40c5817e0a0437c801901ee0b9caa980c50c360d8c3b780d904fa252c3918bc324160a2406a8104817f002c03580c9017d066637d9302818b03145dc408b8ede252c5e1808a806708940194197850e26545348a99077e1c04042c08519d102461b1800b0c8204342e285c90b961e344ca8a69039651dc38189570fde1fec425809081670d8c05941938df2047c1404181880204d20bec0f707a100c6234803080031d240004029805200020bcc27b000105d662a800082e310f4000416f86e200020b1c38500010226044800082bf481c000403d807a000204dc09b000101e603c8000811f023c000415b9eae00020a5c14b00010566689800082a31c6c000407b80f600020a7cd5500010536a5b80008197) (ReplayFast.packedGroup 6 0xa406f87290e4e1c04381800b06961b4400380ff022e0fac20c881310121ffc11e802112c631246744027800e02b2004c00501be002c08b823506961b445d981770e4a0c0448e81ac800f00140078029000a002c0ab80cf00560014014800b022e037c06681650ba21bec33a806b000e03fc2e28381045e01f416a82d30892112c4b1896512ba002467b8d672ce222bc463931f008e128400ac0290b8a14a41c59300800f00140078029000a150c00a80f701be033433a86fb0ba2059400581170696246411a8723004e00bc0198209000e03d40798154806700a437d92930d1900be00280290056059403581130a5e037c06686750df617440058117025206dc19685bf04b608341be822f1f4210ac16a8206804f038c0358dc72416101c1af801702a1005600280290056059403580cd0df61744005811701be14b40d996a707560f849a0808d12c625944ae829b16ae33dc6b3888d17324c7c0bf81eb1201002e01480050202037c01f806b006603fc2e2800b00fa25946b380270a5a00542018d1b0e4602ea013c005001e00a41d5803f00d600cc080876b062e00dc04a8029000a009c3868033007e01ac080876b0016037c07f85c500fa25946b383170da21d6428b80d5025a00bc0888d950d3210fc24740378052001400580df007e01ac01980ff0b8a01f44b28d671a361c8c080876b12ce1fec3778059088202c4017833f068228ca005c005006600fc01386f9001e00dc005852c806f00a4002802b007a190400780df0da200fc38087030df201ac01980ff216a258c4b2895d19ee359c45780370eae044c892804520462782022c0290b8a4c0410a84f506061282020c80900a2274427581a2806f00a401585c50a521c8c39387290dde126c98081a303520292019c005007e009c080807508be03841b080410066003c3b5815b00b605d2019c029000a01ac09480370b7e0754022852d00660052022c0290756374c80d40418df205d43b5403f800a037c5d98725007e03fc0208d1b126624c45f28bc30da200a4015800501be1c94163946921360efc4048067022501060028029005600fc07f803d0c82037c5d98725004e1be400787030da2044c2938041008a171430d90f918ce2f244b68971077e22c46b381a309d60142022c005072e0c6c0c5803880830014014802b176614b40ca83ab07ce34fc2ea804112e225d44238d670ff6014420e842100de05ca01fc005007a037c5d98027072600fc1998112807f001422f86f900e2003a01ec0ad00ae009e01e8095000a00a401e80e106c2011402e8641016a037c06686750df617440b28543007e14b400a8403004e258c4b2896716ae33dc6b387fb0d164c7c3ac81d1098e407a013c0050052033437d807300fa0e8c2dc8ddf004d00fe01486fb2d4e017c01f403d805200ac002816500d6044c29780df019a19d437d85d1007a14b4b5383ab007e02344b1896512ba0a6c16c82d716ae359c4578b991f6e1d6410484c7029a012c07f405f92ca11146b38dcb0931017601580050052059403580df019a093c37d85d1025200dc2df890b015225944b38d670ff6346cb3787590e461c9c28d81911a9605241ef852d0756108202dd035251a036c2b1405780ea0502026c005005203fc0ee836f12d9012607f85c507ee4902020c0290056174c2ea8808807f00a4ae491c2807706dc92085b9024500b6002800e8057001408e4029822a001636d80048033070402f40118e6a03dc020400b80d635fc18b8010800b0014026800b005900466bf840301ee0fe402c805d067e515c04480b0801700ec00c802b002a004400293f5129a2f9400580290746046403985ef0df2026a014c019002200ac00a8005027a012403580f702de001c06d80e9007e00a422180a6807f01ac07b8399073609e4053808102d900ee0158011000a006407b800b00ae016c0b780db00760194075803e80b703dc2018ddf26bd015e08c80f3007500ce07b84031b8a352c9af9457037e398a015c03306c60044002838d0055013e06082a1048604ca01cc11901ee00e2015c0052902001401580948073040c1cc81612aed00ae00281f90ede252c5e1831912a6359c008800b00720e4c955802b1332022a024c06301d6043a020d6bb00a900460088033800a0132008c005012a0064008803300820014647404180d603dc048873526be0d7c6e38151080e005a019c005012a01240208e4506c61dbc1a18077129a252c2e58c1b00ae0ef45718bc3006501260208e45000a031c740876f129a254c4a58c1b17ca359c5e18057148e2b8c555857906ca0caa020c54300220014020804f00925202027c01901ee00149af8275048610bc233812501da080a024c00508b2001474080e6808305f400c402b8b960efc1764011805601ac0088363021225344a98c1b17ca359c48f8c5f01860d746f485c5152e020c54c403f81ee001c2018ddf01c605c2008c0b5005601ac002804506c604244a6895318362f946b38c5f007e37a40088acd01a21d4a008c00503f22d340088445211100fe00280d280570014015402d800a0252015c1270af60b9a002c6db005602f4015803f005600b4027876f12ae1fec0cf81311296253445889531ace01043a9875909e204345e18c1b02ba012400c806b0a5e001402d93530746108c873885f01ee)) (q (ReplayFast.packedGroup 5 0x2f944478bc3259e47fc8678dbf0402088c072822b027e027c382814f008e03fc0718427028e01ec05b4009800a14b40028029000e2ecc00080970092006a000c00700160004004928f001a11dc7d6400d8052001c00280cd001600241ef800108060d2c1ab83a3080e101439a806b01e2091c378813906be005a004c00700160044000c029000a0024296800b0f5a033437d818d00025a9c1d583f512ca259c6b387fb0eb2024c28b84f1022e0034070836100da041c497400d800e1cd49a4810101aa4c2c02a934f001a0f7c23b8515096610847d68cc703920cd40658136800302b40148005000e002c03580cd0252242c4ae88af0e6a044c00f85790936038465981f509ca0002005c02b0052001400580ff001e2ecc06b80cc801700ac0148005001e005400580f7176603342a181130c36083c0094015800a00a4015800b1766033437d860f262625b400a803501fd00560028bb30c1e03dc009c2a526bd003e0028029001603dc066800f002a00841ef801306960d5c1d18025003a4ae4011889904da09d409e8143056e010a012c0070e72009a011c01301ee4ae40128022804f001c07b90d704e6507407c86f702d20a8c029817a804704ac00e84fd0829004e002800707fe062c00e84770e6e147c0094021800a001c014818d019a00e415980210e46444411b83a30705008601c82b301ee36846e3827300450056056800f82fa002e0028029001614b45d980cd0df6063409583e72d4e0eac4b289671ace1fec3ac84210a2e072405681452485002e01480050a5a2ecc066800b07ce5a9c4ae8bc3071d002e00280290a5a2ecc063829d0366002c07080c90075002e00280290056044c14e80c7022e150c06686fb031a03bc1a88eeb0362220c67d812918362f944b782b100fa37bc28e8e5d03c2157406e83dd0c1202e43b0896901460b8a004c6a5000f00140078005005200ac00380ff0016045c06f86d1069608d4004806b0b8a044c00a807d12c6259467d8cf71ace373468d966f09e2008440b89cd070200c43574021800a002c08b83eb1b1d00560028113000e03fc2ba8005005200ac06f86d100160d2c00480270c821c043818113000e446403580ff022e0054010813b12ba21640424021800a00ac06f800b022e08d41f4802119f633dc68186b107621aa2010c005005200ac005811707d2001c07f85c511d624d44b18757047a010200ac00500561be400580090226001c88c80df022e08d41a586d10e461c9c39486ef0936008400a8cfb19ee095c193876305a609243574015800a00a4015800900d6002c1a5800701fe037c47582ef002a05aa010c0050056) (q (ReplayFast.packedGroup 3 0x5dc1a590bd12da25d45f288b10ff6439c8df800d01fe01342e282c70e46444410a87ef0006066c41d82d502a5003e00280290226002c2978bb30c360024000800d01fe003c37c870d09ee069408c83df027e040a007c00d001600246bf8317000e002486b80010dbe3334a66845d08a6100408c809c801b001c04b80008017001c00480f70002013c005870d206a046401c8161283a493409c8c0d05421bac0c3400b800e002408f816701ee000436f8ccd02961a7422e845300ca03a401c82a100310026003800100d200a401580050a5a00045d98009022e06cc1f9834b0756024c1348241114e2294451825f19f6) (ReplayFast.packedGroup 1 0xb400380010012000c39a8011080a0c12001c0050052001c015800906f200043408bb30226002c30d800f022e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h20 h32 h44 h53 h56 h58 h59 h64 h84 h96 h100 h107 h113 h120 h122 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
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
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z830 65),Z3983,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1572,Z2378⟩,⟨⟨(R u71 Z311 71),Z3572,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1067 6),Z4081,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1829 100),Z2541⟩,⟨⟨Z506,Z3761,Z506,Z506⟩,(R Z1295 u58 58),(R u71 Z1988 71),(R u56 Z2767 56)⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1453,(R u44 Z2239 44),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3403,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z4003,Z889,Z889⟩,(R (R u32 (R Z1611 u24 24) 32) u64 64),Z2398⟩,⟨⟨(R u1 Z385 1),Z3613,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z554,Z3791,Z554,Z554⟩,(R Z1344 u59 59),(R u100 Z2048 100),(R Z2805 u120 120)⟩,⟨⟨(R u7 Z694 7),Z3923,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),Z2307,Z3204⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨Z937,Z4024,Z937,Z937⟩,(R u65 Z1684 65),Z2435⟩,⟨⟨Z433,Z3651,Z433,Z433⟩,⟨(R (R Z1213 u96 96) u120 120),Z4140,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u6 Z1912 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z583,Z3837,Z583,Z583⟩,Z1375,(R Z2112 u107 107),Z2850⟩,⟨⟨(R u71 Z729 71),Z3941,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,Z2333,Z3246⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3515,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4060,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1736,Z2475⟩,⟨⟨Z471,Z3722,Z471,Z471⟩,⟨(R u121 Z1251 121),(R Z4160 u53 53),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),(R u100 Z2681 100)⟩,⟨⟨Z616,Z3875,Z616,Z616⟩,(R u32 (R u20 Z1392 20) 32),(R Z2168 u122 122),(R u57 Z2926 57)⟩,⟨⟨(R Z789 u96 96),Z3963,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1535 32),Z2358,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3373,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3987,Z845,Z845⟩,Z1578,Z2382⟩,⟨⟨Z315,Z3578,Z315,Z315⟩,⟨(R Z1079 u24 24),(R Z4085 u53 53),(R Z1079 u24 24),(R Z1079 u24 24)⟩,(R u100 Z1838 100),Z2560⟩,⟨⟨(R Z525 u107 107),Z3765,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1301,(R u71 Z1997 71),(R Z2778 u53 53)⟩,⟨⟨(R u70 Z667 70),Z3907,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2278,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z897 u84 84),Z4009,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R u65 Z402 65),Z3617,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1130 7),(R Z4126 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,Z2610⟩,⟨⟨Z559,Z3820,Z559,Z559⟩,(R Z1348 u59 59),(R u57 Z2070 57),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z701 7),Z3927,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1484 32),Z2315,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3471,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z947 u84 84),Z4029,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1701,(R u44 Z2440 44)⟩,⟨⟨Z443,Z3684,Z443,Z443⟩,⟨(R u57 Z1220 57),Z4145,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1920 6),(R u56 Z2648 56)⟩,⟨⟨Z590,Z3854,Z590,Z590⟩,Z1379,Z2126,(R Z2856 u120 120)⟩,⟨⟨Z739,Z3947,Z739,Z739⟩,Z1513,Z2337,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3522,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1035,Z4066,Z1035,Z1035⟩,Z1760,(R Z2482 u108 108)⟩,⟨⟨Z478,Z3735,Z478,Z478⟩,⟨(R u121 Z1258 121),Z4167,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1958,Z2730⟩,⟨⟨Z625,Z3880,Z625,Z625⟩,Z1404,Z2181,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z795 1),Z3967,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1539 32),Z2362,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z856 20),(R Z3995 u107 107),(R u20 Z856 20),(R u20 Z856 20)⟩,(R Z1583 u96 96),Z2386⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3593,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1095 70),(R Z4113 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1847 100) u108 108),(R Z2567 u58 58)⟩,⟨⟨(R u44 Z531 44),Z3776,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1312,(R u71 Z2003 71),Z2787⟩,⟨⟨(R u70 Z674 70),Z3911,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,Z2298,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3425,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z903 20),Z4013,(R u20 Z903 20),(R u20 Z903 20)⟩,(R u1 Z1656 1),Z2418⟩,⟨⟨(R u65 Z409 65),Z3623,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1146 71),(R Z4131 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1889,(R Z2619 u59 59)⟩,⟨⟨Z570,Z3826,Z570,Z570⟩,Z1354,(R u57 Z2080 57),Z2824⟩,⟨⟨Z709,Z3933,Z709,Z709⟩,Z1488,(R Z2325 u125 125),Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3498,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u20 Z966 20),Z4049,(R u20 Z966 20),(R u20 Z966 20)⟩,(R u100 Z1721 100),(R u44 Z2448 44)⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,⟨(R u57 Z1229 57),Z4150,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1925 6),(R u56 (R u20 Z2654 20) 56)⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R u20 Z1383 20),(R Z2142 u58 58),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u32 Z751 32),Z3951,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1525,Z2345,Z3291⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3543,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1043,Z4070,Z1043,Z1043⟩,(R Z1771 u36 36),(R Z2486 u108 108)⟩,⟨⟨Z486,Z3741,Z486,Z486⟩,Z1269,(R u7 Z1968 7),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z633,Z3884,Z633,Z633⟩,(R (R Z1422 u84 84) u96 96),(R u44 Z2224 44),Z3096⟩,⟨⟨(R u1 Z804 1),Z3973,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1544 32),Z2367,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3386,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3999,Z870,Z870⟩,(R u32 Z1588 32),Z2393⟩,⟨⟨Z368,Z3602,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4117,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1851 100) u108 108),Z2586⟩,⟨⟨Z538,Z3784,Z538,Z538⟩,(R Z1320 u122 122),(R u56 Z2019 56),(R Z2800 u120 120)⟩,⟨⟨Z682,(R Z3919 u107 107),Z682,Z682⟩,(R Z1476 u125 125),Z2302,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3445,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z4018,Z913,Z913⟩,(R u65 Z1673 65),(R Z2430 u107 107)⟩,⟨⟨Z421,Z3639,Z421,Z421⟩,⟨(R u71 Z1153 71),(R Z4135 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1900 u69 69),Z2630⟩,⟨⟨(R Z577 u108 108),Z3830,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1371 u123 123),(R u121 Z2098 121),Z2845⟩,⟨⟨(R u71 Z721 71),Z3937,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1493 32),Z2329,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3508,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u20 Z975 20),Z4055,(R u20 Z975 20),(R u20 Z975 20)⟩,Z1727,Z2463⟩,⟨⟨Z463,Z3716,Z463,Z463⟩,⟨(R u57 Z1235 57),Z4155,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),(R u20 Z2662 20)⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,(R u32 Z1388 32),Z2161,(R (R u56 (R Z2885 u24 24) 56) u64 64)⟩,⟨⟨Z769,(R Z3959 u107 107),Z769,Z769⟩,(R Z1530 u96 96),Z2353,(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3566,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1053 u69 69),Z4075,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨Z495,Z3749,Z495,Z495⟩,(R Z1291 u58 58),(R u7 Z1976 7),Z2753⟩,⟨⟨(R u6 Z642 6),Z3896,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,(R u44 Z2230 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3977,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1552,Z2372,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3353,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3984,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1573,Z2379⟩,⟨⟨(R u71 Z312 71),Z3574,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4082,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1831 100),Z2545⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,Z1296,(R u71 Z1991 71),(R u56 Z2768 56)⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1454,(R u44 Z2242 44),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3408,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u84 84),Z4004,(R Z892 u84 84),(R Z892 u84 84)⟩,(R (R u32 (R Z1612 u24 24) 32) u64 64),Z2399⟩,⟨⟨Z391,Z3614,Z391,Z391⟩,⟨(R u7 Z1126 7),(R Z4123 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1876 u5 5) u53 53),(R Z2593 u122 122)⟩,⟨⟨Z555,Z3792,Z555,Z555⟩,(R Z1345 u59 59),(R Z2061 u120 120),Z2806⟩,⟨⟨(R u7 Z695 7),Z3924,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2309,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3467,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z939,Z4025,Z939,Z939⟩,(R Z1687 u113 113),(R u44 Z2436 44)⟩,⟨⟨Z437,Z3661,Z437,Z437⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),Z4141,(R (R (R Z1214 u84 84) u96 96) u120 120),(R (R (R Z1214 u84 84) u96 96) u120 120)⟩,(R u6 Z1914 6),(R Z2645 u123 123)⟩,⟨⟨Z584,Z3839,Z584,Z584⟩,(R u32 Z1376 32),Z2117,(R Z2853 u120 120)⟩,⟨⟨(R u71 Z730 71),Z3942,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,Z2334,Z3247⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1030 u5 5) u53 53),Z4061,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,Z1744,Z2476⟩,⟨⟨Z472,Z3726,Z472,Z472⟩,⟨(R u121 Z1252 121),(R Z4161 u53 53),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1950 70),(R u100 Z2687 100)⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,(R u32 (R u20 Z1393 20) 32),(R (R Z2169 u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R Z790 u96 96),Z3964,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1536 32),Z2359,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z847 20),Z3988,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1579,Z2383⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3579,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4087,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1841 100),(R Z2562 u58 58)⟩,⟨⟨(R Z526 u107 107),Z3767,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1306,(R u71 Z1999 71),Z2784⟩,⟨⟨(R u70 Z668 70),Z3908,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1459,Z2280,Z3168⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z4010,Z898,Z898⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨(R u65 Z403 65),Z3618,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1132 u24 24),(R (R Z4127 u53 53) u107 107),(R Z1132 u24 24),(R Z1132 u24 24)⟩,Z1883,(R Z2615 u59 59)⟩,⟨⟨Z564,Z3823,Z564,Z564⟩,Z1349,(R u57 Z2072 57),(R u56 Z2814 56)⟩,⟨⟨(R u7 Z703 7),Z3928,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1485 32),Z2317,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3472,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z948 u84 84),Z4030,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1710,(R u44 Z2442 44)⟩,⟨⟨Z450,Z3689,Z450,Z450⟩,⟨(R u57 Z1223 57),Z4146,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1921 6),Z2649⟩,⟨⟨Z592,Z3858,Z592,Z592⟩,(R u32 (R u20 Z1380 20) 32),(R u44 Z2128 44),(R Z2857 u120 120)⟩,⟨⟨(R u32 Z742 32),Z3948,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1514,Z2339,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3524,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1037,(R Z4067 u107 107),Z1037,Z1037⟩,Z1763,(R Z2483 u108 108)⟩,⟨⟨Z480,Z3737,Z480,Z480⟩,(R u121 Z1260 121),(R u7 Z1962 7),Z2736⟩,⟨⟨(R Z627 u69 69),Z3881,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1405,Z2185,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3968,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1540 32),Z2363,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z858 20),(R Z3996 u107 107),(R u20 Z858 20),(R u20 Z858 20)⟩,(R Z1584 u96 96),Z2388⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3595,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),Z4114,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1848 100),Z2579⟩,⟨⟨Z532,Z3778,Z532,Z532⟩,(R Z1317 u122 122),(R u71 Z2004 71),Z2788⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,Z2299,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3427,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z905 20),Z4014,(R u20 Z905 20),(R u20 Z905 20)⟩,(R u1 Z1659 1),Z2422⟩,⟨⟨(R u65 Z411 65),Z3632,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1148 71),Z4132,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1890,(R Z2620 u59 59)⟩,⟨⟨Z574,Z3827,Z574,Z574⟩,Z1356,(R u57 Z2081 57),(R Z2832 u53 53)⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,(R Z2326 u125 125),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3500,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R u20 Z972 20) u24 24),Z4052,(R (R u20 Z972 20) u24 24),(R (R u20 Z972 20) u24 24)⟩,(R u100 Z1722 100),Z2450⟩,⟨⟨Z457,Z3707,Z457,Z457⟩,⟨(R u57 Z1231 57),Z4151,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1935 70),(R u20 Z2656 20)⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u20 Z1384 20),Z2148,(R (R u56 (R Z2881 u24 24) 56) u64 64)⟩,⟨⟨(R u32 Z755 32),Z3952,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1526,Z2346,Z3293⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3559,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1045,Z4071,Z1045,Z1045⟩,(R u100 Z1773 100),(R Z2487 u108 108)⟩,⟨⟨Z487,Z3742,Z487,Z487⟩,Z1270,(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3885,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1423 u84 84) u96 96),(R u44 Z2226 44),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3974,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1547,Z2368,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3388,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z4000,Z876,Z876⟩,(R u32 (R Z1608 u24 24) 32),Z2394⟩,⟨⟨(R u1 Z370 1),Z3606,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,(R Z4118 u53 53),Z1105,Z1105⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u44 Z540 44),Z3786,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1321 u122 122),(R u56 Z2025 56),(R Z2801 u120 120)⟩,⟨⟨Z686,(R Z3920 u107 107),Z686,Z686⟩,(R Z1477 u125 125),Z2303,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3446,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z4021,Z916,Z916⟩,(R u65 Z1675 65),(R Z2431 u107 107)⟩,⟨⟨Z424,Z3641,Z424,Z424⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1901 u69 69),Z2639⟩,⟨⟨(R Z578 u108 108),Z3832,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1372 u123 123),(R u121 Z2100 121),Z2846⟩,⟨⟨(R u71 Z723 71),Z3938,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1494 32),Z2330,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3509,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R u20 Z976 20) u24 24),Z4056,(R (R u20 Z976 20) u24 24),(R (R u20 Z976 20) u24 24)⟩,(R u100 Z1730 100),Z2464⟩,⟨⟨Z466,Z3718,Z466,Z466⟩,⟨Z1237,Z4156,Z1237,Z1237⟩,(R u70 Z1944 70),(R u56 (R u20 Z2665 20) 56)⟩,⟨⟨Z610,Z3868,Z610,Z610⟩,(R u20 Z1389 20),(R (R Z2164 u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z772,(R Z3960 u107 107),Z772,Z772⟩,(R Z1531 u96 96),Z2354,(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3568,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1054 u69 69),Z4076,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1798 u107 107),(R u57 Z2502 57)⟩,⟨⟨Z496,Z3750,Z496,Z496⟩,(R Z1292 u58 58),(R u7 Z1977 7),(R u56 Z2764 56)⟩,⟨⟨(R u6 Z647 6),Z3897,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1450,(R u44 Z2233 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3978,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1553,Z2374,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3357,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3985,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2380⟩,⟨⟨(R u71 Z313 71),Z3575,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1076 6),Z4083,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1835 100),Z2548⟩,⟨⟨(R Z522 u107 107),Z3763,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1297,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u70 Z661 70),Z3903,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R u44 (R Z2249 u36 36) 44),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3410,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z894 u84 84),(R Z4005 u53 53),(R Z894 u84 84),(R Z894 u84 84)⟩,(R (R u32 (R Z1613 u24 24) 32) u64 64),Z2401⟩,⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),(R Z4124 u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1879,Z2594⟩,⟨⟨Z556,Z3811,Z556,Z556⟩,(R Z1346 u59 59),Z2064,(R u56 Z2811 56)⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1482 32),Z2311,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3469,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z942,Z4026,Z942,Z942⟩,Z1693,Z2437⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,⟨(R (R (R Z1215 u84 84) u96 96) u120 120),(R Z4142 u53 53),(R (R (R Z1215 u84 84) u96 96) u120 120),(R (R (R Z1215 u84 84) u96 96) u120 120)⟩,(R u6 Z1915 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z586,Z3840,Z586,Z586⟩,(R u20 Z1377 20),(R u44 Z2119 44),(R Z2854 u120 120)⟩,⟨⟨(R u71 Z732 71),Z3943,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1506,Z2335,Z3257⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3519,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1032,Z4062,Z1032,Z1032⟩,Z1746,Z2477⟩,⟨⟨Z474,Z3727,Z474,Z474⟩,⟨(R u121 Z1255 121),Z4165,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1951 70),(R (R Z2695 u84 84) u120 120)⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,(R u32 Z1394 32),(R u44 Z2175 44),(R u57 Z2928 57)⟩,⟨⟨(R Z791 u96 96),Z3965,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1537 32),Z2360,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z849 20),Z3993,(R u20 Z849 20),(R u20 Z849 20)⟩,(R Z1581 u96 96),Z2384⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3589,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4088,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1844 100),(R Z2563 u58 58)⟩,⟨⟨Z527,Z3773,Z527,Z527⟩,Z1307,(R u71 Z2000 71),Z2785⟩,⟨⟨(R u70 Z670 70),Z3909,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2283,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u20 Z900 20),Z4011,(R u20 Z900 20),(R u20 Z900 20)⟩,(R u1 Z1650 1),Z2412⟩,⟨⟨(R u65 Z405 65),Z3619,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1142 71),(R Z4129 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1884,(R Z2616 u59 59)⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,Z1350,(R u57 Z2074 57),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z704 7),(R Z3929 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,Z2320,Z3211⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3488,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u84 84),Z4031,(R Z949 u84 84),(R Z949 u84 84)⟩,(R Z1715 u36 36),Z2444⟩,⟨⟨Z451,Z3690,Z451,Z451⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),(R u20 Z2651 20)⟩,⟨⟨Z593,Z3859,Z593,Z593⟩,(R u32 Z1381 32),(R u44 Z2130 44),(R u56 Z2860 56)⟩,⟨⟨(R u32 Z745 32),Z3949,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1516,Z2341,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3531,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z4068,Z1039,Z1039⟩,(R Z1768 u36 36),(R Z2484 u108 108)⟩,⟨⟨Z481,Z3738,Z481,Z481⟩,(R u121 Z1261 121),(R u7 Z1965 7),Z2742⟩,⟨⟨(R Z628 u69 69),Z3882,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,Z2188,Z3052⟩,⟨⟨(R u1 Z800 1),(R Z3969 u53 53),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1541 32),Z2365,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z860 20),Z3997,(R u20 Z860 20),(R u20 Z860 20)⟩,(R Z1585 u96 96),Z2390⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3596,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4115,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1849 100) u108 108),Z2580⟩,⟨⟨(R u44 Z534 44),Z3780,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1318 u122 122),Z2005,Z2796⟩,⟨⟨(R u70 Z677 70),Z3917,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,Z2300,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3441,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z907 20),Z4016,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1661,Z2424⟩,⟨⟨(R u65 Z412 65),Z3633,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1892,Z2626⟩,⟨⟨(R Z575 u108 108),Z3828,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1365,(R u57 Z2083 57),Z2843⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,(R Z2327 u125 125),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3501,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R u20 Z973 20) u24 24),(R Z4053 u107 107),(R (R u20 Z973 20) u24 24),(R (R u20 Z973 20) u24 24)⟩,Z1724,(R u44 Z2453 44)⟩,⟨⟨Z459,Z3708,Z459,Z459⟩,⟨(R u57 Z1232 57),Z4152,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1938 70),(R u56 Z2658 56)⟩,⟨⟨(R Z602 u5 5),Z3863,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u20 Z1386 20) 32),Z2150,(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨(R u32 Z758 32),Z3957,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1528 u96 96),Z2348,Z3296⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3563,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1048,(R Z4072 u53 53),Z1048,Z1048⟩,(R u100 Z1775 100),(R u57 Z2490 57)⟩,⟨⟨Z490,Z3743,Z490,Z490⟩,Z1274,(R u7 Z1973 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3886,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1426 u84 84) u96 96),(R u44 Z2227 44),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z808 1),Z3975,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1549,Z2369,Z3333⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3390,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z4001,Z878,Z878⟩,(R (R u32 (R Z1609 u24 24) 32) u64 64),Z2395⟩,⟨⟨(R u1 Z373 1),Z3610,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4120,Z1110,Z1110⟩,Z1857,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u44 Z542 44),Z3787,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1322,(R Z2033 u36 36),(R Z2802 u120 120)⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),Z2304,Z3199⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3447,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,(R Z4022 u107 107),Z924,Z924⟩,(R u65 Z1679 65),(R Z2433 u107 107)⟩,⟨⟨Z427,Z3644,Z427,Z427⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1904 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z579 u108 108),Z3833,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1373 u123 123),(R u121 Z2107 121),Z2847⟩,⟨⟨(R u71 Z726 71),Z3939,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1496 32),Z2331,(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3510,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R u20 Z977 20) u24 24),Z4057,(R (R u20 Z977 20) u24 24),(R (R u20 Z977 20) u24 24)⟩,(R u100 Z1731 100),Z2469⟩,⟨⟨Z468,Z3719,Z468,Z468⟩,⟨(R u121 Z1246 121),Z4157,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z612,Z3873,Z612,Z612⟩,(R u20 Z1390 20),(R (R Z2166 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z778,Z3961,Z778,Z778⟩,(R Z1533 u96 96),Z2356,(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3569,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z4079,Z1057,Z1057⟩,(R u100 Z1826 100),(R u57 Z2503 57)⟩,⟨⟨Z501,Z3756,Z501,Z501⟩,(R Z1293 u58 58),(R u7 Z1978 7),(R u56 Z2765 56)⟩,⟨⟨(R u6 Z648 6),Z3898,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1451,(R u44 Z2235 44),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z824 65),Z3979,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1560,Z2376,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z840 u113 113),Z3986,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1576,Z2381⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3577,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1077 6),Z4084,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1837 100),Z2551⟩,⟨⟨(R Z524 u107 107),Z3764,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1298,(R u71 Z1994 71),Z2771⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2276,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3412,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z895 u84 84),(R Z4006 u53 53),(R Z895 u84 84),(R Z895 u84 84)⟩,Z1640,Z2404⟩,⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),(R Z4125 u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,Z2607⟩,⟨⟨Z558,Z3817,Z558,Z558⟩,(R Z1347 u59 59),(R u57 Z2067 57),(R u56 Z2812 56)⟩,⟨⟨(R u7 Z700 7),Z3926,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1483 32),Z2313,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3470,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u84 84),(R Z4027 u53 53),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1699,Z2439⟩,⟨⟨Z442,Z3670,Z442,Z442⟩,⟨Z1216,Z4144,Z1216,Z1216⟩,(R u6 Z1918 6),Z2647⟩,⟨⟨Z587,Z3841,Z587,Z587⟩,Z1378,Z2124,(R Z2855 u120 120)⟩,⟨⟨Z735,Z3944,Z735,Z735⟩,Z1512,Z2336,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3521,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,Z1758,Z2481⟩,⟨⟨Z477,Z3733,Z477,Z477⟩,⟨(R u121 Z1257 121),Z4166,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1952,Z2729⟩,⟨⟨Z622,Z3879,Z622,Z622⟩,(R u20 Z1395 20),(R u44 Z2177 44),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z792,Z3966,Z792,Z792⟩,(R u32 Z1538 32),Z2361,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3994,Z854,Z854⟩,(R Z1582 u96 96),Z2385⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3591,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1093 70),Z4089,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R u100 Z1846 100) u108 108),(R Z2565 u58 58)⟩,⟨⟨Z528,Z3775,Z528,Z528⟩,Z1309,(R u71 Z2002 71),Z2786⟩,⟨⟨(R u70 Z673 70),Z3910,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2297,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3424,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u20 Z902 20),Z4012,(R u20 Z902 20),(R u20 Z902 20)⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨(R u65 Z408 65),Z3620,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1144 71),(R Z4130 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1886,(R Z2618 u59 59)⟩,⟨⟨Z567,Z3825,Z567,Z567⟩,Z1353,(R u57 Z2076 57),Z2823⟩,⟨⟨(R u7 Z706 7),(R Z3930 u53 53),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1487,(R Z2323 u125 125),Z3225⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3489,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u20 Z953 20),Z4048,(R u20 Z953 20),(R u20 Z953 20)⟩,(R u100 Z1720 100),(R u44 Z2446 44)⟩,⟨⟨Z453,Z3691,Z453,Z453⟩,⟨(R u57 Z1226 57),(R Z4148 u53 53),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),(R u56 Z2652 56)⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,(R u32 Z1382 32),(R u44 Z2132 44),(R u56 Z2862 56)⟩,⟨⟨(R u32 Z749 32),Z3950,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1517,Z2343,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3534,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1041,Z4069,Z1041,Z1041⟩,(R Z1769 u36 36),Z2485⟩,⟨⟨Z484,Z3739,Z484,Z484⟩,Z1263,(R u7 Z1967 7),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3883,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1417,(R Z2196 u59 59),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),(R Z3970 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1543 32),Z2366,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3385,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3998,Z863,Z863⟩,Z1586,Z2392⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3599,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4116,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u100 Z1850 100) u108 108),Z2583⟩,⟨⟨(R u44 Z537 44),Z3783,(R u44 Z537 44),(R u44 Z537 44)⟩,(R Z1319 u122 122),Z2011,Z2797⟩,⟨⟨(R u70 Z679 70),Z3918,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,Z2301,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z4017,Z911,Z911⟩,(R u65 Z1670 65),(R Z2429 u107 107)⟩,⟨⟨Z417,Z3635,Z417,Z417⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1895,Z2627⟩,⟨⟨(R Z576 u108 108),Z3829,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1370 u123 123),(R u121 Z2096 121),Z2844⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1492 32),(R Z2328 u125 125),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3505,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R u20 Z974 20) u24 24),Z4054,(R (R u20 Z974 20) u24 24),(R (R u20 Z974 20) u24 24)⟩,Z1725,(R Z2459 u64 64)⟩,⟨⟨Z460,Z3710,Z460,Z460⟩,⟨(R u57 Z1234 57),(R Z4153 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R u56 (R u20 Z2660 20) 56)⟩,⟨⟨Z607,Z3864,Z607,Z607⟩,(R u32 Z1387 32),Z2152,(R (R u56 (R Z2884 u24 24) 56) u64 64)⟩,⟨⟨Z761,Z3958,Z761,Z761⟩,(R Z1529 u96 96),Z2351,Z3302⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3564,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1051 u69 69),Z4074,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1778 100),(R u57 Z2496 57)⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,Z1277,(R u7 Z1974 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z641 6),Z3895,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1427 u84 84) u96 96),(R u44 Z2229 44),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z809 1),Z3976,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1550,Z2371,Z3335⟩⟩⟩,⟨⟨⟨⟨Z35,Z3401,Z35,Z35⟩,⟨Z880,Z4002,Z880,Z880⟩,(R (R u32 Z1610 32) u64 64),Z2396⟩,⟨⟨(R u1 Z379 1),Z3612,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4121,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1863,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u44 Z543 44),Z3789,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1339,(R u100 Z2042 100),(R Z2803 u120 120)⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),Z2306,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3462,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z4023,Z935,Z935⟩,(R u65 Z1681 65),(R Z2434 u107 107)⟩,⟨⟨Z431,Z3645,Z431,Z431⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,Z1905,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z3835,Z580,Z580⟩,(R Z1374 u123 123),(R u121 Z2109 121),Z2849⟩,⟨⟨(R u71 Z727 71),Z3940,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1497 32),Z2332,Z3245⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,(R Z4058 u53 53),Z1004,Z1004⟩,(R u100 Z1733 100),Z2471⟩,⟨⟨Z469,Z3721,Z469,Z469⟩,⟨(R u121 Z1249 121),(R Z4159 u53 53),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),(R u100 Z2676 100)⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,Z1391,(R (R Z2167 u108 108) u122 122),(R u57 Z2925 57)⟩,⟨⟨(R Z786 u96 96),Z3962,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1534,Z2357,(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3570,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),(R Z4080 u107 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1828 100),(R Z2511 u53 53)⟩,⟨⟨Z503,Z3757,Z503,Z503⟩,(R Z1294 u58 58),Z1979,(R u56 Z2766 56)⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1452,(R u44 Z2236 44),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z826 65),Z3980,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1571,Z2377,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
