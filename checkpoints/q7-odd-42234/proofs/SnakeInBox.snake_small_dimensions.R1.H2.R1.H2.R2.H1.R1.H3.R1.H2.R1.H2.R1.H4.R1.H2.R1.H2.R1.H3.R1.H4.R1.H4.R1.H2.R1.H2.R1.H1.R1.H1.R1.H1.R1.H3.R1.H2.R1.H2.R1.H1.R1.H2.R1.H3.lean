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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 139654889193596) (lf 56627600613411) (lf 56627600613411)) (lf 15503777987) (lf 1908841)) (node (node (lf 1695879) (lf 12080685108) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 16040845519) (lf 1144045712428351662)) (node (node (lf 3825410071) (lf 12214255633) (lf 3825410071) (lf 3825410071)) (lf 66524279136297) (lf 999920078253801626) (lf 141304291885304)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 1008928926708908190) (lf 3244331))) (node (node (node (lf 172037) (lf 3375473) (lf 172037) (lf 172037)) (lf 31338833174565) (lf 1486230763086635074) (lf 16040960235)) (node (node (lf 1812111379) (lf 15436128358) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 6107586627) (lf 17181909224)) (node (node (lf 828750302635262088) (lf 1916945) (lf 828750302635262088) (lf 828750302635262088)) (lf 101717040857240) (lf 68725718556749) (lf 3482023)) (node (node (lf 14966841503) (lf 15704997946) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 141302345490653) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 837765199746654370) (lf 7315529805) (lf 8389500973)) (node (node (lf 99516071190675) (lf 12080021511) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 5839151175) (lf 1711436586065559612)) (node (node (lf 120409073885339) (lf 125354526933016) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 123709890928797) (lf 3260687)) (node (node (lf 1335331) (lf 15435874390) (lf 1335331) (lf 1335331)) (lf 1441184869865881632) (lf 1892547) (lf 3359043))) (node (node (node (lf 1417373) (lf 3441023) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 5436465227) (lf 7449927759)) (node (node (lf 47830836371475) (lf 15435874311) (lf 47830836371475) (lf 47830836371475)) (lf 105015777091751) (lf 8120868889) (lf 14093884496544365527102)) (node (node (lf 6241624093) (lf 16643981352) (lf 6241624093) (lf 6241624093)) (lf 8389107741) (lf 52232909938767) (lf 3293473)) (node (node (lf 55528357404707) (lf 138553498501216) (lf 55528357404707) (lf 55528357404707)) (lf 55531042086981) (lf 130307766132933) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (lf 56628003266595) (lf 13356277897) (lf 8121032807)) (node (node (lf 927837191354318982) (lf 12483338298) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452263) (lf 6510223437) (lf 1657385143260479568)) (node (node (lf 2214797321) (lf 14227767313) (lf 2214797321) (lf 2214797321)) (lf 8120639541) (lf 53332555817045) (lf 3162371)) (node (node (lf 6375596055) (lf 125356540198966) (lf 6375596055) (lf 6375596055)) (lf 8523341883) (lf 1843297) (lf 3522861))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (lf 89464347826474012186542088) (lf 120410282221763) (lf 15906726059)) (node (node (lf 82814444134824463330082835) (lf 16644087928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 51132995624981) (lf 140754200363192)) (node (node (lf 32437539397651) (lf 16912449553) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 105181121517887267174711324) (lf 3178761)) (node (node (lf 2214846489) (lf 14227783764) (lf 2214846489) (lf 2214846489)) (lf 140200551833759) (lf 141302345474257) (lf 3522875))) (node (node (node (lf 630801) (lf 3187075) (lf 630801) (lf 630801)) (lf 7315234859) (lf 14027432139) (lf 139104127639781)) (node (node (lf 99516339658901) (lf 12482723847) (lf 99516339658901) (lf 99516339658901)) (lf 103366442524820) (lf 52232641470487) (lf 141304224522429)) (node (node (lf 120409073868947) (lf 138548666662936) (lf 120409073868947) (lf 120409073868947)) (lf 4094124077) (lf 139103053717661) (lf 3227925)) (node (node (lf 2886000675) (lf 17046683734) (lf 2886000675) (lf 2886000675)) (lf 5033746499) (lf 1053968771944300706) (lf 3227973))) (node (node (node (lf 253969) (lf 57349) (lf 253969) (lf 253969)) (lf 3288719403) (lf 5302214727) (lf 69826438291535)) (node (node (lf 84023517438318590189256710) (lf 16643981319) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167352037526) (lf 51133398278171) (lf 141304358887615)) (node (node (lf 14832345243) (lf 102266661453876) (lf 14832345243) (lf 14832345243)) (lf 103916399665325) (lf 69825364451359) (lf 3309861)) (node (node (lf 55528894308389) (lf 136354743648356) (lf 55528894308389) (lf 55528894308389)) (lf 15369543875) (lf 1062977070777794724) (lf 3490135)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 15638077577) (lf 7047258153)) (node (node (lf 401425) (lf 1089622) (lf 401425) (lf 401425)) (lf 3288703017) (lf 1008921229322190992) (lf 1657384043480219696)) (node (node (lf 88520954912905) (lf 14630469649) (lf 88520954912905) (lf 88520954912905)) (lf 3825541145) (lf 51133398294605) (lf 3227907)) (node (node (lf 10805829783) (lf 138550679928886) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 6510338081) (lf 3424565))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (lf 1342104577880973346) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 84672462880915) (lf 17046741118) (lf 84672462880915) (lf 84672462880915)) (lf 1482805) (lf 5704818709) (lf 8523833435)) (node (node (lf 50029859659795) (lf 10200875032) (lf 50029859659795) (lf 50029859659795)) (lf 94905178115550791936065562) (lf 123709890977949) (lf 3195149)) (node (node (lf 6509830169) (lf 126458065109076) (lf 6509830169) (lf 6509830169)) (lf 1144019321196232862) (lf 1153045214564941984) (lf 3326271))) (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (lf 4094009381) (lf 14027432133) (lf 139104127590573)) (node (node (lf 6641530511650192507012) (lf 704519) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 6510272597) (lf 140754468700348)) (node (node (lf 1286173) (lf 12482723880) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 9298167940976408625308) (lf 3162395)) (node (node (lf 11476967587) (lf 15705260122) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 1603340847951945764) (lf 3227975))) (node (node (node (lf 647199) (lf 1187845) (lf 647199) (lf 647199)) (lf 3154468903) (lf 14027448519) (lf 140203773485263)) (node (node (lf 711652314142883974) (lf 17046683655) (lf 711652314142883974) (lf 711652314142883974)) (lf 3825655861) (lf 104576584816600607743361050) (lf 140754603065534)) (node (node (lf 12684861589) (lf 123157382692916) (lf 12684861589) (lf 12684861589)) (lf 139100906021021) (lf 123710025195727) (lf 3309863)) (node (node (lf 88255274414894044026257412) (lf 136354877866086) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 15369674949) (lf 1612345848116068390) (lf 3178845)))) (node (node (node (node (lf 1597603) (lf 3539303) (lf 1597603) (lf 1597603)) (lf 127005875364007) (lf 127556637982856) (lf 15638257893)) (node (node (lf 1450129) (lf 15033475168) (lf 1450129) (lf 1450129)) (lf 11879694480) (lf 5704933395) (lf 203417839091762)) (node (node (lf 720660063086346376) (lf 15301640209) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107974297) (lf 68725718605853) (lf 3326211)) (node (node (lf 12819095707) (lf 119859250413626) (lf 12819095707) (lf 12819095707)) (lf 69823216705567) (lf 53332555735073) (lf 3408183))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 6241755211) (lf 8389501029)) (node (node (lf 29139004497941) (lf 10200743943) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608782356) (lf 14765695124) (lf 68727731888189)) (node (node (lf 10404368998033204142098) (lf 116558433779736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 139103053766861) (lf 3326221)) (node (node (lf 725166411895472272) (lf 139652204838996) (lf 725166411895472272) (lf 725166411895472272)) (lf 1441185969646010416) (lf 1925349) (lf 3440961))) (node (node (node (lf 1679505) (lf 3539325) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 15906480325) (lf 1135037413930401964)) (node (node (lf 47830433718291) (lf 15033171975) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835947542) (lf 6510272537) (lf 69827243663455)) (node (node (lf 4093911069) (lf 15033172008) (lf 4093911069) (lf 4093911069)) (lf 4094074925) (lf 53332690034719) (lf 3490079)) (node (node (lf 1400995) (lf 125359358771296) (lf 1400995) (lf 1400995)) (lf 1663171) (lf 15906709733) (lf 3178833))) (node (node (node (lf 1433745) (lf 10201636888) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 14966972619) (lf 1144045712696983758)) (node (node (lf 1253401) (lf 327697) (lf 1253401) (lf 1253401)) (lf 3825655849) (lf 121510733373595) (lf 141304359002361)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 1135011022429913260) (lf 140202833862815) (lf 3457321)) (node (node (lf 810742502000967812) (lf 16913350780) (lf 810742502000967812) (lf 810742502000967812)) (lf 56630687883331) (lf 15638257831) (lf 3162463))))) (node (node (node (node (node (lf 286739) (lf 3514795) (lf 286739) (lf 286739)) (lf 30239724216359) (lf 15503843527) (lf 7047274597)) (node (node (lf 1433759) (lf 12214255621) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 8781650092566125297862) (lf 7449976913)) (node (node (lf 2214797333) (lf 12215001142) (lf 2214797333) (lf 2214797333)) (lf 66524279136281) (lf 120960977551514) (lf 141304291885280)) (node (node (lf 2080595991) (lf 12214517814) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 1144037465621479582) (lf 3260715))) (node (node (node (lf 303109) (lf 3408241) (lf 303109) (lf 303109)) (lf 89462576903014139050622984) (lf 1486237360290627659) (lf 131407546245323)) (node (node (lf 1812127763) (lf 1916933) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 6107586579) (lf 140754200363192)) (node (node (lf 1269787) (lf 1917073) (lf 1269787) (lf 1269787)) (lf 136351858475188) (lf 68725718556701) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 136351925076026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 141302345490641) (lf 3359035))) (node (node (node (lf 684626317392527492) (lf 3473785) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053937981860438178) (lf 6241755205) (lf 68726792429645)) (node (node (lf 117108257235091) (lf 12080701492) (lf 117108257235091) (lf 117108257235091)) (lf 101716973625493) (lf 6376054855) (lf 14020088513050138345532)) (node (node (lf 102815008776339) (lf 126454038577176) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 139103322218701) (lf 3293455)) (node (node (lf 2617548835) (lf 1917014) (lf 2617548835) (lf 2617548835)) (lf 4765294659) (lf 1892515) (lf 3391811))) (node (node (node (lf 1679517) (lf 3473791) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 5436465223) (lf 7449927727)) (node (node (lf 47832446984211) (lf 15436144742) (lf 47832446984211) (lf 47832446984211)) (lf 105015777091735) (lf 8120967193) (lf 1720444884026638398)) (node (node (lf 10805813403) (lf 16912449576) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 69825364451415) (lf 3178789)) (node (node (lf 55528894275619) (lf 139653010145376) (lf 55528894275619) (lf 55528894275619)) (lf 11953868503918561476612) (lf 130307766132901) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (lf 56628540137507) (lf 15638077637) (lf 7047274537)) (node (node (lf 1187857) (lf 14227767301) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 12396644407632502292496) (lf 1657385143260479536)) (node (node (lf 88520954929301) (lf 14228267092) (lf 88520954929301) (lf 88520954929301)) (lf 31339638497305) (lf 53332555817037) (lf 3187075)) (node (node (lf 6375858207) (lf 126456051843126) (lf 6375858207) (lf 6375858207)) (lf 4228309039) (lf 6510338141) (lf 3277107))) (node (node (node (lf 1351813) (lf 3539313) (lf 1351813) (lf 1351813)) (lf 89464347826477860678582280) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 46734814781461) (lf 8523849851)) (node (node (lf 50029725442067) (lf 16912621692) (lf 50029725442067) (lf 50029725442067)) (lf 94905178124558541550665770) (lf 123709890978005) (lf 3211529)) (node (node (lf 6509830175) (lf 119860995244116) (lf 6509830175) (lf 6509830175)) (lf 860289795624386718) (lf 141302345474209) (lf 3277117))) (node (node (node (lf 368645) (lf 3219847) (lf 368645) (lf 368645)) (lf 3288703013) (lf 13758980293) (lf 139104127639757)) (node (node (lf 117108525703317) (lf 12483354682) (lf 117108525703317) (lf 117108525703317)) (lf 101167217803412) (lf 47834326425623) (lf 139104127525053)) (node (node (lf 837756402579759250) (lf 139648178307096) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124061) (lf 8265136760400524181660) (lf 3277077)) (node (node (lf 3422871587) (lf 123159932829786) (lf 3422871587) (lf 3422871587)) (lf 5570617411) (lf 1876069) (lf 3342661))) (node (node (node (lf 385041) (lf 1105925) (lf 385041) (lf 385041)) (lf 3288719399) (lf 6375989319) (lf 69826438291503)) (node (node (lf 87421443301523) (lf 16644104312) (lf 87421443301523) (lf 87421443301523)) (lf 855785096552431766) (lf 104576584825608357357961290) (lf 141304358756543)) (node (node (lf 10805813397) (lf 116560312827956) (lf 10805813397) (lf 10805813397)) (lf 103916399665309) (lf 69825364418639) (lf 3162407)) (node (node (lf 55528894341157) (lf 138553766936676) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182403) (lf 1892455) (lf 3359067)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 127557309087940) (lf 66527500738601)) (node (node (lf 663569) (lf 14630469637) (lf 663569) (lf 663569)) (lf 3288703017) (lf 5839167571) (lf 1007699)) (node (node (lf 101715631349909) (lf 14630920282) (lf 101715631349909) (lf 101715631349909)) (lf 8120639529) (lf 68725718605909) (lf 3260675)) (node (node (lf 12819112095) (lf 139650191573046) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 53332689952801) (lf 3473717))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 981897982156300482) (lf 15772246187)) (node (node (lf 1220629) (lf 139271) (lf 1220629) (lf 1220629)) (lf 33538930286643) (lf 12544200348022960848916) (lf 8523833403)) (node (node (lf 50031738740763) (lf 98966247473176) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559979) (lf 121510733455565) (lf 3244301)) (node (node (lf 87046200935750735069642768) (lf 15705210964) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019320927797406) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 9887797121271134814212) (lf 3441021) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315234853) (lf 14832771277) (lf 1135037413930598604)) (node (node (lf 7822122132367603810436) (lf 1106006) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772796967) (lf 8120885333) (lf 139104060407996)) (node (node (lf 2214830107) (lf 14227767336) (lf 2214830107) (lf 2214830107)) (lf 68723570860085) (lf 1826911) (lf 3195163)) (node (node (lf 1351843) (lf 136354072559706) (lf 1351843) (lf 1351843)) (lf 1614019) (lf 1603338648727093284) (lf 3342663))) (node (node (node (lf 647215) (lf 1089553) (lf 647215) (lf 647215)) (lf 4228243499) (lf 14966989007) (lf 140203773485231)) (node (node (lf 819738705199775878) (lf 17046757502) (lf 819738705199775878) (lf 819738705199775878)) (lf 31339772813353) (lf 104576584825607806998102042) (lf 140754602934462)) (node (node (lf 14832345237) (lf 125356405981236) (lf 14832345237) (lf 14832345237)) (lf 139100905971885) (lf 140202833862875) (lf 3375401)) (node (node (lf 99517413499043) (lf 138553901154406) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 13208364209916567142438) (lf 3195229)))) (node (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 819750800901554310) (lf 127557309087880) (lf 16712016103)) (node (node (lf 1712273) (lf 15301640197) (lf 1712273) (lf 1712273)) (lf 11879678096) (lf 6107619411) (lf 2039929)) (node (node (lf 828750302635278484) (lf 15302008932) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614297269) (lf 68725987057749) (lf 3350935)) (node (node (lf 14966579355) (lf 123157785346106) (lf 14966579355) (lf 14966579355)) (lf 96114251522628260181950494) (lf 6510223393) (lf 3424567))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 7315497035) (lf 7315693645)) (node (node (lf 46732801155093) (lf 10201653272) (lf 46732801155093) (lf 46732801155093)) (lf 11363446580124630417428) (lf 14295793812) (lf 68726792364093)) (node (node (lf 120407194837147) (lf 10201251864) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637226) (lf 139103053766813) (lf 3162383)) (node (node (lf 1008894837821505680) (lf 14630469718) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1441185969646010400) (lf 1876163) (lf 3473729))) (node (node (node (lf 1286277) (lf 3359103) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 15906611405) (lf 1135037413527748780)) (node (node (lf 30238650343447) (lf 15033491552) (lf 30238650343447) (lf 30238650343447)) (lf 11437233557518980268054) (lf 8120885273) (lf 1720444884832075870)) (node (node (lf 6241394717) (lf 15301640232) (lf 6241394717) (lf 6241394717)) (lf 4094074909) (lf 69825498701911) (lf 3522847)) (node (node (lf 1351717) (lf 126458870415456) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 15638241477) (lf 3211601))) (node (node (node (lf 1695889) (lf 327685) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 16040714443) (lf 1144045712696983726)) (node (node (lf 18143619768341) (lf 1187880) (lf 18143619768341) (lf 18143619768341)) (lf 3825655833) (lf 122610245001371) (lf 141304359002337)) (node (node (lf 2214846491) (lf 138550545711156) (lf 2214846491) (lf 2214846491)) (lf 1135011022429913244) (lf 140202699612367) (lf 3522857)) (node (node (lf 1026915284114751620) (lf 17047568510) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 56630687948871) (lf 16040911047) (lf 3318163))))) (node (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (lf 56628003282983) (lf 1035941177349128326) (lf 66527500755045)) (node (node (lf 1695903) (lf 12214902838) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 1712209) (lf 7449976881)) (node (node (lf 1677893641) (lf 12482723857) (lf 1677893641) (lf 1677893641)) (lf 3825639465) (lf 122060489179290) (lf 141304291852512)) (node (node (lf 4228112411) (lf 119858981978166) (lf 4228112411) (lf 4228112411)) (lf 4228341807) (lf 1144037465621381278) (lf 3309867))) (node (node (node (lf 565253) (lf 3441009) (lf 565253) (lf 565253)) (lf 89464347826477860678582308) (lf 120410416455883) (lf 131407546245291)) (node (node (lf 3422773267) (lf 1917061) (lf 3422773267) (lf 3422773267)) (lf 3959873587) (lf 1744981) (lf 17181909176)) (node (node (lf 32437673631771) (lf 16643981329) (lf 32437673631771) (lf 32437673631771)) (lf 136351858475160) (lf 105180088500219139439820828) (lf 3547567)) (node (node (lf 1318945) (lf 138550948364346) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 123710025113761) (lf 3391803))) (node (node (node (lf 237585) (lf 3506553) (lf 237585) (lf 237585)) (lf 1417261) (lf 7315497029) (lf 68726792429613)) (node (node (lf 117108525670547) (lf 12214255623) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 6376054807) (lf 1711436585126035516)) (node (node (lf 120407194820755) (lf 15704719384) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 139103322218653) (lf 3326223)) (node (node (lf 2885984291) (lf 16643981398) (lf 2885984291) (lf 2885984291)) (lf 5033730115) (lf 1925315) (lf 3178821))) (node (node (node (lf 1679533) (lf 3506559) (lf 1679533) (lf 1679533)) (lf 8707709976289488486564) (lf 6376005711) (lf 8523735119)) (node (node (lf 47832447049751) (lf 1916935) (lf 47832447049751) (lf 47832447049751)) (lf 104465954168998) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 10537361557) (lf 17046683688) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 52232909938719) (lf 3195173)) (node (node (lf 29140078370853) (lf 126459138850916) (lf 29140078370853) (lf 29140078370853)) (lf 13758931139) (lf 128108474179749) (lf 3424599)))) (node (node (node (node (lf 1597573) (lf 3539301) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 14027366537) (lf 66527500754985)) (node (node (lf 139273) (lf 14228168788) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 15101206735) (lf 1657385143260282928)) (node (node (lf 101715094462613) (lf 704529) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 68725987057755) (lf 3195139)) (node (node (lf 86441664369572614550798358) (lf 15704965174) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228309023) (lf 53332690051153) (lf 3375413))) (node (node (node (lf 1613957) (lf 3359091) (lf 1613957) (lf 1613957)) (lf 89464347826477860678565896) (lf 120410416439491) (lf 16040943819)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 6241820741) (lf 8389615707)) (node (node (lf 50031738724379) (lf 17046683665) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 123709890977997) (lf 3227913)) (node (node (lf 2214830105) (lf 123159530176596) (lf 2214830105) (lf 2214830105)) (lf 1144019321196298414) (lf 1153045214564942032) (lf 3162431))) (node (node (node (lf 368669) (lf 3375485) (lf 368669) (lf 368669)) (lf 4094042157) (lf 14832738507) (lf 139104127639725)) (node (node (lf 117110136316053) (lf 14227767303) (lf 117110136316053) (lf 117110136316053)) (lf 103366241058964) (lf 52232641372183) (lf 140754468831452)) (node (node (lf 981871590655615122) (lf 12080021544) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107771) (lf 9298167940976811278492) (lf 3211543)) (node (node (lf 3422904355) (lf 125358956118106) (lf 3422904355) (lf 3422904355)) (lf 11880072519325024026691) (lf 59930162274341) (lf 3162439))) (node (node (node (lf 647185) (lf 1089543) (lf 647185) (lf 647185)) (lf 4228259887) (lf 7449862223) (lf 13503584176538181550126)) (node (node (lf 100615582834835) (lf 16912449543) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 104575551798932480008470554) (lf 140203773386943)) (node (node (lf 12684894365) (lf 12080300084) (lf 12684894365) (lf 12684894365)) (lf 139100906021045) (lf 69825364418591) (lf 3211559)) (node (node (lf 88253503491431971867082756) (lf 139653278580836) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 14295867589) (lf 1612349146718330950) (lf 3391835)))) (node (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (lf 100617059360931) (lf 114362498449544) (lf 8121032745)) (node (node (lf 1187977) (lf 14630821978) (lf 1187977) (lf 1187977)) (lf 401453) (lf 6107603027) (lf 1007667)) (node (node (lf 101715094446217) (lf 15033171985) (lf 101715094446217) (lf 101715094446217)) (lf 8120639513) (lf 51133398294557) (lf 3285391)) (node (node (lf 14966595743) (lf 116560715481146) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 6510321745) (lf 3522869))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 29138736029715) (lf 1187847) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834789) (lf 121510330671253) (lf 8255135803)) (node (node (lf 50031738707987) (lf 100065759117336) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559963) (lf 139103053766869) (lf 3260685)) (node (node (lf 123705863954585) (lf 136353669906516) (lf 123705863954585) (lf 123705863954585)) (lf 4228358193) (lf 1153045214430625952) (lf 3375425))) (node (node (node (lf 1286289) (lf 3473789) (lf 1286289) (lf 1286289)) (lf 7315365933) (lf 15906513101) (lf 1135037413930598572)) (node (node (lf 7822230220957683957892) (lf 14630469639) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 5839167513) (lf 1153060608667254972)) (node (node (lf 1946378261) (lf 704552) (lf 1946378261) (lf 1946378261)) (lf 68723570860077) (lf 53332690034775) (lf 3244315)) (node (node (lf 11476983971) (lf 138553095848026) (lf 11476983971) (lf 11476983971)) (lf 13624729795) (lf 1603340847750348836) (lf 3195211))) (node (node (node (lf 9961593105864873607174) (lf 1187973) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 16040730831) (lf 140203773452495)) (node (node (lf 819742003801809030) (lf 10200743953) (lf 819742003801809030) (lf 819742003801809030)) (lf 31339772813337) (lf 122610379350219) (lf 1153061708313116862)) (node (node (lf 14832607389) (lf 126455917625396) (lf 14832607389) (lf 14832607389)) (lf 139100905971869) (lf 123710025195679) (lf 3408169)) (node (node (lf 125906229436579) (lf 139653412798566) (lf 125906229436579) (lf 125906229436579)) (lf 8412670172895966150788) (lf 1612349146650951718) (lf 3277149)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 1035923583015338118) (lf 127557309071496) (lf 16712016101)) (node (node (lf 1204243) (lf 15301910628) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 5839151171) (lf 206716307046456)) (node (node (lf 828746454143238280) (lf 15435874321) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614297241) (lf 68725987057741) (lf 3416479)) (node (node (lf 12819095703) (lf 125356808634426) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 12986944728738600452128) (lf 3473719))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 129205167055019) (lf 5436448837) (lf 7315693613)) (node (node (lf 46732801187861) (lf 327687) (lf 46732801187861) (lf 46732801187861)) (lf 11363464594523139899412) (lf 120960574849172) (lf 1711436586065690716)) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (lf 104466222637210) (lf 123709890928845) (lf 3211535)) (node (node (lf 1008894837821472912) (lf 15033172054) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1441185969645944864) (lf 1876131) (lf 3522881))) (node (node (node (lf 1417349) (lf 3383707) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 8707854109071898132676) (lf 1957999)) (node (node (lf 47830836387863) (lf 15301640199) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835849238) (lf 8120967253) (lf 1720444884832075838)) (node (node (lf 4093878293) (lf 15435874344) (lf 4093878293) (lf 4093878293)) (lf 8389107765) (lf 69825498701903) (lf 3211553)) (node (node (lf 29139809902627) (lf 15705309280) (lf 29139809902627) (lf 29139809902627)) (lf 55530505150531) (lf 15638241445) (lf 3244369))) (node (node (node (lf 1302663) (lf 1089576) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 14966972615) (lf 1076488969238724782)) (node (node (lf 2214797335) (lf 12080021521) (lf 2214797335) (lf 2214797335)) (lf 8120639543) (lf 122060556427466) (lf 141304358969569)) (node (node (lf 2214846487) (lf 139650057355316) (lf 2214846487) (lf 2214846487)) (lf 1135011022429847708) (lf 140202699612319) (lf 3162411)) (node (node (lf 1026919682161262724) (lf 138555109113976) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 12027664488512300269574) (lf 16040911015) (lf 3342687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 15637995717) (lf 57731273498665)) (node (node (lf 1695919) (lf 12482723845) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 6510223439) (lf 7449747505)) (node (node (lf 3825410069) (lf 12483436602) (lf 3825410069) (lf 3825410069)) (lf 3825639449) (lf 1810525) (lf 141304157634784)) (node (node (lf 6375596059) (lf 123157516910646) (lf 6375596059) (lf 6375596059)) (lf 4228341791) (lf 1144036915530023070) (lf 3457325))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (lf 89464347790445215167578120) (lf 129206509478091) (lf 15906726091)) (node (node (lf 5570256915) (lf 16643981317) (lf 5570256915) (lf 5570256915)) (lf 3691405347) (lf 5704933445) (lf 16712007864)) (node (node (lf 50029859676187) (lf 16644186232) (lf 50029859676187) (lf 50029859676187)) (lf 136351858458776) (lf 105181121531399715726917660) (lf 3383707)) (node (node (lf 2214846493) (lf 139650460008506) (lf 2214846493) (lf 2214846493)) (lf 140200551833775) (lf 141302345490593) (lf 3440955))) (node (node (node (lf 368657) (lf 3539321) (lf 368657) (lf 368657)) (lf 3020251173) (lf 7315628109) (lf 13429788191944442740780)) (node (node (lf 117110136283283) (lf 12214919222) (lf 117110136283283) (lf 117110136283283)) (lf 103366442524836) (lf 52232641470535) (lf 141304224653533)) (node (node (lf 120409073901723) (lf 136349643374616) (lf 120409073901723) (lf 120409073901723)) (lf 4094124085) (lf 139103053717709) (lf 3522835)) (node (node (lf 3422855203) (lf 16912449622) (lf 3422855203) (lf 3422855203)) (lf 5570601027) (lf 1925283) (lf 3195205))) (node (node (node (lf 918828892453732484) (lf 3539327) (lf 918828892453732484) (lf 918828892453732484)) (lf 1433647) (lf 7449747535) (lf 8523735087)) (node (node (lf 84022336846697872777953286) (lf 1917063) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465954168982) (lf 52233044189211) (lf 141304358887647)) (node (node (lf 12684861595) (lf 100067638165556) (lf 12684861595) (lf 12684861595)) (lf 95509714816837451367415836) (lf 69825364451407) (lf 3227941)) (node (node (lf 55528357437477) (lf 15705342052) (lf 55528357437477) (lf 55528357437477)) (lf 14295802051) (lf 130307497435301) (lf 3473751)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 15637979273) (lf 8121032805)) (node (node (lf 270353) (lf 704517) (lf 270353) (lf 270353)) (lf 401455) (lf 15101206733) (lf 1657385142991847472)) (node (node (lf 101715631349911) (lf 1187926) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 53332555816989) (lf 3219847)) (node (node (lf 10805829787) (lf 136351656640566) (lf 10805829787) (lf 10805829787)) (lf 8523341879) (lf 53332690051105) (lf 3391797))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 1342097980676988962) (lf 129207314800843) (lf 16040943787)) (node (node (lf 10403111059) (lf 17046683653) (lf 10403111059) (lf 10403111059)) (lf 92484965266054652776169490) (lf 6241820693) (lf 8389615675)) (node (node (lf 32437673615379) (lf 17046839422) (lf 32437673615379) (lf 32437673615379)) (lf 94905178124558541550600218) (lf 139103322218715) (lf 3178765)) (node (node (lf 6509830173) (lf 125358553464916) (lf 6509830173) (lf 6509830173)) (lf 1144019321196298398) (lf 1013431976714698912) (lf 3277119))) (node (node (node (lf 630813) (lf 3391869) (lf 630813) (lf 630813)) (lf 7315267629) (lf 15906480331) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 14228185172) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163456660) (lf 12617996332616565440534) (lf 140754468831420)) (node (node (lf 981886983818403986) (lf 12214255656) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504365) (lf 9298154428528259072156) (lf 3227927)) (node (node (lf 11208532131) (lf 126458467762266) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 1603340847951945796) (lf 3211591))) (node (node (node (lf 385055) (lf 1106053) (lf 385055) (lf 385055)) (lf 7449485359) (lf 14027448523) (lf 140203773485287)) (node (node (lf 100615985504407) (lf 16912539772) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 104576584825608357357961242) (lf 140754603065566)) (node (node (lf 14832378013) (lf 119858847760436) (lf 14832378013) (lf 14832378013)) (lf 139100906021037) (lf 105784551419033653416149022) (lf 3227943)) (node (node (lf 88255274378863047984037892) (lf 15705358438) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15369609413) (lf 1612349146718330918) (lf 3490139)))) (node (node (node (node (lf 1597587) (lf 3506535) (lf 1597587) (lf 1597587)) (lf 127005875298467) (lf 1044949476048404616) (lf 136904835916005)) (node (node (lf 1319057) (lf 15033171973) (lf 1319057) (lf 1319057)) (lf 401449) (lf 5704933443) (lf 679987)) (node (node (lf 101715631349897) (lf 15033573472) (lf 101715631349897) (lf 101715631349897)) (lf 66524279021593) (lf 68725718605901) (lf 3293443)) (node (node (lf 10671579287) (lf 12482953274) (lf 10671579287) (lf 10671579287)) (lf 69823216705583) (lf 6510321697) (lf 3359031))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 5167996997) (lf 1941613)) (node (node (lf 46732801122323) (lf 1187975) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608782372) (lf 14765695172) (lf 2072701)) (node (node (lf 10404224882845128286226) (lf 102264782405656) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916399583387) (lf 121510733455517) (lf 3293453)) (node (node (lf 123705863938201) (lf 138552693194836) (lf 123705863938201) (lf 123705863938201)) (lf 11806195463340117327904) (lf 1892581) (lf 3408193))) (node (node (node (lf 1417361) (lf 3506557) (lf 1417361) (lf 1417361)) (lf 90673421238059478307651620) (lf 14832738501) (lf 1067481769849749676)) (node (node (lf 1237015) (lf 14630838362) (lf 1237015) (lf 1237015)) (lf 11437260579666835947558) (lf 8120967255) (lf 2089087)) (node (node (lf 6241361947) (lf 14630469672) (lf 6241361947) (lf 6241361947)) (lf 68723570860061) (lf 69825498701915) (lf 3277083)) (node (node (lf 1368227) (lf 139652607492186) (lf 1368227) (lf 1368227)) (lf 1630403) (lf 13134568226422339960868) (lf 3342667))) (node (node (node (lf 1302673) (lf 10200743941) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 13893198023) (lf 140203773452463)) (node (node (lf 819742003734659206) (lf 10201735192) (lf 819742003734659206) (lf 819742003734659206)) (lf 66524279136309) (lf 122610379350171) (lf 140203706269886)) (node (node (lf 8117414157133615939732) (lf 15704948788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 851282596235411612) (lf 140202833862863) (lf 3424553)) (node (node (lf 125906229502117) (lf 16644915320) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 15638257863) (lf 3342685)))) (node (node (node (node (lf 73733) (lf 3342703) (lf 73733) (lf 73733)) (lf 26940786663461) (lf 1663051) (lf 136355080093924)) (node (node (lf 1543675923) (lf 15435874309) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 5839151123) (lf 141303956185273)) (node (node (lf 828750302635278472) (lf 15436226662) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614280857) (lf 68725987057693) (lf 3449251)) (node (node (lf 14966579351) (lf 126456320278586) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 123710025212113) (lf 3506487))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 129205167022243) (lf 6241787981) (lf 8389501005)) (node (node (lf 83418980732527781374738436) (lf 1105960) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11363464596172608667668) (lf 120960574849172) (lf 1711436586065690684)) (node (node (lf 120407060603027) (lf 123155503644696) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 139103322218709) (lf 3244303)) (node (node (lf 1008894837687255184) (lf 15301640278) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1441185969377509408) (lf 1925351) (lf 3547567))) (node (node (node (lf 1679493) (lf 3408255) (lf 1679493) (lf 1679493)) (lf 12684992677) (lf 1695823) (lf 8523735143)) (node (node (lf 47832447000599) (lf 15301927012) (lf 47832447000599) (lf 47832447000599)) (lf 11437260579116744491030) (lf 6510256153) (lf 1720444884831944766)) (node (node (lf 6241361941) (lf 1916968) (lf 6241361941) (lf 6241361941)) (lf 8389107757) (lf 69825498701855) (lf 3277089)) (node (node (lf 55528088969251) (lf 136354475212896) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021443) (lf 15369543845) (lf 3342673))) (node (node (node (lf 1433735) (lf 12080021509) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 16040714439) (lf 1144045712696787118)) (node (node (lf 1677910025) (lf 12080783412) (lf 1677910025) (lf 1677910025)) (lf 31339772715033) (lf 122060556427418) (lf 141304224751841)) (node (node (lf 4228128799) (lf 102266795671606) (lf 4228128799) (lf 4228128799)) (lf 1135011022027194524) (lf 1144037465621479630) (lf 3195179)) (node (node (lf 1368103) (lf 139654620758136) (lf 1368103) (lf 1368103)) (lf 13893165251) (lf 1071984270166769830) (lf 3473761))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x187455d8af711352c0e577889a8f5f1d0440e87ae96030d744554ad588ca2b5257fc4b505991ff639288468ff321243fc47458ffa1c6e03a871b0e892bf61a9832c95f705242824adf853a0aea541c31b0d4d040607e8101111e2b7c26d84d915052be61b686d295ef2b845774af582920d0a3bdc7250ef52bce33486da95c721043bb4a83914e225c5418ae295e315743714aef804a008c2e94aed944a1e42575c65f0bd92ba632f86030bdd2b9e1d0833c95cb156c36f4adf81be220c06b80230042136c26c84c50202229c44b8ae30dfe2b7c4558381156621fc1ae82bf0f1e21ec38e82970f6e0f02571c0250046007c35086010c3a21ec44d8297045a174c570cad10ee92b7e37e88af0dbe216c39387b5077e0a5c43d4add8cea1bba56dc28701112b6618d86a495af2b4c3db4ad588ce1b6a55dc023003e180455d4ad390a21e3a568c851100d2a4e511865f15252b3e1f684b6959b1e5c42e87b495971c7c41f475190921d42564c83f10821ee2563c6df08da1b723a9c84b0ea52b163008023003e2b0e14b822c958318e430185d0957f199436d4abd86da0cf255dc22910f52ae64218ab788e617ba55ac3f300cd2ace18d82e695630d3436047798e421de2557c42f0a092ab6328806695571b04554c83d154f21444274aa58046008414e82bb05ae2a8e51f878c95431c744084a87950e1de254fc52b09fd2a76392879495371c9c42d86dc953320f4428878f05751f8642887e0952f174c54aca1d0f252a4e36e8a9190762a3e42e885a951b29dc41d4a8b907e210441247158e2a04e2544c50d0d812a1e4148842950b1c2c3be822e95071bf437f88af0d5622aa3b7c8390edd2a0619587a38e4e1e8a53fc02300420aea53ec3f10839298630b86a08fa31924367473d8e7e20e43e8470f80ea1cf4387877f045d1e0e530878e8e2b1d5c38a8783045d29ee18d82e894f30a7c1a982b694ef21744074a758dfa1a92539c0c7097129962268a6494df11fc5374a718cee11fc0444a6f85160222536c5c3003529ae227825d00cd107e20f89dc94d30bc43018297040e07a42f78a67844a203c42e877294cb113c3664a63900e2986428883c94bf0b5c2f788158f3a11ce4148814883f107c319847294bb05d419e4a5b867a068427f4a57829213fa50ec72110151f0606f82d889db081c16b447391b622643e0847313c61ac427644738f82236c44c847313c21ab4276c4ed139511ce20f8473143a1f0420f8239122e22640b480670a8e28e423986cf0df2280a3e0ca57083e11cc3e0850513961ac44f186ad13c2287452d86c70ddd296e52b88db122e107c23987c10a0a272c35889e30d5a278450e82390d2a226436785bf14921be437b89db13be0e041d0898705fa288c41d87270f2e0b6406b80b102e6019c2a38a0294af18bc20f4a1d8c521b4a3e0c473083e08f411c87c113961ac435689e313c218a436786eb06791f0648b88db1132140c52b89e30d5627843e0853b00cd11ce20f823d122e236c19b8a1d13c611cc4f086ad1396141452bc57d0af60222239ca1d13c6107c1998337047a08e448b889906e20db4525806708e625c252ac71d0f1e0ae2239c5bf13b611cc37c8a538c5e1bc2239c9df06120d1434a86090d3a20f438e878f057202cc48b88db113218bc52486f70de202c4364819f011211cc22e83ed1405294630086a0948b001c0f58a44943b107c19b8239122e226435586b113c2272c1b88a508f8314e4281441f922e226420f83410f8228744f186ab0d6227844e5837106de29462818a4f8a72019a50ec7c1083e0d041a1891711b622641d283a3149e022431a8a4b13c21ab44e5857b0a091f0620f83410686245c46d88990f82278c1d283a30112109c2178a1c94970dc451c4a1d93961ab44f0837106de019a3e0c6ab13c20dc4529441f91b6226420f84ed8292292220fc41f02ce245c44c89cb14aa1ab4525441f82461a54349891711b6226448a88d9112e295c04e8149027a02b40a189cb06761ac4356838113c627841d083a31472261c0448a5108be109c20f85bf0da61b3c4ed89bd0a0e152c37c89df05fa287441d87270f2e1f043f582d705b213b4105820d01ca133403a873d0e1e1c3400383cd14b30f6c25d4a5791b622645244a5593961ab44f08a51122e22641a2816706de0db40338971089a272c35689e10d62278c34a85b90d9a276437c89df0612288441e871d0f1e0adc0f4895894a7245c44c86ab0d6227844e5836f0856019a528c91711b6226431a85c50b8e006c0a4814313961ac44f18a4f8ce619c40444a4d8e7a1cc6029870f0e61292e51c89e08e131c240034a498b8a171c00d4a47800e2916029870910921cba521c2d7148320ec51fc85d0f2d28f630785d094771cec42487d8947319343258066946f10bc51ac57b09f928ce1ca86dc946318e4517c35d0d7d28b6105820d1457001c03a870d10961cf2514c73d00e9289e35e8a258e3e214a511c6090d392886307869c943b287434e8a1f8c2a256250ec31312b1286e06684ba943303341654a178c1225d250ac2fd0626253a509c609136128465018a0f87e212da506c2ef058e282e17e830912cd282650389e90c0627c2503c60f0c122792502c9bf09ae2762501ca03140a26a426b89ac940b137426989bc940726d44e284d113bd) (ReplayFast.packedGroup 6 0x90a38fc4c912062e545cb807700b2015c02a88ff06fe1c7c4838ae7074213dc0a6854d002a168403c80570676294c121471f972e24ac1ae84c912062e64493890f0a0e2ac414f884f10a61c7438f87b70f221c9c48b85a10d4a0bbc18e82b911ee23ec14b810307811c9e04b809509b223dc18e8121016623ec18282b889931c8c5cc8927172e24ac5ca890f0a0e01ec03b805700aa13242d086eb122e160427b84d911ee1f8c47f837f06ba0a74178872710a61c7c3c882b7057202cc25d83f112362d1e0f488fa8fc7025c04a831f170d1c9e5588b6e8993141c5cb892b1732249c35086a505de1c9c47b8b0b11fe23ec1ae82970c02186c30e891f1236081c31c81e90d8a0894264884e8e4f18044878b99124e2e5c49587230aa6141c04d809501be136448b861d0a56246c489863909361ab435e884d10a61c9c38f87e31012133c5a385ce973b1abc1a986c097331c8c5ce884f0e3a20f45cc88ff06122cfe5108b3e9733243c5ca8b99173a213c38e883d172e24ac391850712261ab459c870b167f1a7448d860114f92ce617e83151672240c47b80ed019a2cfa5cecb971256141c5ce8ba18d7a18e45cfcb5112352e765ca8507172e24ac55889070e46015c43a86ad1246244c2b984f7122e138c47b8b9d0d8a0d141ae88ff019a12ec166834107e207440fd4b9d8c7216e448d4ab18d5e2ac253ec09b012a29f25cdc3a10de12e662b984d7122d2e5e391807b00ee14d429f8580972b1c8c03d80770b0a14ac2c34b938cbe1b6a385ca210c721c2a5c8ca7710992e3e36081e910b22a7415b4b8d90b62e2e42e88209713026c04a86010c2610741f8891a970f03340904b85961a1b025c1cb0d0db52e06385869c96ff0a7415b4b7d816629625bdc3810d1619743784b79818e0b325bbc323019a0c925bac1b111ed2c560f485d08f2f2c543cb4b7383d2174a5b8c62f06852dbe19e890696db087c3454b6b8c6e173a39ec3fd0e7a01d25b4c0bb05752d9e30088fb16cb081c2f74aa1840e1a642f78aa1105d2d8e1c78b1316c30b5c5afc8610f3721043cd4b5d90c22d6e420881296b30aec25885d296af197c5aac91f16a716fc4914b518b72248a59dc015002e1722536c8b710ea17045364b39812e02541778315023e23da391c90b121e2ce448580950e46025c59d811f11ee13544874b43868a1b0259dc723121e242c04b809500aa21d45a185a11676135447b811901aa005c350809b012a01ec45b805910ea18741fa861b080a10525a7c1e9057d2cee18f8b3a969b0e3c16e4b4b840e2d2614b822a968f0f6c5a2c3f708292d0e4858b3d121d1c8e487890b0e462cf626889168e47242c4878b391216154c2d08b3d121e2cec47f8097012a015443a872301da0c7406a81208e47035c485890f0926026c04b809500ee22dc02c8875120603dc14e8015002e02ac057812105de23ec5a1879f0e461fa426783f7083618741fa8414968701e402b82db05b2081c1c0838f0706247c49789070de20d0c3378242967b025c04a8077116e2cf45a0892715b203d418f81209683134c4874b3f812e025403b88b701e203dc18c8120967b243c03b88b7015603dc56c8b389677135447b4b3989a6249a59bc07900ee0db456c83aa966b0a5c3454b338cba1bba598ca630ba12cbe29786d08f7b10d428247258e4a1ef2596c55b0db52cae06f8b29854a0b62512ca2510112c9e18d82c6964b037c591c38305b12c8631b86d2963f0d14163470d90961c32526ca4d00e92c7614e82d8963706ac1c683be817302e415c4a27868e0eea41fc309053e0d1c15b472f8e5e014a385ca27107d1c263858708960f0d743604b0181760ae2370c3890dc10dee1e8844b07e90de61bd806106f12b1622b83f4957726fc30189c0954b22842db889c949f14ec527478f89921e3a3fec8430d391e563ca87fd0d3921de25a841c90171ac4589472189a6222a16ac88b09a6223a113c53f07e212fa111c38f0db904060808223163621fa111c8a702020bbc06b8aa50c02089a080c2d5114e040443b82230d2a008c01086a1161621fc15d878f0e3a1dd4562887a8447229c16a8695004a008c01082230c02202c43f82bb0f1e1c843c9480b914e088c06b8aba8e431c7439087751016174c44d8617160e227a111c8a704461a9a552c6a7114d088e45382d50d2a040443b802300420c7c18e887f110621ec15d878f0e3a1dd43db8223115e0e3c4518aa5040e16fc44f42d585aa2c0458dc30510f52c36547884c960321fc16a88a705de1a9c30080d7044f008c00f8b01110629ec0ff887b052e089c3ba871d100e2b0a580c2f910f52a6e32f8a9a9587180430e8b0285ab229c16a810110ee2c3443f86a50046008418e888310f60a7415d878f0e3a1dd456286a085ab229c44782d50d4e180430e861b10f6226c44f8aef15c22b0a264c8510ee90b56586887f020221dc0118021063a220c43d829d05761e343c787270e3a20b442d87750f6e088c4578b1309921a62111c023003e0a5c11182d50df22c041dc4b198ab62c4a58bca95057d2c5642e880496270e3c36f4b1190821f92587c85d0fc52c360808877063e035c3538abb8c362aec43d889f03fe081c53d888296170c7c3524b09863e1a9a583c87b1587008c00f860b15852c1612f82ca95ef29dc4024abb8c02)) (q (ReplayFast.packedGroup 6 0x2ff612e824297f7147c5fcc3650d812fde13d827905ad2fd62af86de97e7057c15c473780a61fec39b48278a1a26aa3ffc82710521ffa5eacbd50d112fc635586be8f5f1ebc03a470d8e1a001a3e4c8390f911f1e42587c697df075419d4bed8d5a143435e4beb868a213e428884f0d7d2fa612c833a97cf082c2f74be5891e16ba51dca3b00e92f8e11f833a97c30f6c2e94bdd87ee2f725efc9a909b624e25eec48508292f6e31c86be971718e45eb480f9716203a5ecc49b13552f5e3458bd58d7e195655388228ca7194c03286548f9b21243e648139082204c2f74bd38c222cd210bc21705d92f4603180610cad2f3e29a86d1075f13fc27e826302ce299403343ad875e020c1d64bcd8ada1b7a5e5c95913c6266c14b838907712f261428242978f1e0c15b4bc58a92151c0334bc38a8615140334bc180c601941bb4bbf83420ec25dec2cb058e05c40694bbb869a26825dcc2f9054a2ede1c182d6905f20bc34c4adb80762b6a5dac029005a12ea5d9c3a90de52ec614f829d12fd2ebe0f48baf16291cee424873a975f2a5415b4bab87a210d25d0c5ed15ee173a59fc029005a12f259ec7070ddd2cb602a89270e47243c0828723167e245a391c0550e451dde4878777020929262978a0290b70a7c15b480987420bb23bbc5350eee242a403c6f90ddd015608280550a6a242c48787778a5e2cf2318c6ab16590fa635586bc80ab01544958b53123e132403c807710ea22dc42d83e90cba197c5d58923125e18c437b890707020eac1a6880710a6213c42088511012204c3db87771742292425d80ab05d22d140ff85f0975b18dc5cfc2970d21201e49584c916a6247c1f48bab0cbe24bc31889070a0e2ac21f4cb531256015442d8b9f123623ec31c83e9168a0f6c2e7880710a2208c59a43e996a6247c02a885b0bda2044428884f07d1216e300885a968b026c04a8b4497430f6c1f8891b0c72294e30185ce87d3141c4958ba1125604143578a53120d015649584c90136025c02a80590aa20fa42d94bab8cba197c377892e87d32d4c48f809b012a22dc03d85070dfa24bc35583e9123618e43018b750d7a0fdc429841510820f6c40485ce87d3187420e841b07d210125d3c66f0ddd2e964208808972b18cc2824b91852e0efa5a0c29d160e0bc45a04b758d5618e45758b910d792d06429879b05b11e863df87a0966f18cc1a1454f8d2a1b72082c4c90136025c02a8059020a242c2a5854f172a2d044934105974e14fc48b81050e45216e04d8095116e01ec20d841d07ce10123f2ca910db51f8e1b683aa820b2e9c5a884c90fca041449786ef0de61a9435087e3123e19741c0805700aa216c31b86cf068a2cdc1bb877707421ee4481884110262d9a42dc91f0d42180448d88fb10b621044128b3490b723ec300880910262c5447f8ad916ce240a082cba70a7e245c3f28b511226155c358891b174a0d140828903071e2c4c42d885d0f6a1a943bbc2ef16ea0ee2082cad90d4a1a8447f82ef063a180447b88fb03620a5c0f483c10f7221043bb8791045a041415f4ba59226155c358891b00ae016436786370cae2e941c08389120e18a419d4ba596de247c301865f0dbe218c41488270d162dd614b88fa96df186c35047e58fca243a43bc60315d62d7436f47e597562e9c29f891712261be449785570d621b2404d8097012a141c24d8ba510c2217c42d884110a221743f287ed0f6a13bc0918b6f16ea0fdc26780d709b223dc08f81190d3e21da5bac09b012e025420a841b096a23ec14b83bf0d3e04845ba4ba59226155c3588ba497572e9c29f891712261be449785570d622d445d582ef0136025c04a8415096a048447d831111ed2eae48d83f71756247c301865f15d62d7436d4bab85de2ea630d86a6974f2d4448984c90136025c02a80590a0e15342d98ba9174e249a5d4c90f012e2ea4177809509b623dc09080cd061223fa5d3cba7121d2ea6264809b012e015402c854d0b66244c49586ad16a2246c283890f174e1c2c4934ba792561ab448d86fd125e18e42b186bd109a217442d8ba596ae1b6a5d1cab115521a725cfc61d14f92dbe1c0838916dd2e66431868f172f20a44134b958dfe16ca536cb41121520061c486dc8e7f1cfc03a47e38cde248a38ec803100118c631883a11206141c02c805512561c74489854d0d5a1bf449382fd0e162e7a38ec92b0c620e8448187e30dfa249c17e8a53109e1c7441e8a2314422e5448f4a538992141c45b8875124629242dc81491236141431c86330d8a0d141a047e38c620e84481838100aa01642a889171256132428388b700ae21d43838923149216e40a4891b0a0a18e43198341068a0dfc36287e3109e23dc38e82fb03621edc1dd4727802e05243de471f8e3e245a318c631099201e403b805700aa1bdc19d833d14a6053400a872694a7052452946318d92015c02a837f0d920d1453686fd0c612cfe2958b3989a6242a318c4c900f6016402a86f7167218c42a74b399256249c283852b12261ab4360884f0e3a20f459c8b3e972b16dc48d4a6d8d92132403d805900aa153437b863194a6005c0a48505068618c421a4a5380f601e445b887514da292433e4723924e1c7e26b890e89931c8c4878b99124e1c7c3f188f70992168426c891689931324481871f17322b6449347278c5e) (q (ReplayFast.packedGroup 6 0x12ac2e94cc389be24f2551caa31159330654a82ba997f125c24c8708997b128c3884cbb923a23845264cb983d22df265bc86f1112252c18e899296fb2b4456985d316fa0aea65ac4a10f8532ce102820114551f963f2869c99630c2434e4caf99162582656c29707710d3e1a78cab83ca0ada654c29710dd329e25184a1026628aa652c9b719472784650c4d1138d327e4f18c9d939213444dc4c9b992e32662dc89c2992f16e464ac9b309a22772649c1750a9532465728c11191f1c944334c8d8c3a1a82645c297060a0ee23aac139017e1d243aa4c89872a0b62643c7c310be1b6a642c9ff13c6135c4e44c8387320e5c5264c81817e1c4c3a54c7f854a3162639c29f18c631ca63ec31d0d4931ee09a8a4698f327644df85551399315e62b89aa9227244c009800f00221fb263bcc61135d31d614f8c738e8e1e344564c71852e21aa637c29f0f8531b626889ca98d7266c4ca8c6989a2265a633c96b12e23196268896c98c71acc35a89d698c3276426889be8e9f1d3c39f4c5f92b23176268895498b730a462cc7c310bd315e4e58c5589a226ea55bc207156d314e4b7855512d931463ea8420989f0c4c184894c915b0d1c4564c4d8d661ac44cc4c4b8d6630aa624cc491896272c2b189bc9897155c2ad89ba9893278c4e4855513ad311e15282d6846b08d431a4c4593be14344e94c4387060d341dc4c4192b2135c4aa43178912121c52643038606253c18b893486070c0c1808930987f066c0a64c3d8c26259261dc6af134130e60cf80f4986f06c42ce4c3588fa1012619c6ad13a130c64ee850d13a130ae6158c2f87121b7a616c19b029530ae589897e98530e5436f4583805600a4165457f8b0602142bf4c27810201f42c24c258d5e1aac4d34c23833e03c2610c3ed082923be1f3841491bf23bc46f4c1f833e03da60ec6110c2a27a260dc1d3058d306660c894f05f624c260cc31105f224d260bc63913cd304e4ec850d1399231e4c488c712cd23be47789bd09b624fa5d7caeb0a9a12da575c4bb02e612da479c6ad0d5e2662477c4d709c624ea475c83309ae006a473c7ed0a1a20ca45dc0151175238e3578b9d0d7a18e44b948df93be271426c894691b725c44b684d712f1235e1a986af0c72231c57686be91a7018c0a544cb840e1f0c2f884cb05b5233e30a869c919724cc18e8966918f07a453c48c38c06257245fc989063a250245dc0c7116f0b2c164825f03f522b614f8305112b07a415b488987060be41dc48758c3a1a9a437c1b106220f02435c2a507060be410382d710bb2b341dc485183ce17423ffc59d0ffe1a42425c29d182521263038bae9083180c575401b9122006a41cc88d107120de4428836906b22b441a4833913220ca418c8a9106120be458882e905b22944164829910220a240ec8791039200e45088028ff722743fd47f390fa1fca3f7c8890fdd1fb644a87ec811321d404447eb90ea1faa01bc027006d1ece00e87b28087009c0214041811a00bc020408990de0222009c013011100460088088801f003c044401b91a6006a41cc8cf003520de463801a906b23bc00d483391b6006a418c8eb003520be479801a905b239c00d48299186006a40ec8bb0035200e471801a8ff7237c00d47f3917e006a3f7c8cb00351fb646b801a8fd722dc00d407f80fe006a03ec07d003500f601e801a807700ec00d4037806e006a3d9c86b00350206040801a807300e400d40538f66014a003c7b3000d1ec63d987b080eb1fec03a47178ff61c5a3b0c7fb0ec11cd640e87348e33207438c4713903a1c4a388c8390e211d9e41c87668e9f20e43a7474990721d22396c8390e591fa642587f28fab212c3ea477f90961dfa3b2c84b0ec91eb642487ac8efb21243be476b90921daa3acc8410eb11f0e428882e879b21441e647bf90a21fb23d2c8510f491d1e42e87468f5321743f542578f7e095a0c6c7bf031902a63df80a88f171efc3d4473990061ce23c4c8030fdd1e1e40187e88e8320a43a04699906e1a623adc8350d311d6641886988e8f20b434c474390661a621e6c7c307990abe3c582ae84af1e2412b47418f0e095a0c6c75b03191ce63ac818c81531d1c05440758e8601d239ac74100e9014e39c80528e671ccc02947198e6a014a003c719000d1c5e38b80068e271c4c00347118e22001a5bac60316e928b60198a2c94231a6c50846e18d661b8258ac607162929c601e8a7081d300c407441b3811e06ca05fc021017d28ce3598a3283e3008c0f841ed804607b20f7c02303dd039e01880e6842300cc108420f8066083a109c03304250ff601a83fc87c700941f1448b8126122a020c01f008130563558a2e958b1aac36e4491805a2b12202c03d08090a6604d849081a300a406840d38052034a06ac02901a9026604c82988537026414d41b9812e06e20dec0970379010e01b8042837f025c0df4a6f807a29ba078c03901e103d601c80f481e700e4079421b8076086a07bc03901ed06ee04b81ba843b00ec10e43f5805a0fd20fdc02b03f507f601581fc83f300ac0fc4bab88962eaa1bdc02d06f5304e15381ed0ba130460d883070775303e0ba8551181b01941bf4c0b885e13f2604cb8d0db9301e2178482980b0bd43e0462b8c56140a3c8c8410f21300e0cd833c980328e43674bff84720cea39dc73b00e9) (ReplayFast.packedGroup 6 0x334254dc6b319ee0e246708a610f6a2a6c4e747538d660a7c2b6856b0ac623544888389068e0c1467087b90f6e1ed43c887a5151e216c15c834f065a0e5c0ee81550ea535b629785b10d9a1b440b68d6b84c60dda6b4c52b09711d163a2856e995f158c4e1483f8db61d8632f89ee82071acc0708589195e258462783890206091e36e865f12be16fc4ae4103868e0a7c430885f10ce1e4456587a50e4a20fc15c8a2106560cb41dd81c5048e05540bd810303de06cc3b087689acf1f64245470f8e1e33826b2ca1d0e85358e017803311ba07a41144d618126024434743978d660e5c33386dc955b193c5564d5799ce07a448c44c98992355a6afc029005a223429f84be8993025c04d84c90b6932be1828cae99c70c146714d57812e026c2d94d4d8a7e1b42692c48b00a61f7a288c4f309d604d40968511148d343e1f0863b1999338e359838919c2323c36f4caf87121acc67186dd10c2219c5658725119e32ba671c3890cbe338c46789f70b7e27c2671cce3108d1c3e3dc87b70f6a1e443d28a8f069e216c196870f065533de45689cc997f14ac5074caf868e32ba5b6c4db138d165e2cb83ba91970c44692455f8a3e0d5c36043178d6e1c0a110c355025f190435f412995d218e45b685d081c3157c4be89711a1e33dc4a6897111960bbc4b88389052e1acc36f88670e4a218c5cb885f0f4a21845ad8ba510ca23f4460887f175221d46a6897512e6197c6ac8877199e2ba45e9868f0442081431e84871a260f0c070896b025206ac1de834b0e5e32fc38482ad0eb104a62438205062e32cc1a58129055a0cb2070c8fd118221fc4b884a507c625b43e2873b0e1206ac09780e10e71232e1c486b30dbe219c392894d052e0efc0d583b906920d2c6ae8863172e21845718d57052e23f4460887f1abe1a3c24483170e621cac020822b040608144658ba912e9357e305861112ea16dc4b94d5d862206c41df4d5b840e311a6acc2010bdd355e32f89770b7e25d268fc8510e61343e2af88da993b2fcc25e459b8712347a2afc55f1aae278c4b28297060a0d1c49688af193a27b40f488ad0c221e4c5698b970ef21edc116886f078206bc2cd8691008218ec31e872d0e6532de29a84b6993b32744b28297068e343c56987b7196d343e4b28305068e0a7c6874cb7996e21d26abc55f190934be29a8a0e979734bc0d9455f8abe2f2a69dc7910571337631f86889797256448a88d90d660a7c1948389068e0c145e587b90f6e1ed43c887a5151e0d3c42d832d06561b7c387cac70dba07740c382750e1d157e2af8cdd071234ea6aac44b0a0534ee3598d511a75354e55387989aa30d4c42f8aa70d7e18e44af85b912b50c2e1858b009a9f146c4d44aed95da0ae2149c2930c821a2a6a6c6010d4d352e2868b9c9a93283c46e4d4781260c5a66ec55f19ba31744a94cdd8abe33742af896307121acc14f86df10be351c4ab895509361f0a6a3c8670e4a34e4498829f0d660d1c1c4885f0f4a0cb409185350a0613fc25c84b707a211e40618bab0b8e1fca6a2cca1136d157e359829f0abe0e241a38305052e0ee43dc87b70f6a1e443d28a8f0572216c1a7832d0dbe1b74563815503ba061c2ab866711aa24443a9455f8abe219c3928d428abf1394359829f185e157c1c48347060a0a5c36e83b90cce1ee43db87910f4a0d3c15c885b065a0cac050815503ba1c526a1c3891a830d1c6454d3f985a140a69ec477086934c669884fc9a772b944aa4d338a1e34ca69cc38918230d1c6084d37872a1f0269acbf309712c861a28b20985f1acc6174d33825a13ba21cc4ef087213ca698c19b0a0534be39a875e9a5b08541724bf382ca02b40684a418c1a081c34e8a41188d0d4614f835117e534ae223873081730a7c1a880b880030004117424986aa1afc124832a9a5313644b64d278c8a2142644c2a5191134961c48d209a4718341038a4394861a72690c34d1a3f06c41dd4d1d91fe003c00980111051346e26c89c8904f146c4134d159a2a2e7268ccb0d0dbd345e32f89b0916710843eb80531166001a68ac5070971344e30385d29a2309cc1174a81853e0d4c5ce86bf088e2a043fa815702be0cb415c87910f4d1fd629287190fe9343e15c8d0d816633fa685c507141d342600887f29a0f00444184a81853e2a02682c1c5048e08ba681c5b913d1340649284d7121933fe1f884ba8ea71d4c5144cfd83ba291a1f5c3eb096d33ee3ac885299af0a7c1a987350e761d5c66b8b9d0d7e1484291872f15030d3c1248a810f19335e14f8853109a1e443d1832d053e335c15c80b7027133e61f08a4c99ef156c4b64cf58cbe25d2679c4df126533c636886cf0ca2293a677c5b913b92e4e2ad8b9299db124c4e44ceb8706264a674c747100a1742673c08d012208b2672c12309fd1d3e1378279044903a616c8bf70e9e03a22c8c591077522962dc88a499c71c94670c3471959337e44e8649114933762ad895499b7037c4984cd985de1a9266bc29f06a2335605e82b899a7004c007803a8ea71d4c3bf822f0662028409c4cd18efe28a2667c63b09121a223cac1e90c261e5442d4ccd83d2175a665c0b309710ebe36883af0d99332623c8baa979f14d436886cd04c62cfc5e78cc702e2019c5328503015a30b2663c5350971331632f89da869f0a7c1a744ab8576)))) (q (q (ReplayFast.packedGroup 6 0x242df882c9143386c37f8885071e003400580090fe60a74178852f1c261b3431b8cdf05ae081c4508a611baa227266fc6ff0a5e1b34709879915a60adc0f48cde9c3f1ac42b18b629c3b0d741dc4e1b976a2234006800b0012134c4184e19853a0bc41c680e505b133f60f28cfc99ab0d6c66a4a2785e20e0c5134e17910a0a74178800d0016002406b80f7032e0b640ce8383067a1fba0c8c19101ed382636f8ac70e89357e006800b0012357c70488309abf0024006800b1abe006a70acc3f01120a141a14d5f9abe136444c4d5f9122385426a8d5e9c2b0024005800d106a017402d82b106fe221444880df0052385428384d5107235a43f686ad16820e041c1838f0fde22c419e86fd187e1bca70ac891005a00a425f84d51119384e006800b00120d141ae88350dfe1b42708c6390d89383e40e84d500353836268801a9c172bb435f4e018c1a3802394c7c50e52010405d83e286c70a04121412f86c604ba704c00d00160024703c4db003537c66f888988f571c643d54e058a421af2701ca3f05b52a963078609154938062db88a096872d0c1664dff9ae61a7255cc20706022ae44674a5f840e297c17782f31bfb160c4404dfb8702154c37b4bf58d660e645fa4af18cca2bc26fcc6650ad61b8a07ec0fd077537de1df8159077137d637d86ee97ef0a3c5fb868a9be715cc3794df1801a002c00485070a362cfc41c4def903a037c00d40fd834a035c014802701fa046443c4ded871e0b5a6f5c6b3100137a63558b069bcf184c0f48b3196621a726f2c8311bc7134c00d4de1852e08926efc20704493776300800d0016002437e88b10d5618e451788531b4e1fca6edc6ab0cbe2f5a6ecc1a50b5d222614b88889baf2dbc4504dd583d2184414b8d9d0f720ee26e9cc3508293746090811d032206ea6e7c3e107be291a6e6c2970fe5372e23c85029b9319141af86c49b8f0c7c6e2c0cd0591370e1fc83fb145537061b9837500cd36f61b783711b7936fe3d086989b7b2f1403384590d9936ee5e785350da21b341b7837108b2019a6dcc4d512950f3e1e784049b6f09741a04a5594aa1e626dac35d057136ce19e825b068536c614e835d109136be1a68c709b5b1a24545869c9b570cf41a0828317f936a614b86150d1d369e0f48d9c9b4b35fc2e74b118c2218e414b885f10c62a9c5cb8b110d21368e5e98da195a2208a68fc48b1a3e1f6a0d6c361035a0f02588c6390d7e0d7c1b0834d0d7a367c21f807108c2118c23384650fea1cbc5e9849b0ea220944118b110f7e13cc09b80a3099d367e35f86bd06c20d7c21f8d249b3b2e942e84d9b8dc22e345e94cd18a7e1b34368826319a2019c22a81958b5a16d40ca81b899a305b40b88cd09b330c6c53d82e501560e7c0784d9786360c6446f4d9587420cea6c9c43707c5364620f86b5133535966b285ce9b1f1abc20f899a9743245c008800f10652dd61508758948b078c5224ad5875203c22c6c3630c8a1afa136c2a10f8504a635586390c06197c09486db04da17b45d08b7510222d6c012844315a22a9c41285d10d7e3584344816104a2014c56a858d0fbe122a136c65f0d5604a436d86030c7211ac136882510462e9455385cf0d7a0f0c6c787cf09860ff26c7c4430f8e12b41f14d8986360b92577c0351b1109b6355865f02521b6c23580350dba09b40c586030c723584344873b0e361f643e98aef0b9e287442a86bd087e16342454aef88d60f0c21e83fd0ab6122a094c65f0c061aac31c886110be218c5d28b5b154e2e5c2e885cf15de2ba409486bd0d7e358412881c30886058439b8769182a07b26c4c7311b1109b632f86030c7209dc1368ae9101e1a2a6c6c5c11b17170c4164d8988d6062c51440b5816a0a8c15c4ab5897212ec0ba8ab49b0f184c34e4d858022004c01c4d838ace2bca3cac30d0f29360626d89be9aff0f6c25b4d7d85762a546894d518ac626fa66bc49509dd30264ea8563138d091e29f852b13a9040e081800107121acc6a882468f071e0c15c4a9b8c1e256a540c9530f17134c4aa4001820603846718389060a00023a9c1570fe9000654087530f162a6c000878d181100065ce85230d66088429087370f0a0d4c289829f0f462a3c66b832b072e0002604c78b1afa2e723c5ca9b15021e2a54dc29f153629fa540c8d70d66246454085b712392a06305865f181235823c5c5890f161d4e42c87250ea51e2e3598a810ac623442b4856706a61acc14f8b9d0442139c28b8519065a1cc43c58a2910ce0e5a66bc3530d660a7c3d18a8f065a0e5c563818719ad35f614f83531af712bc15c4d0393ee18e46814d7999f62e726bbc5170a32320a6bac84d0f5213aa6b9c7c3107935c626988cc9adf2e7468ac78b10b133665538d1483bb04d409680be8207038408181dd12c633642a986ff065235b44ab856312a92c061838b0099b31bfc66c8955068e0e24359829f0dbe219c39288610f220ae41dd80b3034a33444a984930eb1334637f853f097e16d420586a08e1f124c4a941dd82061acc14f80e119c60774476892907120d1c182870e83bb1bfc2a983291ada0c140ee8a9b95a61edc3a9c38919c107763a986ff153607741a7c8ad137d07762b48567069e1bfc359829f14c20e241a38ce110b61edc3da81dd0f4a2a3c19583970dba197c11788e1123a) (q (ReplayFast.packedGroup 6 0xb2c16381711c95393e1638e4d86d20dac0334e4b84c6019a40fc71b103d39261d186730ded391e35e86c10c7e0d5c3974e45863e010a545c297119e2a2c3454e438b7216fc4c481291315390622d817500cd32f62508cbc9c7f0dbc3674e3d94720dd43684e3b920600440078013106d38e62dd85bd106d16462c8858b0d81164642c87250b2138de36e8ac7110a09bc5144e35934a2edc4c84e33804a008c2eb4027804e0a9c3884dcb9b9613fa718c8f70022004c007881c9c5f0a7417882d69c5b05c40684e2b9ab60b5c16c820701be250a714c94d12ea259c63889689ab727046ad89969c4f1ad43e14dbb852a2932004c0091b7536f60048dbc9b8300246e04d8580123612556c009155930060048c00956b002455a4cd1801233421d7c009075d33c60048cf099a70024669407f801201fa03ec00900f900e6004803881030024040403b801200ea01ec00900792f160048bc4978700245e14bbd80122ef2527c009149d29ae0048a6a80cf00240334a39801228e2525c00914950cfe0ba8169067d36c61798db09c4b1ac42b186da9c37112c2194e1786120ae2613c009184d383e0b3814a9bfb09641204def82d205325e3c2f7053a2f1c34e4de580120f6c242803d006e10526eec2971aba207266fc1731489291e14c8414948b07ec166456d8ada0e4c37148a58df61b3244ec35d0d8922661f083df148900362e8885100192206102874f0bdd00760f3800d83be291a005c009007600e414e829f106e20243f74009803a003400580091132220444e831b063237bc418489d9bfa2266006800b0012337c6f28cdf114a227444c48a5801a002c0048e0c913b383c452889d001a002c00486a70d4a1bfc6ee88349c1f337c00e800d0016002418e8e0e99bf0034005800919bd381e33786f09c030a5c5e98b9f10de37c6233848a987f065c0784beb8dfe1a823d7c35903d60afa21dc7af07350a4614881e70449108e2e7843b08452f6e1a3829f10912ed62b486de968715ac5794417890a105a59fc39314992a9635888b18ac61b7a446c6710af61bda442c17f03021b7a43ec287043921ce2f7833b17d62042436c2890439160e14b835d17ad03f61dc86bf01132a9c3db405f83fe0bb202dc76d041d00a613b80288057072c0e182b6805309ac1dc4027855212643e1401d8012002c00680271102221404482a50fde2a9441a8695005200ac1668345003a21b435f401d910a0074458838f0b06216439283b9052e21f200ec0890012002c00680271102221415287ef154a20d407e8507167e223428d889910e6144c3f68bb5068a160c02d8573168620c470088470e4a007402f4b438dfa2c2c37985b1074a06e202fc00d0ae6160c02f8b43077622740d285af0b7213f42378434976b009c440802900560b325a1c009001600340138881110a0a943f78aa5106a1a545ed4aa5805200ac454c36d059903f6006800b0012337c0448695004e2204014802b01fa2d0c439c8990b06214c42c8acb0e4a38044548e071c3503f6004800d0016160c0138881005200ac07e8853159638044548c3f059503f60448695004e2204014802b168502260138881110a00a4006800b001200ac07e83830fde21cc166836d106a37c45da8aa501112ed6439802711020024006800b005200ac5da888d11320b2c2c18853159638044548c3f863e137c40e4aa5868a3842439c88501fa0e3c4588009001a002c61f86fb106a0076006800b00120074436c639011320b42dc889c803b003400580091c0e20c42c18e01107a2a9c4218473004e2204014802b059a0d145528b97110a0e3c458838d07160e04439886d003a1afc36280890a0e1bdc4168b3f0cba19bc4468dad0d16200c2918521052a17b43988463145130fe07e8885071e30fc4584e07910a0e3c45886fd187d03f607e8583804e2204177858281fb009c4408029001a002c004802b01fa1e6c3dc8e169bdf381c40e40fd801a002c00480fd0f722b2c6f788311c03003400580090fe61a743098e01113937be44282d9004e2204014800d0016002401582cb063e37ba711c5130d5a1b0207ec88505b2009c440802900560b341a280fc9c37009c4408029001a002c004802b1c2f0b341a28cad0fe532ae1ac8caa9c2b0e8c19d4dd386b20adc6afc24b077102a605b80a8804f0024006800b004e337e5da88389123135c41840279122009c2688898983f1ab45834a5f847a0d0a43cc76703dd169623585ec80bb1edc5538b06804f0024006800b004e006a016c28b0765009e442829d001a002c0048e1b0fe6017445886fd187e297c6af8879001a00240168029004e307c08c8cdf0b4a374a61fc88500b60034005800907020e0c37986f10fde15dc2bc85731c29022602d800d001600242bb85790ae630fc04487ed0d6a20b43f78dd7847a0e8c1a14a5f8dfa1a8430086ef0cba297c6eb48a18a0e16c202ec00d001600243f98bb5111a221417882b100ba016c1c788a1106a0dfc3558e210dba385c3cc879b154e1ee460a86851c39385e6af8879110a1aac1c7835d09260a741788029004e385c08c81a507761d643dc4e2186ba0e3c14e82f110c2219c3c8879b0e4a0adc16b8e13843e3872450c885071e003400580090fe62ed44468493053a0bc445087ed0d62337c40182071b7e0b5a66fc00d0016) (ReplayFast.packedGroup 6 0x3a0e1448cd29d03137c49d4cd380aa334a73fc8270d79144635a85108997181c26541038dae040a310c2fb0c4119ee02a816500cd19e633c80870cf5347e0498d1e8a2312542884dd5860a3752000c6d700010076011801c9133008c44c4ab98c1a2ae26e1c0351b85040e158810284931abc1244cb3806632ca6f3c30d1bcd32ee44f8cba98970ca46254bdb860a2f6a655c3051955157e357855e9a1f184468742218d5e0882699c6b51a65214630388509ccb1abc7324d278c0e349a6c1c6b11b0530a63598c289b270f146c94dfd83a237f26c6c5bf1b1939f620c8471083939ee02a8011001e004c4014e79860a235a61fc0af187d39de06180b095b7015456d4cd38022334a73ac29715a61edc4374e73863a21d25bfc2f116fd39c61c782071c5d39be1d082e49cdb00540684e6b977a015c00a8e529cd31abc1a98e0a9ccf0d34444455d8aba2bca732c3530d7d398e128824d0449396e30b86a69c032e5c5cf4dbb869a1c7c6d8c089111130163578a308f5707440fd43678f560d9a5bdc0cd05991ff650e87fc96530e0c5944b678c7236c25abc015039e2ef25aac29d05b52d4e37c86a0903f070c2e8466d903e19b2562c66b158a2d4613b85ee968f2b442e74b45853a301259cc01701a12c7e5ae86e294db2e1436e4a5586320b1a497c72b008124ae0e781fa924f0c4c6c3492386362ea248fc63d0e5d153e17c838f0c0e081c2f7881908e61e84431854f1bd9204e10388129017155c405491b82b60eea48bc35d121f0a7415c490b8a32145c398490786c223fe29186c091f70c7435348f7863e2ea245ac28f1b7521c632082950d151fae53d83b28f830bec05d835d053a2954310477781760afa391c1f5059906361c9818c8e3f1abc1a686be8e27119423686888c430e3c3e045f7886213f2264cb7b0771041614b83c081ff185459a4057859602ac5de405580aa249c02b8a6c81370f5c202407b849e0ee203cc6fb0da101de31b86850da60d141dc405780aa249c5a8891b00ae24ac3bb807900ee01ec04d83db07a612e449185bf0b8e247c3f586050186031c47b8d1d061e1a7441e8ad1168d026e02b892b0eee12da02bc055124e1c8c02b409782920d0202bc055124e026c04b80570b5e1c7a04aca631b49015e02a892700ae24bc082890e80af015c04d8095083a10541eb85f71869016631c86210b9d015e02c8b5112362d3c02a8927121e0f4c1ed860f0c72173c50e88430d3a136c26b82ef097223dc48b8713018613243f586eb03ae0b9202acb5300aa015c48584b707a62d4448d84b901660f6c07f807900ee01ec48f86031246171c3f580c3018e23dc68e8871125e2ce44838861174a2d1a438c6f912560c1c31c835d0b9e203450e8a9d10aa0ae43f1c6951461022e04483ba80af2d1402c84a516a22d3c48d80ff00aa026c04a8057083a1054300869f0bee0f5c47d891f163e24bc37c86fd1256245c28d8b550f6e208c5cf84891246171c3f581fb0116287442a86c5113a1f8a045c09d11f6246c45a808b10e217442e78b1503be0f7c47f8711001a22dc3ee83610182380447b4b5595a22a9c2e88b150d8a076c3f14b1f96722c7c2398863120d2d3e1e983f4963f026c04a841d082a17dc1fb8841123d241e5ab86db12461acc58f890696732ce44874b4596a2246c25280ff00aa01e403b807b00b218e449589230dfe1be42df85c70b8a245c497891f0fd60fd45ab8b45108211cc4318deb120e2c7c2a9855714ae244a58fc5c70b8a1fac03c807700f61b6c37186b10702244c0a48b370a052bde0a485028fc72c7c47f40ff96a203fc49786a505de1a84300805500f201dc02b807b00b2246c5ab8b5512561b4436683450c6e195c2df87e31a3a2bdc48584b91b4a02cc4068a9d169e23ea57bc91b00f601e403b86a10d4a01545aa892b0d9a18dc07f892f16ae015c02c86570b7e1f8c68e891f0b8a026c04a84a507ea105447d83f7162a2bdc4204b5581fe24bc48d812916a9240e5ae86dc8c43287442a86bc81ff2d44310892b0992245c35282ef0d42180448d863916ce23fc18f831b11f623dc48182970c36247c3f182070cba1bc41c08d5d0f721ed451f8ae305ba03fc1154b679236188449586a505de1a8430088fb0c7207a42e8880d143a2a7442a835d145e1a5415b47e39236247c18d88fb12062f4c4078b668c431a94350805500f201dc02b80590da21b342ec86570c421bc472d831b0fc5396e02a86d10d4a1b3402b80590d42176432b86210de20e0448d8637068a0bbc03c807700f634746ea88fa97130bcc4244b2d8f861e643e04a7d893631645524713812e025403b8e5c820b041448f84d312161c4c48d8b2d1cb62e2447d47138c3229f2157c713055d3976090811f015603da59cc09b012e154c2ad85af122d041636b809b012e01dc03d84d309ae242c48b8b39123632fc2c381050b5d396e72d84d309b6242c47b8e5d11fe397e06684b89cbb20f456884b707b62d1e5a385d29cb7025c04a807900ee01ec34e82ef09a6136c72d890a9673397c72e8b389cbf1a6c72f4e6188360f3c20e4e5f908611cc04d809510820fdc20d85eb0b96187a72ec605012e025403c807700f61a7417784db1cb723dc09080cd1cb30c2468e4e57869a25fa72ac36d0675394e174887d05cd394600b80d29c97))) (q (ReplayFast.packedGroup 6 0x15ec30084fd0e0e15ec042842f08de0dec6b485af1daa03342e189f712ee27e460b89ef13ce02547894e3783a638da7d1c37100cd28b651682d69f433a2c7cfc1290ff53b467268ed09f3b06740cb83429f37065c05780f69f3327cc28989ce9f2f07a418282289f2b18142f78a8d0d393dbe0088f6e9f27372c5d585029f2314d467886cd0c922ab40b381711b96140c5d584bc9d8719bc37b4c7b9d860efa096c12d18f53e3e1898cac9f1b03b41934f8b80a6206c3234f89875215e437b4f8783360d0c601825b04853e1601d82ec9f070d4c7328d159a2a0cb27c0c35b07813dfe1e984b695d70e9c1d4801281a312ec57580d09efb168425b4f7b8aee37d278ec6751e393de61d480ef05d53dde009882c9eeb0d741dd4f7396fa20f27b8c6390d793dbe0078013105d3db63b387329ed70a5c5eb4f6982da06e27b3c013001e004400d4f658c2a25727b1c7070de53396558832d0a0e33926bbc34d1a4235dc3db4f618ce21bda5decbbd01a601840fd4f5f954e2fb27aec5bf13853d6e5548ab09eb30e9c1724f5787421bda767c4d3137d13c628984f09c6f021c0428067029a10bc04c865304c9374e27f84fd028210ac0334d2b86ba00a41dc82b71ba6087c1088ecf03dd093e1ae86ab0f72214c4308e1d07763054583824f1c6e056c69548a186ba1ee442983bb160e06944504f5587722b5c15b4f53863a010a7a8c36f17fd01e629f80789e9f1b3c36685471b813d361d38ed69aef2a9c544490b90ce1c941ccc2971ab90e5e35a883d10762a9c547839712160e6433285670db50e661cc82210d6a35dc39d8e46921720ec5478397107a2a9c11086b50dbe2b1c2b4873b1452242c7234f4b80861052542c38315093d2630a89549e5b2704796869c9e8f14fc4524f45820625b27a1c29712a93d0649389549e7f19dc3784f3d868206640a64f3b8da63ce61b8836f00cd3cde36886cd06e22ab279ac38f13053cce05984be9e630f6c25f4b77858e2ddc1664f2f919e2552796c60d12a93cae17e89829e530c244b64f278626255203dc25500f5357e1288d5e9e4b0534033819906de3c8e11b833a9e430bbc1658a0a951313944798a889e3f030c25c4e4193d6184c4b1405580aa3902722c0551c89392e02a8e4a9c9f0154727400980aa00226dec0551b79370602a8dc0955b01545564c0180aa300255ac0551569334602a8cd0875f01541d74cf180aa33c25e7c055179d004602a8010801f0154007401380aa004a5e2c05517892f0e02a8bc2949f01545274a7180aa29c2535c05514d529be02a8a6e80cf01540334a3980aa28e2525c055149537be1a0833b033237ba78ec4030bfd3c6e02a8cd3001e004c008803d0bfd3c6630285ce9e2f015429b853300cd3c560b68dc49e270c245114d73853e0c246b98a229dff033477f4f11860e02d2787c5bb0b7a20c2786c0551b821b3c785c2610599341e02a80131a0d3c263868731054232aa783c6f11d060bb2782c45908b612f2781c4d313913c064c3820713b52a1617e8a850d39393602a8e4c9dff37141658efd84be05d41be4efb84c609841674ef981121c7a77bc61b08253bd602a837106de0cd40338a4f08561402684c0550026342232ac6550d113bce0b48ea2980706846014ef185e6081c30381e90ba620144068a3f0ef62a7416b8225076a0ada777c0550a7a15040334027852e35744a4831f0c220ee41a28df7125223b445582071b8a0b1c4db81db044a1dd43b98ad114ee28fc2e885d30be20b5c31d863d07861ccc34a80269ddb005453d831b015622da58fc65f163e2ba2775c5330a053ba61c786e29dcf3b7450086ad13ad3b7635586b113a91b2e02a8e3d1dce19243658a390c9a05a40b98edd06823b9611f8a449663183c5984edd80aa38f47738a390a8a152476e8ee49dcf015476e8e3d0d9e0dcc1b68bc517863b964ca899b09ba137c4d18b0b126d3b8e26f89369dc30154008800f00261fba120c2410c693b7602a8e3d1db61ad476e83731786272c5e28edf98aa26aa120c5c70506090276ec0550d6a38f476d8c010a8a272c2a489ab09ba274c35286b5063e330a76dc0550a7214ec6e08c009c7b015471e86cc9db3005c0784ed78cee1bda751c1971d453b560b581b89da7144c1f44ed182820d02767c76b0ec53b361d483a71a393b2e103820b03d93b261af829507713b1e39787330e761d9c4258bf6950b211c392883b147e20f43d28aa70d5e0d341528ab10e3e0884623832d0656111c0ab872f00520724542404380aa010a762c6ab07d22c345894ec38356351a0e6c1cd045d3b0638f8ebf961a30ba75ec67312ed3aee4b482a512cd3ae622684349d6f124c75accfb0d793ace4ce8951133e2d9c4bf4eb1933a07a44a848c7918e253a757c2f1060a253a756c969069a38a2755c19d07553aa628284fd02d2052a753c0610aa13a9631c899c9d4702bc0a54ea192ce24cc4b48e9f85f60e0c6904d8580aa003c6c24e9d8c0617b274dc827135a144c4e54e998892141427e816908a61542224c46f08920a6274bc37b0a0a13f40b484570aa13a560b8837e9d270d0c0ea821c99c322b456b8ce09d1f0e9c7474e918ce21bba747c6730de13a36145867c9d1701540088013001e20d2744c419083611441fa4e878ce2270a742c9bf12aa0d7431c83051091) (q (ReplayFast.packedGroup 6 0x3772721cda50aa6414c4698eed012a0e041ed828b07460a0c1ce85bf203640a40a4842b06820d1472684b9018a019c1b78fc71f7e1aac36f885f154e1afc31c8e4312e638844ad50599392136c4a54da5a0a640144698eed012a17dc52b84ff00fe1fec04083350da63a2c6d2882f0b7e39760948e7a9b4b025477688d314ae17dc03f8081200a13fc19a86d31d16374c030803709fa0e0430083a11c7618b43778da5101a2874392884320aa20c437e869f0fe62e840dd8e5d1bb9415617e869c9b4b180431c8da4a0a7234c776809506f63fbc57b84fd203640a43768481002602046f1903b8c361a02814c6350672140a469c5db11a5302e605800e91a73bb44699005207640a43668fb10dd60ec2814d03b200a0ec481d8eed200a28dc74580951dda234c802903b146e004c00787fb15b63b847d886eb0ae6414c41886a50fe60bbc46b8d1d20520eaa829c013001e23aa7d8cfb109fd40ee04a8eed11a64014043828304fe41441e9842b00fe102c78f84b91fd2031c06284ff20a6161482a81fd032a1bfc81d5055897241541d6505793d227fc4fe812913e1415605580c7050e0c9c1745053818e09fc14186eb0d9a07f481d48d386f63fbc82888d309fa12045a780650481234e1bd88d30a05414614582350481413e7c981491059413652b902f09f9412e007847915ed412657b882c9bc720c46f188389a5700ac695502b93fe40ac34e50478a3626ca7c1c29f1f0541167b3904389a620e2820c65f133d40fe4d189ff020625e26adc9831ab62552776c5db1dd940f64d18979053e0cb281dc0c7018a0de41328066a0732694500810312f53d167a28996a06f313c34e503589b624da819c29f068e0cb2818c11905c604827f0c977020626827bbc08707553bb67768fe1012a3e4c0a4902f09fa40148188f7707660f9c03f4f77874628d47bb5031873a0e8481885711eed40c61f38c26a05f2eac1e88080a05b3ac44b4502b93260bdc4be5029897229ec72f80c701e1409e063807e919726744f6895b13b225044658c2ea04b02bc078502386ba37527f0ceed1f2606647d8cfe909713bb61bd8eed1fc23ec27ffc5030292309a7d8d023012a0e048128fff1f6140961bd8fef146a4072811ceed06f60e041d1850309fa0cd43698ffea0430c24178898e9fff0f6c3008ffe9fab3eec4fd86df10c22b2c34e89f69ddb0254776837b1fde0ec41bd8a3511a63f5480e48d38026003c46983f4a03b004c80bc00f10593bb61bd85031dda020c7f1861b1676383c369500d93f61acc4d04eed812a3bb27f4c0ad1fd13bb61bd850309fa4074041840f0aa60a1c043838107b618041d6902113f6407c36f885f154e27e480a900d068a0c6c53d8eed059203c40859016a0430eb480f837b0a06103c27e855308160e041ed86010e0227e42c285b502c606e40a58ea3015a047418c900ca03b15cc501861b2039407e61d89f8a03b2cec80dc3d300fd40662e78d65143a3f6442a871ea02f02bc0788fe90241405660b86bea027020c0438584a02326dc26e89e0a01f26dc804c4d3138d3f9e4fb8c4f0d3a20f45688fd09fa7134c4d94d3f80c601941be40958b7a171c7f380951a7e401400883a31f260cd43698bab09fa154c0a0827f05060e041ed90090c023f4a806cc1713f61b7c430885f174a2a9c2e786bf20170d744b9500987da019c0f9826498371a7c60d500795963f327f3c095200a3f9c00850058342066427f500385c6400638186a49197323c4654fe78b8e020c69f80151fce3e4a69fc5bd1a7d3e9e1d183a5002134fe69f809507020f6c300837b0b8e3e9c0d0801107463f847ffc5531f7627ec4f386df10c22e942e78ffd982e27e27fdc9c509aa251a7fcc3030d393f8636983350a053f2e7f089b29f4f171c7d38501028e00441d185c313f6279c4fc812913dd3eee7dd8fca9a7f006400a85db07ea0dec0318d3f09f93fde61286b313493fd636f86dd0cbe3f027f9c57314053f2e7e58a009fe33c0c4dc4fef834206642804fed87520e9c0084fd79fae3fae07089a7133a04a44cf4fe982ca052a7ebc0e1134902567eb8095010a00546e58fe78296059425c4afd853e2bf27ebc5bd1fad3f964ae899f1a8225d27f1c9b313ee3f8626989c29fbf047408f816b01a93c0678089589fbb03844d04fdb8926270a7ecc997092626527ebc095010e021400c801507ea0dec031814b07623f562bd85009fa727ec7e586df10c22e947e8c9e71f9f174c4bb81e912bd3f36505869c9f971aac4fc4fc9938e135c4f04fb789ba26c204ac5bd0b86372c19a86d3012a0f6c7db85530b8e18044fc8fbd982e3eec4fd8fbd107d3ede6e5833502820ce427e842500ce074c7db4fc793d627cc4b1899112f63bc614e8ef09f8b28044e3855b13c13f0e7e081291c6f38dc4df4fc193b6156c4e04fbf92ca27b44fa897d16ce264a7dec8611dab2e9476a4fbb8d5627ea7dcc9c50ab6277a7dbc0871f653ed650289e89f6702641324fa98e0a1b3271bc55b13b102562bd8fa9012a18742bd8fa9002a372c19c8335028213f42128e369f630dec27e4fad9f5a3ec449c84d913593ec62688faf89aa24fa7d6c9bd1d0226a27d5c3990e4a20327d4cfa7084a3cea7d3c501066a1b4a04ac5bd01293e9614e8d22812b15ec04a8add0c3d3b562e789e6812b) (ReplayFast.packedGroup 6 0x3a8c00a86cd0da617e42d3837702320c9445b509ba13607ea7eac9af1faa26da614c65f133e30a44c54f9f801e3a2c73d80111f3e3dba864c01111d5431e3398234a18b003c7458e7b00221fec31c8f18a147428c25c50c381061a02860c6c50d821abc75250bf828a01f20fdc1fb217b16fc30f50bb94c6233a85cc5cf216f289473250b38dee3c8427e5065825226227f9ce6512e13f5609489b0940b260426e898683f702541ed8a0503f6390c2838ea120c9390e7218f93212e12e2790c47b175530b612d82cc83f7187c300849107ea0dec031806509fa140c8528553185a3a8c00a85f903f627ec4fb8f211fa9281680f83db0c023fcc85985071d42281285ac7070de142ce7218f93097215f47f44ff389220dec7f984fca1630e3c4bf50af86a60cc2856d0a5097142ae0a290a0a153153c71d4f8d85da0b947c6803896bb2d746f550a794c6344a852c4fd212e140a851c4ff1f6202b4850c5c700f93aee7f482cc97632ec475d509f938627748338ae4a13b0b9c1728039042a361284dcfab211e3eac84c8a028b37323c2cd50999f26331c84bc19b1fd117e62fc82eca1272d743724301931a0c044af4fd5a1263f5284ac9a5072a26420c8c1211176064408e5093931a0e544d05091881616b2847c4fd1c860dea846c3891339422e1c489a4a113397c46f50678712268281dc1e912f53eae29a84909f4315f48184eab801e052a750c52b092129064d289fd12c6264418083831481390e27e8fb1010a2eaa57dcea112e102561e98094864715c424140958bb6390c04a845706463aac283838107b6180420383f50a5614dc25a85351e2e103c205861b04723eac2e38afb085e13e41a083451c9a40ec1cf839d1ede39ec0078fa0a0773f1c7df86ab170a3fd257dc635051640ec2408afb01013eae1c083a3074a301c0dd85c7001e2e846c28e8b1a121fec08c86390b9e3eac7184e438646187404a845706463aac28383db0c020fd429584b50a6a3c5c30d8ffd20ce390c1d08fc71bba22744bb5067905e07cc2e44e439f763ff41c08d5510be3fd47218a0084ff0a0c13f826486470f4c84483f10645417e1d9901b8342419a191c09521120c8c283852b0a6a0e0430f85bf13f6417c7dd901aa0db01fc1d94fa592ee27bc4af8fa513193e6e2e3906c86470254844852b1d5614dc1d281bb07423c5c25a8457081e422c12f825906460b241a083251f360462845c82f2115301e2bd8671180d422e1d0832291233d9c4488ba0a0e320f45a3cb4713cd0c8e1919070a1130254843c5db0921421611b882ca10706746c2508193ee277426e89b29d57176c755507f9e8a272283ec631132d41ee756897a9a470c0469150798a62019a83bc31f1f5941be801903f09a63d147f850699e0627fa831c17302ea0b3282ec977173a268282dc99701be24da828c28b0ddd400e4ca89b9020625aa7fdc4e109a624ea776cffb13693b5618c82ca9d570f4c76a80951d5613d482881a120b6171c1ed8601076214d40d085070af64172755ced5012a103c776852b0a6e12d429a83e71d560eb483490630b8e0ec4828807f200641ba838c12111bd41a62e390769d57025476a8eed07ce12d4205840f080e0f6c29a90691d5641c414583ab033218b428250718a6e14ac2e386ef0d3e41c483bc19d033241b283ac9a512f641ce1a39060a0e306ec1d5812120a201fc07a906f89f202c2755c5350a561c1c377828b1d5541b6058807ca0d3141c30083a9074e41a43388fed20b941a660385c720bb3a2c0078ee10ff6414e35780589d570eac7559068948326944c889f313fa29044b14feb9562267276acfeb03423b5404a905d0a56414a80dcffd203627e2835c70315b13fae7f58ed520ce0ec2834c1930232237a7f5c09520ba14ac76a8f170a6a141c1ed860120ca186c1d6827f0506407c1c0870313f62b647fa83791fd6218413289eb174a076c2e95065a03e1804502505f93ba156c4e14ed5812a417429a901f1e2e14ac28383db0c023b540d0857b140a417c009800f1d16004402c87faa0bf0a0c13f83a707ce0f6c300861b0b92074c132834520be41864d2899113e631c44b1505f9ffa407c35e8d5510a61edc5d285cf133a2624733895aa063004c80bc011202d3b5604a9031002e0f4476a5031a0ba419c04a8f170a6a12d429b852b081e4184832861b075606ec04c90310b922cec0eb81d903a603c41328a7b06f128167fe905f140a173c50e88550d7a3f226aacffd1aa9419683283aaa0cf02140cc8bab0a0941961d49063837640c446f5061812a417429a85370a56021c041828b175614140a586ef1676186c383505f93d201644fe505d812a416e22b8b4ea0a71614814c0870761406e35e8d1913f53bb61bd8491002e3b5646985049cbb2eec3604e59936e271c26989fc9c871af46eeced510a5369641e8d55954e1af44fc48d382d206640a540958bb60252417ce4d0599025646980950da60dbc1b883351aaa019a04acddd20a640144698da51c86412c04a83810c020f9c3fd8081105e20d400d8e590c36397272cc82f106a1aac04085531a0e1b7c4308acb0d3a136c40e8e5f1cb13776829900511a63694721904b1dda02541ed83a10dd615ec2b98e3b07a616fc73d86cd0ff62e841c086011d161fcc31c8b670b9e34744068e5f0e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x436627e84ff08960504033504999924122823c5bf208d428e0fd8dd3210b0dbc369504783f63e4c0a48d8aa07726cc4e184d512893bc681d89629c1b0e3c4c54de3820a257a1cac23f06850a360fd8095051a0e5422b84b51e2e2fa67268be9105d20ce1c7898c8bcb0fcc41743ef962626321cac09503f60a3425c80c7019e0fb472680671de20cea146c1fb012a0a3422b84911c9a0cf40a483ee851b07ec04a839515ee2be41ed86010bca0fd4205840700c601946f1861b051a0a6c2e38e0d068a3ff44f385cf143a215441989f89c1b0cec0e89104906740543629047083d0a6e41c8e0d10650a3657b8af91be6421446585c71f7619e41918f9f04760cec1a289fb05361d844f7828d03fe08542f7907f10222a9c80a4de383f602541ca8af71fc6171c6f15085828e15d4280502f93623f0e26989c09f573b3c4d745e583f602541ca8af707df17941f78e4d105e0cec19e867b1de308e4842439588960dec72685e506760cf441781490cf608e411b902e83f70f6c0fd8027220e0e547d586cd0da61a7c37f83451f862f041fa8cc71c86186c85290a308f2436471480e1133a25444cf8ef112fd43662c285c7033e394a7e1c395220e3eac0fd86d31b82112c366869f214a44627dec4d113810e560fd861b072939e64fd89f91f863ef2465c07f010201f47cf4395804e0e548838fd7004e0e540fd91071cf2141c3818ad9146641fc1ed8601119541fe4f989eb12c626447e0c65f0a9d232e5198fc114663fdc3818b0b00b2232a7e0cfc1223e3a86094899c9cf341fc25c912520fe12e40638395004e428c2e38c2694673f44500439583f6186c88481fb081641fc6b491071d42009c04a912b1466032c062816b0b6a16bc34f85710aea3e7c03f8d2d072928ce883907f1ad23a848928027220e07ec884912b1fee41fc2058d691d42025485190d921ae154c7cf8e79185628cc430879b222a2a5a73cce791a5a44b62fc8e52a25727b44d38a0113ea44a64b2911112f9442683f8d69018e441c7508027224a436486b85c700fe3e7a83fd107004e07ec30d910920fe3f5a1cacbb114660e5454b507fa21207ec88383f500c60dec2058491004e02541ed860122562ec489490031fee41fc27e84930aa61d644308c2aa25739e41738ea30a05442688383f500ca0dec2488d3f221144a64f689a71402264c31c8c25054a33b46b250959a82253a519cbb1134a27cc4b1897b13224254103865f14660bcc5b04395820625d44a6893312ce081c32f82ff072a2d8451942df96be0b7a893c94d18e2259a892d0a51f262eac891c0851fd144560818975129a2ee44b35087931a27bc638895e9fa3269c4fa89651b5e264a73cc69f063a0652013c1fb1cf2186c0134e7983f61be45e790870d9932864f089c7162f13644a44a979d6625a2013d107012a07ec650802707b6180458b8a9713492c5e0fd80951942441c01383db162e141c78b8e791fa22674816899f1d4a25a45608a2511393f461bc86af21f6214c5d287911fa242e64f2895d115a25d27e8c601223e3f4486385c7013208740fe826505ca18bc34f86f09cf313d437b862d1e412c5e01383db1c8612e405990a51cf226744a8902d133e25a4560835d060a2c5a73cd0b913ca257473c8974a173180488a907b223a18e485c5117944a173a88ac62d0b8e1bc42fc869f1ca5009e6f99115134a27ac4f089f312c6445c25a911b13222ee41c182f90f361ee401351179c8612e42e380c7106944561ed8601222e445428384b52236447c4f2912192ba262c31c8dbaa23f1abc02c911d92b636bc4c4511b8636446616581d3116d445e300899d12a23a942e78ad110462f4c32e86f113421a7c2e388bb0fdd445620584071c8612e460385c7018e17e43f9807f00fa200c559910f9b5e38ea886c3831315442e1c1898c994302540fd83db0c02441c24883f506f637cc887910b18d632844d79053136d32868868ca10d5e134402c89bea21f37cc870910b221e26bc4db89b12227254c4b591118c722f6a887d10d0a362a5e4f5896312f607a454b88aca21b27844ec89591cf225c2885cd3f00ca442685282cd03a62912883c61d03f5353e6a789c6a20b0b34163831f01a537ce37e8df2a20714d45014a498a6a2922880c9531772260275fcebf156143fe32f8dea9eb743f47ad90f6a1fb43bc4ca4bb9840e2ee287dc6c1069a2c1c4b450f9869a0d744b450f78d3a43d61898a80a1e7323c6f550f19076211c54787251bd625444bf838f1f1d43be2698996821b0b9408682eca1db056c1e050eb99a6361417550e986323bb2873c9a121cb28cc4c650e3815e00e2675cceb134d43864d2899b0a36265286fc389133d3ee67dc89fe99db33b44dc507d9bd6269483e899aa1bb032c25c50db85ee1e0a86cc575215613fa86bc42f0ae213f286ac32b030a04e27fdc9391952254a776ceed17bf3fec5ef4d11820a2572198c3311a220cb2857c6af215d434e4cb8d4f1739434653f887ea19f265c4c18d5b8706356a0fdc5db03f543364d1896113e236bc4c74d4f9a9e26f27b6cf6d03d9432e1c18980a1370a5c4ad45a7854a263a0fdc1fb1f56169c6988085217a2eaa3c1c7830d39169e2d3861e8bf302ac01c45a78b7e07ec7d58095211e426c2b88bab0a06429484c861f07ea018c032840f0296) (ReplayFast.packedGroup 6 0x173a2f1c0bd0bb30d6c15f430386260c5449841fb8b7207ec4fd42cf818e12f20fdc5b913ee0b3c18185d90bc207ec4308acb180e2ab432785e30ca244f48748e4a980f17647c68dc10a721b343828cbf0c0243da400cdeb132907ee0fd900d20ce3e92181c1fb1fc10b3e4fb880103f617643008c07155a178c1ba82cf1342439434e42cf85de0b3c1814c078ec2301c369834521e22684873838910ce1c9482a8f8f129d301e29c852f1b82301a400c1fb0ec240343008fcd134220ec547880083f717642f081fb155a178c3289151115244f40648eeca2a715d427f51518bb207ec32486370c0227dc3b08c4f0d3a210c5cb8b3512bd17662ec914f8b7227ea8a6c4d31371452e25487c2a293148c290872e8bb316e42ec89f69ed70d347b545d98bb217848a285b92259451e0768038a28b280c50d88dea25b32fc7e5506f859616ec2de912c9e8b134c4ca46318b722682167c0c9059d17662ec90390c62038465f906e8c6318044cf865f12a225a4186869d10762a3c7a28631133632fc2699002a1cb1d8441d8a8f21c9450e1528d22a27b033c89e514186a60a7c195513f8a56397a2f0c5e1004d412e36f86db0cbe38322ecc5d903f53e963b086dc9d4f3c5c27f4e49886a2bda401d04b14ad0d8e7538a3483f716e44fd89f703f6002c30083631f52392452743638b7a16ec3b0852f15f21b4c1b8836f206e019c41d848f151e1174401855309f63e94371838106c5200e52b84ff066a200a7c6c6d319e214bc382436386860d8c7c64fa5989e20cc7d24e39828e00420fdc5b913f63eec0fd913f13ee3eec2a9883f10c22b2c2ee87610c021f9417782cb0b7616f42fc82ef1ca60bf47fc80c11c7144fe4fb85dd0b7a44fc1778e4f00ca176c524513f8ec2180434e883b151e292436e8381227144f678b84bc8bb705242ed8a56a26b3c5c89a513b89ae270a787c4ff09fa0504214806683f71d847dd860103f616f4401814922720d0c6d98553048620fc1408861159627dc3f28fcd05de0b92401c8031e1d44e60a48a571b660cf42828f1720f205d42268550900716f42dd8095100600ec3f982ed157238e20fdc1fb13ed44de78b84b6a26b41e450141fb870207ea683c00f1a0d41e62969078a14f00540a48a57018e176c29981f7105d3f8e0058f5b8a5612da753c42d01013a5e21680129b1701947534a498b7616f441641fb989e40dc56581fa8bb714142268e4d07eb0cf41a08283048507ee4bb892111ca228c12789f8812b16ec2de80388017009c30d802707ea002c04a85db1d8607ec29a8fe283f7025401383f50bb63b0c37b8f210cea3b5c0058507149207ec1f38f5a949314140a390308c33004c0a385048bb7002c52483f5001618642ed81fb002e0f4428281690296063c1f3840b1d2e1c042d945db801602542ed8f171b1613e46d94d8b804e0fd4282814907a616fc6c546198c32009a822c98309a626027adc6011eb5009e01385db8016115c2ed8b4ea04b0d744bc40d581aa08727f3c38919d53d6e72c8f5b13ed3f3e3b089fa9cf339348824e4986de301e3828cf097ff0044822440792a6081c4c0428d93f637a44bb40279cf2009c14683f50016115c85384071cf2025437b865d0de61a7c29585351e2e12d429b850707b618045f4840f08160f9c6d981470376048460390251ffa172411b833b068a0b9c7e386c510a62e945ad8fcf17fd301e0a381491c92301c2e390eb1a123a2c73d8d1d0ff62d9c41b4e799cf20f4c0fd4e798016429c2958535012a0f6c3008e790b8a3f9a853c61d05193f9e29a8f170b8e36cc0a488ca851b0f9c00585db012a0f6c30081fb051a3f9c78b85c71b6605248534faf9f5e26f2899c815177144c663e8fac804f0f9c013512f93ba44ae4d9911f89a2270a06ac28101a944566d3885287eb0f4c005809503f6115c88385db07e9441e27b8db31e2d002e1e9800aa147120433f50498ae215d4009504793ce333666689769fff27ec4f78f2393ce04a483f4ccd999a257a75dc29d1091309e7078eba85370e0c4ce427d92d607a44a940d584fa0992005c1fb051a02541ed860100160a6c1a280d514ae13f482690d90b860dbc2ed837b1ffa12e471681d7021a3f1c6ee90b31f76405206ac29b0016411c0fd828d012a332457b85031a62050479186cd0df21a7c37f8c2703ae0b941b7806701ee0fb406a840f023a40ea791c1fb0536002c664850302822bdc14680952092170c2ed81d71e4630341fa4f2387b612e4716810d1f8e374e4bb89ef13ce257c5b3898c97ff441c4c68b6512b50a6e00581fb012a0a6c8268f2321b10a6e82481d90675002e0fd80950016295c27e90a3053618b437b429b8b8e176c895400b97fe411c0fd85c700160dc41b786cd00ce1be437f844b1ffd002e04a81fb0b8e2ffc1a29047051a0f6c3008dd31be6442441488350c3a002c14d87fb0c72173c4068a9d09721fcc05981e90579374e0fd85c7222a44bc04a8b3703f52ffe0fd80950da6447c5ff8dd2a23f02540fd8be3208e0a3488f85bf2212200c414803b007220d430e87fb05da20dc5b387f2a23f02540fd8be3222a447c897caf7225716fc465511f89f60cf288ac61d208d2cde27d8b36a21315f40a48dd72095411e2ed90470c3d429e41888290ff6200c3f9903703d2429a883cfcf13c9)) (q (ReplayFast.packedGroup 6 0x2b042f7829f043e2532870c00f0ff531de6528c770c02444c31c91d521c225444b48da710a622728eac6390e3e1abc42991bd1d0b25b414f8e84a37b124c3ac84d122d1444e8898994a27b1774894d03923ca44f489489eca27b04a40818972a23b197c50050e78cbe27b2861c08521853c8e8de89489c07116c32d4c1ba3aa27e22eeca110c3a177232ac07d010201fc3de45dd8bba19545088f231c06194c005913d1eb6286c25b84bb0086141c29980c721ce0d1488e906b183647a637986ef1eee3a3288ec42d0532026c20a50e79ffa407c83086c310a61e6c8734e038c02171c88e83db00160fb41f3840f0c6e196c131826103222de400d87fb0fe620743f788370b9e0bfc06f82a5040e380c402511d8b8e3d6c50d84b70976010c29980c70b8a41aa837d11d133941ae01e8081148d3c8e32a85dd20d63c8c4fd506ba0d6002c1f683e70cb6098c1308b790b8e232a835c4bb018e2bae2e385c511951776508831b15d617748374aeb94220c6c32a906b236a194c59d800b227a2bac2e481d703a629ec6c482cb075203340784aeb885a0f645758ef3156541ae8da865300163d6c83551e792b236bc4c351e3a3b226528ead1d513411956508861d0ca9475e2fc88b68cab284430091d70caa26948f186fd0dde19744b18ad9132244ce8998b64a3c727e45008a11236a41fa32ad1d70caa194c00591e723c6279a8f3ca111be61bf437791d31d1a29bc23a8b0b1e95478e32a812913f5195632a899d1422256c1a68c71236a262232ad1d7142218048f18df30dfa2b64377865d0ce60eac0c985b10b66141c24286551d4a25444bf8b35101f203c5b246558d5e18e432a86bca3c7478c50851e59d42269a8f1d1b523c304a451951d7994a475c89751dfa23e27728d8c00f2361475e8eb8c6aa3bb13444cd51db85f20a5c3dc882510a62c6c5e98b9f1c22372433183611a8d475e63b86af23ae476431c871f10a61e6c8ed90cf12aa0be44c151db89261d6415284d1130d47664a98daf1301475e8da8a10a3a32b345dc4191819a0c7c0c841cf839e00ea387c70f12a946d618d85c72236394c2e285f8a3171e847d843af8a6a0eba327c64f2315284650891d113ed3bce27e8ef30a0942fe2fb90bf09fd3ade28d8eb69a2b0a94357834d0e3e0e0c68a4f89967a3e248da86f6a39f0a3c3318b8aa31f2cd44a8512d88f610d2873c9a11f6327bc4c68bb912bd284689690e703f6423c5088fb0a20727740d88944a1cf07ec8969103211f14bc37d83ae9f633ec4873908f231d3dde0428f76a3730e9c37b442d810a005c216814b0a09469e4cf8951052e473a7d8d12d03f63ec437d852f0b6237d433886732372140438ac623114909a61dc83bb04d205ec38a50e7a20644b2855c44321cd3ec68968a030a6a13fc7d885f7215544b68d3861f23a244b28eacbbb210d474e04280830cf947363ae81b297ff004c0078bfea34f280c8e691d123aa19f4041861f0bc2469c29991d30b7610d28ead1cd0c3e021423d8a0323a717842828fe9097547462dc861ea39f25446ef897ea39b2cf40fd51c58de60a2c57583a9238946ae379828b2355472e1a38782a393415471d51c78c721c7a8e2cee123821c7a8e1c6bd0d820d3475251c1801e004431c87fa8fef14ac3fb8a9ea37f28744218f128fef46fc0c787f6a37f14ac7d84f838d5e3e0a8dec9b709aa271a8ddc3a5227201f28dcc18f02c63aaa8dbc44d0a094506357914097130a941a98b88a36b0e9c68351b381ca370a8d8c01100261fea3deceab00261ef28d7ce97086946b61d386f0a3570ea474551a98b8e01fa8d3c4ff1fd212f28d2c0ad09752e560a48b95012d44f6030913ca347271c6a791a19562265a8cfc3a51f4e004c007883884d711cc5cb86630bde09ac345519d8a6a1b44366836d1b82116422790a50979466e51c853b2333292c36848998ba222642e75197897212dc8cacbf31f25464e11c8096a32314e479c86cea31f12dc501518d829202021e5c6b318dd09c632f897911d2229c4d186b307120a7c6f5886110be1e445ad87590f4a2ba442083cb207a0cac05381c904e21c5c3b88785041e34145bf518b8a721b328c4c42b1e71461e0658d68a30b25ac8c1c4d312d93b4651c86d28c5705043158ed09db73b6c71e4efb9df63c5a013ce5f019a286c0138f16a303250c26d89c0a26f0fb489b47f78b5e102c7ad452780a61fdc293517f85ee2c720fdc1fb0c3d43fe87f89a4a2fb05ac0b682c8a2f714b424785aca2f304a44db51778252271a013cefb004d2a562e98a9516fd45d6141833ca2e708cc19d5171a092405a5d0c013174112ae5688ad309561f0a8b7c759092627128b6c36f04720d028b5c997053e25b28b4c99b053e25c213bc5ef04ee1b721aac64506aa2fc28b3c02b041d459604084349da33b4403351638d56214c1278b3f87222cfa8b0c66922bf0fec2f6515d835616728adc00b096d4566020822ca2af138c49b4d09801e3422872c4630bd93e8e8728f511f4545566e086d2a2a33934872c33d0676050487250f1840a43a633585eea1cf111c2e750e58472019a7f0c52d08b9246e4238725107a2a9c1b0891b0d813e365538ad10c863c6422183e89c9700d401985f091ff0d9447f4b6b8c020f6c5b580268f5709643d54b3f920e2cfa603c3e10c86) (q (ReplayFast.packedGroup 6 0x221c48288c91fb2269c4b4897f211f0e3c8474fd19fa225d408189f49fa30d3489381031fa1423e178908ea2531aa46bd4fb19352265c447890d11a225b44e4893b07123ec2890c2f105f624ca6bdcca510ba12746bd90fb96123eb26bdcd7b2005418618f88749af731ac05d8d7b1ce63eb274cc31b10e935ee05d849d23b221d41778e9920c2391483d8bb1069a1abc8908799154e2b4c6bd90faa243433c83bc4d123cd418620d841d079e11fc5aecf770ded22865668b248617280488e8b5d108102ee18589b7138e124c4f989a5093a02ec50090ff10be0f2c4bd91c50d4d02ee05d86a9893a45e2185d06120ee26fc24989e5133a1abc05d849d06161bf44f690e7211a1b7443086a9237a2622354c2a50eb10c2e4ce834d0d5e279405d849d0d520bbc83782d10d4644a445f897312b637cc14f830b07021e4445050778176127483b899f22f24792351c31b0d4541de24e91d120ee23ec89051d181761abc8309077113e238448e89c1128618e41a686bf10a621343c8879b151e2c944c591d10dfa27d486f8deb0ec23ec48da89749f630d3414f8fb0a3a32b6485c4b25854a0bec59250778176127483b8eb70dfa46f63539129863644a28bcc6fd0d4141de05d8eb70dfa4782830c0bb093a26544d889af22f21abc301863913720d3437e86ef0d7e19744298855174a2d6c5cb85cf0bda1a241ed83f7090a104a75bc49d0d413a164cb875389aa24da387c9bf09aa2502082c2490ea60cb205dce85134a27cc4db89e10e1e02ec4bd831b063e26444b18949070647441cc40bb93c226941a380bb12920c7483040bb868e0a7c17781b101760ae456987b7020a258a742ce8520ee1c3a742c70f1d0a0bbc4cf89e512ea235c4ae4e85a2263a148ea89d89d0b444c74289bf09aa250418e906e9d0b444c8de831d17622a5c31c86af1d6e3a128dec51b23ba25a44b688e30d5e46f442951dd8a36137c49b86af053e188a889d113135d47566c79169137a25c42498cfb146134861528d211269471618d907ea35727844ec89db0252278a89ed179135d423e3ac824e9f630c1c05d8d3b9a76093a7d7c4931d0330bc1e5885e9cd702b40b280d294231e6c7d8470f893a1a9a311d0fb10a61d642498e808a7713444c145019f5e26b224ec49d0a0214d425c84ff096e05940058a3922491406508861d093a1c3c847849d14221c3c37c913d23d21bcc403828b0756066429d86f9100e1b3431185008a77284424e870f0df21a941778e6b227a1bcc8f48bb1070214ec60083451c5246ac4a8902d1fad46ae7148bb123563f967f28ad795ae42e28d5d17b18be254a8bdcc71052e26248adc1e91ea944f6387849d14221be4898512d92e62f4c4a65073802e44b42824e6b893a284438786f91db6201c3798e8d08f613f48398b0b23d20c6c73550738a72293c6e082610d9d35b60b384fe8e1f284430e870e99e333c43278dc08e1f1c3c508849d20061bfc6b65003a0060384811d1dd132d3de614f89768e1f284424e8feb10ba284424e8f790e1e3fae37f8b2f22f637027bccf79142212748978fdf8dfe2b627bcca11093a3b6c37f91b50e1f1c3c4d38c7f933a25447e0897e8e1f1c3c3fbc9d913c625647e089868e1f1fdc4b2870f129e1acc32f8c7f1bd51fde7bc87f713923f044c14f7993da38dc4c486b3054a081c766c2f916c51fde3fb820717721e742398ae9193d1fde2688980893b1fdc24e8dbb8b7227ba3fbc49d13e6267c4f286390fee25d47bc8e648fef3b346dd8a11093a267c4f987f713b6279431c86af0c0225747b5871f0cba216437786f70e4a1a7c1c08399004e250a7ebc2971ea93de6429879121713b36508861d093a27cc4f286391b7628444cf86af0c02257476686fd0dde19747b54ecd893a217271ac4d113b536ee24e8dbb12ea12744fa849d0206267a6ddc49d13de284430e849d133e38d44c589f313ca18e46dd895c9c6b28446ecc5b923692a8e2428dd890bb26c43f1cfbd13b5177642e8e2e898336140078fde893b284430e8a11154617743fb8fd7093a26944f5896312f63bc45c4829f13c227ac30088ad060a2f6c14b83471eaa1e4c5698ffd07021de43db888d0de61bdc112886f0d3e19cc0ff89491ef23a2a24ec5dd14222a8c3fb849d12e62764837899d06a60a7c4ad82d11fd6214c42c8305052e1e4439282b9078221bc05981a5128222fc25d840f024112762ee8aa30c7212745d88a970d5e3ab438f834d10a62e945b584bb01663abc705449d8bba2a8c3fb8fd70c72180424e895112d20c141ae8da71092214c3f1449d94220b4431c86010d5e1c7c742885310aa2e945ad8b9704d62b0c5608b6b1c9612ec71a829f162a078c3ac849d093e1c5c3b8820f098217c271ac94d166a19744bb86f7075238d47664feb933a3fac73285070c6e456a71acfe9155d2e2683989a4954717748d58bb1227a2e244d289eb12c626444bd82f3040e2a8c71a4b89a0de284454b86010c722e248e286f30dde0e0432e9022a38b1bf48ea4b89932a25ac4a98b89130146ae89e8a110bba31dc6f986fd07021bbc8e289a513d6258c4bd91ab17b619c47fe51c58cba1804811899d12b625cc3578f6b1a82305c3db8e91154e4712811d1130c7247ac4a8902312d147ae74284930d5e0d3431c871f17ae214c5d28b5b0eb2) (ReplayFast.packedGroup 6 0xa9462d44a785ce34b42e291d684e32174635826704e2188c05d84a720262efc0708d890ea7075c10e462384ce09c425380bb0aa6188c4e489830d66412c430879b17722552311c26704e2129c05d85530c46278c4c389591e021acc1528ecc8c47134413844a7894e1be4311896d1db6270a311c4d112e23b6c4ee44a7894e188c4bd8dd913f1188e253862312da26f48d1834d10b21c944aa829710de24ec73991b5225d188e8e884d11bb22772253cca320ee260c24ccdaf12a909c605d855304ce25ac1389013137230bc4308bbf093226bc8808d890b7a087224cd013177e26e41c48553163e12640ff8d88893326e41c48553080e2c7a138c271136e1be476d89b28797180c4078bd284e309c44d78e9923b109c62e589b3236a4762133c10504e2099c2b989ff0206268a133c105140505de09f8176820b09c41e585730aa604144d889c1133e3ebc4fa410584e20f2c2b985710aea154c08289971fb23b8413389a7132a0ac424c852f0dfe1b34368826306ee05440b686370dfe269c4828887119216d4242865f094e4034324899d0c061a244128821174a2d6c54785cf22f645842b68cf8894f1b6c4318b9714a21a2224cc9a51c360ac4750865f0c3a1b6c43087591762125e47d8752820b09c41e585730aa6041437f852f0d9a1b441a286ff0932125c0818cec893318dc359900d0c9227b45ed8964892f125c14f87470d321f0c3c687a110be188c2538c7d1fce1262253c29f0d4218742538d4e8c470a7c580896518fa2ee44c944998cbe1b9224bc9b90d660e2432f86e510ce1c946a18952820b09c41e585730aa60a7c2c484e5020a188c48689c9111e23444e386b31d7e0e241a385210a4630bc430885f0f221d6455387a50932125c254824906560af439981c50e212c06580894a8c47124c14f86230d5e1d1c426871f1d0227ec31c85b913d9353e5808940820b0a7c484888b137226dc1a386b31d7e0e247608c2f088e217c55387a502090f2e1e5885c98ef140c59d8e0e8d53003c0098d4e879731ac15880e104e21aa41e5857b0afa3eb463b89c70df23d9c6ad89831d1e270a6adc34718e2255263bcc771ab6406637c8c8c98ef0ac480c8c77210f1be463e4c77863a31dc3535019868e356c37c901918e213444ac5019868e0a7c71d894f218a0e043788673210d356e26889e08d53154c35489b9071230bc43387251a82254a354c3cb136e1be46468fad0df21aa26a7c011107132061788b7f0572078c64046a9853e31f486590c512a5188e4e38faf1401129e1a3829f160222b449843cb98d6188c1e584a70d52434c429879b1ce621d44c182ef1ab51aa62498d791ce6479a253c6af053e1aa424989bf157618e425390188d531abc14f8d790e8e27644268a308c470ac47d6862322251a3622a82988c4739cc8ec43cb8d5e0a7c35b82b10796124c6a7862313790f2e1a686af053e1d1c6bc878d0d5109c68ed91ef0a5e02ec4d189c5136a124c4f8827113d227dc32488a513fe0f2c32f885f1bd509c68ed91ef0a5e02ec4f889f704e227fc7fb86fb0ce619c46838eed036b06d42d8427193460d1c158800104e1119623684650d1947be05d89a313fa1abc1a3829f138a26d42498747109a1e3455884af057247b61828960a0670e1c81951db8176280a8bdc63d03d61742862c347218941ae31c906a801b181c0064e478442391a6bbc3291aed053e00a814e95170c4c5454a7d8d6229f2668c6ff19a1426629a90989f0f06847c34f9b8b8a3e6a278c49509e102a615180a8945b0b6407280e314593b1e7198ec6a18b0c148bd506b8c22476a59fc6ab167d0036719800c9a3f38cc68f4d9f8126367a721ce43096d3dae00990c49c8f1abc723462b8c56019a6eecc171bb9177617885dc9e4b00dc8354e5d8d5e3daa61dcc3b1cb9053e792814e95171844545484b9c66212a8e7c603239d09ae301826aa133426465b4f9f80263e7a7c3c0831f0d3c360328f0c958b18145624001856200028e0c013238143c630390f097d301945f45125896a4492278c6ad09e139a614f8e688153126405451eb8a6e43727e7c5eb1f9d44268848a56a15f0a7c8574afd8d5e2bf27f3c3291fcd3fde2b98df49c371b5c7fb43d187a2386a02ac26300a94786398872f145208243844d79853e146c3578d78a3bb164c1df51d5811e02441e042098cc608242f750ff8cc600a42f750fb8cc228a2801c3910cd61b8a198c0a1066102ee24e80bb17d6127487d90ff200544063cd9100882f0f6c01f83f7082d474626889709fd71bfc7d64d6d8a5e3fac59786cd04c635b41bb51c589b224ca8dece85132930466088acd168943fe05d849d16a542566dc897f12a20d7410382970bb936e638f885310b21e6c39282d9212935ee26f89448d532c0449f40bb893a35ec05d89a513e636e43548a01223a37ac430879b21fe2a0c4c850ff9772258a6dcc0bb138e35ec4d2897b053e26dc24989f30d5228047fb8c5921fd02ee24e8db9150635ec3548c250176267c4d3897f0cbe0e3c36e886122532d6c4a88fb18c162d9205dc0bb1af61aa42dc8fb09fa30fe44c14fb193f61d846f58a11942221826dcc49d22523f4447d8fb11b7224dc26a89949b7344a424e8fd111f63ec46dc896b224f13544994db991f6040c6dc89b89fa344a46128bb11fa2)))) (q (q (ReplayFast.packedGroup 6 0xcdc2815103867a0cec0a081490f564412203c9b1080e25aa586c6ab0dbe2c345f8510185da30fe61f83429cf3098473c4f0f937e226c46e891912e6124c3114a6d8d5629b2119ca57047608cc787807e8f833a2c7b386a91ede38ec71887c11a3943862ba857122e1434e37f8a34a18b1e345bf427d8dfe09f43684a5194a22702847c9430252250283fc1f71cf13e162e285c71196052489c8505085e2d8204ac5bd0b7602547c25077910a0eea111c7610445417e0a39152963f264c58f898aa0270a74178864a8c3318640a39139072a01f230cc083010a18625dfc147073e36cc83c9152965f1bfc2978b2f177e3ce422a85ac9fb31a7c20e4fd58c7227b27dec97512fa25ec09489729f5f018c030865a9f47228c472892114993e0644d88dd12322932780c2f516d13b365af8c2a9d83266c4c38bb912b13ae68ba83409ce327cc4bd89631ce226426a7cd4f0c6935ee4d98d7b13b9114620d841908a20a622a7c951133a153c4bf4ea1871e0b62614cc29189642c43714e9394f62b6c5594e818a0a3ae427f4e3788320f4c7444e3593ce1d844c689ef0a9e257a707c2f105f2253258ec2f11639380e1d9833a992f20cc64b4b61873a0e7c7cf4aed84c60dfa51ad19b177d00e601c803b05d11fae5b086dc8c972bb43604271885e140a00dc69b04e2006c3258e031c1e270c65187eb146a317463b8f669c1f192c64c4e038c96270c32589c91382006c34d82711c0616e45284e038b8e17143154dafa206378a6d1ca571e1e20b264ac2a90e21192e3258c94992f1d843714b9582922e546a7850481d7030407580b08c97325c34d82710036192c65187eb146a317463b8ba109a21aa262ecca300223e9c62e47eb8df23b6a325cc970d3609c400d85c50b8e18ac8d584d1101d18ae1b6862b23263d4401d807f00fa00e43f5462b949e2be4325862a901f203c4d84d9ba0fe28026a7c42b1c992dd62be91ba9687018c03086588bb7176c0a48c3907ea0b040584a3b959a0b722ecd05f0bd1006e2ec8c9900352206651888d18ba39ea404ccd31b0a202471d47e39b66090a394c35d1951193e1fc85ec8bb3006c2ec84d119dd178e2be83a50de517662ec801a880f254c1828981080e0a746f645d98b7226ca13ec64f1e71006e633827d18c217644e08d4f1392197c30189bd04fa1f8c34d82710bc61ee441288611386255418282970d1e171400d838123ba1b8a00dcf511f46293c21585c715ee006a2f1c9c11392197c30188d1121a223c5d28ae30f222d6c8bd8955060a07a414b8d0f1ab2344c11683df0bc61cc4397872b0e1201041518b688bb309f471a827d0926353c34d82710c06220420f889711b224544f1865f12b20a5c6ad863b0c7a176441288610d1e15b47fa8b4309160e4451d45d983d20c145d28ae30f221d645ba8d13045a0a8c1ef87090e5e1ca42ec488189a209f66a789a91362222c48488cd135a26bc4dc86030ab6197c4a9827d060a0a5c6ad863d0f8a1ee441288610d1e15b48018d47035e3e023e2c65f1ab618f431d8297060a180c5d28ae316b6174c440884122c235641e183e30f8a1f2c39d870900a60e4c151835b1ea9356e6d18b14945b0a741c782f11459353e3f1869b04e21be45df919b225d351614b895e9a330a3c3454bbfa3221b323f1c69b04e21f8c4ba897312f604a44be8977194628d467c8d1c8fc71f8c8d58bbf1a891f8e34d82710fc627e451a8ca31d1633e61d28c5c8fc71a6c13887e313ce28d462dcc5b18ba46c4651ccf10292375a62ec147072a31da62dc3a31f4e0e9400990e08fc7316c3f1863918ba214c5178d8f0a36227263bc0830afa18648dd4c5d8c722e9458a89590c722e9458a8c5c8c3310c430c4c5b8d3609c44d7835d136628d462d8ca310a63844283910919e21aa42be81470bee31da678c5c52351328e4d886030c72369c4a94a358af622342178671146a14146c58e03067218d263bc3951071316e1d1919e977f46ac64f86ab1faa146c5df89e51c6e439c5c18de8977f3ef4268917696033a4c17646e58f223202311c6ab053a423a253c6ab1a3228ba143c0bb0ae60a1c4cf8969134e129c3118e1b1d32154c32f86db10c244a44bf44a7817615cc580899f23ca2692143c6e5050e188c2538dba8c471bfc67844a79d3202ec2a98bbf185e21843cd8c5b094e16e424986231319316e8f189b6977f02ec2b9914e850f1b941438bbf160227ca5dfc9e5017615cc4fa85530c723b02143c6e5050e2c0637f852f0da237045328e3d017615d463b4287817615cc14389c914a345dc4df44a792aa2ee44c14287817615cc143830b8d5e1acc500428794a2124c05d85730ae215d42a9858916022efc617886110c61d645cb82ad05560a1c45588ed13d64474185860307f60fe438689630fb60a5c5e9868f0c76122a143cc2f10be2a9c18d8f9f069a405425385c5050e29ec2e391d6977f02ec2b991b513f52c065808623163f41944c84b01940227b44c9834d0c720a9467d86be94a302ec2b98553137226bc528852f0dfe1b3431b865f1b36254a528c0bb0ae6203e89e89b88dcb02ec2b9897d12da154c372896b0926188c4b38e73224d1b9605d857312fa0e2435989750aa625cc094897b0a5e1bfc3668637101e1b944318b972259203e67a897c84e309c450146238d66) (q (ReplayFast.packedGroup 6 0x37cc37c9139050e0cf41a185d903aa0dac6c488f701e50a1e0a381bf874a200a04bc01b0c36068c04b857b050e006c2e18425002e05240078eb90746328c79f86f9037e23dc7d64425803616dc0d180970af6006c2038013007a00dc71b44078b8201fa04bc287080e006c0d18727002a052452b800f0a0a19d42178425100e025a393c3a31dad17ee84d83b88a733fec4d644079b1a006a201c45305310a1e0d1801b0b7e1bf42b98df315ba0e8c14341a38036100c2e185bf0346051c0d08802837f15446078e48834706fc0d1437b8f362c720d1c40306f6068c23e85848347006c2df85c30b82100c0d18087090202040a487530a720eca0d1c40715b6068c2ff4407880e3c6c2ff807f05022bd2203d0a3050a449a1bdc01b08061c9c20385710b6e16fc2e185c10d421a9c37f837b0bf600f478d814915ee3ae46648435083a39142a8437b8836104c01b837b15ed200e04187528fd71aac5c286da8fc70e3c4c847c18d8218e480547538fc60d0a393c5a30d41101e2d086a08807101c00d85bf0b6e170c2e087270036020452b849108051c9e2968d8c8cb326fc4c48b45128117764e4897d13262d144a54403891a100a2edc96517a627b2296c1490a5a295a2eccc0f09fd15460318c0c8853388436e40979b1615441218175012d101e203801b0b86170404081490a0a11dc23d8087010a10a41d9861b0a7317fc17086a68a6308dc1a0452da36e1c9a203c01b0c36101c227c7030d4106fe30d801a83470a2c33f40f381e606fc0d1440388063bda214c01b085217042e18081029244e452b8db3149d10a600d840722723632203c01b0b7e101c29c87271b19101e00d8a571b1902ee00c85f72099015e4248d088037015c00d8573017637cc1d286fd0dde29bc32e8b2f0d421a9430e83e5091a19c42d685b30ca614c400581b9022e10521f2c3a5074620248d88e7b1d16342431c83ca850f3e9c80e427d863e29d2111c50502924422085c3a507460e0468e88091cf63a2c2ee8d08820b11dc209405780361a6c02b8105050d0256847894880af006c04a80570216088c13e8fff0dfe14bc1b686d084fb025402b810b0446006c13e83e51686101c726865920fe097404b44078036025402b810b04460f94296844f15ee29221f2c61d0b7a292483088750292176c1b481f71d721762111c01b21a616e411183e51c9a196c03091931cf1088e2dc85c70b8a232c0a48b950ae215d47cf802d0506353c75c410b80ae025400d810b22060d141b68e4d163e366c1f28fbb202a2134547822313f50f96296842b15ee2baa085c057012a16e4085432392be073e3058b348217418443a8a49002a05246d985da80af025400d8fdf06362efc43a805707020e745b08571091a46d433c8ffd1f760c8c4fc89fb06363e9442f8aa7202a0fa41a28507058e0b2440185af039e36640858a7a80af006c18d88751fbe0b9417391031c9a0da4296848f1256015c16580ed021616bc2b88f9f213a21cc1f284290ca63f8204ac01b012a0e043f584070ea633c462c87c11f7d33c637f852f0da21b3479c8335089e140a3a9c01b012a1fac203838121a62c7c4078c591f7e2944355849319e21d4c67a8a2f053a33ea678c6391e1d101e3f580950702006c13e8c5919e21aac2dc8fa510c21e6c203898d12ee3f6c45188e51242188a678c9f5132625f44b285dd86ba0a5c10385dc98b327cc50089911ce2258c88e879d0c162ada3f5c0950702006c1cf839d18b21fac6788f9f0ae23e143e089fa99e331642dc903a98b3006c04a839d073e0e047398c7d11f61bfc3008f9f0ae23e147fe8fbb0f8227d4500897d12ca3f3c2c147c19ffa1d842d587538d561b7430cc85f10c62a9c5cb8bf106ba44b22d5c9f313d625ec6ad896287ff0a7462c40958c3216ac04a83ff101e2c7c6cd8fbf071e1aac528849319e2154c3a987c099e32c7c6cd838f19e218e40948b0d06ba25d2678c89b11ba246431189728ea744e467843ff8b56025400d86ff0a5e1b443668a35068a18dc71a89f513da264c4be89651c1e3aea191c48d07fe3a5c19146198b56025400d8753101e2c7c6cd8fbf071e294435584930c321f067fe87611f4a21844318759172e0a7489646198c323e7c2b8913915d51d4e37f8b2f146a43822d5c095003616ac04187c100861fac4398fbb13f61d843a98b3b01e11d4e4398ffd010e0bb40ff8281013638dc300875290e708f42e28343029246a23f5c6ff0a5e1b441b88f39091e06523e0cc7d11f60c7437f860105ca0b9c69681ff050203b446585c51ffa3eec4fd87610ea727e443989750b0625722d5c5ab0f822efc7cf8571227203c43a982ec8f831bfc5978a350ae215d482480110b9116ae18e875305c9025600d861d0fd6010c3508095010e16e473085a90b46295c52440958fd6006c13e85b9012a16ac3e085712225025613e8bbf012a44e42b8800ea27b12342d751298b7616f403f512795ea01fa884c5bb0b7a02022d5c27d0c3a15d40a3913901e6068c35085ab22a518662ba86188fd7006c13e87eb010e16e4524801702923ae46d9834306fe018c83c843522111fae3f58c8c84fb14bc13e47eb9ce61bfc89387eb0ae244e42dc8a488fd734747b78e7b1d1638ec6848eaf0d560e3c14e82070cbe1faa893c5750c32444e89c8a48a213) (ReplayFast.packedGroup 6 0x16fc02b481d818e3632313c82f06d209641a041558dee06642e08e8082170e0c06ac8a10731034633a8b5c80af015c08586f90dfa055406a847b236a189c177831d0d3e3d4c06883db079e28dc446842f0a0e0e0456a857b0a0a048c40e4ad592c627ac4d28ce112f528ee0f4834710db0a7c7aa481d903a20a64ba89730c0620a240ec35d2182213442c87a30e4a2bf41dd899b036224da1e7c3cf08a1034602b86271ea6042c34f831d0dfa055406a91b50b8e07f4068881d0832005c61a462782161be437e805702aa03548da85c708f61a9c436857b0afa1bac52490eb14762b5400586370c4e42b42838afb07b61804414800b0c6e0d7444e885310b22e943928b6b15ff276484d894110de256a56ac4bb01a202ac1734a3b8c960f9c207807f01860482325c4b7097614cc06185c51e49055643a861d07e23d4c73e864a81ab015c08586f91ffa035418e831b02aa0f6c1f38a3b224a12e42838ad515f727cc4b189eb134a2f6c4bd4ad5a03e279c82e805910a6180c3c885d894770e842e4887d83b2075c88040d582161be432980570d4e002c25b886d0af615f437590eb220e03540aacb3b02aa034206ac6a70ca6002c25b8d2d1e2e19fc0fe837901aa0b92436c49d1eae39bc0eb886c905325a48298972903b1b9408586f900ae11ec1bc84bb17e6141431686270c661bdc13283a7013117863f987fb103a20a43f7831111ad11ee16883a11946171c44685e0878f0c14498415580ae0c6c59d815503ae0f1a216c57b0afa004a1e3c21d051221f47298c230ded055618d8a7b15aa0b9202bc10b0df2055402b83c71946171c51d8aaf1d150f1e08586f900ae27e2082c35d2025015e0aa810b0dfa015c30e83f10c9615ec88481490a0a1124082405782aa042c37c86fd15f6328c2e38a3b078e10b41ae8aaf18b6202473d91c1053a383c02b43c782161be40aa86fd15f6171c51d8ca30cfe17141e3847a95f72bac33f8dd295eb2e945604aeb93ba2b764a284d913852abe2bd842f0a0a17148c6442d8b8a10b2527c00f002600da524c1bb02d605bc25c4a3b810a31da216cca316ea20a468e81490859178663b8808878f15ec5ca808082ab178408586f90cfe41ec5c480f9094a0f1c0aa4a358c220162439c60300b10f1e1e3849d02161bf450783f10c9614cc25d80851eee16e48848fe920e61bda372cea71e2e34d21e3c10b0df21bf42bd85e1078e19fc83a43c78cfe03e4252907b02aa187432541559d5e2ec454b86af069a1b941c18fe520de31c431c8a3110f622f468a8db910a6028c5d2875902aa0f1c52946e593162624888894e82ab0bc41a686af1cca382c68a885302aa1b9233fce5f019a0c7c77d831f1436002c35345e182161bf437c85e10b72328443987550d461d541a6867f128624d463889308cff19fc440c4d9130521ce752863913b225044df858313111d564de89871336363c49f8b25069a213c3cc46a3932e136449b467f9df23a7a325ca0f07e214cc04d82990825178608586f91835088e4d289910706088a2c1c8a11d3d11ee71883d39ece13645d042c38c722f52111c9a513c226444a4897b1822271a0c1c2c31762214c42c87910e4a36d457d410b8446042c1688e8f0306178c1d0888d1011060e111810b1bb23a3c63e8bcf03061bcc378888d0afa19747708e8b1cf6342468e86af0c16160c64691c08307376474783a903061bbc338800f0c5a3aa20c1c3a90af63b847458d091a3a38c418888d70b7246c2085c2230306178c51a8ca307a6042c446888110123a2c6848d1d16ce323462d410b87a6088c0c18a3508f61bbc338810a88f715ec08543d38446060c6518a350bc616e458583d30de22234440865d10123a2c6848c5b23820f2a1e9cca30bc611ec377857307a511ee32e867107c90f4e1c0857b101238c47b38e7b1742342460c81b101be0a5c1038a3b077d060e0c185731d6d060e5e7822308f60f4c5e7907b17122ec425284e5070232343528eb305de0c847f280f920de18e47c18e69212a055405081830ea90f4e5e7822308f60f4c72286a488f71bcc378888d0afa19cc7458e7b1a12443c77043d38446171c7bb86a1093a15f437683ab050611ec25b84b907a6409a23dcf170a6613d414c86350136105402a826115fd0b0e38f889d12d1088e1618085010e15ec37986ef14de11d423d84fd0a0a3c5c2f08223066a0ce41d78653013209940e981fd0b922c2c02188ee8bc30b0c2bd83af0dde11ec27e85050246141c379838123d2127435189a113f225dc6b78afc85870b0c33e8fa10ddd100e16c8acd1ee90b0e20182c28bb342e44cf44038a563d6c2b98bab09f90b0e20186f107460e9c5e7901f05861a9458585d905de2ec483d80b3224a2e2425b850706ba192a161c3a3074e19fc5e791290ca61a942ec8e4306420b04161827f1e2d100e43984030013002465b44038bb2030c35281150d42026c8948653080517663508cc7097617842ec487381060a2c1428873149e026c0218a490ca61144201c00b082a100c25b4a4f8a6a467436880091c5a12f2439caf516762f3c60d8f070156178635085e1097519fe6468b3a8bb3194c005442d8af62aba212c6ff1ad90a1e5de88b6807700f401d807f0bfe16fc33f40f38a0a13f40b4842c812f006c0d180970afa0e940a385e31d86))) (q (ReplayFast.packedGroup 6 0x55411181d305c2018c1f883ed0436060c200406387e20fb410d805701a22cf479084fd0a6e018a068c05707e20fb410d85ff085a14dc21a80d1175510d62828435028a20b221ac50501a23aaa216d0b320360eaa10dd1250a6a086a031c057167a17fc33a85c10bfa3a0403182ed03323aaa200c0571679055602b89f705c20fc411181d300ae10b40aa8b3d03072cec8e98f211d5105560c18537085a0b841f683e70446074c02b85ff02aa2cf433a87bd1d02018c80d8145042e19520aac1d300ae10b42ff82e1030614dc11183ed02aa19d43de901b1ec5055602b842d0446074c2ff815507561bda0c1c223085a407c17083f11ffa0f6c02b89f9030628246ee90150802236c26b8353132d060e0e984fd05c22eac02b8659030510b617082230827449466342e1896e088c0e982e1093a10b422484f9082611dc1ea8e80885b074c28291a50446074c282805705c212dc29a8ea911a6474c21a42e183a60b8402b84b70a6a14cc2e1842d20e62cf2216c1d305c2141425b85330b824592170d1a5096e074c111853500ae234c7b14233a3a6066437b422383a6088c11990a7085a0fc478b853306d20b8437a910915f614b2216c1d30466088c85384fd09fe051c216806506d21bd488491ae885b16f46d1423380ae27dc11181d3085a0f9c1f687270ca608cc78b84b50c4e20bc0a481f311d508ce1f68e4d209a4364119823703e63eca393c22300ae14d484446f5874645ca119c2331c2910b602b91450447074c11183f1097610b488481490186141422484771e95178e54c869c8a5b004c792442d83a6088c1f884b700ae14d42db8b3d1d1a3d8a111c057044627da170c3a5028e36ca111c2230a6a074c02b82e107423d8a170c05703a6088c29a82e10ca6002c2168a0907b63ff48388fcc885b015c3938b3d1e4219d42828e390a590b8602b82e111bd107e02b88de85c3088c29a81d300ae12ec170841f167a10b433e44358e0e1bd2216c47f08ea2e2220fc1d304460b8429a80570746107c59e82890219107e11185070a6a015c5048ffd13f2401c42986bd2276107a170c5350a66015c59e867505320b8438385e285c31c9c5388011149e1052111c1d309fa015c25b8f21167a015c27e84b71e4241342e18a091eae0f6c5678f3914161b4c34e863720e1074e02b88df03a615f42bd903107e212ec061912883a7015c0e989f6843745545ca865683a715f42bd842d00ae086c37382230dda15f42bd8677141210d417083e707da33240e985030a0e441c80f8d55107a1a741778eff11bd074e59d807f03a6309c7268afa85c30b8421ac057043619dc37386ed086a141c50482231ffa441c46d8cb1203e369221ac057043619dc50486e7044612dc1ed8435107a40da21acffd168d088e29a86cd0da22dd41318656843715f42bd842d0446015c21a853509ee141c10d901f177a031c0588bbf18723bfc1778d55107a1a747da8a1f09ae3d025dec4350a6a086c80f822300ae3ff478b8507177a0f9c892807f03e6101c1658a0905de369434e4bbd84460b8602b9144844710d429a857b09ee141c2be80570446003c17088df01862ef407680b0844715f42bd8223086a14d402b821b0a0e2ef45dfc3a721692ef680f8fb514161c2c4fc421b80ae0e8c10d86f0972b45546e08f0a9713187c20946599e3e237a14dc989053619625c2c60f12e510d6721857d0af610d421644078b82101a21ac4350746015c85a4435886a2dae3698f3906de44da21ac6530afa15ec5b58b75086a3ce457b8afb00fd2dd61f68cb696d70f9c65b4b6199f2341a079c5c7010e10bc07980810c6a031c6fe8c2c96bb05142824aaf8b8e2aba5a2c5350c9a4212044c22101123b225a1c31905cd29ae19b8a6b0da52cbe18480d495f7004411d8fa70675088e008822295b72f446b54ad59b7a1b42216c42d202d231e4f5897b1bce258a0aac08502a920b62e085c300f91d5659a89628bff19dc59e44098df60eba200cff313350d8e063862685c30e8c8834223885a20b210dc5350e0d060e2e1836281ab0d743c1405780ae16fc10d80571752186c11180d50cea034478e82e10ded035611180570b6e186c35086f91ffa086c37e8ba905de060c1ed83e7224a3a0403184b90246141c2008145001e292433b8f4d1dae0e0456d85ff0812046480f875513c226444e38963134a03544a4475598761d5442688590f461c94463834d1a420cb2463c99d146a2542200c61b0b861002111c0570b6e186c35086f91ffa086c37e8ba90af615f43738f1b03060f9c11184078b8601fa111c61b175216dc7fe8183224a12e427b850707b60bbc2038a83063a3ff480f89f920ba214c42c8ba50e4a088c1a688c7052e0f0451a894103622762463c959111b25542eac4d91261088e111899c880f12e428383db0b6e3ff45d482ef0162035c61c88f7080e26444d2838315a9101e82e8853174a1e443cd8407118e25fa203cbb105b20e0c14d8223a05a17520c1c2ef096e12ec283853301660a6420e8e451ea604540c182228437015c30d86a10dfa170c44684070e4e14b433a8f1d1eae086a296c52d080310041f38037007a1142200c4b70a663c9414c84010825101e44680570b86186c350857b0afa1bac3738f1b080e052488388a19f2612da031cef3086a3a040318ea2911b) (q (ReplayFast.packedGroup 6 0x4fc3048215197e40ba10ac0570e0a08547c88fb6827f04fc2a98349192e21845658ff90d3a282c89f90f6827f015c3828f91210102264fb80a313f2154c04489e70602325c4308acb080228842698f2a8113015c044852f1412154c65b83db027d02260448a051412154c1a48c9710c22b2c82a408980ae1c1429a808921310d2602b89fa8603015c7f840a393ee3f2c051909913f1028e05189f90a5602242ba852b00ae3df46648f931ad22bdc1f383ed1e7219ec369825d0676170c836413f93f6263409f89f704d341545488ee8827f27ec4c689e7071e27dc1809055107a211c568872500ee173a051c9f900ae1c1429a808995aa32da02bc057027e45e40444057814609a402b813f0112006c2df80970ae6109437e86ef0cba180430b8ffd1cba257a134c08900ae099e00d80970b7e2682051c13f011215cc02b801b012e16fc21289f8811304fc2b980570caa022445388e9136a028c338842f155e3fdc37b89a313fa0e0435789c5069a28dc2498853109a2e943d18a6313e216e44f48a090c72473c56085cf0eb2071c86b850507be0ab483c81230e2e091419787850399028e04480a3027e15cc32a8ba70dde1bcc3398d07074a0ea435490cd13f9028e044813f0df6028c02b86550ae609a47c485bf03921ba4683826712f210b47764269811204fc37d80a3134627f44c782a507060d243db8e6712c1028e044865519462d82044c655027e15cc0518e910caa028c134866f08f604fc2b98ba700ae13940448e8f0afa43f427b8e7a8cdf293c134c13f0ae63fdc2978edb0e4e19bc379838104d21aa47708d1d1cf63c4c1a388470e4a3e3c68446a9827e14bc7fb87151fdd09a68cd8ef50da9028e32a80a304d21aa43728a71107a2a9c51bcab10a0e28da538c60900ae43da1a4c6af06911b9632a80a3155e015c87e46a98dca195223dc057201d028e09f865501461bec23d805721fa09a437284f78d5204fc2b981c914e20c2418a84d31ece25b427b893a94e31aa4511883d154e1c7c31c84d30b7226fa354c13f0ae6072402b86a9075229c4184831512d610b449c4a7180ae288c41e8aa70e3e18e42dc89ae8dcb16fc02b902e84d3015c09f86fb201d072633991b881471954531813f0df6293c02b84e50113403c82286e501120a9487740898dca0bf441688470e4a20ec51f883d0f4a29c4357834d070602245db8b2312360cac19681c9014609a2538d0ef0dc9298e2df8654949f015c6518cf917fd28360bd81531795234e2428b9e869304fc2b9834891230e84379482d89a63cb23dec63f1c091e566cf8b9e8e4f04fc2b98ff705161bca372c88b121226544c08a13150919662f68a8d20a919564fb89c300ae3f4a2bec57d176517fe2ff899c8c97418c88245ff97a625422bdc1471d0114de76089da8a5b08848a48e46886b198c21a44fb840e08aa27cd02d234d13de1d4842c89eb170c45b44499bee31ea21ac20d0bdd10b60778b42883f134c4684409983a2a6c4b04401936226044d7860520a90d2655387a5069a339211ac99b0706261a10ac60913b507b63b281ec837b0d243984183852e45620a5c6630bdd04fe02b814b027e16fc00d4177869a36c20b1c3470f29052e8ef8057136505161a28b7e827f015c50140f38da22b6c36640ed85722532075ca070d3903461d3821505d9018e47e8d5711f1015e0688573153e015c0568d6880af018c06885730a5613f42158057197e102454f85f7146e03ac7ad84b907b642848d491b11a0e3fa48a8860f0b7e0e847b58a63239103ae03180d10ae632fc204852b146e17dc8d4805701d60f6c076807d0b8e018a076cd1d1a0e16fc73d91bf1ed503ae7ad80d180c6015c06883f107da03b409f814b02c6060c0bb81bd01e6051407588de81e7003c605867101e63c5a0dec0d107da03b40a58063027e058c02b8673167905de20f865a82c7005429a90bf02ed052e06883e700c64284068813f0296015c03183e702c64324683414b8296018a09fc0ed01a20fb403180570af615f420080c7001e19cc0bb8bbf037a3c7c61c80b109f604fc0338235083f098c1308b78837b3c5c27a821b046905de063853522aa370478f81bd02ee28e20a5c3e7235103b620f80ed0296018c02b842d167a19c43168b5d001d10b60318673083e015c0768b3c8307328c0c140ed80ae03b446f42238c72258a076c05701a20fc420f80630af6052c2be800f0ce6328c1f683db23d63c7c03384f709ea431c2df863700aa098473b8a090446035c0768bb10e0e2834378869d070220f441d8ad1147e173c16c8988883f015c0a585350cb1052e031840102c6052a170c9eb1a26258a0b1caaf02c5052e03180d107ce42840a5422393d227f431c82e08297034402b814b0802107c1f38063085a1274111442d99463174448414b81a20f9c03190a1080214d427f80d107da018c0a5806123d61b9214dc29b12e5052e0338b450295107e2df80628803018c06883e70b7e15ec11180d100ae018c1f890bc85c325e44d189e913fa27c485b8a5284470f3c2e380368437015478541d38bda27ca0c1caaf19f2003a0b1c085085e3aa2068c0d1083d05568108a0b12f1034603185c70c95018e031852b0ae62a7c65f840909fa194c0688bab0016021424684770b5e106c0b181b9022235a2068cf5b00c7) (ReplayFast.packedGroup 6 0xbac6f7825d178a019c325817303a2291201cc36d063e371416382c9012e032406081f504b2019c01c86cf08b61b4201cc36d063e0b240648dc5012e03040fa82c703a2096437c803900fe020c12180818b8a01f203fc14d1d720ecc19e407d810201fc03e800e83eb0db41e9403986da0c7c16480c9058e371404b80c103ea00e43d541f586da39541a0839f029900e61b6831f0592030416381f50b7600e21fac36d058e0b2445d87ab019e0f4e79e8e5485d70db436786d10fa22ab4328816920c607d41fa41a58c722fb20b5c7bd0e61047e15082a30e2232cc874873e823b081c42184730c1a17ba01dc03b146d00f6184824e8077292c53340378dba204c4304013853a1d1c4268b0680230e3c178829d1411003e26082eb0022004c007803d006e047408f869f083211445f583f10dfa00ec7cf411f85d61fcc0098011001e32345b787fb1a12047c74588cb2382015c48986ad02d62e844738bed146a21546f28e0082d705ac7188589023e3a2c08e82eb191a004c008800f16de232c02b89130d5a1fec8e08d851ece39ec68482ef0fe61ecc0d28e931c76081c06f83cb0cba1984378838105ba1e643ce8aa7172e1e520d2c0130022003c19085e105a220220b5c11d05d6323408f8e8b16de39ec68480130022003c3fd8c7d063e38ec5b38d1c823f0bac26080110026003c01e80371b0a047c0b587ed00f21fbc6688f391b8220c41bb416b823e0bac5b78e7b00260044007811d191a1fec6848f670fe62e842c084d9100e38c432e8c7d063e38ec68e829703d211ea08fc4c105d600245b78e7b023a34240098011001e32343fd86a11ece3dbc2c3865f023e2e8426c8e3118fa42a208fc53f0b62424425f811319a104760098011001e047401c8836823b004c008800f05d621d43fd8ba91cf6342417c8297040e0474718811f1f823dba08fc2eb14ea0f4a08ec4c105d6004c008800f006e361408f811d034a05ac06681bb1a3a29d414e8f6f1bda0e3c3cd87b9077d130617580110026003c01b8d8510723d9c26884d5174238c45ac811f0982069474988f71c76006c13e8d09052e244c7b782f90ac61ac41c78b13191e0efa5acc011001e004c17588391ece135471887f305de0c7418f8e3b1a3a342414e829717fa187430d87fb1cf607a410382250eea2b445698b5897fb0bac0088013001e20e47b384d51c620c7471d831f1a3a0a7468482ef006e00f42688ba11d1216dc00d8e7b1226081c70f8f6f11d71bf46464831819606dc08c47ef80f214fc13188a48fdb123c61042eb9a0e20c4008800f00263d9c47584d309b620e471887ed05d634723f6c0130022003c72f913f019a141c29f891309763a2c35683f10e161fea175c2eb1c76341c7b384db1c620044009800f09a620e447588310fe600dc6c2829d0d3a20f44238aa70e4a2ffc3fd87ef0232069441a8e8b1eea28c41c786ad1ede015c3f648358a7e12e23f7c0b301961e0c06a8345068e20d43f7853f00f21b4c1d98a3917fa0cea175cd071ece136c71880110026003c41887f3007a00dc17583191a12347434e883d15a22ffc3fd81e918162f8420c4c0b8c3e16fc81842eb9a0e3d9c26d8e310022004c00788310fe600dc6c28cd3023e0bac0d283810d3a211c3928dcd077d20c60088013001e00dc6c282ef06120c5468e8e31023a3d9c06690428fe720c473d80110026003c30587f290630044009800f181620c43008013001e004401e86a1006e00ec37e84509817003c0088013007a18047b3803709a6106441c860f07e246c25ffc5b920612f9629f8a0e94e7067c53980f097b314f45f243ff87fe2c4a5eacef91885152e22b82cd20c612d42a54bcb8b5a16cc0b7c16f03712aae555869c977f244402b892c976f1ab45db4bbd8ab615545dbc99300ae26125d9c98b1326197c2ab86b10db522064408934974f01842a64b958b7e0fba1a5c4d9128906f61a581bc971328042ab89d496eb261c49f8b2513350a1e4de89c70a1a26ea055c8b701560a1a5b0cced00ae1b525aec51313a12d1e72b899096470d0419d819900591b5659186d513512d166758fe721612d0e623905b05b92cf628989b296770e3c4c24b238daa2f6257dcee71402447436d4adb9b663a5419e4aaf8a7e2b521bdcb13071e0dec4304a9b930e155c4c24a999d720eca546cdeb21621b72538c00b196d29ae35889d0923f18ec48f4a678da219345e1445383d2184431c8d9c8497106420e84710532114c507421f8ba21a2c40f824b043e3db2531ce9b13aa278428489b6949f1bfc51bc6cf0d9a0dbc5e14a0b95a61f0c13682bf05461c241ad872e94130d7469d4a0580aa3d3a393cdc7019a1b2438bcdc10e2b0fb425f4585833e16062c080570b091ba622d854a83f7015c0fd46e589a6195236ac495092626ea354c80f235619be268865594a227222bec01701ed15ce36684550b6913de23a84810b650486067831f1e2a048223dc2f9040e299c5b24425892a275a1d7c6ff0d9e1b341a4c5431b810c0626c894a842b0b2472780cf04c2019a02ec35d052e01741dc417d86ba0e3c6f4824f10b21e443cd8725056e384c6f6413f8f36093a044c9f9011214d427e83af09fe015c382853500ae3d6c6638bab089644940b28085010e3ce45358e02814705fc0be82d8811327dc04480a313f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c2655ce6f07421bf437986f10af215dc7414027804e006a3c7c01b196e362c1f68f3885230c14655878f052136661c08a8f0a953636600836f14962f143664c018da2152460043ff8d620ffa6c5c1a30a6a331c0658ed09b0b0a740f48747218933a614e81e919d12e3e1ae829d171d35d618e8ba88cf73c5c25b84b91f260fb433d4bbd819a37425b5c4d90129129e1c784a6955b448449a830712cd104e1c7897c859f261c5de89828347068c167852f225d068e167801b00ae068c2098aad0dfe298458580f2955b104c167801b00ae068c47b8fdc88270b3c7d6801b06ef1bfc5b742cf859e32da162c17104be0b141bb42cf882614d416784b7198e032c55689e707b6361437f89dd00ae27ec26089c30ab635d441f89ef10c2180c5d285cf0c6e2daa6bac2cf198e33060618d8c859f0b3c29a9196898335d402b8fbb201a130401c8097096e331c1ed8f930166050455689770d2a279c4af81e90c22174c1828cc0955b0fcc5568f3a9b0b002404b4d759aea30cc37c8b6f1b0930ce61989f89b0b35d480c8d7513de337c37c80af131a00e44bb89e712be35f614b82070c160bc434a81e914d2089432e87730de228fc1c084ec8ca33cdc5e286511c7d02be1d088910de212048e9867d1e0e0a146ca834306e202bc0a64d7594d627ea67ac5eb129a25f467a838f006d05f614e830502f935be14e838f1ea935b6518845310a51f463e884ee82df13dc23a816e9ad71edc6a14095812a252a6abc64106be376a1e3cd55078e24ca6aac307062225326a8c93d1a9f137c4d54d3b8ce219cc0074d358ef61a62610c383184134b62528fac9a4b273c24a89b09a43273424a89ae9a3b255c24a89529a37260c24d89849a13272424d89d69a0f337c3e14cfb93561ad467b4c7392fa27b44d38c7312c933e64df899712da31d44aa4cf7935e26544a98c7512d533c624d89d099db0e244cc40b1816201f2675c6f103421bba672c169067933864d3829f12f9337e4d086b513a1109621289b899a726344ee880b13a1330e4e08563139d22566a889cc8bb32ec43ac40ed9762176444a84ed01d922564b38989112a253a651c4611a491ba636886e90d9d2e561ba8b94992f38f41b18055075d314e4b68c530ab6015c4be4c9398e2256263dc6cd19261b3a0fcc5bd03f131de28384ee988f311c1b98375155a317262dc03f0829311e37d8c468193032462d4c5d9786229262dc3190591311e36786d10ca22f0a3d7c5770f5d310e18f8e5a98731be437986f123a6282e24085808f5f15e40074445860a07a43038ad115a62c542e987af057611141ef86950d2e282a61ac6ff18f930b637f86cc984f35d435e4c238c06198487286888bb7172c2ed896508ce18445cf416b8f72214c764890702d5178604285e087bb1c341ee873098430a946df8c46983b06840074c1b95822b84607477786ba1dda160ce4d058212e4608c4570975297e1ce8a5e981f0a5c3088224981b02148144c0b9296346c4f1421f8c0645ec31e821e97ff38f41a4836297fb0d0419d819907652e8632f8e24972b2f443674b799986272a5acc3a50746003a591c0c500f92bee14e8f0094af17dc52b807c95ef2bec4f94a6793ea264c4b28bb9134d291e18d8e530106067410e8d88847f08fc1a04a098a1a35d45f64541819e150425c4455978616b471e86cd08aa195a248c4910b3e1052489c6bd1401239e4f689d90aae2732465ce33113504ee09d8502917726d428989d2887f10fc5cf48a9933e262c5928942907327f43f589fe906f27643088958906327343088956902727ac30889629013183c4d7416f82de16b23fdc0cd10691fce24a8eb48fdb3c5c72f47d18f5221323d9c6db04f61b7a325c00f0aee3a42315c1e90a7e20d425b80b307b635f22a2ca37155a15141b886d08c4f264c71289828bcf158c5ca45a98c3a21d41f88c8d1c8a10742d48a0e880f1bc44ff43d38d0a0f021e7c3a9001d0d8e368854518010bae67b895683eb229431a85430b8a10ca03fcf770de21204379403986da0bac37f86f900fe00540fa85eb080e0f4c01c80c70592291418d8e450d3e019425d836302860f3c2f0c0870765152e32f86e283eb07d47ae89c088a30c6c16441f583ea101e01c807f06da031c5bc81f7178a12e201cc0391fd60baa0fac2eb0dfe1be4167807f00720db40fa83d287eb0c044f142cf80fe005c00a82eb0df2068c2608a5715ee0b3c3158cc887a701fc00a836d157a02b45f48a4483eb3eb400b8015018e2de41648a450636019413082590c4e2c8c0a183b3010e10cc31a80d38696277203fc2eb00fe1bfc01c8fac80ff01fc57c80d3155a033c45485e7097d034e069807f15f20db40fa83d300ce195c0678ee487a70bac01c845908aa32dc0218fd907e908560678a3883eb034c03f8af906da0d040e8c4b70972116433d40d380fe2be417586f90dfe00e41b6806500c2097410a8e55068207d4021831b0d3e051c65b83b3010e101c1e7407f85d61be437f803906da13046f780d3178a15242a38259046e010c163854b00fa0c6c03f808507ae291a069c64b03a2096403e80d30b761142069c07d01a616ec52242eb86da1b4417583d300ae130629a81a285d70db436786d108b60bac00a84511802019c6d580ad1e1911460308cde87a70db436786d108b6) (ReplayFast.packedGroup 6 0x69454b820705f2214c5718b49007e06422d8cc01140a38f2255c9a7133e47944d284ab1332265c4cf865f0b620d240d185c7179e1bfc4cd8535094a26744438905119232dc66389511c6a0f9c591829712d240b40618ed10f8a24dc1a287b910dd16c62a7899e8957269c4cf91e5134a16c44cd85570d62139432f899d0c06221c48288c90956218442f886316b61efc5cb8ccf12a2463c14b90f10c7a1a3c4cb84870b2a126c32784eb09de10843eb8053024e1c6a324c6a3133517fe26c89968b63267c32f834919a2267c61a854e869346f41a4899f132a16c44bf91e5134a30d481145b1933e0d244d382d118fd0d2600d8999132a0d244d2851304b6267c4ce8905119216c453a899b0d4a3a948e1860300b2214c42a885907be2d6c5cb872512a2463c71b82970cc619844bf82f9040e2c6c268873d0be116c600d8999132a0d244d2851304b6267448288c905de16c44cd86fd0d42180475291c308da254402c89a1052e214c42c896907c20f7c6e88ba50f361c9413e831b070217444bf8df71c560aa400e45b1869226544ce85b108da25a22d8c31f1dc50d264ce89950036266424a8c6b0df207ac4d08e1306c625fc1a289511b0a25a41a48e3c8a530c1414e838f09da2adc3ce44e38c1635f467444ab989a155c6ec446d934a096c6b689508877445451743ad83c612ac13641eb84b607ac70f8cde84b72694185805711e507ae0f589a70df6384c365897f12d216fc294899f0cba16e44ce8a6912a107ae626852f03d630b412d89a283d707ac70989a7189a0eb44d186ff186a2f3c8de43ad83d6384c4d3825b862a43f20f5ca3902a219244ce863712fe096c4d1860f05fa0eb437d84e303d50eb6510883d15a2173c4238725107628fc5478843172e2cc44bf8695120a23244d38b45062a10ec7508d5f132a062436c871307c22cd476341eb8c6e19244ce825b1346183c4bf82fd144220f456885cf107628fc4218473172e2cc451c8151120a232436589691bce07ac1d689a71c0e267c4cb8c231c323b1c21e8dad0cba14a21d6c31508d9096e51c864d178619244ce86370dfe0d8c365834502da25a41d68dd1168a096a1d6c3ad0a521bb42d8452980ae23cc4d281f50c6e192437884e38702015c47989a5133a0d8c1a286cb12d2096e6ea895083eb0d8c02b8c5d04b63dec0fa446d8d6643f218ac6b30dae40346268e1b0d2a11b44cd83150b7214d43698345133a183c66390a50a5210ac18484e28a5302cc85287830856138e8aa8968862b18dc2dc8a39133a461c3078937062a288441e8ad10b9e0f6c65b446d989a386c35986d7201a14d42c4869b09c6331c49b80cb14723ea221dc6d7201a0b442df8c28882f1cec3f8852884df11b4137873a82b3015c4ce8603052e056420b89690876269475288f30bfe2f5c4128345174a2b2c560892703b62c9c4d1443b92d20a5c301888711921bec37c899b1346249c1898f951086211c0ff8205172e1c948c7868f0c7a11241c08e3905c9105e14b899d0c0617ac1828eb11ab63a944d286f91346187c493883d10862b445cb877908e6174c347822d082e17b20acc05713321b5c168899d110e241446486610cc638dc4d18927108a211c38e872508760d140ac835b06ba379c48f89a50c6e1a0c39d86fb0da6266c283855922b9056633086631c6e268c4ce892710862e5c41e8aa700ae180c44381590b121bec4d28ea511e61e520acc9691192241416886d71346249c423872508760d14422871d107a2a9c189865d052e015c4cc888713361c1c0d28e3b166218dc31d863d0d061b4c1b3850702b237dc6fd859c9c77232448282d10dae249c423872508760d140ed82c71c730c648ab443b86260a5c7c783c102fe10ea71bc9a100ae17ac4ce86f9134a23cc6b691b512d138d68da81a29c5f19ac7174a4d9f1a2b145264a3d8c7a07ac51e4bcd87262f32718c6671c5f0e4436e4e2d861228845548a309c3f015c8064e15854602dc15d44ab8d261a5c2554e138df6382e1d48e8f0f5e1bca1eec5d10b9e078c1ee4e058c7a18ec3428b1b1bee2932701c611052e2c6c6fb84490e76247c5cf4e0189720fac0614dfd8df21bc210fce4b23c10146028821e827f0bc409f40af80ae02ba201c29d080535be1788d6e80bb0c1402e4233833608ca69bc2a51a6d1dde183877690072dbc50144358286200a0a6c60322f5031e301843480fb031c03e413d827a01f20a1c14300f9030e061807c8183030403e4149829201f2056c0ad00f9027604e807c802f005c0a64015802a0532078c01501e103de00a80f69bc30c446f04df392ae144c4a9416f8df605bc6fa4def9262350449b41c9810e020c2c081c89bcb26dc35689aa95ef2e2457b4ddd92de040c4cc4dd98db630bc82047e38fc62802209c41312cd34a658b89e08c9734a449943a99d1e0ea43254d77870635da24cc49913052f5614b8bd48933271c4e08499132d374e37e8dd1074a0e8c3254dd18dfa1bcc37886730f5d37362b18f349b7f123420e4db992c6254c76989569b6b182c5cf4db18e063232062c07d018a12e2612c70316dd17ce23185f286170c2c61289a481030524040443989e610e42104dab85d2075c7294da58242019a6d1c0cd1da92e3e17c8b8e827f04fc7174a7d954a29f443082a705521e6c5ad82dd2366)) (q (ReplayFast.packedGroup 6 0x11cc3dc85f107ee325c4e38949052e37845a484d503b626dc08483b7068a102c47784f90599102e2cf840b096d15f637e86a505de09f402b8957126225543f8822389362cb20fac9c3128a27e426a8cd1136506de0a281b70702374488541b78d6e12648e3834d10a621643cd872507720a5c4a78b2b1261027637e87771016163c42281450dae088c04e84c101e614fc5b080f7a3161a6204ec6fd0d4a1ddc1118dfd19d60c842c7838105de45e4300880b108a051433e80570dae0d8c0fa83450c6e28e402a8151036e05c42da840b082212fc08c8b6119f6035c2be80f7013a1b2c3cb89cf12ea262c3f88ce88f2f015c424896f12ce1fc436c46cb929a253c47c88bd05b21e5c44c4223a2f21bf435282ef0c021ddc405858f108a051433e8057126e374437787af0d96266c4b1895712aa088c479849b1161266e37e8845028a015c4cd8a0511e635b2502cbdb13e5266e37e8845028a015c31c89d513e6271c4c887f109361b62365c97b129a18e43654937a2f21bf435282ef0c0221140a2867d1ffa257c4bb81e90ba2203454e8a7913f11dde40586fd0cfa015c14c8777098245e430089c311933ff44bb8cf111631d1c402884d0ba228c4778480b8dfa21144058bb0908b1bc437783a30f5d202e37e82990e263de40a247779ef633ac8d6800e8cfb1bf433e829913cd1c4e37e83a119562244378831d0af21ebc2bb82850e251cf629f86fd1a9a33443528aaf02273ce425f81130ae519f639e89e7028a16fc4c489e50cfa25cc3bb82f100ae27343f886d912b51fc626086b51ba607aa3bbc057139a126c4df467d8cfa1cf66e989e68cfb19f44f586fd12b62b644c4827d1282051473387b90f362c944df467d84fa334438789ae88ab00e437e8ad900fe0ebc3d786ef08aa0ddc326867c8e37144c5584713987e3c1a36cc20718411b2e1d38bd512cd1a8e2e589690d6e1a347de8dd312ed1a362df89768cd32cd4324cb8d1c4918c62f882790bd918ae1c990768bff0c646e2408b81161b022fbc833116117a628c8bf888fb13bc24d89c288ef11f423b84fc8a5314a44a245a5938613644ee452989b6270a254c0e10289065e2548197002912a68718197002d11b657986690b490ad64b48145134625fc5d890da807b0e3c01e424f8ad20e4c36f417d95a22a9c3e18ac1056a1afa0a2c46d09522694127825b0a523a9435e88530f2205140be897f1aea24dc30d8995150625a48168776895305141bb84a88b1f1bf45b745298b6e051228ec6ff17fd05f60be861b028905f623689951d0a05f4584896882fb05f44d28beb095311b4635417d88da26544a8817d204511b60a285b712a2267423689690a3a12a40a2861b17d61922254c1451aea12a228ec9a504b635b2254c95108da25a4127897f0952269412d8b8f020a34344ce44a9828a2dbc4a886ff0df2266c4d38b45052e16dc4ce84a90c22121c3328b9915e112a64bf838f12a20a5c236896905e62ec44438905119226748168d6f068a0d646c58999189a202c2ab886310ce2d8c5cb87250406380a0bec1eb049e0514443890511922e3c0be899d134e1bf4530446d828a23dc25486490a7e11b2254c4a905de19244d285a90a39147e77784be8a3b254414b81eb0b1224dc127899d1d4a18448e1885310aa21645d28b970e4a463c5cf81ad08ce347c127843d146912ae1c681a9077d12a65d48144882f0c6c1728a7b033a3b621a4c19d01e1093e1a4824f12460512127c951095225a4255824f132a334420b44a9882e26940a2896903d635b425444ab882e0d240a281eb11f630d44a88617134a35b44ce4349882e093c4ca8887120a23244bf84ab0dfe1bf44d289a7168a14744b48011016635a44cc899706922a9228ec145049e265420b895109561bf44d386ff134a07ac2c48507110e24144cb85a9133a2c444d08c2b0bce154c4cc85f71ad213e62e3807c89572dbc0a24417828a266c25589a70a3e105c28e89a50a1613e228fc1450a3e143c4d284f9933216fc0d144ab828a266c02b89990a1a269424bc6f916dd105e36b899b028a186c35087030d4605145d482ef0dae23dc18e895112d22ec44bf8b45052e125c20b84870cca2bc44318b970d1e1844254c5b71339105e127899512a20a5c35b8887120a232420b83bf0772163c1a283591b161cc46268a2904062d8a20bc7b90f6a1e6c5478ded1016080c20b449796361ee43cd8e19132d093e6348145049e23dc742446d8dfe38f44d0424f828a186c4cd8beb134a265c0f58497049d0ea62b58abe849f144c4cc8057134e25a44438905119225fc5a28bb105e2004412784a90eb10d267108950828b18c40a24299875237420fcc3f10d1a0a642f4806503f1064632f860b0a5105662dd807c828b0d2425581451336056466886fd133a11b40c88ad912d106464cf895112fe081c4ce8349095605144cd815919a2269453a82ef03d6221c75289a107963744330838116861e643ce8aa7172e367c6da4159869212ac0a2899b14ea0bbc37e81eb133e26744a8860704fa31f44b48bb1205a25fc0ac862b1349056687c8b8f152a141c6bf4145933e26744a88607069217fc49b81590d4a31f458582ef134225fc4b4902d09f211b43ba8c0115a605120acc5ff126e267c4ce89510c0e12ac02b899906921be40ac89a512fe) (q (ReplayFast.packedGroup 6 0x25c31f852113a232bc762416b86220a5c3dc816b095628a205dc97709c627e43b084c10176257a05ac95f09c627e43b080b512ee130405dcd6d09ed02d605a876109c627e4260895f0b6e17042e189e700fa184452c8058816b0fdc3b08add13ba1a9c17784a5128a138c4fc86650cce130405a831b131a20cc4af829704621edc3da8aa7151e0fbc2a980bb08fe095c2bbc35f0c822fc223fc3610aed095e49088a308fe1fd205dc63f0a2e2fc44e880bb177508c676481ad09563e8c28b89d103cb20746b440b58a0e0fdc56e89dd0d4e0bbc4a284e313f2248445188e50cca199c4bb835d0af2214c42c87910e4a02d42be858f13a2145c2cf85191f4622d403a8a291d921e141c4895f1e120794002823104ad167e1c981a91ee9163e7ad91951ad115f6342863f0c820f4c0d681a91f4515e627189f906ba1d8426085778b6e4052271c3f717d6277456e81a30ec20fdc5f589dd0cca199c353831d063e257c4bb84e309ef16dc4f341138dfe1a9429f8aaf1a9a044c66844e3860a07a42c482971242228c4728cd3131a20cc43188671ade2e5c39283591c050fde1fb861b0ec10fde30d89ef13f6015432e83f70df233ac40385810a8637f41c08f77007225dc4c6829d05e2138c276895e89c70fdc32e89fb1bfa150c02a86f919d6201c2c08f77007225dc0d18381131a0bc44e189d10936248445188e513ba198c22f879b0f7213dc4af8e0509c515ce1a3897682332924061811885eb126c17a829d1659150e4fd83f70df231f402a8aea89ef18744f3449180aa27ea23fc24f1f45048618f8121177911567e789f487ef18747fe861b13f21d8430089fb13ce27bc4af805700aa27444ee81a510a621645d287250ba22c540ed897707ee2c9c1a2895f052e21bc4a28da322550fde30d89ef12be18744f3805713a206944298855172e2d6c571805518621304300805907b6263410385f107ee0be46da82970456121462d44159fc61a9a208c81d223510162e28404881744744f944058b8e295c0a48a5f0a06372c0079005166d0f9637f803a878f257414b8c3517d61bfc7ef861d12ea0f1c4f281e913de0d8c01d8345028a437c43643af875e3ae427f850308f2003a1d7c14714b50eae5f98ada83ef0b2c0fb8ab505910cc605f800306610b0e2b085650e7d07e61f8861d083a106423881f885331ac433285670fc902ee04b8d690a563d6c54f85c3017602b213ecbc506e62f140fb82cd02b316f40ac421b807625da0dbc6b101db25d44a686d70c1603b20dac607040e43c453e419586ba26cc4e88b5d032a3f3c4fd8caf0fd5065635b8c3313662d744af830506ba2744711860b155627dc6b689e7109a125402a8d7b1ce6263414e8746832704a46b6895c82df28044f68d6d12c9059608489fa822f2cf44e84109931a20cc3b08fa510c22d6c4f78fb112bd03de0b2819681e73b9c1bd40ed92ea33d44b3405591d6015204ec66321f5015604e80ed0f5e19cc079897701ee051437e86a505de45e4300809d01da1ebc33986770aee15e432e867d04fa2b6472281b70d9633441d78b95037201543688bc3022e394410d40559b8201542b940f78dfa1a9404e80ed0f5e0a1433b86ed0aee15e402b80f7021209f4722833b068639341b58f69002e123c2da8117880a1242084c09d01da1ebc0798ebc81ef0ca4079809d01da1ebc14286ed0cfa1cf407b86a312f503de37e917904fa0cec1b4836b1dde102c0ca40f38dfa1a9417791790c02027407687af0ce619dc32e867d00ae045c0f480f70d2e1b545be881101e61c4c08489c281e7015c07b86d505621bf48bc8601013a03b43d78673098219f40a2858f0a7e03ca07bc09d01da1ebc33989c3022e0ac437e86a505de45e4300809d01da1ebc3398677098219f402b816f028a0a7c2be80f30a7e03dc63e81e905621d1c67b878d16d2251207bc29f01ed05be08b86fd22f2180404e80ed0f5e19cc260867d0e2605bc31b8a371ff905be674898c822f027407687af0ce6257a084cd1b09362d944e740ed813a167c1458381021219f437e80570dae45e43528b6f05de0b0c22a8117028a05bc14c836307560c841a28193036a16cc29f841116c2046405980ed0d6a273c4c289571afa25ba076cbb10f861d1c3cc878d01d905be37e8e8d23a63ddc63e816e822f167c04e828b0586115437e8b6f0d4a374c1d083a50e7a3a341908a6f091a13dc2d681170a862d3c20a42c3a2f2180437e8b6f0d4a167c04e865d0cfa0b0c6e983a107ca0e94260848d09ee11fc2d68bcb022e141c585841507b601647e342c38dfa1a9417791790c022dbc04e859f0516197433e8057028a1a6414c83ab032616cc24286cb11e606dc58590f905851b2e4c889f32266258a34cc14509823a342c78ad91eed167e37e86f28213027437e8109076e1bca2c7c9c30afb3de446443b78516420a084c09d0dfa021424684f71796043c352409d813a1bf435282ef22f22b6413e88450cfa186c0db81091ba207d2084c6fd108a027456c91790d4a186c13e867d05de06dc0848991192e2632084c6fd108a027456c91790d4a186c13e867d05de06dc0a28057054a04244e789c1115227cc24d8799192e341a084c6fd108a05141528ad922f21804352861b04fa0bbc0db86ef070239140fa857d040e38ac3ce879b0ef2) (ReplayFast.packedGroup 6 0xe241de87b5151e16b405982b9060a23e22d9c92d177e01546a589148b5b24345728aa5122a35a4488459f95a60d4c14f859f0166385a2cfc58f19b224222c7caa7173a144c0818bbe8afb1464555457987ce2ce425d45778b8a01f22b9c057001a07ea23fc05708fe15a602b800c89ef13dc4be447f88fe27fa27bc00d12ca0c344ff44e3801a3212255c00d13fd124683c8c8488ff1a6c02b847f137214ac642447f80ae3c0a234c3fd08d211ac27544558ed207ba1fbd1990d99060e399872d030504ee0ba8171027610c405843ef8a56417a117c0c30975074e12f817100cd06160a4850323120eba093c12701ba1aa409387031005049e093800d030a16fc05a4185824e037447b861b15061624180800d1e46061411781d31212222c4a989a9162226ba117c6db045e1b720e9c85f10c62a9c5cb870f0c722f4c6dc4185801a3c8c60c8301012e05145a28a8d10be219c5538725238e0d342fd41278b120c0406e800d0036203c1fb81850db6218442f886316b62a9c3df8b9707de22ac476892912c627ac4ea89f31026074c14b8b35084a1a3c31d863d08c6122c3ec87db0e761cc428a812719ad0fbe48387bd07de24644e689e512b6226c84d8d210a26182c6ab868f194613aa0c2c80f0816197c6928f9912ba273c48e88e113ca18e40c283ee884b43c4335839112050fde06e800d00360fd632a88951986158c09489d487df04a431c8f9907d10616613884d0f5213bc31c83e9109a2a3c36d86df0f6619940c28a290faa28d421b83df08410f1e8d588e70aae2e2409489ce86033b9c04b830a85eb38944e142679a8a0ee2117cdcd167503762dc80dd207507de5c8895481bb05bc2dc80dc82df326c30e8bea818b02d40a286b314222a32006d14f03ee27b413389f512ca08bc4be81e913f605bc062880d1a260f6c0068145058312dc08ccbc506de0462006c22f001a038208cc2390b8a0d042e380ad097503164b289ed045e25f413389f503ee27ec0b78297060a181c0f4800d13c61dec54e8725181e08b44568207007e05144c98d8d0b8a03145e286c904723d441a08381073e171c87183990232252a062c0c5068a3ce415f83ed1e6503162e28ed10b8e031212bc257034908be117800d11ee302a117c9650582264c17c89f5040e003411782f51a120c0401c814518c63082180c31f20010bd618f801b0fda03345828dc48583003418d9001001a272418d89e30d4a07dc393830084af2bd4429422f939200341fa41f7801a327a092c0cd03ed042606184b8801b099c4fa914f001a1bfc0b789fb12fa0424773801b1ad23d6c1f384f8821300348a789ed0dfe280431c826713ea25943038589115e042450e8ad110aa208c2ed87948213099c4fa914f001a1bfc0b7897d11e222bc49689650b1227b450081090c72181c5608d270b9e076c1ed81250d7e0d14163869f1c8a36fc04d8418824b259414b8a010c7227ec4fa8607125a22bc478885510b22e5c3928b350d22176c331843d09161f643ed873b0e6205e40a881a706c20f041de82ef06220be41c082cb1296264c6c485c7019a030410e801b002e297a084c2970c72181c0a2830b069a1c7c72e91cf10a621544268661174a2e5c3d18ac11a4e173c34881df087a122c3ec87db0efa1cec398822f070e0494197400da29e04244be89fb192e099c500896513ea2b644c9820713da0be460d81db146627ec58586a51296095c00d89b905f20a5c50086390c0e24b44788ee713ae1094289891300b23ad4429885907c20f7c1548ba50e4a06b400642578b8a06c62e382c100fa0b32084c9fb229e099c4fa82b102de00241f281450362095c08441b184ce27d48a7816f13f60f9400482b1186a33440d8416f92ca0c144f68a0102de18e41ae86951091099e2df89fa84af01544fd897d04ce16e412b426780aa318c77381eb0dfe363212bc05513da25944fd816f0dfe36340a28d0918e908c6350861d0c36051402a82ef02120f1c32f8231071237ac0818867129a1c946564231868a0d8c2b9410998c604240d8c42518e505ae324868e8013002400d416586760e7c1ce800e8213040c07640dd82d6129406e81b113f602ec73984c102ca23dc0844165898205920d8c9d50036025c47b903882d727e46d889fb017639cc26089b30b5204264c6883312ee10a44af40dd93f602ec73984c113f2144c4198a6d06ba25dc621810881b3010c0fc40d381ba036451540bb816a12444e1895f01a605ac05d84c10b6e23dc4f38d6d12ed05ae1fb89f916a605aa0cac9bd130e272c4b882f5127d05ae05a89fa817702d422a80bb07ee2d4c4fc40bb93de02d422a805513ba015c61883f7098205ac4bb80bb128a0654353831d12be26346b681051a1a279a0cac0b508aa015c0b5819512ed05ae1fb816b161225120b5c0b508aa01542d240db98622c1a05dc977160e0c1c42b88590e3a1c9432e835d03623dd41e083810d0e1bdc2a9859c816b130427189f9016a257c06d8d6d0176279a06dc3f7161225da05dc5b70ec102d64af83f701762a0c4a28311016a26cc27189f91242228c47286650cce13044c6883302d61e6c11887b70f6a2a9c54789070f7a0fbc06d85771f45036e2b480db13a232241334231931a199c33284e313f2251405a89b310660c4414b84ab1cce06b476481451f46)))) (q (q (ReplayFast.packedGroup 6 0x1804019802f1f2e22f2115c601006600d411585f108e6210c81b422b8c0200cc01a822b11ba17c42398843124e22f2115c4d3119a136c45c83f1143508062de85bb045d07761538c9483a30f14628413989a226aa083cb791355024e47986b513a9024635685ed139d023e6298970811b020c042816517f901b63e083e880d7272c26c89ba80d3271c26c89e080c718e44ec4045808a23e2024c2f10805011e12e81d0808b018c4928313011a01a4035804700da011402481dd1976018c492860d0cbe35844128acb144502360838929011a23f41398306811b0ac40318925020e24a4034806b008e01b4022804903ba32ec3068091011a023c0498313144604e44218847172e1de43928b9f045647541df86390402081c1a681f107361eb43b14107925a01a4035804700da011402481dd1976018c492860d0126094c37d8241188e3e041898927020e210c1a28b97175a1b3a120c8fd0d6e0902129c91500c63402120c063124a0c4c034806b008e01b4022804903ba32ec3068091011e024c7898843108e04e45cb87790e4a07a45cf825323aa0efc1a3864707361ec440d406385e624a41a8892d0df2015c5df8331122a01a4035804700da011402481dd1976182c048808f0126018c32e80bb1bfa201c2a98353121214243ff86370d9e31ec0328a650c6a0ccc120435385e624a41a8892d00c619746fe838101761be4048806d00d601a40248045008e32346c685b118021a947c0890511fa0d14177829f22b5018e179892906a224b437c806900d6011c03680450092077465d860b1ac220945718b5b191a2d944808c7d11ea2b646aa806286a30cc448a806900d6011c03680450092077465d82f31252182c36b865f1ac2208454783511232037469785b9122213042ab883e86a301a4035804700da011402481dd19760bcc494865f0c1635844108a8f104a2d6c57185cb15d22d940ff890106a223f4182806286a300e46c4890507021acc36e4331921a015449682f312521bfc0ee8009122201a4035804700da01140248cbb0cbe182c048809302d50bce034806b008e01b4022804903ba32ec35b860b05e623f4486833100aa24b409381290b522462198c6b700d201ac023806d008a012465d8915066224445df8057025236c448c43318122023c049850d0aaa1ffc31c8307924216e448c42f384e62464034806b008e01b4022804903ba32ec30582f310561c9443a82ef06ba4752179c09101261a3c15ec5b9017509ce034806b008e01b4022804903ba32ec3058091012607a431c8ac11b421a42129c06900d6011c03680450092077465d8091011a0bcc27d41dd80da01ac0348049008a011c2df8fa282af0c346c341398d3a2a1c67341178dfe0d8a083ca2115924752053c07d097102860338eef159d000e4dc800d20d100062c787a515a62a9c3578353053e3994360812f088e000425280030a32028442d82bd00421c6439b874b0f0a041c19840a180061e9455383530d5e04bc3608e65088e163c28c80230e6e1e1413984e918dd000e00084a5154e1abc1a980a10d823994223812f0b1e2b4c15885b303ba008c001830d01c20d442c487f4800716cc0ee8aa71cca18e435783530d8204bc3d2815680032a9c08b8003014226d435788ff13fe04e41a986c115a60a7c00080a722960af2001c139154e028473286390d5e04bc1a986c10f4a077400189b90002055e0538157215e09cc0e288790f01029e0118aa71cca18e435783530d82111c097858f0f4a0a7c38c87370eae1da43c287c303de09cc0538306800707740118aa71cca18e435783530d82111c097858f0f4a2b4c14f88ff0a5a1cdc3a8877d0ed209cc12982b9061a07bc0018307838a4352129caa70d5e0d4c360829f229507761a98ad30562313c42d4139954e1abc1a981170d823994223812f0b1e1e94569829f09ca388c28c88bb1116233438c87370e661d2c3c2813910b60af4187833082732a9c35783530d821e9414f84e68143163c3d28ad3154e1abc1a9829f1cca1b0422385b3061229fc53c82b906a2094c38c87370eae1d2c3c2830704e602841c381391c4607742ed89a8870f01bc1c38d0522810c1e55386af06a61b0456983070b660c241a8858f053e29fc732844714f2094c2c484a50fea1cdc3c287a504e613a43e142738d5e0d4c14f832d215e09cc68245db89b616ce55381171a0639922d6c4d31375167e31c89ae8ad323a44538a2a860f0c1c02b8aa70d5e0d4c3608c130ad215ce2dc89d08ad3015c08b8aa70d5e0d4c3608c450562313c1a98329154e2a2444b88d90d5e1b0428c8e65088e163c3d28ad3053e29e4129873309cf1f0c2748cbd038a42ba183caa71809045e2738117154e399418380550c7227646a589cc89cf02fc006445588f218d2183c0bf0ad1045e5698aa70d5e0d4c14f83070d4e0bbc36082b90a0e02cc2db85b90972006c08b4307817e2a9c1a98617001a15cc02a86af0d8209262dc8c30817f2a9c6f487a507122bf40ab8c15088e450414f82490b1e2b4c357835308aa008405087370e661cbc3b487850e921d4451884e710b60c1c8a580be89cf07140f78de902ae0e246a08d050f6a01bc3338a8f0272139c370445585720af41828023038a1cdc51884548b1f2b4c55386af06a60a7c04780910b1e24242cf89250b66) (q (ReplayFast.packedGroup 6 0x83a137c26f05b5106649e8555127d0f3e3cd8d3687630ec433883ce80fb01f45238ed881370fc420c841d08e2026a3c0c31f02491dde18f86a707da103c6d247698cba197c6fe800c8763430c1d847618e4e2c2a3a8c05518721be439f8e8d19d51d2e32f86688e9301945d347458d8e437451c427f84fe45ca39fc581001e4144379473d828a0e2469c8dee8e77184446143cf874e0f3a39ac0bb13ed10d621a800e8af736044a042af82c212ba0a3c57b055e00647c38147055e0f64282457b8b8a0aba21ac39f0ea50fbe5038b80872b305c35e413b828e020c6d9833d0ea604ec1bf42af828e0e5427f853507de3a9c6d980570af6067421a85c7016216fc06182ae872b15ec0d0819f220e0e54698457b810a15ec0d09107028e228221ac7350b7610d21cac147067a36cc21583950276019a21ac5bd0b7210d239bc5b91f251cd60d080850b7216ec2bd446f8ae213f423785ae85bb0ba417381ff05b91cce3318d1882571f4c3e7814d03c6014c09584028e630524281472f8632451c729472d93be27147dc855500ae274a38cc00d1892412c43086d50eb11c4e45489c085bb0e0416e471186c60b6a2b4c34905b506de0db896e85ff27944ad819112e50b7684985ee83bb037c17f82dc804f009c0ee4045808a15a20c1c045030500f6013804500790b0e01380450585034e013804501a51c3e01380451c1106d602281b4813b009c022809c87bb011401383dc84df0114013826e8e1b01140138e028e1301140138a4c827f009c022813e80a3011402841bd808a06f237ec045123d1bb6022802719f9111601380450889047e0228027023d19b602280270cd91b8601380451b9d0046013804500211b2e013804514191aa60228f6c8893009c22446a3804e320210fc045043d1a660228f8a8d270114516467d808a009c3e24623804e01143114649804e011445a4647804e41aa293c0450a4d17ee0228027113117d6013804522c5176e02280270e8916ce0138045167d04b601380450259169e0228a84872f011401383968b1f01140138ec686cf01141b3452d804e32f200ec027008a0072288c027008a1442284c0451b8513ee0228aee89d3011458844e7808a009c64144af808a1fd220fc0271a8d03a6013804501d1001e01380068807009c386439b804e01146534387804e1c421b1c0270e110d4e013804514510d4601380450e7d0d2602280270e750cc601380450e6901d6013804500e90c1e022871880a7011402942f3808a1cca16fc0450e610b6e022872e8567011465942afa3562dac32a42158a6a455410a8cc684e72574094895a84b712042c34253804e0aba120c2e906920b92115c5a7134508a67f682e48127024c12d4049840608344ae40358d36361c7da40319e92134c01840339e5e134c34e80318c2a254a017c6ab176d009e01888e9117a009c46282fd119e2a1c45e803111d2009c46282fd006600bc30a8b48804f00c44748027062622f2013c0491172009c47085b7117a00d401888e9006600bc46e8d870c26210c3bc8d63045223040ed8da28093234401884db11d100d64668031083e23a2018c049161e23440188035045623c402b88d50936094c267422b804e23845d482ef045623640248b0f147e186c4688033006200d42ad84cf09b21a5c45c82db11f62312115c049147e009c470861b006600c402a8beb11e223b43558ba905de08ac46e88bd1ada23045418b4d118908ae01385b711c1012642688d1004e23840198031006a08ac462804911b2136445c88f711820a7417882db0f3e1e6c3c3886116de0904478855b16321a4c267424180ae1be446a88ed0a1a307a024c22b118a1dcc01388e10c3600cc017858900aa2fac47888ed0092230447b8c19117a049c5a485a90c222372024c045071e1aac468878d0f6a2134018886906f637a460a829d05e20d74024856302b601ec22382b9095e1fd2115c84d004e238430d824104e601545f588f1150623b446080dd04563052139c241119a234426888d88483009c470861b11a223ec54188b91182090426c88d88483009c47088bd109a01541bb88f111da1aac6b68de91a162372013c8d1004e182c45e4027804e235424d8033006200d412088e904a6133c3f384730be1094e2b18555001a015446c4241804e235424d8031006a107c46684d709b6236445c8e4b1022205c2398ad10f0e210c267856311e2080446e82411e320f6c12988ed0d5a2a9c34e82ef0d7e1f0c1a282b31b8a2302129c53f096d090631b822b1e8e23b2115c63911b908061f88200804f009c474822b09ae2362115c02711d235c4295802711d200cc01a8cbf11ba18142f884731086136c45c8e5f1182055c45e402780ae23c42f5801b004e14ac00488ed02523522004c6ff0011009e02b88f1004e1f9c2398033006a197c2fa402780ae23c446c855b004e00c401a84cf0d261a5c26c88b911f62314478803300622c4c1c782de804f00d4019860104e623742f888170f0e0904460822b11d200c401388d900aa23c409488ed0a3a068c1294027806a00cc30082730be211cc43188170f0e0904460822b11d217ac01882f3099e13642aa88b911aa0c7c01342f38d26126c46a8057172623c2139c22b0c3a23a2120c601006600d42f888190ef60902129c8d50936158c267424191ba) (ReplayFast.packedGroup 6 0xc342e58035107a046450182bd0166331c16289ca82331a6c50181b109ae31040c188db061a42ec4ee81e9143e174431c8fc922d2174c1ed8897023205cc25f43798a8e2f1429a8f3905ef053c29842eb8ba60f6c11742bd861a0af2162c49b1b221f0a0c1c1b109ae256434d8a0311be060c34d8a0311be397c34d88df1406033425d85070362135c34d88df142a280c06683db07e20fb44ec8613058a3f246e082cd03b61ff42e942c593b2363c38541b18d36237c50181b1058a236c72f80cd0976141c1ed83f107da26fc17b89c712aa3d04175883d03b62a9c41791a085d726fc4c182fd0c260bac01a42f7937e033425d83db1b820b340ed89551e82184c175c83d15a2174a162c983053a0bdc10089bf12aa184c0f48f730d390af630981e90bc506c64aa869b14063d2444781b1097605cc64c89be83632554189869b1406237c0c188db119e20f45688f4907b60fc45b989be8307397c6cb8125019a371476a88b7097605d40f983ed00cd05ce49388430ef220f45698ad106261a6c46f80f9140602cc06688db03d228f415f835b030618ec6f3410b800e1f2a083c03713a601ae2d689aa806f27444ab8297003201544e5806b13aa1be406c89cd006e16c46c68c0112de05141a281e9060a0bac14f8f55127a0e0c63e8984806f255c00c8055139601ac4ea86f9020e1b443748173006e25bc01c8451059205144c2831f127a042c4dd403780d6275400c86f9020e1b4402a86e902d2054436786371356255c14b803701b2273444981e9060a06c41a38359028a2b9c4c282bd174a2b8c3c88d0f15f6060a15ec06b13aa006437c81070da20154374816901b2273401b89cb12ae0a5c367863703d20c140d88347028a2b9c4c2835902a2224c3dc882516362cd45cf841f0cc60b020d8cd9d0f7220942644107868a255c14b806b13aa03642df89cf020e25bc01c814510d646d44c2410781b2273400c806b13aa1be402a85bf139e0d1401b895703d206c44c28c7d020d06c61828297053a11ec7aa83810ed101ae00c89d100aa1adc4e5895701b20a5c0358093036224f415e872910de35744b7834507020cf419d8be30f560b342bb8e6a857b06c449e801900aa272c6a78957003201544e5803701b2273431c87bb172e2e7c03587b9174a369c4b787b7154e1adc04989d1022e165436241b183621ee401b895701b2273431c801900aa06c44128b9f13960a5c15e859900d61ae44e883c105de0be41828ba9130a46d44b741b1836203644e68639006e255c5d28da70ba225bc0ed831f14310af635b806b012603644e68639003201544e589571126214c44e86c512de0d1418f88f7058e273c3d586471b2a26120d8c01900aa315a035c01900aa272c76f895701b227346b6896f00d6033418f911880d7006402a806a822f17141a285d103b606c4163403781b220c200cc379127a006415e8145006e272c125800d12ae03644e68ced0622274408b82c486f3006415e80371396003406c89cd13a2045c4ea81291bba23dc4e742c593aa0d3407e4019868a0af40a280371396255c06c89cd0032261416288890f7227443c8851d115a25ba162c9570032261417c82bd001a33b41a280371396092c06c89cd01fa275200cc345057a03641628379003211246c4825f12550b1615e800d19da051401b89cb12ae03644e686ff186a0a5c49e831107721ee43c888ad12de325c4e84019857a30341a2814501b20de469f831b08921eac162825f116e24ac00c8a7b08660edc06c89cd13aa255c32d88310c7218d405d8e5c88930c6c00689d5057a33b401b89cb0496255c06c89cd059603f4188893d019a049a07ec639052e03f215ec0d913a2273415e89d5001a04a4160c5bf139d0af601b89cb07ca2742125c00d09823b9c1f28c4c806f00344ab80d9139a31544d5803709823b9c6268039106225bc0f4824b139e197c6ad8637057a0b041ed83ed0ba63ce440286d3151e2f142a583811ea1092e2df84c0806f162400680d9139a00dc4ea8129184a273a09cc66506a500de62a89ab006e26141258139057a27442df895701b2273401c896f03d220c400689cf0cbe1b6c4e8886105822e945f042bd8b123122125c95706220c1449e896f0e4e31f209cc00d19da051401b898512ae0a5c06c8831139a224c09c89cf0cbe10946f5886310ce2e5c39281cf0d1e18f42244139801a33b40a28957052e03644e68923147625ba01bc00d05a200dc06dc5bf13a1036606c800d00aa036c4b7861d20c2010c09c83f1049504e606c800d00aa272c06d896f20c2354206dc0db0b72130206dc9bb01b2003402a89cb0272323406c800d0df2275415e898501b6214c3c882f11a1a245a06dcc8d01b2003437c89d500aa16e406d42bd937616dc15e89ab0853187443a8f5301350af606c800d00aa31b206cc2bd01b21b5c3d68ee7085239cc01b44298f5a255c06c89d50dae3b9c30b8c4311f625bc4c28b3b08511eb636b80430b6e1e7e06e87978c3a026a01bc9cf0cbe255c3058985167600da035c06b1279036664680d9007233b437f89cb189a26ec57288670e4a255c1cc90611279036606c81918b6e273a06cc6d7191a1bfc4b789570322261406e8e7301b10ec644883b085d70d1c4ab8e7505d50ec674786ef07621bca3c2c08701061602238c3510ede))) (q (ReplayFast.packedGroup 6 0x6c01b849513b2276c74d80de818b034c30d89d9018a276a069c9d9094a01a400d89db006e3a6c24a80d3130e037e30186391b1e225c35e80591d6a214c42a83df07c20a9c1548027174a2d6c5cb83630fba308c3b1848b1b6a1a4414a884a81a72a0c062c6391b1e25c40628853146103164b88ba5162a2562034c5bf13b9002602a800d00321bfc1bb8beb0d4a187403480f9161630d400482ff117d002602a800d001206dc0628055001a040c0a283e5149e02ec4f786371ab5031602a8009049600344a7895d071e0a7432f81030dba153c43081131a3a1d62034c01903ea01a47ef86ff0d4a0ddc0048055001a0f94668823080d301541bb86ff0d4a00341908039192e031200cc0d30032025c03481272071006603489c701a626dc06f89eb11560064430885f174a07ec4f98963024e3bc44bd8d130962111200cc06900322804712840b0b7e02ea124c24f0f660d4a098c13103650636217800e82630cc43af40d383f6258c03480df13d628044f982871dce109414b80190c06102c124894911560aec6ac89c707ea2e840b5874b22c2193c433844101a6136424587d906920d8c09881a903190aee50089f31dce109414b8603081611cc5ad8863104a2bdc6c1824f17a61a3c1a4863b1acd0a466fb80538916014c3ef4287850e0924650428793f201a406f8f5b07ce0f6c2958d6909f240e42028fc68493037c0348249063a31f4143829105761c0c20585ab0c6e105215dc0df13d60a44778897b050e1294034801913e6258c4e380df13d601a450088ab174219f4430429180d2092418e80df019a368c45b81f320021ddc28f42879aea092612480df00d2366a124c61b0d4e0c7c03489f9043f16fc62c40df8b6e037c03480f390ea3d4c3cf40df80d2037c8308c5881bf26444e3894901be01a45008ca11e4616a465f897b181203ca034c0690b7227e204dc87507e2026c08a84ba83bb10cc31a406993d607ec4f9860303ba0154124806912921a9c18f821e84eb289c5668b2880d30154034424983ba01544f089c711f62c5a0fdc5bf13f107764fc80551942186c02a86010c3a077410f81fb0b8e22dc0668ca4843f258c4c882f9052e27cc10389eb13c222ac4bd8ef1053a11ec60782910cc21dd43b987791f8e2b445698a77147e1eec58a8b7f057617c45aa8b1b0c760d6c1e1809f043d07ee34f896303ba264417c861b13e6081c30e89eb00ae00dc02a89c70936328418f897b1de20a746be8d35181d07764fc861b138e015c01b849b03ba1a7c4b1861d13d646d44bd81fb028a024c63a41fb80aa072473785c70439077663e89c700aa34a20e6ca150065060e3c286f6811f1adc0c180370d5a0b14047882510a60734143850d0ac2225c0ee8c79106e18e43ca41dd830609240e6c183006e1ab40478853039a3dc463c41cd8b7207ea047c1fb0b72060c62482c5052e00dc356855318f235b431c8611011e077435e885510b22e5c3928bd3173e197437b8381039a26f42c983bd077e03dc17c82ce839b060c6248553058a31e431c80370d5a077435e8855172e2f4c32e86f707020a5c23288590e4a21343d18565076e0ec402683611bee0ef417c8153059e3d5c0a2832f065a09d40e6877f06a50ede162818318f218e401b86ad03ba1af442a8b970c222e7c21e80588763060c01b85650aaa31e431c82c50c221ab40ee86bd10aa2e5c5cf829708ca2f4c5d28e3309161f643ed834905be09d41af81e70e8107761628183006e1ab46248c791ada023c3088639174a38cc3cd86b70aa6141c74d82870a2e14641d8865d0dee0e040ee80fd05de0c4420c80cd0d4e048413cc40f097d07760c180370ac215941628c49068a0d7c07b82db059e0d246e3827903b90ec60c180370d6e0a1c2b085650a32145c74d82c50d5a31246b6808f0c220a5c5c5834506be03dc16d82cf0692371c101838b03bb077420c431782ce065a186c257137903de1a2834d08a205141d08ae701ee2aca17bc5ef10e23b2a05ec0b7017a1c420c1c057062e060a162c959036225520fdc9dd0362270a0c1c1830d4106c62ad8555001a015c01b4183830606c4006855b0d6e186c32a86b71b6106c60c181b100ae00dc2aa8553028a1b5c30086b70c3618744df8955093218e41d885431cb906c602b80370aaa154c37986ef074a3a1c39f418383061adc30d81b119de46aa0d8c5530de61bbc1d2873f0ce227720c1cd8f0aa605141a681831892003424e83890c2e25644ec80e101fa0be456c82ce830705141a681b10306276a0d8c0571b1e18042a9861712b231e414b8b331715060e2f5834d0aa627741d88c93059d05ce6318c4d134d053e29f817104c6019c22c84b68113022401a853f0da5022601a853f096e0f9c0448a390b8e2c8a044c3e708b20f6c01a81730c6e046403c8bd10a52195c3fd80c304ba060c04489a103621a7441e8ad1208d0226061853f0d6e1a6c298814f0112059423b846f0222170c0fd841a83070f6c03c853f090a12342d18bab09fa0bdc4d0818303632e1408189fa83071a7441e884315a22e5c666909b0d2105ce6a6803482332f9401ac69b140606c426b803513b2080446f40358362135c6208a1f0d36060c46d830d140607a485d8119006a3f246c786390e160af42eb850701663cc201ac1b109ae1a6c0c188db1882) (q (ReplayFast.packedGroup 6 0x264c4a78115126a25fc5a2890b189508b6116898685d70024062898100aa264c0178589022a253c4418ba913060c842d4898909d2179c0f28036845b220408ac115045a259a08ac2eb022a1a7c17a80cd0cfe1e044c2898911ee262c3b082cb13222c7c0ed805504ae261a116c2eb022a1a7c43a894f022a2624116830d1321045617a81150d4d08b6175869f129e26240f482970df2264c37f89871d5e0bd45d4898b0cbe356c31b803f176629c401b403f8cbe18444308863174a2b8c5ad8b970ba608b4420868f07b600fc5ee42eb85ea2c2c4a78967191a26244c6830d13223634175430d805e35b2175c2f5191a26245858967129e07a4350860112fe263445685c50f2628742e382ea817b0f841ef8ad1088a053405e42f593020314004853b130d04561868991005e253c18f89671ada262408a917905e904564a7831f12ce0c344c8802f1ada26240fc811519fd0c36186853506ed0c365a9899317d62a6c4c685bf06190dde25c81a30b8a0d8e2e380c2861b1adc00489870d4e2d4c18f899312ce253c6718145061a1e3c01b430d9306262c4a7899311062ecc43082f5131207a4268867c85eb080406e411780ae261402a8987018a26040d288590e4a21545cb8853174a18e401786b71ada2f4c65489670176045c5a3429392ae015c4b2420d841a0e2c16b40918bd602741a9868908c60242051c8470e4a20ec51f838d01460eea146c0370b5a274a13dc685013a05fe1dc817f078101ae43885ef05e6070c43c401f8626209c30a88cf052e210c4238b970ef21c9400f825b00e201ac1dc8ec90d760b7c59a8b9f0fb637c2035c313052e233c423872510862e5c30a807100d62cd435d83c102fe096c3bc801f05260b7c3ae8827051a06ca038c36121d901ae30a8313119e210c5cb82970ef2007c4238725107a2a9c413806b00e205fc1e086bb0d721e5212dc63f087d007e00f8023045901ae13d806b0626233c423872510862e5c41e8aa70c2a144c12d828d81f22f7a12dc8270d6e379444589ab0a2e146412d828d173e1aec32083d305be4732146c68308ce1afc1a4835f05b5096e14b8293166a0b7c35d875d037306cc1e041938c82398c35f418d90ce1c942cb4137816a002204dc09b1362031480c89f28137026c09b89428137187404d413780aa276c26c89c082070eac25c84bb08ae15340b48a5c81e7063431a40d980aa03ca05ac0b501b2279402a800d0d56064a06cc055001a02d418686b701b22c7c75783630a5604da06cc30d01b201540068103028a1adc05a8a5104b6015418680b5001a040c0a280d90b8a171c0dc800d0d6e29440a483f5051906e615886b7153e297c1fa82f50972030c5918adb073e003c0dc913c84b7171c2e28055001a0d7415886b70aa60a3452f82f5097212dc2028b2315b60fb41c0839f00ce2c34007825b047218dc22a42f58a0e3bbc6f48db31b322132146c6ab0246052405680370972126c28387d11bd104de00686b714a21aac34d803707ea126c1bd81010c4503664f78055001a02d460b8c1510a62e944f38b1512bd02d6186835d00aa00343558589056236ec081814506ee03642dc80b51146257c18282970c160aec6ed863f05ea217c4318867154e1efc5cb8725051a1a3c6f18e1d0a320e4c1c8830705e63e8c3ab875f0ace11840d988610f222d6c6ac852d09e63c4409b43778a563d6c39b83eb0b7a05221b1c35d053a0e3c19880231fae21ea198cccb00210c36186832f80aa0372186c0c50d6e01544074301849e360c1a442ff8b86170406084f485770a546ab40df937e260c4aa834d05f203f2062c4a5018a015406e86b7094a031402a812701be0514180800d21f20aec7de89730c360e2435382ef01fa253215dc0c500aa037c143c1450206003206fc0c500aa003435b84a5024e025c01b85130602162414380df1f790a1e06280550d6e129409380c500aa00342528097006e144c35b830103ea158c2df80d283eb25b44df8d6d12a904ae49884531281037e6f4884d151e21545cb8273052e064c02e89e521ce0e4c1c8860b039e360c1a4868f0c7e359a062c287018a418469640c581be015c0fa812b006e031426889831382223c15d89be859f35dc49842c580ae00dc35685b90026263215dc6ad092a146c0d286390c06095c42988551d6a01640e38b5b172e09ac15483df07c2001c2018c230fae0d4c2ac842114110a1e09580df00ae00dc3568495018a146c2688983002625b20fac0c50b7e447a095c12b1aea34b2095c12b01be023c02b80370d5a031428d834503ea08c487c900b15ce048c66b87a9109a0692118c05701ed04ae09581f5818a137c26881e79ce624ea095c0df00ae00dc356808f092a031428d8e23109a1ea42778747014a04ac2758853174a0b446328a830c0213444e0888f137e0c3431c8a53180e25540f381df078a04b4129412b81be015c01b808f092a03141588d79028a0e840fa86ad092a146c711884d0f5213bc275885316b62e9417281ff09a2270444789bf157617c46038257079204ac23441f5863a037c02b8037018a146c0fa885310b21c94679835d09be2bfc229893083eb1ab43e08bec81bf037c06286b70cde129406e40df8c361adc22740d381762e0c1ca40c599de034c30d80c501be06de4c391b513b9037e25280d30c36) (ReplayFast.packedGroup 6 0xadc0ae86fc848f0ba45ab8e5283db14241518418831b0e240c6858b185d06fe0ac85df0bc9066e2de85b70e5d064618c83a101922b9c0cb82e6831f1b4c19d8239178905ce151838682a7122466e41078a920de207dc1670029036e0cd81be806f0c84146803681230c64092406582a6192202fc83b147e2c7414e88470e4a20f45698ad107760ae405180fb013e06cc1ee875c806f036c4e7805f130a01944eb80370cba27440838df513aa02442dc89cc806f00dc4e982fd144604744ab4065806e274c4c282fd144620ec51f86091676197c54982690d2a196416c84cd1375017e06d89ab0ae627444e789cd031e017c77785c7022d017e032806100be27541238ed122aa0dbc0c8405f806e274c08381ed0252275c0b989991eae0e8411c865d0ce20c3402f8f94831f27344e8818f0c9a098c12e89d502520b020c7c9d1139a041c17a89d50cb604a45ec89d702e626647ab83a11a7618940c7834285eb18dc01b89d31c26275c32f8a8b12ad045e7bf81168583275c0b98d95133108862e181e19efe029a083c9d1006e274c4dd84db127a134c4d582c113ae041c3d78e8f0b42171c25c85c5018505ce2c4822112ad041e4c282f513aa02444e682c113ae05cc0f08107141e168437842f58582275c0f081730df61bc2160c03713a6036c4e789bb0cbe182416082f513aa00dc4e981e10aa6091c25b83e713a20bdc62681ed0fc90bde2e38f51022d0b0601b89d303da0bdc355855310762a3c36d89d10cbe0b02186c16505130c5c1a141e183420a24043858705120e0437583a7074626144cc8957006e274c17e8589044227540f089cd1442211c3928f8f068a01e4083428987021ebc01b89d30aa607b4144861512ad0a2601b89d313ae1a7441d8a8f0a960fc20b9c481088a05cc21f89d683c3311c2a2819192de0ddc4cc417383c219742a98957032200dc4e9861506261b5c3f28173007629aa0c8c03713a60c4c32e85531dba1b6c3f288610c262b2c0c8413f86ba04fc14e8d2a832306444e641e1806e274c0f086e70892275c5358173090219742a9830d10762a3c7748985051216fc34044498cba00dc4e986e713ae154c36d8861159607b417b44458516307221fc7af0ce6274220cc49f0f85105614583b183421204007430d806e274c17bc8cf12ad0b5e0ad84ae852b033438a41ed806e274c0f0c31312ad071e2368708832300dc4e9895706261a74306819081ab1ebc01a4091806e274c17e88930c1e18e406a83f10122288450e8b9708e6001410582a7107a20ec78c85d117ce2a9c51f81e105ae0e3404e87c7038e384408390ab094a0f8a0e3c361076a0b7c21e869081ab00dc4e98843124e255a048c03713a6183c31c9055107a2b441f885d110862e5c55382d11126071c1d882f7173e1a4414a80912156384444e830d12dd0246307863920aa20f456885d1108609ac2398b97154e0bf420a86b90146024406a81ec882b18e4708889d06c21aa217bc1c7006e274c307863920aa20f456883f10ba2210c5cb847318463c64135883b147e2a9c17e8893087a0bdc7088dc9113a0d8435482df09da0fd61c6835285ef18e401b89d30c1e415441e8ad107e23c6421e83b1038e1744421826b108e1c942398b9705fa1ae405180910eca1fa406a82f7020e1a1c25283c100e2166429240d58c1e41544218b970c7211cc611883b147e20f456882fd16ce28f406a815f0b1d0fc606d89ce87931ebc38343b1806e274c3079055107a2b4417e870b2156224c01b89d30c1e415441e8aa70c7228bc4b786bf06be0d1417e870b02c22b4416883b10ba1071e01b89d30c1e415441e8aa715a20bf416886390d2a0a7438586bf0ba225bc0b0834503b6071c5bb8e7e876f207c15382d687631aa40ed8b77003d071e01b89d3144220f456882510c72183c4498695038e0aa438585cf0dc242ac157430d83b600dc1a2830d16ee26aa02dc64f0bde17b40e185090806386402d4289850a0a2452f833b062e0bb21ccc31706750dee37d8e13108a02bc37986770f5d0dde1948377107a00044ea837b19da0e0c4eb89850642384c4e8437b86ee211c3928d4112ad0dde01b89d306122884789819113990c8601b803513a50c361a281db006e274c270893d061a29544c2430d806e274c307905510862e5c41e8ad111260d8426e82510c72301c16f87db12ae2f4c6f88b9e84430d34357803713a6224c30a829706262aac34e801f107a210c42384a5154e2e5c392822104b601c425742f589a626aa116c9cd00ae27b20c2c853109a1e6c54786df0bb9045e25b84b907da2c8c03341158a6a17140c2400b8016264c17a899106ee08b44c5894f1312181c08a811712690bd6005899305ea045437c86a5064216c44c6421580fe1d42005c22d1316253c1bb898906f6264400489870dae002c4c28bb310c22d6c87888670e4a219438e8a9b05ea045449a8883042a141c5e28245061a0e646548c3700720e4c20f835b12cd0856116837b132200244c386d7001626145d988670e4a218c5cb898b0cbe253c1bb89890c0e045449a8b35164232a2005c22d13160dec4c8865f06ee262417a894f022a068c65b83ed042a259c1908d5b0d4e18dc005437b845a262c832837785ea08b408a82eb80861e5a13ec6b7001207e41f8827d096d08b6175822c861b))))) (q (q (q (ReplayFast.packedGroup 6 0x524056813d033200b400c85bf0b720cd40058b59001a03d431a86371e0a019c13082cd020e3ef41e384a681eb10cc1e8844d097902662e385c50131036e030828c8133036c04c8037070201942dc85bf020618cc1a08109003204543568055074a03d2084c3450b7e00dc032800b022636340a38f390d92003422581090d623fd425e8aad032a2184059864b0f22243a081c5bf0b72036c04c8037070201940818055074a051c00c86ad01eb03d4283850d0212065207ac03700321ab402a800b01ea02cc06181050c96065207ac03700321ab400580b101ae03d411783db168225d44398972828f1be46c64103820601942f0811522da2f140a3800f033a3e6c5918a391da20ccc31a414785063ae45258634822b01942df85b901b602641c08019020e045401b800d0d62023c0ca81850a1a2c1c325411580ca030c08480b10e92067409b8a98820f03dc00c41038b7e019401683a52185036e2e280650b8e16e427c80b1033a036c016810304720ccc5224103868218d47828e4c805b34ec01640db8c660d04726844d089612f204cc06500ae051c1d9809905060d04726842b1dd502662e381150032051c02b838100ca17841d9809909fe16e42df80db01ef02d47de40db828e160204cc057001a171c08a80190d56141c2958eb9068a1b044268a8f0205019607b806500ae003404c85c5080a16fc2e385b90a6a14ac2998f170292006411c8703235636cc355834118fa0e041a28e4d012a3ef46488654813302647a980f701b616dc3cb40db820e026418e887d01b5041e03281a30032015c04c80f706360c7433d806101b639b46b484c10972141c1ca884d151e00341c08103811e1b7a06dc09906360c7407b80650cf601842bc8f53028e17240a4861b1b660e74171800f0162372c25a8e7c813301940d180f700ae21d435386531fc64002032c065074203dc04c8103020e1be46fe82f5178a363424080db06de1bd400741078206026403283a100aa1d240838175026e3624559819706860a0410e85bf0ea5041e1d08d9515ce05a40cb82ed050208742df824282070264032805501ee041c3a485c70b86040c09b8ae7046605a400a413782ea0dfa081c065074236240578ab2813304dc2e380f700ca04dc2e280990742015408485bf0b7246d4081413780ca0e8402a80f7026e05ec0c18f7f21c5060e1a18db30ea62f240c1417b80ca03dc04c83a100aa2acc173831d020504de03283a10b8604dc17680d117de2c040b38233002904de03283a1015e39bc18e80f10237474c0cf8f56815f07541448bee81330e8402a80f70df237f417a80af1b1a19d45058585042e3e1a032c0f702f601942e0811b0212026208dc137003203dc2a485070012312403285bf017605ec2e08037001a1ac44e1849b1c4a217c3df84ef02460bdc0dd8099063a451c061811a813304dc03285bf128a00242d24065826e00640bd825d01ee00e40fe828d013217240328f7e81330dbc326823904ca09fc04c425d81ee16dc214417b826e006407b8107141e170c09b8009001a00dc2e389dd0aae075c09b8019001a00dc358832302f6171c1b8825d12bd05ee4318b970b8e05ea1b8c371066a065c17643238b8e20fa12ec5c7026e006401c8037001a1ac441f886310ce2e5c392817b068a09741a18381191625da12ec25d01ed05ee07b810702f50ba639d89e50c16256a09bc2e9026e1adc006832323561c0c63e908f09b22942191c6b7026e36c2190cbed0d7e0d744b8431792e2276421d895885d31adc6128137801a03dc09b85b708220c5c174413781b202d409b86b7001a00dc4b989e5150618044ad83210e961952190d1b5182d0c5e2df8c16826f18e400681290b961adc01b869b062e270413981370e7619a47de91b50e690c5e31c85cb01ee1044174c0370d621a6c0fa81c90b7e1cd20e4c6191c4903de1748019018a072407b8317064225aa18bc0f703920c5c2e3831b048e16e40554321803202d47d640f781ee0ba404b8037003203144a986ad17520c6c4b58d6d01ba26ba0e4c31d175203dc1748019018a037440740f7812e0ba400c805514c6031407b83170742254c01b86ad0b8e0724190821d1b1216e44b58d6d135d03de06280370d5a2c1c36080f712d50c86174801900aa023c06280970daa298c01b86ad109a21643d4872509de048c5738d75068a14e218bc2e9003203144d942e98d6e002417489dd05d226cc174911e85ef0214041843485eb1be444842e985d223ec17a42e98c361adc00485c70b8a0ba434f8dab228e3eb217ac6b700123eb2174c6b7001244c2172c5c50c5204f41a040af8df20fdc05742c18042008c15f425d83461adc00480af1892130434d84ab107e218c5cb80651efe17240bd834510ce1c940ea833305ca0bbc18e8dae82f702ec3698637064627ba032c1a30d6e00240578c4909821a6c255825d107e219438e8863172e217c3df8861174a15fc33c8037017600e428386c90a92041c2e483d707b20b0475c843508be120c242857911f6180434789c313ba426c24d859d199e13bc561817b00c90b0601b812308f9097605781a305822f142a4810706de1b3c2e4825d0682023400b42c198fa00e43668ad517a20b02057c6f9015d0b065b784bf1cda2ce42e442bd828a268a146cbc5022d05760f48de7057a) (ReplayFast.packedGroup 6 0x4c0a282970c16018c0068389198a37ac430886310ce2d6c5cb87250bda17bc0e7868f07720efc1028463088206f40d4835280c7002402b8037093626f202ac013028a015c01b86b5001200e400582fb054a08d411189bc807301540318009007201a44ed40638012018c00984a880cb1ee44308df7077e2b1c127813080c7002449f88f700c601540b7800900c626b400d8037092a004c0a286b500aa25644ed860b127e0c7c14b88971616276437c800d0fee0e2432f8deb084a218442f8865137a31245ad87590f7e05ac3a5887705ba193c6ac9161055a110431e80d7025a144428488b3034e1ce2031c055001224fc3b0800912b2015400981450d3625c403189db00ca00e4255406580ca350a031c013001224fc02a8063046a00244ac80550026051404c89d90c2e2d4c0704099801225c41828013028a0d1c8b4829722b5018e009814518fa1be40704055801224fc00981450032256402a80630f6e276c47b8971060a0264005831d1cb6235c4ec409992b2004c733814480c7002449f8019018a26b42f5801300aa1e6429b831d11f602643008013028a1abc004887500c60c5a04cc8fb0012004c09080cd1b46114477e827880ab002449f80c5135a004c0a28aa7000225c43c091c713b100e6004893f0bd6004c01c8799210e14da01ccad30df217ac0048013028a2564843802d0b722c2c4ec88ad12e1002600480c50072004c0a28953013225ac02a800d017e35aa04cc0090072015435b8126812f004c0a2800b054a38ac6448cdb219d019632f90f28073002435b8055001a004c01c8065012e0bbc5d4827305f20c4400580951b4617fc0668efd04be1ddc25f4097801201540068039012e2ea40098145069a0e24357827301fa0a5c4f283b921ce43ca04bc013028a00241a680550026019418d8b4500160c7c01c814500121abc00680df012e24c44ad8d371aa6471a04bc6af01fa399c4a083cf0f71019601c800900aa0034009814521f201945d482ef050e1abc4a68973071203f2032c0090d6e015407b40398026051400486af00aa00342d485b7016a0364076402d80261be410a4013802602ec04c8097005a172c03284c100161cec0698ffd034600e401b89c312ee126c08940d3802602ec04c8013005a019400583cb12bd026604b801313dd00b600989c30d3602642558057006e126c02a801313ba041c032869b013212ac02b8037005a034c00c850d022e004c3c082c512ed034e00986f90ca2279a016c69b013212ac02a802d18c2031480c80188133004c4e180650016004c0698019034600dc00486d71892126c1ff80390131034e032800b071e004c260814710c2217c3c88aa701a604f404c829d160e0bc453f8507066104f609e80d30026305c04b878105d504f6032800b071e04f40a3c097002613047d2413d818a004c4d9885f154e0fa42838a0f022f004c4f34113853a2a844af40d3818a00b204cc01312ed025e2db809701a618dc04c801300ca002c60b80190012068c3678977006e1be44ee800d0aae044c4e140978c36004c06985b7182e006431b80971e72151c366806500161be400684c10176068c01b800913ba155c36d88670e4a0d1435382ef071e099a069c5b7022e125c069411389360ffa069c06501a6004c08b81a31892130405d800d0db6218c5cb8861006e026400589c30936044a08bc0d3022e015c6124117806e034c00c8099002602ec2608065001627744e183211ebe126c4298823022744b414e875881a716dc069803700aa003400980bb001202640e489c281a7025c009852b1eb6170c2e0904e8133025c04c80d303ca00da069c0130072025c04c8055001a130408980190b52034c2838220822b2a8c1df4113813201540068013195d026647b8099020f004c56e4097812e00b4062810380321be40048802812f00b4062801900ca002c00680130072025c01b84950206155c1ff8976820700b406280090133004c4ee402d9366004e0168013065e004c00480c5005a26bc02a809704960f944a98d6d024e25aa009c099003203140168097006e1ab4531806500161b54081801312d5040e0168099003203144d689a909b224e4060c5c7063e17140608875116d026601680990b7e217204cc02d012e040c01c806518ce002c14e80990df21b3c1a2800b053a1b5404c86f90b72044c4d7810712a502662f580988227002c14e85eb0daa16e404c8c610016317c083cd7d1b09040e2e38a4b05ca28e204cc037001a1ac438c402d8132197401685c7022a17142dc813d015a05240a185bf0c5e34ec19d8103022e044c7778be9020d045e2838345001a312408b85470fd6006208bcf390a99040e2e38103022b00b45b880988213120423a85ae8133171c04c8239022e00b4084833d013208e40ba806708ae12ec04c802d04722f1408485c509f22b6a084c0990b8e171411c813d015a019c60885c70207171405684b8813300b42e380990b8a05241a14099805a171c04c85c5015a0d0a04cc4b90132116c2268634813300b425c833f005a019c5f485bf0b723d4425c854d00aa041a016c06501320ce40cc85c50b8e0524056813d005a12e408181471472151c2f081dc8207026419c85c70b8a02b40328199005a12e409e81490206178402a854d084e3c1431a410380ca026419c85c50b8e)) (q (ReplayFast.packedGroup 6 0xdc35686371322006c0168ee68073002400980370d5a18dc4c8801b13fa3ebc2e380931dce08f437886f70f0a168419d826306fe1714017c0a7201d00b600486f107921bda00dc009002600dc35689fd1c8227ac0498ee71dba1a541c083a3074a003c22f82fd20aa2cc400d88431076070c5cb8a3f17ee0b644e380e5005a01d4336877115160842016c0090d2a27f400ecd2312c5006e34a82fd1485004e00d85c50012015c1858013068208e489a83ae8027002402b830b00261aac00e85c700ae0c2c0098551005a295c138802f14be003c0d0819f027500be004827114ae015c355897d09561394017803900ce05c405880d7033e003c11e834307022c743d08847205630f42dc822c807300bc02b86ab0956139434a8db3070216fc4fa8d23052500b600986ab08fd00761b48e4d0856171c24887308027015c185801306d2393421585c7003a1cc2009c02d00ae0c2c01c8a5f0b8e004c058817115b62bb4199839f01e5004e00485c713fa451c009403980ae087a016c62d0a0a002402b830b005a19742a985c70e62141c83c8415067a0d1401a8838805b36cc14583b10a09007600489fd20f23c5c808401b80ae0c2c2e380808033002472c401396da2522006c00913ed002e5bb800980fa002402a868d00260514006800b068e006444480090b7e257a00cc009002605143db8001092e0062004c00900aa004c0a2800d12ea44344ae8d4101362b5a004c055002605140068057006e006c252800b007217ac004801920f61264286849b0b060b1400e4009801a002c2f58013028a015c01b86b500aa002400d84a5176200e437c8063005a01fc600873f068a05e46758e290cba383c638895512b621ec24d84d900ba1f0c61080e31022082c02485091d39006e00d807b0115006e03e810300fa015c00d80368117002442e407b8026051403e8057006e1ad436b8b6100aa00e42f5807b00c633e42688cf680f701f402b803700360062031c00d0b7200b202ec34707061ad458e82750f3206bc56987c3196a128c351401d801a002c01c80551c1e004c0a283830d6a2ec434d90f90a1a2a247568b41011631c408288530202027c0d7895b0f22176425086a2803700340058013028a0e0c35a805500720314286896b00ba254a006c05500260514006807b003600dc36a86b500c600747398cf6803b007403180f900260514006807b003600dc35a86d500aa079c67c4063801a018a00ec4d10071003602a8013028a01ec00688fb18fa01f402b80370df2006400e897512ba026c18288d713c9007600c8009011e015400981450d6a0c7400e887503e9007601c850d00260514558884d0f52214c35a849b1a6613bc2758135003a0a7c3ac401d8072143402a8013129a18744b9882904ae10dc1e2801c801b025c01c8055238a00e404b81b1001a02642ea400d8072004c0a2800d185e323c39e4099812e010c03d8013028a015c01b86b509361e5c04c8c751281026626c8038812f010c03d80550072004c0a2896d127625541a38ca90f721e5c3c8834e80f701ec03ec013028a002402a80e080f7015401c8013028a015c01b86b51aea2dbc2db86f9003214340fa8013028a015447188590e4a43e401c807b129a32a4499407b80aa004c0a288e310a600e426c812a80ab015403d876100f901ee04b8039223e02fa034c057006d01560348e99008601a404b805500f609f401680dc80f7026402b807b006d02660048db080d3015404b89ef00aa026401b8069094a02d418d824701562d5c1204099812e015400480570346400418d809880d3025c26080390012004c27280b5017e2b64541860100d21be400c8ffd0a1a08c4361885310b22e943928aff0ba2173c0ed83db164e34fc5d74069812e02ec18d8055098200e4009800d0aae37644308b5b0bde07fc53d8d89033a03c403440bf812e26ca05ac09712be002c009814507063064009814500160a9404b805509da1e7423980bb05d22d9204bc0970182018a04bc0b500aa030402187970132030460c80550012004c0a285b10df200345a286b3012e3fd204cc0390026051400c86af0132015c01b850d017e214c8e140bf801600e400981450f361c4c5dc888c813300240478013028a1abc04c40b58b7201548da4099801a004c5a28c190131025e5af809681333b3404b407d819a0c7c35380090242004c2078dc505963bf425f40558b7e01544e1407b803200e42868c190016004c0a282cf02ee2ac2031c0091f5901562df88f7069600e6031807b06360154031807b063600240098145007203e44de8b750f36218411a800d0d66427c2df8ff480f70024009814501c2002401c80f9137a2564021807b03f2140203dc057006e126c00981450d6a25c463a89d880c70024031800d002605141c486b300f62ea47fa407b80f6002441b895900260514031800d052e27644de838900720c4407c886110ce2b8c3c8879b0e4a22b45ba83b912e20d142288b2703b608940ff8a7b082e09042fc407b80c600340048013028a0e24359803912b20c4444b85cb1cb6276c6628ff5052e182c4318867172e1c940e7868f077237dc03d8441069a1a62031cba910ea00244ed8013028a015c01b86b500c600e44ac831113b231d44b886d9036d01a645b807d1ca5018e0048ba913b600e44ac8311112e) (q (ReplayFast.packedGroup 6 0xdc664814e802b08dc298808d0029065e0cc8197096d076602881d9011107964e190671549033e4e186b10bed01460ec8051001a16c40678dc10d920a540f28e13015507966e085b10d920a5403f808506da0af41ba8373068a12ac0f280a1012d07961c486b30b362b92067c00d019e14fc2a08ed0819f01442ff80aa80a301443fd800d00a214fc067816386e60dd405040cf9da2033c0534051801a16c40ee807b0116024c0ec8097011e01a405580cd03ca2f142a386c90d8e091404c80c5052e2dec2df84bb03b6096403e83e708f6081c32e86630cc2089431a877915c6058c3dd882508f23d841c0805083cb033438b80cd0dae025c03d808b0da618dc5bd84bf013203140ed83db052e175c4068ad10ef61c944118c0f16362e7c5e98203040e121c33641dd8b7200320ecc1d9006a077429f8295060607620eec1d902ea37042ff830283b305d404c831100fe368c06685ff04be37045e2871483ab12e45f98037029e112c7be41d387160fd20e8c65700ce2f1425c81710da5072628987f28273199c09c41bd9d6a126c04241bb8cbe321a0dbc63f05bd06c609e8a0e835f0214187893a83573cec18a41a9870e1f720d3c14302a905260a4814e8347050c57c41a187aa34f20cfc25f03a6147a0cec3470579029e05382c883370db472a8abd1cd61eac166419982aa425c01b419799922eac891814e832b14b41794191835e06ac2b44185807202020b7c31902dd060e34680ac82f3142c0bc4177887a06ac2cc859306a6074427540ad815a25dc0bd897301020614510883d030601a4709819112d22ec4713817700d106460c186fb043506160c1897701020024709803483070204627887f02f602044ba89730c0a004c4bd8639166201a4091850d0a26145c28c8a21107a2a9c4218b9715a2173c2398c230d7e0d7c17987c90f2a0f8c00280fc82f716e44bb41798a1e19220bbc49b12d905d650a808b05f202620b7c5b705fd02f634584410d1d013609e8154804b009405e404b809a012a08bc1171e8d05ae2dd819a82d30e841bd401589ca005200bc4e5002d058e2728432806f140c01b415589fa00da0a7c4ff006d05260a480368283050401b41478aea00da0a2c571006d050e2978036827b14ac01b413b885e00da09bc431006d04d6215803682571adc0098a30824f1adc0098bfa82471adc009870a82431adc0098b0680d7008c035405185f21c32025c04b00a1046e3588248822f053c03c41138d5a309a087c6b10601043620080828213231c043410785aa024a02bc05703210416358824e8207008c3764101804a1b8207ec0230d5103ee7a0808481ef15ec03d40f5a30201f2079d045011503c661e84aa81db202404140e5970a0202071c7210125037e509808281bb285c04040d992f60c2404340d78c1217ba004c00902a90356004872c81a70024115404580120112068c009080d03160048408818300248b740bf8012409205dc00920ad02d6004903c8163002452040af801240fa056c00911b502ae00488de814f0024192409f80120c9a04dc0090e0102660048960812f00244ef40938012229a047c0090e09022e004898e810f00244fe408580122712041c00913690206004897880ff00244a3407d801227c203dc00913d101d6004861e80c712dc1ed8f1880c30024501405d9b9228946934055801227f44d289eb02c6258a01cc00923d9007e08683aa8037006c1d08057003e020c01c82ed01a20a0410c833b068617240b38016807300244fb8009003e015c04383a1061a0a147ab8785007216841408e6f00aa0c645398eec80ab006c7fe805c8073020c04383a100ae2e6c78382850619007e02b83a1003e01540ec803880bb257c4f38de712ed01563a980550731007e1d082ed03ae08742fe802c80370e8400d82ed003e2fbc6ca828100b9007e1d0801b05da007c0ea8281066e1d4a017c0091dd9007e00483a10686059c1a2801b05ce0bbc17689f900ae01842db8233005e005c7418f07015a3d5c2c085a10972007a030c3a100ae0214043802f00bb16dc10e401b8742015c00d82890675006e00480570742006c02a828517360a0402e833d068a39bc7ab89f90e0e168400482ef00ae01848a383eb003f27dc0098033107a2a9c00f86c080c300240418ed9064e029c776405d8036015c0cb816921c6048c1d08055050239bc17782851eae154c4fc80370dae004c1f58b61001a00cc41e87bf09de007e00f8df280ab1d4c1218061032d006e1d08057007208ec00d40399f3a00ba00dc01b0b6e046a00dc057074202bc737801b063203c200dc0390f5e3d5c11b8057074202bc737805501de043c00d800e80ab002402b83a1015e0c9c737403980722244024c0090e0d00e61d0819f141600b2017c33b01f60d0a00dc109026e339400a8ae68027004c61980571f75004e0098ee70126006c69d83a50b8e17140a18b70803b16d401a401b8012006c00e8013006e1ab44fe80931dce375c06a401b8012004c01b86ad13fa024c2e3801b0b8a02b400e8ee7005e18d423c80f5201d00760048013006e1ab44fe80931dce1a547ab89910b7e1bdc4f98381003900be11e80d4803716e400485c7002600dc35689fd01263b9c7d7801b07423d5c5cd802d0e0e020c11e8a5f0b42365400b8263005e0dfa00dc0390026) (ReplayFast.packedGroup 6 0x1a2c0618470809f0d243ec81430b120534052804f02a2122c51c80670d1e123c09a845d052e0f6c23881c30ba501ce2b68ad115a6053466a80a5051e400c029882516b601ca054c3e10c76173a029c0bd00a502961a9834905be1bf41f08a5280f315b471286db1c620ea4025881100e7130c2f6404b86a61f541a8849315a209b43e181ed006e0f7c21183cc801f01bc00a800501060214249807b01260ca405c82b106da003c05986b10ac6218442f886310ce2e945ad87bf172e1c942df82e900fa2ba432781bb0096072c03982ef05a60b1c12981db014a174c25684ee80e72ba404285630d62124c0dd81cb22c2193c2f682b101261adc03c80730726135403f80a90116094c06480a518ee3b42054c085012606d404c407987220a3c87f8df7017a0d9a039c50906a602943ea843880df0014028c0b90cbe16fc03e4025860a07a441e884304da1de41098c0e800b01e476780c700f2014405c85890c1e032c41e88431076211c5688ad3172e11cc5478a3f09a6223c4b68309004a1a543588cd50b7e27042f68f95000a01cc611846b08c61bf413486e31b521a3c3b583b522cd00167ca84730c1e17b439280db00de0e4c3718187031206048bf80a9077e17ec14b86fd0ed61f34107800507f9036e7ca80db200609ac2b787f90df9036e307802b0bb609a2012cad10c1e1b7471883ad07260e3c2df89c11f2a11b423881e9004a344a063c07900a202e400a80b310c22b2c0638ece8167003c35886dd07020e3c7a88627178602ca03cc0510172162400a888b01da26bc4d480db12d60c24510883d108620ec4238ad1172e11cc5478a3f0e4a28f42b685bf136217b47ca91610c9e1a4c03c869500560e44147808d8d1e02f4148402b944220f45698ad106920574238881f011a00aa03cc6db1c62131c03c40db802a26a407680510172003c35885630fca033e18989528197134c7948a2080a3197c02880b90b7e3f0a063c4d301f5014605c80150b7e26c2007c36d0286068c768864d0282014475c8c03028a003a061c3b5005502e600680b5802a3f2a059c36d03360324768405380a61a3a04ec6b303d5023e2c485db0e1e30bc0f5405f8d662f32028c143034e04d409b8f3900ce05240a0823e804f009c1a84015802a017c0ee4037854205ca00ac05f00f602cc03e8051006e060c04782bd068e0a7c03486b5002a025c04982e9010a035424d87c30eb61d643a1881110461e243d38a1d1a6602e40a6809d070a18c43318209016a0fe4667812c813b126c3e18811013902e635a81332065027620f80b90c761bf416f8349013a457a05cc75b0f121f0c41188111aca308c34881790c9210dc27540ab818e2054106408f806e01440c1801500be01ec04780ab016601f4174800d1b1a1d1407286c9178a08e46ca808b01721e640c7829d070213b404c40b980a2060c0728d8d0d922f1411c8d9501160a7465c80988167017c057408f85de002473783a103ae023c00640af8b7e0032046c35b0df900de028805f006e0af400a80e0806f005401b808c811f3d44146408d80be003203cc26d03d9017e00a8034806f023c6c6401580a214fc01b801500f205a43f788a51c262f04033865702e2089a023c1db17c1005601b8051002a02bc0288037002a14fc25b83e7106a02cc5f2805f008e030c2e3853f106a00dc5f28051002a02cc02f8047032e07944308acb12ee33041748cb080bf25f427b89ed19c202e44d34047906a02cc028831500be14a42df82e9019e158c0238dd880bf0c5441a805117e602cc29f808d029e16fc2a982e91bb2033c023c8611596136c07a8f131265005629f84b707ce0fb441a8be51e72036c07280cb0186330402f81d1008e0054246814502aa16bc0d0811100ea106a06dc4b707da036c5f9805e808f1b4c0238164819f45ac4b681af2396265a01bc0370a7e045c25c40898d6a07aa01bc089006e14fc41a84b707ce0d8a044c00d006e0144004808912fa264c14e89fb17ca03c2044c03700a2002429f8be50112033c0728bb101e314fc41a80b301963b441a280c50f0503966c68acf0e8a3cea067c03717ca022407c8051001214fc2c4897301ca104c4b68a21107a20ec42387a5151e1c946fc8835159e02cc0658ed114720d1479c81ab07760ad45d88e310d960cb2044c051001214fc044819703ca218456580c50d39022602880090a7e20d45678f39011100de0288009006e022c255808501020a7403f853f0c421e64569800d106a02cc06d819d057102e607891ca80bf3ce40e88db70da500de5f280cf00a214fc0ea883b147e00dc08c81d8806f01440ea883b006e211c3928a3f151e20f45698ad1019e002429f85890d6204645d88b4505362a3486881e7154a183c4b68983132e28f403b83470172017a08cc4b901b72fcc06d817106de39b414640db9da208fc06d4037947e2a3c067853f00a220d45f98037029e04ec2a98147001e04640ec8315185504660b18eb8819f01440468119019e07567fc860f01ed023629f84b7106a2fcc04640cf90762a3c06789fa82c714fc79c81d514ca36f464e803680a301446e08547052a058a0f3c93b154a252a0ecc94b03b2264a0b1c1630155065e0cb84b882c7058c02841d9934e2c944e441998ffa175a028c199019a20d401a80508333076441a80aa811b)))) (q (q (ReplayFast.packedGroup 6 0x5160028d6c812b000c04a414380061f8a0a0c005196904fe0028aaa8277000c32a4135800a1ef2099c00305c104be0018754825b000c7de41278006203a08fc005239d046e00291c28233001448d4117800a412a08ac0031f8902ee00180ba8223000c7fe40b1800602c2087c0050fc9042600290148203000c83e40fb8006422a078c0031a7d03be002890680b3001402c40ed800a1642074c0051109039e002812e81cb00146cf40e1800a28ba06dc0050995033e0028746819700143e140c9800a2c62063c0031155026e001809a8187001427540c180062642043c003010d01260018048817b000c4a440b9800626da05ac00313e502ce0018a008153001419540a580060df204fc00313d501b600286bc80ab001435f40258006258a00fc003134900560018005004a007c44d89eb12e627941748a23107a210c4238aa708e61c94097801500d202042f482f305be402c517827b137e126c32780371bfd00ae0bf81b8802b000c002801f13d625cc01289e5144620f4553812f108e1c9441d8a8f05d2226c00a84a513da439c015806d1c62305431f803b095e426c038402b8006001454989eb144620ec54786db031620f4553812f108611cc5cb855d024e054c5a88f80803f00d40128015094a162401581830152181434e883d15a22c0c05280250056060c05486050d3a20f456888430ef2000c0c1801512c63bc40848055181e0b847fe81ff040e0f6c4c88e0b074239bc00f82ed013e03bc25f8d3b0b421bda055c005109d02a600180051c5a27ca052c0050d3a20f4553858d15a218e4091817d15821afc85581e302c20654157409d800a191435f82510ba101de00286050d3a20ec547884308e620f403b83570af901de0028aa706aa18142368f8d0e12139c5da402b805601dc00180251f7900ee002869d10762a3c08782db06c215f2015c003000a00944f98a011de2258c4bd88ab140e03ac41e884310762b442398a8f1a2600ec236840b1d3a2a4c5748ab90fca0f0c0c5811f005500962df89e7000a00940c18e2d0111009600180050d1a00945008e2d13d9009601a8089004a1a342c485bf00060014062869d107a2a9c0978ad1002a12947fe9015072a232c1578443208d023600189c68113000c0fd4081800a18fc28b8b8080f300142b1883d10762a9c54785e9025e1afc1d481b702350096002868d018a1a7414c883d1076211c5538a8f0e4a00942f4812f00ee426c036900b02fe145c7188f8080ef0014716402580060014062869d10762a3c41e8ad305321a342f588ab13d6258c718810506a20d243b7815d0d2e0a740124073951e00141c78b130dba2b1c0c484c501d101be1c7813e80ab000c02a406582be058415f40158006001400a808700f602046b6809880a7001431540158006001400a896b135e38b44db405180061b92025c005038d00fe0019008807700143358276807300141b28aab02be1e0a00cc0030031005600184d323060c2400c89bf12aa001430981e902ae20f45688aa715a60eb42c688ff1c2a04042e94013800627e2002c0130007000c2dc80b8800700e40018005002a384c0064015800601a400a80050106125403d8093007e060c0458009053a012c2df803b05d201f415e808901561d1c3ac8383068e20143c687a70572216c1958cd5016e34142fd877d0df9012e0068005800600fc0c180690dae005400280b5007602245b0804b09a6265c6b989c0809726c46b9899480771bec01d4005800a134c7ae40058b7e001201fc003002a00fc025800c809f26bc54589528097000c00a80b5007f018437d8bfe8007000c01cc01500c100a61ef8101070e04b428a82c319ad003e1849184800b00544d94003800a07740014005816a16e4001c015000602e42c48015000a027400780930106021415e8493005237ac430885f10c62d6c5cb80c501320a5c34780bd0b7e01f43278d5922c21f0c24582ad035100a6028800f800a003c00a8fab002a00a44cb8deb10c22b2c07d40298052134c400400f802a3eac0028015001e26a47938a211522265c1c486670cca02742c48a21108e2b2c3928039011e13847a180648073265c1c4888503ed003e00a800f00532184565892709a6254a007c015001e134c076400f802a003c2b18c2f1e89003e2698015132a30bc2a980cf0712050c5108843108e2e5c392807712a60a5c08a8b9e800b162400a80050126020c03d8085092601bc00780810052218442f886310ce1e6c5ad8b970e4a013c174807d15d2193c8b08693030a00e402586b104da030415184030eda083c14b81e9007d012e049808516b601f40409161174a05343c8801501061624025869519aa014c14b80988097024c5ad808500fa458401c864f0f361a4c5748ba5029a124c136804b01820e4c15184030eda083c14b808c809f16fc05c403987220a3c6fb868b0c7a014a014c081002a020c03d80b90b7e0ba401c8e250b7e01f42b684930126162435b80790d2a00a42b58df922c20fec7748811102e2d6c56887e115a61e1c41284d5029a133c0548cd505be149c3a680e71c2a02dc15c84b3076a17343454029812616fc03e80790d2a162403987990f6e204441185ed15d2193c349804f07220a3c0148df706b2014a027c6950ada38941a484c30dc60e047a8804f101a2a7466a86fd039e) (q (ReplayFast.packedGroup 6 0x82023c16b0001008601089b0807b05dc4218779107a2a9c01b899f110e26544bf89510c1203bc09a8b4b040e058c01dc2df125d00e601b800f00d20ba434e883d154e046c2898995238e26ba01bc03702ee20f45538a0f0a0e16e461d4037806a0ba434e883d154e046c28380110382003c03485190a2e2b444218473172e16240148037007200ec8e389e480771a7441e8ad109b600244df4039a38e250201bc00305d22c0c4cf899d1d4a308c560809d02a603f2014ce5f0001008e34e8aa9021100864a989812196450a007c00f016a02cc07d8154801f00040078021004627d445789a70c12169c5d189930a2626e4048905880470084011889f133e0e5c0bb4023804200a4443860902aa020415d8391007500860078179001e00dc0108023138100de01b86090d3a20ec5478039005243ba01ccd17100100de00786090d3a20ec54781b10cbe0402014c38902a900864cf90df13b60d340c680ed1d7d007e0c080bc802b197c0be400f801e02d400f80b3013e181434e883b151e30bc05c8553022a004c00c8001027a013409b84f90971003e00789c9229a003c4f689f50c0a1a7441e8ad1134e2e8c41d8a3f0a0e00044fa86051392136c4a580cd14ce12fc0238ed4801f003c4f2908d02a9003e00a889f133e437c4e08a07069a1a745d1800f107a20ec014818d154e2a3c1aa871f154a190c25740158c0a1a7441e88431076211c5688aa708e62a3c3928b03013a2b140a88015004243f200ac6050d3a20ec547884308e60544562883d15a22a9c04e8b03108e1c9400a802180ee0514010805f009600a61c48118804326f41a6838900a6023a00ac0010c0a1a7441d8a8f108611cc41e8ad1154e027458189970292012c1b0813f0a0e397c81a401183c20002007c34d0d3a2e8c41e883b108e04642908aa7151e1c941aa8c2f1bd6014c13783b88013048c31c850700c5000e1588001800202bc001868d0001000e18480150b6e0006004800300d2021c056800101160a74042849b001e077403d400f807a04aa004c009003200e4004c001000602b40348009016a0304789829d00220232004c00f1eca000c0568001001e262c14e800900f20052007c003015a0d740008009002a172c03486091e26020409f883d1086211c2868519154e2b4c5cb84730e4a039c070802105be0bcc007875d0052050415b806b052e040c1e0817f1e2206ca014c29d006e3f442f640018052000400640298006000404380ad00c205cc01440618002021c0018069010a126c15e80ad053e016c2dc807a80b7471c01ec0cf109900060008019000200e6817800300d202b436b8b6106ba0c243048f13010204fc41e8843108e144c28c8aa708e61c944d4888b01ce0384179800f0c9e00dc0654001800602b4184801500d205cc00080b5003e0234789829f0023126c0c14001800602b4184801502e600444cf8001107a05da008c003015a0d74184801500d218247898081027e20f442188470a322a9c5698001015611cc39280e70582265c00782f30c9e035a001c00303ba02ea001c003001200542e58011016625f44fa88af13261824789835d053a20f4421883b108e028c09f8bc700722a9c5cb8473147e1c9407380e1041a18fc00782f305be2f9c3b3835303de081c2f98da880230194001800902e2061c00a85cb00c2162402d889f1362262c706829d007a004427087910f3602dc0378b1d00e61ed202dc35d0012197c3048f130576055402d810f027e210c1c783910a42148c239888309f617b2032c003001205c40c380610b12129402d889f131600f4565817680b70d7400486091e260aec0aa813f107a210c41d8847071e2a9c2398a8f0e4a220c05f863f01c1000e00189f51fe213dc457897d01660d74304813f1e26211c392883d154e039c070863f001e20ec51f884308e62b4c4e480dd007201c403282a3052e0a3c02d40dd92fa3c4c42184730c1213dc45780b306ba04fc4238725107a2a9c07380e10c7e003c327801505e6035e01b80799a1a2cba007c3d304f6056c16f4003800600fc001800f00060b4403c869d105a037a03cc07900c21624817883d154e039c423872510762a3c421847315a62b2c304835d024203841608447017e05442fa407990fe03744ba896b0d3a0aec0aa883d108620ec5538473151e04d40a885b2800701e400180150b72004a03cc07902f604b203cc4a505a201842c4830906ba05dc41e88431076211c5538ad308e62a3c39280e7024203841608447017e2704688807905ad02fe1ae8053028e197c304803b017e12bc14b8070817f00ec25780390542035c0a8847080c3138c01a80bb00c201f432f8087017e035468587ea82e3050c0b8418792ea104c0aa4185853202042b44183819620f20c0c4db011905f6320868b049a0152011c4d3036226c2010c02100462b7c4414179939245340d8803482ef233c511895c82e716e400d417182aa02d20a2caa70abe2fd402540b981f62a94046403f807e02e2014c02900f5030e0c380c28053051404c4005800a00a20b4c0050391059600281bc81b300140bb40038006036200dc003003500b6001802c82c700140c9415f800a0ea20aec00507dd055e0028b8082ab00145494153800a1e520a8c00508d9053e0018efc829b00147174149800a2f320a3c0051c61) (ReplayFast.packedGroup 6 0x173c6118b9f035a10f468f40118002000c03d863900aa01b41a2850717c60042009c0030c72471c00c8012800b000c0048001017601a4042849b013201f403d863905d2005c15e91c7069a004c02d885310aa213408f82ad05562e945cb87a90ba2349c5cf81db087a01e40028082803321541ed8b9711a6107200ac0090002000c14b80bb00d201f403d81290c720ba404b80490a1a069402e885510b22e5c39281cf0e662e7c32e8661091203445cd819107020af41a683bc8027000c88b871e801f000400640098002024a001c0870003007402f801900260024001800f002a006c01a808f0102000425e853d00e100562dc80088027007c00980030605004e00485b700064164001802f000603d434e883b151e05344218b97107a2a9c0048035002a06c45d08013111e00f2004c009003f000c00f4009801200762df80030a51004e28c8361027d002600980690006002418180eb107a210c5688aa7172e11cc581802d02ba2fb428989af1362254c61181528013004c0348003060603ac41e884315a22a9c5cb8b0300422fb4004895b13ca007459a40098006002407a4021800600e2009c00300250066001802e8027025426d813a8007000c00986150049004e001803f0006006400180250026013434e88470e4a030404f883b107a1efc4218b97004604bc5cf846701f22a3c14b8ad1011a009c034849b004200a47c78345077e37dc3bc809103b606643a7843d01b2347a014c6d707160e3433640218006004c026869d107a2b4441d88470e4a00940118843172e2e7c0978467011a28fc239809f0182031c10385d10042036c2f881df071a0aa40194027818202cc0a18147029203246fb8131077d00864288a53087a0082011c003004a004c026869d108e1c9441d8a3f108611cc41e809f0182031c088863b0c7a00841c5838d0b7e02d41038b650be2023433083f9004e036a010c003052e031c00783291f1e37dc0394013808e000c00c80030026018403585c700dd000e01080310005008600182010189000e01a8589000600ac011802109a6038c4c09055107a210c5538b9712a603fc5cf846701c9008e0158003142a055c28380288043000c01089a91e4e144c0ab4003800616dc00185bf0221008600180210b6e0312010c035004201a42c4802b142a073441e8843154e2e5c083803702ae015401d8f03006a00ac50a803702ae00840e6883d154e01542c48843172e041c01d813502c2211c392883b151e0d7c16f878b01fe0a5c3328023027100ee0b0895304b60d7c257403780d200d4010802b142a073401b84d31eba000a01bc6410c7e041c41d8a8f135226e44c0838f028e057c0a481190ad100b6051859e8057026c00140238b6603a41df401d8cc2054a001c003003a16e47e54003803a017c01180350b12003c052802b002e00dc0e680030a2e1464289883d10860a5c02789b1135e2b445cb86910cc2347a00bc06100360e8417380771a76171c016914714be015c0b380168057014c00ec05f0046003c035801d011228540ab8507009612fc1f98070803b01ac02f8023003a00dc50a850701d612fc41e884307b62a9c3bc8055068a02440ed819913ca426c4c48ddf12b5008e07c8041004628540e6883d10862a9c3bc81070c7e1904540802b01e640bc077803a8057008c50a804100a200ac09f81cd10861de407c809c80a3010401181cd142a01a45408ff100a2134c4c189c1071e0552028c9811362345c08e4023808e008a020c2010047003c0888023008201841d082e70b8e17148a34041814a03e450a80eb10861de431c8641213626fc4c489e512b6126c5a582070306010411282a70e561d94033401d806a00740074023814a044409d8fd500a2158c011869d00d620ec54785c7022e018403740a5806a01a40108052814718e4767405180a2167a01ec69d10762a3c01e409d84aa222c4c0895313620d8431f803b80762d2a015ca15006a162407c85130a2e146435d888b1302254c06f90550c820a5c42383070e4a1d7c015400385d2144c28b8519111626044d7810d13620bf441e884310762cc45688aa7172e11cc51f809d18460b7c00181d3076d00de50a80368003029c000409b82de0002048cb7b0001023e0df800080af015c000408981220002040c159000101e66d180008007000c07e4077885a0002005c00b000101ce001836680e33934000406f916e0002035c0cd0001019e00181f080cb0da4000406386d60002030c319000100fe100803e8043000409e8e5e803b00046d185ff04be0dac010400f801e0c0c00790f50002003c030800f21ea00040078a15003a0bbc0668da30bfe22dc0f9892b029e02947ac822922fa00d43d7913c80c30bbc092401d801e007487a402380460c4c139401d8002003c50a83030bfe368c12f80a502da053c066809b05de2e1c25f840d0039017e3048f6480a704ec2698126809b0bf4060402386260092007c0230112003a025c001019a1c8c700403d820a0612011c00f0b6e008a01cc63901ed008e00780c50b7e2eec0114037818a055a010c0011dde0a54033400f801e008400f403387f21424159814a8043003c00c8001006a003c05a8201016203ac6d185ff107a076c0788ad102660f6c0cf400f806e00bc01c8037001e01a407c8033107a2a9c023803d0e36))) (q (ReplayFast.packedGroup 3 0x1f5c61180450842000c2898495018613c2005c001094a004403e807b05d20014045809902ea0a5c1038013002a076c005806500c6028200ac0030c7217445708224802700040018009017601a4042849b00fa01ec31c82e9000a022c04b80d504ae143408981df02ca01646c983c50552042a008c0010006002405d806900f618e41748005011601f415e80d3238e0d341c18d1500b6214c42a884d023e2e945ad8b970f46174461180a9038a0e6a002c00500020772002c005005e00040018099000a01fc1888043002a162414b807500fa01ec31c82e90176004c15e801b07420044429885510b22e945ad8b970e4a) (q (ReplayFast.packedGroup 1 0x400685b9001200040018005011601f403d80bb05d218e4034800b0106144c0b4805900da0aa415383df07c2214c42a884d000e2d6c5cb826b0f52) (ReplayFast.packedGroup 0 0xf0b7e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  intro h32 h44 h53 h56 h58 h59 h64 h84 h96 h100 h107 h113 h120 h122 h123 h125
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
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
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
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z4167,Z902,Z902⟩,(R u100 Z1775 100),Z2647⟩,⟨⟨(R u71 Z310 71),Z3908,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R u71 Z2004 71),(R Z2857 u120 120)⟩,⟨⟨(R u44 Z537 44),Z3985,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1384,(R Z2326 u125 125),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u7 Z695 7),Z4066,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,(R Z2430 u107 107),Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3826,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z953,(R (R Z1875 u5 5) u53 53),(R u113 Z2727 113)⟩,⟨⟨(R u1 Z373 1),Z3928,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z579 u108 108),(R Z4005 u53 53),(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1422 u84 84) u96 96),Z2346,Z3335⟩,⟨⟨(R u71 Z732 71),(R Z4085 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1573,Z2464,Z3579⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3861,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1051 u69 69),(R u6 Z1921 6),(R u56 Z2768 56)⟩,⟨⟨Z450,Z3947,Z450,Z450⟩,Z1307,(R u44 Z2172 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z616,Z4025,Z616,Z616⟩,(R (R Z1479 u89 89) u125 125),Z2368,Z3386⟩,⟨⟨Z792,(R Z4126 u107 107),Z792,Z792⟩,(R (R u32 Z1613 32) u64 64),(R u121 (R u113 Z2528 113) 121),Z3621⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3883,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u7 Z1962 7),(R u56 Z2812 56)⟩,⟨⟨Z487,Z3967,Z487,Z487⟩,Z1353,(R u44 Z2239 44),(R Z3235 u64 64)⟩,⟨⟨(R u6 Z653 6),(R Z4045 u84 84),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1497 32),Z2393,Z3473⟩,⟨⟨Z852,Z4145,Z852,Z852⟩,Z1710,Z2579,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,Z911,(R u100 Z1829 100),(R u56 Z2652 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3912,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1155 71),(R u56 Z2025 56),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u44 Z545 44),Z3993,(R u44 Z545 44),(R u44 Z545 44)⟩,(R u32 Z1388 32),Z2330,Z3317⟩,⟨⟨(R u7 Z704 7),Z4070,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1538 32),Z2435,Z3534⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3830,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z975,Z1883,(R u113 Z2733 113)⟩,⟨⟨Z391,Z3934,Z391,Z391⟩,(R u57 Z1232 57),Z2124,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z586,Z4011,Z586,Z586⟩,Z1428,Z2354,Z3351⟩,⟨⟨(R u32 Z745 32),(R Z4113 u107 107),(R u32 Z745 32),(R u32 Z745 32)⟩,Z1579,Z2475,Z3596⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3866,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1067 6),(R u70 Z1935 70),Z2784⟩,⟨⟨Z459,Z3951,Z459,Z459⟩,(R (R Z1318 u89 89) u122 122),Z2183,Z3200⟩,⟨⟨Z625,Z4030,Z625,Z625⟩,(R u32 Z1483 32),Z2374,Z3415⟩,⟨⟨(R u1 Z804 1),(R Z4131 u107 107),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1653 1),(R u113 Z2537 113),Z3635⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3895,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1113 7),(R u7 Z1971 7),Z2823⟩,⟨⟨Z496,Z3973,Z496,Z496⟩,(R (R Z1372 u89 89) u123 123),Z2283,Z3246⟩,⟨⟨(R u70 Z668 70),Z4049,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1512,Z2398,Z3495⟩,⟨⟨Z860,Z4150,Z860,Z860⟩,(R u100 Z1722 100),(R Z2593 u122 122),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,Z921,(R u100 Z1844 100),(R u56 Z2660 56)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3920 u107 107),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1174 32),(R Z2061 u120 120),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z564,Z3997,Z564,Z564⟩,(R u32 Z1392 32),Z2334,Z3321⟩,⟨⟨(R u71 Z717 71),Z4075,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1543 32),(R u44 Z2442 44),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1030 u5 5) u53 53),Z1895,Z2742⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3938,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1269,(R u44 Z2132 44),(R u57 Z3117 57)⟩,⟨⟨Z593,(R Z4015 u84 84),Z593,Z593⟩,Z1453,Z2359,Z3373⟩,⟨⟨(R u32 Z758 32),Z4117,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1584 u96 96),(R Z2484 u108 108),Z3612⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3875,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1074 6),(R u70 Z1944 70),Z2797⟩,⟨⟨Z468,(R Z3959 u107 107),Z468,Z468⟩,Z1322,(R u44 Z2224 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z633,(R Z4034 u84 84),Z633,Z633⟩,Z1487,Z2381,Z3441⟩,⟨⟨(R u65 Z824 65),(R Z4135 u53 53),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),(R (R Z2563 u49 49) u58 58),Z3645⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3900,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1122 7),(R u71 Z1991 71),Z2846⟩,⟨⟨(R Z522 u107 107),Z3977,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u32 Z1376 32),Z2301,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),Z4055,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1517,Z2410,Z3505⟩,⟨⟨Z870,Z4155,Z870,Z870⟩,(R u100 Z1733 100),(R (R Z2618 u49 49) u59 59),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3792,(R u65 Z33 65),(R u65 Z33 65)⟩,Z942,(R (R u100 Z1849 100) u108 108),(R u100 Z2676 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3924,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1214 u84 84) u96 96) u120 120),(R u57 Z2074 57),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R Z575 u108 108),Z4001,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1404,Z2339,Z3327⟩,⟨⟨(R u71 Z726 71),Z4081,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1550,Z2450,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1039,(R u6 Z1914 6),(R u56 Z2764 56)⟩,⟨⟨Z433,Z3943,Z433,Z433⟩,(R Z1292 u58 58),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3168⟩,⟨⟨(R Z602 u5 5),Z4021,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,Z2363,Z3380⟩,⟨⟨(R Z786 u96 96),Z4122,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 Z1609 32) u64 64),(R u121 (R u113 Z2519 113) 121),Z3616⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3879,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u70 Z1950 70),(R Z2803 u120 120)⟩,⟨⟨Z478,Z3963,Z478,Z478⟩,(R Z1345 u59 59),(R u44 Z2230 44),Z3225⟩,⟨⟨(R u6 Z647 6),(R Z4040 u84 84),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1492 32),Z2386,Z3465⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4140,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,(R u113 (R u65 Z1685 65) 113),(R u113 Z2568 113),Z3689⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3904,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R u71 Z1999 71),(R Z2853 u120 120)⟩,⟨⟨Z527,(R Z3981 u84 84),Z527,Z527⟩,(R u32 Z1380 32),Z2311,Z3291⟩,⟨⟨Z686,Z4060,Z686,Z686⟩,(R Z1529 u96 96),Z2418,Z3512⟩,⟨⟨(R Z892 u84 84),(R Z4160 u53 53),(R Z892 u84 84),(R Z892 u84 84)⟩,Z1760,(R u113 Z2624 113),Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,(R u100 Z1778 100),(R u56 Z2648 56)⟩,⟨⟨(R u71 Z311 71),Z3909,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z2005,(R u56 Z2862 56)⟩,⟨⟨(R u44 Z540 44),Z3986,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1385,(R (R Z2327 u105 105) u125 125),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u7 Z697 7),(R Z4067 u107 107),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1535 32),(R Z2431 u107 107),Z3522⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3827,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z972,(R (R Z1876 u5 5) u53 53),Z2729⟩,⟨⟨(R u1 Z379 1),(R Z3929 u53 53),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R u57 Z2083 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z580,(R Z4006 u53 53),Z580,Z580⟩,(R (R Z1423 u84 84) u96 96),Z2348,Z3337⟩,⟨⟨Z735,Z4087,Z735,Z735⟩,Z1575,Z2469,Z3589⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3862,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1053 u69 69),(R u6 Z1923 6),Z2770⟩,⟨⟨Z451,Z3948,Z451,Z451⟩,Z1309,(R u44 Z2175 44),(R Z3182 u64 64)⟩,⟨⟨Z618,Z4026,Z618,Z618⟩,(R (R Z1480 u89 89) u125 125),Z2369,Z3388⟩,⟨⟨(R u1 Z795 1),(R (R Z4127 u53 53) u107 107),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1644 1),(R u121 (R u113 Z2529 113) 121),Z3623⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3884,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u7 Z1965 7),(R u56 Z2813 56)⟩,⟨⟨Z490,Z3968,Z490,Z490⟩,Z1354,(R u44 Z2242 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u70 Z661 70),(R Z4046 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2394,Z3488⟩,⟨⟨Z854,Z4146,Z854,Z854⟩,(R Z1715 u36 36),Z2580,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,Z913,(R u100 Z1837 100),(R u56 Z2654 56)⟩,⟨⟨Z315,Z3917,Z315,Z315⟩,(R u71 Z1156 71),(R Z2033 u36 36),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z554,Z3994,Z554,Z554⟩,Z1389,Z2331,Z3318⟩,⟨⟨(R u7 Z706 7),Z4071,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1539 32),(R u44 Z2436 44),Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3832,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z976,Z1886,Z2736⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),Z2126,(R u57 Z3106 57)⟩,⟨⟨Z587,Z4012,Z587,Z587⟩,Z1450,Z2356,Z3352⟩,⟨⟨(R u32 Z749 32),Z4114,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1581 u96 96),Z2477,Z3602⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3868,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2787⟩,⟨⟨Z460,Z3952,Z460,Z460⟩,(R (R Z1319 u89 89) u122 122),Z2185,Z3204⟩,⟨⟨(R Z627 u69 69),Z4031,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1484 32),Z2377,Z3417⟩,⟨⟨(R u1 Z806 1),Z4132,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1655 1),Z2541,Z3641⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3896,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1116 7),(R u7 Z1976 7),Z2824⟩,⟨⟨Z501,Z3974,Z501,Z501⟩,(R Z1373 u123 123),Z2297,Z3247⟩,⟨⟨(R u70 Z670 70),Z4052,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1513,Z2399,Z3498⟩,⟨⟨Z863,Z4151,Z863,Z863⟩,Z1727,Z2594,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,Z924,(R (R u100 Z1846 100) u108 108),Z2662⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3921,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u56 Z1176 56),(R u57 Z2067 57),(R u57 Z2924 57)⟩,⟨⟨Z565,Z3998,Z565,Z565⟩,(R u32 Z1393 32),Z2335,Z3323⟩,⟨⟨(R u71 Z720 71),Z4076,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1544 32),Z2444,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,(R Z1900 u69 69),(R u113 Z2745 113)⟩,⟨⟨Z421,Z3939,Z421,Z421⟩,Z1270,(R Z2142 u58 58),(R u57 Z3118 57)⟩,⟨⟨Z596,Z4016,Z596,Z596⟩,Z1456,Z2360,Z3375⟩,⟨⟨Z761,(R Z4118 u53 53),Z761,Z761⟩,(R Z1585 u96 96),(R Z2486 u108 108),Z3613⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3876,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1076 6),(R u70 Z1946 70),(R Z2800 u120 120)⟩,⟨⟨Z469,(R Z3960 u107 107),Z469,Z469⟩,Z1324,(R u44 Z2226 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u6 Z635 6),(R Z4037 u84 84),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1488,Z2382,Z3443⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4137,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,(R u113 (R u65 Z1676 65) 113),(R (R Z2565 u49 49) u58 58),Z3651⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3901,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2847⟩,⟨⟨(R Z524 u107 107),Z3978,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1377,Z2302,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4056,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1525,Z2411,Z3508⟩,⟨⟨Z876,Z4156,Z876,Z876⟩,Z1736,(R Z2619 u59 59),Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z945 u84 84),(R (R u100 Z1850 100) u108 108),(R u100 Z2681 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3925,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u57 Z2076 57),Z3052⟩,⟨⟨(R Z576 u108 108),Z4002,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1405,Z2341,Z3328⟩,⟨⟨(R u71 Z727 71),Z4082,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1560,(R u44 Z2453 44),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,(R u6 Z1915 6),(R u56 Z2765 56)⟩,⟨⟨Z437,Z3944,Z437,Z437⟩,(R Z1293 u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3178⟩,⟨⟨Z610,(R Z4022 u107 107),Z610,Z610⟩,(R (R Z1476 u89 89) u125 125),Z2365,Z3382⟩,⟨⟨(R Z789 u96 96),(R Z4123 u107 107),(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 Z1610 32) u64 64),(R u121 (R u113 Z2522 113) 121),Z3617⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3880,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),(R u70 Z1951 70),(R Z2805 u120 120)⟩,⟨⟨Z480,Z3964,Z480,Z480⟩,(R Z1346 u59 59),(R u44 Z2233 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),(R Z4041 u84 84),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1493 32),Z2388,Z3467⟩,⟨⟨Z845,Z4141,Z845,Z845⟩,Z1693,(R u113 Z2570 113),Z3690⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3905 u84 84),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R u71 Z2000 71),(R Z2854 u120 120)⟩,⟨⟨Z528,(R Z3982 u84 84),Z528,Z528⟩,(R u32 Z1381 32),Z2317,Z3293⟩,⟨⟨(R u7 Z688 7),Z4061,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1530 u96 96),Z2422,Z3515⟩,⟨⟨(R Z894 u84 84),(R Z4161 u53 53),(R Z894 u84 84),(R Z894 u84 84)⟩,Z1763,(R u113 Z2632 113),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,Z905,(R Z1798 u107 107),Z2649⟩,⟨⟨(R u71 Z312 71),Z3910,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z2011,(R u56 Z2863 56)⟩,⟨⟨(R u44 Z542 44),Z3987,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u32 Z1386 32),(R (R Z2328 u105 105) u125 125),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u7 Z700 7),Z4068,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1536 32),(R Z2433 u107 107),Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3828,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z973,Z1880,Z2730⟩,⟨⟨(R u1 Z385 1),(R Z3930 u53 53),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1229 57),Z2117,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z583,Z4009,Z583,Z583⟩,(R (R Z1426 u84 84) u96 96),Z2351,Z3339⟩,⟨⟨Z739,Z4088,Z739,Z739⟩,Z1576,Z2470,Z3591⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3863,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R u6 Z1924 6),Z2771⟩,⟨⟨Z454,Z3949,Z454,Z454⟩,Z1312,(R u44 Z2177 44),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z619,(R Z4027 u53 53),Z619,Z619⟩,Z1481,Z2371,Z3390⟩,⟨⟨(R u1 Z798 1),(R Z4129 u107 107),(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1647 1),(R u121 (R u113 Z2531 113) 121),Z3632⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3885,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1105,(R u7 Z1967 7),(R u56 Z2814 56)⟩,⟨⟨Z493,(R Z3969 u53 53),Z493,Z493⟩,(R (R Z1370 u89 89) u123 123),Z2276,(R Z3237 u59 59)⟩,⟨⟨(R u70 Z664 70),(R Z4047 u84 84),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,Z2395,Z3489⟩,⟨⟨Z856,Z4147,Z856,Z856⟩,(R u100 Z1720 100),Z2583,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3783,(R u65 Z23 65),(R u65 Z23 65)⟩,Z916,(R u100 Z1838 100),Z2656⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3918,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,(R u100 Z2042 100),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z556,(R Z3995 u107 107),Z556,Z556⟩,Z1390,Z2332,Z3319⟩,⟨⟨Z709,(R Z4072 u53 53),Z709,Z709⟩,(R u32 Z1540 32),Z2437,Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z977,Z1889,(R u113 Z2738 113)⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),(R u44 Z2128 44),(R u57 Z3111 57)⟩,⟨⟨Z590,Z4013,Z590,Z590⟩,Z1451,Z2357,Z3353⟩,⟨⟨(R u32 Z751 32),Z4115,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1582 u96 96),(R Z2482 u108 108),Z3606⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3873,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1071 6),(R u70 Z1940 70),Z2788⟩,⟨⟨Z463,Z3957,Z463,Z463⟩,(R (R Z1320 u89 89) u122 122),Z2188,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z628 u69 69),(R Z4032 u84 84),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1485 32),Z2379,Z3424⟩,⟨⟨(R u1 Z809 1),Z4133,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1661 u49 49),Z2560,Z3642⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3897,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1118 7),(R u7 Z1978 7),(R Z2832 u53 53)⟩,⟨⟨Z503,Z3975,Z503,Z503⟩,(R (R Z1374 u89 89) u123 123),Z2298,Z3257⟩,⟨⟨(R u70 Z673 70),(R Z4053 u107 107),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1514,Z2401,Z3500⟩,⟨⟨Z866,Z4152,Z866,Z866⟩,(R u100 Z1730 100),(R (R Z2615 u49 49) u59 59),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R (R u100 Z1847 100) u108 108),(R u56 Z2665 56)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3922,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u56 (R u32 Z1178 32) 56),(R u57 Z2070 57),(R u57 Z2925 57)⟩,⟨⟨Z567,Z3999,Z567,Z567⟩,(R u32 Z1394 32),Z2336,Z3324⟩,⟨⟨(R u71 Z721 71),Z4079,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1547,(R u44 Z2446 44),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,(R Z1901 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z424,Z3940,Z424,Z424⟩,Z1274,Z2161,(R u57 Z3124 57)⟩,⟨⟨Z599,Z4017,Z599,Z599⟩,Z1457,Z2361,Z3376⟩,⟨⟨Z772,Z4120,Z772,Z772⟩,(R u32 Z1589 32),(R Z2487 u108 108),Z3614⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3877,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1077 6),(R u70 Z1947 70),(R Z2801 u120 120)⟩,⟨⟨Z472,Z3961,Z472,Z472⟩,Z1339,(R u44 Z2227 44),(R Z3210 u122 122)⟩,⟨⟨(R u6 Z638 6),(R (R Z4038 u84 84) u107 107),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1490,Z2383,Z3445⟩,⟨⟨(R u65 Z830 65),Z4138,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1679 65),(R (R Z2566 u49 49) u58 58),Z3663⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3902,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),(R u71 Z1994 71),Z2849⟩,⟨⟨(R Z525 u107 107),Z3979,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1378,Z2304,(R Z3261 u125 125)⟩,⟨⟨(R u70 Z679 70),Z4057,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1526,Z2412,Z3509⟩,⟨⟨Z880,Z4157,Z880,Z880⟩,Z1744,(R (R Z2620 u49 49) u59 59),Z3746⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,(R Z947 u84 84),(R (R u100 Z1851 100) u108 108),(R u100 Z2687 100)⟩,⟨⟨Z368,Z3926,Z368,Z368⟩,(R u57 Z1220 57),(R u57 Z2078 57),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z577 u108 108),Z4003,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1411,Z2343,Z3331⟩,⟨⟨(R u71 Z729 71),Z4083,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1571,(R Z2459 u64 64),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1045,(R u6 Z1918 6),(R u56 Z2766 56)⟩,⟨⟨Z440,(R Z3945 u84 84),Z440,Z440⟩,(R Z1294 u58 58),(R (R Z2168 u105 105) u122 122),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z612,Z4023,Z612,Z612⟩,(R (R Z1477 u89 89) u125 125),Z2366,Z3384⟩,⟨⟨(R Z790 u96 96),(R Z4124 u107 107),(R Z790 u96 96),(R Z790 u96 96)⟩,(R (R u32 Z1611 32) u64 64),(R u121 (R u113 Z2523 113) 121),Z3619⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3881,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),Z1952,Z2806⟩,⟨⟨Z481,Z3965,Z481,Z481⟩,(R Z1347 u59 59),(R u44 Z2235 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4042 u84 84),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1494 32),Z2390,Z3470⟩,⟨⟨Z847,(R Z4142 u53 53),Z847,Z847⟩,Z1699,(R u113 Z2571 113),Z3691⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3906 u84 84),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u71 Z2002 71),(R Z2855 u120 120)⟩,⟨⟨(R u44 Z534 44),Z3983,(R u44 Z534 44),(R u44 Z534 44)⟩,(R u32 Z1382 32),(R (R Z2323 u105 105) u125 125),Z3296⟩,⟨⟨(R u7 Z691 7),Z4062,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1531 u96 96),Z2424,Z3517⟩,⟨⟨(R Z895 u84 84),Z4165,(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1768 u36 36),(R u113 Z2633 113),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3776,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z907,(R u100 Z1828 100),Z2651⟩,⟨⟨(R u71 Z313 71),Z3911,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),(R u56 Z2019 56),(R u56 Z2869 56)⟩,⟨⟨(R u44 Z543 44),Z3988,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u32 Z1387 32),Z2329,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨(R u7 Z701 7),Z4069,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1537 32),(R Z2434 u107 107),Z3531⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3829,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z974,Z1881,(R u113 Z2732 113)⟩,⟨⟨(R u1 Z386 1),Z3933,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1231 57),(R u44 Z2119 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z584,Z4010,Z584,Z584⟩,(R (R Z1427 u84 84) u96 96),Z2353,Z3341⟩,⟨⟨(R u32 Z742 32),Z4089,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1578,Z2471,Z3593⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3864,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R u6 Z1925 6),(R Z2778 u53 53)⟩,⟨⟨Z457,Z3950,Z457,Z457⟩,(R (R Z1317 u89 89) u122 122),Z2181,Z3198⟩,⟨⟨Z622,Z4029,Z622,Z622⟩,(R u32 Z1482 32),Z2372,Z3410⟩,⟨⟨(R u1 Z800 1),(R Z4130 u107 107),(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1649 1),(R u121 (R u113 Z2532 113) 121),Z3633⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3886,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1110,(R u7 Z1968 7),(R u56 Z2815 56)⟩,⟨⟨Z495,(R Z3970 u53 53),Z495,Z495⟩,(R (R Z1371 u89 89) u123 123),Z2280,Z3245⟩,⟨⟨(R u70 Z667 70),Z4048,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1506,Z2396,Z3491⟩,⟨⟨Z858,(R Z4148 u53 53),Z858,Z858⟩,(R u100 Z1721 100),Z2586,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,Z919,(R u100 Z1841 100),(R u56 Z2658 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3919 u107 107),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u56 (R u32 Z1172 32) 56),(R u100 Z2048 100),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z559,(R Z3996 u107 107),Z559,Z559⟩,Z1391,Z2333,Z3320⟩,⟨⟨(R u71 Z714 71),Z4074,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1541 32),Z2439,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1027 u5 5) u53 53),Z1892,(R u113 Z2739 113)⟩,⟨⟨(R u65 Z405 65),Z3937,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1237,(R u44 Z2130 44),(R u57 Z3112 57)⟩,⟨⟨Z592,Z4014,Z592,Z592⟩,Z1452,Z2358,Z3372⟩,⟨⟨(R u32 Z755 32),Z4116,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1583 u96 96),(R Z2483 u108 108),Z3610⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3874,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1073 6),(R u70 Z1941 70),Z2796⟩,⟨⟨Z466,Z3958,Z466,Z466⟩,(R Z1321 u122 122),(R Z2196 u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z631 u69 69),(R Z4033 u84 84),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1486,Z2380,Z3425⟩,⟨⟨(R u65 Z821 65),Z4134,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),(R (R Z2562 u49 49) u58 58),Z3644⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3898,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R u71 Z1988 71),Z2843⟩,⟨⟨Z506,Z3976,Z506,Z506⟩,Z1375,Z2299,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z674 70),Z4054,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1516,Z2404,Z3501⟩,⟨⟨Z868,(R Z4153 u53 53),Z868,Z868⟩,(R u100 Z1731 100),(R (R Z2616 u49 49) u59 59),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3791,(R u65 Z32 65),(R u65 Z32 65)⟩,Z939,(R u100 Z1848 100),Z2675⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3923,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u56 (R u32 Z1181 32) 56),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨Z570,Z4000,Z570,Z570⟩,Z1395,Z2337,Z3325⟩,⟨⟨(R u71 Z723 71),(R Z4080 u107 107),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1549,(R u44 Z2448 44),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,(R u6 Z1912 6),Z2753⟩,⟨⟨Z431,Z3942,Z431,Z431⟩,(R Z1291 u58 58),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3158⟩,⟨⟨(R Z601 u5 5),Z4018,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1462,Z2362,Z3378⟩,⟨⟨Z778,Z4121,Z778,Z778⟩,(R u32 Z1608 32),(R u121 (R u113 Z2516 113) 121),Z3615⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3878,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1079,(R u70 Z1949 70),(R Z2802 u120 120)⟩,⟨⟨Z474,Z3962,Z474,Z474⟩,(R Z1344 u59 59),(R u44 Z2229 44),Z3211⟩,⟨⟨(R u6 Z642 6),(R Z4039 u84 84),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1491,Z2385,Z3446⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4139,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,(R u113 (R u65 Z1682 65) 113),(R Z2567 u58 58),Z3670⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3903,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u71 Z1997 71),Z2850⟩,⟨⟨(R Z526 u107 107),Z3980,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1379,Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z682,(R Z4058 u53 53),Z682,Z682⟩,(R Z1528 u96 96),Z2416,Z3510⟩,⟨⟨Z889,(R Z4159 u53 53),Z889,Z889⟩,Z1746,(R u113 Z2623 113),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3825,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z952,Z1852,(R (R Z2695 u84 84) u120 120)⟩,⟨⟨(R u1 Z370 1),Z3927,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),(R u57 Z2080 57),Z3096⟩,⟨⟨(R Z578 u108 108),Z4004,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1417,Z2345,Z3333⟩,⟨⟨(R u71 Z730 71),Z4084,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1572,Z2463,Z3578⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,Z1048,(R u6 Z1920 6),(R u56 Z2767 56)⟩,⟨⟨Z443,(R Z3946 u84 84),Z443,Z443⟩,(R Z1295 u58 58),(R (R Z2169 u108 108) u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z613,Z4024,Z613,Z613⟩,(R Z1478 u125 125),Z2367,Z3385⟩,⟨⟨(R Z791 u96 96),(R Z4125 u107 107),(R Z791 u96 96),(R Z791 u96 96)⟩,(R (R u32 Z1612 32) u64 64),(R u121 (R u113 Z2525 113) 121),Z3620⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3882,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1100 70),Z1958,(R u56 Z2811 56)⟩,⟨⟨Z484,Z3966,Z484,Z484⟩,(R Z1348 u59 59),(R u44 Z2236 44),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),(R (R Z4043 u53 53) u84 84),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1496 32),Z2392,Z3472⟩,⟨⟨Z849,Z4144,Z849,Z849⟩,Z1701,(R u113 Z2577 113),Z3696⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3907,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u71 Z2003 71),(R Z2856 u120 120)⟩,⟨⟨(R u44 Z536 44),Z3984,(R u44 Z536 44),(R u44 Z536 44)⟩,Z1383,(R (R Z2325 u105 105) u125 125),Z3302⟩,⟨⟨(R u7 Z694 7),Z4063,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1533 u96 96),(R Z2429 u107 107),Z3519⟩,⟨⟨Z898,Z4166,Z898,Z898⟩,(R u100 Z1773 100),(R Z2645 u123 123),Z3761⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
