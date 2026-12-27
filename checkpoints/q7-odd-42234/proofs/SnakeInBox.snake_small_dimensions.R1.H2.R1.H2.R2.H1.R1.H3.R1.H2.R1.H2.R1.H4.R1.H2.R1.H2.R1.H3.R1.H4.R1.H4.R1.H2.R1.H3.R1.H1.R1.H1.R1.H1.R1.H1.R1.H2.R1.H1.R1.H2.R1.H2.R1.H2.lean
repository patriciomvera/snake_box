import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 102265856147496) (lf 56627600613411) (lf 56627600613411)) (lf 46734143692867) (lf 1585320401323032608)) (node (node (lf 647175) (lf 3473749) (lf 647175) (lf 647175)) (node (lf 15906218149) (lf 1785962) (lf 15906218149) (lf 15906218149)) (lf 14832738507) (lf 13429734148749316948012)) (node (node (lf 10256777031044682629126) (lf 3391869) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 104465954029718) (lf 1531274456545771540) (lf 140754200363224)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 16980091067) (lf 68725718556749) (lf 3449251))) (node (node (node (lf 303109) (lf 3277113) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 14631206964) (lf 26940786647049) (lf 26940786647049)) (lf 56630151028807) (lf 9445746397716005191888)) (node (node (lf 139273) (lf 3318163) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 16107044970) (lf 16040468655) (lf 16040468655)) (lf 7449731147) (lf 69826572574799)) (node (node (lf 31337759301641) (lf 139269) (lf 31337759301641) (lf 31337759301641)) (lf 12416622745) (lf 1540278906820018198) (lf 140754468831452)) (node (node (lf 4228112411) (lf 16912539772) (lf 4228112411) (lf 4228112411)) (lf 69823216705567) (lf 123709890928797) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3178821) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 136351925076026) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477224663142154248) (lf 196819964190790)) (node (node (lf 82814444134824463330082835) (lf 3441003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702697) (lf 62127843434573) (lf 62129856946257)) (node (node (lf 119309428007049) (lf 14362001413) (lf 119309428007049) (lf 119309428007049)) (lf 136901614182553) (lf 123709622509721) (lf 1153061708313116862)) (node (node (lf 8191210140627843104918) (lf 14362484822) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325167) (lf 12913153249393488019486) (lf 3473689))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094009387) (lf 14227914836) (lf 4094009387) (lf 4094009387)) (lf 1486246156383641666) (lf 1117024664621220008)) (node (node (lf 99516071190675) (lf 3391859) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 123709085556937) (lf 9445818464107210014928)) (node (node (lf 120407194820755) (lf 17046683653) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 9150593986187843240088) (lf 17249050849)) (node (node (lf 3422855203) (lf 17046839422) (lf 3422855203) (lf 3422855203)) (lf 17248526497) (lf 140202699612319) (lf 3391779)))) (node (node (node (node (lf 286727) (lf 3309867) (lf 286727) (lf 286727)) (node (lf 10847144904496058220550) (lf 14631108648) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 11953868501719538221060) (lf 123710025212065)) (node (node (lf 9961593105864873607174) (lf 3408215) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 17047437438) (lf 3288719399) (lf 3288719399)) (lf 15906513101) (lf 16175177901)) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (lf 104465954029718) (lf 121510599237781) (lf 1153058409375531192)) (node (node (lf 12684894365) (lf 1785991) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 12839492372788570325020) (lf 3383707))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 131953475846196) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 1187977) (lf 3440993) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 100949364644900102929465414) (lf 61030076833839)) (node (node (lf 10330428900450345598996) (lf 10200743941) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 2039993) (lf 119311441649815) (lf 1153060608667254972)) (node (node (lf 6375858207) (lf 10201735192) (lf 6375858207) (lf 6375858207)) (lf 12819325087) (lf 139103053717661) (lf 3522835))) (node (node (node (lf 6198790635083801870468) (lf 3342661) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438613270563) (lf 117661166649416) (lf 32438613270563) (lf 32438613270563)) (lf 128107668906183) (lf 1612349146650951718)) (node (node (lf 84672462880915) (lf 3244397) (lf 84672462880915) (lf 84672462880915)) (lf 16174686381) (lf 53331750395977) (lf 13577312605488510795824)) (node (node (lf 7969822186296669536392) (lf 15033171973) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638710399003) (lf 123709622493385) (lf 17249067261)) (node (node (lf 53328528777241) (lf 15033573472) (lf 53328528777241) (lf 53328528777241)) (lf 12819341473) (lf 123710025195727) (lf 3195163))) (node (node (node (lf 1286277) (lf 3178833) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 138552693194836) (lf 7315267629) (lf 7315267629)) (lf 5436448843) (lf 1630363545496281130)) (node (node (lf 117110136283283) (lf 3539315) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782372) (lf 8265082710607389065360) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 1187975) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 122610379350171) (lf 17248952545)) (node (node (lf 10699336765825203077155) (lf 109961363914776) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 1153025970829394080) (lf 9371954918371161129118) (lf 3195173)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 14295834821) (lf 141302345490641)) (node (node (lf 1302663) (lf 3539287) (lf 1302663) (lf 1302663)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 8707854109071898132676) (lf 16980484269)) (node (node (lf 14429708439) (lf 3408255) (lf 14429708439) (lf 14429708439)) (lf 66524279119913) (lf 118761551593620) (lf 208915598770268)) (node (node (lf 14832607389) (lf 1106022) (lf 14832607389) (lf 14832607389)) (lf 16980091061) (lf 123709890977949) (lf 3178765))) (node (node (node (lf 319495) (lf 3162431) (lf 319495) (lf 319495)) (node (lf 128104447402149) (lf 109963645616186) (lf 128104447402149) (lf 128104447402149)) (lf 117661570228358) (lf 1908901)) (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 16040730831) (lf 69826438291503)) (node (node (lf 88520954929301) (lf 12080021509) (lf 88520954929301) (lf 88520954929301)) (lf 12416622761) (lf 999917878962077846) (lf 210015244632126)) (node (node (lf 12819112095) (lf 12080783412) (lf 12819112095) (lf 12819112095)) (lf 2089151) (lf 1826911) (lf 3277077))) (node (node (node (lf 368657) (lf 3375433) (lf 368657) (lf 368657)) (node (lf 58827831861283) (lf 13422641224) (lf 58827831861283) (lf 58827831861283)) (lf 8560226109437932765320) (lf 16175145129)) (node (node (lf 46732801122323) (lf 3342703) (lf 46732801122323) (lf 46732801122323)) (lf 3557187619) (lf 101553310987325458780586000) (lf 132507192107217)) (node (node (lf 32437673631771) (lf 868357) (lf 32437673631771) (lf 32437673631771)) (lf 34638576115739) (lf 119311307448473) (lf 141304358904033)) (node (node (lf 123705863954585) (lf 1187946) (lf 123705863954585) (lf 123705863954585)) (lf 12819243169) (lf 140202833862871) (lf 3522845))) (node (node (node (lf 1679517) (lf 3162451) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 14362132566) (lf 11879686315) (lf 11879686315)) (lf 5436448837) (lf 68727060930667)) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (lf 11363464596172608667668) (lf 5704933395) (lf 2039929)) (node (node (lf 2214830101) (lf 11275395112) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 120960977551514) (lf 3195139)) (node (node (lf 10773096719422698307588) (lf 123155503644696) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 5033730115) (lf 53332690051153) (lf 3211559)))) (node (node (node (node (lf 9798992004) (lf 3506485) (lf 9798992004) (lf 9798992004)) (node (lf 31339370061863) (lf 102266661453876) (lf 31339370061863) (lf 31339370061863)) (lf 43435608825923) (lf 123709890961569)) (node (node (lf 1695903) (lf 3342685) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 16107044966) (lf 7449600047) (lf 7449600047)) (lf 6376005711) (lf 69826572574827)) (node (node (lf 13745439023113) (lf 3539327) (lf 13745439023113) (lf 13745439023113)) (lf 1405189058262892568) (lf 52232641470535) (lf 1711436585126035516)) (node (node (lf 2214846487) (lf 16107233392) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 139103053766861) (lf 3293453))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 123157785346106) (lf 128104984289445) (lf 128104984289445)) (lf 1477224663142154308) (lf 15906709669)) (node (node (lf 5570207763) (lf 3506535) (lf 5570207763) (lf 5570207763)) (lf 11216124826914795126800) (lf 14966972615) (lf 131957436039342)) (node (node (lf 119307280507017) (lf 13422362629) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280857) (lf 136903762043093) (lf 140203773386943)) (node (node (lf 14966579355) (lf 13422960712) (lf 14966579355) (lf 14966579355)) (lf 12819325087) (lf 69825498701903) (lf 3277079))) (node (node (node (lf 630789) (lf 3490121) (lf 630789) (lf 630789)) (node (lf 11678351531) (lf 139651399532616) (lf 11678351531) (lf 11678351531)) (lf 1663051) (lf 136905372803273)) (node (node (lf 46732801187861) (lf 3457393) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 132505178595533) (lf 132507057856689)) (node (node (lf 120407194837147) (lf 16643981317) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455803985946) (lf 136904298930329) (lf 141304224751841)) (node (node (lf 15100813465) (lf 16644186232) (lf 15100813465) (lf 15100813465)) (lf 12685090977) (lf 122610245099727) (lf 3211553))) (node (node (node (lf 385041) (lf 3342675) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 7315497029) (lf 68726792478765)) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 1744981) (lf 25233924152)) (node (node (lf 6241361941) (lf 12483354682) (lf 6241361941) (lf 6241361941)) (lf 11658617006051033448476) (lf 68725987057749) (lf 3285391)) (node (node (lf 12148088997) (lf 136349643374616) (lf 12148088997) (lf 12148088997)) (lf 5570650179) (lf 1585320401457348688) (lf 3408169))))) (node (node (node (node (node (lf 286725) (lf 3195179) (lf 286725) (lf 286725)) (node (lf 56628003282983) (lf 109962437656616) (lf 56628003282983) (lf 56628003282983)) (lf 46734412128323) (lf 123710025212121)) (node (node (lf 385055) (lf 3490133) (lf 385055) (lf 385055)) (node (lf 15906349229) (lf 16107913328) (lf 15906349229) (lf 15906349229)) (lf 15906480331) (lf 13429788191944845393964)) (node (node (lf 10268893331) (lf 3416479) (lf 10268893331) (lf 10268893331)) (lf 12752191654) (lf 1531270608053633044) (lf 140754200363192)) (node (node (lf 12684861595) (lf 14362001415) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 68725718556701) (lf 3482023))) (node (node (node (lf 565253) (lf 3309881) (lf 565253) (lf 565253)) (node (lf 31338833158153) (lf 123157382692916) (lf 31338833158153) (lf 31338833158153)) (lf 56630687899719) (lf 8302034753247350751392)) (node (node (lf 270353) (lf 3342687) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 16643981418) (lf 11745452199) (lf 11745452199)) (lf 6375989319) (lf 69826572574767)) (node (node (lf 18143619751945) (lf 1187845) (lf 18143619751945) (lf 18143619751945)) (lf 16711622837) (lf 1540282755446259734) (lf 140754468831420)) (node (node (lf 6375596059) (lf 17046683655) (lf 6375596059) (lf 6375596059)) (lf 1432179320012783646) (lf 139103322218701) (lf 3260687))) (node (node (node (lf 79791760533807327459983364) (lf 3195205) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142137864) (lf 196819964190758)) (node (node (lf 10134659219) (lf 3457387) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 53331750412361) (lf 62129856946225)) (node (node (lf 6789122479188201341064) (lf 14362386518) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 136903762043081) (lf 140203706269886)) (node (node (lf 1318945) (lf 1785873) (lf 1318945) (lf 1318945)) (lf 17114325151) (lf 12913288357932668928030) (lf 3490073))) (node (node (node (lf 1286289) (lf 3457357) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 14227947604) (lf 7315234859) (lf 7315234859)) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 117108257235091) (lf 3424627) (lf 117108257235091) (lf 117108257235091)) (lf 33538930286613) (lf 132505178579145) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 17046741118) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 9150562459341049888920) (lf 141303956250849)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 855787295642878112) (lf 140202699579599) (lf 3424547)))) (node (node (node (node (lf 548871) (lf 3178801) (lf 548871) (lf 548871)) (node (lf 10847144907794593103878) (lf 123156577386536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 11953868503918561476612) (lf 123710025179345)) (node (node (lf 1302673) (lf 3424599) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 15033221216) (lf 4228259887) (lf 4228259887)) (lf 14832738501) (lf 139104396091597)) (node (node (lf 14429659287) (lf 3539325) (lf 14429659287) (lf 14429659287)) (lf 12752044182) (lf 121510330671253) (lf 1153058409375531192)) (node (node (lf 14832378013) (lf 15033171975) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 123709890978005) (lf 3178761))) (node (node (node (lf 1613957) (lf 3506491) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145800) (lf 136351522422836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 98531217821735768159698950) (lf 9445746396616225063072)) (node (node (lf 1319057) (lf 3473761) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 14027448523) (lf 69826438324303)) (node (node (lf 10330428896601853558792) (lf 10201636888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416524441) (lf 122060287959238) (lf 2089087)) (node (node (lf 86441664369572614550798358) (lf 11274616849) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 17114325179) (lf 8265136760400524181660) (lf 3178773))) (node (node (node (lf 7379382255801213173892) (lf 3211591) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 14631370824) (lf 58827831877675) (lf 58827831877675)) (lf 119311039013061) (lf 1612349146650951718)) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (lf 16174686377) (lf 62127843418185) (lf 1657386792661942320)) (node (node (lf 7969822190145161576584) (lf 15033475168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064487979) (lf 136904298930389) (lf 141304358969585)) (node (node (lf 10625473221738958618640) (lf 835601) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17248542909) (lf 140202833862875) (lf 3244315))) (node (node (node (lf 1417349) (lf 3211601) (lf 1417349) (lf 1417349)) (node (lf 4094009381) (lf 139652204838996) (lf 4094009381) (lf 4094009381)) (lf 5167996997) (lf 1630362445917274154)) (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608782356) (lf 8855446076609906966672) (lf 9445818463007429755056)) (node (node (lf 2214830107) (lf 10200743943) (lf 2214830107) (lf 2214830107)) (lf 33539064504365) (lf 122060556427466) (lf 9482770506747171700960)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 1153025970560958624) (lf 9371954918370892693662) (lf 3227941)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391797) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 136350717116456) (lf 26940786663461) (lf 26940786663461)) (lf 14295867589) (lf 123710025113761)) (node (node (lf 1433735) (lf 3178845) (lf 1433735) (lf 1433735)) (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 1695823) (lf 1135039063399170220)) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279119897) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 8117414157133615939732) (lf 868359) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16980091053) (lf 121510733455565) (lf 3195149))) (node (node (node (lf 581639) (lf 3211583) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 116560715481146) (lf 128104984289447) (lf 128104984289447)) (lf 1646665) (lf 1941701)) (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688745) (lf 139654889193596) (lf 62125695688745) (lf 62125695688745)) (lf 13893198023) (lf 110620845065368920025317422)) (node (node (lf 101715094462613) (lf 12080685108) (lf 101715094462613) (lf 101715094462613)) (lf 12416622745) (lf 122060220711062) (lf 210015244501054)) (node (node (lf 14966595743) (lf 12482723857) (lf 14966595743) (lf 14966595743)) (lf 17114325167) (lf 53332690001999) (lf 3162391))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (node (lf 10994520702001000833058) (lf 131954818023496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262138234951729288) (lf 16712016073)) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 101553901283135817486237712) (lf 132507192107185)) (node (node (lf 10404224882845128286226) (lf 1089642) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576050203) (lf 136903762026649) (lf 17249067249)) (node (node (lf 15100813471) (lf 16107044881) (lf 15100813471) (lf 15100813471)) (lf 17248542897) (lf 123710025162911) (lf 3440927))) (node (node (node (lf 1679533) (lf 3195219) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 14362165334) (lf 11611234469) (lf 11611234469)) (lf 6241787981) (lf 62129722712141)) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447573) (lf 5839151171) (lf 3080313)) (node (node (lf 4093911069) (lf 12080021511) (lf 4093911069) (lf 4093911069)) (lf 68723570860061) (lf 122060489179290) (lf 3219847)) (node (node (lf 10773132750418740527108) (lf 10201382936) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5570601027) (lf 53332690051105) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 109963242962996) (lf 26940786663433) (lf 26940786663433)) (lf 47833655337027) (lf 141302345474257)) (node (node (lf 1695919) (lf 3162463) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 16643981414) (lf 11879702699) (lf 11879702699)) (lf 7449747535) (lf 69826572574823)) (node (node (lf 31337759301653) (lf 57349) (lf 31337759301653) (lf 31337759301653)) (lf 1405189058262794264) (lf 52232641372183) (lf 141304224653533)) (node (node (lf 4228128799) (lf 16643981319) (lf 4228128799) (lf 4228128799)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3326221))) (node (node (node (lf 1630343) (lf 3547567) (lf 1630343) (lf 1630343)) (node (lf 6789194545579406164104) (lf 12483084346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12101424440460528091144) (lf 15637979301)) (node (node (lf 1812127763) (lf 3539303) (lf 1812127763) (lf 1812127763)) (lf 11216124826914660876304) (lf 16040714439) (lf 1144046262788145326)) (node (node (lf 119309428007063) (lf 13422862408) (lf 119309428007063) (lf 119309428007063)) (lf 12416524441) (lf 119311441764505) (lf 140754603065566)) (node (node (lf 12819095703) (lf 14227767313) (lf 12819095703) (lf 12819095703)) (lf 17114325179) (lf 69825498701855) (lf 3375385))) (node (node (node (lf 368669) (lf 3162443) (lf 368669) (lf 368669)) (node (lf 12483674283) (lf 117661971955796) (lf 12483674283) (lf 12483674283)) (lf 58829040083011) (lf 136905372803241)) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538930286643) (lf 123709085573321) (lf 132507057660081)) (node (node (lf 102814874558611) (lf 16644087928) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 136903761928345) (lf 17249050873)) (node (node (lf 8264866511433774596240) (lf 16912449553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 17248526521) (lf 140202699612375) (lf 3277089))) (node (node (node (lf 647185) (lf 3375445) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 7315628109) (lf 68727060930637)) (node (node (lf 47830433718291) (lf 3187075) (lf 47830433718291) (lf 47830433718291)) (lf 101167217803412) (lf 51132995625029) (lf 25233924152)) (node (node (lf 6241624093) (lf 13422362631) (lf 6241624093) (lf 6241624093)) (lf 12685107381) (lf 53332555767837) (lf 3326211)) (node (node (lf 12148121765) (lf 138548666662936) (lf 12148121765) (lf 12148121765)) (lf 11880072519325024026691) (lf 1585320401457348640) (lf 3424553))))) (node (node (node (node (node (lf 548869) (lf 3244331) (lf 548869) (lf 548869)) (node (lf 56628003266595) (lf 116559507521576) (lf 56628003266595) (lf 56628003266595)) (lf 46734412161093) (lf 123710025212113)) (node (node (lf 647199) (lf 3539285) (lf 647199) (lf 647199)) (node (lf 8707709976289488486564) (lf 16644784248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14027432133) (lf 16980517101)) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (lf 12752191638) (lf 1531274456545656852) (lf 140754200232120)) (node (node (lf 14832345243) (lf 14362402902) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 12839366271999003951132) (lf 3514795))) (node (node (node (lf 1122437) (lf 3359035) (lf 1122437) (lf 1122437)) (node (lf 89462576903014139050622984) (lf 12080431156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 9445746397716005191840)) (node (node (lf 401425) (lf 3375457) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 16912449642) (lf 12819226795) (lf 12819226795)) (lf 7449731143) (lf 69826438324327)) (node (node (lf 31338296188949) (lf 1089553) (lf 31338296188949) (lf 31338296188949)) (lf 1515689) (lf 122610110881991) (lf 140754468700348)) (node (node (lf 4228112407) (lf 17046757502) (lf 4228112407) (lf 4228112407)) (lf 1564859) (lf 139103322218653) (lf 3293455))) (node (node (node (lf 79791760605864921497911300) (lf 3227973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034107016) (lf 139650460008506) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128106595147973) (lf 1612349146650951718)) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (lf 16174686383) (lf 62127843434569) (lf 1657386792662171728)) (node (node (lf 7969714099905612644488) (lf 1785861) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638710399027) (lf 119311441666201) (lf 141304359002361)) (node (node (lf 53328528793629) (lf 1786001) (lf 53328528793629) (lf 53328528793629)) (lf 12819341497) (lf 12913288357382309134366) (lf 3522841))) (node (node (node (lf 1417361) (lf 3359055) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 131955623329876) (lf 3288703013) (lf 3288703013)) (lf 13826097355) (lf 59930564976683)) (node (node (lf 99516339626131) (lf 3473779) (lf 99516339626131) (lf 99516339626131)) (lf 33538661720085) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 139271) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 9150593986187843141784) (lf 17249018097)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 1153025970829459632) (lf 140202699579551) (lf 3457315)))) (node (node (node (node (lf 286739) (lf 3211569) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 11275124776) (lf 11745435815) (lf 11745435815)) (lf 117111747322053) (lf 141302345490649)) (node (node (lf 1433745) (lf 3473751) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 15033253984) (lf 7449485359) (lf 7449485359)) (lf 15906480325) (lf 139104396091565)) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (lf 1515577) (lf 120960776315076) (lf 2072701)) (node (node (lf 12684861589) (lf 15033491552) (lf 12684861589) (lf 12684861589)) (lf 12685058221) (lf 123709890977997) (lf 3227913))) (node (node (node (lf 73735) (lf 3522875) (lf 73735) (lf 73735)) (node (lf 10920724719606218129416) (lf 138550545711156) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 118211393167559) (lf 1941737)) (node (node (lf 1450129) (lf 3490145) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 14027448519) (lf 69826438324271)) (node (node (lf 10330428900450345598984) (lf 11274616837) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16711622825) (lf 122060287959190) (lf 69826438225983)) (node (node (lf 10805829787) (lf 11275477032) (lf 10805829787) (lf 10805829787)) (lf 1564847) (lf 9298154428528259072156) (lf 3195157))) (node (node (node (lf 7379454313395251101828) (lf 3227975) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827026554915) (lf 123158724870216) (lf 58827026554915) (lf 58827026554915)) (lf 8560262142083443769540) (lf 16712081641)) (node (node (lf 29138736029715) (lf 3285391) (lf 29138736029715) (lf 29138736029715)) (lf 8855234388183685070992) (lf 62128917192781) (lf 1657386792527724592)) (node (node (lf 7969822190145161560200) (lf 835589) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064487963) (lf 123709622493337) (lf 141304358969569)) (node (node (lf 10625756950164884652048) (lf 1187942) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 12819308721) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 1679493) (lf 3293521) (lf 1679493) (lf 1679493)) (node (lf 7315234853) (lf 14631485526) (lf 7315234853) (lf 7315234853)) (lf 6241755211) (lf 1630363545428901930)) (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (lf 11363446580124630417428) (lf 5839167571) (lf 679987)) (node (node (lf 1946378261) (lf 10201653272) (lf 1946378261) (lf 1946378261)) (lf 33539064504349) (lf 122060556427418) (lf 3162371)) (node (node (lf 29139809902627) (lf 117657945423896) (lf 29139809902627) (lf 29139809902627)) (lf 1153024871049330848) (lf 9371950412022486253726) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 138549740404776) (lf 31338833174565) (lf 31338833174565)) (lf 954875284611965060) (lf 123709890961617)) (node (node (lf 1695879) (lf 3195229) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 5436465227) (lf 1957999)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 990910679573102740) (lf 208915598639164)) (node (node (lf 1302559) (lf 1106026) (lf 1302559) (lf 1302559)) (lf 16980091037) (lf 139103053766869) (lf 3244301))) (node (node (node (lf 1122439) (lf 3277119) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 117660227125306) (lf 128105521160359) (lf 128105521160359)) (lf 44535120453641) (lf 1941669)) (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 14966972619) (lf 140203907735759)) (node (node (lf 119307280507029) (lf 12482723845) (lf 119307280507029) (lf 119307280507029)) (lf 16711622837) (lf 123709622509781) (lf 1720444884026638398)) (node (node (lf 10671579287) (lf 12483436602) (lf 10671579287) (lf 10671579287)) (lf 17114325151) (lf 69825498701911) (lf 3211543))) (node (node (node (lf 237573) (lf 3424585) (lf 237573) (lf 237573)) (node (lf 10994736874783114616866) (lf 136352864600136) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8560262142083443769480) (lf 16712016041)) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 101553901350691461298487312) (lf 141303419363561)) (node (node (lf 1270031589472165906) (lf 16107044869) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 11584834534455804051498) (lf 136904298930377) (lf 17249067233)) (node (node (lf 10805813401) (lf 16107315312) (lf 10805813401) (lf 10805813401)) (lf 17248542881) (lf 140202833862863) (lf 3522847))) (node (node (node (lf 918828892453732484) (lf 3227987) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 131955757547606) (lf 12684992683) (lf 12684992683)) (lf 7315529805) (lf 62129722712109)) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 5839151123) (lf 25233924152)) (node (node (lf 6241394717) (lf 12080701492) (lf 6241394717) (lf 6241394717)) (lf 68723570810925) (lf 1810525) (lf 3227907)) (node (node (lf 99517413531813) (lf 10201415704) (lf 99517413531813) (lf 99517413531813)) (lf 5033746499) (lf 53332689952801) (lf 3309863)))) (node (node (node (node (lf 73733) (lf 3178809) (lf 73733) (lf 73733)) (node (lf 31338833174537) (lf 116560312827956) (lf 31338833174537) (lf 31338833174537)) (lf 56629748359235) (lf 123709890896033)) (node (node (lf 927837191354318982) (lf 3211615) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 16912449638) (lf 11879702695) (lf 11879702695)) (lf 5302214727) (lf 62129856897103)) (node (node (lf 18143619768329) (lf 1105925) (lf 18143619768329) (lf 18143619768329)) (lf 1515701) (lf 1540282755446358086) (lf 141304224522429)) (node (node (lf 6375612447) (lf 16644104312) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 123709890928845) (lf 3162383))) (node (node (node (lf 1122313) (lf 3424579) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 12483117114) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101424440460528091144) (lf 15906414757)) (node (node (lf 5570224147) (lf 3359083) (lf 5570224147) (lf 5570224147)) (lf 11879702701) (lf 16040845519) (lf 139654017433774)) (node (node (lf 119307817394325) (lf 14227767301) (lf 119307817394325) (lf 119307817394325)) (lf 16711622825) (lf 123709622509769) (lf 140754603065534)) (node (node (lf 14966579351) (lf 14228267092) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 69825364418639) (lf 3408153))) (node (node (node (lf 630813) (lf 3195211) (lf 630813) (lf 630813)) (node (lf 1417261) (lf 14631469140) (lf 1417261) (lf 1417261)) (lf 1486230763086635074) (lf 132506789159081)) (node (node (lf 83418980840616371454885892) (lf 3506545) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 31339638579221) (lf 132505178595529) (lf 141303419314353)) (node (node (lf 120407060603027) (lf 16912449541) (lf 120407060603027) (lf 120407060603027)) (lf 11584834533905444192282) (lf 9150593986187843240136) (lf 141304224686305)) (node (node (lf 2617548835) (lf 16912621692) (lf 2617548835) (lf 2617548835)) (lf 12685025441) (lf 122610245099679) (lf 3326241))) (node (node (node (lf 253959) (lf 3391829) (lf 253959) (lf 253959)) (node (lf 15906250925) (lf 15034171488) (lf 15906250925) (lf 15906250925)) (lf 100344827939109294114947140) (lf 68727060930605)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (lf 103366241058964) (lf 51132995624981) (lf 141303956185305)) (node (node (lf 85837127663781805736280084) (lf 13422878792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107373) (lf 68725987057741) (lf 3350935)) (node (node (lf 810742502202318980) (lf 139648178307096) (lf 810742502202318980) (lf 810742502202318980)) (lf 1613893) (lf 12986944728738600452128) (lf 3457321))))) (node (node (node (node (node (lf 155655) (lf 3260715) (lf 155655) (lf 155655)) (node (lf 10846892702916925472774) (lf 117659019165736) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 11953832472922519257092) (lf 141302345490653)) (node (node (lf 647215) (lf 3359063) (lf 647215) (lf 647215)) (node (lf 1433647) (lf 16913219708) (lf 1433647) (lf 1433647)) (lf 14832771277) (lf 16175177933)) (node (node (lf 10671562903) (lf 3473789) (lf 10671562903) (lf 10671562903)) (lf 12349390998) (lf 121510599237829) (lf 136904768684216)) (node (node (lf 10805813397) (lf 1785863) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 12839492374438441811996) (lf 3547567))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145828) (lf 12080463924) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 663569) (lf 3408225) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 17046683754) (lf 16040452267) (lf 16040452267)) (lf 7449862223) (lf 61030076833871)) (node (node (lf 10330320810210796666888) (lf 1187973) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1515673) (lf 122610110881943) (lf 139104060407996)) (node (node (lf 6375596055) (lf 10200743953) (lf 6375596055) (lf 6375596055)) (lf 12819325103) (lf 139103053717709) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 116561655005256) (lf 1400875) (lf 1400875)) (lf 119311039013063) (lf 196819494158374)) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (lf 11879686313) (lf 62128917192783) (lf 1657386792662171696)) (node (node (lf 7969822190145161576596) (lf 1785989) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399019) (lf 136903762043033) (lf 141304359002353)) (node (node (lf 53328528793625) (lf 15033171985) (lf 53328528793625) (lf 53328528793625)) (lf 12819341489) (lf 123710025195735) (lf 3162395))) (node (node (node (lf 1679505) (lf 3457359) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 1679437) (lf 1630363545496281162)) (node (node (lf 117108525670547) (lf 3506547) (lf 117108525670547) (lf 117108525670547)) (lf 93089501971846011145191444) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 837756402579759250) (lf 1187847) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 9150593986187708924056) (lf 17249018081)) (node (node (lf 3422904355) (lf 102264782405656) (lf 3422904355) (lf 3422904355)) (lf 1153025970829459616) (lf 8265145767599913156766) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3309873) (lf 548883) (lf 548883)) (node (lf 95668787273862) (lf 11275157544) (lf 95668787273862) (lf 95668787273862)) (lf 13758963909) (lf 123710025179297)) (node (node (lf 1695889) (lf 3490135) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (lf 15906611405) (lf 16980484301)) (node (node (lf 14429642899) (lf 3383707) (lf 14429642899) (lf 14429642899)) (lf 31339638497305) (lf 120960776315028) (lf 68726792364093)) (node (node (lf 14832345237) (lf 835591) (lf 14832345237) (lf 14832345237)) (lf 12685058205) (lf 139103322218715) (lf 3326217))) (node (node (node (lf 188423) (lf 3277117) (lf 188423) (lf 188423)) (node (lf 92919941079177) (lf 139650057355316) (lf 92919941079177) (lf 92919941079177)) (lf 113263121064070) (lf 1908933)) (node (node (lf 1712273) (lf 3514795) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14966989007) (lf 69826438291535)) (node (node (lf 10330428900450345582600) (lf 11275378728) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622809) (lf 118761685827734) (lf 210015244632158)) (node (node (lf 10805829783) (lf 12080021521) (lf 10805829783) (lf 10805829783)) (lf 1564831) (lf 9298167940976408625308) (lf 3227925))) (node (node (node (lf 237585) (lf 3342663) (lf 237585) (lf 237585)) (node (lf 58827831894059) (lf 13422608456) (lf 58827831894059) (lf 58827831894059)) (lf 7969930299079227113608) (lf 16175145161)) (node (node (lf 46730922074131) (lf 3309935) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 62128917192777) (lf 141303419363565)) (node (node (lf 1269787) (lf 1089638) (lf 1269787) (lf 1269787)) (lf 34638576115755) (lf 136903762026697) (lf 17249067257)) (node (node (lf 10805829785) (lf 868369) (lf 10805829785) (lf 10805829785)) (lf 12819308705) (lf 123710025162959) (lf 3440925))) (node (node (node (lf 1417373) (lf 3342673) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 7315497035) (lf 1941613)) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 5704933443) (lf 24830951474)) (node (node (lf 6241361947) (lf 11274616839) (lf 6241361947) (lf 6241361947)) (lf 68723570860085) (lf 999920078253801626) (lf 3187075)) (node (node (lf 29140078370853) (lf 14630977560) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 1843297) (lf 3162407)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 139649252048936) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 141302345474265)) (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 868454) (lf 7449468967) (lf 7449468967)) (lf 5436465223) (lf 62129856929895)) (node (node (lf 18143619768341) (lf 3506559) (lf 18143619768341) (lf 18143619768341)) (lf 1405154423310975000) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 2214846491) (lf 16107044871) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 121510733455517) (lf 3260685))) (node (node (node (lf 1237127) (lf 3309887) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 14631256122) (lf 97318121808009) (lf 97318121808009)) (lf 44535120437257) (lf 1613989)) (node (node (lf 3422724115) (lf 3457383) (lf 3422724115) (lf 3422724115)) (lf 11215841098488869093392) (lf 16040714443) (lf 140203907735727)) (node (node (lf 119307817394327) (lf 12483338298) (lf 119307817394327) (lf 119307817394327)) (lf 136901614280873) (lf 119311441764553) (lf 141304358887647)) (node (node (lf 12819095707) (lf 13422362641) (lf 12819095707) (lf 12819095707)) (lf 12819325103) (lf 53332690001951) (lf 3227927))) (node (node (node (lf 368645) (lf 3457353) (lf 368645) (lf 368645)) (node (lf 102816082665643) (lf 138551887888456) (lf 102816082665643) (lf 102816082665643)) (lf 8560262142083443753096) (lf 15638012073)) (node (node (lf 46732801155093) (lf 3441009) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 123709085573325) (lf 132507192074417)) (node (node (lf 1270046982769180699) (lf 16107217008) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 11584834534455804051482) (lf 123709622395033) (lf 141304224751857)) (node (node (lf 15100813469) (lf 16643981329) (lf 15100813469) (lf 15100813469)) (lf 12685090993) (lf 140202833862815) (lf 3178785))) (node (node (node (lf 253969) (lf 3277139) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 136353804124246) (lf 15906218155) (lf 15906218155)) (lf 6241755205) (lf 68726792478797)) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366442524836) (lf 12470386349580669698066) (lf 25233924152)) (node (node (lf 4093878293) (lf 12482723847) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 53332555767885) (lf 3260675)) (node (node (lf 11611218085) (lf 131951596797976) (lf 11611218085) (lf 11611218085)) (lf 5570617411) (lf 53332555735073) (lf 3375401)))) (node (node (node (node (lf 172037) (lf 3211577) (lf 172037) (lf 172037)) (node (lf 31339370061861) (lf 117659824472116) (lf 31339370061861) (lf 31339370061861)) (lf 47834058006599) (lf 123709622460577)) (node (node (lf 1187857) (lf 3277151) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 17046683750) (lf 12819243183) (lf 12819243183)) (lf 6375989323) (lf 62129856897071)) (node (node (lf 31338296188951) (lf 1089543) (lf 31338296188951) (lf 31338296188951)) (lf 12416622761) (lf 1540282755446358038) (lf 139104127525053)) (node (node (lf 2080595991) (lf 16912449543) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 139103322218709) (lf 3211535))) (node (node (node (lf 40134926082057) (lf 3490115) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 131953878499386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1477220814650114056) (lf 129757942939812)) (node (node (lf 5570256915) (lf 3391851) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 1712209) (lf 1974385)) (node (node (lf 119309428007061) (lf 14228168788) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 136904298930391) (lf 140754602934462)) (node (node (lf 14966841503) (lf 14362001425) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 69825364418591) (lf 3424537))) (node (node (node (lf 630829) (lf 3260747) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 123159530176596) (lf 3020251173) (lf 3020251173)) (lf 1486246156249423938) (lf 136904835670185)) (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (lf 33538661834789) (lf 132506252353743) (lf 132506789224625)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637226) (lf 8265118743802991411352) (lf 17249050865)) (node (node (lf 2885984291) (lf 17046683665) (lf 2885984291) (lf 2885984291)) (lf 17248526513) (lf 140202699612367) (lf 3359011))) (node (node (node (lf 385031) (lf 3424597) (lf 385031) (lf 385031)) (node (lf 12684992677) (lf 1785958) (lf 12684992677) (lf 12684992677)) (lf 13758980293) (lf 13429788193594314407980)) (node (node (lf 10256524826167014998022) (lf 3375485) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819161239) (lf 1531274456545771588) (lf 141303956054201)) (node (node (lf 10805813403) (lf 14227767303) (lf 10805813403) (lf 10805813403)) (lf 12685107357) (lf 68725987057693) (lf 3416479)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 42336097181763) (lf 1585320401457250336) (lf 3522857))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x204c010832917de24d41a682ec97df0e941824b9980460074588832303fe1c0c5c48b9897db2f944984beb8ece1d3c4a4896117d316d43994be78e5e2d244524be58042007c00e812f05e22f8e5e887bc97c30aa404e4bdf90fe18045eec78111512f6e44187150f0a242256fcadf12192f6620b86408f871f0c3c288f70ded2f5e2dc85ff17ab126c3974b898042007432f8b8897a70cd43824bd19206204a5e7c5b1179b117c3974bcb899e25525e4c5c70a592f1e3468074978b1bdc5e1c12f178323dc5dfc8af0f852ef634d87309777174439f4bb98d4a192a5dbc40d0a192ed63c088f08f8f23ec3e34bad8b6214b25cec78111e21bd2592c733094e1cc23e4c3690e49015647e87c88007067c07c811f00062c7c0e18b25129201541ce83b1075a0e944b089350b6a2e744ac8329175a2574399890d0f121fdc408885110f62ec45d9c023003a2e6c382893d0a9e2e665cc893897630ca41d289350796008400e8b0b12620bdc0fc8b88975b008400f8bad12620b3c1768baf974620425d6c3290eb61c0c491839116220bdc1f6823104f219341664b9d8b6a2ea202ac05512b21dce194830480ab008400f801d0dee23bc47a877f0f06204c3fe8055069224c4178836907ce0fa419282b1173901564a48055029e1dcc49a8bab860a0f6c1b0477392ba1bdc477877f102600845858153869224c202ac14f00aa2e844988b61059e2e3449a405580aa2484010801f0002246c3a4875f0dee25844aa88ed11de16d43c4877f121a204c399872f05321a84044879f06921dcc49887c905da0bc41a28152964b015449080010bde073459287d697531bdc5a58732974f1474252872e974b1a843974ba38f1224343994ba187220c741f34b9f85960faa5cec22512592e6e011801f17292e6621f842312992e5e2098074972b13b42814b9386460c125c8c7830ff92e3e3778811121e237a5c6c38106c12e2e3488074971308a44964b87867a1c0a5c2c5790a092e0e2d8872e9703169c3904b7f91de2df6481890096f714fc5bcc7670e012dde29c870696eb247458883490552083a5b8c5390e092dbe19483b106092d7e2d8873296770cd438143518efe22ca1a4c31d06090c06010801d05cf2adc114420996761ff202cc7f70451000e08f819f01f2016458f892d03fe000c4ac832d060d000e104892d03fe0154001800112360e7414a82070fe21dcc3e4815306a20d241738931063e0c02104c92d03fe0154001800112362dbc5b882090fe21dcc5af87c912620b3c0a94b7196de1bb437c88ed0f122434458888716422dc25b9c58b0ad92dc602a89210002246c5af830b12620b3c49a815307761f244b087730e621e7c358808890371e1c40d4b6f96c22d7c4984b6d96ce21f25b5c789121a1cc25b4c6850dd52d9e3bf8b6591de1bda5b1c39300e92d86010801f0df223bc481881305d92d7e18f830696bb1e144414b5b85da2d6644188af10312d5e481887c96ab2d244284b538eba1a143914b518d362d3e37d8b4d8e622d2e4768b49921e24325a3c6fb168b190458488ec968723c447988d69683176c2994b3f8842190259ec8571677236c47a445f88be24323f9c8eb0fe52c9e3ad8b1d86521c0a02cc1ff023e067c07c80551242008400e8001123601644ac8b27045a1fdc3fc87890efe24344098b3b126a054c58e87c90616124c3b9839d07761e7c4b08089052e1cc259dcb1116732cc44984b2783fe0154490800112360a245938b1a966f0d5459ac78910492c9e2498b0c963b21941854b0d924624741948309075e0eb404e4059823e008400e8059045a2ade59387fc90cb248c48e83b9076e027202cc289163e047c0cf80551242000448d8b1b033e2c7402c845f8f1223b437c40598512067c02c805700aa2484002800110ca22c40aa87c70f921f343b787730ef21f5c40587b50fe2217c0e682b9161a1a7422f8ab6963b0a2458e4b338e921c8258fc19f00aa000448d8b1e96630b3c597c021003e0bb2596c3290e092cae3278b298822115a58dc08916361e7a42cc78510b12c9e3c188f50df52c963b787c702a92c8e2a787009643109c28e84a70c812c7e0808b1b0f692c7602a80030002246c10587f116371dcc3e481549633222c4798912962f0cd43b28702909b23ac4264b13863a2c4a173c021003e0b9c58ac6f915e32bc44094b1387220fb2588c323060d2c3e3b18700961b000c000891b0202082c21386a70c81201e466880696170b3c1b782e89613243c4584b078e9a15643824b05871a01d257bc48115ed2c0e29c852c96030fc4235845d080e216c47d8840917b23fc48788bc95ff1d2c39d4afd87761d0a57dc69715152be6347872095ef120c3904af58e921cfa579c25706c52bc648188ee95df1bd45484aed93e2035c5114aeb91b622da562cac500252ba61dd836095cf032c2804ae582ca15b2571c51f0a022b864438adf8f1221ea56ec59900e92b6e3cf8ad980c22b5e3b9879295ab1a5c321476d8eda004a569c01300c21db447d879095a31d1439d4acb95961e72567c7450e792b363c488ed0de52b2e47d886895930eec1af4ac786f60d82562c0890ee223f43cf4ac38f3e0222560c711157f1e044824abd91be243c4764abb821614ba55cc0ef0a212ade21385b3098e12a255ac027018a06040b3808b00e9) (q (ReplayFast.packedGroup 6 0x1d6c3a7876512ba25844aa85b50f06008c010801d0e0e194c49c84cf08862fbc42989350efe204c58547f992061fe20a9c95900b224c4001892901f225042a38bff0fee219449e8bed12ba15e40a9836f17de24d25f6c865127a2fb43bf8853004600743ab870712aa30063298c0697db008c010801f17d92196011801d160614bc38384170972194c49c843f10a61dfc4098864979719345e54865966224d4432830482a7008400f815297ff000c197892896332c6428e424191e6222a08fc1f9048101665ff805917a6000c49480f90aa6156449e8949023e304a570cae10a392f7e487888680b32ffc0018929067203e43b3875b0e9e1d944a4895d12c225542da878300b12b7e56f872e8f07154c2ad893d12722e6c2bc84cf10fe2f742fc411f91021e0c08f4b07800624a419c8023003a2f7c4b08b070e8a1d2c4a4895d12aa1c1c2a9855b127a24e45cd8579099e21f43bf8853114e10ec28d85f897bf000c494833901f22f7c38385530ab224f44a48b9b15be2fa25ffc941000624a419c85470e0a03e43b3875b0e9e1d944a4895d12c225545ef8c0a97ef02241d187a3119a20d25fac1ff0c912f5625f862696cf108c32043018b2a1c9a001c0f9000625645ea831316ce204c598893517de0e94192830b125a07fc1804bd58006256407c893106920ec44b0839d18012e6624c8bd4913723ec44d4b8585820f8a58fc023003a30123fec023003e2e123d3c37b05ed1df6044877d0f4d17d63d18779113e170208fc7fd10ae2e62001c5f501f2000c186811f163e2fda5d8c36f06ad2c7e1868021003e2c7c5d889310ece1d6c3a7876517de25244ae896112aa24d42da82cf06de2ffc177893d1026153c3bf8939114e2ece26785fe97632c7c5c9839d0ece1d6c3a78765129225744b089550b6a2fa44868789114a17fc2fd84cf0af224e42a7893c963f0c343838b1f061a1c1c48e8b9316220aa4412c655041d1bfe458890f10a1000e07c85f500061bfc412893106522fbc49a82cf0042007c176881310321dfc3c2885311062eca412c5f501f2000c37f832917e91bfe37f87f78ece252237fcc0f0dfe1d6c3a78bef12ba258449a882512620d24588839d03fe2fa448687890fee20445d84c0f8eb61d3c194895d12c22fbc2da8935104a24c402cc0590e0d209601082cf06de2c2c4088789104a0d5c5bac39d060901663a789610652008400e834916220e741e581ff0e660bdc48682310f12016449647fb82ca15ca2fac94101f217d408f87fb061a1c0c5ba8b1f963e24c25bac30d0e062eb42a189390a7224f429f89490046007c00e8c0f0a0a21f43bf88530886133c4aa865b16e9303e2ba85790ffe25725d6c30d0e091fee3fd853f0a72150c4a4893d175a24e25efc39d17252eb6011801f0eb61d944ae89550af2133c5ef85048ff7008c00f87670eb61d944a4895d12aa1fec49e85790a0a21f43bf88a7175a17ea3fdc30d00460074581852f0b621c1c20b87fb1272133c21f85ff16732f7442a47fb8cbe24b41878b75126117d64a0800301f21fec607853f0a72252449e85f5073a304c441878510320ca45f78b93167224d2609c9230046007c00d85050aea15e44ae87250e420e541c9868f00e92fb6409887d05da2dbe37685028beb17d45b789608beb14fc4a48539127a150c49c8023003e00745f68c130a0a21ec43e87890efe243442987330b6217d421d84170a65304e010801f0aea15e44ae872506d20e441c08931126a0bc41678c11902a0d5c3c0882897db008c00f801d025e1ef43bf887d0a0a15d42bc895d0e4a0da41c88bec981f1fec5964c0d8bee110a3fdc94101f2008c00f801d0ff614fc29c8543129224f449c875b0eca257460689548ff7303c1ce894101f2008c010801f003a1d9c3ad894912ba1fec49e85790a0a21f443f877f0f021ef43fc8905025e1c540e1836906521c1c1f18655056208b449647fb8eca25543a78961123a2c0c29784b9085e2c0c29784b90b621fec4a64c0f928203e4011801f003a1d9c3ad874f0eca25244ae896112aa302c29c8543127a24e4606c579099e141443e877f10a6229c21d85f9082e16c42994c0b8046007c00e8c091272133c605893d0af2141443e877f10a6229c21d85f9082e16c42984c0b899e008c00e8b030a5e16c420b843b17462142604c65306521c1a603c939180b133c2214c0386461c1a1c3c3870e4d2e260b28366961b1a1c03a47ff87221c923c3c7870ffd1fee34d872f121a1e243fb8329161a1c1c0ff8b888ee71abc397434d91e61fea0a9c2f1157e1c52001c00301f20d344ac8c03073a1dcc189815298071dcc189893106920ec44b08c01929a1bcc4768789121a1cc4352895097f71a1c3754bc78d162f1a5f9c3b106911dce00f801d17890d3607c834d073a1dca58fc30f18012afe55f8814869b2c7c00180f9069a0c345f989610e9e0ec45c98bfa980319544964bff8af22f6c5cd4bfd957e21fa5f9c0f900062c7c1a6830d17e62fde5fb8bfb92620c3c4968bf98caa1c0a5fbc0f917eb2c445c983ad0e06195448e820e97e70d3418687670eb61d944a4895d12aa16d4399890d0f1222942ff85fb099e15e449c893d17e3153c5f5c6530e0d1eee5cd893c869b007400f812f0f821e0c3fe88570f761e244868beb173224c45f287bd0efe) (ReplayFast.packedGroup 6 0x333238bcc6513c2312c4ee813b0b6215d429c83290e0e1c143b289d519aa335c1b489d10ce2329c432871699af18c417b4cd593ba02b405589b1198a24343c488ff0e2a0da41b783e3074a26d2669cb7d114d334605580a90216333e197814a989704ec047808b0b2a167c2f44c1f8d2e19025b4c0e905f917460858c1e828b0ff4288413b80ce018c09d81450ba2176c2d54145828a16c46258b6913a9054e2a38152999b303c3974cc986c226d25b4c9d113c22da439786a51399331e05780ad0dd21c6c3724b69815e02b4486878911da1bcc4ec87570c9a2da2625cc4b027627244f085b10aea331c4dc8cc913b2332e4e88c0f194d33264f085b10a86273434d872f12261e0445a8653015e02a45ec8454998f32e44528789121a331665389d0998732e4660cbdd0de532fe2a18706997b07ac65dc0d705d932e626785f89897312c09d435186a2238265bc913196723cc45a4caf82160c9c0a54c4381ae2c4e62186f88b5b02b40558b12828b04ec03380630b5e171c2d6413b811e022c09d81450bd504ee0338063027616bc2e585ac98df05c42fd4c3f861a31ba443c423099e14744438789114a17e209dc08b011e05142f38569196e02b40558969124e1d2400c8caf0ac230fc09f813b019132be1948c6f8e9231ba571c3b10e79180e444890311c105163018cb3137a270465789d915c615d40a289a90de602b405588ef0efe21f44808ca101ae26c418e83ed06d20e4438a89dc996f32cc4de89c1195e27645718575011e022c2f58145135232dc37b88ef0efe21f465080d717e626c265bc0ad01560c3461f4145815602a40a24cb3811e022c03380630c0e17ac3a485ae828b052c0a2830d019632c637b8bed19412f765ee88f0995f023c045806700c62cb430385eb0e8a16ba441c3690e291e163c2888319412b865708ca095c726f42d88575011e022c033806315c617ac2d78caf13b21d145964caf938203e427680ab015232bc28f80cb110e32cc3c489b111da035c65b89a895c703e44de89c109da16c42ba80ab0152181c65889b115c6276428f8caf110e032c06b8789135223b465b4ae3937a15d42d88607196226c407c89c109da32e44d480d715c532e605580a900c6249c081832f01ee0532658ccb119662f4c4ec4cb381f22704276851f110e1e244768cb2996f317c0a64cb39966040c4d48c5f05f607e44d68cb5862a1be2659c0ab0152022c4b4811306420532658c0f91382032c657c4ed15c532b65ef88ec9957172c3134ca989da13fa653c6990e5d32961b4872699470cdc3814ca189da140264fc74f13c132760e385fe99372d9c4e6479180c2117442d8790993313b455ec6ef157a1be264bc58f0e493256232857299271d1c3904c918d4a1902647c5b50e5d323619182f69917133c3624c89899e1b32643c4230c8d3216352864299070c741f64c818aea144a63fc4f30ed91de603087970ef2225c2c44c7d8eba1c8263dc66f0e4d31e627784f115a531de19182fa98eb259c491809f019e03545694c738e8a1c823b8c8fd0ee12b6e56d808898e319b4334846f08b931be05680ab187d31b606982ea972b035c5ca4acd959a22c2635c0f90a6531a60ff864298cf2704632c5db1389318e2d8856c98c31e440304c5f861a1be262ec5b10c4d1dbe2d8876e98b7310438a4c598ce2315e56088f098ab13b4629c0d70a01314618986f68edf15ac4e2476d8ede1db2627c39d189b0da41f44c4b8b8e2712624c4230a39311e560887e988b1bcc06b8c4391ee2d742804c41973a241261fc3b107d530f606b82ea987719c461cc711182f305c480485b91f6216a5c0c75f18722d8c3458b8098731c9439185a9178d2fee2728bfa96c70e545b14c37864a0c0a245c48b15f3168c57c448b9716122a61ac1d70b4a1892245c7210e4616945b1441589161052619cc33149a14fc5244c338a8615545374c2f815602bc4e089c90a7e18a2615cc2b0d1e1a446174c3198561a343458c2f95ba01d4616c3950e4930ae390872307262b72614c30f007e04ba613ca7b0a7229aa223c52d088e14ca56ec59b15b930961d8873e98470cec0ec814a9843155c314481387220be23fcc7f91025307e29d852e983b0b2c1f24c1b8a06306643e8c178efe305647786f298271ccc607c91318172ed4379485791b6215a603cb4d0de5301647a86f28a63173c216853098031a545e64bff8dee2e6c5f6cb5711dd2eb634d8b668f070cbc382415386721c1202cc95900b2054c3c147f796ae14123c1c00312521e0c3fb8bac9797191c583c1ff060d1fde011801d0aa6156c2ac8547127a24e44a489410fee2e6a3ddc789110e14723c1c30d0e05054e02c895902a60c3407c80230042007c00e87830ece1d6c3b2894912ba25545f78935059e0dbc17788130efe214c6004783861a000c49487670eb61d3c3b2894912ba25844aa87bb128216d43c187068f770c343dd491d8e2221965a488fe8f77000c49485470e0d054e4988059061a2564001892901f2248c48e801b02a61bf45c986530caa0f54026814a82a7000c49487070a8e2c1c4a0405992b20164001892902a625041978023003a1c0c382855b0ab21eec49c89490fef21f43bf88531796110a3ddc5530f75054e00189290a8e2ffc382405992b2054c3fb8bff00b224c4001892901f2))) (q (ReplayFast.packedGroup 6 0x29840ff88b517f1350e32d8702916b1d946a18a6512261a6c47988b50c8534764c0893f064a34745f74cdb8d8a22c666d88b09aa3197c65f48b78e9e1cf439f84bd037a0272086cd5114d60c941818a61041a07fc5f78981127e1bcc47a88db116e355408680189aab26044de809d1aaa1d0c34a86429aab177c52e4d519aa229843528a629aa71da427386e89aa30c94530830303fe1bcc47a88db116e190a6a7c6c71a9b1c4c6a5cb7d11a935260ff8d4781f20c22586c6891619351615b80890f3a202a6a1c7650ece1d3c5328a5f14d6323c34d8a609a8316543928d3f8ada15ac141818315ee01d269dc4231a761bca69ec6f71a7732b42914cc7920a22a42bf8cc70e2934e668887309a6f12ec3724d358b52169c03a4d338b46169403a4d318b6617fc697c4970a3934b61ed83cb060534ae26786971a5319c43624d2785f60bdc0c680f49a330ebc08383049a27122427448e191c21bba5f0c03917c133a635b83bd0e793396013802b0a2126264c4809c993f193431f4c9b97c60baa617c5390a1d2bfe4ce809c95a30f0c39f435188461bbc1a886408f3b23ec3ce4ac1950a153c52546038dde180c28e4969804e00ac289490d811203fc3d188cd0f7121fe16782e8904b0eec18541e790fe20942d689c503ce16544de84ed0b1e27244e68517015e02a44b4808f0aea344c4dc8423121a278467285b519d1243641281e70276340c568487f8aea04ec2d681e7138a163c4e48595137a20944ea84ed139a023404789d10d721a5c56889e10b6a1cbc489890d11e6243c43f888b114a147c67285fb1372156c4d4887d822e3282412cd0103cf20944ea89c503ce162c4e485ad027615d443e854f137219344ee8ac113c21d946174ac193ba02bc056874b15fe1bac3378ac1116a326a43ec82513aa193443e89e10e961c0243ec82513aa15d44e285ad03ce162c4e4864d139a277405780ad10fa1d94375487d8cde2744352891d191d20964e6813b104a1a6c64f887c965307fc323482593ba15d441289cd0b5a2ca45b389b896532ca40f348259a3222ca0f3c9dd0b5a273409d80af0156018c0338575137a16bc3b386290ab215544d489b90846079c4ea882510fa190263ac77f13c11e1606b8785121121f634a869b0e762782412c4ed011a25a445988b71206236c43e888d0a02148406b80f913622c4419188250e05079e4e684ed084602bc056864d0dd61ba4337869513a2079c48188b30c81079e43e8901117e238427f85010e3219a437784050802079c1308c749a27194c6894b298a9e2ca2692c71117fa13fa690c8f310fd33964ea89e10b6a32e2665c51b088130be2da8cca8b5b270409d89c50b5a14cc04780671a4916b64e085ad13b230bc2a18ce4985f16b44ec8b2d0b5a27643ad8c2e8f7f23cc3df4d119a4e2452686c74f0e0930be2d689d9027634342f78767185d34364e085ad13b204ec03180670b5e14e42958539165233964b4808f085d23c6482885591e621522d6c9c10b5a1bcc4ee85751a422784477890312021c541b488f111e6244c4e68ce5136233b44da83a506be0234032825899cb02b4055831d07c60e746868730998f05cc2fd45ad938204ec2d685330a5a348467289d512d2023c6888449085d16b64e08d2119ca275408589a9198e105c3af89cd13c234342d68b469a4f2bac3204cc7938a270469085950b1e042c378813b0a56159c67289d5011a023c35e864f198d31ae20b8c6a9a43271409d808f00ce1bcc47a88db116e348434a89cd0c82105c2998d259a46249e49389690031348e0638c949a4304ec67289d51a3f1d4c39d4d1b87621d0a627cc4f0e613396672813b0de623d446d88b7124e25a468d85331a3b043c00c4d1b939a105c320869b19de2782672c9dd0aea339268cc903120233ac4e84d099206342268bc51d0c823456575888c9a2710c422a4d11811a023c35e8cc68e2f02b4055839d0e2d343e4e68d0d8d4a2742685ccb70e5d2ca63298b289a1324043884b29815e02a45944cf3815e02b46794d07922a341636588d991b62362681c08d011e1ae25f6c6f317da13fa674cce90a39340634280af015a1d5c32686ea99ff1a6c2118cfd96321cba67dc64f0dd51e863d0808899371a5464d4cf98846148267bcb450de516b618985ad136133d607c814299e71a143734cf191521802677c749184922b645788ac99d719c43884ce782ca325245ec8bd0cd1339661d89d08f0331a4181413b99ca04ec4ec877f8e9e02b405583b10e2f0ca41f5413b8276277467285750e2e1bcc4788781120a02b405583b1063a33aa38bcce719ca15d409d86f311de1dfc4808717011e022c2f3856913ba26c467689b511062ba2676c36f0e2933ae44183e299d32f7c452413b8e2e04ec047808b0b2a167c2f34ce78276162c4e24ce58e2e04ec047808b0bd6162c2f64ce38d361cba665c0af015a332a670cb0911fd337e3628cdd921a336e48788d28f1303bc0a647178e2e27643c486f299b3219438a4ccb8dd61ba4337869519931c44625c8650e5d1e2666589d518ca312c4ee89e10b6215d405780ad0156023c04588ed11de1e243bf890d12021cbc39987150e221a541ce83690cde1b9c30385e907c615a418e89b106de332262bcc570de9335e1b78c5a9997319438b89d913c216c46654cd58d36) (q (ReplayFast.packedGroup 6 0x37863298a4e9bbf0cfc3854dd5934229b45408dbf122632cc53f86a51bbe19044e286f1082e108c5258ac11ba9377e32986411bbb108c5254ddb94fe3766352883b1baf24443974dd588221c2c229833f0091374e54b869b1541373e5108a891342373a6e8cdc11521373e5048a851b9b0c4437b88ed169236f63978dbd1501372e5518dc98d4a2a6a6e3c4cf1b8b0acc3654dc387420e7c56d4dc186221bd26dfc72f1b7b1a9453f4dbb81f20c126dcc30d05d536de2a987829b6b1ebc3ca4db38562070c1f54db1899e11026d7c0a7014617fa4c4c9c5131136b62038013109136ae2ad87829b530b3c41d4da7873e24325ebc1cb171b1dec3ed4afb8fae072a4d2c5fb17ae15dc56d49a1951229f42da8a6c933b12bc25c845493332564548899b13ae2aa44fc85fb0bf207240e38995899a131c56d499194e629d453886970cd12636078838f05f1261618a803f0459260601d80370a5d25f625c843092f32a9c5568a9f12eb1a5c33349718372059a4b6c08f011617aa4afc9fd152a285c52c890f899e00fc22049038052009c17d48fd837a044a47dcafb151923ce054804c91cf239c51b48eb8a22063c28648e9821e0c12473c71306de2882472c03700720c22471ccb30482108c29180f90c8e07fc18448e184e607f2245c761091500664ab801891bf250c46f48db927e236a466c95f1199231e4a588c6915f256c45748a192c6228244ac9531129223e49d888e90f324cc43c4877925621da43ac94f10e921ce4978872907324dc41c409d874a2e3201ac02500690136012804c80930094024404b804a012a021c0a1008501060508040808b02840224043805a010a020c02d008101160168044802f005c04e40199332006246fc9850031236e4c08018919b268400c48c7931a0062457c99d003122864d28018912b265400c488f92fa006243cc975003121de4b6801890eb264400c487392e2006241cc9790031024e04980188123024400c403b8076006201cc039003100d601a8018812b025400c4037806e0062030c83900c1004e41c80128fbb20e43ee478f90721e3a044c8a1011121b6450886c8f2f23343cb477b919a1dea3bbc8cd0eed217e466885e8fa723ac3e9477591d61dd23f5c8eb0fd51ede47587b68f5f23ac3d7478d91d61e323f0c8fd0fc121c647e88c690cf23f444a485d91fa2172401c8fd10051fa647e87e88f5b23f43d647df91f61f7a418c8fb1061200647d88008fdf23ec3f747b391f61eca41ec8f310790fee47983fa8f5323cc3d4483b920623823e7c9030f9d209e48188268fcb243c3f247a5921e1e920d5c83b035505f641d817c818320ec060482d907620b23e2c83b0f891f4645787d090c722bc44744a991b612a223ec8db08f907a646d81e88ddf23a4377483f91ce1bba41ec8e30ddd1f9646f86ee8fc7239437744f790ee13da3f0c87309ed1f7e43884f68fab21e427b47d390ea13da254c867095111f6431847c87f720f41fd47d1907e0fea0f4c7e503d11f3e3f081e88f531f8c0f447a58fbe07a20d5c7d503551e8e3e981aa82fb1f440be479b8f9e05f2060c7a9018102263d280888f2f1e8c04440618f3601823cac79500c11dee3cb806080271dec00947778eee004a3bac775002530c63af8c309b4b1a5c5b34bab87762eaa5c3c655170d34661938d18986b1d8461a42b9814a0ae215dc0a50575072e05181ca839b028c0e640db803e036a06ec01f01b90ade05282b683e700840f941f1804207c2080c02f020103fe01780fe840f00c4103420b8062082a214c033085110ae019842a880f008c2034b0180462c02205c02308151026011840889a3029c2684043803a010a020c01d0081135605384d489a7029c2694045803a011265fc653197d368e3ad8d669b430cd43d34d578662355a689c0af1a2533462a38cd0882b00ac20a4431807610c2217c03b085d013601a804c89d302bc27444eb815e13aa079c02701e503d601380f481ef009c07b42cd815a0b32024c0350091012e01a804a83b702ac0ed4113806e044a107c039041d07f601481fc916b02ac45a4d65804e35926cfc47f08c9367632a87069b37011c0a54d998c4e18840ec85629b2f12f425786e89b2b1b8c25886ea9b2711cc362410d874a0432461c8db118536366c686f69b23011c0a64d8f83ee09126c0c45f191d22fe42d845c902b23cc40a479f920622fa0bfc17f07cd1e4e6c186ab01121e7c47e87931b0219e433b80609b1b24044774d8b83720d826c4c0cd02511e763ce80889b0f09dc12c4d858882110c1f7840a9b0715fc1bb87149b031c4c388837706ea15f40304d7f8b761cca6bec0d306ee0baa6bdc17905d517d62fa80888f33018445087989af3302c46b4d778ce21c4a6bac6e309121ba266fc4cf19be323a6b9c1b307d535c620b852a9a9b35343624d6f994e35b64328cea9ad7075c1f447718ee2004a423c8a1108d2b5e15b806115ae2032422c8eb108935a61b4835e908723f44214d6787021c8a445c8f31116147a6b2c0c5030203da6b1c0470285358612c835e9abf33743634d5d86d2240648189010e25356e15183669ab31a943974acb959602226abc1f90f4d35562d8852a9a3b176c3a148b78c860ac40ff823a916b06b40bf81da821b347452d832517de043453389bd13020c0c10688b714d6) (ReplayFast.packedGroup 6 0xda41c9857505d62b7406b802b12562cb431f8df30a8e37a2739cbaf0e5e244c4888827102a395c1678b2f1ce60da443f82eb06ae07b406881550f9639dc4b38e749cef30ac0f68913102a0b3c597891f1ceb39a43ba4e738e5e0b3c39287231ce315d40f38e6f8cde245c456891511b230ac012802b1be61a144a1895719721b1449d84bf0ca6150c22b4e6d8d8e1b1415989949cd71a4456e4e6989de20f2733c4ed0a3d3996276883c9caf0b3c1b680d905d52ebe49789ad185525c64428baf12e2395c55941b383660fa2731c0170071395e72b8e598b6a16e42dd85b11c923962730c2eb02da0d5a72fc0110fc220ea72ec03f0455396653c8a15155e29a418886f511de2f446fe88f7115a23b45a488f515d62e443cf882712ba276c4cf82cf0e620e7c561879d0112385c40587f513f6396417482eb03da03340698e550ee22b6422d883b0cce0fdc23d867308ea190415c86010416396e091822a9cb3276c4cf8731073e2b0c50a8aaf17a237f43cf895d06da0d1c56c8aa508df19a4237866c9caf2abc50a83110dea23b45a48e509cab0154401825506b6394e05a81549ca339243974e4f8ee62a72726c4c91c9700fc2214e49954a35063528a9c92e325c4631c96313c230aa4b8c97118c52ad60e585fc92e316544b48971156a0c447204ab58b2a1c94390828312d20d0c7248e4b0b6235042b6856b00ce023c55a8d9f0a25392e2ca872112d230ac34289d1194e2752724c59512d2244c5ce8e4193b230aa4b8c5950e4a1c844b48343135a123669f839516c62bdc246857112e2144a5d7c885175e29a45598e410b6a37dc53c4e419c82391e3978b1d0c9a39165558e438d362a72720ca69122632cc6fb8a79163a19343298aab14ae2eb454e4baf975e27847208a6a975f2ebc6314e3d85262c6a69fc7251a7e1c82631c93f137a30aa5d7c2cf068616543928721050639040338e3d185e2ebc55a8c629c8316543928721050625a46a0868f00ea060c0c685710a2638fe25a8d9e9c7b16543928369138225b42b68717029e2fa471dce3106ad25c60628970975f0a0c1b489690a7230bc286870501960634246830d00ea0bac38b8bae910b22145104e398ca638d63268a1b197228a2442c88514f938c641689189b9f035c71389f09b9b2c743978dbd8c9a33ce545869b151d22165448cf31b9e282444283111b7a16ec2dc8a5d128a261c4e18a870dee23bc47a88ed11ee2d5c5e8879f17222d244568e3315861e843ce87d7101637346fe8e0918a613fc28080d915b211c470a4e098af615dc56c4dfd8622376e1678dfc9b9b1e3452e89c3130e251418882cf09de13c43ba81ed05da21fc06c80d709fa0dac0e58ad90c0212fc2648469099a292c0218a830572193c1128e0903c62a0434a866c9b7b37345044885859e376c6de85bb0b7229744a2898713862a147198ac30f421e743db8e2713de0c3c06b8e311c6a2d6c62981ef1102221442b881b05d60db46308b2d0a86292c01f84051c6f13242214e3581ae0c3c167857b0aee31841b581ef171e0bc2718c5b90b7616c427784f1130e25143b881ed059e145c18780d705da38c440c8543177e292c01f8101025538ce1cf87310d5a2a02718c9c3130e2514380852d0a56194c07c8417149629fc01f8e130c8e38be09587c5117531e60f681ef18f138a642b87c096b70c3c06b8b5b18a5376e5428913059e376c2dd85b914ba38bc7148a809c5f270c4c38945102a1efc69082cf0e021c0c2a38543061a27bc52580d705da0bac61481ed03de0db42f98c530a0a38b42028c609c53270c4c38945122632cc488865314fe292c6488c85107610742788e129bb7297454089c3130e251448b88ad122620541678e290a8e150c4f78a4b061e035c17682eb03da07bc1b68e2b18c2376c716c4ef09e21db2715c5771c1538a648b88ad1226215416787010e0a1934329832f14fe2a0c52589ef1bb2133c65c803f09f6110a713c5470f05389632689f69c47042c0a3442b87de10aa710c4cf0d321b1270fc5390e0138764e5898f15b5386e15c822c99e733cc53e4e178a7637e6085852c99e733cc2d88df91b9e2a242dd85b91412288454283111502385c29b8a7f0d4a1bd447a8aeb1c3335c43204e1795020c4452586f711de23d447b8aeb177e29fc5e882cf1386261c4a286a5190a190441d82030402105c20e87a10eea02f405c852b05da14ec10b812b13dd38560e586009c27080c1008ac499e733cc5444e11838e1e744204e0f8a761432702c6a5179933ce6fc8a87144238146798913176a38363798a849c1713242fc4cf38e5e374c34a86a519e6254c5c04e0783860fa2702ce0712262ed47024e098d0a1b82703c94f139a2e046e94e05953637045064e038a1a1ca42098b629c030c9c6ffc10b060937f61b581ef05d137ee116822b03ba082a6fccdcf1bef14e45964df580620b3c597820104261dd443f836d0f29378655084cf14a137563268de1099e2a626e9c72f1ba6329c3528a989b9f373c6ea4df389da37c641e89128f771eec4764def915a17e26f6c6f3107623ba6f5ca63194e29926eaca891baa29b26f4c64d0ca629d45388a491bcf1a6c5f38cb89bab28844d082cf14ba2a042768dda9b9f37546e74de5963a19343298aab153a33fc52b4dd59baa2a226f1c4231a2d)))) (q (q (ReplayFast.packedGroup 6 0x27e47508ea38bf61cbc2fc81c309360f9c1f5879d04f61f5c1cd816903953a861ce85b51bfe29da74cc57919da242445688ff169224145da88151a420e7c1d082cf06de21fc72b8ddb165e0bac0f680d10dee266c4eb8e97910a1c5e2dc8716910b1e7474c8ac28db3221436c8e96891b1654390848d0e493a7e4ca85f89d3b1a6c5124e9b944e1a645144e6b8e4a39ac3914e979d2e28b2067c79d158638240678e931625033e06a80cf1d33318420187709d2f26c44998c2a9cf3098c1ad49718b6a399a36cc8850db225c45494e479516386e3528a8c9a0b11dc28149719392252c615478d8d322a3236cc9710db22854559878d13f6386c55780d7061e25744ed899f059e3414175881110322cd45a48b5d1cf207b40f78e470b7616e474a8ac3073e0d5414987309d2b38246298e9389de13c43b84e7981ae0b3c1878e1b155e34141758819177e20445a48b35102e2e444ed899f1cf20d5c1aa8be90e661cc40d1829314f216c42dc8ac300aa3a4c614812914ae03e42a1852c9d27068c0e485f302aa13c45ad4e7b8176040273cc39d06520c3c58e87051cf2295c01f8c291b6608b273cc5430cb229e454e8aab1c9f16d46714c0d981a30a2682c0d706d234141948b1d0ca6193452b8aab153a133c34d8731122624543df88d91852393c3654d05873a0ca458e83e507ce194c32682b10386295c5558a9d1852133c34d8d050f81393e0e182b107d9386e06b830f12ba276c4cf82cf18a223bc4768bd11692395c6ed82ed03da39f473d83a1073e1cb47278e789b4f0e846d3478d942a1e341888e1a9d2316c4742c5471bf11e3650a878d1c37386c5574de589da379270dce2714f213b42da8de48f1b1bdc4778bd1022a25744ed899f18c621fc4ae89db0dee23bc4cf811518c60b3c3c6883a98c71bdc4778bd11bb6395c47b88ad11da2d240f68e7d1cf60e841cf872d13491e362768a790dee23bc5e88ddb1cae23dc45688ed169204544ae89db133e0b3c112839d07420e7c1a389a50b720c9c0858e79061207fc3d246d992e21b64442404381b2034463087950eda1e34100804304511b6636c8c6299a313b453d4baf9076214c4598441042e191a594c10b0a8a2a7c297841716520c2a36ccbaf19a21b641888e4099a31b641678baf1d0a390437b88ef11ea23b447b8bd117222d244568b2f1cae376c17680d71d023a1c11283a1073e26942dc879d15861e2c3eb880b18c238240e58601099213340218e1a934b33440e589a4844b0b3c37b88ef17a20bb406b80d11bb6395c59788f7115a23b45a488f51722209c39887330b7616e41468e790f3a2b0c3c587d71016318402a8e0903960554300835d099213340f1804305720892747c0a1014a08b2746c24906b53a2e2a28df8851b0a3414b82269d130a4c56d4e85859e00840f681ef1c821bdc47788ed11ee2f445a488ad1cae3a047438e7b1cfa1cb41d0839f1cf22e6474285f89cf31bdc4778b571cf13a1e48f8967185539f637b88ed16921ccc2dc85bb0e6223bc5e88e57104e07b401082cf1cfa00841678e858aee3a0e63c883a9d03249404f8c2a9cfb39dc73e84ef107539f63bb87750f9a1e840aa8e7c9c83256c7204e7d85260d7273dc6f711de2f4472b88ed16922d5c39787310b7616e41cf8e798f3a1e845618c611c12100c3ba8e7789e20344589440389de100c27f4e6f899210e2668c7d70fb21e747048717973217e236cc6d9059e2ebc668871703ce39bc3904717859e2ebc6688e6f0e461c841c9871699a30c3c73c85b51cee26a466889c09cf30c3c73e866f061a1cbc4898915102a090446c8e790e4a0da474182ef019639ec05480ab1352050c66880f91cce270273dcb2d1cf613b428e8c2b1d02108c4a74e83861e087c3638e831a022752741cb2d1cca39ea73cc72f061e39e2740c92b1b5624ea73ec7230e420e4c0f38add002a24ac71388df0b6a39ce6f9872e8db31b6473787230e420e4c0f3871795ba2c7432687169ce3053c2b64e6f9cde343c6154e6f8d0a1c5e4a9869912ad1b665d782cf1cde16c42dd85b51cfa39cc398839d0e2e0ca458e87051cf6035c176881711b239c433786d91a7e0054329864d12ae322c4474e73859e244c48a881511b22cbc72b8ddb10fe0da4392872303ce39cc6154e7d9cde16d42dd85b1175e0b3c01081ef1cfa1cc41ce871706522c743828e710db21c941b48e7b01ae0bac40b881911b22efc69f80151ce6194c0e48c29111d39ee61589430a8e24aa36cce7b0e3e0f9c1f2827d0db20b3456e80971286151c0ed4e7186521c8c3908e710726205c56e8aeb129e0c0c4a98e7f83fe321273ecbaf03de008473785b50b7616c416789131222245440a882711b2395c7388e731856079c39283690ada053c38b83569cf7166c6164e738cde247c49286851cda255a738c7230e420da41c981e705d62b7406b8e729cdf0b3c3978913102a39bc738887f05da0da406b87251cf3079c6f98e77985639ce4a18e27125539c61d0872f122620541678917115a244441381eb1ce639c4392836905d60d5c0cb8e7b0bf539c61678e710e5d39ce167872103ce39da737c72f122620541678e730e2e39bc43f83690e4a39e43914e6f8e5e244c40a81eb1cee39e4392836905d639bc73dc4fd107939e62ba8e6e9cef244c40a87230e42) (q (ReplayFast.packedGroup 6 0x10642bf8d7d02e227e42fd8ef7864e3a8220cc6f714ce0dbc43f81ed059e0bac6ed8b2f1dee15d42be84189def266c1cf83a1059e0dbc38b879701121e8456187db0fea203c56c8e550cee3bdc2fd872f194e072c0918ef98d4a0ae4105822a9def266c2d885b50e5a29dc70b89f9019a1dd422d86669db333b46c185750afa3bc476c881510aa09045da84189deb143c53344199de20b3c5978ddb0ef61ec41b782eb01962b641cf83a10dee299c4cd8ac30b72143c28983fd082229542618ef3019a00fc770841908753bce53380db13f202e4059853b0a3e29da778c2cf06de275c4dd8eef8142029c37b88ef11ea2f4442b82eb0196144c1fe84111dcf110c4db4ed9859e3b64773801f003a000c5978eed90322efc0954ee79db2244c4148ced0afa0dbc3898d83073e0e841678ee7005e0024016899b0dee23bc47b8bd1177e376c768812d0f320d6c2f988090e5e198c12a4ee79dca206c47c891310520dbc3898ced0afa15d46c1839f07421bdc7738eeb8e5e3ba63c98aa29dcf0e7c1d082cf06de16c42dc8ac31ce32b641318e7106b53b96489882919da15f46c1839f07420b3c1b7887f1bb63b440f68ad90f320d6c56188090b7209543c9872e9db333b42be8d831dca3b644fc896b12523b5e1cf83a11dad3b9616785b51a7a3b945b089589a7b00cc0178d3d13353b96676857d06de1c4c6c18edc9dc710442864ee190fe376c76fc1ed15a53b762da8829073e0e841678eaf1b9e2b646ed826310220d6c5ef81551db713d405d851e9db333b42be8d83073e0e8476a8a771282260c76bc6f711de2f446ed8ad9158616e46e74ed5873a3802769c6a10d013b461678ddb05d61dec05a87cd02a93b3e006801109ed373e48988a90fb2373c5614ec3962a37f2757c91311521f343e387970fae16e46e7cb99039617fa6d5c2cf0db236ac54a8a170af233b44828eaf06220c3c6e78ab09d63066c2fd4eaf8af233b44828bb5102a0b3c1b786f705d62ac406b8dcf93fa389c6dece6514f536ae16786d91b563abc5058eb11b7a373c18789f11c4e29bc27685bf1be21cca6e7c2cf06de373c3998913122220541208b7d104e0bac676835701ae13f40cf89f10a3e389c5374dcf859e0dbc0d185bf06ae29bc41488151b9e0baa6deceb114160b3c6de8ec3061e27c47138a6f09da3b346f887309d87271c4a482cf06de3b3476187309d9b1ab45464dbd9d62282c4e3894913160b3c764830f13e2389c53784ed1be21cc46de8b1c9d970b3c6f44ec9859e0dbc7608b251d87244c488881516fa209c72b8ddb19da0d5c2c08ec30f8e3182760c2cf06de1e5c3ce87cd1d8233b438985810b06318459bcddb04c62cdc4084ec1859e241447f8815166a3b0c1ab4eb194162a441888aef11da2d2472387309d5f0b3c1b7857919da23fc59a8b4906ae0d54398873305263b142bc8ced11fe2d2439985b90b761cc41b782cf166a0d541498357121222b448288151a421ff47528eaf135625bc3cb8ac30f9a055406c82ef0a02077c7494eaf9a423a9439985b90b7616c4398829317d220541678eaf061e3ac44d3896b1d813b1e06c82ee9d633a947588e85137e3b063cb8ac30f9a3b02758ce2713053abe6908ea50e6616ec2d8873105262fa440a82cf10fe395c6ed82eb03da035c7578e851d613b162dc85bb0af233b448288151a420b3c1b78db3135625bc3ce8ac30fce0154752815500b6036417781df03e13b0e1678e5705d603440aa4db38af233b448288151a420b3c1b787fd1b660c444cd89d7158601547528ec182aa036475fc2ef0a023ae60f68e929d4b13c406885009b6715e467689051a421ff448488ad11fe2d245da8815059e0dbc37b887f1cae376c175899b13ae07b40688e969b571b641d0839f1d4a36cc5058eb9061e36aa75dcaeb0fc536ae6d589f09d73282c167836f1d7227c406b82eb1022206c4858ced0e2616042c18eb51d753af638286530abd3aee1b782cf05d620645df8ebb14dd1c2632c87089d770ca44e38949197e2c74526864d18522a3c0e6867d17193ae66d58a0a974f16f45d34eb7894a14726d5c9c71292262c1b78dab1c4e2c745268a6f1b7a19342768a8f1516108c75b85810b062c643ce8c610cfa0ad46a74b198b7a2c643b94eb789da0b3c759cced1bd320f44824db3873e0e841b7857919da241448388ff121234843df881511b22cd45a488ad1b6637a421bc32912de24b44d586f1059e1c5c3ce8ac30f42207402a87b70636035c62982ef0a0a32842788e93140e04040ef835b02aa32fc0e48a030c0210dc0934de986520b3c17580d71bd2278a6d9ceb3061e0c342bc8ced121222b448388d9073a3adc58e86530c9a27a44fb89f3099e1a6c6d94eb791fe2424456890711b20b3c6f4cde91d6b13b43f24de9873a2cb458e85470ab637a4524864d0e5a29d42678db38d9636cc3004eb38af233b448488ad11fe2d244828241102a34841cf83a1059e0dbc597887f1cae376c17581ed01a2035c75985b509da147c6d7802f1d2d3ace7578e271d63260c4df8e969d5f269c4b58e969d4b3a945058a131d5b15e460b8cec9d4b3a945488eab86221bd4754c311059e0dbc47788ed16fa2f4467682eb1d4f13f43f24ea5873e0e841ce870d068615e467688ff12122d244568e99061a0c44187899b13ae) (ReplayFast.packedGroup 6 0x46e6d586d907420e7c08e8a051c4a284c1948b1d0e0a36dc29c854f13c6281c50185b51e3e046c2bf8d830392048648488ad0bf5046e4b789ab0242022446787970f9a2b0c2da892d059e0dbc7908905120e23fc48488150482236459a8b49115a1cbc7058ad91e3a046c177826519123c5a08dc2cf0236049406685230bfe055421184cf06b6092c3594e0b8afa382a090c5b5083e130c77c872f1226215412084410242148a78fc5b512de26ac167836f1e3e1e5c0448ac30f9a1fb47918d7d102a331a791c2cf06de3c8448288ff102a2cd443f82eb019a05541ad81df04be07c2790c92d13560dbc67687130afa3c7456c4f1f8b6a107c2618ef90e5e244c40a885504820bac22081190a453c7633e8f178c9a284277cc6af14193896322830d06260e7c1d0839d1b9f305c50289e30f5625bc49689ab059e0dbc6768d830e2615f46e7872f1226245c40a8241115a37fc5038d310f5a2b641368e249a631ed43ec8ac3039634c26e7c96f125a26ac3c98a0e97cf1ed46e78ac30482129407fc5230a3a02f407f47ab8b6216d470b8a068c8b25bc49689ab073e0e841b787ab0dee23bc47688f716fa2f444138b49177e33b46c1871310fe15f41368d8915b21e643978ac3119619123d5c96f125a26ac1b786f711de23b447b8b7d17a22d244568ced1b061c4c43f857d04da3c6208ecdab0db2047477c87ab061e0c34757839f07420e74167836f0e1a0d0c59687030aa6153c78789a7125227a42da8be7120a23fc484881504822d244568ea30afa15fc78c8eeb03de1eb4712c2ef1e36036a5f3c5b51252269c1cf83a106de33b46c187130afa389456c8f1717ce3baa78bc79911962b643228ac29c4b19f471247ab823a0c3c18689eb1c4e296c2da89bb127a3abc1cf83a1073a0b3c1b7870d06863c5c48288ff121220541208b49115a1cbc751857d0afe3c640f782ef1e36036c3d587b30f3a03fc25285229e3702cc27a851e9e332b647868ac29e2f16d44dd893d1d5e0e7c1d0836f19da360c389857d1e2a2b643da87d91b9e2b0c0e582411e2e245c4568d318bfe34c424b84f501fe148a78bc9bb127a1cbc3c98a629e2b19f45328f138c9a2c7277cc6d9068636ac08e831114ce0c3c4fc8d4913ae266c4ac830d073e0e841ce82cf06de1c34738881510aa090476988ff12122d244568ea30aea15f42bf8ef89df7032c2874ed386220c3c5338e710482215440a89f91a920e7c1d082cf06de33b46c185750afa3bec4528b491da61cba77dc30f062227e44eb899b12b2299c77ccee90aa2295477587ad15b23bcc77ac1ef05dd3bae3ec8ac30396130c2ff4ee98622299c4eb899b12b23bd477180cb0a1a295417783fd03de088c56c844309862b0a769c9d7133625641cf83a11dd139c64fc8d4913ae266c4ac839f074224144898eea9a9316c42da8e1714ed047608e8418895325ec1a6c32917e104761ce811d0146028405289bb06521c146db8539134e26fc2da8daf11521efc1a6812d1a9208aa08ec39d023a1efc1a68e71024600bc0168031025a0ca40e183eb056208aa091c36f059e205417580cd1afa21fc0f68ddb165e0d341cf83a10952241c47f890911862cd45a488ad08b61cbc0918ed118c20d6c4008efb0f39048e397839f07420b3c1b7857d0e2e17ec2fc80891586048c4ca87f5101e3be472a445b873e0e84167836f0b721cb43d08ac30eea2b6472a845b0cee199a254c36f059e205417580cd1afa032c6ed887f165e0e7c1d08ced0e2615f47688c610f323b843ce88cb0b7212a41ad882d12321cbc322c7931da512a640a8b2f1afa15f4630879d0b7220043bd87b90aea07b465987bf04aa20f43c9866509e60fdc3978101122a12a42fb84c3025a085c3228f13185e29c2789ca5b148e3c2e1948cbe9ce320541b782cf05d63c2c48488ad1d5e39c42bf81710bf616c42da8f011e232cb4787c5390aa627b2738cf0b121222b447f8b49102a376c1678b2f073e0e847388f0d8b721c5c5cc857d17ae17fa738c36f102a0b3c17587971ce13c2e1b78815059e0bac6ed8b2f19da360c2be877b1ce31ec406d80b91079047641488a9120a244c67685751db2205c408881917222f7c5df8e71023a00cc017802d12fe04ac09680cb0be630bc2918982823b3c24676857d06de1c4c6c18d8902393c2600f801d000604aa08ec72f17be0dbc3898ced0afa360c1cf83a10f263b745cc8773094a1a842ff8a631e0e07bc1348df714e2148c08e822c9e0f1e64782c8cb0d013b761cf83a10f2e2b0c3e68f049b130e7c1d082cf0b7216d42f9879715862f943e687b915b2098c1ad81551cf63622738ce711d5f25fc6db896a9ce33b64408890519da15f42ba836f0e26360c414839f07423abc7388dcf1dba3c146db89289e0b33b42be836f0e26360c1d082cf15b2098c1ad8155017e1f9276ec93d13d63b74781ce2714b539c61cf83a1059e0dbc2d885b90b6a2b0c73889291c4e2502780c9eb1d0a296a76cc90519da15f42ba836f0e26360c4898829073e0e841678b2f10fe376c1758ee51da207b463080cb12fe0d6c4008c2f04aa260c3318c8e88333b644828bb508321bd44eb44199db2241440a8909115a23fc5a48b35120e230c5da824110aa0d3420c4eff882218fa77ec10b02913bee355825488330dbc16782eb0dee))) (q (q (ReplayFast.packedGroup 6 0x206c42b8b35177e242c1ab835519da1c4c131857d0ef61f3405d8db713fa30342a78a59007e04b409581c71ca502ee0cf80bb02a939365358197156239844ef89a312c20b3c1b782eb1b9a241447f8855166a0d5c05a8f371c9a3b8441e832909e6309c3824f3794d63b366db89fc9b9b0dbc16782eb019639844ef89a312c233b42ba857d185e143c2898a7b0aa6153c1fe89fd14b2033401f8ee109e6106c6e682cf06ae3b440d18602832f2c5466b836f059e0bac0658ddb14d639844ef89610aea15f45ce85130f2a20a420887af06ae1bdc52c8ed1016a23dc0cf819701b62efc01f812c92bf36ac08d8a6b142e2a5416786d906de2c6c5588ecd120a205442a82eb1b6e27f47268f03059e205417589fd019a285c42a89df13462584770883d09e60fdc53d8e1f0ca619344af8aac9c9b032c5358e4d184e153c52c803f09923cd62208423153d393628883fd0822393452c4ecd94d6285c58d8ab106de33b46c187130afa199440b88191722215c5df8ecd0cf22a9a766ca6b13be268c4b08ad91b6e27f46068c270a9e296401f8ecd1e620a54799c28b04553cc65618f2b8986107c2204ecd834a066c0964c0d8aea143c2868ee301960ff452c803f181919962ba89df13462584167887f1bb60bac0f6879901962024617850f0a2629ec2a9854f07fa27f452c80cd007e3b84279841b0cca1f441ad8dcd90522154120843b0be214723e8c1a11da1199614882550cca1f4441f4b1b988233b46c185750afa2c541b78a6b059e277c4d189611bb60bac3ca80cb0f5e144c1fe84110dee296447788f510ae2c6c06d8ee1007e10fc1fb883a963702e441d411b9b561b6408d8a0b14be373479589c71292262c167836f1e5e241447f8815166a2d2417583570e621ccc592816d016a3b340d18b1a9e5f0b3c1b78ced0e2611ec59b8f2702de05e41ab82eb102a20a2796c16f06ad373652f8dcd1e570c441878a911b6e27c26e6c39f0742297c4e3894913160b3c7928a9106522c743828db70a72153c4f88a6f149a00fc794890511fe205442a8b491bb635f46e6864d0b7a2a2c5478ac308462b6426584409e530b3c1b78ced0e2611ec3fc8f2702ea05e46be8be3025d3c9e2c2877b112d1fe60f78ddb04d21fe41164f2598820dbc4e38949059e33b43898c9b1e4705e4712cb1505d5326e23d858511323b0c030411b9b560b3c36c836f0236326c50289ab125a38941868f230e66244c4888241176a2df44138ced1b061c4c1ab83550afa098c3bd87cd0de6284c38285390a9e281c5018edb02aa067c291842314193c8e18685b5140e3c845b88a129e430c4c78fc7ab13c5389649689ab059e0dbc7308e250e66244c488881516fa209c43f8ced06aa097c0ef857d1e3b1e54757c7eb03e13a2604182549c4b39844b789ab059e0dbc2dd85b91c4a241447f8815166a2d24175835706aa1cc405a8e3c9c4b16d450385b90b7616c4730896f125a26ac167836f19da1c4c2ba857d0be236d437b8a130a7230bc70f850d0a56032c1fe8417088a0bac501881710ae10e26dac2cf11de23b45e88827169221fc1aa873104da3a2264dc2cf06de36d464d830d06220c3c71287331226244448b88150482209c456835706aa2df4167836f19da360c389857d04c63c547578b2d1e2f154c7878daf12523c7278ac9591336275c4fc87950ef61ebc3e68f111e2e29da788c9d91c2e37fc2ee85d9075a2bfa712c5b51e2235266a489f8993736d4167836f1cc23bc478a886b9cc20b3c1b78ced0e2615f459b80070e66244c48889170f7e205441388ad165e21fc175835706aa07b405a8daf15b21e543cc886a800f33b42f985b50b6215d4167836f1e3e001c05089bf1c2e30bc58189a7019603e464d812c800f33b42f985b50b7616c41b78713166e15f473082cf1c4a1dec003802f005a260c3e68e1702aa25ac1ab812d0f7e20a2730c2cf06de3982435ced110d61ebc4048f209de30b3c1b78ef11e2b241447f87bf102a2cd45a48b2f05d60d5c5f48733016a16ec0aa87cb0f5e1edc06d8101107a1f4c0058ef9014602840964ef1859e0dbc67687130aea15f459b8ef11e2a1ccc4898911122e1efc40a8827115a2cbc43f82eb06ae0d5456c8c610ef607b405a8ed110d620043d88f21810602140cf819701b6095433885ff025a00fc2694f1599da0dbc2d885b50be63c5478fcbe51282385c4944f15823a389437b899a9b6b0b3c1b7893d137625fc0928db5061e27ac7138a5b0b6a2fa44898911102a09045be882719da360c38983570afa3c5478ecc610ef61e543e387b11e2f3b6c06d815505de067c0f685230a3e0fdc3ba4e619b06241447f8815166a39826dac97f137624f4167836f1b6a3c0c77c8733122624443df881516fa209c6768357065215f47688703033e065c0968653007e291a781cd83157e35f277cc5b90b760b3c1b78e25120a23fc40a8b3516920bac1ab83550e62033471e4e258b7216ec167836f19da1c4c2be8b3715b21e6456188cb1c4a1cc44898911102a209c76883569c4b1ab43518680966f0b3c59b4db5937624f4167836f1c4a16d45f48913122220541208b7d1bb60bac6768d831e3615f46da80da9c4b3c0c4f54125937624f453383110dea0476167836f11de23b45be8bd1104e2d246768d8306ae1ccc2be85bb1da1) (ReplayFast.packedGroup 6 0x48e0918023003e2564282831116b22cc2091c39f0b7216ec091832712d6046c3ce817d932a04ce3eb8e1482470e740918dff12d5048e1cf839d0b7216ec3ce87d7039618044ca8dff023727ec3af89f681bb046c36c8a2f02fa287451189ff02462b044898911122a245c48c87bf10aa09045be88d9115a233c2be857f02660372093c3710e26098c1aa40dd943a26bc4b989311b6e279419487030e0a14e42a78a1f143600fc7958e3515b21e543d78e5b1d462b0c07e81c70356049c76d80dc9d47193451484cf1b8b1a8c6e24e5b87420e7c5614e3586e21c4c33e8e5a919f233c58e83290e0a153c71a4e5b8c9a28a271cc5fb0bf2072c23a8b8c9583046c36c8a2f1582048a70fcb99094a1102099c5750b6216d42f985f1143e14e45818e1f185e14ac382850d01f2032c20b830d02660ff422289e5143604a47148438958305f450e8ac11e921cba560ca23119f16d46fb8a1e8247046c0918913176a1ea63798a2a8247046c51586d9145e26bc4b98931144627fc3d483150dee23bc47b8bb516fa22b40918733198e0e841cf83590afa233c79c8a2e86b31ccc1cf83a10e2a1c442fc871706e211d456d412393fe0c5437b88ef104e2df44d78973126216ec2dc81230afa15fc56087311e622b0c02a8ad906e21c4c131835506b20b5c0aa4ac1935e25cc498839f119f233c56141238b7216ec4ff83150dee23bc5be89af12e624c438a871106e20dcc56087311e62048a560c5b90b7626bc4b9893115811ea65158c170f51371e2a88ee28f5327940be8a1d135e25cc4988a230f5215f42bf83530e661cbc1ce83a1073e0c9c6ff8a1f17ce233e56c83710e2619e451347a9945605f450e89af12e624c451187150e220dc41b987a90e660e841cf8cc11d991ea64f283538b6216d470b8a1e86330dc438a417d944627fc79b8a2b02fa244448b8b7d115a3cec6e38f4682fb3cdc51589ff119e0c645118e5b120a241c484890b115a3d2c2bc871711b238e44b983a1135e0e7c3d087b715861efc6908579126216d43968a1f1e7e3cf41b980d5039214040be86ed1d260d4c73d8127044608743d44e5b93fe288c79b8a2b1e76371c39943199e6e233c51189e5145615e44d789311d463a444888b7d0e2a1c441b883730632396c56c881e9d232fa43998e91143d3a8e2bc870d06860e741d0839f1e7623fc4848b49115a3a8a79bc8cf144627fc18a8f41181e288c2bc89af12e624c439887330b761bcc47788f716fa22b438a871106e20dcc79b4f41982e0e7c1d08579135e25cc49887150e220dc41b98c0b1152244c76648cf944627fc4678a2b1e823d0c47f8b491e971cc47a4cb1d0c9a3a6a7a1ca2313fe233c5158f411e861ccc48b88ad1e8f15e471c4f459362005c43c4f43944627fc4678a2b1e82371e51185b5143e16e42dd85790e221c541b98371135e25cc49883291cb62b645618f310e62245446c8cbf163a286c3268dc714513d062bc89ff0e1a0d0c1ce83a1073e3cec482890711fe242448587bf11b22d244568ea30e2e3d0471cce3916393d064b9839f074226bc3d087b70af216d43968a1f1e7e3cf41b980d5039205f473d81289e7f0ca465f8b1d1436193451484cf056a1b2a79ec973135e2b0c4988ad91cb62c743268e6d14513a8e19489af12e627947138a1f0b6a3a8a79dc329073e0e841ce8579135e25cc49887150e220da41b8837307ce070c72d8ad9158616e42fd88a516923ce63b98a249cb719ec7898a289ca712946d348cf944615e44d7897312621bdc47788ed11ee2df45a488ad0e2a1c4438b837106e6394c39887330b763ce479886f711ee22b447a8b9111de2d5c2bc8ac30f3a02240678ad91016233c00680110cf619dc23a847905721acc30085051c26396a79cc6f711da2d2447788f7115a15e45be87110e2e1c541b883731ca61ccc2dd8731135e25cc4988f379d9a3cc63588a249d9b1c5c3ce8f190fae11d470a4e53935e25cc49883a115830e7c091cac315b219dc513411b8236048c5444865822e17ea091c11b1412048c08d86d906220c3c7298a7d150a27bc7988ac1033e2192729c11b14fa048c1878311061a046c36c8e531d9a3cc66db89ee9d9b048c188811b1509394e1cf83a1073a0d0c3868a85033e33b447f8909169222b44c389c313de3a8c560ce271341067e2bc8a5c8247046c504811b14fa046c36c8123128a270c08e86f5150a270c4c389451cc2067c27c8ac113de3be4399891116fa21aa560cac111fe2d245f48e2714d92b0627c886a8247067c1a183a1073e39343788123102e206c42b890b11ce33b46c1847b128a261c4e18db7065227bc3828539158229b401f87f915b23cc2091c19f0246393257dcdaf0e2e17ec3ce817115f5048e27c898713863b646db812313dd39365428c411386261c4a28b15173a3b920cfc2cf06de067c4a28987138629742bc8ced11fe2cd45a483550e621ccc59282930b763b02432cced10ca1cca6d5cbb5181b1bdc542419f833e29724afca610d3629920cfc2cf06de15e46768905102a2cbc43f8e571bb60bac0f680d10af233b448488ad11fe2d244828d21073e0e844c389c31d2d065e74c8a5c823736ac08d8a1714d6065c188830f1d9a2ac20cbcdab023629ac50b89df12c22a5416786d906de257c73081971562393440b88111032)) (q (ReplayFast.packedGroup 6 0x25144c389c314122a1c52e8a8500fe233c6e0805f024623dc1cf8e5b115a1e5c70487db0ebe072c54189950c01015e06e8057158224647618a14934b1a6c5064919934a37ac2bd85771aca020606b830f0e660e7c1d082cf18a223bc47b8bd1115a2cc41768daf1232020474149a58e660e7c1d0872f059e2694534893d137625fc53383110ebe299435086f50f2e23bc47b87db17a222b46fe8ecd1af70db46bd4ecd839626542ff49a58af63594399839f07421cbc18888cf1b8223bc47b8bd1115a2cc46d789a5133e1d7c608c9970d36263a560c575059e16c42dd85b9182226ac496896f142628142b5856d029e2b044f1831318a2035c4778bd1104e0bac1b58e091cb63b343984ac18b6a281c2d88ac09d9b0d741ab8261052638245614c118be216e476d830f182229a449e89bb12fe299c4678dc111de23d45e888d918da1d7c5328ecd1b131cb472d86c508f62b62608c30f0be6035c60880a113ae04bc5e08dc098230c3c2dc85bb0b6215d4167807f155e25644cd856d029e3624398875f15521a8c5618e0906d630446ed4d8980fe266c4ac85770af60c3c2f885b90e5a396c704875f06d6376c55488171022206415a88d9166a2efc6c486c89db716d42d88575044a27ac7468a5a9583042c56042258be216d42d885751db6370411288f50142269c4df8857021614b42998545082e11044db4edb93f229dc746c10b158215aa3cdc4b3085d08962da85b90b620c444678dc111de2f445988e090f36048c019896b1306042c296854504491e6e1ce8e5b12d638044c1407f8b7216ec48c839f00fd048e1888dc111de2f44598812280af0b3c06e80570f361ccc1d0839f1d1a28544d5892d12de284c502831318a2035c3af88ef11ee28445e888ad1cae0bac2fc836b13293a36399839f07420c3c5ad8a69127a26ec4bf8a6718a2233c3af88ef11ee29945e888ad18da3a7a5adc30f0e660e7c1d0872f059e035c73d8e8d155e25644cd875f15521a8472d80551db60dac0f78ddb16b620442788e93166a09241ad805b02a93b6e4cd8959061e035c73d8115133222a469088151d2a3b560f682ec9d1b0c3c06b8e7b18a2246447b88ad0e2d1e6e167879b142a26ac496896f142628141898c5101ae23bc47a8b5717a223642828e5705d60dac3af8a111d1a2d445064e8d8b7216ec1cf872d1cb61e744ca8ad9101611e415b86c88f370c3c3cd8a6914ce314446788ef11ea2f4446c875f14ca31b47468ecd96a22982746c97f137616e42dd839f0e5a1e747464c6d859e0db46364e8d92fe26ec49e8c611cda19cc531479b861e035c73d879b0e6201fc557875f15520c3c06b8e7b00fe39f634d8a9a80ff035c18785b90b760b3c628891911de01fc5e88e7d05d939ee05380a30142180409787bf11511e6e1cf80d7061e16e42dd82cf12322abc4ac899b1cb61d7c554879b1a4220546298eb905d91e6e2dc85bb073e24644cd87a10f6e035c18785b51d1a0db40e48e570f36206473d8bbf02513a362d885bb0b720e7c48c895912b627644cd8e5b10523a3446b872d1d993a36167825d06d607bc56e8b5b0ada3a4c0a78e8c9d9b256456c899b12b239b43398aa29d2f0b3c5ab8bd11d4a376c17681ed1d2d246606b830f059e314446788ef11ee2d5c5e88bbf16620bb40f680cf005e00b4095405781ba015c50a8a1312323b0e3af8ea3942238d66538a0e9c2b369c28f491993c625bc4d585b10b7616e42da8a07021614b42998545082e280c48c87311c2a1d7c5084e15899e1a8c379879d11ea1e2c42b8041088124662da8a070b62042c2998417073a1cb419383090de628340ff88f515d6192202bc0dd00ae24646f5ca690ebe37aa48cce1513ae24646d74e1598c63596557875f155233c66538aa298c71ccc1cf83a10622233c02f8dc111de23dc5e888ad166226942fd85f9133e072c3af87d9132e133456c405781ba16c42da805714d2299c4f58a5b0622042c37a852d0a6623dc2a288ad11e6291c193875f14ca133c30081c3028635942b685730b3212cc232405781ba015c39881338266029c05189d717bb180448ccbdd1b81015e02b817d014e028c67846d99bf227e2099c5b50b620b3c48c881510aa2ed46e08aaf13f229dc085852d0a66151420b8a5502660db406c8e5705de088c36c8440826724645da8dc10b6a29dc4fc85b1021614b42a28a550a66105c4cd8959155e348475288550b7216ec1678133114e1d7c4138aa90d46133c561843900aa10140aa8ad906d60d5a48cc5b50b620b3c414891906da017c1ab89f914ee053c0858573158314b429984b30a8a10ba48cc91913f224a44b58122923322a4099c5b5026629dc4a08983024504ce2dc85bb0b62042c29685330a8a105c1128aaf133629543af8aa90d46133c3ce8132844b0c446e088ef11ea2f4442b8b31024600b44cf897b0ebe36c44cb41238622318c112405782fa048c02b417d976a370477b89f8824716d402f89f91daa29da02fc3110dee2bc472b4057915216d4091805700be05f453b898306223b5a0bec5b1119e266c4fc810b0a5a0c9c2a2817c919f0c44761417d91520e7c2dc85bb0f3a1f5c0e5860102fa0c445578a550db3133c3af8aa882fb017c02b8ed71d41048e1cf85b50b7216ec0918a791282260c3af879d02fa29d20d5c9951c29) (ReplayFast.packedGroup 6 0x396406e4589807e10fa110c22102363942264c6a51549088608d82211d860372110c05702360374110858909912ad64ca8ab48b130c4437a88ef17a237f459888f7115a1ccc1ce858912d6380469e44c981ba015c08d8221099124660e587970fb513263998f1f06220e7c1d08dc111de23dc5da8bd1115a2cc448c8daf1dae13243cb87db03963ce62ff84730bf513267a3872e8443088478f84c91e7919ae01f8e1e89931ccc62888f7115a36bc18888ef17a231b459888f510ae233c397866b1e8e396c56c8f491e72132472584770bf13d262ca8f3a8cd71ccc397866b1e8f1aac3af8aa08cd7165462888f7115a36bc18888ef17a231b459888f510ae233c08a8e5b15b219ac79c8565099214341fe8e4a8cd716541888c5111de2f443cf8115059e104428980cb1dee0bac2b88369068e1164393866f0d0a19ac5504221862231444778bd1166223dc4568bbf11ea215c46c88cf0e5e1ccc65386a1150216541108f3f1e7634f2110c5951b5e2f44636839f0742396c4ca8ad90bf211dc23d8e4b0d9a08845288f3b8a6e3b8a110cdaf17a231b472d82cf14e608840658f3a84432f4417681ed044204ac7a1c0fb0ee23d06279883a9e77165479d85128b1336bc2c44f3d8ebe2a0a79dc3fd1b5e0e7c1d089951c9610445284ef7830203140794d3d9a7a260a2c4c72f0d421ccc1cf83a10b112466399839f07420b3c1b68d7b15f60baa2c4c9190f2e35ec3ed8ecc8237015c06e811b14262abc2c487311cb31d7c73e8aa89bd7060428945898b622a142ca856d029e16d453b89d7133616e42dd839f0e5a396c6a4830f0ebe2aa42c482cf06d60ad46ed88171022236459a8e790d8d1626187859513ae266c4ec895b12b2162440b881911b22efc6f580d3039204a461480f914aa14dc2964deb95b239b42338dea8b130c3c08a85950ada275c4cd89d912b625641a18c6d1d062b644ca853708ce29545b1803f0e4e19bc73688d710aa3bda08dc05709f2396408d83130dee23bc5e88c6d166223d446c88270b6a16e42dd85b100ae0b3c06e83430b1226ac4b78a09140e1654741856d0a6e053c5018f3b0e620d741ab826105260da456180890e4e2b64407866f0ebe132415b86cd14213cee4b789ab0b7216ec1cf872d0112203c3af8a1117bb133c36286cb04d20ada2c4c11b06261bdc47788f7177e23d442b8b9100ae037446785890e622f743af8e5f95061a6c53f442b807e1104215844297bb0c4c5e88c6d1662209c2d882cf06861654741856d029e0d741ab83690e4e2f7405180a1025e0b947474bdd8b6216542b685b517ba1a1453a869914e52f7614985b50b7216ec27c853717ba1a6479f8ac3100609540068e5e97bb3ce45ee8f1f8ebe265a5eec5b90b7616c45618f1f15b1162646783130dee23bc5e88c6d166223d442b8b9111b216d42dc85bb09f20374396858917ba261c72d875f15b22a0c736867315012f761898c6d166216c41a18f3b1d05162618986f711ee2efc051805301422f74097812d0b12033444987b302013cee2ca89690e5a16d42dc8f3b1306270472d875f15b229d423384cd16c631ec3624f3b8a6e3cec79e8f3f806600b46d8897a9e7b16c42ca856d12d21cb42dc85bb1cb639b456c866f08ce3c7c39389b916c53cee2d885950ada0e7c2dc8f39007e3c7c56c880d1cb60ae4018822a9e731d7c5294f1f822a00fc2648ef78882110c20b83fd0a66144c087818101e53a0e2ca850d0a1e15b42b58e3d830203140b3847f0132119208dc5b50b62015c7418e3d0b62037477b85b50b623c7c08d8f37934e362670b89be823716d42d88e47062237044778bd11af62cc447a88d9104e233c2d885750ada053c2f885b50b7216ec27c82cf1b121cc41ab835d06d20a4c3938ac30f5a200c342811b0d3209540068f3183da036c1764d898b6236243af811a9af70b3c6bd4e3d8b62037471e8ef793423b6e70b89ee9c7b16d42d88e3d1d0727ec70b8a789c7b2f742d885950ada15ac0a78e3c97bb029c0518bdd135538f62da85b11c7a281c70b89e29c7b16d42d88e3d1c8f25ac70b89829c7b0c446e088ef17a22cc447b88ad0f3e209c46785b50b7216ec2d882cf1c7a1cc41ab835d06d20db414987270f2e1f6c0d58685023538f62da85b90b7616c41cf872d1cb61e5c3ed880308b225a4167875f023606ac1b6887f05d60d6c0f680cb04aa144c23f8d9f011e199c6f5cb6318f5046e08d81239c2e29d202bc0dd00ae2a4c54881231acb1d7c5478c63994e2a32091ca0b0622297c16780dd0246035c02f88cf1b8223bc47a8bd111b20bac17683690ebe2a3c6318575138e25244c58727151a19bc34c87310d8a12645604c639b8223d446c88ef16ae0c444e3894913162c4c2828c7908f211c472386c48247048c06e4b5b859e0bac1ab835501a2068c71e4ac19cb636242398ad88247282c1888a5f059e370447788f515d61d7c547812316a22a2a091c9f1138e262c1ce872d064e02042de84a314de042c1848bf5151502061cf83a10f2e227c2e0807f89da20ea02bc0dd00ae01fc504812314ba2d6c542857b0aee0202091c12314b92466399839f07421cbc35087970fb60b3c7668afb06da0baa091c733024615ec2bb8945130e270c54283111b822ed476b4123950a370463188f7115a36ba03fc5bb0b72))))) (q (q (q (ReplayFast.packedGroup 6 0x3a5c56c885318f536ce40a88550ef231ee2028e4a8ef30c3c6368ddb15b110660e38ada8267015c06e813318f636cc4898911122a245c40a885511b222b43b2841913f60cfc555882712ba276c27c82cf0c8a39146e48bf114ae133c65c86c50ef20db47964419861e31b46ed8e45155625744ed84f9065236d429c854f14f2106452b4db58e0e36d42ba8bf114ae00fc2678cb9088216c42da84170a5629e26dac50d07fa194c4cc8a569b671cc47218765155531ee02b875b01b92f9e63d86c6883316d42678cb90ef21b12099c05701ba0e741d0839f0266244c48a8917102a23644568419061e1d6c4fd87651556390c5f386458b6216d43224be797ce0c341678db306da0bbc0bc8dce97cf0c3410f8be69b670c346e4830f13f6154c4ae89db133e0b3c6d98db49b930ad45f3cbe70d9536d618789fb0aa625744ed899f061a265436585fd0562087c0e183e306d20bbc5f880cb11e605326d9c4f90aea36d428780cb156b0b3c1b58ef48833037402b8133122e22b448a88d91222209c48988150eb61d941948aab0832276c4cf82cf073e0e841ce84f91b66390c6e48ab506da0bac6e7c1710bfa2f9e2678be6956b376c1678b2f132a2ad473686cb0bfa1f6415881c315b20f8c339836905d621fc0f68e549b93376c1678b2f1af636d63bc8e6c9b67276c4cf8ddb059e2cbc1cf83a109f231b44ca8e431cda1de42fc4be797e2295a577c54f1dc519167428a78826704cc20cc5b10b6a1d6c53c8b03021e2332112cc2f1dee15b20b5c765023904ce3b2875b023b2aac041cca71549015e02b811d1426020c186830f0266299c548857919da242445688ff16922cd448288151a420dbc167816b0e661cc41ab8355164a16ec1498db282d727e44eb899b12b22a4416783a1073e3a8457d871705de140475c8e5a82670474542811d1426015c0418a91061e352427c830d06de0b3c0998913122220541208b7d104e33b46c1857d02d6049c78a835682d7047402b8a13010604cc4888b7d152213e47694133823a284c02b808315220c3c6a4836f026633b448288ff1212205459a88ad0e660e7c1d0872f13ae266c1678afb0e2e17ec1778e5b0f3a07b40f788030fae072c0b5835b1b920952099c11d00ae284c041830f13f20c342ba8f1114ee2a442bf857d1a921ccc1cf83a10e5e13e44eb899b12b20dbc1678e7117ce205442a82410f5a2b640f782ef1de63ba2041ca9114260dbc16780830266299c2bc8ced11fe2cd45a4835706aa1cc4112873281072a445098083150904963b88e5a823b015c08e8a0b0622049452f8ea915dd049627c83111e49047602b811d062204947568a04844b0a4c7624125823a015c60783111e420c4c1868733073e0e841ce84f91b9d047622f8057023a25bc49689ab0c8a1ccc59285bb0dea39841b788ef16fa33b4389857d1b69047602b8197023a04cc09241978af2335a0becb7f19d904ce0cb8e990831047602b80831c9a1bd44a289c30239020e27c84191cc213e420c8ef080af015c4898bb501063744505408380ae03740418c0f14262abc099830f0ebe299c4fc82cf15522a6c34d89131966244473e807f14ed04ce02b8c0f150a037402b8083181e0b3c5098aaf14ce244c40a8ddb0ebe2aa471c85bb0b723a544fc85b514ee32cc112817d026639f274ac9d7133625644898cb3102a348406b82ed153607b434d8e951586396610186429c73284c533875f1552244c40a8e5719660b3c54d869b1cb227e473e8e3914ed39f61938a9b02162c1c3214e39859e13b471c4e5993ae266c4ac8917115a244c40a8d2101ae0bb408d8d3d1c7337645514d3d98f213ec26685f882371414281857718f1020e02b891310aa03741a180830b6216d408d8a13155e2a1453b85951a9215b43af81151dee2aa474185130a6e0ff452a8999899e392a08dc05712262ed469e805712262ed462880830b6a16c41a1811b13c628247618a068107020c4cc8a84971b17ec2fc8199039613345c64d3d9b8228524ccc0831412046e08d80568107015c4898bb5010628544b4cdc1155d020e06e8057181e284c3af8aa9010627e42ca891511b2244c659822114ee2a6c34d89691b8e295426784230d960864324496993f2275c4cd895909f2371c52a84cf0846244c40a8ddb122e22b448a88d9048225a44cc85ff0332148a637c4cf197205d42ff49999cda38e43bcc47b0ef125a648b88ad12262054167836d1af631bc175408381ba015c6078917115a245446c8913102a24443af8aa9142616544b4882715361a6c554830f1bb631b408a89d7133627644ac84f9059e020c69e8e6d0cde1c9c1b48b6306ae119c7684083955204544eb89590106071c4cc85ff099a1de269ecaa913ae266c4ac84f907420e7c4cc877908f639f473642218b2a14ec28780e312d2042c01d852e8237244c5da8dc080af037402b811b1526282c54882210b6234f44f88e591c2e268272cc9f10b622a4c1a18e591d8714ec7414e59941629bc4f883430b622a4c1888dc11d06154452688f515d62a2c2118e5916a21d7c5474e598e5a1902728c4cb0ce61b1269ec5b11a7a29f26b2c03f185204b406681009a7b045454885950ada3bdc287851307fa314447a8857082229342b2803f087e105c299810f118d08866b280dc8237046c1108aaf0e5e) (q (ReplayFast.packedGroup 6 0x85610a832908b623fc5a4872f1822116c48488ad11fe2d243978905102a0e7c1d085fd156a2bec2bc895e8bfb116c48488ad0bfa23fc5a4872f059e0dbc48288150c8a1f4448d8c7b01b20bbc0f68db10e2e396a6d8ce93107931ee167836f102a19141cf83a11e1a24642fd491b94ca27ac65c8dc9148d1f462bf87d08bfb26ec2bc85fc8fa315f42bc8dc30d42299222dc39f07420dbc6768d830e2615f42bc893d137625fc532867d1b861dec35087db0e5e245c4568ecc842b0e7c1d0836f059e0c3c7818215120a23fc40a8b3516922c2c1758ddb0e5e07b406b89bb12fe299465386a11caa396a10ac2cf061e3c0c1cf836f19da1c4c2be8579127a26ec4bf8a650ce219f46e187990d422024397891312222054413816d96161f4473841238d5e1084688877280b71044288400b89e61472003c057026603743b2800b0b62001c4d08a831db6270c4c389450b7216ec167830f1e063be439682151cb62414483881511b21de46ed867b1cd9001e3b2800708b6048c2da85b90b7616c41b782cf1e6e391c48d8ced120a23fc40a8b3516920d5c1aa87310d461a64044879710121f3463d815500b605b412a81ed05dd31ee00680b5156a095248dc5b51e1e16c47238f370b7216ec1b782cf0aea15f42bf85f10a1e032c48d87311226245440a88d905d60bbc10f86ca92370dbc16786a30d362b0c48d8713120a23fc4848815169222b43228ab51e31246e33e894d15b1048e2da85b10245116e2da8f0f0b621cb419481231c8e116c676890711b2246c3388a731606042c4fa491b8b6a3c3c2d886c5099e246c70b8beb1491246e4f68cbf13d1201e15a867d0d8d191600f802105dd12a633d86c488b70e742da8e370be215fc2be85b11e6e1cb42dc8e5b1b8631ec7304123824627da003c5bb0eca0dbc167830f1e06191422d8007120a23fc40a8b3505d62c2c6ed835706aa03340f681550f9a201c5a487310d461a6412a445b861e0b3c781836f123633b4482890711fe205442a88d911862cd459782eb1616376c06681ed08b600cc0168db10951116e396839f0b76265422d8be5814a1b2a48dc72d059e0c3c78181150b6a16e42d8836f0aea15f42f985f117ca246c6ea82251305375672d8dc30ef231ee15a867d102e2364364491b844a26fa435c0cd03da116a322c2cf061e3c0c08a85b50b7216c44cb895513a627544ab8a751df214e42958b031cb6105c194810f0e0e08942ba85930b2e33b40798075120a144412e885507fa111456c8e6f14a517f605380a30bf908561a18ced1b06239c2be867d128a270c6e1416b99da334c2fc400b80ae03743b284f902660dbc0b586451226244448a8917102a21541208cb316fa209c46c88ad19da360c38985750afa39f433e8329042a00cc48d8965001600b44b587950aa63b8c422897b0816133c21e421586de1c4c33e867119da15f42ba8d8309f20b3c63d886b06ae0d5478b850f01960bbc10a821f1baa1a6c3214dd58aea143c06582ef03da00843838d311baa1b2a698c6a304aa20244e7879898f70dbc389867d0ce233b42ba857d1b060b3c1ce83a1073e31ec7878e370a1e265406582eb05de087c36586a10d36390a63dc39f07420dbc1678d310a1e032c17582ef0042087c4ca8c7b0d95265605389949a63154c6d78d3112522b6273ec2cf12aa274c4fb85530a1e032c55a82eb05de1e6410a88cb0d02321454c4e7186b607b412a4e618aea15f42878e3701962ad456c4e4386de33b46c187130afa19f470e8e37928237fc494464586521d943228def994e1cbc63dc69b152d30be6d789190bfd1916399839d13ee1914415cdff14e919164fb85530e0e1ccc1ce882b14a619144828ced11c715d4317850c9057154c5f5416b80ae03743b284f902660dbc167830f1e0605ac4898911122e20545be8827115a2c2c59782eb1bb633b4435871303da032c06685750afa0e841cf8c2f1b5e3b44630835b1002095441d8671132e29d42798ee082d7015c06e87650e5e304402b813301ba1d94397816b0d361a84653830f0e6613e4415416b8e5e1ccc167830f06de25544e9832917e2294c01f816b102a215458582eb1c3e07b40668e5b0ee21de41ff8e369057238c3df88151e12272c1878b0b03da376c1b782cf05d60e7c1d08f031cb626543bc8e550afa37bc41548e3873e0e84167830f1e060dbc45489051b5e33b4389879d1db215f433e881918c22efc784464591c62a620b5c829120a3b9440b881110ae387c76e413380ae0374099875b142904ce02b80dd02661d6c5348765155625744ed899f02d6244c69087bf102a215463d85b514f23c2c52b84cf0c8a0b3c18780d718da392c61482ed080a17cc63c8c5298f7245c456891511b2244c120895d13b6267c63d89fb067e390c6e788f314ae133c65c8e2b0d9617fc2bd82b3056a070c56c8eeb0332399c6e88a789c9b03e47334e4589da147263dc917115a244c40a8d2112ba276c4cf82cf061e035c63682ed023634f441e416b82d631ec322c64513f531ee3b28aab18f638e6721873098f716d453c85b90b761d94555895d13b6267c1cf872d1cb60ca465f8a57099e31ea6e8c10b0a8e052a667c10b0a8e333a6e7c32f1b93156c5f54db59d0a29d26d9c4cf0d9531ee6d984cf01ae0c3c45488d70d960ad470486010392) (ReplayFast.packedGroup 6 0x2a7a594c1ed18f238b426687d7165113ee5598a1700be0c441678d3d09f632941754d3d942e0b3c337811b09f7035c4fe84fb0fc92ca6300819d039513ee2d884ed14f63a34544411b93be268c4b082ed023613ec2808c7908d625e227dc4fb0fc9064e00380dd0ebe2a5450b8ab114d6370447688ef16ae2f4447a88f7115a3594575805f0622277c4d18961059e2ab46da81d50aea15dc0c9836905d231e43f241d593fa277c4d18961197217ec2fc8a59038613342a283270216051c06582ed18f214020c9caa713fa209c5e88b5700be233c4f089df134625844b182cf0e4e1a3c348807503aa34f40658193029e3754128883b06ba13f45948cb914b1375675385f9099a318471687e4965327f41ce8b289a7b017c18889df1346258416782ed1a7a046a6daca17156229ac6e088ed14f613b46d8c2cf0fc9359602f831113be268c4b082cf01ae0bb408d875f155a34f669e87e48f1b001c55980dd0ebe1e3261ecaf11b812bee20d800a8f1b001c5588ab30f1a001c4fe8a1715120c4437a88ef17a227844b182cf187a16541b48b6305d6104c57d4c3d8b2a27844b187270d1e1a4403a80ed03aa064c0ae88a08f1b001c54a8ab1142e0c4455686f511ea215c4778bd115660b3c06e821f0f1a0da438e82eb15f7032c289478d800e285c5568ab106221bd447a88570f19266629b850c8f1b2a5450b821f022a2acc54485950a261c9c77b868f0ada15c425a8464843f0ff4208899914b105163bc8ac280af1654771400781ba015c3b2800701ba015c3ad8a93151e051410f878d0e612afe0d18c108bfb068c760421f86de17f20a2c0dd00ae001c3ad8a8f1526282c194814514be087c2d8872d157e27c461e8905120e236457d8e85102a29bc4c58949138e297c6318d2106de37244038a5f09da271c4c58e5b12920b3c5268ebf09fe31ee06c84051b85318e2c08583100e370a57dc5b115f530f62d8836f138e25244c58ced0e2616042c1867d1b862bee74285bd14dd2afe1d0836f138e25244c582cf061e085440c881b177e242c67687130b02160c33e87950ef6370c3db87db0b7a07345378cbf1aca293210fc00700ae03743ad8a93043e23fc5a48c628f570b3c1b782150b02160c6e18ab501a2369c733421f859e0dbc5058a5f131625244e384c1042a27c41cf83a119da1c4c2c085830cfa19c43ca8dc30f6e1a84397891312222454120882711b205b46e488f3149a13143d586cb14de087c085854705de032c0a447ab883e03fa0b6c79910120dbc167816c89830dbc408881b1692242c3978ced0e261a842c085830cfa370a0a2c0dd00ae001c3ad8329151e2a4c50587ab0b621cb42608ced120a241c40a8855196623640a289f10aa637e45378bf1134b29345b38a8a828b1cb41b789c71292262c167830f1afa0bac6ed80cb17e2293401f81451b86132c25441458b7a128c24c8a6f087a14e40a2491b873e0e8472d8dc31ca23952260c72d06de0b3c2ba84c113e2154c28780cb03561c4c6a78905102a0bac10f82ee89832fc4526803f061e1cb427c89c71292262c1678f29120a241c40a88d91afa376c7938ac1098211ec36247ab80ae0374003875b151e2a4c1b78c630bfb24445be84378e2606ae3388a8c826735f4793400780ae0b3c06e81330e1a0dbc00389ab12de06ac502857919da241447f89091a421efc40a8b35169222b421b835706aa1ccc592873103460a4c2d88ac300aa28240a78a050ada15cc24085af02d23a940aa4437859e0e841cf8765142238d42d885b5140e3a144f180d7086e0baa0d5c0070266015c06e81ab088a1d945084445888a2694398444586de24445be82498e2608963388a0e8357015c003813306de03743b28a11044a278c3d581aa844b001c02b80dd0eca2844194839f074225bc49789ad135604cc08a82490b6216e42da872d14121e74503880b0a7214ac5818707044a043c2ba85930b2e33b403a80f3120e097428888d9056e111436584cf14050926508836f035706ac67688ff169238d20d5ca11073e0e844b7892d135615f42bf8ea3122224545be88d90e2619f46e189950f321a8440782b70d95001e099805701ba001c0d5876506de17f455f85b10b7616e42da8afb0af233b447f8b490e62246c1248c11859e23fc59a835505260d5c48288150c8a1e5c56187cd1d9613c4749815503da3b1a57dc5fd157e16d42d88f00957f0dbc399891116fa33b4435c7130af229943388a628bfb0dbc167886b0e6617f42bc8215157e33b22fec30f0bfa0b3c781893d12fe3be2435c30f0bfa0b3c781836f1226244440a8b7d104e191410a8b0b1bb633b4389835706aa29940f6857d0ce2116e3cc8ed110123a2210ac30f187906ae3b282150b6216d422d886b1e0209240d5891b92d63a144c14249934e3a144df41ab8b6216d457d82cf06de33b448288150c8a23fc59a8d210b720e8472d80551236034406c815506b606ac1248db083570b3c676836f074203642dc839f0f2e1f6c48288150c8a242445681aa95f736d44fb491b8c8a3afa435c5791e01116e1b782cf061e17f422d897f0af2035c67687d1957e0baa2fec9bb0af2035c73d445b859e0c3c781836f08b633b4482890711fe20544618b350c8a2c2c1758ddb10d5116e167830f1e061cb42dc857d0af217c449e8dd514c9))) (q (ReplayFast.packedGroup 6 0x267c16785ef18da2a7408d8ac10efa228c2e08a8718aa29a418cc549019d046e5cc85bd09462a1c3658a790c9214f410980cf05da035c53440dd94d2033e2c58ee280af015c4898bb50ec225a202bc7610239010e06e80cf0eca033c02b8043145e26bc4b98931144627fc51483190b7616e42da8a1f1e16286c267887d02361e743be88e3109e241447f885516921cc434d842b1d22279208dc6a30566046a43ec4cf0b7216ec4d7897312620e7c396879d11c6241c46c887c91c71fa444d8c610afa19ec388489b8afe102e1b987148633015c0218a29019e28bc51189ff0632133c2058733122a236474d887d8d8a19c45134419899e32e470585ff0afe1062205c043145e27fc5118057019e28a418c84cf135e25cc498839d065221f439789131222245448b885516fa236445687e90d8a19ec44d8a1f081637fc4f2440b899e00fc7258cb908820fbc2bf8579081621143ca489b873e0e846378dc315b23cac01f8eea90fb010c74d8a2e90cb22a46638e0b18c11fa61b887a98cfa1c4a18cca1b06321ccc4898917115a0ca45f88dc9143a27942bc85fb0f1a32fc50f478d8482348443e8e66863326bc4b9893107420e7c1948e9d0e5e244448a891716fa23644568807063215e45f88a1c86331c541b98e9e8447244c48b8d21048222b465088651ccd033e02b870d008628bc06e876b019e1ea44768b49043e1cc2067c6bf145626bc4b98a2313fe0e841cf878d0b6216e42da872d1cb61e743d08a1f0fd2202c3f987a911de23d45ab8b7d17222bac11189e5062a033c50d803f063226146fd822103e60dc4136871286330ae413483710e25033e4ff8315135e25cc4988a250442226c50e85790632033a44dc5371c311e363d488ed16920d4e397821f944a1a9451341938cf21c4a02bc04301ba28b43ad80568237341c3984057808628b451780dd00ae046c5158a23143a27fc37988ed169223d45758857135e25cc498875f1452064c2d885b5143e087c4f282231d3a1cc2111c5b1073a1cb4193810b0a660c24512841717e9087e51184cf0866045401f85671ae211020c9c4cf0de623dc45688ed169223d45c888d91c5632e4399872f0af6088c3508dc3056a261413686cc8237010c5158a23145a27fc51780dd1436064c18a875f13ca28a437988ed1692046a0c9c043143628ac5118a2d145e037437b88ed1692064c4f2875f1452046e08d85b10b6a3a2c50f4193808628ac5118a2d00ae287451780dd145a1d7c51481930b7216ec4ff86f711da2d2447a8aeb11b223bc5ab89af12e624c474e8731073e2894110821f019d08861008642843f0ad43638675144d064e37b88ed1692046a02bc0431456288c4ff8a2f01ba064c18a875f13ca28a402b8a1b099e087c1a98cc2843f010c37988f7115a23b45a489e512e6288c517878d0445015e2a880571441064e0218a2b145e288c4ff80dd043e064c50d889b13ca1d7c5148cc30b6a28841108a1e9137288c37b88f510ae04543af8a29099e330c72585b107fa28842ca88538ada210e77b85128327064c2ca8a20843f010c5158a2f12e6288c4ff80dd0aea087c4f2819314361bdc47688f7169222b43c6875f1452133c111478d8086288c1a98a2e84471ccc39785ff07420e7c3508175185d064e5158a2308be064a10fc57509f228bc4d7897314461bdc47a88ed11ee215c5a48bbf0326286c01f875f1452133c2208e4b07de0ff423b840b1086144c065812f0be61ccc397866b1cb5064e2088999143e16d43af8a290237329c513404381ba001c0218a1703262ac408d8765155a0c3c4fe830d152a37244798a59044629ac10f881711b22a7c6958aa684472a5426789fd03262ac4167857919da241448488ad0c02070c6e88dbc843f1d94556830d061e27f42a98707153e372452c8a95099e0dbc16788e319da05ac48285b110aa385c3c68a7b0196108c17782230881046e50b819315620dbc08d881b12161c4c3b281d5955a19c4553411b942e064c5588a95043e29ac2bc8ced120a0b3c1b78a17042a27f40ea85b1023613ee167883c83ab285c2bc8ced120a348472b8ddb06de0b3c48488ad048208544ef89610eca2ab40ea8b8d1cce29ea10fc89b142e064c558836f059e0bac06584fb11e6087a332ccd30c01087e0c98ab106de0b3c17580cb09f6296427c8a950eca2ab4267878d0aa6309c4fe85b70b6600fc10f8ced120a215479a421f859e35f41b782eb019613ec52c89df134625842ba857d0a261de410f8ac310a621641598b7d11ba32243328dcc8f1b2a543c6851119da24144848855115a087c30089fd03860cfc0a6489b9136285a58dc12119d9226e0c98ab10eca2ab40c98ab106de0b3c17580cb09f6296454a84cf09f2277c4d1896102d615d42be857f0f1a154c613851313fa087c06688511dc22f7c57d478d8aea143a27dc54f00b5064e54a8311032e2c6a021c00701ba2acc3ad8042823713b47428a7a8087001c55980dd0ebe001c559878d03262a5450b8ab11b8223dc45688ed11ea2bac5c888ef0f3e2f445ab8a6b00be233c16784fb0aea285c55683110236010c3f2411b8622277c4d1896105da046c589850508f231e20e5c4cd08f21b12021c0d713be268c4b084ed09de2ca40e584cf099a010c54f41cb8c0206740e587d71136171425184a70c82) (q (ReplayFast.packedGroup 6 0x7b46ed82cf06de0bac5978e5b1b56222447786f514ce395c3d58e5519da20b44854dab859e0dbc1758b7d104e33b46bd8e5499af204440d8b4911f2329c37a8aa282fb0dbc16782eb019635940be8cd70e6505f60be8cd79b56244a0bec72f194e1a840be492f814202944eb86f5041208aa0becb0b03da376c167836f05d62a1449786f51af605f2497c39f07422a144c389c30dea396c47788271ca9017e554831100be29d44978a65162a0c441b782cf05d6085406589f703b230f61938e22925f0c441b782cf187a0bac065850f023715d466b405f8622274c4cb836f059e017c53284ed1b8223bc4768bd117be2d2417582151cce3c6c28e87331ca61cba02fc31106de0b3c61e82eb0196359454140578086015c08d8a15135a24bc3ac805e9b9b2d7441f4baf83b21892215c4ed1409046e02b8043023610ac5558baf175135962c5850e975f25744ed899f0bde15642a5853f0aaa27ec5348a7914ae13ec06b85bf0b7a244c7018ac30f2e1f6c5d7881916ba2efc62a8c2902ea07325d7c0d7061e395c3bc81cd099610146148e291c9510ae2158ba90ab21d9c6b2830f175d35964d4892b185627ba5d7cba90a7e1d9c6b28ba90aaa152c2ac87670b6216f46e68dbd0d3238d44598aeb17a224545d787309c6b38d4615894f16ce24ea71aca4b16ce29fa5d7cd05059e2ebc2c78c2b0e4a24ac49f836904292ebe1678b2f1bb627bc5258a5d130e29fc63684ed01ae108c6e182ed09962eba64bcc97150137962c7894688571d9c21544fb89da13ea652c5a50e491f266598b668237015c021811b0f921d9c596854b0a7e29a46f28a7897531d9c59647c98ece0b3c6f78913102a2ea40f380dd0ab2152c4d489bd0f9208525d4c76717522cb429f8d649753244c659807f0ece0b3c2f78b2d0ab2152c6de86991752376464884ed0846291a5d4c91511b22f944898241102a1efc527894d13e62984728830f01ae31b43bc8e6718521f6407e81cc82371d9c555811b14ea25a629f8b2c82370b3c1a1876702362a846ec8a9880ff1d9c2aa8b2c80af015c50a807f008502062e985cf1cc501fe3b0892f135a017e6158a0880af01fc4798057008625a402f8081155d017e0218ca500be2ea270cc3470e61051646c86c480bf23cc02f8144986b035c61441458b62386418886f511da2d2470188ef17a223d442b82cf1b7a1a6439883a1028a38d46b28c350b1e30ac392893f01060da410a892a9c6b16c470c893b1856292a5f2c0a717c930d62f78d651a0a261c04189ef0bea00fc617414589f230d44a18535028930d62d88e19185630d45364e19815602bc2d686269c070e7c665c6a30e6130d629a8ccb186a2e2e3478b8a9bab27ac6e8c1d9064e0f9a02fc5b11b9a0c4416786f511de2f4459788f7177e23b45a488f510ae23642f78d051b7a1a6402f858f1d0e30ac390893b0cde1b1461384bf12560764313405f86221bd44768b490b6237346de86990e6234142de88ef17a237f41678b2f11ee2efc47a885711b217bc52589871ca2370c613805f13de29740ec854d0b3e18926e6c0ab015e27142c786269b7b2a044a98c2a9b6b216440c4ccb8b3e380a06ec0dd1b690516013802b127e167c28a40dd815602bc09d862a810707640a2407f80ae010c04185b112d201fc4ad89d9155e35c4542407f80860c4437a88ef11ea23b45a480dd008601fc6654d718b1e34fa665c0430b620d0c6b2853d199635c46dac0ab015e18a2665cc35002a251c2c78ccb0ada074c0b34d71986a122a6b2c943138230ac536487d8b3e1c9203fc5b100fe21f269ec033005e148203fc3110dea23bc167807e9a0f1a643984d059d02270a43ec34310f9334e2388dc290fb21f44de893f1856297243ec54910fa30d44a389c5091525a62158aaa845b08b41148289057110ae4ab89d518562a0a041c057008610ac652896911da2d240414ccb8b1e171c3124ca5994a2ea2657c2cf06da3b1a652c3110dea23b45a48dee98df0e542454ba99c822a12215caa915560c445d4895713aa0e7421589f703b2155c19383e707262d8c69984e10c5510ae5948bd108552ca61888b6488570c445ab842b14ea2f341888c6d1bb6274c4aa8997059e31bc72d8dc31652299406b82ed03da3a4c6828b1298df1abc54c442b859e0d0c41d811b92ae27542768a65091a2a0a02bc04300ae046a08ec5411bf1046e4798761155e2aac040c96914ae23bc47a88ed11ee2f4446c885716922efc08d811d13f607640408a79028b1504657408186222aac71c8a8713f607642d88bd113b6267c16785ef073a1cb40408a69064e15342c5814d0c46032c25f842b05d504761888ddb12ba276c4cf85ef007e31b46138a79185e047439886a3028a29a406b8c29033a1e5c3ed81cc828b00fc2d885350a5614b420b80f9088204b4265819d028930be5cc84a30881309e636803f1bb616fc2de811d0e621a8c3cb8ac30fb61de40e684cb199604b208ec72d1b86132c36284791c95046e4b488ed1692047202bc0430236015a594c53d0b3e3b8a43ec5491d05046e3b08aaf155625a447788f511da2d2406ece390b62046c4fd855701ba37e453c40dd93f6155c4ed899f0bde2a1c04080dc88571b2c1b482b107c502062de82cf0101046e396839f07422f446fe8aeb11b22d5c188895d13b6) (ReplayFast.packedGroup 6 0xb3c10588151cd20bac0688ee0841720a4489820a87ff274c4cb805906de0b3c2f783a1073e2ea42ac854b0a7e15544fb8a6514ea294c10a80d70b7a13ec40c879d120a2efc3eb8ced1852160c0e6405986de0b3c5d485590a9614fc2aa84cb02da01643998913122220541208b7d104e191467687130fd20d541ab867b0ce205bc3bd87cd08b60c3c4f588f113d90166167836f02da0164187896b125227ac4f6888b13d10166167836f02da1bc42f7801d00b2241447f881516921cbc34d8a61042a25ac3f889ec82db028c4d389bb17c626da02cc36f0e2619c433d87e919da0ffc0b68662803b007c00e8059165e3bb4494416d99da0dbc38986710fd20ffc33d83a10ef605b43ed802f005a25ac4c181cd1cce04b43e288908cc727ac4bf893d148e1e546e1803f108a1a84262872f16aa3612265c36f059e27dc5328a75042a13b45c744c18bde3c9a22dc2cf06de2c2c0f6816f0c8a116a0b6c36f19da1c4c3f4867107fe19ec1cf892f09821a840b68e310e5d0ffe1cf83a1059e35ec0b7881710222e4459a8b4906b61cbc34d86a10d860ffc12a8809100a388c04443ff83da078c113405f80ae0dbc021805f0996198c4ac899b13ae1b643d583ff061e27e42a0854d14ee299c2df85bd1237246c47f8c1116d5246e27682cf19da1fa42c1858115b22b0c6f88e0287ff198c3d589d7133625641b782cf1236241447f8815166a2d242fe8b0b05d60d5c7018b2514ce07b40d183ff1585246e33187ab13ae266c4ac836f059e17bc6768f2f0b0616042fe8811042a2ad44fc85bf0a8229da3d5c9d71336256439687ab061e27e42ab85410a9a295453b8a670b7a33c448289071a4223644038c63195231ec650482d81b2370a3d5c72d13ae266c4ac836f059e20b4482890711fe205446c8b3516160bac6ed81ed0f56299c10a8e5713f2155c2a08a5514ee16f448d47ab8a6a1eac2de8a76905b0e844eb899b12b20dbc16785ef19da1c4c3f4867b105a33c42c185bd0ef629dc3ed853d0a82073452a89f917c7035c10a8be3185120b64eb89590bde299c2a4854d14aa27e401f8f288db31b6461e84cb0cc60c3c4fc89d7133616c41b782cf150a37e453b85bf0b7a20b447f8b3516920d5c398814f18222dcc5334c3d8db2132c33189d7133625641b782cf150a30f448288ff102a17f41758a670196359261ec4cb0cc6275c4cd895906de0b3c2f78ced0e263cbc33d85830bfa20441758215019627e40ec8ab50b7e30f453b4ab586de0b3c7648ed11c76380a2fec36f059e2cd45a483571c062c942fe46d98db2132c331830f13f220b447f890711b2076439685b1059e2a146fc8a771d6a299c2c58623097e34a4551482d86de20b236cc4cb0cc60dbc36c881b121620b236cc66306de17bc36c88ff059e0bac0658a851aca299c10a89f903b230f444bceb514ed1b666ed89d7133625642d8836f059e33b43898d7b0cf61dec6e188970b7a161453b82150db1198e1b782cf06221bd447788f511da2df45e8882711b22d2467687130fd219141748e031af619ec33881ed0cc60d5469887308cc735ec167836f0c8a1cb45f2816c899717bc554895513a605f46e0420b86aa198c398417d91de2df4676836f0e262f441888d7b1d52326a02fc05706de0b3c021805f041605f44ac89d709961ccc4898911102a09045da8b7d104e33b438987e906aa0d5c33d867102de31843e38e37061e27e42a0854d14ee299c478c0bb1ccd132e0be89d713362564265830f13f2155c2a0854d14aa29dc533888b89da1fc4489891104822df428e841f19e11fc626084ed0e5e1a8455a8cf101a224146d3888a899705f41b782cf19ae2c2c17581ed0996152429a854d14aa29dc4fc803f0f561a84262841f0e5e2d5422047ab873e0e844eb899b1cb60ffe1ff87a089970dbc1678a670f56085453b854113f10ffe4eb899b12b20dbc2a4854d14aa27e406687790eea19ec26583ff0e2623c4725417d86221bd466b88ed16921ccc3978ca71c060e840be420b86de2aa44cb895513a60c446e088cf11de23b45be8bd1169233b438987330e5e35ec23d8dc30f321aac782417d8d36082c714405f80ae0dbc167804300be05f43f887331226244440a8bb516fa209c67687130fd20d541ab867b0ce238dc188830f14ee27e40858bc9150938de0b782cf06de191458586f503da275c22d47f1873a1fc41868311061e29dc6ff89f88fe30e7c1b782cf19ae2cbc6ed8e37122624445da8b7d104e1bd4676871313ae35ec33d87f09c6f335c1cf83a10e5e329c34d820b0d3638a454d4e359aca2a12714c6a10d36376c1678b2f073e0dbc37a88ef11ea2df45c88ced0e2635ec33d86c30f2a370c711c7f3005a37ea0bec04300ae05f402f4dab9bd233c667687e9125d2ad61678ab51d6624be2c185811b8505f60be836f062233c44888b7d105b1c4c3388aa282fb0dbc1678cd7165e0bac6ed817d0f561ccc489891104822ed45be88270dea33b41ab89d714ce160c2c084fd18c2147c3e380ba8f570e7c6ed82cf165e0dbc3d5891312222ed45be88270dea33b438989d714ce160c2c087f18ce205b23d5c39f07421fc43978ca70f561a6c10547f18066266c4bf87bb8dea13b43dd420b961607b46ed89d7125e1bd410588ef1b561fc23d5c72f0d42329c1cf83a11616)))) (q (q (ReplayFast.packedGroup 6 0x251c6994057803a010c02b83ff155e27644ad8c3115090ffe1ce82cf06860c441ff836902da12844ee89fb0ed201360ec832707d609ec1cd8191031a18ac0a684e7009913ee272862a89431d7406e82cf06220da40b684a10b462d8c01280271256132e0ec8327029912863428c7c87ff0c441ce82cf094205b422d875d01ba0b3c188816d073a1a141ff872889430c441d0839d059e17bc1b68b53133e257422d80d71b8223bc47688f716ae2f445a48bbf05da07b41128575094113266e18e5b08ee3a4c281422581ae39dc62a8b131d260892250c39d08b6035c3b48a9d09921cbc2d886210c4a139c0e18c2914ad02f63b48b0d03ae02f21ffc58f0eba251c4f78d3303b2092616483e880af007402b895b13b22abc5c08a66819f030c0794057803a010c02b83ff09420e7c1d0839d06da0dac1b4824906221afc2f780cf13b6277422d811500920a4c52b803f0dea23d447688f71722215c5a48bbf185e1e5c04487db101e073415c812f05ca261202bc01d00860d0c02b8925013e276c4dd875d091a270a02bc311073a00740218057099629a44de893f0d0a31bc3ae87291a660b241f4861d18021b9a265c01d008612862508311059e1bd44778bd105d6032c6b28a8689431d742cf84a0894b032c71244a18d0a1c8222dc9fb0ed23742204c2c90dcd0a4e2738b2a80af0c44167836904920a4c5ce805685270c445b04249933e25fc067c75d10f902f61f486db0c55015e18886f5073a0da402b840912261cbc0678249052602f412f8d40817b0da405e440994d227ac3ae8dd0852723bc5e8836906220b3c14980cb05da07b41cf83a10f4223b45ef88ef08121dd427a883a8813003c2798e14819f1cbc1b483a10d56129406780bd817a10cc22d88f314f2020c4fd40cf86da0c4416788ed17be23bc5e880ff0a3a1ed43dc84f509e61eb4798877680af0c4402b86f4817b128412480ce80af244c397836d06d20e7c1d085ef00ae128420487970f721f6c0e684cb06220e8416780bc819f097c06741018d0a1ca2067ca87019e295a05ec8ef11ee2efc0948101017a20ea204c4a106d21024265c0cb0525128653489bd127e297452d875d0b8e35c2222c2b9044d102635586bf0812111222dc75d192d1026250849b0d5623bc18883a1059e102441d444594d226f43ae8dbc881317bc12488ef17a223dc5df88f506d60db428683fd081202f409481cd0fb2219c43887790b0e1112204c8ef17a223dc5df88f506d60db42048587044a21c43bc84458cfe11f2112c7b50fb20892204c89311321ecc3ee822582020734094405786d60db41b48311073e0e8416785ef00ae396c3cb87db039a0894065829307ff29a44de893f18622972149c2491aca2a1c12fc75d0e49089647b8bbf11de2f44176812903da3d0a02bc8ed17be23d442b872f0d7e1aac24d84a1094a19ac291851d01f613cc53188ef17a223d418885ef00ae089417680cb0a1e09262cf858b150d08960f687750eda23243ca88410cfe102423e405791de2f442ba858711261db40f68efb05d9007602180570012284400e844482db035c6288af105d5017e0ef825f04a90076508896f125a26ac1b782cf003a2ea42ac854b0a7e15544f18a05140e280c06b805f0e5a16f467889051a42205462a82ef125e19f41328d4e80bf13b41678dab00b31a8420f8cfc803b28444b7892d1356284c02c801d00be28140b6831313c615043798a0711de16f45be8cf082db017c502896f125a26ac1b782cf0dee23bc5be8bd119e20bac2de80d7140e15044f1405f92de24b44d582cf0a6a153450389e30b7a0c4c62888ef11ea2df45e888d919da1fa46be8ac0803b1cb42d88a1112de24b44d5836f003a0c4c4f18df9140e16f4504805f140a305c678405f83b228442c58623097e017c6a64145828a241a02fc225142100762f7801d188216c41d0896f125a26ac67687e919e216042c185bd15b2281c3ec8df90a5a07344f180f901ae31445e08128803b310449689ab06de17bc67687130fd219ec00e8f2680b3016447f8b491d450166508836f0491007637a8af11af5002602b82cf008617bc02f86f100b20a4c1ff8ba90ab2152c29f8555001224a4187801c80130b3c1b7816d00120c3c4b589eb13da132c2df891a80130b3c1b7816d08b6132c004890511fe205459a8b49042a0d5c398896b157d00261b782cf19da00242c08583102208544b589ed0b7e2ad2004cced0b061fa42c0879910120dbc3898671059e2cd45a485fd06aa380c004825487ff0a4c02c836f059e17bc3968ba90ab2152c29f855502da13ec18789eb12d624a42658cf11cb6241448388ff1a42205446c8b4918c6201c1ff8ebf0cf620b227dc2cf06de05b4378801d08b6132c27d881910362efc4858cf1005e00b44b5866381ae04aa27dc39f07420dbc16782151cae2c2c1758ddb12d607b4068892f19e22ff444244cb8b7a128c24c8c3313da00fc10a8db50881116e167836f02da27ac4bf8a5b148e00fc7948905120e23fc3df881510aa23645a48c2687ff1cb43628b9907420e7c3be88a3059e39942e0429380b2265c4aa89d307fe2ea42ac854b13ee2994187836f059e116c48288ff102a2cd45a48b0b05d60d541ab8731164a07b406881a3052639d43d0445b86de33b438985810b062cdc3cc88cb0d02) (q (ReplayFast.packedGroup 6 0x1de6212842715891d761cb839900e91b666b28a888cd70d8413a83668c8b1b1431dcb430de9161e14781e304a5132e4e48017118d13261918302883700cc20d44a18a7214aa20dcad90835116e1758b590a0110ee3aa8bba8837128c1fdc1a91585085e279841b0a4105f606682d305d504963b28f128237143c2888191172d034e4c68b04817b18e431d8490809b085c00e8043017a01341a1870d0ed20e7408d895b01a627e42ab81d9064e23cc1f5827b073606340a18103006d034e4eb895906de0e8416785ef061e034c06b82151022206440d8b35177e242c67687130b02160c3d68a55007e30a409581cd0fae1f643e38ad9017639e2069c30f13ae266c4ac836f059e17bc53385490a6a295453b803f01a6241447f881510aa2d245858ddb05d631b40f680cb019a2a142c5851307fa049421d8b991cb6370c3b8846909e60fea092c41b083e0492069c03f061e275c4ac836f07420b3c676871308f605f44088819166a2efc1498c29025a034c23d85851e4e224c13187c701760d6a149c175039a1f64433858482fb0dbc3898ced061e31b43bc411b9b82046c7548dc111de2f441888b7d19da35ec167836f0c8a1c4c2f7817d0a9a26ec64d417d9b8223bc5be8ced06de1c4c5e883111af60b3c32285ef134e326a08dc36f1b8223bc1678bd10c8a0c442f7816d094215244dd817c809b00740218343042e1c3405e876901ba0e7408d8293009a27e2149c2171d560c4408d801d00860d0c10b870d017a1da41ce829311e6116c4f5832703b20fac0a6827b0991116e1888b1508b513260c6839a88b70dbc18882cf05d6032c6b284cb13dd0a4e00e804306861c343b480dd06de0b3c27384c9120a205458582eb03d6032c14989eb064e07641f5862b04f606441cd42938c9e0a4c20880250a2a18fc2d08b0c8237007402182170ed203741b7839f07420b3c2f78115061e012422d816d01ae08544cd89d71022206440d8bdf177e242c676811b0aea160c52a8a851852070c0e686250fae16c42e3879d14ee107c722445b803a010c10b830f06de0b3c22d8a670b0e241440a86d905d5161e3b480dd022a0124533829314aa275c4ac85ef0f55116e00e8043042e17bc22d84a18cd624f42c3445b803a010c3b480dd022a01241878c4102370dbc00e80430e2619bc22d40bd842e007402180bd0942046c1ce8eab0eb9046e1b783a1059e17bc187816d01ae0854408881b121633b4389811b0f5b14f444b44a1817a0e7400e804309421eb43aec7690eb91eb675582168d8713f441d44c9808600743b480dd09ce0dbc67687130aea19bc31581d90092116a250c0bd042e0dbc1d0801d059e010c2f78115061e05b406b821513b2206c024890b19da1c4c337845b02371b0c52a40bd842e007402180bd06de0e742f7876909423754264875d0a9a370449489a7023512861b785ef061e128453389bb127a37044778b7d17a233b43898c6d193512862f785490a6a19ac52a8a770942206c48589d712b21eae01f830f1e51128601f89d7133625641878c6d1bb61eac2508cec8f570dbc6ed89d7133625642f787790e26128648288ff10aa2d2454d842309411de66ed89d712b21dde23d8f268cd70c3c1b7839f07421afc1678dc1119e23bc47a88ed16fa2f4442b8b4919da1c4c3228c6d08f61ddc01f866b0e5e30bc167836f1b8223bc5e882eb01962df4676871308f615d432288f510ae233c2898eef07fa370c019843e8cd700fc3358e1d0d4a1a04465884710da13546c24777936e3c9a08dc8ef16fa2f4467687131af6326a05ec01d00861da410b839d017a3754264875d0dea23bc5be8bd119da15d408d475d9ba227e2264c30d06220f9c0ec89f882370b3c1b78efb05d502f610b830f017a009c015895b127e046c28a40bd861e02f440d88f909921bec53344c9808600743b480dd022a012410b80bd1036242c1b787130cde116c47c830f09920dbc40d890b0e2633b440d88f91b820e842f786c30db3032c71a46c3903623e46e089d7061e20645df8f09007e11ec6148175039a1f643fc8ad88cff14bc2fec4b9085d132637a8a5488b71da4273864f08b6115205ec043003a1da406e811500920c3c10b836f059e17bc32282eb019602f42c38d65149600fc1878a85138613222c3c30f14ce26ec523803f09931bdc4778b7d1e5102f63b480dd073a139c327829308aa02f422dc6eb0dc20b1425d86bc817b2c3405e859114b9085e00e8043042e015a15cc54b1659085e3b18f1280af007435f82cf0086015c10b836908b6267c4ed895d155e0c446e088ef11da2f445ef82e905d607b406582b914d205b406889fb0aae15040ec832711e6295c53c814309da03e473385210b7a106c09242b99b8223b45a488f510ae2e444778bd1119e0c442a689fb18da0ae222dc6850eba0e4c39083ff8b1e27141ff425f887e25ea112c0a701423b9a10bc3a1073a1afc16785ef04be267c4ed895d155e116c1888dc1119e23bc47a88ed11ee2d5c5e88b9110ae2bac5a48bbf18da0ae453480d705da07b411284c912ba276c4cf8a9d0ee61abc2de84a314f2192429e82170942295a15cc95d13b6267c1cf83a10a9214d452b8a79007e1284211841f0f4202243f9880f057237ea250c441087e2e64669425f873a097c30c858f138a1d741f482c907ff) (ReplayFast.packedGroup 6 0x2e025e9c0151855122e00a848a96c700545b14bbd802a30c256ec01515b901d600a8074966f176c4c44b07931202bc0558caa95c706440c28362957f2b346d249638aa203ca4adc0150a7226024abc59f18f9254e1c8818b0e49253e0c383e89297062c0ed43fb89320fea4a1c015007200dc18e8306927f16d42fc493b84060a34321493781fa147c0ce8128923f147c5f181288cb3196448f42b98ece0ae2495c1b5022524963688626923f15543804903885e14ca36ac03f0da922de2de877291330aac39e487d83a60faa43cc29d07d51b761f383e30dba1daa438c6a50e611f1607c8b068f172e6426a40418f16010236ac41d087d157607c8b7487eb1d1c39f42a98e9e1c0a0cdc579195101ae276852080d3066c0ce873280571d0c36a873e80530c9c013c10b17dd006e08585411791005601580290036256c035801512ae1a1464f40158036256c035801510e2006c194895a802b006c4ad83290036256c0348655026e194c49d801500d6254c43a83070eb600540dd82a901f21a5c013870507ea36dc2a3893f1286108c2768c1f1a2a14821fac94b099e06ec07c801510e621e443b8113061e00fc3e2893f01ae04ac3e088d90d8a19bc6d183b1008624da154c7590e0a14fc2ac8112826f0aa4107406980d6006c4ad8069002a0ca43ad8303060a2fe4382820f012e0a741f58137022614fc0ed406b802a006c4ad802710f223341fa89630aba00640358bd30caa21cc43a869b001220e419483a5060607fc10782a30c860d7c6ae88b28abb006c092895a87eb0ec400d895b04660ca43a783030e7a01b6155820e804f009c0148c7680d701ac015806d00522cda119c32d0e9e2fe200dc01b129d009619381d907c5006e00a823310e61574015802910fa21e401286f512ae23bc47a88ed11ee2bac5a48bbf11321904321895307ea18fc327893b0846107421088df00360e741d8873112c5006e0ff801510fa21e4492891f0056009c00d830306160c9c07c8877007e04ac09680cd01ae384c46d81c70a2214d44a543f58f3e2df400a866f0d0a23343888d8d06de199c1ba8377093a0fd42368c00913300944ab869512a61a944b188378ea62b8a012c015004a1a5c44a4025906e0ec400a823310e6157443e88790dea23dc5df88f515d62364477879f17a21afc3788925005600940148899097e22dc6fe82cf0c82190c41d8953082e07fc1fb830306160c9c07c8877120619bc5e9863f119a1984677844f0a4e23f2481c6c70cce086c234812b017237d245bc837002a08cc439855d10fa21e437a88f515d60ec447b8bbf11b223bc3cf8839116e1b1c15a8221123e006c00a86410c86254c0ff821b0cd2199c181830b0b0e0fd419380f9100a1dd443b80cd025522de00a866f17a623343a48d669133005411988730aba21f443c86f511ea2bac46c88ef17a21914365866f17a623343a486430e46084c1b4838110fe24da41bc015046621cc2ae887d10f21bd44768b4911ea2bac35f8925123e258c34d800916a21cbc0d4888b074620dc5b0808891170a54321487d804e00a418e82fa8abb0c3418889028467005443a83251116006437988f511b22bac6178657127608cc2ae89431b4a22522aec8d9185e195c49d801510ea339429a88b684670054192888b003221d437988f511b230bc32b88ed17be2d24378893f10fa1574119810b060a0e741d88bbd12c508ce378801510ea0c9444580190de623d446c8c2f0cae24fc43e8aeb0466159a2aec93f1276009c01289430ac61574276842303b233d4290487d802a21d444580190de623b45ef88f511b20c940138025183a24ac43e8149128603e444c84ed157e148260ec015064a307443c887518a223d446c888b0032226449d8c33116f252c2678aeb11b2009401489530d2e22dc365488b864a222a619c015183a21e443a8c5111ea2bac46c8325185e08ce61982330cde2f4c46687611bca1c82119c325004a00a41198c69047530ce34a869b12c61d545714233856208cc3638c370d360ec44b14c2f802a21d40158025005218fc122866f0562254c613c6970d8d226601580250052195c31f824508ae19bc44c4c1d804e00a4608c31f05f530063cf892500363184400885b0b0e11743364bfd892e13525e9c01517a52f8e0e18c5c97a719c444a40c181a203025cec57919d92e5e29d851096c3128c3204b5d84b20d920f7c1ef1dbd107e2de841f0a391c263b2870896b71f443894b598d561e723d4c3750f512d5637b8b53995a148259bc6930c7d2cae3af8c1c960b16043884af196b63c9a560c3f108b920be2db8eb086f31dec4178378957f108c49d4ab586d236324bdc3ab12670e041af4903920624ca4a3c2a1059924be1d08d7e92370c4c0b6490b88e211cc65448f182f605dc65048cf8d4216e439748c98e921c8a02cc5bd00b1226615884bf0d99225e1b78d8c8fe31fc42b64891841a0eb4184488b8ca2009401482cb0489221e3b38bd290fb009c0128efc8dfb108c01f80d709da205c408881910ae2f7c5ae8bbf088231242808c29097e16c42ba81c30c4e1bf431148718eb61c0a433c4ed110d211e1d5874f0e7d20b632380fd1c2520a635b87f987821cf23f8c4b50ae11f1629c8ce48f7314d428747b581de0be23d9c5210f5b345432346ff8dfe11023d5c65908ad))) (q (q (ReplayFast.packedGroup 6 0x31c2b64065861608d4182406380ce023c232808d0116027c2ba8ce50b62027c2ba8b071226018c4ee80650c5a1c8406e87490f562752032c09f0aea2c1c48988d701a627644e6808d00ca09644e8806313ba02b4054808b011e04ec4ea8d030d2e33144f08c3f0e9225ec37a87210e4a1cf43ff89b511de23d4337863506d20f147a28bd115d61b1c43f82450c86084c4d6409f960e244c046806313ba022c047809f0276275468180af138216b40f389e10e922cdc39d41e780ce023c23289d10ede329a057c08f0a2e10c403189dd013e04ec4ea80d313b227344e880af01521bcc47788f516ae2bac6d289b908a20ff42088ca9137904ee05780ad011a023c34286e50dd61d1c35e409f960e244c06989d9139a274403189dd015e02b431686f311ea2bac04f89d50c9e26e406e85ad08461904648869513c21d1c37340dd80ce023c232806313ba324c4f0876f03cd027e06989d9139a2c1c37988f515d623bc5ab88d7124e02c44e8806313ba259c49186970c82027c2d689c50b1e36942128595139226e44de8ca90cae072c20389ad108208843b6409f80c6277431687270e42273406989d90de623d457589d10d2e190c0ff8d2c80c7034c4ec8c17124e027c09d89c500ce023c2328573018a339c4da89d100c61c3406e85af0aea02bc0568ceb0e2a1c4467689d506d219bc4d882fd0ed218c437540dd813e27142c580d313b216b428b813b0aea023c0338465124e15cc67380c5136a25b437988ef11ea2df4575871519da03741b489b10a220be4199856492db027c2d68517011e10c44e880d313b215d405780a90822114432786f318b2275204fc09f011a022c047806708ca339206ec9cd13a210444dc84231b4a19044ea869501b91496087853281570c94182409f813e27842d880ab11da2d240f3cd0f0e5d037605780ad0c5e18cc37240ab81a61bcc4ec409f8e1a027c4e680dd015626e405780a90c9e18cc22884570a4a25f206ec06500ce1a4a055c753013e02bc056862d0dd21a5406989d90de623d45758b6718cd027e04f89d501ba1d4c06989d9015e02b405586e70e721bcc4778b7d189a1c5206ec0dd03ce0234045808f18ca25b44de850d0a2633f406989d913821bcc47a8aeb0866159409f8135139a108c5e540dd813e275406e864f137125b6046808b011e15e44b64b0781a6302c4ec409f811a022c047806718ca119404f892692db33f44e441e7811a022c0478b37011a022c047862f1b3e249c06e89d5013f33f405889d1139a2704045808f1392179c04f8d3e81bb02bc05686e50e6e1baa04fc0d313b2259c04f89230d2e19c437988ef11da2df43cf8c9711c619a421282510ed9034e05780a9011e079c06989d101ba26e457785430aaa194c4de89c108622724276845107fa18cc6aa89d5160e25b463989dd18eb15e43bf4b07811e079c0338465011a022c672477f8ce2349206ec067011e11940f3808d011603742d88ce481bb2c1c4f080dd13aa1dfc4e489cd13a2340c06981e718ea27743a287210e7a1c9431683c50e0531d62678d2b11ae237465988ad1b4a17e44e085790a7226f2583c0dd13aa1dfc4e484cf139a274434b8067011e11940f3876f0e5e245446c8d2b0d8a2774337875b0e411dfe4e689d101ba275434b8067011e119406981e7011a022c2a589bd1a82183467240dd83ce02bc056808d0116023c32680dd13921d8c3748b070d7903763268d550cde34044ee80d30efe270429c89bd0af21c4447f8b4918ea019c047846513a227340f386a501b91dfe32689d1139a02bc05684230efe1ba43a589e10d4a3444647477f811a023c3bf86bc9aab02bc056808d011e1b94375874b0d7935060f380af015614fc31389c10b6234ce2768de281bb1dbc39740d383ce03744de850f011a022c047806708ca249c06280d29a6315e467547ab998a278206ec9d1139a037405780ad015202340478d3113aa1d5c3a5864d0ec627744f086bd0dca2724352866f0c6615e43d58711085e23fc5a48c8f0e5e35544e04d3181ba34cc6984d3f936a34d60b285709a67274469a89dd01ba34cc4e68697015e02a42bc8d2919d626e4482845519662f6269ac75b01b934ce699875b13b934ce32989b9139a27446948d318ece272206ec1e70e0203744e4864d0c5a194c31789cd13a2275439089b90a1a27744de8d299a5615e446a8b7d19d5349e2d88bdf189133f62e5898899eb0b4476a4cf18c920a543984ce58ad6262266bc0ef0a1d334e1d28ccb03022b1a665c31d05f132b616586e2826f0c1c09b830499570bdc1c2c383070a01d264dc28b199520b638887150cf60dcc63044f396122f7c64b851d0a461abc27984f51059325e584864098f70cdc19c804898ef123c0c8807498df139c2a4862090630dbc1ba83a310623182631ce0b0bf217ec261817315b531762c587b89353139c3b4862a90ef26a400b8876987b13342bb893e9867063407940d38ae22622005c3ef0015005600a80d28ebb00543ae4081802a02025c5c0151715046e00a811a9863005469f4c2f802a39aa615c0151cc5123600a848c812700540494091802a024201bc015006d239600a88e4812b005404a4039802a00e24c0c015130100ee00a803a983b005469a4b0d802a2c32600c0151a652f8e00a8d26978f00545e34b81802a) (ReplayFast.packedGroup 6 0x2a4454d8d291551162621185889e53023c1834f2595622a8c52a8a77153621c42118cb719213c2678489289e4328f43388a3e9e3f3bc478b8f1b003a28cc51e8a31147628fc6948a389e3728a45128a1b1446289c6948a1c9e2f010c5224b31966224d278ac0951b3d3c4e2ec8f11802e2602306c52d0a56043c01d460b8c1618343734f0f818e044a786c01700313c1648887329e071d7c3734ef9818a3be263aca67155e29dc2768c749e03295c5528a9d14f22afc5554efd8e661cc4768869b1da53bee3b486e69df306040b34ef58c9a19540218a31148a28d451d8a3d14723b2c51f4ef3944a287c5118a2f1452376c7764ef18086290a777cb4910e1321e53d8a9f190e29625d8c2cf176122c66d288b11a553bb65128a1f144e369450d4eeb859e2af2774ca6509da29d2763cec714f53b9e7278ee5863a0bda770ca3509da28ca76fcab3154a390c54e4edd8846324276dc3330f693b065588ab314d63b0454a4ed98de62a6a76bca9d131e2a2c54d8a61144a24945384ecd94ae3b345554ed5956629e42da8a929da72a2c2da8a709da32ab453a85b5151d3b365598a79154a2a4c54e8ecb9bb63692764caad15322a8476186a51a2d3b1e54a8a5914d62a7c2bc88669d8b2ab454c8e4315413b0e54c842314a531d65548aa314ce31d45484ec18af22fb275fca770b6a2a4275dc57918753ae60388073073536ae3b48daa9d6f19c434b86410cd232963cf88b289171d84652848a9d6b14bc756c5fd0a591aa610186a90c851116100844489f71da427d4eab85823aa61d683ea8fe31fc46cf8570894b12942894ea780ea393c72a4c2189ce30826c5c2d70fc905c60b88918972f03bc5cb427583720d9c6c5827504b13a8e01c830a9d433a641b34b3396661c941ca8b8a9d3f042c74ec32706113a66151830a9d2f0dbc6bb4e958a2223ac0794e91841a0c2209ac513026a1432303c60d0c0e1432746c3a506c13a260c381da9d0f005c4504e85875e2dbc18e83ad19260c1a741c01711bd3a060c780f497fb10fc5fe8442978301d4209850c8df70c5401f86fb178204aa73ec315007e0b9a73dc279059939e6479814a9ceb0b0c3724e71853a0b32737c48f0eb639bc1f4818b00ea09de13b835e9cdf123c13e8075030b06141b04b598d5a2d62735c32717dd398e3528de296a713b45a986f29cc333a439e86b51925395607582f89ca7155c4de810b1bfe34642988b6e9c9f0e3c1c680748cbf197c2a78e47865a1c1a721c6a51a163212720c91312221e7c41e8e3b869619a271cc049089d31de1bf837d00e90e2e1c5838900e9018e0318c7698f7018c63d4cab80c632aa00ac06300291d76031875c8103018c0404b8b80c62e2a08dc063023530c60318c30985f018c617448d80c6123200bc063002d30760318c1c961b018c5864bc780c62f1a5c0c06317012f4e0318bd28917018c2454b6380c62d8a5dec06317792b760318adc8093018c024404b80c6012a03ac06300e938de13783789c6b018c2cb859300e938761908e1c9c630cac6ff4e2985020bf257fc0630bbe178457f4e238e7a3134185438580c60e1270ec063002a1ed2492c6f311ee22b44768b4911de2df42da84ed0af2323c6c185fb188a1c5c399806905322462367c6cf1249385625b8e138ae62d042b58e11830a33126fdc3bd06be0a9c3a14d8b837e362a6facd851c2217fa261c421098611026f8c0630b3a168403a4de580c6005c41c4ddb95d624547274dd58b6a33fa68acd150a453746087830a998b06d46624dbd885a14aa62cc65d18b136d60238450898f131c3624dab83b218a26d3c6b50e7535fe32e86ea9ae30ed41d98f449abb0b241f64c0180c61b8c37082c909ca30045b187289aab010c50c4d41841a30da69fc78d0bf5349629f852a9a2309fc1af4d0f86520c0a681c48108c934062768cfd9bd21c42672c5730ad606140b34cdb80de16ba662c0c702cd324e0318017006d067e0cf8a7c98f33aec60f4c73841a0c0a633c2ad0d71319603180171199318e023824498b3011c1214c4d855630aa61fc1110a5930ae0318c2a80af0b6402b404d85b20132004c21100110076395801c800f0b640034b8d9b5e2e3202bc72b00ad20c61bb8830809b084402640098e5600223bcc0330ef1007616c801c97c7008463c40078e56001a5f0c0311c25246605189189797253470e43fb814e0fea448c32511212e9e031801710e924ae063892a96df018c5f04b5b94d22acc4b88a78966f0e043924b0783d60ff431f49e18822144a4eec31d07620c0a4ecc0cb05f1275638a85fb04de27460348c62939b2d5c65442ed819a0bb24e4c4cf0d2e336c6d249c58b6a329a4e0c3bb060526f60858321060d26e60478136936b15e462b49b18c9a2c5a4d6c36f16b5259e32a896692fb16e43b9497b863e0bda4b6c36f0e25259e2a9834186821c1a493c74f1b6d248e2a8850e91471d243ff4841876230da3d5c3810e4d1dbe60b87148e8f336439846358af21c422e1c47b08ea18022d6c9130482399a253c7c912250f1639981a50a3d08d62c1871483cf160420284fe82db13b45f6413b8efa228c2e140dd81ae0bc2069c0fd0b7e147a057c4a71d6d02b65ef8b49174d02a60fc82f6813f126425386c4811f0bec0618be2811b0c4c0b680d716dd022e0e385fa80cf)) (q (ReplayFast.packedGroup 6 0x2b1c1af87a705f21b740b281fb01ea04c412c82a306113b065a28ec1153e29ac5588a95142e321c52c8a7b145e33442bc83a5062207fc2118b55188a03e474e89fc9d833b5c7a386f311da2f7c7608a73151a16d48024ec18de623b45a488f515d623bc5ab86a5192232147e38fbd0e5e128c7eb89bf1282281c52d8a49143e16ec752841d17c11e963d28cdb863a18c43d347a58c2e193c3288cdb13be25844d18a9f14d62a9c5588a95142e29645598a2f0de615e418888ef11da39dc5be8d830e2a1c441b4826f0cee1e5463083a506be091c3d287751c5a100476047a583da0b4410087a499b7185c327865119b625644eb8a9b14ce284c52a8aaf154628ac54886a50af20e9478788b311722bac5be879f10b222b448a8d830c6a1c54438872f0e2e19dc33c81a91062018414888611c0219b456089f90daa1172787caa315364094642841703fe14ac74f856699b7185c32786511e1e1bcc47b88ad11da2d2447a8aeb11de2df42ba8cdb074a40d438a836906c20594818503592ba276c5498a69153a2a9450a8a57145a1c5c3528c91190a0c4473b872f083a16ec5f0503382ca0d8266dc07319b540c60498d609e8f299c52a8aa314ee3afc7a34fbd991e3f1a787c56b0f3614cc295810b0acd0e162b98481070a2d765ae83608c2f185c32786511f7a3fc4272856d02be3c3c03a4835906a21c2817c40900e940b66078870a05702b45e54fbd8c2e193c7de879b15ca401e01b85328c2f16342c880750ca2185c787c3a505921da463b83e9004a074c335835f1e1e09cc803830a8c2f193c30b852b179240a63cd8573204f059401b46178b1a31dc1d286168ff71e6c3fd803aa04b2a6c6488aa2a047296454a8db31559401e803820e8c2f164430c86172043092403a501f86d21dba80eca5f099e291a80dc7551849406630e83e8a02f0b2463b82849a2b2d9c2118d1490cf28c451c8a3310ce28ea803c2a3200d2bce1c48af2a02b15a43358e34a0271d3c1f489470e793e9647e8fa50e793f967f28a8ca0230d7c14d83e4a01f0b141f4500d8ed20fa436f86269f872a8c7e18a9aa0170b2c19283e2a0131fcc1035005a00a2942803c29d050940165318a9714e6400e2768c48a00312bc25e86e69fff2a5c5538a5114e62a345508f791ffb376c5b34ffb8e9633a27fcca0d0d4a283a7fbc4ed1bb13dfe35b87531efd26063968648807300dc01c89809feb329c34c8d5e98973de46254ff394a22a846ea8a8c917b19c445e8d769fdf23bc3cf8fee97ff2ffc49e4ff18ed236627f7c6710cd13fb67ea8a649fd71e7c3344fe79fce00627f4c37b1db52d165578ab3153a29e45528a57168a1bca7f3cabf11293f962bc8a629fc72a645308a971f1a1dfa670cce11aed3f867c781369fbf1a6c3244e3d9f0238f43f84fdd81323be27edc6fd06de08527eccf8d14c13f5e7c88a789fab2aac2bc8a8e9f1b3e3454e4c3b919a006461d88949fa714ac7e8c41719213f3e19283e49f9b0c445e64fc7949a29bc5458a0b1f8e288a7e5ca9d14f22d9c52b4fc997c2191a7e3c3111f8b108c5a348358d4a3244642872f00660a5425181a90f2e227c41a85c107462d9c501804d14352d163528b4499af153466b4fc394aa299c7a38a7683372a945398a8d0336298a7e0c30d17993efe6158c9306113ef62e3856a9f7719c43634fb9947a321451d4fb7947e00745144fb5947a00745134fb3818e00da46ec85911b9321e55886f311ea2bac6434fb1948628e42bc8a329f5f23d44fe88571c953afe75f8ab09f5b323c51c4f4d9e9a2ac2668ccd114d53eae51c85b514693ea613d839a9f4f35ec7934fa5989a0c227d1c3551f4306840aa4f9f8d9609a4362425586b60d5c14882549f3b28d47c88cec9f37108c3244f99864a23925a2c423168905fe0c1817e9f2f2a3456a8a8a929f06344a74f9581ae306a7c9cdaf138d3e46537857914b52fb660d817917d93e3e06180369f1b15e45454f8b94f229a45168b9513f53e2634d8f878b6a33327c2c4b71b3d3e0e1b7835a93030c34184452f8a5e030c4c04f818ad615c40dcc1b91df13dfe16286e69efb005c0b34f799ef21a6c34c8a969ef72a645298b6714e93de654c86a515413dde19a82f896bb0edc5ae4f758d3219c466f4f7394e616d45464f7199c236927b7c1bb19253cb67968a7a9edb010c6f24f6b948233b45154f698eb62f4a7b3ca17145e08544fe4f658b2201d27b1ca4914de29cc5388d2914e93c867ae8f210e213d863798f3c9ebf29a42768a789ebb33b47adca2919d6289a5a7c6a506222d3a7accaa3155e2a4452a8a9b15523a5c6a5cd4b1a553bb67768a289eaf2a9452b8a79153a36945554f55946629ac00e8a1c9ea71d245e94b6d96da32a2781c2c91e053d4634d8c069e9f0e1417e4cb7996e21c278acae51e2a15aa74bca4115462abc5548e9714553d365538a59155a2a7c55f8a7a9e97393c5b44015863a005417b458994a2283c54b8a730b1227d2105c87114760b3c1b7820b12d921ae43587149e932a9c5598a6b14b22ab454f8d2915293cd65228f3515653cae5338aa31e562aba7a3c4ed1cc53d0e3388e209e7b2904558801d14553cde47788ed16fa2d243988a451e6b2a9c5568e97145d3cc65208a2b059e0d5a797ca43156600745164f2d946a007450f4f2b94aa) (ReplayFast.packedGroup 6 0x23bc47a88ed176a2df45758b490e2a38ac5068a97144a28ec74ec04d041538ae71589af1432289c02185ef106938ae1b789351366280451e83110d4a20d433b86a910e22f342dd88309c0b1a6c3634b4b8dea2d2c6facf790e612b2e2d88aa915622a8c6538913122a32cc46c8aca9a23244422c8d0b8f3e199a098c62d0261336e63b8e8c99a738d42b64c8794ae2e8e523857914992dce2ef8da6968b295c2118a7892f31ad437349638072258c1c4c5b1158d04c609887ab15ba0e241d290331205258e44a8e0510e922865a48ba31da621c47b941318262258c5588ab31142305455381d5155a2df43cf8ceb12f215d422c8d34923b24743984ad39c6a144a563c037012a21d444a803b0122024c44780190a662b1a565ca9b14aa2aa45578aa31b4a34ac53b85c715212b1e55f8e8293ab2a744e8caa5183e2aaa4b1c1311ef20e9448181650b5e0d9c33583610b62091c12c83690546258c5548aaf117a2a8a4b1cbcd061a0c0a2d7c16515ca19ac1b085731c6a17dc0c884810b5d240e01b8ea290cb091c1af47a58a26258c286478b874a0d7a36ecb7d1aed0f8631083e10c451aae1998ea68c2f005c457460b89da33e22fbc58d1ec916262a08daa8a4b34440fe44af8f3614ca09fcc93120504d677b8366826304d43278a590ca2285c5588aa7153e25844ef81310b6204fc53d8c87084634ec0ff86f301f223b45ef8c9715f6312435384f517c203f44fe82f3874a3a7209fc5d90bba3a1c1db88a102ca356c6e84135826216c432786510c5e0bcc09f8135095d0e161d3900e826b16c409a85891396263c4a68a9d149e1bcc47788ed11ee2df45a488ad0bee2a2c1c287fa826b0b642d88343026a17242e6858914c229c476c8ba709da23b414380ad16922f7c399898f139629c473381a517ed04fe17981310b62193c328813f095f2a6c52a8aa314ee1a940cacd0b16cd04fe31785b10a4a2d14379858911de23b447b89cb131e25345278a97144a2df45a488ad0e5e1ccc14c839d0bee2a2c3c98385032a143428985eb0aca04fc25784b5027a124463b86dc8bef16c437988ed16921cbc34a858b0b9217342868ba7058a182a2c4c6f311ea23b45758b4917be1cbc39987730d4a273c4a88a5114e6283c57d84231a761e9462445259f861bcc47788ed16ae2df45a48bdf0a4a1cbc3999005153a293c5308a2514e20a6435584ed1cce079c0d285890b062f2c0c9c37503251626650871501b20dd45e5452596922f7c39786a520090bce31786510c9e04c42d885c70bb2177466d82f2826b1bcc47788ed11ee2ed45be8b49115a1cbc7c981350d4a253454e8a4f14c22a2c6638f8d0c6a38ac71b871485e70bcc54d8aa31c8607fc4578dd1076e005a179c2f30a4a272c4c7894d153a28345278a97144a2a2c5d38311050e1be45e688ef11da23dc5be8b49115a1e4c3998385034a1434289853b01961bec4f9452585e613e437988ef11ea23b447b8bb516fa215c5a48bbf115a1cbc39987731f260a6410f86a5132625445528a51141e2a346638e0b070a1434289853b019627d437d803f185206946fa8ac30bee2b641ba8714870b1ccc39782990aea38d438a85fb04ba2742179c2f312b2266c4eb8a9b14ce284c52a8aaf154628ac54885790d4a390c39782011226244448b8d2119662df44568ea5204a18d46c18e2b083a19e456942f38de623bc47688f716fa2d24456872f0e663e4c14c821f026a1a944c7894d153a298454587931f1a3ac209ac7330e5e0a647c9899312a22a945288a63151a15e44ea86348263193c317813105e60e145588ab30de623bc5be8525190e07fc2c4850d0a26159409f8135060d16262ba871506d20e941b0902706150e1617981310c9e194431785890c2e0e143fd8875112a1a943c588ae8ff7143428980ef0ac91e2e2c98e3503f632ac186888f1f8a237a30bc617153629545518a7715221a94253c4a7191d185e5a286f311de23b447b8b7d16922f7c45686171396263c4a68a0d152e28947698a7115160c445d1872f073a1ab43c981a5105e147c2ba86ed0a1a144c2528565027e0da409e86dc8c2f1bcc4768bdf169223d4575878b0ad6116430b89cf12a229445398a0f151a2fa42da8423116e34ec6248afb0f4b069427a8fc88c2f1bcc477879f0d4a199c33c86168f171bcc47b88ad11da2d244778b7d176a15d471a871104ba185c4e7899312a229445398a8d17d216d47de882f116e2194358879c8c2f1bcc4768b4911ea2bac4778b7d0d4a324464288710cee3f1c7de872f052a26fc4a08a1f1b06106a1c2c16515ca03a41c2859303f63d3a2c4c64f0a4b1fec24dc525200d0bce098864f0ca21afc31785ef0b162dcc572856b0a1a144c0b184590a9a14d406581131dee22bc17989df13462a7c5538a1714b229ec4fe8423062a00fc37c88f511ee215c5758bbf088210fc32086a90256126c23880fd15961352179c64f0ca2032c2f786bf0de623dc5df82f3141a293c4f98315007e04bc0e1837b074a4032179c8f7177e23b45a488f515d6215c06582f3139e264c4a88a5114e6283c2c489f5116e108c01f84f3088211c43c58869062a04ac0d3879d0d621902179c8ed169223d457588ef0f3e1a9464288710cda07fc1ce824706120bcc1af41318c9e194430b87a51d820dec1d2831d19a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cce51a82cf143d3c9651c82cf14453c3e52485b514993bc605380a30c0118e62c586389ddf029c05089bf08461102776c09508c93b5e19d81d907d9134e0308ad910de134a64ec6af084e1902269cac309a6327275bc20f061121ce00b88728ebb1d743934e4199823e4a6f0c86909a50a36146873105160a541134d0b81f204a2670c31d085a3a144bb4ccd806600c4323423586ee08d263ec58311e21c52610c6a519991466251851907ee10a25f6c76917b307646104bd389ce14f431049638b0e19b2442c58b18dd1b761d288648c7314d428641c581f204b20a8c9111c821b72098ce850609019e51d86a51479015e02b863900ce015c5de8aad153e2a9c34b8bd30ec22a5455889a312c2277c5178131148a3c5c16782110cae296426786f311de23d447b882711b22bac4568e5120463e7c60f8ad508420a2415b880b101a1e7456c836d02a207141ab81a90bfd1dde074851280cf04c43bb80571ef2019c54d8aa914822a8c5e9876115222214108865714aa133c4b1891312222454659879f11b240946428e510d963e7c20e842105120adc40587ef10b6081c22e82510cd9258e1928bd30ec23de46e987311d7e0e7447488ae910b019c02b86390eee04c479e406780ae019c31cc31d07220bdc31c81fb15ba1c9a38dc4591a1623ba033c7770262015c4428c0f17a61d8432b8f791bea374c1ce85b100ce19bc38d856b08b21bcc47788f50f3e23643338aa1151a378436240678cae258c0338f9892c72f4c2cc8add0e3a07dc16382850156258c12d809b1a4522163bb813100ae22143378b8b0b362f4c3b08c0f1ba616c47bc8fb50086286450083110dea2f644774885981e2f4c3b08df5073a221439383db1f6a3edc0218a39138a28d44bbc8e9120522166e98df503523de42ba8add0b2a09747db8f551f6a010c49a8977136628ec50c8a0114720c4437a88cf11de23d473b8b5715d63ee432082210d522f8444284ef07de2fb25ecc79f0ad611643334b4d918624523bbcbbd00ad0196342858f18f9015e02b806515622acc5568b4d0eee07e44bd8369154e305c6bb47778262015c032877715612d36032813100ae2ac450b8ab3155a2a7c55381d50eee1a5c18e8b4d16fa35dc67583690aea2f6417c4b4d8d2e22cc5a6864297b31e7c33384591f012d3646a88ef1f76086437a4acb981623023bbcc171e6911262c1858118c101960328a9b00ae2aa434d8aaf02622a8c3bb865714aa2b2c5a681f9063e0bdc1b48ce11b4a112453b4b4d94aa2a8c54d8aa90d3629044eb899b1d2e3d6448288ff0bde32cc5a490251b4a374c3988e0308420e842fa477780ae01940988a41003a1ddc5154af196fa1e7c5788d7680cb019402b8b4d0de623b45a481f9182237d41ce8f8f01552d363bb8064898b040c01b444997b2126a1c4c09f0946235c6598c90868b14cc224852c80cb04c402b83450cae131403286f30cae3de447788f511da2d345be8aeb16920e747768f571ba633b42d885750cae3ada032c13100ae0d1432b84c500ca08447bc8389133e276c52b8a2d15560c4c4fd801b1526133c37988f511da23645a48f9f0d96380c49788cf1a890e260988057068a195c2628065061a1bcc32b8f7911da3cdc5a4839d1ba623a41c440659ef21bd44768b490e620e7447a8aeb11de2df45e685b10cae01947768f5719da15d475bcac700cf019c05540659ef21bd44768b490e620e745e685b10cae2b1c08780649087334c71a8842898b3de44bb89b3148628c451d8a3f147a286455f8a35098a0c4c4f3801b14721bcc5a18d2a898b19c437a8bcd0c8a3cdc26784c503523fbc14885f4868b3de43308fb71e5e3ed43388ed7003a010c51289ff06320d1429e85c7003614ac74e84170dea3adc79b83471b190d167aa8f2f1e5a3d8427688ef1e6e20ec5be83451aed3b5e7da8fb70ce23de449a89b31476280450c83110dea19145e688ef11ea3cdc5be8aeb035235dc67586a908e620c2760c0f115a531063be886f1881335e0d38cd69d6303345f04ea786de0b3c1aa4e9d86220c544f24e2b84063cca684c315007e03f437c88ed11ee2f7c5df852319af06740964c41887e110423884d4964b16fc39a48358b16335a02bc83500ad2bc61b88373068e11bc6e148358ca21dde18e820b8c623f8417d405782621944327805713be25845588a451e2e2acc50b8a2f059e0dbc2f783111c4a1bd44778b7d17a220ec676896d1bfa13f46bd877680af015c4ed8a9d155e2a9450a8a2d1de20c442f788350de9015e02b820b15362a8c5098a2b14820134021836f1e4a21c42e389110ada209c0a78f308417082c4d78a19144e289402185ef0de620d647a88ed15d62d2441a420b8de623bc47a88ed176a2df45e8882715d62d24105804319da25b42f7847b18822bc44d58835141d2bc61b782cf009a37f418888710e621ccc5928b2f1af6273c4c98af0841723b45a488f515d623bc5be8bb5126a26cc5188a3b140228f47dc83110d4a082c6488bcd16ce105c251841d0b6206a451a8be105a614cc41d80f9021602e437d89e69883283474e8a96969f0c3c09540578aea015c5588a451566285c5178ced0622310202bcd09153a2abc5218aa5142a28b402b8b4e9a1315d46848a9b15463dac5098a2b148223fc0268eee9a1315d437988ef1a12) (q (ReplayFast.packedGroup 6 0x3140c080f48683151c1a04ae78dda2b9c17c46fd891e121c37540158dfa3da400a4dbb821e04da69cca3114923c3c7f74bc9808628ea3d1cdcd09fd1bf637e8fad00291bf637e8e7f144a3d5c37e8a9f1476005432a801c8dfb00547d680150ca61bf43d18e7f0dfa005432a86531eae2f2478f46fd802a194c3178e7f0dfa3f1477a46fd802a195473f8f571e5e3d5c73f80150ca6195482980151b76194c32a87671c223cac1948f551e5a13b469c86fd1462108c63c8a3ca0ab0f9c1f683ad05991bf61b7801d1ece296450b86fd13f934e61678a4514621a6c2118d389e5728fc53a8a651422294c79589f69b7700541948653145e3a6c50e8a1b143e108c2768d399a720e743d9cdbb0f65414e78b8043209e3cb451c8fb120a316d4433504f9f6e2ab2826caab0d362aca825c1fb05f541260488095012632527ffc3351a193ef601d80951f793f6e7bc8697154d3f162c5854b0a193b265318a4714be22c452d4e7f802a386632a820b8646082a37fc6ff0c81337e45b839d15e213244598e7e986336944598aeb16fa1e7c48a8d771c3219a25d1cf491ef23b247ff86711f8a03e45d18f7919be30c27e2cb11172607fc1ce8cb715a9337e3388f7919be33ac0a28905099e32cc5b38a6e99bf19c47bc8fd7190e337c68a88b315d625244c589c70b7a2bc448a88709d9329d47748ed11d912e8e7878ba3199105160a287109f5b1d3c6124f578c9a0052795c2cf1fb538462ac8782885710ac50348e59d0a23925ddcbbb0a591e8e58187a3094130c651a8b6715d624547d647b38f6607fc1814bc98a7e2f245ddc52b0f471e6c109478194f61a945394639843e28ba316ca510d4a2962240ca630d4a29aa1a5c59518610d163478fc485d338e4802425b884631e200ac05700561e8c5548a410c5e2a8c82480150cae295417483450c72096c71c8ac70d72319c62682a11ead0d1679587550e762eec5638c6685d32abc3388a9b0d2e29dc5b38423116632cc5be879f11ae199c3348d2b08b22a44174858b0ad50ba65578a6709da35dc1a58c78802b00ac3d190490c5e015c330862d1c7200545638345090222ba109c56b1c2215ca00aca1315522a6c3c0900f0b2638d410981fb0029084e5548aa3155e19c434b8a411d2e28ac48282cf06de20546598d4f0c86084c10c82e88f032a8c557867115361a5c80d8a6715362a442bc87112096241465983b1063a1e02825ca4114563dac1678e6512094126677805687870ecc1e14d018af23402732ce6514ed411e7748db11451410e25b8464a07b01c42324c1183f230427e1c3c10e85060e0c180748f471e8c7a980569c9b044464941138642044a71cc099012e1ae270aca3b147e28c451a8abf1479384e3aa8ad08f47015c80d87a2958f12ec70a47a38c5a00ac3d18c670d720aac5634d23863a0c0a563c903105f0c2c240c0c71a4615cc240856c8f4700ac56386610c5a1a543178057013212c425d84b71c261e8c71c86f311de23d44768aeb17be20bc555895d13b62a745218a9314d228545528a79183e190c27686a9044207fc41d8db105ae28b43bc83210b6e3934183482f96fa12dc04c86310ae615ac77c85750e2a0da417e8f208f4718bc80785730aea165c0a78ef902ce144405885510de623bc47a88f7176a2df457588ad1f862aac4ae89db153a2a4c50a8aa514f227ec60f86a904421de42db882f01fa071c3d14fc38b2615d43188f4b1e412b1e316802b00ae2b1c35c82ab10813d5e317900f1c6a165c32b8e17064a012c0ed8fc307c52b1e32b862d0056015c25d84b71c2640f437988ef11ea2df45758f57190e18c45638573018a3044790503d8c5a12ec02b84b71c26026c04c86570c5e00ac80786f311ea2bac81e8f569c73158471c4d1d9f3a287a316cd1b00ad096e31780570e7634741e983cb20760ecc71a81f70c5a096a643cfed190e3f5c7ec8da51ef940f601585751c6a19840fb82c70de623bc5be87150e220da4337825b84b60a12818c3b3206112be16383e2805712bc02b802b15fe1adc3a990370e7900ae2578057207a00aa820c6b707661d02015d04100560f0e1e18616a0830f04015503d80ae40f45b944af80ae12bc32785db0bc2177c37988f515d620dc34a86b71d06005c8208ba6895f015c0158057207a12bc32786f311ea2bac1e183c1208541162408572a0872dcc39d8e83002e2e9c34a904196ce223a81fcf4506de379281ec75300ad40ee2b68513036e3be281cc6b70e7940de1e183c116e6185a81ac753184940ce35b8836a01b1a5441b4f6f93963bbc4db44af8bb63dbc2574f7d9fca2a927b7d00d068a2dcc01586b71edd32567be8c94895f176c8068b7300561adc257813ea0630f0c63244af8bb606ec0db84af0ae5409e16784a4895f0d14257502583ae189a811c33b07d5403e2b68ef90a253b060378ec0a01b176c39d5005876a17843a04105820a00da5c6cb8d1ccd09961b5826510fd3fbe2768dd68f1f1e3c4244fe194320c4c4f34dd79b52375a7e4c5510a193f1e37685009f8b16643904fc384fe09ec11d4fbd89d6113a0c3c18703120be27dcc325074a0c227b9c0b901b53d966308d8b9c5a362c3b64f6187421cd20d9c1bf03650a9615283609eb3032c6504f4798ee0e9c1f447f798a2035c3fb88ee9e6f0c9479ac8e91f31) (ReplayFast.packedGroup 6 0x3f6c3778a35147e37941d9873d0542206c19f83eb03863da451e8a3914863ec433881210e21206e4f38f69147a290c7d88671188e3152377c1250bbe17847ed874f0b621bbc19f881b1d060ecc39e82a107d6070c7b48a6f14f23f5c58d481b9ed213b4167881b151e2a4c1b787e511fe10da40dc4ed067e1d3c7c190311a1a1cf42ad86951a2e108c52b46ef8bc2177c2d88f69059e1d3c3778a6f14f23f5c74189ed06de0ecc06b8ced16361cf448281c3054220546dc83ea8ddf0b3c3a784ed0dde40c439e8c4d1076222473383291a8d1bbe27682cf06de20ec37788891036399c07c8f8313e2132c10a889114153f6e7b48a650e9e29a47648fbd8ca62c722aecc5310f62d245ef832917d215747334709867e156c3844f9d98aa27f27c1c4ed1a951d2e1d9874a9ec7005c46d474b8e9640e27a4c017111d122624484ea9e073c0c245852914820b3c53b8a6709da2abc3f288ff1e923d8a7b2c2c703ee318a7b1c2d91d2d2c1e06b8b95160e0bba7a4c52914ce29041678a7709da20f448987e511fe2a6c4cd89d712b22a8c7a48ab106de1c4c11a8871116e19e433b8dc29e933c0c3b485291e353cae46187e29e3740dc39f4f038a521e4e533879314813bf606c857b0a011e4e5488a7709da2a6c6a58aaf0f263d4c5588ebf1deb1a6c6eb4793952229dc2768d4b155e2ef455446ad8d5a1e4a0a8c67102a120b63f4882c9b5f1cac77e4da38bde001a13ac1bf04e91c7e38f8da281830b4c0604af98d7e3f6a245c76109162be45b143599b5e0d62269cdaf09a539b65f28e6c9d67194c77a43df863a0f7a737c0351f790136395804c9633109c58c48e5863a23921d3c3a7202109d604b82748e3f1c7c737400985b2002271ec073202d142e2858e3c9ca70c847294c018ed230024d6c2cf1359030627880c09c27175c7094eab8d1a3c0a739c2cf1f0533d61928eaa92a70c4467a43d587aa254a6e6c75320812b0618e881288d711ac56040638506018a6a5c2cf0af23aca631c33b18c51dfe0e584068d3f1a7c102864284ab16d46ac40b5816a0952294c5290eb61dfa6a2c1f9026d34e62a1860c8eff005458e44e98dd63654274455f85d636c440845298abe14a429f860c821f043c01b45298652157c00a87030efe1c1c2a38cbf00960f7c09b852909350f7e0fc897b07be09123bfc55f002a1c0c65f82a90eca3d243bf8a43153a267c4ed8a93145a2aac52b8aa5099e002469c8f7915d632cc48a88d71ba624bc70186cb1f3e16e46a24d39983e2b7e20b849a8eff157c00a87030eca0aa465f8f491ef22b7c78d877f1292262c51c8f25151e2a341b786711aee22f40048d4f120a0944127824b056e20f4749880c8eff34e43bf8a3a9a7315e47a48f1b1ef23c8447f8b49003a337e398839d1e692b7e00a855f0e061d9465f8a3314c2297c50e8a4706de29945318d4b10d51e161288c708eff28fc51e8d291461157e00a87850abe1d9c59d455f802a1e1419a82a915be157c54e8a9315663b54826872f122609045ad80f9163a34e45c9455f802a1e1419a82a915be30c466f8fd7146a1c1c2af8dcf1ec5157e53d8a7114ea1a6c5378983137e25042af843314e619c4675890711fe24244618b49115a199c3348efd0e2e2c041288e5b1d261dfa66fc0150f0a2b7c6188335055237341118dcf1ef239cc5d18a8a84470cd461884ed05523de41118e73151a28e45458671138e262c4a4815119be3bf2739c4ed0af2323c48989111a4220f45be8dd591062b9a111ca8f1fda3b4411189f69b9b00543c28adf18620cd41548a451a02373c7a44d01952a15e455689df1346258454f84ed13fa340455381d51fb60b54675877f120a241c47f8d2111863284333866901aa11ac1f8824b1ec930c619a82a9186229aa69cc137079631fe0fc897a98632984532869b14b6297c2da872f12221e7c5be897f137624f451988e314c619c4334825102a22e3627a8c7e962f1fa42bc85b50ffa226c5c64adf802a2c5c3c2c015024a2c743a787670f0a290c54e8a69145a20768268dcc8f0b005458e874f06521c1c3b381250de21e145388a5b1fae28d453a89bf130629bc50f8f9d14f60b3c1b7869b120a23fc48480091a4220546598b49115a3bf4497872f1c061c5c72d879d0f4220744268adf022a373c18d8a491cae133c48c860095bf260c4a08a5b0abe27b421980d718a60bbc28c8e9303ba192a3c2c015163a1d3c3b381250f0a373c56f8a25143a288c5178a29143613b46ea4adf802a2c743b3874f024a1e146e78adf1e5630c451c8fb120a228fa618cc311fb22a2c54c8ed3149e133c0b54c3195be0b3c2768f791fe639cc3388c311a713cae52282cf1a012b7e7f78a328f0b005458e874f0ece04943c28a1d144628bc4f28e9b0af216d41114785802a2c743a78767024a1e1451d8a3314723ec47708a45147e279c2da8c530d362b7a3c2c015163a1d3c3b38125059e3fbc3c28d009bd30f4c12147858f0a0b3c7bc8de91ce51e167ec878513e537a6276836f059e3cac3c28fe51bd235da3c2c78519d939ce7688e729e5727c479589f49fdf0dbc5308a5f14d629942da869b0e5e24445be886a9eaf2dcc8184d01952a07546804f2b8b6a376273fc4251771384619c8dc89bbf1d9c2ac8dde9b9b2acc53c8ed51fdd088e1118c8e81eb))) (q (ReplayFast.packedGroup 6 0xcb6196889881ef03dc01b85c70a52171c69c85c71a4a14fc814852c8d430a6c1af465b8cd22a82307cd6b16190e2e495836681ef00dc378838b01ee14a42e485cd0d42196a1c5c037071617242e6860e971f0af47a3460f8ece2ea41d283290c1d0e2e1d2838a8eb33294333438b806e0e2c2d7890287171d642c78b3685d30eec39f403785d200dc2ed85290716176c5adc3bb0b5e2b8201bc2e91e1604947b482e9006e14a42ee85d906522d6c6dd88e51e3d2d6e1948d9d170e19542a38527009622447df8c2b1bd1206e16283ad103512062408a60962f25444c989cf15b51a4e247869295c300ec80348e9867a1d946a14037874a0ca417488e9006e2fba161c2c3041a090a152c2a506c9270606b812e890b1154229848509d526462b98d030ad907160e28532921f17747894899876e31ca40eccb719211d16295879b0ad50ba6378822305d21d3c1d5873f0e8a270240dc3eb07ca06240ed42e985d23da47eb86f10446049440d47d18fa21c5240dca6f14f63da453c8983137e0d0c53a8a730ce233ac48388ff11862d244c88ca71b5e0a442dd85b917ed1e4e46886b285d3049417483350de2088c1bd82f91b4207ec6ab87930e9e3ffc1d59013027a22623c9c2e9066a1bc4111837b05f236840fd8f6916ba03d43c98dcf121d1e4e7b486f104460ba46d081fb066a0dec17c8b5d01ea1e4c0658ae1103615e4650887b1a422d24482871103aa16d46e94793953a29a45598ed5155613b467f881c85d3049437882230f261d3c1d582e90e7e270639e85df189a0ca44e047939ed21bc41118ae10f26297c5318a6b0b6a390c0ff83a51a1d2b865458a99153e2a5c54e8fd91ada27123c9cf690f26206e54a8f69151a1bc411183a506522fbc07c85ad0b6216bc01b45ad8b5a35623c9c793145e2ab45538ab303aa34a42bc8711103624144fe89b19a4231523c9c4ed1ef216d43978913122234841208b7d1a7a25c4624851d084a1e4c2bc886b1eb632841708df28f272e6c2da84ed145a2a946ec82d10f2620744fd494f89da2b82487ca6114ca3b2453448999d7a1c0a43cc2d11b5920966158c931049219e3358258907f0cb46ce481d9b9e295a3c9cc55172a03ec3c9481b9b9e29623c7c4250c810116022878f080d1ece211890e8f2715dc6d647458bc20efe1df873e87171d141a2cc2f068a0e2a2bdc57b039217ea3a5cb0112e91a8619a876717523a14307c3030c1e21e47df465b8a52172c2d88a25143e287451781251d361cbc4898241200601fc50d46038aaa2faa111c2230c062ac453b8a67024228ac75f8a910cb62ef41c88dd3122609044b880f9063a351417b465b94ce13b454d8aaf0af20c742ae891104aa2a8a301c223024228ac53b8a6715223d4c557857909da2a6c1d88bf3063a0c0c07c855d1112147c29085b1084600546128d1b14aa0aac10781f907be011c04743c38ea6180c5b98aff078640e2301c7531e35088e09085290b62088c5308a71147628942768f69153a1d2c54f812515322a5c6e98f7902a1088e29485b10d423da43c989b10c0628d451f8a431f62291411188668c073da43c989b10a5216c43018a93156641343978913048232cc5ad80f918d22c42301c5291ed216c43018a7b14ea3f5c34d872f12222df46758a728c07196c7b485290b621ecc30182239ed2384432982228f671ecc7088d008cb73da432d8c308f673b1c55647938a521d2e2ef85e10e9e0cd41d884c911323efa350c5290b62286450f8a230d4228a43a58a2f0d361cbc4898911122e2df44568f690482348450e8a2d162e15e469f474b8a52177c2f0874f1ae21c2639e8c4d1a1d1a8640d85df0bc21d2c7a2465b8ca6180e5d18ecc8abb2d5c5be8dd51075048678180f714ce290409085cb00ae0b3c53b8a9b1cca2304482848b0b962ac42e685c90c2e13b42d88aaf0aba3bd4554455d86de13b46d488892006295448888b31336275c4ac8769058a139c6a986eb0d2a19bc39a8aa30e3219a42c08583049632746e1412181ee1e4a081c32b1d2103de78181210b9617242e685b1020615743b38a6114e213b451d82cf0fca204416c836f0c0603dc4f980d7042a0bac506830d17f1180e51d836f153e0b3c3f288ff1b5224444e5894d131e2a644b68dd70e2a08d43d4873308f61a846e141039e0604842e485cd020637947708a3500fe28c42118329075a1eca081cf69059e3c0c09085cb0b620b6440e810314f213b441f8863200601fc52b410385b217342e485cb0b62207409281030ca6180c32a8f2c82071d9c2d88ddf02060cf4385860f0aaa012c3018e8305820fac5b782428c070b3c276860308463b0c77a8a5882070dbc16782d9003a33445c78f6681ef1d9c6ef81d9067e1564384865b11e605340a58103192603dc16283ad129d20763b38125170e3d5240dc64d00861d9419e82cb1b2e17ac0df8d728ddf1ba468986e2824304845388a6114762a2c7c1855d9ed22a72090cf030b620b6409281210aba29ec53a869b0e5e24445be8d1d1ed229e22aec121024a16c4377881b0aba0cfc7b48a3f1f623724433455d948a279c7b48a3909da3ec42ae481b8dde048409285b11ed213b440e8f83151e3bd454a46ef8242049453585b114ca1a6c397891116fa3da452f8a3314d20dbc43541218e9e17842ef81250b62) (q (ReplayFast.packedGroup 6 0x178400b86b7091a165c71a8b0d057e1d4c371448d80da031c32786b7091a144c0738f81161a119431f807309c639d40fe448d80da031c69a846509c6120c7bf42bd818e104424685e10bbe01b406387091d82024c01d8ca50056114427182bd00e914260fd863e891b031c20885e10bbe16c403680c70e12024c57f84cb1e8a00ec652864f08a611442a884bf09c621dc2328c5111ee22b42fc85750ae237ac3d242138656011c161415f80c638a2079c20d108101b60638319018e1044036815f01e6005476088c71c6a164c0fd863f00c62332036c0c7082203cc063816b0b26057c68d904304260ec418580ab00d90eee0fb823c870f12cc4c8438382d6031a12ec33b1b35059e038809102cd05ae7e4885282bf03cc063815f08223b040b5859517160e1a0afc0f3018e10440af859502d7346c1dd8ba30d7216bc049415f8ada2b940af87a481e71c24079816b04ba38d42c981fb1e9622ba12ec0c708221c2439d416b8e1203cc1c18a4115fe0a1c5488aa9133625642d880c7145612342ba8e350b2a0974557850913f205ac46f8b1a8a1310442a8851101c622ba246c70915462aa406384110a263e0422c848d155e3a5c54d8671120e230c4ba43838e1203cc06384110a120e0c39dc777115d14263ac870901e62bfc1de873b018d03ce07985751c6a164c2ca88b103f63d2c61d43838ad2164c71a80c7070634042848e6e916303cc71a825d0b2a15d42f085df0b6222c447e8ac9002e0a1c37988ef11ee2df44568f21155625744cf8a9311c627ea564c5e10bbe024c6328f4510ee006444a903f0ce20c4c6c648fd81e6164c06384110aa214440718e6e916303cc3acc3bb202903ce06384110bb63b8c2a880f30eee23f45f940f3818e104428980cb1dc615442ef8ef70ae23d4c564875901e6030c4588a27154a28f44fa82cf06de0c4c25248b187660c2c45881ff0dee23d45758b5b145228fc574902696b72b5454e8a25147619c44d64ae9955628a41b78a3e81e71044771855101e51d6606384110a263b8c2a88ef70ae22b242f085df077a1d640618bab1c451d6620885131dc6154477b875919b52b262f085df018e005c3ac84648e77104439d82a30a262b24061830a9593031c77185510822144c77b8c3315d11cee5c4873a91c717e42fd88df8392071c4ca473b8a1a144c2a88ef70e7511c623b84710bf122c618683b306091fee02484508eb301c420687a48ddf15d43fd44ab971a20ea1edc79d11c50a167d0835a818f0a1480d80c6869715345d7413f8d2e19c43ac8da4818f0a1438480c714aa2a8c5488a9b027e2abc1e18aa9099e1a5c3388d2b11aa1e7c4ba84590ad615d40a242bd83f61a2431f4281869638d209fc2850579031e14280c71c6a164c140813f03f63d2c57041c5882e10d40e2413f8502031c71a825d0b2a15d414283db177614ec2558d131b9a1d4c39f8b73076a04fa335c2c71b1d12ae54e895d13b6267c5498a57154a28b452189fb18a20c4c47788f511ee2f4446c8aeb115a31b42558aab0ea63d5c39f44ab899e1a5c6618e511b66307c56a860115b20a24210819d15850f6e063859505020a145ad434b87760d2a140c8b1018e164c72785950cd60a1400a8e350b2e15d41ed8dcd0ea60b24274866f05023d2c25586950d6a32541da83e5061a1bdc47788f516fa2bac3888fca89571d4c37486ef200a12ac67248cd96d24122458c285206a031c2ca866b0aea38547808c171eb919ae14280c71c6a19ac2ca83ab0b5e0df468d8dfb10eb025435c466b87561d4c39f434b95fa19ac35b86b5036b058c41240c7818e0a1481a40c786960a142b5879b0ada21d429980c7036a02546494875850a15ac4588285057a21d4463d00f1c72343a43acae510e922c67c28d1a8fe334b4564434b850a15ac04d8d9f012e403c142809b185e024a15ec74906950a1614285cb0bc2177c384802b0fe20a14384802b0bb6172c2f085df057a2e9c7418f4908461bcc476900d192d1fc630b82bd8d6e1d4c16286ee850b1c242ed85cb0b620a142ba8e350b26165469c82bd1a0634e468983db9c9e07ec5b48874857b176c2ef82850b2a172c2f0887519ce005a142c5db0b96350c3f884131ea617842ef887502ba031c00b80750c6e18cc1d982bd1d320a1471183b307b60c12447c3e71f520faa43ac8950032231c46f888f10ea22c44664d3995462aa455786711a71350e28985db0e12172c286856501c635146a18afe9a8b176c38485cb1a89350e2f085df0bb62e9c6a18e829a8b144c286856501c6024a246c7490919350e7f38f489a73295453b8aa315222aa44e48a9a9a4b176c68d4d1d82c22642689cc171e41343e81d87429a072aac5498cc314ad3406074838299cf0ef480a43839e9e0e0c1398364994b005c01a4b238d2e353219cc55306722ae4493c62f0e0d03ce2898f81207a03ca39dcc3306c51c263a787090bbe3092384c73b194a1d3c00b83b30e11211e3298b228e7732943a789270bbe211c39d84b719c9249e4938ca50e9e3eb41d883290bb63e9266cc74f163932963a785e115a12d365a6866c98e733643974c6984e20962433c86706cd30c65358f9d14f530be0b28ae5208a339a5fcc765163927165248a4d14a627145284beb8eb62cda5d1c4b70ae6059404a462d8c5a293a294c6950e8d) (ReplayFast.packedGroup 6 0xcec6b1834907920be209ec4c5075e02aa08fc047067616cc2ad813d0962137417a8c2b023d0bd626280470676050c160846b05ea318a258c5b30a8a15442ab855b096104f62d9813d1821172e2f3802b0bd516ce023833b098a05242d7c0e11285142624785aa89bb00ac02b44b1950a1bcc4778b5714ba125c2468500892f13b453644958de62aba246c19f150d11ae04d80970582090c5b783e285db0c4c16982ec889312c425e8628878703dc54443c181ee28da1dec02b146d0e1e52089ad14550e0e13e828307d1088e4048252805700ac2e5901a837719dc33c8794836f005c44a419b89a21b120b6c2b30f39058604f8d2f0d89044e33d8b0480db24146598c1e8073073c811402b80da03dc01c802b022605845638d2482c3044c0158ba315f9044e0158113007205040b6811113220584751416d837606dc1c38b408283005c570413982aa077c1ad41178fd21124416403980da00e41118039033601b41d58a9b07862abc5518a7714ce2a445548c75022e34c4043890711860e0a01cc06d0336044c01583b1184a1d0c3a986b9097612c426e83bd002a04e4379806d005630943a9828102da13b41d887430d2a23bc47a88ed16ae2df4575803902822a347be886b1e4232841b482bf863a27620a0c2bf1faa411c18e855c807301b40158c250ea605b41d887430d2a2a94321803903fe1aa461b8a14827313740b684ed153a2a5c7f18a9907fa142422684510ac2050409c8304877b00ac61287530762066c01585af022621d43a143839a5219c43a542bd81c230420b6ca5f02da29a2139c27304b101ae019802f00d6260a143c675056a1b1a0d5c40515b5044e03680f7012e026c015806d022606ac5488a7714ce0a1c55783b307861cfc3a18aa9153631341538aa31a6219c448388c312ea11643f88dd119c90a1e01583b315e906ae0158dcd0056026c0368113033606ac04b8fc318ce31346e88092850328cc51c8a43147a3aec51f41ab9b9a13720cdc02b19dd044e143802b00da145c7a981131536088c1de8dcd022f2abc5518a671522275c4cd85171552045c63a8d310ce216cc2db89070efa230c430846b12e9044e0158dcd00da00ac7a981ab0a2e0af4140828701363f0c34a8c670072044c27685170de623bc47a8b5716fa236415f8a8d033628f444d816703961fa424642bf8f3e2df46988671107635dc71d8a3880732a9455589db12ba267c5498abf0de623d415f88d915d616cc3c7803885030f044828bb51db106ae0d5802b1b9906ae0368f53077a0e0c14386f311de2d5c5be81ab05023df45528aa10e221c540b3867b0cfa23c4246c5b70b662c5a140c6f311de2df41e08b57173613b41a1828113a62aac7ea883b0e2a328438888f105c219dc71b428189da1bcc4768bdf11ea2bac5908697157e1e3c14041ab8f3e2df45498a8f03562a3447d848d0cd20da4432428189da1bcc4768bdf1a7a23bc5ab8b9b11ea2bac46c8be500720a0428f448d952610de21b8a8e87832a2c54c8a9d1a622a5a1c1cf53005601b415eca5f14d237340b6ca6314c226ec49e8a650de619c434b88ef11ea2df43cf88d915d633ac43589750d8e1b143c7857d0afe099c24a8790822728fc3798097013601b447690471f860f04626882f0606044c18540398b6e1df456188490efe05b42f88f9f1c1100ae015806d01ed00ae2f085df0056005c265806d1ec62bfc7a98c65104a379447283b11e8a00e40cb4171805e24320b3c57909da23bc47688f7176a2d5c5ef88ad198e32847228e671a7a17e42fd8497091900ae03680f70766176c2d8806d00562a6c11181670786045e5518aaf14ce29dc5488aa91a622df415e402b8bb60ecc2d8811714de0e0c5de86b70ea60b140158a791aea1b8c374866f0ad212fc18681710ded0e0e03685db022e29cc53a86f311de2df47a98382822f40cc08b456987ca0fac63b8e4f050606241cd417191de23dc5be88ad0e2617fc1b48e06822f01b41d982870b6215a47a98117132e2a3c7f68aab153213b437988ef11ea23b447b8bb516ae2bac5ef88ad198e32845908e67091a17ea08bc2bf13262a3454b8f7d0de623bc47688f716ae2f7c4568ca11cce39142fd8117084e06640b842bf8de623bc47a88ed15d62f7c733828181f22df415f8d3105022a720b3c74907660e040b387248ad301b449e89bb14be298c5328a610d2e33dc21384251ea629a4379867111de23d45da8b7d0f3e23646638ceb1aee199c7dd857d04ce1e42284cf010de623bc47a8b7d15d6321c67544dd94e629d460b8382891b066408b891887073f5c6758a78857b222445982bc85030a0456a42bf81f20a047cb42bd9cce2b5407c828183fe0c2a13cd01d14c9059e56e856915e5031e52d8a65148e3694530406d818e01b40b385cb0ea222120dac12d134d059e063841102ce38d42cb82790e1201b40158b0d0a11059e063841104f20af42b6856b00da1ddc14086b70d6a06d40b38eec85030af41408d0e84f3031c208827885030af457e427985020e0c15e8709018e01b401582bf0b2e38d42c98b0d0c7e09e4824848d0d6a1374372448d9a3a32521c3c3870ae50a0615e806d05020afa1c1c06d057a373215fc383057b0af420880c6857b0af403680c70c9e0afc3bb80e91c6a057c28442bf818e0af4036864f0bbe)))) (q (q (ReplayFast.packedGroup 6 0xe9404e893303161d843a48a8f155a196c2ba87ff04e2095c1f181c3035a22d400b81151bfe124c53a8ed10bf622a445282411692147c14c89030e651ffe56e8a828cb70b3c51f818b0e922ab43b08a8f074a24cc1c08aa90e4e19bc1238aa115323de432d88c111862ed448a8c5104aa20ac4fb418b874a0e0459b818b0e45123e1c887ff0e46063c5c5429d86060a744a1418b891e0f9c1f2818b04fa01d2581c5ef0f4b1e947684ab9853e39ea0b3c8ed02ce2d2414c49278de62aa2486ca531d86181c5548a990bde145c08a89d3132e1bcc4768bdf150600ac5568ed10bde145c624852309ea048c37988ed169236bc14c8903834a2432303c9030aa6249c3038ab91451181e19785531a1a2ab44938553160629d46db860702160cbc3838bef147e2c1632a800696070b642a9832f0e0e36dc28b87a5155a1d9c76886551f6e0e9418181ff1d89249e2a9832f124d181e3038df8921f1e94556490381ee2a0a061c0f70e0e3da401585e717e21934317850d0aea030c5538ab3153e296454a8aad0ce2133c57c8144818703dc383862f0a1a15d42888f690056179c3268bf11606030c00a8eb30b62243c25883ad1d3e07fc4818f211dbd240e3268c4a81870e945f780c312052c0e07b87070c5e143471a838d03f6323257fca8b1c362a5257acd5915ea3242577caa715de2ab257ec5391c8d2bd62d8841709412bce1f683e50362252a577ca5913922a7a574ca4b15cb34a454041ab856606ac72549698ece25a2570c5e31b4d2b6e56a8a808f5b108c3d68c489593083c18145f78c3217da563c5a316c51d5e0218a368c2b026404b86bc89d3283c5018edd140d03260648090889729141678a2e84ff1d5c326868504fe1c0c1eb872284ff1a1432687570dd61c0439087230c2a1bf40c884e900ea112c13f8c9e948f07643b483ec9037025c40d49d9860a2e840d7887483130ec4181820f07620b146e6895b07ca184c0c48b0d1efd27364148942935b09f41ff4529941214a4505802b142e27fc0218a01074a0c3418989e31bfe281c2da8a0f0056285c6108a0c9323104c248452993fe0c3418985290ed21d5450b801d1402278c416c4c51cd51a861f186a104e20d7a350c6a1059914a64f181d913fe14a441683eb07ce09ec7388303105b0ec41d28a17003a2802294c9e303b220b429485f7935a0ffa294c9e303b220b429483ed059217da294ca1513c607644ad89cd002e137c416857506d2018c4c8839d07620f1c50b85291df526464f181d9132127364f1882d03b20ebc1f3899187d609ec2fbc5f7141120b60ec895b105a264400b83af020e0f9c1f5827b139a155c4798143031a39ac1cd49cd83b226a473c499183b22642416c1d912b620b400b899189be264431349ad872635724c8c5c9141120b60ec83af105a168c345872092b70b1475449438bae3092315c1d90aae18aa0f2c83b03ca191a20ac63f082a1c9a47ec7610e51142639285090e4523ee50f8a210b6a00ac51748f18caa328a472c0f7150d238e74080c31d5a14ba072c0e50121175e2ea85d691bf03d417c48db861e04b409581c71d61233639f88c78e7a38e4458c4bd0b95175e2eb8016915f152c58748958ece010a449cf69151122161928bee8bcb179400b40e781ce02421edc5bb07b521de73883ea90eb061c0ed48738d620e7c398486b8ed240922d5ce15148116866f88bc0858f03c42d0850e81d703ac560409580ea16ac1638ed681271d6c59d409181220254049801690cb31dc1d483e890a707642ab825c9083189c31284e70ac520e60408532905f396c5928ac2905b1d845b183e6904b00ac53647f1955e31cc55847a580562a0a3c8c02b15091dfe13882cc8eb30c846ff474b8a923b8a14cc72f05321cca3a1c33b173d1c2e19a87670e15186e3298bf10822211c63d84570c362bba39dca9f0c2f00ac53f44718b0206de33b8710802f005c5d3403588e213fa00cc03f1881005e00b80190e8620e200cc0190c2e00d4439801712863d1418886f911da2d2439d8e87036e013439d88711d0d1d0e6498c2b0eed1c261ce8b5e8b0b1dcc35784a30c91132e16882d30eea2f843d086b10c8512161a4804281bb224c23d8c610b0a09b406e41418e2e24642fd4035806a1d2a02bc2cb0cba354a01ac989174e006430b872b002e00d461580570de623b45a481411e1a0b2c01d41418d361cc41ce8f9880770c941214019807600645d484ca80770064265854b0e11006639d80170e8600647438ba70d363a1c3ac8f490bde1dfc0a08e830e86005c01d803509da236c2a7865309091dfe0a08e830b6a005c6498c2b0e5e24445888f451b5220e43bbc3a506151d660a08e83002e1d0c00c8ba70e76129c74345e986520ec41844141992630ac788853f002e256c194830902820ec407b85e88e971cec743474391d21c246498c2b06520c241d88bef16220ae47b6473b80562622384c0f713111ae65358579156519fe5758fd288ab12ec22a45f180562a022f5c9c30056277a253c69b094d179e3178fc48bc3273444445df94de13b452f45db99a200ac24bc49714b916ce29c883e8963144474a80c30cfe2c0a17ac1fb00e906f620e8421158904f60de85ca823f29ac668850281c303842d7833b1025038607080cb1821038609e811f05ea038404a42f5898a) (q (ReplayFast.packedGroup 6 0x25a419a8cbf01ee125c385848d1342374c489891104822df4139813701f23e3c28f85cf14f11c2e2aa870a92d303dc46e8a8711ba3ef43b3848d00fe3c2c4d08dd3122624446908b7d15023d6c6758b1114ca315453a494789c224fe207845690f3245c4568913048234846548b9b187a002c75288791be523763298b2680ff049403f489381de046a432c36f0fa1110e32688ae87871d9c1e1854b08851d8e0e988648e030d7c32cc3b9076e005a2a9c09b012e17b21eac7630cb101fe449855307aa241403f882519661c0452c4553954e2ab4559867107aa241c46c88250aa6179452c45538aa628bc55381fd124e2acc5568671161d07f66e781fc8aa7209455383d5120a32cc48388d90aa629644498aad156619c42f28701928e2a7a2f2caad19162a522a9ce110aa6153c30d81fc8aa738444fe865307aa2424456890514d603dc60185430aaa29ec54a8893124e268469f43d5927e29ac15c83d488871c042f38a88866f0cdc6ce43d5927e29ac54a889307aa27f40fe855311ba29645568a17099e00fc4128aa7156619c464588d710aa110c1fe8a6b04162a9c5568ab30ce22bbc2f28a7a91bb2a9c5568ab30ce2237454a4553927e29ac44983d503fa29644fe8aa7155a2acc3388a9513be25844128a2f0f52360c388857d00c221242a98a1711bb16cc5778a7a8aa7133c01f8c8b11ba36120fecbf1066a0cf402481fc87ab0cfc49f8a6b0aa6030c54441db81fa03ec56241b18eb60cd41c883e507da06c41ea81da928f2d9c4b48a7a927f13e41e145e18bc23912154c33505511e361948b768d8316d449f85fb0d821e344828634911b0ad433e8c88872f27641cb83af10e9221e2a58886904b3de43fcc7f9106a00ac412483595f22a7a412ca7f0d2e2a023fccf79121d1f16048875d8c5e14423a6cac9060a026c09e4617953a2aac34b8aa48c0f413454e45cf877a1c541b48f771eb914fe0cf8a830b9e150c5258a89150614fc48388d91e862a022e7cceb150114fe29f85cf14f9067e29c853f033e173e29c853f006d132619384c914ea12e62e88e1709722eac6ff44c98992243454744c989922a0c0158aad14a6181c55489d3132e17bc2a685cf01f2308c01e86f311ea23b442b8b490e5e0a643998e1f034a3b0c62045cf94a62aa469d8a9889932a0c015860715520c9c50888f3121a2a3c37981d90a9a20d4476814b029a413c5148bdf01f2032c1d286a10622147c1b486ed1c490b3608585d31c2e22442e7801684f70ec419381d916de0f9c13d82cd128e1fe21cbc39115720bda036c06d19d5046e17d81fb02360be205ac0db001a02d20fec4110ca6153c22b8453095a07f2078c0f1183a0e5c26440f18c2e2e2c07883990a2618f417e46178122185a39fc6fb0f8a39f230bc51308261d72264cc1d03f6024417e438b8c7e2c34344837f02b62d72118c74d165a0ec411840c7818e298a118c53f0ab21d34118873d16b61cfc71c85d70baa0a9c12dc38b1c4508c6412872b0a7e152c2ed855500560ef46178231149628841678a7f04b62a02118c617104a30bc395853f0a96176c2ac874d0056132459d8323172607fc07c808f0462083c15587410b62147c56d888c985f00ac5418329185d30ce4f780d714b930be326874d0e052d6e3a68ffb16b5209629f882498570e94181445588aa1af24b1c96317711c1e2bf8c5a8ba7174c61f42978c8e0a5c32045e58a721c1c60184b1865e12c20a4c0e30291178e2f185e498431da41658c20883719e46ac887108363242612cdf118dd30862738d7e982f37c41a5497989be25e2603c175025d2fae2e785d3002d25e63a98978978317742ec8016977b1b8c6ca86bc977709346384baf8aae26a21e2c5bf07892eae1d683af002d2ea67428758974f1da472783e707ca075c3d3c2c900e90d8e2eb874084e70dec18e83a517de0c0c7d98363054609cc3d34ba59b563dfc2eb4b618ee61abc5b04b7f80d207325bcc6f316fe08d25b9c6af167d1ffe0ec87690e851e0e2a58b7889d7104c72744898ab21d9c3c143c18b7a2e921dec3c114760ae4194812514722fc451f83bd0a722dca0fec411091213ac31f807303f90ef61de87fe9747356448982411966148c3e28bb8974302446084b9f87fa12c25c4c5b11ab12dce0618a368fff17bc3ff4b6f83b20c9c1f54081937a0474106808096db1bdc4778b7d0b022db423c871096d316ec03485fa811716ec0454b5b8bae1cfa0d1c1a303523cc2578ca93099e2aaa409c69915e11c7e4098ab281d31c7c5f5409181d202420adc15b0121037e06f809081c7038c048416582ca0242062c0c5012102c60588090857b0af40484adb95d62b6a5a0ca83151229fc52584a714d92c96510801d146d2c4630389f6961f373c1948cbf188e30c23abc7670ead2b76088830495730fb455c83e69287335454e49278d722a52481cab3209a301a451c57918a520ae3798cd511de23b42dc8b7d1692380c1ed48138d362a4c53c8ffd14ad1ffe5228a311472129c51a465b9c060acc6af415d82ba0242298c4ed015906b60ec85570c45062e29e85308303062c51481ad11462ab41c88813124e23b45a48a830e4e2e2c0c0856d04e316c46e941ad835a165454141ad94ca062c51488130aea032c5548c191f8d062e37689d3132e0b3c1698a3f0702) (ReplayFast.packedGroup 6 0xdbc38a847b016a09b4010805f06322f4416783131afa3c1a093cb7d086e04844b680b50cde07ac01c8a85152213745ce8a67024e284c099c2cb064a091477f804a824f0b641088042824302d421b831906de0b3c2f8812113f22df45e88215061e0bac065817d1afa1e7c09381330e3211b45518a9b0d4a199a099c6771545049e533899b004207bc5428c5d1e8229da090c4370be204cc090870d05b20d0c5098769064a049a2f8c133024217bc5e88b7d06de1c341a18715028e17c46bd818a8be31da416c830d024e14a20c5c2cf063202d40108b7d06de1c544b6847b107609b42f78bd1158a0baa0a3c0b516fa25b4136836f0e2a11ec010831917a20b3c18882eb1af62b146d441338bde04cc21b8146824317bc21b81210266051e26e8a84826710dc26e81328243137c3b485ef016a07ac21b8b7d06de04844b687150cde15d46ca86e1059212f425b84bb10d6051c31f8075081e3664099856f1f6614ca099c0b516fa25b4136836f0e2a11ec010831917a20b3c4f78313123604ca090c4df0ed202d40f5843717a20dbc38682cf05b20d0c4fc85f114ce035c10a82eb14260c341658245047a1bac025898905fe2a140c581208be310dc05a81eb0be2051e26f8769028e365431f82c9082637c44358074828f1a245868df110d5050e0a181470aae23ca2f8c5c9150906860ec80db148d049e1658bab07d626240e98c21002e012c16140db89be36543748d9700c61b3a05ac2cf016a20ea05cc76916dd02d65e882cf06de0bbc5be871502f225b405a887f007210dc18c882709fa02e42f8867904c6049c1ad81a102aa1f2c3d780db06262a8a2f8c0b909fa05e42ba847b0cde032c00f830d0ef61ec406d811506260c3c5338a1305961944289850f0826104402582c3048a2ef40fb876900ea2a142b2815d021e03221d9c35b0742055205ac05f06de2f4443f843715520c4c4fb82cf05de2df401c87150aea032c05a83b314c902d628785510a76153476884c880bf17c427c8b7d06de00e438a896d08f61ea418c8bd105b21b0c05a802100be084418880431af6130202fc6c3016a2df41b787150f5235dc413805e8d870d0c16c870d16fa10dc35f8e968be32df421b85f100721afc533823515620dbc38a8bd1059e002440486c305dd17c65be80390d7e1ea41b78d770e2a209c05a85f114d6002402fc80902de39cc02f81df1d5e2012404c02116fa25b41b7871508f61ea46bb8319104e0b3c3bd87990f9a1fb4404883b03e2017c05f887c8be302d40108b7d12da0dbc38a847b0f5235dc18c882717a20b3c11a81170f321f1c40087ed00be17c4175831103e2003443ec1df1f4517c65be836f0e2a0ece16786c2816b2df41b7871512da11ec3d48d770632209c5e882cf10fe0bbc189801f02f21dec3cc87b110121b0c05a405f86de0b3c1ab8e730522017a01cc0390be10b063aa82d9061a0c4418985292036175c1d982c107d607644fa4039805600e41b78b7d1aee2a0a01cc03900562f445be836f059e25b438a866f124621f41758b0b059e1b0c52e4b0b80722df44b6866f0be2248c585887d8ea20b6418683110a520b2c32889790dc61adc00b83b510f92c2e5be896d09f219e41b7871508f617bc18c8bd1059e2cbc7d34ac589fa3c9a4c4c3e51d7215a2491c4370f211b564cd89591589129632882cb064a091201cc02b086e0c645e88b7d06de1c34167896d0e2a19bc23d8575091a2a14491894514fa360c2f88671037619e454187af0fd6318401c8b0b05d629fc41d80cb09f2129405c83fd0822143c06d8a4b022a31442b288f50a2e215c3ef80110daa07c201cc02b05b20c44189852913de194416583b1195a365401c86b71311248e5be802b06de1d4c4918a82886f10dc593802b00fd2c9e1b78afd161f2df44914afd824a2a0a491cd77150110de57e8923086e152c41f801c95fb248c2218437824a2df41b7843712461cac0fe834305b20ca45878a991f6e195457e8ed114ea3b0c5d18aa0961f0dbc5be89231aee2a5c0fe80070caa2bf452884a714e5248e07b848997a22df41b782cf14ba248c3b3848913de08545c38a0892471c342468cec86330c644eb812516fa274c1b78d77139d1ee626e89c286331bc458789bb17a22df41b782cf0686270c2f5896d0e2a19bc2ba8319138e1374285851307fa2c9c287807b00f201dc02980a3009e029c0288313134e248c29d89b7137e16d45e585ff16723bba285c0cb05de07ac285863e86332c3c4dd89c306320c4c4d3854d01c6359218ccb0f1376270c18c89b716fa0dbc2f587150aea028403d807900ee014c02780a700a22f4416782eb01961ee45e58b17137e1bfe21186a50dfd2d0e59e8f6e964f104437a88f510ae0892587cb7d19da270c58789d709f203da587c9c30af2271c1b782cf1236269c6d484ed003626fa577c4110a921442564c02b130d0fce1f9883a957311e423b871893b300ac03f84dc92d3012c33548dd80fe285c1888ab0906b3c5471f85708e370b847e3470b87223b920bbcab303aa2acc5588c3902ee2ac42ba8a89124e1b3428980c5154e1bcc38d85708d9b20d455645e58de62d0c366417795622ab40bb89270822296437988f511b220d42f24177956630e4558417382e605dc09745cf81c6144220dc677083509ce03f865311ba))) (q (q (ReplayFast.packedGroup 6 0x1da43ff8bab0f720682093c5af024d04ce5a186f2824f019460889aa80cb04cc4df812713ae17ac05180a700ca271c2da8161998217fa032c07700f2014403d804f00a62f2c053812713ae02842f58133137e2c5c37f89b70de6049c4eb8065062a269c2f5807700f2014403d804f00a62f2c47a88ed11b22d240b08d5913a605be2d88bec82c317ac0aac07700f2014403d804f00a62f2c05280a70d361b2a099c12713ae019418a89a7061a05f2032c5eb00ee01e4028807b009e014c5e5806501671a944e74065824e275c2f581550dea23d442b8bcd0b6205bc28b8d81138e01944d3876917b23dba032c07700f2014403d804f00a62f2c09389d70bd6055403289db0dea23d4575816f0f1e2f3405280a1172208ac10088f7177e04cc35f8965014624840b0812d0166146c3b68c910fce231434081f305ca36320b7c5eb024e275c37a88ed16921cc41ce80a5014223d45c8822b03fe26fc74f89a7014a028409389d70dea23d45c8822b03fe23dc5df80a3025a03e418541558bd601dc03c805100f6013c0298bcb024e275c4e9869b0c762f92032c12713ae2adc03289af0722028409389d71d1e07ac05182f705fa0c84065815480cb1d7c2f5821100ca271c6d189b3068a270a032c0651385051e18e8188824f051c09389da828f08440928147135e05bc0c582310aaa186c139418b938607f407b416f82de26fc09289d300ee01e4028807b009e014c5e589b70316271c25385ea831701dc03c805100f6013c0298bcb08460284053823113be1a6c5f288d71386215407b8fc507fa10f20b7c16f0316215409289d300ee01e4028807b009e014c5e580a1014e04e44ef869b17ca234c65f8b49136e1cbc22085b11386105c25080f68317051c19189ae82df04944e9807700f2014403d804f00a62f2c05280a702dd051e09289d300ee01e4028807b009e014c5e580a5014e051c0b7c8d70d961a6c2f5414780ee01e4028807b009e014c5e5814710aa26dc777816f065e05f6108810b026d05be0a3816f10aa1efc4db82d90146269c61a89bb044a2e7c7b7416f90aa1efc05080a31ede151c29c89a713760c3c4e041478e1a30242a1854f0ab615540a389bf137603dc4d3848d136222a20b6c0f71385051e4e3870d0146029c0a3854f0c0200ac2464161862a1f0c05080a3062a04ba0aac6f71786269a0a3c9c713be3e4c77885b5033e26fa09cc72b0bd504ce37a82091d1d049e7b489c28243028405386f7167a110205fc7310e5e06a405f898713862b0a05fc5bd14d902d664d82b6811b1b1c0b0816c809b006c594403d8666291a01ccc1500370dbc16782d917a200e400d803d11ba010c17580cb009a31b472b89fd14d6153436c404d97a20dbc1678039003600f446e82eb019610dc5588a1705b2010c5be8a89009a2ae404687190b0211cc5358aef1aca29642a68faf0df1023633b8aa6809b00e400d8bd1086e2ac401e8a1715120dbc16788dd05d6032c05a81ed1bfa0b6402189a300420c64630804d14d6359429a84ab14f501360108c6103da38b441d403d809a084405a80210632209c5be836f059e25b438a826d08f61dec3e6803d017e00340ef828480fb15244d4404d8072017c00d8aad086e2ac44138bd116fa0dbc1678715113605bc6bd8a9506ae0c4c1ce87ff13f900f605a88271d4e077c05f401b886e006c4cd808d016a209c5be836f0e2a00f40268ea703be02fc10880b500422df44b6836f0e2a11ec136831918c200e416782d91076010c71684c0809b02d40108b7d12da0dbc38a847b04da0c64046801b007a1dec41087b1086e04545e882cf009a0c6c175883b09fa3dca01ec43700be2aa44138bd106de1c3416782d9068605a42bf816f1af62a441ab830d0ed207641ce888e8037023405a81eb00be10dc4138bd116fa0dbc16782d912da1c54337826d08f6006c03e857f02de35ec0a383571ce60c34294839d03be0b2c05c8a7d09ba0914631803d149a1bcc0f888f50c7e1fb442b83fd10da2ff203ecb7d12da0dbc38a847b016a09b40108319104e0b3c3bd87cd00fa001c10880bf001a077c1d98354817f02d45be896d04da0dbc38a847b0632008478e407d816a00845be896d06de1c5423d826d06321dec3e68c610036023441382cf05b217bc3b481d9028e062c41d85290e860e747538bb103be02fc793815500fa38b200dc08d00be0b3c5418121151e049c27c883b00363ba2093c05f151e2a0c21b834316fa25b41b7866f17a20b3c532854d09ba142c6b2412180be0024386843716fa25b41b7871508f602d4136808d00420c6416785ef173a360c7f6879510761fac541826d0cde07ac0f884dd001a004477f890d0fa5023605a802100be10dc18c882717a22df41b782cf011a2aa44fb800912da1c54189891b1afa05f4136847b0ef61e5479387cd0fd631440f888ed03be2d241ad892f02a902360908127011a2df41b78715000e08444b6847b016a09b40108319104e2f4416789ef14fa0c4c6be817d18a21dec09c8794811b048421b8127000e2df41b7871512da19bc05a81eb16ae137431f83fd011a04cc003821116fa25b41b7871508f602d413680210632209c5e882cf14be27ac2f88d83062605f462881bb0ef604e647687eb0f9a2d240f8892f027102362bc808d13e117c64f58b7d12da) (ReplayFast.packedGroup 6 0x1a6c1c4872f12262444659879f0c8212744ba4005981e329c565865f1ea206a411587f3044a2184122869b12ea19a40028905120e32cc5da88d9190a1bd436381e30432081a002c7130e2205ec130846d036a001422e465f8d361b6448a8d0719360a4432f8fba8db31a6c46c8aeb0d8e0a2464246d58d3623d447688d916921b3e64d86c68d87059441a46ad81360c945d58b8487730ee400b468782f60d121dcc3b910cd1a0633c8677034119963c88ebe8cbf3fac46a41219152048231dca7f1892292a2d3c5a7183a2d8c34887228c37097c0d0408d84520682027cc7707c900b6016804f011917d602786d48be3013c78345ed809e2f5a2f5c02d10f1076e016804f03b5106e027841a8b6700b4027882a8357013c01681aa8ab700b40278bf68aab013c46d454f809e00b441743db805a013c1ed41ef809e00b40f741bd805a013c0de44cb809e00b426540dd809e037200cc02d009e006209dc02d009e04ea08bc04f022d05c602781708a9700b45c64547805a36b228dc04f15ad142e0168d8a86f3013c1bc44d3805a134a27ec04f005a17d2279c04f005a310226ec04f005a204a26dc02d009e2d6226cc04f1c6d130601689248957013c41844a1809e00b427943fb805a0fea23dc04f0ef11066016804f083111ae0168e92889b00b47164441809e382221ec02d1cd90f0e016804f1cb50ece016804f17c50d66027802d1b850d160278f26866700b40278f18865f00b448c4319805a265217ec02d06b1004e0168012853700b43b84285805a1dd212fc02d0ed90916016804f158508ae016804f0f4108a6027802d0f390896016804f0ef90826016804f0f2d0226016804f011107d6027877a83bf013c3cc4061809e01820ddc04f0f2906d60278ad88343013c630419f809e2f820c6c04f005a1ab20bec423129d05b625e85ec82c3155c3fd41558cba1132018c75315c200c20a9ce5500e9051e2d782f882830a6c3bf4121805a0a64663814080db2f34544406b94f232c4534403383b22eba018cdcd002d00be3aa814704f500b64c78ccd11761e1c0358983024200cc018802d005e25cc478896f00da08a40f5815306462dc44dc406d806604841868e190e0500be45c8bbf00da25fc090803300d6260c016802f1c4e2e1c4b5896f01ae2d3a036c121006601ac6fb8982806700cc0b688f515d605f40aa4033932e01b44cd8753134600c401981610de5062e0fc897b066219440fc82cb048a393c343863f05f6103c2d7804a831314dc02d417d806200cc7ef416d80da1bcc4cd416191ea2bac5dc899280db01b40aacac9134501b60358983006200cc3ad899f0eca1d9c4cb869b0c922bac48a872f0b62261c07b853903fa1d142ba806d132501ae035898682733bfc0fb8c1c82670b8c38a406b80d604864cd803100661bcc075c8f515d6191a035c02b134601ac018802d006603dc075854b1f8a162c1fe8121132e1a6c32488b910b23b8c12f4121915e03da075c02b134601ac4c585b501d609044898ce317f2265a075c02b1346262c2da802f0066148a035c0eb133600c4019864d0ca6265c035898b1e7e2144584864680d703ac4cd864d132e00c4019823107861a6c32488b910c601ac4bf85e7130d01ae28b806a81d71bc426e898680cb23ec511404f9386013c4eb80f701d6152c032883f135503ae02789d7138603dc09089bf00ca26ac4e380eb1f2622a442a865f1edd048602789d700ca26ac2d9804f02da275a059c8ef11da2df45a48c4f0e25029e29b841111d5028e2ce84fa80ef0b2c03b40a18d162d8a03bc33b18b1013e03b89bf009e271c07580a6809f02cc4d7804f0142028c09089a702661be447b8bbf025e032c06b8aef137504ce03b8132824301dc4df80651356049c4db89cb009e108c090412783b20c942ab865710a6011c6c88f65020e251c03a818d031e11ac00b84db133a06b203bc06513560c9405989af009e0284051807713b6049c37b89b311ee2fbc0138bbf01f206d203bc04f00ee1bda093c04f06322d9203bc0770bd501e600d8b6480ef23d403c807713a502ce093804f134e028c0508065016626aa075c5b50bd502ce60880cb178902960fc870a809f013c4e986f30bd623d403cc8d902a9013e02789db00ef1d7c682404f80ee26bc18989a7009e271c186813913be02cc2da80a5137e26ec013857913660dbc03c40b3809e3902053c0a3014e0582052c5b10b6a362203cc0a3014e199438a4077827201944d5830d009e01dc03c89db138e02942bc8ba11375029602780a5138d01e61658ac107221d7c59583ed075e3a2203bc9df009e271c03289ab05960c3403c89db0e160e44075875f165607d45e38bab0d56136403b407980ca26ac07080790de60e7447a875910ae3dba052ccc11de101e605180a70de623d447688f710ae2d24456822517d218041fe89bf0af22e5c4dd40778de21ee4375404f861a0294053817d134e0c4c4d7804f00ee01e44e9407b8ce22c8a03ccd790d9501de027806513561da44e689df0de6014e3b482cb11da2d24398839d174e01463288bfa809f01944d586950312277c03d807900ee014c027805101662f2a0c4c755076203cc1b1417d80ca26ac0ec817d13a61bcc47a88d917ca1a540c489df0eaa0ec467a836283131a644e7417d861a1bc403289ab0596)) (q (ReplayFast.packedGroup 6 0x26c542831114120c4c09389ee859b16c42eb8a890e5e1ccc1ce87ff1cbd0b062a682cc804b026c542831313de0c340128027026728dc00d80bf91de0be2012ca5d0876026c5428c15061a026c542831114120c4c4f78a6d08e62a0c4a28b5716fa006c63e87a9022604cc51b81b5074a29fc37988f511da23645758b49004a35dc1608a890d3602fc0938ddd19e1175614a8648804b07641b4870f07ce00943aa82b11c0a2a22099c133194111ce04d8a850ffe0e9401c8a3688772974386848d01362a145368c0b01362a14482871505c63064650400f95121d44007427581363014542426d88e61a1a0f9c2751161078604d8a851b1a251413681df0fda07cc0f08c9884b7026c60640af91da2f7c47a88d9015e027c697864481e71afc0158a37075610ec3aa82e91c261cf42ea85d7054e096c079827a89b313640158a7d0bd3122c54344d9952a122c559408d8dee23b40568b6d011905ae2d889a11c6a05aa1dfc3ad07d104865da86530241038e071850e85fb22a44828913198e17e4388871505fa11d426c43998aa20e62007cae119d2005c2f183be8003003c00085e88ec72f5436242ed8626035c65d82ed05e20b4412f837503411d7652e8583128a1a023adc3151cb91d5e0ec832106f60e941f387690d411d16477805f14411c7e3a882c50da60d8a382cc210ffe158a381c089101d1b0627385491efe175c61286290592074c4bc801683ef193c208854909ce1a8c22b81f700911a8e2a48df11dc5196e5c587228ca723dc45688ed16922da2326c31d09ca137c5d58ba68c6f3aac1ff463185963b5a307c7690ca20b2c3078cac8c3728346ac8a0e8c0707dc77f41b78afa06da0e8ca2701ae27d20a5c1d1020e052a2f4c76d080d179e48b88ad197229242f58a1a8b970dcc1ac457f9ed2026a29fcb9904523782292c4d100c221ba1efc09b153a03dc2ac853f0a4a0f7c092871f155515662f387828a7f14fc472454381ee026a29fc78d0a72149475a8f8f0eb914961948bf111c9100e608813685472abc5518aa915361a5c45e40378546100c395803713410a8e15183df1342122619a80911eee0bec1c6863715a50cf600a86311b410a8e04d82a3067a19545f88967009619ac2d8884319a6104c0ae8074854700ac02183bd06520e94615820f054605941b3447d90060912230c0d101b2186a201c07f07bf00ac04d426584ca02d21edc9ef146e0c4c63643d5834a156a1ccc4110b9d0e5e32e84e308ad0d060ff8f9686571edc1154149808e0cac262814882df042c24b8a6d01f20f5454286f311da2f7c0b7851e85f3026c706427f8d46196a139cefb09be13943b18016846315f42bf808c83fb380c191409b81361d3c3ad87650ece01fc5438a8314fa07f452e848d046209cc19e8d57144209fc2198dcf1aa227bc53689a118aa17ac3978b57114e1b0213fc1fd01361d9413f427381361d3c3b281fd04e609fe5258a5d0ece29f4541875b150e2b9453f4231813608c413f82f9066a32fc32a834100960f7a17cc09b0ece29f43a7807f05f216ec2dc81fd14ba08c419a827f197e292c3b28a83099e0ef43ad848d150e251450488f3067e0f6c1148245120a241c484885d1a4223644568601072e22340e181a10392333c4f7439791b2133c33d8403080a11f47108460867f371466e8e0285f307f404d876714fa08c419a827f197e292c3ad848d0eca2a0c3a7807f1bce29fa13fc09b0eb61d9c0fe848d150e1d3c03f8765134209fc1398c7f06d22094639427f81361d3c3b38a7d0eca2d02118c3bd01361d6c3b381fd091a297453e8a870e9e01fc5108ced0912241447f8889122234841188a6d1342125c62a8971053202b41e28ea502e108c60fe8a5d01361d9c53e876515061d6c5438231107e150c5748a7e8463026c3a7875683fb026c3b38a7d0eca1d6c3a781fd150e2d0453f8a4b00fe2a043a2827e8417238429240e984be1a0204dca7f0416292c04d823114fa2a040928b2d01d22a0c5438d290ce229744e4853914d909fe5408a7d150620943388c8a8417026c3298cd881372bf453f807f170e282437889450d7e0be4525809b1b6e27bc1058335110e2dc453e8a6d1342108c3d984a110a1082e13f820a85f3211c139427f8de20ca415c86030135082e35f807f170e1bc453e827f150e2cb458e853f0ca62d0204dca7f14962a145c382f90136082c59d42f980fe0cfc71387050e06125c53685590c9a268467f8a82813728845258a85170e282403f89ef18660c3c01f809b14da108c092832915061a6c17c8c2b17de07fc07c8e2f0c910be6592807e81372a145c3809b077a010c03f8b7b0c9a2c9204dca8501362a1c092853f165909fe04d8b2481d308c413f83b119de2cb456788cd0bc6149c15585e881372a141d280e8812f026c04b85ca831f063c1cc82f886474024115417982f2301a11ccb6311f906c613f83230e161d6c0d88239072d1dc6426822a8edb0184424474591ae234c6598b4915e9114e0878136886310442298457095a10c2341c1df11961a0a2d4c2890a3504e632b85a902711d0e32b8f3b014e04e65c581388dd3131409b46d98122143a275c4eb0a2519864b3833d17e2012c1ef8b86823703bc190853b02350bd617a8ee688db198431f445d83f2195c77f43898c9e3bfa002c00502f7) (ReplayFast.packedGroup 6 0x26c54280bf15060e7454480fd96a229fa05fc3c7053e0f4c1ce802f144202fc2d885d715120e9451b80fd150e006c78240fd8c6e040205fc2cb14120f441e683d301362a140178a210c52189c2fb8a871b8223bc00d80a9874a28da029c079146d00be0548a830ed200bc4e68a88805f02a454187690bd2020404d8a850dea23bc4768b7d169200bc165805301fa05cc53f839d10e22a02017c09b150a17a404086f511ee2efc4768bdf169223d45758857172223bc5be8b5701522a0c32685ef141202fc0178a5d13de012453f817914da125c069853118fa0784525864f025a046460d83fd08a23f445404119819604646658b531c9e105c4a3840f02c104b618e81af04521f5c0e6812d01f204da0f0c03f084600640d7c6b11c561cc20bcc31d08a505ce165833107c9014e198805281fb0da4727871309ca19bc77d40a994fe17a40b98a8901362a1404085ef128a1bd45a8869b11de23b45e68b7d169206a418e8179146e0e7c07e811714ba2e8405440fd8102026c54286f511da2d2447a8aeb0b7a03f20bcc5e906f6355c6658757017e05d607a8e8c82e717a454086710eaa026c5428081063a0ec414e8ab507c905be5f58dbc8237128c27e40fd8102026c5428b510d360e741d0872f060613f40ff8584805f026c5428081017e1bdc4768b4911ea2bac0178497137a042c3ac81ff17e60e7454487330b6214cc20b864714fd00be04d8a85010202fc52e86f711de2d5c0b7811b02de03f4479809b150a020405f8a5d0dee23b45ef8b4911de2df418e870d128a15d424681d9005e1d5c0418a89146e29b429883c5022e2a0c3b4864d1fe21c241f3416f81362a1404080bf14ba1bdc4778b5701fa292c0f38a0911e623b45ef8b4911ea2e445be82d9128a0da41bd83d50e2628dc38a8a7d0aea160c0178083151229b429883c5022e2a0c0f0864d1fe20a342d8808d044a1cbc80186790f2503f604d8a85010202fc37b88ef16fa05cc07e888302dd05ce24b8ba90a8a10b455d416f81362a1404080bf14ba1bdc4778b5701fa046e15f850081fb026c5428081017e297437b88ed17be2d244778b7d0e1a25142ba848d005e1d5c7298033151228dc5368a830a620f1408b40bf863a020404d8a85131a02a405f89ef1db6224c08d82f506d2154420986ef18b502fe18e898d05ea026c5428081015229f450480fd149600fc0b781eb05ce07fc4ee817315121bdc47a8b91130a0a244768b49022a0c744a28467017e316c2ba84130a26032c39f40bf85620b641b48267017e0de40da8493125e09120b9c6f711ee2efc0b9870682df00fc04d8a8501021bdc47b8bbf11da2d244778b7d063a0bdc17d836901961c5437d812f01f217cc5f98a8916ea1cca07ec09b150a020437b88ef16fa024466583691c9e1c542068c80817f0c745d583e310ea06bc09840a9863a263450480a90f6a332c17b80cb05ea07ac4f785ef0102026c542894508ce02fc2a480fd149600fc65a88f511ee2e445df8985025605cc0978267033207340fa87da817f16740f589ef063a026c542873f176e292a054c31d14120da41c68e4f06f637c42338a37015227bc05f80cb01fa14342068a4b08ce03f42f784f90102026c5428945196a00fc47788f716fa2efc09781c301462a0c3f48c5b02ea0d1207ec5ef09f2020404d8a850a6a15245368a4b196a00fc47b8bbf025e04ac07e829318b502fe4f784671be217bc27c831d0102026c542894505f607ac36c8549149632d401f88ef11ea23dc5be8b91177e26143898c5b04d205e41a240a9871a37c472781d901de15343c48515081a23ca040c09b150a0c3401280bf010229740548a09062a27bc2a6889281530094186809b150a1bcc4778b7d02de1c4c1b480a882df05bc54182c18ce22a020b7c025017e020452e809b150a05bc4f78315174228220b7c1d90a9a028c70e41438ea22732040c025061a026c5428081062a28240fc82f703160da454186f3161e23ba040c0bf004a27bc0a1816f010223cc041416f93de009421d8a3705b20c3404d8a85128a05bc10882c1062e062c2c08583103e1bcc54181b511de2df43f4416f89f2125c5368143149602fc0ec8025087628dc4a2802f05f22a2447788ed16ae2df45a48bdf0a62079c63e83c5022e2a0c3b4864d1c6608a411281a111a20dc438a87130aea1d7431385b120061acc3974143804a02fc21d8a3709f20c344a281271ca600bc536849705f22a2447788ed16ae2df45a48bdf0a620f140a18a83022f380c11481168287076427c803302de15d47ac814280a71a54029443b817e00946ab809b150a282418a875713dd0f561b4843a817f026c54280bf14120c544f78a7d004a0f541b48e4f0876297417c80ef082623bc5be8c810e2910ee2bc876e87ab009404d8a85017e282418a89ef061a051a160c1f9203e0bda05fc02503f2026c54280bf0e1a123480f897a817f2e840124027916a402a012c30d01362a145108311062628244f78025017e288401381498aa20522013ca7f14fa026c5428a4b0de623bc476801b169228dc0138a6d05822a0c21d8a8913422fa44be8d3b05320f5221dc3a50ea62fbc68c8e608583009c536809b08e62a1205fc02501362a1418989ef062228241608a6d017e006c51b83a50ffe29fc541843b08e7292c55f8a808877))))) (q (q (q (ReplayFast.packedGroup 6 0xc7407e800f00a623d4575864315aa1a54541818b0e9a347a0b9c0fd001e29f453682f911da2d2412a8a7e82c315f433b8c56820319e41b88d8c80631d4c01888290bc500c63a98ad1006103f653f80fd03fe0404541831d001e058417c88f515d632143218a890d2a1d4c68f881b0bc5058604d8a8502161d645f9839d205a2a22080cad515d609d207ec9dd1512348c1ce82f911da2d24540887114fd03ce683839d1a46288417c88ef11ea2f4446c80fd15d603ca07ec09b150a27bc0078a7d1a0e0e746918a210626329c2dd88cf128a08441928c2b146e0f6c70182291016099436386cb0cea0c62079c00f14fa329c2dd88cf1a0e28246d1855b0d5229fa042c08506862a040078a7d01362a141678517128a23bc47a88ed11ee2f443cf8aeb169222b44978a89076233bc53f8e9f0b62307c34b89ef07b620ec0e383f71e722ecc214884b10ba06d41258c7081431d24599407d91ea2bac5d6406d8a6a1682020c229008213ca017c6570c05009637186110dc9003e04d8a85004a1a5403685b101422a2403e800f0ec22a1c0408bcc801f003c050802500da12f401785530d7500be017809b150a0284544806d0b62009434a8beb05423f041f5402f81362a140508a89004a01b42d88695005e28840ec89ef06262f32050c06d001e2a0c012809b150a00bc51085ef0e561d5439c85d705422a0405086f911de2df407e83e90c121c94543801b01e503f61b48d7709b10286012806d0bae0a8439c8755005e288404d8a85061a0c4c07e83ea80db01b480d8a8880db003c0508a8715060b0403640a181421d84390876101420ffc1c987228143026c54286f30cde01b454380a103ae2e2a050c66f00da2a1c3b0800f1506009434a88f511da23645a487630ec2003c54183ff07062a041ce8d0680db003c54180250d2a00bc510808101362a1462b86f511de23d44768b7d11b22d243d4871306ee0282007c025001e1b440808a8700da15d40b0816d90d62c320b0c0250b62058454486b70bad0586012800f02022a1c040869501362f3454241018da21b4c3b4868b178e2d8c2d281d707d2189c03ec2ad037e12f400b406d8102003c337809b18ae2a12007c00f0aea04045258c2109ce1da40178a2100fa23bc5ab806d02da05846f8406d81362a140178a210202292c6108a090622139c012869517da155c5d285b100d905b652e809b150a139c4f7804918663114282849707fa14f4327845680fb026c542802f144204045258c211b822822007c09b150a00bc51081011496308450483110dea29fc0808a4b09ce1da43158173150e30845048025005e2884477801b146e003c0d786c100fa31bc0e9816c835f27bc0178a21186606ba007c09b150a00bc510810114963084504831109ce1da401286950a7a003c5e78620835f026c5428a5d11ee2efc4768bdf11ea2bac4778bd1005e288418880250d2a251453684970f1e32c448f85810b0603ec0f782ec82e7026c542802f144204045258c2114120c44273876902e61ca43158369070227bc5c08a3714ba0b3c58a821482e7040452584e70ed20ffc0b0c2c919f5040608085e880a30b2c028410194fe020404d8a850dea0204012869501362a140178a210bde23bc47a88ed00362bac5a48a3716ce190c3208a6d0842003c5e68731035202fe14a84fc804b2a042458a87004a014a04ac4e70c9e1b82012c10114fe009404a8a83017e183c504848b150e1da40178a2111de23d4476801b15d62d2451b812d15121d041b18f7f0c260e12096c6a916c221c46ac81198352156a080c09b150a122c5438025012a2a0c3b480bf161a075c1f4871f15121b6c33780810dea315c47685751692189c2d88dbe817f122c5438095150600bc51080bf09ca31dc09940bf86d202fc337848b150e020404d8d8d150903f60ec89ee817f0da404a8a8309162a1c0408769004a026c54286e10dce0b2c1ee82c514120d8c54486f518b623d4476857515d62d245ef86270b622fac536809b150a1ccc4a2864f149629fc31d8d3b15f61dcc21184f5034a067c3234095812a17a2054c9530899028604d8a850102251439787311b261b3c050409581362a1404086bf005e28844a28a810ce202540298e5f11de23d44768b7d0f3e23645a487a91aee33ac6838ca706ee19a41488d93014306d41fd8644812b009454487550e79014e040825a804b026c542802f1442014c186802506220c4c5438a0913de1d841d68bab03b202845418095015212fc26b8b6304720fb433782b10bc902563b0859f0b4a0ffc2d18393012902a604d8a8503b2189c60782cc81431d8416584df1df602843184053805e288404d8a8501fa2a1c05f80a91506137c32c8052815303f405440bf81fa02fc54180a984b62a1c0178745015102fe04d8a8501fa2a1c05f802f1df619bc08c40fd817e040407e8a830d0a3bea07ec3b115120e7404d80fd150904061d88a89073a2eac04d8a8509be03f454140bf81362a140178a2107a60a7c1e380bf025a0eac1da8a37002e137c541810100be2a1a096ca8901362a1405f812d15060e7407e412d853e00bc510809b150a0b2c26f86df0db6282400b8c0107522a1c0268a3682331bd44778b7d074a239a080c725135a1c8a05fc5e9017e2a0c0178a2101362a1408083ab146e017e02f8b648203) (q (ReplayFast.packedGroup 6 0x545514277802a2aa213ac0150ed509a600a8aae84cf005452a4265802a159212dc01514ed08ce00a8562836300542b34137802a299a092c0151455048e00a89f881ef005454d40df91220eb424240c9853205c2061c4e108a1024e06f80c880ff005424a40378aa210c2015c301001d0056007801501ee29c40928a990186150c4438a8b046600ac7b4807f07be3dd454b40158186024c13285430186099c0928233002a15fc0618543110e06c401b83df024600fc09b41b1806e024c0618543066a1bc40b989d90e9e2dc45364037812600dc4ec800e806f030c2a180910466048c00a803f0846030c2a188870a2e049401b81b1094e25542508851087e0ff419a904b0a2638d454141b18186150c443812519e6145c11980370329024e0618543110e0cd45bb8037055201fc09280931226374a049c2330126049441287c88127030c2a1888701260f7c19a8b77006e0aa403f80150466048c01f8125026f04dc1de8a75128229bc34d84cf0e5e0cfc4898915122e215446c88ad0986201c20c4123824a08cc0f0807f1622030c2a18887024627c425380f713d9048e2a18339018500560618543002a0ce42a180c30362278a07bc54304ce030a00ac1e10466030c2a1888704b6282c0928a11099e24b408a807f002a1a6c39781231226245448b8cb311b222b432180f70d963e7c1ef82890831096e06185430363195433040158b62030c2a18887066a04dc01b853916ee005419b8a0881ef030c2a188870362024a061c137077a003c01580f7018623a422180428187003c015807f01ee09a412d80c284d3156407b40c3801e00ac0618f6907be01fc09b83bd144600dc21b89111ba5030e0078f6907be00ac03f8233086604dc1de85ef04d2030c6e98ef3086e2442061c00f01ee08cc219853904ea030c31784b084eb003c3c680f684d3003c2f780f7026e16c401b80150f19096e29c8137077a1cac596883f112908ce2a1834d03c208cc524807f04b6099e29c83350f8a2dda132c5b1067a003a12dc2b90466292450d832916ee04dc58283bc846708cc1a682b9149908ce1a6857f03c204941198137077a01fc00e8a1b0912003a119ca4f07be04dc1de88e914a608cc5d0807f14361a6c00d8911191d094e2ca800e844716e4091420788fa094a0f9c1e102e5078e2cb800e83c300ac007416582ca003a09bc3290a86003c0f0813701863e3c0f185070d85078e007854302ca144c2c98cda83c30e9419681df801e059443341c7934a29ba0d9c01f00420bc20c2c3bd148105ce03f8ab082671a7426340fd990a03ce10381e3002231c2050c5af098a0c84201409b885a005a009c0130fa9021626681a081030b4c142400f801e29fa029c8ef11da2df45a4818d0e5d003e04083a500a62a1c050809b150a003c53e808501020d0c0798a830de623d44768aeb16922a0434b864301fa2a246538df512fa16ec0df40fd87021d2439e82e90bc60a9c3928ae30a1103ce0298a87010a0204007875f070214240c28b36814302841d280808143003c0298a870102028407989a114da021452e809b150a003c53e8a89150209542d6891301f22ed462f830481e71d7c1c083ab07ea1cf445881b30da6359a050ca6d00a62a1c040800f14fa026c54286f311da2d24540825515121d241d588c705d102160298a8701022e0454180a115121a6c540808505f200a447a88ed15d62d2456a81ff01e502861c0874907562cdc391827718390216544800f01362a144d08cd4810302040298a87026602842ba808514962a0404d8a85001e29f452e86f311ee22b447a8aeb11b21cac07e8a21146e0b3c6f6849709da00c454184cf0d2e307c56a8cb91b6618042108289033a1714104889e810b04cc0408a371502026c542800f14fa297437988f515d623644778bd111da014c54380a10e9203f451082cf128a37b424b84ef00622a0c34b8ad503fe05cc50483111bfa088472b850b010a0684339843c82e7026c54286f311ea2bac60f84170d2e2364477879f00a62a1c07e8a21059e251410881730e46196c337816912ea1b1433486c708d2093c125851a82e7195c07e8a2101362a141b48b631236103c2438db513dd04ce07e8a21146e0b3c04d8a85001e29f4544813315021a943798ded19ee23b45a48d5910e624bc4be87710a3104ce07e8133146d020651b8053150e03f40b98081149604ce0998a8082e71d242d380a08267026c542800f14fa1bcc4768b4911ea2bac477879f1512010c5b986a5190a32444388873125e08441e1832303c6107442e8c70810328dc0298a8701362a1407e800f01023cec0508a89134233545c08a828103307409c83930d222324021405381fa288409980811512003c53e805311da2d244be88f515d60d0c0b985bb150221c464281bf852a156a0b9c08100a623b45a48a891ab22a02040c081150600c43a9800f106e07cc174408182e6084404041af899a12a2040c09b150a03f45108081001e1bd447a8aeb11b223bc5be8a7d128a2a0456a869702c23eec3d48d830b5105ce04d8a8501fa2884040800f0dea23d446c88ef0f3e2df41a18a7d128a28240b9820104062a0434b81610ce20a1c3348d8303be088a0b9c09b150a020437a8adb11e903f65408173151203f45438ac10e92123a07ec173151227740ff8a7f0762) (ReplayFast.packedGroup 6 0x13c40c282a1053e16ec2dc819f031a156c1ae418d826e13c414f82a10b7213bc2dd819f01de0e940c68247052224cc1af826906d215e43a3418d8b6206345dc88b30f3e19b422c8165065506362d88ade82fb376441e883b0b7616e448988b310e21aa42ad40ef84b60c847fb4013852602dc00681370e56010c18e80f70026244c6ac84530641004e22982e8801b0a4c0778269087a00340c280f704d2004c0c58125003624446ac8871064200861ce8f3680271cac021801182fa1232006c0ef04d210f405b82a1052603dc00a800d04b60c84008818d0919004612a89110f3e2df44898cb30cee19e4338829f024a360c7a08dd90d021fbc42d854b0022321464e820501e5004627a8255122e22b44898cb312220a7c5b380210402099c3e78bb90732093421384d30245003607b82690cee19e428b800d00260aa2006c0f7068613e414f818b024a00340588165040e244c48880111079081e39788710b620e741fa836107be31da008c6770cf22df43cf8d830d0207d440084f707f20fdc4b1400d824a19dc33c84f9053e22cc5be883b1b06081c340800d00221f7a009c51704d20ae457587e309f20a7c103800d0022004a103caeb122a1cbc2dd897d10e222cc3cf8343072a081c1fc866c85730ae4642439586860a7c4598aeb16fa1e7c48a872f10e225f42d885bb040e19b4638845910c20cf4030818d1b060492103c291040d004e27b80130fc2217c10082211c8622cc2dd85b90f3e2eec12240ef8cde03bc015c38100550ae60ff83a5031f043c18540ef81ee094c0c2872b05420a4c33784690ebe1c9c13b839116c60e541e580430826144c0778123088e383c1338ecb04b503be08a80cf819e02aa064c3db08e902de14980b701de0ae40c282e104d204dc0f08173054215e41678125064e0b5c08a86ed0aba063c44488a7125e1c5c0648759073a21c407b40c98dda096c19080c90a3d0b860c282cf024a051e1938391028d0ae641680b6831f1bb448989111a422df42ae85010e2a0b8409240ef831e02dc15c8185059e0c9c09287b501de13aa15cc1e102e6063c05b8115054219bc7f4812505a20b4c15c80290886244c488824116fa123c3d58268891f096c1508293053e360c1cc868104ce2bec12f418f816e0f7c24381851c3a0b3c092418d87be078c03a81fb01223d3a05bc6ed0526063c134843d031a0c7405b857502fa04dc0f0817301ee062c2ae845312220c846ac417d863a26341ef82f4816f09a4247831d01ee062c1548049091a114c05b80e985ea393c072c0e5199502de09b8123053e096c190829d016e099c32780d589c624fa05bc6ed0f5a05f4211820101aa02dc07485e0891b0c74246448f863a0a842bc8137091b2634244c2f508260b7e0488512831b0a4c09282cf030a07841d28173031a0594007836707ea116412385b101ee00545a68d58844f116419e418d831e0494167818503c205cc1d28269087a048c37682a105260a7c2ba8489026e228c43d888116ae34845a48b91114e241438b808b0e2a08d40c6836905b60b7c34087311d1a08a445a82950516402c11382a8891304941678185090f0f7c242c16519b503a620080e8831f19bc23e8185059e049418e83910e4e063c1ea82f488fb059404e43a7874a0d7c1d38c6907c911d61ea807488e71274648435d996e32120a7c35d0cda053c22c832a88db093c128830088d31c8c39083d516c5118e187812288c30a7c235844d103e06842bd831b1cad06e619e81b9001d115e71f8d9f1fba0fd2223c551176d110e150829304b6095407b443f887e29d21b1c75106c510fe539867114f110f6149867104ed10ee214884b109e0a6c34f822487131a9c59f41f7873207dc3518689071110de32b863e88331ad468f440d85b20c4c1a6801b13f5100e167855e87ff1bcc4778b570932242c27e43fb8d8e11d436542bb876a047215acbeb023906ae15a81aa816b02d415d41678b6a059a140c3a5050100163388004801f15c400743f58ada003a0aec15d001d0f7e2c9800e87b7166c007415982b2003a0b1c163001d0f562cc800e87a7177400743cd8b9a003a1dec5c9001d0ed62e3800e8757164400743a98b1e003a1c9c58d001d09862c5800e8463176400741b388c6003a03dc6710bde1afc3868697099e1b1446a879f03c205dc32f88d316921cbc2dd897d11ae215458f866900f60984118814481bb06cc06e4387920609a2140c3270d4109ee140818483b70dc42e5406b80d609a200fc01f08c1000e00181da83df1d5413d4021804207ba1c2c6f30309008e011854687070eb46a04131863a04c2109c65d04250de60398b8e869b3f840c2434597fe0a7a19fc52905510cf62b5800e867315bc00743378a660cd65e0800e865715cc00740ff8de6108c4768bdf192e03fc35786b106550cc65668b66865b14cc2568447085d040e0858102820b2aac4a1826881270414049430386060c741928042802b00546e54329802a1c12190c0150cc90c6600a8790862f005423642a3802a0a8a0bbc01502ed0c0600a85f4834700540d14181802a060217dc01510810be600a87f085e300542d542ed802a0e1a174c0151cc90b9e00a8ff0859b00547b542c1802a3cf215fc0151e990ae600a8d488553005450942a1802a2a4214fc01512b10a7600a85608527))) (q (q (ReplayFast.packedGroup 6 0x48c01f84f901ee1da4149819101ae0c3c1038185074a0fa40e18619025e19fc3e0420785520c3c06b8267007e09a400d836f0f7a0fe20c8c1251906332c30c88e2817303dc2ba825b06ce06441e386950dae2d9c4598b5701720e940c2801b07260eac17a812481731da405c83e502460c7410343c78ed21024185c39306150d9e3b484e509be18745d583e905920c2e1d58074832303dc12d842309da1da437586e105960b1434a8b671172218c29080f9041e06445d5830a834700343b4866f09ce193c04a86eb058a068c0f086bc834719bc0c8c3ab07a505fe327876909ce1bac1628c2117da012404a81430a7a1152018c025001a1da4337817f034600c4273864f0a7a1bac1ee86288063064411c82a9028605cc00a8ac704d20da413388f30106048c01f836706fa0e340c28125003600c418787bd12220e8466b873486cf06441b34239823a0c943288c2100a20856025866b00e9068e10a817f004a00343b4866f028608e40d1811d064a0b2c1aecc2100960b0c5de4239875a0f1c5de41a3842a05fc00687690cde068c37086e309be0b141eb8add002d068e337800d02fe0fdc16c82a9028605cc00a821506d21da430a83d9058a0aac05c86eb17f60d7409184e70472061406b830f04d20b3c175801b102200c44888b3503463d821ecc17f004a003433780171c02058c1ec421582fe0da4012800d0cde194432782a911e6099c041812302c600fc0c283d917560fdc16780d7061e085440c8bbf07f330d4095819900630aa41678215102e230c575829301ee099c1b184f109de00c41c486a902e600540c743f78ed204943268d23072a083a1ecc76909be21ac31383c907b20f741828efb198a12dc19c436381ae0c3c201417f89f20094006866f020e137c0bf866f001a0094083841902e6096c0c880f7002a0d8c1e9c7691b2a0b241b3c39300e90d8e276864f04ce2d9c459839318ee393c0c28da90249041e12d836309da041a1b1c025001a1da409b836306ce1934727859d0826189c0e9851307733be41fa4367826e0d8c0c2800d04b607840b9812506ce167c1844367824a04dc1b181850cde003412d81e102e60d9c11c830886cf255c75c4363804a00343b48c7706fa167460b81628613005407b800d04d207dc12cc01b04ce22cc5b3410789f20094006866f020e04943268e4f072605fe3b4862705ce0f7467d4107804a0034083818518ee05fc1c9816282ff13943b481d90726189a083c2d904b60da45d58025001a1da43378343059e36c443d881104b20c2409181d9064e2dbc4ad82c9002e0e6c083817f03810c2658382150ca20aa212cc4f906d21da45b184e50b46189c31081d90652048c10a82a8804b00343b4866f08d207840068269004a193c07b865104b20aa41da8173002a099c00683ad058a02e4091803f052616c43b4866f04b62d9c69986ff1a2a22cc09b84bf01f209841ca81630612061418e801b0249096600681bd879a0ef400b4025801a1da4149866f01ee06f45d582590d2a1a940128173058a0d8a12cc66f001a1da40de8bab04d203dc1e68017058a02e437584e70c9a1814133812502c6061400d88b316ce0ed412d41bd89be12f437040cd8ed21ca4134818505260a7c12c839d07622eac0b984df10d6189c17a81c307a204946ca801b0ca2193c3de88b3122203dc3218c910552099c39a822104060c3c01f8c2919ae03340de425984b20ce423282738ed2137c25b886b205d09663b4825903a6056481042598ed2005c26f886b00ea1024821833c82c700343b4866f074a058c1528e8d06be056c12c80750592095c1398017097a0d5625b833c84b30e940b1835f054a1da427282a7002e0ef40d9833c82c707841d2876918ee139412c836702c60d5449583b506ba0cf41ca81b3002d0d562728769060a0c2c1eb83d9072a0d5431340518ed201421cac2c505561b9a1aecc7709ca0e943b48c2b06160f6427d85270c4d0d5627286e720021af212ccc7709ca0df43b48259054f0b1415386e686030e4c1d587a706010cae07a8b5c86031da46ca86eb0cb2406215cc4df077a189a152c163079a0fd2126c4e719f5081e62a8124840b16c41fa41e98ec211a2079c251040207a2077c5d10bfa385a006c00d03e502de3288bbd0dc60ab4153835e802705941b0400d816e00340098293026e03dc07780f3031b0e9479b40f3830a02dc00680130526005409b82a101e609a421e8579031604941668d4b06de241c27884ef18e61d1c46185bb0b72053e1cf818e81e704dc07b866f01de145c10882a1053e11a43af82770cea19cc07984f109de06346ac89131222245c40a8cb3104e1e7c45680a5024a1184128866d029e0e841cf8473031d053e0a7835504620f4c19a836917561ab4081894b0e4d063e112830110c21e120c6c5b10b7616e40c688711222209c3cf846d029d06362dc85bb053e0e741cf83c306b208a4112830110ba202c4278251056e31c4460879f102a32cc46a8db308522ee40ff81dd1a4632bc09240f3907a20ec6ec88c111ae244c45985bb0b7221c470183c304520894044885d0882202c42787f5056e03cc6d98bb908520fbc3d1417d82ca0a941dc833509360cac216879a8027004c0c282a9052603dc00a800d026e02dc15083a501de05f40c68e4303fe063a0c6c13709de) (ReplayFast.packedGroup 6 0x424448809a86c7151455d42838d360a0c3974361862627d2158c32507020e9404e88b502b60f8c257807505620f545f3435593d60c4c50e43298b76156a18fc4cf02310c4674e833e83071d840c14309943a13b450f43079e5619a2136c00d184e0a4a01ac577006905f6087816502fa02f419a83b71d4105f6136871d02f90a6e5468d5915150a0e2dd85b90e62031414a82cf0ab509f65cd894084db2cdc6b383db1715097634a80950c59060e1d483b50305007651d801d144908f65328a29123627da11dce31076e0ad211cc3b50c1908de0cf8642845f242c292421b874213f2103c1a9037d08161da852a81a704dc12d84ed01a507a61fd81e8840313b439883c5037d07a629286ca81a7034c091408185a202020e5c15b0396144c28680ed04c9073e16b829a8387070c28741cb801e38fc1fa41c38372115c28640a383b2153405140a78a6e3b8c20881890cae1d0c02d80a70aea00941348b0d1dfe00bc7c780750a5a138c1cb85b1046e1bf437286950e6e33240b941838e421c94141833d07ea2bdc0c141c1873a37d20d1c23b047a19740254109839e04220c8c577039614120b5c0870b81058e46c8b490231057e0b386f2821304242a2825c82670df41bf85a0823316ec2dc872d0d963e7c64d87030169031634d86f319ee37b466a88f509de13b427884a30b762bac21d402b85b2016c0628143023204e402186f711da2d240af802b02ee374c0998ed5000a1e92015c66f02c600ac78b41639ba600ac7d5415f954e29cc5468f791b0104e6130874a82672a643388a9c8233016c06281430092104427c81330bde152424586f511ea236408c8139153e253454c8a0d153a3de46c682870c8a09b462b413982861bd44768b4911ea2bac46c81390c82105c22784bf0d8a2ab4508801d025904660a186f511da2d245538aa114e62a5c6e98df5003a16f436a8118826704cc5538a73151a3de47c3413382861bdc4768b4902662a7c0acca991da637ba099c143027204ca0a1c2d906220cfa09cc6a50d9904ce37a88f7177e3c2447a8aeb11b20b640218139152a285c5568a7b13fa04cc11086430f1e1b1c35480030436155209cc8ed169223bc3cf8d591bea19a433381a90522127c2ad40c580b6104414f8293001a03dc13b812304b60aa40b98697061e04e4062848b05420c840bd82551c863fd448982010406086c3df8cb30f1e000c2aa40c5818a144a09cc05b055203dc00682930196039c24580c50e95039e13b869702e6096c09182a1064205ec12a8e431fea244c100820304361efc659812b0f1e000a048c06519a9011e023831313fa27cc4fb8f8913e1016e02d813913c2039c7c78b8b0e421c9c1e580aa80b7050c01b809103c2016c3a589e102ee3bdc7bc8f8f02b2057c149800d01ee096c15082551a22003a0afc1770dee23b45a482051ba50566186800f07ea0c1425a8baa80b7050c0f080c500b609840a1809103c2031401b841102b21bdc0178162818b15d40b9826102bd016e186816b00b63e3c06281430cae10c42ba8091006e0c1c106822f1dfe19bc0318d8706ca30540bfcb7d081a1c44516416b8aea02440f08143006e10442a4817702be056401786f302c705dc4768b4902d6374a0acc57502ee057c13a866f0d26018c13e81590dee0c34579415f852609dc13483211add05660bb88ef11da2df45a487111daa374a048c41108ba0244289815f0d25017e550805f1479011e12d831313d900de32b8047006d050e3a18411133215d40c48091018a14dc2978417085a3e3c29685b102861fe43a18189012214dc20885cf0a5e105c4cc8575018a10b47c7852d0b62050c0ac873b0c8222cc5be88851e4105661348a9d145a27ec30b8313168d050e7bc872f122624446598b7d13aa31cc79083690cb20d82006c025001a10f4134866f03d103360fc831f1e5102f60b283f481731f241334031879a0bea012c031026e00341308031026e009400687690cde0d2c0918163017202f41d68bab07920f4426f8efb0d2a12dc4c880cc817b00343b4866f08d200343b48031026e009463780bd0a6a14ac310810789be10ba05ec0bd001a02e40e98031026e00943b4834b02c6061412d8107002e0784162817307ca0c2418e8124820f096c05e800d006204dc01287690696058c0c2841902e60c240928091199502f6337800d017200c409b80250ed20f7405e86211df614d41aa8106817b003405c8769006204dc0128c6f09be187c083842f0a5502e60188137004a00343b4834b02c619bc313862509be14d40f08173002a041c3b4862709be2eac272834b02460fa416280cc80630094006876909f200c405c80bd0c4e139426f8bab07d20f9c16482c5064e01d400b82fb022205640e040bd806219bc006876901721ca427c802503ae07640918163030a050c1d883ad17560f441e78bbd09be3bec328864f0c4212dc1198207024a0bdc05e82f48287050c092831d19963e3c182414383b2048c0eb81c30ed21ca413484f900360dbc3de81430c4206441548c3504ce05fc12d84ed06c5064611c83288287076409181d703861da427384e504ce01d461a82c91f9e0aa205cc00d075209a40188025001a1da433781a304ce02e40a1819106ce1bac5de861d077d06460b9819106cf0b2418541918ca20aa413388f30106)) (q (ReplayFast.packedGroup 6 0x452b41c1800229e20d5c0010735068e0008a1483230004521417d9ab2390c48885871fd5041e13087690a6a05f41da862118de041a0c7cbdf16920f1481540fd80022a745b0822b0fe608944308aa51c9203f20c1c57500650606212808082fb14d41024019803205a44f2416f83ae003a0b4c769064e07642a6895b0572052c00b40878e6206a404382950c92108c2e0415b810e326c0f44027804e3a320a9c9f1005228e20a3c57905ba0b6c5ed8fc6827b1da40ec895b0569046e16780290309015e16580570ed20c9404e81a3041a05bc62640d986ee160c06c87d082130ddc2c180d908b5040e6488c8510e20a5423d40f18216224415a40e78b7e304c0d28d3a81c70ddc7918c5a81bb160420287f681930c4c37988ef17a22d5c5bc81e7188a3e546f6840105a20b4c040825f03760dd406e8d8c80071bcc27688ed17be182c21188f515d63e542008297000502962ba82b8812f1bdc4768bdf16920f140464085876a14b2007c37f01090006245809700020a4c00680a501c605cc38581fb1582032c18e8391001e0aa413b80c908a61c9c07b83210d1e390c0a98ff50432039a052c1e10002003c23e82c0801f025c00081f3000202940928825001e096c078813709da122c190847d1bae0612078c00f0002096c149805b04ce03c400080f681e3000413b8da51bb6122c15040e380020c6205fc361144d02760e983af07d5003e00780978ebe11a43468bc7019230b2042c65907d1003e052818303c200040b9882505260034150812504ee03dc0078137010a026c0148267030a0b8404b408580020a4c192821102e6209400682a104ee0a7c1b28185059e337c4898911122a205441e879f11b219a4128824f049611343f3880b03e20adc65780850d91025e1118c8b11ae23544698e69107a1e7c5a484f11c0624bc0c7400f800203dc1928173104a0a4c00682a104ee016c1338c8b11a612e45a48b8904c900060f0848b001e2ab454a80970722027453580bf142e1bcc47788f516ae23645758ac10e160c7406581fb0192114c3938a7b023e2a9c3668b8b153e307c1f78abf050e064411081690002008a05fc0a5012d02760788097801e122c04b847d1e2d025e0078a2f0916027437988ef11ea23b45ab8bd111b22bac04b847d148a02fc04d85db1b6102fe007848b145e2ab454a8a9f013a29ac37988ef16ae2f4447a88d915d611f42258a4512c227f418980d71976246c55386cd1cae2af40c8826b15aa06840ee844c812f29ac54f8211152a2ab44b08a59099e2a9c36682bf02fa3e7c3658ad51ca2291414480970a360774657409d864a094c02d82bf02fa12e40e18a4504ca149c06f8334812f133c6d98e5117ba3e7c405851b089a3bf2007c00f028e003c2458097013a2a847bc8c0f0e621cbc1ce87a50206042c0848a98812f303c24580e308fa10cc04b80bf001e3de439785b10b6a3a2c52d8ed31e66250406240e3812e122c071804308fa28c450086f3099e23d446c8dc5147a329c68388cf0651038e05f848b012e08447bc847d0e5e1cc407186f311ea236408c84cf072d004e1d2801281c71bcc47a88d904f229844af8cd502321cc204bcc0f0916003c05f8a8d1a0e0e7423e8f250de623bc47a883b15d6025c2ef405d8e2e17e42fd853f00ba0cba05fc00f0916094c6e38327097202fc3d284c8817f003c1298dc7064e12e424580bf01c6010c7da8a0114323eac34c8fcc81c7094c007848b0422016c05f81c30a763de437988f511da23645758b49038e37d4397831f138902fe12987ab01c62e2c29d81ca812f0d0474f400f8916003c5478097014a0c740c080f108a62a645818ee91bb22a8204bc00f012e027623e8fb6812f003c04b8a6509162a3c4fb8a2918a223b45a488ef0f3e2f441898955064a06045508f79047a32ec398872f04d61e942dc817d147e31b41a3846f06b1025e00789f7145231444768b4904e20992007c48b038202740528ac10e160c7407a81fb0192114c00783f5096a04f404b8bab1d6d027624581c1017e010c04e843308fa3ed450c8a390d320a0a04ec48b038202fc18886f711ee2efc78488ed169223d442b88d9008602747da8f55143228e44f38a0114621a6465388cf186a133c2dd81c903561b2a04ec381013a0d8c0ad88e1171610543178316817f122c0e082111ef202fc219836502360ac44988a1d144a28643798cd511ea23b406285bb0b722bac5a482d503fa190a158c283059e0ac41c2831318a2246c5a588ef11da0dac1b6834717a21e7c5a48b31119e0d64062846f152d0e1649480c513e50c8e189866285630b3c4f5835514c231445a58abd19aa23d41d0839f0b6a16e457582090c863b3c1914283926a28cc51d838511ea23b45758b490506190a08dc9f11446297c5458f2514720c4c66a8b5119320e841cf811b19ed02fe7bc82110916070437980bf11ea23b446c8b49056237d46f78119099e09e41cbc939143628c452782cf01890d961928381074a027445a86ad095e35820e0c0f103820c447bc8bcf04cb094c1fa8ef70a2618cc1b241c188fa303c245805b03820c9412981c31e6a099205fca8d13e2288c5268a8b06261be45a88abf179a23d40d48aeb1f2e0e2405f4365867a1c9c23f8b6286c70e9449941098de623d419a8aeb1fa214ca04dc10b06c6) (ReplayFast.packedGroup 6 0x7dc37a88ef0036034452240b983ee23cc3b480b904c20a9400b82c502de05a41d28769161a05842728413054e04d4289416198ee01d412b87008173098426f83bd10d60cf458681b304e502de05c8026801f0b2c028876918ee02dc58681d70572003a068c8ef11ea006c5758a3b146228d40338b668167225c03380b281730b2c328805104c207dc19280b903b2075c10a40b98ed20ae45d583ea8153298c0b38a72804f02e40138043015205cc09b82a1041a15e406880f68153009c05c86bf01522a7c53581c7152a25841448a2f142e1bdc5bc88ef11ea315c62d8b5717222bac137871b154e058441d86a90d0206d422683b3101a1112054c027008602a437a88f511da2bac5a483808153009c02186f711ea23b45758b490152072c0a7c97d06d902a605c80270086053c37b88ed169223d457586bf136a063c0548a2513fe04b451340a991de2df40b38b570ffa2f4435f8d8303a229c454b8a0d00521a044f980d70152228a0e8c8ef16fa360c2bc871504de23b45a488f7115a1c5c0b38b570ffa23d457581d109fe14140cb8029085604b453941d191da2d2447a8aeb08f2081c2f8419791da2d2447a8aeb01ae074409689e2831f1bdc4778b7d0af21c544da826f11da2d2447b88ad0e2e194c5ab87fd11ea2bac5c8804314022f2450c812d1b0617c423c85c30a0a035c172893b065d053e5308053940a1bd447a88ed15d62d240968a62804f02e40138173026e0a84106857901ee014c1a180d18526009400a8635123a241c47f88c3169219a44be8d5905220ca2029c2a1041a15e407b8125030a0b34167836f0036241448387d11222230c068892f12fa0a4c00a88711cd2053a013c0b900a629ac0e38a95051228bc0cb86f7148a23bc5ab8b7d0e2a0da438d883b004e176a077c1f1003628ca029c0b900a60d0c08680ef0dee23bc47a88ed16ae2df45758b4917be09f40c78a8b1446072453785df046a2db42988aff151a064c41d8201037639fc040418f8172014c08680ef0dee23dc45688ed169223d45758343031215e40b3871714e2081c53940ef88be014c05c810d01de2a3457f89490392288c14d873103521bdc47788f716fa2efc11a8471032607d43ed81cd068600a4442815315da342a077c6f711da2d2407781cb031e093a077c8ef16fa15e438a8369004f0e94014802680a7014c077417d946606440b38a3481df288c0e480791471014e05c8053126228740fe8a251432289c37b8579136a23bc4768bb505fa040433b8b7d169216e444d835910e1014e108805300f2072c1b586f680a709c40c88935147628f437b865311ea23b40298aeb169216e410340b981de04940be8043030a03dc1508173045a096c149801504aa244c10580b8845b05940c2417d81ee0a840b9829f041a08b41a1836304b60c841498025002a09544888b7d03260d04400817c86c7063411643419b0606dc1b1422d81ee0a84106818500362444116825b05ff0954149422d830a083400d891101ee0696149818f804221c2077c0ef06821bdc47788f516fa2bac0c78a9f038e2a544b08a2f14f6285c78b8d83154e0584354820b14b2108c1c4864703fe0694114868103420dd46c641a5884616dc6848d3b13fa03e4179418f86821bdc4768b49031203bc02183410dee23b45a488f515d60dfc1c086f711da1afc45082ff0dee23b447a8aeb070e23bc5be8d8311ee22b44768bdf169223d45c8894d1da6293c5388a97141a0a64705819300a606840da818f00d206942a5880d0bfe148c0f6843504590e1e5a48385025a25445288a730846039c2da84a101fd0e165078255140d0e065458a8d025a282a1bfc0ef00860d0437b837f0417193c20883a504160e2a1bfc8ed16923eac033872e868303bc1a081651e2d0d06077804306810db6103824e86cb1bd447a88ed15d62d240964341865a05961d28487021e02f40b287771ab60cd2196ca0114761bd447a8aeb11da2d24118c12d147906260e58279046103be0778a2f1446062417fca1f043e36020c4c0ef144a28bc51181fd1262063450c86f311de23b45be8b49113625f44978873048a289c08081610369033e20881490a6e0624067852f085a2eaa077c341038e072c07782790dee23b45a482319ab2093a077c341038e07241658651064a06340c8836508223cdc077804b1756129412182310c7a0bfc299832d1a6d0d960e5821106ca07cc628836b91de23d4476879f15d62d24497887301f90d9629d85ce86c7064c0d0402f961a00bc1ef807486830c941a08361874a22640ef40cf8a2223ac0674347874a131405543418dea23bc47a88ed00362bac5a48a3b147229144be8a3d040f21c46ac8207190905fe47f871882830e940148e8d06be22d40a083e8800300040bf43198002103218bc001087d041600081048547000415142f980022d120bbc00102ed01ae000806a85c3000430342d58002249a15bc001070d0ad60008af08563000417c429780023d7a144c0010d710a1e00089d0850700042b4427b800209ea13cc0011da909d60008e4880ff000403f427180023ec2135c0011f1909a60008f8a84cb0004797425380022572127c001154908f60008274841b000413441fd800228b20f9c00113f507c60008a6883bb000455541cb80022a720e4c0011525071e0008ab28387)))) (q (q (ReplayFast.packedGroup 6 0x3c1868067062219440598a2f144a02dc01d804b03620b0c19a860c8077003c188818d0126043c01d8336816f003c18882cb0ca20c34067804b04861bcc0ff88f515d6321451340b3801e019c188818d00d2003a049c42d17563cda034c3191829019e007810b005200ec033803f1aa9019e0078029021600ec01f814280bb006c48888a7163601a402e403f8596194408583350a663cdc5d584bb095a1b94586815d012500ee44880df02862862007c1e1001d009e0778a1c804b1bd462b8c5b11ea23b41b98aeb169221cc20d40198b0219dc38c400f8032019c09b80f702e6049401d80270526009400a800f055200fc12d84ed016e099c2118b671a2e22cc45c85b10f3e218c3348521048e03e43c580b306fa31dc119830b09ca0f8205bc137055200fc12d8293004a10cc273864f012e048c0248083116602dc7e88450816f103c242408389da2d5c3cf883b172a315433382d105a611dc1f88022807f00941498137076a02dc04182670246035c01f80b90f7a22cc0958c8501f207fc3bb40b981ae2d5c5e8879f0cd2199c1238459067a15d41d5830b0a022c3471e86ed197902365be879f0e22199c2ba822680cf00ec00c802700ce28bc5358a9f0bde2a9c0078a17011a29ec2ed86f911de23d447688f716ae20ec5758bdf177e0b4416986a9164202e452c90030276069c67c40b98bb629ec0e38a6b0bde10cc04b89fd1862035c5ca8581126e008c09d800a811b2a9c4b08a6b0bde1afc05b808314b227f437b80d7007e23bc47a88f717a2215c5758bbf12a61aa41c48c35025606642798245045610742358081107501ae5128343144e003c09689fe80cf019c01d8a250686009c513800f06ca27fa001c1e50005019e01d83430032009c2f7800f00ce25340e58a97141a29840358a7109da2db437b88ef11ea23b447b88f916ae2df43cf8b9116922f7c2988bbf046a064c1e281b5034202343ec87c709b607340ab8731052202e45278c35051a27cc0f680b301f2085c060825e817310cc04b89f3172a2c04336406b8396298454b894d0bde02dc0418a4f13e61bd447788ed11ee2de45be8b49177e11c40c980b880cf009c01d800f0032019c035834300a61bd447788f511da2bac5a48bdf09d204b45288a7309da108c305853103ca03e4059800313e902ce3b481d9064e0bcc4ad820e80d7006401d8343004e003c02980670866025c05981f303820a5c0d1827501ae01ac37c88ef11ea2d5c5e8883b15d609a44a982d30f1e11dc01140b3804e00ec007809700920064033864f09ce10cc1a180530ed22d945ab8bd10f3e1bdc47a88ed11ee065c5758b4917be2efc0598953025a29cc4fa84ed16da32845ca857507fa247c22880fb082e008c3dd878f0b6205b412e40b38dee23b45a480530c363fe4503842b141e16fc2de87310a06156c58082910cd9025e3b48bed03b200cc1de83cd06160de400b406780760d0c00c80270bde0ed405b80670106003c04b824f03e6068c0e18c51007e23d447b8aeb177e32446358322812f1bdc47788f511da23dc5be8bd115d62d245df82351e12065c04b82eb06ea02cc0968a5113ea037405ccc35036a1f645bf40b3941e2d8410340978dee23dc5df8f0911da2d2447a8aeb0dda2c4c2ba833d0f3614cc07c8097025a294437d89f4812f1bb450180c913c5003e0288651001e31dc1d58b0d0601020e1da876903b216242a0862509ca137c1858c770cb20922033c343021a014a01dc03b038e05cc5178079148900ee00c80270076083414f812501ee04dc0c282cf00362224459891100ce099c041825b09da108c20f81090526009400a8bb9060e1f94147824b10f6153c0f381b4810704dc1da8125041a047409180d7004a0bb2033c20d06de0b3c05b825b004a13b41748403120a035c38c8183024500ee00c80270076019c05c85ef0d7e1bdc47788f511da2d5c5be882710ae2bac5a48bdf010624c450e8a251432287c1848a1b18fa21cc5b6842316320f1467c8209048a089404b81e50f9a21bc1b880bb09aa363421c82630802073c1ad408381a21bda033c03b0032009c03381fd052e3bac0c8406796ca2d5c5be8067126228745128a19143e0c2437b8c7d11da2d245ef83c510e602340808a2680cf006c3b486f711da2d2403380b30e6201441658c21064a0e74141403b8a2e009c2f780b70076289450c8a1b043e33dc379842111da2d24083403b804e02dc00c803b04a6072c0f881c3032209d416786f911de23d447688f717a236a45758b49177e13bc278864316e607fc09a88f30346067c04183a103e61cd40ce8c34826b02dc3b483b50ca20b2c09a81d90a820cec31283bb061504d602581f3197a08fa083cbcd0e6221cc10d403b804e02dc01d86f5016723bc47a88ed00362bac5a48a3b0462280201dc0270ed20b2c01d866f161a075c05986f680770b2c32880270ed232b45de82ad05561ffc025803a816f1da41da8bd3016e0eac58640b78ed20ed45e983670499006601381f7020e02dc00c8185041a04940b980f704ce096c00d8423116632441494019804e041c0fb8019038e02e60e582f90df223d45758c91049d02de130800f01710066013810704c207dc2f786bf016e23cc37a88f511da215c5a480b9026a28bc5128a19143e286c4ff8873116e108c0738018826b) (q (ReplayFast.packedGroup 6 0x634011400f83c2003c000801903fa050c0bb82e104ca2f3401482788033078400c402f947e01345084019801e000402181770032050c5128a29143200a40484019800205dc0078043022a0064511894919e62a2c547815314162f3437a8b5114de16fc47788f511da16f42ad8b7d11b22e445758b491b8a080c71587a90f1e192421a84cb01c6056a00cc00102ee0064014802f00ca289466a8a28805f000401486f711de2df46c188ed16920454007802f0f52056437b88ed169223dc45688f515d6236434d8cd51b0206bc2dd8941140e3964199402f80021bdc4768b4900471e946e94019800205dc0078fb717921a6c5a88d81073a3804796400f83c200040bb802f001e288c5128a29012200045148931005216cc50c400f805e00040bb821100460d0c014800f129233cc5378a8b151e1bcc66a88ef11ea23b400c85bf0b7a2df446c8b49086600dc3d48daf021a156c5bc815a801f00bc0118029001e00040bb8211007600fe3798f79003100ee2198037021a1bcc0a3800102ce29d44a080c514e100be0008177042200bc0e1809b04f20412017c1cb000207740e481770de60ad415b810511ea058c4764023800205dc08a8023007600dc017403b8de623bc00d803f147500be05986f28047042c44880010de623bc19a801b1c2e09ea007c00102ee3de400780290dee23b45a481891ba63b4c3d28005151a3604539400f8422000400781cb0322077437a8b5111de23d4476839f07421e7c5758b4901f900664768b491b5e23d446c872f1da61e94787831f00fa29ba009c4230ba9003e1088001001e1bd447788f511da006c46c8b49147e28e451d8a3116a20c7c66a400f8292026c05986f6800f3a74231812480030784007830d00260004092800702460c3c15482cb0ed20144328835d0ed22c3414181d71756036c1f64007800e000412d800f061a004c00c802311e600bc09b84ed01ee099c2118173024a0834149800d002a32441a8803391660b6c480402f8ed207644ad854d0146052c0a6801701da137c2248b0d205d008e00980070002096c092820d03ee00cc09b857509da008c0c2836f001a36c40bf4023812e004a000c013000e003c186802f145e289450f803b06220b2c3b480510ca202fc31c8023000221c41ce83eb07ca0a0c0eb81ab184225a2000c00f061a0c44165876900a2008c489891119662d9c50d8c210cde2c34141800103ae02945d5403b822a00bc51781fd000e287c5128931002617bc00786bf00320cfc01d8309143a1bcc58c88ef11ea23b45ab8b7d104e215c5758b4917be31f403583c5143221cc1228055009616c45f68a1b0846079c30584f3036a05c405d821d06e20b5c4c08356809700bc1a98a2e80771da408a81f7143600ec2d88261069500be0098007001e0c4c0a1801913e627f40078313028600644f6876905960c3402880bf0d4a008c18c88b312222d9c43889e9073a0a0c6104023874a013a00cc76905961ffc31881d91756194406d4013800e004c09280f702e6083400c8b7d0f3e006c0c28293001a0054389866906d21b7200cc25b054205cc48882fe8027001c007830d0026289450f801906220b2c32880230096286c12184230de607fc0754023801e0c340038013144a0064517831100460d84007831100ae078c017405793c23bdc013c1b907ea3e3c25a8bab0155008e50f8a2303fa057c1aa4019943e288c47d8a2f022a006401d8a1a803328bc5118399143e07f40af8a1c8027001c0078313003227b44f889fd13e616d4009803b13d1004e2da800f02860c4c49481f30ca202fc12a8913122220541208b7d0632360c0c981b703ea06ec3d88023002613b41aa40138dda13e4208838b03d63dcc17783690025008e6ec81810a39006600781430626001c04e80190046050c1898057074a043401a802704f207040e581c3049e0a5c731403594de2a2c5268aff0661009e01384c114e1009e60a857916ae2df43cf802704fa1c5412382e3194214042828a7314921e042778405068219b411188be8033003c00383130286027400c8023838e2a5453582d50bb6051c41e87e5120a21ec38a82e30a0100660078007028601dc0ff84330626027400c8279038207240e581f1031209d412782971226245c6ec8d21196622b432582d105ba0b4c01a84250046140a00cc00f0286084c03b800703fe10cc189809d00320e940ef402796fa35a438a4019801e0c4c00386bf00322a2c5388a611da628ec13581471be60a6402e4019801e0c4c35f80271166244405b894914de28e454685df14be2c641b788711b6223fc11a819300320d6205bc97d016e21cc497822b109a02e42da82551fca017205cca7314b62ee46ac85191a9502de51a82551479009e013801b14723eac51e8ee1028e3762059c8ef003605f451c409d868e0e6402b81c700cf00e4522405780ae0344379405784f207040e5803b038500fe51a8fab146200ee07380fe800f001c01f8125001e0c343b4813d02460c3c01d82a8807f003c18680070ed204f4188803b8596027432880510076012c161866b17d6005c03a84df075621aa01dc4e70a7a308404980570c7a0552003c03b02e603dc003800f024a048c18782a9031a0d34106801b12220692003c03b024a05cc0148067030a00fc0034067821600a406f81848077) (ReplayFast.packedGroup 6 0x7cc18986f505c22f3400788f515d6072c00e802e801f000c007800103c20992007c1e10006004c0f980230382003c00081dd03fa0c4c37a88ed1692071c1e0802f838e0d0c4768b4911ea2bac1b681ca80470634007c1e1000607f400981f3062600040ee81cb0dea23bc5e8819118da084447b8bbf11da2d2447a8aeb10ae236400785ef05c2071c5e6873110e606a401181c1078200bc11481c3101621a402d802d03e20ffc26840238e6206a42d882110bde008c0e1803904521f5c4058b7f005a0714320403984a62e6404f84a3071210e47cf84790d05008e29e80930a55004e0f080230686000400181dd03fa004c0a186f511da2d2447a8aeb0396071c01481c107820db2011c0010006004c00781ef04c9007625182868027000c00e80030026070400081dd0396003c00cc127005e070a009c0f1001d000e009873b0026003c0118a2502860c4c4f980f114e2000c0008127149e1bcc47788f511da2df446c8b49129a3de454b8def1bea3eec7288d770b7e326c255401380260062017c07d0de500b67cf80b50d95004e01183130286003c00081e1002600b44fe823b024e0afa016c02300260c4c0a18003001e001401686f30d3623b40288b6a805b00a44fa401383c2019c0118003001e1a6c016802f19aa16fc2de86f3028623bc47a88ed00360c645758b49024e1cc451880130ab500be01c8a34805b003c1da811d00d1008e011802e803300640014023805a1cec011804b14e20d0c00180011ef21bd447a88ed11b22d245e683c10e6216fc2ad828b1f762a5a016c1e1008a25840258a7b00a6285c00186f511de2df43d488ed17be23d457588d916ae015453585db046a044c0d080610376212402b82210f1e0204142801f1cee047c71284070e1e400c30581a70059011602980030dea012c011800f16a21a6c00288f515d623bc5be83430bde013c02e8045068a2502022c8ed16921a6c39781a911ea2bac4778b7d008a08d40718a5b05a622dc3c78236808b23b45a4869b0e5e06a44778b7d0f5223d457588d9008a011c0da8a5b0cf622dc36a855a808b1a6c39781a9106601141d182951f36056a02ec7a9140a24b4503823502261e3c02e405383c2003c00180230096014c4b08a7b0dea23bc5be87a911ea2bac5ab805514d6044c02b878f18fa01760dd80811931015e0f08af880ab0784007800104c21d2c15f40538dea2d44028c8ed16921a6c39781a9000a08444778b7d0f5223d457588d916ae0d0c2f7804f021a09f4023880d1066227402280b5074616f40438c7d03d1013e130874b14e601f4528404b8046000c007804b005227cc0f08a9f129a17bc0208a6118a2035c47788ed11ee2df45a48bbf031a08d40238a0d0fb22dfc61a8129149e03e429e80848097003c0018023031a1bd44778b7d0f521e7c5e8802903c200041da80410096258450b89fd14d6035c089823512a606842268c430aea0cf422c81d512ea2a9a025c6f511ee2efc4778b7d0052145c1a185ef0d362d445e6804500963c24023404b8686014a023c7a9022608d40da4045835220cc44e816b0745008e011802f8006289400cc1e1003228ba011c02300f228ea011c1e10006000437a88ef00362914002805e8007000454c8a290006050c37a88ed169223d4575802f068628440f080231559010629a8238801715340ec81330501000e0008a291532000c18989f70de623bc47a88ed00362bac5a48a3f03c200a45568a75116e011a001c211000228a454c800f0bde1bdc47788f511da23dc5ab8b7d00362bac5a48bdf177e28fc02089f70096043406b823503c22ab40c68a751dd2315445b8b6d172a15d400580450846000a022c407008a212409787dd16fd002e00585b1017901361d28f348097000448780010dee23d4575804b14ea000454c800f04c21d2c7618c911541012e0008a290dee23bc00d818d147d0106000890f009604540008a290dee23bc00d8a3f11da2d2447a8aeb10ae084454c800f0bde00a40938a751dd2294c45b8ec301ce2d5402080f90d622fd47dc404b800228a437b88ef003623b45a488f515d62a6402d8a3f0052132453a85bd008f081c550403b8b7e0e84399401d83c2071a007c1e1003a000400781cb0de623b45a488f515d607240bb8043029d00760f0800f000207740e58177056e33541ce8f3704f1003e0f0800102ee003c5128a2900330014513400f800205dc00780190622010c023801d0dee23bc47a88ed11ee2df446c8b9115d62d245df87a91b5e3c2401d8cf31516282c4f88a6f179a16f43c785bf0996156c071804a8077003c18880010dee23b45a4803b02b1007600c8047000205dc00e8a8b000a2a32025cc9b052a1d6c0ad401d8032011c00783110086000411e8177007600740a0836918b615e40b28a6080770c4437a869b16a223d45e68aeb0b7616e401d4047801e0c44021800102ee2a6450886f511ea23b45758b49004704b45504019800205dc0078019008e0c4c4fb89f313e224a40c685b30699006600081770032008c03c86f711ea23b45758b491b5e012c6798a8b14de2f342de85bf0075012e00086f711da2d246d7807902b21bdc4768b49119e23d4575869b19aa16ec01dc88b0ab5008e00081770032008c03c818d1475008e0108b508033003c00089f718a201e44768a3f1692))) (q (q (ReplayFast.packedGroup 6 0xb9a00dc00114d60c744b082d50dea316c62b88ef11ea23b41b4837306e22d5c66582f715ce032c0f5850508f20fcc0d085f101e6142a002c001000a0e3c07240058002006c0168025000a00d417a846700561bd447788f511da2d5c5be88d915d6011c026cb491ef23dec0638dd31bea1fa400783590a62012e18b809e80570e4c01a84e11ef200ac3378483179e000419c81ad01ea2ad4665402b89c2103c1c980350092117c00080b11ef2374c6fa85b1074206b437b88ef11ea2d5c5be8aeb008e00ac66583690e260c5c2de804b1532284455082210205012e6bb811714c5012600081f9086d0016000802d0dee23b45a488ef16ae009411e801b00520bd401b80471ba63b4c3d280050b662a3201bc0370001011e13e893c80830114020402580021bd44768b49005a00943b4864d006a011458682f500820e4c17385b1077a0f343978bab002e1a541628395054e0aba022c0010ed20c7403881d707562e9c15c8baa808300040c580210092193c3268769161a0bd412680950726103c16280c3092212cc35e403580020c744c6826109110096000802d0022062c02286f511ee2efc00d80211e12010401a81670af202a40128a70808b193c010829d00920354021c0e90001010652d8a5f0902360201cc98d05ea00de20983df05bd00ce1b881a10be2076c26d8730805f000418e802905ea01cc6918e0106920444047887503f221da016c6f511da2d2400e8022805703d41fa402980020c74037838f030e31fc82a402380020c746fa839d12ed00860508000803f05e4000401d80020c740c5845280230044000401b9476006c51f80051479006e000818b0659004e2d882e6801f160c205400b800214f46708204801314d4130850f076a174c1dc400783fe0e74181400385b200060f0800301ee0024005800104ee0494106800f000e0aa4009825b005e04dc276801b04ce108c21e82931b4a00cc63c401b8006003c09280090016001c1548013005e04dc000827702e600b401b40138006002c007800705520c340268020801f000400180f7001209dc10681d9001e099c009825b00360b041408369087a0a4c7b887128037000c07b800f04ce004c12d8423000209dc08a81730d3600240058125053e0834108802f063604dc40f882309da011c58c8cff120a23fc2df8cb3169233c404440138002002400180f10039003e00481d9000600042ab812705520b04140836918ee0024270800301ee000413b81730d36002c10683930c4610f414985b11a9e0864721400983c2000c07b82a1000209dc0b9869b001e04dc004825b0642004c647400980060a84106800f026e15e4000827702e61a6c092801f00460614133801b06de00242678de711aa244408c87468047000c150820d001e04dc2bc800104ee05cc34d8125003e0614160836f01260ac42d8849a803f002c0018029000e0634154400f8002000c13b81730542003c12d84a704ce000c0928001073200aa007c001000609dc0b9869b054204941068165030a0b0400d8009014e235448882670e5e0c7c398400b83c2000c092800104ee05cc0058137004600b412d84ed01ee1a6c106800f04ce108c02c8cff0b7e10f41498da5103a22cc2ad879f052219a2007c003024a000413b8173001604dc011802d04b603dc34d800f08660a4c01b801f05520f043978731040e16fc2ad8cb30566235c136403780060a4c000820d087a10cc09b825b09da09dc07b869b0bde049414f81270246020c58c888911aa244406987310ab6326c14886c9054619a41bb837511823484117401f8002000c13b80f7055204940b9800b026e008c016818504b61a6c007829f041a244c4888d21102a32cc5be82210f1e1ea411a8113003e06ec4228081080e0bac5ca836902460764140402d84b60a7c10682cf0036244401d83c1022e0ba44824023800603dc0108173001e0d0c000800304ee1a6c10683b5087a0a4c0bd808d11662444103400b800605cc000827701ee1a6c0078125041a008c12d802d005e002c21e82930056099c5b38195116616c4046400b8002002a017c00304b600040b9827701ee1a6c106805b04ce09840ca85b1067a116409f8292805b05cc000827701ee1a6c092820d0582061402d8258804701040074021800600040b9827701ee1a6c092820d0582061400d891100421cc2009c25b041a15e4000817304ee049400984330bcd003e00182a1000205cc13b8125053e083407b869b001e0aa4011825b191e244c488891519662df446c82210f1e360c3d481af034206ec2a580811079008e0008003001e0b0402180f7024a008c091802d026e035c150820d0af209dc0b9869b047a00bc0a083690fa100be2bc86ed114621ec5ab8b491612229c4be87310c86022c0df402d8002000c00781650581008e0008003001e007601482c0801f000c0b9800104ee03dc34d82a1024a0834007825b0642129c6478267002604dc01b802a802715e42f5400f80060a84092820d001e04dc2bc80130246035c00e818d0309007616788648027000c150820d001e04dc2bc821102e6000413b80f70d36049414f81150236036404d8267099e379c0a285bb0cf619f42f681b50c02203445588a511b22d24016400f800608340008277054203dc053826700f60a4a001c1e10006071c00081fd0026) (ReplayFast.packedGroup 5 0x3044000402d9dce0002011ccab0001006e6ab800080330c74000401786f60002007c38d000100260fd8000800f07e4000400583c2008400c8023000a002401a8033000e006c00b802d0de623bc47a88ed16ae2df446c8b49008e1fa400781131bea374c1ac83c1009500d6502831513d500ce00289e7062a2802011c6f3000a0024010802d000e23b45a48022806313841c98dd30b6206b2012c00105ea01bc355401b93ee0c545084019800200141868038801300040048007000a0c340fc801b004a00c40e581c703ba070415b8019073a023c05540318002009400d8c1118fe393c018840f0092120c03181b88063119c00386f311de23d44768b5716fa23645758047057e01341784025803600ac004c00702ee08440128009007d006e5d080008013000463f8e4f182207e400d8025000e08f40bb8005061a0e0c00480991df200c40d886f3005e023c476839d0a5a2d245af403180120f7c0d9833506710096000801b000e05dc002830d18fe2e840fc83691c9e023c207830500920e743378df512222df438982b70395006e15e8000802f068c18a81f2800f00040038005004207cc18a818b0345001e000801b003a0094002830d0c9a0114018802d002e1bcc4768b49006a001c58682f51df60e4c34a8b8305cd005e0208024800f000401880450ed20b1416481bd061601d417d800707ba005c0d988df067100c6000864d0ed207644ad81bd0c4e0e4c1858e4f059200f2016ca17062a27f2012c005061a006c0128a17062a1ba44fe4025803600b435f800500221bcc47788ed16fa2d24019802502fa02a40db8031062a0e1450640338036001418686e8806323bc5ab804711da2d245be889b125e00cc2da85b91f2200c2019c8ed169204843978579090100c638880330e2900b600d8005061a114a012ca0b062a27c200dc18b000100260008e4d0261001e3b481d3006100160f08005038e06440e5800705c2077400886f516a223d4476839f15d62d2401181c1052e02b42a7878f10ba093c37a88ef0f3e2af41a78c70800f000400281910022001c0e5864d0082011400e81c305ea070414b8024800f01fc47a88ed15d62d240e381cb04ea093c39880071909001600d800502ee0024016804f08660afa027c005003600245358177155a291437a88ef16fa003c4b087e9005a29ec2ed88f511b22d5c2f781d50d9a1b14057822e805b000418e84530057000418e82bb076a002c0fc8c1107060334773808f01ea20e41c9879b067100260bb813900120afa00dc001000a062c50b86bf148a2a7c008801b003a0104326804514f6176c52c82f5004b1bdc1c988ed1a4e)) (q (ReplayFast.packedGroup 4 0x137445940018002003c010802a8007000c09c8019002a001c00b8009065600e2003c005001a008c01a8011000604e40b98013052603dc003817b055204dc005825b09da17bc219869b030a054413f8df5008600ec11284dd08ce21bc46a819a802b001400680230022000c00380f7052604e409b800b04b613b40b9869b007e00940c281510061001e09c801b000e0124019802d01ea0e4c0134013801a008c002843c800700440068005004600d411e82a101ee05cc34d8029007a00dc09b85790026096c19082b100060da46908f590071004e002800d00460a8409b8579005e0e7421e891c802300340028276801b07840028011002605cc00a8293001a001400b8051009a0a8200ac005002a05ca009c005002203dc1498173002a00340c2804f0542001400e825b026e13b407b80450082011c01e82670726004c6f14051800a008c09b85790c6a2474483839d1186012c1af404f800a00d401181370af218d448e890711fe230c5a4866912fa09441a783c308d633f2026c0170ed200641d3404b848e19a201ac005053d008e106800580220012010c535006a01b2004c0730012008a002c005002e00840ba8038800331fc000404981c20002001c00305f9011e3268000807f1d5c000403d85ea000201ccccb000100d616380008067) (ReplayFast.packedGroup 2 0xf08023001a00440028293087a000c13380f702e61a6c000825b1b4a001c45981850f3e005c025878a8003007c0028011004603dc0018267052601ec150817300360614003800104b5001e00680050046004401a843d052605ec2118da5103a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h105 h113 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z4034,Z902,Z902⟩,Z1695,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z294 7),Z3712,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1102 70),(R (R Z4135 u45 45) u117 117),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1940 70),(R Z2776 u50 50)⟩,⟨⟨(R Z500 u27 27),Z3874,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u91 (R Z1369 u89 89) 91),(R (R Z2140 u44 44) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1511 96),Z2346,Z3333⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3585,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,(R Z4054 u45 45),Z963,Z963⟩,Z1752,Z2482⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3756,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),(R Z4158 u117 117),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1974 7),Z2814⟩,⟨⟨Z535,Z3899,Z535,Z535⟩,(R u91 Z1404 91),(R (R Z2194 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3976,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1550,Z2368,Z3385⟩⟩,⟨⟨⟨Z162,Z3632,Z162,Z162⟩,⟨Z1001,Z4087,Z1001,Z1001⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨Z391,Z3805,Z391,Z391⟩,(R u96 Z1194 96),Z2014,Z2862⟩,⟨⟨Z573,Z3919,Z573,Z573⟩,Z1421,Z2256,(R Z3261 u125 125)⟩,⟨⟨Z735,Z3996,Z735,Z735⟩,(R u91 Z1578 91),(R Z2404 u45 45),Z3436⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1065 6),(R Z4117 u115 115),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1878 u5 5) u45 45),(R Z2698 u115 115)⟩,⟨⟨Z450,Z3835,Z450,Z450⟩,Z1275,Z2048,Z2906⟩,⟨⟨Z619,Z3937,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),Z2272,(R u96 Z3306 96)⟩,⟨⟨(R u1 Z800 1),Z4014,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1629 96),Z2424,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z922 u27 27),(R Z4039 u45 45),(R Z922 u27 27),(R Z922 u27 27)⟩,(R Z1717 u50 50),Z2465⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3718,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),(R Z4139 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1947 70),(R u114 Z2792 114)⟩,⟨⟨Z507,Z3878,Z507,Z507⟩,(R (R u91 Z1373 91) u123 123),Z2156,(R Z3103 u123 123)⟩,⟨⟨(R u70 Z673 70),(R Z3962 u45 45),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,(R Z2354 u45 45),Z3341⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3593,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z4059,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1768,Z2486⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3760,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1979,Z2819⟩,⟨⟨(R Z550 u44 44),Z3903,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u96 (R u91 Z1408 91) 96),Z2205,(R Z3210 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3980,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1563 96),Z2374,Z3410⟩⟩,⟨⟨⟨Z188,Z3641,Z188,Z188⟩,⟨Z1009,Z4103,Z1009,Z1009⟩,Z1833,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3813,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u96 Z1204 96),Z2022,(R Z2883 u64 64)⟩,⟨⟨Z577,Z3923,Z577,Z577⟩,Z1431,Z2260,(R u96 Z3294 96)⟩,⟨⟨Z752,Z4000,Z752,Z752⟩,(R u96 Z1616 96),Z2410,Z3443⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3689,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),Z4121,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1909 6),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z457,Z3841,Z457,Z457⟩,(R Z1291 u58 58),Z2059,Z2910⟩,⟨⟨Z633,Z3942,Z633,Z633⟩,Z1481,Z2306,(R u96 Z3310 96)⟩,⟨⟨(R Z814 u49 49),Z4020,(R Z814 u49 49),(R Z814 u49 49)⟩,(R u96 Z1637 96),Z2432,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4044,Z951,Z951⟩,(R u114 Z1733 114),Z2469⟩,⟨⟨(R u71 Z308 71),Z3724,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1952,(R u114 Z2797 114)⟩,⟨⟨(R u91 Z519 91),Z3882,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1390,(R (R Z2167 u105 105) u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z3968 u115 115),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1520 96),Z2359,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3606,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z981,Z4078,Z981,Z981⟩,(R (R Z1798 u97 97) u115 115),(R u114 (R u113 Z2571 113) 114)⟩,⟨⟨Z368,Z3784,Z368,Z368⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,(R u71 Z1994 71),Z2824⟩,⟨⟨Z554,Z3907,Z554,Z554⟩,(R u96 Z1412 96),(R Z2221 u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3984,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 (R u91 Z1567 91) 96),Z2382,Z3417⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3652,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1022,(R Z4108 u117 117),Z1022,Z1022⟩,Z1848,(R u114 Z2686 114)⟩,⟨⟨Z431,Z3825,Z431,Z431⟩,(R u57 Z1225 57),Z2033,Z2888⟩,⟨⟨Z583,(R Z3929 u117 117),Z583,Z583⟩,Z1440,Z2264,Z3298⟩,⟨⟨Z772,(R Z4006 u117 117),Z772,Z772⟩,(R u96 Z1621 96),Z2414,Z3458⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3697,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),(R Z4126 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1918 6),Z2755⟩,⟨⟨Z466,Z3860,Z466,Z466⟩,(R Z1295 u58 58),(R u57 Z2074 57),Z3052⟩,⟨⟨(R u6 Z644 6),Z3946,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,(R (R Z2327 u105 105) u125 125),Z3319⟩,⟨⟨(R Z868 u50 50),Z4024,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u1 Z1647 1),Z2437,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3569,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z956,Z4049,Z956,Z956⟩,Z1747,Z2474⟩,⟨⟨(R u71 Z312 71),Z3749,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),(R Z4154 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1967 7),Z2808⟩,⟨⟨Z529,Z3886,Z529,Z529⟩,(R (R Z1398 u27 27) u32 32),Z2181,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z691 7),Z3972,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1526,Z2363,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3613,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z990,Z4082,Z990,Z990⟩,(R (R Z1820 u44 44) u52 52),(R u114 Z2580 114)⟩,⟨⟨(R u1 Z377 1),Z3791,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1187 u32 32),(R u71 Z2002 71),(R (R Z2855 u115 115) u117 117)⟩,⟨⟨Z562,Z3915,Z562,Z562⟩,Z1417,Z2252,Z3257⟩,⟨⟨(R u71 Z727 71),Z3992,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1572 91),Z2390,Z3427⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3658,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z4112,(R (R (R Z1053 u69 69) u81 81) u117 117),(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,Z1852,Z2690⟩,⟨⟨Z440,Z3829,Z440,Z440⟩,Z1269,Z2040,Z2898⟩,⟨⟨Z610,Z3933,Z610,Z610⟩,(R Z1452 u61 61),Z2268,Z3302⟩,⟨⟨(R u96 Z784 96),Z4010,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1625 96),Z2419,Z3470⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3706,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z4130,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1924 6),Z2762⟩,⟨⟨Z474,Z3864,Z474,Z474⟩,(R (R Z1318 u89 89) u122 122),Z2117,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3952,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1502 u32 32),Z2341,Z3324⟩,⟨⟨(R u114 Z886 114),Z4029,(R u114 Z886 114),(R u114 Z886 114)⟩,(R u1 Z1658 1),(R (R Z2456 u44 44) u64 64),Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3519,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z905,Z4036,Z905,Z905⟩,Z1698,Z2462⟩,⟨⟨(R u7 Z295 7),Z3713,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1103 70),(R Z4136 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1941 70),(R Z2778 u50 50)⟩,⟨⟨(R u91 Z503 91),Z3875,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R Z2141 u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3959,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2348,Z3335⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3586,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z965,Z4055,Z965,Z965⟩,Z1754,Z2483⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3757,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4159 u117 117),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1976 7),Z2815⟩,⟨⟨Z538,Z3900,Z538,Z538⟩,(R u91 Z1405 91),(R (R Z2195 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3977,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1555 u27 27) u32 32),Z2369,Z3386⟩⟩,⟨⟨⟨Z163,Z3633,Z163,Z163⟩,⟨Z1002,Z4088,Z1002,Z1002⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3806,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,Z2016,Z2863⟩,⟨⟨Z574,Z3920,Z574,Z574⟩,Z1428,Z2257,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z739,(R Z3997 u45 45),Z739,Z739⟩,(R u91 Z1579 91),(R Z2406 u45 45),Z3437⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3675,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),(R Z4118 u117 117),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1880,Z2704⟩,⟨⟨Z451,Z3837,Z451,Z451⟩,Z1281,Z2049,Z2907⟩,⟨⟨Z622,Z3938,Z622,Z622⟩,(R Z1478 u125 125),Z2273,Z3307⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1634 96),Z2425,Z3481⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z924 u27 27),Z4040,(R Z924 u27 27),(R Z924 u27 27)⟩,(R Z1718 u50 50),Z2466⟩,⟨⟨(R u71 Z301 71),Z3719,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),(R Z4141 u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1949 70),Z2793⟩,⟨⟨(R u91 Z510 91),Z3879,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2161,(R Z3104 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3963,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,Z2356,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3595,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u52 52),Z4060,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1772,Z2487⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3761,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1988 71),Z2820⟩,⟨⟨(R Z551 u44 44),Z3904,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1409 91),(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨⟨Z709,Z3981,Z709,Z709⟩,(R u96 Z1564 96),Z2377,Z3412⟩⟩,⟨⟨⟨Z189,Z3644,Z189,Z189⟩,⟨Z1013,(R Z4104 u45 45),Z1013,Z1013⟩,Z1836,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z421,Z3816,Z421,Z421⟩,(R u96 Z1207 96),Z2023,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z578,Z3924,Z578,Z578⟩,Z1433,Z2261,Z3295⟩,⟨⟨(R Z760 u32 32),(R Z4003 u115 115),(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1617 96),Z2411,Z3445⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3690,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1074 6),Z4122,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1912 6),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,(R Z1292 u58 58),Z2061,Z2911⟩,⟨⟨(R u6 Z635 6),Z3943,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1486,(R (R Z2323 u105 105) u125 125),Z3311⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,(R u96 Z1638 96),Z2433,Z3491⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3564,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4045,Z952,Z952⟩,(R u114 Z1736 114),Z2470⟩,⟨⟨(R u71 Z309 71),Z3742,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1126 7),Z4145,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1958,(R Z2803 u117 117)⟩,⟨⟨Z522,Z3883,Z522,Z522⟩,Z1391,(R (R Z2168 u105 105) u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z682,(R Z3969 u117 117),Z682,Z682⟩,(R u96 Z1522 96),Z2360,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3608,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z4079,Z984,Z984⟩,Z1799,(R u114 (R u113 Z2573 113) 114)⟩,⟨⟨(R u1 Z370 1),Z3786,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1170,Z4167,Z1170,Z1170⟩,(R u71 Z1997 71),Z2829⟩,⟨⟨Z556,Z3908,Z556,Z556⟩,(R u96 Z1413 96),(R (R Z2222 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3987,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1569 96),Z2387,Z3422⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1025 u5 5),Z4109,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1849,(R u114 Z2687 114)⟩,⟨⟨Z433,Z3826,Z433,Z433⟩,(R u57 Z1226 57),Z2034,Z2889⟩,⟨⟨(R Z601 u5 5),(R Z3930 u117 117),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1442,Z2265,(R u96 Z3299 96)⟩,⟨⟨(R u96 Z775 96),Z4007,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1622 96),Z2415,Z3463⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3699,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),(R Z4127 u117 117),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1920 6),Z2756⟩,⟨⟨Z468,Z3861,Z468,Z468⟩,Z1307,(R u57 Z2078 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z3947,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1491,(R (R Z2328 u105 105) u125 125),Z3320⟩,⟨⟨(R Z870 u50 50),(R Z4026 u115 115),(R Z870 u50 50),(R Z870 u50 50)⟩,(R u1 Z1649 1),Z2439,Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z957,Z4051,Z957,Z957⟩,Z1748,Z2475⟩,⟨⟨(R u71 Z313 71),Z3750,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),(R Z4155 u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1968 7),Z2811⟩,⟨⟨Z530,Z3895,Z530,Z530⟩,(R (R Z1400 u27 27) u32 32),Z2188,Z3198⟩,⟨⟨(R u7 Z694 7),Z3973,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1532,Z2365,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3620,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z998,(R Z4084 u115 115),Z998,Z998⟩,(R Z1821 u44 44),(R u114 Z2583 114)⟩,⟨⟨(R u1 Z379 1),Z3792,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1189 u32 32),(R u71 Z2003 71),(R Z2857 u115 115)⟩,⟨⟨Z563,Z3916,Z563,Z563⟩,(R u96 Z1418 96),Z2253,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3993,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1573 91),Z2392,Z3432⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3661,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z4113,(R (R (R Z1056 u69 69) u81 81) u117 117),(R (R (R Z1056 u69 69) u81 81) u117 117)⟩,Z1858,Z2691⟩,⟨⟨Z443,Z3830,Z443,Z443⟩,Z1270,Z2042,Z2901⟩,⟨⟨Z612,Z3934,Z612,Z612⟩,(R Z1453 u61 61),Z2269,(R u96 Z3303 96)⟩,⟨⟨Z787,Z4011,Z787,Z787⟩,(R u96 Z1626 96),Z2420,Z3472⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3707,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1925 6),Z2767⟩,⟨⟨Z478,Z3866,Z478,Z478⟩,(R (R Z1319 u89 89) u122 122),Z2122,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z3955,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1508 96),Z2342,Z3327⟩,⟨⟨(R u114 Z889 114),Z4030,(R u114 Z889 114),(R u114 Z889 114)⟩,(R Z1661 u49 49),(R (R Z2458 u44 44) u64 64),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3521,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,Z4037,Z911,Z911⟩,Z1704,Z2463⟩,⟨⟨(R u7 Z296 7),Z3715,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1105,(R Z4137 u45 45),Z1105,Z1105⟩,(R u70 Z1944 70),(R u114 Z2790 114)⟩,⟨⟨Z504,Z3876,Z504,Z504⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R Z2143 u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z3960,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,(R Z2351 u45 45),Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3589,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z972,(R Z4057 u115 115),Z972,Z972⟩,Z1760,Z2484⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3758,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4160 u117 117),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1977 7),Z2817⟩,⟨⟨Z539,Z3901,Z539,Z539⟩,(R u96 (R u91 Z1406 91) 96),Z2201,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3978,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u91 Z1561 91) 96),Z2371,Z3388⟩⟩,⟨⟨⟨Z164,Z3635,Z164,Z164⟩,⟨Z1003,Z4089,Z1003,Z1003⟩,Z1828,(R (R Z2617 u49 49) u52 52)⟩,⟨⟨(R u65 Z399 65),Z3810,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1198 96),Z2017,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z575,(R Z3921 u45 45),Z575,Z575⟩,Z1429,Z2258,Z3291⟩,⟨⟨Z743,(R Z3998 u45 45),Z743,Z743⟩,(R u96 Z1614 96),(R Z2408 u45 45),Z3439⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3680,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z4119,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R (R Z1901 u69 69) u97 97) u117 117),Z2710⟩,⟨⟨Z453,Z3839,Z453,Z453⟩,Z1286,Z2051,Z2908⟩,⟨⟨Z625,Z3939,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),Z2274,(R u96 Z3308 96)⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1635 96),Z2427,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z929 91),(R Z4042 u115 115),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1730,Z2467⟩,⟨⟨(R u71 Z302 71),Z3721,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1120 7),(R Z4142 u117 117),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1950 70),Z2794⟩,⟨⟨(R u91 Z512 91),Z3880,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1375,(R (R Z2164 u105 105) u122 122),Z3158⟩,⟨⟨(R u70 Z676 70),Z3964,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1518 96),Z2357,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3596,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u52 52),Z4061,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1777,(R u114 (R u113 Z2568 113) 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3762,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1991 71),Z2821⟩,⟨⟨(R Z552 u44 44),Z3905,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1410 91),(R (R Z2219 u105 105) u123 123),Z3231⟩,⟨⟨(R u71 Z714 71),Z3982,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 (R u91 Z1565 91) 96),Z2380,Z3413⟩⟩,⟨⟨⟨Z190,Z3645,Z190,Z190⟩,⟨Z1017,Z4105,Z1017,Z1017⟩,Z1846,(R u114 Z2684 114)⟩,⟨⟨Z424,Z3823,Z424,Z424⟩,Z1212,Z2025,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z579,(R Z3927 u115 115),Z579,Z579⟩,Z1434,Z2262,Z3296⟩,⟨⟨(R Z763 u32 32),(R Z4004 u115 115),(R Z763 u32 32),(R Z763 u32 32)⟩,(R u96 Z1618 96),Z2412,Z3446⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3694,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1076 6),(R Z4123 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1914 6),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z460,Z3858,Z460,Z460⟩,(R Z1293 u58 58),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z638 6),Z3944,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1487,(R (R Z2325 u105 105) u125 125),Z3317⟩,⟨⟨Z847,Z4022,Z847,Z847⟩,(R u96 Z1639 96),Z2434,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,Z4046,Z953,Z953⟩,(R Z1741 u97 97),Z2472⟩,⟨⟨(R u71 Z310 71),Z3743,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1962 7),Z2806⟩,⟨⟨Z527,Z3884,Z527,Z527⟩,Z1395,(R Z2169 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,(R Z3970 u117 117),Z686,Z686⟩,(R u96 Z1523 96),Z2361,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3610,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4080,Z986,Z986⟩,Z1806,(R u114 (R u113 Z2574 113) 114)⟩,⟨⟨(R u1 Z373 1),Z3787,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,(R u71 Z1999 71),Z2840⟩,⟨⟨Z557,Z3911,Z557,Z557⟩,(R u96 Z1414 96),Z2250,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u71 Z723 71),Z3988,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1570 96),Z2388,Z3424⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3654,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1027 u5 5),Z4110,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1850,(R u114 Z2688 114)⟩,⟨⟨Z434,Z3827,Z434,Z434⟩,(R u57 Z1234 57),Z2035,Z2890⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3931,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1450 u61 61),Z2266,(R u96 Z3300 96)⟩,⟨⟨(R u96 Z777 96),Z4008,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1623 96),Z2416,Z3467⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3701,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z4128,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1921 6),Z2757⟩,⟨⟨Z469,Z3862,Z469,Z469⟩,Z1312,(R u57 Z2080 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3948,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1499,Z2329,Z3321⟩,⟨⟨Z882,(R Z4027 u117 117),Z882,Z882⟩,(R u1 Z1653 1),Z2444,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3581,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z959,Z4052,Z959,Z959⟩,Z1749,Z2476⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3752,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),(R Z4156 u115 115),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1971 7),Z2812⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,(R u96 (R u91 Z1402 91) 96),(R (R Z2191 u44 44) u59 59),Z3200⟩,⟨⟨(R u7 Z695 7),Z3974,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,Z2366,Z3382⟩⟩,⟨⟨⟨Z141,Z3625,Z141,Z141⟩,⟨Z999,(R Z4085 u117 117),Z999,Z999⟩,(R Z1822 u52 52),(R u114 Z2586 114)⟩,⟨⟨(R u1 Z383 1),Z3801,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u96 Z1191 96),(R u71 Z2004 71),(R (R Z2858 u115 115) u117 117)⟩,⟨⟨Z566,Z3917,Z566,Z566⟩,(R u96 Z1419 96),Z2254,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z3994,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,Z2399,Z3433⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3663,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1057,(R Z4114 u45 45),Z1057,Z1057⟩,(R (R Z1874 u5 5) u45 45),Z2692⟩,⟨⟨Z446,Z3831,Z446,Z446⟩,Z1272,Z2043,Z2903⟩,⟨⟨Z613,Z3935,Z613,Z613⟩,(R Z1454 u61 61),Z2270,Z3304⟩,⟨⟨(R u1 Z795 1),Z4012,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1627 96),Z2421,Z3475⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3708,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1099 70),(R Z4132 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1926,Z2768⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,(R (R Z1320 u89 89) u122 122),Z2124,Z3095⟩,⟨⟨Z656,Z3956,Z656,Z656⟩,(R u96 Z1509 96),Z2343,Z3328⟩,⟨⟨(R Z892 u81 81),Z4031,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1693,(R Z2459 u64 64),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3522,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z919 u27 27),Z4038,(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1716 u50 50),Z2464⟩,⟨⟨(R u7 Z297 7),Z3716,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1110,(R Z4138 u45 45),Z1110,Z1110⟩,(R u70 Z1946 70),(R u114 Z2791 114)⟩,⟨⟨(R u91 Z506 91),Z3877,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2154,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),(R Z3961 u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,(R Z2352 u45 45),Z3339⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3591,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u52 52),(R Z4058 u117 117),(R Z973 u52 52),(R Z973 u52 52)⟩,Z1763,Z2485⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3759,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4161 u117 117),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1978 7),Z2818⟩,⟨⟨(R Z549 u44 44),Z3902,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u96 (R u91 Z1407 91) 96),Z2203,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z704 7),Z3979,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1562 96),Z2372,Z3390⟩⟩,⟨⟨⟨Z187,Z3639,Z187,Z187⟩,⟨Z1004,Z4102,Z1004,Z1004⟩,Z1830,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3811,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1200 96),Z2019,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z576,(R Z3922 u45 45),Z576,Z576⟩,Z1430,Z2259,Z3292⟩,⟨⟨Z746,Z3999,Z746,Z746⟩,(R u96 Z1615 96),Z2409,Z3441⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3684,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z4120,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1905,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z454,Z3840,Z454,Z454⟩,Z1290,Z2054,Z2909⟩,⟨⟨(R Z627 u69 69),Z3940,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2275,(R u96 Z3309 96)⟩,⟨⟨(R u1 Z809 1),Z4018,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u96 Z1636 96),Z2430,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z947 u81 81) u115 115),(R Z4043 u117 117),(R (R Z947 u81 81) u115 115),(R (R Z947 u81 81) u115 115)⟩,(R u114 Z1731 114),Z2468⟩,⟨⟨(R u71 Z303 71),Z3722,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1122 7),Z4143,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1951 70),(R u114 Z2796 114)⟩,⟨⟨(R u91 Z516 91),Z3881,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1389,(R (R Z2166 u105 105) u122 122),Z3178⟩,⟨⟨(R u70 Z677 70),(R Z3967 u115 115),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1519 96),Z2358,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3602,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z980,Z4062,Z980,Z980⟩,(R (R Z1795 u97 97) u115 115),(R u114 (R u113 Z2570 113) 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3763,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,(R u71 Z1993 71),Z2823⟩,⟨⟨(R Z553 u44 44),Z3906,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1411 91),(R (R Z2220 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3983,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 (R u91 Z1566 91) 96),Z2381,Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3651,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1019,(R Z4107 u115 115),Z1019,Z1019⟩,Z1847,(R u114 Z2685 114)⟩,⟨⟨Z425,Z3824,Z425,Z425⟩,(R u57 Z1223 57),Z2028,Z2887⟩,⟨⟨Z580,(R Z3928 u115 115),Z580,Z580⟩,Z1439,Z2263,(R u96 Z3297 96)⟩,⟨⟨(R u96 Z771 96),(R Z4005 u117 117),(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1619 96),Z2413,Z3454⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3696,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1915 6),Z2753⟩,⟨⟨Z463,Z3859,Z463,Z463⟩,(R Z1294 u58 58),(R u57 Z2072 57),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z642 6),Z3945,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1488,(R Z2326 u125 125),Z3318⟩,⟨⟨Z856,(R Z4023 u45 45),Z856,Z856⟩,(R u1 Z1644 1),Z2435,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,Z4047,Z954,Z954⟩,Z1746,Z2473⟩,⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),(R (R Z4153 u115 115) u117 117),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1965 7),Z2807⟩,⟨⟨Z528,Z3885,Z528,Z528⟩,(R (R Z1396 u27 27) u32 32),Z2170,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3971,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1525,Z2362,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3611,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,(R Z4081 u45 45),Z989,Z989⟩,Z1812,(R u114 (R u113 Z2577 113) 114)⟩,⟨⟨(R u1 Z376 1),Z3789,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1184 u32 32),(R u71 Z2000 71),Z2841⟩,⟨⟨Z560,Z3912,Z560,Z560⟩,Z1416,Z2251,Z3245⟩,⟨⟨(R u71 Z726 71),Z3991,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1571 91),Z2389,Z3425⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3656,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1032,Z4111,Z1032,Z1032⟩,Z1851,(R u114 Z2689 114)⟩,⟨⟨Z437,Z3828,Z437,Z437⟩,(R u57 Z1235 57),Z2039,Z2892⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3932,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R Z1451 u61 61),Z2267,Z3301⟩,⟨⟨(R u96 Z781 96),Z4009,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1624 96),Z2418,Z3469⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3703,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z4129,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1923 6),Z2761⟩,⟨⟨Z472,Z3863,Z472,Z472⟩,(R (R Z1317 u89 89) u122 122),(R Z2086 u45 45),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),Z3951,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,Z2340,Z3323⟩,⟨⟨(R u114 Z884 114),Z4028,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u1 Z1655 1),Z2450,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3582,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z962,Z4053,Z962,Z962⟩,Z1751,Z2479⟩,⟨⟨Z315,Z3754,Z315,Z315⟩,⟨(R u71 Z1144 71),(R Z4157 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1973 7),Z2813⟩,⟨⟨Z533,Z3897,Z533,Z533⟩,(R u91 Z1403 91),(R (R Z2193 u44 44) u59 59),Z3204⟩,⟨⟨(R u7 Z697 7),Z3975,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,Z2367,Z3384⟩⟩,⟨⟨⟨Z161,Z3629,Z161,Z161⟩,⟨Z1000,Z4086,Z1000,Z1000⟩,(R (R Z1823 u44 44) u52 52),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u1 Z386 1),Z3803,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1193,Z2011,Z2859⟩,⟨⟨Z569,Z3918,Z569,Z569⟩,(R u96 Z1420 96),Z2255,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3995,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,Z2401,Z3434⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3666,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z4115,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1877 u5 5) u45 45),Z2693⟩,⟨⟨Z448,Z3833,Z448,Z448⟩,Z1274,Z2045,Z2904⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,(R (R Z1476 u89 89) u125 125),Z2271,(R u96 Z3305 96)⟩,⟨⟨(R u1 Z798 1),Z4013,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1628 96),Z2422,Z3477⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3710,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1100 70),(R (R Z4134 u45 45) u115 115),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1938 70),(R Z2775 u50 50)⟩,⟨⟨(R Z495 u27 27),Z3873,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1365 91),(R (R Z2138 u44 44) u58 58),Z3097⟩,⟨⟨(R u70 Z661 70),Z3957,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1510 96),Z2345,Z3331⟩,⟨⟨Z898,Z4032,Z898,Z898⟩,Z1694,(R (R Z2460 u44 44) u64 64),Z3515⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
