import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 17047675062) (lf 548883) (lf 548883)) (node (lf 102816082665643) (lf 139652204838996) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 8389369947)) (node (node (lf 5704458261) (lf 3227913) (lf 5704458261) (lf 5704458261)) (lf 91880723694654925561987088) (lf 5302198343) (lf 7181459523)) (node (node (lf 1286173) (lf 3162443) (lf 1286173) (lf 1286173)) (lf 9076653868811560468630) (lf 14832771277) (lf 131407411962059)) (node (node (lf 1859749) (lf 17046683665) (lf 1859749) (lf 1859749)) (lf 8389107771) (lf 50583239802900) (lf 69826438324271))) (node (node (node (lf 630813) (lf 139104664395965) (lf 630813) (lf 630813)) (lf 4094042157) (lf 106115691323553) (lf 139103053766869)) (node (node (lf 84022336846697872777953286) (lf 3227925) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8855301943827497320592) (lf 43985364631560) (lf 128108474425509)) (node (node (lf 12684894365) (lf 3244397) (lf 12684894365) (lf 12684894365)) (lf 466969) (lf 7449862223) (lf 68726792478797)) (node (node (lf 125905692598437) (lf 105564391079976) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472877) (lf 134705007206549) (lf 1974385))) (node (node (node (lf 1433745) (lf 141304358887647) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 5033730115) (lf 778271)) (node (node (lf 101715094462613) (lf 3195173) (lf 101715094462613) (lf 101715094462613)) (lf 4094058517) (lf 8560262138234951729288) (lf 7449894983)) (node (node (lf 6375858207) (lf 12885426183) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 7583965263) (lf 139104127639781)) (node (node (lf 26940786647049) (lf 131953610063926) (lf 26940786647049) (lf 26940786647049)) (lf 69823350956063) (lf 51682550005782) (lf 132507057856689))) (node (node (node (lf 1812111379) (lf 141304291885296) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 55531042086981) (lf 139652943691934)) (node (node (lf 1269787) (lf 3309873) (lf 1269787) (lf 1269787)) (lf 279253966913945638) (lf 1679437) (lf 131957033337000)) (node (node (lf 35736342732825) (lf 12885426193) (lf 35736342732825) (lf 35736342732825)) (lf 103916399583387) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 128105521225897) (lf 128655746220096) (lf 128105521225897) (lf 128105521225897)) (lf 106115691372719) (lf 122610379350171) (lf 2023669)))) (node (node (node (node (lf 319495) (lf 8389492796) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 138553095848026) (lf 129205167038635) (lf 129205167038635)) (lf 35738356260897) (lf 51133398294557)) (node (node (lf 10470228117) (lf 3244301) (lf 10470228117) (lf 10470228117)) (lf 97318524526761) (lf 5302181955) (lf 1876069)) (node (node (lf 2214830101) (lf 3293515) (lf 2214830101) (lf 2214830101)) (lf 3825655833) (lf 15906611405) (lf 1071986469458690218)) (node (node (lf 1466539) (lf 102264782405656) (lf 1466539) (lf 1466539)) (lf 4362575901) (lf 119311307530389) (lf 140203907735787))) (node (node (node (lf 1417361) (lf 1153060609204125884) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 141300197728433) (lf 139103053717709)) (node (node (lf 12215058583) (lf 3227927) (lf 12215058583) (lf 12215058583)) (lf 450611) (lf 119311039013061) (lf 130307766132901)) (node (node (lf 14832607389) (lf 3211631) (lf 14832607389) (lf 14832607389)) (lf 3825541145) (lf 16040730831) (lf 62129722662957)) (node (node (lf 3154452519) (lf 125355600674856) (lf 3154452519) (lf 3154452519)) (lf 1135012671898730652) (lf 9003002018649834406036) (lf 62129722499121))) (node (node (node (lf 1695919) (lf 140204310388927) (lf 1695919) (lf 1695919)) (lf 4228259887) (lf 5570617411) (lf 8523604059)) (node (node (lf 119309428007063) (lf 3211559) (lf 119309428007063) (lf 119309428007063)) (lf 3825508373) (lf 58829040083011) (lf 7382777926)) (node (node (lf 14966595743) (lf 15301640199) (lf 14966595743) (lf 14966595743)) (lf 34638576115739) (lf 7583965257) (lf 139104127639725)) (node (node (lf 252227970163572744) (lf 109963645616186) (lf 252227970163572744) (lf 252227970163572744)) (lf 69823216705583) (lf 14564262040) (lf 141303419314353))) (node (node (node (lf 3422740499) (lf 3162371) (lf 3422740499) (lf 3422740499)) (lf 16040452263) (lf 117111747322053) (lf 6241787937)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (lf 279253416822489110) (lf 7315497035) (lf 59930565173323)) (node (node (lf 87045020344130017658339344) (lf 14227767313) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 855787295844221098) (lf 680003) (lf 69826572574827)) (node (node (lf 8560118009301034123428) (lf 116561655005256) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117023) (lf 122610245066955) (lf 2023651)))) (node (node (node (node (lf 9740061028098951421958) (lf 141304224719085) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 15772115115) (lf 138553766936676) (lf 15772115115) (lf 15772115115)) (lf 292768064666533920) (lf 8389369941)) (node (node (lf 1677910035) (lf 3162383) (lf 1677910035) (lf 1677910035)) (lf 132503030849705) (lf 1687751) (lf 59930162274341)) (node (node (lf 6241361941) (lf 3342673) (lf 6241361941) (lf 6241361941)) (lf 4362543159) (lf 5436465223) (lf 1941613)) (node (node (lf 3020234789) (lf 119856968712216) (lf 3020234789) (lf 3020234789)) (lf 8389107757) (lf 121510599237829) (lf 140203907735727))) (node (node (node (lf 1679533) (lf 69826438225983) (lf 1679533) (lf 1679533)) (lf 12684992683) (lf 141300197630113) (lf 1135028616360984732)) (node (node (lf 18143619768341) (lf 3244315) (lf 18143619768341) (lf 18143619768341)) (lf 3691405331) (lf 119310502109321) (lf 130307497435301)) (node (node (lf 2214846487) (lf 3252619) (lf 2214846487) (lf 2214846487)) (lf 106115288604825) (lf 14966972615) (lf 68726792429613)) (node (node (lf 11745435815) (lf 139649252048936) (lf 11745435815) (lf 11745435815)) (lf 35738356244535) (lf 6376022087) (lf 62129789599792))) (node (node (node (lf 270353) (lf 1153061708850118846) (lf 270353) (lf 270353)) (lf 7449468971) (lf 46734143692867) (lf 8523604047)) (node (node (lf 119309428007061) (lf 3162411) (lf 119309428007061) (lf 119309428007061)) (lf 30789681315860) (lf 12175256455500821782594) (lf 7382548518)) (node (node (lf 12819095703) (lf 17046683655) (lf 12819095703) (lf 12819095703)) (lf 279256166205636634) (lf 132505178595529) (lf 139104396091597)) (node (node (lf 128104984289447) (lf 128655343566906) (lf 128104984289447) (lf 128104984289447)) (lf 96111964126363120197550110) (lf 51133398278171) (lf 8892402629997261095088))) (node (node (node (lf 1220629) (lf 3227907) (lf 1220629) (lf 1220629)) (lf 35737416622125) (lf 116561924391109) (lf 6308888608)) (node (node (lf 10404369013426501156891) (lf 3277119) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 6241755205) (lf 495455339820105770)) (node (node (lf 106113677893785) (lf 15301640209) (lf 106113677893785) (lf 106113677893785)) (lf 855786745484361882) (lf 14698586323) (lf 7584211023)) (node (node (lf 8560118009301034107016) (lf 131954818023496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 999920078253867210) (lf 1859763)))) (node (node (node (node (lf 92369178460297) (lf 141304224653501) (lf 92369178460297) (lf 92369178460297)) (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 106115691421881) (lf 68725718556749)) (node (node (lf 30238650327059) (lf 3293455) (lf 30238650327059) (lf 30238650327059)) (lf 132504104607917) (lf 44535120453641) (lf 486444291670442020)) (node (node (lf 10537361557) (lf 3342685) (lf 10537361557) (lf 10537361557)) (lf 4362543129) (lf 6375989323) (lf 62129722712109)) (node (node (lf 1315106069726691365) (lf 138548666662936) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 106115557187741) (lf 119311307415701) (lf 1144046262788374702))) (node (node (node (lf 647199) (lf 69826371108926) (lf 647199) (lf 647199)) (lf 15906250925) (lf 9445602264933595480224) (lf 8523604059)) (node (node (lf 252219172996694036) (lf 3244321) (lf 252219172996694036) (lf 252219172996694036)) (lf 1532083) (lf 128107668906121) (lf 8707908163813707907236)) (node (node (lf 4228112411) (lf 1187847) (lf 4228112411) (lf 4228112411)) (lf 105565532782744) (lf 1712209) (lf 132507057873125)) (node (node (lf 100067236446375) (lf 116560447045686) (lf 100067236446375) (lf 100067236446375)) (lf 35738356211759) (lf 6308905030) (lf 141303419363561))) (node (node (node (lf 1319057) (lf 141304359002353) (lf 1319057) (lf 1319057)) (lf 11879702699) (lf 55531042021443) (lf 139652943790286)) (node (node (lf 7969822190145161576596) (lf 3309867) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680295) (lf 129207314784459) (lf 132506789159081)) (node (node (lf 1318945) (lf 12214255633) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 1080978823360086160) (lf 9298240007368016167116)) (node (node (lf 128104984289445) (lf 109964048269376) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 414381199000682522) (lf 811091))) (node (node (node (lf 46731190509587) (lf 3326211) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 1026937276964864197) (lf 7181475939)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (lf 9076653869361651925158) (lf 13758980293) (lf 495454789460115498)) (node (node (lf 864779649611399312) (lf 16107044881) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738222026781) (lf 51132995624981) (lf 8523735147)) (node (node (lf 58827831894059) (lf 125358553464916) (lf 58827831894059) (lf 58827831894059)) (lf 7084410014100092207262) (lf 999919527894007962) (lf 16980549845))))) (node (node (node (node (node (lf 141841429315590) (lf 2072701) (lf 141841429315590) (lf 141841429315590)) (node (lf 129204361732267) (lf 125358956118106) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 6241869853)) (node (node (lf 5704491029) (lf 3326217) (lf 5704491029) (lf 5704491029)) (lf 91882494582086001678942224) (lf 5302198343) (lf 15772459235)) (node (node (lf 2214830107) (lf 3195211) (lf 2214830107) (lf 2214830107)) (lf 1515577) (lf 15906513101) (lf 131407411962027)) (node (node (lf 1400999) (lf 17046839422) (lf 1400999) (lf 1400999)) (lf 68723570860077) (lf 46734747664404) (lf 8523735119))) (node (node (node (lf 630829) (lf 139104127525053) (lf 630829) (lf 630829)) (lf 7315267629) (lf 141300197744817) (lf 121510733455517)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (lf 8855301943827497287824) (lf 43985364615176) (lf 130307497681093)) (node (node (lf 14832378013) (lf 3309933) (lf 14832378013) (lf 14832378013)) (lf 35737953443865) (lf 14027448523) (lf 68726792478765)) (node (node (lf 125355869667493) (lf 109962437656616) (lf 125355869667493) (lf 125355869667493)) (lf 139101174472861) (lf 134704470204565) (lf 62129856946257))) (node (node (node (lf 1695889) (lf 141304358887615) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 5570601027) (lf 8523604047)) (node (node (lf 119307280507029) (lf 3227941) (lf 119307280507029) (lf 119307280507029)) (lf 3422855189) (lf 8560262142083443769480) (lf 7449894951)) (node (node (lf 10805829787) (lf 13422362631) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 5436448841) (lf 130307900350669)) (node (node (lf 252227970163589156) (lf 138550679928886) (lf 252227970163589156) (lf 252227970163589156)) (lf 34638576148527) (lf 119311307448473) (lf 141303419347153))) (node (node (node (lf 3422724115) (lf 141304291885248) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 11953868503918762827842) (lf 6376104017)) (node (node (lf 32437673631771) (lf 3326257) (lf 32437673631771) (lf 32437673631771)) (lf 279253966913945622) (lf 5436448843) (lf 1925227)) (node (node (lf 2214830105) (lf 12886089792) (lf 2214830105) (lf 2214830105)) (lf 105015911276715) (lf 5704933443) (lf 9298240007367613317292)) (node (node (lf 128104984289417) (lf 131954281152576) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372703) (lf 121510733439179) (lf 2007267)))) (node (node (node (node (lf 581639) (lf 8389361724) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 139652607492186) (lf 12550791339) (lf 12550791339)) (lf 35738356162593) (lf 68725718605901)) (node (node (lf 14228357269) (lf 3260685) (lf 14228357269) (lf 14228357269)) (lf 106114751783085) (lf 581699) (lf 59930162520133)) (node (node (lf 4093911069) (lf 3342667) (lf 4093911069) (lf 4093911069)) (lf 466999) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 1859755) (lf 105563317338136) (lf 1859755) (lf 1859755)) (lf 8389140541) (lf 121510330785989) (lf 132507192090831))) (node (node (node (lf 1679505) (lf 1153060608667254972) (lf 1679505) (lf 1679505)) (lf 3984766962290204688420) (lf 141300197728417) (lf 139103053717661)) (node (node (lf 100066162573463) (lf 3277079) (lf 100066162573463) (lf 100066162573463)) (lf 483379) (lf 128107132035269) (lf 134705812644037)) (node (node (lf 8117414157133615939732) (lf 3285391) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719529) (lf 13893198023) (lf 68727060930637)) (node (node (lf 3691323431) (lf 128654135607336) (lf 3691323431) (lf 3691323431)) (lf 1135011022429847708) (lf 9002984002601856041108) (lf 62129789829200))) (node (node (node (lf 113261375897744) (lf 140204310257855) (lf 113261375897744) (lf 113261375897744)) (lf 7449485359) (lf 6644359235) (lf 6376087583)) (node (node (lf 101715631349909) (lf 3227943) (lf 101715631349909) (lf 101715631349909)) (lf 4093943829) (lf 58829979623499) (lf 7382777894)) (node (node (lf 10671579287) (lf 15704342535) (lf 10671579287) (lf 10671579287)) (lf 34638576050203) (lf 101553901283135817486237712) (lf 139104396091621)) (node (node (lf 92919941079177) (lf 116560715481146) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705567) (lf 119311240331416) (lf 132506789224625))) (node (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 125907840344261) (lf 6308986960)) (node (node (lf 50031738707987) (lf 3309885) (lf 50031738707987) (lf 50031738707987)) (lf 105015777091751) (lf 5436448837) (lf 59930565173291)) (node (node (lf 88521357631641) (lf 14228267092) (lf 88521357631641) (lf 88521357631641)) (lf 855787295844221082) (lf 679955) (lf 62129856929871)) (node (node (lf 8560081976655523119240) (lf 119860189937736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 122610245066907) (lf 2023635)))) (node (node (node (node (lf 9740205143287027277830) (lf 141304224719069) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944579064430763) (lf 139653278580836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 292768064666468384) (lf 6241820701)) (node (node (lf 30238650343447) (lf 3211535) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 1646665) (lf 59380406698052)) (node (node (lf 6241624093) (lf 3178845) (lf 6241624093) (lf 6241624093)) (lf 3825655849) (lf 6376005711) (lf 62129722712165)) (node (node (lf 55528357437477) (lf 125354526933016) (lf 55528357437477) (lf 55528357437477)) (lf 8389107741) (lf 134705007239381) (lf 140203773485263))) (node (node (node (lf 112161730035856) (lf 8523726942) (lf 112161730035856) (lf 112161730035856)) (lf 15906218155) (lf 7121298999747529801888) (lf 1826911)) (node (node (lf 13745439023113) (lf 3277083) (lf 13745439023113) (lf 13745439023113)) (lf 3959840787) (lf 128106595131529) (lf 134705543946405)) (node (node (lf 4228128799) (lf 3187075) (lf 4228128799) (lf 4228128799)) (lf 105565532897448) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 12282306727) (lf 102266795671606) (lf 12282306727) (lf 12282306727)) (lf 35738356244527) (lf 6376022039) (lf 62129655382064))) (node (node (node (lf 401425) (lf 1153061708849987774) (lf 401425) (lf 401425)) (lf 4228243495) (lf 55530236715075) (lf 8523603999)) (node (node (lf 119309428072601) (lf 3195179) (lf 119309428072601) (lf 119309428072601)) (lf 32988704571412) (lf 12175328513094859710530) (lf 132506789388489)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 132505178579145) (lf 139104396091565)) (node (node (lf 128105521160359) (lf 131953878499386) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608856825886) (lf 423388948615282762) (lf 9445818464107209818288))) (node (node (node (lf 1677893651) (lf 3252619) (lf 1677893651) (lf 1677893651)) (lf 35737416622121) (lf 125358017413317) (lf 6174670880)) (node (node (lf 102815008792731) (lf 3309887) (lf 102815008792731) (lf 102815008792731)) (lf 135802505322663) (lf 7315497029) (lf 4058770143806306730026)) (node (node (lf 725166411895472272) (lf 15302008932) (lf 725166411895472272) (lf 725166411895472272)) (lf 1548349) (lf 14631469267) (lf 7584210991)) (node (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 999920078253867162) (lf 1728691)))) (node (node (node (node (lf 109961364504713) (lf 141304224522429) (lf 109961364504713) (lf 109961364504713)) (node (lf 4094009387) (lf 138554572243056) (lf 4094009387) (lf 4094009387)) (lf 141300197744829) (lf 68725718556701)) (node (node (lf 2080563219) (lf 3326223) (lf 2080563219) (lf 2080563219)) (lf 132504104607913) (lf 44535120437257) (lf 59380406452260)) (node (node (lf 12684861595) (lf 3318163) (lf 12684861595) (lf 12684861595)) (lf 532537) (lf 7449731147) (lf 68726792478821)) (node (node (lf 11611218085) (lf 139648178307096) (lf 11611218085) (lf 11611218085)) (lf 139101174472891) (lf 134704738771093) (lf 1080995317913600174))) (node (node (node (lf 647215) (lf 141304358953199) (lf 647215) (lf 647215)) (lf 12684992677) (lf 9445602264933327044768) (lf 6376087583)) (node (node (lf 252215324504653832) (lf 3277089) (lf 252215324504653832) (lf 252215324504653832)) (lf 3825623077) (lf 8560262142083443769540) (lf 9003056068993060733092)) (node (node (lf 6375596059) (lf 11274616839) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 5436465229) (lf 139104396091627)) (node (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (lf 35738356211743) (lf 6308904982) (lf 132507192074417))) (node (node (node (lf 1450129) (lf 141304359002305) (lf 1450129) (lf 1450129)) (lf 11879702695) (lf 46734412161093) (lf 122610177917086)) (node (node (lf 7969822186296669536392) (lf 3178801) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680279) (lf 129207314800843) (lf 131957033566408)) (node (node (lf 2214846493) (lf 12215001142) (lf 2214846493) (lf 2214846493)) (lf 105016045559963) (lf 1080978823225868432) (lf 9298240007368016167084)) (node (node (lf 128105521160357) (lf 116561118134336) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 423388398255423514) (lf 811059))) (node (node (node (lf 5704425491) (lf 3350935) (lf 5704425491) (lf 5704425491)) (lf 62125695672361) (lf 1630279) (lf 6778806339)) (node (node (lf 102265185861787) (lf 3227973) (lf 102265185861787) (lf 102265185861787)) (lf 9076653869361651925142) (lf 14832738507) (lf 131407546245323)) (node (node (lf 1368229) (lf 16107315312) (lf 1368229) (lf 1368229)) (lf 68723839311931) (lf 46734814781461) (lf 7449960527)) (node (node (lf 1342104577880981547) (lf 128657088397396) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9371810785588751548590) (lf 1810525) (lf 16443547861))))) (node (node (node (node (node (lf 73735) (lf 68726792364093) (lf 73735) (lf 73735)) (node (lf 12550774955) (lf 128657491050586) (lf 12550774955) (lf 12550774955)) (lf 1581121) (lf 51133398294605)) (node (node (lf 10182981046451145187346) (lf 3178765) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 91882494649641645491191824) (lf 598087) (lf 1876195)) (node (node (lf 1946378261) (lf 3244363) (lf 1946378261) (lf 1946378261)) (lf 4362543159) (lf 14832738501) (lf 131407411765419)) (node (node (lf 1466535) (lf 92369177608216) (lf 1466535) (lf 1466535)) (lf 68723570860061) (lf 50583239688212) (lf 8523735087))) (node (node (node (lf 1207006484530167824) (lf 1153060609204256988) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 4094009381) (lf 141300197744801) (lf 139103053766861)) (node (node (lf 100066162573463) (lf 3162391) (lf 100066162573463) (lf 100066162573463)) (lf 8855301943827363070096) (lf 128106595147973) (lf 134706081112293)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 4362543145) (lf 14027448519) (lf 68727060930661)) (node (node (lf 1368103) (lf 116559507521576) (lf 1368103) (lf 1368103)) (lf 864795044787617948) (lf 9003002018649834406084) (lf 62129856946225))) (node (node (node (lf 1433759) (lf 141304358756543) (lf 1433759) (lf 1433759)) (lf 3288719403) (lf 6644342851) (lf 8523603999)) (node (node (lf 101715631349911) (lf 3309861) (lf 101715631349911) (lf 101715631349911)) (lf 4094107685) (lf 8560262142083443753096) (lf 6644359207)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 62127843418185) (lf 130307900350637)) (node (node (lf 252224121671548936) (lf 139650191573046) (lf 252224121671548936) (lf 252224121671548936)) (lf 34638576148511) (lf 14564360392) (lf 141303419347121))) (node (node (node (lf 5570207763) (lf 141304291786944) (lf 5570207763) (lf 5570207763)) (lf 16040452267) (lf 11953940561512800755778) (lf 6376103969)) (node (node (lf 32437539397651) (lf 3178813) (lf 32437539397651) (lf 32437539397651)) (lf 252231819058266134) (lf 5167996997) (lf 61030211084387)) (node (node (lf 4362346525) (lf 13422362641) (lf 4362346525) (lf 4362346525)) (lf 105015911276699) (lf 5704933395) (lf 1957999)) (node (node (lf 128105521160329) (lf 138551351017536) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117047) (lf 121510733439131) (lf 2007251)))) (node (node (node (node (lf 1122313) (lf 68726725247036) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 128658162139236) (lf 15772016811) (lf 15772016811)) (lf 35738221944865) (lf 68725718605853)) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 647239) (lf 59930162520101)) (node (node (lf 6241394717) (lf 3178833) (lf 6241394717) (lf 6241394717)) (lf 35737953558569) (lf 1695823) (lf 1062978719843958954)) (node (node (lf 1017911383730471076) (lf 109961363914776) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 68723839311917) (lf 121510330785941) (lf 132507192090799))) (node (node (node (lf 1417373) (lf 1139544861982818492) (lf 1417373) (lf 1417373)) (lf 11879686315) (lf 141300197695665) (lf 995415378645057692)) (node (node (lf 12215107735) (lf 3162395) (lf 12215107735) (lf 12215107735)) (lf 417811) (lf 114912455598217) (lf 134705812644005)) (node (node (lf 1302559) (lf 3309935) (lf 1302559) (lf 1302559)) (lf 106115288719513) (lf 14966972619) (lf 68727060930605)) (node (node (lf 3691372583) (lf 131952670539816) (lf 3691372583) (lf 3691372583)) (lf 1135012671898615964) (lf 9003002017000365523092) (lf 62129789829168))) (node (node (node (lf 1187857) (lf 140203773386943) (lf 1187857) (lf 1187857)) (lf 3154468903) (lf 3615931174303144902723) (lf 69825364451407)) (node (node (lf 119307817394325) (lf 3309863) (lf 119307817394325) (lf 119307817394325)) (lf 32989107339300) (lf 58829979639883) (lf 60479716769830)) (node (node (lf 12819095707) (lf 16107044871) (lf 12819095707) (lf 12819095707)) (lf 2287666513556575436826) (lf 114912858317001) (lf 132507057823949)) (node (node (lf 128104447402149) (lf 119859250413626) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672815) (lf 1794139) (lf 9445818464107210014928))) (node (node (node (lf 5570256915) (lf 3195139) (lf 5570256915) (lf 5570256915)) (lf 8781505959783715651750) (lf 125908377215173) (lf 6308986912)) (node (node (lf 10404224882845128286226) (lf 3162431) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091735) (lf 6241787981) (lf 61030076801099)) (node (node (lf 106113677910173) (lf 14630469649) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 6107586627) (lf 62129856929839)) (node (node (lf 8560118005452542083208) (lf 125357748158536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 122610245001371) (lf 2023603)))) (node (node (node (node (lf 9740205152083120300038) (lf 141304224719037) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 292768064398032928) (lf 8389369933)) (node (node (lf 2080579607) (lf 3244303) (lf 2080579607) (lf 2080579607)) (lf 106114751766697) (lf 44535120453701) (lf 59380406698020)) (node (node (lf 3394471143134332141588) (lf 3244381) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 3825655833) (lf 7449747535) (lf 68727060930667)) (node (node (lf 6778331173) (lf 128653061865496) (lf 6778331173) (lf 6778331173)) (lf 95509714830349899919622172) (lf 121510599237781) (lf 140203773485231))) (node (node (node (lf 647185) (lf 8523726910) (lf 647185) (lf 647185)) (lf 11879686309) (lf 9445602264933595545776) (lf 778331)) (node (node (lf 18143619768329) (lf 3178785) (lf 18143619768329) (lf 18143619768329)) (lf 12550856883) (lf 128107668971721) (lf 9003074085041039229124)) (node (node (lf 6375612447) (lf 3219847) (lf 6375612447) (lf 6375612447)) (lf 105565532897432) (lf 16040845519) (lf 110016824881924623630434348)) (node (node (lf 100617059377319) (lf 105565330604086) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244511) (lf 5570617367) (lf 132507192107241))) (node (node (node (lf 663569) (lf 1153061708313116862) (lf 663569) (lf 663569)) (lf 7449468967) (lf 46734412128323) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3244331) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32989107224596) (lf 12175328519692063703115) (lf 132506789388457)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 941365585509941392) (lf 139104127590605)) (node (node (lf 128104447402121) (lf 138550948364346) (lf 128104447402121) (lf 128104447402121)) (lf 96114251527134608588390430) (lf 3468402267056396386330) (lf 9445818464106941382832))) (node (node (node (lf 46730922074131) (lf 3260675) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 125358554284229) (lf 1859683)) (node (node (lf 120407194837147) (lf 3350935) (lf 120407194837147) (lf 120407194837147)) (lf 135801968320663) (lf 7315628109) (lf 495455339819909162)) (node (node (lf 864779649745649808) (lf 15704342545) (lf 864779649745649808) (lf 864779649745649808)) (lf 4362575931) (lf 1744981) (lf 69826572574799)) (node (node (lf 58827026571307) (lf 139651399532616) (lf 58827026571307) (lf 58827026571307)) (lf 140200551833775) (lf 999920078253801626) (lf 1108019663920054450)))) (node (node (node (node (lf 109962438246537) (lf 139104664527069) (lf 109962438246537) (lf 109962438246537)) (node (lf 7315234859) (lf 139654083887216) (lf 7315234859) (lf 7315234859)) (lf 106115691389105) (lf 105181121517887267174711324)) (node (node (lf 3691175955) (lf 3178773) (lf 3691175955) (lf 3691175955)) (lf 7084346957107568115856) (lf 43985364631620) (lf 130307766132963)) (node (node (lf 14832345243) (lf 3178861) (lf 14832345243) (lf 14832345243)) (lf 3825541145) (lf 6375989319) (lf 59930565189709)) (node (node (lf 15369314469) (lf 100066832859176) (lf 15369314469) (lf 15369314469)) (lf 139100906021037) (lf 134705007206597) (lf 1144046262788145326))) (node (node (node (lf 9961593105864873607174) (lf 141304358953183) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 9445602263833815416992) (lf 778319)) (node (node (lf 252219172996694024) (lf 3326241) (lf 252219172996694024) (lf 252219172996694024)) (lf 3825623061) (lf 7969930299079227113608) (lf 9003074083391570215076)) (node (node (lf 4228112407) (lf 12214255623) (lf 4228112407) (lf 4228112407)) (lf 34638710399027) (lf 62127843434573) (lf 132507057873101)) (node (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956087) (lf 5503500310) (lf 141303419363537))) (node (node (node (lf 1712273) (lf 141304358904001) (lf 1712273) (lf 1712273)) (lf 12819243183) (lf 55530505183301) (lf 139652943790238)) (node (node (lf 7969822190145161576584) (lf 3211569) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 119860593524939) (lf 131957033566376)) (node (node (lf 2214846489) (lf 12482723857) (lf 2214846489) (lf 2214846489)) (lf 103916399648939) (lf 1728595) (lf 8855504637150434525356)) (node (node (lf 128104447385737) (lf 119859653066816) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 122610379350227) (lf 679987))) (node (node (node (lf 1946361877) (lf 3178761) (lf 1946361877) (lf 1946361877)) (lf 62126769446957) (lf 4899528771) (lf 876643)) (node (node (lf 119857371906203) (lf 3293509) (lf 119857371906203) (lf 119857371906203)) (lf 9076626847213796245654) (lf 15906480331) (lf 131407546245291)) (node (node (lf 1400997) (lf 16912449553) (lf 1400997) (lf 1400997)) (lf 4094124077) (lf 51132995510293) (lf 7449960495)) (node (node (lf 1342130966160048171) (lf 131955623329876) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 9371810785588751548574) (lf 6241869909) (lf 138554908639444))))) (node (node (node (node (node (lf 188423) (lf 8389492828) (lf 188423) (lf 188423)) (node (lf 15772000427) (lf 131956025983066) (lf 15772000427) (lf 15772000427)) (lf 35738356260913) (lf 68725718605909)) (node (node (lf 117108525703317) (lf 3195149) (lf 117108525703317) (lf 117108525703317)) (lf 91882494649641645356941328) (lf 5302181955) (lf 1925347)) (node (node (lf 6241361947) (lf 3260747) (lf 6241361947) (lf 6241361947)) (lf 3825655849) (lf 15906480325) (lf 1071986469458690250)) (node (node (lf 1859751) (lf 100065759117336) (lf 1859751) (lf 1859751)) (lf 4362575917) (lf 121510599237843) (lf 110621361578709332567638062))) (node (node (node (lf 1286289) (lf 1153060609204256956) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 141300197728441) (lf 139103053766813)) (node (node (lf 10604445847) (lf 3211543) (lf 10604445847) (lf 10604445847)) (lf 1466419) (lf 110514274869385) (lf 130307766132933)) (node (node (lf 14832345237) (lf 3162479) (lf 14832345237) (lf 14832345237)) (lf 4362543129) (lf 14966989007) (lf 62129722662989)) (node (node (lf 30239724216359) (lf 119858042454056) (lf 30239724216359) (lf 30239724216359)) (lf 1135012671898730668) (lf 8117540287063797563540) (lf 62129856716849))) (node (node (node (lf 1695903) (lf 140204310388959) (lf 1695903) (lf 1695903)) (lf 3288719399) (lf 5033746499) (lf 6376087631)) (node (node (lf 101715094462601) (lf 3162407) (lf 101715094462601) (lf 101715094462601)) (lf 4094107669) (lf 1663051) (lf 7449665575)) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 7583965261) (lf 139104127639757)) (node (node (lf 252227970163589128) (lf 105565599039546) (lf 252227970163589128) (lf 252227970163589128)) (lf 69823216705591) (lf 14564360344) (lf 141303419314385))) (node (node (node (lf 1812127763) (lf 141304157569216) (lf 1812127763) (lf 1812127763)) (lf 12819226791) (lf 11953940565911115702338) (lf 6376005665)) (node (node (lf 50031738724379) (lf 3244349) (lf 50031738724379) (lf 50031738724379)) (lf 279253966913847318) (lf 6241755211) (lf 61030211084331)) (node (node (lf 4362346521) (lf 13422960712) (lf 4362346521) (lf 4362346521)) (lf 105015911211163) (lf 745555) (lf 7584211051)) (node (node (lf 6789194545579406164104) (lf 139650862661696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 121510733373595) (lf 2007219)))) (node (node (node (node (lf 40134926082057) (lf 68726725247036) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 131956697071716) (lf 129205167055019) (lf 129205167055019)) (lf 292768064666533936) (lf 6241820749)) (node (node (lf 30238247673875) (lf 3326221) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 1638599) (lf 55531981545509)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (lf 35737953558553) (lf 5436465227) (lf 1071985919098699946)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 117112149942421) (lf 140203907735759))) (node (node (node (lf 1679517) (lf 2089087) (lf 1679517) (lf 1679517)) (lf 11611234469) (lf 141300197695649) (lf 1135028616763637916)) (node (node (lf 1253401) (lf 3195163) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 2214846491) (lf 3342703) (lf 2214846491) (lf 2214846491)) (lf 101717107875993) (lf 16040714443) (lf 68726792429645)) (node (node (lf 10846928735012546469894) (lf 138549740404776) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1564735) (lf 9003002018649834291348) (lf 508967238280806448))) (node (node (node (lf 139273) (lf 1153061708850118878) (lf 139273) (lf 139273)) (lf 4228243499) (lf 1613893) (lf 69825364451359)) (node (node (lf 119307280490633) (lf 3326247) (lf 119307280490633) (lf 119307280490633)) (lf 32989107339284) (lf 58829979607107) (lf 6577242150)) (node (node (lf 14966579355) (lf 16912449543) (lf 14966579355) (lf 14966579355)) (lf 279256166205636650) (lf 132505178595533) (lf 132507057823917)) (node (node (lf 97318121824393) (lf 125356808634426) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672799) (lf 52233044189267) (lf 9445818464107210014896))) (node (node (node (lf 3025491222364862709779) (lf 3219847) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 125908377247941) (lf 51683221176352)) (node (node (lf 10404368998033204142098) (lf 3211583) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 135802102669479) (lf 7315529805) (lf 495455339820105802)) (node (node (lf 106113677910169) (lf 14630920282) (lf 106113677910169) (lf 106113677910169)) (lf 846779546229620890) (lf 6107586579) (lf 8523751535)) (node (node (lf 8560118009301034123400) (lf 128656283091016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 120410684874907) (lf 1859795)))) (node (node (node (node (lf 110512261243017) (lf 141304224653533) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703019) (lf 138554169589866) (lf 3288703019) (lf 3288703019)) (lf 292766964886405152) (lf 8389369885)) (node (node (lf 3691192343) (lf 3260687) (lf 3691192343) (lf 3691192343)) (lf 132503030833321) (lf 40136939708425) (lf 55531914428452)) (node (node (lf 10805813403) (lf 3277149) (lf 10805813403) (lf 10805813403)) (lf 4362543145) (lf 5302214727) (lf 62129722712141)) (node (node (lf 6778363941) (lf 131951596797976) (lf 6778363941) (lf 6778363941)) (lf 106115557187757) (lf 134704738771141) (lf 1144046262788374734))) (node (node (node (lf 385055) (lf 8523595838) (lf 385055) (lf 385055)) (lf 12685025453) (lf 9445602264933595545760) (lf 6376087631)) (node (node (lf 18143619751945) (lf 3211553) (lf 18143619751945) (lf 18143619751945)) (lf 1499315) (lf 119311039013001) (lf 9003074085041039229092)) (node (node (lf 2080595991) (lf 139271) (lf 2080595991) (lf 2080595991)) (lf 101717040758936) (lf 8781650092566125297862) (lf 110016824868412175078228012)) (node (node (lf 12282355879) (lf 109963377180726) (lf 12282355879) (lf 12282355879)) (lf 69823350956091) (lf 6375923735) (lf 132507192107185))) (node (node (node (lf 1187977) (lf 1148553160883421374) (lf 1187977) (lf 1187977)) (lf 7449600047) (lf 55530505150531) (lf 140202699612319)) (node (node (lf 7969714099905612644488) (lf 3260715) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 120410416455883) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 1080978823360118928) (lf 139104127590573)) (node (node (lf 97318121808009) (lf 139650460008506) (lf 97318121808009) (lf 97318121808009)) (lf 96114251522628260181950494) (lf 423388948615282714) (lf 9445818463007429755056))) (node (node (node (lf 1946329107) (lf 3293443) (lf 1946329107) (lf 1946329107)) (lf 62126769446959) (lf 125358554316997) (lf 827491)) (node (node (lf 120409073885339) (lf 3178821) (lf 120409073885339) (lf 120409073885339)) (lf 7010591510958326464662) (lf 14027432139) (lf 486447590205374506)) (node (node (lf 864779649745617040) (lf 15704662122) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738222026797) (lf 51132995625029) (lf 69826572574767)) (node (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 990912328639266970) (lf 16980549861)))) (node (node (node (node (lf 368669) (lf 139104664527037) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 139654889193596) (lf 3288703013) (lf 3288703013)) (lf 141300197744825) (lf 121510733455565)) (node (node (lf 3691241495) (lf 3195157) (lf 3691241495) (lf 3691241495)) (lf 8855234388183685070992) (lf 40136872591368) (lf 128108474425541)) (node (node (lf 10805813397) (lf 3195245) (lf 10805813397) (lf 10805813397)) (lf 466985) (lf 7449731143) (lf 59930565189677)) (node (node (lf 15369347237) (lf 102265856147496) (lf 15369347237) (lf 15369347237)) (lf 139100906021021) (lf 121510330671253) (lf 1144045712696787118))) (node (node (node (lf 1302673) (lf 141304358953151) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 4765294659) (lf 1040479)) (node (node (lf 252219172996677640) (lf 3178789) (lf 252219172996677640) (lf 252219172996677640)) (lf 4094058533) (lf 8560226109437932765320) (lf 9003074085041038983332)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 34638710399019) (lf 5436465225) (lf 132507057873069)) (node (node (lf 26940786663433) (lf 128655075131446) (lf 26940786663433) (lf 26940786663433)) (lf 69823350956079) (lf 6308806678) (lf 141303419347177))) (node (node (node (lf 1543675923) (lf 141304224686273) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 55531042054213) (lf 1144036915530023070)) (node (node (lf 7969822190145161560200) (lf 3244337) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 128656686547147) (lf 128108407095464)) (node (node (lf 4362346527) (lf 12483436602) (lf 4362346527) (lf 4362346527)) (lf 103916399648923) (lf 696403) (lf 9298240007368015970476)) (node (node (lf 101716705222793) (lf 125357211287616) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117051) (lf 122610379350219) (lf 6577340466))) (node (node (node (lf 46731190542357) (lf 3211529) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 4899528771) (lf 811075)) (node (node (lf 119859250954395) (lf 3342661) (lf 119859250954395) (lf 119859250954395)) (lf 9076653869361651826838) (lf 14027432133) (lf 130307900137643)) (node (node (lf 1466533) (lf 16912621692) (lf 1466533) (lf 1466533)) (lf 4094124061) (lf 50583239802948) (lf 69826438324303)) (node (node (lf 11745468587) (lf 138552693194836) (lf 11745468587) (lf 11745468587)) (lf 9371810785588751483038) (lf 6241869901) (lf 17114783927))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b243eb81a5090a259c36c8957032a06ac16a895b01020be418080c912a524062e587f912d61fdc4b989771272016c02c804d12020dcc41088150736257c1558bb317720c0c21d83af13060aac4bb87f712e619e43fc896b0fca0d4455580e112de20dc31985f2977319e43ef82cf059a15942b1857b0106065c001869310d21c744358bb5910a00925d9c6790fc22ed45d98850976b0aac3f2805b00b22ed41d78bb8976b0aac33c805b00b20d440708bb5177310ec18182cf059a02040ca89530662255a5dac84d0be62aac4b7490192ee172c48087f912d61fdc4b98bb50cf22ecc3bc8982976f2de44b34bb5875e19e441a898317670f7c4af8bb185562e962af87de973f19e436449018fee25cc33c87e500b6016421c881310b6217c4c1897b0e261da43778833098e18cc31c8b9e8b971f9c4bb804d12fe172c4b587fb12e619e438d88071012180430a861706e60e441c58381004a258c4af888510d622444808ba506d207cc37b86f10a3613442208692974f07ac4ab4ba5927201341d783df130620d441b87810efe191401e4b9380b60164181830b08660f644ad45cb972625dc4bf85750c222e942e589671702258c5d3898312ee1f9402e805b008600ac40387110e2a25ec36987d10eca20cc319863912de2eb626f85f0974f25dc4bf8611175a2e9c5d7c37310152eb61ef895f17570e044054ba780b6016421c885d16f625ea2e5c05b00b2013424985cb100e202c5c087150e421c8c1b983930702258c4bd802512be22144358891174e260c42e8ba987be10e25d3c7791272016c02c804d106a20cc1d781410c8610cc01e832d079a256a5d2c97f12ee25cc5d1c71b174318444034a2f945e221a5cfc5f112dd2e761568a5097370ebc1b44a5190d629425ccc967172f12142dc4b958e36201a5c9c02b004e164c3184b9192a62e3e2af8b8a971b2e0c4ad4b8b810216025c4c7d712f52e1e3eb8b858e22201a5c1c3e508752e061c5880a96ff1d945224b7d81020b3a5bdc715100d2de622f869296ef1fd45b585e310492dd64998900875313e423b43a7875200b41d34b738ae217ca56cc7f910be2dc4569875115b12dc63fc8829104e18ac58a4ad387462b4a5b7c50309fe1ad25b6c32b05f12dae54984dc96d314142384b678a0a11da5b1cb5f0eaa1d5c5b14b6596be1d4c3a88b6394c200cc5b0c3a310512d7e4128827074229825aec31d001e02fa5adc14502a210e2530c62714c12d6629785230fa92d5e3c785510fa92d561f2885295ff048c2848afe96a70a6c21a4b518eca20d25a7c7110d692d363b28832969718d43364b49878e2bca5a3c23b00652d161de88348f5f1c443d74b438c7e2d061de8836967f056406e4b3d807a0f44478c897125623c259dc3b7106d2ce64148b3786e60b5259ac67d14892cce34187f49663229449988b49603144c580487b807a21ec44d4b2f882a1e9c3384b2d87020d42595c5490ce12ca62b386350bad2c9e3f88708964b1f742c14b238a92128a590c6330ce12c7e1cd8828963b1d340194b1b8f0620ca58cc64310712c5e3a887d6962b1d4457f4b138ede2c4633b86c8961f1214586c6770d9d2c2e1ec8ae696130ad41f7836a960f1e1441a4b0584ce012a581c6430ce22c0628a883295ff1d4c0194afd88d2169257dc2af05c122b649988ac95f318cc41b4af7906e148441a4af5807a03bc44988af926a22ba578c2b515e12bce31f883695e30e6c1b54aef875e20da576c5b90a3e20ca575c77510652ba614d843a95cf0ad417d4ae587160b52571c67d0d952b862af858295bf0dec4054add8eae00ca56dc63310652b66314882495af0aa41684ad58c7220da569c3a100652b462ae87de959f1dbc41a4acd8c02202a565c4830d912b2649888ca958f216c4124ac588da1312561c741104d2b0624685b90a421b2255fc47b0b712af633e87de9577121424f4ab98ef220d2323c5670c8e12342dc48d7916624ac46b4ab785560e041664ab58cfe2ace2b487de860f0aa418382d09563117c34b4aaf8cee1a52556c72b0e5a0092555c5610fbd2a4e27d8a92955309140fd4aa7920224cc47b4aa58d761adc283874f00652a8e108870e954319e438986f0953f19e438d86ee953b19e437c4a9b89fa08cc0194a9984160dc254bc4fd0bed2a5641487e706d12a4e27e882495231fcc1af85f2951f08041b64a8d8fee2a2e34287f495131e3c543c859109d2a1638986929507027c04e8a3295031c4c53fc7670f5529f60c782cc94f7063c35e4a79877200f253bc07105a129d61b581550be529ce1ee836a94e3025c1714a6f83560b82536c5090e0d29ae413883b0fe929a63f0884e8dfb1bf4426884106d61f9c4134a6786d61fb44284a658cae19540254a6380f61602525c003032e292a530c6250065297e1cf8a4094bb1c24387823f09fa00ca52dc89314b3009452bc86f110d29563b386ca94a721ac03d8a5190d2000a527c083149b000c525c02510d229264998884948f2244499890c948b12143644a4390f62442520c7490e8e00ca51fc4db0caa17c251ec7f9105928ee1e3883494731c9451bc38b101128d61b385f2946706b4518c003007a21b449a8892945f21bc516c893007928ae15787de94530cbc06e4a27936a2896192899c94470c2c18d89b49443046407d803f0065) (ReplayFast.packedGroup 6 0x173431985fb05720adc4af886b92b6157c49c804d0b7616e42bf8c1700be027c21f8083000621a4438886b10e622d445880ef189e10140b4866c989f256c4b183b116ef0dd41a84823989e1fd431985fb18be1a14319896b18c6259c630885b1722157c02d80590b8e319462186dd066210ec21e884d10462dda632c97310b619d402c80570b2a319406a832d18d3256c633c2a90fbd319602d8059007e03245c180ac98bf317c3fa4c638abe2e5a630c05d00ae010c015849108ee12fa62fc96b12c6157c2dd85b9182e15fc335866d00be10fc27581650d0e25dc49c804d0d0a000c4b988690d9a21ac55788850e3e009262bc07101ae312e0408952972325ac62b85fb1722016402b8c4a98bb059c3364c5b832a0b5262cc47b0979315e046896b0abe315631985ba98a7157c2dd4c4b9896035a628c37512bd313e2ee802b004e18b25dcc6791771313601f802701f9312e0388c16989302342dd4c47804e022a622c0970b752dde4128043188a06240c58b770e0d3116021802b0e16177c26e4c4380ba016c3c4873b0fa5310613f87ac987f117c2bf4c3d8eca1f4261dc55f0afd30e63b48832986f11ec25f4c358cf230ce38986948b2b25dc2e586cd0b2a01c4616897f12d619e460b86950bf630ca2cacc2d12fe19e42ca869518671c44389897b182a260c618c63f184130be1b9882c985b19e4615c71b0d2930a60ae8670984f00942688b75110930961578ba4984718e4610c7791065307e3668977183b19e434a4c1b89be17e260cc859104d305e2af8580982b21644124c138ef21b22608c45f1645303e2a487aa981b15243d94c0b875e0f1c21c8c098736257a603c7790d951b36366819512ad301622e86929807114c600c47d093d2ffe2b48a5097fb18cc2f84bfb812e2fa25fcc56b05661f7a5fbc44f0b592fd63888a3c97e71c6c4044bf183561b3a5f7c58317db184c5f5c5630aca29325f4c3b105c52f9e33c871d08c21a4a5c4c05d00b61c443898b8897cb19e4542416182c201f405c4be3800623245f0c93510d92f7e3b287a71642215a5eec16514b7296c01e4bdb86160b92524c0251492231a5ecc225043e105a5ebc09717ab0aa41724bd1812e0b92366c9770cf21b344bd87130ece063c34987ad043e06ec49c805b00ae013436586c90f561eb40d2843f09d6125428881e706062f44437886d110e23e4001802508c60ab403c8565059e044c2c04bd1848e24e402688931192237401e81af05020eec04f88cb85520b8a366c18f12ee19e4366819717a2260c3bc81bb1272016c02b804d0d961b240d281eb0db2259c23f8483106620d41298141007a224c44a886f10e621b446989031196000c0d782ad078e1f7c0fd856f17a71be437884e909a12f4642c885d12fe258c5e5c71b146d2d163bc8b449793057c1dd84148d9b25dc02e805b0d9a1c443e987d70eca1b645e44b8d80b6016418d830b171a258a5e4c9670cf22912570c07d059d24060408ae08d9b063c4bb867900b6015c34986cd0606079c0d286cb12ee1d943bc898312022efe185895a92031ffc42883e50636258a366c9770cf2063c22786cd12ce016c02b890103ce06945db490192ee19e40c7844f0d9a259c2298a4512022ede24286ce97670dd420849018ef2260c3bd877d0eca24044ad8bb30d8e1de44c1877b0eca24e402688550c662a0c2df4bb3875e256c49c804d179524060dd893905ae1ffc19581af10a2258c46483af07de21bc4af886d05560dd41a8800300c20b3a047c939009a023c0498a328d9b017402d80570db21f540f584bf0eca069423d86cc8b9725dc3f087e70b961fdc4b9890112c62ecc5df898317922edc4ab4bcf8eca2f360d286ca979319e402e805b007e009c0ca8aaf0e221c4c4bd88590fa620ac3b286cb0356256c5e1895f07de0dac42985e101f92f0e18d82ab06ea0b325dbcbbf1306172c3fb897312ee19e43fc896b00ba016c5e187650ece25ec42c87d30faa1c4436c8bb69787172c3fb897312ee19e436586c900b6069402b89770b961fdc4b987f912d624044b1831b08f62f240c781e7178619e449c804d0abe2b0424585c7065e256c5e5c2a915060b8a5e4c67900ba015c557869715621c4c227896712f61b6425f4bc7831e1c445574bc59506256a5e1cbbf1306172c4bb87e1075e2f0c3b2876710a221644bd4bc3875e172c48089630fee25cc5d989770cf21fe44b587e71272013436586c9034a2f0c4ad82a907620eec3ef895f0aca158c1b48a3303e6145c37c4bc3875e172c480896306361fe44b587e70fc20c0417c808d0192254c040816701712f063da882a977f172c48089630fee25cc4bb86790fce1f8449c804d0ef21b2c3648833106a0694129851d02820ebc1de803d12b6225418082f910e603244658339037606ba5dec765177718fc4194bb98e262de25d9c5cb009a24e44bb87f712e61fe44b583730fc21f9c48089630636205440f8bb313062ee4154895b0cf2017402d804300821e7c3bc87d30d9620d44bd81a5075e1c4c3d682f906021a54205808d01920b0c05c89529767172c3fb89730ff225ac480896306360dcc0148027074a25dc49c804d17660fbc4ad82a917712ece3f087e70b961fdc4b987f912d624044b1831b06e6205440f89770cf2017402d8043008221443b2879b0d96)) (q (ReplayFast.packedGroup 6 0xebc17a88569a0701343338165004a1ca413e87b298fb01c4245848d104624e402c8057009a17ec04685b700be03543368303065e057c4ad82a914661b2c1708765075e0ec463e8854978b01c44b9848b091a19dc49c805900ae013431f85bb0cd6023402f80d51a0625ec36e876f065e2f143654d03892624e402687a10a9629444864c0b869218842fd8cfb0b8a171c4b5855f00ba016402b8d03130618fc2bf85bb089e023425f858100e20354196833112b6302c36e4d0392e619dc02e805b00b2015c42d8cff0b02340c2bf8071089e12fc36e8331087603545c183af011a232c4ad4d0390b6310c2e586cd0d2a1c4460c83730736257c680c2ab059933fe42d8b8c99f725cc67d896a99fb02342de4cfb8abe017402b80430afe113c22f896719f3124425e4cf787de0c0267ac2a914e133ce13f87b2993b017402b847b090a3272678c5e30fe933be15a830099db19dc6324ca3875e328a667c67d0ef221ca605c98310be302c4c18ccf106933ae154830b05c533a604688ca814b0ebc4ad805b00b20f1c1de895f12c60e6c21980c9014930ce4118c3310a532ae1e38cab0762260c42d896299cf02042c24ce588be127265ec7650e1132d622f8584995f0ebc41a40a5807e029263ec95f102630ca317c76712ed0d26013802b0c5a32d44b7882300ba016402b85fb0c5e0d244bd8cdd1306159c31a8c79195e259c4a985b90b7611ec0468c7c973306541684349996a25bc1a485670c6a2e64634c05d00ae010c55fc49109850d2655f89730cee18bc4b78349197a159c67289830ffe31a21a4c62f12de17ec40d881710b20d2265ec62f12de208c65e8ce51306213c3b28abf12e619dc3178cb512de208c02e805900ae17ec364847b090a32bc4b38953097a167c06f4ce58c7220cc667c05d00b6333a65ec62f12de017402d8cbd130618e44198ccf8eca1de43e9873b12ed32f665e895b0c5e1fe44118029004e214c4278cad07de1ed46674cbd8c5e25bc6728cbd1305339631c88371682302c4b14cbd85ae18bc3fc896f1046214c42787b5104e106419986d91979302e02d8059181518be013802b0c5d338e00781c499c3003c24f46a18d421fd266fc567172d0d264c186490ace0d2262fc5670c6a16e2436c17f0d790d2643685d7106e0a9c07083af0692317a55fccb512de009c0158abf0c592b1602e8057158933763b78cd4957f017402b85670c6a2e5c4b3846d157e12f266dc48519b3152424e4cd78c6a31e266ac6391065334e1db883499a30aac1674ccf874a209a666c18f1785332e4bb87130d9a3072664c2df0da1331e1718a8305c1225644a803c998b12142de4cc38eca323c5224b8d86062e32660c08d01a932fe04b8c52996b25bc013802b0c5a18bc65a85c3197b259c65dc5670c6a2e5a65cc74b183132d665a898312a6208c2fd8caf8ace18d4622866d12b6059c3ff8cae996b17ec65a4cb78daa255a65ac9530b92124c57986391066095c2b38939009a19b4335815d160200f44498891126a24cc481890d0ba616e427184470a9630e42694cb38ace16ea658c3c7106d32be4b18cad90b62d52655c05b00b20ebc1d8843b12c532a62b386350b75327e2a48672970f30cc1ef8b86993b12f44b34c339866216442e8b8792fe2e1c4b14c33993a17ec4bd8c9f0fd21fb41b4836b189a32a44bb867d02fa2dec4bf88170c4225ac2af857f089e1af44b986cd186532a664f8c9d0fda0dac3f4883b189a179c383881712fe329e3888ca58bf6201a64fcc9d104600fc013885705720dac07e85e5193e1fd2651c08d05c532863928692993f010c02086870f35327640d897f19370dcc648c5fb1015322e04685be90d71c4435b48239922258c64585fb104625fc5d5895f07be21ac4bd805b00b2010c01f865b0bbe201c4058c830e221c541b9897312ee10e434188410e0d31f663e80d699332ebc2194c91904625fc5c3c5fb170121ae4118c8b0bf62e1c42e886a970f17ec645882312fe017402d8b87170a1f4a5c3c97f0eca1e246478977170e1b24403848519212e1e5c3897e992f0e044064c9583560b92649c9770f121f4a648c71b12ce1b4c4b94c8f8f12323633e89769047208c021803f0c42196a645c043007e1982644c8070eca1c443e94b8780ba016c5c34c878fb61b2a642c3730865320e392880699030dec4af4c7f87b2257a63ec59f09792e0e02d805910b62e0a63dc7670cfa1b22551c687154531e62a4866a98ef0aa41664c7398e6105263ac3af10a131be0388c6e98e70ebc3b2885098e310243364c6f889e16aa636c195155d31ae22784bc98cb065434b47038e060dc2630cc4f0fa5317e1b5895e989f1c443494b918ede20ca53cc08105a121ce0d586ca90df0654166486d8ba61f7c41984c70cea1bb43b2870712ed208e021803f10461982435c97f1702258a411c02b004e18c44b58043007e196c5c885cd0bc221cc41187ed0ffe212c2e380af12b6157c31985fb1272013418582a90b7616e42bf8c1700be027c21f848d14660b84435800312be21b41b5886f0736224c53c896290e700fc021865b0bc2177c2e6896b172218cc2fd805b00ae1f8c2e587f7102620744108c430b8a171c383870d015e1bf44af82ab02fa060c63086dd03ce0cbc435482390462e442e380af12d60a9c01f80430cb6) (ReplayFast.packedGroup 6 0x29f40f84bdb9a9626e444d82a90dae25a44b5843302b20c2c5ef81f103de063c0d081a5059a0b44172810f012e02744c7808502e22284019893109c22224012839113fe216c3fb8755140220b431f85fb0cd9226e6a589b913f2355c44d83730552290e18582cd1afa063c0d281f105ca005c04b898e913727e46ab8d4b1372124c4b48945086605645ef81ef17b628046cc89fd10be27fc5dd863f160634ac57982570ce219b401e86151136290c2a54d99834a34e25edc85d17b627f26abc6d913fa355c1b9839b1aca27fa6abcd4b13721b644fe8493086605645ef8d6d17b710cc0ac885b17b627fa5efc00d002e263c04b831501792f6e3928aaf031e19dc349896903ce35e40d2876517be1b3c42b87b3091618cc2a3866d08c6185c47d89311112065c01240ab9a9626e405582a90dae0234054801706160b940d2819d03d902ae6a580ab085202b40a58bdb0fda0daa5edc0ab1a9602a400b829b13fa27e46cc8d6c815727e45ed8a011a9602ac6cd89fd1aae2eea6cdcd4b1b361e844304d9b8736366c2194bdb93f202ac0468d4b1372217442d89fd13fe1c94557818f03d206941548bda9aaf1d946ab8d9b828a02b2055cd4b0db227f4055842903c635ac5008d990fda02b40a5836a9b33352c42d89ff015a1c940a98d790eca215a055c6770db227f40468d4b1372101419d81bb12d225146cc8a0110b627fc3928695031e0aa418582e505c606940d681e7002e02ac0968d8f1a7d366636c8d979ad627f26cac76515b5364e6b384329b2325ac1b9839b07320e5c16689ff0066063c23588090d7f1c4435cc6b90fc61afa6c7c7710ee6363601e88f107a5362e6a9836a9b13152c523ca470079361e10883689b0b0dac6a984329b07221c4608aad033201f41684d8186e629f26bec373085235f26bfc71513f535f6166818f03d135ee3b78ada9af319dc34a87ad0d96063c6bbc26f1ae306940f34d6f8c02320a6a9c143022e05ca6a5c32b1ade0bdc0d28d530ffe28046a589e9090a1b3c3ec863f0b71352e6b889f90656354c3ff8a010fd20ad44b586d717761d943b7877913fa27ec14d863f0e7235243e882090a72352c6bac1590ce135c61958d6f05ee069433b8d71176e27a26b8cd530cee0cac6b782f7034a1ffc50087e9056a25ac69c86cb13fa1d943bc829b0db227ec6a4863f0412352c0ac86710a721f543e8842b0e7a0dac08b80329adf35c46a982f5011a0cac3ff8a011ade27f414d843b028a35d44f4863f1a6135d636c81ef002e029a6b9cbbb140135c66a982f5011a0cac3ff8a01056a25ac6b789fd053618fc4198d310eca27a436c81ef1aae005c0a2842b02e6045c1b54d5b9ab61b226b7cd530ffe35b65008d6b8ede2eea6b4c6930f56113c29c84bc9acf0dcc4044d658e4a20226b1c601100d358642888530a6a054c0254d5f8cfa27ea6aec56713ed356e3ec85bc9ab314e42614d5792d610ec219885f06e60e641cb89ff101200cc38885530fa135561958d4e9aa70cac6a8c2b51a9f06cc17c4d4d88d61ad26a5c96b087610cc42f8373073227fc019873d10161c1c30084d913ed35261b88369023629726a2c26104d2090c0d28969128a35143b884850d9e12843ec87db0b7a349c170813d1a8f004401e8d0310f935163d586cb0e2219d433e870913f5350e38887b29a83089c52c4b1d8d961b443ed85b705c91d6e3a78b1c8eb31d64018875a9a7f1c943d587ad155e150410f8d3d850234ee01e8d0311b534e633b876f0d9534de51d88351a6b0edc4da4d33805e00b43ae43fd8ae218844148b7307f717c411f811b152600ca17fc3fd008a0fea17bc2ff0fda0bda698c4850b7d2216445892b117622144998891106e20cc12b83cf007a2c0c28f81691a5f025c2df4d2d8c2e202c085866c9a570f3c694c653106d349e04b85bc9a4b18ac31480329a4718f433885110b713486213841b05f1347e0178031074934762a487670e2a1eaa68dc3e301460bea68cc9d106f6278268bc5030aa9345633b8b789a270abc688c3b105c1343e0ce86b69a1b1e441f888509a170a443c887d4987f158461f4d09846e0e92683c2ab055226ca682c4df0be9340e499889099fb049458a4cfb90ae213c63ec3df10cd249e499892698172ef44c14bf981ae11ec67e4413869218844b5855f12e624e402685fb0cee33ec2e380af082615fc22c85810d922b0436785bd0b720954541805f0c822f1601e80a1112e24ac45544138916123423d83490c4217ec4118cfb0b8a171c4b9867712d6157c49c805d00b6015c0268c0b12c615fc2278461097e16045e289830826216462186d90b961b344ab8695064a1c443e98c190eca0dcc36581a90356256c3ff8853075e0fbc208895f17f2057c51844138bf60d24310896b0abe208c67d85c70b8a11ec605896312e615fc230805700ba113c25f8581178a260c245848d0cee24e402d804d12f61b7463e85bb0c82104c36581a5010634140f3818f0d2a1ca401288851266224401e82770f62199c6814d0592720134197895b00f628ca681c1a50cee24e402d8057009a079c0c786950e521ea401288851266224401e825306361052209c071127201343b28773007a224c49a88871a0619cc3d187a7155e104c04180248827063c02d805900ae2f6411283030622104c06a81e712b6))) (q (q (ReplayFast.packedGroup 6 0x20244038393072218540124db984ae09541704a659ad62992517ca2f155936de03e8393059d36361e68a5a94cb02ac4f48a650662263c6a589b905520c0c202833b12d225142a4809705c60b941298db70c8218f46c64db78ce216fc0ae84811b1936d61c98db1101536ce53e86b89b6304441674daf8fba0b9258ec63f0ce12236012891b111929965328a011a9626e405589e912d225143b788330ca20aa41858485156a2c745418d5a9b5b19242b385b89b571f643494d9b8fe60daa532cd4b137202ac4f4896b10b627fc6a28a650fd21fb468e8d9a9a8b25a44a28765090a1b443648d5b0fb219fc2dc863d150529966a589b9015627a42a481bb12d6215c3198c790ce218040ac89f714ca0a3c219830b06e63514136820f1b4327ec6cfc7151011367630089f69b231f3c28187d49adb052421d4d698552025c18482e487a7023417240ab9a9626e420281bb092602ac1818331131e0f4c6b68a010c7e20cc0558331131e352c4dc82a907a606ec2028493060635b46b48a009b1719dc4fc4d738fee2d8a6b4c765092625a43bc876f13f627f414d86d90f9e1c4439c873b13f227fc33b8d690fbd35b6154833b12d225144178431012e0b9417182531ab612342458d6d02663632478c8f1007935b605e80b9002a01cc6acc87f17c32f840014bdf9b1610e247ec91b11f910c63b288550c66025c6c882e487a7352c4dc80ab05520cc44c78303012e0b9417183d31402367c5dd43d381560c0c6a589b905520cc44c7809705c60b9421884050676217442d89fd13fe171c6ce82a9012e0b8c172825313f21b5c0dd8969128a356c23d848b091a0f4c622856b146604cc5ef8d590ce10f4e41789690c820f4c6b688ef126a35ca6c1c4490fbd35ce3968d829adb25a46d04d3f8c022dea218c0ab0606352c4dc82a90662263c19d8d6d012e0b941718dab1ae6094c4c78097080a06ec4b4894510ba216c4fe89ff1a7e10c40998bde9b5720046cec40512d22514417885d1b3a27f26b6c0ab0606352c4dc82a90662263c24981bb012e0b9417182531ada35cc202896910ba216c4fe89ff0e4a36863d687ab1012151c1c9839114af0a040128a5711b935b604b87651ada28046cfc8311b231b1c2df4d6d92d2217442d885713fa27fc3198725188a1f646b44b27964e0da26b4c809100e1a4c1c983910c2a110c6abc02508c6222447dc93111f5226e124824705c110c633b840512d22514417885b1b3a27fc2e38d5b0e4a11ec6b441d7841e0da2055cd4b1372075c218898f06120aa436b80ab11362f7c0ac8d91086d226e218898f03ae352c4dc8309012e0aa417282e311360a6c4fe826f080a35b42e38da09137352c4dc81d70862263c18486d7015610d421d837302b22f7c6ab44319a9626e40eb82a90dae02ac4b5801708621fa43f0830b11360a546cf803308d636a60ce86ba9b4b0dcc1b44d9f873205c421b44318156005c6a589b903ae0aa436b896b0616226c14d828f052a27f42188d9f02e205bc019804b08d6153425f853310a235b26cfc4371b4636161b98d8180e20b3a44dc4351b0207c20ebc0ab13f2226c3f08d4b1372075c4c78097062a361414d89fd1b3e0a3c1378405067620041548da49b4f24d447c4d859a9626e421a843b06e605645ef82a9059a361417241d78156226c3f089f903ae0a6c4fe8d9f051e09bc6a589b9080a0cec40082a9061636963d6882f12d225144b5876510aa18cc53289f70ace16ec2dc809f0d8e363c1704d9f8e221c944ff8d798736209a44dc9f9015635e4137829b051e27f46a5889b137135e66a589b91af2263c04b80ab086a10ec1b9815905520c2416682e517be36160c78d709af327e40558d4b1372075c137829b051e226c4fe4d618e2627ea44dc6771ada25a44a2896b10a2214c3b2863314ca1ec436586c913ee15042458567150616ea218c0ab12d635846b641d7802e27e40558d4b1372101419d8969128a10d41b982a906160b340c781f103ce1b640d289fd05ca34e41708677013e363c36540ab9a9626e419d80ab11361fb46bc843108520dac6c282a9061635f46d1898f012e0b8c17288010dae0a6c4fe826f0fc21fa42028969128a20bc2e38d9f1b3a075c43587ac9b0b226c6bc829b13fa10c41378d4b137202ac19d89f91b0a0aa41858da3131e025c17182e5100210144b48945105e216c4ff87251b3a1eb26d1c01701a9361644d87ed1af210a41b58d7d8232022a6bccd4b137235e44fc86d705520c2c6c2898f012e0b940d281ef1afa2f7c0ac84329b0b1b5c00b819d03e135e66a5889b100235e444d87ed12d6217442d89fd13fe36143928d669af3352c44d801710021fb43f4896b10ba216c41d89fd13fe1c946bc87671b3727ec521c2111a91226e44d829b13fa35b46a589b90156226c52189f908520c2c154829b13fa10c41378405067625a44a2882f10b627fc6cd898f0b8e025c17282e304a636845ef816302ba0f4c47788f3126a246c4438899155a00f43d685150f65368641786d7067625a44a28d9f9b3a1ec46ad853908f6130a6cecd8f0d8e05042df4d9b93720aa436b801701aa01c4168818f03da2f6e0c2818306d1290e44d829b13fa0a3c1378d6d12d6216c4ff87250f5a1d9442b8a651ac627da44dcd4b1372226c36b82a917b60dcc5214d578552) (ReplayFast.packedGroup 6 0x1c6c4de4e2f8c02282a716c14902e538ae3ad803308de1af2714c26504d20632713c2111a8a1c22712cd450e0d388e29385589c1714c42484c078cfa301a69acd351c1538861db83c7136934d641b8cb11a69384e7098e1f94321c6c5094e1d9962270470dcc39137d386650c8a1d1c2f1d9c3774e15829e03ea709ca191c12284a708c59512e5383e33b8e0d8e361a4a705c9c7168226ca704c6790d2538067008a150e36283a32ec5350f3a011433046598cba011c32c4e078f721efc3834e0582a6029a701c1530159007602b801c861b0c344ce830f13090c36191830d130d380638a8725141937fe3008a029bfb37744de4dfb9322025c4dd4df98b56049c2d24af19046187c5784df7870220226fac29f047208b43844df3805e03ea6f8c6771bdf06ac6f6c7df0d9e37ae2da82e49bd31c1c49887629bcf1c246f2c17d0d7937760ca8ab695e3177c3118931006524d62b884d90bbe11cc2d2486f85560c5c437493387620c3420749318e0e08cc387492b82ce0c8c20b491f855e0ec41868a6e92370c340d581c7188a004a484c193155d241e1ec8af091eb09646ee4013809e004a008c04f002100560278014802700140094011800a004200ac0050029009647a8024800723d400148e391ea238a45ec8f51179233e47a88ce910723d4441403d923600f243bc91b10ed240e48d8908911724ac4454879925621e243ac92b10e923b6495890690e324c443848c39262230a454c9311151228649888a0910324c444048d3926a247a468c9351205231e49a88d2918324d4460489f926a227a452c93311d9226649988d0912f24cc463488f9266229201ec8990079222e44b803c804b223c01248899112009243cc88b0049000e43c800290ef21dc001487590ea000a438c87100052e7e3b28b9e9b1f1dbc6c74a83800e2a0a519c00914652d9642f8b64910b1a0c4424161863205826f1c7671669346e1968d1a850b014c142428380a60a0a143c053050d05a602881688503014c14040a1800e02820d7c009035d152e02a854a9bbb016c6ee4d1780ba345a621c859188532b63ff8cac8ab301742ac455b80ba156a2aac05d0aa9155e02e8556853f016c14f429d80b60a72151c05b05450a9602d82a482ef01640bb417980b205e2554c217155105ce02c81728543016c150417580b205d26a9c0591aa5378627c84de9bbf19dc33f8869800606644348933117d377611682a09bb7059c18c84109bb304a43188dd780620eb26eac01701b9374e3b488349ba3136c2f84dcf89b61c326e6c4851b59372e39d88269b93136c3834dc582e210f26e0c5350a4e1f526ddc7cf0a521f5a055c0ab07be28046d0c3af15e5352e26d853697bf36844fe4ac38fee2b0a57fc3cd10692ab631f8c38945f005c06f48938dfe17da448c117086d221e6df877f007a224c49a88871b761c8c3908024910b1d0c38384f90d6910c60a7836a815702ac5dd843081572ab44fe829b145e0cc4442896b015627fc1cd843917be209c57f882881572ab44fe829b015627a45178331131e352c4dc8303086222441b98dc11011224655689fd053610c444280ab13d2352c4dc843902b222426a2c73d0e7e00ca556c0ab13d228bc1988d4b13720c0c44281bb1a8a2ab26dbc20906d13636088880a945f10c44428d4b137202ac4f48969128a25ac51789fd053610d421d837307360e641cb815913fe00cc154830b11220b3440484e1044e34ac6df883516063632681cd03007928be6a589b9015627a4218888512d225142a482a9061635143d587b104de226c21a843b073605644ff86710c8628ba6a2c76f086128be6958dbf145d2c863f08852886302ac4f48a0116420cc44c78d4b13720c0c44282a90862025c64cc4851ab52ab6154898f080a25a44b585490f561ec4388826f0446226c14088dd126a221c55689ff0736209c5efc7e717bd2ab66db8aac9643221405589e919320e6c4ff8b210e2235144fe829b087605646e287650f122cd44fd4dc590aa1f4c31985390ce1351605589e91a9626e44428c99073627fc590871105520c2c1b982cd031e0e5c4b5839900661c9438a89f913f6351434188510e0e1f8427c86bc993310d421b826f0536056464c89fc964302ac4f48885164227f414d8d6708692c862a48c0d0f5609bc3b2843b10aa05645904c998a921ec43388a658eca18cc42a48859a9626e405589e9080a25a44a28a6513fa0a6c42e885f140227fc64c83030662263c6df8dc11b7618fc4424dc19b7e0aa469581bb12d225146e4883510660f34321803d112624d444388c11b8237144058391004a13bc2798673094602dc0cc82d09b930aa469589fd1122372432185150a3e19ac2508805016e0b3a6e4c2a91b721d943888dbf13fa25a44a2803d112624d44438dc11b8a27e440586d507221f44012853909e619ac24e88310d8e0b8264ccd4b137229944fe885f13fe02ac4f4885d14020a6c2028969128a2eec31f8d2d110a0aa418588911b7605646e28c989b8f05643394dc58c2a201401288f9844e0b32448cdbf05520c2c6dc87651a5606ec4b48945160600f44498891126a24cc44388f910fa36ec3888dc113f21b543e885390ce219cc4188615100a370c17182cf016600426e1c4a1094610fc2334dc18e5e1cc40124dbf8c2e36f61c9880a9b77)) (q (ReplayFast.packedGroup 6 0xdfc76e4273863e25f44a783b7106a20dc290864504e50ff619d83fd130626c450085710c421fe418f8829104a0fec1b9823f1e2a284c6b987411dfe0e921fec3fd12d626944b48945063e39bc3f087e70fee27e40ca8f1506e60dd41bf837d13b63c0c32286431e2620d451d83af07920cfc4dc8a2d1a06296446d8f1713f63c6c4fe873b1056189c5ad8a609e371c9c78cc5470f552d6e3d08299050a10e421a81c3065a06940b98b5b06013c5e33c871d0de13c4e4d287f713f225144b48ee1832a19dc63687851dc13a6e33c87811d353c0e18f87f713f23c541be837f128a25a4741c83707960f247714e6f934a18fc781427385560edc1ba82729443227c04243fd9d060c7c74187f90c4220a4412823f06e615c419d8e6f0c660ff45b985f10056010c5108f150b5a25cc3a08de09cdf3a0c3fc862110520dcc412833b106e0edc7898f151cde35cc3a0874b12ee30e44bd4e6f8ff225cc7378b65141a30e45074f15832a3402789c7f90c4220a4412823f0e2215c44b183a507f6046c09285f70b5a14b42278de10e82277c788c1950d353c3e1d18ad315263c3670a85f69d071fe4310857112ae0fec3198837076e26847378b651d0626aa785c76f14353c264be866d0ce213b4783c0251232187257ac25115e909ce1678351081e376c2088061020609cc782c085114222521fdc829104a0fec2f94f0392d63c0c4fc8d731676276a781c96b032a21bc4ed8b6513fa30d44fd8e539cd218943138e529e0329044134eff823604942fb85ad1dfb14b46f04efb8c26183c52c4ef9863e3b061558ec09def0b4477ac7d90af61a5a779c7d90d293bc63b78a3a97d706445f54eef8bfa15845c54eed8ac615945284eeb8c1e3b22774c56f10e13b9e59d89de9dcb1fe47374ee3832a19dc6368b1b1dc31a5c51684f314b13b7e16880710b5231bc2fd87d90bad3b760ca867718da1dbc34b84f31cea3b6e39a802512493a660ca8679063e1a5474c8d009db31da43d54ed78bf619aa637c69718de0b4276ac6810ada1f7a769c1a914613b460388375059d3b3e68188f69d9b1d5c4134ecb8bfe3b262a1866a9d8f056421c4ec58e961f325b7cb6f0aa93b0e13f840e9d830df475fc19105993aee13f892a8ddb1fec3a086ed1a4a209273bca150a9227ba376c7570ff61a0c41382310e121c342978b6a86830d0437686891c7e3aec4a88a011cee282a75dce3f1d753af62af8abc9d770aac75d8e4f8ace393a75dc9f71d73157c7274eb78d8220ca75ac9fb187227f2759c56715793ac643a88aa9d5f14fc52d4ead878e29ba755c27f062e103a754c89d01093a9e62289c09d4b1d0435a46ed868238fc3768a09143e3a7e2b382ab1c9f393c3ef46ed8ff638fc15586ed1416159c3ef86750b723a7c5e1818f0cfa28643a084850d7a3a8e23689f49d431fec35b86bb0e221d2c2368a1d13ea09fc6064e9f8ace0aac3ef87fb0cfa39fa74ec1370bb53a3e2e184ba8ddb38fc72786ec9cf71c6452c4e4f90661f6436085b88ddb0aac3fd87df0ace25bc41b8833076e2774737877914090d0671f833b1c9e0d045088a131406159c15587f912e225244b987df0b7216ec41b88330a3e112c09e83c9076e22544ef8e6f141a21c43768e7a86830cec72785751c7e3a3c50489af143e159c1a04e9b8d2a28b438e8a589d1f1fe471f82ab1d1e3a54505894712da269c4b7819510de0c7c4ee8e6f140a1a541668e99906e20cc3bf871d0e3e0dfc74bc3cb0792296a74ac2ab1d27159c3ef4e918fe20bea747c7f91c7e19e47488e8f134e25bc5028e6f10de2772748c7f9136221bc73f4e8f8cf21fe47478957135639bc74389a08683065443783409d1f21bc0ca87d90aea0d02746c37305990d0641b85b9068216ea745c6790fbd3a260428875114539ae0c9837704f207dc7354e87876e2bca742c0eb14993a0e61c89ac9d03229c0504341827a39d400583c91066147c4458d03114622ec74085d70cda039c1a04e818556180c2ff8bb506fa0b4c680805f063a021273fc983143239bc4f34e7d8a9212821a0c34102d20c746804e7b80ce176a73ac05500a219c2737ce690c5618a4729ca4115a6209a727ce4f139624fc4e789cd0bfa158431a857f08b21604041807b1ca339bc2eb4e4f9c9e394473d8e530abe39d2729c5611ca539ee31a8a029cf325bc0254e778556157c2fe87df0b7212543354e75928e25b44d38195063e396a739c2ab1c99125622585810afe01ec24a84eb1cc939c615587de9c8f391c0764e6f8b7604dc0768871116139b60988067020603b2735c71f045539a641288291ccf0e8c5204e6588ca398e52888f69cc322a444a4b318262039c07581691662028272fc1691cbb21e445d4e5b85561f7c1688d010cf6020c03d837d1cb329445da8e578c1e11842bf4e4f9c9e27e44fb8e558ace394a727c2ab1c9e158415585fd1ca625243ef867d0cfe305c2bf85d30c8e19ac03d84eb09a621c44824e538556392a728c63513ed393e5018e4d8abe392e33b87de9c9322d40b44e47915e28b2722c66d1606183c52d4e4386360c7c4d04e41863e0c2c4ce486f86ea21ba71fc63f0c6a282a71ec2030e1538ee2938531098538e62a3854114b538de4e889e107620d4271ac4a9095e1f42719ce33133a0ca44c34e33862a0c4c4c24e31937e) (q (ReplayFast.packedGroup 6 0x1fec34187070e1213640be80330d6e05c404386d3003a268c6608d309f37147c7ccc5bf0b7201ac0504f97927625541db83c907960aac1c08f97175636fc4048d01059e185411380730c7e21e45da88331166226444380ef03fa0d4a7cbc93b12aa0e045d58dbf1012340430a82271f1d3e5602f856b0b753e3e52c8f8f14593e4e1398f65063e3df27c8c53f0ce13e3e3218f3b16023e3630a8e5f0ce13e2e45d81689f131bac0fe4f8789b215527c2c46d0d713df65d585fb1efa0aac1c089691e2a15c44b887fb009e015416780710b5a113c2368f83894625927becf7d175618541c088091b7e0f241e585cd05563e0c00380051d823dd405e888d06a6199446c88330dce07f27c1c5cd1f032eac30a8dbf07920f2c15583811d823dd452c888d06a628b446c864303fa221c4194f7d8c7e3df47bfc00b000e16fa7becbab0c2a36fc7b84f7b8ff611b42d24f799d8229327b8c63f076e0f241e58f709eef15ac03385ba9eeb0aac76082cf10f201847b9c8b301dd3dc67b68f6f9d8229627b6c8b7145a2c040b486709ed704cc3364f69915a2ed27b3c2ab1d060b3c03d80ee9ecb3d841394aed8ca22bb27b1c65116353d863088baa9e77190c79d44559a0611545164f0f8ff2188441485711e1e0fea7afce390cd53cf641488270eae2982243cd03145a3bec7ad85810afe118422c8bb500f22f8203acd03145a3bec03a8f5b0b0101d603f807508ab2ed422a8be08697147c2dc43418cf62f82139c34104e60d2c4d78a1f090e3cf44cc4f5d9df62e2c7adc5630aca2f827acc66909453d3e34186b69e9b340c7a1ca2d112a21c45da8efb08a93cf6040831d12fa253c15585cd1d063b047a682d0890f26bc18f84869e3f21c409b88b101dd121e4d785cd12fa253c24389e5076e3c7c5e1448792fa3b04202894f015e121c7ad83c907963a0c79e44879d823a0c78f8f4307960f244188e44869709cc1a0834b090e26c27a5c3751bb53ac64f383b11389121e4c1898112a20aac2e6831f1e823a0c7608a131ae6279c1ba82cf00f6396c2438f2301de0d42243c31f0556260c4c089511e82284c6b989e706ea0b3c040807b1d823a0c1d883b3076a3ce431e855f0b7616e405084871d61396e45888b310e221e430784548697396c7a58e411c862bcc18183af06961f843f382fb1e3b0234789c63f18a50d2e1e483cb12ae35cc4d4893b12aa0aac7978f1316ca2d7c4d68711148226ac33c87df17ca1a5455087ab106615dc2bd82c51e3a0d2c33381151c713d2e18f8e5a9e93198c24e4f2b88be160a72dc2ab1e56101472d8f4f1d063b0416880811eb23d247a58f5b07960f2479ec63f1c8b3cf40b48e449eb73b047418835106e19143218f531e713d667ab8f41000a00240e24f57809e014c0e44f5581c217ca7a9c24b04aa070a7a8c25114b53d3e2e6819503223a0c7a48f4b1e9b3d0c78f883107960f2458d8f389e9724e46b989489e3f20dc3218645106a3a0c1558f1f03223bec3c28a2c9e9301346b989709e3f298c78f85630afe3cfe22287de9e3f21d443888b3112a03bc7a44e5b92aa255c49d8d7313523c7c2af8e5a9e3f255c6b989a91276255415585cd1e3a3d0c78987e51e3e18cc322864310623cfc2fd8efb0be628b40708f4984a20d5279fce830556298c7a282cb1e7d3d162c085851dda11845da4f1f92aa24ec78e89571ae626a47a18e83080a0aac41b83af07960f247228f3d02b205a404082cf06e610e47a2882b1e8e1dd43bf8f1e9e8f340c5168bb51df611842c24f459276255c4aa85fb14c219ac14c8e3913593d0e7418833106a191432183c91e73340c44a8a2d176a3bec22a8a6310e13cae79c863f1e553d0615581951dee396a531c56514c511562b184550afd3cfe1a88af5069d3cd62bf8675089e1af2795c2ab106e0f2c1e483b712c625844a08e831d82391479e816901023cd416882cf1e5606541b989df0fee20a279ec8b5116e340c77d8f3b960219aa79ac08105a206544ef87f71e693ce615585cd12aa24ec4d083b706ea20d441b86450c863a0c1678351069e01ec57a4f3780f6160a46bc0ef11ae07f279ac82706e62df2799ca0f0ed22832798c9e10ed2278a797c62716c13cb63d687ab04ea38e2795c7110c4e2984520875713c2277c794c6791e4f065434a4f258d0e081c3844f1392ae2d944d687691e253c8e1ba8f2182be104278fc9ab0e7626b278ec37d12ae0aac0cb821913520d3c6b983b713413c4e72989aa9d070aac1bf83fd81060b3a139c34107fa26bc50f82730c7e0c7c4ff87fb14223c541be837f143e25f44a78e829dff052421c42738c7e09ca5adc6f109d21be2139c9af16b628444ff89af063e20dc1e483cb10663be42e6827312fa253c1558f031dfe0b3c78987791e2e2c6c5164f17915e231c0fe835300c203ba789c83707920f2c419897d129e044408281090ef20d4c33781fd1602231c5164eff906e0f241e5837306fe3bfa781c7650ae225fc0c782d100e21de450b868302fa1c3c38484d90e8a1ac401986230b593bfe41b83af10662c6c4f2897d129e17345168d0314b222d43bc8a170d063a6435e87110e723c2450d81590a8e10e413787b29d333a644ff4edd8d061d1435e4e99889e11b478489f302d2150c737c00f09452d6e18f88331df225f44a78f151d32) (ReplayFast.packedGroup 6 0x17ec69282151cbb19b4335813102d2151c72e4fcd876e3d2a7b8c54918f204343384f5f8ce2151c7834f098ad21a0423e844c9e07151438b87aa9dc70adc74fc6870fe93a660f9834e9c9f11b42e44e45863e3c54788837317e936c607385d692df18fc722857512de253c4be89af1c9e3dc418f897d129e20dc1db83c9079620cc6588ef91b623c240b488b5111e3e6c6814e4f92de09cc430863f1c8a393c74f8a089c9f26bc18f8ae11df225f44a7883707920f2c74c89af063e2b842ba8ef90b9a25f44a78837076e0f241e58e4f10653a663fd8ee31421393e1558b1b0ef23b8c7e0888b142e284452c88bb0e721a0c74c8f030d7925be31f8833106e0edc139896f1f9939260a785f692df391431f827312de39247af82731c8a18fc4b78e491c9d3dc618f8837076e0f241e58db11ee217fc3368f3b1eff05a444588ba9c9f20dc1db8fdf063e0f241e58cb11b6239d47b88e4f111622ec0b48e9b8ce213b43364e4f9066147c5818169116a223c7cc4e49906e0edc5c88fdf0cb2188418f8837076e20cc1558e490a3e1dfc58185bf01620b3c1688373032a28f4727885f0e762782727ca151fae283a724c3b70c4215c473a831f15c23be405787f91f8229647248fdb0b92150c2d2844f1cdd39267e086210ae20c7c5708ef9015e1fe41db83cb05563f4c23685ad00e23db416785f706e60cfc2638a3d1fae39243888e9b0b7628543ec86f69c9302445f085690fbe112c2dc496f8c7e20dc1db8e45055609cc724896f1ebe393c7f24f5f863e3dfc77c8e751ebd25be41b83b704e625bc74f8fe593ba217c503496f863e2b8477c8833106e1e8461c877510ca3dfc73a83c9079638e47e0866b14b217ec2ff84f109c213d44b78a051e222b4c7eb8a029c930c7c41982ab067615c431085f116e639247ea876f106e0edc7ef8837076e1fe40578f6d0b5a13e473a831f15c23be41e58833055617242368fd30a1a147c58184df0b7e02c416782d106e6065451e873b141d3f4e7e98ee1141d3f4e18f885f1d36277c51e83731e293db608c80889c9339d418f8f7f1c923be47afc8330eea20dc1db83c907963d7a724c31f106e0edc1e483cb10660aac19d8fc51efe3be47ea85c31fb636c47b88f6d1fa6150c45a866b1a0613c428f849c9b6320dc1db83c907960aac1bf8db11c920b3a7e9ca5902d2150c3384f5f9ebe222c6d888bb1fa53f8e3fd8a109fc31eac3d8822305013f7e4a6885f128139f600580051cfa250a7eec9b510be27027edc9d910be27c27ecc1ab15f53f563fc85710c4216942d48b730be201c408c80fb09f20b3c023803f06e6137c5208a3c9b630aac6d84e9b90be1d2c39d89df13c2065474d4af585560b3c1a8834f00f604ec57a4f5f906e0f241e588330eea222c45d83b705563f4c724837f059d39161398f5f0c7e20dc1db8e45135e268442f8eb5972226b2722c837076e0f241e588330bf6391418e8fd513fe25ac4b4894513b63be442f89fd1d6a1dd45708a2d14b2138427a84f115a63f5c78889f89faf1fdc3a0882c9fab20dc1e483cb1cea2c6c7e74e45906e0edc1e483cb10660aac72289ff12d225144ed831f10be27f43ba888b11763be47e98db186fe36c27e9c1691c7219c2722c613106e0edc1e483cb1df239d47bf8e449f9713d452c4f5f855609cc7e5863f106e0f2c1e483b71ebe26bc4aa893b134a2684190808110be26b474182cf0cd60df471c4f5f906e0edc1e483cb063a3f4c4ff8969128a276c77c885f13fa2b847af4fd3906e0f241e58fc91e763f3a7e8c7410d792b86155837f15c13f3e040831d1df201d4003800501753f2e1398fcb135e18fc41b8833076e3f364d0885f0ede26b27e5c2730c7e20dc41983b71f9627fc4ed885f1f653f2e73a8837076e0f241e58ef91f8e3914336866b129e25040b4885f116e25342a38a589f93015402886729f8f0c7c7414fc59332262c42f89969f870e0c404821d069d3f061e583c914593efe29f848109413ef639889089f77170c7bd4fb789ee15527b2c167082109ce1398f651f6e38bc5d54fb79eca09cc7dc831f1f6d36763088d9c9f6f3d941398fb71f733e4c4d34fb79eca09cc7da8f931f3b25b47ce4e499cea3cec3368d03021239227dacf931f0325b44a38f809f671dbc4fe493789a6242c012893700053ebe7b089f71f2718045d54f659f2626c418f8f651f2628042b889b10b9a09cc7d78f749f6304dc03380ee9eeb2eac1c082ab059e01c47608a011e2a284c3fd8dbf130217ec30a85ad111211b4450835113ea3dd40308137025e021400780bc9f5f3d947c98a010ae226c46c182729f5b04f409980bc9f5705047d4c63d14593e9e33b86969b070e045d58dbf101217ec30a838114023c5450987fb055626044a88ec1059e22244468071114223642d6844f08da27d47d380851ef2003c24f844b1b053e9e030806506a61f7c1278f889f4b22bc0774fa390f2245a7c9cf9315e53d461c08bab101218541558d01069e20d41138f509f4325a42e6831f1f3b0aac1c08bab1b7e0d4441b86150c8a3dd27c9cf6504e63e4c7ce4ec98c2a3b227cec5cd1f2e0c0c19083b707920f2c7ce4f9f911e02827cec9a5198318fc1c08bab1012185441987111b7e261431f89a11276255c4aa8765110e26ac7b68a59042a1cb439889ad1352))))) (q (q (q (ReplayFast.packedGroup 6 0x284a727c66b167f04d4339427392de287c4d88c6f14023be418f8273167e393c42f89e706ea2f0c78b8f349e93157c5004f359402063c3a587f70556157c79a4f17930225443328efb08223c261d98faa9c9f25bc50f8c6f167e26c45008fc71df20aac13988651c9e17ec40b8a1d1d7a287c3fb868913022864341855f0fbe15fc222844f0d7a05f438487651cb6222444688fb1246119439b8c0e9cb7151c27987aa9c9f287c4d88fc71df20c7c1558e4f1cb63af450c4e5b8fee0c7c4c1898112a20aac3418fd706e62b4c16682cf09c2063c03d8beb1ef21af43ef844b089e11ac2bf8f4913e9393e2028a1d136226044a882ab0e221d0450c8e5b010201ec727855f0fbe1a045f08871116e22242a38ea18ce604d40b44e5b943228744c0895105a23f7c72d85810fb22fac2728e189cb7198c77d87ab0a421db43208a2c967f1fdc4b789b1140226044a88273167e217c3a589e71d4217ec336866b02be0aac18f8375059e01ec7e38ef91786396c0c78f169d432804155831f10be279c1ba82cf00f63f1c4c08ef912a22f0c72d818f0e961fdc19d8ea11a3e3c2450c8e4f0cda19ac0af8f179e2e3cd679a87de9e2f2f0c1ba8fc71df20c7c155856117d63d9c29d835107663ce2784c6830d7a1adc751c6d308e13a863fb882c9d131a043ef4e4f8c1e15e444487df16bb1a044384b3f90ca101450e89b114022d744cd87f70d123f1c77c831f130626044a882ab18a6023472e8fe70bf6183c45b88891c9e28643a086831fae0dcc5698427059a2cfc0c789f508d61af2727c8fb18a6157c15587df0d0221c403d809b0b063ebc2324b5d8fee1a247e38ef9063e26044a882ab01023ff4168837306ea3f7c4f3885f143a3f945c585fb0c1e3f5c4448a1911f620b43ef87110d0211942a48b5d0f5605743b5876d1f9d31be4b789b1063e287c1398c6f10be279c1ba8f1514263a24727899b1ff618cc42f89e706ea0aac18f82cf00e22f0c0c78ef90e961fe44c1898112a20cec71f85cd0c423f542f885f30b5a28f42e184c709f2038408d844f13ea00cc1188ea114320d4475183b300ee3eac7848be09d43217c4f389830d0629743dc8ea09d470384320833b06a20ecc7d58f170dc6378402380fa9c9f279c1ba82ab13620c7c1678071067602bc7fd86330ff238fc3108e4f1fa93a264b789b1143e09cc637885f13ce15d44a88ea31ede282c1ba831f0556159c3ef82cf1b6216e47ca844b1d113dbe1ba831f0556266c2ba8951059e01c47ca90030b8627d476f8085113a29447afc47d1fed3b7e0b281110cd93a8e18f83751e2a284c4c08951055631740b38ef9059e2b84338841100e201cc27683b3076a3a8c7bc8f6f0ada39166918a2c98df25bc50f89b118de3fec76f8a13201a391276fc96f1362287413988651dbe266c8088e3e9dbf25bc50e900d12de26c47cb80af1ff618cc3fc85ad1eda17cc71f4c6f92de26c418f8a1d04e6219450f87f90aea25441558f5f13363f4c50981951e2a0b441bf80712016282c80b8e450bf631e44fa85c31dbe31bc075867b1d11405e2ba89510aba1f7c33d90159f2a3a227e9c96f133626c450e84052022282c80a89831302159c6d88fd30b7540564b789b1143a266c808831f1df225bc5058405136228744c089510556159c6d887df0b7616e42258e5d0bfe40547eb8373059e3e547bc50158cfa2862808c31f13060aac80886210ae21fe41b98ad3059e11bc809c0710b59404631089831fae28f450c87550eae00cc04390030b86378c4fa4f5f92de26c418f8a1f05563d7c509819505a201c48058e551415391618f82ab032a0b440388e44a01f159c725500b8ae2402a7afc96f13620c7c50e8a1f0ff20aac1398f971ebe0dcc40d8819059a0b3c0c780710d7a1fbc2d64f5f92de26c450e831f15c23be450f8f5f13022b84155900f0bf619ac2a08547004a242c2b385b90fbe174c225867d09a5403e1558fd71d6628627afca1f0aea260450586211fae28f450c8711201e05747af866ca01f26c44c089510ece3cb2806c6211c7d3e5e227846d1f2e27d2722c7f91c89402e3fc86211c8b2fdc72250099eda393e72785aca00f094c12481c69e0f15b433f87de9d4717ec50f87f90aea26045058f070ae213c427685ad1cde3a8a802c5670bad3b7e3fc819505a201c48018a0b0bae157476f50038ff215c431085a8a00315c43108f7a9fff15244d14ffd863a2df27fdc5711c7d3fe623685aa9fef15a42dc4ff584f61cb43d64ff380aa38e27f8c381175636fc40486150e622ed27f7c0db01ba047c0ba4fb9811a314a7dac55f0b713ebe2a486711ee205a257ace8315e93e8638388170be13dbe18e8ae11edd3e761ba8eaa9f2f15247374e499c9217c27c0c6d31efb1ce435a4f5191420212660cbe11f8125be4b78f51063e33047b089a499833d4418f827312de200c43184051f720c7c31f8321060620dc1e483cb19813d464b78f7d1f7224ec4aa85cd1f2e20dc57b86451b7e3d427bec96f1ec23e047be8f931f4227da7becfaf1ec23df27c0c96f1f6a18e47f78f811f393fbe2ba8f7d15e53ed62ba88371efa3ed27f6c6bd1fd705f43864fe982fa1ada7f3cefb1cb92cfe2498549003a171459f86709fcb2fac2bb85470cd53f7e2c285830c1e2faa7edc89903f936c63018db09fa7) (ReplayFast.packedGroup 6 0x47be19582f6a3af02048eb51ed90b221428f5c731071a20228f4c7f90fe9479e1c3819705a9479604683009b8f14e46e348f191e20f5a8f1c2790326070a600c00f180147861c9807d05a9477e4178272a3bb38fc41951db81f617ca8ecc43708661f2443051cd8ace47328ebc19517321f6c55851d588a619ec34b51d3904e216c13951d18a7212fa8e7c47b1619473632485baa39718cc7dc51c78c22471a8e4c2771fe5471e8a391c58fba2e2a8e1c6770d9547061e08a5aa37f0e2c6ed51bd90b2214a5aac7ff16a946ee2af8cc4a373184461d51b78f161c1a8dac373230546ce2af85bca36319fc43851af8be246b629a8706a35741c441951a98f26195442b51a7826604d441b51a584ba0a828d1c8570f72214a8d0c3ef10ad467e3888a36a33b0c048cdc32d014d46660a580a6a32f0ab43ef519590ba0f9442851938ece1eb28c8c8c9035d463e129918e949329240d7518f848e103a7e8c6831fa14636158918b8aca1f7a8c4c16718ba19cc289854aa30f117c5bc87d90b054616242854aa307184440551818f52105a8bfc87122fb11642bf517b8c0e202a8bcc5610c0e16028bbc5490f613afe1c38ebea2eb0ee40d682e0a2e70fc41b451718c7a426c2dc516f870e0b348b6c21f081d45ae03d806e993f007c1c482cf082e044464f8282992b0aa464a51698f12219a8b3c639168145961548be9860a2fa28b1c20f06e131be6378010a2c322248afc8c3033145763088b80a2b7083c1f88370a2b30e2c207515785520c141dd9155813e0b8a8a9c19114990ff61c483fc97670c141d88bb2a2a30aa4726514f97c241c28a6c35b0be5452e1de8acea29318d4622514787162df28a2c725101d450e3bf8d02a2830f3c171813f106d44fe3978f1109e2201a89ec06101d944ee1e68af2a27302bc2e4513787223f4a89ac3cf01260b8a899c5710b5944c631c88370bae0ebc070836aa25f19cc05f8549002944b61ca887911d12d4e42f8b52a2571864403512987022fca893c51b224b1104268512387023592890c7eb109d3dae3208f6aa23f027c2dd511d8c22320a88dc6570be144661b9882aa22f0f7c88ac39b06d1444e1548abca223097c14f510f8c66215a791c3b51e4534a61e58d28a21b0c845be4b198eea2c62885c2a7059d442620a810b081d441e13b8db90f61441627584ed1875440e8808411021a042460b51018226043c60b50ff82ca43f61c48410a1f71c4461750f98c6a19aa87bcefb21eb020c2c050f38f62102c33950f1866238b2575c65115d543be04b80b8a1db0a3c13650eb836a0f8417b50e9813a01ba873c19721cb0e1c16650e3945a0f346dc8834a1c3083c38450df877a0b8286ec68b100d436e2bb87dea1b33bb486bc7df0d1f1a3c2c150d5900e157c345c7df0d1615fa869c2d10d221612868c6791749433e0b18672a19b19e474950cb8ace174a65eccbd106943262e280daa18f0a9c5d250c582aa053c1b650c382b20352860c67b14a142fe0d581c2a17b1dbc3d6493384fe24ca85dc0df01b605140ba50b98e761c1a85bc6cf012a3b4a85aca63032e020c859c4612163116452650af82b219b2856c52d0bed42ae0a683f8a15305240ba50a78c7e34d2852c7670d91428e398838d101d30760cb8c1ca1431d143a18032a13f06ac33f82e5013a21c284ec02f005a1d82292c5250921426e245848d14612d1e41388250d6e04a45a35099873a0e7c69280330a0e209284bc0f70bed425631985b8a12718f469750918fda0dac1b882310759423e1b5823106e1423609e8d8ea11709340fd508984fe1ec2843c2e320de0eec68150858d2a420e3ed82cca1030fbc1b4507f89ca118a83ec7e71af141ee3f285f30bf204a427d8032a0f30e4483bc731101141d60058a5920e141ce1c082cea0e314740a08a2ca0df0b8c12982e488fb15a423e85bca0db01cc835c2ad059d41a600b84c0a0cf286452ac67d14a919363268b1aa0cb15a45f04f15863e3c527c1c055009e3e0a831c74b20c31fdc412505f8c9a20ca82ec1951deb0b4477a8e4aa0b715842eb505985321f4a7f1c7f91fc5415e34b8a10a0ab0d3c829c21903f9414604080b8a09f063c435504d80f621c2825c25114593dd62af807b1ee903ae07580e70109412613b840ea08f0c645be50458abe2692821c23f074940c68188a2ca0830dcc680503f832a30d281ec3b7159d40ee0ca81c4a073015402987b0a06f0f2481ac77710692b763aa8adc9eaf3d5c0ca8970a067116c24e503186821f7a609c67d182540be00580070b7940b643e8012a05707240e28247050940a60128910a04f176c2e980eb01ce18145264a5385563b0474182d114a62ed2812c4610e4e3c42811c373086d40862788a4ca03f1b043ef501d97222cec4f1501b9722286a761c3751d8540664378a02a02f02045cc50118102160a806c76f13c5402e2428ffd8d921f642dc4fe79faa3f945da86150e56201a7f2c617070a202a7efcd2d1d922ed27eac3831fa71cb44044fcf88a62f827e3c22710113ebe23687fb0d693e5e39188089eeb02842dd4f6f8bf630ba7b3c3231e83059c20a4d839fd21c224b7c4f908e509ce4b789b104e62eac18f8f61140238bc30085711b063dd279ac48509393c5e393872918df2204444427392de26c44c08951063e31bc50082731e82)) (q (ReplayFast.packedGroup 6 0x1ec4448bb510e22dd42fe91faa54f1a144b98aaf0d0e1b3294ccaaf14961a4a2cac6870b292e9e18081d305f516564bb8ba70b2a113c3428973185625fc20987e30cea163c4c19299189e305294cc68512e62f944bd4ba78d0a165422789730cea2e9c3668696974f00ac342859508e6170c4a984af089e25cc615897f08261fbc33a805d00b6010401f80430d261c445d389830cc218fc5c8929912f639e495387d0974f30ac4bf868508261f8c4b98595089e19d43498711105a0dcc4128697031e00ac23985c312a612bc02d80571886216c4bd8963064e059c92084170d9609fc0d28ba6a58b124425f45958fc630ac4bf868508261fbc2d689730b4a1a1c2ca52c38c420d22960c05d00ae11b425f52bf987625aa615c6850d0e30aa95ec2ab20e54aee39788068c17182c40352b994a236fc5da52b79776260a6c6c3931b1a0b5295ac939009a2932615c9730cea25dc3668c2aa5671fc43f4832b05f54ac670584bea55f1d94319900aa55b0424814d0290a954aae487854aa55331944ab52a78e0217c2952c61116f5324e02e805b0e221c6c64952a38f1225da5d4c05b00b22ea294dc43b07be0eaa63fc2a9055631fc4ad5297815a035a94ac38b059d4a461e68777107135c619880dc98af016402b855f18ae160a65bc0ad01b92e6618f8b9898c30c7c4ab458f80ba015c31f858f18d2259c630896b0abe16e423d84c30da62e444bd4c699272017402d804d090a2e5c2df8ffd0fb215ac2b487650ede1de43c188370d9e25ec4bb813d0e723b4c65b87d08b1f25cc2c785fb08264a444bf4c6198d21b4c236897b193a1dbc7fe458f8c7e25cc33b805900ae013494a8953252e163c6b88c61011a0374951848b090a123464e8967089e31a434b819512ae0cbc9448a8312b5318633b805d00b616fc4198c9d0eca1dbc2278c6112f5163e02c80570aba398c5cb85bb193a259c046858f242935c633b929b0d2e063c33b882f00b6015c0ca8957254612144b38c690db225ec4328d39066235c2951c939009a16e42df86cf1ffa15ac2b482550f062bcc43892a1827a225294dc82f00b2015c026844f1fee32742d285bf0d9e3ff43fc808d0f06218c06e8a83065a256a94ac82f007e010c3309297252a02bc020803f00864a6494d8e78a53f34c494ec54b0ce14a6e7b68b72a53324e4026856715aa473466a85b904ae0254048909aa52f00ac4b5855f0b7211dc64e529592e619dc02e805b252a16a42d387e30ff2113c4bf86930d2e2eec6b587110e3606543b2897b0fa61f444bb89571c0e1b644b7529592720134020803f008615742b88e630b7639e404a809115aa3354949c25721354a4631f8939009a34b44038bbb1ec62bcc398872f0f0a3dac52d528f8c7e3172946c03d251723340d75289961a12144b38d390db225ea943c29b0f9d4a1638986ee9bd71f746f552839366275c66789d0a5030844386492f90f624ba93fc7e90e1140d61249034a4fb201c405872b070a2ed293dc7ed06d60dc40948231006542de7fe85b90b7e1e0c3ec85690ad642da93cc39901ee04aa93bc509025200ca774c56d1dd149d608b80fca4e718e466a857f08c2117c82d88371e7619ac09c82571b1149c61ce88269c8f176c2e98139020e391a937c829104a0e7c58a526d8e5e3012935c38107220f444528bb4a4d33b24335866d0a7e042c52d526787ce2142932c95b0095498e42f829b0fad498640586650821497e41a8af7234e092c516525d93ca275468889c2a4b746344385259804a249439952578d1a420a856c571215a2dca476c4d311da22ca92ac2a9060a0b82929c5470c1e4812928c1650c2619b2927c7f30fd6493617c82fd02a2029a292c4c50a4a1302925c4af16d14926014802707ca0fbc1d2441986e60ebc02d8057073610641f2895f12b6341c68082e1031e06540d281e712ad491e1d7805b00ae00a401387110e26209441589770fc61f941b98b8d248e257c1d282ab1a0210641f2818f032a256c4ab8d7105c1491e1ad83590be621343845245927201344168c1506e625ec921c411082e0924810c27d14b53fde21f8ff69cc7010401f80430aba15c42dc86351cf1125e227816717b215d449c804d008200fc021843f092e01c42d685711cf218d462e8f951dbe408224bc43f02ce24e405c80bf0b6e024424b8c5d09e2398c23152418e221e9451e8373082d48fe18181bb092648ec4a9832f22a2256a84ac55f212948f62af8c66a47724e402692398102059c8f380bf1eba48de43f8014a46b28dc4b15233825204741b650b5a16a305a918c7df100e36fc22186150c22355a917c125011148b62838472a4571c4490d5229854e2af290ed21d0b59489e2d685a5244b021c2e4522389fa137a910d21d0b49487e78d8bb4a43b113c90dc6770d2548662d285ad242f170c04452158b86035a909c05f14a1484627c84dca41f046c07d520d8e4a2aba905c11f087148260918172a40f0c2c63b52058c7e19aa901c38b101d292e23084591495480651e8d850b5947f6129914ea3f72b0424584d5089947d633b91f523fa47e48fd51ff8b7a14742dd51fd921229328fdced3145a070c1118a58a3f306a47a986caa3ef02542dd8135017147d60c98a4ca3e7157c2c1819508b20b4416a87db055a440434a8871045222228f8c7ff19ed) (q (ReplayFast.packedGroup 6 0x24e4026867718da47e43888bbf17ea25fc209839b105628f442f896b12f62e2c3b78b130e523bec8d5883497eb2efc24c895718da06547d384f30cee30244a98939009a36fc83c8d6b0fbe2ed401282ad14a2244421f91d50d921e0c770854b02ba19143384bbf8932255c63681951f4e13cc604895306421f7422182cd05a208a403e8073256912668f189631272013424c8d291ec62efc4ad8bf512fe3fc48718d0297eb0cac02d80590c7e20dc41983af0ede10ec42f897a977f126415586770fbe3d8c604895306422b846948939009a0f1c6588a3b05c62bec31c8db90ef2023c5168443115e231c34b8fb120a60d5224ccc0912a6478c026895f177e25fc6df9079093200e401d864315ee3cec41986150a3e22344798d2f07a11266604895306422efc4bf90791b7e06ec8f18963127201345fa90150e5e00944468a591222233463f895b1b0a0dcc92b90e3145a05743228671106e152c7d68499225f06bc36750e38f0a20d412991c298ff0c8449c804d18fd40566df832112720134404880706e618546c28a5912b631fe154913521c52fd6190897f20f236fc8f18963105e24e402d8059009a1e843928c8310c2202430a837314b2361421c895b18fe44d49758a2c977f06ec60489530642478c4b1868900b60164014802b08260e6c6c2895b055244d480a8bbf0872217c4bd912f00e20204039896b0ff22fd451e92910eba4a243d692a1263b065c11082cca5130aa46048953064244d449c804d0eca36e49898a2d0b5a0d0498e512f855230244a98321226a478c49c804d05a20b3c0cb928912d62fd494892a10f5a1ecc6dc8e39112a042c0898881225d4a8649c804d113634f2948c5410eea1eaa944c2a91812254c19082d1032e44d48f18939009a3d7446e928900ea0a042a087750f614a2615492910eee226c3d687b10cc6434a5dfc2a9064244d4344841323c6258c49c805b00ae01341d7841f05c220a441581a50ff21c444b58a790102063c0cb918703d6259c36c897b16322efa80ac39b1b0a256c154805b00b210cc1d78a709b0b016c02c832b07b210ca604cc0912d6478c31f855f18a62bcc4198aed1c9a0b6c09e825705564c3a642c7111e4d30262c785c312ce18fc604856b172d3026642831f0606163c31f85c312ce3d7c05791e312c624e45288be110fa00447df8d8512fe2bcc49c805b00b201341d78fc1181210ca6c2c04d20f23f7a642c58f0c7e170c4b38f5f202a15d405793211b0a32144ad50158c7e24e402687dd055a2bcc4198aed0b7621c412b92a0990b18fc8f18963105e016c02c90152512255c139819512be0b341ec8c84a02b24e40c7901505994a2602d805703e2079c0d292889b0b4c848f1896300b6016402b82a92676063c0ca895703ce069417082e5075e02342198d8501a94cee154805b00b2015c90382d106e601c42198ca301a94c862c7863f0b86259c7af8575015e478c4b1893906620cb44ab895b032a0aa4903901585a2043c80a5077870641da98ec44f0d2523f647e88e097eb1a242098bf4a3c720bc2028bbb0eca1de44bb876f12f64c843c28783263a0b5c49c804d0c7e163c99d91e30ce24cf405785c90926152c48693351a054cf631f931d05ae2eec3c187850ede25ec41784050eca1de44bb93210b1e4cec8f18671266a461649c804d112a21ec4548911230a3e628f1c939009a05940b3815f112a340c4548bb51f321b1c24289670db2255c19291e2a67724e40268e9b02ce057c4a9889511523e6424289670b8625ac2af8e56a673088c1148416a66f13d427786729f23190c7c853358c8a4cce1e08836a663296443f8012a38f0c648e3532f8ae239e2828c167064e4142996c60117294cae3948bb4a65319dc439532790c61f4a992c1f102f607ba991c03f004e084407d532180ba016c3ea87d10e76218a98fc73b10494c765a1895aa6370434208531987164c5e15482cea62b1c5451b5313808600ac2b884dd15454c4680982cea61f24e40268b3ca61b20dc985c13d0b754c261c7861b10154c1e1c688090446105a982c61908b615fa981c05900ae009c980c08b01bd4bfe49c804d204309dc81052fd8e5a09f43d64c81875e320297dc2b705f52b9e1f78ae6a5f3016402b8c9d182e16f4038808d01ad4bde35a86bd03b61b8297ac5d3100e131c3888706a5e7117c61d52f180e20352977d0dd08c94bb60c18370a5d71ddc57f52e987761042973d25f08214b961c68fd29903103c1f78c80a5c7020416a52e1812a194c2dd434b8a420d2a583c3bf160d4b7e22786b4a5bb201c5a7c44f169d4b6e1bd8808a5b3144c29087aaa5af005405f52d585520b82969c27f082d4b463ce8708a59f19f437852cd9bc6259a965c70912ed4a9e19c82faa30346043384b7d86422c965be8081164930ae0ae866c977f06b403a45958d0a25cc2ca896b0abe2efc04685bb185625ec3438cca98571a144b98c2b12fe104c3f192a7104a1c4439d8c1ea54f216431f8982977f1fc43f492a706062efc963c18705f94a9e0c392a7185625fc34284130fc61c44416837312e616544b587f10fd219d449c804d258e1a5c680920705aa118422c895f12b6020c03d887107360c044448963075e4b26111840ea58f1a144b9859512d6157c33a8939009a1b3434882270dc630ec2c184f50106) (ReplayFast.packedGroup 6 0x260c5c6819512c6436413f886f12b6070c4af87ff181206941f783012396214a621c6cd12ae1a2420987f9104a20a4388837318851b3601f8497011e254c02c80570d9a0cc4197896312b60aa46a890d912d602b490a50d98932260c5c6849712f60aa44b18689082624e402683fd21b220ac1b99207059e065c80a87270d1a2ed477687dea1b30aa41fe87111e8a405649c804d00f63fc46d5846108b2292c903838714993fc603d8939009a183c2be869b0d26065c33d8a4c9e8b0ff449c804d23ce0b447a2860f21b22ed26a8c4991306010c020803f171a1a242098939009a00a4015807123ce0b3c1b9838906ea20ac414895f0eba1f943f387f912d635f41b78f450dfe17f42fb8e788d9b12644c18b8d0d12104c3668ff1188e12644c18b830ffe1a242098029004e1fe441492491aa20e927f8c071004e256c15482cf06e620a43fc808a8d9b010c020803f011e254c02c80571b46037c04685c312d6157c8ff8c53195218cc3208e79015a12644c18b8d092e25ec34484130ffe2e0c427885312c61d941d792471e361eb487f92fe88331a2420986cd104a20a438883730832255c621c49913062e340ca9084883312644c1868908261b3441483730052125c01588250eba1c444bd85490926023c4a9805b00ae009c621896b171a1eac3b286db0cee2abc349818f089e07c420c832f074a256c9898c9385524c42621c49712f61a2420986cd104a1c4422f85490b96128a366c49712f615243448413011e12644c18939009a1fe44b5845f171a128c2e587110e5220ac1b9925715620654008887d10fe3bb477d857e8b97117c047893916f23c448c3867b002201ec6ac44978932260c62189770cf21a24209849712ce172c41287110d9a1a525cfd0150979172e24c8983188625dc33c85cb202a017402b84c3097a1b6422792a8892f12644c18c4312ee19e43448413011e254c49c805d00b6013424b87f90b9625ac9818b79156206545c681970e22255c41587d306620cbc1b98765173e258c4ad86cb0906463c243815f25d1125e4bb86790d12104c41287110d262de4227849712d5238e24c89830e4a324c4bd4093808200fc02186110c024cbc4b5408f8cee12644c18595011e25ec049897f11c63fc442e86950e221c6c4bb87890e0e258c193897f008200fc014802700860eb41c5920712b62e0455b82cd0ffe2efc300895f054e215c73c85ed06d53fc64bf84991306324c34a4e119a06307e246909291c7024c4bf808f12f612644c1804d064206540cb8dbf11c61cbc6498a5910ba23744b1816707162e26208841704920a0a471c97b1bee20244af83730716258c42e8ba8892f38442428e628127024c047897b0d12104c24c898318861fe442c88250e22307a049c6890126104c4b5808f12f612644c180930642310c24b896711c6307a592cc6d12ad238e24c8983188625dc42c8711171220ac36c837312ae0654971449792d6023c4bd84991306024c42c867706422de422f871110560dcc592409392fe25ac308808f12f612644c1804d17421cc43978c9310ba258c9848a59121e4bcc8c4408f8cee023c4bf87250d2648343d08939009a125c636819710ce10146df88e30126396c2a384f10ee61dc433987b302ba34f224bc08f12fe19dc392869320f23fc490186150126114c24b4ff1811e25fc6df872518da41e433b86930932260c4b188e3012613c45d5880f1237257c1b98ba88127023c4bf83211b7e41e433b87250d26013401288ff0126246c3648cb5887e118a049c08f12fe1c9463683211b7e013483c8a5910fe005401288ff176a225c33b869312721dcc3b88d03226a057423180bd087e024c89748e38e4a19dc026926d0a92303452c87ab11ba1dcc14044979272013418c838b20da4ae2047c4991306023c1938cff12c5023e04787f90932260c344841311c6125c388882510b6258c0b39240892f238c3b2808f0ff21a242098677155e1a4c2278cb50d9e106424b896288331fe424c89830d12104c42d882906e60e6c20c895f10a20aac3f59310996b113c3fc8689082602bc01386c71cc62fbe04485ac91c7023c2ba8677127201348e186c91e362fbc6368aaf0d261eac3d68197087e15242a0824708c623dc47f889714a2340c4718025035e02640b0828097df19dc36491c30ff212644c18689082624e40268711147a20941b9885b20da258c0b39181231e376c0a0909a811f25ac5f7876512361c44047491ba38619dc5bc87ab0f5a15041239134811f02043b291c3034a3c6c24c89830d12104c49c804d0e523d7443f88c9196a0dcc416882b0fc21f9c421885b12c6059c1c480b9017e2ed4046808f1e8a3bb418085490f52198c4ad891b0029023e0408167017219dc36491c30f62091c8448671247606bc28e847f011d32d60408b7d0d220b525f7c96b0cee24e402680811fe2259c5bc845f196a1c9c3948bee9fe3405433b80af00ba015c8d58693089e3fc28d5c689015e165402e80570e221c4c4bb870707523fc289ac081127201346368aaf032e3d7403a887f02ba4b5a80ac04309213fc62e384bc9b5736ac2bf4e118b4a38442d64ee1a6462dca63fc7130f55302615a886f12bd2f8e5f181ae97eb0f945b64bbf875e0fbc7a5895e893320bc24c827312be255c0ca8c0912a60c848f189630d12)))) (q (q (ReplayFast.packedGroup 6 0x25cc3fb893900b60164026840510b62e344af82ab0fbe1114608837306fa209c21e84390e960cc419683af12f6255c4ad8afb05c62f840d3809f1f523972608c2ab089e023c4b987f70b2a0b340c786bd17ef1d046464b8d90b60e6c5d4441988322e844b54b25875610ca24bc2ab1579106601384190112106404789730ff6010c020803f194a358c73c8571090316b423685c90b511066047897309020674240808f12e624e402d8057009a1064038849703e2079c36a86d7034a06cc4bd896712b61524154830b0f560b3c17282e107020e2c846449786060cc4197896312b60e2c1548d808833120424b8418910f121424e8663172d1066240808f12e61fec02d805900ae037c0f885c30daa259c20c897b090a152424e8ca517ed12660b390ee892f0cc491a448192ae24e4026848112b606ac18984990d9e202440387db092e185430b85cba13e222224cc48112b60c4c0d582e6892f089411081c285cf11ec04789731272017402b804d1bd612144b3846d097a170c4a98c45012e190417282e70fb60ac494986ca8903125c20c8480892f023c4b987fb0b2a1ffc4c1863f18d22eec4b3876f0ef211b44bd8f8112ed120604789730ff616543fa82b517191066049880688271e04443408f8932260c20c849710b225ec24085cb12b6023c3f388111996104c3ff859505f60bf44218b248827106424c8983092e21644bd808f0ff2332c4b588150fce1f942e5895b0d12104c020803f004e010c0468ca918a639e431985f301f64c8c840408f8932260c2e5895b0ffe16540478589856e1fd2047c03f0082010c04789530902016402b85890932260c20c849710b6258c06a808d195239e418d885912f61a242098939009a15742b891ff0b7625ac3208c11010601ec62887110e4e1ca492288890cca45fa628c083127201347f88dab188f19dc85a86949823023c4a980590902015c2c480d50932260c20c849710b6258c046855d0b76190401f8041008632a473c857112d647fc18d885912f61a242098939009a479c60b84870c1e184c332866304ee350c92245898932260c20c849710b6258c0218041007e0c6c2e5895b0ffe120404789530b2a016402b807118221fd462385890ae2037473c8c4d811a32a2608c2a7056a314416745898b12311a592c1830e11172e24c89830832125c42d89630b96255c18882d70902023c4a9805900ae00fc154819505a201c405680d48b9712644c18419092e216c4b183110b96069496a84991306106424b885b12c60eec1dc85cb034a0c44240885912f61a24209808f12a624e402c8057009a0aa4172808d01aa01c48f382cf1e8a0dcc1c4840712d638e46a18a3c8b97172c4af848100b6015c0f3818f05522c941d7817d240e0ae46d24b2580ae016c24081e7031e12644c18419092e216c4b18311011e254c02c82e3011a29dc06a45cb8932260c20c849710b6258c188848100b6015c65582af05c2069466681e6890312644c18419092e216c4b1808f12a6016c02c8057060612044af8c1112b60abc1d882e105c606940468c4d12ae2f0c1ba8bb3031e0b3c0b281eb00e2035c6a38b250b96259a6a3c4190932260c24b8859011e254c344896b0b861b6a626c1bb066530460478953065e21bc4ab4481860612644c18419092e216c4b1885912f6023c4a98939009a010401f80430902256c3ff832f056a0fbc4ab819504fe070c0d28301011a03040648ca91cf2400c4b590250abe314c8f985bd0c8201ec33b91f9213512062408c1112d5172e20c84991306125c42c897b011e013422f85490946172c78b801098230aa424c89830832125c42d896306060ff416b8333037621644bd808f009a3d1480a87270e52296443f8011164a30444b34b258932260c20c849710b648fc4b144818932260c20c849710b60b5c19981bb05520c0c4b1885912f6023c4a98939009a2c941b992071b02354466585c312ce455c2a49107189a1a4424e84a30902351a6a8c05900ae00fc94b4b25892e1fe424c8983083221643448413005200ac41687110eba2c94626c4970ff212644c1841910b225ec3448413011e254c2e180d112ce15243d5876526264872592c029083212644c1849710b200ac34484130ff220b43ae8595164a20fc421931318130ae43fa4b258d12125c20987f9105a2c943f98571189a0daa592c4970d121c443fc84132441125e20c808f12a625fc24b87a10e4a219c60483311649302620c84970f42219c4bf87250932260c02d805918120f7c6c94c438b8612f2604c49712fe1c945c6cdf712bd1b362e185a8892f25fc4bd86cd092e12644c1841910ba258c18d838b171a06544ab86d912ce1a443978731011e01344058dbf111a2964470887f171200447ac4b8d8e5e1cc4047804d1b1a0b3416a880b10f20ab4308891b91460212471c2110e111b3624b84991306017402d87110e364a8c3e84497901212644c1841910ba0e2c4b14419883225fc47192350932260c5c6897f011e254c3668331092e255a366c05b00b200a4013929b0879125e47184991306377448d8808883312644c1868912720134209849712f610644b38b8d0d9a255c0ca8c4312d640946048d5112b60aa490382d106e601ec041882b17521c444af869b06fa42c26a8c08f12a612644c1832d1705302624b897b0932) (ReplayFast.packedGroup 6 0x2e3618f81bb04e62e3459289770e22216c04789730fee16544b58ba910520dcc680818f0d76113c15582cf00f63a0c49c804d1876157c30787df0d023de25d4c5fb17ed2e3604789730fee165435a8c81158d163e02e805b1a8e217c3eb42e792c62e3419d808f12e61fdc3d08983004e023c4b985950082010c3ce82e712ee2c946c142e78ede19f461c8835180e21cc575864503524c3a013c0b712ce023c4b986d312f6009c6c04093811e25cc05b89670da625ec2ca8aad0b1e25dc2578b251bcd009e01380b712ce0c7c0dd89631272016c02c8057009a0b9c4ad833703560aa417282e1011a0ebc09e809312fe216c5c6843912be0dcc76083c3059e01c402f921512d6020c79c855f22e1024e0478973016e259c369897b063e258c01382e712b60aa40d582e505c204f449c804d08321cb4049872b1b1e21cc6df85ca85cf023c4b980b712ce1b4c4bd831f009a0f943ff832d12a60b9c4bf8419202a1cb46df80930e5625dc4af8889056a2ea42138d8697530c7c49c8ba910a20dcc3b2906d10e2208e33f848b0d910b9e3ff83e5011e25cc05b89670da601040218cad10b6208c8308851164a1e6a049c2ab016e259c047897307022eac7b082cf0bf6024c4b580710ff611b42d64027811e25cc05b89670da625ec01f831f12c6009c62b896b0ff611b40538c6b05ce256c6658977202a2ab44bf8b831305332e15b808f12e602dc4b386d30b2a01040218b250d7a05f40bd82fd0ffe4b42635c08f12e602dc4b3846d0ff61b4c4bd876712ee2c946654beb927201342c185850fba183c3098beb05a1315e2ba8043007e02dc4b3805d00ae12442e380a718d6315a013c03f00b6016402b80271f0225ac04580d5011a02b47898ee113053e0605b8967011e25cc02e8057008611b42e18cf89dc30f945c18433236a25fa173c1ab05ce1b426c0cd6b1305330e65782f89903023c4b980b712ce11b4227802700563fc43184c77855e2af2630c4190e2202dc4b3808f12e6165435a8c6108da25aa317c711164a18bc3d64c61811e25cc2ca84190c221c4496f8c3a970f0c1463b40b79b0231847c08d4700ba016c05b898310c62ef43e940b79986121405b9025170e3b8436740b79b0225fc6308963011e25cc7c0805b1a8e017466187d10daa255c19280b7089e121424e9107093e003c29f841909de1e8412a81ab037e256c3ff8c81221e34c48c2815f027a1052770cf811a8e02dc2498595008200fc021802b0fb219f45cb89770c6618d43848e791dc211c2883c53f1b0225fc20c84ef090a31844b18f810f42023c49c804d1932402c36486d1027e199c33e81a926721ccc7d4c8d31459330e6618f80970f17ec6c0897f18c2258c7c08d4700ba016c56f895f170e3ea26c0cf811a8e02dc227808f12e61fdc6c089831fe2305286cc1ab24a9429683a849ca11b21944134f819f0225ea812cc6112c6023c4b98cab8fee1fec655897e97bb057c5ee50158e2a106276cd1a724d1350e2fd920498c3350c4bf8c6113063b64812901512f540964bf808f12e6017402d80410086217c3e987d70daa09cc3cf895f07362b0a80ac97f18c2260c3b7897f18c24ada76cc7111a8e2c944bd89770a923b62630c08f12e61fdc05b844f1fe231845634ff18bf64b0c95f4d4380ba016c20c87111a863e044bd885d1f53330c3e94f81816e3d662278cda9e8b0b3416a8f17855a021271cc6411a05364e03982d09a8736044c14c8f8e42296a634c17d06d102de2498d93016e023c4b985950d6a31866a38b2512f6378c4bb4c5182fa1c2205bc493011e25cc2ca8c6112f602dc6f18977164a364c35e4b25811e25cc38887411a8502de63084930dc2023c4b981cd03b602dc5928c6913052c96185895b0636258c02d80590052009c67f83e506922c9205bc48518c225ec2a4808f12e6124c37084a11bc625dc0ed81cd0d521ab40c78d81130602dc4ad834912be2f0c55b8963170625fa1a4c7ff056a0fbc17c40b780b6016490382a906e60b4405b897f156e0e2c4af896307be10ca05bc08f12e63f5c2fd83490c4219cc62880b712a531862428493011e25cc36a8c6112b636044c189570356351c04789730b2a364c35e86cf191e05f433e92ca98c3351c04789730daa124c2ca8c611b02260c3ff8d930d7a063c0bf817d1c7225fc42c8c151832208c92488529c731ffc2ca8ab712be42043fa83730126202a6c9c08f12e61fdc3fd897f12d61714308855f171e4be44a94d81811e25cc634c63f18d1354631f85be9a8f023c4b987110e96350a647c765191e1b2a6a1c41912fd32ae8ae896a97ef298c20c897f171e30ec4a98cab12f630445fb8982986f09fc8c94c11811e24e490292530c7e15247fb8e6497ef10644bf8b8f12a632ac4bd8c3b089e15d404789730fee30444b18d4318a22fdc61b4d43883225fc04789730fee255c13f87ad19961d043174ccb8eca023c4b985950d7a05f4384862e995730ec227855f0aea023c4b987f70b2a1d2c35a86d30b8a4be2646c04d04fe33cc60681c9220a4cc261bcc3b089e2e3c4a98575011e25cc3fb8c510e821d2c4bb8c3712f5314604789730b2a1ad435e86d703b617149814c3798a230ec227855f0aea017402b92f9214a30dc2e24c51811e25cc36b92cc9823305c0418c3b171e254c2af8a63011e)) (q (ReplayFast.packedGroup 6 0xc5c75f408f8ff239fa02ec00b20e1016e343928080b30cac8754057888241fa026c2b52101012e10e8f8880871a8c9164041804e012a01fc027160900ae00981c8805327fc7898a1e804f023c4b980271956009c20280b712ce023c4b9859500561b5c36989571c8625ec13f862f007e256c0d581c3031e1af4227846d095e00a201fc03f1306009c0478973016e259c01586d312f61b5c4ab827f0c5e1ffc020895312562efc1b9838b06ea25fc4af8c33105901060208f8112d501060478973016e259c015803f13061ffc01386d312f61b5c4ab827f0c5e165402084af0d7a063c0bf8bc302f6257c1f786b3060101062af8575011e25cc05b8967005600fc4c187ff004e1b4c4bd86d712ae016402b9303008201c406b808d05da314c2de910f193a1d9422790890cc615fa020c55f016e259c02e80570b06113c5cf403f811e25cc05b896700561b4c0218041105e1e74049402b804e0c6c026802b004e02dc4b3808f12e6165401f896b25822e3423d8d47164a25ec4bb8bc3155a398c4af8983056a1ffc3fa403f804e013401582d7016e016402b841905ce1f7415582ad12be016c4bd858f05aa01c404089530d621acc06a832f12ae09fc0e481c3082e103c009918f02be00fc43e857f114a30441eb46b3811a0324789898302f60d22358c0b712ce017402c805717f2130a02dc6b312fe017402d8d470fae1f4442c8c0a85cf1064359897f011e25cc2ca86b112f6351c35a844f05ce17ec61d46b1809a0b342c7c7a1083200ac0138405011e25cc2ca837512be0ad435887f50b1e06740bd80af0672493a358c6b312fe009c1b9802b080a1ffc432908d10521c445d4458f804e00ac1ba895f056a1acc4bf838707120dcc3d08419009a10140478973033a05f44ab9081191a1c448464419804e013401586b312fe101404789730b2a016c02b86b70e22351c5e18ba912f60adc4af841907fa0b3453c8373070e20a44329081030607ac64689568833009c015808f12e6165435d86b71a8e25ec22787dd0b0615fc04080830582183c01f841108320296320813d18a5013605b8967011e25cc2ca818f0d7611b44b580a50fba0b0c02683d38c261602052c08f12e602dc4b38595031e1aec236896b004e0ff4026c08f12e602dc4b38595031e1aec236896b0d6e1c445fb808f12e602dc4b38595031e1aec236896b089e157c2c182cb0b2a023c4b9818f0d76113c05b896708da25ac01386b71a8e25ec5be860f0056013401f8bd9082e222413f915e807f15e403d82d7004e24e40af86650b723dd4453848b17c100ae359897f004e101404789730b2a016c02c805712b60c14154803f12d60ff401580af0abe455c052844f0b0630ec03885fb0c1e0b9c35b87111a8e25ec1e982cb083219943348c53011a035419981eb034a495420587b28833009c69192ff082d0f4e013830522ae157c15483fd1272016c02b804d059a0e1c6468efb12ae07ac0d292550772102472242e7811e25cc0c786b1185e0b32052c95b004e0c1405b8967007e25ac8ab855f05520ff404789730b2a24e402e8057009a1aec35a84bf031e1c446a3847b059a2fdc4bd85b9070e183c77d863d0cca4bfc51683b9082900fe013895b060a0aa4359897f016e259c04789730b2a11b496092c30d7611ec0c78e6320260b42015c027080a0cd44a9895b060a0aa404789730b2a016c02b808114f2063c35d81f1089e2fac4ab4029804e256c182896b080a255c1998beb2606312a013c963016e259c04789730b2a00a4015802712ae1b5c01f896b0ff611b456292c10b862e3435d847b12a6351c592818f064225ec4bb875f25862ab473189830b5a216c0388b38807f023c4b980b712ce009c4ab86d712c60b9c4bf858f12f600fc67f8d80807f258c0478973016e259c01389570dae0b9c4bf858f0fee010c020803f0b2a016c02c8057009a0f4c2fd85fd0c1e184c73c841912b60aa4052818f03e207ac35b86bb06620694592844f1bc2254c1708b7d01020ebc1b982250b0610e4446855d10b623ac2f88983072a18cc70e40a592b60aa40478973016e259c36b858f12f61fdc2ba805905a20b3453c807106e6254c4148fd706624c0c42d89771b46260c3b480a510691066173897f07a617ec0478973016e259c36b858f12f6016c02b832b170607c40f78983031e06943b78c070d9625dc84183731fad0f4e0478973016e259c36b82e712fe163c4bd87f71272016c02b83d312b60cac5c181f103de260c0c781a50ede301c36586d112ee1f648418495164a0dcc6a1882c87a7023c4b980b712ce1b5c173897f0fee165402d805707a6063c0f886bb0662113c673895287a70aa405b896700b6016462b82d1059a254c03883730662368c651843285cf023c4b980b712ce1b5c02d805900ae1064308871105ce2e4c4ad82a918c2254c19881f103de063c0d282d100e20f4c6d14c61811e25cc0408a790b0a063c22786b897272eac4af8baf1b090b9e3088bab12be2ebc5c94027804e0b9c4bf86b398c210643888b8d12d6184404789730d6631ae35c844f18751ace05b8967011e25cc02e805700861acc9624c57a38a29e25c6c0b712ce023c4b985951f5d0b9e013831f0376258c05b8967011e25cc2ca87f70b1e25ec173895f04e6216c5c6846d25861aec414818f2081) (q (ReplayFast.packedGroup 6 0x34744df50d993ca270c86c89aea6ff0aa4537537d88e213e427f848f0a6d4dee32a937b06b617d485683a8a6f70f7c63e86dd0db64dec32a82b9215a15c4234836701ee17c4019852f0336213c12087e903a206329bdc44f0752016c9bcd3731c024dde51b88070c22276a9bac5f10ae211dc23a84ff094a14da9b9ca1b142e2f945085371905a28f43558476a6df0e7c019536d81ee04941b7536b94660b829b4c03309b238929b3c15102960dc29b2c26708014d8e0a580aca6c300bc01883aaa6bf1b4c7d7535d87860f14516535b8702275a9acc1a926af1df436553558e4a1a529a9c45f17ce2fde531858517ee15fa9a8ca610742189c48383d901f210d421c832d02e54d3e2b890ad1bc217da9a6c6210ae21fec79e90610e822b7408d8125215a17dc6f085aca6971f4c3e68259045a1b5414e53498fd225bc71253478f562d3e5a7849c98df05940b38c6ea68b236c140534391e60f5a742c109083133fe67f841481cf039c7425341875212fa99fc60117014cf642e8850a677028c19c5331915a03b2997cac710520e8c56e5329865a0bda8f6c79123d94c8e0b3838b14722e22990c1b506014c4e2d58df901114c3e0da82f6818716b406185a4a6070cbc97fc3f725f3028c17b52e98e2a37da971c38b08214b7e197801d01ad4b5e1ec836aa5a32b4c41552cd8bfa2e2a965c25d0fa54b2629a815504d60102962c8c311114b0e38a87aca5831e3c4b9437986f23fca95fc87d00294ae64338852854307bc0f6823505414ade6ce880aa56b27b44f98bf313dd338e1948ce2a55308d414f52a390ce213a864c01d2191405e3fd9016a543096c14f51438f02450a819d10520654a6e686927310a131c631f8611101631c45795159a2b217ca94bc57116e645662f880f709b200ca7e5c38b22b2104451b8b810446497c0868fca9b6f0e746db5293a512262c1888986a5130c9c18a89b4a50b265419389e0a49f06cc92752818462084a7b3c27f1ecd49ee1a186f0a4ef1dd482f52738f1e0102937c0190979398e1d88e62841b0834020526b876e2b5292dc1b30dc1494e56e882ca4930e641cb8032a48f1f943f786bd08de162c922c82d24830e7c1ce8032a47f20a4412839f15b948ee2658a5aa46b0e74692522d90b246d2910c3ef0692215c180832f1c0948761ec82f8a40b08a4964516d844a45b28f1c0fd006605341ce8e67840a0da2013c0271ccd472e0139276a38b009c93d51b5804e49ba84cc027213141ee013907a95bb009c56e50a1804e4282780c0271e013b960138ee4968f009c5a343fb804e0fea79ec0271e79394e0138e5296bf009c5af4f0f804e3c3a715c0271c5539a60138e688ddb009c3764e27804e389a521c027148538960138e249a4b009c692475b804e1d6a6a4c0271a9135ce0138d729a8b009c6a24cfd804e33f25b8c02716e12c560138b1495b3009c56c4b63804e2d8a569c02715a52d960138b6494c3009c5304a9b804e2a6a552c0271549006601380188037009c00d4033804e00ca52ec02714b929060138a4094bf009c52f51ab8ac615945195193804e1f9c1b4836b041203dc0195189859a0b4434b810f09e622228c3c197155e08a416651858e761c2a8bfc0270c46187c01940c585f20314180517190a225cc1805147943a0ef44f1513d97e21f6c1724e638622398a89ac63f0abe18445dd8dbf0cda2e2c79d8837234e095c20c512f8cd63b7c814510f8762398a883c02714821c22876c027073e0e741ad803314c213642fa50eb823a3e22853c3f106d2099442b443182aa10c284dc61f0bed42361de8838a1031a1c383507f8fd221243835071876241061888cc6a04f009c3c486871c494096013874b1a9a2d1a80bc02708da3dec35a86bb1bf2142411e8032a02b03d42f9501394b22f8403c80e500dd3fc60ce8e289fb733542fe85610ede49ca7c4c14b01f53e060aa8f7495f30ebc57c4f7f8fce03dc1b749778db225da7bac14d0be53b862a087aa9da71dcc3d64ebf84fa103a73fd08b11322ed2731c37b055e2b7c96d8fd515f60d441a784f5020e1c545da918f1fb5176600b85c6827717642e9813b227939763c7884e9ca307cc1204e45834a470a0efc02703be00626fec5231f6d361638285f89b031f9c3f0815302aa0bea6a3c22d0539350e0da8b6c99ff057c7f94cf582f643b40d14ce784760da266ccbb5113207ea665c779265132ae2428b10994713ec26f4c9d93a6273c4b5899e991b273c0ca899e990337f44ce4a25860a2892630c15107f1315e3f28c4b8bf217c408e80fa9867124425d4c2f805a18c260ec9d30e4a273a608cb8113bd302e5c089e297f3117c66c4bf78ac6293a5f5c20b06d12efe5d485f90be2047428086309753148c27b8556973f0ea42fc85f1023a2e4e2828630971b082409283ac970707cc3874b3987ea2c963ca8850960b09ac3cd4ac5860a33d24c1c4c1098613fc23b497f831e48324bdc01703e125de00b81ee92e709a402044958fb21252351c38b0d4525ae3928c6c92cf06ec8ef4963863a405a4afc405214d256e1848cf492af1c7c60e4799804e046401947978f2e01243cc49538ace394249cc561204d1ace73a8e5c8d631f6c92d46a3872649aa317c1bb04e51656005909a8b1f0024769441980a23dfa173c679250902de18c91468127) (ReplayFast.packedGroup 6 0xebc36c93c327c72844632cc65135d4f0e9e889cf27070aac59652818ae2113c23986850d561abc94083af0dc24f0c15387ed030a0adc42783f90846107c0f3800d15764e0c9eecb2d1392378c4e84abb957627c29e1c7f5031a1ffc41f81d303a210f41fc52818d0a1b5463e87ed056e213c42e83f898fb1fd40c687ff03710bae1798049008e0ebc2278c7d0d0a1aac35793c3098e135c26d852f0a5a11c425784b30dae1b4c17593e307fd0bae1d793dd105a2b1c1fc82b7250206340d282f105d64fbc9f8c0db01ba047c04553efa7de29544f089ab1f3a27429f7c9d313c63d2c4cb53dda7aa06e49f493dd054e4fac3ec93ed0abe27ec4d289b90ece21ca9f6c55f13f94fae3ef93951abd4f761fc818d03e6084c01680fb0be61574890841f084a32dc9ee53e99436285c4d789c327cf1d9c9f2c67d10e54f769ec939513f619f438a86f6a7b327f44808996a7ab1ffc1f292a2a7870bcc63e804700924f5420183ff0d5e1aac34283af089e4f0c9ee85350e0e4f6423593e3a74e4f86569882ca7bf157c4e553d9856e11c492d93d8a7bb011c22785f50be203ec2ae802f02364dc49d1d37d27464f6e5678a1aa7472b3c9d153d9831a00c410953c3808e0bcc02493d507fe31f435583af089e1b4c5b28471005e03ec2fa85f70c664f0a9ebca1f180e285a9eacc7d0d5e1a141798049008e0ebc32a93a90be2038407d87f3005e00b408d811726e211c425784b3094a12ac36b86d30a6e1d943c98213031a06940dc82f105d60f9406e93d5143626bc4f28f6713314f5636587db0cfa34641a889d0a7a718444fc4c7d85e6012402383a908ee00bc07d93a907fe0ebc2278c7d0bea17dc29a87e521024e9c416841b10494ea632a85f498fb0ea40248047075e113c9de83ff0bea17dc31987e50aba2d949d44af98c662b1641b8e1285e7012415c8ac518fa42b42b8836715f21a1435586af0daa06343fa82f303714f467e293c4a79f28344f693cd890a304a9e2c6971c1e3d960ca89aa95f331f4856835b147a4f14296805b089e2b147b28af91c254f2e20f841d0fa54f165628c7d215a0d6c7b280f706ce15c42f884d709b611cc36c93c4a78f1c6c79353c5806628f41d7844f1c264f1c14c93c504814f1e70983af278d4f2670993c79c864f1c55c8a16a78f20d49ba8e0f12ea252c7e589e09e8327847a089949c27384c50f53c5831e4ed29dbd37510694ed67e288350d2e4dd63bc8a0c9ecb42b407b85710092011c1f793bd147e135c23984af09661b647e281b907de0f7c1b382b9075e113c0ba8f650fc606340c78697135226f4720937e9ecb16a41998cb71ed931f656282b90092011c1d7844f26ea1a1435586d30d5e1b54238802f006213fc9db8c7d0c6614d49da8b65105a022c200837306b2063417882eb219220dc4f3899b1c863d929dac2b900920ebc9da83d910021fd49e1c55d275320dc9beca1f272a280263ecac526ea4edc369847109f2016c35786850572113c63e85f526fa0d9c3b293a903194f0650f89e71c864b8a9d4c1a527524efe9d28a1ea76f1b4c32a878f26f94dd6562844f075211d402d86d9277a4dd43198fc5075e20dc9dc5375958a0ea49de844f08ea1b649db87ef00b63f141d785f526ea0d9c3b293c1031e20d49df53c19f8a0ae45e6818ca75f4ebc50f53bd8caa1e3c9ba53b780b63f1415c83af0bee17c41b3835b0c6619549db87e3277a06340c78837277f1a5c50953bd9f8a0ebc0d293b9277a301c50653bd90724eee3bc8c6513554ee64d88c6514254ede1d7882d1f8a33b441b93aea76b0a7499353b38fea06341798800a76331c489a53af9362284c70f8f2699db284467689aea75b18fc50f53ab8c7e28729d4cc070da24e8624289eea72f28746038a14a6cb12144f84fc58cee19f45064ac5958a0ae40238fc50d0a1abc9cb90ad08da11bc1b3835b01ee0634019925b26ca090414a86e0a72f3f143558ac5075e113c9cb852d00b64e649d35397958a0ebc2278c7d272e129425593a109b64e9e9d38a1b143e2ab450b53a795e64e968dc8a00a7474e544fe53a180b64e6e3cb8536a72f2b14238937d09f2016c3cb4fc5958a3f14856835b272e136c51e83af089e4e3e9b9938f273618fc709538f943a18fc9c7539f942a26b47948a0ea73b0a5412053979f8a42b41ad8a3d0ae22b14227805b0be24e5c9b9539b9722384a9cbc633075e20dc7094fc5958a113c23b83a908ea00bc02d84af09663f143f2855d272e4e664168825073621929cbd37327164e56308857ea727286c50b8c3514213f1602d85f706b64e2c9c488031056022c4328425083e101406f89011f894e269c49372a72320043fa5389a7124e2a9c7c83714394e3633c8696a71727e44fd8be513f94e267008ba0a70f40fc4d24fc59f8a4dee4ca8be513252b1632a8ac518fb31f426b924126e131f62f885f50fca0d6c4164ac585724dec34286af158a42b4236846f06ce0d6c07b86e1031a00cc0e88240958b4dec35786850caa0fbc15c8049008e31f456286d7037206341b385f50be614bc8904ac58d5e1a141ef83ef05720ebc23886e1005e13e402d85f506ce02b40c681a503a607540458ac4a70b286c9c1c9f31bc6285a96ac9e313b2378c4f04ac58b8a036c96a89e513862b144cc52d5a5264b549c0c9b71382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c948bf547f94de267a7ecc9d513863f644d75475939e2b7c4ef43ff87fe218c965c26b25954e3e175947f28ea18841d7844f271e51fca4b947505d61884a4cc6d9291d525e17594958a0a11caa47c27313a2273c4ea8c8d1859520e7c485f8a8eb0baca3f86210bf6113ca418655283a3f1432a884d108a0554020825d28e9520ea3f857129120bac8bf86210b22167c311859d0a0a113c23984b30956520ca4585fb291e5244a49cfc528e5524642e878f20b1523e2fd83af07f205d43ff948505da523c9ea852f28f5523e3c7884f031606043e4824106e6523640589e51bb62662a45cde128f55226023814d290f37842fc54858ffe1622a41c2eb28fe188c2b88049008a3784a40c0fb0bf151fe5b382eaa8fb0a649ff547ba8e217e2a3ccc3b13fd51dea048806a8eb1f4ca39d409100e2a12a38c11d029a03eaa37c7f9104951b6383870b0fde0d9c2fb546b8ae217c42f9896f276612bc2d44cd199a2275aa34c26b2101519e50c89f51bc62872a32ca17279a27ca670c9f5136233844cd5463957251864f789ab19c22652a2fca171386333c4d74bdf901618445ef52e993ae4ba450f545d8cfa2eda941d283133d514e4eb89c5055e4ff29add45128a620dc9ad545b89f211c2a2cc76f13a5515e41a89d725d328649748a1c8b834d942e0545598c627d2a29c809106e5132a28ca17143e30e450d4ce1890a3382a27c9d10e2a274aa26ca190e2a2872a25c9fb289327a46f189fca88f4f7c622898896ef0aac5bb54459402275c50c944385563af2176c0d705da037aa20c27313ad50fe155943d86ea4432a1dcab913c102de50089d713ce266c15580b6a87301241fc4bb783562edaa1bc273283d50d618582cea867270c4ad8998a8630c2c4e2542f93a250b64e78c8d271950ae6fb89d2a8530dcc9f954278ef2285aa12c44f2847507c9b994219c0237daa0fc9d1139e2f944e9541d895613fc2aa541b874e09028ebd1d7132950665098a190cf24ee2a0bc8cb1389503e6f98476a7ff217c3e94a859422285c5428a1aa7e738044044b2d93aa279457cc86f135d11e625584ff08f10bfe252847485d70bac17f941300822be49ff93f316594ffe34286af281d37461c589de965b2be417f934f06b628f42b882eb1bc217c4319941300820fc41d7844f15892be617582ff28260104131826b0ae22be434286af08da11bc3848de1269e17c46e880e1023628f401f804104c61a140c6826b056e0a9c38483af282e18cc9ff86d5165a4f6e9ed8a1e965b20dc59689d6a82f097413583af108a15543e99415a70a4f769ee8b2d13a5504e0aa814d16e52be69f98af8a78f09fc4ef4af985fe01141338263282612bca0b818f05d63784a0a8af9075e113c31993c6a82f15c49a793b30b521f8c3f3818ca82b15c42fa8c57276616a2a09c04505fe11cc01780fb269d50267009409142150464048381139d2be657c93f38d0e4fea57cc2eb08060974131826704d6011417f8571075e113c6f0934f0be2038407d93b3108a00bc23984af095616a43e987e30fce3f140c68d07031e1a5c9f98fe285ff0bac17f8af90d0a1abc9da940f008203e40aa85f51bc2136410884710e121b4c3ce540f8572099ca06c20b03194ed61f883f300812be617f82eb089e11dc1d4847500622be49da5409942e1c4c50d4af982aa01041f8820b007e18cc02d82b9075e2be4a04818d031e068c36c93f91f8a1a5c9ba8838a8131f8c3f7882d06b617da9fcca1314322f9450e4af9875e016c57c53c7906e284c9c68a18a76b016c15c83af0bea17c407c83670fde010401f83f1031a063c9da42ff85fe1fbc34f93a388ee0ea401793799e1a17c217fc2eb278e12cc257844f26f21aac35786d708d61b4c9fc8de127f601040aa93fb008205341d785f30aba5024a0682ff27c24e8aa06c3af07c6219483093a2a81720dc41a876f275550263f993fb0082051c0a883af08060fa40dc818d040e1c14019912110ce20b41b98125280f035ca02cd071c860b3ca018081137229bc4d25403930a29bc4c35401939644344c453fb84d6098c38453f99ba24fe40aa92c9008200fc3838263031a1fcc15382b70bee038408d882d27f54ffe41b93fd93620c7c4d88a6f13894fee1d793e927d62cb49ef53f98bea03d4020803f04c606343f985f0a6f30bac9e384ab089e11dc1d49281005e3744020826b0e0e4de40c783af276b3f1434b93b514254de607d85f50082097413583e7108a17dc3e987e5104a4de29e3c47508e21a14357802f09f237466e8928182aa05342fa4dd1808200fc07d82630bee1fcc0c6440387ee0bce1fa804085d7113c17982eb0ae24a046e884af08da100c34384db0e0e4b242f84403808e012420183ff0ae242b407d93b3022e16a480187e11f8a0adc70993c703660cac51780a705f94f1e8ef89d5133e273c9e389d0a7eb275c6b589d2a767046407d4dd1808e0bcc024928108060adc175857127ea1a1435586af1ba214b429a8707276537462b88dd10ae2011c02484030d0a0adc9d9d0ad01f600b410993b2a7ef09cc4ea53f5808e0bcc1758473005e03ec85653ef976e27d2940c2eb0ae20bcc0248047075e113c32a8a3f0be242b426b852f01c203ec016811b022e084c51e928108da3f149f793d51a0e4dcc9f9ce01165a1a4c4e753ef9f8a) (ReplayFast.packedGroup 6 0xf641cb8299048208242008e41157233a64d5937f137d10064e282a927f90d5e17590ed0c420ffc2ce859f0f961abc236869f03ca45fc31185712496113c4318ce91e821004400804701f205541ab94869e8300741d783ed02ea0bb46709463041252d43864ce98092507496547cb85d643b431081e522fe0ffc1d7844f0f960f6c1ee8ced1b9e3f149d793d1276d1f2e175850508e612ac0f290ed22fe18842ce857107fe113c43192cb0f96200420081552912302e3438c0886af08243fa87090f760d5a3e5c3af07da373c9e441e585d643b48bf86210b3e188c92583ff0bf60ebc1f883ef07be0fcc0ba94690d5e11b43e586d51b9e302c00d81e5270a03649c08a2319d1302e9c2938114460aa417182e1011a069406b833503ce09bc7a08b7b18151f2e876946908da1b841ff83ef05d6492c876859d07e651a4236801d07be188c0ba859f0666037c310917f0ae20ffc1f783f103721abc34f83df05d617ec1d7948d06e60ae43fa94c9109650743e58523298e0902a64c3df0fea20fc424934b031951a617590ed07fe45fc31085050bf6113c23983ef07e60f7c1f883af28d2373ca494d4b8caa1e4c6a554698db233b46e79468a9831e2438454699c864f444de937f135143b6175924b07fe2d9c5b486ab0d3e1abc25986d70da651a48765403a7f60824384870d09b61e729d3c2c10102500a876cb670a0a113c87687f30bca178c02d83af274e4e46530839d26b708141b750eda7224fec9ad90ed2982136c38694c786ce17e2a60d3fb0f3a1c241b18801166543b615a83d9054643b43188dd901ee52f6108836ea72352f4a608a61073a3cf4432842306ae4e42a60c3af1c8217ec318886127d200b4093812302525304a6383db011a0a7c06b83370879531e40394af0afe1f7417194c3937e1c544e054c1900e2e04a1d944ca97b0ebc1ec8865274e52ae530839d1e7951a61758b6716d21b4c36b84b30d5e1a7c355924b07fe1414a3483f107be0a8ca5e90ed2956178c02d50ed94c243b41048240a95718c407b85f909b64ed21abc36306ae0902a34c3ef16ce51a42fd844f295551a61f883df05460fcc1f78505075e113ca348a61073a090479e8363293f20fc3fa5469866617ec3189469024632daa34ce4327d251a43ee93ed16f626ac53789bea88b06ac6b4535b8bbe1c1c29a879ca497164492543ffa88a4d6c1ff869f05d653048bf93fb29861b54a4f8dcea98b2eec4eb54c3875e09cc57989d6a98317ec2278b690dae52b2a22d35b07fe1a7c1759445297b177c4268706a88b0bac9ad83ff0d3e4fec2fd944508da167c2c8862122fe52f4a608c6107d2373a630c3af07f231848df814701ae079406c54c1a6b60ffc34f93fb05d617ec1d786e1003a1e24383870909b608b4a0e87d310ba46fc1998c6101b552f69fd83f71b9d51169ad83ff0d3e4fec35582eb0bf62da436b86d3297a178c3838793288a52fe1f48040a97b4fec28285fb288a0fa45b18631297304742fc94b589b60102a22c3af089e30ec4e589a513fa3e744ed5407862629ba9c7c5fb280d4d6ea5c82eb296a18841ff938f0c660ebca2286d526b552e617594b50c420ffc236938f0bf61954a0e8845297252ee9c2944f9756513c40354b982aa4b2c02054b5a71e0bac1ff86ab0bf6113c5b4924b09661b5ca5a94aca96f157c4ff54b582aa17ec22788450caa501c5b18f3d06e60ebc20180ad06664fc4a0254b39396477c50054af93f62ae45005407a92a2eaca3c538f87fe4e3ca0394af08da52c61d7940b28cd52bea0383ff075e1b54a22c27313a22ae44eb5407a71e0ffc2b8869f0d565214a2282eb22fe18841ff846d0ae21abc2fd83af089e1b84a0394af001a4e1455d8bab16f62742a57c295270a202c9c083730482060c0f383030662341c5d5948b85c6025c4c4544585d60ffc355869f271e15c4a4294890c461abca22941d0a465202a22d17f0c4215c4a229491291551162b89407a912501c1fc538f87fe1abc34f86ab05d60ebc5b4924b09661b5c369938f288952b6139949593964f7c2bf5445a8165112a03c26304ba506a9c7c5fb089e4e3c5308627292a2d8ca0394ab29120fe49d98049290d501e2279407295715742bf94a993f627f4a4ec9a527ce26e25b1c85b16c5501ea4483af02ea0fe4024826304ba378412085f906e63e24a0354958c4e17ec22783f707ca1ffc0ba858901160ebc176855d28d315fc4fe89a5131e3d9c4ed538f8a0a17ec2278631024e048c9c793e9101630eca29c381139535fe0c682a727d64fb42af8d7ea71f0ebc1f287ff05da0adc3fa855d0afe52344e589ff06f6276a1ffd38f05d60ffc2ef946902aa2d9c6e7917e87ff4e3c1759495095e12cc2558b670b3e45fca4e83ff28a5529e4038bab1839529660e8806a8a7514ca4fc047008a1e7479254539e4a09ac6e7c20700821a1c6e743ffa2fe18842fd83af0db20ffc579945287ff3c943c6878b07fe4a3e1f1804087ff0ffc0a382ed04e6271c4c4928f13ad5276175938f292a2d9c8bf859f0b3a12cc257949d293e0fa41f38f2529471e4c020549f8c4215c4a4f917f0c4217ec1d78f2504d60fe4630814701ae46fe8df94a193aa27947a58998a37f52844e391bf131152861c0948ca93f4f54a42870128f55276175938f293714143c48477292f)) (q (ReplayFast.packedGroup 6 0x1e54a8554ef96ce11dc1d494eea98f27fc48089989ae3529c9e98693183a20141a94b9f818a3c34a9086db03ca113c5cf84691ae254b43f187e72a3217c42f984db2a5e531c07d552d818a3c346b886db173e11a4257952d0bf6529ca9aca1b1ad6287aa99c19b031954c690a80db066205d2a97c0450f3a5402a63c0e110c203d408d811700820834a8581b1031a097c0c784391f4e284ca6d94c6aa5b17c426d85a928d653dca93c0450f3935c60628f0d2a421b6c5cf84b303ca113c6b885fb0b3a45fca9387e90fda3c943b294a7142219dc34b91c3031e0694103818caa572eac4e955298f2a080c38455278d0e214c43395230fe9549682b86771421548e14a818903360614120842703cd35c67869521018a1b6c25284ab1a962e7c23484b3037607942f885f31ae21f8c3f087e70b46215c42987650f2a1c1443380410286052c07a92150066085414a819b048206341b981a50366470c4a489bd1326481c365830b20da377a6b8cf0d0be617c4a9080c50db612bc5cf8469096607942d4946b29ee1e640a187650e0a1c040cd8d710fda1ffc41d818d034a074c0e8843b04820dcca9191c31421548e4048c1d238625c44de8a0f1cc6277a6b8c14b0286214c7b68d7110cd548606286dcaa3f546c020551d9bee2742a8dc1b505f20c0419780a6aa3316745b35517a81220249b9551590ae50842f855139ad6278aa88c63327f2533e9658832a84314bc6f053a39c3a507a786c0c528493836a67934f0b52195c9d94a85a83e508454240c59c1a03149fe95091e1a4e8aa84c7ef0fca15c498f83a91c0d4e8e06293fd2a121fe49d155099c1a1b7c25780c527fa4c7c5b2882d0f72542480181251e4a0e92a83c9c72a0b0ef44d954f58f12216460a94f18fc22142062ce0d089e03143f7857108ea0ea436c87070f1253d2062c44f018a541c0628e0d089e53c4a828e48a9e33834a78950d0fc60314706844f0e0e541626c9504a9e353c4786cf410db200bc27c8f0d2969543e4eb94c9143d53c670694f12a1b1e343c58040a9e3383436f84af018a53c4a84550b8d0e0834384550987524202a83c5052a0b3d04a7a55038d0e081c386550181ea53fe7928032a9fb052ca7dc183060153163b294c4a9f309cc41989d6a98b09cca6254f584e653caa78c5a92936136c330946aa93717c4a7385f6818b3834a4d80c49bbb0e0478a40c59c1a1e240f28a3f29e212ac062885d10aa1f4c32b8d4785260102062c0c503ca3834a7884af0db212cc3c4844f29a2351c3f187e10e0e468c1d486570bda168c1d38ddd025653d26eec33302ee036c0468d071c823774a79c9cf191a3e9a6eecc8105c60ec44ef8ddd1341351ea7886d9095612bc706878929e61fa4383870909b20ea42d494f7107a1f4c12c8d46a9ef17cc7928798a9e738343c494f30fe2062438454f39d3e3832062c1e51c1a1e243ff91952346214432b82b729e61f8c7038709075217b42d183a7018a53d67929368818b04ac0c180c502ed53ce70687ff1d3d53c64b78473296a53be2fb802f1c2952665cb89f2a91f29447ef4e0d9c1a52643f2857116ce11dc23a86d9291e2d9468f882ca9db4f8c57954eb85f206dc0205499a932383436c844f04e650baa74d34f2006539e0a793b2a9c7122c2dc5499a9324ff42398475147a2b6468f54d98be20ea43fc94cea933536470694990c66113c2398e1309c2538aa72c77927c5538e7e28f83106e20cc9ba86970d26089ca138e0f129627447b18d2d1d2d53864ea83c71385537e4ea8a1713861de451d54dd937a26fc7188e08a9b7273c1db89dea9b352d436c8e0d291d52d64b784730a0a17c2a44cf89174d51a64ea83b713c9503e3bc8cd2a7c727441db89e09c1b07942278e0d0fca1fac2b891a316ce11d460a86d929aa1e44428885d1f8a52249f14e0d83ca38349fe8c150fc21fe48d183a90cae503c2fb53fd8c422d9a706d469095652d436c81e51c1a21749fe94d50f22535e14987d2a9ab1954a69c65700814ff642e86d909662e7c8d188550fc21e3c3dd94cf1bc2188c2cf85f926c603ec0a1843b242a0cda706d4d11f8a5354a69844f269e03849fe8e0ca9ab113ca4454d38bf64e2aa68c9d5135e270c4f2831307623f62a67c5f128d6011c6f054b583ca1ffc8d186570caa533ca5a91ed0081533e0c58041030e1e4442887c904d952d6a3486d91f8a113c9f181e50ffe468c32a8657008207943ff94690db252d422782b70fea16749a780e10f2221443e481b704da07cca66d3d1139e532e15594c987020d4aa63c9cf16ee277aa5acb6708ee0ea488d8df39be617daa44d4891c1e52364fc93d31875522668c9487a30627eaa34c96f08e611d401785052136446c07d4e0da706273c70689d0a7fb341c9fe942d937e346471b53fda85a0e046fb8bf31c624f261d889dea71751d44058b951a314b2e3b78779142943b65f289fa87ff30ec9c54357861626f2175c2090e1907961ff82eb0a0a17ec1d790ed0c4245fc0f283571e824b2c34f940328161f2a965c2eb21da079428283571e820ffc227862122fe17eca4994030cea0ebca058ca1942628746508a1e9e831b5436c84728f97286450e8b7b143d0d5e1ab90ed0f963d02925c15529113d061ab86dc8f9711b4370435785d643b40f2917f07fe0ebc3e586af06ae) (ReplayFast.packedGroup 6 0x2aec331941b8f62088c3d54d5b931e269475d89da957740e4927857f0c1e198c01287ab124a1cda0f1c1e503c6195caa493c7157615743f587f30ae2214c6ad885683fb0d4c1a8824f03f9356e3b28045018a1abc34f81e5089e219ca0d86d708d6554c0c68d5b0371554e38282070bea554607a80329ab7346ca639553034a00249ec830120720234aa88d5aaaa74f6481790390da255468dc89cb07023f944e5898f134a2eac6fb848b065241b427a8f78a837031434f81e5089e516c38685f503e653f407095231a0e5324aa94abb83ca078c32b80c52a924f1c02286af0d3e1aac88d85f309f203d40a1950100661c1455d87ed1076063463e81d303a210eca0d55239436336c4f94b23890a1b4255dc1e30cae17cc07a911b09f200cc0f280c52a924f1ca8087050eca052c0a180e10dc61abc34f86ab0d12113c3fa8853054e0adcaa8846d0dc206ec153821510ce548c14a800d04820dcc55d8b232aab4e541a98351049e07f446a88c30332481aaa8c4f9006608542f980e1089e516c04584af0966035ca6395510702554e8dc89caaaa350041a98351049e07f444c93d920723f9a9e3c657008a011c6f085f10fd64f1aaa4c657008e07948d187eb223617cc27c8de10f125402a8cd5290065529e1c0838b138d50564db89c11bc626fa5cfc78910a9078e5cf81e30ae228fca8c4b23964627227b9cfd51012202c1a9834f09ea0f1443c8f72a72b26dc2a4939483c703145cf846d0ae21aac0f2934f01c24ecc2d4954903c61fb43ff86e10b92347419894150be220f407d889182362242a0ac6e103ca03ec357869f0236045ca53938183a210ca68ecd071a39078e9d980e10d3e1aac3fa80fb0236045c2e49381056e4d8c370833101aa078c2195381854e0adc68ed415270a4e04aa889d1139234744e95551a86e0e046cf8e36aa9b045c21c5549818a2e7c23686d5003a1aac2b8934f276616a434f81e52a9219542e4941d2a9a1ffc41e884726c61f4c07d8d47022e553e19980d4aa9b1b5400e93b30fea03ec08d8117056e4d8c06a833310ba10e43dd8850aa931b542b8934f0d5e1a7c2f895151bc21fb43ff80490372529c07d53eb972e26da9cacf35136d2e7e06281e5173e1fac9ca91a92a314e563f987eb0aba1abc34f844f27d618cc32a9395008238a442888672a921b5caa693e90b760234aa5554d8aba16ec046954b237252a2aa5c7f30fd606dc18055499cea090c37093852a8e06c42c18bf50b7616e47ca938129ef027c2ca5395889e1b4c36a86550c6601043c8885110ba53dca6893952a8f2e5c4f454f7808206dc6248300a7d71fcc3f5855d0d5e1a7c227885723461d94a1085f501f600b46bf8213031a06949f5945395c6285a9f5cbdf272a514a6bfc7f31c512e7e5cf8a3f27d635fc423950aa41704949054d7f947e35fc41d950aa7d72e7c51f93eb2a6a53daaa2c17101ad53de51f81e51ae2215a9f5ca3f03ca35c4428510f92d227f44dc89db221e272a6bfca3f03ca21546b8c79500812e7e06286af0d3e07942278d71173e1fb4a8a86330caa37842fb949b01f600bc08b8471095e12cc36b818503120adc9b193e901ae35fc6fb9446973f03146b8844f0d3e1aac3fa87ff173e1b5c9f48bdf1a0e4fac1c093dea94f3784024802d04260632885cdf7139543b621a84390662354a6f9cde12842195442a4d71818a1b4c5cfd45b1be611c2062c0c521da1fbc2b883a91ae2011c0228b9f0e0e442c3ce543793c60ec44e053fda94e26e2927c583022215fa5cfcb9f27fa43b42b88477005e11d42578d7109661fac062844f29ee1f94412882d0aba2194213842b0116037ca1b924f2a7b3f14a9dcd070fbd53de022804703ca195c9e3c79b10ad4dc69e389a89ae343b42b88477005e0ea43f78b9f27fa35c438395210e1935c65cf90ed0ae20ea49fe8477005e03ec2fa863308ea12bc3f28825105a0314227910b10ca109c2159437011628bc9278d70a2172e7c876857127fa11dc3f2882d158e347a876cb9f27fa031487680471c92378426c83a926e22b4c3fc882510ca2e7c9fe90ed1c920ea44b784af200601c43fc8825008e378426c937106e612cc32b85f329ee050c0a58f6d0e0220ec06e91e90606442aa9cc09d0b2953a64198cd0a88f511c4d950eda1da2e7c9fe80c50db612bca7487f908d2400c412946b27c24ecc43290ad2a6b2104a8554e9a7fa54eaa53c3b113b54e8e6838ba4a1db2e7c9fe94d9018a1b6c25794e92a753c3687689f89ae34e8c9fc4b9f818a07942278f0d173e1fbc2b88b6708ee11d41d4802f095e12cc383870d2a26548402381f30ae21fcc3f5855d0f3a195c2fa80e10286052ca7e808b01ae341c6b889ff202226626b8d4a71ae219dc9e9552181f6083429a85f4aa271c1c132870ca9df0c2c1908986973f3c3406281e52a422e7ca9c94ef008e01140a9879d0c66113c343870903060624a8987e1060254f2a89d5350fea20048f78ca12a262cec60e8a36a9df031478686db095e2e7ca9c94ef0cba198426d87070fc655142cf949aaa8b54d42d495438bf6529aa9ed53d194255063b789c12a7f32c44e9553d906632865098677194154de1019536aa7711dc1d48df2aa73031478686db094a12ac6a58b9f0cae5462a9bc1b1031950d6a1a89bcaa5b50d44e055198082))) (q (q (ReplayFast.packedGroup 6 0x113c9c74d199016201c68c871513a62b7c4f1540faaaa078e556954c82d705acaad80c503c61aac412882d2afe0794a07846f15a6219436a957ca79b27449e689c8a81f55fc355844f28b611c4017948916ca560ca76957b27be503c2af89daaaf75614a07957b13915616abd89d8ab0727d4443ca011e92221c61d5489a8ce4b2c37094f9106618cc2f885f50fd61fcca44555b818a05ac0f186ab104a20b4abf869f2b061b54aad846f28bb2094a2e882c997b07cc65e55838d562094416957f0d5e1a7c22786e10f72381c38484db28b608c42b88e2b023617cc7c182731392267c4eb86330cc204b45cb900b1ebe12143ec856b0f0656062c786ceaaff11ac369945d95a621929e3ca19136227d4a2e89c49d5b27444d58ead137d078e0b580c5278e1b5436981e32afb09cc4e889c9279a275aabdc63f172d55e617c80c1060155de242957593920edc4ec557381f617d2ab8c8330ef255be50b91b913f5521ea438a16a9cb20cca728836aadb367c4e0556b89da39ba3c5ce1d0f162742ab4ca37138d559e50e8a1913624f9c4e25565856e0c029e3c16b03c64f1c7309466aaab477c4e9554da3be2742758ceb113ad551650c867d27dd54863f58e48aa0b275430889caa9f34b2ca0a8a3b298b55544e852e582a6052c2fa52bd86e62f7a8ecc55d26fa39869658bba98e3274495289d28f1730e44e941e39cc2031434f878b0ae205ac0f186d50d5653146384e61818a1a7c3c58571235e078c7308f73aa161e340204e6185ae03140b581e30daa1b4c0968273127e25744e4899f13ae18fc2428833216e1e143c18e611f312c8e59189f48f1703140f186d50da605ac34f844f28b61c1c38687650f160834724855d26fa18fca7c4df59c921faca7e92e50601257ea82883483c705ac95e8f73018a1a7c35581e5089e078c370955b0ae211bc8d7895f1bea21840f090a50cc22dca852c11701f507868ec81e1087137d62b891af008a1e74638c8010e1206243fa495f98e219844af4dcf810e16a24afcb7301c242944af4c71808e54bc5b9863312bd078e7b9816b018a1abc34f81e50dae11ac0f188611bea31c46e791af89b646ba6e7c1e5018a1a7c357816b1ee64af436b81e310c211ac6fa8c710cc2373a8d6c28b04813ab615783131d59373e06286d7096612bc0f285f326c64ecc07d88912a8a0cda638c7f318e2012426d91ad1b9e1c1c38695210bea0a7caa64df5808e01143ce8df5087205b4a7f5541aa8220ca0f1c0c508da05ac22781e2a57b3dcc0b580c50d3e07949e386e12ab64af4195846f10c2476421a828f052a00cc448816d215a0102ab1c20d03194b960a985f4a57b4f1c7b9816b018a1abc34f86ab2ab611bc95e859925ca558c33091ad89b646b2ab1c047008a05240a7879d025653fa972d55b0ae22dcc2f884db2a5e4b940205561805a03ea972c2b71c52542a852d3ad0c7e3e0c4eb8a1d13ce27d496d8adf25ca3f943319383076613d485252bd8ae216a4038949b09b655845b98633257a27544f28b3b143d4af695e955d10660c6c806555d8636279a95ed55d257a502c80683b728b14af695e89d6aac354bc9d9555f86363f2a9e3c16b018a113c23686d729664fdc30894aca33708dc1d54f73a78e05ac062869f089e466caad846f2abe18cc1b985cd1f06197438481f3046200cc08095612a8250c46838f72aac3558468388331ee70b3c4eb8a1d143e2714a8780611ee555864199430aabf15c42f885f309b654bc907555d9066402c4fa555ba8b611c4383870d2a2600bca9080470f39466e0b5919b0189257e7c1955b13ca257c50f555b9a6a275c50e89e71cc627129e3c3a702d60314357869f03ca466c370832b26c211c42b893c7056e31c426d94eb8e0e19742f853c7808e0114a97879d16e61c240a9818305ed466e1b9846d0dae52cc8c193f6989318cc6244c71841a1c244b9818c92671fcc3f594eb2336552a0f1d3bf2816078c1db89d518e2272a0f1c9db237227920b5c0c50d5607940f1882d182a05ac49993c7241e3de2aaac9c91bc6274aa02cabd142950064f78e771e693de62f985f70caa3782499c16b018a1aac0f18825147e24cc32b95349d030d4c1a7813901dd24ce0b586e3018a1aac0f1882d06e6209460a8b630d3e1a2422785f30be2038408d84f91f1200cc10a823101f6441c0a1883b0fea0a9c15b89330dc206ec74089d3286e2ddc4f14e81aaaa356e66d89c8926712bc259846d0dae35f406b9401280a4ff4a1b910d130e2614499898a82d7031435581e3182a20b45b181e50fd615c40b58f79241e555c31986551ab63a02aaccc451329356e1b9844f095e12cc36b855d2ab202b4683833327e24f646ad910d157a2652aacc55d1892552eaa58040aaaf215ca1085f49ef31fac06286af0d3e07948d48f790e0e17a442b4f799afe01020b5c0c50d56078c2b887eb105a30545b181e50cae4f1c42b816b1d03347c238416b8eca1b8c02285710fe61fac2ae86ab105a0dcc40186af0d3e1a240f2844f0dae11acaa9870d031a17bc0b581b8957719fc7bc416b85ae04b47219557015e028c0ab815902d600cc81782151a462aec4bc89d313fa278c9278f390766104255dce431576269496989da957740e42c1857f15763bec6298f951d01555e19c92fb011a4f642dd8d5b0afe) (ReplayFast.packedGroup 6 0xbfc7bc80f701f20ae417781e5089e1b7436d84af09660bd432a804104160da41b98ccb073a445c019817508d2022c7158f0d8ffe547a715d36301ae4f647868b7d26f5332e15c8f7901f20bd432a804104160da41b9844f2a2d0bd615c844f1996555a177c2ff018a113c355869f0d5e0ae43fa93890daa1b4c00e93b7277e20b41ce839f1c56555ca2d85f71c920d840c681a50cc201240dc85c505de0bd49f89244a77f1aac34f86af27121b549db86d3018a0bfc15c87f503ca507477e85f71c924efc1028369046e0e5c40095970a4e14d499353bf81ee113c71586332ae24efaaa4c2a92219507615c9557040a31541b481a5072e5514a0e8c0713de12145cb87d90d9d50767219545180e25d44a58a1713de27842428fcb10621b429dbc0c505fe0ae43fa9549276e195441e941d2b314ede15c85f12aae3784102804918f94e2606286ab05fe07949c493990d3e1abc22793b70dae419caab86331dfa17dc07b803308de55c4a3355578be217cc27c91d981ee00ca833c2b9040a31541b481a524b60e5c8ec93971722419a8ecca2323b24b2c41a8ae32a1326fc1de89e0a3b326044a88a19143e476457153b78d3e0ae435786e108da11ac9db86331dfa17dc07b8033040a0da41cb94cf2b214ede15c85f301ee00cc1028c5506d206941b983972b224b2c5719486a713031435582ff0d3e0ae43fa86af03ca3de43ff80f9271217c432a883d281a01048308bdb03620dcc370846d17be4fa29c4cf7901ee1aac34f82b90fea1ffc3578689089e13e46f080330092143410a820518aa31f41b481a503761b5c1b98397282a288c5ea82a9240e001c1708199027a22fc7c18d030772095c57189e0a0cb28b42b59064a1334e34704871b2b1d3d9650689ab137e06549034df58ff24262665c20506d20dcc1ce951698ab08140c645e9938211e681f899c85ff15c43f9855d0fca03140f2844f0bd211dc23a847907520bfc017803109c212bc2599389104a20b41b9839b2aae3054a8486d90f723f140d193b918aa03e42fa83710c66060c73a8df5276e332c34b8693249e160c81785b90b76089c02f848b149931562b8808b02ea3f149dc85711f8a1fcc3f5855d1eca14dc2f5837103063154046830101ae4edc66595a7120206544c24f659f8a1fcc3f7940d2b2e06949db95a7180e3d92aabc0c50ae217a41d4805b018a1f949c495572731567e0e6826caaaf113c3f587f30bd203143f293891f8a1b7441683730ae20ea43f781e52aae0dc42f588570eca567c0c6818f03b60d24ad3c697240e26f2acfc1a52b2b3f1436553898ae217a41d480c500b617a49c4857108ea1b642278fc5291a56549e8958f832a26ba9c4c5710bd20ea4062844f00b64e22ac2ca11135e3ca450b546396ba22528ecd1d9143a4c544f351d98ed220c47e589e2a28f451c4e045e98bd212bc2b885c4989305ac4fe45e98ae231242f4945b018a113c02d91d928c64efc618956ea8c715c42f4847109fe516c35787f30fd61fbc06281e52a92563c8d1885d0caa56628ecd56f2a4646e4a244ce18fe61fbcacf4c498ae203143f2882d073620942f48471005e022c27f945b0d5e1fcc3f5855d03ca113c02d91d9182a1b543dc801d2b4e18cc2f590a906e2060c6708c4901ad338619c82f919c2518cac283bd27d5569e00e85710116123c3f987ef0bea14dc07c940d2b2e05d40d280ad01ae49166708c0728c147662b8945b018a016c3f2882d0fe61fac3f781e5089e4e64aab8371031a17ac0d288570eca2b8ca0045e98ae21f94062846b248a1a7c06281e508d61b4c22785e92b4e016c8ec55a7889e4efc3f984c70bde569c1b5837114860dcc0f992cb290e19f437c45e98fe61facad485e90bd6016c1b5955706e156a63f987eb10a633ec43395a70bea03dc733c033072e399a969ca1513c24b4c4d555a78fe650842f795a584220dc29dbc9bd13be0ef49db55a3812e34c2ad0c63318415196a328a1eab3f01040d8940cab3b18444fd559ba6ea20caaccc041281a38a412d87d2ab2f01040db940cab2b1a5ca46d48d1421564e8718a5a999726944fd8ccb1371555e1b0820b2aae4ea4a695591943e28744d889e71432513461b540da81a0102ac7d5490da611c427f86af0d3e1aac06281e52b1e1fd42f888470caa20f43e9934b0082096c0c6558f8fd6468c32a85eb15320102ac6c78926d1562638395130f3955ee97280a6aab727044ce8f9d13695156a2a8a00a95b15c4a4d934f1bc249a602393b2a0b327844df891f13550a8e151824082d7184450d40c5818a05ac82c862116d21b5c93486210bf6113ca565269818a05ac82c862116d21b5c34f86ab089e49a2a42c7731a0549a65b18a610c4217eca4a8e4324d252146838c3b134a26e49fe8a6ea4d317ec2ae85e30afe540c24b89faa0b341640b580c5089e556c36986d516d217ec8bf82151f0609cca20893f139227544058bbb15e618fc3c28f6b9ed649a29c7cc3b13b541660f2816b018a4e3c236917f0c4615c42fd869f0d56556c36a957b20b21d943c49589175e562e4f98b35142d562614c885d087210d4abf95832b0f05bc19b505990ba416442a85272839560e3c89272aaff0cb47168b54aaf75224a4294d0aab705ac062938f08da113c2fd95232a56202c6adc3811ab55226a53880aa71f)) (q (ReplayFast.packedGroup 6 0x3b62357c6d30daa022c7a0956b143e4f1caa281a5056a26c43fd8571063e1abc2d285ad0b9201c406880c305fa0bdc3f483d90d7a279c0c78ae48d5f0ad43fd85710bf62e0440589e706e61abc545556b8da61b54618897513de26ac579863f090a3d8c6988b971ebe04f43ec856b2b01553e847917e850b340c46d8284a95f2dcc1b6823b22fd5186278956a9e831b4c36a8f41278351948a58a01278e55144fa8f490c220f640d284850b7a2e2c04693291335452e618863f27e130be0188c2e9e831b4c36a8e2ba8ca38ac710ce21140138ae6c28bbb106256ca710d15d13cd31a67218c6899c726ac4df81ab19c536167218c69295e26044a88a19136255144fa8a1f1e92279c9e093090cfa2b040d48a37260a2e5c09a8d03240a2ed2634d43b157225d44a58fcb142d2d9e11d83ac8d5f1fa43f087ed10021af41ec8c6881af27d48bb8a1c818b573450b408b81ae03145b3808a8d57214c3f0882683cb468c3f08c18818b0794062469f9c423ac2255c9d113ae271c5a289b288ef0074aa741e583ca022c6c28a61094a56e42f38476894b1fcc2f2908e88ef1abc7158d85057212ac25286ab011629841ce869f08ee079453583690a6e08048a54e2b8116035c5b44d858d5e38ac06b8477011614140f2844f1e8218c407b8129246647141b588570fe636127a0c5fb0bb91abe71586af0d3e1aac06b8477011614140f28f4114c2189c1ce8f3d10ca46b423884a50956573c3cb946122953d06045850503ca3d0401980f70252571e15c836aa8c3571c29b514b808203e4adc4f4181ae022c2828c2e9d47287c50d89e52296270a715c0d7011614147514c65934a06ac4dc44b3987627ea17fc797091e14dc02040d78116188423b85050bf6079422782ff18ca035c06294930d0e518206bc2ff03ca11dc8d187ff0fda1fa404585910a0a3194310917f0b3e188c22780c508e63d048e284b30956179c07c936305d657240ba80d71c8608141b4837304763d940c681a51c555726673949100813196045862122fe17ec0f2844f08da0314632952305720814ae554618c4245fc10482eb0bce4714ae092b898cb022c310846d03ca0bfc2c880c50d5e1a7c8bf859f0c4611dc28285fb089e468c36a87ed0ffe471400e93630bce03e41758c6502ea035c102818d06d206941b99461101627cc24295c58cfa1b3a632c2052b890bfe04586210bf607942278c6505fe0314ae49492ab9f571c17555cd97022782632c08b0c420bfc28281e5089e03147a095c91c2618fc63255c9a2fe082434395c8ab8749246c342ff811618842b885fb03ca1a7c23680c52b865724a3282ff0fda572e5d78368ab9345fc38695c78bce56e2ae2c29924920902ae1c20522fd5706924836cab7f272463189caab7b27244d189b7123e2762accd4cf143943c621c90f108692a3e1ce8a8e8bbb51e4acc8b7b2add11de04581e5018a14142f091c50bba56ec17f8476ab7717848bf95b98572423a17fc2b905fd17069f685c0ab6f18444dc55b586d2096421a51d793de26ac8eb89faa35b49248d68032a7030cac9c08b6c99c727bc4d58ce3132956ce3bc93f097a326e45e8898eab632ed452882b3174956be402871b1c6d4f269e489ceab5b2714622899aab570a3c21981d304d956a6922922cab4f06544d24e2ba13238aaad2c9ff0abe5262acfc837277a30e48a3559993fa312461d51ad840246b2ac8c9df168226f2ab8c1b504d9545e4f6951198c627e2a6bc633283b30849f8c9ef18c627ea9f7c2012b3e0902513ca2706220c4c4d053d98a4e14d43e953bf90661de49dec9e1168226fa9ddc28f27113de6389936485ff1aac34f87f48117022c06281e505fe3de402d4d878572361a5a6cb4d0e114dee2fb83610e19445e3c486572a153de62f68ac58572569217fc08b018a0bfc8ac82090be603e42f884db03ca0bd4548823b0d0e290c714804085eb0ae41b442ef9ec6340a045c2f50f42022c1778fc505fe03140f2844f1ef218cc77e85f71c922b14401911703761b647a0847509c228f456c8df506e60d843dc87c927120104286937b1f8a20dc7c193cf0d2e1a4c11388331f53095c3bc894b13c21cd41e08fa8a76f05945c4537b93ce55749bd5389836209b29bdc9f512a22604319866127de14346988f5f172e2a0c8c7806b17c5445e7bc863301160bbc22794191f8a20cc9dd959a9ed71de44d54ac59ef218cc17a808b05de113c88b86d91c262b14a32937b1f8a3e0c9e788330d26383c12b8731100a252c7b589eea6f720247c193cf0e361cc44a589ef264f34c47af8b971fbe01ac528511781160bbc7bc8fc5275e18cc2278c649ef30bd404580c505720bbc17f81e5296a17c4aab84ab284208141b4839d046e0e5c9934c659f8a566c9e28c6485eb0bbc04580c505fe0794227951105e9332e0d982f903b60632045c2ef05fe03140f28f7901f2022c66586d912de4ef40208791041606c4148826c9997022c06282ff1ef203e417781e50dbe12bc25984ab1996195488b8041182a49163f091eca22f3de407b80f90572113ca6a879104160da41b98ce702ea0eb4018828d08ee09b43e981a5030e06dc41e87f526c633b47b285a301ae383c7218e2b937a2f5c4c94ce78f222174a6b4ccb818a0ae417f81e52a2a555c3f487e1040a339c9db408b818a) (q (ReplayFast.packedGroup 6 0x188c055886103c20ebc1ee83db19c226044a88a1f13ea2714a188a1d0082203c531941705520b8463c850d072204fc0d68454a8a31c449bf871127ae03dca2886fb0dfe451c319929722b21fcc6a483af106a33843b78c48a8a317d43199147906e20cc3b79146a7af17ec6708e19943e480c4f34ce1900e27cc50d87978ede303a17fc6af05fe38646c286d719c20ad41ec90670ebe142427e871106761e5c1ec82b50be21fac9e381a517b60dcc40493d6a78f0c0417c832d2af5419e1cb8ea384660da2670c7112ace56cc289875f09c213f42848ce12b9617c2670d3e90fe64b2c720945f10120dcc089836903e60e449678975129626ac4df888910e61f2e154909e8a270e5c17ac23305e90bfe70c8d850d5e1a74370851307b25424a33875f09fa142428195cb056a0bfc2f887eb19951e5eae594b08a273614289863328a20cecae595d68a27361437087970d5e1aa4289875f09fa142428185f50be203e4247853719c1144e70c83970d5e08e40168d850dc21a9435387110a2615c475185fb0f964b2c65289f3181e286a751c5ad0b4a022419880cd10c210f2289cd850dc23864357871101563a8c4be8a1f142e270c50d92cb05521eac4198acf157a144c0a091ab14a93a8e3578d850d521a7419d95d7259620d41d790669c33361435786a50d4e386436b8ea328ce54243af802f09fa142428183ad278e572c17fc2b50bea17c407c87eb06ce546c17f5509846608fc9e34ea38d5e1a9c3528d851c321b5c3888ea2a963575c50f53c7856a52c41b453c1a59620d2751cea3146e4b5270cc71106761b8470c92cb27821d7c017921910664ddc9d653c186763864ad98233047e0da415a93c09c33386450f53c1aace56cc17a4d858d5e1a9435486a70d3a1ce436a86d30e9e1d343ad80f71b0a49249e093c725af0ad496b53c781ee4f1c2b8917f0bee42b426f53c78c6650749e353c181ee534c9e0545f900e517a715c435087205c419b4d859c5618cc07b87112a120ad4af4836b08620ebcacb8d8522fe42b2af4c71106e6472c0929133283a57664048a1eaa1354249bf4e2b81ee534c71583af1b09534e8bf8b729c5703dca6982b506d6472c5b98e2aa9a703dca698b7322964f1aa69c6231c554dfe50f9273946e279a671cce313e528d62428b970d9e157c632454f8da61b5435792730a9e1f843f287e70ff61ab49bf83f107de0fcc0dc80410caa28d40c6537fa346195432b937f00825034686820b17b621741b8936d81ee0eb28e3d36d18ca471c7da537f8c6608140c68369034a0dcc9b6d3f10cfa1b3c8e3d5e710161214671c61113d1153e04586bd031e49cc36986d50d5e05f40cf82b90a9e4dfc42e8b6701ee4db41b883af107e21141f783f321b21fd45b983330aba02b48648ce3157a0aa44da89b9238e261a9bfc17d26fe0fc41ef835b276a0a749d4878f0a461f4a9bfc17b05720dc407b80f916ce4dfc02086552bb14dfe3c8829304d9153e15c808b0a9e0da41b787c7107e03dc3fa80330bde142a939c6d50d5e17ec93987e10fce1feca69885d1bb2527c1d783ef21b2288c5c089a126fe26d2a69cd0d1cba57a46ec83df29a6468aaf4ce5d276a527a72ec6551cb9527e1b585e1234549ce357808b0d7a527c93955e7890a27caa4fc85d02fa067c8bf82b91bb20dbc1b485e5293d57663c78854a4e7022c35e86d50d5e05f40cf917f0572153c0948dd900660f7c280837119ce178407c927310a9153e15c836f06d203dc1f883df276a00cc14e878f0a9e1f4aae7c3690fda468a357c08b0d5e1fdcaec86830d7a52acaf095cf14c23f5c1cf80332bcb136402d55cf8d0608eca0195cf1fad578634187b918a152ae3fb94ab20c1577e1ce8a60abb31a14aef95d92bc2578e36b9466abc3577c357808b0fee1af4aec817d2ace0ad49cc8a6104763cf41b483d910c9577eaec8e60abbb3aac4d555d98d0a5762a84ce431842542467455d98d5e1fdc04586bd031e05f4aec819f02f62984830882d0f8e1ee43e48373073e481c01989c50a16135ca5795db87da0fac02055d981161abc3fb86bd02fa067c0bd8a6120c220b43e387b90f920e7c019850b09ae3684a57c2b906e209b473fc0f900811abe3578e7f0d060ae402d82111fea136426d8709033e00cc3ce80f727f62b127fac05b0422063426d870904d21e7273fc6af295e287c19d95d69c3326c450c8a1d0ece19f4a26898116f6367c70c86f11fea1b2c08984e71cfd575e50c8a1d0ece19f4a26898116f6367c89b8e190de2044c273888d11b2422c52a55d5942e31ec50d55d38bf6574626385f0ab9718cca6755c983e60da26cac7e7211e3652ad9d2cb195d48662b8917f243156069d68832a95f1abc7304c55872e2f6c62a4d958fce41ec1b546af8daa1abc6ca94aeaad7055456254af8d0646dc870804101f22b141d783ed08013656a5786af0d0608446ca8708a95f1abc34190e1236e1b4c0458683295e1af43f287fb008203e42f985f909b255ac4ff855f275a5262ab5c5fb10160dcc6d09192a95f05f4384870d0eca20d41d78041295e03e4aa2c7f306e152be26c817d008203e42f994af246618c2870c78d21c1075e9fd81d6a36f136c8db532987b24ca27cbc6331e922e5a7a0c3911f2d3b661c8880a95cb20dc41982570bf645fc405866d042a) (ReplayFast.packedGroup 6 0x120c123828111b623746818a5906fe038c0ad8351028219c22e0c137016e1fdc0f08b65143a28643b386af0e222b7407b89072ace1b5c3d5854913e9078609b80b70fee1a9c4f381e10d061d0435786bd199a275a0f0c13703c21b5c2e0946683c304dc4f385c1143a26c413f8a190ece1eb438881e08b8304dc05b86d50e9607863579440826f1a9c05b81370e821fdc34186bd033a1a9c05b81370e821fdc34186bd03c21704591840502fa1c3426c93e10bf6298431082152aaa52cc13993df0b022e2c31f8f1301061aca591c741164608ec530886520c12fa64e582ff99a6276a09bc2ff03c2170405b813717d235cc36b92cb2782533c1d786331e161c4456e881710324e0426393e3a5d219f437753818be217d43f587f327014ba650a8e770f553c2e6b986d70fee1a9c785882d0746496c8f78f890be61fac3f98d209e171fdc5308d9b8342505a5f4c1370b8207849e093e30cfa1b5caba92cb148904de0f085c1281d019e1578b7717d204dc0338a3296471fdc4328f3c9577274c51d89c085ff07842e082ff0dae53e2255cd3709550bfe96582ff1279170605b86af15ba0e7c31380f703c21d049658833278218cc1d78d9b0be5078605b874b0d5e1b5435381e104e630c44e841e18e961fdc34186bd2bc2418479e823b14c102de2e094570dae3c2c50f81e113ae2aec50e895113021a9c97482ab0d063f546fb8bab0e221cac2fd80b7056e2c8c3b287730ee21c240f9950f226a04e40838a5a964727d42428b231ffa32640d28633011a54ba05bc32b065e4bdc3fd80b6aa5f0bdc17e83af0fd654267aa9382a8af17040f094409e172aec2e08a1d143e07844eb86a71e1606ecaf18683138a0abc4a8943107020b3c9038a7b1faa2eac3fd8a0100f615e46ef87de9e1707842e089d7138a0abc55d8a1f143a25444c089b1062629bc1e283c31e161dc49f2cd031fcd451e30d861917693c2e0d5831313ae0abc1728a6f07860f144c095390da12bd6a618313135a1c544d5493d933e27449f289b28b83078455d85c10dae19466b595548b832bd43418abb03c21b8449e865128ae1fec35287e70fca1f843708f0b075e2e9c046914710621dbc2e0514783760b5c8a38f0b075e20cc3198bab0bf617c48d785f309b254bca8f545783c22aec370893d0ca20b5c0dd9457228d537e3888df6a28f253c4be89f3228e286a785c2ab1e15515e35381e115762bd4370893d0ca21a0c6fb87112979514608e85f894f737dc55b871114f519460dd89c913a61dbc4ae893f05ae20d44198141090a19443688253251924f655d86e103762bd434181e11a0e514478583c7127a25644e089b7228f2e443b78651228d3c2e41a8f0b070237dc3888cbca8a3078455d89c913a626cc3b78cc910694f5e14087b0999312146648c9895eb078455d8af50dae4f5ca62945128ae1f843f38303259620d41d7925b05f1515e0f08abb15ea1b5ca6286d7270a37dc3889456a97b067435e54578d4e0674a0b54518dae4b2c4198633106a334c1d794510fc21f943f38ba7270a4b545d585fb0be63e240a5920f2703045c9c054518dae1a9c9c28df7156e1c440c794178d0a1af29ebd4c52596537c1c08a3b2ada26fa941c30b136d359e18589b895eb4fdc20082d723be5534aaa8715259625744cf867d0f5620cca2b81411b3e2dec9ac84ed0d452aee0f08d6715ea287c4eb86d313ea1b544d8895113021ce434186a705560e0418f92830d7a1fec50082cf1d0601ec7a487df260a2aea941c9b1063e29f265eccbd069d2bd60f08d670e721b4c36a86a715e93866039858e95eb386457a82d70d061734317893b12aa26bc4d1838117560aac7b191470eca1c240f9913506a620c47e081071a6222bc7d85147890a20d436883c907964a3289ac3811d5b0aac1a74af58d06173417f87650e1205f435e87fb05fe39043c1862f127625544d7899d134a0e041e38af519613866341893f12ba27544e4899f063e121470c82d71d5a1d94384817d0d7a1fec4e593df0b7220c47e591349d5b0c7c7b18485148a326441a88330da21f6c33f813f0352163c01e805f11e60b3c1c583d09c333d8c242831f12ba24fc68389b314de45045f883cd213e22526c2ca7b05a10ca6194800f012a16fc09a80bc8d4f1a9c0454d6783c21b54369957c88034a0c756877905ff28ec317899c83c31abc388869d1b0a0bfc3a190a101ee078415a92331ace1b5c70c840106e6576440489af13ca286c13f90bc9c3303dc2fd812906d60ebc70c880714364eb43b788389acf03dc91982b50e22451c3888d6726fd48ce92492d69acf359c4f98a1b0ede12147fe86332465359e07b87111ace1002919c0f7297a17d28a3c0f702524b5c9eb440186de1bfca0b41e18d5e0bfc85087450e86361434e868903c21b5c07b81010e2248cca589451228e26044a88a1f1362279c20089c5143a09fc1c58b8719e60eec1dc87ad032214542768a5aa9634924a58514781ee451c31991590bea1fcca5ec6fb0dfe35241d7940aa46717ec094862310c25144a5e8401075e38ac9198259053d52f6403894f135e270c50d89ff0ede06ac43987ab092a1b42a28ce19100e270c86c83bd13c9078607b871128a249240f094b1a82e1bfca2fc2b906dd505e2fb87f32979338637f836e83c31b8408085fb0246))))) (q (q (q (ReplayFast.packedGroup 6 0x47ae07b94b0a27f02dc3d086df006a064cb04863f227e47ac139899f2acf20dc1d795eca3d702dc36f8035032618fc3d09609227e124cab38837075e57b49fb95b30cee55b48f555edac12570a53bca77226547ae7de92bb163657b289fd13f127625544d789a11c8620cc3c187851f964aec1e091eb2c0d44fe33b8575092609cc72188330f061e14ab3956d2c1627946df913f20f2515ab05c837075e19dc3718b41078228b444f88d32c162754ac789c31e4e3e9cafe82b509e60ab4af0873506e6007c13c91e712560212b05d2bb1f7a29641c7880b032a044416a56098e7a13642a984690c3e142aafbc2d90fbd509e31995f724920ae4a135607945a58166df8a58ac0701440298414abc700d40c98633106a1d94af195f79e4a4a5aaf1c5fb22fe082438487f1284e0dcc40593aca84f45fc10495f70e15064e31f80b7006a1b7ca13873b011657cc0c995e2ac03490439d882b105a1ee43f187e5232646dcafdcf812a1557d62fd857f0cd613acafd95f4abc720dc1d795e316ca2b4c8c995ff84e6273aaf1c3af2b22578ca6d41938e76022caf984930f42064c4d28955127619dc4198b1b106e1e141d795ef0bf6183c309945704e608544cf8033073e464c41641938e76022c0c955fd8cee3c9c19282cd01263e9c1c484f31db557ee3c195f98a221b22afac5fb14c21604336866b042a4ab20c9d5f30e76064cafa89db16ca217c56987e30fce20ac1398a611396082417595f78bce0dbaafacb3b139620dc5a083af2bc626e20c9d5f3092639d433b88330f0a55b40c955f38e7613642a986250a15064e58d86770e761e84af785fb0c1e184ca2b8909032608a47d3857d2be64b4642f92d0abe7390c16a55ef8cda19ac8d38d03121a152c23084ef0d25578e15a936fabc236dc9b754278c7e02dc36f84930f42509c4b8894913f228449e98d2d1742202c4198b1b0cd608a43c284ef28ad509e31f95e3134a19dc4aa9426abc718fc73a863f016e1b7caf195ef13fd57c658d8e97106d57be24987a1128a20cc3c192bb1f7a1e14af6cdbf28ad57ae7f28e96abd324342a555e38cee18fca13c8330f0a509c41b55e186d60da407b957aabb30ebc1db83bd139626e415a8db72a5d575e0b393370ce613ac90d4f539ea620d412482530385574e2a58672ab93190c3228a2d14b2185c1c7880aab6706a43c291c2a8f327fc23094792afb13d4349557b841200ca98dc38f2636202aab6c00b00121b3aab3c31f1ead55360a68040aa5f29848ac550f89b2142aa7cc4f3100d4aee30a92baa8af009452c8911145a152c8d38670989f113c627808aa84f314c5d2855f027a01a4a07c5950b714e069028908a51b1914243461b8c364404405528b88c21cbc3494cc382ca19ca59bc519224904de3bc91c318262ae45a2851d077e05049464035816e3f143d08035100604dc4ba894b141a26ac7938195063e1c440458697166e13cc4fd84591986278442f8b9d042a3be453089d121fb0e6c4154b9d863e1cd448e8923111a020c5ce82d09987065418f869708b23c9c27991f919861e0c94583c121f94a2e18f8d03123a1cd400f9187055a47d287ed2050e6a24744918d03111a469c87e4cc3832a0c7c34b845923f21b243658833106a14740a0805d0b1e3d6c8cb4b378c421fe48998a3d00e22cda0f0c08307120b5209bc0b7006a3f1409b840516ca2b643f087e703c12c8e159859483c32c8c2e681e1134a255449d8779180e06946618f0b9e1620ca661c30319863902785cc130a3a301c4ab8be7157205041299075007a28b474188f307a23d6c63341e18ef20c7c41991c31826078455c4b238ef225c44a489a91066304c9ac8ccf164504de3bc8035016e1b7c4198633026e15c431087f907f617cc3df808b0d5f16942bbd1330b863db209bcc0715721de44198c131c863f142e6813704a6050428e800903c225544d0803d077a4a2a0f0c95704a614747ab862f1e4e06540f041379f8a1aba01ac0b7026e101401a894f12fa284450b89af284e20cc8e181a903562c8c6094035826e101405b8fc50dbe124c2bb8575006a25d450689ab1e4e1cc439793c50c7e36fc6b9c0251fee31a647f84628803369c231403588020b5c2ba8fc5092617343bc8c69278a30b45ca8bf3153e13c4112811300ae23dc47f8b75004a00d48924ccd8e36255c9e28c2d17e632be15f923098d31de44b88949135220cc609935916472ae428e81410c5e2cf22bbcfc50aee25d44a58a0d135627ec18f8f27032a1cc439793c508b22e941568d8d14992a763088dbf14c629322bbcfc50d5e4f146168b9517e6569c2bb82bf0fbd1abe3bc8971135227e45d2855f10660ab45768653180e304c245858e880310047e28779106632bc31985c117e61c6c07183730de21fccae445c1935221cc4de4137816e3f142e68c69026e25f45088a1728d227944d78c21284e301c609958f06760efc4ab8f270a3a078602e86970e3a231c468843f2116134454e4137816e31a47218c3112ea252c50689e11356573487183c120f244fc1c5819505aa044452c8f631459038e5ca95d3153d035e3bc89d0816f04dc05b87f70d4e035c34187410d5e1af40ce944081af04dc05b87f703c22d9450e8a190ece10144a889810b82275ca2082ab03761b5c4fa85491e06035ca0d8c7b14aa) (ReplayFast.packedGroup 6 0x1026a7c5711a9d3e0e22f8f829dcf3f142e685fb14c2188410a8ee7279e55b431f8e75184220dc58d89ef13f62744ae68fc09dcf3f1419d8ee712e24dd44f68a0d106a2b8c3648c210c86094c23f805d2383231c468908b17a53b9eab6863f1cea30844f789fb1dd6586a74fc5431b6f21fcb05435d8c7e1cd401a86d9016e47bc1ae89ed1b6e273ca888ad91dcd36de39d8db72bca58026dbca610bbe1784a32435d8db251f439d808b06ba15c43fc8a3d104a44cc3e387b9024a543c01982310e121fa43f88e9e86bb1b641ae947d0e76022c41987651b6e00bc01893689b6f1cec6db89cb16764b444ed4db78e7620cc3b28db709b642026dbc8330f0a1d9473a8b1b106e19dcab691c10aaa04b451695eb2aea0a6c9ff435da8fa1cec0458833106e1d941d7835d26de36dc017936989b24da428587e30f8e20921aec7f10fce1c241ae882ca9934904415547d8e76298431085df0bc251944198765126219d4ab6947ca8cb0e7410482eb0fe20dba8f7c63f0e6a00d436c80b72bc6545c36c95e323de20cc41b8765075e290ca3287e50aba2d94aa38c632ae951964198765106e0ebc521873b0be617c426c84db2a0247044e595d9196251928e0c555106e0ebc41987850eca2c6c73a86772ada470459d8cb11f8257aca6489d8a38327240208b7915620a4411393ff238147be33b956d23de51f673a8a61042a17ec419883716361d943c2947d2aea470459d8fc12b9a276a8e0ce751396271c7759251238151f653086250e7651f2af8cf5b0fbd51f65b2947d0fc646dc2aa55ed86ea0c6c20755e38e76022c2b886210ff22dcc2f88a3d104a44cc26c87b90f3254041ce93b2a3df298439d95e323dd57ae33b8ab116f2089c77d95cca8cb276ca3289b8ab9b19dcab6845f1eb615faa97c5b10d9153264db946595a60cac5a951ef8e7654bc1ce82972b85353e3fc85a48e6b02dc3d080350db218fc39a94651a9e4f3a83bc56b0fbd353e7e281bb1a2a2c6c2428d31011a001c95d8ae5009e438c6098b0d106e3d7c54181a5075e04f44df82f723de00f4516830313c2238452c95cd071604345c44d15984227ba572c7310d2a0894404491d856e353a39ac63f016e00d436c85cd1a2a25c44a489ed142234b441b8b1b1d921cd44e78fc11d2e22bc1c18809043a2e5c69887dd1f62532239ac0b71a2a284431f80350db227b439a8837075e20cc3c28765129225c45728b1b0ae241dc48e8b9713be57c43ee838b063623e451b4d15ac22345431f80351cea20dc1d795eb2c3e51a2af5cb1b0cee55b441b92bb2bd641e4698813d2bd9587ea7084851a622c3404681a523dd584631f9096ac1b03e47b95097906620dc3b283af148524762b886d90536425c48e85c9066249242199193019a44caaf8cfdf1a0657be09e8d30a12f1cf426c909b0a161c2c1b087c721d9013e02a804f090a128283bc08b12de425c6a24d15806a1b644f9863f0f424aec83c8dbf12ca250c58d88330f0a515a5c6c2b507b2248692495e0923b15c42d285a70fc61f9c8c98d4924922e3239ac63f016e00d436c81bb0f421cd4a8b86e30cee24744a789f313fe34544ea960d15612476371891d163624844a2896913960aac1c092bb175641dc41b8fc11d2e231c08381fc924319dc22f8ab125762de47c1956d2c3d24764a18965139227a495d90770c3657c239ac6d92a2e1b8c36c81bb0f4219dcaf7894f12fa27cc4ff8d1508be2ac40cb892109ea1cd448e89231dda5842af7c6770db21e8495d90e32ada2c6c41b8e752bde588405589db1a5a41e48e05621a57619dc22f8ab12c3e2de2af7d5ef13d1587e113861b176a3bb43ef961d8586160aaf5d0772bd557be67195eeac37117c5fb5619980e304c55c82530a3a017423f8141112a231c4688ac917a606bc1e3908b0e3e086434a5617a8222842b0ac8071bee5412b06c2272c19584e2b8917f29a617c426c803301ea3dce34391b71ee55846927888cac1f2dcc14b802d0062022c07d9501029a050c343819b040e570c3dc83a70876074c198818d245e1f9c89955ed927e2574af6560d924213d415587350fbe3bb448e55c38336081c1204921929e27cc4ff845f0afe15942b188711dda36ac490887d0b0a1cd404095c2ac17004425152f393e64bcc4ff560793922b7c4ec55ff942234564f98d1513fd57b66df9592a1c31a1c8708040abc71fbc2f182eaab87004427784a2ab672e044ed5567a36a03dc3f285f2a84f298414c9350a67349448f5c66b14b2144489fc90f0325290e34382b914853c5e02d8d8709b24922469c02514b224444694c298f06123436448d3945a152c6144193945a152c0af866e806b02dc36f80350326582489f88d30e221cec39f8d45142245fc51b8df713be47ac4e748d3a27e02dc36f80350326582446986212c0257fa469c0b7227e26a44a48971032615d401a86e30dbe1e845088273063e273c6df93391066559c58d88370f0a277c1e08a2d146e0e2c5c0889f11a61854399819104f2024c16a892b1e2d4ce605b913f006a064c13989cf0dbe582499c94270eca20d41d795c2a52f45fc94b5339816e44fc4d4831f04e6273c508894912e2277caf18a3717020efc33286152672572289fc0b70dbe00d40c98571227e188439d87f9011628f42d291330b8648baa58cf27133d)) (q (ReplayFast.packedGroup 6 0x2022939ca1f0e4a49ca81ec035016e40f499ccd6b141d43b601e8ff311c24f5a81ec035016e1b6c2498d6b12f2253450d93ab0cee4aec6968ae51852438ca2b4f978fbe33f61618696993718544034bed94361dbcac04a9d8d0e063239eca1b13ca40f44ea41c19312262c81e8996817326244c58adf133100d601a873d0c662a7405c86d903822b64a2a4a539562065c5f641e187360f6c876836a838300d405c86d913ea2a7439e8633038215c431087f92bd60dcc0f087bf01165574988892b8fba2e5a0f0c7f90c4233f20e0c03501721b644fa8f970e7902e654e80b7006a284c33b8951130226c405c8b6515b2217c3f38a53140102e601a80b70e7a2a7436f8493136218cc509867712a226044f38325189e07842ba85710c421fe42d695eb0b4a01c41b985c31336059c6ed892b1d3619c405f80b9027a09240e081bf0d2e1b2c7fb85151d9e118a0f0c035288200d44f380b70e7a2a7436f89b1064a18cc5009251142619dc627880312a226043d093b9032a3c9c64d84f308b20ad40f086e3275e2e741d7938083c3284c4d886771e4e4ee42798325130228640f08957267222229d7d5f326dd4df62b58a50953b00d405b8a130e7a18cc54e86d913ea287c4a8898126a341e49934e138ef62a0a54ec0b70dbe124c01a89b1143e1cf43198a130cee260454e8575032a0c7c793872f0e621a5c7fb8c919b1a355a54ec0b7006a28043088a9c910f31740b386150c2e19c452c890f0a961454afc473d816e00d45098c910e7a2b6450088871c253a7e42f882b087a05c458a4e13806a1cf46488ad914022d943f3885f016e284c33b8951130226c4529c195063e31b434b871108c2116464d8e1314a6275a709c39b07b220ac1b48a61045a4d4264dca131362065433b89c505520d7239ec0b7006a287c39e89d71936384c6fb8bab0e22387c2fd960f2c25384e01a873d2881326e01a873d13ae287c7b08a008e7b00d464880b7142619dc64d873d275e3a7c36c8a010ae217c42638e12a5a30c844cd4e1393ea284c50f8a1912ae387c19d86771302384c22e80e31b7e1bdc8f7c77d19b11cf6a3292490e7a579274fca1f1426387ca3e93ae993700d450f8c91016e17ec64d8a0122fe4b441cb873f04124df4a2f4c9b8bf600d450f80b7153b284c33b928b12a2260483c961b13ea1b649dc84591539324601a80b7142619dc6488c9b23de57344eb83732aba0aac78a82cf136201c462791871d3e4da63fc91329d3f275c36c89f512a226045008e9f0c1e2fb28f7cc9b192200d405b91ef26d157660c78b86a3df324464d839f073a29849208751011602dc2b887f916e648642f883fb06c20d6c07c86df09ae1ee43e491eea6d349043a895e52aba4da44f34c9b992200d405b8a1319365764af587f91402221ca2055eb90521efc41655d9806a02dc50986772b9b17ec3108a61042a3a7aa0ccbb514b2340c487815f2ba53a7e50089d713ce25444c0955d28820dd41558a6310de2f0c74186d9221a292c4fa95f11d3e2fda64dcc91006a279c05b9465193655749b48b710f7e28f29b4ca131432255c4c08a0117ce078430988892672221e36c89f508be221a99cca1312a226c4a0c819508b215f416882ad10e1078650c8a1317ce255c33b895113021e840f04c9b806a28644f380b7142619dc4a889810f4217ec3108a61140208545f3955d03c3298c9a989f50db226c4a0c819526b2116464d81e1032729648fa890f0c82064a64dc77b0d92147499c4c91806a02dc5099369074e287c1b98bf31432326c94b873f192258345b94c919922287a9bec5e72a05326e50f837313ce280464d937d0e22535e308880ea6fb287c1b98bf3143208445488a011ee603e42f983710aba0fb44e2920726fa184434892029937326c50f5369806a287c4f380b7142626049b494d713ae0dec96d8bf30e5e1cc4ae68b7301c23f945da8899055607f2ae6c0b7006a284c50f89e713ae4b6c398872f06f62fcc4c08a0126122ed45ba8a010cee25442e68f49174a2b0415984d514a21164245844ca9af519405b8035143e387c939547d8db22de44fa546584220ae46c3836f029a03dca0ecd451ee54da64f385fb1702287a968ce1f100d3bfe0aa8efe9f9f1f9c7bf80f71f53098c1b54f8384621fa452e4ef784020da2773c6210ff22dc467ed31f104a2c5467e811b269e44ca71ec195063e0b3268ac55f13711cd60c782d4895735143c68e3c86bb3bdc3ef4035816e0d7439a8035095618ccacd86331a2a3b9c56c94e49dcf18cc7e2883301ae0aac41b8c212ada2c6c4ba89fb2be23f0268ac6331f8a200c36c87a129ae15c43108ad90ff246d43df808b147a44cc1b9924100e2138468a8e75184255b44f0831b2622479c156883710662c6c1e083bf1f5228b47e7921a89570d7401a86d9016e12ac9e74bed8556586c5f687de89570d7496880b7006a1b6439a8ee71f8a06ec2e69369283a1de47c1857115b21fe45b994d907f644cc3df8119276628f47c48f8106e655b46038c2109560694b0c82f700a2014c4b08303082d3e0e2e687792ada3084b0c8f8312d150761ae92d1006a1b6439a914b15b253b29b4c35d006a1b6461889eea5a31cd405b80350db20d74773863f283a15c43fc8b730be20fec07c87bf0f721f2451e924106c20d6c26b91efa712) (q (ReplayFast.packedGroup 6 0x29845fe8a63042a275c7418bc314960934660c72717ed225e44b8d0322ae06ba65ec24d16330ab48c54b13a7da1f7a4afc37d043e340206fd3990fc61f9406f94ea80eb02dc01a80752671224e26c94ea91074494200c90311c10bfe3ee83fc849b19dc94c41cd9482189c52f8893105107069f0813789b2526a06fc4d905fd01d605b80350dba1b6c2498ca101be01d40e0871103760934965895f026e15d42b88401039a00844ca921b16260c840b1807d087e02fc2318015110623fa09bd2cb0cee06ec200801f0f5604dc3098663157730844fd424d816e00d436e86db0926328403a871103762904080824d08031dbc33b8aaf243640e43d68e5b2ada2c4c69c8197048e0094446843f11fe23342318abb035d093601a80b70dba328406f80750e22290433b81c112f22534627921b049a15c43fc91331eda04949d58b73215a17dc7fb8c290cc21bfc86289d31ce2502c2b58cc0849b1c444cb8695032e0c844a689791482040440189fd1f9a1184525833b14be224c446906d105223ac43284050729070638885fb0c42298410a87491f8a04de96581bb026e3624126898f128a25a44fd80ab0642272c5f29291159e3f0472d8ae114b101d606f8ca1016e00d436e81bb011607047e2840112be01d43fc91331eda35ec5b9407596324b2c03a8713039a0b9c3d587e5098e14e428593e080eb34e4ab692cb132a27ec12692cb20722e449e08aeb0cc61914129941b00e92c664329119026e4b2c81c956d162634e458c832120da35dc5be8459172247f49e04137a59604dc4fe84051e15100601a81c1016e3f1406f8ca10db6124c36e85fb0c424b2c65e8fcd049a25144b489fb13961c4c1558be5157a2b3c3d5929108863f042758400997b4b2c0dd8d89080a02ac785824da07255b45898d39197a26545f28aa118422ae45318459049a453a785c979129a265c50a83211e1536269658137207255b45898b19197a35de4ed903d13f532f65c585b117212c664c5903d132907060458ca1016e00d436d8cbd038200bc26c950f0a9a56243f187ef27324de20e0c0b7006a1b6c65080df011632f40e0867727c21fe417f8d6b1f990bfe9f087e50fc646bc569919307ba36220e0c1c109b2543c2a6958910ca1f8c41241c190ca209441587f906e62c64920876f03820bfc31f8d7685ff0aac17f4fcd92f225344cb89fd13a60c8404082ab0fbe0d7416785630aca065c1bf88711496222430785849b132b4c9f087e70fc6075c0204d779312272c67c808129d132f633b80df194202dc01a86dd0bf618843128a611aee2b4c14a8d6b197935de31085fb10ca2ff46bb81c085ff443417f4d77971e276c7e689ca9a6f0a54ae14cbd93fa298c65e4cf98642262265ec979129a265c4fe832101022e2c3ee835d0b0a063c525824115c208244e94bfd8c4a32f4920882695772abc525809d1e2507361738c39098e2ff206fcd6b006a02dc36e86db1942073406f895f942a4eac61040df8662037c1cd8ad3004e189426c808b0a1612d42a695890fc61fbc412949b085628ba06fc0df275620ca06fc94d12f219dc24987650f061e1406f85c313fa4eac9f695f51cae3c4c73889d312be1c445208695243604040cb8a4b14b2026c516495f905a1f8c384817d0fce1f8c7fa40df8f0a1e0c4a689790cee0cc400b849312be2aec3888a41020205c406f8071010e27f434a81971e8e486c322846128ad2aee045882d0fc61f94a7591af175233e24afc94d12f2124c2fd862113fa3c7406d80dd00e205642c2866d0ce611843228d88839b00d40e68e60903f15c43fc85c30b4907366508abb103e07343888a5f12bd1b362b886cc92bf02dc01a86db0dba257c3b780170f5a34e469b8d76839b00d4432881f1576073405b86db0dba005c65088250fc61f948d794eb09b2490469b8d991efe0e94090811b024a41ec6d181530cc13dfe11d823703cd34de3b7832f051123d65418cea903f2aec0e68ca1006a19dc62788651632207c5208a5f024a44cc47a4b19904a1f8c3f287f929d623d426c924095770734650803510ca20a441587f90e222904080889311ea02dc01a86dd037619dc3b78695243640e43d687ab2ada34e4589821f048e13ac288843f176a296444b8a511a0623740d7809b05020ef4675495f831e2aba47ac9e315760dd44e948938fca03dc4498f7e851334dc4af89c6839b328405b80350db61b743108a61042a07341448373073a08dc55d908d065e2c6447a508d802e079c6cc8aba96331dbc55dc979129a278c4fe89d30cee0c6c1db82ab0fbe3d6c97395ec8513073401a8ca110ca29843a482150c4e188405b86db0dba005c78087e3197a2aec3b782891c8a079c19788f5a07234dc49f89c7139626cc8e183bd211a06b458c42898e9223d414491070e1a14bc3ce4abb93c62aec4e94cbd8fce1f8c53087490c4a500c9b74abb876e0dd41558cbc839b00d4650886514c21d2410a86270c4202dc36e817d039a076c11d8f010fc61f843f391070e1a1d9429785e70f3a0dbc12193fb05f22aec69b9039127e271c4d989cb077a423458ccb1925194ee6ae882e6826f4b2c4bc894d13c6285409b8832a07b04dc6104ca1a07a02dc01a8a13143a287c33b86db0e4a26042498ca1241a065c65753af8b7a122c51982e4a70324c494b4caf995e) (ReplayFast.packedGroup 6 0x10269ecf0b224221541f394b919c328fc0204ca1806a01d43df8ca11a8a03dc70387890e7e1cec69e94d519c1381e8ad87ed1a193386890884f22b217e43f68dd919c134f603a8d45194200d43c4873f0ae2188c94b8a3f0cae0104678c3f11485328665080751a8a040401a87890f7e1cec3888cf11cba213c3198657207a1b6483d8df71a7a5342678c7ff19e254146fb94d10db257fa650cca100ea351408080350f121efc39d87110ae228fc70386330cae40f436c907b1bee534483fc04116731ffc59c507b939e19dca58503d9cea3d744a78a1113ca27544f9949924360c6c15591870ad215ac22e8a4c9ebb37dcab44e078ae2213c2f987e101ea51ac0934ca1806a1e2403a87bf1a8a1cec38885fb0c4633c472e884f0cae328436c8f5d1a7b2ce40204cf199421b6483d4ca1a91257fa03ac0350f12453c03a47fd90ba339c1f384b510a21f842d241278ae2213c2f987e1276616b203acca100e902de94b884f041249fa03ac035215a00d467880b70f12049caf1884f10aa1fa43ff93fb0e1201d42fd917f045a1f4c3fe86d91c0d33c601a90ad0f8e049c2b8808b006a1e2467885f32a1e34f2813c5fb29113e1e90389b299e3049c813917e9943049c2b88035204e45fc8ac8a3f222d049e01a878919421b64093885d05361f4c05b87fd8ffa19542aa40b7805e02da3fec789109e21543f4907f236e3e1a093c0350f121ff4093881f223131865308625052e15543e9481f8fc240f45308c14824f00d43fe908d194242b43c486d90b8a213c42a87e90ffe41fc38493fb09b201d42fd881f024e31823fed08d19421b6401a88591fea1ff48568cf0a317318c4ff4cf18f12468c3f487eb0e0e136467885f31a7b54047b94cf189b217ec2f38631024633c404681571ee533c6a4491bb13fd1ff665086d9006a423442c83a70f8e022c3c4883f108a1ff4a878f730d0e3c94a80814707ee56342f9812b1446341c2ae80711a7a27fc83989ca8ffb1ff43c48cf0a11b00d43c4908d1485328601a8ca10f12453e42e8f0b1ee5328601a902719422984a7a8c150fca3e047b95119909e42b632b8f72994300d4650907b0f123dcc34386570e12468c0f983af07ee534468394892a0a0e041a7507b9c861ffc68394d120f64f4cadb8677174a37c44d24cf18d0e1c24383818919e141ee3ff8e07a9125342650d0270dbe022c01a8ca110b257cc53094c89943409c01a8e07194203dc7b983f31589381e01a87891bb241ec7038e5d276a2142703d5e5006a41ec70391a3211b0fcc7b94e07908a177caf087f11c0d41ee3c487e90fda46dc38393b509f6578281ec02d0f121fa43f0910704623062813c0350f123c927fac9f319c6581a7aec80729a13c2e1f4865710a934f660b858319c6117c668d3d3142101d63f5884b0ffe01d42f94ca181161e24ac680330fd21364a87946d0f8e214240fc0b70c61037eb0389f2816f13648134075aa020d9c1fc4035806a01d450e80b71426328436e81bb0db6207c20280df143234f450085710c421fe46688d331e162f942278bee9e1715c42e185a5089e4fe2668c075194202dc01a86dd0376207c20280df1a7a28043fc86210ae21b6c0458a3d2732353c2d683730b8601c49688cd09a7b287450c876714261c4c4a88981186a07049fc87ad08b2087c14088db11ba294477d8a6281bf207c2028075016e284c33b8035143a25444c08ca10db61b740dd80df0e2229040808627112628042b887f9197a1a540cb81c1189e16b47b68b73215a19840968ff30f561ecc3b88d3c997b021c36648938cee32f20e0c7732386091c3d640df903e328401a808b112615c431087f90b5a037c0e0489380ea207c01a8a1d016e284c4a8898119421b6c24986dd03762804449899b01020c8478580df13ae33441558ae106fa3d7443f801501763f34048824c9f9b1c9c7e68bb49e1718945308ad31a6d36265708bb49127207c05b8075194200d436d86dd1e16037c6c48e5310561f8c3f2889315a536267858331002e022c6c494311fea4f84416802f2a1e10ac25a93009feb1f8c3f087e50fce46bc68d804127f6350a6c4c9d705562804509867712a2260474191871b12486c23084592b61362650089d70556284c8c38e83143a25444c08727176a3f347a48a1d140201ec1558a13230e26047418bb516ea1b8c33b89510b9a36242be8d769f9b0b4477686910b053c2e5308215140217ec5318a1312a226047a48e598afe160422c80831cb13bd63598c529c9f1dcc3d18e4f145936265008a63142625444c08e83049a1c9c6c4869117ed36261558a011dea284a40fc075016e284c33b8035143a25444c08ca10db6124c36e81bb13ce219440f8a190e261d9caae8be50d2a470c3d5818f032e06942a385410f5a31ec1378277087e36242318897912e23da6c4c9511302124c0dd84872472266c00b81e7065e455c4e2481f93ce284c33b895113025574627881f0e2229040e686952436040431389d706ea33440388bfd26d228025fec07b1495207e50989511302124c0dd881f133648e4500862128dd207e5fe8a010c42207a5feca1d0dc6284c33b8951130217345fe882510561f8c3f2837329d6136492089d719a20aac7418bc300f6461c525824d0e4e2fdc5da857916ea35de8fd8a5097fb28744a889810bf6)))) (q (q (ReplayFast.packedGroup 6 0x38c2f884c70dee07cc12881fb2b9e23641d7888d19a3580c4b044c989921b6401a80670f72249c42c807526024ce49938cd1006a01d403388590f72132436c9339124e4c0419d8cd90fd6468c1d790d926a71c6c9bb5339924e4c04721833b1f8a15c466c8def935226f41548dee99b34c9c7218df10bf617c42638fc519b14c9e7218bad172a37c64e189af055237c2980ca1725e727841c58f64a56b1b3c16e87de89934ad401a80670f72249c42c833b00ea3f1451184c9018a468497984c71c1a3342979c0350f721f1c2f887eb2346123c29b93b4a343567450b44c9806a216403387b9124e288c95a833b00ea3f142b885f1098e13247068971129227b450889df137a29148ab8b81146e36fc3be877b1a0618543918bb49c1b456466c894f12fa27944f989c319560aa48ab8db90ef6383266cc9571c1e2fcc38d8a9f09e20e4c1c586f70efa258466c49278ffe4682264c6df037621647e287a1105e283450b897513c227bc1c5831b24da41e42648617195612145da8a590d9e249c46e825517121e1c6378fbea56b00d442c80750bf64ad406252e7972a4bca062cbad018a2e544a7897d13fe27ccaff871f26a54ad62fd803500ce01d48bf8215099147f64ef89bd0932264a8fdc9e5138612644cc44c990b23f1426487ff018a2eb48accb9512fa27944f989c3195641ee24282a922ae1dec36787df182315a42b58a3289931ee442c8fc52342468c51183af07e20fcc06284c9175b304450844c9972a253c4be89e513e601044e1848521fe1434154915724aa06b46638d0308a615a422684c917691f065ca8c10895f3f145068a1712ea252c4f089ef137e4b8c9369255035a2f72033c7c1095e01d403384930db22eb43198ee71f8a1e848ac8e431cea3f144e7893f13a2271c4e593df20f6267ca17925117ce2b0438f935923e615f4a0c5159855647ea71ec86f13492eb603386d9006a1f042578ee700ea3f145d68a610ea645643f087ff1832341c1b98e3d23f72e944fc89a510de276a71ecd07139e38f44cf5159806a1f042578f1f00ce01d45d68a61042a1b647738fc5109e468c3c883af23f6390c49f895d13a2271c02089cb27be267c881812d15824d6479c4f1f95121ffc8fe4067806a1f042578ee700ea3f142e686df22b218cc32a86571cea4fc49468c612b7e3e8ca888f5f1a623c7c3ff8d070fbe2e942da89db27fa49fc4dc86cf0ef6019a78fc8512b7e3e8c78f92b49f472ec44f44f1f9cea200c7af8d311e3e1c4458a869316f20404278861d12ae3e8a78fc007075e20ac1b982ab06a21f7c03681071e3d4ad6adf8e75256a250c4f489d918764b4685a8bc2a56b56fc73a8f5f1a62001c95a8711162a1a4c5bc810108ba551c4ab856b14994ad61d7882b1a3e255c9a9855513b61f4c13795ec98c329843a98c60a51b1e440205159806a1f0436f84af1dce01d47e28bad0bf6298410a875322b247ec3ff8d0723fa31843b2928d253329144f6528d974a49fe65589e8a3fb011c024878f07f221528fdcbad1cba468c8fd855d1ce147ee3138625235f456c8c9c14d1835456e07d8c1aa2b3273c49f895d13a227249a989ca975b2eb43f087eb07f52eb672e884f0f6a305441587e51a3e2eb28a7c7ff1cba453a735ce5d109e468c3c8954c895f01d43e08fc5006a12bc846894f12fa28444f289d5142e27fc88c855f0db22b04a6889af0ffe4d647358e5d090e04b40208791207b0fd442844af895e28444f289d5207a1b6457c514f8ffe213c8d1879120cb0fdc020503d80ea3f142578a1713aa27944be894f13e629143bd877d1c570aac18d8f231c1b41943ef4d3d8ad62f82257c4af0c6601d48a744af806a01d42578e2a99431ffc8d144afa71617ec5b980e10ae234f465084af1c1938ae2b8938b0bf617c44b78e2a8f8300d43e0863300ea21647e29159142e27544f28a1112fa253c155831b06ea21bc4ab87df059e26bc2b4856b1dbe1b64438903d0e3a22228acc0350f8218cc03a8859229f4e2c7e2914f09261b64721915912e225244d489df139e3be41ba8dbf0c2a0aac5ffc2cf176a1f7c7ca8bfea2b34f148ac8df707021a44680515992ba33344e8514fa7163d7440284f51cea4ad48a7894913be273c506831b1e4636fc805872314b21dec3be8a2ca29f1c6c398894b264d44664ff855f158228445f3897d129e27ccaff9499090a291422f871f0c821b3c12a924f14b5294e4f08995093226fa3e0c03510b21efc04587c900ea3f143e08e2b211a253c4be8a1113ca275450b89ff10de2f9c52989af0db227ca846d38b2a0a4f4c6fb871b1ec227ea715c57116e6038469e89e513aa0dd418d8b7705564c441d787e1234534f65b980e1271632848998071276605348d187ff1eba341c4028e312b5e50d2650c7e123460ebc9c189cf13a22f2c4e347c1874e17ec9c5894f12fa28444f289d5142e0dd44378bc30556255c4d7818f0db2037c9a989ff22fe09040f9834f075e0ec48d187ff138501d601a878900ea1efc3e0873b1a8a328401a8f0b02021c4469e86330caa423402083e710a2445c3f587ff1cea38ac1b98809129e28444ff89c318a602741264e2b886a10e4715811703a617dc37f826ca22f15c401a885124161f8489985a9095e172436f8171215b0cc421d508d824604a421c8e0787ce) (ReplayFast.packedGroup 6 0x26a45aa89bd0b820c4c0d5876515f62e761d78854949f25c459a84850eca1dec36787fd137a24263ff91948ffb0abc3ef85690ad62a0c51986411a611f1e033803512120f7c52786df110e2174773857100ea3f146278b9d135e328432a865700821e4468687ed0f8e32143fe4ca196aa21544e18c918eca21ca5cec03507be15c442e8b9517e617ec1b98b9d18c3038c3b28854921301d401a806710ba3b9c52786df0926221c2ba8fc5121227544d7871f135e25f484c958f063e3c9c15591890e3a1f7c47d856908c5242601a806710ba01d47e28c4f110e2e545f989090bf60dcc5cec6550cae010401a885d0f220f9c1498851222e10d421c87e11c5a032c8994a4f910e00d4033885d1dce15c403a8fc50b9a1b6414d8c4f009e293c1ef8b9d13e62cd424287650ef61b3c42888550ffe18cc4e18bad9a623d7c5414b9d972a2fcc89385fb06e61f9c21a85a506621722527c075006a019c42e8ee70db2013c4438fc5149e27544f98b35090a0aac3b2877b0d9e1f7c785856911ea18cc32a8d31008202345418059138523d65aa885513860ebc47a4a4f806a019c42e80751f8a313c14d8887172a2fcc2fd83731212195432b8041251a0f9c88b90f092132e542fd857101c61d947858126910f01d401a806710ba3b9c50b8a0d0aea3f143d0882f110e1b7c2498908925317b4285490993563ef44ba93c5063e06547938d8d23f21cbc52c8025125223fc2318443087e2b043c386c8910f00d4033885d1dce01d47e28a0d142e1b644f78cab24da1d9444383df10aa18cc9a84887942e252c4ba89d11b7e0aac83c87df0f932ed4264c56926f9013e027896483271b3c6f58abd0b760ac4a7b40c587de1ffc94d4067806a132403380751f8a1e8444380c50c66195432b8e750f92124c36c8b9d0326293c4d489f926b2157c6298ac10b72122c48489f91292298c33681311461293e3d08fc50c662e740c986570caa293c484c5fb1211293e73a956d175a2f9c60b8c3b1f2a11644ab8a4e975b276cad3866d0cd6255c7d3816509d635ca5cece431cea3f14506894b13c227ec4d59057032a157c40195fd1f4e47e45608e57055a11648f98be10afa44fa3e4c0350992221c06286570caa18cc03380750dbe1f249468c61121348b43f084af9a1a01020f2c3ef1941031603384c9018a1b640f28493110e00d403a8fc50f4212bc0c9d1d9032628420f2c1e50069064e72191d92132253c4be89e513fe26bca3c84590abe255c9ac91f3158201ec2be8083032512be7e287a1141a25d44a589fb1356415c0ca855f1e4e200c2578fa71cae298422c82151739031601a84c900ce03140f2c4af14c21d4c1ce8c1903ca1f841f98e5d251a213a257d567245a2c543f087e5105645348d14251941a27ec4f793f1090a117c67286630965031644380350992019c03a8fc5095e03146719119110e132403380751f8a00d45d68cab04a21d948904887806a336432b86550c66242436c849309923b9c2ba806700ea221c50880411be21ffc686488780ea00d42648ee712121b642ba849319b218cc648857100ce3f143d08ccd12e2277c5c08a370bf61c44391808b110e264c2e185a529aa1f846864cd992121b6401a84c91dce15c4033833b00ea3f1499c87650f1e4ed48d187ff260233642e049098dbe00d42648ee700ce01d47e289090c66195432b8e7526a244bc9bc83ef0ffe4c9a897c6331cea55b489789ed13be3d7c5cb8a370ad61c8ca47512f8c6639d432b86550b9a01041f88d0d0fda449a706c7ff056a45c2484c03509923b9c033833b00ea3f142578909129e25f450889e513e632ac4ab831b0eca1df43bd8855124e0ebc9bc8e0d22b243fc32084e714b5242601a84c90ae2019c03a8fc504a227b44ef8a4517020e2c51b831b0eca17ec388884f124e022c3f08c931379094601a8b951c1e038c278876504a2249c51144af941a285c4f089ef19560c6c3b2907910aa249c1d793510c7a12ba38fc71f1211449e5ca8e0f17e61c6c61684f106e6044c1128369176a07cc5ba86f1224e1bda3e3c5e12a9d132601a84c90c66216403a8fc50f421f1c73a87c909261b64721905723b2253c50889e513fe51e44d790990abe47cc4ab8ac10afa44ba8ecd353175b4f4c5d65057942e27846f7d1a117011f269f880c519c654449a9918a8f8f00d4264883d108a195c32a863310b21efc04587c90f721f1c03380751f8a1e842ba91d909261b647218c9120ae37bc6f8cc911c8637c4666cfc5185a33340ca8954a0af390c24985710aea18cc15a905712e2252450889df071628dc5c08d2d0e461c842fd8889110e264c2e185a700e255e416781a5055a1b3c2458870a0af390c319936912fa27944d7958f12ae3c9c82b871d1fee118c47f802507123b7c16a5369856a195c32a8bf3172a0dcc2fd836b009a17b407b850b006608040204c919c863f145068a1712ea27844d593c51f7a28dc0ca8ff70e5e32428ecc5711f8a1b7c73a932726a247644f689bd148a12147af8d310ef62a0c36751d99cea4de4511808b0676456470685fb098e142c2fb936923b14de64f289f313865264805848522ae3d7c2b5877b26df28cc36753698dbe2fcc1b993ef00814d4673a8a0d142e252c9a889eea64f0ad4a8f4251972a17ec5f98c2d044a044c1b9871b0676)) (q (ReplayFast.packedGroup 6 0x1eec3df86850a9e1d6c3da80f7018a01041f88a6706e6471a3ddc73921c11d3e01a88870da61a9c2b887fb0f761a142a7874f0eb645fc6fc922522651efe01a87bf110f1d2c51a41e580ce09e401a8bc103ca1efc342854f0f6a4ed442a41e5806a019c36a827903ca2f043c787bf1cba215489087e9075e0f7c2a787110eb603dc2f985fb100e43623dfc7bf110d2f0634187890e72238a51ac8592955221e342854e8dcb1d3c3ad80f729a50bce34191b684f3019c369803504f2195432b82f30fee1d2c42c8c151832298431282370aaa4a343e942f3806a09e403386d30cae195431986d50d4e221c17995a519ca1b949f8928d1782242451a8ce299cb1e2439c950a85e7195c32a86330f760bcc50b89af13e6010433e84850f223d544848ce485e71fec32b86550c660bcc2b88e07178217ec89985a50b9203440668087087610dc14c83aa9783201c33580410e2214e467342f38ff6195432b85711cd61ffc1798bc094ef0aac98847bb8d061e2439c87bb0e11221e01a827900ce1b4c32b86550c661efc42e87b9110e3d546f686e4946b19f451a46e59fea34c400395bf009e4fc47ae8a770dca318c3be877b1c56276a7aac94f12fa275450b89f30082279433e8243090a3ff43bd8e2a9bdb019c3fd8571006a1a9c36a885d1bda39ae72194891eba341c2fd8805262137b601a827900ce1b4c3fd86a70daa2174422883d178315c472194891eba17ec40291330b4a172406180d105f60a9c98848878cae1954a8547bb8ff6379213cc0670d4e00d413c87f70e9621641288b63182a306478f8a610c4a189c11d86bd0fd21fbc8d791a284f3019c36986d50d4e00d413c91a30fd21f843f587ff178221543da87bb0f121e3c35e888710aa1e3c3c487910eca1ffc6f64df1828642926f6c18f1bda341c72082cd18c30dcc63080409bdb56f453bcb3520ad221e44389d5142e37b44d748878d7a29dc6f88b73226616949d98f6d0286221a6f8c5fb0c46187c5d7915b18c310e4ac3843494ef063c6838e4114ee52225e0c03510ba019c36a827923462f043ff94d10fc21fa43538c611c82321653d95049783019c01a8279234621743ff86d529a200d43ff80670d4e1f843f487bf0d7a063c36a8c611a0e390453bc5fb14ed09e603386d50d4e00d413c8c851782275450b89af229e37b633e8ccd1385336633e8ccc990b1e245348c8497a3336475e8d7297832f0401a827900ce1b4c2e28bd09ae7272c6328afb137133663e389ab137e1f6c5374bd18da61b543538bd10fc21f9472e884f0f1239ac651c5f3194617e25e8c3af1ae637b45aa8e4119b22d541d78e411a0e0f9c1f4801d100e202c38880410f1e44845e885f09bdb390c66c94889ae70ebc00e85fb100e202ca44871116aa0fa41f38d071c8201043c7912128e217e45e8c5230fa64f2c2108cb717a24e9c60b4bd198ca2f42642c7890e72293a5e0c03504f2019c36986d50d4e15c43fd8bad0c4645fc30f875b1782321450b89af13e6121433e914f19cb2fc44e14c85806a019c35385fb0eb62f04a4483e922b65244291947a97831e245274279875e019c36986d5006a1efc42e87b917823fd46428ce5129e25f44f289d5142e27fc4d794d10cfa0c949ac83f707ea0104286918b090a440c3209033145a296413c81f7240a45b41bb822a9a1b0c9477c8f231d063ce2672cbc1075e33943f28c610bf65424a824ce5875e2f04033803510ba1b543538e4318c217ec66cd50514f64e0c3f78f54990b0ebc34191b727f61c240f98c8520ca5342642d489226a54125e0c7b9006a21743df80670daa1a9c2b887fb149e2eb4311861f1782253c4be89e513aa285c4d7867d26b2247c4e183f722b614347154c61806a2ffe42e9488978300d403386a70ff62eb442e9026975b2dcc899814d276529965b993b32265293e3418de6910f034421d407589b601d4a288a3e903f136c9c0471f8e76207a2e0c2630e7646149fd85df0fc64c7a128c8590f121cec40f884e832715ac3208a3280eb35148db4067806a01d47e280670b8209444fc8a0d0abe064c42e8b650fc21f9c73889cf07be0e6c38f47c793f6274461289be84a300d4033885d0f8e0f7c1288b6507361f843f3871fa93e2f04428425180ce00d43e383df0b8201d47e285cd04a2221c52786330caa195c73a8a65129e27fc4d780410abe314c38f93590f222b0448489c3013e121a532d127185a383c5ca82a721b6569a527c85d23461fac6308ca1135d221e1ef885d0db202ac9738ce318c6299459a425190ba3f143d0897513f6285c8d0956f04a24a2c2af858108be1b6456089ab1f7a221c319866d255a19aa443cb5510aa32444df47c7806a019c3e38b650fc2217472e88870cae4a347038850910f21748d1884f07d24a323e3c5c100ea3f143e3888713aa2ec44ff4887972a2fcc1c095048f8f25d44a589fb142e4684ab789d12516201c22c8fe50e6256c22e0c03500ce217403a8fc51dce221c3e38193942225c442e8a4f139e0f7c5d689ed0db226a42e086330cae064c06289bc83274d6418981ab032517065aa88550eca17025d6c97110ba2cd424287650ef61b3c42a89090c662eb44de4a4f929225c442e8fe5149e27b436c89a9190a18cc5ff4ccd862606ac1578dec97ff0c7c6fb838105563be43908bfe990b) (q (ReplayFast.packedGroup 6 0x74e33b885527aa1ed203bc15113aa019c50d80e50dba06ec36d803503a61d9413c826b138615d4508867712fa253c2498f1b23861b24246848b1efe2a0c0d68077078a33aa03bca1112fa253c03b8d030e5223dc231921a84d71ffc429826b20c909e62b8804704d314bc62541d38ae20544508867713aa039403386db006a215442783af27aa1fa43f089c3055e313c5d6861f03a6233c4f2831114e226642e18ed10b55074e5088677143609e4a048a170ece1bbc63d87ab098e11ec29c853682a3019c0e9803514da05420e9c03502a21f843f48067070a329c0e9879b28ee01142fd8c4283a700d403381510fd21f843ff8385194e1e54020812d10921d943f687eb01ca1b741348d3b0bf62dcc2f880f5028613643828033052a54cc0e9843a9a7710140dd880b1756273c49f89d312ba30740e0920d0f5a1eac11282810a8234ea134c76500ce1b7451c82690bf62dcc2f880f509b21c140198e452a6509a61348a38994f00d403381510fd21f843ff838501ca21544678a39194e3f14a3b8c4f0bf62eb2653ca39194e05345b985fb04d1329e0208c43194e4fea1c2c047188617ec30f94770f2609e626d8de882a30394033803510a6213c3b2826b070a09e43c99065297e054213cd409211a201c5aa82792a0a4684adb855d18ed0e1601a806701ca214c427826b1f7a01041f4814d070a2dca7fac48b15053ef62b887930a5e502465285f09f4f39c44ea4f7f855e41c20a8c151147325c450789cf13be398c4de41518cee28e20a3c14702a2037251cca39224628aa51cc9d31472271a1c2c5fb28ea09a6403880b183a1c941bd89e281cb039403386dd03761734433840504d23f14a048385143628444ea8a1713fe1d9c0e0937317ce1bbc37887ab0f5a143c89281f7080310041404279a812201c2fd8c4927a64ee48d0426980ce219c07282790dba00d413487650f2a210c41d83851436253c4be8a1113aa27fc020867723863c6c09686c9034a33944e182af035a157c246848b145a2a0c7aad0131cd71ca434a8e07843e1eb2617c6770f690e1603386db01ca00d4134883b10861d9443386dd185e0e14624912327a50e162498385101530bea8294a4870b0e141c18807185e25c4507948d0e56222447d84651bdb111421f86c8985f19dc39291c314560694672426980ce219c0728279006a09a450888cf0cee215c3ff87b484d3019c0728279006a09a4536c7ff14da30bc33b93d3175530be5368a2b224626f461289f894574fb451589c094db273c4e9911d13951eee26c8a6c84d328d401a40e580ce03947e285710db609a450d8a11142e1d9c9dc8a171422286ca048575092617342fd94730dde1eac78d850f00ae2a9c892426980ce219c07294091f8a09e436d84930dba00d46178b050f3620ec022826919ce310c3f38b6d1a0e1eec5424ce7a8123292617c06710ce03943ac808b281215c436d8035185e0fa442b87e1100e17ec357c6af16e530be03380e5281209e401a8ca518861f8451aca3510ad07560cd818d03a2570a072c57104f2019c36d86dd037600d44338405185e286c50889d50cee313c46780e516e617c426c81d50eca1e5441d91c30082069409680f519ca00cc4e1821500ed07562b88b7310ae1f8435740e5919e284433b8c4f13aa286c20281bb22fe187c10a855703aa1d943ca883b238601040d2812d00ee33944e14077942219dc364848b091a470c4be894f055e06b45418a3321da15ac072807700dd339619582b705f107568bf8295042a17ec46789d5129e215c3f487ed0ffe270c24881d5025a525c388823f046607041858ce5086605640b7867313322b847f94ce583a654ca0ead17f052a233c0209529040609b411f81d52b5530be01a80670dba1b6c13c8867146a15c461787650f2a20ec0208ce516e6446c07a84d90df61c1438080330116066c14a824106e6109c48e8ce7034a341c8e186cb12e2252450789cf137a0d5ca1a867f1fce484c5ea4ce79efe54cc25c87e70b4933962fd8b850bf6202c1b98d3722fd31661958433028a4bea617c8570fd21fb4617954316e654840a180f509b200cca8082072a660a5411f81d3086530be42b87e10fd230bc621d46b14c930be2fd8491185e2e140454c2f8c3e155c8bf82950bf6202c1b98c2f04660104ad5826d03ab48240ea8c42985f54a40204a3590ce233e1f394be8f7f233c485474f802e316213cc74f00ce09e4a048fc50dba00d44338a350f7e299e3ff832b123928d67e2940910864f543dfd6150f6b27544ff8c2513851d3e03382790eb2022c02386db0dba00d42b887b50e9e011c7e287e114ca219c20285752812124c0dd85fb22fe51cc10a8807143628444ea8a170ece1bc43d682e703f20a0447e80568f6b011c4338fc50a1a210c211841b27aa107c21283af0ae25024249956d0f6a17cc9d993631a0e2a146d187df29de110c3dd897d198e270a3ddc8091bee0e444ae92308f6b50243ac85fb22fe201c50d8a11142e30d43b3818f1ca21bc23a7c8570a5e07942f84279808e019c01a879309b609e43da87bb1bd21d8c3f7874e8f7700bc28495728f6b136c01a879321011d3e6178a3e8a9f2e3c4ff427989b600d40238571147e07962fc862301f503163c883e710a9019e03386d50da600d413c888703ca18cc32a86570e9e) (ReplayFast.packedGroup 6 0x54148d08d9f0cfa2af438a927a83731a9c2b881e514c90396060807700ce1b5c0dc81d300ce0304072879b008a01dc36b86a714ca07462fd94ba81cb01dc36b80c100ce03940dcc6ff2709039602380770dae0304353806714ca03949c240c183a61d9403b86a700ce00d434187930f2a074436b855901821f843f287e70d5a2efc248816d0372253c4be89d5008227fc4d7812d0bba157c18f8d0713863f640d5887307860b9404e84b483731e543c98765008217740dc85cb0bf617c4382818c8b973904683952b1016201c81c82290e562eac49f899f139626cc5d291010b9517761fb8d1b257105b62e3926e818301dc0e886d703a600d43ca87930eca03044a7897d13aa01044d7812d02da1ffc41d88491386534465082af062606ac537909f0da20f0c246889482db074c3b280c100ee074436b89af0ab200d43c98795008204b44ea897d0d4e019c51a89c3055e0c4c0d586a514dd03062ac807703a21b5c0e980350f2a1e4c34186a700ce03043ff883b109201043df86bd2552390464285dc8183156403b81d10dae074c01a87950f261a0c3538067008228d43df86bd02fa4aa438684d914da178c2f7819f00663904642948910160fa40b6837302ae10cc09580c1015129b60bf87f4946b1a0c1fb885310ce28d43f98d1b0922171c00c84bd1752155c3a185010d7a05ec9e34a358d0616222acc07703a21b5c0e980350f2a1e4c34187650ae21fec2ac894f12fa275402089af025a28d43ff89c3055e06ac189887305ca2bec3ec809d078612d251ac12d135e27544be87f5054e0adc72089c31fb206ac352c3c30da254e41724559806a01dc353868303a61e4c3ca81d10ff61b5c03380410ab21ffc41d88490f7e1af495487fb0ae217742fd8e168bbb5224630880a8ab31e4c3ca80410ff615c434187f50f7e21b21aac99f217e26ca0e8c1d3006a1e543c9876500ee1a9c03386e10376156c51a87e10fce07441aa804113e6270c64c83f714d9074603b86a703a600d43c9879500ce1b842ad8a350fc21f9435287e70ab21a0c3b280410bba07442fd8ce30be217cca8784850e0a03d43688033034a54ca0e8c04f101654ac1b98e7d03a2356c5d58d071392272cadf89b308a218f41858cc9198d07461f48bf503a2316251ac03500ee1a9c03386e10ab606ec0e987950f261d9451a8355008227cc4e18c9907ee0adc3ff8a6d811a2e9a51ac6a7006a1e4c3ca80670dc21a0c02094bd0f7f1c4485086fb100e03d42fd85f48bbb219ca4488530bf63dd22adc5710ff60cf48bf94d3226617c426c8798867b068476e41d380ee019c01a815103a60cf42ad86d727d1156e03381d3067a4e12247c4c71bd10cf603b86a700ce0cf4370855b0ff6123a2adc1d3006a019c0a889c3067a26bc18981ab13aa0abc4be894f13fe29bc1e283c30abe0b9404e87df096b19fc5f085951f5616e2247c683189e12d4532433d83a600d40338151138601dc35381bb0dae123c2ac83550ff60cf21aac9f3090a286c2a4894f13fe46cc04b809d2a4612842288d5900210cf63418c4f16e629b453241d3806a019c0a8807703a6156c36b83550f7624f45ef8fe50bba201c3df838309e62bd4a61833d1a762dec4ba894b1356172c3e3493d98924684308949c8f7f1eec4038af529860abc5e847bb927a274c3b389d086ab01dc0e9803500ce05441aa87bb0fc228d442747bb80ee074c35387bb0f7e5412653d4df2a151efea6f8a4e8f771a0c40387111bcd0d5634180470092136c387870703e61c448508355075e215c3f594b9147d0d5640385fb2a0a56dc2fa82af01c20d522adc1d300ce156c37fd44f1892338c6f191a08ab701dc03380350d06123c2ad87e10d4a213c42b93fb297e219a2adc0770d4e00d4033848f03a6156c467803500ee1a9c033848f03a6156c3df87eb0dfe293c3888ca5202a428237fc0670dc200d424787bf0fd601043dd85f10be6542c85086ff022e046cad547bb8dc20a3c34186a70f7618c4091811d025256ac21985f90dfe4bda3dfc8cf10ad156e0a88a4f0e22288c5d0910e891f1a0c26d87070e8609e62ad848f1a95074e01a806700ee1a9c3fd81d310ce21544278bad0fd217ec6278d1883a709e403b87fb006a019c35387bf03a6215c3f48e4514ca313c6534e458ff615c435384b5194e385e7bd857716e537a633e8e169a7728544e08cd91359329e2fd944e896b15c46278f7b16e612d45364c4f8ff6188c8bf90a11dba08bc38441d38ff615c45d683e90c46187c0e9915a8f7f00d413c840500ee1fec03381510d4e1b842ac87bf10ae1fa462785fb22fe06845c286bc989f013c3fd8b7314ca341c070812d14da50549ee830b14f624fc4e989c91b1e3322536c0f52142543ca8040e58ff61a9c03380e48f7f01dc3fd86a700ce2eb4072c5fb01ca45fa13cc03500ee1a9c3fd804714ca45fc31185fb00ce054407286d704f2215c3f4944f070b136c4984279875e074c4038af529862eac683947e83a7428452741518ffe4f5442b40e58dc206844038711282d01de07280670dba06ec01a81511436253c4be8a1113aa19dc03b89ff03a61d9478d91c30d9209e413589c3055e06b42af848d09162a0c62986411eaa28b213cca110cee1d948e18a1b0b9a14343c99409142e4dcc3da81c10dde0b5c0d787bf2249))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x26fa380c6f31f8a1f1c5158bbf174a0abc38089bc8de73f144e789d313a21c4c5f28c350ece29ac10c86f297c7271c4d9849913112f462af8bbf8e0227e25c1cbe315e929ae7e289cf127e274c4ae89cb13a226cc9ef871308b2070452a8ac1090e2a0c32085ba8593019c0608fc50db601dc01a82c929b20fec2f9885b01c215dc5c18d071446226c1b9882d0e2229ac1ba8ba513b529ae6838fc5139e26cc9ef8bbf0d2a0b2c874489b9446341c44d89cb283e2f442be82ce9137341c53546ad9a0e1ab444d4bbf939e24fc4e9895d139627444e38713177d2e0e5c18b9da41e03ec352cd3310590b260608fc500ce01dc01a85fb0c42189431386a50e22205c42a884f07fe0ebc3ff8d0714de226c785915b0a1a2e741ab8d670d2a0b2460b4b9d9f8a39c42218ba515eb25144b48cc71371226e1ff8a2314da57b457a82771136270257ac37515e924f602394388d4b01dc01a86a510b62d7a352c07714c218842fd8067018200d4352824317ea288c1ff8a6d1a0e17ec5e8893d06ea206c5ce8af58822580c7e28bc3059e042457a8e7114560d44032812f0b2a31ea5fac7ff07ea215a352c0770c4e189431085fb00ce030401a86a522b62e0c1ff85fb0c421894313915b14c224f440d919310a91f1e7e287c697c7123463d4bd1939e24fc4e9895d139627444e3871314c62efe1fe824c97071ffc1fb88568d4b01dc53086210bf6019c0608035008e1a941fc8855103624f41ff4a6d93c6277c4a0896113b629b44f0493d94de341c49e4af5941a252c5fe89fa94df273c49f89d312ba272c4e88a6da16a30d2352c06701821b740dd85fb00ee188416b816d006a1ffc3528a6094d31c044ef4a35abda2782380c76705cd05b64e7893f13a6272c4e887670e2607046d591c314c611645f140c180ee019c06086dd0e821a0c01a86a70fee1af40be870d09b21c243ca8b631c86063c07286e117521c042b885ef0bc612447eb882502da0dcc11d88430066010409081570146341c166470180ee019c06086dd0e821a0c35387f70d7a05f438684d90e0224ce7eb85f30476208608d80328e0301dc03380c10dba1fdc34187410d4e1af40cf8a6086ab274c4cf89c704fe0d52060c07701821a9c247c7f70e821a0ca5e40c180ee00d424787930f2a03040eac85b1ca61f84a5f8852818300d403b848f0f261e540ea85710b961fcc3f5855d0fca1fbc03386db09261c044108a23008224cc41680c1148124ce68387650dc617341b98d1f2aa61f7c356834f21060d4410c8a35059e063c0838061031a235c0d291c313bd224e7b48fb090431e4c4108a410df617d407a811b2a3e210c41448218f2a1e4c412882d1086347c020955319951c063b281bb139e24fc4ae89cb0cee271c02091c306361f7c0d292391a0e4c0c4c445cb94c2178c3a4950283ab00d424787950f2601dc38087e30fc21f9c2e585f30be2136437d870500823e040ea881510a5075607a81d50065172e03b87f90fc200d43ca879300ce17ec5308813103a208410a8853075e24cc2e58a688e0300d424780670db601dc44983fb0be617c441d80e10e021bec3fa808b105a0a9c1b982b70aee1774535c6ad06a115de2bb8d4e94d31d944e7893f13a625744e58677008226cc09691c3035a1b2424385410a3a19aa449c07714c2085431386210bf600d424787930dc617344498f0106e624cc6838a230bba1ab41a8834f146b0b341678061020a235c4ef894112c2276c525938e91af103c2088245025e235a499c7ff0806214a449c07714c21d2410a86210bf6123c033881b1126341c5118933127b1ab42e549339a0e1d944e7893f13a625744e58677138e0d7478d8a6307fa292c5fb489380ee206c01a883b108629843a4862711260adc53548938fe21c04a418ba6909326e45c58986891f01dc01a848f0b13216c5348e52891f01dc01a848f0fc21f9442788571026204451f95fa891f00d403b848f0b121fac89088570dfe0ebc3f788931a0e288c2ee893d0e22290440c81011266212249ec82d0e120dcc74c493189e255f2449c6ff075e1fbc1fb89310e22290440c81011126212418d8933855624ca449c9cf127e257444989ca92671fbc1ba8411059e0564038812b01c217bc5c1834c92631c24072820c8dff1fbc53085e31261162601a8077091e162468385dd0d5a1bfc2f980e106a20dcc4168711148204045bb884993be25044b0889313b51bfe53086270e921a947c185ca8d5b17749fe86ad1c9a4f22356ce4d13791a96427885710360ebc2e545dd939e39344e54589806a01dc24787ff109e215c1fa83f719c20ebc2fd8a61102e206c10a85890b97172c4ef8e7313b5172e1558bc306ea57b40c7834f04de39422c4c9cf127e25744e589c7292a4f7c72b8a63063643fc858455986ea278a247c5710ff218842f98c430be203d426c8a412a010796342858883a731044e341b9808e01143cd40e58f263722060c6fb01ea17d203bc07700ce030407287e50ff6123c2ac40e58182074c033803501ca0794582879b03721564022848f0fd6214ca278867126624f2247d44f0bf631248d085f10e2a123a0dcc1d300ce03040f2879b008a01dc3538a650c3e137c0dc41e580ce03040e98077008e14bc0dc81e50ab327544ff9443142d079629780470eca312c2ae944f1892) (ReplayFast.packedGroup 6 0x565a876c2b9281943ae33e9358a1d34b7c06c50e18bfa43e286dc31b21fd42fe2b2916a997b188c65e44ab805a12aa678c79519e142c61f895a89fe31a147f8509b8ae2426a713c6871c4d1a7e19d869e818b2174062469d8d0a1a726a7c6211a9d2cde2728b3696c71fdc5b14d7f8fde35fa852c4e522493cf63fb8f3ca133050c93a5071847e472a4bdc33112f53a862af8b8b1d4219aa82ccbb51e72294432094e2a0af396c2325051843e089c5ec86670f653c861da8f20a077020c3098c16a06701440298416a04f1fdc80ac6850d753d3e3a08f4e946b0c6c1ba894512d227ec6af8c7b14aa123451a4fd98c823ef60af866c9f071dcc8c786ca9f031dc45164d77889a16e431e84d49a331ffc68c4bfd80f6157c72b918717fa00945da890b1aed3b46768918701363ce27bac3bf0f0a20e27a7c7f71e9d3da633e8e57230e2b045da8d031eab1df40d68ae29b931fdc6e44edd8ad60dd4155831b1e2a461c264889d11b64edc04242f38e720bca768ce57230e3b6c1264ec380c207f26adc6830e821ad46ad86b69d4f0dd45c34e9988f6474273ed3ed132e4eac7534e7393b6263c18789b89ca33934416811b0749393627e875c9c8b1c4c6074e17846e379e3eb8dbb0aa93726350874b168d366e27e86b49ab7516c7f54d5989861244299893d10ad2fee3fa817f0d6d0c3e157830f17f51bce3f28c570de600bc27d91da9a97277c4da89a1035640ea69dcf1313f53466427879304d53386aaa8a1c9997286c3b78a1e998f283c3b78a129943011ca93454f8a9e266264cc5090ec532165008b8f1335318696587671431311e22f89f4988727cc22f95229837311477a4bbf8a560ffa5d3c9ef0ef227d23ddd37514251d564fd877914011c061578e4a8d5315c431087f907f51a863aa862520c115ee0dc8f0a87ff17c487585f882db216c5908e528183020c5fe407780ee00d403380c102da1a9c2bd87ef07fe1a7453087650ae21fcc3f587f716c629bc01786f30bea038408d8f3d105a210c38886a91afe084c0c681a50d42074c5c18b9d188229544f046a180ce1b5c66587008d3b1fdc3ab869c87ff00d42bd87eb10ae0ebc890857100ce01dc060855d0fde05b43fb8b630d4e0ffc72186a10f761c445d38b9d092e2efa5d3c9d313a21d9c0e947bb9c861fdc41686bd06e6063c6808a688d431fbc3fb8a61102e1a760cf86bc87ff15ec01a806700ee03043f58857075e1fcc3f7816d0fee2d8c35386d707fe1a84a6292d514de03845e1802f005a34140c78049127a084c92d818c8af7019c060857b037200d45d3807702da1fdc1fd883b0d3a1a9c1648b6303ca1eea5c1d3ed092e28520e9c9d303a6267a3ddc7bb1c86341c82c8d3b0cfa39c45d2856927fa2e0a5e8cbc313c12efe50a8ec313c12e764d5867d17392e9e03b8067018215ec0dc86250c4e1bcca404b9d97622692536c9cb138e41444c4469d80ee019c060816d0fee15ec0dc87650dae1a742f985f1098e483c416871127c51a7601a806700ee03040b686d70d4e1fdc2bd8b6314c21894313875703421af43f487f10de617e4070869d0e011bce29784de8d3b03847c486a1075e2e9a2bdc077006a03040b6857b0de61a743fb85f10be62d8c3538a6d0fd21fb4537802f005a046c41686a909be01241098c7c94df1fdc56e882d0d7a08ec1d24a6d8be617c43fb8b6310ae3e0449e8a6d01f51a7637980770af617cc070803500ce05b43fb8b630ffe215c1d782b70d3a1fd2536c02f09bd1a763fb869d105a0dcc53482ab06a129a64e9899f1d56271a379c0350af601dc2f980e100ce03040b687f716c61b5c3798700913729c44ca488382ce2652380d2d5298a50541d886a08de703843fb8b630ffe1ab642b83af0d4353145bb92d48af700d40338077018205b435383ff0af629843ab86250fee2d8c3dd86a10fd21af40c78bc313c626844da93e713c11a8601a8857127a51c460d457b94c21d5c3fb87ff282e0adc35043ff94c21d5c3fb86a71b350b263108a6482db019c36e80c102da15c42ae8fc52a7606ec16b8c611f8a39c20b6c0670dba030403b8035059205b442d83ff0be20fec29787e1160a214a1ffc85b1e1e10140dd85fb14c20ffc1d0821503721d942e68a6f0af61c4441386ab160a14bc62b457b9f8a15ec44d86ef0de21eb43d584e50a1e07e444182808af728344ba894b188e27ea0b6c06701820b240dc807702da15ec2f884c70e021fe4621457b82da019c06080770bf618841ff86ad14dd05b603380c1059206e436e8077006a1ffc0b685f30be214bc582879b2a361f9c5ce416d85ae0b243b280670dba06ec06080770bf618841ff8fc502da1bcc44d90391f8a0aac7388a6d06360dd4167857b13f225145df91c318f6145c51ad18f1c55226e9f68e708de728344ba894b13f64b444f0448793fa278c82889968593019c0608077006a0b243f087f9109e215c42d8813075e17cc2f880e1098e28d444d86f30ab20dd45348486946b00d403b82c90fc2213c40985f1098e215c1d7885b0ff2019c36e81bb01823f1416b8c61090e39c45e893ec890f0aac7e28a0d142a25d44a589fb13c228d42af831b22de2b0413b8f23090d31864e789d312ba272c4e8816d0e26255c52a8efb0382464262cc9e3186a277a535c9cf186a274a3e3c9e10622)) (q (ReplayFast.packedGroup 6 0xb4494a9311031e4b541b991ad12520daa0c5c7e30b4a172406187f105f61b6c0c58851163e20943b293530e223ffa0c5c85b0fe2505451182a9059e0dcc0c58368aa871fe46fa882897d7559c5f586550f3609942b8954328124e14404837306d21f9c60455678caa4ed25f5cfc510a22fac22795432aa750243498a0f13da378c506554f834a55367e28693141e29545064beb8cae1954020954310ce1d64a0485710db63f147118c090fce2fac7d4837106e610a4213826102fa07a4aa2c8092a4d2fae2f6850b24922faaaa1c571057247a2a98c9d51e962792a93ca111e4e26baa90c6f314c93ffe7ff939eaa37286c4d78c4113c954464f2830f1385543e4029383139e2fcc4e85509909e0f9c43355039436285c1738a10a9fb502497486ef0cf2283c60789ec9d5f037c9c58e75129e2794336866b1fb205942a18eae965b4e2c5968a10a9ef022c9a7909d01f53b9e42c8ee6a9d317ec31094e894d737dc4e88c8d14d553d6a2794e2a9d3502440394e3943631e44f954df9eba53664ea8b7713c9069ea5e81a729934bcc6e841a792fa253c4e189f3142227944d792552b1e1a5c86d9157034e117452d54bd9016270c508958f240d48b63fc922ca9770e5c1458432a97345fc30f86210bc20804ae08866a5e72e5497954ad8aaa1f42794d4ad13be278479489a0a95b288ca5694b194223744a1a54ada52a563c168547fa2fe187c2f08201051a1554a3f836ca95715c431087f90b59529663c89eca93f0ffc26f8ca3005e3e22054c3f301f202a29b8c57126253ffe97487ab0f5a4dc481f8ffea93b12449c05497a3320c02a4acabd1b7e1f222f4c5e91379524626492bea917341ca455353808225cc9a9548ba91626caa46c571293616a2a41c3f9109a05346515481a45e0db2a3fd0710fa151f69f685b8a8f726f44ad8992a8f327144ad899a9e67082439f87089bb33ccc5094d059bb234146ebc02f1bad4e462fa82b927214e9e4da89c32b6e4e9a0bcc76905cd02a6054817902ad51de4f88aad13dd475e15489bc861b278418691d6a8e727e4509863f1f69366e6cd80f715ba1ad4416846b2481366e2fa8d0509f2366aa37c52b09754db615c94af06d20dc411b936ca8db4d441b4546ba59e2852a32c9ed137a2edc4d451d7a3ae2832a2bc7ed0fd2083c6a45455853a08b411b8368a8a33bdc0195439841655142f9542f8fd647142f954178d060824850870ca81f502c35a84fd006550368d38410a8171aec11e86b4a64750249918a0ea8070f7c42951d190520e8472691d0a7df252c4ba8a5aa7d325244b88a5aa7c70c2453c53dd852206d40f753d793c22e544ef53d58d0a30227d4cfa906dd4f463138b1492c70aa44b153c59222152a9dcc5630b0a4ede01288ff08c94e9e5c089c2a703130c26084ff0aad391645f819893471c4c7228c4113454df660389e08bd317a44df5379905a142c92048cb860a232a9b5c9bd137e1c4c4e053698c4e298456e81a10d6d4d6611d81a2a6a7097c0f75351847e0eb299cc1cd24dd331e5098cc7177525ae05589f913fa27fc4b589a4a64f556461895ac8c6317e407b8630a5a719743834c87990e0b82441c9e111064b4a991c9df135230dc506530f87de2472981c2b110e132666788041276a496a54bc76319322a5a980c74d1a994bde017802d0ebd1ebe35e808b0d6d19a62fd840f082a0dcc33487af105941362af82a9060a455c3ef82cf112a19fc82652e79cea19ac28a892f925e1e1a96fc38b0ee640cc90187a50f461cb4395840f0cd629648178faaa5bb1c442fd8669230320b41b99180a5a3152481087b0a57321f45da80130322072279ec65707e6214a350cf3d0d42490278cc72b1e314ab6309816382c619b2954c15f0ce1330e6618a5897f312145fc527d82ce003405e527b85520ef4182916aa4eb09dc3d6526f904a577c413525f87e6496e07c8ac4912f19dc36486cb196a123444b4cb58cee29143648f1b1969491606082cca473027ca9c4d979b2e2802918c61125ba46e2912c09d14a23f9a7bec6831ef948864d093e71369484e5418a54a41b0b9c5f384d0a41349145b251f9a2ae503a8f1c32f261d17062e091eca08f277c8238992a3b7406c50f51d98e8231447a74d178faa345c3e74b2587ce2c928e8d20f0bed39163b38e44949f1d0452751cb8ece27ea8e3ca63049946be5ea86c50b794656a8080f52141464e14a81a112f5464645888d51f6207f218bcbb511122944461807b059e0b4c18b8198962f0ed45bb45538aa62c5a1e9c08307a543de72b918b21ee29628c5c729032e2aba25ac7d9096946267ea927ca29b005c8a65171905e502a2bbc7f90aed446e15b911a98df014463750258da6409285fc2ad217d31863d08c608ddb4d34376516b85c6027c04e936a9c5700247154fcd8e523f3218cc3192471327e0b28c9e91a739d4469515986324c8a809cf5b20253cb681c8f2ca29f20bcacf514d8b8654c289fc7ff2441014e029925e892b002c24a41e1851e078207fd1e301fd44f634493d099eb05f467a512f8ffe45c22bbc6210aed0a160298284a24b0f6cada4c5585723152217c42f2afd446e0a694fca04b1fdc8125119835644f25a3c7f7168d313e3418c4e80eb195403a4f1f90b23c7a672c3e319c9445e3139566a21f167ca5650f1856e) (ReplayFast.packedGroup 6 0x34406782a11ffe4e7c3b38bb697f70da492084d7008112be1b08a9b10590a3e0c584af0bd20f9c06285710be201246f08045098e0a3c53287e10ff6215c548c76529f90a3e2b8818b0be201246f084af07ce03142f980f704162fec3fd868522661694a078f6d0dc20344066828f08662a447f8938897f7062c25780c5009217a49c28045285246b22f4c85b0d5112be257879100ce3b9c2b8818b0be201247db8de1008a17cc07085e914ca1f8442b83af04ba1f4438894de8bd31e4402483f101ee082c42b87ed06d24d441d68dd7051a52b2257c4af10ce15c40c585f10092378402292d50bd21fec53283f110a61ffc48ad023282917a6a048a37270912be0248571031617c46f080450be61fe4a558d4f14ca01c408c820b0112034406784af15ba1a1435e86b5033a1b82257c3f1008a01247e286db095e1d944b993530d920d242f48fff28ca3de45db44af90ae249c3f68da51229062e0c580670caa195c373818b00ce1954257861f0aaa45fc10a86230bf63b9c31994d504861e441468bfb0fa21d6c7574bfb8caa1e441f8947e95cf1ffc0f244af8316019c32b8655095e1b9e5738040895f062c03384af1dce15c437387fb1a8e11bc32b8655008219542aa863317f61c441218f5d1fbd2fee3c887cd107a2fea7efc97d13e6285c4ea89e5090a19f4794cffd16de1b3a6a3c7fb0ae244cc2d2949b0b92021c447c685281d1b9e257818b1dce1e8432b86550c661b9c12180408dcf15c4447844f269e03847e28d470dce25d44f789d1141a27842428b0d1ffa38ac28a849c8dcf3ca44f689cf090a37dc7fe86e72995223e7e285751a8e3a8c16b931700e2169c2e480af111e252c4e88a0d13c23b74738488f9e5225c44f689df139e3744698831b00be37dc79080a10e46223c7ef5317a94a3ca44e8931713c152964ef89cf262f0aac18d92949e531c6c7ae4ea39f8a15d46838f5d0fbe522473a84f5100a384c038811100ca169c2e480af010a228c43c87310e462832709ca23059d351e7e2897d13e6285c50889d513ca12145868ffd16df1dec7154ae78f2221741498d168d4b1ffc18044af8316019c32b8655095e20f44238d1715ce351c3524ae7908e20f43f087e9031619542b88b6f0f9a1d34a74875a8d4b062c32a8067095e20f44238d1710961ffc3f68ee70c661734352844f1c260a44a6a46a5895e1ffc3f0818b00ce3b9c32b86550c6615c42e691330b4a01c42e480d10186021c0678f290d4912be0c586570caa2b9c42e84ae95cf15c45738ea3262d384e0278fc528ca384c8938bb729b94c5e0c58ee70cae195498b847295cf15c45738ea38ff64f52573cae70fce15c40c580671dce195432b928d28da1554a52802d1d460a3402054a58caa529401954f58caa195c8d654e98caa529607b948f89be17da751cd170fa221149a88ea2a8db195432b93169c273f144f98a171422270c2428d31148a3d7c7098b0c95cf15c40c580671dce195c32a86330b9a44cc2d280710b92030c04380d1019e1a945738f299e5226d44df8bcb13793ca698b8033262e155473a8fc5251a3ca4a00c29703e208f43e853179bae46b2794d3b528ca2edc893871b054e3ca25dbc9ef176e26aa8d6c2b90082082c436d3b506d11a964be89f3142e284402084851a620fc47fe8b0d0ef606947af82f71506270a0c5c633031617ec31094f50316096e2f0917f0caa4ed4adc418b8c66096c352886d089e4d3c070818b0ffe5314a0a8ab3855e3c344bc894d13e2285450d92f71a6219f40fb809d1566523a786c2af235a4c5c3b394008317062c3fd857104b621b49a786a70d4a3c3298bd5231b3e0d4466489eea5ef532c50d51ad8702548a786ce1525ee2fee3428bfa90db1a9412d818b0ff615c489985a50b920334068808710da20f43ff884b282a408c546c437233610ea436c25b0ae2062c3fd91332936195434284df0fea13f443646a58316096c5b1934d107a210442287fb0cae19542b88041151a07940c2818925aa09b413794c5282a0ec4af6425b83161fec32b86550d4a096c353846f269e03dc01982b9033e010410593b50d0a3154a3686b684b71a942b88f0d0ffe5054425883d0fda1fa40c587fb226616942e480d1019a195432b9023086e10ec1b98041282a096412d818d031e481a811ca23270a4b54154838b26213c360c587fb0ae24f52352c18b0ff615c49a6883d27a9062e31994e90316195c786844f269e1a948115043904a20a46999042a0473f14aa946a58ff2483c3528e149e1b062c7868f0fa81253146fb93849e1b062c2b887f917d637d6a62892925a92fae42d8f0e92530aac1ba831b2621062e31994e92ace3f140c587e1107a1ffc494844f2a86554a494c5712266169403885c9019a03444949415270a0aa418592952622408c96a4929963e20a41b98915a82a288c98b418baace2fac3f894d50316113c105836906e624549f99522922b559c5f587f129aa062c105836906e6061c23984e10062010c3f186570caa18cc2b885750b9a200c6fa8ac7108252bc13782a51e1a288ca0a804f25aa0aa49038417059e01c47ca81090b52172405780851146228443c8915032e1874a528a0e83172faca6a87f10fc6559c71186570caa15c489985a500e2172406180d1010e033c17d818b0eb250549c282a90616))) (q (q (ReplayFast.packedGroup 6 0x15ac5e1831b06ea065c16788711dbe464249ac93510ce195c32a863300862e144b28c11175a17eca718c3d98f254aa608c9350086195432b8867170a2594319844f20fe2a325d6c9350086195432b8867170a25943198571175a35c42e485a50fc61f8442883af18a925964f889f312ca27644e480411cc62ce44db4bad8086195432b893510ce2e143198571175a13646b88c3d10a21f846084c3d875e30f43f18c5598aa34767ae80410e224fea62ac04f129e279450d94e313aa548c3568f71063657b42788f230ee2408261ec571182344cc29180871eba00cc3888f24975b010c32a86570ae2526c2d687e31ae208343874b858caa326249ac0430ae218843fc8935269a20944148a41023604942fb896f295524d6021886b107a1fe431086570caa18cc5c284d9175a17246a79003126a1a0c7eb86a7024a2fea5d6c0430c66195432b8841107a21ac5c284d9175a25bc5e7c7412a152eb6a558087148253fa5c2c7f90c4252342e48575015e2e144f8894312ca27644e4804106360dd415582431e420b3c76f8f95010a22746818771091a3ff25c2c6210ae2526ca55844f151a15c45b7c7f91dc52a3602788f5122b12146988f5f172e12747fe806b013e1f6428a936e91eb4e544e0486b907a1fe42b88c0a8efb54841f48914883b1f8442b41d1877628ca0d3c3ef1759062e29c8c3c8087010c31081a7031601dc30f917f0bf60744109885d05322d54683841d170a379a20ec85d12fa27cc50b84850cfa2dfc68b87df0a1a15a447a86ce842752244be89f3142e27944ea867d090a2cd4367877d16dd0746021862103a2069e0c5804322fe187c0d3841d0c420f7c2fd821288ef0814026441d87be019c42e829910aa214c3c787ed0aaa419c3eb4213883a1a140cf8c54834f010c0d3859d0c4245fc2fd818b0426019c43583ef08ed21ae033818b175a11de55986e5051d084e02186210aea084c021862125aa219c0d3859d22fe17ec0c5885510a61d943f484770d4e4e14901819f10d5069e021862122fe17ec0d38a8d07de019c55987fb179b1a14a054ab388ee2acc5c093d6951b019c0c585710b9a2a345d6c2b5124e423c3c8878f1cfd2a3654687e10ff6215c3b28476951b2a343f487ed28163f1423b8ab3009e2e044f0912713bd2ace7e2897d13e6285c4f2907b13852a3642b876527aa11deac587c113de32ac50641a7808618842fd81a725a9084e1d783f107e60fbc109441da812201c9c24213a5aa288c109941500124e14b01838b25c60aa44658041035a0b3c6ed810902be017c2868f04834f2e049c240438086019c2b8818b0be617c40d3847710ba2d549b18a8d221e25bc6f08df30ff62d642d4841d053610842e4801d01a92a3642e8571031617cc48a814d2a42049a48ac85d1dce15c42f9885510a61f846f895212266169407a8f6d01a22a3223bc1a708ee15c40c585f112de1fec6f0850d00863b9c03385f301c22454a8a8ae712792a46a6f9383100a103c4e349158fd21ffc4478a231a0e2a444ae8914952337dc8278ab6922b27244e889c71366455c242867d157a3044367488f93ca270c4ea83b129b111de0218ee7034e019c2b8818b0be603846a38477075e5364a6f950f271511de0218067034e351c7e28ee70ae2062c2f984770fc21f9c42b87652a42052c4478bcd0601223e2b88fc51a0e1f7c356952f1d451ab64f98cab1fc511de0218ee70ae2019c0d38d47031617cc53291330b4a01c47b680d10a461ab4683847727151ab67e287ff25fe2f3c42b452393ca24a44ea44af9a0e534459684779eba201470941a78086019c2b8818b0be617c407b80f908ee069c42e83df2b06215223bc57112de555c1b2c7fb0eb60a3e342819f0d6d069e2b8818b0be217cc07b804300ce069c3fd888e834f010c7738571031617c414785f301f203dc19d8067098e560c4938477075e0d941ad83670082143426b8523006608540d3829703361f54120883f0e221ab43f1818d034a24547e2804f0d9e4e8440388090c2a12bc6e8491593e62c3c7f146ad8ae244cc2d287f51eda061c06781ea834f288c7e2946521b2069c027893119d212be5f9871b153e1bdc08991ee88ef15c40c585f10be603e407b806710ae1fa43f087ed226616947b680d1019e010426b852300660814a00836926b231f2021c28f0ae2062c2f980e10be2010c2f48477095e113ca108de102a21434a62941515663c344bc894d142a286c97b944f0c2a19040fb81f90c2e296a257c18b0ae217c42f9828f008617a423b80771e1e1fec53281b901ea503c3f48bad10ad11de1ef80f701f20ae402084d71ccd010e1478571031617c4021886708ee12bca108df3249605441fc44af831611dc03b80430ae217cc07085f1098e351c68e8a9102a111de02192d510ce0a3c2b8818b0be217cc07b80f90572010429784d719f6054442a80330fd21f841d78367122a25bc0cf818d034a084e92a941480870a3c2b8818b0be603842f887f9008601dc2578d47221e508480186ad0b9213e43f487ed0ffe4d8c5fd802d022e084c96a8a231a0e11dc0ce818d034a505468894c497f72b74019882d04761ada257c96f1be9010e3fc818b0d520a3c2b885f30be203dc07c82b9095e2fec41f835b07de47a4416867500861c4456e94ab1a9e1b6c7b69415030e) (ReplayFast.packedGroup 6 0xf561ea80430ff220b4920839d073e14fe234921887ab1d6432b865500860b2492091ac859315c423484fd0aee17da147c7e10dce0f9c42b404f9eba549a021c043009e1e2403383d50a7e15c414780470592215c3f4841d0c4645fc30f8d450aaa351c384441d8be217cc26c80f51a8a5402164c043009e1e2403383d5051e14fc0a6855a851f0b24021804f051e15c420e8a3f00ea17ec3f48bff1cb91076021853f009e0b241478789083a1f8c3f08857109e217468e46ad8cca4b8a20ec28f008614fc3c4841d0c4645fc233cd451e4910762b894b514c90b26021804f00ce1e24164841d07ab1fec1ea441d808614fc02787890d5a053420e84668d5b010c29f87890ab7534c39f8f2488cf013c14780430a7e09443c48571029a03d442b88551a8a4d243f4885d0e0e179c29142c9808614fc0278251051e275403387890ae20b247f18a1107ab1a0c39c8d82859309444f98485129e25f43d086e3105e32ac58681a504aa0b24020850d147e01d43c385fb0fd224b472e803d10ba3f644f242c993e6253c4be80c513ca2f0c0c7958f052207ac0f4800d00360cbc6018fbf1efe270a147c0430a7e1e2494b80df1e661fa49da88568517025c18a906f1c2109e6341940a81bf1e4c26d8aa2816f1524a0d91770cee470c78d86c9048e2ed42418d02809f037c20280b7059214fc03b828b008615c44178279051e1d94020812d009e156c23389f113923f9c1c08df71756229438887250bf627b42f987fb0d061adc070818f2706532c903824f07a9119e027876500ee15d4356881f0ff6119c6558a0e903f013c233952b26ca2914655900b1bee19d45078663169d119e7f285490f561cac23347bf8a9212149a34467890a208c233849c8d5b1d944e98485148a32ac2a4849d0cea273c22787fb0f7e1ad22adc9f314361ab42428a451956152433a934714210a3e05b827901be0b2429f828b008615c40a8804107d2215c3f487e10ab60a3c3fe89c8851f15c414787fd9bee2eac38885fb0e0e17cc26c9500851f013c683840513a626cc242854906161274227828f0bf645fc62782151016327460e89cf072606ec60681c108ba295a2adc041009e341c4f98a1b13aa548c4e18485089e0c2c14785fb189e31e4508863d0cee1ff4586428f8ae217c42f993112266169426c8df101ea0dcc3cc808901a2540411c843284f3010c2b88a3f0c3e09e206fc53f016e0b24021881f0eca1b8c2b8804f051e27c44f989d91392037c7f392fd06ea0aac2fd88990be603840fe428f8a7e02dc16488670086207c02788f5025a1d9403b85710ab624d46fb94890e2217ec2f885f309b2053407a885300661f843ff828f195628e249ac93f13a6271c62a8f190c7a36fc968455b8a7e02dc16488670086207c3b289e513aa34644e182ab20160ec42ad48f58516010ca51881f816e0b24433828b0a7e010c2b8815110aa341c1d783f9029a17cc2fd80df2912156ca7142c98a7e01dc02185710c421aa43fc85f30bd217c416484d901ea00cc5208687105a54041478373107625bc3fa8ee3054e288c98840b78a7e010c94b80b707be0e5c6c340b7808602dc3c98c98816f010c29f92970e92219c0168cfb016e21543f4935107e6207c8d647498c421fe43a4839d10590a2e0218cf1048614fc02789650bd223d414589f113e6250c4e486410c7a4f92145c8f50a7e010c3ca896507ce215c3f085e902a2013c6788243126a0a2c4a689d32a562704320863d1fca0e046fb8615145a3504903428b8a7e010c3ca83e710ae1f843f48cf1151a17ec8bf828b2a52080c3a2826d1756069458789ce951b010c67880450a7e3d645324935808a548c242844f14ca45fc627828b0406284449a826c91eb14fc021879512ca0f9c42b87e10fd217a40a8840519e201dc1218bad11ea27c44e492831bee2adc3888725031e1adc4f648f592ca1014121853f0bd22eb4021879507ce215c3f08cf1008a23d453285fb18792596027853f008633c403b8795008a012437382c910ce05444b2884f10aa341c3f483af27f61c44546855b1bee24fc4e989c721b6190431e84850a923034901902109e212722adc04f13ca253ca9194d1138618f4227855b2082114c5084a8d808614fc3ca804519e201dc37382c910ce213c3f4885527f61c44024896502a22a3422781271eba17eca7142c98ae2188416494b508de24cc7a746e78fc21fe495144679faa37dc444872511f6119a29fc53f0cae19545f580670dcd329e42d8ee497d7195c32a804100861e54121853f170a2fac20286570caa18cc5d68da5194e27226e8c1f31d0123d6227804f090a34c45cb8915011a1f6447a86cf0ffe0694ab24da580861954319853f170a013c2028beb04862eb462a87950cae329a62ac93f13a63b245cb8f5f1ee215ac89b8a4c975b253c4f98a1b201612146988f710a921dc42508671026202d420c4935834a2c3229fcbad089e010c32a89351dce195c3198b8518aa25f44a789f313ca01044ea8915090a34c4121831b06ea0aac1678f2100be127424f853f01662f125d6c0430caa24d43c480671b4a3b9c32b863319322eb26d2c62322fe187c2ef8d450aaa1c2c6a3c22d0fa12eb65d68c5513e52eb637185710b9a2eb462acf5d18231c447b94bad929e2794a4c89d50a463f8c6988f5f0fba)) (q (ReplayFast.packedGroup 6 0x1fa441e87ff109615dc89980710ae216942e186e7245e047ca858711109a0cdc21b8d071c82148c6fb9295138d213636b8da882ff01cc3ca853f0ae244cc03880430b4a170c23b86570caa15dc34187f5054e1b9c106950b15ce06140bf87110d761b5c08082431c8221ac1f3826d04de4c44168884d044a1ecc5378a9714e200246b44a9793862a366fb89b294e33fcc877813314e129be4cc8df7131115de0398795008611dc32b86550aed24a61fa93208aef15c42d285c322663db42bb86e690d7341c5118be320e647ea2bbc02d152e542a29fc655193201ca23bc073008615c43108d4f2956170c12d8ca708ee1a0c53781251fad11de0388ca70ff218cc19f87ff16dd0cfe73a8a2323fa2f8c33b956d125226d44c58d2f091a256c622848b1a7a4d7212dc7f910d64ce2039c47704b6010c039846d2849096e021807308da11dc12d85710c421fe42f985e90be2378472880472ac101ce12d804300e61fec357917f08ee01dc5e64073867e18842fd847704b6010c24985710aea173403b85771752179c54284bb0a7e01ca542c52b194514fe0a887651f8a14fc5428aa3166e2a9c02b45778ae211dc12d83ff0bf20cfc31085fb0086312ca3881b902862eb40a888550fc215dc433807315024c4a039c4930aea170ca2780728aef5024546433f8086096c35787e10ae217cc2bb85f1098e11dc24985751f8a2eb49d985a70b862a8c3b28fc5281205440398df727e6274419f89d2975b06e40a6885695030cc46ea46af8ae21aba49ac3f11ded21b610591728e9f1fa4429447788ee1d3c3fd85710ffe210615a8a8a8e9f010c23b846d0ff615c443685ab00e2096c3a7884115021c44a61830b05521a146c2486d84b611dc02187fb08da1d3c310917f0c46170c5d68a81126a1c443f487ed0d7a05f411d886c975b0124021846d0ff615c4342940b033e081415c86d718f92a06021825b08ee1fec236874f194a210249accfb03721e6c582868502e6214ca0588670dae0cdca5d48418c4245fc021846d0ff615c450b8a1b0cfa1d9c42089af10e62b9c4e148418dae2f323a7c5710be603dc373449987e603e48474477893218842fd8a810932188430f917f04b61d3c3ff83ef10a6219c92484768e9f1d3c24c8621281217ec02184930aea201c039d409142e286c4be894f142226644e1876729de470c3d58be5035a15042a395d5087e118c47b89351a0615ac03991f68e9f010c24c86210b861d3c24c862119cd1d3e50d8a170ece50243a785390f551d3e7e294092a4e1d3caea449984b615c42f884990fc61f843f387f919f65024297879b214e0dcc714818f10124e4a34cd207138512662b8825b0be603dc2f880430dce113caab8de12842081415c8049093233eca0487e90d32553ca994699a8120ae47e28c7d031e4d6434c836907be4c8a24cc5710be2010c2f980f70dce50846f082b91f8a249c2869557040a113c2ad85e924820da441683af0e221a4c5068a0f12e225248eb89bd13be0b2682087671045096e420917f0c4217ec164825b008615c423687fb0d0a502c36b87fb289e285c573849884b7096c4204b4f87e256ea24cc9c3135e33644ea4315862a1262426ca1b0702274a19fcd070ece37a437c87151332270c4ea94ef067e29c2420c2c90ff615c4021846d22663dec2e18f6d0bee1954021855b09bd1d760ae8ff28593195c32a82c900810f5602b8aa721490b261ea8043108221343b2875d059218cc24985750b9a56ec5a7475d87aa3f14021884105921d9432b86550c66124c2ba85cd0eba113c2348b4f235a4924a04869326e62834507931513bd1d761ea804310820b243b28633092615d42e6875d169f3f1429f8a8509e21b2421f846311ee2dd45518b0f8a2e4292551d4090dde5474a81475d87aa09940218841059221343ae8265109a1f9c1b4837306e203dc2f687e31f8a502432b865512e6211c714818f16ce481c34a93c713791d762b885a52266170c7b69480859318843fc882510520b2411f875c9503113ca4943d58cae195402083d50c42010c54085fb0c66124c2ba853fa812201c4ea82ab0a7d2a3640395849503178430f83f12972471442843d58cae19541ea804094d719e42648e709287285c33c8a1091eb13c4275866a87ab23d43fc83d5284a23d43fc94090fce1f841ea8a811c0a250c1fa8301036a3f14535952692870f5447a87f90c66010c24985751a0e3f143ef853f289e18542b589428a7f3f143ef8a17143614fc2b5854712852a061ea804314cb15c42e185a729362ea42e18e0b097612f400b86dc92cb26f49e4947a92872a143ef84431cea118c47b88fb126a513c9f986170722222249ac94f14a123d61ea865711ea113c9a78e15241e34cc416942291eb1954021855b07aa15c489984df2935207e43388508eb31b7400c84be8ab700bc23486e687ab195c32a83d5008114fe50d8a8114210f562ad83d50a7d1cfe3f38fcf28a114fe32a8657249246b21eac3f100860f5429f87e715310f561f8855b006233d40218469005e3f141ea94090cae195490c87e329ea0dcc1b090f127764e7ca938d9f1ec9156e1ea940907e2010c2b8886710a21f843f6855b0e7e53a4848473f81ee00cc1008369046e09b40d286e7089e5532373c5710b4a485c899455b8fc214fe01780310a7d) (q (ReplayFast.packedGroup 6 0x4d441d690a926da022c14681b703621f4419984ad196d032e32b86550082195400480430ae2032c3fd86d30d0a405c980940b0b8645fc8998f6d291d032e00487910ae20464311917f051a019c0a8885d07ce1f3c42890710fc210d421c8e2d01a6032c2d541518ae2010c004811900ce45fc3118ee70cae0a3c14685fb0f221e84596833707ea07fc0a843378bf62cb41218633092615d419b83350a3e06942588593a7160ebca504557865e005c9ee43378b8642a470183370b4210b68a6833301b10cde2e183370b550a3e5a7811980121e4408c87e1051e2174933428f82321f9c3f0828f085a010c1fa85571c0a156e49492a68aaf15c42e185a7036e55e2216c00900ce090c77386330f42010c24985710aea341c511842d066a259443580710b4e147c0d2855729a22cb489e8f5d0d22201416645578f220a440f784b1096e2114685451f9f8a341c3ef886b00ca39d44b28a2317fe4e2cab68b0d0d9624c428f9187022221e4469891a896307a40be826c895f0a4484e87d1096e06c40f7442d8ae2170c2d3833780e2382c2608017095d0a3e08c83f10fce2a640218571051e169c2e18e0507e204643f387e10cae195419b951f254d0cde07b85710086002432a865702320a3c2d38fc50b860fc43f3879104863b9c31985cd1cea46b41058373075a4db410a81a503622ffc13c94bd1eca1b2c08895450ef6449c3908e3127d2455c4ef428f82321f9c1478f6d245e3ea2147c0870232166c03883f10fce1f8c32b865500123b9c02185cd00ce382c8d684c106e62d9c00b90f104f33f145118f6504b60614893958f0d31096e8eb94b0830b3d5c4aa41198caa010c2b886e70ab644cc08c948e82a30a44ab840df8fc22c92039c017157d0026021815108d211b422780730ae2096c06f80090fc61f843f387f90b3a165c2d1828f0be217cc020812d24be164ca098143029601dc103885710a61d9437d8867293a061400c8a972a65061606c8a810606109c2168241031e549455b8c9c81bf15c406f8bea8013010c0a8825b08d201cc2b8818504f2497c6278593005a0cdc0448008866f15c4039804302a209e4627818524be096c2ab400988d2164c10a8077025a11b42278571066e1d943a481a500122f5c61e87630bf617a425885a88ec700246838e33193a32040d58955130a29bc4d645e9833617a23a4cd0723862ffc5078971129229c22f4c1eb03da0a5419a4593aaa2534a2abc07708da113c2e1949d002e164c03886cd0bf6155c33b8697191a2eacac745939a0e2dbc7208d070cee1a5c1678c8d0702563a19bc6871e4a1c4490d89cf0ffa284213cc279030a010c0a8846d04b611a422780730ae232643438041189e08343ca8a650ec61c2452e87ed006605cc3888239047a063429f9537007e0cdc2194279808605442348cbd006611b40c2844f00e632642c9418580860544236825b08d2113c03985710c421aa42f985e904f203e407a8077006629043438c4f105a54046838373046e08ec41d87f5030a1d2419a81e91c8653cc3accd0112ca06544ce8985061e26823a4c6210d9a01c470942798ae2096c31085e90be60544021846908da113c039827901ee32f408d882d0e22313c29f427980661d2407d425b80e60544227804308da096c5c287e30cae1954020820d0f2a1c24388921b28223f8a12dc07302a2113c021846d04b62e1432b865529aa1e5413c950a8b271a1c020952904f31c4490d961684b7010c03981510cae19542b88ca704b609e46278d7108da113ca8587110a7f486c4b242798c42010c03986570caa32f452095351049080ea8889d482ff2c4450841518a7e05442c9807302fe187c5788077008615c45f58bcc82a301cc0bf853f22fe2bc403b82790a7e15c4039817f17c62bc45f582030c4245fc10a85fb008204b40a887650eb2002c61e8c4f8ffe3b8a61ecd0717ae54ac4058bab207226244d989cf05160e4c90f4bd79a0e286c4be8a1113aa26644e1828b1e360c846c447598d9219dc2abc9cf175628420a8c53f0bf618840bf820315e215c40398beb0082187c2ab807722fe010c0a884910eb21a1c1038f25033608e461e81a517ad30f60c681e90fda0cd41f4885697af2ffc5d58989136633e45eb4bff933235a44e14be382fe14fc039861f008615c42e18af117c62fae02384db18952f8e03b8bcd8aae30ca5b7c9cf14220e04a1a4af180e62a9e06f8c98840701cc310861f22fe01243ca855702a2313c1014a65aa12215a101c073009201146788a6500ee080c3ca80432a16124411e82390eb24e240d883e715470cd40f44a6580ee010c2e18c328a7f010c2b8817f0be614fc03986af051e1fec3f387e10fc617c45d484d9147e29942488759008204b407a814d0066215c0cd82070eca063454bc1a50366341c3fd86d12386002c7f18a0f12e229c64e78993137a29be1458fe694cb15c40398a3f193114fe02185710be22ea40398a3f0b86326403b8c32851f1e54147417f82fe01cc23bd4d50f2a1a1c578417f8cae1954020804300e614fc0bf87fb14ca11dc32b86550ae21e543b18e1514de17dc36e801917524ac23b1c02f005a1d8ca854a6f9c2a17dc26c8033033606c4291484ba94215de5118df72915148e3f387e32ac505fe32b8655008214fc03984770cae1954021879502fe) (ReplayFast.packedGroup 6 0x2174062857107be21546f980b88153010c017846d0116002477385710152443c06994210be217e41ff8df10bf6188c07d8b2d2496038c0a687ff056e06cc18040e3802e4852069c0a9008600bc23680091dce022c07185fb01a605343ff859310ad034e01780e30b22188c2fd80a9221e010c236808b00123b9c2b8815110ae492c0ba819b01a60bb20cdc571127a527c13c4151805e164431185fb0152443c021846d011600240338ee70ae21ffc596801702a2011c2a88279177e130a0a8c5711946527c13c81432429038e01780a900123b9c021846d0116019c2b885f10be63784070804700921544071919902a21ffc15b9515075e53640cf80fb005a42743e8826f053a06cc17e830315210546021808b0ae200bc2f980e1015211b422780091dce0542071c043011615c401785f11bc200242a885f301c214ac054910f1dce11b422780670b861b3426187e1002e54541d793c329b102a6017808b001215c405494210f2202e63c78e7f0bf102a6021802f08d211b422780091dce022c49380a90c46167c1fa80b904f2038c4938335008611a41fa917f0bf611b400480671dce56e442b85e70fda066c02085510a6e081425394010859066e19a819b03fe10b205cc927015902a60458927008600bc236844f00123b9c03385710be217cc6f0852b01f203dc2a8936301523db405c80e3875e3f14511947b28665374707869714a60b0c44d40b98ae2555c10282b90012010ca8a83690fc208fc11b8e350b5102a62e18279098601c400b8ced227a096a017c08b0012019c7738571015200bc42e8b5501721d943c780e30bf6188c8bf861f0532456c1f488530fd21f84a05812d00ce049e7e28d07024e201c405871106e61f5c6e38438824f25f450889c3238606b43ef856b0b2a05fa071c77d001102e6004885d008615c478581270c4645fc30f829916ae456a017c00900ce00bc311917f06ca038c017917f042a17ec05480091dce1e840218493033e02e49c5897d129e28444ea89e518ba0c841d995d70c7a2b84a0c419f81724e2ca98414d80123b9c10140e3805e45fc311800900ce0d94021802f0c3e188c2fd80a9011600240338ee701c6011c596849104d9038e02185c3001215c48ad8337189500be05480090116010c03385710be217cc35787e10fce067c8cc80e3005e54840a6830105f606cc19c402f81c615c404585f30086002403380a90be21abc3f0819f23321fec3f38ee70402215c1fb80fb005e00b484e84df0aa214ac3e884bf03be0a740e782fc81c7010c2b8808b0be6002403380a90be21abc3f0819f0ff603841008ee72156215c3b28d07111e2594071942c833f170c2d383372766053442988570f7a30ca054c08b008600240cf80a910ba0f7c42a88530f1e1f843f686af22fe0e5c24c91ac833f002402180670ff61b9435786b9033e45fa054c2010116002418383670c4645fc0d3823d0f1e02a4020423d80860024045836722fe069c183861f04023b9c1fa833522fe17ec03380410aa212bc14b87d10e2208f40f481a5075912be15c8205085b52f41b994c906d20ebc86c43678402022c2b885f10be603e41b3852f00810d9e021800900ce022c10086af0fce1f843f185710be603dc07c85f1060e3b9c2498575124e215c02083af06ce154426b852b144600cc25f821500320a5ca9987d1034a1c441d6947b17fe185c30a8b0d243610fc23188ff19a200921d6cbff24064f5a183c2010116010c00480670ae2170c1d6861f060e03e41f983f50bf247144298a850f7a12ea183c08b0012010c03382010b860eb48bf81a70c4617ec773830687eb03e41f991c510ad0c1e2e18175008215442628017060e0ccc03880ad01b10c1e12d92f32b1e26bc18389c2875b15c42f885f301f2010419bc55128dd09e60ba85c30859080610083370c3e0114024808b0ae2137c625420381724e2c101426d8b8641a2100c009066e45fc14686230bf6022c06287910086019c77385710b9a0fc4493820110ae09b43f487e10fda0694a05893506e641c45b387d104f20cd49b884b703e252f213cc5c30b5601c413c80170982473c12d4337811600240628791008a010c0338ee70ae217cc35787e10ff6215c1d783f507e24ecc2d385c329420cd419b84af01f50cde5118b2d1f8a013c67488050e361d644e741b7802e07aa069c0171659032e1fa855a8117195c32a80410086032c23680091dce1e4404585fb0c4645fc2f0859f051a07fc08c81b701a621741f393bb00ce3f143e78711100e549a069d0a901a60cd4596819b851a1b640d8819b03d106de1f895b882330fd40db826c811700243c880cb1dfa010c234846d1dce022c42e829307ce019c3ea88510f9e12a43f087ed0ec2419ca46408b81964d3c0708043001211b42278ee70116381408c8151051f1ffc1fa81b72ac90546683888f2716259490d8e0f29ba201471b4119a69e00243c8804308da113c32b86551dce0fc48d680f704160dcc1d6936d042a06940db81b119da390c7e28f650d9e383caa2800b0f8206148eb84f52929022e065934f01c2010c0048efd08da113c77386570b86022c88794f71c2a523401681170fc61f9c0698557036e068c0c681f3299a33b2069c5c31c06036490a80170665022e02185c300121e4432b86551dce0fc48d680f70416))))) (q (q (q (ReplayFast.packedGroup 6 0x6149f89517224e56920dac2b5036a44fa14ecab318c6338a14bc3f1017242c20cfc96913f6357c4ed89e91a6212140468ffd0d9e2e5c7af877b034a07440cf428d93f627e45f989fe84f34f7c2dc411f801209b413c8d070666047c18690d113be50f44c9411f803a00242e28657196e05d408f8e03219109e64e889cf1392323433c8ab084db276c4e58e3d13f109864fd89db13f22f2c4ff425b8abe3ed42dd9415047b2b047fa8a5483a315ac3ee831103a245aa106c9b31582484a0d1ce751f8a4b54a8b93f12892157c7da8c5324a22f9c560936509161c4c3b38a5518821eb4541827d1491022e245848d0abe0c14843915711ee165482b8f36805f00bc24980090c6617340bb81a313fa4fb450a89e30cfa39c47da89d307e2022c1068979001227f412182ad055216544e08fd90ffe05ac3fb8840841b19f40048b128407455ca9c42019df629640ffd1050cd5068e0d1800903be157c3198fb5205e39d43198c53048607fc4f089d106360dd4246848b055650fc79082cf1efe01ec5e241ff8c66314c046855f0cfa2954246848b1ce22a0c14789b283bf276c0d3ca351395068e00486331cea0fc404585cd005e124c0bb8243034627ec4a589e120763ed4629831b03be1fdc35081a7107a19d43ed86c50fea0ad44df82e122ae027425a41df93f6157c4a591a1142e19ac7ec92df25fa3fca0d3c00913f60fc404587f70d4220f45d282a71515068e00485cd0c6600bc2498177034639d41f88fb518a6069c0e7c08d14aa123424581a5150603ec4da41a7834618cc629808d1f6a39d41f886570caa4c5452a848d09162a0c0d886a1107a069a0d8c8671c1a270a0d3c08b0fee4f520d1c0090c6639d41f885cd128a276c3b38a5518f6123441181a5033616ec0468a83033f03ec4dc419b8ece208c18d87dd03360e2476f82ce83371d9c0cd87ad0f5637a413e8547184d066e38b87190f9105de1218043024e05465c189d2824f39d47e2812713f6252c4f08a0d13a22f4481d831b06ea0aac0a6cbfd059d049e73a8fc501a6049c5d889ce824f30d45f2903f12ae157c8178c53216a0f4c77d8a4b119202740d78a54808739d47e2824307e204644fe894d27da28544f18a0f28fa40ec72b85bb15820c6c4ab91eb11a602345da8043132e340c4d691e322ae270208cce75023227ec4a58a0d2076157c7da8c532316123472b848b176a4fbc04d8a50823339d406980cb1f6a314c52a848d0916023454181a5137a03ee3ff8cee819730d43898be712ae2f9419d855f205e3ed462980c12076292c5da809b11322dd47a381fb0ed6032a069c94513b627e43898c6d17ca1d9c44b4043832a47cc2be938c805f0024319802f298a2e0c96a93f106360dd4155944900860b3c63c8579092d010e33e8fa2805f195c32a863300120fc4017884712e6512c02182b51f720c02065c6f5161e3822017c633001200bc3ff8043a8965054154855f157a4fc2017c3f110a2219c05c808b008600ba05cca610bc22a3a045c7f30bd62a62021c65507e221444338e230012195c3f187f10d0a46b440c847526f217b454c402f90ce00bc15c87f5102a3ea2017c8671c460fc400486330bda0ae43fa88110fee00bc285844f27e2545ca248be518c627c2017d2410e7e20b2004c04322fe002401787890c46119a027ca591e11010e2b8802f147e010c02780090f1210740204043801200bc02280430c465072021c043011611b42278009009e00bc3c48bf500ce031467880450092582405c87e30fc2165c0a6950b109e215c01687110f86099c6ac85230346005c29f40b988da113c02280d312ca48ac7b9408b805e33c40228571009e17cc9d980090f122fd406280491dce02e42d687e12a16215c38883af1095013e0048067005e195432b804f01160102054c2990f9d022e004885d008658243c4857105260f9c59281190faa1f84311920b226612a42d4404f805e0024a6a804f22fe177c255404f80123b9c04583a7008618cc033802f2c121e240548119009e021c65e87e30fc2214412e82630faa1c3c29c85ed01f5013e004802f0086019c0548b391dce022c065846d0cae0cd47b9871112ca19dc0278d0b052206c425681ee82333514019828d0f9d02a6004802f0f12195c32a80a92a1503ee6ba812a8153002401780a90fc61e24093884501161c440048ee70cae19543c4820d2712046407d414d9a8a5462093c7c504b21c22054c6570086002401780d302ee3b9c04580a9108a019c3c48571029a1a1c6278126829b002401786572839034e65e941c819700bc23b86570caa010406580091dce022c3198067005e1e242b880b91672034c1d7825d29421f3c388857681a71e2442887e11efa034c2d640cb8cae195402080090cae00bc065941c81a701c419f40cb8cae00bc05c817700121e24054883d108a3b9c045806701a61f8c3f380a70196049e19a83a710d601c409585ed0e1e544c1308711096203ee7ae94d081a700bc05c808b0c66002403385711efa16b40388c4f067d02e600480430ae2170c2d285a70fc6021c6a295292b1902a63e28f728117195464c802f8116010c00480671dce15c4017846d08d202a442e8b550172034c2f885f90bf6188c8bf829901f604b49258f0b0eca049a069c85d284237842a88b570f9a0a643b040b98012) (ReplayFast.packedGroup 6 0x90c024882f1bc627a436584ad04ca1a1419989a518ca4f9c02683d704790cce3fb8332895b1fdc1f88cf1009200245fa885718ca1fa4199c6d726d2366a0cdc9fb13fa1d9c4a2896913f21c4c81f8897243506160048243030a276c1f380df24120cca0c2c19b0012090c0178405030a27f41b38bf50f2a077a0c2c02f00ee00243c8885904a206120cdc009048600bc67883f10952066c19989da8337002401783f1095227f467889fb0ece3ff42e6848d07e212a44fe894512d229540d284ab13721ffc15a8301011a066c2dd44ab891612340e88a830b7512a63c8885910a9129e88184a8869b18f4320855f062240bc8819603111628b468188b301de129c1578f43042f0ddc207821706991156011860f08a912a6b01902114b20ddc20744a793a6273c72b834114b2414424cc7290d2900ae13f802a805f195c32a802f008108062af8c790afe3fdc47a8c1718a63ed47ca841d1cc90286155925106360dd4790910d059e314c7da807b091a2f1405083b3114e45bc100441d813a1234245809f146648e43b991c2847b0dcc75540b9800e2f12017c6330172107405c802f047a037c3198477880a090c1fa83078c22157c6968c171f6a314c817866b0cda144418343f592fa270c149c3f51f6902e60178cf1001208f406f82430c6617344b4894513fe272c05c89fd1a5a3f9c4568293091a340c23a8fb1027a4e0a149c945099216e205cc009005e08f406f89ff07ce1e54319885d0526019c05c42919a5a3f547f38291091a340c04f8475899216ea217c6110abe34b47ea8c1a852316fc697809f0d663fcc7c640df90b6037c729423d801218cc0178cf1047a0a442e6842d083a00240178cf10cae276c4ff89cb18224b6a216c6e308ce10bc3d0824308ea3ed4005848d091639d42164475927e25744ea95051f6a123424291b91fb219ac43d88f52789119e4ed89ff139626e41bd93fd06220abc98d8fc3069e0d447bb88d68523090c4338b3906ce3ed4005848d09160a44217c9c71ec22792148ce75052210b67bf83ad938656dc56f429193a62754a82925123723f6433588f51fe60a447e9436793fa0d944e5423d805e0d9c38f823c86cf0d9c1d68633083b314c046828e875b18cc73a8243212a0eb44da83f5a472314a1d6d095001600243198243005e33c473a83ab875612342458f7f18a6341c5118375221a0b3c7918f9517890eae9ef89b30b7248e42dd4367805e00241b389fc874f171c00c898286cf0024319824319e2272c4ed836712d20c6c1ba82ab059e3c8c7ca859486cf25a43198ffd0b721dc43ec8e2b0d9d0d964ed894512d226e49fe8311055e0b8c04e809f0b2a3ff42dc87710ad23dfa11ec79510b2170205cc7cf0faa1c4429c823c805f002401783e7048618cc05c92090f222174149806712121f3c3ea87110a720d9c1b24397886a10ec924823f02420eaa1b3c55f080a314c8178fb5047a157c4e1848d0cd619c4622809f0c2610621b2c9ff047b202433883731d8d02e6004802f07ce090c3198333017208f450a8c491436157c19fcabd066f305c12fc2c1101508f620282131296468460b8c531f6a19b4058848d02623a12109cc531f6a39d407d867d0abe4a947d340fb811a157c952867d14aa084c0d280fa842708f44e140b98c66090c017800906662d8c7e28c53011a02e4109825f066b28ac4e9425f805e18cc121833318a602341098e751f6a157c12f9239137d097e017808d042602e45b18fc50669084e05c8b6310b60f9c32b8655042644bcaa5897304be1f9c17b8b5f1e5e10bc8e8907108710cd6738848b041902e642d83e7073602e454a882904ca53c2199c405001217344b489fb1abe27f43b38ffd091a122c1868b6313fe1c546968b7b1b3e1bbc96186150442309a186c76713f21c4c61a8be50f5a295465a821f037a23f41404307826202c420c42918c2249447ec8d03071a2ed20cfcd2d25b61c8c3908bb509921f7c2dc82b3033d00be004802f052218cc0da82ed8abe0bb44e88f61142d0bb633e8fa7023f1844a44402f80120a4401780670f22090c3198859030a157c109811f12ea27844df8c53013a47e2109c7ff2079047e0048633005e1e44033829110b206142af811f09261e8473a867d060a0bb410943059ce2271a109cfb5091a157c817824324a219f47388213139d06163d0894513f6357c4ed89cb05561f7c0c289f905db3b143a587f70a723b5c412418585560c6c1ba82cf10de255c5358edd11b6061214ece75224e277c9e993092372202c7ec88f5071a4fa214bc96913f6357c4ff912713f10a460048633005e1e8414b81b50abe047c24982431f6a314c8178e75052218448dc866b0cda23d4288854b0262291a148c02f052e002431981b51f6a39d4629808d0486279414782031385084e5f38957004a29644888a2d0a964aa20dac969128a27ec6af89db13fe0e2c40487230e4234b45da84c90fbe16e4156819f891629420c2c1671711047e00482430c6606140cf811f1fbe1844109411f830a00bc03387910caa216468b829104ba47b43f487ff1b92047a0cfc96913f6357c4ed89cb13d212147944185805e06143428009052e18cc1f8819f00ce0fc4319855f29321844918880b28da0dcc39f4185801200bc14b8fc50c660fc40cf87910b9a0a7415a81b51c86)) (q (ReplayFast.packedGroup 6 0xa762af8cf11f8a2b041f8802f0f22215c3f680c5048600242e684a7053a4c243088ba30c82202c403838d0e424fa2253c55f158255b4017879117ea090c4be89c31422098c516826597ce255c81d8a58836344045da8229044a1a5207dc009005e010c67883f1069a06c4344824304ca03ec8d08a17142a201c40583070e561cb4880841d8c820cfe31e93ee81f7157c07d8a1b02d60cfa07dc55f0cfa2b043b38de318f6208c07d426580860024678834d005e0fc40d8868904861014433885310aa1fb43b2826506d20dcca4388230abe19f459a8ac10d9203ec50d816b101503ee2af902f2072082c07d85ba8363090c7e281b1080a107450b8a15223a283220ec41d14362e8c507441d8ece295495281a7142106c61f8804510ce214c42a87ed0ffe1d9413280ad06d20dcc0d889e513c64a944f041b187e2090c0228049083a129c0d892a51381129e411855f158240bc1888263206622543588abc883b468450b8a15228a28321a6c043005e0fc467880090b9a27fc0bb8685030a1e4403380c517ea215c4ed82dd8fc2098214bcaa5034200ca130c2611371099e2ca85bd05ba1b3a131c641223d09861c58a37209e481a0c2c9fb12d227f438a876716f62f7c6f487ad0f56208c30a86170442143c6134177852e1fb4429826110ba25aa06fd08d12861ed2021c02f030a157c0bb8043069a037c5b1826313c219f418240df869a00bc0bb8043083a278c4e980df04cd10760c2855f069a00bc0bb902f0086090c20e879501be2fd44e389df0cee2b0425342038c8219dc2af85b7013a1b3c1018a32894f26d415789610abe288c87b8a2d26ba455220ecfc5005e157c1828cad2a750d360178177008606142af824319e20fc41a689611282278c4f083330cfa1d9c6f18689158231ec41181cf0757082c629434d87e2216c1cd88530fda21b2199cfc50abe40bc560820d12ea28344f084b1195a16ec2dc841d137d08362af902f0ece378c52a88232072069c4ef820b0b7632b48eb8357137a0b7c8b541a7a07230d43898be70f5a06f410f903b14ad05de3c88067034d010e021817704c60834147c9d304cf00245c14263808a01243ca8bce841b06140218177005e01dc202820d2886098c0c78bd084c70614024802f204e113c6f08c3b0bf617c43f787eb0fe635fc42b826704c60632106c1850abe40bc344824312ba53144e884930cfa1d9c5608823041616ec046828f041905de0c280430abe090c01785cd205e05dc3ca8bf5066625e44e989c106220abc68882a5095616e2199c24300120614021802f02ee1e545fa81a2854b18f41d88f7f00020d3212dc55f139e26cc33b8e570bba463411ec6b10b2a080e22c8d7683d7129c51641a3834607ac0288959176625720f5c63d0c8210145118d070abe40bc2ee8e831786414479c41a38abe40bc2028e75075616e20bbc009008605440048185080a17340d18a0d17f2157c7e28ac1205e090c25881768347061400480430b9a10143b390391bc6157c7e28ac1205e090c0bb8641145a07ac87b89ce8087010c01784050346099434286a110761d940c28cf10676157c12180490b9a40bc1018823047a25e450a86410c7a19f45718b352076222c36489f1116616dc19980f1217e163c4d6423d8abe40bc1f88cf10676090c0228049105e40e412d86410c7a40ec01e88f3047a0b5c15a804d07ae0dcca8f95dc847b08f41c38f3884b740e4411855f205e1a24121867d166a2b04105c64110f628b447f90571876198ca0d8efa840706142af804307e200bc20281a30d4220ec3b287f719e2090c2dd85b91cea0234105820315c6096c25589c08407080c4df425b830a157c67883f10b7616e473a9251005e010c20281a30eca0124350883b0d0a40bc04687f70416288c121867d15c6096c2558333133a3104844871925ba3f647f9420b808a0124aa5884083471a843fb83f10092215c3f487eb0fda21b440d8819073a082caab86bd02f652bc0ce82a4808706141f88cf1080a157c0048243008a01242e68fc5205e068c3b2897300862b04364847b096212a43ff82b506920c04053951f0192031c36e938126ca268c94c44b18abe25d450a8a0d0c8243dc51644a9880a288c7e2855f205e208c52286c91582190425889791382283c44a86b1095112c6320855f205e40e45168895096243dc4de44b1a07216dc411855f205e1ac487b808a8347157c8178cf11f8a0fc42028243005e00242e68bf510aa215c3f6886d06e6206ca1c8a2301c240cc0218ac10c8208f40d189c1141e0aa4254d03b1ed108f682689be8347090c63d85b7217e1652021c2430346124c02141858012090c0c289db07ce037c9048b6313f60c344fe4185805e08f403b81850f22069e42c84a92242213c12e87e10f9e4f441fd4185847a00bc03b8185034e00244e587951e9e2fd40c78ea71371069e00481a713f90c3e4118f7e83d731ec2d88b230fbd0616004823d139600bc03b8405030a18f44b48243128a190444a8881009227e40cd879517ea26e473993fd0622247c1878f7f055e34446b980111806069424889e9002e12b4257825d04c607ac0c0870e895f215442b87e90fd63e82256cba9268108f61218009128a25a40c2863d0c8200f4479802f19e20fc46af84a90336002467889fb07e212a44fe87670676) (q (ReplayFast.packedGroup 6 0x40ec2af894b1f8a28348c58e5716322932053c03b00861ffc1f787a1005e249c0dc876520721e6c28685290a660ad419d85cd14aa06941a4830106060234053808b01a719f4ab680cb104640e481d83330e2e29345da88ad01e1029e00487a12892034c13380a681a7034c4fc83658e260702133c0c70192130c35384bc84cb198c96e419b8dae066a045c2b507de1ffc320815f18a6023409e830108220dcc5ed403b90060024021802f0076022c4fd894b12ea27844df8a150f8e157c03382a9207608f413289d104ce34448b28a0d035a3b42132c00913f6221c7e28ba4811700ec132808b067f19f49d142679e3e21646e487e90fde46f4a41884e84cb00ec021802f04ca270442c9117162a49bc3f08f3d15124992132ca23005e00ec04580fb047a157c1318f5504ce278c4b08887145a09944ef4267847a157c131826715c6208c19f8859222e2c5493787e1237a0ebcb0182a922d50cfe19d85cd12f228b45418a33115e03c681d80f1217d099e3b2826710b2445c4278b150fc249ba133c55f04c619f44bc8ebd0562099a045c02f001225146af89db13fa26e418882a90116272c1d88afb123e39c48b795ed035a0a0c26488da8117216488b8b1524de1f848de8a89276900ee004803b13f626fc3e3808b047b123423b408b801227ec4f085cd0116208c11e81ad0772321a11ec55f04c625d44a58a2d112a23445f0823d231a0a4c344833e811700244fd855f04c625d44a58773011628b211ec55f12ea252c7e28a0d0fbe463472b823c8117157c15490f7174a0cfc149403b8012022c01d80fb0592510c4d942c98ece40e42af867d1582208c52a8de304c606b45418a2d18a643dc105403b92d225144e589db13721d9c187803b0c7a0d92065c27d0e321eb2045c08b0d12032c2af80fb085e25844da8de30ece19f44118a55158206b454183aa83370b243fb88570a5e066c53084a527a9066e3fb85f50d0a066a217ca23005e022c06580fb0fee1a2419d8043105e14fc2868767085e440c81c850d104612a419987170e3214de8108a4d0cd2298a254d1030a1a157c01b864102be314c74d8415013609f482c442f8abe12a41e9842e895340e46f1882314aa094c1058c53027a23c2217d0390abe098c1dc8a2d06661c5c73d4333a0721eb43d5910520410b263f587e90fee1b5c9b485f30337343c07b8adc823319f491e40cb8d421fdc51187a1001226e43b38c7b10464f9c1549449091a2bd44d283af0dae1a1468782b915ba206407b836a811700243d0802f0336022c19989b50a6e277a045c009144603ec2e68043005e14fc28680cb075e1d9c81c8119137a475c6f18c7b104629541dc8a83011504663d087130f5a09dc25481188197580c06589bd23ae0b22065d603085e00dc32080ca8a7f1e843cd804101f20fcc42b87eb285e18942f9419b8f42276c4dc89f9033614de3b38523835a470a28fc64118a604c433844df8e3209ec3d644d79a06294404e91fe88ef18f47da4455855e3a2a217cc3522da2f9cb01855f22060a3c52c876d069628b2147c71318fe47243d640fb8016001c8d940df92d227fc4e589fb13b626e41bd82af06224c6c40487210e460d4444982e2818b272c63889d480f30ea45d484ad0bb212ea021c009008600bc2e680fb01be01e43c880c517ea047c147442d95be278463b89b4851f157c121897d129e27544e189e5055e0c441d882e304c6440c04e85951f6a18f4681888b08aa22cc5da82179f62085a03cc5cd001200bc02180fb01be01e403b828f0f2a1a0c5fa8a650fc248c42af86890486286c4be894f1386098c1fa863d145a0cfc3da441da3661b1c172433f8c7a19fc5f0809d237646cc360820a851f0024017804301f601dc03c85cd01be1a241218049085a1d945828213051e0cfc3ff885310ce1014952956f13a23f941838e5b1faa107219fc55f254a55bc8d089d1137e3f941318e5b15be3f5419f842e8427285c50d897d129e378c109863d1046082a216cbf514ca1fa43f09231069b285c33e87b486871f8491840df92d225144ff89cb01be1e440628bf513b64ff44dc837b06224984233867d033d037e4a28969048627f40c2879517ea26e47f38e63052218f471c4079805e03ec0048043048620bc2e6834d06861e843c880c517ea037c371842d08ee157c308947500f2271c4da82af21b901e68dc845908c2117c3088c170abe40bc320863d15be428c4ae89b3283221ec44a831100f2242c3588203275d11de4be894f13aa270c4f2863d0c8224bc1874343869a157c01780fb0012010c121902f06861e545fa84c10c22135c50789cf147225c44de918908ee098c31e8d0289af19dc88e8334898330bc50843438abe3f14a0487df09824fcc403816b234254149e9876706862a82260c55f1f8a3e9a1a6c02f01f6002402185cd13fe272c4fc834d0f2203145fa89db211a26e49fe837b085a129e1889260869b002407d89cb008627fc14ed12313f903ee0048043009200bc67883f1069a03ec3c8806710ae1fa43f087eb053a129c25b86b51bc2141431844b78eb61d3407b942e894f0124a1c85f101ee3784a07429d99e23f1401780c50f42157c12180092ada2b0414e89752ade468450b8a0d13c2117c2308fd9214621ec9f7891102ca574a14ec02f018a0a744f28ba313bd) (ReplayFast.packedGroup 6 0x17e20d1c03b005e1624128808b0012010c42b84af00ee1fa43f08491008204b406391d9034e26d44e089b3137a2fe44db807903460eccaad41a78012022c01d802f04a2162442b87e1095e010c020812d0fd201dc24880c723b20ea45d481a713c6277c5fc89d9097e01e40068a231a95069e2e68009011600ec017858904a212bc03b88570fd21f842488043008204b406391d901f61b8c18881a7039f06d41d89602836b0c4411e818515f60c3c0d686c7054a3ed20d3c251095e124403b85890012274c4e78bf9139201e46468354830b0ec41dc8a2d112a234412d40c7898e25a44ed89cb13720c441d882af15f635cc17181ad013a0d9c2ca863d0b662bd433f844d089e3a94062c9f900f2114c4f4408b954e00ea033c0430081013e33b8c668077013c004803b005e173403387ff07ca2d5442b885d0eca06e4063808b0abe0614004802f16aa217406285cd018e069c0da91a1289d06d69528b82834f1a242e68009005e2d5442e80c707ca1ffc42b8765142e514c10982b7034a43ac5b689ae830b3f14aca81a50fbe0a9c8ce82f88117013c033802f16aa21741f287ff10ae06e401d808b005e215c0d287650012514c95e8bda81170ad41f287ff233a0d22033c0670076013c00485cd011606141a6833f1ec227420cfc17b12f506160178077001227fc4fd8d5f139606144fc800913720abc42e8d67070237dc66687110fbe2694943880b156e15742fd818f0be2508435c4185801244a44e5408b818e0d340c281a70699019e2e68009005e00ec027819f07be022c0da818500ce217442988550fd21f843f5878f03a6073c25b86b483a700246f085f90be203dc5c941cf8c22157c7e28c1704be1f7a0c2c185142906d6004803b009e1734017819f0116069e308855f182e4a9430d9137100e03ec7e4807b137e0aa439587df23622222045c3df008600bc4a78a170116286c42e885310aa1fac3c7804101f2328a0cfc3df1abe26e405580c7134a2174648885483370c2c4e041858c22157c2c092a5100e03ec7e489c10552298c04187210e462e945ae888882ef22245da887109ae0274837416b94a221c45da88b103ee0df408cc0ef06a5037e16782d106fa4582064d03b14c630ec52888b51d4244142a48e64809f00ec02780c905d9013e01d80c9001225a44a289ff13f6276c4e58d5f15be185430b831b06f620240cf8723009e4982064c0c90ffe002401d8043005e249c1f782b510a6219c3c7804101f2341408c40c9801200ec2e680c9069a037c2af816b234210b44e8416b81be0d3433e915d136a30944e340df93964ff406f411981f20fcc1b540c9801200ec9d38009007603240b58177030a04644f04185a2ba046450b417780ce002401789db137205dc00489db13fe00bc0c2878f0336215c34282dc833700240c2850d13f6276c4ff89b91eaa0c444a28969075e4c6c0cd86ad0369066e40588071fb20e3464741858012276c4ff8043005e4ed402080f90d0a36541304177801227fc4fd85cd13f205dc1468b95276a044c0c2416b93fa278c50d816b17010616286800913f627fc4a289690b9a27e4146871b172a19e4704838d0c2a29640128bb5121613248528263153e412c37b40c9801200ec3d085cd018e03ec04589e1142e00246f740c7830a27fa045d2a50592270a01dc009005e00ec42d8b63195a022c06380c916ca1f84427885307d21bca064cfc50669031e0048043005e00ec6568b631f8a216c3d0857b0116010428684052ada031c4fd8975137e283406483af03361f843f58b5f07f61c442fd81c1096208020cdccad137e022c4e882af12ea216c427876510460546185916a8193214c42a87eb04d1031e7e2956d0f421d9c52a80c705924dac4de81c1034d031e4dc8f550619022e42d83df0736214c35587e10fda419c5308b1e807700ec017808b018e0322093c7ff024e278a064c7ff142a46f45448402818f00ec0458009005e1ffc0cd8a8902a2022c01d87ff005e066c54489270eca14cc29482b507de1ffc0048b3515c627c40d2834906020234243832f018e032426184bd0d4e1b720cdc02f00861ffc0cd90652379049e8de8a8920c9034e8848cfe811700bc045803b0012010c2e681cf0a1a077c2af80fb01a627844b089c70cfa1d9c6f188230fbe0acc438800314a2241447f920d17a6415c0fb938f249e183c5da40d3801200ec04582d7005e010c03b81cf0a1a077c06989d112ea03ec5e8831b06ea028481d8f23031e049c813844f0966183c3329242824f1e847e28f830961034e2e680090a1a29540d287671046032c81c80fb0abe1ffc18d84972076049c3fb82b701a60ebc0e983330e2e14da0e9c7a10c823f6428f8c5304ca023404a81d305fa0cbc4c440d38abe125c52a81a50ece14342e6820d06020234069420d8c82314c0469564824f1d9c06589cf0e260a3c0e08641024d077e004808b03bd073e3d0819b8ffe1e6c078c40310ad029e21f858281170024021803b07de1e8401789270f3614343b290391046022c4ed894113c24b546f18c7b039e314c05386890336082c87589a0814f08341b289de8117002401d80430ffe1e8401789270eca208c81c879b0a1a14a429782b5014e27ec4a5831b2076022c199871101e21fdc54593910bca20b49bc924109c211ac96889ee81e3)))) (q (q (ReplayFast.packedGroup 6 0x3243088f610082037c5c7898881bf0cb405192fa819327540208a1b0abe0f4c155812d129e25f434186890192183c15b8d1b1332531c1908081221a29e422780df06fa063c35f8f2c8193208c4a786891876153c5318e5b1a3639943f387be818f25a44ff89cb008227f47f38823128a0e0415b8d1b131e0c848368a50818b00bc01d80c700f3010c03c94bf001200ec0458067014201e407d802f008603143088bab01ea1a0c03b840513a603243b2834310ad0326308893f0d12208c064411f9faa451c8c440fb805e010c03b8009018a1a244e18041119e03d408f87e1061603ec3b2888502a103ee11e89d513860abc4be882301f645aa0a8c9d513860abc20e808d012e26640b7919502ad047e017823d13aa270c157897d0d12215c3b2882302a203ee50d8823047a270c4ea894f12fa0f0c664820b07e903164b4894513fe272c4dc8041025a0fa407a89fd1fce03143b89484818b0abc41184c909ae29440d683c3013a0ba203cc03b0012019c04586e30b9a01e408f89e513aa270c18580c48143019c045803b0012010c01780a10ffe03ec1f280f510ae1d940c2807701e23d840208a1102fe310c8e1847b034a339415b8d1b074d06164ff89cb053a27e207dc02f00760284063c7ff00ce100c42b916910a502860048067011600ec37180430b9a0284a5f800900ce00bc01d85cd00861b8c04580a101ea031c07d823d01e2061402086112372202c7f2812d1f92201c1c184f314b228b40d18a0f137a393c157935d035a208c91282e8834719dc6418a2a830b00240458067098105b615790130e52381c55741278ee6148a078c0f113a903d642e8b9e81e3273c88e89d2818f1014021800912d225144ff89cb137201044fc82af025a19dc3ef8fe5018e1b3c36585b50b621d941748f0b0786217414889fc818f15ac2b481ad146613242ca863d212622d436481690a2a19c2050c0790abe02844da89df0e02271a050c0790142031418883ac818b157c1d680fb047a098c15783b11a22580c88182e3035a28b404e88af042e3d32050d15d13a901e64ff8467139626e44ed93fd06f6129a033c03b00ce01e4341874101c901e6017803b0116019c3c9858909b612bc49e800900ee01e400480fb005e010c3c9858909b612bc49e850d04a2157c05080c512c2049c4ef90f72076031c3f78bea818f136c3c9850d070a039453087112752070412680e1145a026c85f40c5805e1e4c2c482510dc617340628979141e156433b831b055640ec0a68bc2818b14343c984db095e0ebc18d82ab20763c8caf6916f2c0609dc79c40a18abe03ec4ae89d3139e395c8c5903b176a1774156905914a21dcc411407993b6272c1d7826d014201e418d82ab06ea57b40c7832f059e104413781e903e201c40ac82f1002e1714874407993b63d2c4c74067807600bc0458009008601e403b80c500ce1fdc34187411ab61ad42358b471086002465687f70d0601dc7a7818f01421d046ad86b508d605ec22787ff187617ec7eb8bfb1266010407a81210fe6055c17c819d267502864e58bc313b5019e03c8403007600bc0218079018e03ec04580c500ee1244033816d139e1a1c4b88251141e32b44ef82b7025a08f43b288230ffe0b5c07884d90e0a1bec0c287e50bc617bc416837306360aac81d8bc30142411c199905101460c5c0ab8159266d061665689df0ffe214c1288c4f102620542f982ab06ea2f0c0a580f5208e063c17d8033065e0a8a078c0f10bf2172c2fa416d856e1d9465687ff04a2002465591c3034a0c0404680a30d0e171c536816d17521c141d4818d0976063c5e189d882db0ffc2e592e481e303d488d8a410e19031e004802f008601e404580c50eca01dc65687ff008227e44ed83f7238619dc93f81a50d9211ec15b830105f2023405183030b8e263c93e8982818b00bc3ff80f080f300ec017825101160024021807700f22d8c3fb86830e823d3c35a8d071446063c0be844f09221c34020812d018e30ec2fd8e8d1fad01e601d802f0086075401d802f04a201e402180090116031407d87650dc617340b689b5136649944de823d238619dc0c283b3048e57b20c2c55f137a395c09689c112b203ec51688951a062b240d881af064a09fc62084170e52059452c416d8abe098c0b682af030a25844f189df047a208c8e181ad150619dc72b8a2d1cd6404a0c2c16d0abe098c18881ce82db157c131895d138e273c11e88232386061451982b120810316004876512d225144e589b9008227e433b86c9091a0c3c4ed83e902d901e6045803b005e068c0628077092201e434191d880f3022c01780770abe00ec2c4804307f242ac0d3812d075e094400480fb036a26d44ac89c1136626f411e8bf91cae26dc03c84ad144a267400681eb04fe06a40e341b5801200ec0178251011601dc2c4804307f242ac0d383af036a278c4ef89c717f20abc4ec940700f226820dac5cd0012022c01d802f0b12094402183f9215603ec03b81a7025a0ebc37183112206580c0da855f13a6273c11e8bf91cae40844e48079095a267c00681ab038d0316017803b03461624021808b07f242ac0d384c7025a0ebc128800912d225144ed89cb13720c441578077092234441718d73035a02741b385950c7a16cc1878a830d86113422780c50fee293a0d3d2810dfe) (ReplayFast.packedGroup 6 0x24139899f1c820a7c2f289af136224ec2f4861f276226922f4ce431c820024139899f07b24b5c07b829f0bf626c4181863f00660a6485784328b3b1424838859c8bcb217ca13429f860639047218321130a0a7c00489b10c7e3ad214fc9a70bca18d42f587ed056a267c13985e9053e26ba2f4c5e510b632b44288535041605bc2f445eb934e18d42f2829f135e17bc139899f073617aa2f7c85b0ffe32b468d85ed8bba21422f5c9072132096214fc6010cda202c5d5815906e6267c12cc2b508660964116836884b30ad414f825906d117a621d843704de179411b829f22224a842f489b10ffe21422f4c5e5135a477c4cf82b507360be44d794570ede4b0c4d545e587ca0f644d891df133d178e484878f042e4bea1bcc3b3076a0ddc1bc431d8cda1d7433542039052080c413415d82aa082a05dc31d017a02ec0ae8e188bc321442efc1b90bbb14d4105425d886e10f412e829e8bb32a4c282841e8bab0cbc97c45cb8fee3f42299c08106421ca42e5858316fa1f7429945cb81020c8434881cf05aa044c85945c18ee257e43d545b597c2115c52c41b78db206da2d7c7ef0b4f1c24297870c8b470cac58543eb87d6458a2d0c5fd1415143e7ec866b01da143c476459f8dfa43122cec36b20ce0474019459b85524f8a2cbc21128bd164e3c283c9106916463f287ef0b1311b4426457b93361da44ca45778c7227d22adca130c72280a2acc3dd0081153e0ec843c8a7f201c50f44f789ee1c1a29bca37143d14ce0898fcc8a531f8499e45238b4e1f942d7451f886e10ec448919a836f06dc5514515845a0a7a26bc9e700122772053cbe11eb6029a260c6e90ba512f64198257106d12de1988ae889671b5c7d744b18d061d0483086b50a0a2d1a257c7a5082d12b64ee9019134d12a68e589fc894f16942d485070f31129671d9380890f35844fc44778e42201a233c2d1059a043c114912c885f23d42bf442d96361e0c28e86d0883f1fdc3a0841d8d063fb21c2c77307090ffe0d583130d961f6c17282e1027a19fc3688cc9012e02742ca8a51205a401a1fdc67d1d290fe62b08abc87eb02748d743ad948220b21d5cdbf1e76106433643a98c023b621d3c5fd182d0d963238567172e1214662864b06c90e363a58c14870b19ac33692e7145a151c45788d11cda134c2ea4383805a0824883437b90be372a1b3c5691d110d9604e8a830da21dcc51843559402184450f434da4ba275415789c280ff01fc2c04343899a1dec377433f801226ec4ee8a07140a0cd63c4890884a325b4004898080c715848bd88070afe08a408784f3176a009447f8925067e018c160833504a21f7a031c00100c64bba19fc5610afe114419aca6314a10c5e31f8635138a00244dd430f99ba2712186c1f9069d0bce50f863914110bb64f282ed13850bc67178a1e85db287c9d68b4085d33d24004829c85bb3ac434f95068593387c50f42a59406282438d8a04854727cc22f8a10853b157c6ae4291a482571a147c2b926b509b64e48c7913a509a6393932a84cf32544e2426588fe120c51842618c06058a12fca0f12f225347ed8a0684b7367450485fd13fd094686086810e65085e0a9820a84271fdc0198add1a9908362fe8b4a833f0cc400b819f03dd082e32d80090cc1080e284862c83ef05c45174035801200d20eac55f03aa16020f5cca9140d07a62fe81df8c6a06d20eacd9d0bfa28220e9c44f2749073e19082ad1b2506d661d8c5f0cd6113c74c41b18ac2282a0d3ca4b0b05068e2029488830b159c8a4416d8c4218e44e641519a063c9c9a240fb8cf2319a064c0c900122874ad08a1481930324319800901f6386c4e240fbab9600244a880fa829b020c08582ce81e304cc09882e2819318cc00480c91af603c4319800918c2286433e86c90d9650c400489c5143219f46308873001227144c0895128ce124c800846d104612342e194ab1506266c9938071292202ea078c633001256640788633172200244a889c501f728641648a0081e318cc00495992b9615d43198009138a3184509898112a23ff4246848b27f2470c65a8a8308ea23da072ca01188e284a06fc7f92085032650f8c39142d031e18d89e4818b23640fd40a1aa922622045c7210e46222203cc7ff07de214a03bc72b225501d62af830b230e40ec72b823d04c6296a033c16f2159010e4ff89fd190627e201dc44f0b0900be922857e8013022c01d86e3001200bc2e6806700861e4c03c91a9109e01d41f2886705e62fac3f780e50e2201dc5d0910a80ef27fc4be894f13ca275450886770abe0c6c155837517860f4c0a64075805e00ec0458067008601d43c98079109e21748d48423083e01dc1d784db008e002405080c50d061c3c0be818303d2390462b86bb089e46e46b940c58076022c0338043005e01d43c980792352213c20f842310ba02840628f6101e1031600489cb137227e44fe82af0cee320c3ef85fb0aba28fa050c02f00ee1e4c03c91a9075e136c28686e3001217344ff89d513860abca0389af01422844341870f02fa060c0f440a18abe270c50d826313aa0abc4a7897d1cae049c1fa887b145a242c10191b305d2122c363816c80f31fac5f540758f2624f48d488550fd21fac03a886680870024033808b0076010c01780a100f21ffc06283e501ea215c3b280c700ee)) (q (ReplayFast.packedGroup 6 0x1c4437381d510ce279434f832718ba17fc17986471952311404a89c320421ffc63987ac83ab1d0401f86e70e7203644cc8a090ace286c4be871105e6317c6548c45012a02444e181d5135e165413a8ed283ab0f9453340d98e821ce450d803f1412428437381d5069a05c4100856712fa317c3238ca92932122c0468a8301b108064be894f13fe096c10040d992fa253c04385c308da038c90a80d90a4626bc00683030bf60ffc0e387a70cd50d360ea82d70e8200fc37387391412159c50d897d129e428408087110dc62794188916718be191c654949904c6122c2558f7f069a0e1404385c308da148c838811d0b2d0e165048c5f0916191c2b3897d129e27fc12d8385066507563a0803f0dce1ce40578a090ace286c34489c30dfa27941fb89ff04b615fc63c88f51fee11940ea8ca91f2a3f647cf88f687ef1ce43a086fd10ce1c4401f86e705e634643ff89e51412159c34184bb0eca21441d783ef07ee2754105852d0e1e07cc1ba8eac8977286ca8d87ab1ffa14e4a4c847b0b8611b436b84ba8dfb1d0439c803f0df9196e196865a8dfb0cb450482f30df732a43ff83e5011a4bea379c01714511ba6325809f18a51b9e31a8a088dcb1b9450542f385e6476a372ca070f2e27aa368ca070d9b35ac50546bb90664074a2c46ab93ba15844ed469f93ca059c4cc45e5a7d616ec5cb80971319147e31c89a685db18e44c841178c222e2a01fc0090e821ce401f874521421d0c388811705da0404388851f2c2a287c4a789d513fe332c81b8d290f562664155910d06fa3fca28fc7110a3e17944eb8355192d179628f88610e223d7456783af0bca0cc45d094b28bcb1c441cb826f2179147e4308711143e332c9fb87ad0e7a20d41378331075e0e5a08bc00910c245fc176851f00124fdc50f8b9127b618cc1d79469022e538228fc0091bee275c3b787ab1066198c403411796e60cac08b851e85db50ac50d403f807e4284388880901ee145201fc74105da42843a1868301ee00fc28ac3730b2d00fe07b8ac50b2e0844964815524921c3c4f2852d2bb600fc87695d913850bb685080f700121d0c3a08711158a165c1b99249025217d426d95db10120bb2284c55f15d912e61b9873484731f742c0422d854e0aac15489d313820e6c1ec8907222a038411c885b143a12e42fd8509045a10cc0ac93ab0cd914262fd8a611a4a281c4fe863920b512e615382ab13a60aa44e084b90472216c50e83d9222a0e6c4168d870e2207cc965946a89730f641cd87e117b60be211cc3d9222a0e6c89284350a2a08e43f0891c84730e6c58f88270247142421b8435024608e401941eb8c6a1aac9d541b58d5a170c9f689fd0926101405781b51382098c0f58009140e18d42fe90e118be305c33691050a22152c0848169117a244212fc3cd1b7220e20f5d3ab036a270435685c313fa3ed49f682630616124c20280af047a122c9d58a1d12f2253415483d322d60f346818419121a3a6c94e41b58d5a170c4fe81eb011a1a7c9f6832d036a097c50e93ab1f6a308450a84b913a60e6c58589070fc235f46d1815902e219b42fd83ac89733adc738425f865a0b5c04693ed13fa101405780090ffe32b45038b0b0c6617f44e985e50cd906d619686ad0b8627f40f5808d0d3e06d425c825e83d73c4c0f580091439097e4fe82b70d761ffc50e93ab1842097c50a8a411b423c5c67046bb85f60f9435d8a1c8d8f1fa43f892c6897306d4196869f0d5a170c4fe84b90d0a1b1a25cc5c313fa00d425c8a0703d618d42fe808d182e19b403890c2836b0cb434f86ad0b8627f40b886cd036a281c0f584b90bfa02349788c16836b04044d682d70d3e1ab42e189fd015e25e44a686cd063e281c0f586350bfa43840da8c5f1876298c3369105001a14447fb9153026207240e2824717891b360048ce101ee241a363c7f715ba084c35a8031089e30ec2fd93e08d3f1ab42e186c700121a7a363c6ad0b86286c4fe8405143a4eac183c4bd060d1afe18983ff22322fc404f87d90fb6427c1a58db911291aee58595548d63042c089866c8d5b27c49b280af12f2253465d8a07001228749d58b971ebe16fc3ec856b16361b3c8b884bd150604f45e246ab8012281a353cbc7031905d6414862b1e01036e17d80dd01b6051c04381748d3f27f45038a1b0c0225e44a6806303a91a6647b88ff1132340c5288025155218ec2b78db08d2305943384669a47e34943ab92708cc31e4c6b845a18b422802266c4cd2475196e02080a307c64bea32bc567137519562b38a0a8c630aac4cf45e993ba0edc4e640a1936602844e545e38556275a0d8c1b11401149e28c81fb11b2240c01e864f166d13e63699300853f390c7208303053e13e44d38527133e09cc3ff83e51f2626bc2f18cac8bcb2cc42eb452789f2269c7218e41056a0f6431a85670a4e44544d786011016175c1b980e106d9149e1818e411c860f6427c89a703060bdc1a4808d239a26c227cc009136239047218273133e0f6431f84f91b0e26ac0048c21136113e62f280091c8609cc4cf837324920e6c4d785e910121c4429384d909f226ac38d89a90ff61a142f5c0350d69149e3888571001217c42fb8e490cc2149c29a83610a161c2c23789ab0e3626a22f4d183134917960048e411c8609cc4cf829f0bf617944d78baf1c86) (q (ReplayFast.packedGroup 6 0x17ec3de882b0fca34cc2f885f7215203240708d7d065e01bc0468da28f7b00243d0840506e61ed643288288deb1c4c63091c321161bd23d3c3911f8e420a3cdc7e70fe616923bec6ff1a06450c82f421f8f561ecc10f824b14ad135e31a863f09ad1d8600489e68e373b0c042453b8c6e17fc29d866a8d631dcc7c0464b9a56104a298c5670c9602542dd40638c0e018a12ac6cf04aa1b22290c3c1281901767e2853110061ac402e871b0a42200c29882c90f76438c322879a8e373f1438d8a450ec101763d3871b10061d847e282c90e7e1c6c40187611a5a0b2402e8fc52ada1df438d87610e6357bc41b405d941a1c8c4b88fc50a621cfc9ba8c071826308455c8cd504a611fc83a805d1fca470238dc7a710060b242498fc50a6238043d0863f1a5a30a425e8bbb1cea1c6c9ba91a70e6240a433847a79f8a14c440186b180120a94098c6350c02202c11485670b761ac43368fc90fbe175c0988069176a0d14998479f8c1a36f23cdcdbf0e3514c63978721141914ae298852b0be11e663e78dbb0f3d1e56459813a8e371c6c506873127dd1c6e391871b27d11df638d873112ea0cd23b1c65326191d864f7871b13d91d761f0928e8eb318e4658474d829603f23a2c7e91d2113b6335866d09de2f72228c7710f46330c7274445976a09a40cb869a80b3257449f8445139201643a284510fee273c22f87490afe40442c1807b09da1d3422289c900b211443fb89cf032e19dc558474d976a43047cb44ed804613d427685b51e2236da3a4c45f0fb21a5c5bc8195032e3bb443e8bb509ea13bc2c284a301020042228c445139201644ea874910160e44531874512ba24fc2af8c3b260a1144526474980b215d4a82474580b21d144e787f70c3627523a2c0590aea11144e4845f01064f7c2c1473f8f062b2a39ec9cf0cee0bbe1548e9280b3272c3fd89cf0cee11144e487f913aa257449f805906160aa493691871b7e2ed417789d700122734300932d1ade358ca4489d113a61c4439e42efa1c64504177473d8fc21f8c42e878910a2213c383852d119d1bfe3279332888b124c02c82d70dfe275c00489cd0ace111433b953a8dff016416b863f168612f439e89cf0e7e1fe437f89ca8e7f01644ae893f13aa4aec8718d2b1ec628b4b02907913a91cf631f87fb0fee272c18389d4888b159c4ae893f139e1fec3fb89cb13aa181c91e85811876020c222917b100e018c1c8872b276d1cce09e883682bb14b40ae471f8b22405a30cc61913a91c3e65d89c88dff257414989b28dfb18843fc945c8d4714841258d028c3315842fe85811016043c2bf880709e625741148bb5115a175c03080ed025e19b22f7c3e5065610d223ac61929f230ea19ad2bb2b25088e3948387032e42120d1c777077e20d208bcd6f13a5016602c895d127e045c4e587fb139e068c30086150c2e273400489d7044641e452c8bb50c7e2bcc25e833509924b8219ac8ef145a0f440b38b028447045c4e58059034618044e6800913ae18fc30b86150ff6273c4ae893f04460e2c40487312abe296425e88330782229c7cd8a2c8447045c4e58059034618044e6800913ae18fc30b86150ff6273c4ae893f20f220dc25e8bb51f1e04f423a41a3822e272c3fd89cf00b226cc4ae893f03462624111833513ad0cfe8d38168866b2e0495d8dbf20f2438c7c782f98c8a469c33642238ff6273c3f387e11702320c4e389d31a360cb41f2890925820be20d1c11713961fec4e78059136625745ca88070346274460e872f138e202c111833f066a275a19fcad50c72069c25e86a28447016408b89cb100e1fec4e78b950e4a068c4ae90790e5e36fc52c893f067e275c79d81a7145a18fc25e41a78c8a30aa08bc059022e26ca031c06322f1045e2ba93df022e262430881a3138e088c0d389d684470cb43f387e100120f944e68c4d05f5069e49f93b080b326cc4ea87f90fee272c4e781a700b2267c646831f06ba395c1e9831f0e0a257449f85ef08be1bfc04082230d2a1bf4841422388b2117c382895d127e42cc1118a5125711bfe18f82d105aa42cc3ed82291e4d17be18f8f110d2e4e3476d822924ad01664e989d50ff2272c3fb89cf00b2275c00489cd0ac217f42c08081131230fc4e481df8db2005c0ef405993aa274c2f787f7139e1fe44e5895d127e1f9c3f18fdb139a0cac3f08f13186202344e8805905f61cec1f191b7008117be4ea87f9139606ec3fb89cf12ba24fc4e385ef065e262418c845f120117be4ea87f913963c4c04687e70fc2368417d41a793aa1fe42f793df034d17be4d987e719f20c6c4e386ff13ae0f942f746ff86061fe44e587f7139e3c743f387e11b320bf20d3c9d50ff2272c3fb89cf07a61bfc0d382ad00f6435a0d3c95d13aa1fe44e587f7139e0f4c72b86ff032e2ed449f90c1034e0b0c3ef46ff93aa1fdc4e787f91396257449f86ff0d2a1a5c134845914a21c16156807b05a11bfe3fb8677139d0d763ec87dd06b91bf686090b304424ae22dac3410b6a1a4a2e0c6f50dee1db43b59462861b0abc4388be1112a4d7418645af9fee119225dc54914350fdeab68a4c83a315a40e843eb8cee17021c2c00929d50d360a78bac868719f41a142f3856a0faa100c0d90b5d07562fe8fbc81b31d0406c8999007e28242b38739143625f44a790a10202) (ReplayFast.packedGroup 6 0xf6ca8984d912410e3e5008a1f141606c48bc8637027615fc22084d283b70f7492d8e3e819b287c01f944d143a1cb43958a1310c201bc202898113ea1524066844f03b61fec50083550b0a186c63c8673010221e409a8f8a83b727d450e854900de218401f8a1f289a033422784a314261cb43958711080a26040ed880518f219cc09a810b10f222ec0b4800f136238fc341819d0f5d076e01f8a1f289a284c34187110ffa1ebc0ed83551015076e0c78a1f007e513450e89f50ffa284c0378861019a152422784a30e5a1cac4c0846f071e076cb02887e871f003c0ce89b083b701bc00881bb2882481c5c689c4819b284c3418a1f0e5a1cac38880cd05e20d543fd85ea819b27d42a48a130d06287c202898118f219cc0ac813510160dcc085888910f223ec45d8169015e321450985750ff6370c35a86bd001e26c40ed854e807f14fc50984cd05e20d543fd8035071e00fc06686850a350e3e3fd825d8d0a1ad2066c35514261fec26685fb05e215c42d280cd13ea170c89984fd1eda426a066ca1306aa1fec26685fb05e215c42d29133143e185430b861110c201bc2028a1d1302152460687bf04961d94272838f006220241b9822114ae22240dd88fb1b86003c4cd80d1019a09721c7ca130ff60e3c50980350a371ad4a05875e899b287429f82f106aa11b44fa87bf099a13963418c60899b1d94630838f8ff600fc62887ae80df279c037838f0a6d12261aa853e871f12240378a1f143a513450f872514261a0c4fa89e7071e0d545c041d383a61ad21c7ca1f0e4a284c396872b0e2226044a887fb08da12cc7d786bd136200d40c7832504fe282c178880b071e070c22881a9211215047f9863b09d912260378a1f13ce28742448a13099a1c44395872d289a1a0c2498a1f13020c6c1c587fd09ca063c16a82cd1b1a2e0403882ad111217ec1aa861111421fec2b88507810a44e42d444e5943e0e2c3fe87af0ff6460c50044cd80de4dfa244c06f24e628720eac63b03a9115e2a081158ed631fa037c06f13ae279c43294412aba178c1ba811514021fe45e182cf08ae01c40ba86ed1a3e284c24494ab0dfa113c9154489a01e282a22bca1900de2194a20955d0bc6045450089d713ce0dd450e845714262f9433c82cf089e1f7c03894ab0ca9115e0dd8689269a282c50c895118c2125c2b7856d019621a208ac1bb13ae279c1ba8a1d12a215d45e182cf031e01ec08a8a1304062864630849701963bb472242038fee1d0425885cb20c21b5c5b4411d85d239c208ac9e713ae3c8c7418bc306ea28744c089510446292c101860f1df62ed452890c11f061ac436484891e7101be4f38865143a26044a8806f023a284c08a87f914025574111820313ce557422b8a1d1426088c531898112a242ca22bc08304720ff2101ccc11b550456432811514324ce40e681b1140201bc08e8a1d0b02115caae89e700f6080a22bc1cd01062802101d339039a06c45098a010afe282c19d898112a2395c2c082231029073641e923502e9047608a8a1910ca20e43fb8ac30bb2490208ac86500de0cec4f38a1d1302254408a8a130fee1a843348a0b140206c45318581010615fc08e82c1070e3b5440a887509ca1e5208ec7f70cd2280435081b113ce55742bf85810106298c505833b1302254408e924109c220543718c61019504763fb86a10cd206c4505883913ce26044a8882704061c4408e922906d60dbc1d781f3081e104413b827d02be13342e0411593ce287433c87131302254418d8be50d2a045418d8679067626044a887df039a01942b78565059e282c50083730c421fe441441cd86362f9433c87df08861c4c34a81971e4e21dc00188d911c223fc0e6884107120ff40b28463082e09dc64f41cd9cb613943f84115832e19e4389833b054e0aa415682c3057e04544208e5b08ae13943b68877018a1bda08ac6790e260cec0b28411082e04541d7827701c204e41b883d703e623cc2e086f10a3600f2037c33b13ce28744c089510bf620e4509806f107a20944148a190e2208fc1b992410cf2393427085072aba1a545f28197039a28042d082ad1082180c0b28a0b29561aa46a7909b1eda18cc2e18b2b13e9210633c888d11122364438844105ce1fc637b876d03f516865689310839b184c420406f943a17ec41c8a130676279c4c089510fc61f943fc85a11402557430987f11056073450c93f9186a01bc42047f1942628744c0895106e649043f88a1927f230d4420c57d20d6292a41ec82514be20a241cc7f7247d205643c8889116621c4220813a8057065418f802b0932088486092b88057223444488eb110200ac1ca48138cd6150449b85d28ffb0bc44058a1e8fe313643a3862526f51f5e085810f017d1f565d589d68f9b1a1c29747c98c4228f23e3c639140d1f0e3418f4f0e821ad4235817d0a5d0c8e22785ca817b059c19180bc8a5f1c24386852f09b91f06aed83688f7f303c50e4095812a024451847bd941a1d9c50746f593ba18044f243198ece27ba165ca1b0ece285a072c4590d2d03260648fa90be617dc2968040819303e453a406f801211843718981070e0e240378bb5098e226437a406f90060024344857501ca118422f87130cf21b8c3d0840506e626044a8838707123c9c5da89b10d2a0b2c15f8a4b1dda219418c8a631336)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd4c1e585d101dd012e1c08d0106420aac3ef8df700ba1b8c1c082d31016044427a810702b6087c08c89491426496410e8fc306a6018433f887510ee22cc45188d90096047e8bd808482330e0440581111bee13d410f82ab20f221e444688b31146236438d81fd0c0e0bc2083c21f07020aac6fb880b1b3e44dc27a811f0aea041c30681191a020b4c43c888d1146236427e4119820e0e040ad8d9f226e202c6fb84f5043e183444688d909d6174446282ab0fbe18bc0d8410782b618bc08c8df70e4a0e0440591371b3e041a08fc48902b637dc39291370702367c4058119023e28044b381078a0e041c275915f11a9141e6fb87250702202c27a9137043e458208fc1191bee1c941c0880b09ea44dc6cf821f0556186c08f888d115a226446284eb05e20b3c18f819885e3186c1c0880b1bee0aac2bc807b0fbe03bc09c82f082330e040ad880b1bee13d489b8d9f043e0aac68082d30642044443c888d111222cc45188d90e3615e403d87df05e2012c4a891b080970f241e5804b02310bc689a938305e2012a244c38102b6202c6fb84f5226e367c10f82ab22f61834500894510f2223444488a311b2259c2448d0105a613f6190871a89130e04405860d1bee13d410f82ab1dd21222278d053226913ae1c082ab06a2532c12790528913110c3ef438f8d0653020e9c6d505360cac0f8415b871e002410f838110060aac6fb880b0e2217ec12d8dff02b63e4c6df81d30e2a022c50388a109120b3c55e84e580e21fec2ba855d2622019423685068913002418f830b06360c8414f89bb0dea264436a829b07ca4a1c6dd80670f2239e20e9c0091f2636fc0ad838110160e3c6ff880304b637dc3888a050d06074c244831f06160c6c14f89bb0dea12cc1f287ff16aa27ac957885089131a0c3fd8381101637dc27a8711043e0aac55b82cf14f6089c032846f176a14bc4568dd083a70e3c0048381101637fc7c98a050d0636fc0ad880304b61fec2ba8df709ea1c4410f82ab0fbe074c55b82cf14f61e9c221844f08da2234444925913d6236445085491cde1c6a0e9c009140a1a0c401825b063e0c2c18d829f13761bd42598b5503a627aa0adc381159a200c00483811016096c2ba838f1bfe37dc27a8711043e36fc0ad831f06360c8414f86f510ba281c6cf872d140a2964444868310fe23ec259801113d615246e1415b801236fc40183811016096c1c78dff0ff615d46fb84f50e22087c1558ab7059e089c4468889176a236445088ad02b621745038d9f140a1c6c341906d14f611bc6e8852e82b736fc1c0880b1bee13d410f8ab7044e2224450888d118a0aac16789471006096c6ff87fb0aea17ec43387a10332496455e855d00ca4c44042846d02b627aa1c7c009043e0e0440182ab091237746df8df7101641e45f984f50c222964446888911ba2364450838f10ba1bd418d82cf22b21c6a1c7c00909121a247c98df700ba1e241c0880b1b3a17ec38882ab09ca13ac1d7913503e61c243f4838e89d7002442888550fc21fac3ff852d13764844185931089cb1c2c38381f30fd231d41a74489870237dc3928acd140d110e11392c503610e3e4278851075e055489a820b03e614b438542f1806e03ba10fc3811016180412881db80a2015458e41d38c662e5a0d8c68d0331058e2218f3e82b72af40ad8871088630020adc88901165184406415194c6396209ac2c10471033607c8a72817f150431b866a803f098404883f6802b287401f806f0d26005400f85490a8202fc81d89f5089e280406685cd004226044a88e3f1fee19b4231815b03823b3a066c7f9141618846a786af0b8618cc0b1899a817f28742a489f50202113c301861314162804a5592171a9d007e00f8a1d0d2a10144c089510f661eac12580bf021a19c40ca828111b6190435140bf8f561ecc125801f080a26044a886730cd6056c96c8150802b2874349806f080a26044a88015004613c42758f1b11ea19cc3d992d9026a092c0a84015943a1a4c34a803f00de10144c08951032a065c10f8bb5111215244408015017e28045258eed232d02fe2a489f51302222447d844f0aea118c21f81b100e202fc4cd85c31a9e033205fc321017d06c6a5580cd98be282a05fc0bf0cce3fda01fca1d143e00fc3928489143a01bc01f8a1f0e4a10144c080cd13ea15240e9867726aa3c9c936821e819b01bc01f8a1f143a1c940e984930aea26040668195036226c20e9c3930c2e203a0d8c9810e4a15d424980cd032e06ec20289510cee1a4c0d884eb1e3623d43d986410d46092c9a241b18376124c2ba840513022544444821f11f6118c7fb864103823fca066c6950d36201c404867b0c2e18541c88d56807f287c50e8a13007e513406681b10d061c447d7803505e2282c50f8e3f0caa34b42eb872d0e2a1cac098867f1eee204a0d8c0cd1426287c01f944d143a1cb4395806f13022544500835503b60e3c0e98035141606c43fe91790c7615fc087888914b223ec35884e483a71a0c38881d2871f287401f835500de287c066872d0e560e3a272c4931bda415a1c7c38f1401076e50981db143e1cb43958a0106aa0e3e4c08493071e186c2028ef4871f02042c0861b2771076e3f38a0106aa1a0c50f872d0e2a1cac38889810c362ed44568b750faa2eac0ed838f099a010426d805a899b) (ReplayFast.packedGroup 6 0x1d047a786b508de2b4c37e852f1fae08bc69244b98a4601c43fd87ef0b1a1af425c8a3c80071f6c1568697000631a2147c62b162903fe3148d250c42490407f828e8f9b1a149af42078c52349431082070f9907de19881f68d3322a42f541438286052c06e40578ece37a49678f1b0f5a1a6402b494581461bca262c017065e131401981b3046b07b411a81ee898b11a42a684c4928338ec10b820b0292037249fc6b121111dd63ba860c82bb21440ae8706927b0124022820a927717ac56481ae92732b4c9ce49378c6a26420a2c14505f517d631985f51c7d23fe01288fe926b0adc926452588da1492069d20501a5246e48d84d292672dd42b2492f8b3a248c39b49298e26277a123c24710ed24963148d251036385a1e5c6d70c562b741e54921a48228f248fc3ef292e2c2234ec8171b9e2902120ca3d048234921a8c0e706a1148e291869d1a49246e468860c922b00f4470828292231b4c7c2490b958e209c3148ad2920711b420f43798d061c1a193c531064e059c436841506f2105a480c15f10d9026e2e8809b0c31139e343870c84374a4461c8901159e0504306876f1bd24b3c40488070226086c273857892031dbc3d68247180d23f63b790350f5923ee0c88391240d23ce90d8a1291e30c2c4df48ef8e3a119a476d1c3142523ae3b9927491b3069446ac2111539234ea7782cc8e431c8c3908564819315c406448cf90b60f7c10e47cb8b2a2c42189c7db06260ffc3e58db90bd5232695a85bc917b18bc2f548bb972e27aa453c6a11165226e3148d2515a63b3244bc6190ac90e062e88564800f001c9814051800e0e02025c05100950466003805102312256028925882a3001c0288150803f014400f489380a2397a40ac00700a22052015c051000e00aa3a4c00700a21d22031c00700a2018a04ac00700a20252228c051000e1142222c051088913b6003805109d91df600380510ef91ac600380510d61192e00380510c951a6600380510d310c360038051061916d602880070b692246003805116790cd602880070669149e00380510a4d029e00380a686f3001c1bc4533800e014429940bb80a202ea134c05104d1223e0038051238d0c76003831c911b0144003915284cb001c028826487ff001c02883fe86cb0144003836491170144003955e9113001c02890b288cf0144233416b80a2001c0b5428b80a2001c14540b780a2001c05b429380a20a4a443c00714d5074602881d0895701442554177800e01440bb402f80a2001c01740d3800e034a03ac00700a201d2199c0070665022e028808a910b014448a487f80a245aa05cc0510171132600384c890f7014487b43f780a20fda43cc0071cc921de0288a5690eb014476d487380a24ae2438c05124f521b60038051204103060288007018109360288007049921ae0288cae896b014400384b490d3001c0288d0c850b001c1424867800e234a430c051000e5722429c051000e2fda073c00700a2039a426c051000e3f2a425c0072181211e00380512285211602891aa9083001c9d8483d80a2001c7ed4813800e0144723480f800e3ba2406c051000e42da029c00700a51ff6003805114951fc6028800723e91f2e00387ca8fab001c02889388b2b01442ca47bf800e3d6a3d7c0071dd91e560288efa8683001c1a04791800e014479c476b800e01447e0475f80a2001c74b46eb800e01447c74419800e106235fc0071fe51aa600380511f551a8e00388768007001c00146a1800e21d232ac00717c118be00388708c33001c528460d800e014451645eb800e014444a45d180a2001c68145c1800e0144445403d800e014401e45a180a221e22cec0511119009602880248b1f0144444457980a229622b2c0511769153e00389528a3701442c74507800e377a27ec00700a2363a209c051000e104a278c051150513ae0288a32899b014400384850d7d12c665d89f2802b284c33b801489132d244e5447d955a27f21d5c007097a0eaa221c9cd0c32272a1e5cf8503423492005c7f70961001e1e58007001600246a889508797251c2b3902e87030144629809d0a1220dc25e82db20610c261f98d8685e31b6494342d3862e20ca002c051000a296a128cad3104d087e14d833112ed08761cd87ed0fc22c7c0edc59d104d0156549924080a3014402a867103b618d412841b1856a48720c9c639299d04e602e8806823f40d414040cd806e275a036c6870572133402d84d909b6492406680408097121404b830917aa349c23e95a3183e064a01bc15b04e63f940dd804b043e0e041558acd1bee202c27a84430fbe012c6fb82270702202c27a821f111a236444488c310f222cc155819917e607f403680ef006e04e4278411990f2222422188b310e21f7c2b680ee80970aac1c082d31a02041c10f8df7101613d4088804b0d1204640d8887924b222cc45183210fbe1bac1a783530272018408f80ee83630e04405861105560e041698df7043a0d4c0308fc30272202c0888d010642021444e88ad159a03ba08cc2ab07020b4c40581111bee340410f857900ca046410e8fc306a604e42e880ef116222840d8411980ca15e408884f510f2228c0d8404b85560e04169880b02223404025857900ca04640d8c321010904661c0880b1bee13d40ad821f0556227445188ad10f241e410e8fc31426)) (q (ReplayFast.packedGroup 6 0x25663b28ffc82b721640ad8a0892970fbc3ff82b50f1e177410b814f1295234e501800914250b8e04f82e30282314a437d5b313fd1db615488d28d5f18cc71f917f0d5d16263fd86850b11195e3fc83ac882b0be479d889087570be41d543438e221d6c4038d63151a021c0b885fb24f226ea0d3c1a70686170c193c317137e21bc4e080090cae26ec4df83271a7e270a193c9c1130e00244dd8531137e20bc4ac885b136a4a240b38c5d0bf6180c2ff8d230ce221b41938415082e0dcc51e871112be1db412792ce92bf00f49a14959938200244dd8c5f1952124c4df857512b21f7c4af89bd26d6115c5f2843f0135257e3fc86691a0d256633e89be90df002432b89591386216443787df0cea19e481289bc92b300244dd83170cae098630085d3099609824a6d41b0af121be42c8d07098325345b842618c02358c2608130834f069c2e18342834f069c2e441c58c0231e20d3c1c5133a1a1c18b8009130e26ec6548c5f0a62191c1308091091621bc3fc8ca7136a4a240b38b4b1d3617ec4ac89bd12be28f460a8373034e27024afc6770e222abc5ec83f692b3257c259486f938625646b189bd0e2212ca13dc677161a095449d41c590de26f40e286830e724d7c1a141c5801226ec43789bd13820d0c34187fb0376170c23689871c660c5c2988ca918be0984048895f0d7a063c323848b0a36070c0e2827504f602d44b0c6bf0ce1257e388874112bb358c4e1486f837600244dd886f1382257465389b5144e0d0c2e18987062e3aec0b38f670a62098462e83730ce217ec51e87111882095c11186be92bb21bc4e08009137635bc4e1486f801226ec4ac8ad910b21fe40e689b510de26ca4acc9c312ab358c397867702610d0e0048657062e4faa02bcde90686133c02b49538fb219d497a45ed8ffe17b45aa49518996174a4a7d3d91e3d253691a922c928f0fcc1f880410f1e1cec4a78a89128e14b43f1894d0e15253e39d87e90fc21c244a6c359104d252e9768300928f1cec3c4815d109d1196000846491ff0eec078841091ab481c8418f83035e1b2a3d2c7a50d621f262078133082d0fa61f480f48f8f0c4415482cf22de33ac6ed858f00be3d42125c0230a763c6c39385470bfe1ecc3358673049618ec0b382810f8b00f4470475195ba021c29146e5898a155c02044b78ff63fe2147c3311b8902a625b8751051e17ec965885f0eca02a414d83310fa6371c21e40a9a59612dc3a88765051e02a42fd885f15b220bc3aa8f6b063e209c3fb87bb032a1b944ab835d02a11d4614792cb0eca2b4c1cd850101ae4ffc14d91de896f4b2c42f87650ef21f144158ad30ea20a6c94387d3006a14e450284b70c7235d23e2c77925962c540b884b68ea34b2c42f8750896f4b2c42f87650f8a3dac14d8331096e3a7c1d78ad31b2200d456a8a048f8b4b2c417885f03761f143a8c75110560e6c8ef80d68f8b217c569882b0e221d2c3dd8fc51e4d1e5e3ec8d5f0afe16040b1845b02d91bf621987c5086d0a3e965882f0e962c5414787bb0c4e1de4372c9fb107a2812054c85f006a02a453046c7a40a45b455744778c2a11da353c56b09d51a7604089948c9f18bc48244d38d42228a09dc4d30275119647f8464892b3ed424a90e08c0b2c846c085ec8aef018408280ec8ab726dc8b389d88a8b11843028c3a8a3f1bfc25e860c884f06cc46a43c996021744af443858d0a405a176c3ef148502f600780bc852b199c20b4241918e1832117c11b0e99069e436841682db01ec0418896826f0fa403340c99e0e21fa04dd21b038223d4231809b11ed01f63f987ef195612143b28b0d0e120694353406d95b2329c772813700da0a541cd80c900fa17ec692821505da082440b8cdd13d626440b685490ede069c3d880b704de280c120822f03421b82176c9f1132e1f1c503869d1d96069c32682610f0a0e0203ecad900da0a541cd80c9194e1fe49cc8fd70e221b9403e8dcd13e103263fc8621075a03dc15c80c8852b2b6409b806d052a0bb44f889970f8e274c5038ad51ec60c841308ecb05561d7c10a91871a4a123c50742ed80da0a542028cdd05d90a56036813700362b6420287f90c420a547eb83ad147a0404388838513921e5c4e9438585560e144f88997141e34a47b183210b26486c8c385d108ba15921c2c38506421e5c4c6438592ce40dc6948aeb0ba2236c85e895f023d0bb64f589cd0a921dbc4b38833159e191432183c90ba2506c3d888db023d0a56772881b004e2b4c21383a306e6329c56c8571006a136484d822f0ab60e147c48273191a1b1c7c3426d932227341908ae082db1fe41cd93990f9217ec4f589910a92433a03ecad91dca01b436d81370036329c3fc82ed0642147c2ad8545020201f45708a41075a17ec692829502da0824120818f05a20a9c3ee913082db17ec0b6826c8ab710a4213932485db17341768b908a8b173493b876f11fa2e443d5864f0ab615dc2a285d12316159228fc5cd1722156c636851e80db04dc00d8947194e3b9456c8035045e005438887c900da10a42139325288104de6538ad90d5a35ac4fa8cdb1976113c50594ab0ae218840438a4100da04dc37e4949827a2242247cad9045e3f5c3708ad308de123a4a3cca713ea32ec505469d940e335450e458d8ff21a720fbc08703ed08be65387f90d06) (ReplayFast.packedGroup 6 0x3082077c4bd0829012e06280ef080a100415483371b7e0b1c02582a5015e17ec403880b0cda19ac1c880f109de224a163c56b0ad218f432085b309d62f52152c3370fb21574062840101de091c4fb804b091e28142818a05100627ac2e18f7b14060a9461683b12435012e2b5856905ae2644163895b183e012c0d584eb09924afc7d6448f848e041e08389f6866f031420082a9048e0cdc4fb4401940e21744dd8909129601e219bcabd040d091e23a8611066e15d44058391048d0d3e1c8872d29ad031606289f71006096c19b8077226e091e14e87df0b0219fc0b640c5818a06ec0838405140a29543b38477258644dc6df8246818b0cec4d3834f0352041c502876708ee1c5426f92cf1b7e1674062434f94aa081e0838a048403017c32a40ff8c5603fa083c201040e0d3c65389dd020e1a1c20087f9091d0806103834f194e277440181070aba014c4e68211276a0fbc10089bb009e280a247cc09107e07321a7ca0904da081c083868704224ed41ef879313ba467c3844207820e0ebc08acaf31415041e1038a03091e282426281150fda081c501848f1412041c52187650f12470c503897f11b1041e1a78106822b081c501848f14120d3c33388570f12281c392921b022a2022333c2071406123c50484c594163d8c83c80371b7e273419a8645212d123e2478e3f098a123c50586870cce281c39d8b4c8ccf2e4450544c5891e282c10889cd098a277432fcad9140e1dbc8ee44c59d0e282a0e8c1d10fbd123e1a7848f10b2281c65389dd0ff2081c50186770d0e014c18d89cd0572290c6c387650cc220ec1b98b11025a1fd47c185950aba465a247c7f9039a041a103c34f040e123c083c9cd00a6277465380f51412041c503448f840e1fec34382b9148608446c38ac50cc20dcc08d93672142131423786bd031e05ec90386a51375081e5058207139a2ef45214207806e282406c820704e6014c2c4848f13b90d3e1a78d87158a053c25bc11b01f90d3e1a789cd096e197c01b86671411197e29a8ca10cbd12de3b286330f1212da1a7ca43069e273432c8667994e13da332c25b170117a613286c888c3118490d45638f5e15663ef853d855a222467e85828a5f158c31745039a62121433e8f5f166a1b3c3bd84f0845f08bc1b844f780a62772200c05313990fae8c5903f0e262f9437787ad07d6070420090a4898b55ec29744b79066282a256d0eb0cfa30a46678ab918420504448440b9266134210dc71504350f6e28184f6876b0f6c2ac434f84da2822163c9bb132237ec6d78c44855f042c33942458cee30a419a40ef86060c6c18f830b0642269c4c882451376277415784930b8607dc163834f140e0e4c36b8a0301de1c9490d93550763065c43543938b8607dc163834f002e1314a4e434f8b861b6437242c782de2512157c9eb1376277401b89cd055e281c1638a0b1c7e2bcc7b18d31097a2522163c2b507b21ffc42e8d1b25350abe3d086d10ffe4c3a141c695058a2022136c037139909164fb880304b6202c1638c1682b71fdc42c874b183246d42829240825f02742ca41198776183208ac38b0cee1a5433b83910726070408a8c0d10d50456793887724da21aa077c6750cee280c36b871e81c70da41b8839f0e99014e155837500a60cec07783b3076a0c6c167811901c6045208cc37500a60cec20280ef0bd2282c1d889bb0ffe0ebc18d8417023218cc332866710ae1d948794115881609f408a4119823203bc1d983b517860c6c1558375059e014c20b810902ce04bc4d380930d7e1ec467982ab01260c6c1ba82cf0ece1e943b8889f118e21a438d412f882e042434481bb025e089c10c87ad06a6056c358412f8d7e1ec43d987a51182066208cc0ef07660ed418d82ab06ea0b3c5e1805314063c540cb81150212102c35f87b304d21c9c34688990fbe1c4c0fe80650231045676f896081df0dd418d841105560b3c08480531f3a103c8b78bc3069e2ddc0978061048a235c07788b11166230c2d085c1033214f408a4053940e0cec02941b7974a27da071c633139a0dd418d8e3f1e4218f40298a0701c60ebc1d883b313761aa43ff88570eca06dc20b86650cce43ca0dbc9cd076226ec1d9831b05560dd4167807100a6281c790840504fe09f420589a7036e040481d811104da27dc339832f0a9227ac00b85c3217506de50386bf0af219cc27a87aa81c70c6c1558375059e43fc8b7840f1e9609dc071806116ed038e2e8889d0f220212029c9cd006e28241ba831b055610143d080e30c66014c0fc89bb076223fc8ba94070c7a45bc48a840e80a70c6c4e682ab06ea0b3c2028a0b0bd2194c207841116ee0424029815b80c23e92071c9cd02b600dc5048b3b01c6282a0adc37513760ec41578311080a1e845e18d1322de103c0c781a5037a463c13789a7050606dc46d84c91175038e20289cd10b21e843ff81f9110e21443c4878f0bba281410b81490cfa0aac18d8375174a056c4fb87df090a12345e182cf0aba27ac0388edf12b226442e180e3096e12b24acc1671e962f6474d83b310cd221e2028403075e21644e682ab06360dd486d916f081e09bc4a787110e961cec5018a05110e382447a856483f31ffc8de8f1f0805056e3ff82d706360aac1ba82cf1e46056c7ca85bf12b221441d784031bb60d3c28681f90171))) (q (q (ReplayFast.packedGroup 6 0x101c35f87b081c70c6c30c86a3117e159446681990712235204cc7f715cd014e01e89dd00a6273415382ad055226ec1f787ff0602038c0f986f90a2e02620dbc03d13ba014c4e68859036e0aa44dd83ef0ffe074403c40bd807a277402989cd037a0ab415480bd1376281c103c3ef0ffe21648de81d1929621420dec67d007a277402989cd063606dc5038abd0ece29fc05e85470a82000403282cf1bd2032c1c4840a836f06dc09fc859098102f653f85470a8237a463d8099888e193c26840258072282401e89dd00a6273418d8a0b140a009405b8a0711d602f41d783f107e60fbc87f8e791376143415488cb24aa45bc04c813f03a1058e3fb8b32827f19fc36186190f56151c2b2409980d602643ef86bf0d861eaa05eca05017a06f2083c7f9039a205c59382091a4902f6505803d13ba014c4e680391412281405b8a07004a0c6c47583732482138405e87650cc2310460787ab0f5a04b42a0827d10da18342f590ff1182369c564895f11aa0aa40cc83fd0cee1a4c0b18462817b00f44ee80531486273205bc78910b21cec05b4025940a00e4504803d13ba014c4e68a0b0e2200944f580bd140e1e2442c80b7816e251c4289241073e1fa43f08a931c4902f601e89dd00a6273418d80bd020e0ebc1f883f307de376c87f840f0822481473c89bb04ee057c28682a9119618343c882cf00be2882083c0bd007a277418d8a05037a081c3b28661025a041c3ed82ad1f0616543644107807a277402989cd141249042708a0506360b34083822707fa159409f892e840f00f44ee8053139a290c50240bd940a02f41b981bd807a27740298d87139902f601e89dd07120e1c1b9831b0e2228145048053139a0ebc1f789bb0552501c4659175134e02f42fd84f5147a159449789f7027f19dc3d787de817b0fc41f98e790a1a0fbc4dd803d13ba02f42bc860d027e057c5e487a90cdd02f61f986610e2213cc3938a030fee1a0c5618fd707961c2441f89f706c62ccc2ae857e804b1c445028a09007a277402989cd141600941b98387071202dc50380bd0e2228242fd84f5147a24bc5fc89f6817b281c2a4803d13ba19cc206917708a213cc66d40b78f12216460c894729e100965028a09141602dc012854309e63cd205bc03d13ba0c6c249871121fe05941d7841704de092405b8a070a922cac25786730282044416787db055a17a205bc78910b2214442a87d30fd24f641ed8554804b00f44ee8a051412014c4e68a0b004a02dc503878910b2251c0de8854816f0c6c2a48bf9016e24ba012c03d13ba0c6c5028a0900a6273450589f70ff2073442c8a070a92009405bd20504fa089ca0d87c9170e1dcc3b8895e804b15242ce80250af2248c48c87a50e6e187405b8b3f18f100e601c80bc837b124c01e89dd063618cc45d8f5f0fba15ac1668227112d02f610383ea81170ab43174039807a27745c086151b7e28dc391859d11c2022c4508721114a0fac1c58bf30bf64c5433e85750636014c20981bd059a0b54156808502ce376c5c490eb07ae00e40a0813d017a219a0dec03d13ba36fc51b808b118622845c086150e4615e498a8a070e421c442fd838b17e6280c33e83eb0636063c24782ad03321864875891113d611fc36495c50ef606f43e4860c891f280c1f5803d13ba0e2c18d87df09ca0b3a209ca0307d600f44ee838b06360aa498c84e50fbd0fae401803d0cca277217ac2f50c86183217ac4131065045681d8ef480971afc4498670807b0fac0258a09007a045414e8e3f05ea27dc1d783d9076a26ec28682a906163ed4245887e87d7012c504803d022a0a741cd8d87141630c4502429d90be0e6c1ef88cf237a21442ee84311dfe1edc83e41158096282401e8115140a30c4505885b07be233c2f09402822b281c01e804b14120a7408a83b18736216c1ef88cf280621442ee814f0b3d0a7617a89f7047a0a740258a09007a0e6c19d8405014a13f41d88a0b10b62b0c50191c310f6094c30643b1905e1b3217ac04b141200f456c8a070d9a0b7e3fc839b10b60f7c58f882705ea3492136c6771562065422f826d00220c848088ae10e9109b633b8ab1032e2de422f84a3093e13bc23f885302da184c3a48582818b049c03a403d939a0aac01e8a030cee0b7c0628a0500962824653826c818b00f450183b10cee012c504840515b2281c3b383ea807b03140258a090fee00f442d8247076228143a08ac315a62a4c282841c87630ec44e6440190b61fdc3a08ac315a62a4c235841c87630aac33e82df853a1f7a01ec04b14121fdc4e682ab141609cc01e89eb0dae1f0c50287790cfa1f7c36485b1184100f64e682730376282c062804b14121fdc202849305be28146ad86d50b2634a47b18a07007a1dbc2a488e11fc10a06a0d8280818b27340258a09066e03144f5806d05be281219bc7f710b6226c12342df8cfa282c139873f0ef2301c2c98d29037628ec49d40c5939a012c50480c5048e09b632f8a0a848f1fdc42d932e818b1fdc69283cb07421d5c8e9404b84da03140258a0b1b7e3d8c1238a03257641e419a85790c8a469c4878837027a4a7a163c25311210a963838dfd0fa1091e0628a07048e27dc02582a513d6282c7b1833b080a2bcc71f8bbb1a62121412b88bb027a22443ec82df0d9d0a963fd8a0b0da611b47be8a051c7e) (ReplayFast.packedGroup 6 0x7b40c7823513be19dc15b82fd0fd61ffcaae8841107a1a5c4f28025089e298429584be80e701242ab808d014601042a884d718a601cc2e189da8093005c11a81ef09ae0a848d2804923c6023462985bf13b611ec2e19380816f17e4012404594460c6c190898b0146011c181804500121ffc01280b70806159c4f0922905f50116511831b0642262c05184d7025a011472182d7060655740ab89d90286170c4ed855f028e277c33b883d004a39c44e38c3107da27843a2825a82af12147fe8f990f061e1434c41478daa30c44f0819d1e9d01e642c807882871b642ab80171282135c03985390aa219c402081590146051c0a1815680e7005c36c80730986011c23d8c8b1fdd01e603c81f884b71cec8db804107da496a11bc7cd08da170c3fd85911bf21d6a0efc9c32b6e201a0aec7f71ef903d699a84bd0ba1007600e80b701ea057411b800904b6101401287a104d627fc25881df098909ae0318d8b07d227e211bc009004a199450886e713fe09ac4d781d518be191c2a292511eee0c9424587f082bb057405b80f5003a1e2411b80bd056108de05b80f502ba10143c48345046e13121a2c009004a007405b80f502ba10143c487a10ace08dc37384b11952108400b85c3011a1ffc15b832f01b508de05e823685b7159c7bb85d682ef122c0bb88228563101411b89d515f2284211bc009004a529c566415d8012009400e80b70e2205746b189d51caa28420aecd4502021c4405b80f5003a0024012815d1ac6284437389c32436159c188867711921f7c24582b10c3232a447a82db0d8e15920aec78905d903d607a80b78f12216439d815d263e306405b834515a502de42c815d263e1cec05b8789001204a41d282370462253c5b5918482bb1cec42c87890fc61f840ae8a86868b13ec84040f5803a002401280f513be279437a86771d26202c15f838f155d03d61a2801d0f121e8448483df01ea18cc00480250ace10862108a111bfe358c69683a90ba613a45cb864704fa19aa210c6770fbe0aa44e183e99ac60e3e3978130868b0e3c3c48909003a002401283450e7a26ca1a2c009004a159c3c48909003a002401283e90c6a0d121f4c9c30e0228421a2c7890012009430085d712a62b341a287de871f002437a948913c905de12a878682ab19ec0bb40738db201ca0a9c4851191032615480c8815b341c725947a803b2f043c4800902aa007405687e10ff61fdc42b884f04b60ebc42e91be815b00740aa8789071e002401280ad0da6054c07a8909075e159c2f2893712b60c5a0a9c6830f121ce43838009071e05f435e9211015a1b4c0aa84c7004a3c7c31a84e481ab32ecade40ad8e721a0c7f4401d8d061ce41c7801d0da63fa400e81530da605541c787390f1200243f087f7109e096c42e817d18d621ba00ec6830f121ce4383838f003a05f435c86b70ff6516a00ec6830f121ce43838dfd02aa0e3c36a801d09ee03d442e890907d24f2c42787d302fa1f8421086bd015a0374a2d859901a913de3c486830e721c1c6fe84c7071e4d2c42c844309cb002401290cb001200942b386012931110e00486350049055634187890e721c1c263838f001218cc296820b242205f40aa85cb0d7a14a43fd8009004a096c22185d30ac21aac56f89fe871f1ce41c741538e721f320a7c4e50ffe0ad41f78301034a054c004814e845f01746b1414f830608bc1b8814f124e1d94aca415387de0ad43ff84e506022f6c15a83ef0ffe1394180818302a60ad41f783710ffe139418084f7069a25cc105892689ef0fbc15a8009008e08ba0a9c2b507de0dc408d837309ca054c3ad87ff056a0fbc1b8830100121a140bd822f029e468c35b87fb00124ada272c08d001232a4012415387de0ad43ff8009004a054c1178183096f3134180426b801200944ff825b20b508be1b484b706e1054e1f782b50ffe002402384e502a6052c051892704d60dac1178d21098a06e2272c3ef056a1ffc18084e5124e053c97644e58ffe0ad41f78301034a285c3b28ae289a3049c3e544cba75a16e2262c7a11332279400480250ace1a7c3738c5d0bfe16ec6918c5f0ce202445cb848b0a96186448644c18b861492257c0090049123e0b289008483192c5dd41fb848207ea228ca0f082f159c07d4413830a262a208c1851309103e2fe89da881b0ae43818c08845f060c1178bda8817425ca6744078c9a147a1f9c4cf0996225a1f8c7a1032e06547258561101e15b42b788df0caa1a8445183f113ae279c1ba8b89059e059c0b2808487e318e456a88330f06147c3b589c687d7063c2e541cd8ff207321ebc31b21cd0eee3fc920082233a6c336856502220e2416743638cd61a44498856485eb09fc7c184170f92059435f893e82b71fdc65c815b0daa0dcc6d9427d8af24aaa124c7711dc107462e88ea8837b0e2c18d8b811012185c30a8723109a15e499a83bf05e906de39c86830e124d7c3838dfd269502f634388e2814b16541569076807b20347cc4025804a20bc71f803d139a00946109097140902662a5866b0d221872035d337193500f601e84f680cb1f64347405382be0294208403991ea118a012c039141200f44ee831b1416009433e80bd036e281c3b387190e261c5c5018c7b14aa06940298abd0aba112404c89bb1eaa4f9c071806b00ca232c16783bb0712)) (q (ReplayFast.packedGroup 6 0x1ecc3d887290e4e1ddc025411f8c8a190c41887b1283640d43e2811e846b09d40cd826d041a4a0c1ab8a23060612bc1e889c310b6036c4dc81430ff208d4478882902462f9461a8957075e0f7c22e8453058a0aec1a889b287a312bc13a819b1ade0d5a13ac26d06ae53bc7208a2306060a6c13a89c5003a217409b88f1051e10d41ef83e7136601043c783d12252270a1e8c4af1d3e2c5456c93ff0a02130a19fc6390c020eaa13ac357041a4a0ca77830304da288c720829b04ea3a7c4e18037064236fc20292bb20f215e445b833f1f2215944528425106e12f4af783d08a330d1402244258c8a0cd213ac357041a4a0c181826d144639042fd827502b23e4433686730c8a14e42128b53138641e46df8334884b288ca7781710bf6390414d83af084a146458a8b5127fd14664e18c89106909d6181826d1446390414d8da1086509b61ab82751382288c28c839b136608349418a2304da27142578ad901b6359a136c20d2506288c7b18d290b26174443e826d15b226e213ac275041a1e8436d427586e60d5c2f6819b04ea288c1cd8d070cee1f7c1069283144634540368de311e117b61ab8677041a4a0c51184051c821e8414d85191fba2b4c5bf8d908a33270c1b98a2317e623c401b880b101226cc2fd95b70c021c449248325068a009407c83612a1a1c2a232c61904d109d66b289c284270e8c109420d84ea066c10694310ede0b4a13aca231c8253bc18186d9043e005c14d8274833f1b6414d819e870b00dc4d9420da9de390400b8a230606083414d86d9043e09d60bd81f0841b53bc257820d13861804511827502e2066c720849319060d5c07f83850066359c27085610c02320c1a7861b0afe119401b88150b01083651194ef04ea05640cd8e41092614641ab820d1372329c478936b095e070661a921b032e070402b420d841a12ba28cc1710dae1fdc56e824e84eb12bc13a80710a320e9c6b34519895e390451185c31502023418b8cb284eb39041818c4d1b45086e07b8024817716243fd80bb04ea146401f94cf275a086c0f545198e223984a2089b1143a266c2f3939909be1c5c33e882307c232a400fc635003d02ee2c4846d0ff602ec13ace61143106fe13a8094817706fc05d429f863e0a7a0dfc7790bcd02ee33e82730a3226c450e899b04921b2c41187ad21d602540df80ba8a3319f461093c1259e1bbc2f681410a3208540fd45f38ffe47a22f8c18f00e20b522f6c6af299d164636b801709810e1636b8591034e0e122f4c9c3029e27522f3cc61143917961da836a8bc318642b845cf897a1df22e6c36b0fe6109a2dfc68102d916ce3fb85b18daa093a2cfc839104e0e3c920424f8d0a343a0fdc24f03f50da6270836916b5155e1f685568b33491c0bd819d067224d22b9c7ff095e1fec1f7868523d2491c039817b02fa20b41808371073e028c07e436983e649041b445718e321c5c2b24481864a1fec7b684808adb131c02241b187b22f6c0d84557871e00ca2aad33515ee18322a8c85f20fa0a6c0f087988a87217c87e452b904e20941c78ad280ff184c03f4529808a539c01245259dfa378493484268a3f170c57e451782ca057c1c0450389163ed227ec9e312522782243c48713f913de00b81e889cb1dcc3b886b10ba2369c01c921b0e521e8c1b144a18a922cac2e78672891f1f7c2b384ae890719f48c7935684ef19f43bd8aca800b152484487ab0f6209dc002848309ca18ec2f588810942123c0b38e5b2c15128633993370c0621b2002c5490f6209dca0d90890942127472d8c6f165619cc31d86370c060012272c5490ce23b2c24741db854e341c1cd81da813f027c18942618ace098226ec32119f200dc4cc43058ca61cc20aac7d902a90a1e31a8304823f047c1434075855201d226dd29323f913669428882860f18fc183425987b20962158c7ff056108d642d8234898b00b4a0b44c38b9a18b207ec5cd01f912fe2e685728963173426e44958b9a1962012c5f70049109e2f980248843187c01244038c4600921f6c62700490fa62f3802481ef03dc01240f981f200921f0c62100490e3e3128024871b136c012434589b20092192c571004905563ed8154860b17f424a416b855605aa017c02f059d09661968258825f027c09742fd87ca17b2158c2b5123d0a8619d954084470c6c11142978fc21812135c6d5052d00c6018893884b71fdc6ad425587c2350a11ac7f9121507e615c842683ef170c0fb417590ba2d520a3c2b50f81048e838812282871fe40ba41158fee19a207fc6d72325036e2fe8c3e80f332b403c40c78fee32e2039c2b901fd01263fb838c808f159c18240359d162782004c047063600d44ec8cbb2016002401287830ec10026023831b006a27641908a2305ae12146988cbb172e00943ec856b00120954aae87330171011e18d84d6808b17c401240118a9205a445b88b9110200447df84a3083223d43b9894c806b0c6c190898b1c86288c181801709ae011401a86d90dae00944f189df0ace2e444f3918b0b761ffc04680470b860adc06d404793b6103c08a4045808a390c0d98a22808b0c6c7218a230642262c18180490aae01cc17b8047008201141f680c7006e271a023c3031c860c6c190898b002e07b40ce831b0642262c1818a231c8601cc00b80471fde170c4ed80490aa2) (q (ReplayFast.packedGroup 6 0x6340578109056a0dac070900482132b5466a883104ae4ef42ad82f70efe0be4765866d0c1a04242bc418d95aa0ebc66a883104ae0cec2e485ab0ace0d2c0fe844f0bae183407088af06d615dc15a818c852302241f085fb15aa0ebc66a883104ae349410a8629067601c414880af05ee0b5c5d38f631d9619b428b841485ef002456a8cd51062156c2dd82f91d9619b4204810b11250a467b682908113037c3fc80890e7620b4920823305ee0cbe65d89f485ef1994119c345004a030e1a880f92a190226004808913ce286450989f50cf2255c11986351d9632a47498f5f00d218bc2c783891dbe030a119c0891432002450989f512ae19e44f387f9024a189c1b9924109c2030c03885ad12de01143198f5f1dbe3e5444b40c394260b3c62d87dd05522e5c2428ac10c8209ea044c7f90186335456a8831011216a42d685c9089e02bc19782d706b620b41b9861f1f8a3d8c17b82330d2d0d6e22787110c3e3f14349432f80122b5466a88310ff24ef4ac886790d2e3824388882d06e616ec119c2c31d25022600480c315aa33544188071011202bc043862706e616ec16b8f6305ed022603880c315aa0ebc3fc85c91eda1694227818d056a02241b5418d80122b5466a883104ae136c20993bd23ce173c2ad8ecb0efe38242b2860309d9030e06f87f9024a2c543139241018616a42d685c9089e25bc31684ff008a0d6c1af836101f218cc49e85dd277e08cc0c6818f1f8a1a5c9e74233a8aa1b7c3e8418d83660cbc48e87e90319030e3fc81250c4e0dcc0388143015e030c4b7862d008a03e4319893d0082143411982d705ef002425e82cf0fba0ab43b183e8846700242dd40c3828602bc2d280c301a208cc16b8af3075e0bdc0d2863f26fa20cc99a8157174d08ce0578071001208cc2ddd3bd106e20cc25e877f059e1f7415482ad136a0f041f4c0b90b7508ce6498316828717247b6862d0b49049607b862d244d037e037823301be1a041f040df846621943fc80df028620945208125023616b44b785f50d7601ba119c86500de0fa40e6868d07c23494838860515aa08cc15a8b9a8d1b21940e6806f032621940e6823f0c661a32347ca130bc6433450c468da99e519a340c6490d7519be56a95771b5919a6092811b0b5a25bc0124089873e0222333c32506b21924205435986b228622c6c1cd0ff2147c2c689208ccb192484b465f9eda48bc2cb423f8ff20c9411f46599426286420b89c48ca70c94092811b0c5a16b20fdc1fb1541193e61889e08bf318a43fc83250a4a17e42d44413882626d2325d43713a514963fc83250a4a16a218ac315132918b60128efd084d189e3fc86270f6918ae31f94e48c4f2c5451e462595e601ba292c7f9064a14a429285a48c4703845944621830a271230fccbb13d9187659d8f3110651816324914e85630ac41f78bda8bf30d1429445f7868a00922f6c4d7106e279a2a6c4d7196514de3f987eb1aa9114e2f18e9286b3114c4f3955d06b1114e19286e308a60b246b18a1e88a7284c56c8a1d08671c4c00a4359942619e42ae87df055a178c4ab86e3086a01cc1ac89b11e4e0654388871d0d2e28f41b98ffb05aa3fdc76f889686b3178c15489c5055a284c33c83250aea0d640c786950d2e1c747fd8ff71976000a1acc1b31426255c19287f30fd61fbc0c681f308660d6425b4435859214da219c679064a1b8c0398a3d0e221bc437b83f302022c542f341f9859e0b5462d85e30552063c4d881f913890dfe33b8771159507f60a0930a820b2b6441787f90e224b2c66a832507c228f49cc810506e62b4c4e88a0d08de29da082ca1515e61c9c394882f0ff21c4451e939906e6274457582ab06fe1dac3af88c7020a07f21bfc2ab059e0dfc1348d29206e2bac2e844258e6a1af21dcc63b0c1904661dc811886370c6c87f87c687d31fe44129235104d0f9e4ef84fd0d250f4656986290ff2147c3f987eb065a0bec20d875d1dca2a4c2a6939a86db009454d836c876b0f8451e83250ff20eb43a380f7043614b41da8290873318742d08916847f2094414823f008a109c549882086f30e340224357868a1c321a8c0f71c4d0bae10482eb076a0fa4ae04343871a0ed2185c6130c1e0e542d088e885a7183c72d8584858b1ddc3ba428fa5d634ac3ba883280230c2c00842818e0e0d1401942758ff6093a136c549050245da11ac5091a5618320c5c833031619aa106c3cd079e1baa0cdc29b162a217c0cd41df8eb605c41cc86fc83370e8c147401194463904a77819b0022270414d86d503be2714257885d026e0834388874b12b9083642e829b250e36ec94641df841a077c720819b0022270436a8a2305360b4c3b287d11bfa1de41bc88f083bf08d40cd8011138253bc511871113860d0c0ef42359c82066c00889c10daa288c14d84051fba1fdc3a587cf0a5604ce3b28cd48023004409982c4838b3f5c022834515a504ce10692830a920c845118405095e04cc4e18601038a36fc89b8d630ce618ec395889282670834941819b1446091c2fd831718f1043607b84268023083494183211c8206ec5118405062e31e4595810d026600420cdc275033608d4a18826d041a4a0c1ab83211c8206ec511830306a2012e1d7804a86a308d4162d431062e20da025c549080a047c63c8b2b02b20434099843304de) (ReplayFast.packedGroup 6 0xe425780f50072015c33b810880af00e425780350012032402b80e7201d001633b800481cf00744e984af0aea0ab40814005800a1dcc07341038c6a317c65480891976040a02bcfc500ae0426155848e80af3f142578e9313a2255c25785750fba0ab402b885900f22dc4319837318be32a4044848307e63a74052405793a2274ca0f87130ece23ac607805681cf15240b2837f0319032601a8d070072403c25740878bb6174c76085ff01cd01f61ba88ff06363b5429d82cf1196017c186404d93be273c506863501120aac5e1837506ce0b3c7ca8619113a02140b38bd9022100d601a807d010e1fcc3f58039095e002402680c913be26f48eb8ca918be45d4097404d842204fc1f782ed009a2b1433087932482297c0a5849108d2016c18082fb175206cc19c86dd1d1d032601c84af18be021c01c855d00fa002409f84af01a204242a680c91369042624980730ff215d41118635195219dc32380cf09163c6c04d871102be20b428b83731f0503464f189c1195204bc1549174806b021c3f58039095e04fc2ae8ca9011a317c03e84930fe60cec2ba80d101fa00d450691d7157900d67e281f90552042401a40fd895e0fbc180818317b60dc41cf834d01f9042631a848b02d5034662f8635141e278c50a808912ae122c55e82ad0c32153c2ff856480fb021c0848211007204fc3f987eb0aba12bc00482570c3e034403e89d881a312bc654808d18be18d42ba80d10cee033c8e181a5095633dc4db4257895e07369b28c5e82133f1401c813f095e4b5430f86350211063628b86730ce2180c2bc83b8830f180c867415f8e224602093c66d0cd602fc2a38516819f16e424584e503fa057c59740c9824e04ba043c039001212bc654808d0ace04fc3fc808713be033c62786470ace26f48eb917522ae027406484b50fbd033e7e287bd0fbe1b2c15391d7034a47c2043c039031a033c04384930ff2061c62784af0ace392c25787f9054e0aa40e681a70b52163432f4187807212bc2b3813f195202342ba8fc50fbe0a9c15481f90ffe0fbc2f98187060107e64df936b0381063601c84af010e033c09f89e3011204fc50784af0ace16e4249833b0aea19dc24587df055a153c30c85ff0aca065c001416ba2ae027427284d082cb1c9c60240cf807212bc067816193b2135c66f40cf8072021c06780d113d9033e01c813f010e033c15a85f30cea042625785750ace317c65480890fbe4d9415680d10207191c24584650135034666f84ae819f12bc2b3804f27d502260b286031695021e2218039811200e404389e72aba178c4eb8a1300de2f0c06783f10649033e2f1955d13ae279c1ba82cf00e20f5c5e1806f0f4251040dd83f11e460dd43fc857510060f842d485c31336059c7a58ae1019e2e241d9863d0f8900061928ffb0fe61fac0008273106e34d465983af03664792043c039010e2b5466a94db01a203d672a89c681a3095c37f829118bd021e01c863f0112200c41b8d3529b60b5c33b80871636271c155876b1ce22ad404cc56b0ca9021e419876f106e12f42498575078230a404385eb015e22a40528f98810f2cec07a8989121a244c0b38e9b013100e604484930ff215d404383251ff601cc06889e72aba284c0378c5f0072286439d882d017a0dcc3b2950d03f223b40968f95231e1652068c0871ff60cec000c3250aba2bb425e883710661d8c6d68cb30c1a000432a8069203d021e0c68a1300de1e844f38089092615d4081856718be18d401c8a1902120ad4323848b0cee01bc3d089e709261f7c0e682ad010e19544cd890f02ce034494e41098c6a317c2b38493138a56b415485c30b1a0f5c2fd8b4b21f20594288827d09c6174a01ccc5f0ace1e8450986790fbe0ab4323848b12ae195430c890f11ee0d8c01c854b0e3a23ca081c9e70aea200c1f08103010e266c0b38161138a0ad408483af21b605ac6ed416182ce0aa404b83d702c2033a0e6c1cd0bf6349440d85d7041203841b7418d831a0b5656a8cd504ae159c6d681fd0d820292000c001088e204a148c67701490636044810702064efc15a8aef021105ae1c380ce810f1fe42e1851f0b524904043862682130f843fc810924820e7c234851f17dd04261f0862701ee0daa083c3e10ff20734432873b105a08cc920410387c21fe4319842701ee189c1ce924108d21aba044c089064a041c08489e72aba178c4eb8a13020601ba084c66f0649041e0448ffb0aba041c5cb89f4820f02247fd8325212e33542ae8b97174d037e4b7852881a317fcaeb40cf8cda3a6c1cc408981be022406780d113ce55742f189d71426040e1ba83f11a01034606f81030e76033c044800919aa2b54aba94db04ae20c4765892b07e20b341688373021e28f42fd8d251e760be410a8380819f02243fc83e1019e040c4f3955d0bc6275c50c8a1306ea19e479093110fbe0b3c1b3844f12de15ac34980450e3a18cc76f816a819f0f8404480df0ff24c7c39d8a3d06e6347c33483a51a1208c411d84730b5a169403885c9019e03443438a5d0f7207c41398c8d00120b52081c62b011302241f08103065e0f84692839d19aa2b543b283af020d040e0448d25042a0f842fd81091432284c33c86350ace3a4c1568b290ba619b408183f2821302241f08d25073a08542fd87f919aa2b5441883af0522))))) (q (q (q (ReplayFast.packedGroup 6 0x6a63a087f7104a2b0c09486830e121c1c1188a9300650356037800101aa276c4f189df201a069e4198d390cee19143218835174a0b6412982ab1121068e17f83d2831b4fa4436941b070e0a5206ac06f177601bc3b7806f00023ecc0af86e3141e1e0c3c2883d266a03520b5c7410e121c1c0be945b0b95057e0af806f10ca064c0b0816a82bf3f1403792cb0002057c4ed89e113c6277c27e83e7031a533c55082e718b223f419d82190a4d057e037819d02be2ab40b28a0c833b30c450a418d9e6227844f189df138e115c5508d29206e20d41a3860d0f7e3a2a0b5c06f29da2ab40f5861d13a5059611181a3266a2bac30687910f7e0f4a0b0c7f71072167c1f68adc82bf01bc000847d13f5052e155837520aa2f0a09fc5e3157904be045858e822b255c2b241118ac2182487a410793f619e44fc41039716266a07ec2a9247a3c1c1fa862e81eb050416340eb8bc62e92073c60d0ba215e4134846081ab183446885eb0cee157c3ef80a501161164226869309d21352069c4f309ea30ea068c7df2c3a2ac2064c55f1ebe314c1008f2a80a3157c028409581ee00ca043ca41050101f607b859680e703dc929405795ba206407b85cc808f183403d8654806b30e46e9876925b205040fd4001806a1fe40048001095e01cc03e846d008e1d0437686831206172c2598de5098e2684384876510761984421817b07fe26d406884d7138e159c4118086808f01cc00084af13c219f40238073006a000403e809513c627843b385891342137c52a81a5244219f419d82b507de0d241b4833900ae15ca03ec073000205842574073800220bc00480350ff201cc03e846d012a03243a086830b9612cc6f2818f0e121d94330812d1786274c4cf827f188242240e18541035206ac4af80d2819300d40048001095e01cc03e809501aa1624236868901ce0aac1ba8bc3059e01c429185c309b23b543b3867d157a032c2b780c881cf27444cf8eb30ece022461b82ad1046178206aca1507f6274a04ac049018e1d2c692823b122101f60398001001201f406a84af012a1c3a06ac4af05561c3a03ec07d0002007412b407d80e60004004807d0f4212bca6282ab012b0dd40268039059e18d462f8f950b2901f60008009006a1fe403e87ff04ae01243a581e50b0e162c25c407d8002002403984af006a15d4683807d0092031c3a589250daa035203ec9d3142a192c03e89c080e7000400480350ff2045404a846d00e61d0434180e90b96379441d86611086063c0bd80d101ce12e418485c3034e0dcc3b640e7822a03a441d82b902c5034615a9367060101ce01a809508da000400487f901a2039c3f5924700e6063c25c882d0b860dcc2cc9207064d039e0688035000204fc04a8589092612bc344880301ce17ec69282150c6a159c0448fd90c8e19ac075854701ea26ac9f7892f0ee6310207ac6350cd6151c62f848b011219f416d83f681d728544a8827c81cf00d423687f9105a3dec2d6839f242d034601a8001027e02542c48115095e00243fc88171032039c2ae87eb0fe618d46548c5f011a03f406880eb064e10449f3955881d711b42e1875081cf11b42578f7b0b5a170c03882b1064e0aa47598314812b00d408a8001095e0024073874101d2210c04a855d0422139c5628635098e03842ed40e98e8202f2073c001027e00d43fc80eb01ce1fbc9238073033a20b4370924108de1ad2073c03500120004075813f095e03a44f889ef063219f407380cb0bf618d404488230cd60b6c2a383f681d303a400040e78ff2039a075c13f067603a438889f113de0c6433e8a7f0a8e032c02b8a5481d332ec25740958d0604543fc80951a4a0e0c41d8c0a812b1a0c3a087f9105a0dcc920846f0b5a01c421240578e222b743788101211622642b24001801200d43fc805713ce02544e382ab23be03a44ec800108da0f2c98884d706e63f5ca7240e99976015c04a89c713ce002469491df03760aac01a83e101d21d2c36a8a3d06e6164c7b182cd0bd6063c5648f4f13c250ec60383c7035d03a61f0803510ca1bb411f86330c39025602b89e7006a0454432874b012a27649af86830c9d025602b89e7012a335456a8c230eca0ebc52189e0812b015c01a811510ca1d2c4f380090ff20f841928107105a2784a1d92411ec6301c6108c1304a6050423785eb08fe03d202bc03500ae1d2c3e680e9006a015c3a587f9012a03ac2d8944081d749ac387409581d200d402b874b00121a243fc83e1147a0dcc68f809513ea275ca208bc31e4606ec36a818f1e9e194c50c8033090609dc10a915f0bd5025607483e1006a015c3a58a3d06e6002431f8521167627247ba8d31172e402c7af856b0f0621c404a80b881d300d402b874b0f9a03a431a80eb212e0cba07ac08b077503ae31a80eb18460cba075ccdf13dd03a601a80570e9600243fc83e1064a039e4168373248211bc2d680710d0a109202bc03500de2194376811500ae0edc312405793a2274c3b48cd510660f84319823e809b03a458b40398766412201ac035007212bc2ba800900ae277c4e782ab06ea013400e8a0f059e2f0c7918e9501ce45b45ec822704320ecc0b3824906a6170445180ea81cf2f0c257863518be3e54283859507663e72064c6550c320bd4722404d8072015c01a8009095e15d40264057806a) (ReplayFast.packedGroup 6 0x12fc0b141af800e0aa400089b90556272c1f787ff054e12bc52a81a5096d029615587db0c8e02942f5895f0d9e2b2475581ae83f327ec0fac2e91579070631d80f10cd906363c8895f1d7d04be34482a90233158407dc2870fbd034e069892f070e23e2032c0fb0012001c2578001100604642b0811100ca103c4ef8e5714c615fc0e08677111e1ff422c89e31ce21264097846680cb001c25780090232158407d80650bfa07540c6801d00f228347e286331ce207ec55e41e58bfa15842bf8635172e3fdc1088878831b12bc0ea85fd14c6283c05f818d0dc615842fe857f02220a1c31a8b291fee39c4108850f0ba5063650785610bfa15fc0888a0d0f7a3f147388abd14aa07ec72d8135231e0632032c1190012001c03284ae8383001c25781110ac201e433b86330fbe0aac15685fd0a06153a032c1110ac217f41d381d514c615fc3fe8bc302ba07041eb8064838315842fe857f08b21514088808b00a7014c45889050c6e04ea0aec111022904660008007105e0ba40008d8b01f6001c0ae82070231057600080070012276c4fe89f9095e088c00289f90446362c257863518be0224067848b1e36163c04580ec828f27f44fc89fb090e0702032c11100ca156207dc0070002200c07d801d001212bc0ae814713be475c4de8a0f0bfa075405f917514c617ac0b5cf070c5d051e0ae81110ac215140a3840f136a0e9c2bf82a90cee223c0608e7108cd051e2b0814682bb26e46c582ee828f01943ef82a9138217f4111815080cb1f6c2a283d70cf605b403282d081f7001c000882f05d203ec7e287df23ae0aa44da89bf062e494408a40fb93f626e407d89f8823339c44e540ed9b161f7a05ec7df23ae0aa4156936b0499024e218820a80ab01544dc406f93f627f425480bf14aa032c275863b024d015618882e90c6a098c62f8ca901122ca433585d3013a144426783f30caa1a843068119240a45b40fa88b304e208ac1bb80ec80a7298c0ae4007800e014c03780930e76000405e8a010ac217f42bf844f03ca1fdc34186b50b961b4c36a817d2882107c0b585a70f7201540a341e5940215842fe857f074e01ec4f381d5142603045e1863502bb15842bf8459114e032205ec00100a601bc049873b0dc618e44198765017a08040a5c5fd016318e42b082f9042215fc2e984bd0c9a110448d40078126001c341805300de000405889e7140227142b085fd0afe113c2e5815d031e1b4c5c3816b06e60862058c053000202c44ed840f136a158431c8a63055232c417c87df019219fc45340b180a60004058926b03f1014e049806f02960794139805283cb1fdc39d85b080a7000403780930296016c00487f70e76275c4e389cb0c7e014c7ba81e484331ee456141e59396068c9ef82792b7e084411e848b0da618342f5808b1e9e15e40c790e48297001c0a589df00de279c00086771852276c16b87a10bda135c053414b80de024c02d86e30f420004401814b1402284c4eb80090bc60f5c1fe8375059e01ec126887505d2395a0a5c06f0126016c0008af3076e536c1df83c113960024072c1a30cee30a411d85eb01ca1e4202dc73b0186052c1a2805a829749042cb40d581aa109c1f68032800f000400389e71402284c4e28311055245d403a400781261b8c000800903ca0b746838219000e277c4da89c70cee0b847388d291ec62112003c289266a2bdc3c2860d000e231c0a541e58002024c03781e513b6277c4da82a904620f341e7823b8cee3d8c3ef87bf0c190796049806f0002002499a81e504620efc1de8f630bd618344de81a30cee1efc3c887df01cb065c072808a84631cec41a87650179001e4d989cf062219dc89d88370c8619142aa86c70bd61e5400387df108a437a003c7dd22fa001a10cc48913710846307842e827f280450c8561027d08064ed926b139507fe31a81fb8ac2174c06484cf011622c20fcc5fd0c72101c37f80eb915e03262b080c88163276c8b389b8812703ac00089fb13c2286403780b10e961fdc31f80091f6a4944246848b090a27bc7ba8053042217ac4d5808b01261e42075c67d186207e40758c3103f207ec4f382d700de02c43a587f70012068c11e82011f6a318c24589f5042226c487580530c1a17ac04580930f2a07fc2bc40539fb23dbc02942118da61d2c3fb824e840308f40d1833b0c8208044d890eb12be2e9415680a50f2246cc1c38ddb017107ee0fc80b100de07ec4f389c506220aa48ba8293138a08044d881ab04ce16dcae242018e9616ca0fdc1fb09ae4efa0fdd3bf168a0c5a0fcc001186228020f2cb43137102c600080b11402284c50c89e70012068c08ac11512ae19e43d787df055a22242c182c3271903262c0857720b502c631f80b118422782058c63f2b3618fc000806f0f423f1455d93bf18423dd416b8d3b0abe08f46318e5700d34cd43ef83c900d219c40b380b8814f12f42af87631e263ed43ef8e570c1a224415980c90172029c1e480b10ce10146695805082bf2114afb411597ce045206ac38f0a3101be0af886500de000406a87f70e822b0c412812903521d940f28cd502c2271c1d291df0476080a0f2c86502be03540d48765000200243a087f7104a17ec561812906e61a0c037852119aa334c0b08be913a60e940d18215046208ec2d382030f3a29a412186bf21e5)) (q (ReplayFast.packedGroup 6 0x1fdc7eb807d06e6028201dcfd7031e17ec01d85ca8177024c01382730c7220cc18780eb1f65024e011806f017601bc01187f70b92024c19283e1028616a2049ccd50ed215ec0c289be80df008c3fb80010e821a0c036846d1bca1c243b2865d19aa0c941f081c4804f024c037863f004d015e40b805680df024c00881bb00460004202858928ee4b2c579806f006a30e2049c023020a3374016809301a9049e1098fd6820b1a0c3a08001096601b203fc9b71de22722039c00107361fdc0398426804f009c000406f8002041497440278f1638740b680aa804700046b58023004e0cb41168a0f05ae1014401806f135a5554139829f032a0e6c12c81eb02b212f441b8e9b160622442338ef30ec501be6b5802305ae06ec0938d6b0002008c013832d045a283c0da86770fbe4fb42b387f900da07dc1f0804b00dd009e6b58997141e008c000840510060c8401389ad2aaa09cc0ca890701c23db40258a15273e4e3438e844f08ce1f7403f89fd0ff2199c2d685fb16520f8203fc07f0229009e6b5802305ae06ec0138127a72e4f04a678f6304a6050449d4027800235ac011832b045a265c50786770fbe4fb42b3855d1ad6283c33b8c290642461c011800100da2bcc09383e115a6009c23483ba824f15ac2b3804b07c2274c51e8ae10ed61c442da410d80020f6488a406f8bf22b4c1d6405586422652027c321131d012e000804587b20e6c6c34023821a008c507804b142a19e44e08001073601141548b13142a283c22883e1147a1c44027844f1c11013e19283e10ff200040da85a48097008c50789c100220aa40258197005a27f482e89ac8097159c027402380aa008c6ec8bba806b152408f402380aa01140578035067600040088023024e04a40d7402380220cec2ba817900960f84192806f137e2bac011404b802249dc81f8023137d00d602a833b008a00440258035137d012e19d800105aa012c055812995d64bac69581288097000419881bb073602bc3fc83e1064a2bcc51e806f075e012c699836d13de170c28984a680ab01544de81a7135207263b783fe834f3374016405580220cec000840500aa07240cb89b90ede069a0e4c001080a49dc0e84055808a015419d80af19ba065c57592eb1a560724094c5d10c1a239415487bf07a61f7c094834083932694011d2eb0002101440182a91a5606545cc85d1240e043c4728395044209a401181c90f663c4424d887280ab00b4000833b080a49dc02a81d18c722b5425e8891027a32a2016c001073600b2075c63901d501569758001055234ac575860d00aa065c8a880aa81d717f469580eb051d05e64d58c390ed205e45f2871315d618e460783d4835f11e44df41a3938206144cb41978ff20f8403e40358e26255c01a416d802200042028803187226fc4ca82a904be443453c92ad044a0c2c18e4045808a35ac73e4065844a0c2a016c16d00ca01f43f187e50fce075c0c684310bba00b41c18086831b0de421380f90081035631f944681272eec150883122e100b603e87e70fca00041cd802d01ee086c06a838d012501960b6807d0fce1f94000881114820784032821b071a010203ec001073601f41d6416d80020e6c1f6838f148234dc01941638c7e1e2a022c045021b18fcaa040458ff20004008810d05aa0f8419293990572067402289bf132a0aa48a0863f1a5e311441982c508920262086c001073619941f08325076a043432b40df8ff20c942d280df0b51056e4e081eb2a7d05560368000824f049c4fc404f809e270203dc45f1e56111403d884a825f1a7479589ee82530004202880300f61c1416782250729049e4fd80ab270d03ce4fc923d137901be61c81790c6615b2029c6e90222151415487df0cf605540cb8729059a0b44382869b06fa15f4317805280cb00041cd83dd10560dac0798a4080ab159c3ef8341013a4732022cc391ba618cc1d7804520ce3932024ca4513e9001e55e89fa8003001c257800100de00740938049136a276c4f082a907f10126037812700ca001c0638049025217ec1b9874b003a0024257882f0002130c2708d1f06760ba402a81a303aa298c0978abd059a056c4d58c5f09162232097c2a9137e0c5c0fd405580aa27ea093c065000e031c0248129095e000426182071a3d032e55e89be80df001c00480650fee1a24257800100de276c20789e30ac20e9c1e98a630afe113c06589b5024e27843a085cb031e04bc166837301c6271c20e837d098e3c1c0b687d50caa396c31d86b0825f019400387ff095e00041538162824f1d9c63d8e5b087e186443c8571181d032e000800700de276c032812f095d01be00380650d1212bc03783a700f60792037c001000e063403287f7095e01bc3ff80cb0d060adc25f87f481c70fbc6c340cb8002001c41781f880df00040038009031a12bc4dc917500de0b3c47f80890c6a191c0c28f9503a101be0328001000e12bc3448009031a45d403789fb13fa0dcc1c38fd70bf618d4093406f93fa1b8c55e8ed50ece4f9c2b7806f019617fc071418d800e0024257882f054e1f6c15482ab035e068c1d385fd03aa0b040ff8201031a001c3ff8065095e00040b18a14840307542fe89c1031b02fc7c1818c83ff001c25781af03aa17f415581fe835f001c15482a700ca12bc00089fd13721ffc0d789fb02c7) (q (ReplayFast.packedGroup 6 0x420283e10b1227d42a485e71eaa29fc8bb941b1e061c4443b939915c2275a006c021001a26c400a9441138a03a43b283fe801b007c00a86830e8200844e282a900221fdc000810506622804011800d01fe049c092400d8e8200043fb852b004204143418a1d13ea096c2a4800d01a9008e50e85610bfa15fc22786b50dae335c4fa401f802a00844e2899b007628040c28092802b008450e8a130056008401180150096510200ac021143a284c0298a010002008c00f80650096178c03689f5002e0ba400a871100de17ec03887e30fc21f943f38d1b04aa01041c692d306f101c6000832d0a5620b434380ba80df462c0a8406da07601ea032c0af080a04442fe863523163bd2029c021143a284c01587f9003e008c010800100ca0f84192804b00a501960108001003e008c24a8c5f195211ec0468065008a5102032c7f9000201b40fb85c307a20eb437985fb02b22d2a00fc0211426287401580211336007c500832100462874509804b0bc601c400a401f80422874509801f005710cc50c401f8ff200844cd83210046284c50e8001009651042f1801f07c20c9401580150e2220b41dd846915a500ae1f08064803f266c19081bb0496317c6548677230e122c00f40238042287450989c5002200ac50c93f900de008c500903b0229008e5098a1906b21fe4227903f0e260aa40008405082e0f842d293110b8627d42a4845d0046044c157406f8042284c0158a19143a40fc00889c5133601bc5008bb92a9204541e987d70f7e48da037c0211336284c0158a19143a00449fc844f12ae40fc4e282a90aea1fe41ac806f07c20eec2d68f6d084e0094296922280df3b541258e8b0ade203c30c858f11ee061c2a4846280570084509806f0056280450e89c50552031203dc7490fbe395c03d402b8056008400087f9032e0c941f08053a88205540fb851f15a6195a015c0af004228744e282a90022200c02989b104e606545cc82cd021e01f450080db0a8a1c14015407d80422714154805313622e640088195059a043c05785750c6a159c7ca87df010a19ec26940538dc6008450e89c5002201f4500856100a501f600083310dc60084202808f0c6a32a4046832f03ee170c00b80dd02b210ac33685fb0cad01be0108a13138a266c02b806f136251044b18197140101c6040853321a501be0108a1d142600444cd8057005a275c57089c5055251e41e28015051609a2032c5c901bd015e01086211335008e2a482a9181e1ecc6dc931d10ed0086011806f004235ac0ce807d2aaa00c63fb80010e8214ac0138557103634da013c0010fee1d0429586831fae2b4c1d083a308360d1404395891942177429b8378804302840378027015e008c0008405006227f44e08d2b2276056c02b85fb00ca124c0f58f3b0cd619b41e48021083101960188023004e02844fe89c11a5601bc89d815b00ae17ec2ab8f3b0ba208544f881eb13820aa4775866d0aca020c085952c80af270469580af0fee0004202939900ae2b7479d8101083207ac336405793820aa400887f700021014401833b07364e6456e817101ee04ac038952d00ca0b42018c0b102c60284058806f006217ec2ab8215155a00444df89fb0c7e0aa4335866d04be03c40a686be806300041cd80a1006209cc058801100de009c01187f7080a200c9cc8add00ae04040b880f7137e26ac4fd812b055201c416782d103220c2c1ca8a630b0214bc47340318162058c03780270002008c01880ff0aae005c36b8331016200443fb839b02c24e6456e817101ee04ac0388057137e2b5c0c781f103da108c5ed4031837602c4000840500621e2c03f8035278100c6000806f004605840a18557102e068410280308287000405080ab07360cec00881bb016201bc01380230fee101440193990e222b7402b810102e203dc4df89ef1cee04ac1548c0f0f6601c41678777044221dc185845b0b09015e0b08c391ba618cc1d78056816301bc011807d02b6008c037807d0142009c0588273133e07244d9412780020dcc56982cd08d60faa03ec7410fee000403e8557071e03aa058c68300020cc405880ff0dae049a092c5571fad02c601680010fee1d04295868304b601fc2a4800d01763f5c69b8556801b00340ee832309450286037802700460c941f08fbb0d5a009c011806f064a0f847dd80930142078c011806f0126000420281bb0b124b2c5798833006a51da050c3e1064a1fdc9cc812515b9024e1f080011fae2b4c2378345083d01be31c94cf19ba02844fe85fd0dc602c2013cd6b004e008c049806f02665552037cd6b00de024c013802302520672049cd6b132e008c77789fd0126064a099c7f70002241c15a810d01ee2b749cc82050aad04a63418001065604a436b8f4f0342049e2ab812682531d0400087f70a561a0c00d80d581763f5c2ab838f08e20cf205dc00115a610a41ab834503063fac0f3406f80de009c01180a107c202ec29292cb15b60f8419287f72012109a05dc3e10002120448340a18c7201bca6740738002172c236806c804f009c0398e7c80770204aa4859b06e600ea039c0270046024c0ad81a3064a0f84ae5807281270414aaa8197026603a2013c093004e09cc050863f187205b44fd40a18126009c139802300021d0405d80a10aae0e3c06a80eb8d060bac1c684c48143) (ReplayFast.packedGroup 6 0x133c45e4015800e0054016800110be1fdc3a58019001600340188337004628642f18eb28063001c00a802d0002217c3fb874b0032002c0068027097e2b9a016c7f70002217c561931f0bb22b4a013c13f0047477c06b8cd4803335e400040158002001c42f801907b2241c15a810d043a0054196919929f5006600c80270002001c42f82d7001a00b41f287ff23da2b6448482fd0ace1d943c7812d1f8a196c01187df0c620ab441191c31582146a016c68f001a0004202863504e627442b38cd5106e1e043bf81fd11210066003800d095e002c00c8020804f00040038ad9003a009c022802b8ace007c5098a010bc617f460b80830d16223a00fc00d00021014139801f1395009e003801d001a016c005802184e6016200cc00b0fc2000442f839b07b2241c00a80f701f20cb458a81730a8610e414c8556801b0004003800d0e961b5493187f710be0a6c00c855304a10036003800d0042009c0158567000200b414e953c805b0084003800d004e1964015c00115b2007450085fd0c6a3214631819f13e9009e010800d0002001c25788d3138a2b640088a01004e28647aa8074804f12bc000800715b2280401689d700ea06b41e18afa80430034003800105360cac018802b0ace009c7e280070042114a018c00110be01e41f28d6d05f9009e000829b10be2b6400e8027140254342fe83e300ce040a015c0070042003400084af11a6275c56c86770239007e32485fd15aa0be425e80c9082a22bc11a400d805600c47e2801f000e00040068ad90ace02ac3ef883d23ad00362b3800c805700c47e2801f105e0004003800b15b200ac01d86d9229500ee000839b00161f9c3f2829b10be154458a881d043603dc5ac85e48057341c02c802b0fbd00c6000800715b21b8c00f80310ace00340a580aa801b341c725800c8063007c000800715b200b40058059005600b4003800b00b2007c0008d0715b21cec14d885f00621b642a9819f15a620ac2fd80ad078e2122018c7df0cee18fca8b402b9692345200fc007003e00ac018882f17761eec41e8754806320bc000803117761eec05487550ef2157c097403180161f9c00087e104aa1f94195829b10be1b642a9879915a6066c5a9843d0eba354c6e08b59016d002e000885f001500ae003800106560a6c42f873b004e1d94a868cd507c614ac21d87e10fce0512013c73b00020a6c42f87d305e237f434390b880430004195839b07b22d4a00fc00115b2001a00cc00110be1d2c6f3850120c50056000839b036100364de8759139d002e2958753162a155c5b040078002003442d882f002a0cdc3fb8247000e0ba40058027003226b44e08abd07fe28543b281a88017000442d83e50ffe0bf442881b9001610043704019801a000400a8007053e0cdc41782e9048e17ec3fb8689095e1014013801f2952044477780cb0c6a006200fc00d000e0a7c00a800110b62b0c00581270dc100662b0857f18f208440104007801a000400a82470fee0cdc417801f05d2009c00389c113fa07ac65f8997280a000419b885b001606a4330820303b204da003c00d002a1fdc0008247003e009c19b882f05d200442fd8689095e006431a8006804f000442d8d0707be076a003c66b0a8e31e420280071dde04442bf80cb004319b40e08169116e369c2d740198022000419b885b15860ec410183731a0e29f200ac0190002003442d80150ffe0f9442881b90bba32b200cc0210002003400a8cad0ffe216c1f288510a6a1d94257882f194e2ce410b82e90cb60064011c9f9259a264a00cc5c700321b7431986771622470c23d81a5094a0c0486395468043003400a801f800232b43ff885b07ca21442ef800110b60cac1f28297195a1ffc42885350cc239a410b814902460bec959843703121c3427d8ad2802b0034257801f13820aa45078677002a2aac4fe401f802a003400f8fc5095e00842b083d30179008624381470952303a00fc001095e20bc17483b11a0e03b407d85fd00dd00560068001194e0b7c6838fc5091d00360108015001a007ca208133003e00340109441056a04340be8001073600543fb8023140215842fe8eef0afe266c227868504b21af40b88adc8047007c006802128820ad4086817d03e6000448380e1073600540398a190bce4b3c3888a3d0bf62ca200fc00d002a0084000801f004600ac09989d7006203fc2ab82e9004e125c50c403180420054006801f143a008c50081330bc6275c4cd81290642020453c910d1432179c7418abd05a608943d78564805700c4a334023812600ea00fc021002a32ec4fa86d70b1228042b085fd171613dc4cd400d804228744e2800d1432008c015801f0042003450c89c5002a1fdc50e8001080a06ec198804b1402179c7aa8a55034a014c4fa80ff0dae005c2ab81ed03de063c137920721f61eb2029c54922ee3c0c136941b11b621dc3d783d28097003400a802100771624a33402b8042003450c89c5002a1a2450e803b0056008a01dc2a902322802015c021001a28644e282a90022005450e858913ea2af47aa8c7b094215bc0788264803f00840068a19138a287400f8023a7ce26c200fc021133600344e280150d1228740dd801f14025524040859b044a179c1698199117e23143d783d30b39007e0dd80570042266c0068a190022271400a87f7143a)))) (q (q (ReplayFast.packedGroup 6 0x1f600094b680f700041aa407980020b2203bc0012ba901d6000945280e700041cb40718002375a037c001275901b60008c4880cf00049fb406580025262030c00129c1016e00093608053000401440598002285a02bc00110c5014e00089c280a300044f2404b80022662022c00113fd01060008a1a8077000450f4031800227ca016c0011421007e00089ae803300044ea40038002000c508801f141e00642578015226e1e7c2d088b3006e1804012cca9169639b4594401f8006006400e8fc5003e123a011c3130fbd003e19280c3001e0d0c01240198002000c5088a130c7e2eec9ba8037212e273a007c04301864924ae3400b8c72002a002c043018648ca001c001001e12bc00385750cee00640118a1b2316000c4f280050112317c2b3863509161f7c06782ad1e36225a001c0010032008c50d8677001e12bc00385751952317c65d85670c8e18d4046848b0fbe026c15582a90e4e27544e180030ffe168cac74023801e255425740218262358a00cc001001e12bc00e822f0cee0062007c001001e00fc5f68001007e19dc95d90791b7e008c010400f8002003c0038575005a287c4f380371b7e4aec5c0843513ae17ec30080c3064a0094213838d057200c4ab580408063000450f803713ae0e2c179820f138a0dc41d787c6805b00048718677185200ec4f293350c1a00b42b48098801f0004018867715ca00ec6df92bb0aca01141648695001e2022022c59d125a163c33b87a10dc6008c3ef8ac102ee022a01dc67715ca4aec6148dbf048a19148d38837027a00ea021c421046500ee3d086711a6209f2018c001143e438c33b8c2918622bcc50b802d0aba159c2b4856b00622754061803b138634ac2758deb161900ee20282d7082a17ec2fb9232806319dc61486550ed500b633b87df055a000450f84cb0ec61652013c0010fbe39c415485e8803304244ea814f05de270a00ac72b0c15004e01b89d2801f0afc26487de8017358c30087110315001e0008007001627fc6cb84af0c02010a005c001000e002c50893d3141e0d3c30d8a63101601dc09a858f02d612bc663400b802a00040038a1b0cee462c00594b720761f7c15688890059002e0008a1b001e12bc01f81650015003e2b085fd074e04440ae8545017e298c2bf81510182116424c90830c5e0df445889050275002e0008ccb1436287c8e1883502fe20cc33b918b21c6050428e80e702be3a0c44840078002004c4ff80371396001c0138008800f000400989ff13f2001c4f48dbf20f21e84005801d14024aec2bc800f13b64cd444583bf1ec61832007c00113fe41e46df92bb0af223742c780371396101405589a52b4e40ac7a991d5001e1bac04582f9059a2014636401380021e840098a1100c600c446940138032001e00080070012004c4ff829f01560032009c0070012004c14f8321033e264a018c00110822842009c00700120044181829f002600be1f287ff1239004e00380090022004c003802b0c224352015c611057a08e2009c00105ae101450f8677275a52dc28488371ce2438c3b18890800f000400389ff13f2124c3d0800b003a280483c92bb1b7e15e400989db266a222c1df886116361832009c00113fe36fc95d90790af223742c78881006e272c20280ab134a569c7a9902b00263d8c19a864510cd001e00087a1000e28449e9861b101604e440383910dc611d444a40078002001c257801d0ac208bc4a187df055200c40a789c2800f001c00a8001143e2794583933501c9001e3d0802f095e00742b08fc50fbe12bc00e802b0002158450b85fd12ae0444003857e805f0054017402b8fb61f74015402f8002287c33b90e3005e08ec3ef91870c8a469c17c87af1d36184c2b2402f880a00ba018c001055627541d3805d05822022017c00105521f743ed802b143e4eb441b8509014d00b615d869680571f7c83c861b0a79009e055829e804715a42b588968043438c61490790fbe1d8c15482ad0b2a0cd42de827b0172065418f91e0803f00048eb82ab029e273a00cc015000252dc4f982a30cee034200ac67720f2186c94585630ac9003601b89ca801700044ff805d13f2041c79389a5051a37dc1c589cb0156276a003ca6311110006003800115b2001c00f802d0002217c3fb874b00320054683800b002200340108247018e159c2fd837315a61384282802304ba1b4c3ef8b9d1df20b3c6af87970b7e27ba011cabd13a10086003801f005a000442f87f70e960064005800d004d007e003800115b2001c006801f095e002c011805b0041008e00f84af002a00440068001080a200c0158a13138a26c41748a0114320aa40ca84551cae19e4011402b801a005400f84af00220004202880304e600ac4fc89a5006227ea015c015003e12bc01589bd28e618fc2af8c5304c603cc89d844b013a142445e402b80220034017802b07a60452017c9bf0c7e0142015d045032a0d72011c4670d29007e00380150002159c00f829d003a54f200fc567002a004431a801f1426271450082a90bfa30ec0178c1700563fdc8808f950676153a00fc567000e0054000801f06760e6c011837b0e761f9c2a185fb2261008e011814b13f5008e008800d00021014401802313f22694018c9b9020e0aa4ad388ef1e4d008e31c88330efe12f42fe8561074e416c2e982f900c2) (ReplayFast.packedGroup 6 0xf9414b801d01260a6c2f7843b00b60484039826b000e38b43a7400b800a0024000800500220f9442e801d01260c0c190829f053617bc1b9805b00e6001c025899517e6264a003c29b10ba05d409b93d904150006002800900220b5c1908001000e266c31f800b00ae2632005c005001630c402a400b8c7e0014190804b053e1b5414d86830e724d7c02786110315001e0008005053e0c84004801100360124005802b053e0c8416b800701562104037803100fa2e5a005c00500220024190829f0002006c02485c5060600ec010800506060044004829f00020124190801b0b8a00ec16b800b00cd00ee39c86830daa0a6c15a83d9054a5434051816f1a36175406e87e103961ada005c001000a00440048321053e006c005402b80762804174802b14310126002829f00220124004402b80562af2024c1b3043d002e20280370015006e16b80ad046e029c01080078036019a000c005053e0c840048011000e0164024899b0096264c31f86770506000484b805c80b30164509803b13ea19dc01b8cbb0506275c04e807880b30c8416b806700b24f3c02e8fc50505019e03780570061016601b840505ae016405e809c80b318fc4e48057860a055a024c6d90725010e02484ae800b010c002801d095e159c02b80532226016202bc7a100061a2400284af007a180431a85671ac634b41d485d309d22252021c005003a12bc021804980b2159c33e80268087001400e8093095e00dc4e8803d8c6a0982014c0370e1d0086066803a803700dc9e6400f860e02aa002c005001e006c710803a80371e840018689000a00a4007c00f000a000c3448021140200ec03d94410c36201c405822906e604d400d8a19157a1ebc3904021800a003c1398043080a0124033801f1ec60284371803d0296014c1549407075e0082024c005001e09cc0218405060d010e20287a1008a272c4d28dbf095a3d8c4fd80431372319489d8d2b11f62f542e88565050a22d430a81c7100e4cdc05a81688087101416b80bd0085003e00280030d12003c500803b00f63d845c089d713ce186c03f880b04520dcc09a801b03ea286200dc7a10dc6225427784f30cd615fc319855d0ac2006a007c7a1000600140078689005301244208051160e3d8c037807d00522d0c7da8c63106608443608068809301144ed808b26ee36fc7b1838b037a2c1c99a86150ba2225444e9307044e059c7a2400d801a0112021c3d90041003e002800f0156101402480430dc6052c02b806f00a612f414940578186184428a880a8093001400780ab080a00f4021c307013500f61ec86e3029600860618ac48037030c05b838d05721792007c405000a002c155803700de3ae4022400b93960c1c00c40058006002c002800f0076279c4d8838b101617ec30b86010c2a0c9451b8711003628648758721004227d413b85d10c8213245cb40218ff611b43698f850be216b200dc03b13ce28dc38880570d121e843718683036e22549af87650f4e0122007c00500ae002c001800f0042193c04d933501923d8c58385c11156006c57983bd186227bc242863f0079008602b80211ff6425a010c7fb036e1d943c68833106a18cc31c83af031a010c06191c50819003e0548002800b002c001800f007626c4a208dbf000a286433e847721d6008405889f5018a121413b95c5034a02342e880ba811b121432083291a62266c0469328816302fc40086d301621fa405f40058d061ce49af89f51976133419280051389003e202800b04e6000c06380c1001e026a060c00b04e603040018405018e003c7b180c9019612b46958313176d032e06484ad13de1214182863f101a055a064cc311355003e39c8665064a003c02180eb080600ca060c0030ff611b43698f7d001609cc20280c70192200405f8cd5067e3daca2280c0817f1fec05f40c98da611b420287fb05ae02f480a81810161031e31f899f106620dc25e8b1b01ae1a0c39c935f13920c1426688908143016466780a0818326fc256899c817b18e430080ef15a9002e00580030daa030401d80bd13cd030600180c1014e026a060c00b00061b54053864f017b28dc388827481532eec3158765036d026e0378c2100b1006e51b87110f99002e14d80030daa1fec005803b00de308441980590eca1a0c39c8f7d0fa24d7c22785390062022424e400b8536000c36a87fb0036026c05480c1014e03142d8800b0eb60c9405e40c1803602a400186d50ff63df406080c5943227d44e2867d090a054c1548f5504ee1b3c2b5856910fe13c432a86a91a6103063fd86d51002026c14d800b017f0c949ea40bd81ee100c31640a98b12000a04dc6d50ff602a401b89d71366272404d8f7d089e18fc442409b9a0e275c4d989d101ae20cc7b18db508ee191404d80bb9e821592054c6d50ff611b47be803713ae26cc12089d08037000c0548589003502c63fd8faf09f21d6c07b9232803702b4195829b0daa006c0f7817b03a502b61ec832b0daa1fec0ef824e814f1b543fd80a681530b5c20286d50ff600dc4eb8f6301422744053c739049d028655c8c2101ea301a04ec3250009026e4238aff0ba1000600084dc8133000480d40938002053a047c001103d022e000886e81130004af3403f800200fa043c0011995021600082ca810700049ed4081800212ea03fc0010a7d)) (q (ReplayFast.packedGroup 5 0x191c02f80b30171004e002801b0012000c0288037138e003e002809307de12bc1768d87158a1e4c038811b0962003a006c1ab07fe1f7c3b8809f05c9001e7838364800b0034002804b0642000c34480010082004c00f8007095e3bbc0228fe3008618d46548c5f0c8e14c42b3868301b20194048848b08da146c35e818f037e070a009c00d000a012c1908003000e12bc7778045008618d42b3868301b212cc0324007801a001a008c59d0b1e23140cc81cf0c5d003600684af0c02004c01b8dbf226e00446b14013801a12bc002800b0002068a006c001007e001400594ef1ad600044e0899703d63d8c15480971a56311455a86a705c9002e00584af0002180401b83a91b7e358c4058373001a00463958565115a0092006c4af0c02004c3118b088017000401f8d6b000200dc4e981eb08150016006800b003e0a7c0028053055206aca0382e5027a001c25785670c8e008a002c32d000a1bec25740058002002c002400f898a00ca005c405001a002c057800f002212bc300801c802302bc00784af0c0239040018689000227044d682a911f6201c6da81eb007a19ac2778894801f000401f8d6b1c8200044e089ad055206aca0388fb1b6a0f3c1e6842d0832183403585788017002c1f287ff095e0cb462692fa8017003414f8001007e003c0578405001635ac000806d03d60eaa005c0af080a0cfc6b58001000607aca6788330eca002a007c001007e1944006c0210022000c344800f095e005c02982a9001a00ac08c80aa805712bc2c88cbb006100a63038a6302d5005e00784af015e10143008017003b1e7c1d486350d6632a200bc00f095e005c01080110006000403180ab0b12073200bc00f001b0034257400f8042004400181bb015e0004202803f0052003c0438041003a014c567803105520f3c1e688330dae005c32184c10c1a047c055866314c62e9433f8654801f101405780210052000401f800f0042000401f8405015e2004008833f000606ec3fd8591064a00ac0f589f1036a2704a67888507562ccc22785fb0f3500ae6df91370ede2b3c5c88f19006a08344db4029800200fc0148061159e0102014cd07000200fc0088385006e274c3b78acf1b6a3c6489b820c80430cc4017801a801b003400c82ab0c6a159c3ef8cdf0cee00c401682870b220112006c001004200a436b80170b2207a40064021806e045c4e7401d8002010401f80810106047c04c401b800200fc003803727ea18fc205400b8d060f6415a8d490412002c3a1842108de0d141ed850a8017025491940078002001601f808700de20ca000c0050012002c0028001053e0014008830310ba) (q (ReplayFast.packedGroup 3 0x276a005c01b000a014400089e30012288c89b89b5055236d42578f07002a000c3448567000e00344ec89a1002216444c54009803612bc009800f001601142b0801d00120dcc1ba80e300310026000800b0082004c00d84af001e011408886470ac20074002800900061b8c34487ff05ae20bc010801907de023c3b28661025a0ccc06987db1f060292010c01b095e001400482ab009a00e47838047059d007600d8001010a01dc03a86c5004d005e99f84ae801f004c002801b0012000c16b84af00021fec007800b008200641ba82ab0ace0b3c02187df0d060364841804d0072063c35e844f08da00c40448cc5093e) (ReplayFast.packedGroup 2 0x9000a288c00d84af00160004007804500a6158415491750c8e0b8c07e85ea800300140048a230006006c2578001001e010402982a90086159c00380d90d06003401884b3003d003e00d8017001700140048a23003612bc000805113c626d415480151b6a44dc2c7800b0052))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h48 h51 h52 h58 h59 h60 h61 h64 h81 h90 h107 h112 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u44 := (R u60 (R u48 (R u43 Z2229 43) 48) 60)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3050 u107 107) u115 115) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z4122,Z1032,Z1032⟩,Z1585,(R u48 Z2332 48)⟩,⟨⟨(R u26 Z437 26),Z3353,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1184,(R u43 Z1751 43),(R u57 Z2505 57)⟩,⟨⟨Z633,Z3661,Z633,Z633⟩,Z1374,(R u70 Z1946 70),Z2738⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4013,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R u26 Z1488 26),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2821⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3203,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1071 6),Z1621,Z2361⟩,⟨⟨Z495,Z3415,Z495,Z495⟩,Z1213,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2571⟩,⟨⟨(R u70 Z673 70),Z3813,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 (R u26 Z1391 26) 60),(R u7 Z1978 7),Z2761⟩,⟨⟨Z884,Z4035,Z884,Z884⟩,Z1522,Z2162,Z2859⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3245,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,(R u1 Z1647 1),(R u48 (R u43 Z2389 43) 48)⟩,⟨⟨Z556,Z3489,Z556,Z556⟩,(R u26 Z1275 26),Z1849,(R u51 Z2606 51)⟩,⟨⟨(R u7 Z706 7),Z3953,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R u48 Z2019 48),Z2784⟩,⟨⟨Z963,Z4073,Z963,Z963⟩,Z1544,(R (R (R u43 Z2196 43) u59 59) u171 171),Z2898⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z3311 u112 112) u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),Z1710,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z580,Z3550,Z580,Z580⟩,(R (R Z1344 u59 59) u155 155),Z1905,(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z751,Z3989,Z751,Z751⟩,Z1462,(R u57 Z2070 57),Z2804⟩,⟨⟨Z995,Z4097,Z995,Z995⟩,Z1565,Z2306,(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1039,Z4138,Z1039,Z1039⟩,Z1590,Z2336⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3375,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,Z1190,(R u51 Z1758 51),Z2541⟩,⟨⟨(R u6 Z644 6),Z3668,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1378 26),(R u70 Z1951 70),(R Z2748 u125 125)⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4018,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,(R u26 Z1493 26),Z2147,Z2834⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3207 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),Z1628,Z2372⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u107 107),Z3425,(R (R (R Z524 u67 67) u73 73) u107 107),(R (R (R Z524 u67 67) u73 73) u107 107)⟩,(R u57 (R u26 Z1220 26) 57),Z1836,Z2580⟩,⟨⟨(R u70 Z679 70),Z3820,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u60 Z1395 60),(R u71 Z1994 71),Z2766⟩,⟨⟨(R u51 Z905 51),Z4041,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1530 u90 90),Z2166,Z2875⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3255,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1118 7),(R u1 Z1655 1),(R u43 Z2394 43)⟩,⟨⟨Z563,Z3500,Z563,Z563⟩,(R u26 Z1283 26),Z1858,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3965,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1440,(R u48 Z2028 48),Z2788⟩,⟨⟨(R (R Z977 u52 52) u148 148),Z4078,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1549,(R (R (R Z2274 u107 107) u112 112) u124 124),Z2903⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3317,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1155 71),Z1730,(R u48 Z2450 48)⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1915 6),Z2706⟩,⟨⟨Z760,Z3993,Z760,Z760⟩,(R Z1476 u125 125),(R u57 (R u43 Z2078 43) 57),Z2808⟩,⟨⟨Z999,Z4102,Z999,Z999⟩,Z1570,Z2313,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z3195,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u81 Z1048 81),Z4151,(R u81 Z1048 81),(R u81 Z1048 81)⟩,(R (R Z1610 u64 64) u160 160),(R u48 Z2341 48)⟩,⟨⟨(R u43 Z478 43),Z3382,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1196,(R (R (R (R Z1798 u67 67) u97 97) u107 107) u115 115),Z2560⟩,⟨⟨(R u6 Z651 6),Z3696,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u60 Z1382 60),(R u7 Z1965 7),Z2753⟩,⟨⟨(R u26 Z856 26),Z4023,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u26 Z1499 26),Z2154,Z2841⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3231,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1091 70),Z1633,(R Z2381 u112 112)⟩,⟨⟨Z528,Z3445,Z528,Z528⟩,(R u57 Z1232 57),Z1840,Z2586⟩,⟨⟨(R u7 Z691 7),Z3854,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1418,(R u71 Z2002 71),Z2771⟩,⟨⟨(R u81 Z925 81),Z4047,(R u81 Z925 81),(R u81 Z925 81)⟩,Z1535,(R u43 Z2181 43),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3259 u125 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1126 7),Z1695,(R u43 Z2399 43)⟩,⟨⟨Z569,Z3517,Z569,Z569⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R Z1874 u5 5),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3977,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1451 u61 61) u157 157),Z2043,Z2793⟩,⟨⟨Z984,Z4085,Z984,Z984⟩,Z1555,Z2283,Z2908⟩⟩,⟨⟨⟨Z421,Z3321,Z421,Z421⟩,Z1165,(R (R Z1741 u66 66) u97 97),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z604 u5 5),Z3610,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u6 Z1923 6),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z777,Z4001,Z777,Z777⟩,(R Z1480 u125 125),(R u121 Z2096 121),(R u51 Z2812 51)⟩,⟨⟨Z1003,Z4109,Z1003,Z1003⟩,Z1575,(R Z2323 u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3199,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1614,Z2346⟩,⟨⟨Z486,Z3388,Z486,Z486⟩,Z1204,Z1806,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3749,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1387 26),(R u7 Z1973 7),Z2757⟩,⟨⟨(R (R Z868 u2 2) u17 17),Z4030,(R (R Z868 u2 2) u17 17),(R (R Z868 u2 2) u17 17)⟩,Z1510,Z2158,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),Z1637,(R u48 Z2385 48)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3471,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 (R u81 Z1260 81) 121),Z1845,Z2590⟩,⟨⟨(R u7 Z700 7),Z3940,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1427 u90 90) u124 124),Z2011,Z2780⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4066,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1539,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z2890⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3292,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1139 71),Z1701,(R (R Z2429 u107 107) u112 112)⟩,⟨⟨Z576,Z3524,Z576,Z576⟩,Z1333,Z1886,Z2692⟩,⟨⟨Z739,Z3985,Z739,Z739⟩,Z1456,(R Z2062 u112 112),Z2800⟩,⟨⟨Z990,Z4090,Z990,Z990⟩,Z1561,(R (R Z2301 u61 61) u173 173),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z428,Z3327,Z428,Z428⟩,Z1174,(R Z1745 u66 66),(R u57 Z2493 57)⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,Z1370,(R u70 Z1938 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z791 u112 112),Z4007,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1484,Z2124,(R u51 Z2817 51)⟩,⟨⟨Z1019,Z4116,Z1019,Z1019⟩,Z1581,(R Z2328 u125 125),(R u121 Z2978 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),Z3158,(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17),(R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17)⟩,⟨Z1034,Z4133,Z1034,Z1034⟩,Z1586,(R u48 Z2333 48)⟩,⟨⟨(R u26 Z440 26),Z3359,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1186,(R u51 Z1752 51),(R u121 Z2519 121)⟩,⟨⟨(R u6 Z635 6),Z3663,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1375,(R u70 Z1947 70),Z2739⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4014,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1490,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3204,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),Z1622,Z2362⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,Z1214,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2573⟩,⟨⟨(R u70 Z674 70),Z3816,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1392,(R u71 Z1988 71),Z2762⟩,⟨⟨(R (R Z897 u66 66) u90 90),Z4036,(R (R Z897 u66 66) u90 90),(R (R Z897 u66 66) u90 90)⟩,Z1523,Z2163,Z2862⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3246,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,(R u1 Z1649 1),(R u48 Z2390 48)⟩,⟨⟨Z557,Z3491,Z557,Z557⟩,(R u26 Z1277 26),Z1850,(R u51 Z2607 51)⟩,⟨⟨(R u71 Z714 71),Z3955,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,(R u48 Z2022 48),Z2785⟩,⟨⟨(R (R Z973 u52 52) u148 148),Z4075,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1545,Z2264,Z2899⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z3313 u112 112) u124 124),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),(R Z1715 u2 2),(R u48 Z2437 48)⟩,⟨⟨Z583,Z3551,Z583,Z583⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1909 6),Z2700⟩,⟨⟨(R u48 Z752 48),Z3990,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1465,(R u57 Z2072 57),Z2805⟩,⟨⟨Z996,Z4098,Z996,Z996⟩,Z1566,Z2307,(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u81 Z1041 81),Z4139,(R u81 Z1041 81),(R u81 Z1041 81)⟩,Z1595,Z2337⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3376,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1191,(R u51 (R u43 Z1760 43) 51),Z2547⟩,⟨⟨(R u6 Z647 6),Z3670,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 (R u26 Z1379 26) 60),Z1952,(R Z2750 u125 125)⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4019,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,(R u26 Z1494 26),Z2148,Z2835⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3208 u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1079 u150 150),Z1629,Z2374⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3427,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 (R u26 Z1223 26) 57),Z1837,Z2581⟩,⟨⟨Z682,Z3823,Z682,Z682⟩,Z1406,(R u71 Z1997 71),Z2767⟩,⟨⟨(R u51 Z907 51),Z4043,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1532 u90 90),Z2167,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3256,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u7 Z1120 7),(R u1 Z1656 1),(R u43 Z2395 43)⟩,⟨⟨Z565,Z3501,Z565,Z565⟩,(R u26 Z1286 26),Z1860,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3969,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1442,Z2034,Z2790⟩,⟨⟨Z980,Z4079,Z980,Z980⟩,Z1550,(R (R Z2275 u112 112) u124 124),Z2904⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3318,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),Z1731,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z599,Z3603,Z599,Z599⟩,Z1353,(R u6 Z1918 6),Z2707⟩,⟨⟨Z766,Z3994,Z766,Z766⟩,(R Z1477 u125 125),(R u57 (R u43 Z2080 43) 57),Z2809⟩,⟨⟨Z1000,Z4104,Z1000,Z1000⟩,Z1571,Z2315,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R Z163 u2 2),Z3196,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R Z1054 u69 69),Z4152,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1611 u64 64) u160 160),(R u48 Z2342 48)⟩,⟨⟨Z480,Z3384,Z480,Z480⟩,Z1198,Z1799,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z653 6),Z3742,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 Z1384 60),(R u7 Z1967 7),Z2754⟩,⟨⟨Z858,Z4025,Z858,Z858⟩,(R u26 Z1500 26),Z2155,Z2846⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u70 Z1093 70),Z1634,Z2382⟩,⟨⟨Z529,Z3446,Z529,Z529⟩,(R u57 Z1235 57),Z1841,Z2587⟩,⟨⟨(R u7 Z694 7),Z3866,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z2003 71),Z2776⟩,⟨⟨(R u81 Z926 81),Z4063,(R u81 Z926 81),(R u81 Z926 81)⟩,Z1536,(R u43 Z2183 43),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3260 u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1127 7),Z1696,(R u43 Z2401 43)⟩,⟨⟨Z572,Z3519,Z572,Z572⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R Z1875 u5 5),Z2685⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),Z2049,Z2794⟩,⟨⟨Z986,Z4086,Z986,Z986⟩,Z1558,(R (R Z2297 u61 61) u173 173),Z2909⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3322,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1168,(R (R Z1742 u66 66) u97 97),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z609,Z3611,Z609,Z609⟩,Z1366,(R u6 Z1924 6),(R Z2723 u181 181)⟩,⟨⟨(R Z787 u112 112),Z4002,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1481,(R (R (R Z2112 u73 73) u97 97) u107 107),(R u51 Z2813 51)⟩,⟨⟨Z1004,Z4111,Z1004,Z1004⟩,Z1576,(R Z2325 u125 125),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3200,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u6 Z1065 6),Z4163,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1617,Z2348⟩,⟨⟨(R u43 Z487 43),Z3390,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1207,Z1812,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3756,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u60 (R u26 Z1388 26) 60),(R u7 Z1974 7),Z2758⟩,⟨⟨(R u81 Z872 81),Z4031,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1511,Z2159,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3242,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),Z1638,(R u48 Z2386 48)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3472,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u26 Z1271 26),Z1846,Z2591⟩,⟨⟨(R u7 Z701 7),Z3945,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R u48 Z2013 48),Z2781⟩,⟨⟨Z951,Z4068,Z951,Z951⟩,Z1540,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z2892⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3294,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1142 71),Z1704,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z577,Z3545,Z577,Z577⟩,Z1334,Z1892,(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u48 Z743 48),Z3986,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1457,(R Z2063 u112 112),Z2801⟩,⟨⟨Z992,Z4091,Z992,Z992⟩,Z1562,(R (R Z2302 u61 61) u173 173),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3328,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1176,Z1746,(R u57 Z2496 57)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3635,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1371,(R u70 Z1940 70),Z2729⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4008,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,Z1485,Z2126,(R u51 Z2818 51)⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4118,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z1582,Z2329,(R u121 Z2980 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3178,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u81 Z1035 81),Z4135,(R u81 Z1035 81),(R u81 Z1035 81)⟩,Z1587,Z2334⟩,⟨⟨(R Z443 u2 2),Z3372,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1187,(R u51 (R u43 Z1754 43) 51),(R u121 (R u81 Z2523 81) 121)⟩,⟨⟨(R u6 Z638 6),Z3665,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1376 26),(R u70 Z1949 70),Z2742⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4015,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1491,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R Z3205 u125 125),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1074 6),Z1623,Z2363⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3422,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1215,Z1828,Z2578⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1393 60),(R u71 Z1991 71),Z2764⟩,⟨⟨Z898,Z4037,Z898,Z898⟩,(R Z1528 u90 90),Z2164,Z2863⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3247,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1113 7),(R u1 Z1650 1),(R u48 Z2392 48)⟩,⟨⟨Z559,Z3495,Z559,Z559⟩,(R u26 Z1280 26),Z1851,(R u51 Z2610 51)⟩,⟨⟨(R u71 Z717 71),Z3957,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,Z2023,Z2786⟩,⟨⟨(R (R Z975 u52 52) u148 148),Z4076,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1546,(R (R (R Z2270 u107 107) u112 112) u124 124),Z2900⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R Z3315 u112 112) u124 124),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1152 71),(R Z1716 u2 2),(R u48 Z2439 48)⟩,⟨⟨Z586,Z3598,Z586,Z586⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1912 6),Z2701⟩,⟨⟨(R u48 Z755 48),Z3991,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1466,(R u57 Z2074 57),Z2806⟩,⟨⟨Z997,Z4100,Z997,Z997⟩,Z1567,Z2309,(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R Z3183 u58 58) u61 61) u190 190),Z141,Z141⟩,⟨(R u81 Z1043 81),Z4148,(R u81 Z1043 81),(R u81 Z1043 81)⟩,Z1601,Z2339⟩,⟨⟨Z474,Z3378,Z474,Z474⟩,Z1193,(R u51 (R u43 Z1763 43) 51),Z2548⟩,⟨⟨(R u6 Z648 6),Z3689,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1380,Z1958,(R Z2751 u125 125)⟩,⟨⟨(R u81 Z840 81),Z4020,(R u81 Z840 81),(R u81 Z840 81)⟩,Z1496,Z2150,Z2836⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3209 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1086 70),Z1631,(R Z2377 u112 112)⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u107 107),Z3441,(R (R (R Z526 u67 67) u73 73) u107 107),(R (R (R Z526 u67 67) u73 73) u107 107)⟩,(R u57 (R u26 Z1226 26) 57),Z1838,Z2582⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,Z1407,(R u71 Z1999 71),Z2768⟩,⟨⟨(R u51 Z916 51),Z4044,(R u51 Z916 51),(R u51 Z916 51)⟩,(R Z1533 u90 90),Z2168,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩,⟨⟨⟨Z315,Z3257,Z315,Z315⟩,(R u7 Z1122 7),(R Z1661 u161 161),Z2396⟩,⟨⟨Z566,Z3505,Z566,Z566⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1866,(R (R (R u51 Z2617 51) u52 52) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3971,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1449 u157 157),Z2038,Z2791⟩,⟨⟨Z981,Z4081,Z981,Z981⟩,Z1552,Z2276,Z2906⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3319,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1158,Z1733,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3606,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1354,(R u6 Z1920 6),Z2712⟩,⟨⟨Z768,Z3997,Z768,Z768⟩,(R Z1478 u125 125),(R u57 Z2081 57),Z2810⟩,⟨⟨Z1001,Z4106,Z1001,Z1001⟩,Z1572,Z2317,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z3197,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,(R (R Z1612 u64 64) u160 160),(R u48 Z2343 48)⟩,⟨⟨(R u43 Z481 43),Z3385,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1200,Z1800,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z656 u142 142),Z3745,(R Z656 u142 142),(R Z656 u142 142)⟩,(R u60 Z1385 60),(R u7 Z1968 7),Z2755⟩,⟨⟨(R u26 Z860 26),Z4027,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1505,Z2156,Z2847⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1635,(R u48 (R u43 Z2383 43) 48)⟩,⟨⟨Z532,Z3469,Z532,Z532⟩,(R u121 Z1255 121),Z1842,Z2588⟩,⟨⟨(R u7 Z695 7),Z3868,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1424 u90 90) u124 124),(R u71 Z2004 71),Z2777⟩,⟨⟨Z929,Z4064,Z929,Z929⟩,Z1537,(R u43 Z2185 43),Z2886⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3261 u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1129 7),Z1698,Z2422⟩,⟨⟨Z574,Z3521,Z574,Z574⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R Z1876 u5 5),Z2686⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),(R Z2059 u112 112),Z2796⟩,⟨⟨Z987,Z4088,Z987,Z987⟩,Z1559,(R Z2298 u173 173),Z2910⟩⟩,⟨⟨⟨Z425,Z3323,Z425,Z425⟩,Z1170,(R (R Z1743 u66 66) u97 97),Z2488⟩,⟨⟨Z610,Z3613,Z610,Z610⟩,Z1368,(R u6 Z1925 6),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z789 u112 112),Z4005,(R Z789 u112 112),(R Z789 u112 112)⟩,(R u26 Z1482 26),Z2117,Z2814⟩,⟨⟨Z1008,Z4112,Z1008,Z1008⟩,Z1578,(R Z2326 u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3201,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u6 Z1067 6),Z4164,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1618,Z2354⟩,⟨⟨(R u43 Z490 43),Z3412,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1210,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2568⟩,⟨⟨(R u70 Z668 70),Z3810,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1389 26),(R u7 Z1976 7),Z2759⟩,⟨⟨(R u81 Z875 81),Z4033,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1516,Z2160,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3243,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),Z1639,(R u48 (R u43 Z2387 43) 48)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3475,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u26 Z1272 26),Z1847,Z2592⟩,⟨⟨(R u7 Z703 7),Z3949,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1429,Z2014,Z2782⟩,⟨⟨Z952,Z4070,Z952,Z952⟩,Z1541,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z2893⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3299,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1144 71),Z1705,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z578,Z3546,Z578,Z578⟩,Z1336,(R (R Z1900 u69 69) u97 97),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u48 Z746 48),Z3987,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1459,Z2064,Z2802⟩,⟨⟨Z993,Z4093,Z993,Z993⟩,Z1563,Z2303,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3351,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1178,(R u43 Z1748 43),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3639,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1372,(R u70 Z1941 70),Z2730⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4011,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u26 Z1486 26),Z2135,(R u51 Z2819 51)⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4119,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z1583,(R u48 Z2330 48),(R (R Z2998 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u81 Z1037 81),Z4136,(R u81 Z1037 81),(R u81 Z1037 81)⟩,Z1589,Z2335⟩,⟨⟨Z460,Z3373,Z460,Z460⟩,Z1189,(R u43 Z1757 43),(R u121 (R u81 Z2532 81) 121)⟩,⟨⟨(R u6 Z642 6),Z3666,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u26 Z1377 26),(R u70 Z1950 70),(R Z2747 u125 125)⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4017,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,(R u26 Z1492 26),Z2144,Z2830⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3206 u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),Z1626,Z2365⟩,⟨⟨(R (R (R Z522 u67 67) u73 73) u107 107),Z3424,(R (R (R Z522 u67 67) u73 73) u107 107),(R (R (R Z522 u67 67) u73 73) u107 107)⟩,Z1216,Z1829,Z2579⟩,⟨⟨(R u70 Z677 70),Z3818,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1394 60),(R u71 Z1993 71),Z2765⟩,⟨⟨Z903,Z4039,Z903,Z903⟩,(R Z1529 u90 90),Z2165,Z2869⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3254,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1116 7),(R u1 Z1653 1),(R u43 Z2393 43)⟩,⟨⟨Z561,Z3498,Z561,Z561⟩,(R u26 Z1281 26),Z1852,(R u51 Z2613 51)⟩,⟨⟨(R u71 Z720 71),Z3961,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,(R u48 Z2025 48),Z2787⟩,⟨⟨(R (R Z976 u52 52) u148 148),Z4077,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1547,(R (R (R Z2272 u107 107) u112 112) u124 124),Z2902⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z3316 u112 112) u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1153 71),(R Z1718 u2 2),(R u48 Z2444 48)⟩,⟨⟨Z590,Z3601,Z590,Z590⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1914 6),Z2704⟩,⟨⟨(R u48 Z758 48),Z3992,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1468,(R u57 (R u43 Z2076 43) 57),(R u51 Z2807 51)⟩,⟨⟨Z998,Z4101,Z998,Z998⟩,Z1569,Z2311,(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R Z3184 u58 58) u64 64) u190 190),Z161,Z161⟩,⟨Z1045,Z4149,Z1045,Z1045⟩,(R (R Z1609 u64 64) u160 160),(R u48 Z2340 48)⟩,⟨⟨Z477,Z3380,Z477,Z477⟩,Z1194,(R (R (R (R Z1796 u67 67) u97 97) u107 107) u115 115),Z2551⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1381,(R u7 Z1962 7),(R Z2752 u125 125)⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,Z1497,Z2152,Z2840⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3211,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1089 70),Z1632,(R Z2379 u112 112)⟩,⟨⟨Z527,Z3443,Z527,Z527⟩,(R u57 Z1229 57),Z1839,Z2583⟩,⟨⟨(R u7 Z688 7),Z3825,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1409,(R u71 Z2000 71),Z2770⟩,⟨⟨(R Z919 u17 17),Z4046,(R Z919 u17 17),(R Z919 u17 17)⟩,Z1534,Z2169,(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3258 u125 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1124 7),Z1693,Z2398⟩,⟨⟨Z568,Z3506,Z568,Z568⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1869,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3975,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1450 u61 61) u157 157),Z2040,Z2792⟩,⟨⟨Z983,Z4083,Z983,Z983⟩,Z1553,Z2277,Z2907⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3320,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1163,Z1736,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3608,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1357,(R u6 Z1921 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z771,Z3998,Z771,Z771⟩,(R Z1479 u125 125),(R u57 Z2083 57),(R u51 Z2811 51)⟩,⟨⟨Z1002,Z4108,Z1002,Z1002⟩,Z1573,Z2320,(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3198,Z187,Z187⟩,⟨(R u6 Z1060 6),Z4160,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1613 u64 64) u160 160),(R u48 Z2345 48)⟩,⟨⟨(R u43 Z484 43),Z3386,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1202,Z1803,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3746,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1386 26),(R u7 Z1971 7),Z2756⟩,⟨⟨(R u26 Z863 26),Z4028,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1509,Z2157,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),Z1636,(R u48 Z2384 48)⟩,⟨⟨Z538,Z3470,Z538,Z538⟩,(R u121 (R u81 Z1257 81) 121),Z1843,Z2589⟩,⟨⟨(R u7 Z697 7),Z3939,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1425 u90 90) u124 124),Z2005,Z2778⟩,⟨⟨(R u81 Z935 81),Z4065,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1538,(R u43 Z2188 43),Z2889⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3263 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1130 7),Z1699,Z2424⟩,⟨⟨Z575,Z3522,Z575,Z575⟩,Z1322,Z1880,Z2689⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,Z1455,(R Z2061 u112 112),Z2797⟩,⟨⟨Z989,Z4089,Z989,Z989⟩,Z1560,(R (R Z2299 u61 61) u173 173),Z2911⟩⟩,⟨⟨⟨(R u26 Z427 26),Z3325,(R u26 Z427 26),(R u26 Z427 26)⟩,Z1172,(R (R Z1744 u66 66) u97 97),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z616,Z3632,Z616,Z616⟩,Z1369,(R u70 Z1935 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z790 u112 112),Z4006,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1483,Z2122,Z2815⟩,⟨⟨Z1013,Z4114,Z1013,Z1013⟩,Z1579,(R Z2327 u125 125),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3202,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4167,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1620,Z2360⟩,⟨⟨(R u43 Z493 43),Z3413,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1212,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2570⟩,⟨⟨(R u70 Z670 70),Z3811,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 (R u26 Z1390 26) 60),(R u7 Z1977 7),Z2760⟩,⟨⟨(R u81 Z878 81),Z4034,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1517,Z2161,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3244,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),(R u1 Z1644 1),(R u48 (R u43 Z2388 43) 48)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3488,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u26 Z1274 26),Z1848,Z2593⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1430,(R u48 Z2016 48),Z2783⟩,⟨⟨Z957,Z4072,Z957,Z957⟩,Z1543,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z2896⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3305,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),Z1707,(R Z2432 u112 112)⟩,⟨⟨Z579,Z3547,Z579,Z579⟩,Z1339,(R (R Z1901 u69 69) u97 97),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u48 Z749 48),Z3988,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1460,(R u57 (R u43 Z2067 43) 57),Z2803⟩,⟨⟨Z994,Z4095,Z994,Z994⟩,Z1564,Z2304,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z434,Z3352,Z434,Z434⟩,Z1181,(R u51 Z1749 51),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3641,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1373,(R u70 Z1944 70),Z2736⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4012,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,(R u26 Z1487 26),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2820⟩,⟨⟨(R u81 Z1031 81),Z4121,(R u81 Z1031 81),(R u81 Z1031 81)⟩,Z1584,(R u48 Z2331 48),(R u121 Z3038 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
