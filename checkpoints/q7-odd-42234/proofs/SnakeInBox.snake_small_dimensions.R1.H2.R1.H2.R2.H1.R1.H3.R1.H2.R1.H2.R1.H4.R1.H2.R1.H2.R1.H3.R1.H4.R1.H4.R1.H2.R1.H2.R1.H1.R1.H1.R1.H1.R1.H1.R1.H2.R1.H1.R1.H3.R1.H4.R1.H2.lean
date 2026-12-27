import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2430839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584210991) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 10200743943) (lf 11476983971) (lf 11476983971)) (lf 33539064504349) (lf 14698569923)) (node (node (lf 385041) (lf 2039929) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 10201235480) (lf 97318121824393) (lf 97318121824393)) (lf 35738154827808) (lf 68725718605901)) (node (node (lf 1237015) (lf 3260687) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 16912449620) (lf 7449600047) (lf 7449600047)) (lf 1630279) (lf 15772442787)) (node (node (lf 6241624093) (lf 3162463) (lf 6241624093) (lf 6241624093)) (lf 32988905898004) (lf 7315497035) (lf 128108474212521))) (node (node (node (lf 1597603) (lf 1974385) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 14630469639) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557187741) (lf 52232641372183)) (node (node (lf 927837191354318982) (lf 141304224653533) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342097980676988962) (lf 126455112319016) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197630113) (lf 6376087639)) (node (node (lf 963857191810515078) (lf 3244321) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62125695688745) (lf 138553766936676) (lf 62125695688745) (lf 62125695688745)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 6375612447) (lf 3211631) (lf 6375612447) (lf 6375612447)) (lf 4161159206) (lf 15906611405) (lf 130307900137643))) (node (node (node (lf 1122439) (lf 132507192074449) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9298023808194401697948) (lf 2040009)) (node (node (lf 3422740499) (lf 141304224751857) (lf 3422740499) (lf 3422740499)) (node (lf 1053944579064422562) (lf 109963645616186) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 3615931174303144902723) (lf 14967087313)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 132503030833321) (lf 43985364631560) (lf 495452590436827174)) (node (node (lf 14966579351) (lf 10201636888) (lf 14966579351) (lf 14966579351)) (lf 1116998273120764072) (lf 14966972619) (lf 68727060930605))) (node (node (node (lf 237573) (lf 9445818463007429755056) (lf 237573) (lf 237573)) (node (lf 1035920284480454790) (lf 15302008932) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 516143) (lf 121510733439179)) (node (node (lf 46732801122323) (lf 3260675) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 131954281152576) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 1153043565163184288)) (node (node (lf 120407194820755) (lf 3211591) (lf 120407194820755) (lf 120407194820755)) (lf 3959840787) (lf 113813212455107) (lf 9076870067985174806694)) (node (node (lf 7084274890716363292816) (lf 14630821978) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399583387) (lf 16174948557) (lf 132507057823917)))) (node (node (node (node (lf 286739) (lf 132507192090855) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 12080021511) (lf 15235113123) (lf 15235113123)) (lf 35738221977645) (lf 51132995624981)) (node (node (lf 647199) (lf 16712130745) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 126454038577176) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744829) (lf 12839352759550854397980)) (node (node (lf 47830836387863) (lf 3195157) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 15705227350) (lf 12819243183) (lf 12819243183)) (lf 56630151028807) (lf 55531981545509)) (node (node (lf 14832345243) (lf 3318163) (lf 14832345243) (lf 14832345243)) (lf 103916265447589) (lf 6241755205) (lf 136904835670185))) (node (node (node (lf 172037) (lf 62129722499121) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 51682885550102)) (node (node (lf 401425) (lf 140754468831452) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 6376054863)) (node (node (lf 18143619768329) (lf 3195173) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 16108044400) (lf 62126769446957) (lf 62126769446957)) (lf 7896134315035445444742) (lf 1044961022799544484)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 34088216215574) (lf 6376005711) (lf 129207851638955))) (node (node (node (lf 1122313) (lf 132507057856721) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 12483436602) (lf 3154452519) (lf 3154452519)) (lf 1564735) (lf 136353804779672)) (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 125356808634426) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 2105567)) (node (node (lf 50031738707987) (lf 3326257) (lf 50031738707987) (lf 50031738707987)) (lf 8855234388183685070992) (lf 128106595147973) (lf 131407277777063)) (node (node (lf 35736342749209) (lf 12080685108) (lf 35736342749209) (lf 35736342749209)) (lf 1531963) (lf 16040845519) (lf 13429788193594314162220))) (node (node (node (lf 630829) (lf 6577340466) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 1917073) (lf 26940786663461) (lf 26940786663461)) (lf 105565935583406) (lf 122610245066907)) (node (node (lf 46732801187861) (lf 3178761) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 97926090784102505085681668) (lf 6778806307)) (node (node (lf 981871590655615122) (lf 3195211) (lf 981871590655615122) (lf 981871590655615122)) (lf 12550824099) (lf 129206375243971) (lf 128108608659625)) (node (node (lf 3422855203) (lf 15436128358) (lf 3422855203) (lf 3422855203)) (lf 102816351084699) (lf 5839167571) (lf 139104127590573)))) (node (node (node (node (lf 1204357) (lf 132507192058031) (lf 1204357) (lf 1204357)) (node (lf 29139809902627) (lf 12885426183) (lf 29139809902627) (lf 29139809902627)) (lf 68723839311901) (lf 50583239802900)) (node (node (lf 1433745) (lf 16712016057) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 98967321215016) (lf 128105521225897) (lf 128105521225897)) (lf 106115691323553) (lf 16980353243)) (node (node (lf 84023517438318590189256710) (lf 3227927) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 126458467762266) (lf 16040452267) (lf 16040452267)) (lf 98530627489893313900199942) (lf 55531914428452)) (node (node (lf 12684861589) (lf 3309923) (lf 12684861589) (lf 12684861589)) (lf 846777897163571348) (lf 13758980293) (lf 9150634525732254580904))) (node (node (node (lf 1220741) (lf 508967238280806448) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 16107044871) (lf 99517413531813) (lf 99517413531813)) (lf 106115557138589) (lf 14430036119)) (node (node (lf 1450129) (lf 139104060407996) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 117659824472116) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 14967070927)) (node (node (lf 17593863946248) (lf 3211559) (lf 17593863946248) (lf 17593863946248)) (lf 91882494649641645491191824) (lf 8486466157489704943750) (lf 61029808365639)) (node (node (lf 10805829787) (lf 1105925) (lf 10805829787) (lf 10805829787)) (lf 101716973658265) (lf 6375989319) (lf 1071986469458493610))) (node (node (node (lf 79791760605864921497911300) (lf 141303419314385) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912532515) (lf 13422960712) (lf 6912532515) (lf 6912532515)) (lf 4362592303) (lf 51133398278171)) (node (node (lf 10403111059) (lf 17249018049) (lf 10403111059) (lf 10403111059)) (node (lf 7315267629) (lf 138550948364346) (lf 7315267629) (lf 7315267629)) (lf 14161633475) (lf 17248805025)) (node (node (lf 10404369013426366930962) (lf 3309885) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 434227) (lf 128107132035269) (lf 131407143526599)) (node (node (lf 10805829789) (lf 12885991488) (lf 10805829789) (lf 10805829789)) (lf 279256166205571098) (lf 62127843418185) (lf 132507057873069))) (node (node (node (lf 1679505) (lf 1859795) (lf 1679505) (lf 1679505)) (node (lf 216195324652584968) (lf 16644186232) (lf 216195324652584968) (lf 216195324652584968)) (lf 1581121) (lf 999920078253867162)) (node (node (lf 86321931657363) (lf 3195149) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 131954818023496) (lf 3288719403) (lf 3288719403)) (lf 125907571876035) (lf 15504023779)) (node (node (lf 1946378261) (lf 3211601) (lf 1946378261) (lf 1946378261)) (lf 33538661834789) (lf 129207314800843) (lf 136904835915977)) (node (node (lf 6644097059) (lf 16107217008) (lf 6644097059) (lf 6644097059)) (lf 846779546229620890) (lf 6107619411) (lf 9298240007368015970476)))) (node (node (node (node (lf 1335431) (lf 1080995317913796782) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 688135) (lf 55528357437477) (lf 55528357437477)) (lf 95509714830349899919622172) (lf 1761367)) (node (node (lf 1695879) (lf 8389492828) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 11274977320) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 16980353229)) (node (node (lf 118208171532435) (lf 3244315) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 138553095848026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118210990497987) (lf 128108474425509)) (node (node (lf 1302559) (lf 3244397) (lf 1302559) (lf 1302559)) (lf 4228276263) (lf 14832771277) (lf 131407546245323))) (node (node (node (lf 73735) (lf 141303419363565) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 16912539772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139100905971885) (lf 1761433)) (node (node (lf 1812111379) (lf 901182) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 15704948788) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 10805780629) (lf 3195179) (lf 10805780629) (lf 10805780629)) (lf 106114751783081) (lf 44535120437257) (lf 60480052543558)) (node (node (lf 10671579287) (lf 1187845) (lf 10671579287) (lf 10671579287)) (lf 136902151184553) (lf 14027448519) (lf 68727060930661))) (node (node (node (lf 7379454313395251101828) (lf 9445818464107210014896) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 4362592287) (lf 423388948615217178)) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686315) (lf 119859653066816) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 17248788689)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (lf 483379) (lf 8560226109437932765320) (lf 9076870068535266394278)) (node (node (lf 106113677893785) (lf 1089620) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 14027448525) (lf 139104127639757))) (node (node (node (lf 1679517) (lf 16712130791) (lf 1679517) (lf 1679517)) (node (lf 26391030824968) (lf 98966247473176) (lf 26391030824968) (lf 26391030824968)) (lf 35738221944865) (lf 1810525)) (node (node (lf 702645114753925252) (lf 3326221) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4228243499) (lf 15301640276) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 15772475619)) (node (node (lf 4093911069) (lf 3195229) (lf 4093911069) (lf 4093911069)) (lf 32988906012708) (lf 1053962173398221003) (lf 132506789388489)) (node (node (lf 11208532131) (lf 139271) (lf 11208532131) (lf 11208532131)) (lf 35738222026797) (lf 6107586579) (lf 7584211047))))) (node (node (node (node (node (lf 286725) (lf 7449927759) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 10201653272) (lf 12013854883) (lf 12013854883)) (lf 68723570860085) (lf 14698569875)) (node (node (lf 647185) (lf 141303956300009) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 117657945423896) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 68725718605853)) (node (node (lf 1677910035) (lf 3293455) (lf 1677910035) (lf 1677910035)) (node (lf 4058562945784431853606) (lf 119861129461846) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 47833655337027) (lf 1876069)) (node (node (lf 10805813403) (lf 3211615) (lf 10805813403) (lf 10805813403)) (lf 101716973740197) (lf 5436448837) (lf 136905372803273))) (node (node (node (lf 873787397950718084) (lf 62129856946257) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044026257412) (lf 14630838362) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139101174472891) (lf 51682885648454)) (node (node (lf 1187857) (lf 141304224653501) (lf 1187857) (lf 1187857)) (node (lf 1342104577880981547) (lf 15704850472) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 1253401) (lf 3277089) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 15705358438) (lf 62126769446959) (lf 62126769446959)) (lf 127007486173379) (lf 1062977070778040516)) (node (node (lf 2080595991) (lf 3285391) (lf 2080595991) (lf 2080595991)) (lf 4161159190) (lf 8707854109071898132676) (lf 131407411962059))) (node (node (node (lf 1237127) (lf 132507192074417) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 9298023808194401632412) (lf 1646745)) (node (node (lf 5570224147) (lf 17249050873) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 12482936890) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 17248805085)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (lf 132504104607917) (lf 43985364615176) (lf 128108608643271)) (node (node (lf 14966841503) (lf 11274616837) (lf 14966841503) (lf 14966841503)) (lf 1116998273120764056) (lf 16040714443) (lf 68726792429645))) (node (node (node (lf 630789) (lf 811091) (lf 630789) (lf 630789)) (node (lf 1035923583082487942) (lf 15435874321) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 516127) (lf 121510733439131)) (node (node (lf 29139004497941) (lf 3285391) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 138551351017536) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 1859683)) (node (node (lf 120409073901723) (lf 3227975) (lf 120409073901723) (lf 120409073901723)) (lf 12550840499) (lf 120410416455883) (lf 132506789404901)) (node (node (lf 1335331) (lf 15301640197) (lf 1335331) (lf 1335331)) (lf 105015911276715) (lf 16174948553) (lf 139104396091597)))) (node (node (node (node (lf 548883) (lf 132507192090831) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 12080701492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738221977629) (lf 46734814781461)) (node (node (lf 647215) (lf 17249018089) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 15704719384) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389105) (lf 12839492372788973043740)) (node (node (lf 5838675991) (lf 3227925) (lf 5838675991) (lf 5838675991)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 56630687899719) (lf 59930162274341)) (node (node (lf 10805813397) (lf 3342687) (lf 10805813397) (lf 10805813397)) (lf 101716973625493) (lf 7315497029) (lf 9150666052579048063176))) (node (node (node (lf 303109) (lf 62129789829200) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 15436144742) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 423386199232135190)) (node (node (lf 663569) (lf 140754468831420) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 105565196386356) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 6376054815)) (node (node (lf 18143619751945) (lf 3227941) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446953) (lf 16644915320) (lf 62126769446953) (lf 62126769446953)) (lf 8486430125394151096454) (lf 1062975421309026468)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 106115288703145) (lf 7449747535) (lf 1071986469458690250))) (node (node (node (lf 40134926082057) (lf 132507057856689) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 12885426193) (lf 56628003282983) (lf 56628003282983)) (lf 4362592315) (lf 1794139)) (node (node (lf 10403094675) (lf 17249050817) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 126456320278586) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 1826977)) (node (node (lf 10404224882845128286226) (lf 3178813) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8855301943827497320592) (lf 14027399367) (lf 135805324288199)) (node (node (lf 35736342732825) (lf 12482723845) (lf 35736342732825) (lf 35736342732825)) (lf 34638710399003) (lf 8781650092566125297862) (lf 132507057873125))) (node (node (node (lf 9887797121271134814212) (lf 2023651) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 22542605918217) (lf 16107044881) (lf 22542605918217) (lf 22542605918217)) (lf 105565935583390) (lf 122610245001371)) (node (node (lf 83417800140907063963435012) (lf 3211529) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 125357748158536) (lf 15906349229) (lf 15906349229)) (lf 97926681079912863791333380) (lf 6913024067)) (node (node (lf 981886983952621714) (lf 3244363) (lf 981886983952621714) (lf 981886983952621714)) (lf 12550824083) (lf 129207314784459) (lf 136905372803303)) (node (node (lf 6644080675) (lf 1916933) (lf 6644080675) (lf 6644080675)) (lf 855787295844221098) (lf 6107603027) (lf 9298240007368016167116)))) (node (node (node (node (lf 1335429) (lf 131407411994831) (lf 1335429) (lf 1335429)) (node (lf 55528088969251) (lf 12886007872) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 46734747664404)) (node (node (lf 1695889) (lf 1153058410315186360) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744817) (lf 14832853149)) (node (node (lf 87421443301523) (lf 3277079) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 15705260122) (lf 12819226791) (lf 12819226791)) (lf 98531217785703672605851654) (lf 59380406452260)) (node (node (lf 14832345237) (lf 3342691) (lf 14832345237) (lf 14832345237)) (lf 828761849185206420) (lf 14832738507) (lf 9150666052579047833768))) (node (node (node (lf 1351813) (lf 62129789599792) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472885) (lf 9076798001593970114710)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 119858847760436) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 14967070879)) (node (node (lf 17593863929864) (lf 3227943) (lf 17593863929864) (lf 17593863929864)) (lf 91882494649641645356941328) (lf 1646665) (lf 61029808365607)) (node (node (lf 10805829783) (lf 1089543) (lf 10805829783) (lf 10805829783)) (lf 136901614280873) (lf 7449731143) (lf 1062978719843958954))) (node (node (node (lf 110512261243017) (lf 141303419314353) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912598055) (lf 688145) (lf 6912598055) (lf 6912598055)) (lf 4362592287) (lf 52232909905947)) (node (node (lf 12013723795) (lf 17248952513) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 109964048269376) (lf 4094009381) (lf 4094009381)) (lf 8338874188302428700867) (lf 1810641)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (lf 3959857203) (lf 15638012101) (lf 135805726941383)) (node (node (lf 106113677910169) (lf 13422362629) (lf 106113677910169) (lf 106113677910169)) (lf 270248416591036442) (lf 12396576851988690042896) (lf 139104127639781))) (node (node (node (lf 1417349) (lf 1859763) (lf 1417349) (lf 1417349)) (node (lf 26391030841380) (lf 16912449553) (lf 26391030841380) (lf 26391030841380)) (lf 35738356260913) (lf 999920078253801626)) (node (node (lf 99516071190675) (lf 3244301) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 138551887888456) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 15772459235)) (node (node (lf 4093878299) (lf 3244369) (lf 4093878299) (lf 4093878299)) (lf 33538661834773) (lf 129207314768067) (lf 136904835915945)) (node (node (lf 3422904355) (lf 16644087928) (lf 3422904355) (lf 3422904355)) (lf 855786745484361882) (lf 5839151171) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597575) (lf 1080995317913600174) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 1106004) (lf 55528894308389) (lf 55528894308389)) (lf 95509714816837451367415836) (lf 52232641470535)) (node (node (lf 1433759) (lf 8389492796) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 117659019165736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557105825) (lf 16980353181)) (node (node (lf 711652314142883974) (lf 3277083) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (lf 127007083520195) (lf 130307766132933)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 4228276247) (lf 15906513101) (lf 131407546245291))) (node (node (node (lf 188423) (lf 132507192107217) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100905971869) (lf 16711868617)) (node (node (lf 3422724115) (lf 770110) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570617411) (lf 122610245099679)) (node (node (lf 10268876937) (lf 3244331) (lf 10268876937) (lf 10268876937)) (lf 132503030849705) (lf 43985364631620) (lf 60480052543526)) (node (node (lf 12819095707) (lf 1089553) (lf 12819095707) (lf 12819095707)) (lf 136902151184537) (lf 14966989007) (lf 62129722662989))) (node (node (node (lf 237585) (lf 8892402629997261095088) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 14630469649) (lf 127005338443943) (lf 127005338443943)) (lf 516155) (lf 414381199000682522)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 125357211287616) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 14832771233)) (node (node (lf 120407060603027) (lf 3260741) (lf 120407060603027) (lf 120407060603027)) (lf 417827) (lf 1663051) (lf 8781695141208057757862)) (node (node (lf 10805813401) (lf 14362001413) (lf 10805813401) (lf 10805813401)) (lf 105016045559963) (lf 14027448521) (lf 139104127639725))) (node (node (node (lf 1679533) (lf 16712130775) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 102264782405656) (lf 97318121824421) (lf 97318121824421)) (lf 35738289143856) (lf 51133398294605)) (node (node (lf 810731505810817156) (lf 3162383) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7449468971) (lf 15435874388) (lf 7449468971) (lf 7449468971)) (lf 1026930679425286276) (lf 15504007363)) (node (node (lf 6241394717) (lf 3244381) (lf 6241394717) (lf 6241394717)) (lf 32988906012692) (lf 1053962173398212802) (lf 132506789388457)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 35738222026781) (lf 14698602707) (lf 62129856897103))))) (node (node (node (node (node (lf 548869) (lf 7449927727) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 11274616839) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 981902380672499858)) (node (node (lf 385031) (lf 141303956299961) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 119856968712216) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421873) (lf 68725718556749)) (node (node (lf 47830433718291) (lf 3326223) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 56629748359235) (lf 59930162520133)) (node (node (lf 10537361557) (lf 3244383) (lf 10537361557) (lf 10537361557)) (lf 103915996995749) (lf 6241787981) (lf 136905372803241))) (node (node (node (lf 1089541) (lf 62129856946225) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 51682885648406)) (node (node (lf 139273) (lf 141304224522429) (lf 139273) (lf 139273)) (node (lf 1342104577746755618) (lf 131952670539816) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 9445602264933595545776) (lf 6376087631)) (node (node (lf 18143619768341) (lf 3326241) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 131956831289446) (lf 35737416605737) (lf 35737416605737)) (lf 127008023044291) (lf 1062977070778040484)) (node (node (lf 4228112411) (lf 3309935) (lf 4228112411) (lf 4228112411)) (lf 3355754518) (lf 1695823) (lf 131407411962027))) (node (node (node (lf 1368199) (lf 132507191877809) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 12080783412) (lf 2751782947) (lf 2751782947)) (lf 9298010295745849426076) (lf 2039961)) (node (node (lf 5570256915) (lf 141304224751809) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 117660227125306) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 14967087265)) (node (node (lf 50031738724379) (lf 3244337) (lf 50031738724379) (lf 50031738724379)) (lf 132504104607913) (lf 114912455614661) (lf 135805726957799)) (node (node (lf 8191210140627843104918) (lf 11275378728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424494424216) (lf 14966972615) (lf 68726792429613))) (node (node (node (lf 368669) (lf 811059) (lf 368669) (lf 368669)) (node (lf 1035923583015338118) (lf 15436226662) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691405487) (lf 121510733373595)) (node (node (lf 46731190542357) (lf 3326211) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 13422461000) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 6913040483)) (node (node (lf 120409073868947) (lf 3342663) (lf 120409073868947) (lf 120409073868947)) (lf 12148170915) (lf 129206509478091) (lf 136904835916005)) (node (node (lf 2617548835) (lf 15301910628) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 8855378520966094717072) (lf 139104396091565)))) (node (node (node (node (lf 548899) (lf 132507192090799) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 12482723847) (lf 1351717) (lf 1351717)) (lf 68723839311925) (lf 51132995510293)) (node (node (lf 9961593105864873607174) (lf 141303956185273) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104984289445) (lf 131951596797976) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 12839492372788972978204)) (node (node (lf 5838659603) (lf 3277077) (lf 5838659603) (lf 5838659603)) (node (lf 11745452199) (lf 138552827412566) (lf 11745452199) (lf 11745452199)) (lf 56630687883331) (lf 59380406698052)) (node (node (lf 12684894365) (lf 3195235) (lf 12684894365) (lf 12684894365)) (lf 103915996881045) (lf 7315628109) (lf 9150666052579048063144))) (node (node (node (lf 565253) (lf 62129789829168) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 1916935) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 14430134471)) (node (node (lf 1187977) (lf 140754468700348) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 109963242962996) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 12913148743045081579550)) (node (node (lf 17593863946260) (lf 3309861) (lf 17593863946260) (lf 17593863946260)) (node (lf 91880723694654925561987088) (lf 16913350780) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466154191170060422) (lf 1062977070777794724)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (lf 106115288703129) (lf 6375989323) (lf 1071986469458690218))) (node (node (node (lf 79790579942186610048679940) (lf 141303419347121) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 12886089792) (lf 6912548903) (lf 6912548903)) (lf 35738356244511) (lf 52233044189267)) (node (node (lf 12013707411) (lf 17249018097) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 15704997946) (lf 3288703013) (lf 3288703013)) (lf 14161600707) (lf 17248805073)) (node (node (lf 10404368998033204142098) (lf 3195197) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8855301943827363070096) (lf 15638012103) (lf 135805324288167)) (node (node (lf 10625473221738958618640) (lf 12483338298) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 279256166205636650) (lf 1712209) (lf 139104396091627))) (node (node (node (lf 1286289) (lf 2023635) (lf 1286289) (lf 1286289)) (node (lf 26940786663433) (lf 16107315312) (lf 26940786663433) (lf 26940786663433)) (lf 105565935485086) (lf 120410684874907)) (node (node (lf 83418980732527781374738436) (lf 3227913) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 126457259802696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681115943859833552900) (lf 6913024035)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (lf 837768498751226002) (lf 120410416439491) (lf 132506789404873)) (node (node (lf 2886000675) (lf 1917061) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 5704933443) (lf 9298240007368016167084)))) (node (node (node (node (lf 1597573) (lf 131407411994799) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 13422362631) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 414377900465750036)) (node (node (lf 1302663) (lf 2072701) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 105564391079976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 139103053766861)) (node (node (lf 118207768879251) (lf 3162395) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 131956025983066) (lf 16040452263) (lf 16040452263)) (lf 98531217821735768159698950) (lf 130307766132963)) (node (node (lf 14832607389) (lf 3178861) (lf 14832607389) (lf 14832607389)) (lf 846776247694688404) (lf 15906480331) (lf 9150666052578913616040))) (node (node (node (lf 1613957) (lf 62129655382064) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 16644104312) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472877) (lf 1761481)) (node (node (lf 1204243) (lf 7449862207) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 14967038159)) (node (node (lf 12416393367) (lf 3309863) (lf 12416393367) (lf 12416393367)) (lf 106114751783085) (lf 44535120453701) (lf 56631493189671)) (node (node (lf 12819112095) (lf 1106053) (lf 12819112095) (lf 12819112095)) (lf 136901614280857) (lf 7449862223) (lf 1071985919098699946))) (node (node (node (lf 6198790635083801870468) (lf 132506789224625) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 1187924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 532543) (lf 423388948615282762)) (node (node (lf 12013756563) (lf 1157563659344281792) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 12885590080) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 2105565)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (lf 3557187619) (lf 13490495625) (lf 131407143297191)) (node (node (lf 10805829785) (lf 13422862408) (lf 10805829785) (lf 10805829785)) (lf 279255615845777434) (lf 12396716465226540220432) (lf 130307900350669))) (node (node (node (lf 1679493) (lf 1728691) (lf 1679493) (lf 1679493)) (node (lf 22542538801160) (lf 16912621692) (lf 22542538801160) (lf 22542538801160)) (lf 35738356260897) (lf 990912328639266970)) (node (node (lf 99516339626131) (lf 3260685) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 14362001492) (lf 4228259887) (lf 4228259887)) (lf 125907840344261) (lf 15369789635)) (node (node (lf 6241361947) (lf 3342673) (lf 6241361947) (lf 6241361947)) (lf 29140480991253) (lf 981897982156300482) (lf 128108608430249)) (node (node (lf 6644129827) (lf 16912449541) (lf 6644129827) (lf 6644129827)) (lf 1548349) (lf 5839151123) (lf 9298240007367613317292)))) (node (node (node (node (lf 1335443) (lf 1080995317645164718) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187765) (lf 52232641470487)) (node (node (lf 1695903) (lf 8389361724) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728433) (lf 1135028616763637916)) (node (node (lf 963853893275631750) (lf 3178785) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 62125695688749) (lf 15705342052) (lf 62125695688749) (lf 62125695688749)) (lf 127007486189767) (lf 130307766132901)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 3422871575) (lf 14832738501) (lf 130307900334283))) (node (node (node (lf 319495) (lf 132507192107185) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 10201735192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7084401006900703232156) (lf 14430052505)) (node (node (lf 5570207763) (lf 7382745150) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644359235) (lf 1004422578034032798)) (node (node (lf 12416393365) (lf 3260715) (lf 12416393365) (lf 12416393365)) (lf 132504104607919) (lf 360328107062231048) (lf 56631426072614)) (node (node (lf 14966579355) (lf 1187973) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 16040730831) (lf 62129722662957))) (node (node (node (lf 368657) (lf 9445818464107209818288) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 14630920282) (lf 127005338427555) (lf 127005338427555)) (lf 4228341807) (lf 423388398255423514)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992683) (lf 126456722931776) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 1712289)) (node (node (lf 120409073885339) (lf 3342661) (lf 120409073885339) (lf 120409073885339)) (lf 417811) (lf 1486230763086635074) (lf 9076843046387410583718)) (node (node (lf 12953329821) (lf 14362386518) (lf 12953329821) (lf 12953329821)) (lf 103916399648939) (lf 16174948559) (lf 139104396091621))) (node (node (node (lf 918828892453732484) (lf 16577781975) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 105563317338136) (lf 128104447402149) (lf 128104447402149)) (lf 35738289143840) (lf 68725718605909)) (node (node (lf 810733704834072708) (lf 3211535) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228243495) (lf 1917012) (lf 4228243495) (lf 4228243495)) (lf 1026932878448541828) (lf 15504007331)) (node (node (lf 4093878293) (lf 3277149) (lf 4093878293) (lf 4093878293)) (lf 29140413874196) (lf 1679437) (lf 136904835899593)) (node (node (lf 12013838499) (lf 1105937) (lf 12013838499) (lf 12013838499)) (lf 68723839311931) (lf 14430134467) (lf 62129856897071))))) (node (node (node (node (node (lf 286727) (lf 13503521126143398363182) (lf 286727) (lf 286727)) (node (lf 12013887651) (lf 11275395112) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 51132995625029)) (node (node (lf 385055) (lf 16712130793) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 125354526933016) (lf 128104447402121) (lf 128104447402121)) (lf 106115691421857) (lf 68725718556701)) (node (node (lf 2080579607) (lf 3178773) (lf 2080579607) (lf 2080579607)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 47834058006599) (lf 59930162520101)) (node (node (lf 12684861595) (lf 3277151) (lf 12684861595) (lf 12684861595)) (lf 99517816152213) (lf 7315529805) (lf 132506789159081))) (node (node (node (lf 73733) (lf 62129856716849) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 15301927012) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 47834259308566)) (node (node (lf 270353) (lf 139104127525053) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 138549740404776) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595545760) (lf 6376087583)) (node (node (lf 13745439023113) (lf 3178789) (lf 13745439023113) (lf 13745439023113)) (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (lf 127008023109831) (lf 8707908163813707907236)) (node (node (lf 6375596059) (lf 3342703) (lf 6375596059) (lf 6375596059)) (lf 4161060886) (lf 5436465223) (lf 131407411765419))) (node (node (node (lf 1630343) (lf 141303419347177) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 9298023808193998979228) (lf 16711753881)) (node (node (lf 3025491222364862709779) (lf 17249050865) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 14161584323) (lf 1827025)) (node (node (lf 50031738740763) (lf 3309873) (lf 50031738740763) (lf 50031738740763)) (lf 7084346957107568115856) (lf 13490512069) (lf 131407277777095)) (node (node (lf 1318945) (lf 12080021509) (lf 1318945) (lf 1318945)) (lf 1116998273120665752) (lf 16040714439) (lf 13429734148748914294828))) (node (node (node (lf 630813) (lf 679987) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 1916945) (lf 1384489) (lf 1384489)) (lf 106115691405471) (lf 122610245066955)) (node (node (lf 46732801155093) (lf 3350935) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 117661166649416) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 6778806339)) (node (node (lf 837756402579759250) (lf 3162443) (lf 837756402579759250) (lf 837756402579759250)) (lf 12148170899) (lf 120410282221763) (lf 128108608659657)) (node (node (lf 2885984291) (lf 15435874309) (lf 2885984291) (lf 2885984291)) (lf 105015911211163) (lf 1728595) (lf 139104127590605)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192058063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 24741763391523) (lf 12483354682) (lf 24741763391523) (lf 24741763391523)) (lf 68723839311917) (lf 50583239802948)) (node (node (lf 1302673) (lf 17249018041) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 138548666662936) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 14832853197)) (node (node (lf 5838725143) (lf 3162391) (lf 5838725143) (lf 5838725143)) (node (lf 12819226795) (lf 125358956118106) (lf 12819226795) (lf 12819226795)) (lf 56630687948871) (lf 59380406698020)) (node (node (lf 14832378013) (lf 3228003) (lf 14832378013) (lf 14832378013)) (lf 846777897163571364) (lf 14027432139) (lf 8855486620552901755048))) (node (node (node (lf 1122437) (lf 508967238280806448) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 1917063) (lf 125906229436579) (lf 125906229436579)) (lf 106115557138605) (lf 16577716439)) (node (node (lf 1319057) (lf 1153060608667254972) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 12080283700) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 14967070935)) (node (node (lf 13745371906056) (lf 3162407) (lf 13745371906056) (lf 13745371906056)) (node (lf 91882494582086001678942224) (lf 138554572243056) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489772093574) (lf 1892455)) (node (node (lf 3468267126628559306774) (lf 57349) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 136902151184565) (lf 7449731147) (lf 8781713157805590528170))) (node (node (node (lf 79791760533807327459983364) (lf 132507057660081) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154436131) (lf 13422362641) (lf 3154436131) (lf 3154436131)) (lf 4362592315) (lf 52233044189211)) (node (node (lf 14161191059) (lf 141303956250817) (lf 14161191059) (lf 14161191059)) (node (lf 4094042157) (lf 131953878499386) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 14966988961)) (node (node (lf 10404369013426501156891) (lf 3277117) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1466419) (lf 14027399365) (lf 128108608413863)) (node (node (lf 10625612834976808796176) (lf 12885426181) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 279256166205636634) (lf 62127843434569) (lf 132507057873101))) (node (node (node (lf 1417361) (lf 2023603) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 16643981329) (lf 26940786647049) (lf 26940786647049)) (lf 105015844126878) (lf 999920078253867210)) (node (node (lf 83418980840616371454885892) (lf 3178765) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 15705112648) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 13060754226330580041762)) (node (node (lf 2214830107) (lf 3178833) (lf 2214830107) (lf 2214830107)) (lf 1482805) (lf 129206509461699) (lf 132506789404841)) (node (node (lf 3422871587) (lf 16107044869) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 5704933395) (lf 8855504637150434525356)))) (node (node (node (node (lf 1204359) (lf 1080995317913796814) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 13422878792) (lf 29140078370853) (lf 29140078370853)) (lf 95507501207548606221221916) (lf 50583239688212)) (node (node (lf 1433735) (lf 68726792364093) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 109962437656616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171361) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 3195163) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 136354072559706) (lf 16040583343) (lf 16040583343)) (lf 113812943986883) (lf 128108474425541)) (node (node (lf 8117414157133615939732) (lf 3195245) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846777897163456660) (lf 14027432133) (lf 131407546245347))) (node (node (node (lf 1105927) (lf 132507192107241) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 16912449543) (lf 125906229502117) (lf 125906229502117)) (lf 139101174472861) (lf 2040023)) (node (node (lf 1543675923) (lf 901214) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 6644342851) (lf 14967038111)) (node (node (lf 88520954912905) (lf 3162411) (lf 88520954912905) (lf 88520954912905)) (lf 132503030849709) (lf 40136939708425) (lf 61029808136231)) (node (node (lf 14966595743) (lf 139269) (lf 14966595743) (lf 14966595743)) (lf 106115288604825) (lf 14027448523) (lf 1941613))) (node (node (node (lf 7379382255801213173892) (lf 9445818464107210014928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 14362001425) (lf 96218610196643) (lf 96218610196643)) (lf 4362592303) (lf 423388948615282714)) (node (node (lf 14161240211) (lf 3162371) (lf 14161240211) (lf 14161240211)) (node (lf 7315365933) (lf 117660629778496) (lf 7315365933) (lf 7315365933)) (lf 46734143692867) (lf 1810593)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (lf 3557187603) (lf 15638077641) (lf 9076870068535266394310)) (node (node (lf 12953329823) (lf 688133) (lf 12953329823) (lf 12953329823)) (lf 105016045559987) (lf 114912858317001) (lf 130307900350637))) (node (node (node (lf 1417373) (lf 135255098540210) (lf 1417373) (lf 1417373)) (node (lf 26391030841352) (lf 92369177608216) (lf 26391030841352) (lf 26391030841352)) (lf 35738356162593) (lf 999919527894007962)) (node (node (lf 99516339658901) (lf 3293453) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 14630469716) (lf 7449485359) (lf 7449485359)) (lf 918844288368394372) (lf 15369789603)) (node (node (lf 2214830101) (lf 3178845) (lf 2214830101) (lf 2214830101)) (lf 33538661720085) (lf 1053955576194228418) (lf 136905372803301)) (node (node (lf 3615787041520735256611) (lf 16912523388) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 35738222026805) (lf 6107586627) (lf 1957999)))) (node (node (node (node (lf 1597587) (lf 1076488969238724782) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 14362402902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557187757) (lf 47834326425623)) (node (node (lf 1695919) (lf 68726725247036) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 125355600674856) (lf 1400875) (lf 1400875)) (lf 106115288670369) (lf 1826911)) (node (node (lf 963857191877664902) (lf 3211553) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 35737416622121) (lf 131956697071716) (lf 35737416622121) (lf 35737416622121)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 4228128799) (lf 3162479) (lf 4228128799) (lf 4228128799)) (lf 4228177943) (lf 15906480325) (lf 130307900334251))) (node (node (node (lf 581639) (lf 141303419363561) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808194401697964) (lf 16711868569)) (node (node (lf 1812127763) (lf 7382745150) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 105565599039546) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5570650179) (lf 1827037)) (node (node (lf 12416458905) (lf 3309867) (lf 12416458905) (lf 12416458905)) (lf 106114751766697) (lf 40136872591368) (lf 60480052314150)) (node (node (lf 12819095703) (lf 10200743941) (lf 12819095703) (lf 12819095703)) (lf 864792845361676440) (lf 13893198023) (lf 68727060930637))) (node (node (node (lf 630801) (lf 9445818464106941382832) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 15301640209) (lf 783718705347707014) (lf 783718705347707014)) (lf 4228341791) (lf 122610379350219)) (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 15705047104) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 2105505)) (node (node (lf 102815008776339) (lf 3162439) (lf 102815008776339) (lf 102815008776339)) (lf 3959840803) (lf 1486237360290627659) (lf 9076870068535266164902)) (node (node (lf 12953329817) (lf 14630469637) (lf 12953329817) (lf 12953329817)) (lf 103916399648923) (lf 14027432137) (lf 132507057823949))) (node (node (node (lf 253969) (lf 136356019618006) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 109961363914776) (lf 101716705222823) (lf 101716705222823)) (lf 35738289045536) (lf 51133398294557)) (node (node (lf 810733705035423876) (lf 3244303) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 7449468967) (lf 16107044948) (lf 7449468967) (lf 7449468967)) (lf 1026932878649892996) (lf 15772442819)) (node (node (lf 6241361941) (lf 3342685) (lf 6241361941) (lf 6241361941)) (lf 270245118056103956) (lf 5167996997) (lf 136904835899561)) (node (node (lf 15235063971) (lf 1187975) (lf 15235063971) (lf 15235063971)) (lf 33539064504365) (lf 14430134419) (lf 7584211023))))))
set_option maxRecDepth 524288 in
private def p2430839 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x339e1ac83a299cb112422d84a908462922671c4e30e19338626c85030a7d337e2f988d899bb231c4544cdb8f6e22c266cc24d0e79335e2f685ef16a133561b283670045334e273870c99a309bc0994ccf93f626e405180df01ca2d42666c63b14a2139452a4cc1874e0e9422a835119812dce0e580e30259236e4d688da91bb237426f8b7296c32d840464ccb8a02189a664c10b0c4d331e08583a4998b0d441d14cc381c60dea5fbc0e717ed330652283ab149932fe14b87f704861cea65ec35307ee0de25acc50116b21c3265dc8ef00d532e634f86e0996f17a46574b3b967623c265ac35711b12d6626a855891b323645ac4cb388920fd42544cb18a16188a657c0e70c2132b6206889c9957039c1bd4ca989ca1c325f9c5fb17e526960468807120626244d24ca78c6618d42954c9590ee134464a866111513296340868300d5328e0738ca184360df24b3c9ab12cd1106262859109f910fe2208077087d30962f08c2481a7034c08d4bd9886e2f6264fc59b0b2e1c8a64ec81104ba1d6264ccc9919371a643f388a899332fc464bc8a911561a6c5ec4c95971e15d2637c52718dd324e2d0807d0d361fca648c59d09ed323e43e80210a4a1d5c3ae881104bd323631b8b049917167427e4c899022217a643c63714b1320663e87e70fd23202642c6f10e51320e63e87e50fc632065b5807d18ff10dc4564c7d915222ac21a8b6a98f7012c0994b6b8d2e2daa63cc433072131de28e8756973b20445ce4c758cf222b2607c18f0b42303a639c4f10e5131c6185885698df203c3ab4c6d8f6e1c8a633cc6918cd31ae121876098d32fe44eb4c6784e226fc31c89da98cb0bdc23f4c6385ce01f2630c7f718bf115445c4c5d8dc6090c3ac4c5b915a22ac1c88193169531661da889298af1be43ab4c5588aa22ea629c32b04f109c6085827098a321ac627c2350ef61c92626c5d90b4525364d6894c9897142c39c4c438de621da138c271186f00ac0148c36982308d43bd86f30f961c925f1c5a9182126be1d58bfc84e3271c4d7827093030eac5f14271804e00a40838c43139e04cc0e38061136e09c445c88bb0b6a073c48e88d91302312a138c02b004e11241cf845b1396107425484a706360eac1384c4b8d5a2ee44eb4c45935626024d7c9db188a26ba624c2b718332cd443b4c1386c610741c749af804e00a409989cf020e01844db802d135e073c469891d13de236447d8c13117222dc230808d0b6216a431a8c18982726dc4d78c12988f0eac1a284a2988b041c621c02d0052275c3098bb910ce26dc4d78455117222ec1d085b50d5a0bfc482c98b11cf023447389049883100c1e74c3f90e61eb261ec1650ced30ee4f38c2713c530e64338612986f0d441be4c35885222c2619c16507e530c63ef807c985f10cc4564c2d8f96216a615c803116d30a63db889a984f00b40158bd0984b1f7c4304c238fc6303a610c7f9183f1b9439c4c1d8dca1cf260dc6e50ff21cea60cc53d13a5305e28f8756982b0c4c0504c138ffe20040464c118b5622da607c7e500f924564d58914981b070c2364c0b917616d445c4c0987ea22b2603c36307d93016046814d11fa245e4d6891698071ee45d44c018c4616cc45b4bff8ffe22da5fec345095509c613889c297f710a41f64bf9805a00a45fbc5e90c252fd61fe889c97e71ae42b8867697e31fa403e4bef8ee62fb61dc889297d71a7c45b4bb9805a00a45dc4be9875e224a5f3c6bb0c652f9634f88ba97c70d142564be187ee0f325efc5730ced2f761dc8bdb868a0a6a5ecc43500f92f5e3fc88b8976b02345da88fa97ab1ee44f148e391c605325e9c5090e712f463728710979f236449b82a0979b26a44994bcb811a16940504bc986a62f1e015802906f92f163e988aa9787143c31185b50e712f061d788cf11252efe28f875c977b23fc4b1c9a912c52eee04688fd11ba24e41504bb98bd6184a5dbc7670eb92ed646c891d039d2ece2f589d6927b10cc25648e39236238c49e82a09763268c49e4baf86a6100c1bc4bad8dd617cc4344bab89ca1c425d4c6e50e1d2e9e3df87c100d52e3e2c98b8e974b1ca4392859f0fc201f25d1c7290e4a167c27b4b978b8e2e5a5d0c2b70f692e7e12c87730eb92e7640780a0973720243da4b9990f221da5cbc31701412e560ae816502c62e5401182ab056201f42b180a0972b05740b185670ada01f415380a09727165416f807c9723165433a4b8f8b2a22a25c6c87507be19c25c5c2a707dd2e2637b8876970f043c0868b3e970b036c3084b83841a1caa5c0c3ed038619c25bfc1650ce12df608583a296f713943074b79849a0e825bbc10b0c492dd62d087aa96e7236c0074b7181c218425b7c72b0e461dfc11c4b4f801e08745a74b6d8c0618040114b6b8d2a01f25b4c42d16952d9e1b4836b00452d963d687b505d6165403e4b638626082a5b0c8fd16bf01ac5aec8dd11e12d6e46c80e116b3235c0074b578dfe15cc3d94b558dfe1c040114b5381d22d460078b4f80d6235c4d588ee969b23ec4d5896e96971f6c3ec807c96930d8c20e83ec968f116c45c4b458f722d0e206889a8a2f145c5a0c56d09a52cfe1288253167b003c04688db135a23f259dc8dd167323f40464b37899213143d54b358bfa17fc0114b3384b21d72598c031019606140b3808f00f9) (ReplayFast.packedGroup 6 0x298409a867914aa17a430784e514a222643dc8a6d1a831db46ad499f9356267a453c35306f11d4645386910ea134de19588349a531b946a64d1b849a1cfa3a8ca75026a1d44532867914aa17a436a86450c8228f4528850b1a3629b43fc87390dd61bb43078611113213843e08cce9a3717a45bd8a61016602c43bb88611a2b1f2c5344ce58cc221da66ac9bd13fe3352616c0b30162202461647518ea219045284751826a29a44538a550bd2339437c88790cf22dec53086d50c8a28f444989bd13fe184430780e709aa1d445224d0187d221da672c1350cf21d943b88a6114a229545aac5e916f5229631085408ea31ca41c1822f16da21da09ac135190e29c2393c7a90ced04d652c813514ea1c9c53686790daa02cc05880af113222743db83f510ba1fdc45c844908aa34da35fc0b301621edc6d3413594b21c9c53688a70122023c52a813510d621bc43e8a650d7e2934236845514d21f343a888a516aa0e8c45c835106b21fdc5228a490f5619945fd4b55914e27ec05189b911721fdc40187ab0f5a199414f83ed14920d641ea88bb0742069c05f8733167e17b443447518d7e293422a8d148d7f23246728d14826b29643938a6d114e17ec35f87510c66040409a8091011e01bc4de89ff1a2a229445088c908da22e41d18a690fee0d646808a4916aa04546c14d159a2a22e23a8c8a70e4e29b42fd8751114e1afc04880931a521fdc40f87cd1a82346c4648c5f14993506532850113fe024c39c86e31a7e2d1c43b852b1a9e2922694ca650a02229c6948d4111421f7468a8c1f14c135065328501012201bc4de89ff012629a468086e30dfe1cf4295824d1a81340643b87ab0f5a15cc1038d008ea3229c2fd86bf012201bc4de89ff012601c4292875110ee2d9c6cd86770aee1f3440487ad040e0ae23a8c7430ea234a26d3ca69101221726d2c7a907e5368e3fc8da194ca367e37c8a68826b112405880af08b611545248a4d0846128c09a8d829b3b08d41494727914e1a443934d9b811e01b46ccc0d502cd365e3e98d4e9a27039c30b472794aa229c35f867914ea1b5431a863914a228f46898a6510fa28f452a88810bf602c4057808f137a27fc0388a690df2226444e8d3d0f6e0fd45308d8b1b1e13dc522835101ce32b41be8a4d041a12b439387690789362e43e801f0a4a046c3194d13914e17ec35f808f00da29a46ca8a610de6344c5228d8b10de0d8c1b38d8f02ce2f7a6c5c72f10420244049881d0ff2362a689c0b1015e0d44073837b07ea10345268d130951365637287b91951364e3fb87ac9b23139430b4d8f937a27fc66a88769b1b0edc2514d8b914e19e444c889d11722d1c53487b707ea112452487ab0cca0fb26c4c691114d35ee6bd8a649b0f128c6c2c4491171360e04789ff0236034c6c0c0d107d935fe1b688769a3702cc0588091012634a468d88609a2b02cc0588d1499cb02c40578ce49ab702cc05887b71ab6216a6bec2590eb135ee3fc87389af31fdc45c4d6186c6310a6a9c7650eb1354612183a68e331c6443b4d0196ce0ae2675c53904f130661b38876914f297403680710cf21b546b08a59190e18d431c8a550d3a294451e85eb16f6298460c88a6994f1bc411a87690e5130662f580910126329c40d881d0fa61bcc43e8caf148a306426a860e994f1f744558caf148a10cc2148a4d19d6292264ac44f1171229e51e85eb0cf2184430784d5195e291464a886b10de21f45328d01114e1f746538a6d1a2711245eb4d01816602c442e87231a5e1caa653c0db147a02c40578d01072a12a46a84c958d7e26f44ff8093192a1b8c43888730de21bd437b8869194e008c0688d531a2532560498c9514d130664de89ff11561cac1c2822f183132563e988ab0f561cac1c28c949aef142c60f4d758fa629a26b9c5f10d422dda689c3591a2524f605880af075e24f26b8c01d004218126b7c77910c135b63b487229ad70e7c39f4d6990ca0e826b3c3a3170e0e826b2c8ff0119358652e86a11ac1358e28586269ac329742f889fb014619e432a88b71176188c31283010b6606a425c808d11fa26b44b48a550c1e15fc2ae4d5f8ec61c8a6aecc55149934563fb8d1510b9356e4048a689ab312e42ae4d578892128a6aac0d310ed354e4398091011e01bc236846f08460fc4455879f057533b600f816519d9354611a83c69a9f21d42b98b5707d219da6a6c7b90e19352e2f388769a9319e444e4d47880622726a2c10101b1350e3db88989a831e1c5204d3f8eda1de453286e514c134f63dc88989a7720743d54d398ff222da69bc4a9149934d63808ba09a670d441bc4d318f6e22aa67bc50119ed34be11a87929a5b086c5d44d2b88aa22f2694c0b30162217c450885a9a4f1fdc45b4d258f6e1c325dec511177a0232691cb6710ed3486073837c9a3f093439d4d1d84360de268dc7cd103d346634f8c549a2f1be43d54d158f9a29a2689cbfb149134463798a689a1f17a46584d0d816602b404989ff00e226f429884fd0ab1342e1fa889c9a1311541d34d07865609da682c5e90c49340e2f48b769a03036c0738391148933fe1a8837a99fb0cac4164cfb8cf21b8267cc5e90c1d33de3fb873899eb180c0b34cf38766224a678c5e90c2133be34888ac99db15dc33b4ceb816602c422788b90fee231c42e4ce98216)) (q (ReplayFast.packedGroup 6 0x129c17285a1031e01f25cacb9515ed06ce0d983b715020eac557835104ce11c42998dfb02160e8c1d282431432275c529846108c638146fb88b69c0b1aa4046890111f6268c4d5892311d20144097813101c6073a6fbcbcb15f62bf43ba86f91c6537ce0ee84a8987f1b9457c4bcb8fee1fe457f8b5d868a1e1c6ef48db91b6003a5acc32d12bf01ac5ae894292b330fc1f5493393522562140c2f505e60e820d9c2811c022abc1a88781036637ec4998e25038e385c25349338a66099c5298a1913ae190c5408dfb050206cc7008aaf02160d443c083a504860a64106837907ea129c0e3813100a223a44d588fb07460bf44af83391436295423181d7179512862528e0505390a0671781b315f237cc6fd86431502042c32084a1068a2bfc6fb831b10d618641338a53143220b441a87f70b9a16ac43f8d31100223fc3148b590a020a043ad48ff8d5622d404683a7074623fc1ad89a91266095271ac86716ed38be6f98dfb0c8218643ba887e9c2b26b44ab4b598c4a18a44318b589bef1edc3dc8b01084622aa6f9caf9036637ec52a89d90c862a04085895f06360d1419f8aff1a622bec3ba8df31bfe20b458087b71beb108c6e388ae9be71fdc57e86f90eb21d5c1218501074a219c313495f9bf6190c540810b0366128625284ab07ea10740e38aaf06a20de41d28e25041a37ca0d9cdfb0c3214cc4ec81b312be21ac43788d11bee0c6c1a284a1093a2bfc1f68df50f02380455783511c6238bc540810b07460e94121887f11962c0470a8e338fee22d47194e318196061407e4df592be21bc6fb849d07d60d1457f84a1067e0c6c6fd88d10c3206cc2388a531432276457c8df507222abc1a88e2f1502042c1d183a505fa090c43f84630eea38c414c80491c4a04bc07188cb039e2c0448e87b9135620b447d87ff011938ce31485010eb538c60fd823e9c5f014c0a04df592be21bc6fb849d07d60fb419f83391bf6234430c886d10d6286c52a89d90196061407e807d1826089c15d8df509de15a4269851b10fd37de6fd81b312be21bc4358a5513b238bc57c87811c022abc1a88e311502042c1d28243053637dc71281c7094538c63c08053053a0a6c106822904660df41bc80db07ea05041f581d9061a0aec03e87d51bb938be6fc88cb16021ee4715c89b07ea382636f84a292bf37ec299826714a6275c50c895f06360d1419c833f093a2bfc7048af90f02380455783511c56190c540810b074a232c1218b011c0e2bec3ac87f71c2b20b441987bf1c2938b6101820107d538ae43986f30dee38a615d83ea9c13257c1a28aff063637ec2998a531432232c58087b91a7a20d44168dcd0b0a2f8c2e98801169937d65b38e090045257e6fd895f0f02380455783511bea0fd47144df592be380455783510f0237ec25181c71c4a0a6c12183a50216190c540495f9bf62be46fa895f07ea107455783511c530de46fb820d04860a741d280531c4f042c540495f95f237d46fd84a3038e389414e829b041a37e412181c70a66099c52989d71432306c57d825b1c4e2a040858131074a0144432886711d21c44312862713561aa4258895f0a25389e50d8a5503a6028428e8afd0df2204c3ab4df58f0e2bfc6fa83f50846379c5804df59bf61e1c57f877515f6128c0e38df51c4b01240298a811b03042c09841b39bf6186450d81b3093a36020d9ce251c022abc1a88781020237ec30c8a1b074a090c14d8df700a6128c0d9811e9c4b389424e8a1b1bf618646c0cd810c860472712caf91bf2286c6fd86191c4e2c043dc86431c49389e21184a31b0206cc0904e25823e06cc6f484a29c470d441d24df58ff2232c6fa87b9160138863fb8c5798ae2bf270fc243074938761f683ef06d20aea368c6d10945386e4558b009c0f1fe470c83511172118c2308e069c330944376873a9c2f29544ec83f50846108420f8379160201f410684f511361edc3964e1594a6286445b88b917c6174c0d68461169934c63fc8dff1602108c252831b1a6220b2709c56b0cdd2d365a6808c9c2321d459a8e0f856e0faa706c8cb1601382e1b183ea9c13032c1f64e078ff220b441987c117c6023447e89ad11e224a45d3822101c60df2702c3f51c0708341bc4df787ea12746fb4e01846a304a6ffc7b9105a226c18d8dfd87ea12926fdc63515e937e64698afe9bef0de41068294972b2e543374d8186d636026fac6e50e1e20b439d820d063637ce12182929be317ec43b4def83ae058c0e24de19bc21ce26f6c785112537ae3bf88929bd30fd444d4de78f72226a6f2c7b91059378e2f88af69bc3218c3134ddf91a6178c42f4ddd89ea1c8a6edc3f307d6061c5b24dd98f6e20d2618c73b0e7e219431083a48fdb1f8461847eb8fd601ec3f64dd79356257a6eac70f0e261b9c2744dd386b2116c1e74dd180f201dc3f7446b8cde0bac0c38b8f00f911a6235809b08d1373e28586289b9b118c6e5c6ab1175372618882ba9b8f1a6434d807c9b8b169c3114dc380f201ec21e4dc187260e3c0c880f89b7f2b346dec3fd15bd2e8e5d18dbb806a1ca26dcc6e5195136de1ac844b074136d63c28cf29b6713945744c15808a30526d8c0450626097a6d7c7770e5936b62fd86709b5706fc3194da98ce219cc26885769b4f1b945914d83935623ea6adc4c50aed353e5328d8914ea) (ReplayFast.packedGroup 6 0x23dc18d833f106620b42e787b71bea0d4445c846108c6023447e89ad11e22d9c5d3495782fe227247bc8fb1a622abc1a8864d0366099c50d8a5313ae29544ec84a509560fd421181df1602015c6ff84a111362be447b87691c322bea47dcd31155e193452a89d915fa37e419f88fb1602108c6e384a7115e07745a548fb9a622abc6fc833f06720c6c3fc8afb0ffe20041a8864d03662b941338a5313ae286470d88230f721efc57c8769172a2bd46e6808d11fa23ec4d689ab11e2255c4748e0d009a13b270dc7f915f62bf437c87f7143629544ec883511360fd425381c703ba075c0ef807d01422a042b28e370f561f5457c4df98ff22bec57e86f90fee19340d984a51bf22bd4624c87d189134c632681b315ca099c50d8a5513b2107470084a5094e2be418d8339067e071c0ee81d703be028403e8a811a6238ac71b882d1bfe1edc70d4e3795f617642d28a5314321fdc400882315fa38ec2b28af50d6a149c2e54d839b060232715c64d143629544ec841d094a129c18d8339067e20cc41a8b490fee1fe43db81b103062bec57e80a100fa1be42b287aa9c3f0b7c15d4e118a163782706cd23174d37d66fa8b009c0f16743954df986a2286c52a89d9094a12ac1fa81df06f22a0402b820d0216387c149464d8c9a37e26fbc2d506f113b62a08543096213b259dc4151139257e18082ff074119360d98ae508e2099c52989d7143219341db83ab15022abc1a88df715ea042c1d183a508c2118c12188cb1602348c70188b712be1aa459d8ba69c07118c230810b04ce294c50c87f90ffe2bec0468afd0df238cc480876913462be449187b9039e38ea6fbc1b315ca19341db8a8107562abc1a8849908e2099c52989d71432232c58088ff11df22e4230846312be1f046918ba711de23c44d589ad11f6250c046832d0b9e20ca691c0e3082a0dea47fca1b13b21fdc3fc8b9515f62bf4142887d1c221be43b085251a451936238826714a6275c50c864d15ea23fc4658b011b9a22e445b84610d52023447e88fb135a26ac47889411c821ee45d38af91c022abc652c35116cf1054618889c91ff06cc572864d15ea2d9c52989d7143229544ec87f710021fe43ff8afb15fa1be44658b011b9a023447e89ad11e225e447f831b067e32943db87b9174e1eac57c816d1c0201f4557859106a21054701872c994b294c4eb889b106a22640c085d10d1201ac35085f105a6104c3118aaf0a6a38043898af891ff294c3ff8a19100206cc6e6808d11fa26b447887f913ae23fc0ef84a307ea107444d889d155e2e9c1a88c3182fe0dea47fc2671436294c50c8a5513b22a0402b810b053623fc1218b7710ce0e92326ce0d16ce2e5430c81b315ca099c52989d7143230c43dc87c115f238045578351117222dc23084630c9a382418d88330b9e023447e8901135a268c4788987174e1ab420a8ca51139193634f87b915f21edc50d8a5313ae29544ec83f50842107c44e88f706f201f433c81e303d6083459a88690e5a19342c8866f15ed30c65b38b951c560c6c4164b95943629544ec87f70ff22bec57e887d0df21d5c3ac85270a4a096c12c80a100461adc0eb815f023207125b3ce0d1bee286c52a89d916ce21b44378c3115ea21fc397876915f21ee444d889907ea19e41f683eb1c0e22dc34f86a11729381e3dc81b315ca226c44c818107ea3734238826714a6275c50c88010ffe023447e8901135a268c4788923039e38ec54081df09460c6c146883518261744557841300d530c65b388211bee06cc572847104ce294c4eb887d15f61e2c3fc87031c022abc1a88e19117211844af88f707ea382418d8e0691ef1f0444e837906f608840bf892d11ee2e9a4afc89b105638dc20a84130ba2257a5d6c06b11ef262447b4b6783662b94238826714a6275c50c8b6715ea373471f88b9116e1184354808d11f626ac4a08e410f722be47008769155e2bec1a8850b175a30c45c38de09c83226c41682cf065938fe6e6847104ce294c50c87f710021fe43ff8afb011a2bf43b488fd12021be457c89ad13461ee44bc8923113622641fa8181039e38ec54081df09460c6c14188350ec2174428086891c7b1a842f886229c77042c09888ff0c52189429b8e3990c61c325b3cb671c720c6c70387691bca2be2703cdf7104206cc1338a5313ae286457d878b0e0638045578e070c722a0271ccb6704ce294c4eb8e0907ea10745578351113622741bc837b0f721f040bf8af9174e1da44798afb1352386449582209c4b21d41f64b67943629544ec87f70ff22bec57e86f91892382419c82830ec2149c29280a116ce376c1f682b702be008a624ca1b14aa27642108b6507ba31226fbca5513b20ee431b88d11c4a37dc57f8345094a12ac210841f00fa0d1457a8bed10da384c3fb88b70d3e1a8457b86d70dba19bc2ca88609c5f1b744304e1390b2166c42f4df794a618dc57a89d914aa0ee44688df7160238bc43c8afb0ff238940d98ae50a1621ac45b86a9143222e42308dcd011a23ec4d5894111fa26b447886a115ee1a7c436847104ce275c6108af91c022abc71b87b7174e1c9457e816d082a08cc44e807d0cf2384a71bc82d1136104c1964e2f877223444498e258c6e2bd40d98ae50efe1dcc3c28af915f62bfc70bc50b184138161a88cc69bef108c45588ad094a))) (q (q (ReplayFast.packedGroup 6 0x3a647c01b191d2e1e01d8b86967f00f459f48fd815e23f264ec01b1b1532463018cec9907232464148d78056235a326c6f30c992fb63bf8bec97f70d8c5fd4c8b8dfa3272088c03b02210cc6054833097371be45cd432f81520cba199c0a90665073e05381ce839b029c0e640ed805203b2077c02901dd0cb6054832c844700ac111421f8056087a110c02b0441095601e82548a2300fc2884515807e1452289c03f0a2513ae01684ea89d300b427445d38156174a5cfc6fd173d013e013804e809b009c02645d581561752028c02700a103ae01480ea98af0ebc6094c2d8756380249ec8c51279303e3b18c2c97df00d46484bcb806a322a069c04301a514c602385308a53011c294452d808e14b2297c0470a5d14ae023852a89f700d427d4059808201622f2c0b30bc903ee01880fa81f300c407c40fd806203f21a4c0b106910d1e0588346869b02c41a641e1815e078202ac04100a9015e0208056972f011c5cb411b8086046a08fc043023d0476021811c84c70114131425f808a097a090c043024113de01a84f681ff00c407f434b81620d2a120c03304810986022826084cb011413244fd806a13f227cc03509f113fe01a84fe847f00cc11f423b806608ea11ec033047908e60198238974300c47184b9d8b22356a220c03508812cd608583a70746090c4338ccb0ebd235e37286eb0dda003c11088d71356249a247c86506b6087c38741b3974206cc2478b35068a286c52a846508ce02845e58b9d0ede2fba5e5c1b317420eac55783b71502123c59a8a1b14aa119423380a10b4a11242ee8bca97df177442f4ba1966a303c4698b3597de29544ec8b351602108c45688ab1b8e1f6c57e4b35966a21b443581b3143629542328467014211245d04bef966a21b443581b3143629542328467014211244658b01174337e443e8af5174222ec45c87b70d421fdc71f8afc9743226445d86790d3e1a8457b8afd16db15c43374b358366286c52a846508ce02846aa8e43166a0d145ce876f10be16e462b4b359c8606cc50d8a5508ca119c0508449166a0ee41db83ab155e0d4445c87f715fa1be470d8775050a1d842938648966b2bfc7218d550366286c52a846508ce028422489d917de2cd45d08aaf06a222e42248a1b14aa27643fb8afd0df22db457b88bb07421a841218af51c43149c3b04b358366112445c81b31602390c6aa8a1b14aa119423380a108921fdc57e86f91c422abc1a88e1b0eea1da457c8b351a79388672181b315fa1fdc5808d55143629542328467014211247008af90f72388444c8b35917619e434f8b350b72149c62dc6e103be19225d0c4231c022e8445588ad182637442d0823100f92e861b18c5a96db15c43d587b517422d2c1f38b6d0d2e19d25f7ce431aaa2fba721cdf91aaa06cc50d8a5508ca119c05085a50892177460783b707562a045578bcb91720d441a28afb14a6275c50c87f71796217c42e8ae50ef61edc57c86e50e1a22ec1d083a309b206ac0818b3e981f286c52a81b308ca119c05085dd068a112472188b914aa27643fb8c0f10b9390e21081dd095939063e688aa9c7f2bdc2b887aa9c7717242dd885e9bff21642de88609bf306cc2248df89aab234c0d9848f1bfe11246aa87690de2380455783511172386e3fb87591c07090c1d04d5595fe06cc22488b915f2232c58087b90fee2bf46ff86f90366232c5808a1b14aa119423380a10892226445d86790d3e2cd42df85270f6a2bd41f386a11c052cd634f86f9143627643b08259166a2bd43508af70ae2386a59aca1b13b22cd431986391aa9388628e87751c4222e271bc585105538ae2b886f910261eaa70dcb6d0cdd383607881969c0719cc57b4dff836611244698df995f62f5c57f4df589861d72698c461117131be12185010eb9312643e8c6e982f21f460b4ba790fa21da5cac2330e4923fe0c184a691e321e45f7464d8faa1eac2c88722894306f41f644978be22bd20d9c64d14aa27640d98aff068a23fc47881b315fe12843268a5513b222dc34f8b9507ea108424b841f113a01f433c85e10dc12e5625081b315fe0d143268a1b14aa276425481dd03ae2e9c5ca8c0f91de2bf25d3ca1b14aa2bf4406880b01412e5642e88590bc21774147807d01420a9c17648f183662bfc1a2864d14aa276447888ff9602108c25488fd9156303c45648f18fee06cc57f83450c9a29544ec88f107ea108420f889b00fa1edc2f0885c91e31fdc0d98aff068a193452a89d90952077457e88ef10ba25642f082af00f923be3e787d100f906ce0d98ae509420edc54083ab155e1934238826714a6275c50c8a5513b223c44778b0108462bf447d81dd0d3612a4457831b0f6e20b247dcb4b115523de15783ea91df0d4447748f18942193452a89d90fee1fe457d8afd0df223c4580842311ee0a4413f875910de22ac45683ed03122d2a47bc42314aa276425481dd16961eb445782af1b8d23c657e87f915f61be43fb81b315ca12841db8a8107562abc1a884711a4623c457a8c4911fd23c608583a3074a090c70144a18c9a06cc50d8a5513b223c457f8345094a12ac1fa841d0846108420f81df155e2c0403e805706a2178444d837909421edc106877b0ede21741498af915f61fdc12187070e7523c632681b315ca294c4eb8a1914aa27646988aaf11f6) (ReplayFast.packedGroup 6 0x291400b801b003226b27afc3cf0c9e22ea4fccafb0ff22bfa007c55d12da01ac4fc800e8347068c05f814c9ebb012c0984f5b8a16346a7acc1a9033e04c27a0c1a51e813d5e17c82a09eab1a24472897c9ea700644cb4f51803227f2742ce8501d93d3e0f382c705413d3605b85f50c493d2e379872a9e9308441504f478052009c138812e9e8b150c5274f4384222d427a0c35307fe0dec47280b91236053279fc0e906fd30063548c009e7b16cc3114f3b8d5230aa79cc2a107a53c966c18f2516713cde43c87609e6b2aec3fc8ab69e6703940994f31915a22ac3f48b6a9e5f139429f4f2d8eda305a795c6e517553ca60808ce69e4f02dc1d14f259976136c46d4f2392d22ce246ecf2110d21c441af88dc9e431ba437388da9e3f33c42c486129e0716d42f486ab10d21ba43738f029e3b17b42f788da9e371bcc3924f1984020ae278bc0e901c232ec47988d911da091c02782749e2b13943094f1391da013a788c0a5015209e2787c1430ce13c36272860f10c62eaa785c2f705fe09ca784c9b313f632045124f079376028c6408a5e9e0b12dc4344f0391c2237c48d8d65029a0bec1ea4f018c22185c75d84e719753bfe457867107ea050c1e74b718bde2dc226dc5ed09b6183a737c3a312be39bc0884efd8c1e1b8c77dc4d50e553be637c87ac9def13943894ef58ff22b72779c72b1de31bcc4f64eef8d2e31fa776c5fb08d53bae4f287d313d93ba638082ad0f593b9e43c88929dcb0d4c2008ee381d20dea0dbc1b709513b8600d801700893b7e02582769daf1bc43e58ed69dbb1bcc3eb872a9db7012c2a14ed98de23b5e3b187249d67086c3728d2d100a3aca76ac21b0e253b4e5978ebf164d3b4659787f9164d301617d8c0488d722b4454846b0ce1325e73986950d2e325a767c5c117393b362728aac9d971bac764c6ed16793b1e33d8e6a9d8b20243ab43ff86a60ffa761c37d1d83218c30587109d7f1fe45a34ebd8422085c66b4ebb8bda17bc46c4eb981ce29da75bc5f911bd3ad622788ba9d671c4459c858b16bd3ac63e4806b13393abe25885149d5b298c5148b609d5717dc4344ea98496091c59e4ea7841a32f2752c7290e460ba411c43ff87fe085c1bc4ea3865620ca750c4d5041a321274fc25f1d3b00840fc8ba29d371ddc3924e99865611ea74bc45b07453a562e385289d2717343fb88569d231bc43b288790ead3a3e37887229d1b0c844194e8b88be11745b04e898ed6224a743c14916a13a1648588f29d07163465d4e81817e197264bcb4b192d39fe1a888689cfb297400d80170032264273dc4eb001e2572738c4bd0b4e184430780e10a6a160c7384e7986b221a273bc35310d139a6734814a9ceb137c2894e73915222b421b8b4a9ce313ac4aa8dd711b21bb42894e6f92223592736c24304ed39ae273860e9cd3245c59c4e67921203aa732c3f7145d398e1ac83a09cc30aa43d84e5f856e376a314c10b0c51397602582789cb70c4418a820a9cb309743b04e57856e23bc3d64e5591de1eaa729c09f0b8239463da8a230571393e3b687569c9b070408f4e4b9c8629ea724ce43159939167218e449c8f06f40b34e4598aa2afa6adcd5b165136ee0198dba9c87116c45d4e3f8e0238c61b288769c3720fc42387aa9c0307040904df98df61d5a6c5c391072e0d9411d4059815a01626adc7b9163935560858a8499db0b643d6454d8eb21d842a68794999701e40b34c9d806600c41cb4c99808e01143b0461f8dca0934434873d0c3e0e92647c7ab14461fd25cfc7ad14731cac50fc1fb143d28d610d8bae94670e4c1c882e7047528be1a98d1c9457112c23d4a278ae6134a511c7ab05be1ed250fc2db0471286e1ac844b16f1285e10c8ba8891f0d442474a138df6323a507c8cb1931282e2fe8c9c804727c40114a0793ba283a501c9d9141527fe4e88a0693ef27dc50149fd93e627fa4dec9ed13f926c64ea89b0935b27244d649ab938226aa4d4c9e91351268e4f289a2932f27144cb4993939a264a4c8c9e1132126d643c8b9e814326f4050498f937a263a4c4c9bb131101060178040806f26cc01b4953804a254a02cc02f00b10156017805480af00bc02b404f814a013a026c0a5009901460528050809f00e4027404d80720132028c03900a102864da80a08037006c05040198032028200bc0170141008e5198022941f287c0114a0b9436008a503ca130045280e51c802293ff28d401149fd945e008a4d8ca17004526b650580229357280c01149a99456008a4d1ca270045265e50380229327283c01149919446008a4c7c9ff004526264fe8022812f025c0114095812a008a023c047004501160228022808301040114037806e008a4a9c9b10045026604c80228087010c011406b92a601aa007c953001d25264a98948924b254c492408d9312023247ac9a311e923964d188e491c3268c470495b9346256a480c9a91201237e4d488de925726a4495491193522442485c9a9121523b64d488ec8ddf26b4377498d935a265a4bcc9ad12f125a64d68968927326b449c4929935a24a2484c9ad121124de4d58936925f26ac497490f9356243a377c98d0ddd240e4c986ee9203263c37748f993221bba046c903011923d6480808c80d723e403548f391e601aa472c8f500d5003e472800e91c3238400748df91be)) (q (ReplayFast.packedGroup 6 0x29747f68ff31feb086c51784e51e1a0fd476a8679115f1edc4574ff3992e2c3a7f6cc9715ed328e1a98a15149e2bac10d8ae506fa039c6514f978d3e1a847bb8a5d815e02cc52e86910dc13dde21b8b1313da3202789c19d039d3bb628085d11bf7138429d4437886e1bcc3e98033006a1caa661cf2110d12d6e1a98b2f1c86330c5858fed163e086c1be8639151a039c57f48dd8dce1ba45ad468b8d162374604cb2f1f462b8a46ecf131eee3e8c4e78a4b14220ffc45d88b70fee1fe43ff8adf15ba3e5c56d8a2f08023a2c7d48ad48d171bbc721868b11b9256e3488eec8d171a2c1ff8353178e14cc4ad8dfb1dca30247f8821b1f523c441be8b5f01ce3b044758869009e1b9c3748275007a2d6a7f8c63516093c2673988fb086a371a604c63513ba296421b8b0892b70d4c5e385330d4230242f4886912b6086c7d486e70dd23c445ad8f07807e00ec313495b86a617a44348ee50d42256c7838ca31e122882783cf0714b5328e35086a90d560d4c5e3845b117220046514fef91d2013a4adc5e901ce32dc30984b70b1213ac346895b12f930267f78af715f21a446044fef94aa27646408af691bb2cbc4f78a3108e214cc1a983ff15fe3fb458f821b06fa039c76080e111ba23ac4a1804f04f209d417983309fdb27c453684371651330e4f88a6d14d627bc51883530d42330c58a869119022bfc58f821b145e0fd445788690f6e1b9c3748ed509ce2d6a7f5c5d300d625d279fc35308023cfa5adc35307fe3b941be8b5b19753ea627387bb1da910de5e28437141d30266048a2e982f1bc460b4f1f83ae12a2661c5e915fd1bbe78f86ef11aa2ed67f58fa9176a0ffc22d8fa1181622e45698a7d10022b7c661863915ad261e47a8b39130e1ab42f58b5f1f5b138433d860e998728445258353178e1aac3508b3915b21a4456a85e91dca30145af83f509c23e143098adb01c23c0a5dacbb51f512eee0d38bba976b0d4c1ff8bc719863eb460588b91f4220045258a1115a62ed456a4fad889e292c5088ad300963eec7d64fa986a628c45358ae1089e0fdc1ff8fa919793fae1e48e449eef3ad457046ef86a611c44658a3714e62cbc57983ff1c863f9c0fa845b0746398c5a38245181606ac17f808d1cde24fc05f8f7683eb0ffc5978af313ea29cc51b83530d561aa4350845b11722f5c40088f51672246c58085e91dca21a45af85d109c2183c29d86130b1a140c0708ed50dde05340fa83d49fcf0ffc4fa8a73146e012c6618fbb1f5a22e44008b01176b039c63d81a117693eee5f185b10a813eb645a8e8b0ba220ac7d2c58b1db53c7e7218f1f11aa3c4e7f5845b1e2622e43fb87f91f422b7c56e8ad70df23eb2789c45b11721a8435486ab1fd63e9422d853310020d4c5e38fa11496284456a8ca39aca3c4c6514fa59fd6116c7d24fa9879e3eec1e64fa586a62f1c60588b90fee1fe44008fa90d4e1a847f68fa11496284456d8b391fce3e927f6c63516123e5c5834fa986a63ea47f68cab01ce0fdc1be821b15b53fb656a8e6515f13ea61a98fed0d223fbc65583f507ee3ea27f7cafd1f2e2bea7f6cb131f2e2c427f5c353146229ac570844f07ee3fac1bd83cf079a302c45c847d02ee069c17d8fbe9fd72b841fb83531fd332ac57f4f1f91962cbc345c45b181622e43fb87f910022cb459386f90d163c7a7d6c87d0a3e3eb43b04f1f8c862a3a651cb391272245c1ff83530bd23b94602886916be3c7c1a9837701c209d40a681f11eed1a2e1a9868b161a305c5808ca316411a2e66189f514e628dc35586a111ce2ce44bf8fa51fd216245fb868a9fd332dc5804fe784361eec1be870f01ba3c827f2c73910c6188a7f1c26d0a853f86203889c9fbf0c9c41a4fdd880a3f6e3e0889a9fb324a40258e5d020614fc11184d911b53f5e17b82ff04ed3f5616a889a9fa7101444d4fd184ee09d416683309f9f269c4034fcd8dda091c39d4f978df21f4c3b38f970f593f2e262859109f1375670a8b5f043237527e4c3f51ba5381e3798e071f913bee1068efa9f931bcc3958725107e1de459b84f69f8f17ac3074fc58a063eda7e1c0b702213f0617a82769f7f3e340e64fbd83ea0a827a0cbad127e100c1a98f409f77302c45c8211034e0bec5dd4fb9865a20d27a4c7250e561df427b4f41975e3d047a44fb78be6188a7dac3270f8220b27d9c02900560dfa77cc29f0fee2004150893f175a299c77c8a629f63266c3e34faf8bd2188a7d3c04b1f4d3eb61218e629f573c7443444bd897a144a7d4cf8515bd3e9e76d854109ae14527d2ccc307fe2d7a7d1c44f1f430fdc74c4f9f81720f527cec5bf0aed3e3e7c7866e9f371f2c3914f99943e1eca7cbca1f0e493e560ce83a29f271c0443b4cdb87ea336a7c8c04b0a7d3e3e0de86749f1b23d44914f6d80963db27c5c55b0f553abe2a08eaf0a853e2622d8f87849a398a618c35318613d267a483d2982f1d9c60b4c0586a60dec1e783cd01c2069c6024f858fa622c2618c40118613e0e2c68b5e9f03293c28085409eff08441be4f7d8fa61caa661c3530802330a7bdc3cd1ef30a7c3d64f7785420f527bac40511360b2c1e64f738346374a746c8011d193dc622f845d16713dbe22d8ce89edb2f8c2d985409ed71f1450b4f6982023d9e1ac8e969ecb0f341e8836102993d8e27085429ec3) (ReplayFast.packedGroup 6 0xfd407389c103be129c0a081d50c720482843c1df0959420e0178033210d41c600a8013002241fc4d689d121060fd4206907113ed422e10d870ea113070c0de83ee83ab00c401781d5210b06fc0a050838026004400a907f135a27441a78cab13820d3c018802f08aa0e8c23e8101038e050283fc363193a27341fa907f2106274472289d9069e26ec4d980251ba60f3445c8c0b1cc60e8c23e847b034e0bec0f680bf02de0b1459c8b5f1e4a245c33d81a2a107420c00a8013002232741fa8363139a10cc84289f6a10f0d1414e5085802a004c0088875113a374c33c81430ce2276433e8990a1070d8c4e690818d3e390a83fc36308b6273283ecebb124e087a83dc75720f31d74408825ea0ef1b9c37488d8a0eb0a6414e8307069541ce82088aaa0e322ac837c7cd13d941b629a8022a0d71fe4416506790c6184a74bc637002a004c00889dd13b23a5c4d686451356419c4f2864113aa41a62728bf6a0cf004c008801513b219144d589dd0bd221cc01a80330e521df43b289d5206e26a2832c88b0dc13a5e74b906094570cac5154e9793ba042c1b189cd069e3a5a831c4e51dd5418632289c0a0bf1a8462a505d98aa274282dc82904f141661268996a0af1d643b090558ee214a2829c30116c141463dc8022a09f2dc410e821501d24136273904b89be2d42824c7b70f72411e39589e4a08b204c728504393920d8c4c9504180260044219842306d940fe3eb87d500f940f612686eb074a043446f503b80f201dc3f9503987ea0e5281bc50b199140d6286850f167940ce21c843b00f9318e45588a90e4a0654631503181ce184a817c7f710b140b60c483f0a05721bc1f683f305ba111a814c3ed05ba0fca813cc0707e20c3c70f5025846a1c926eac5d31baa25c2811c41103961202810c3a30be6114c6c1501f91362264208840f0b0a3faa80ec70f203721941bc5019846a1f5c3ea838f0726064403e4b4f842a2d3a762c6f91d89405e20987c511354056374835510d114d637287f90a6a1ce2809c03f202914d63fc88b70b6214d401f88b9202606b437287b91ffa20ac6c1896f0e1a16c42c185d2a02b2d7c80345358ff21b943dc882b0a6a1c32809c2fd1835404643483a307421bac081900f820e2cfa806c40306f5304e1d68c12a01706e408d50098df61bf44de50078b6240160d68b388be70e8c17e83a48a0717cc2818626a00703741ab837aa0031c7438f85a29ca321cc7284fff8032006c0214ffb8d4a30aa7fcc8090eb13d1605580a51e893fde3ee88a89feb1a845824fe98bd6195a7f3c34310b93d060ef84a691bb237477c8aa508b63d0445d8a05138628fc20183531a8e3f74342868716be0f3c7f68c0b034e2ce27a0c9c3147e3d0445d4fb383d608827a0c40306a6351c44d8fdd1e820f3c3df81751ea93ec6073812e9f4732ac5414f09834e0bec59c4ef991ba390c77c8f089e83100c1a98d470c9e0f3a79cc7b910553be620183531a8e226c7ee8fb306f23fb461887b70f7e084479c83cd11721fe477c4f3998620d4c2018fb3116a3ff465d8f41126e193c79c4f979dca1aa43508c0511713c2620189ef14d628bc1ff8d47113630c42c68eff975a3ec2739c6810d063a2a46ec3c903ea23745538a41138a230c77f869f0c6e190454d86a1153a1a447cb8e7315453bfe77f8eb515293bfe46189c514821a2c5514c098bd22a6246ec1f51c862374604869f0792230c77f86370c823e5c7848fa315ad3e5e34888a9115a370c175843d030e063433986e11ef716dc2f24f098d423e8c56c4eff86a62b841fb8c878c8a3fa454649e185d610f246ec47111ba27845974a5d99862ce24f0ca73146e191431b8641151e2c045868af30d561aa47f688f51246039c77281cf18f52376468863711ba321c4ee868b1611237646e88d10d3e1a8452e89e09947039c78a48dd91ba18dc58488d11f2d2eee0d58905920a1ab24f0cbbb13c2086c1fa88a693c327846778b1293c31a2c456869113c12eee4f2868b16392ed626585bf0a512d6e34d88ac91bb234421b87d30ea222a2377c8b70ff22c8a0fac35303ea2a9c51f8a05154a1bbc54a844f07ee22ec7f688b918161fdc3fc8aa315421be446e8a9f0fa63dea46ec3f706a632f41e683cf042a08745dd46ef83ea1bbc55348af92de174a377caa311962714520868b9ce61a6c784440181b6184a0fac68b03ea2ed460441f58d161bbc2388b5b08022bcc7218fe7151e07d431c8b0c8803390c6518ff91fe623745a38ff51fe63fb41ff8353178e22d42da88af0d4e3fdc20048af8d3e0d4c45789dd13ca27644f085fb09ca1a4477f87b71da93fd601c803d144a256e10d827488033fcc1ff8353178e2be450c8a2f167210045af87bb09c63b52457c69f1ffe22bc7fa8b0e915f1a444ad8a2f09ca22ba4adc69f1ff6256c5824fff9ff62bd44ad8af691bb0d4c5e38a1515d62b9410d8fa906fa3b0446e88689ff31a7c7fd8fed07fe3fe27fec0ab015220ca7fdc0af016604d43704ff986a62f1c21b8f7715de28b45338afd0d4a1a9c7fbcee5130d3fb622e8f03900222e25f8c7e717e1328e7cb8ca31fe61a841a98bc71366279410d8a2f06fa10044ec845b01c23c0c45c4ca39f2e1a846518fed163a2c4c57e8a2f09ca1a44457c3f5115e3b527f9cf110436297a7f6c69f0d42)))) (q (q (q (ReplayFast.packedGroup 6 0x1d600a801300224254439869f137a42e485e88a100ea42fe69387aaa17b42540098015002234644ff90410d3e075401189bd193a0d3c4dd89b3004a27644588f850f6e27945f2846108b6118c4c98363135a22dc3ff8b3921773c84434870f042a3c7285cc69f117600540098011212a075401189bd21721f4c4f287b7193a0d3c4dd89b3004a118422d846313260d8c4d68beb0ffe2ce46b28f2110d21c3c38684b5042a237a85cc0150026004434f89bd212a21cc45588a9208201d44e887ab08aa42de3fb88bc80eb005403a85c10cbe15d2858c015002600441fc84092085428e191895f105942560088015002627dc851899306c626b44ec81d5004642544dd89b3004a226444d81810d0a104c5af89ed21621a7c45b88bb10021ffc85ac463167142c600880150026428c4c981d5212a0d8c4d689d9113219f44c889bb1136104c01281810d0a2d7c33c88750ce219bc0b190b10ae200540098011004626ec4d980a105de18e44ee8dcd16722ffe3548bfea163004400a80132146264c1b189ad13b2425444c867d132219e443a867102c60fa41f2866f1376226c209802503021a145af891f168627fc437834f00ea26ac80580e72166281c31985bf0aee0284858812f1e2604ca859c9bb004a17a40858b77074617cc8098626a16318d400a89d50a56012c4e2881504b642be19c83189ef7077c37086431ef542b646588aca153100c44d4c9da1523272855c639140d327664e834f002a004c00883a313b217bc22d846313260d8c4d680e1018e184c1be837b02e60b4c1fa8b71137600540098025002219e42c48cbb115a24544fb867d029d32761a78c9d13a211541d190a9802a004c00890a8993b00540098011119627dc84a8899113619e41fa89d9193a19f44c890ab0d3e1abc4ee810d1a0942ae43a89d90bde0d3c00a8013002219c40a180c72153043408190a7940e429631c89c0a14700540098011212a22644ec8685113606040ea8023069e26ec4d9802508b63dd47218fed18160e8c850cb5f03562ce284ac015002600440ea802310e6412601a803320913c264f28f8513d9327607080df139227041d68c9c83ab0054009801103aa3c2446389f6a12708742048378a0bb0d8c7224f09802a004c0088a0320ba075446989d1002a004c008834f137626cc0128f0913260d8c4d6840d195a2d0c22a83a307420de423e817b0d0a22e4605819d05fe423e16a8b609e1326ec4d98025089e0ff464a8bf51eea302c1e783cd08fa05ec3428b5f1e1141760ea88d320b93c06230895f11713a5e4dd80150026009400887f7101222e445b89a908c2404c60f4705856a1eb2305c015002600442f48a0283ab21cc01a8033211e075430589d1002a004c008834f137626cc84a845507460e843828363139a39145a38c0b0356257c59c88e7134e280c4af83a11042005400980111d2e424c4cb4e97937626cc00a8013004a00443b783b1135226ac1288f1d20211c16780860b13a2075400a801300223a5c1e082910f0e1dbc4ec89d513521394372870d0f6e21742e6853b0e6e1c1284ac0150022004c4378f0110e6075430589d1212a1d644d4834f005e00cc22a83a3074226f41268253138a0a5c18d847f08f60fd485083b1135a103472089f6a14306740bc89d108aa005400980111d2e26ec4d9802513560f0c0858363140e273431a8e4507f227644ea8c0b130d427634f8e44a12b0d3c121906f88aa0e82780c60b18c22742382c501002a004c008886f069e21d422a83a3117a040434f86210c66281a305c1d5104200540098011069e21cc4dd89b3006a009401989d920de27dc84e872b13ca182c4e283ab076e26b44d5901701ce348c1be909b042a1a14780460b93ca0d3c3058869213e1c1484a889a8e0b1a1c34286e90dce0d3c4dd89b3004a225c3e287070e0a32ec1bc861311b2272406f83ad1381427e83888988c170d3c4dd89b3004a428444c889d0f8a1f0c84f870b0c160df44e48363139a101c22d8f01048a398a84fc863137626cc01286170e2205f484f50a190c626ec4d980250d0a1a1c303870d0e221f1484fc21319ad4276410909d211a279284ec015002600444fb87b7113622640c08685069e426c84a8996a13726ec4d980150026009400883ab076e26b44d5901701ce32ec1be82151d76426643490978e12184a84ac1810d0a0d3c4dd8025212227241b189cd080a390c22d8b4716be16d4731895f1342424e1268806a1233b5410d907f8c1a0df2839c63513613cb64048f2ca0e321a4382860ea0df41bc83941d5802a004c00881d5140536ee6c988b883ab004c008801520e221cc017803303aa36ec3bd83450f0e1dbc4f2829313aa26a412184e50dca1cec38689bd0fee1edc3d6830d04c936ee0098011002a41fc4d6834f10e600d401989971b760fd41bc821b211f2794395908d8f9627b26ddc0130022005483f89ad20e207544cb8dbb069e12b40e3908d1356039c63d837d1362086c3bc89e4a11b41c40098011002a41fc4d681d5132e421c6ddc015002600441a78873137626cc01a802500660c6c425872b13ca086c1bc837d04f20fd407380e101d23b0445589f7202e21a480a86e71e4223644758cbb009e1a1478641d58026004400a907f135a41c41a78873006200bc6dd89e52106265c10d837906fa) (ReplayFast.packedGroup 6 0x1eec4f888c91155424623183a31f5706ac45d4f978f863b5405ec5891131028610d80a10179380605c814a817b0d4444c837d21763b0483840a184360d441bc80150026004444b9091140501ce7cb80bd03ea426c4f28fab0cf2099c1a8888100ea26ec00a8013004a00444ec86850cfa1a1c4c880731356192485c8cab01ce1abc2fd83f508260df43388cbb11e6058c495822103ca07ac1d08869089242c44de83eb0b4a0282039c1f500ea01cc01a8031005e004c0088033076e077c31c814113ba048470081bf0bd2026c0b1886907e619cc37182bb0f421caa84dcfab13aa099c1a889bb136600c40178025202e2764342868709ca426c5af90cf11d6270402681df0c72150c0a089dd17c604046e690d18be62ce2867c9bb1366009434280e706fa139465d82151d76184a866c4131fb542e62318107074542ce27185850a7542364dd89b3004a22dc45c882b035a11842e785d116c13eae1a88015002600443218635135627744ec8cab0d0a1a1c20990b29d2f18d450340bd9f2e07d41e48035005e0054009801100663a5c1a288d3017a26c43c385e3052e377c2ac83150eaa099274bc035002a004c0088033004634f44f28899137a1edc7a540bd817a2794061d08d1f5502f61a889bb002a004c0128011113a226480b84150f6e1f0c65d8b5f137a3a5c42e88590b9a1dbc4d486e510d202f41be82150e1614ec4dd89b3004a142428288d901860e8c2f990b4817b1b9449b83511366009405e83770e22136446c825103ee0e8417c82a29f5700d4019877b0e593e5e0fa8015002600444fb8f9713560044009801513ee108c7d550b1937626cc0128ebb1b0607940f384610502257c1814fab8022004c00a89f711963eaa84cc41920b323944a750418bd642627d5c0150026004467788ad132219e485e89d89f2f0edc0fa8423006200bc00888cb03be129c0a0863908ce04820fac9cd217242c40fa89c1002a004c00889f72176232c0098011002a41044d6863913ba116c4dd89b3002a004c0088e430d423e5c4c883f519dd07d600a80130022280c0088013002a27dc82089ad08b60d6401a803301ce0e840fa90cd13ca1f7476c872d13521dec82c41f5802a004c00889ad08b600d4019802317ae3eac0fa89e913ca1da464250cd86fa090c4dd89b3005e00540098025002200cc0f2821d043627141a282970f0e1dbc4ea89a909ca1b9430986170e1a3b9475d8e829f57039c22d8359137626cc012837d1c8622e460583a3074207940d5895f02062ce47908faaa1971b9443450b1a1622732864c637140d42ee00a80130022280a85cc9cd2172272422d8359137626cc45c8e4318160e8c1d0895f0356023449f90baa1831a1444c50bb86b2116c7ba807500620054009801100660e4c1ca83ab07ea265c1e68245054142e6201845b06b226ec4d980251136351c7ba88b91c86302c7af8c310b1a30147aa50b188b60d6400a8013002218dc32289dd16fa26aa853c39309060e52050c2b501414296472894f082d425639c90638e7e1bac5c3504381ce4032820c075006200cc219839493db10741f5460b86160d220eac991024f17ac3084075802a004c008860b140e429403a834f002a004c00889ed0746040443788750c16281c3198501212a07544ff9041119618d44ec88ab115a275433c9043024e418c29f50478ffe1aa445e460b8026005400881d513fe4254820860b0cf242b2305c013002a00441a789ed0746042c4e0860b13b2183c82386431361411e84a8873006a00cc27290baa0870054009801113b2425482086110bd62644669c8cb19dd075600a8013002227b44ec81d52162334c23e81cb218a429a669c015002600448214c9d88fe05e423d41d5869e0054009801103aa008c85c90c913da0e8c86089d9212a21cc4dd89b3006a00cc823882b21962ce485d9047193a26cc0128f2119a5411e00a8013002207540118873006a00cc3db87bb208d42c61a78015002600440ea8023217243244f683a3218242c44dd89b3004a32ec6c190cb13da22e2865c015002600440ea87ff00454326191895f106542e600a8013002227648588471069e27b41d0909503aa008c43989bb136600d4012803321920c8c851824f217211fc23d87b70b0e27541fa81790e5622c465d89e50cf23aec5bd50c9869e0054009801113da0e8c86089d92162075401189bb136600948648a070c7218d44d589d50ba2173c59c8b5f0396039423e8133030214e430b50c9869e27b41d190c113b242c44dd89b3004a182c86290c71976360c2d48dc4a18f160c2c28cf8a18b430c23e817b02ee33c2861c18102fa33c2860c015002600440878107214d410e1fd840b208542e61218073005e00cc177824904a60d2c4e289e90eea0a5a66dccdb08f542c64f68015002600440ea8023065242c423d49ed802a004c008846108aa116c23189ff13260d8c4d68a03002a004c008909503aa008c43989bb136600d401989ed0ffe2ce46c190b921772794775872aa17300540098011193a0754011834f137626cc01290b91e421ef43dd886919763c74074821506f927b684a904113da232c45549ed802a004c00888b72176425482081d5004626ec4d987b7114220ac2d48b39217227945e289eca17b17ac65750bba12a410485650b9993a0d3c4d980252175)) (q (ReplayFast.packedGroup 6 0x11f44e689b10c6a2774876847b13d20b444cb831f13b23a5c741864313813a0e2f48eeb00e627444dd89b3004a042c0e48b77074e189c2d882451b063a0c79250ed9dd60054009801106ba0e8c081810d138218f45034e97802a004c0088eeb00e627448628e96a1d30d742f7886893d300540088013139a26c403989d11dd6275423d831b105227c481c82431d82265c134824d0e1e27a4371876d137a202444d875b13ee152c3e6885a9d8300bc0198787052d273603989d11dd6275423d8829139a40e417990e91d82138c389870d03ca09a43728255065e43ae5e68944a1d327544e69039048601cc4e88eeb08f60c6c41489f1005e00cc1668325175227144f4876f052d3b0603989d11dd6275423d89cd20720bcc23e882913760094760817b16be250c19789d904d23bda81cc0150026004477581d51392398c4c9889b2071273603989d11dd6275423e847b03aa26ec4d9802505a227340bd858d11e632ec49590e9074e0e840ce886506ba0d6c46f84d90e22087c137831f0a8614fc2d38d82a1d326ec4e6858d004a01cc4e88eeb13aa11ec168847d02f62d7c4b8894310520bcc19789d904da1394873c54321c314fc2d385d4939b01cc4e88eeb002a004c00889d508f60b4423e81d5139201d4018803320923b0427185870f86150c4fb826d21c227141c989cd07620d644d5812907453b0600a801300223b045015049802a004c0088eeb03aa27247318993113a40e687089f69d8301cc4e88eeb13aa11f44dd89b3004a139430b860f02ee219c2f785ed1d8223cc1d081e511bd27560ea89c900ea00c40199038905300540098011105227dc0ea89c900ea00c40198395209237a2414c0150026004403989d11dd607544e48075006a00c401990e107260e544e683f506b20e8c23d847d065627141d889ab021604940948a070c6a27644ea90e713d2329c4f284e520ce20a42a150e79dd62f5a872c4d716a1419e27290671951412600a801300224122871c5e9206d32e60e38cb8a1c301d4018803321bf10a41ca50dd9356436e08583a6a1b3137c30750498f7241244de86f313c9435e33e889ca1ab17ac33e8610a1a71cdc31150c988120de485dc2cd08f542ae1fa83eca11f23cc841c92b0441093e2d8873883ab07544e08011002a004c12790aaa0e707c47c6cbcd04a93d8e18b846c9e8719f4656424f83aa2704322824e99b7103423d4c7586a2114c08783a28a0f085c7a1428188163b8a127c1d51382190c4ea89d90bd20d4403989d1137626cc22a83a3218a043c66d84db049e11f423d81cd05023e32127c5e900e6274426d80110026005422a90c506a20e8c0878f6313ee26ec4d9802507ea10241278b3916be138463a8cf889b71aa42838622849f01cc4e8840907ea0044009801508aa43141a883a3021e3d8c4fb810d074207544dd89b3004a0a044af824f08fe22f40e68621137a247448f8bc511b22d7c4f290b309b5336e0088013002a276403989d108aa43141a883a3021e3d8c66d89f69ec701cc4e8845506a226ec4d98025081a22e45a18cad06f2302c4af8685211d336e1b7807306a2274422a89d9002a004c00883a3020200c40ea89c1005e1b7c0a083c104ce1b54087864313aa231c01190471ec60c8c66d90a29ec743144dd89b3004a2ce46c188e9123a01340e6847d08122d7c8638f629dd701cc22a89d083ab004400a801300e627441a881d513ee3bcc50141d580220054009807313a2075433c835120e60fd445688b1118e1edc011845521460e8c85c810b13b2039c1be8eeb137626cc820c8bb18162412775d0411dd541ce1a88015002600446558a029e13236c80341d5802a004c00889d901ce07540088013002a01cc4e8835113b23bcc4fb869101ce32ac30883f50bd2281c7849072a0c311545eb4f099b223c22779c40d19553bc62fd899093e7230c45641f586a232aa039c0150026004401981f500e627cc62b89ad1de227dc21188c5115a19e485d8645135632dc8644ef18026004400a8a030026004400a803303ea01cc4f98c57135a3bcc4f290611356039c32089d51de21dfc4cb804b210604ba778c641002a00cc7788ba2a19f093470250b18b7e18ca830c0730c8a27ca779c07313e641840098011002a00cc0fa807313e6315c4d68ef313d242c44a88996a1630d44017803307721dcc14c82430c6e331c4ee508382164322779c53513e225444e283b90f0a420a4a8c0e706a23282039c1f500ea00c40198073139210741ca40a184be1d82039c1f5002a004c0088073132e02844f289511de627da84dc3f51a9142365f185d29de70d444dd89b3006a00540098025002200cc8488ef313d2321437887670ec61cac4ea80230f6e433444c889b082a42343ff895f16722d7c3428a029de70d444dd8035002a004c0128011006609341d08461137a1bcc39587b70f96226444d8023082a104c3fc882b116e1cfc2c2901292a300540098011132e02844f28eeb006a00cc77940a1879200540098011014227dc211895112de252c0088013002a27dc10d835108e20df41bc817d083201a416782d704f23b544de8015002600444658e41004620d45f185390ba5254610d8351136600941be837912a2422c37486e711b2038485d495182fa0044009801513ee11c44dd80250f6e0b5c20c8951175a) (ReplayFast.packedGroup 6 0x2c45348d0d0f2e23344304d0d816602c4466885e927b367c49e8a750a6a2992666cd0d099e156249ecccd148a1d448c388ad0852292449e8a4d1b463252666c7030ea21b8c05880ad00de0dbc53486f90e024484532823f0c7633345288a550e1a1c446ca87b7043629d452088a9111e222c14e512194ca1bfc8c48a512242461453a8d9514a946163a8918511514486532870100de0dbc381823f01221edc69691211481462653287030ea234343c4888b148234b43db87b9115229d2890c2652241461e6d09185918614d453a5183899213f28c0cda3116d45fe0b28674a2fb132427c517b94d21bcc53051799c5a097a7bfc6711cf90c861aa8f7e86071184400832104920c0a8bbcb3913f626e4661c10d0736330a8bac4d50e451d7e435875ea2e71c44432837ca2e31f5427987ab0b8e134a8b7c34510b144ce3b49132a2db10a4705516b83262fbc8b4c01f01f1459e15b87b2a2bf0e4c1c7819122bd45961b1838f22c71094213807ca2c30d9437b8393071e1c9439481910b3e457e175807c96c71c043cc82e916c6376a8aec2b507d60c5c3d6515b85ea3c0a8acc899113a1efc2038cbaa2af21bc1f683f3032a0b7403e5155884205740cb515385aa0dd40358869133a1c1c3e3515189ae18341c0837b05aa07a41ab8b50a29f1bdc395514d8b42065403e4eb78bee3ada8a5c6551fd222ec2d781a5017205c418088f51aca2ce448d88df1e42052c8a4c35f10d1451e8a2869b1b8e308c21588aa9cd3197432a81a502ea39a28a2c8ad115210b461151438bd621a28a0cb4b087622b289fc76f227b096c3ac513b8f86338a89cc8c9068a218289bc8b9181600d417b8b38a26b0d9c37c886f06ca32641b18e510b2a131426587570ec2097c65391338ede1fd2898c02d00561c4a897d0e906b6237a896c707203531ae22d8b4707421fdc635512b947a006400d8017135544a61a883a0819f033c07d5127a24e0e841d1824d02162a22893cb071f0e2b12892c55317dd448e1c980cf1b81448605880ad052e2244149503386522d827dbc4b11f6d004600890329fff00447ff4bf180222fc281fc011207d23ee00888faa033004480c4c638022318a235c01108d53cc60088f30992f004464b4c7d802231f2770c0111dc1395e0088e569cbf004472f40978022025a72ac0111ca90256008809480870044021409980220262022c0110089011e00880469933004464c48fd802223f23f6c0110fd9371e0088dc69bb700446ed48ef802223ba6e0c0111b81324e0088c92984700446114c8180223202507c011141d2f660088bd8990700446414b6b80222daa5c9c01117252e960088ba496df00445b7407d802201f25b2c01116c92d2e0088b4a96d300445b4511f832a06241f74bb790de21cc5db504fa09e33c288ec6a1116d446e2c88574a233061c0b3511585b60ae2889c01122312cc64658b30a21b062c2544b3188662cc44555107831205a26cec3ab1b3940162d49004966326f44fec011131e1f6c6e3911313fe317c22a80110fa644544fe87cd004611c43fb911b131e2d2c21d87d90fb6011402387f913521be43b0875b10da21f45038829221a441c4c889b11c8a1dd434f823b0ce22cc41ca511b80221f34011887310de0d8c4c9845b117244663fb87f9193226a288bc391072a0ecc11d511580221f6c4c78b4b1186004421d8dc71159444e4c7868aa2231be4887c87d0ec11a2e008868aa21b44344d187d31379443600880230a6627fc4408045008e00dc4c48703220e264c2278c951fda22ec60588290fee1fe434f86ab132226a44de808d0df21d843ad893510da1e54338826702860d6473183d5221707b412a51098d56116445e5107802227fc04a8097131e26f45a5846d08aa2fec414815d13212d3e27384df169d441643280bb116e22e439c873b096207bc784c2fd1e11440e0f086e0a1f71be4404875aa1e71b9487a90f321f243ea880c5e30eda156287fc6270b62189287ec9611672144c0848626a1e72ea450b90f2a1f73aa459c827305a22d7a87cc24b1e161cea65cc625197204b2345c8cb0d1543de6e68d82a1eb0864879c21316a143c610a835506f943be07389dca1db1be440a87049efb090c7be50e18096438476d50dd90761b82824c409043a0e0281cc52b0c653df6192821904e53bae098826d08fd3b062c0855e9d2f13947c849bb809626ea741c41113e31a0c44e49e98d4e22ea071c41501c60e024f2c67d0c1d27362f889cc93bb086c65088651755276618d885a93ab1364373871093a30c6c23d49cd8d4218924e4c5dd10ad27165f185d4938323a402649bb8a0a14fa4d9c45916c120a635088ba83ab231444940c38bd2189a03ac66f00e717243d54035833e068445d403381ce4352018c4d70c2500be1ab8868802b0bf400a402583de07941bc401585e611ea009c6f31ef9004641489f1005e279400880c31389004600a8011002600d44d481d5139201d40188033072a0fd4775807313a226ec4d9802508f611f4192831f049a0e8443283a70e7a1cec0ce9049207216cc0bd858d16c100d601789e5105227c401a80330ec63212017c0150026004441489f11dd607544e4807313a200bc01989d508f60c6c4e689b10c6a27744e087871d820a7412183b121b9270603989d11dd60054009801113aa))) (q (q (ReplayFast.packedGroup 6 0x3841bb8f211786115c59c4d119a221edc05980af1b121b8434f8da314c23bec52c86390c6a28f452a8a5120ce039c5228c2f1ab93bee5308a55016602bc6c486e10d3e344477d8a690f9a29b281cc5e913f6028c4dc8a510c8628f408280e7196e184c1c090f109be2d3c10d88db02f623ac78bc05102653bee2f4862513f6028c45b88bb10021ffc0d491769b4735d46884da18dc21a7c6814d119b1222a261ccd8911611e8e6c488b1116a232c52683f51872048c31c8a590f46295261ccd8914c227ec05189b9147a367c23d847d06520cac89b81cb12522d7c52a84e70e1a122438986e9043d300e52a879d119629b4534864b1b12293405689fb0146024404780930fa63e141fa845508f611f4191832b0342290462f85b50ff2239c532898b0ed21ab481287a30f2e3d825e1c9fb014611ec23e90c506463efa3d1c6a90d5627ec05188b5100211f48628fbe8f3b232c6ae479781ce122477d83808a63078c4c74205856e263a056cda11a22298452a8205015a1e7453a8d890dc618d45288ca90f6e22a44638c02891332ac0738c38840b1a7c0568d1114c21cbc52a879d14ea3624438886b0dc6024c1028a5119521edc45488b107ea133c3198a690e021bfc4658489131e293439c873b0a0a14243d144cf899e14aa244c79d14ea362445488c71b4629b2102c635015b34445308a550dc627ec05189b914b217a45e180ad14a22eac65484e50a1632c416a8cf90c261ce439e8627216605fc17f90a0815b024c39784891a2201c48c180b3015a08142ac4489899e14c2102cd1114c2295452c879d14ea362437180a31372081424487b711620fd43cb8a45085210cc5248a4d0896431423d82d11e2e33e4388858d11e601ac495899d0f92367c195873b03ca087a78bc4890f3a29d46888d890f6e22c42198a4d07ea298452a8a5908522924225847b05a2431437185e9178627ec05189b909be3c5c1b08d669e2f29546888a6109be139c3ce8a751b121edc4588429149229642f486e313f6028c4dc88f32292237a3cbc79d14ea36243db88b107ea1e5c6994cc185a211ea3cbcd1114c229542f4870b0c26039c3218a3c891334445308a5514b21cbc37189fb0146024404789b901261c345d484e709be29a438086ff131e02d424487971e2e3d823cbcd1114c229a438086ff131e02d41068a5514b21cbc4fd80a313721e5c5268cc1148243d422a90c499831b8c52a8a590bd22f0c05880ad014626e414983b1147a2ddc08586ab167e33023cbc79d14ea34446c48797016202bc2198c2f094623241d5878c891334445308a690e021bfc4c780b5041a295426f84e70f2e29643ce8a751b1227ec05189b9089240e4522904b14821e3487a87cd218a22a445884891499412e05880ad0122023c14983ab08d940e652a8d1114c227ec05189b91e2f413c5a7860d030233fa102c72f012208141324d9f8f6e20944588d0d87ea11ea67bc7cd19b9300e8c08a6c8f4702d405189b9022a28f459f8453039211f23cecd110f3a04d43d18a550cf217a45328a6100e2183c2728a512306190c51e8caf148a184406d8d0d10e601bc44e889907ea1c2c1ca8c0304751e8e39786f11a9d1e7e0b283f08f3b34443cf8091011e01bc0498a6114d21be438086ff14ca263c05a879d1ec208fc3d18a551efe367c52c8f17147a039c86a8e7d19ee2924806c35320193c5e438886b0c7a045481c4d9fa02e367c0738f169eff1a143e188989e2f405c6cf80e90bd227ec05189b91efe139426f8b4f18063c5c5204f7f81d21b8c05189b90e1a1c443dc91529b3f17a44fd80a3137243c467886130d0e1a148254cbf827a03fa3d1ca6114d21be453286e3016602c4056807109aa45f438687110aa61edc3dc821b14da290465f885a8f3b29a437f8701131e298437c8a651efe367c3cf889510e621c405980b10122023c037806d012601c452a918322f608ec1ca83f521ae39f43378cf70f3a1e8c2218499113621743dc8a6ca2f73dfc3cf889510e60244047806f00da024c1d58c03041a0e541fa844319ee448686b8e7c99ef21c45bf4c038dc602cc05880ad18061c3c5d58a6d0f6e33da6cfca610df2299437f8701131e21cc37180b3016202b46cf91211efe0e4c1068c030e1e1c4453687b709aa29545d58cf794a21e1c2ac8cf710b53dfe3cf88710122023c0498f7ea2431e7c43988710122023c0498a331eff295406d80cb21aa3dfa6cfca610df2299437f8701131e02d43718091011e01bc0498f61047e367c3e187c52242290451a821b0e2243e44ab917b096233628bdc9b9014623cc4fd917b048e237a4abc41512ae0e028bdc9fb014626e44798cbb11be24dc1aa82a303ed448605880ad012209941494d9f8df2299437f8701131e02d437189fb016202b405189b911321c3c3868d2d043a08542c48a410526090c39e84b111b232ec3438a548f3f367c6888a610d3e02cc0588a650a6a29b445b88bb18561fdc534879f0d9221723cfc44910e61b8c4fd80a313721edc3cf889911361c3438783f503020b4c2c483eb1d1629226cacbf5149134363808a68999b059452447978f2e45ea49ec67d11311e5e6cf893d14da1c0c05980ad00e229548c1879714a218ec3c18ccc8f2f1e5c4458d9f14ca1d4405980af0c6e1b8452c869f1a1d1e5e49e8a6d0166) (ReplayFast.packedGroup 6 0x2ddc3cb8a75014626e444d8c51149a234c1528a6d0be62df43e0901298a3028c4dc8c5105a22d7c4fd80a308aa44dc23e42a586b229241a88a4506b6042c87f879714ea27ec05189b911a629b43dc87c10afe29845d68b5f185a24fc59c8a41054a0c0a628c45508f5300e2078fda96ff039c1c0497b859e20d22bfc1090d561892298c9fb014626e40358b5f12ea2ce4846915b106512de2da8f3c835f180c5bf415193f6028c22b8459167104d6117839481ab035403785e9147a18643cb8a75014626e409a8a6d119a234c52686490c22037c072860f113a22645fa858b05ae23945af891b02a206bc25b8d4114c912de4fd80a31e762ce418ec457100a22e20d7c1090d5600d422c81ae840b012c629413580de17a451e86190f2e29d405680a3137218443078cb7113a226407284d50b16291416b87b70f7201ac530895d0e561c8c1068235148204d429982050a1629943b28648840b012c82d8540826b298452884eb0ece12dc2588d7a81ab1e5c53a806f147a186406a88d111a6192453685330d4217a44fd80a31372435430790d71132195445b80e51f6e15fc16b87ff10021fe45af90fc81ab01bc82f8a4c80df2964037863714e101c626a8c6c80df28f40378a6114b21e5c53a89fb0146024404789b9012601c434f86af1cfa19f42f586110c1e22dc26f914a80e3335452c879714ea024404780930c6a294427280710f721f0c3e28a6d11a6293468a80d5175604d473e867d1f8d04d63cb8a7514b204d431a8a5109ca1f0c3e280d514d21ee44fd80a3137217ec338866f028615cc1028d910c261a1c44b88670bda17bc47988df03c6079c4c783d3199908163cb8a75014626e4072806b175a25d449689c51db6087c0f181e9131e21a40b286091b29035643186e70dd2333c309407189ca32a4833889b11321c4c37386e90d0a0b4c667406f94b218d451e8cd501aa294403788d314da29440478091012629644bd8d110f2e29d40388f61040a226c44e87bf0d0e300a102c79714ea43340738a59011e02440498e7d0bf604d44fd80a3137210542018a490ce219bc0b28205063a225c3df861114d232ec75d85730a61081605688b70fee29a43d6857304090c7618e8a6880e3023c04880931cfa2204038406f947a01bc04780910126035466a8a5912f6344473e85fb110204d43cb8a7500da293446a8d15148a19c4697886f18a20f1c1c880cb01f134be056867110ee0d8c6cd4d1593f6028c4dc840d091232b45a184e10d0e4542688c79714ea17ac33e80ad0c22039c522860f21ae226426a84e109ae0b5c3958ccf041a08d4520804b04ea07c40f7886892f71e5c53a89fb0146024404789b901261a7c357897a99ab04d452c879714ea27ec05980af0146024404789b901261b8431a869f0d5e29444bdce7d0cfa17ac30880e50c1e435c44c8fe90caa22dc45d84e105ae06942d7905280df04d452c879714ea02cc0578091011e024c1fa806f0dc21abc890406f87ea035451e8881026a29643cb8a75015a0244047806f00da024c4bd90d7113a39f434386850d5e17ec31a8a51180629140388a6d11a6110c1b188770ce221f4628816514ca29041e38dc10096093461cc20d04e901c652c85fb026a02b4038882114d219bc2b984f71b1e1c8c395887d1a5d300e4fd80a313724544244497b87ea1e5c44d8a7481ab035468a8a6c81ab28f43db806f00e21e5c41087f1063a04d452c8a75015a0244047809312f63d8407390d51cfa1abc2fd86710cde15cc06a887710fa34e453240d581aa366c1b4898e97870ff444d4b7381f20e524bdc79714ea02b4048808f0126226445b867d0ff239f453286af0bf621f45058d8e8f3b103c23d431d94b204d434f87a30f2e29d4048808f01262264343867d0d0a39f418e85fb1b461e723d1c5a90b6a20aa3cec0ad0122023c04981ad0356068445c87f914ca21f46c78f6101ce04b218ec9fb014626e4356898313162d7c473831d100220b23cbc091011e024c6c48d11118e232c536879d149a1e8c52c86390c6a28f452a8a5112f629846018e7d0d4a1a9c6ba87971f0a29a23cbc0ad13f6028c4dc83f50f2e29142148a49089e3fb423e8b7308f525ee68888c714da232c526879d0d3e1e8c52c8639147a18d45288a5513f6028c4dc84e512f630e41fa8489148a10a4524844f1fda302c23e847b03422dce0e58329130d25ee2728a3d011e1edc4518ca920ce1c4c37280db01ce08345328a45072a282c66a47a394aa3444463879d14da1aa435588cb149a25ec61c83f50f46048c22a8bc28f4734444658a4d1186024c048808f118e1e743508e7d180625ec61c8a6114da1e8c64a8a4908523d841fa861913f6028c4dc8a3d0c92400c07384890a660e045b98b4e9abb425c690497b9a22230c4658a4d1b12231c3ce869f14da1aac354808f0122024c3508e7d180629843db88a31aba190c51e897b0e1e219477dc45516f925ee68888c3119629346c488c70f3a1a7c53686ab0d52023c04880930d4239f46018a610f6e228c6ae8643147a17a45348895041a3bec309861109ce137c384897a96e740e45b9497b93f626e422a90c516fa1a34897897a9df7036c0738efa9abb29a430c8a510c921394654906702461c4c06d820d1aba3bee522839510ea33546d1c5730cdd35764fd80a31372)) (q (ReplayFast.packedGroup 6 0x123c85151bd926e32ea5e7c3fd06b22fd45e18fdd1cc60f3c1e6858d02ea32ec00a81ed179d380632d8655034e38028ddc78710c146e61a184aca36f01b442c8857068617846e38bd91165046608c8094a36b06fc06c51b38f6e173442b51b188b60d641d44113822602528d7c1d71ec146b629a8abaa35721648d4c2d9068d469e03686cf03ba23bc42e51a584b20a628d1c449095518ae35588bb035218aa8d0c06d0ae615ac0ae816500fa2d8c04b519f917622dc32a83010b5e26928cec5710ae614a28cdc359155146662c985769a5b2b3c5648a931a5a2b2a8cbc6770cde06240b35195959e1ee4564519381a2059a7ffc06d002e3ffa8c8c06d0032006c00b89f6a31f1edc3d58d5aa2e3014c14d4fd9862a3b860368ee09df309c47ec4c6b86b231aa738c8631ce120661338ef88ac31bfc2b0475f80da061403e475b8ebe1d6a40bc817013e20627ecc03b1fb137560558dd4a25f219489750f5805643d25a7c02b169d40d601f903491bb0dbc46e4ebd80563af2703c7cb1c0d3aa601e8ea88ac315848b8518d86a6410a756c9e71d59394e2e48e52a27f204489f500581564012803c03f200d396637e8e58a2cf1c048b34fbd85963ef278cc30d1e3114ae2df852aa22b07ec88a500b81a2402a804c6f92011462e0368019002e006c4d4518980da006400b801b13fd31de63b918780da005c00d8019193130560368c149dc300647705185884622b28c0c20d22fb1354396517b88b6398a8bbc01d045e37028a9c36910ed454606e837ca29708346995121943e0faa882c8630c2143f61fa8d32a1671ddc5e050ab96be4012850c4492155416e1d88392a0b308d4829c3ab071d413e22a9128a0970b4c1678272a073080c12f503384be080c43b4fdb83f2097a6bdcd7b0a513ede77b826f0a853cf610182649dd707ec11d441ba0b2106a6d0c20d1b37185c06d83969b2b0adc3d64d8f821a0e92673c44b19cd34b63dc8d2c9b1311f424082f5065d35ee010825e9aeb041c0984d4f881e226a6a0c6e903ca1c3a697c36907d5345640288b905fa298267fc2d316c133ae372870c999f0d445be4c6d9c72183a53ac2d105ae1202536c2cf065d299611d838e94c31b9439d4a5987ea08341c74a5583f208ea528c7bd197529363728d1e8a57132c2954a498f9a22a2522c801106501b60368a54948305ec23e49fb86c621da4dcc40d19fd1e5e2f886bf8d4232c20a8c34f1df502ce341868116bd02be40e87ac812300740b3408f8f6e37a2036c08f00da17a4636408f80da18e452c879714ea0544526864314a230046678d150cf21a1c0578a6d011e0242051c8bb012706a43124091980227ec05189b91b9a314459c8b5f219a1f047ee8a45113629241fa82cf05a60d8c41a8ef714c230b41c88a4101b633ac309408f93f6028c048808f1372024c1d68f611b9a3144058d0cd16c102be3cb8a7502a2293403686450c86294431c8a59016602c405788d318b61a7c45d8cb10892299425486bf1bd13456036863914b20544526879714ea345435486ab1a5e29b446980b3016202bc44c889d0f6e0fd442e84a91a7f1fdc6c24d2f80da18e452c8ccf0f2e29d44fd80a31372226444e82d7218632ec6288d829a2b1e5c53a806d0c72296466789fb014626e468a8a6d17fe226444e88b71176189416b90c3100206a45b04d1582a229343cb8a7511a602c4057889d196622ea667c79714ea1a1444c879714ea1a14036858b0c7233e452c41518f2e29d403686390c86296452885e918ca33540a84c65882229a6343889c82a301b431c8a590bd21e5c53a8c01199e048c4fd80a31372345453488e516be360c4918151181f073463288b894d3103c4fd80a31802226c6c187c50f82115c5308a6914da22e4607880514c934560368ccf0f2e29d409180a31372247465d81cd1a23103c44d82d10901335634284e10c1d333e22c88bb00da1aac636c63914b129c64918a3d839a11fa4c7c32320651d463e08329105915fe07581cd03423d32298c7230e560a3c3c940ad8caa22642ad87b70f5501c63b2889280df427c275406d80da01bc2f48a3d016602bc03886e10d3e2dda038c06d00de18643a88649015a29b42f4879714ea19e44fd80b30162028c4dc86110c1e226403887b714ca218442e8d3f0fee441443440ad947a01bc2f4879714ea263c2bf8c0100da18643248533016602bc5bb869f0dc219e40388899113a29943df82d721861fe429840718e5e02b433c8d4f1132183c3b38070931f01bc0368a3d016602bc3a88da0910b112445d42a590623d8206ac46d04020fca036c06f147a1e5c53a80ad0122023c036809301aa19f473e82a514e223444668a4d14da11b44188a4518da0fd41fe8a4906c60fb41f5816501f20e541c881fb110a263c666c60110ed31b622a80ad11361edc3dc8a611116409474c8a4090630d4477d42a591021e5c53a80d50d0a1a1c03785e9147a18644fd80a31372042c5bb862721fe192429982a5112e20c42078cbb11e64084432912f0a1a31b422883a705fe22e2636c0a313f626e465d902106b62eb449a8b5f20262ce41d381c91dd60952418c10b21fe27ec0518a4d11a629b42bf8831059e3144473897518a7174c41a4c51900234c2418c9fb014626e40358b5f12ea2ce42e9880122b620c2152c10b0c4e) (q (ReplayFast.packedGroup 6 0x30540b3830f0cea21d410552e3830a059a957c09d255e4b8604f846e98830d4c62052df95fe17a458552dd95fa184c96dc5e916114b665ec88b0a5af2b142f48ac2a5ab2c74969cda70e222ae4962c21b15454ace6d3871116394abe35892b3255e00843bc84f70b221d8c3bd871f0dee0da404f92c50ce54abe95f8021088211246bc92aea587027c96152d18efe4b0a967c6ef16514b365908b27154e47a455e52cb8dfa2e62964c50b15dd4b1e592850b15e14b161f392c2a5831ac49604da79b4e2c72961c26304154af619f8792a5671ac495e855325654b068b388170b954ace960871f0dee0da401084f7256616448b38673102e0f9c3a4820aa5831c7c37b8369013e00842fd88770cde19c443e856307ce13dc105878104c54afe34f8884a57b008495dc55309f54ae6358866ea56f0e3c1ca83b101f14ad61a88b78a5671c7c37b8369004213dc2c885970ce6172c1f3852d25631d3c10552af89fa13ec2cb85490b954ab6216807c8a9f153c955c59709ed444e88987f9201226a2954c5851ea940460ae819107e13b2e808886908c23b2a953cb3f074141b683689a2a54b01f42b58e54a5470d8c3d687cf11de47268b191c882430c4c23640d18372034409052a1964e19f4588529f8a1614ea222c07900f6111294ec36b07e5368e3008da296b708d41d58396941f232c5ad8a0ea5371ee43875299868a1dbc14d529788721f9445550df86c6437a94ac85d10ae0c1416c877b068d4a4e67c860f0bd62c0a922c07d247e4912948c22723494a3e3bd91f6a51b0d84434528b90ee0d941b38046a51321cc1c952738de2096493952878de21d5c3b0876904bd4a163788769250708a45d1528189aa329a93fc231072d3a1e37887690eb105160a28e86a4fb251c6c4527b8a4a011a93cc01b137949de206847ca4eb3f643ae52738ed21d72938c5250ec149be5ec88b2a4db0c2442e526b8b92070c18b8018a4d342ec19282789e67072c799526790be215c1728346a4cb24ac47952638ae6477a930c5250a4e005c023525f8036005c00c8a068e8747fc8c3874310e218ca92ec19301f1496e6e080f900ee08ea92cc04b025d495e0258274a4ab0b841a452538b7214a2928c22f0725493e1c983911466400491f46df80b21b7c0a051d38d66474a926c80d24970cec42d5249860e0d22923c3b9094a129c19f818f00f937ee8638dfaa48b03dc1c852438cfa196a920c853108e0bb291fc431085e01f28e1c6710cde05742b5807c802b103400a847b06f243241348255238608827c1c4550e6622e266dc40d19b611f45a18cad05a244dc0bd8f82a47b21c43da8a231e3148ee3008603135148e621588f696a30f541e8835f06c2101c2028b50a46f30bc17485a10fdd48d61148728a4672c2c3fc8b06a463089c1c7522f915a22a43f180109d2b1d6474a875c9ebf0ff42278bf5178611f423d86810d0633045af91369ce7100c1a98f5f1a8d02ce7f680b31ce648b63ff86a5116d39ce22f8fdd1ce6360c8ac40b39fda3f7445d8c0b0d4e360c59c80b322b148ae3418b60a4530acc00c5227919630ba912c875045610e41ca52238ec21d643b38528a4432fc4458521f8842107c03e521d9162486e216842b00f948664388d350f5a2da417585950fe9451e4639146a42f142c3508ae8a42b22e460589a499830b5c66050bb85a642ea909c35b048a41ba908c2ab07d5483e1f391d8a41b202c406801696c72d8c37f8701132d2d8e3d587b30622202c7a9406d80da2d8a8a6c06d2299455e0369156a2bf01b48af516580da45928a3c06d228d45160369144a2c301b48b0468b80da1a2a008c06d00212fc60368bf09eef01b47bb503f80da40fa47dc06d11f510de0368436a03301b480c4c6380da318a235c06d08d53cc60368f3098fb01b463e4e5780da395a72fc06d1cbd39560368e54803301b400c401780da005a00dc06d00351fb603687ec9b8f01b46e34ddb80da376a477c06d11dd324e0368c92984701b46114c8180da3202507c06d141d2f660368bd8990701b46414b6b80da2daa5c9c06d17252e960368ba480ab01b402a405780da015a5cbc06d172d01f6036807c96cb01b45b24b4b80da2d2a5b4c06d16d1482e16b90a4a20f0fc41f581bb220d48262f48868a40f17b42f78b3ea40b08745d482d706f1480e3b6880f0a3a1d6a900c829163147fe0368ee1002e006c00c80470eb51ebe5168a31144a1f2c3d751fd85ce08fa8fdc06d002222ac8fcc2e907293d46036801b1ea147de0368235204a1ca42cf915ea3eb115457051f399b221941d2516380da458a8f8c2eb05d20e5a8f7c0f7075a362a8f6c44b179d43760368b4b0f59046e319863d023520e641c90dc9ea701b400d8f52a3d7032408d44a1838612828f4c6e523cf086c38851e590de21cc3ae8df923c70c5412f51e180da005c00d89fca3bf1ecc3d58311057147760368019002e006c4c951db8f561ec438091d9861e0ae28a0c06d228222a264bc06d118a325a8ebc5bf099615d28eac0210ade0aea8e9c06d0ad601f434981570ce1474643c87730eb12efe3ba8bbea39f0dac1b489aca32706e48c951cd8ec61d628e5c4e50a7547260ae83f0a38f0abc3d651718f0e45c28e2c8d322dd470e4978926a383103c194847a89c71744271853aa37f32ec4798d831256) (ReplayFast.packedGroup 6 0x4cb427b91830f561ecc9ea8079003a4f5c04e881ca803061c6cc53f1a5664fc295cc57125714d663d68fd926b220729ffc3cd034a05329fecb0716ee2a229fdc83305a220aa7abc3d31eae0f3a9fcc40d157d4fde00c91dd232246240118953131247b29facbc7138d23fe0c388fea7e7059c03c93f18aa613da5e7ca5313ae2b0c57f8ad527be2f3a9f7c8751cb64bea886c19122194fb6996918327aa00629f5d265043d4fa6309817f0c1d4f9e8c38e5919314f960869034a7c7390c98b53e18192010a9efc44b15a94f761ac83d2a7b70f1c51953d987560e4a9ebc1672452172433953d58f560c443d953d3968e2b229e8c8b7279f4f343fc8e43159d4f367218acaa0db005c8c8918b003241b29e5c2a9012e4f2612b820a9a53005c8c8918b0032268c6948022a78f2c345808abd17ee2a3a9e2c22504154f0e5a38ad0a783058404a53bf8f7242a29dec67926714e769ce88b8a777235437081b103c14ee629a8ae0a76f1abc43f53b58aa61e529d9c6b100314ec622a8abea75f100c1e953ad8e0248a43d653ab8e020ab43d953a98cde4e9433a4d179f961e444048d16a74f4b8c1ca519b86a2466a9d2c1bd25c54e8e408833d25d14e8634f8e48a73f116c568539d88b62b329a4d349159113e67e584f90b3a19ba9cdcdd315994e66568844f15c54e56566844f15bd4e3e10d8abca6bb0cf442e5355802e059a7c3cad115c6112c7c3534988962b6a1ebc44926920f5c9ae9355272a1ddc3b29381a66222e29a3c89d16594af61d7839099971ac42e546c186c64e021f3c7770f0613e21ebd35d272a13c438f93490c024d549a384c909861314665859d0d821a4c03e83e7257a21fc43b83e507ae19dc9c59308a57b1a4c03e8601257a4e2c00d86d30d6219dc2e583e5271d4e2e187830905d94af622483db17ca19da1f3c6af0cee0f9c1ed83e505da21dc184887d257a11b2360d3950e3e4d249ae860126aa4d1c26184c519961674349807d0d82180433b83e707b60bb442a938aa6ab132426286010f664bac59b83e70cee070c9aa539795fa33e4584539599964e4e2ce93918aa613fa9c7c74510ed4e3615787b2a7174904176926d10864e262e5801aa70f1dec3c384f8a68f070c9a3538595724e0e59192b515454e061b4823ca6ff2c3455e8ccf151d4cfe1b1933ea6fb0aac4de537ba5d60abc3d687b30ae220729bcc3c509594dde43383a2a6eb2ae46568adea6e72dac2158f30a6e3197c3d585c910394dbe5fa8ad499031804640530390ee38fc1b380949903007c2b993028d87231464046c18d621b0c360926d00354db6349807ca6934afc9a4536b960217a4586534999964d7400f860126914da69ad932511ba33e455750a7a14e48fc07c83ad071d4d9e44e8ad116022af4547936586a632aa9b1c193032a0e52970c09d25c14d86562810b14f54d7e91f8b5aa6bb4494665535b95864b5c30753598416025a9abcac311ba2aba9aac5c900354d4e20183fd15554d4606c80949f0f2b445938f87154d4d3e5648bf515b54d3691f8390a4db0c5c936534b919e3f9a97fc01b00324bfa9a4c4c526054d1e04e81bb173a19da97ec34325f94d1667c8af8a68736fc44e5303a60619da9a0d2f111314cf65808cf916194ce644c8b2ca60706240dd8166a55f221c62143d99f0a10ac21683d900fa16443d94ccba57e4c0c99e871725d6332c95784491b4606bc99c91db01324cb43b3877923162f5c011533fa2c60e5299ecccb260611242208be526714cee3c1877110394ce6337867310e20f9c3d953058bca1b82665d2bf2606332c38b92af1b46154c8c14b6d8c062db400b51db837602543018670a3074cb499c84f699974abc66593029ca7154c7e54ccb88824b9c9828ccb260219bc72985c9230601ec8ed4ccb8882332c00d867509fa21c499cc07b23bd4c1618b8e6123b54c0e957930308922f940d79305266f06bc987866ea66b005c2e0917ea66726f48bfc60322fd00560128014a6632c8c3fc8b28a6472bbc5518b2316124c8c54553158c6618fc8055303a62a11bc04f8b9d26054cbe40d9186a65b164426284f6a6570d4455c5329a47e0e52993cad111ba2af2992cac511ba2ac2991c50b1f214c867a389bea63f4b5c5628ac115964c7681b8a7aa637180498cc60313794c5e96b8ac516ee29ea98ac09d173a4b9a989c35307ee0f3a988cab911ba2b323d7cf4515721ebc56f8cdb17932f244e5530f973a131404c45498a924c362618528a6170ec41c853098d62006a050c77310f20282983c01700454c1630089bca6074abc22492fb17ca19ba441c88310ed4c0630086030131332e00d8017199613f297fc01713794bf6464885ca5c7032c97152fb8c02180c04b52f99ab6226a97bc4fb09fe007c66545518aa2165c27f52e58b2e2172959c07900f6110a867cb25154a2a348678b0aa55f4abc01092e525661bdc38f92f50032058c0e18673173a15ac15b84f70f5a1d9c3bc881ca5eb0da418992f38562082a959d2e5255e008426a844109f6152495f92b2a5e3356c59652b3a2ce0da4339866f02c60f9c438886d0032305418b820b1cb2083495952ef8a6a2ca2972d2af0aa64b92976cac3195629ea975c317061e1eb2974c8d310b94b9601084fb09ee1bdc38f80790b224b94973c1c3037619ca972c01d0032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bf455c8a2d13d62c245948aa327d2373418180b08dbf154c99685fb0c06179c43884d50dbe26c44a989892476281c285853b1962358c4de85a90f561fdc84a46df911604e438f85530a9e4cb42fd86df0a5a504427b807b00f221d443883d722ce4944a2792c12883234c62d52c1965a504443a8871088e38b49798ccb107e1b840e38ab915be1034a2352b188aa2b72928d32d24a2222a36fc5fb0a5a50443018871228e51021e0c3c110ea21c433985cb07c24ac21e0c87510e21d242e4820b07c219ca07ec1390c061d9c27b807901fa1da42f3888b09aa22a445884232582280c4d680430c260f0407386df13554b0644588b10ece13dc2cb932d0ec61c7c301887510e2459ca0885490d6219cc1f0820b0e9e1d2466552518bf614b43c992c124a151063c99445102e332c9bec9bd24a321d4438945297970adc1f9462f9a4e0c621a5c45515bd04fe62a8ade8273222c1eb81390b3a2f2c5f79163180e05949be413987ae222ca208363186a45fc2a9854f09f613dc38b871f00f201ec5b9862f06961d943b187690c920d34a08945b28b223544de836302721b843589450827304e409f9250a8b31ecc1f0867328ab1a7c85f462f8bf618bc337434b8aa613ec38f888b07ae51048bf8363069622443228dc086970f5c445944122fe154c27d84f700f21c7c5b9807b0e2e153c26a834b0ef651544de8363282e1924a2d9411289e5162a2dc395027a0e3aa27c6b10d92513aa2cd41706c619cc1f0820b04862b7c5778b2315462c24837850b28af219466c5455a82e45fc1b191670f66280c50390bf0bd21a7c309867301b60f841ca434ba82e1924296917f16e60d8c3c983b120b604ec1a589bd2822205c66594538032095c979434ba2ce4f54022834b052551461b186fd00320974158831907e61d143348876a89f00649798e5b060e2172a26c66907e5512e04b8099012a34a2a24cd1516c150460b19410a7df4cc45778b231612142c39f45498bf61c7c38b854927dd4bce9798018a7df21b49f393ef265d511e56f845508f92dce1b1841d18262dcaa22d1670132510e3d593d510394df638f836309ea458c99f83eb180e1d7c157937ca8830d8c2c8844122c61c7c1f58c07267e05943af82af05564c3aa1fc359159950f604b8099012a41b2a1dcb2716422cbc55387f9149950e629a8ac89a5b50cca188d2ca86f4be4596488ba5760a1e44582870efa2fbca1ac8c3115150ce7698ad0a863237455d8ebf156d4f5e68f8a909a774f5403a8d3a91170a1c3be87650eee1c7c38b83d71e922fbc9eb888aa85f4b6c57e488b80f601e43be932d17de1dfc3bb871f285e4c443be932d28521dfc3bb871f0e2e0ebc1c993a90c0603e4445813909560d24182830704164beaa17c0790efe1ddc9599311285250ac1ca8603275134b66968aa8a85b2c6c5508add1cca2ada867d0cf157550ae1ca838f076a03e2a14c8750cea3e3c6cc4287a24a0a1aa13cad519f22b5aa12c89d28334d4c9fc8aa8a7ef02549fb4287a8320a1c45488b10aa6232c1fa932d159a2b7c75a869f0ce6050c6e9462f8c5e21daa0cd41925761da43b182870aa61c5c45883f51152232ca125423857a509ca118a92a84f23745558a2b1521509699687ab0fee2d1c5498acf28472afc22a8e98a8334aec14385530e2e50643bd93d6a8431fe464a50639396291c5608acb159e2b143fc850b1fca1aa462590631bc1507e43f887728024204338541d9d6a3bd445b54199152154c4638792a82b3aa439e4499992a2aaa143d2bb09320a1c3b193f38ef62c8c5668f891545493e0bd8480850f0a1c24c92bb249e50549f954178bf61abc33753f3a7424cb42fd866ea5c70e4c24a8394a49f50649d0941509ee165c03c932d282e19cc97193f31b320074988924f075a1922a0dc0db0729505ea0a871f282e50663b49294a82f4cb427b80790b2e235484e93110dc219cc3248139027e36641c954158ece4a52a09d331281d500e9909402a81f4e5445c42bd959e237455d428789324aec38f8717050e1de43b1877b013a2e7404d84f700f60af4131940f012a0584a08c6b30ce5503e10588751f1d2f9e2fd8be6a80f21b47c753ed9596113c56e428789324aec1eb8286a52b4cc49ce518383824fb2143c09d173a026c38f871709aa4a543c084f700f6165c15e940f0d66075c339814302c206e404a8f8f0bce21d42fd820b0c920a1414182870282460c25153ed837219ca94ac09d173a1c7c26a855309ee165ca0786b3281a19cc0a181b91f1e179c43a85fb0c924c441d686df071e460e06d83f50c26374c5614e1b8d921b1c94a87ac89334aec24c87790e2e4cb427b91830f561ecc70d8597101650349144499a5761c5c1eb8499280e1d9c3b48e2b09aa4cb427b918327da1eac3d993ab0afa165c3fb860b053e503c7c785fb0bce06640eb864909460eb49ab932727d2184c99280291e0e3d146008b4715262b3c1818fb516c1503e46a940d8d6619cc0d886e0a817060c6cc40758ae201d2a04c2a927e30cd417653dda4524d62039c57100e53bd677a8ae089334aec38b93f1280e1d9c3b48e2b07ea135499684f727da1ecc03c85970d663e3c0eb829f0ce6179c2fd86e10c92050c8c984990dbe036c30993dd1585501e95d87170aa64f5aa02cd270f59500e6188f54a7af) (ReplayFast.packedGroup 6 0x34a638b92d08f4b0824a1a87a49a2f347c54f4d018e2e21da3d2c88b016208243a683031d9e19d41ef83f51a2e0f843d294370e2e1c7c3b2877d10ee082c43d824327dd2d8e6818a8a8f4b08243bb878309f51d3618180b111160f5c3a6933728c60da4908474d9d9e3e3c68b836927650c0e10480b111161d3418181af0cde19c48e19455171a058c1f082e70b220f9c2b8888b0f4a1c0492893dc8f4b16441f38571012e34043d687171b490c0e104943507ae222c5b183030e9a0f5c4458b6301621e94694917f26a2369637c943c9a53394c3d2c3d711162d8c10480b10e2e1d9403a9405255d1d3610480b111160f5c707874d11621e940d7866f2386025c04c82af12b2340640e933b0eca3f2a3d2c74d07ae222c707820901621e94694917f0cea50f443c86f91a021eca694c66b1f960fb43b8836b28791e963a6820901621c5c3b2877d265a34ea3a6c3d71116383c181c2090eee222c3c18fcb22fe268c3c289970ed626a426a813923d226b2104c2090e9a02c444583d71a522d8c18187a5266a36948bf8675012e02641f0881d0f611e963a68dbb06060f5c44582091a522d8c26a87a51b4a22c48bf944a8f4b1d341818209016201d4a2182090e9a36ec18183d7111634a45b184d50cd622c41f6836b28950c0e44582091a521a7c05887a506064e1c2c8867507c2349c3d843038f4a0f5c44582091a522d8c6dd80b102720c0a5b1d1670cd62f2a181c3f516c636948bf89ad0606265a6d2c8730cd636925b1c44126a11e96694869f0412222c1eb8e0f16c64e1c03c807b0b22165c8bf90bf10e60fac3d28c5513fe0d1497450bf9a4e4a92707c3691c1d2d8e6dd8d290412222c09c83d709aa42fc371887307d60fb425087a902ca2d8c4d691e7134542fe3a68dbb1a520824445813907ae1a7c26a90bf0cd60fb41b594649b7734a4104874d0162222c1eb87170e3e01d46dd877b26b24cd69a8859103834d443358bcb00ea1a7ca0283f3055e0ad403e8191288e070499a5447935234e4011540586d60f74057c097015d4d669ac8e1b8d3e510c33583ed10de513a6ddc7171a5208246dd87791c354d661b482b71c5a082a70dc69f265a42fa6ddc2091b7602c438b80751a521a7c3a6888b07ae510c33583ed179621bca234dbb8e2e34a410480b111160f5c6dd93510b221a7c70d83dd2809386e9a8866b07e60abc3d3807d0842386a9a8c67507c21eca6ddc74d26a12f2e1b48bca8383070406c4d2984121d34058888b07ae13540d7866f0ce2470ca2a85910ae2058c1578dbb28ce4e1c9ac83eb06d2025c6945359855e058c0d78b8d05ce4d64380943ca8cf36ec09c8209111602c48e182af0ce2058c33785710e9a0f5c26a878d28ce0fac4ac86c110860bb2a33c1af171a0b9ca3287011cbe396c00c5465935a268c4d491e9132d36ee44582090162470c15787170f5a1c7c33785710e9a36ec176884328c30c2c40e4dbb8412222c058866f0ae219c40b191c3055e1c5c3d68fd90e3e06bc5c6841f21ee27fc38b84551b750826a30888b228e0822999cfc5170d0826058888b28ca3b3c7c7933306d20f5c9d9946104124e1c2cb807b0272222c05894651d9e19d40ae869f088e0d14961cd2725d108269618139111602c4a328ecf1f1e4ccc1b483d7258a0fac7168a1f0412519aa32d4610e9a4b0c058813909aa13e496ac78725a951863a692c30aa61e2a9d9c3eb05624eca961c74d0e2e1c7c99994610ef6222c058836910ee4b0c767941710fd4b0e1b4866f28c62e7415592c2a8c3222c05893330e9a0f5c38b836910ee1c7c9a8946128c63b3c7c7946528cf1ac4979546584ae21fc35c8ee0a8c719bc338859102ba01f2a30c36905560fac20f945fa66251761a588b8a76b1a7c96753518aa61e4a999c0b111164cdc68bcecf26651d363a693511a2e4ed2a2cc16307e5345e3b6876f1a2d5156058888b238610ac45853b58e9a4d4437c80b1276a1dd47e5945509f1514634f8d26a76b4d449da5447a88e4e3e1b58876a6a31d3437c80b111160f5c9a883691cbe1d14621535181621d3444590ed0df21d8c71583d7271e1a7c85f85910cd6514443783ed07e60b7403e8421032251640e09350a8b31a7ca29cc5523115146621944f86d6511e0119113116d4e3e0588767265a19ba98cc41316c14b161fa8548a58317142e487608e9b1d34058888b027213f427d844100f61dd48bf8f8f0cde09044de86b125770da4928c6fd25e6097400c50f78556082a3a6c767111602c438b87630e3e4cb48bf8f8f0cde4254358874ca12b21bc1b480fc8e9b21dc3a692f3137902c695d80b10dbe180c438888b0eee1df49969445016250d443880b10e3e3d242cb807b00f217ec36f877d0a5a4cb43bb888b02720f5c26a9319102e17ec43a88712822332c00c92f3056238b41f984470cd2234437081df15722bf45848bf715151b7e3b2877109f5152655c8b1d258a34ca1e0d38f154d0c0e4d1821b1a6502c605892ba81fb025c04c8095265d02c630185fb10da179c43884d50aa613dc2be86df0ec61da407e80b1140600dc4a9898913ee281c64c8023132e1fdc9f48fb51976300462890f681631b7c07e87690ec6222c2a9932d282213dc2be854f0e3e180c43a813907ae13548b385490d620f041f5829f0b4a17ec2f38f45165a)) (q (ReplayFast.packedGroup 6 0x1c5c33c83d70cee06240b3807d013a06c4a21862f11a2224425382e3095518be9a18b2c858302c43488851050e131430081390cee007c058818902ce026c04e859d00fa13c426180210e3e1c5c33c83d709aa18bc3c9944305821ebc99e935b17ea509c19f8d0b05d91ebe2ce818902ce06c403e91930cf218cc31c86d510de45aca09833f09524ca41fa93668c5f214414384c50c0204e433b801f016206240b381b10b3a01f427884c300421c7c38b87030cf20f5c26a877b0c5e381c59b8b5710860b7425492110312464c33c86330c7221bc8b58f87072a5092317c6770312059c04d809d0b3a01f433c84d50582207c3d7921106860bb491f862ea4234cf49ad8bf5284d1ebe410859d031201f48c984d50c661b54369863910de3f9c42e916b1f0e0b8c1ca93950f5d449643a866320512146428871f0e2e04e4058859d224a1df47a4932d003e180426186770312058c03e938d261e1a440c4881724a2484400d86d30b954c3e8b183632855494633c93a6a24b04e4058859d07ae494403e815d032a0fb443a836906d619dc9878573224949462a983d7016204e42ce932d09ee21443c98717271a205c300933502c6517c26180770b3a487c928833f0036172c36c92418db612a2428c7770e3e04e4058859d0ef24cb427b801f0c02130c33b818902c601f49ee93b308563cc4428883f267649029eec71f267e459409e80f8a76702c42ce8779265a04e427b86010cee062438b807d271a1dec33c83d727124e9e9ba8b2ca743093454c538991a60d0c90f84a9094a077c1e2538799f22bf2964d2c90e7d4d662ee8ccaa6a34cfc1b182db0da10afe9c682af0cca15c415f9029280a0fba99dc2a727114cd633b82bf20520dac98753198686487c17653098eee1e0c27f52d185ba1eca8f3d21f07dd44664628c7ca07312a444684a29c8f2b0454b8aed14362b4a6bfc137094504e609c80b10cf2135435793968c5f21fc6bf413982721324058865f27aa4b5215fc36905560fca09cd125016302c400f8601098a132409c862f057e19ba445c0a10f1d220e466940c8c5f22c445486751f1e220c1ef9118857f18bc44580b1098a132403a813907ae0afa3d2c0f914650afe96a84c50c02007c15f87a50f121dc433a91e725a11e9604d9038857f4b5426286010042007c3bf87652612205c33a8e4700ee0afc1a687a4a613479c33a52f7875e0e3a8f3c8d11122479a972c6b90d76006a96ac6b10d66006a961c363083a0ebc961462f816218042628f8f0d62006c264807507ae04e433a815d111618bc18152c5a58a2ae2968cb2317ca2c74a1d853523e937f618583071e6d18be46892510c5e0ee419c8dfd286d4b1676a8aa2a5870fac18284a48c5f4944010801f0c5e0d8c20e8b7307d60b6c11d462f899249444688021047a18bc43c887707be224436584a6a55f2c745778aa315722bf48778a8a8c5f49443c7943709de0fd431752518e3e13cc908d21f0c5f18bc03e51e9867a12a28f3c8ff1c8d222e05881391116131430086b30f061ddc81cd2f70ce93f2e5338f54911702c435986b1003604e426283d709924f54365888a9ca721bc1f5488b898a180433a86b30d3e1324443887707be222c09f41398162131430081390cdd36ee91f8da5072a0e3c0ab83ad01f1369688c93a69a532bbc55192571515331e6638a80827302c42628139099201d49d04d019b7e226a445c8d30d6212a419e801a8f4b098418c46c1955e086c54c41398162131409c84c900ea1b0421183028d8322c409c45bb87be21da09cc0b1098a132403a86010cea3e3c34f81390b761b0409f46d1a2c60faa360c15d0f4a1ac400d84c90c020f5c36083df07c2487c277879510ee096c19c874506311b0626a815d0f4a1ac400d82ef15fa0f5c360807d0afa13bc3ca83390d5e222c1d586d091172cb49788b0911362fe42f490c31802373455c8f451e0e4c62360c88b054e18bc36083ea91170cfc358801b0c5e0a3c368c6d109491e9638f84f300fa1a7c09f93090e9b107c317c2a727e116ee09c80b1098a132403a93b482731b2409c44f998aa2b6a1f3cad715aa340c53e43038d3e04fa104c69f0d5e2bbc57e8b231a1e2c2209cc0b1098a132403a86010cea05747c7869f07ae08243b7813906c60c0c20e813e860713241f58303060a0f9a181c02106060aea09cc209016218042628f8f0cea0574264807502721dbc1eb92c5004208f426484c309f201f42cb85bb10222174182830707d621bc3b045bb8042006c15d825f07d621bc96044f989920c0c19b83e705d90c0e00d84f905b20fac43790392581082605884c50c0219d47c7813902ba0f5c1048363060613bc03e916307d60a9c16c84f900350c0e1b1869f07ae1e44358801b06760f9c1f5830322c513e62dd85c910b9082605884c50c0219d47c784c900ea04e434f84d50d62006c96a80b1098a132403a86010cea05741eb8791067608241f383eb027e4b0c2cb921e87cf0a9c18892e500f908263c8833b07be0fa410482ed00fa0c0e2cb8d2710b9082613e862e82730574300871f0ec613cc03e86b100360a9c19b82ed07be4edc68040758c023e3c03a93d5003502c610480b1111604e426a83030e9a0fd43d2866f0ce24cdca318b8d0b222e741f092cb08560b9c1f3809f1a5213e43c492f92599) (ReplayFast.packedGroup 6 0x4bac40e50fd8c02180ca22866d10ea08344d689a900461fe445c844921fa0fb27adc0b1019212747a586f324f23d6ca22933b0ad615c415b822d0f5a470c03e881d25d6447a7adc36b02ca4d9c0d7867726f64bac2b5857100fa3d6c00b533b816249e404c8097103a1eb498dc2af259149e62b984d30f56171ca2147afa2ce0adc10585710f5a0c5440e449d819212743d793b506c649e23d7c0c9276a1274058872b01924cc46c2822f263608d4117836326ce08dc3d786710cde057499d47af86c64d9c33c87af0cca0d8c43b879310fe2cb444e83f507d60aec04b936d8a32134a24ec0c9093a4ed44399279a662222c6c29366893b032499893b51b0a127405892790e5608cc43a936d27234ad4338536d86d60da443a815d00fa4db44de53798c024dd6338866f02ba159c03e5279893a49e487b820d04524dd41f983eb02ca05741fa807d271218049bc8b2ca71334cc4d6537585764bec43b936726ea19c433b859322ad4dd615d92fb26e94de62b38d490cdd4dd60ae807d0576025c9b6c56726d34ad43375279893a02c4119872a893b03249988a39093a21cc93c93b526cf05940d79029256949e637b86f50dc626a468f8996893b03249da80c9147202c424e81630e56287c315836907e528e69988d84893b43dc05880c90f2649e411c8369143e0fac1f981870e3e01f411c81f9143e1e4c40b8a3900320c6424e849b26b74ad44284a39816228e293cca1f2662205c17082e7045a145e6c283eb10ea0dac130831924f2145c04c50f781621caa85fc41f1c5a43da51cc5d70ac64ad42d148518aae1b82315ca1f10a208e2064c62b01921bcc3bd80b114721cac11b869f0de62f9422490bf02ba109c6035245875a491251cc6f3147251443d64f5b837e4d6a7a8c0171ea118ae06486f30ef21dec0588f5b0e5608dc117836326ce18ac9b486010c0602529b4c87f188518ae379870524a220848c5801b002e497c4c48997136200dc2858f3b2592179c3158d1b14061fdc4028dfb0f564a9447392b50cda109c4ba89c50a82012c89581db01ee065a9b3c5fb25914d6e0c980d89f0717a46b14f5b81921bcc38292510ef21dec0588f830de63d6c39550b18fee3ba27adca1f16ae1eb43d987f7117211247ad90b102c64cd643a83f2a163287c8588f5ba316006400b925f132e3d6c4d84705901a1c12964d1c3256b1a3c9b64f839f062adc57d86f301621cac10683511a4218e45444f838de61de43bd80b10e563e0c1068ae5155a0d44690863914fd49462b8880b0f553e0e2fd86f30e56287c3d687b30fee170c406856b11721124858920d1f063d4a858c16310a2474a7c1c449041a00641268455047218e492b938914f9032606487790ef642c47c151e988ca47a27c1c69f164622ec6158a6713d62bbc5848aa31f8a142c6e78f83196142c635780c89f0706a443185f528290cc66c18941066136ee402873883ef08441aa824703ed222e37a86f713791ebe33b859322c61c6660383f1061e0aea064c0c9035e1de43bd87af0e3251042f085dd1b52057403e8dbb046e2dca38cc7af019206bc3bc877b016217eca0b867102ba058c31c888b06c64ad438c8b729117505c29585fb111618cc0809250911721ac437888b0e55312e1a88d209117234c4458c4a9a533f9c03e4c4b943e0834a0b83eb07ea487c2c786e103be312c6998ab698972a8c1268d288f5f03240d787790ef602c43d7933518960d8c3bd877901623e0c5918aef16122a8c285945716f13e0e85888770e5618041178f82a1631bd437b8f8388aa27fa625d0b1027e4ac445a8b0925922bbc56f8f8318954cd60d7886b10da21bc395866f0ce2057499a8237045e4cee03e856713794cd650f871f07d61124858cadf1572299c51689eb19b62cb23d7c0c9035e1de43bd80b10bf6505c338852b02ba058c8588363256a18cc3d78876a56b21ac395820d046e08bc03e85630ace025c4d489b1132e18e41269257225542c606485fb0ce205743bc94170a561dec05890b10c66040431c925195722bbc5518afd151648460739258a16321ac437872b143e1c7c44583ea9c0f2c9c55392b515791c7e173844681931a3c349807d0ef21dec38f80c91b7608dc60986489b774e24445c44927090326347869300fa1dec05885fb111636ec1b1823726522dcc0b28c91019242c433b4dbb8ef61a3c349807d0686234c90f86d70c724de2445c5fb0d1e487c349807d10d621bc395822d046e287c9c483f1089211940b28665187a222c2694c3d935a26a495a89968e3f2cb4347869300fa19e438f8be722c60d8c11b839501b62bf46788b088e3f02c43bc868f0d2601f438f85fb17ce458c1b1823710ee0e5437a86f727c218cc2958c3d008d2f9e33c93749117148409c485185ce0fba3d7c6f50dee010a38fc67910d61cac11b93a68e2f1dcc3b887651036222a09cc6010036058c33b40b181621a4409c9393016104e614387630ed21d9c38f8717027202c42ce867909aa4cb427b801f00421804261867703121ebc8c98167013a026c4288be7166e1d14635935a97cf206c9b49211250e21bc6dd485190fa2f9a3d7c07d0c0219dc9c68163272e18be31c8a0a87af2bec67c8b06850f02c42ce939101621a4414342c190f618ca143c0b10b3a04e442882870c0213141609309003e))) (q (q (ReplayFast.packedGroup 6 0x2c746d3908b0f8a2c8c4f58a2d14ce15249c184151a3e118c4018eb2893b178403e4115a77a4f72064cc3d022a3d6c3e986f30e5608345de849d019243f43c08235045208cc8ef8b6b1f0a15ac03e818707ea2dac9c4860323a619c4357941f20c543f661e81151eb61f4c379872b177a032434590fca7bb08dc5b58f84a1fb1f4c87e83f528464ef617387d30de608bc008856b23bd4eee64a8ad4893312645545279968e2b3a7adcbbd01924a52769c09d0d6636a2064c11501922fc4216869702ba2ef43e99381259e1a7c2248e250ce12ef608a87dd0d223372298c6870d0a32ea104c6f30ae649e46d18677031240fa08ac5310412045461e8f5b0a661e047698bbc9ed303dc1cb4ed3a52a3b4c5a393cf0b6a22d43fb83591eea3da43db903f113205b49dd87f910022bec34290911d594eee5528b7916493da61ac86f3093a1cac3d687ab046e08bc14f91150ad60f5497d809700fa050c1b380f51ed203629b9c6eb0e712ef65658acf15261fe468f886517793d6e2988209022a30f43258793046a4a54379872b0f6e4dcc7ad9432a0332cbc9cf8bd69eb708d476e86f30e561f543db8899178619e47ad887520320eac9dbcef5168d3d6e5a393cf1dea1a7c7ad935ea6e728345238ac115962b3c3fc882b117222dc62885cf08c635ac4824d45859e404a298c209022a14c42998781057a466ca188bbd941a291c5658a930ff2347c1268c51212222dc37583a50e7e18842d88bbc8a6304546a282090a62466c379845b11723cd47688e09880642a43db8d928a6308248cd811515822b2c56787f9117214c46b5c50b1ad63842298cacb022a2b3c3fc8aa91172115455f84492122314445b8a47141a351432585310f6e1e8c4824531822a1e4c3798c3d0a621cac106828d1a660fd470484a49a8b082408a929498334cc45a34b8386b209341d24115987a2e0c9b987cb0de61cac11b8209045e1de43bd91df0ad601f42b9820d022a351443f93b51f12265c3018c18a76b48ec60c89a89a8b08348ef85730ad601f408a85fb276a35144cb53b5a3be15ac03e85fb0ae6083408a93b5135235167b3836702b603d46a253b5a3be15ac03e8573041a3e2408a53b382b619c208acac115962a4c4c9860306ce056c07a824d10ee036443f811504ea012c53d539391ce25d49c94d93879a22e414f8d92970708249b987cb0ef630f45c1503d88060d4c1e64fc18dda40f25cfc24b1f812e0e5cf8b8315952e7e3798b9f168d2e0e8cd93f50de628345238a93155209345bc83a508c22e0c5cfc7f7173d2e0e45b873b1f9a1cfc80386eb11b602dc5c1837ca72714fc2a085830ba94e160e58b60a6e708249f94f5b8ebe19c261ec71b050d145e566840315710826064871d0a2e1f5481f87d7041205741b1916326c60fc488f87a10d3e4dca104c0c90a2e40fc3eb87d504123d6c3c0815d256a4e1490f911f0d3e4dcc3d0857323ce0fc43cf844906d230f29c2c15d11aa1c5434f911f031a4d6a9bec45515c53d6e0ae8f5b243e4ad488f869f26e61e8495f91e6a6e719d443a888507d9447e8e1867310ea1e841f84f5ba56a23540ae8f5b0f4215c42f287150d3e05748e1887507e2429e0c686e09eb719cc7a5c69f0e2b22ec45b91f50ff24ac228bc5170412032438e8f4b0e2a3d6c3f880790b2a16848bf8b729eb710741b1807b00ee0b7c99d879f214d1c5638a87f100f216542d0859b26622fac70dce1b0ce53d2e28b820901921c743c98c2d0e2a1fc42ca85a10b36205c181911e8e2b0d8c21282df14720faa28bc0c90e363d6c7a5871504121e0428b533b883e4ce616f83ea8a2f205c3db8a392662145c3f8857d0b2a168499c93b50cdd4ce659685fb26624ce444d8b09030231a455c841314ce28b45918aa311e6386468f83512079145e03d841f05ca0b7c1f591e706d2058c28b4f5b84124ed41048793102e032438e8f5b0fe216542d0859b223f45fc339866f02c618042fd852d0b964df27adcb2d01923d2c10487b70f2606cc161826708e22ae41a893311172118444d8899165206043428ffd105a4fd45ac4f4b8412517a70dc64327750826064871d0f6e1f2c3bd87790fbe1fb442388491c3608240ae93bd0ce217ec62d4e1b9eb64cfc8b280f7078d222e2698096869b0cf418c42bf95e6142c58640c9816203241a686f30e56197c4458e1b093a0afc5b58f85085a01f42b5917f28890afe37982e726f60afc7c24e1b8de61dec41f8a1f0f59222e9b988a8869b0d3406486911152222c36481ae869b0324058872b0cbe08341a6822904662dac45488b107ea10b403e8e1b27120dac30181af276e21da70dc60126ea159c3669000869b0324058872b0cbe3d2c40b8793143e447c11681f916d622a445888cb07ea10b41a6807d0bbe168c2b18e1b08922b7c5948e991545447e395865f04720b9c87ec69111613d6e1a593849e97451c0644e1b86d20fcc18c816300311e7e1b5879e8cbf30d411b8b6a893b180493c41c1a2c60fb2064c49d0de6032405881c10e5608dc117865f25921a7c03994430ad619ac8b18885180d197e300860324765114011856b0cda1fe48b18d85180d070624e86f301923d2c95f8073288615cc33586670cbe15ac5e581c11c353d2e24e86f3019202c47a58f5b0c02180ca2285710cda43f415b8bcb0f5a) (ReplayFast.packedGroup 6 0x5746d183f1056e0c3c8ed846ca6bb0abc11882eca6b705941b5936717e60fcc35d82b5002d397e38083691cbd2d4e1ab8b52a34f459c707856b243d39d61b593669967336c5dec4571365143e401850f0e71186e37f857326d90f0605380a908fd00be5de80c90f220f040178cb30c3622ea659cb2726b62b744698e7526ba1edc42588371176226c8d38cb2a6bb234c2f18e750d661ac445b918b0fee4d729adc471256222ea017cbbd19ee00ba7a9c0171ea54ab665a92392559353e00888b0805f0f040648bbd0f2200bc57c935b15b6178c6a788b711761fdc9c186af160a17a47ad87310c454d6e23884f8805f0f040648bbd0f2200bc5538a990dca4d6c54a85e31a9e22dc3fb938311761abc7ad8a9aa6b72a6451f8a05138622dc4018805142e268445d533d98563a2c45d50d381960e5284dce8b1fc31a1c7f04d29860a1ec2017cbbd01921e442f18d4f0dca0f042998c272826092c84d86af0d661ac48698c55116e30ac45d802f0fee2c0456a80bd1ed6234c694816d216b2d7c85a4d2991de34a2017c6e5282622dc61588bb0fee11247ad8ad724be234c19e91a709522c34017923f1561434e05280a914a6295c13b85e921a622da84dc0c9177a1e442f18d4f07824fc462a909b15aa349c9c1509b8dca178c6a788b711761fdc9c18ae321363d6c56b509b9176112461586e52826178c6a785330c3200bc7228aab1e17458c1b18cb587da0fac0ae9344934302f44d943c1977a33dc65a80c9177a1e441e08aa113422c9a17acf0b11720bd417e827293431a7c73a89a115b939d62f18d4f11a64e0c3fb88431016203445c918b0892075c254909b0dc1353e3e780b121f1268657d89e71452298c29988210c9611c46328a171a9e186495888b918162684043895f0d5a219473a89829343241440390911342219473ad3bd16bd353e50b8afb18ca279c5148a63160e1aa435585e907ae2d7c9c3891f12c20c7c22b847f1172073417f8277025604a43098e7501850f5e57d84e70d0a0f5a1e0ccb501922ef43c883c1154e2a642f18a3f140a270c372869f1042192c14390f9144e2a54469938326b61fdc16194051171289e68a80bd18ca285ca028bad16be302c4a38b39065e068423f4a178f8a353a274c6ff144d0f0606487910bc632d4372869f177a0a1c1e090f927e213a4125941f15c64cf450b541fa70650563fb8d1e8497092c4028a60a67b11249cc836322c60fac70783ed055e08ec3af8394942f1b94a098c27142e18d458686a916022c3499e86ab218a2d8299ecb0109ce4cf45ddc58d0e1913a65dd84e8a7e302a405293dd849a09da5ddcd151ed6192ca028c0b0dca504c3258bbaa707178c469935b0fa23f9a9adc07d03ba4d6a9a2c2af00f943e63e7856b21e71a3c2d144e9817a34547b58c270dca13a445c87f71816294ca0985e30c6a2bd43558b3916be05b44778a4115aa234c7f392b5268929062088a41113913a637293f0817b1f0c05e8cea87831b94a098c2710424fcc2748abd16020f049c1908b21f21c44401858b09be18d487986ab161913a6372941327ba13a2a09c03f007a1cf29eec64b1ed6501460586e51a2a2eea017c6e5277a3dac613821b14d21c445af8cbb11e6137c4b093dd1d7600bc46f54058dca4ef468a8c27116a06b45308739007a16c468d53f39fe6290a68dd387120913a668a8c270bc61b942998aaf14321b04529908b1f2e1c443db84e90fee22d466d8ad525d20c6c9d08272996b03245de879116362a7c65a8cf78d2233da65acb21196a34c437686eb10c6192ca028d1b27e534c64028d309a3716d468d540590ca06b40d588b90e660ea29f9caf9144a297c4f18533120a3594902893311be01a4275861301be190c5434cb58c9614cc4f18a5f144a2be465a88b9100a302c2f1869f1fe2481416192b5064a2b6c469935b0aa60774477934580fa1e762b585a2864b0c943ce520595f2289452f89e3270e1a149a28d258b16226265ac8b5035a3f3439d8739049616c480389051c2a3c7481a850d10d202ec6788cb50c2529a620a8a689a3716c468d4bbd81921e445de9204850f13546928286a40b369c9024eeb85b63baa902cafd117618d45848f5b9a0a0e6c90449b398ca26ca5decb2301922c745de8da70f2248147ad4a179982285a7adcb2d1eb62a8a9f8c8b51a3d3d6e57e93bd1a2a3dac4f58a2d14ce192c7ad8c0b270e4fbe31a8b08a70f1aac59c93e116bd3d6e57e8f6b145a299c45a93871eb64f8634390c311394f7600682470a221cf29dec4e70f861c325ddc24d0e7a0e9c3108bbaa70f2bf44f58a2d14ce22d439c8f5b2026139c3429386a40b1a44463922e8c37320c95844bb8b62186c25d8510996b1a142754bbd8192369c4108bbd112a299c51689eb163a2c8c55c8aa32116086c3db87110b162bf426f920515be232465a82c307fe2dac5669389884622ca65ac7c9132a266c5d680e9064232d41be520584361c4426f908b0b1643e49c1880321e611649c450f39b0626543e48065240a0d5c879538999821f244ca899b1b062eb401a840b08f94e0e10d871109be43e47e687390e7622dc45c85b1035a401c7548f1d005d43f60d89063830607825decb2d01922ef2274c8b70e7222e480384b11c2a13a27adc8b70e7222e4759c5b1035a24125decaa31572)) (q (ReplayFast.packedGroup 6 0x26644348ebb0b1a26543e44fc990a62c045798b270dca2eac16a8a7313ea208432590f9283e01f42c6816d1d610bee0ed807c83e70a440b0802f0f0e07cc5b680b10d3e43e495a807d21a605b434f920d1f921c0468d81570ce217ec17d83531c13116c70442fb956e2ab45578a43138e282417d8ab09f93280c4d689b11f9213942018639091226aa906c64b15862aa44e58a0d148e2b2c4c99017017a345468d8cbb280a06646058d8283e7058414881f3005d346e38092511a3600628c9d3e917592db601086ff24c507ce1b780b10d3e1e1c13390f9256a01f46d18b6d03e6434e30193b283e71a7c95a8da3016243e403e878703e63f241b282270f0e42c632480f720b53f2650189a9006e26c44c48953140e0bee27286e5017a3454354871119d60b549c341f382da4ad46d185fb282e4ae433891d30286061c0c18c6d1f92113c5e183fd142e32543e183d1079e1fdc17d81f305424eb449f898912a62eb27e4c9ff2312346e40693ac98db234c4c04b6d82da1a7c3258ac11586272c5068a471596139437280bd1a2a1c4467582d5280a2eb4605892d270e087c56281e30bf64ecc4c9416185221a7c064802f02c22c845648a5f13c60b0c4108af916da2ad46a390a914d21a1477f4b6d95920d0403b823118da368c5b68adb289e325485889a298db19e4685934f0756234c4c09087072e512c07c416185221a7c0178c6d02c20b0c3c38267104227d451b8b2715e62c0456886e51756214c68d8999157a16341a982150f9221a475d89949a372b446d18b6d15c6513c64a90b113ed05866368291005e346c1a080770d3e1e1c32590d32706180c338866f2572050c8c9816126aa14ac90682a90f5a1b8c4358633278a234c8cd886925ae3f241619409210e0834388870f0b16181c5299403155d4f1621f82ed04fa50ca9c1c69f1b460d0403b88210c964e0c46993c50e023ba49288841101a1b840eb8018a78b26b404a899313520d4c0b386e510d2179c338538384ce10fc9e293831351434e6d1834100ee509444e83f5278a434c30186710cde4ae48c981610a56005c90682a928121eb48cd820d0dc621ac434863325ae351c5568bab155d4f1611282ad05d9346e34f8d1b16db08c41a0807700f60eac469923f2876421ca04839716da03e268dc69f1b462084325944f1a361c0415683651dd24f143fb8243117229849f6544f84620d0430186712572032c0b08017241a0aa43d69289050a50ce23483189a37099c4ff89a9140600dc4c48953144d31b61618291005e1e1c13388210cf2346ca27899993ea28dc5938af316022af437284e51756183c10a85ef0bda237c75d8c6d133223a430b87c901ce50caa2ac04d0a85513e33c83410d3e509444e88d307ea513c37f8573190249449ea84a903ae006aa27c679284a0d04a2781d70db6512c97490d31016203400c544f868219e4a1288d3113a0fd4254844911721fdc36992e8a897075c36d920d25d1421e1db9086a1a7264c6a389ac9a37192c01782670f0e0a44161836f283e08c41a08d0b21a60bb437f82a924a2346c00d541f93ea28dc5398b2715e62c0456886e509ca2eac67c860f10ce41f40f281e714c222d42da880507aa069c48250d384620d04161869f0c96342c17682ad0552507c30190d30cee15c400b8d1b833250ec68d8acb17ea2b72a1dc8d303ae260268dcd1b26df4dbc5614d1ba8761b94a098d15184e22643e184e51e8a346ca028c0aa8772b045fa8ad2a1a70d9c869541f9326025404c8041008a2fd414983ab23110a4634f80c9005e1e1c14887b70fa223bc0ae936d10a62c829b6c7b71132226c33c83f5223d214e5938af31b722c0241fc15d256a429c88f4291819220fc017869f01620a444298ab4a63315ac8b348539642508c87c8853256a01f40d791c302ba507c4d14853a8460abca2588530cf206bc33892b91346058ca1d4853995a227456d83f526321e7c11289a285231a7c05890f90522214c469936ca89721d443887ad0f661fdc3369367917211241f951b586d64d9c8da8016a84f2d5c2b587b2a8471bfc2b992510e0a04e28e4c15d0ced2d5e1b191c900f920fe058869f005e1e1c87c883f16ae4ad403e8da3035e470c0ae89a9283f21c4a134b5795f62bb459384e521f20abc1a08b57283e06bc4d482251dd24c643fb92b11171507e1578b570cf2183c4319422907f02c487c869f005e1e1c372883f0522507c95a807d1b4606bc8e1815d10e2179c2fd8c272826509c4d6898913ee280c5039017017a34546009386a84f0adc5e58d3f0f59507e37290f90d3e099c410864b055e0d045ab941f284e06bc9c18701044a0da4774820b0fee090c530543b8e021c1400c5427855e2d5c33c9426a83f487ca0f81b2a84f509ca1d544790e219849c6543b8586099c4fa8a3714e62bcc5808ae3157a2eac272941f042a183c1fa88671d7631b41408cab11d232eca19c04d0b0e150aa13d42315aa32b455754239a16507e176879f041a08945d589b0852302c487c935d22c601f414881dd130143e62f090f885234db4146829122c94d76212834126b920fe34f802f04ce2084325883f11a6507c95a8da3035e470c43887ad056e4e0aa0fc69f0c960abc7748b570daa06bc9c1c03712a626244fb89ff144e280a9b6c3631e16458c9ae807d256a) (ReplayFast.packedGroup 6 0x38248c985e919f200b427384df19e2504c3728a2710d229cc55e835516a5382630c86e50c96504c5138b2f14e61fe46108c1b1172382445b4a278a6a2274570840d15751d4601780c90f1614cc3a88b2516362c9c57d8add1a7a1a1431a87b915f6279c5148a63160e17a46008a171136407c4158835100211cc9c388ba8ea300bc064878b144e2c7c5908adb0ff21d447f85019965e2b8ca108ad09c37062c0c68390944f192c01780c90f1a386c8d782671c8a40643729413184e14d45358a2715c1404653d8a7d28422a3270dc02f0192386c8088ada8ea32be42f48c010ea222dc45c8457240940468308b1e9c371b94064802f0f1a1e2c8d786352326483480883f522c6109c2ef8e1b0ad650da808c1af06c6404497893810e1e11241068c0702ba4ada808c1af06c6368ca1e8227056e4adc8088394a41b0d8c33c868f256a33c48b18231283546be57f85351601464e58585351619434e46488b3095a076461150b59d764a3446c50b18f9e4c62423c8ad108e22c2853c36907e1426e42490a7184506de0e181b69ee30c3c1f64ec38ac63b0c2d14cf58cde33d43394ec3906e172a67bd21f08ca12a266ecec310d1268600e80f882c30eac1188292805f26840648b1d005e268406481610d22369c57e8ca90f6e3372017c9a1005e1e1c57748eb91d651524d0ccf702c10dfe1fb847a82c30324017878702c20dfc4d08b1d16462bbc6158b090a16373c613899f266630726c4c17b1b1126861bf8161005e1e1c06489a09b371f143878b6d85a6226a4d0cb1d165a2db45918da70c9622dc45d8c2b0fee20142248a67145a27ac5778afd10a632a455c94170f6e1f144d08adf068a3acc2c792e896db2cb459186791b4e22dc45d8c2b100a11245338a2d13d62bbc57e8db90f8a26845b68adf1b364ad268dcaa91d6a2aaa4cfc0ab014a295c28585409333487c65a485389ca1b945d593bd202e29a410a8cbb11e6259c75d855f10d20d5c46f850509810dfe0b080c9005e1e1c13388211a36267c4cc837f1c862b221bfc99f0dca0dfc4fa8a3715e62c044298ad1157a2eac16a920c86ff42d4615909b1432294c4eb8ac3155e0d4c20180bd1a8e07cc45d8f711d1624e40bf817506fe08547ab509b8dca30ac2728bab005602f46548f45282622ec3e290b121362aa285ac9d3142a293c5608ae5155a02f40f98a692679267e53189e715da2c6c57d8b27156e405c53488b711760c0472a8cbb133e201c7e4c5b30b56472a72ad13b10c633524ccc78713322bac5908af9116e22ec3fb84491cbe343c582935b13461bfc2b98a231caa1eac3da815d056a4b949b649998f0e099c41086e51f9227d451b8a7315e62c044298abd09ca2eac10e8215133216343e4899513363aec8c94fc98dca1e1c13388210c96335c05e8d15185622dc45d8fc9184e504c3fb90b514a606cc5578ad5202e103465684591eaa02340bd927ca16b112461380bd0dca13945d58ca91e8a0b543db89a121622aac1a2921f11a64ba44ac84a90bba0ad48d750b194d2085465d8ebb10d23f4e1ba86129f932b945568a4f142a274c05e901714d242d268dc161005e346c7e488bb08923f4c9cc4fc99a360584064802f21623f2445d84491fa64fb2858c8bb08924d247e9ccd71d653f267e48d1b02c200bc3c38cd7216201f40b68c2b116e22ec40284491d663f4c5618eb515a93f4e37284e5175600ac05e8ca91e8a504c3e28e8b1fa542c61618c2b116e22ec40284491b363f4c75a8ad51422292c4e780bd21353f4e56189cb141a291c4d08abe9b370d046cd4fc99a36058401787871582335c75a88bb15a61124759c3450756234c91f84a49b370eac21788d30949346e0b088bb08923c2c66bc7cf016243e21afc6170c1e03a466b42918fa24d720f9c7c51fa505860b080c9163a03240b0802f0f0e192c14881f3165a369c133882115fa346c57e8da715de2eac654820d05aa0d7a0f9c1610192369c017878704ce20845968afd03e6346e5b68aef157232a480b8d1a83e72bf41b783c90c9607cc34393bd0d3e4ad40d7864b14ce28b44f58b2315de34545d58ca905aa23cca02892b1816087c9c381e3161226f42fd9374852320841488b2d0586369c13388211b362ae45b68d1b21522b326cdc2c30c9608c41afc36f1b4e099c6cd8afd06be32a4577435f8d0e4ef444b8a6713d62c8c5778acd197623cca028d15175624dc4958f4f043e0d7c1e64d9b9a164d0c5778afd075613946cd429185222cb2704c2fd1d650a461618da704ce192c1488b6d1572346c44d870f22621c340c083710b1221a43038dad94a63d5268dc7c3112e299c4f58aef15fa1394343848916be23ac4b8804d21cd2db644e8aef15fa2ae45d584e506ee185a148c3c900ee1a7c133864b06c6109411881f30cf206bc95b41f386de226444e8a67145a27ac5918aef15fa1f0c272861702fa289c905416182c223bc3e88849108e00bc3c3869f256a1b840ed81831b5a19220b0c291019207cc5648b2115f2058455a8353080632ac5438639160a17a443486e31c1105860f9829102c22db434f802f019202c487c92b500fa346c86989a29a371e1c11383651a36055c33885fb216107ce0b080b1052200bc3c38267104207cc4fa8a37164e2bcc5808ad10dca2eac42982d51f920dbc906c353042a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ecc58452d389ca4b4a9ddc0250f0a1ddc3c1863727754f1622d8ac2a7772c2459193b39b4e2bbc2858cd915454e1e5688aa714362b8a9c1cad514362a62602c7e718094dd62f0923e96eb21c43308b75191d4db62e18576a6bb2b345918adf14362a8a9adcb0926ab2df4545534d95864b5c308533d85ce238e0c3807c85e311ec23e82f10336238a999c56b0f552eee2c48bbaa5db2ad43728ab6a5cb0b7415c52b788964622946c5c70b86134c04c526fa07e1e64349926ea4fb4ad48e9866ea4df055c3394519a3360e8208dc5190235498e1198edca4a315c4511523b8ae2323a221cb6505ba110a906d34f113222748ca87b907fa2b82828c017003241444d152058756089c1cb51e1821e3312855c3ab269942361d58390a0234b7c73c4b758ad62dd27f5c33f09453c265678bc315c1359e03c85a119e935765808b0d196e2af2672c6f324a1309e37081b103064d525a9c5930ced25fe2b1866e929323bc928479d87fa2f0c1e687b71ef11e3600c801b13451e2e39e839d10d11c9e0ee86e08c3f1a4452440758dfe15cc03a44e990e20594393879e89771c043d687ab040e339224cc7ad10e60fca244c86f0721110643780f7261510ee30084e8850f2b5c5fa8ac48193219c30f402f833a0732012c025019200bc3c58287163a2c6c58f87f908762b6c4658441050a4f4a220c8cb0d2202c4220926e88771a4458d8b1f0ff23254564843b16961f6c5b4815d223e1a7c695443b8d2202c4220921c850b2d2c34b8b69115900962448b23050a122421d8287004a2d2c0b68ab71512279c5148a630f6e22543258afb01ce126443188651ab91266387870d043a12ea244c0c9005e1e343c58533050a00943db849915722ca499882670dca1224032805b00c2019c5d48ceb105a20aca098c211836085417985a70ba612c44b789751bae23646c189490a220d5c196850f88a6359a24cc02f01921e2c1438285004a1edc5a5816d093214cc28784898ff2309c5d48ceb1ffa20ac610821d0b061222287c8950c9629ac4f78a31175233ac10e8aff0977139c5a7806b12fe2dc224ccabb1e6a271c5218533155e1b943878ceb105a20ac61084e7059a12262d38fea804b10ec1428287019200bc24c8da709762c8c55c88b107ea2ca49988c271ffa504c6108c1b151600948018afd0912137c3778f09270112ee01784990192369c21d82850f1614cc33c8b2315722ca4613941318422a2c57e80e7195e43c478e86ef12c212ea24cc0b108760a1414380c9005e1e2c24c8ab715121a445a98b0708822bec5fb85e9243a2b2c1a98e770e12348224cc0b1019200bc3c5879d08820324017878b050e0a1421d80b10f3a4b6422088b107ea486c808850f0ff21264846835125d942361a9908c8a1f143c55d508d99564eea7adc2af0f3d3c3e34a921b1155364e186820104c9334e5a38ac4980b1a544544a2785ce0b8c14949fd98163012287cae107ea110490d8acf0a1e113c1a9941d079e21c434f8f0e92f72d2c458479d8d220a1a287c44f07ee0d4c6c9443b819200bc321878a850b0a1c142843319a50a161438691019200bc3c68285266210ec214940e88774cc46d388b10f6e3744387820d281e0d8c95b801d02ca409a142c0c916a600bc3c6878b050e190c348850f00f2353c3db879d050a08341138ba927da48ec45d869f1b4619c40ad89fc850b01e46a793e30d3e368c142836706ca27f2142cda300f2353c21d838f072a0a1407a818513fa19cc38087a104151e7634880791a9e10ec03b836302ba4ab45ab911f061e0adc35886b323c1143e3488b4b016222c434891410022228c220c5df0f390f5e69c8b26850f00bc0648287163e2c6c3fc88b7050e0324017878b0c6a2c145908b1b163e1fe429983d7156a190c54390cd0d52297c4f18af9240a29a465b915b0d0a20cc5af897121190f5e14380c9005e1e2c28786350c862c6c58f8b05150e1aac57c85e90ff222e42248a5f13c64f4c0858e1918a2107460380c3206a050c1ae80df018d0a1e064802f050e1e2c5938b250f7225ec2208899113622dc45d818110021ffc3218a89160e279c5148a6315f60f5c68281a9020a3ab459c8f211b35110659384411649186e2e6882a8883226445b86ef117619e422494170882186a4bdcb27164a14cc31a8b070d52298c51486ab13ce1ee444c889b144e20046c1896f15f60f5c9c385d312f5289e0c0882d105622e4167915b0b0a42aa143c02f050e289c69c8b2e944f00bc8d78287165e29cc4fa86e501921e2c6108c1b0b6218d45134e0980d625fe4bf868c944f464c355850d21d22cfa143c02f01921e2c51386e5050e22dc96788bb0892186c8d786e51eb6464a30dc7f70bf6186c9e78e5f26b650f2513c02f235e14d453580c90f16192c05e8d15144e1b9445c8d9b2809289e29a8a3113de29ac37288030c6a464c6cd93868ea30adc105450f805e3d2c01780c90ea2143c5928b1b164e2adc5a28adc8a1f1d44064850f13c6297c5128b2115b62ad44d9c45519b5143e3a8802f11aa03243c591af144e21440e38b5323261b942879413184e17a443489b3165e29cc5718abd0ff2308480a8357117222dc28688db08ae401a4d9c6e52826309c29a80bd1a2a366c5358ae1157626cc93b4b53819200bc31a878a944f1b9433c92b50586) (ReplayFast.packedGroup 6 0x8bc5d14c05a65a19869ea91150f650ea631b83a916422c0459380d3161a1984468864115e62e1470b466187522c0459380d320322c345908b27119a19045c28af2875318dc1d4866116364b1c58f466187523bbc3308afb180a190457684e5160e17a43228b23224e19e45bd512788b62c1c57d88d101a62a248938aa117ee2adc5f4886d10de50843388b6b215530166028b1b075212eca164c0587523014777d3bb159530161d48661164a2b743dc8bc28cc319041d486450cc1214e6028afa87530ea477791b30c820ebc1dc83bb0c6e466c4298ac9156a410c5434853a3364c444298aa9152629ec8778ac090a72f6c558885315354c4655b8aa1151243bc57651b38c6e46cc96b8645158a2b2c53d90372567190456051b3875246cc56e8b0708960d645be8a89076a0ef49c151b387523bbc8d98b050bd2391e3208e46a3fb218442f87d1103d46ce1d48eef2366276c52b8a1d15ae112ca0e8cdb07662ac28d9c35917b53bbe57d8eef075e0ee41dd919b281e46be31b8af49ddf2b0c31b8d2d8c8a34721d4c6410c6e191498f83a91a592e0e1a2829b053a07e48fe823f095a0ba471743a981a6233431b86450c82015c84d83a91542116c89343a98c8a19041d48eef15f10ea606988cd0c8a190402b909b0c6e4ecc1d4941d17b6466c5e08b8310da508284dc34505360a740fc8265062a0c4c42f86dd09552f6e37292088753015c5408af5278a0d6408583a904862f6c9d04d2d8c8a18dc3208d1d1a5a2c6c777cc8d150e438c5754d2d81a618dc3228d1d1a5a2b745448b0719d3112c6744d2d919a191431b86411a5a224c436886f072619c433c8bf515ae39e65aa8ad29a5b1b943228637233634b455885e91cf134b69a98bc7195629f45008a3b08b6336a68eca8127be33a457a4c05a35e2be21c9cb6b07220e4c959933c970b1b942728d77253e1c343fb91b296d7032c0c280f8944f0d3c4338b850721214e2018d1c90a310c40c984888f1f2adc5578ab51b722ab2295c0e71515034e01280d30a56230c3488cef180a22a43e98bf10f13061c0c68da90ce616dc370452b804a034c29588c30d2233bc454909b05d61df46e1843d0fde061c0c686730dc215c442885e48efb33bc3488eef17b22e3c2cd940d19e914ae06980250413230c3488cef115200442ca859b281a359a0fec8c1252e2dac91740d383fa034c55b885303fa2b2c012820916361dfc46e420983fa2c9c5658853277e2c92069c1fd1646214c0fe8acb004a0d6422d8209187a034c583864516fa2a22104c1fd004a082431b8b06841307f457d8b1b004a214c593878f0f122bb42728b250f722d5438686790dc6368c01281fd110e0ecc9da8645003a0d941138dc083fb507c104802503fa1dfc3be88530c8a089446e931d15810896a188aa883fb0094696878903fa082442980250a56385c9638a2704494b1e29a9438944f2c2c57f8b1f15e21394963929f03be1734832452b90f617ec338866f0a564c52112c2250a6a50ca112d3bb25be2c7c55d86e51ced07f642980250cf207f497882250f1218dc44c8e16844b0824429931083fb19e41048853004a34b43c4863727960ee469692b510a6082433c80250f1218dc9e5833f11a208940fe87010c8a1b5c02b84ad0956289ca12c31304c94f2ea27942527571fe459746618a6a4b1a25dc7f9163d07f6012878910a6221c95a833f11a221dc32286d700ae12b425582eb144e4bac0fe8264844b4ad433c887110ea180c3008b750cc250f43fb822527564f2c17282eb103a4b8425d944fa84a2c845798d77161912ee46884a483fb081c0fe84bb04061ecc2e194610525385e5978b2115e6385c5864d5d9aba2a3a983c5a10fe934b642982091a5938c637b8e30a02300649834209a83e082401290110efa0b061608aeea89716dc2c785e485832bf458485e90a1619146648a8a841300948088c3d10a6512c069c6f310f617ec104930310ee18fc94580d30581512e4299011004a1df432292c70ff2512c5a38ac0a897191475f931d958a4b5c98e517786ca45daa1dc11f01b1507e31b8024a023009431b9011161a2c844298b2f004a1fe46bb8af30f12507a808d01110a650e658f87f927a550ce3fc942d9592325456d52c796164b7c9638cc9151940463728853277614d4808542180f201ec2b5868f24fa33d2a0fc02510a61e3e320878e8f1b005c3c653bba8722b3a977d2ef16394e1e3228a88a70750b45654853804a214c3c28aa1159618dc22d8645224f2b2c1ac912690a7214c58080250eee2c84372878315a24eec3c28cd70c6e2c342f4938317064e1a9c1ce771579214e012863710a61ddc57c8b050bd21e0c723caeb0a1633243228a8690a700943c1863710a62b1496b8ac1206e191453d4853804a1e149dd87830c6e214c72393831536286c56b53838a164e0c3228f89199229da429c6e5004a1e0c31b8cd70c96507c4e58a47158a2b0c96b8a0d15823ceca108853155150861d7923f2811507e01287830c6e335c3c28b830f0a466c322941d0dca1e14904940fa742331a5c1c3af247e1914a078a7f152e2b9c0858b82a81f503ca0ecf891535503e372850b281e3364604540f8dca502466c8a98a81350141a78868a80b0e3c1068baaa80707e402253838bd24e0a604cc0915354fb61fb8d1ca767)) (q (ReplayFast.packedGroup 6 0x1a3c95a9157265a221ca488e172682524e9bd82af229a0fc2a48c72905d21c8a5bacf0f02c6524470b8b751ab64cc497c889907ea19e433888751b0a0fb25bad491013a026c40e8f0f2392523c322949316ea1a3c34992b51f260abca1e879f226e458c07f5493a392058c0d792e70ce2476c9ef887524320fc270bce17164d524632294911472058c73a811d038a1b5ca0886711da64cb42b388750b2a02541f981fb229d52467878645013a026c40e816323924c7c04a860306d6310a98fc6f306d20adc7c987ad07e2179c3db83f511362c3498f8b26a91f47240b18e75179602528e4c09b013a472299ec163282219c4769932d10e24cf2787c8c30d2233bc7879185085a486c2cd8b8f0dc25044a46c64503c1522e8ee8f531f12462a8d6cab7157a46b455a548980f201dc3fa5487862a1ed265fc36b02ca005c06c8f71032232faa42c9eb145a299c5b0548393c6289452f8b608087011c0218632a9032af41a88abd1a422a3a6f6c3b9119e37b2a3fc465056a0fba795cb271e562c82a3ec363285605747b851538dee454a7b8cf7107e151ee430885706160d1a966cb0116422bcc27292cc9f270da47c9547981ce04ca9e7c3a31ece4ec245ed3cf1c864ec445e54778efe0ecc9da51998cee4664338547584661cb2a39c2e7048151c6175844697230bac5c8546f8b3e13fa142c2851e1d34ee3798d3b28d219d2a36c86d112551ae77583eaa80b1b94a0253718ae24c0433a5319a6324dc2a34c15d207d4dc637987d50ad64dc49809442a6331f5498c52a386ba237a858c3630e020adca3392a3101600640b183f12162458aa33c80d056a4a8aa32ceeb04760b9c3cf4b918fea4c1c5c8517d8f6e45f2a31c7df1bb9515e03c9456a8c31c94394859f261e515e03b87f0a8ab1bcc1b1822f0ea1513e03b823717494dc637987d50ad64f54a218d3b26e2158433b8165288950e63bf83b323ed50ce1b1916322ca0e4411b80f700f950b63ea8b568cbf1bcc3e9865f28431cac0588724a83f40a415d541d88a20c8c23f53738a1a4dcaa05c8e91976013c10b8278a8031ddc7cd53e586a211548df4f0f9e1e22a28e4c5730271333637f8ccc929315c48e48948a7bf15cc15b8094a797464c58253bb821e4f929dbd23f0959034e9db80d315861a7c5658ac50c82343c56053b9a7722b6a9dbd08101a54ed611a912727670a7414c830704c93e6e3798f9a944f21a46858a26920f241c07553af91a60cf43e5880d10b14e469a488baa70719045848d0f15dd2e0e1dc8b8298fb0cec63e52a7802e006c9535355802e006c00c89b09bd7367c38643bd877a37aa953c01914050db600f802106d931f63c288588efb1df463e444d889a4c4a94bc0e90c2145667ee915887b31f4c1ec509586d642523a1c87d0e8547be21891ee80db0da403652438bd6490a64dc8c7252e371c9174a0f9196283c64d8bd8a37f0e8c087810d254d46d689891be9bab44c46ea501f8156407a5c1c8d3170544de0b291b4a17f02a489b4e71807e39c241fc077107d123e898848e866302a4198507d805641f284ac87321291c661b18718a0db0da485f4fff803641b23a1cfff0e85486615b9218a3431e848d051fb80f647ea8f9c24d23e547be03b91ee80db0adc036502786c6409a40cc36f1031414600d9050a4df1acc93752c388ca4b0a9a8c07b26a1476e0e191daa5e70da4979528580424a128f2c02123c946de46991b682c30cfc0b041f78dda07da97ec7e525f94d4e1a993ae990332046d14bbf90fa2efa7bbc8cb1eed395e3808e56a3ab027c8ea4437919610da959c3df280106c60d8940aa39f0d8c8e7511b898a446a8a6c2eb22993c6e05380a9090133963e98f1a8c3f1fec59c41fd8f963392069c0d303fa187c64b88c30d22082467788a91b862d2c0c3818d0ce61b8432090438ae21792817c6f30fa61c8c602cc050e49187e06988c30c3d320e438860117451e262ca87ee8c3f034c21ec691041233bc45482eb0efa370c3c4843c83fb034c0fe88c10c3d07f60698c8303fa23043488cef1152370c611818d030e1b842ee8da89c4f389c57a40d38c6e034a1d4d127046a0a7414c833904c9034e1d480d3205e410c1d788d10c8a2fa4435886d10de1904959923f0d1e19bc996933d8b2a1c8a959c38f072208dc5b59390a2c32b0c57d8af515024e8408591b099bf17d466f5127845e4582821c3a90c8a410c5688b0d1ede2a3a821c6452336410c893864526a64cf45658a7b21c64aca99ec64523364cf422d8b7d1d7e2a229a9caaf278a333c540533da6a62a32893c0d30c8a466c893933d20872bd45628ab120862a0a893c641224d4cf699e8acca6a7116c5be533da336191422d9354a05f40bc5808b0d0bd22c3459386410c8a4c7e5799037151d449e8938f98a05f40bc98f8acb157e41845674d69849a35a468f531fa05e4edc1d4902f263e1bcc1ac845b192a1e763fb879ca63f4cc464a502f81a623343208645263e40bc56e8ad515ae29f48718ad2a63b08d41d99161053a0a6419d8264a05f113c1fe847b178622e418d87b7205d4c564e58a47141a2afc4d98aa8a0c71b8483186729f331bcc3e587230e4a4cb47cc52c790da21ac3388677256a4cb43f08722a3672aa44188a7aa24f1bcc3e587230e4a4cb4119822923bd406699687229ddf) (ReplayFast.packedGroup 6 0x207c63886e110ae217c17292b498e317843698ed284ff02bc36284490c8a0cd48a3827f0fa226ac93e427f815e1b1422488cd0f0a09fc436927d068235e442c427fa39202bc46687850c8a0cd48a3889318e20d04144827f256a49f40d7941123b621c443a93df041531c62248163119a218436986711357179c9bf89ab17b7275c5298a1915aa26cc55749ab9356276c52b8a1d15ae336c55849ab93560d4453c8aad206e2ada4d5c9ab13ce28a45318add19b62ada4d5cbdb1c8d1b160b1809d119a1e143228e75291e047440f81c50dae1b744418ed30b2a215a19ac0af119a1ddc19a86b10d661b143228cb5135631c47b18309061e309442c87e116ad31c66d4815d16d61fb49a8807d0bc231c46124da986c6301c1f99163060a30924d5c6b30eee23341df88930d8e26ac7b18b6f8612217a5b1c0211d4926ae437886b228e26ac0ae8ba50e3e44824d5c86f10da21ac81583f30d260ac433a932d1d491b1619a86b30d6202bc3bb88cd0c8a015ca3b82a506763094362869302ba26ac1fa8f7106d603ec3658196935702bc19a869f0c8a015ca3b86b30d620a94274932b1356315456a49ab96c63e8c55847f18d8e2182274c7cb0de61c1219ac0af0eee233419a84e9013e17742368e75135619140f0868f0d264ad43f687f11bfe0efc16c82e31ca6224a4d5c5dd0eee233432281e10d264ad43f683411bfd078637090fd03c219c40c68e2489d302bc19a84e9135619145b78cb51b521a3c34992b519221fc26d4c8cd035e34eca3e822f046e36a270bc1af05620a9c6d4d379012d34ee8b184270bc2440a65ad25f26aa4a9c8c590e322552dbe3228777228e23341df82a5112621ac436886f258e05743f68ba50e461c7c50f932d07d619bc369926c935713a43bb88cd0c8a015ca3b82a506763094362869302ba36a2362c33b0eee1fb403e8c7d04663f6414b42a5a312497c152912a89d32334a0087cb265a508c5f784f70bc2191483143358eee233404e809b066a4cf440f86930da61fb442b4335a8024724a47932d17de4b9a160c4c909ed02be05780d2845b2b245658acf0a6a2b42057c0af0d621acc65a88d1045a1b143478691256a0cd47ff918b09d20b0219ac33519ed08b60578cb511a21a7c8c2822d10a6385c5ba85e90c8a2ddc3d7422d845a32d44689319243e26ac1b18c57075e30b4961823724aa0e4403e8a07831612b24d5ccb5015e26ac98c921f0de61acc358886d10de34ec4cc932d0cd611941f88019055e2dba4d5ccb50de602bc3228f4b0cce15cc43b915306d626ac4d889a9140e438c5014f4ba632487c37986b122fe34eca2180fb0cd240fc0ee81969e931bcc157903f0f650a164618284996b3d2c0574c3d8cf222624d6c3b90efe0cfc119864500ae0a72246d4910e46165403e40af815e08b63228b2315fa2c2457790e3151502be1168f0f015e123434792b5243e3d6c4d6846708ca3ffc65a88710e0230f265ac4491af248ea4d6d2b51eb6383c8928c3c891b3c3c0578e17045a23440d78da3287a0da44d6844908ce11947ff85710ce634d41ed87f70b7a1b840ef848d16d61ebc1c88b75199e2ab455a8d77156d2dd69e58b06935b06bc6d1943d1c2e469c0478e0e8f5f2a245468535150d02be11688d10de64c642748da309ee1ebc2b885e50dc202bc0ee8887292201f2057c4e90f5e15c498c8645015e179c43a899908ce119492f9355231640dc89547af9b4606bc379944528d219ca274d3190de61a4c95a903f055e4dec9c6866523cd08b67878b75045a13a470b87af25de2c8a3d7c86f10da21ac3d7868f256a0abc4d68f6308da4deca4991a1191d26b6437886b196a455c8a686650f651ebe0d7866f2572470c61e801900da457417387ae89d33c3c5ba822d10d621b443784e928bd1fc611b930e89d313a423692eb0fae4b22274d3191cea32d478584e90fe22f2c0ae903f0e3e3d223f8c9ad13ee254c01b89ff131226ca274c5731b464ad48a6938c845b2dd4787822d1c2e13a43f8938089d3385c274887110ea1804301943d056e4a347b1846d0f6a48643368f70a51b180c30088711796383c33683f5185251123f8d2b123ea11543f844e99c2e3e4c61e836b035e21dc33c8d0b09d130f6a1e86ff0ae6368c34784ff191e10ec946852e94734ee456e47f18a6a2b6a116cb750fe24ad461e846d147221c497d822d25e928e63f8868f263e2dd461e846d013e324433c8f0f147130f63f892b50cf24c7c7878e75224a28e68a989bd0dea21dc1b193a68fe34c7c51c87f0902f2d0c55c47f1a66e18042968875035e4c7c40b8b751e1e26f43f8815d0cda30f41f582ab056201f400c85d9199530f6300887107ea30f4223871f28e201ec7a44c3d845e320c61e914f0f6e226c59647f18ce640a41f9932d056207ec00c914f0ac61fc299bd31f22a64cdc338815d0cde06bc5ba89bd0dea15b42b393790bca5244a469064a63f1bcc98f8693256a40fca23938d055e4dec8a985710cca15cc24c8e75012e207298fc6f3035e368c057931f02ba19b481f9444a63f02bc43a93191b4613dc5ba8f0f0ce64d047b1846d25f6191498f5495806a11f29a0c6f317963c2c81483f316df1e845b740af9b4606bc37992b90ce2470c8a98c4307d21f5c0574b759e1e058c5ba886b10da21bc33886770cf2))) (q (q (ReplayFast.packedGroup 6 0xb0439240cf90be215c1a187df0fda4ad490f81dd02ba065c37084a71da603ec8f580cf0d6232fa0f0c8cd0772426a090c0af119a09fc04d824106c604844068311062e0fac8b185e10d1e0c0c0f04121815e233419a8121048209fc2a88309061e1c7c3d288170bc221248b18b57271608346d38b1d15de2eac57e4817815e451c13f8241066a04844668551061e0c2438f87a524da40ec181830f06c6205c3cf8f7128560ba495a86e10c8a43f240bd16307b645342ca86728f4b519c8588cd70dfe458c3cf80968e3f384c42c916316ae1e7c03b8b928aa3027c29787a722c6178438f869f0f4a1e9c8b185e10c8a15423d3c363180e0fac0ae81651dd650aa2a8c09f0a5e233442f8857060a15445778afd163a1394991424184fe02bc12087f7101a5172120c2410d3e22143d342a5919a0a923d3c2410d8e090434f827f013e14bc0579147066a23343d387a5827e126615a8cd70aa24c2424c81650f491e9e42f8857060a0cdc2a8903b0fe651c42ca859f07d61e7c439887506d2222a2a8c7cf11de13fc0ae929d0f49090613f8121015e451c19a88cd04821e9c22492cd106e1544424888315fa2c7440b8adf0f8a1f0c1e08c0b13d628b46598ab89107027c297809b275a10ec04b86d3035d20de93687b71362205a3d3c24104fe027c2978121015e0cd473a871f0aa21e9469d471f813623340f092b5054e0cdc42e8319229a1e9a120c27f013e14bc09080af228e0cd446692cd0e3e178427f883706120c4c42c87b7102e23bc3e882410d26180c8e14817902e2b7a120c09b013e10ec3e8809704821c0497948378e3e17848a388cd0da6385c4d4815d00fa0cdc42c831928e21e9e71682608f4b397c21d80968e3f026c466885f06120cdc95a81e084ff048419a80af119a1e9c13f871f06c61e94420883708da39d40f0868f0d26458ca35930e906f20dc0588841013a1b14297881f036a42c466b843b20ca458c04a8f5b25691e96057833502421c7c3d3827f0f4a17842ee8849110611b400b801b00323c2c4de4883a2c60d8c0b1888307e21a4c95a8eeb055e3244a1547a586c623345f387a508da39d452681e110ba1a3c34992b517270ba498747a586c6233404e8b93036a41943478693256a19144488c91261e08ac3d24b9382c60d8c5268c0720520fcc42e8427256a2e4ca084be7a162335c4d891631e162174a11846d068e3d6c04a471f815e1e9c13f871f17ce210441b846d013a06d440f906523921a4c95a8645110e03fca238f93226e02525f3c71f015e0cd409087a704fe11b40b181b517ce41946d492b50c8a0b9417182d907e221cc3d692ae97cf048419a80af228e1e9c13f871f08da058c2f08849110619e495a93a7259a0abc3d688731a160fc2441c163035e5044769867127be21c43d6471f815e0cd409087a711061fdc362871f101634ea441c0af228e0cd409087a704fe233496688831b820d1c172885505c60b644ac8be703c1220e090816311060d1c17182d907dd37066e085cd0bba1e3492f9355254e462c272929e9b831e9c6d4c8cd10ba26c469dcaef1a762bf20f0c64503c134ee9698b1c996b14b49ac49b1907e23ba441c0af0f4e39d44668163291e191408e81c50dba1b5c441885d0b2a3b4a3d3c69f0d621acc92f9355254e343c8c5427f82420cd40579147119a09fc3d3846d013a058c4d8881f239242c427d91db012a43e495a91631eb526c61b192670bc2458c1f891ab05be4ad488f87f28f4f02bc466827f0c8a0d8c0908335228e39d452687a70d8a32d42ee8dff1016078481d92b501f24d423d3c3631c2621648b18f0b0fe640ec174942a84ff048419a80af119a19141df889310da21bc13f846d013a058c3388677256a1b4c93391fd103e1e9c17183f084ff21bc73a8a4d04fe1fdc362871f0bba37fc4d881e098fb2c045908af3157a2a9c8778a8e971744ac7a9878d26aa4a9c8778f60949b0d1c16c82e307d526c695a914d26711c7e7a9878d149a462a362c09d291e207a13fd2671c2621642ee86c502c6057400d801911de26f2090c0af119a1e14322805702421a7c35886b328a60cec13f83b305361b1c18a885e84ff02bc46687850c8a048434f86b10d66514c19d8057066a09fc7b182a58d8e217a13fc33b0d661ac43c29147119a1b1c42f88611fb20a9414b836905d208fa090c0af0f0a191402b827f01360cec38f83b305360a740908257046239d404b89aba56a4de238fc0af04fe0cec04d88cd0f0a191402b8335228e1c7c2248f63024231f4709829705d24ad43f989ab23851c7e057827f0676026c04f88cd0f0a191402b8335228e1c7c0ae90fd171623bca3889b11fb220e414b82e9256926c642f86d31c2e26c41f54b8b867623343c2864500ae31f440682a513630d3c6d38b0924122bf238fc71f13524ad48a68b8a9353385c99a86708e3f0cec3c288cd18fa218418882a50da62e341f746c590da455c33842a58136027c1888fd907e60fac14b815d0e3d09fe05788cd0f0a191419a827f06c636d41d9886d054a11b473a8dc10462089c95a93791346280c4d889a91a765012152c09d02c619c495a86d3068247f213fc0af119a1e143228057228e09fc23682a50bba078434992b5068237fc16f82e928e20a5c79e83ea84ff02bc3c288cd013a058c36281b504fe) (ReplayFast.packedGroup 6 0x90c0fc820108da0fcc71686631356222c069872493571fac32084fb197e31348b148379e7a04820f0c4e515ce32dc53f41218f4a08f41f2809f1e1e21e498081e102421d943f580b1168203f40b286770b863242090d301013e1e9443c85c7110619bc33b868f256a059490f80990a46134c32084ff024226b48bc41e18f4a08f498083e51e1e21e40f087650fd602c45a088368e9b139410d8a9683c33c3c3d2823d260216f404f88790b8e220c33786770d1e4ad40b280990c6e148c269825f0cf219140f0864109fe08cc6a1872487d3331c57a43e59da615c4409925126024da211ec7a510f208f43b588cd07d21d3400e802106d2322c00c8163233217ec44986410c8a31c41f285290eba08041f883f3090606d41df86e10d1e458a3a6c7a510f208f43b583e91c4a2d4c6d489ab1a7627fc09c84cb0e9927fe466876b066e1b4c644474d8f4a21e411e876b1c4a0fa45a98d3b0c6e1d5c4a487f702c6191436b811d0e2f36140e243e98ed621e44048ec5054e4b244d585fb1e950a9e15787d10f5908f615385fb047a0da401089ff0f4a0fa43b885290e9a1c5c95d809b02c6206c1f882011e6d1c5e1b481f903f61c5c79b474d87ea1e941f48f0f13fe1d94a1b47179bde0faa1f4c2a70f4a21e42fd823d004227fc7a58b82854f3cf411ec9ff0f4a21e47178f0f0f4a21e44ff8b5301fa1d343b987650b7a08f43f592f1171a379459682a702c60fa49978c3d26f219bc17684cb1bf90a9e43c8b5301fa1dcc3b285bd047a3c3c3f586770ce2132c95a8717054e4e2c1f74b8d9e1e27fc1fa8de51a7e2e326f2cb990f4934fe33c93468e9b27fc78787a510f238945c185bd16a649ec0238d3b0986132c34792b50272026c5cb94910fd634fc468874d243e491c11e4d3f9e1e4bc43d288790cf238942de8645113207825f3cb5515dd27fe3d2887913fe00740108be70ee2342c2fd85291a7e006440a93e69a7f1e944ff8be71a161d946f282b706d2058c1f88d3f24312f9e3d289ff1bca2f9c69f8f5a902f190440b4f5b90f217ec01087571e9719042944de5a91e2dba5f3cf3d13ff3c3c3d2887917ce1dcc3b287711e9618043018c99004627dc3fb8d85132f18043018095132e268c97d88751bca27fc4cc864500f62e2c11d8c569bcb0cac6f24f4b8f4a2f9c3b887650ee63c3c43c87af259216f47a58f5b1f3220547d1c64517153d6e0d78f5b002e45348764f99993215cc6474f4ba59201dc3d285bd0136472404a91370c8a03fa5f3cf0f0f4a21e471287af25923d2c5cb8e7517ce36a43eb8573003620546474f4b8f4a21e471291c9271e02525a9c16516a606ba295c52b15713b4e2b88ed29e7b0da496587a49da7204c69a4ec3813e394e04e846c9c8f0aac1f84c918b7e02825a9cb53192138be300860301f9389630086031b512e5e4a48c15172e1d6270bcf71226d37be18b881a9b83180c9c74da9808a011c3ae4d3b8cde19c40b189490996011a5a0c523168116f61b18b988b73171c716921f0b4616f42dc87569a5f23148c24d0b86d24b2a66bc01b0032010a65fcab9069644a265acef715dd30ce1a88ab497cf39d4a4790ed003600640238a4c9727218c6a64b838eba1d5c18a881a96df397c40a8018949b49d49f349bd8a3647924d8c75904ba0804a2c91fe935321e479b93e7040251624a4c75d1fb21d5a1f2c77310f214a44da83e491171d94378887928c208bc07e48178de214a440b8ba29107170c2df87568b8f1d642e3875c906f425443b4817a8061d721f2c529008a1d72090c67702ca0f9409088768fe726643d7c07b0d1e470a3d2c637015f1904057479f96d60fc2362c7af151d15467b18b6f08d914be593852da75622e224ccf710f3e0da404b41e195c611549bf41218dea1bdc04c40d3a8ae51c2067c36b186502be06980af0242033c1b18c57083a0ebc1c884990c8a015c5b583f11dd61e140f04499883a315c8598645045e08dc4368b6b256a1c6433a932d2801033e09080af119a033c224846708ca12641208645171609fc2ee852f101626c4296849e8a5f2ae45848ccf1515126646687770c8a015c0f084990bba1ac424f85c3058237fc3f087ed256a077441c449989324a9a24fc5dd0d62217c1a18491256a1b8224cd12b24be4d547b08f5302164842067c0af0242033c32285510482127c24c880d1b4e2bbc96987a4893302bc09080cf0aa2090404f86450a5e1b1424c92ae8f4b2c142f48e7f15691b1619e88cd1c26217c36e8cf68aa30cf44668777184a33dc0ee87ed1c5d127e55783510aa1033e05780cf0242127c120864504fe1b145c5880b255d127e46687770c8a015c0f08f99103e177435885c3058230946ff921f066b37cc3f642c1919a0d0c95a86e10cde127ca3640cf815e0484067824105820cd438fc645255d154657a940f15f514b62ee88cd269602c495a93790dc214b40ee8ec300f90cd61208cd713321914439887504fe2524a478b8a8583033c1209147119a191413f8e75058204746f78b8b0bba217c42b8343256a1fcc9bc856319690b0613f948f171617744d8885684ff1ac43598b8a84831e145c180fb8c8a015a067c8cd0eee191402b81e11f32033c2f0921f0482216407d8343143e34bc11c42418bc2487c3f087ed109e4ad40ee815d221a065a07dc7771b5e)) (q (ReplayFast.packedGroup 6 0x4042871d0c710563efe2c5858d19f10e763b490248337300c1ce416f833605bc7df50c1883a2dcc81583ea873b0e74287c7bf21810e7663285e911e6143c89788650a1a0e7280fd01f1a6d42c619582491f7e11fa62ec86918ba0e8284dc6f12515425643594208a1f17a490486eb0dda17cc044850ea0db1dcc6795063a6c650aa82bc4cb0a51059e00b9199232e005c0b385768fc31f8442d505596022bfc69e8af899af1bc43b187569907005c66b42b98ae221ac43692510f6a320c00e82b88a633f7429891588403080412f4f99a87e21a22f9c8f31976237c7cc810d0be540ce1178e24a0570b6c15d4fff846a0ec41c74ff386a248227cccd8311b2043487f4f5b807e00ec0618a1c9e97083479ec0db21bd046e00f811a9e1f1bc48e64ed38f961bcc8ba4b61948e2d8273acba5046601f21cec627073a1cf272cd0c51c5f0f044c78b5f07f211ea702c3f916bd37f637892229bdb1d9437889489bcb17a443486ed1f5e4eec6824dc18fa643dc6724d3f97862b0a445c775111534ee5788ca9163d278645689e1115121364268d0b860a1eb2663c76d004932fe5218ff3147d32668a691f8983f2c8460f8b2699232c345478e051579320e04e8571232d31c63c0923482cf01e42b3809502cd3136117914e987b353c00891f897cf146c2694b9180aa15625c6c6fb0dfa025a5b7c2371db927fe59289ff15952d5e4d58abc96a72fc403e88b105ce1c925a0c3b123ed27fe4f38a6315ba47b459349e19ba227824d8c6fb0dfa02524d6cb2f154e33f4571471b8e3602c24d5cad126262b8a4d4c6fb1682006a4cbc1d31b19233e12d8e869117096c3ad4837899637e23d3c5290ead1c7e37d887685e3079c05c82f08dbf4adc8ee46c78cd2142c4318cc88cd3142c66c466386ce2e622ddc81522791546294894889332e8c752823900f613da241cbe7161110f6461843c87cb220c265894885db496c5194285902a1ed207ec047008a025c6d4875b0df2206a06ace63159d033e3d280d301aa1bec37e86f9019e058c0e180fc819f1e94176876b01aa1bc40698879119a190432280cf1bda2f04142827e819f1e9406982ed0ed61b1c46686b10aa20f9400b80cf060a32221f2c7a520120352176c0d30d621e9406a88732012059400b8f710f4a035437886f907ea50dc461869124362e3c8bf42a588da13ea06ac0d30d66035207ec09b012a0dac27d40d58f4a21e406980fd0ed6035446782a48563322c00c42a582420a1400c82ec850b204419e8c891c261b3c67b40fd81a61acc06a80d301fa0a9433485fb0c0221d43d288790d62234414282b111e21d943b892fb0c8a2e2c62b841d1dd60fc2152c0d501fa034c3d285bd192e21e435882850ee61d943b884991f450a163588b9712922dbc35883e505d903f606987a510f20a1443a86010c0617ec33480fd0d620ac2142c7a50b7a0a143b287710ee61c7a142c0d30f4a21e4090932f172e08f4142887528990a163d28d0b0f4a21e40698121172e4cbc11e80cf0582252406a80470996234414286cb09510a163d2887901aa487c34785bb0ce9035606987a510f203543b58121050a322c3598018850b1e9406a80d30d6621e43b58121172e0a146d48017047a033a142c8790ed6048400d881105820a92090c5c50b921d5a06ac0d30f4a21e406a8dc1024200841b492cb1be219a4158809b03862f2c40d89b120aa26a2090c7a510f204846e084830c020a1407e44838242034c35982850f4a21e46e0887701fa230c3488cef24364acc2b386748243035406987a510f2048443a86010bf619a424182b10136070c1f98bcb0402206c82b42b190f2006415883f3172e0c5c3b885b98a523962241c1210c06180406a87a510f24bec71280fd193227dc04a80230ee61d943b887f708da265a090c7a51a161e9424187650ee603540698879024216e424cd0ed102a0ad43da866b0ae62e4424c45b98d664b5400b9189230e46447a980230fee414467e44fba83e0fca241c7a501aa034c43c86b312922e5c176812107cb205415a87b5019e15cc02342ed8d664b5400b8da885830c2c1838758847b0c34188875882430c0c06940d581a61e9443c809f258217142e487570ee640cc04f809d10ea4c0433480d481a71e9406986f90de21bf437d887310e2048446888f1047a027431b809902ca06bca32869318ae191407f943a82431e9406986f910e2048411ecb53201104863d280d30dfa1bec04e809f013211b473a40d38f4a21e411e80d30ed6233440785dd1106217c42b82e5256a1b843398645058243f2069c7a5047a0f947878121004220dc06988d111e20bb43b287710dbe1fac3228483135a4abc62b81fb04562d5a241c3690d1e4ad4331921f1c8d0bb6468836900421e9443c85c7112607e41008641190613ec3f585b90906122c17683f1256a05744d6807c8b73171c0fc888320da4ad42dc40d3906e048401087a5047a0f9404f809d1e1e034c3b987650dbe1fac44589ab135a458c23687a6935b158c62649ab8f4a08f404e809f024220dc4458f0f07ca034c3b287eb00421b7c3b9836908da26ac4d6947304160f8433985bf0b863cda4d6c36907d60fb4155815d0cda313403e49ab848632fa445d2b508da4492069c83702420da4010801d0f4a08f41f2809f013a3c3c43c85c71106) (q (ReplayFast.packedGroup 6 0x59c3b587a51cfa2fbc4d1918b0f0a3d4c5e091890dbe27dc46088bf0cf2451450d8992917f17ac5bd46df8bd63e8a0b3c8cd1fee059c73e801b0032005c5f789a314061b7c8c58b850c6e497a36fc5eb0032006c00b80471dc221e43ae8db50dc639fc7b041678032006c00b8bc1008e3b843d280cf10f21d6c762875d0dbe1fdc43881670d3e22fa7fbc01b0032005c5f789a3178246247a98ff713221e94067815113263d848cd93ec9fef006400d80171ea63fdc4fb91c719363d828e3c01b0032005c5f789a3140643bc322912a9fef006400d8017140617ac5f789a31f4713944f24bef8a662fbca0092fe97df006400d8017008e496c5e08bef1ec21ddc020931d09ee165c2cf807b119a51ea5f7c0190036005c023925b0f4a39f45018bef0cf219f44fb88c11fed2fbe00c801b002e3e8c4fb88c10fba22a497f8bef28013e8e5e08cad23112f06770801b0032005c0208bdd1ea63e8c7b083af02a22f043c1877726aa268c8e3925f0c7e522c8e782eca38f462c850c24d0a1630725e0cee10036006400b804117ba3e8c7b0815123162f0443d925f0c821e949aa90958f2e39f25eec78517b93e8e1b78019003619047d1878d0eee4bfc37984989f470dbc3818fa2a0f71d6c43f500f8ece1d6a720c077055e4372484c8c91c8123e600d80170032497c440887f0fee011c770875b221a403c4c9835112be1cbc1b78989006e1e343b187690ece008c7a993550ffe2ce404692ff121225a483d823925fe1e34431801b002e00644c98989006e425473e88290d42273422a8b771f8a04348c488f91cd21a2c0f583210aba46444ab8cd501d94256437886d10d64b2484a8dc10d3e1edc81f91911176226c0ae90a0a0f721ac83cc7d7238d403e1a8895f0fee005c00d8019008e3b843ad872f1312254c01b8e4308b63d9c2da861d1cc6043459c808d10d224d40f88f2104aa1e343b188189ec727dc764c68b25fd3a468a38992970f04345c3873f0e7a1ff47644e35832a1a72702c5970b3a1b825c9cb9316f5378e3e58b129b7b21e43788e9114ab478c3ae49b190ce0dea4cec86f10d60eac8fb41c190de07022fbc35110d233141d085f90bee403a1b9d14d032a1bfc395859d098a4b4403e406f8bd6435c44c860f05ae05f42c58cbb11ca01ac486895d133a26c403780eb06e647ac434406f801602ec03749b18bd6183c2c584e50f8d1e9e00580b924863fa42d6c5ad0ab90fee1fd8e048da320dc33188830f4d198e37e89b1171a02648ff438990e218043018da904b23a521c1ce351df50a9618f847e82a3326c43c876b119a33cc15280210df641ec265815110121d6412f823d0f69054631b942f0ed621e44668bc119e60a9401086fb20f6140433180cf0c8a18dc1c484690706148c265801f023a1b44408801b2576050c0ab939b07ea36f4a158a7b158a054455f46d1a0f614043ac825f20f20b046de8c2910b1198e33188cd0ed6191443c863719e6190415280210df641ec2808cd707124a3430286d1191918163028aee8da333247d786a11509181627292930cfa2c4a1c4ca8f19922c321c1c2a510f21dac4668cf300421bec83d84cd24ea224a152c8790ed6198c4668cf3178218dc3208605054a1b44449838307123bac963883987e20fac0dd8f628da31d5c3ad86fd04be295418382e910b118162949253013e378a152c76b10f223343208cf30c6e19143318bc11d8a181483d887110e6326c96380cf19ae1b444078811107213ec15281bf012a036406d928d254e2c4a946caf51c4e273457b483996d643f41ca928d229a20e40de86bc8da31d6c12f830706260c3470986d0a58f21e43b58637178219149634cd799ae455c57a52c7a5824adc121875b25871fdc91d46058ed621e431b864517821bf43ab875d101e3f6412186050d66034c95b92c188b64ec295dc6b30ce61b5c0e252b79cc64d841d34605803a0d9431b860525954ace6aa8b02a54f435494fc613253b2bcc2728b20a51b0e5499f842525171784a3d527d8cfa2bf2933c45515b1198e3b586f10cc6008411786411745378e407926699af455c6f14663919a198c378876b10f233cc4498cd709861334642927587062e62936cae30cfa2b528f2d1e5161941e653d8ac525ae3322331c6f10ed621e46d483672872198c4668cd70c82494c2948c8904be171a644c2c11911335e378907919ad496e43c8cd7101e37b2331c76b0de221e46d485ff0cc5142612685090ff61cfa928d00d27f20dea923c899113a16040b9920aa4772d1c9d888b89c8f0da47234a518f76294291ac8ad0fb6371a911c5050a122cf290cc351228547e6461842b915622a42158dc6a3d741dc3e351e5958a47865e18ad6a3bb220c2bb51db88f611f418f9384a39b3c64a4351c98a3613c42ac4ddd80fa2fc46ee51ab91a612b28d3c87310ea134a8d0c0f31661466629a8b14a32f058403e517f90a6030c5ba51578bd617a4581515384f61d722ebc51d0bae15628a8d23f24fe01f28a7c35722a144f637887670e45449646188ab115243ae34c801085e7079417982cd04aa43ac196512190f21bc43b285c71bf9447e101886f10ea21cc2e38759102a1e647c78018974f1bc45d34f95833e3e52886c46323c133b63e88ced10b1440e43582a7259143e611b8724a1ef1a2c8c450118036) (ReplayFast.packedGroup 6 0x21a48978b878a0a18d49aa4b859406254c01b86e310c6219437686eb054e0e9446f80b721aa18444c886790bf61abc8e14b4d93a2006400d80171406010c7a9898912a600dc45a81ad1f9a11841268d1f103a261c43286eb11ce0e9446f898b016e43543564b31849a261a4e8c0430e5e2cc44e8948a9663010c7a9801b0032005c4c48037049a118423189871ac9274600d8019002e262401b88b91176302c3fb87f9100a1a7c97f90111aca1aac353925f132217ec8818c82930f30ac40185b10e7d22fe43388631a3e22d45bc481d849a1cec43283a5074206a4375873f1f9a35ac085810d206a23647f78b9e8fe33bf443447af8ed21bc43ae4623917e10aa27dc01b0032005c7b091cf09f605a403b84271c51010e020918908aa010a27ec9770b1a32ec34482d516fd03f62f886a11cd235643114043a5fe03f48c880412312006400d8017008e26244a980371dc222e445d87f70d3e336c7b080430046444c3fc886b10da462c887925f08da20a49fb899102df1ebc7854043808211b4020918901fa464445c87f12316201460588bb0036006400b898912a600dc021899306b20ff47af909108fa0f3c48284fd02dd010e02091890036006400b898912a600dc07e919119b63d8452088b90fe2462c40288bb0d3e1fdc97f8291103a010c414899125923c2c4388079254913f65be810b10ce0d741ad90350c4d010e07e919111761a7c60580190036005c4c48953006e497c31a804326aa17ec5018e7d127a435c35384fc903b01048c480fd2322059c52088b92316201445d869f18164bfc00c801b002e26244a9803710da21fc96486190c6a39f49aa86a7140624f486b84fd85ae261a07ec1670082462400d8019002e26244a9803708aa03f48c592ff09fa40443e68c9b1ec20d448948cc5103a1fdc40187330e6e274473e85f7105242443c585f91cdd27464638691004a22cc42c83f513a120768c4801b0032005c64a8e9089fb41848c440fd808211b400d8019002e1fc401180fd0eea4d5440e92ff0036006400b846d23121154023898912a600dc77086f927ce443c436886f24be2ffc414899109fa20045269453255a1aac4c98b391ece280c3108dfb1cb129363ec933289fb462400d8019002e325427e89930d3e3904964481d98c2462207ed1890032006c00b80471dc21d6c07e87f7103621b4437887d192a13f492f89930d3e1a8491c92c913211fc600c801b002e011c7708cfe89fb34ac8c4423f87aa374c16482a08083006400d801709fa497c501863526aa059c020918b103a40441a282671312254c5c280250ef639f44d185eb0dca32a427288691756486416a860f27d20d6c33d93ea8083207480888d3068a13f492f80190036005c02380411dc21dbc94c887d149a0a5c1d588710de208fc64182e90fe1207627e925f0c6a4d5400d8019002e208440e918b10fa444c07e876913462fac43e88210036006400b87430086206c2f385fb14061a2c73e84e513ca464240ec4fd24be18d49aa87f90e5e2084133801b0032005c4c489531a7222e431c912b140638645a38993103a4644a1e85350a1e30b47b083511a463484866908e903b006c00b801908c226244a98b311ec2283c1a88d2101ce32ac4d1821d1b221b9461081811776404a27ec01b0032005c7b18b870a66006400d8017008e01047708895103a2e2c3ba875b0fee22dc35586a9169a206c1a288d30bc64404430859f09f92d3600d8019002e268c0238989006e3b84661802320a234f4415882d0b0a174c8ad8b4c97170104a1e834511a6178c3c3829b052e47f41d5823e903b4bfc5c5881d1e76462a40ecb871716462c3c085330036006400b898912a6280c5c2831b068a0cfc011881d0ff2143c419864d105a174c03e87c112e205b45af4b8b8de62e1c3c080190036005c0238ee11716403c5db875d13221fdc43688b9116e2d1c224869f0fe6264a5c3c0190036005c0238ee126aa2e1c5c589911d9246445e0869f0d561aa45f787690de21d6c3ae87f710da21bc45c8b470892264c3f992fe97df006400d8017008e3b845f78cff99864bfa5f7c47104ce414444d801b0032005c4d180231a7a06044c4803718a22ce46c1897912822fbc34480690ba23ee25f7d0511136006c00c80171346008c69e81810bd233545f74cc38ede43ea5f7c01b0032005c4d1898912a600dc011905118a2226c67f8ef69783005c00c801b1322011c4c48953006e3b8445b88bb0fee0c0422492ff20121d6c9f3876f0ed221bc01189a320a2390c6e68bff1a7a226c4c98b39030226644bc857d0d122d7c1698ef697171a842f880190036005c023898912a600dc7708c01105222dc4e681a90fee0c043ad8b390ed2330c4d14b87a6aa462c84a93552316142c0b3801b0032005c0208ee1004a2e1c808834505360eac1db8f61225618a40858ccf116a38425c3cf3b0a1626244a980370ff234e470893730d562e1a5c2c01b0032005c0208ee105360a5c1d583b7041a3d84625912a917f2da491a42ed8efe1f4c8fc902e82cf18dc92f80190036005c02386450c8244ac0b38887112222fc6f6877317160bb41b1810b1ece264a0b3c1670036006400b88bf10f203f245fc63724be006400d801702ce008c8c587a51cfa1b7e3508d3882cf059c320935482cf006400d80171406))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x37046f282e9046a36ac3f74de588660eac1cb80f7185e168403e833f053a04dc2564dc188660eac4658dc111960eac6f291f11b8e30ba6f2c8cb24ba30ba6e0c36718f20e3c07a82e900fa36ae2d08c2e9b53180c30080949ab320b493c4cff838636aa641c6f9002e0f948224c6f8de247da3a7c8c517d1025e3b783450529025604a80968133355431340978132025c00b42938ed21dbc3f583ab0e9e1d1c14983392269318e52b89db161a2b1458580b3160531863508e42984322649008b0c97fb1e643ab4bef80f200442204bc190121be43e7885b0b1e1eaa5dbc7cf0bc2215a5cfd21f08ce12a25c5c811101e005a5c3c6e10bc619225c2ca431b9a28242d281fd157631446c18571138e204c715903f155e14c45548d35260215c40ae86b10ced2dce28e8e4e969b2ce44738b5f134e1f0c05e880711322d062c28d36949b1be47fc4a0395062a6c5738af521de2c124fbc2d906911326264802100f6167c8ef49d186b22b124d1ce430c3a3d9a4c9c215001243c41bc817d1d09264646d8f1d131312c430949538762014c3c082351682449c9da8c8510de0d9c2788da891f300ec01e8e228f3f22dc18088ba8f1b1dac3b988dc8e870edc5fe46bf8bd61afa31dc42b17e21a6c21688ac8c53341c637853e89f71bcc3e984cf91521c8c2ce8c62841f2094240416f918603b41fa81f481db22b434d88fa808f18ec267404387223bac3cf40239186008a01bce271399008e01180cf006d008e21488ab115a16840118363003a010c47d807d204e032c8fd404380ee064c88b4037885222ac45685a100460d8c88382df00fa418c0c981fb222d008e1b18429115622b45e28bf10fd206249b1822f0e31006e74a84cd0eb9005e107918b0032006c00b80471312254c01b878d2322008c238845518be336c45d89d10fee3d8434f874324be1a844c892ff20124f9c236886d02dd008e97f84fb0f1a4644107918b0036006400b898912a600dc37c8043117222dc34f81ad01da461c230880900464334314925f1906293459c8a0314d21fce2878b5e8c531e348c884fb0032005c00d820f23161be407691871012008c02188b908c222dc0d6898912a600dc3548b391406433453490e316bd03b602188b70d3e22e422489932312083c8c5801b0032005c436886f10fa497c88e87f31321010e107918b0df2010c7a984fb0f1a464400c801b002e011c4c48953006e3b843fb93e7221e497c886835112be268c47c8f97202e086c4ab837d16be32ec4798f4d1672242c83b85b319ba18a407648f989f61fdc107918b0df2006400d8017008e4f9c0b38f511dc2443c1a8925f11f2482450149a382ce3d441a8895f24be443400d8019002e26244a98037116a16d46628b39021a18744348f2111f113ee4c99189041e462c00c801b002e3d8427d88b911761fdc34f874324be20a44c892ff13ee21ac43692c9263601dc3d682e916e513ee8c489931ec2107400d91cf041e462c00c8017089213ec3fb88b70d3e268c436887d07d6497c88e899126364bfa4d1c78d232213ec3fb88b7002e3d8400c801b0892118c23091891326473c1e4820f2316010c7a9898912a600dc97f88091692008c7da89a31886293459c894d169a105c5af87bf11352d3600d8019002e05b40b485fb14064f8492f4a4d8036006400b86a90d4a3bc492f49a38f1a464427d87f700863d4c107918b0032006c00b899325fe20240118fb5079226244a989a320a234f444d882b0302161485244fb802e083c8c584fb13ef40248c344fb841e462c00c801b002e3d842249189132610748e7886b10da21f45a483eb24be27dc27d815d218127de00d8017239e3d8402182af13ee39f40b489cd00f2042c922912a93ef0abc964815d0cd61eac81f8eeb16e5264e00d8019002e264c22d89d18036005c00c89930f1a4644107918b1312254c01b88b9181622ec3fb869f0e86497c355835912be360c90a85311405211e1be837902fa0b5c84c478da5fe43dc107918b0032006c00b80471dc211c422a92ff0df2211c3c687d318be1fdc88793e70f5a11b492f886f105226446e08a4d255a4452423cc5f0032006c00b8a03108e4d54107918b25fe1be4770845500863d4c2388047131200dc3fb875b221e4f9c236876d24be21bc0118829218a1ffc4c88a4d28a64ab4355899322f633a48584847802e006400d8a030a661394630816700861c0c97f820f23161be400b8ee10032006c22a8471008e1d6c88793e708da1e5492f886f0f9a20a467c87ad0f56264433c856b108e4ab4972420f80863d4c10791890032006c00b898912a600dc126845524260e9c837886506ba31544c388b90e7a18840d5880524be2ce45c388da841f4bfc00c801b002e083c34589f6841f010c7a9801b0032005c1078f891325083e4e880190036005c50180431ea626244a98037041e22e445d8c0b100a09345bc83a7117e21941ae835b225e1e2c0d584b1206a239c307898b122319f4356420f969a22dc40280190036005c501898912a6083c682839b1bc9083e0218f53169a30ac45b88050036006400b8989006e118c59c824d25fe34e480887f713a2258c4888a0308e2254c92f8b850e7a43a45c588671e3a17b41d285110222012c92b8277041e0cc25c5c0431ea6006400d80171406093439e8953006e) (ReplayFast.packedGroup 6 0x466c8088b7714f229ec53b93ed14f9418e54e8ac71f122c42829cb0f153a2acc542895115ed414655985eb155d40465018ab09feb027404d881e97bf1bec1f246d395b2113c56342e38c8a0b8c3e688c10da645149178bdf115936be06c809497bf0fd48cd8ab9151632ac57e46d385c61f943e68289192516665ef8a88899f2c1c3508b10892b3fd458742e3918222a445581950d3201f417186d310c10a2646087770fba4044267886b112622a4455819505c6125403e859d0b3236bc144947a899f1f743bb88c1099d41165558ab315523fdc55850118fba1ddc46088610da622a2183c315060e2162807c1df23552ff63bc94628b4316848a68bfc9ff3371c21a91b883df1bb443481ef0e793fde3508eb494ab29543ab4f6987623da27f7d38d1c82170c88d4fb98fee2d927d1d125229a45027c9d14101da45348924f8f90f241b402b88d11ec31bc41d98235073a0a741728f609ec7397c2ff4f61846a41d27afc52521353bbe01086f71ddd3d4e279807c940f10cc61187e51096281c6c54d5f8de2357a7a8c34710b53d361b2836701293bf61b380f507293bc607a80948a8b1fa487c44998a8a4aaa1dfc6f11d4a21e444983bf0c8e36f424c852326193b869d0906e9d9321ac43794389d57130c6de4e9b90f617fc4fd4e958de61f2c74d45558efe4ed4394855500ad3a460c58e89894e12b4184834886d70dac04a4e8580421bf474a4e7da236170c3d640ef826204cc05b80ee96c7171c3ae8e95261a2d8a730c80b101a005a72cd1d31f1d394e824837d21e20e041ab840b209939462ff8ba69c9f1b9437482548fe7470463287f29c7320a45854e2990f23a22710cb4315b1137646d84dd16bd38461b183f09bcb21c46d5c7ad0b861eca6bfc8131c41011e6bf83631b56011c37c8b990bfe0adc2364dab90f60d8c04f82b507d60c5c6d583951b823e4c43b823b070e1bfc03d8e61019e15d26e0c8710bfa17ec6d9c7ad0f6a16542ba4dab86c62dac7b840479afe21ec1b1846d1dd60adc1ca85ff10ee1bfc04a80cb07da394c00b804719fd35fe1b18c57083a0ebc02145ff8bfe17f404a4c83881a2dfa63cd14121d603b2637cd77161d318e5788af315d614d4576446d87e20fac0dd846c98530da46b892ca98431f345894bfd87da4cec0c4807c97bf1e9457d8cb70cf234bc95041af9b4606bc04a49a98bd643543078cd501ca037c8724997817a226c44e8d150f8a48aa3aac60117bd13a615b90a683fb1bcc0fe87cb09d20a9c3d587ad002e4a949ef8603035e064c89b445d900a117445c472791a61c9a3a9c6eb1d551d1e00b825d2452205418c46318dfa097472d8758870f0ba411d430f82422522163c76918dd0a6643a9122852749ec2938017083a119c0af8c0683731be42ca91d717f9063e4688be88277011491f8595083a45341fa864302d6063c81f87b7037250a409d4283a262278a09dc7b702760a0c6148b21253a38e463142838f6e04ec06d8c2915e62c8477b820d27b106e620e923f0afa0fd4321836f04ce06e4014813b113629cc51b8b2f15e62c8458c929d15a232a477b85eb27d2219437386e927d60b1c16683cd07a620b441a814702920c042e78b3c83730fd432181b9027617ac13ec89b163106e644d8c628277226c5804045875606e40798045012a0d949184045808a06e406d864302d6063c81f946f0df21edc29284cd099604ec1748387260e0a0c3da827d1f1e4ea415a89a884fb08344cb8cd7052609f40d9429399ae265c13e8c8285071be43a98876827701140dc83ab05061d1c3aa813b05310a0e1d588a1008a06e437c82830eb20e3c265852300421be40b583ab06c61ed45118e51061e0a4c19c8d7e85070114265802104b6414c1b18e5084fb184c86a8c78808b06e4079864302d6063c81f946f0df20eac141881304fa22843b08259008a15bc8d3838e850706e407980db0c8605ac0c7903f28de1be41d587b70c6209f445087570ec2096c12c80450506005c21d844908ce18e466b8c631842320e5298a1913ae2bfc57b80b31585308666b8c630c26308433e8c799b662c3a631d29f16012286437838e84fb0ba4113827d0fea0254436859509a518c60dc80f30c8605ac0c7903f28de1be41d587f70f32205400b863110da21bc269838f044e0252318c6f9075618c41c78875234e4c0a318c1d30df20eac6c3828d22a50a2e23383ea84f7204c40a80168373077c1d5816b031e45442ca8397207e47c498384890df2228419c828d04f60a2c3ac875d0b8e05043fb879b0a02005c08091830c6206fc0dc83ef11724f140618f5b18c509f63ab827d0ec122861d584a3240a22841c8430fa3b20c3c5f7c467002d265e5798b211dee2c02450c4490df20d8c8ec8d790f69076658c86a11619063e03c8077086203dc5ad87f482d70eac2198dc118f2063c4cb87d916961f6c0ec8bef01ee49141cb920506c60d9c04a8dab1142065c64184a3241e06ec237816b0ae60a12641c339051a0a2c64181b9028136ae25684a706720a3414590851905063e21983ab068a23246118981031e434a4cbc8cb1b550a0e12d8283132e005a6d5cdc108660eac6d587691ba237941b18c2f0b42454403e833f095a129409b81d325c230540b04de59b561da41d58433246e0e3a63cc8730df61bf48d08c789b57)) (q (ReplayFast.packedGroup 6 0x4c9c8cd889b07ea065c1d0813d1aad062606c801d0fa61f2c3eb92b500e640fc0b687b70de6505c0c481950f6a445478c8207035e02742d286b10ce60ae46d287611d0e14049939357057a4c947ad80c318ce226c2878faf035631445c288dd08262d820d7c0210032501c6fe419581b2204c937801883130acc14240f58312006206cc7d7256a01cc81f86f301b202543008da30ae64b5434f86af275219d48e68815030e060c07a843b0e361d6a07ac0730fae1bcc2b982850fa61f2c3ea850101ea1edc0d7823d10de4f8c9228194835f1edc38e839727c60eb40cad1e51f5e2f3c58040f5898601cc3eb86f30ae60a148ec836d01ea1d2c66640f5860a3a947218e451b1a4c5a06cc7d7256a180c95c903f02b619c433a87990fa61f2c03987d50f6e1bcc0d791330e3a1abc34f815b0c06152c1b380f51dfa03641fa81948a974c9c9ab854b0bd2226c5bb83f51c96076c70641af82b64ad430186710d66005c357869f035e21bc2ab80f501b2047c9228e44832b1abc34f889b0329155e2ab875b04b63a949ab932509aa17a46828101080203622abc5010aad17165868faf1601155e2a58faf0a9f4f1445d454b9c862b120d7c0170c0621dc4a488cf06ce14049ab8faf2649034e3eb92b5207e1bcc069801f0c06056c33892b90d5e1acc3d288790eca19042a840d38fae4ad437980d3012a368c2b992d50f4a21e43b2823d0509034e06987d7256a01cc81f86f302ae1e9443c8765223e21dc33681af102648f42e340d38fae4ad437980d310da17ec3d287650a9619cc3cc86410da1152e35986b10cce06be0b38189a4520a12069c7d7256a19d433892b923a61e6435780170f4a008412e912080e701cc35986b1207e05743eb92b5002e062434f80d2832b2c340808d05160106260c492fb0ce906265e5926b1a69034e2b987a106d622141f94073a07e05740c48bcb09d2065433985710f3219c443687d30f96034c3ea921f11aa0fd4224875500e61edc379883f0bca152c2a7855718e21d5c44d8e06831340fc0ae875506d61f5c0d78189012a45340c986031c2d01ce81f815d0fae1f548b1883709d21e8403986770eaa180c04a40738fae20dc3cd903f02ba1f548b184e906c63dc4250801726022fcc03993710b8a310c616885126c63f6c1d7871d20f520de379942d284d01ce37980730faa3b0c7854189835e4c042b886770312059403e85610129205e2f48c0086d70da41b54783802e204c63b477d8d162ca238fc8631132181c38646c3a4e64a1a331c30924a9191e40e91f319b2043c43188651f8212dc4af8d648c6309344ad45b9813611b22cdc10113990efe43c83bd0eca1bc43238c59077e3a745b1407190f201c221ec43109450f965c5875a86071154555427f8c8a09fc06780f906062a2c5968afd23362ae4073925087272344478430391a223c43d2427f84fe0ecc3d288790ee633cc0a886c90c821b5431b805707124a4404a866f0ace0f9213fc3b30f4a21e43b98cf3019e03e430183670d921b5446883930ce10826439812186ca1e0a07cc6910c8a230c07c81210c060c0c235412181f2180c06788c5115a0fd45ec8b8f0cea050c9cd40f985121e9443c80cf0cc6402407c86c3223223144788dd1115a30bca14947310ee180404a81210ee221dc3008df10efa09fc3588e5b0b71048614487a510f2402433180cf01f21b0c88c8dd1285221dc3008095118a22b45ec859b11e230bca3986310242503400b4121813a04846b340f98f4a40243318879019e03e43b2820917e250a45a988b10e4a21dc8198dc284131e9407c8765201221e40678209024210f2104c7a50cc603e410480210f4a1d9443c9417102d08263b2900910f2389433a818711863cc207cc289019e03e446189e081f30a2407c80791ba2353a07cc6630f4a21e4067942901f20254300871e81f3198c067942901f20824456888f0721082607c87a50cc6033ca1492cb244a01f443c86fd1be2008441b877104121a7c35886b30a524f9c96090b6906f1e94067942910f21bf46f88021286a166c45188790c820824a0686b10aa1198ea1a82890f4a21e42ca83e50eca1fbc17589f287cb0f9441b866323b92e362928df887cb170c40d936d01362e341f250a78c6e2c0a84dc8c30c7542661898262936b2aac79a8c5e8c5b17fc31689b4a11f1dfc5df507594722b8a835c7c120d5418e53c88dd14f5399653f8ca9150d2efe37b9282918309645df478386ce49ec52a42e395864e849e28e6285131e0c171876b0512399446091470d16466c84c4ca3994629da503c6a11c9123061718e650f0a0a244608a069ff34c4458d4ee18dae3fe2732cc9b211e0b8c3b58785051241d47708637228e1a847324ee1953a2c4456c8ab306a209348374783a11e335c31f87830bd60b8c847876b0f0a0a24829802320c51e0e171876b211e439414490c10f0a23047708ad50f061b04503c3af0866281c4554ee190ce3b823c1c2e30f0a1dac84790e527421e0c86990a719ae18fc92b909aa1cb2c442f58afaa1a72ba42f58ae4a1832c3c2f58af8a14f2a742f58a98a1372a042f58a848cd3218c2f88ae9153a19a458850999b4e21a284ad147155141d631b908f0c8a41d2732cb05158a2ac456b8e651535423e171876b0f4941d617187830f0a0a2466b91472722) (ReplayFast.packedGroup 6 0x2834309817f009608146708edb0ba243d25f9c0df0c252f3e5e786410c8a2fcc55f88d1155229ec073810b15822e14478925915252fce32291b2979f18dc5624b8595961e945638b8515852efe3458acc970b18dc56286410d7e2b025bfc66128411cd6432873507492d8610a883f20292d4e5dd8e6a946f16d417b8d82836f1ef410c8ef6811317ac32b86550f4e052c044855c80830d142f1878716ba21843e687dd0fca308c649872703ba17240db84a9062e0102514cc250fba2f6476c88b313fb08cc6e349f38d0e2786072861092b7036c6d748c58d0a349467c488f817a5122444c7bd0812087480e488588b2372a428c80108ae22e2037c06f21a921361ab80e106f920fe431886719b91376790870f0e1a085426e483783ae1b823c1cee513f9001600291ea8573186415c474b8042423a38ec021177d0e262fd838886170c2c426411b8bfa046a0b4cd9706d5056664b80f8812b056404a415382a602520afc15f012903c6078809481e703cc04a416582ca0252066c0cd0129035e06b80948197032c04a40b5816a025200fc01f02d1047600f811c803b00740b446d1954e495c579466395022a1486b8a8e8c0749b456c4547a07e37921b3c7d3164e006458c8b010f962cbc3db83670a5e4eac41543678fa61f2c593836715c6006481f816d0f6e151a2f2c737074d151e5978b1914e628dc4fa93ab0a5a3fec301882c887b17ac7d643678fa61f2c1b38b270a5a1f2c3e993ab003240fc0ee8b01165e2c645398a3713ea05b43db84490c722a3c69c86a70d4a20ac416831b22b62ce42978b5f064e0b341678aa7087a2dfc55e443d875610f2297c5eb0cf6160c30743678fa62c9c3e98b0d0f962cbc00c86df1631036600c903f0fa61f2c3db80d90a5e18dc1b38b2716322c349d5911c86cf191494685e511a2151c1b3866320c22b5a2f2c5e50da224f458146d18892198c1dc81dd1bd2129a2f2c5e50da22a0c38dc82915091b4649e8ccf16051af6a408b008cc71c543508e211565182e55988dd158d060e0c6818309d1180e22c898e8c03191454645c781b643522a5cbd7162114be2a587d300321f2c3db852f0b8e2c4449e8afa8bcb3cd445c45c791721fe431b81ae8a97179432286410892152c06c8019207e1f4c3e588d10c6e07742e387d70faa1f2c379921f1c1e12a475283490c160c1499687b48bcb19042a580190fae40fc3ea87d30f96112446885e503ba224474445e591a238d40c685e5112212aa2f2c349013e026c2f290650c6e1af22e3d3c5273e50c4831932515522b1c2abc67d196d152e3e987b70f96006406c85470a9614bc2aa88b91e6a1fe41598cac8aab3bd445c454ba6fa499c22a893d15a9151e4f78a3114d62cbc55d91f519b62b8218cc2b506310db66588ae885734ff43128cb1021629fa112cadd15ae29f481b8ad281b3089437980d90faa458c00c87d30f961edc15c8e9b06da499c38a843b8d42115456b436d835e2f5c1b3cb2715f64a8444c42b986c61bcc15b822f1c1e4bd423642258de603641b194390faa458c81f87cb075e315c70d822481b31f4c00c87cb0f6e1bcc06c83670c6e3e1c32282b886cf0ecc11a86450aa903663ea923f075e03643eb903f0f96063c3bf871d072e062c4688e888573458444c867d25422c5454e8ad90ff233f2159d2a115f503664378019207e1f543e987cb0f6e22248af886f1c363b2406c923f044b2344103c4ad0cc6129a06cd2c11f0e036443d81ae81b303645658bc315b906be71c8b1481b31fe491d40d38b761e0a039d2b51cb1006606980190fa61f2c039864b207e05b43db80d9007a081c0d78225161a276c52b8b07158a1fe445b87a30a1e3f7474588b8835f2b0c58089d714a606bc57d42258f6e1f2c3e9903f02da01cc00c80d301b200f41038bf90bd200f4600822515962c9c5318fed0a1e3f747568e8b1b9508962f48c01007a1fe45eb8d391ffa438c41581ad05fa360c4b78d6b0ba5081e4f7820681b3034c00c87d30f9601cc81f816d0f6e03644f78a31040f29ac5978aff164a2b3c44d8899080a1a1465d845d1616205c0e8ce8b1b96360a069c7d7256a40fc2fd94170d5e034c338857302b7056c04a40d98032036457d80190fa62c9c0398acb207e05b42878fdd13ce298c5148b470ffe3a2c73140d98fa601cc325903f02da1edc06c8ac31602275c52981af8ff220ac44c8fdd255103663db87cb0fa640fc0b6807301b106568938ef10721036675f89cb148e2b443fc88b71ab2456c44d850f0e7e351445c40d381a6006401280730f961bcc31c863501b1062611493c881b300845d18eef177e083483193572336348411240198fa61f2c039864b207e05b43db86f301b206242b887a10f32065400c82ef04ba06bc30c85fb0c6a21f48878e31119e1d6428093270e3a18e4105834f26ae0af4287909120c607447b38a931582484455441d1a7ea00ec08181d1148e2a4c5608aa90096348429f84d70a0d074672188dd0f46290c48241af803209740108dfd10de082c11782290e3a4d5c3ad93250bd2140429486270216190c9b088dd14f106560c487990ae2036401080d30fae4ad4039903f0faa1f4c3e587b70de6055c0e886b323a621b443a85fb1bfa090c12c81f9249206545d18c850a8e1d5a0cac7670bca1b8446a8649248a))) (q (q (ReplayFast.packedGroup 6 0x27ac2318996908b1a0c59d4787810a2c8a32ccd5b068a234c44080850f6e218401287871acd15266ad834511a6152425489af07ea2ae42fb8d490dc117de2378a8b07ea0d4465589eb1b96356c2f0921f159a116c739889d1a660dec16a817f1f9515262248d5b08de2a2c4698881010a369c4f587b7117622e460587f7163a45bc0128a2d14ce2c8c58986a719c217dc1fa8981157111be57e846f0d3e152458984bf8bd619f46e588b711761e7c7f48655034a16bc25f8d588a931a7c6ad88d3110202143db80250d661ac400b833d1a4e2162237c1df1ab6234c44080850f6e190c23780250a9201ec1a1881f10b233dc3fb939c8a9311bc04289eb1ab64ad437085e10c7201f45848f5b163a05b42f4881701463532237caef1b1a2c4a177d0ef154502c631b8b08810b02c456f834b1482021209cc32f08fd0216058834b1b96302c042807f01023562042c0b106962b7c6608dcb1ab620840588adf13d62d7c4b889c5123e32ec622891518aa0d2c60588b90272021c0428f0105fe0bdc433835906ba0d6c1d3847b08fe23640a58897039a04a40858b090d5a18d432d8aef0966150a09cc0b115be31541a58c0b0e5e27ac6e58d5b10423564442803503564244584847f074e0d741ad81390c6a2bba09cc03d19762d7c49788d912e209544e2826d0a8212c42a140b1816204e417781d71ab6234c3fb81991b961edc5a388b711722b3434f846108021b8443086790686227495a8afd16264354352817d1ab110060eb88d3108a17845cf42ef8272066404d80b10e5e356c41087b711a645bc42b88591546178c2f0834300fa28b45338401242a112422d8acd243e055470e41398162356c3db89c88163356c3db82ef1b2e02c409c869f08de2e2c665801688df2c743e289eb14ce04e46ad876d0ede2a8c5778d97080211bc3978dcb104206646fa845b159a269455c8549082a35648098be30cb126960b18b488273356c3b78aa30eda0bbc45d8463116e10043978821145a299c09c80170b4a269209ccd971ab61dbc1778e43159a22dc3fb846f013a058c5a4854907ea0fb48bc887310de0dac3b084cb25aa04e232cd1cb15f912fe02d8683113a05cc32c8657097e16bc2ae8a2d1e451006780846106b222e42008acc9b2f356c3b68d679b2e2bba665c5dd199616fc6b3446f9ab61dbc551876d05de11bc2338b8b002e112445d8de511721cbc4108a67080237d26f2cd5b0f6e37343538b091626149c6654401963a2bbc780824905ea0bdc433835104ee08343858ab90096107454583ad072e100457e446f8892356c3b78aa305de1cbc4108acd145a299c2378e6304924852237c19908dd0bbe6ad872f1b9620841778de5089211946058acd06b242446ac805b1be937966ad833d0f6e37946498ab911a64e8c2f0923f1bed37d651692149bcb37945848d5b067a0bbc6e587b711a64e8c2f08df51ab205b4652807d157210bc6fbc6dd095137d66ad87b727461784469876f067a026c04f876d15de2a8c6058df508b61a7c352862f162615dc2fd8acd19ee1b6c3374de59ab61dbc19e82ef0eda2bbc5518dcb0f6e37349d185e11bca35643548df59ab6234c19e8e43116e3db45458acd03be33da6f2cd5b11a605b4652807d157210bc6a284a9075a071c545810b1eb9372e3e18b1c9b4b1ad435b80169b472e2c60a875a9b2f2c4c57e8d8d8cfa17ac30784e51639207e42c8dff103d35ae1d6923f01ee421425349c991a62e2c4e48b8b002e0cf442c4097844e025a599c87d10e22ccc2ff4d59963a1f14a424ccb91a6177466586b11fce158c6ac4d6791a643cc7f38d5980fa4ad43934d57963a35363e28a67111e2c8a051c6ab01453516469923f094e12940ee8d25868601f2686ccbb14a20874389424f9856200c1274ce19ff6265a475c0690b1a161426e8ed511d5336627288630e2232a410d821d042a3aec4748cbb0b1a161c30b854301ce0132666c4131bee226a658c035039d324e1a8909098f3200c5e94bf38ede47125e7c6a708b222ea3a1c1df11a61d0a5dfc70920fd2e4e4618c78970b324c5678b85179e1dcc5498bf3157e0cac9608acd17262b444618d0d01d92e4e6498acf170a2f3c561877115821d9456484e5177e2e4a5f9cbcf17e62b0c5c2877115821d9456484e519262b3c43185eb1a9a2b1c0ac8ad097e72b0c5c28bcf0ee22b043b28ac9177e2dea5e7cb8510f22fcc5e78cb117d12f3e5e78ac2996323445f9c63715862b146498cb115a22b3c9608bf29963191453d8ac311862b34076816f1f462aa264bc8c31125324e3228ac3177e2e1453d81510c6e2aa465b8ac498e3114c0e4847e977f2b0c3208bbe97e72afc4e58a47141a2214428904718ed2efe6388bf3177e2b425f9cac118e223445c28bcf075e01c456484e50c8a29ec0a8863725ae2b1456789cb148e28348ca8bff159a324c0858bf3192e1be41a78b98992f1c3479090b921a1324e5648299041a1c4a638c637170a2f3c33c887918e20ecc3b9906d0c8a1b24461805715a24a4433e8ac704fe36a437c8da31e9a2e62638cac1157e2e145e78151159e21e4549832b18e21d94378864514f6012c1028277041a090c5d18df50e5131de3f98b388c53012c37886291d420812638cabf15922a4c5e78ac525ae13945c2864514f62fcc0a88acf148e) (ReplayFast.packedGroup 6 0xd54826860e99972394479891b11be12cc7004c7782f205f409949c59442499c4ef8a5b18ed0f9e56b89c507cd10ee45b843b1171331e24a8a871a062c12638c495099e1a848cc8b18973344745844b898c022bfc58a855716152e063508b08887710ec93341afa3ea06ba5b1c6f319ca1f4c50f87231cfa1eca59ec5ff10ed170e3798ce50fa61984391911b09ea13c404f91150b852cee3d28da917312cae1b58876937b26f47a64a2d9a8e2e1250dc1d7207127660eb8b9e837706ec00e45c38f5a1ecc2e18574938b1a8456c483987d620e423683130eb126a64688bec821304240828b3c8c0b027c98644839c2a13aa13fcae715ea07565bd8b04831f2ca432281d5165a4cc42418afd1352063c55186410c6e3e3c58e827f0c09063e241933110f226a40c78adf15162bf40ea8b2d14ce27ac51687ff10020d2c19587f318e22ce24d4cafd151607545968ab901ce26a433e8b13019e40345c249a995162ae457e8637196e2c223a7c459039249da0eac0f91626075456f863720be2c220eac0f916264cc443c848303aa1d3c1dd8ab915162bf405886a1196e392433c8d2e890726a424180f9162617c405849a995fa26a43228a8b26621d9458e877115de1dcc551848321de2ae40118359170926a657e93310eca2c743b88773090603e43228b29145a27ac5338b1315462bbc54584e510d206dc30986e70dd2037c46f860f01ca19ec4794483a6621d942418b1d13522ca459688010ffe2bf40678b8515de299c4f58a2d016207465aa86850d0e14c47ee81d089074cc43b289a9165a2c74589863715fa19f424149a98ee24cc24cfc8c30c451d763b28e8e8b0720243d644b189be1c42152c1631701088e2098fd52035080e4158835059a0bdc5ac41fd8a3e1bc443e87670eba29541018b88824b2a441118ab7024a2af4181899f1e6a2de48a3919a824b2a441118ab7049a29e45558a43138e282450d8aa9024a2acc181899f136a261c18e8ab914820c941d387f718aa041c34f8b4d03fa2ad2092c4b1020e040c555824d1486271c504830314820e84432835b0e7a347c2d98aaf064a19f486a8f25024a0a92258c24d06060e9a111ca7915562a442588223157a35cc558830324260c9452189c7141218d455684bf155d14fe1218d7e844712c41118ab1060620a2111caab134a14fc55d8a9110fa12c453c8a4314120c0c4cf92130fee2ae440087ff0df22f3c046892d0c6a2ab4025820524d2341c11182430e061e543ac453f8962267c555830310421cbc5218a09179e14fc17f92148a7f45ec84a44b1934a2a44559853f14f2042c4cf87f715560c0c52189c714123bec90983a710ca219c1ae824305fe30046e686271672360c28088db0eb612c42818aad198e1d9c55d8ab506561c3464e8a508a7f2ac443e8a9115562acc4cf830314f22ae437c8df10a7e18d4556453f869e1fdc52189c71412012c837895f217249a4121910f0a0214942a0853f06d616ac2c18aa916720fec8ed49a5934a29e4555810b060620a455980cf19ce2e124d2c6371561267e18188b8819b033443b492f9e9a21da3fec68311e5187e3fe861e8f0f1a7c75a46598cfa2fd22a8cb630abe027c04d825d0aa237b42618ea48abf3a7c5b144ab83ae129c255842f069112fe33e89a882c32a140738af6810b2aec55a87b9148628244e386350c722abc5568a79195214c483380df20ed00960128b2b0abe12fa037c67d00dd00960b08adf11021e1c0428da7125e00941278b13179e3a0c32c492f8abe2bbc6ad85e302c22b7c3c380851b4e1edc497824f0cb2116401a88b908fe1fdc4ec492f82c22b7c6328afc827300d409c455f925e058456f855f08b200d458e8afd08fa139444b860e8abf1e1c0b08adf063a02146d38c792826157c30c8dcb1ab2016c208889d0d06241409f455f925e02140b08adf0f0e369c4f58dcb1612142c78388691e76267c0f78dbb163a22146b18e3d167203044b488db0abe1364260499788b25252497c16115be021443387871b4e372c1a58c7921223c045208cc1290917de73f8ab88a930d2c414416182c22cac57e83990f0e18dc9c145178c82090225fc64115dd0e660b08b2b010a1e9458986a101610c1e1cc886882c31edc6ad808511a60c1c2f181610d3e220445b87f710ae009458984bf15f90c1e6ad8aef060e0d140b0869f15de22ec22488b70fee0c1c6ad88d30f6e4ba42f086cf1d6612a42fb8ab888df234c1a2851682c3356c0b0830715de178c0428da70f0e093c2378a8b11a622043db8afd0a9219644cb88b7097e24ba4cbc8810f6e06b435388b9125f2c4c3fb802510ad19660428da70f0e504c4f58d568a932bf44f985e927dd0c1e0428787154611bc54588810a66012c3c8830706364f72183c0851b4e1e1c6ad88d30f6e505442c41619ab6234c3db83450a92075c0ee83070a2e058457745178bc646ea0b0c4491ab60d1423788d311021e1c0428da713d61edc2998057282622e445d87f7163a299c8b792e9004a17842ee8b1300fa005c60a86a708ca058428b8ce0860f15240eb8d5b08de234c3c380851b4e27ac32c85e10bc617747598057002e2ae4a09824f14ce2c74183841519263532183c0851b4e1e1c1279413110227ac6ad8307004a2c4c4cb892f13d10c1e1a287b7060e452c14b492f8f0e)) (q (ReplayFast.packedGroup 6 0x170c13b82430eb6140437c80a50156150471e8a4f14b6147428d88a700e6082a453c6f926524b8c1ca864d0ad62f041fa918f1135082e05280a701b603cc0998a3a80e7082c15680728cbf01d437c80a9014a170c73687588b8702a405587f7101220cc5354583815202ac6ad43d989aa3d121a3c87917d105a608a8a730152020c040807f00be016c055805d068e29ac0b48d5b290505a61a38a6b02d201d437c80a901563764392434782d20d1c76b8a5e841f1f2c2c14169841a3c4208ac20f14be1be403a87d302d2151408a8dc71869045667281150fa61c8c33085c32659045632f811482d3099c03a820f14be1be43e9872319ca290c5b18a1f1c561eb43d98809102a164440c8017148e1a44359816907b24ab2107c20f14de2e4c1a3c70327e5083e1a38a6b0e06099c05480ab114e20d47fe8cbf0f6e083c45548a7914e232c52548a791020d1c535870300ea1be413380a9014a02ac2388f1b07ea20d47fe8cbf1e2209dc3db87f7041a090c3d587ad11621d643ad859310da21bc45084cb23ae16fc1ca83c7114e03ca1a3c07504ce0d1c4648c85949630c605480a70b1f115423f43478df220243e687ad0f56216442b8ced060a163c1a38bd9121128d651a8a4e94430b746e34075815202947368074905f1fdc7fe407580ea29bc3b8876b14d6017402f807f0102020c02d8a21290620bc7884bb1918603b251aca351e8920be52786f9015202940558f450a821c2c2808f370fee20ba03ac05d00be01fc040808300b62884a4188811762099c05480a5197e09dc7888243041a01d46428a6b0f2a321c1ca83f51861321e37c83631e9a291c28d8c6a990b1be405280ab10121db47c08760986302a40558f1b149610cc6ad8a7280eb3c445108267197e017402f807f0102020c02d9483190a3d3406d8a5318621edc38586170c2619e42f5807514b5321606d8f111442017402f807f0102020c02d948317621be45298c310e16352c3094c31815202ac8338a4f0eda20d45354bb180ba017c03f80810106016c510948304ce02a4055886f1762293c3b68a6b1ffa20d465f8f110f6e1ee4385820d14e6083c1ca88b10cf2036c30b8a52841f029c1fa8433041e292a5d8c05d00be01fc040808300b62ebea4180a50156150c51ac4e514a528863b38a4f0ec629ac37c80a9014a02ac7888543041a13546ec872a943b22e445b81ad146a287459c8a5b223a295a50eca21223a287251ac6a90d4a2c0a49dd15b0659229e774807380e648a2288c6f321f1091e7e68247183a16cc28847fd8df23cb236dc1d70db6398497447a9875a403a108c57104221c1400b4651855e0fc228bc12f033a04ca108c6ff0e02059443987a90ad6487c1f8400580562eb44cd8cbb04223aec0708869000a141a003c403113a1ff46188353029a2ebc0158403113a42a42c682bd10d20b545d6893f06f618247aa85170ca2001c7ab47fd975e42a416a8403113a163401580c5029a28d46188efe8a2f2ebc85482d5080622742c6802b029a145c3fe42f98282190c02c40c58806229c06284031042433444e90a90b1a0534341802b175a24fc17c8651125a0d4c43488191761031641090a90f724334201889d175e2064062817526a60be40f390831275031601590a90f72100c44e858d219a05341a988e5175a0af448d892d127e21a411082f9018a079c9ff45178806227434190a90b1a05341a9851719090be62018353079e4d4c17c8f4e990b0af44344a3195fe1ee457c489f95f219f458747078dca2c12331c85710b21d643ab85dd0bc60b046bd46018ef645ba28bc6511d6e079c9a942bd85aa49945d84145857a05143d2887906de2344300851715f2190447887650de218dc2a845178c020af41b78703277e2bfc32285170cc5180615e81450f4a227c9df870711a20d4c2018ee70ed6180244fc2bd028a1e9438388d100e219148c68a868e0f100c1a983b907762ebc1bd8663041a039c44f8a86857b0af4201835315aa0dec073864514f9051615e8895028a180c6a341458e0e100c6208645028a0ee45d7820d0cc6321c44fc7650de232143208ba300423aaa331c40306a60dec5d7836f146a3ae436041458e0e3104468840300e2321c9df8e2908062bfc33189ef146219f40a2889e990f435c57c47078e0e310657b8645231a2a12383c707057a0dbc1e48c4115aa2be46438baf15fa359e1068e94990f4d5c4d4887b0c8a4a32620c40321ad1c1e2018c4115f6435c58841458f861f140a6840306a639dc80a86e70e0e05147ab8f3f237931061a986e510d2198e31b8cd6857b0d4c5a1844f195a1edc81e8c41053e0af46438703004a198c2c18afb0f4a1b946b38af68cc7100c1a98cab0cc61e942c1c6f90b05198e20188950c8a198a643c2bd104232b42278c4102ea2d0c2c683531eea05345e38efe857b32b42278c4102ea2d0c2c6903d06a63dd40a6840306f600a45d6892d190e2d1445381e7057a0882300ccab0c010af6227836f0792099c7d082bc9acf19444344d5b8f7220d26acc76f22dd0536529814d1a8d2ec63838fb2829b19f4854808100fe016c201835308b60dec81e8c4101c218240a6886912362ec47de44b5896a3c1234ec07b00ee1a726abce010c293536876801699c32dc410d9017113220fc67090709a931ba48a44ce190ce) (ReplayFast.packedGroup 6 0x1dcc43c8c9700e628fc0078a6f0152029c1dc858f1495003e02e805f00fe0204041805b290a003c121814d0416292c02e805f00fe0204041805b014a520c007824302763ab453087f71b2602ac5358073147e084422494250742395c1a88421148638440c292048423082c52580ab14d60a6c1088a728537108c484421180ba017c03f80810106016c0529483001e090c09d8ead14c21fdc72f82650136082c5258d93015629ac14d83f5243e1f3c3d8821114b6435c529429b80ba017c03f80810106016c0529483001e090c09d8ead14c21fdc3728d9307d625641a787b710d21c7c529420b80ba017c03f80810106016c0529483001e090c09d8ead14c21fdc6c980ab14d636dc78d83c1148e0fd422483eb12b20d8c3e68a43041629ca09dc0ab14d632140078243027605368bd8a46827701cc51f876f068a2f0440486f9001e096c153807d11a6077442f8b9f053502ae02e805f00fe0204041805b014a520c05480ab106a1ee45338a7318621a2c52540a5801e053453582a5014a299c3798ffd0fee364c3d640a5814a01cc51f86f1054a1da48ba8f44814b01cc51f86f1054a0e7452180a5014e294c321813a854b1edc0a68a6b015202ac41a414d94a601cc51f877b001e090c05280a71862292c1a288d3184a45ec5238c2d243e290c843813ba8f228ea099c8710bfe07e4392400f854a295c00786391475003e0a6813b149e003c0398a3f014a029c0558a5316c6297c3d781330a02039c29e928114850a6e2ee8016829b01fc040805d0106016c02f8ead07b2197c5358073147e020c040807f00be016c02e8c311496234c14d844914ce22e43fb916f0f960534a41429b827602940398a3f014e1d0c1a28a3b00ae04cc14d83ab1ab50f6603f808100ba020c02d805f1d5a197c535813b149e01cc51f877b175d006e438801a854b04ec041808100fe017c02d805d054a0ce651a9482854b04ec527800f014a02ac2a08073147e140428587af14c5053651a813b829a29ac4178073147e04ec5318775001e020c040807f00be016c02e8b930eb1053602e808300be020402d807f00e628fc09d8a630eea003c52694848277321405480ab0276170c535413b80e628fc09d8a3b067218d452b413b868a04ea08ac781046a0e3c4398c731e99003e0078a4708b60f640078a4700fe020402e808300b6017c0a68ead022a293c32f8a6b00e628fc5a387f716b9045603f808100ba020c02d805f1d5a116c5a38e630e6e0452020c46f00821f8c5ec414d801e291c0a68a4f10fa295c22d88bb014a02ac4528f66829b003c523845b07b2003c5238073147e1dd45a387f716ba29ac533868b14e6160c52f814d133a290a007c073147e020c040807f00be016c02e800f08920f04525846508ce005c1528a4f093e29ac32f8a630eea14744d7875a893f003c1528a4f08920f04525846508ce005c041808100fe017c02d805d24063ab41e0874514950a9622483c1149611942338017110201cc51f82a514ae21fc4148a5b094a127c53544a5815202ac41a87b71c56299a24fc76f1716234c24f42a58782292c4378073147e0294041808100fe017c02d80ab00ba21f4756865f14d60d142a0850114ce398435a85dd25d2172c15288ef0f42487c816872682770edc8b8400f801e129403f808100ba020c02d805f1d5a0f6409d874580e628fc45c8bd70fee2d7453544a5801e21bc43580a9014e21f452b847f1052292c52d8a67133215ac1528d790f550f661e08a4a8277293c4358073147e02a40528083010201fc02f805b015601741e08a4b190e29cc1ec8a3b0e8629ac09d8583106a3ff45218a5f0a8615043db835109aa1c8c1d087690e6e3ab21ecc86f00e628fc0528083010201fc02f80a700b602ac02e81330672036c52b887d1d5a22e42a0873707420d445218379883a423204ac09500f90ce605280a71b010a9603c8083010201fc02f805b00ba40fc3ec87cf290629cc2c18a6a801f11545258073147e020c040807f00be016c02e8c8714e6003c1fa841d1136290c3db835106f2083415294830f721c2c535846f1e890a964358073147e1c94395878107b1003e22a8a4b10de0fb41f58143094a234c5358cbf00e628fc6438a730b06297c6168a4310de0fb40a1886d1a960edc0ef84a31fd60ce45298ba1001e296c8aa82a500fa005c358897e801f0d442c18a5f10d6020c02f89b700b6017433e92430bd624f43078b710ab612cc00788690f6e299c26a87ab0dda1c8c3a28a62894b11545258c8714e601cc51f84a514d6160c52f8c2d1a960edc7a04d4b948602940538a3b1a9604ca252c073147e029405383450e86129451d83ab0266356e5218d4b81ce294a65fc67914ce0abc95a8a5314b63fa445a8ffc990f21bc4658423085616844564b938df252125b1c0a5015613942a1413b80e628fc5358083010201fc02f805b00ba3ff43fc8a6714c61a2c09d86f914e60e742c19482935f204ca42439991a60d1445c88b7089226bc6a284a503ae0fd4730889b0732229e3bd8c248cbf02a405585c38ff220ca105c40d1e3505a60738c7a80e701fc040805d0106016c02f807327e23ab2039c083010201fc02f805b00ba01cca424115814a02ac2a0407588664bda039c0a9014a01d408a8a7302d2321432f886d10de21f452b8f11041a)))) (q (q (q (ReplayFast.packedGroup 6 0x76433489db16062c2c541867d0ff20e6e7da8b4713c20e6a0fcc87910f607e4443cb071a722c2a0fcc87910f602bc320864519ae0ae2053c86b10de50e41768641015e21ec66b8879110e191402b81f916ea029c15c41f9875e23441a28bdd053a07e4a1282651d660c547094ce18c8221e457d887b015e0f9e66b864507cd0bb632082ec997722942e142ed90f602bc43c82ed160e2c4438dd2b110510bb6322887b05da32ec126871b15ce2b4c53f845521b532ee43d80af152a115465d471b90f602bc66b864507ce1c6c5818ad720c22c2c1448b0d0cfa075443d80af15ae115443c877711721fdc0558b088e3740dc53e905f15090f9e5408af5206e2b92176c64510f602bc17683e708aa02bc670871a97632ec45894ce190f602bc66b905f206e2ba266fc4e517561c3416a8b5099b711544188829156533665408831155d279622a9045199e1c6a176c87b015e21bc4358ad715ce27945829439190a0bb458449e596062bd466b84e519b20a244f28b0c99b32b5c22a8bd71615332e3428cbf8fb2170a65dca9b10522a72638cc71154d32ce5848c9795461b1c5454a77992e29fc54390a114ed325e1a890cb153e1b1c5754c879212189a642c9db161a26cc5584c73a2ba11b2638cb0d15e61b1c5474c4795362a7455086df154919a633480a98d42485c04c40a798e22dd201cc0390151003e01c80a6800b00e40078004857b003c15e4c31801e3bfa5dec039001e33825d7c039001e332a5d6c039001e3362475c039001e23aa5d0c00f255101be01c800f00dd042601c800f0211080e00782029727003c6864b918072003c82041d1801e00e40e8461f8072003c30f44dd801e00e426e4a37801e00e451b488f801e00e444746478072003c3234991807226421fdc00f07f529460078a509327003c4c947f3801e1fca283c00f0072141a5b1c039001e488a5afc00f0072394a5a6c039001e2d3225fc039001e12fa40ec039001e207207ec00f007203f25adc039001e413227ec00f09f92d660079246908f003c4234b51801e4faa2f9c039001e17ca5a7c0391c5d2cfe0078039216114c600785308337003c01c819a9673003c8df4a738072337a537c0391cf529ae0078b5894cf003c7584a63801e502a52fc00f27c926ce00780391365263e01c800f131d297601c90b494b7003c7044a57801e4292198c0390661294e01c800f1965293e01c907c920b003c01c8904949700e40078bbc948f003c01c939286bf003c01c835e9487003c01c9214947f003c01c8b509477003c01c8cda946b00e483b4a298072003c76540b3801e00e40594a25801e47b250cc00f241528560078039236928460079206941b00e4007919e8837003c20d4a098072003c7344a0580723ada500c039225d27de007915893a300e485f49c58072003c87a49b78072003c5a749af807240124ccc00f007240824bfc00f200d2426007903491f3003c80948f580723c72479c0391d75239e01c8f208f07003c01c878291cb00e40078ebc91c300e40078f2491bf00e40078e6e91b700e447048d98072236a46bc03911bd229601c88d890e300e40078b38905f00e40078d648fb3003c01c8d828f6300e400788e68f4300e400788f4811b00e4007808c8e8b003c47246b5801e2eb2035c00f00d5197e00788f28b97003c5af45c3801e32ea2dac00f1d51163e01c88d68b07003c59f40af90f621e4057453d801e00e479d86a10f3e2f3c473896d1f5e1b94350867d0a1a4ef42ae86548a3b107414544a58c862e4224fc00f0072142c323443b958a3ebc56143d99ec627ea069c7750df2034a1e0c3ab022908fe7a683c0817f003c01c8359168e390c22d8f671e0242442da8e6f011a02fc49f823e83ff07fc07986f504750f06079839087730c144fb439b801e227428790a486f325942894339962a19f457f403f801e2fe401f42a58042477a14dc5d31fbd0a567b389cd158d08464e89090832b0f341ea8173034505367058305094500fe861920a807b12b41728e8880773d340ca40398072284401e803b1a1100e601f8a01029a281401e8039007646c447c83a5025e2834504834f01b60de209dc3450ede28a201fc03d0076084450c8f5b0c7a285401f8a25007600f48d88a0d029a2814616813a829b00e401e8275007646c471183a5074e28241a78455041a2834508841d007200ec1ca8c13029908466848a10807f00e401f8f2e826f08d41d583450ef6449c14e829504162d6c08a942500ae04dc623420b87561dec11a8345053a449c91f84310fbe2e9439686f5251213d40798056829b036c0978a00827723e450440ab919a1bcc06c940110ae177488d87aa81530d6c95140a7801e3414086881711761e7c1cd8a5c814b1b947f94083856e0abc0af81550ad201f2040cb1505122c5a03fc6030cfa2c0c44289c480e7115473c8ada80bf10ec067923a80bb1ca42618ba280b71a14735400f801e29bc039805b0f4a296a02dc07f01020174041805b00be01cc75680a714ae003c53786a10c82294c6878a4e80e7003c5378073147e029452181510ee6020c040807f00be016c02e86450c823e3c19c40a5814e295c0078a6f14a6029452d80cf148e116c66780a8814b029c52b80a514e6003c537867d196e02a63228a3a814f003c31b8a6e814b01cc51f800f14de) (ReplayFast.packedGroup 6 0x170c23f9213074e0e8c479826d06ba184409880ea8eff1a1444c858b26ee183a21fcc651606277c62a86ad120a262c4c2831f063a115c4928963064a11fc03581cd0d0a18d444c8ae90b0e3e9a1c6ca3708fd0a5657b808115d213940ef83ad13be2c0c66b92931b9a184c33c800f01b61a7c17c8c5b020217742f08295247e35148f48bee868f03b45894081871a22044ef877f01022c641a38ad90da610fc51d8ab2887f1dfc3c243478efe2c5421f8347161e2bdc4ec8ab30c6e0ebc0a8864119ae2c4457486e528111dfe1c68641170a3fb431b8b03068e2c3c57b8ae9087e0e345c289df17fe07445d88b18887f0e345c28347161e277c21f8b190c6e2bdc3208b0315d21dfc58a8bff1fda07423bfc77f156610fc58c838d18822e1221fc62907ea0e345c2807f153a220456c843f1456020221fc07f153a2b641c686d307ea224c21f49d980fe19045748a9d068e2c3c3228a8521de2bda1c6c38d00fe0d1c32290528ee72934588463fa5d217742f089d9002d0e365898347161e18fc58c807f153a277c0218ad9071a0ed49338af71466011c5818773162a19044428e9915d2103c2088c0b10a2332c5aa4a33868e01fc021926715b22a741fa88939d321e1658a877f8c6e1dce581807f153a0d1c58781510c822c448508ae88d8f109c7dc882c871b0d1c03f8b1306c601d41c68a331c7e18dc6b8438d868e01fc58980430e96109c54e8075071a1914542916905322cac37c86c716211d2e1b18391071e3bac70885b916d6061400e801f01e5010e1b183af083a315c32280428c7f267c58943938ffe21c203fc3930ee601fc57b8347161e01d446186450c8218dc6798a8515d21d2c5814393910201fc04083471622190431b8ae916061fe4637407f8efe2c441c98b19068e2c3c3c28b150f7218fc57b86870d0a277c56c8637160622145ff898f105a200403f47858efe2c441a381510c8a2acc54286370c822c0c120883115b11dfe8538bed15ee2c641a38b0f0a6a2c543228a8500ea23343c28cf30e9741a4559463f95ee2fb41a38b0f0c6e2d5458146298d162c4a1dec5c318a21f621ddc4cb07750d1e1a383bd11a22b6207dc74b01f618fa1dec645068e11c44668b15077a152e933854a877b0ef454e8347119a2c5454280750eca19043148ae88a43214465f43bd88e219043a583bd156608d432280570a4218fe11a877f07663d849d945219d2a2c4a1dec3bd162e2c621dfcce516250ef64618347868e0efc5888521077e2c441de8a85068e2b6403a8b190c7e2c543bb8893162e2acc1d98a9d0d8f18dc58186c717db19045744b1793be26ca31fc34715b20efc8308b10877f0ef4542834715b201d43b280710c6e2c0c3208ae919b605441d98b150c522a721dec347077a0efc58843bd80ea0ef454e834715b211541269129156631643bb90611629148656c888120c202021dfc63f077d0d1e32088810a420d1c5884521962e19145748b1700ea2fb454e8a850a421b1c58145218c6e2c5a1ddc52128850d1e58b807517da1d94038834707762acc5428a9d0c8218dc5748161256649624f6c36313d923ee8a090eb11f5133e43384ce987f28dc2e14c3980d625725bfc01916fd30be1d8927e97cf1be45f34c13969e21c25f3c8130f692f7637d8be6974b33046184a778de61eaa501c2591d090b8603b87e105c22e92457c7d9115d0f3e1ea82c9079d236e74c8a9e90f7456c41648798dea1bdc079486b842e104c699478fa2c63dc2383c1811b5919a601288988aaf08bc60944cf8f16189a1b6c2ad00f90bb646b882e83c30db458841d991b6246a057cc3f15f502663838b0680eb190443c82ed0132283c3458da70512234443d80af19ae21bc0ec86791b8e10d445587b705d20b9403a878f15fa09dc6638e6503c2039c30a427791a20eec0ef90870079076643c82ed0132283c3458da711a221ec0578cd71a5e30bc053d19b10d1026643d80af19ae029c0ec809904ce3384320864518e2133c1a8855704ee19f43348b028aaf2b9c574855714fd133e5588aad206e29e213bc87910f602bc05381d901321904133864519c231c40548277049a335c2678a8314fe29dc2858c970eee1cfc3fb80aa899f099c43d8cb715ce280c690820d1d2a32ca054ccd701522c0c5588a83056719f4657427784ce34e48674099814e0bb404c8b01155e2a640d981f9828a2e1204cc1d910f602bc66b81f916061904574850b0c8a02620fcc64103b2029c43d81f915621afc55641f990f607e4586864500662a0a0fcc1f915e619f465b864514fd07e63508d0f03b3029c057887b10f22c1c57d82b3156e32dc9c340a790f602bc66b88790c8219140ec82b9014d0756126810b21b60e94231846106b60d7464340a783f21904053864519c202bc43d887916062c1c5738a83161a2a6c33e804b049a2c2461c81d483b307e4320864519c202bc43d8cd710f2133c0ec80a904ed19a681b8a8484ef21ec0578879099e191413b41d590f602bc66b8e9503a909de43d80af16060bb41d786690fee21ac584427584ea09dc166833090d721ec0578b030cfa2b9c437886b113222743db83f50f5650149969401160919a633e82ed10de227445c8b4707ea11245c292bd16d62d220fcc2ed0c82029c3228ce106de02bc238887b19ae21e462381f9099e)) (q (ReplayFast.packedGroup 6 0x4b043ce805e80bb02ac3228a8d035e2c5c5854019815602a432080fb01b2017409081af00322ca2090c0a90c821d94777807502410176054864101b21d9405580fb1dde01d402e812182422cf202ec64101b21d9405480ab01f63bbc6de805d041a19140a88ad715ce2a0c1028a9a82a3190405581510102033c00c8b85031e2d1a0a8c641015203643b280ab01f63bbc6de81510d42417206cc6450f4a020433e85eb0152190405580fb06de036454a8a7d139e3bd41cd8ae081b3190405587a501020ae43d280810152190405580fb28be036432c8b8481b3036433342b98bd606bc3c382b9044b418458341518152190477780ab01f601d402f87f7031e354c12f8313061a027c6ed930d170a4b043ae88290f6e4782055c0a900ea05443d28081044a42cc3bb863700be1fdc0558263970204fa120d2c102dd089631b86410152054446680751b6a1e94040893d0f6e098c27c82410dfe089418a809f101a166442c85751a5114f6012893c89f3098c37180a902a21e94040867d075e17ac5134263815205443d280810bd601d44668db50c82225413183af127a1edc86b83f509f214f46c544f980f60d0c6a284f9089235e4974426384c6089605481510c6e1e94040867d0bd601d446686451b6a190444a893d0f6e0c542cc8551170a2fd4112459980f64a2a2a8c3630bd601d46da916308da3bac99f853d81b64a9a131c0a902a21e94040867d0136098c730866884c702a40a887a50102233413183af067a13e442e87b7127913e636e85e1276d098e31b8263062b02a40a886410f4a020444890d707ea0c5424a84f8862b17ac18a94090dca1c6c04c43158bd62bb4569853d15cd098e05481510f4a02044668641048224f43db8d0b10b109060128aef163a36e459141f98f5a46a442e40a98c8a07e446880a9112a090413188f10f4a46b431b808117122dd433e8a2d0dbe1662131c24101520c5446e8b85019e18dc1314315862a17a48288ab1019e02145c243158c822ab455d8ab5138e2dec33e8081019e2e140428fed20222ffc0e84241815207e423883150aa20f24040867d0bd624f486b82d7048239fc4e38ab514f21f0c4f08a568cc730c425fc58b0c1d090618a8081127a435c16b87b7015219f433481f90c82090446886e30cc63fe437286ed13c62bac25f8a868cc701d43b588090c6e198a2a8c0810cfa17ac3208b851a8e2ad45bd8aac862b190405481f90482234403a87a5019e1dac31b92af0df220245268ec519da3c648ce8b9a83f315443228315019e07e218ac0810c6e0c522a8c645134902a631b80a8834b1efc59441458cfa17ac0d240a9828a02042f58641110e154432280a905731a8415c41a5834a2262054c0a90c8a2ac454183511a42359c58440a98c82051404088870aa21e34054488780ea26a432283148f1b051432085510f1902a63208645160e02a4443478d8f1a1914867478d810219f44618cb70c8a1e32461c6df156d1e3654186df15111e1e56b86df15b91546378876500ea15420a2c0cf170a190400c814515710c56325831515562ac466d8a78862b0c547a18a7c862b19f46568cb715ad098e040867d171222643dc8b05196e2a1a130c26104c6426418a8e5e8ccf1bcc74d82b728aa1eb418a82628caf00b401486148b5f00342ae8e008ab72dac27441bb83760fc2235cc3909d50ed655680e714fd00663d286f10031052e05c81710295069616b865702e61edc32a85810ab622ec45b879f034a1fdc2d78a7729090e2648b887085df0ed43a5428981ce01ba0c6cb49083a0d8c5b592bc822b045465384f5247d061e194848e8033033c00c8b7f265a1d720accfed172103e616b8c3080ff45a403b8e9080472ce4320802305de01fc23881590c6e41145c2847111860a2434887a501f233bca1a8dc31696061c0c6838901ea1b84821867281eb36a437c86b10d66199c07a43898f0e11aa0acc8c31f260a240ac407f80460bbc59c864100fd05be4148b0880ff2e1403f80f90102113c41480b080ff2e1431b8c41170a0dbc238864502de2a0c03f87a513c901fe14488dd118601d43c68c5520be1a7c03f8691071211aa620c63708e234b254bcca3152d0bbe0118b390512267c0acc18f18bd008e59c864102b2267c0118ab92136267c62391f90f6e3104577864511860bba620c8c3213619146208c8c85df32a46d38adf151623c41774c47988e2b52620cadb150e461433c8cb682b32ce4620815901021a2c31b8c57940e2c22623c68b15f931064618c411f262b7a620c64515be2aac53e816f15a92fb60af83ec9763139c33d8cf896ab2f3c3cf8870967319145478637161a042c59c89cd01012ce65478637161a2c5e08580cf1ece2e12519c47f193a2214515c1cd0f42248a4ecc5d300d625d23aacec31b650806186820086cb1bd42628722826b0d9409a41b19e9a32043aa81b1094d26164528926924b03840748cba91271d4c59c48819fde498a0b5c43302d622c2132c2651b2620343d6477f8d6a251a0d0c4550efe231c58a832b08fe068462f88010ffe24123c2c7f91ad11dfe04084711632235422a8c0b087f10fc22c8885006a1dfc45d88b9160611fc23e889703561fdc1d383a304860934134886516221c3c43e8f0f161d1dfe22c832513be319451d88bb035600d43bf8745121a) (ReplayFast.packedGroup 6 0x226c38781810799180e4ef84710f72379c208840f10a2499c2cc860310ca0f343874603874242445a68f8d105d16666a0835b074115460188b508897350412a43cd85a61ee44ef886503d20d7469e870d16b62eec383430d82fa295a178c44b07ee11f41a9837b02ee432465e83cd05e24c4a0fbc6ed11ad04be5888351199a0d447808c9314d2277c2a88251025e21c418a8b7111c104be56c855113be07dc54e83511e02324c5348803049e2f8c6058863061a11240978a850e862c542878a6b106515464ef83511e02324c5348e23130e0a8e3ec88710f42170c18a8913118a22645b8858b1a2604420fbc3511e02324c534800710d609344c3887112720c541518b7103ee238229ec6850a7a32b4559453d8d0a2fd4563836308e23dfc44c850f161e1edc2c58b13162a183c3798c4f0bce219c54e8ba71622499c5bc453789be1c2401c886886ef1ee438f820d13be335444d84e520ce32a41fa82d30c1e4fa406d83770dd21b9c5598b51138a0e5c01880df15b20eb454245178d0e455c581805b0f72277c77b929b11361ba443284f90a2e12ac1678835105a257c457451790ca1b9c25585f28a271ad450a892d091e12aa27cc4b70f46371441544c58e8a30c44a78899083112ae08783a3035a341224ac61327d203aa235cc01118a32fa186c39f1176302c3ec85c3118a2412135c3511e0221a41118a69074a0e8c0978a83118a189c47c8d04825f0d440738c4b0c2204bc135830c885f2624289436986d21d421e5c8c10a3e17fc31943b3960232b456a43af97163c3a15dc23d057505ae1d5816a875308a43b491a48737202442d43718df227ea000c00b000211aa19cc58b18610cd65d98a04862b0c54340867d13ae172a18ac9df15ee1a142e5431388a63e5423e419f88f6067c24042bd95ee1a1c34289df10d20af444d430d8d0e1a14309837d06f62efc0f5841304ff420c32f40fb95ee312c57b80e713be184c07d80e70c221a1c34290cd0cbe24cc49585cb123e170c13f837b200607a4452427f81ce184434386850c2610341b88869177e07ac275827f04410ae60738d21229e0e041aa88a50826170a13fcc7b04073c4c92c41e593be2bdc07382b9161e219c2f685ef1a460df40f28b150406138413f85070ef62a7213fc20d09aa378c39641e595ee039c433837d041a26c42098d230bde17b443189df05722c3c28782030a0e172c32f84d50c0e2a7446b889903ca1edc396876916221cf439d85370a2e187a101caf701ce22544ef86130c2e219c2f685ef136219e434286871de60df41fa88970826180c283865f153a235c0f2827f06722bdc342868713be172c4a185c30406173c49d882d10020a5e64987d884ff039c1be820d13be0ae458785330246015c46983450ef6309414b83a104fe11242ee84a90152075c7ec42b989ca0ae430941b58bba17844698eb3247e26040da81dd182a465a15ccd910d0e2eb213fc34501ce001c56388d304fe0ae458784e520ce184c44b89b085730d14469877b10c21fb40ee8727173e33dc71d801684ff039c6c88b0f0ef6378c43042079496170c2e588b9146e247c51e41d1849a0e9a018c0310656081c102802703a23ed47518cfd0b96225c48f8481033e073445b8971135e16a417e8edf0ba5081e208924e83a30814195802708a60742102c7bf1681009e013802b04f1074618087ff0fb2300c2e14031865611ec8e08c9d08fe225c67e8d370b0a16ac01889d7203e172c48f803503a100c6195847b112e33f469b85ab0b0a103423f8c9d238219f44ef901f0b96197c48f890b03a207247ca886706ba2804075803083a30cac0e681b105fe3b7a0d8c8230b56226c0d7c7d9081e170a062c0c501662aca0c7ca85158e3dbc22d8359031b42e45c8416b985a08d44ce902523ee1ca43db859f10ea3d349af84f1098a130c5b5805722d60ea433a816b1bf21fdc9e1818d278a22e20c6c93d168e2b1a0a8c879251105161a18b9e824302344a340fb86a212d207ad21b1f0a27f467240d9a5fa371a058c345210d02ae66090bb175102a6469877b068a0cd48b7407f80322b541b780190c8a18dc66c8af480e32f3c7fd87d880bf14ac86a405d9106415a00cc645003201c402f80810df202ac02e405f803201c437c805f0a7901c63d280810cfa017c05580a90c82435c334807107ea0ebc1d9920d008e0ae2039c32920d501c63d280810bd602a433e80190dc6289a02fc05f00321bcc058405f80321bc43d2808101561bcc0c7911c803302a400c83af11a2017c03887a50102191431b80ab21ae01cc5858b070ff222e4224845b031a2e12039c0a900320ebc468805f00e21e9404086a10289017e0548019015601cc03f805f163901fe0548637160a17a44f1847106de020424a889f1fd2195486b882907962d62039c6410c6e02ac039808119ae19f449e87b916f62bc2039c019015602a402f805d831e017202fc8d10f4a23c406780750c8a0ebc039805f040e077436581b1257a268459d4073885e48fc21892b50ad650a443b80f519ea026c97384aa80bf0e5c1c7807f1e9901760678b471709006631b80190c8201740408cd70cfa09fc35080731175017605580cf170a01740c78c9515bd017602e80d915ae2ffc02f801915b619045698ad7139e033c5c2880103a103660678b8506b2))) (q (q (ReplayFast.packedGroup 6 0x21ec2e589af105505c60f280fa825f03245598171163204bc14a8b150bba0be40684295825e17340b88b190892032455989df10422f5c58880c5158e22e445d8c0b05f22c4c40085db0b6e176437c8351212233145748c8f074220bc5c886210e061874434853b03e212d4480412f854605c4097829516290a8e0b88b190892032455989df11a62c5486688b9117620041a89091198a2e4430e8ca508d62bda14acb19089203245598c0b052904be0b88b19025e11240648ab325d21edc44c8679117222ec34f86e106a24244662895f03be35545c8417182e20a8c16c433196962c4a151c8cb08922f64243869917ca1b820b8c44901922acc151835105f22b1c16c83f517b2178458a837b1ba642447f68c0b198a05c41c481a285f311945f742d991960d1a151c8cb0bb22f641a3412f85463ddc09782d9162a173418d844901922acc4ef8b1906a24334652883518a2302c84887bf197d0b6618480c905b22aca151c12f0b9a1214184849301922acc15182d98bba21544278017236e119c0688b1885472c3c18d8b15106a20cc3db87b90ff22c4c58c8b1111661be43d682d91b8d04be24284930636032455989df025e2c541518b0f068e2c643dc882d106a16ac69e90cd19260d446528f010b0a32fa151c2a31eee2c62151c12f162a0c2422480c91566277c1518467018a2b1a151c0170b4a0a561a889df18a22bdc8668a69198a4244151412fa57e04ba0e3c0d9184222ca097c345153a1244245849301922acc23889df0dc23b8433c8b1915ee226453487b7177a215c5878763025d03460038ac68193034458a88d30c5203243fb8b47158e22dc34f81c7052a22640eb840119f5071e06487f7168e2b1c20e862901a22c5445c844911a60be454e8295038e075c54283ad094d0be61d58398838f18a40688b1501921fdc45c8461116e1a7c5a382f911a60dbc23881c715d2178c14a81d70dc219e431a889d16062bdc462803e852b398458941c780963eec2388905069a0b4419840c985f2034458a88d30c520dbc23889df0192071c3d48a850e120f2414a85cd0bc62ba402b81b5153a3b6c1cf87b70c7e1b748f4439f9132226c2c4818114ae09261698248852b18a40688b15038e1ea4384836307922a14469847110be4ba43db889911360a546f18b0e852b06041b789df052a08341698a57082e2eec4a5886310ca1ba43738915114a053c081941b018d0a560c089df17521c4c58885890eda1dbc52b8ae9153a09261678e5c838f0fd491f889b0bc21edc97440c981a22c5446989df06360d0c1a2833d153a03245748249038e2c0c1a68a85052a335c587839f1622078490b8646873f1d8c777885704be1f7c787886f24890d360918e5d02161c24106925906c61074a0d424981a22c541a280c900b20cf41a188d30bba178400b923f00fa075c6b5870902aa119c60341c781a22c5419e8da50c3203245748345153a0c6c31482f911a611c44ef8639150a39740258edf048609241268b9116220e7c43e813124b23c3c0e38177161e1b840e782190cf2247c44c81d58f86172a064c63501a22c543218a850bc60d1454e88d313be2c0c1a688570eda1de45888b0f019207521a6c643150a2c0c0688b150c521edc44c8679069a13364778b12869b178c393869f19ae2dda17cc0d1162a118c45d81ab11721fdc0cc8f67074e2b1c1218b1305f2005c23282b506990be60688b1508c622ec6e68b030c722a1404f81ab1ece2b1c20e83a711721fdc469853f1622093454e834518da18fc14dc1dd11dd03463bb8b1105f22b1c58980d10df2112423284671176005c14d8dcd0356133214dc6290eee0be458980d108922b1c2328467002e2bdc14d8a85075a22e43fb841d06c631444ef8b910c3217a49f0846b0f82226444d8679059e0b4c41a85170b9a2c3ca19945b0c9a1594800429b9622143c6058c5113be14fc5c887d9011a20bc5be810b0bd24f844b7893500720d6c1d3846b04aa140c3e0829a8a7f1be46e68107099b2c0c1d3887d0a7d0be631489df08b60d6460590910d962bda068c6290eee2c44628836f08e22b1c5a484cd10fa2c0c0688bff1b9a1f644a5896f12ee1e3444c889b0302105c03482cf05a61a2441a85e90a2e174c5878c2d153a09e472e8539150a184c1d681df01b60be23c6c62916062ffc6288dcd0fb2277c3ce44cd958e11c4314877716222c4c4f682b5169210747078c5113be1e3430c8bff1b9a1f644a58977099a1e763e087bf0b864f8457b44cd86de2c4c56383631132226c0c0841700d20b3c1698689105a145c3fb8b0f18864a1c26680d68f1b10743bb8b1116062c4c1b18e0f0df22cf23bbc62917ae1fe445b81ad0a6a2c3c4ef8c511d7e2b1c6168a9d103a1d761268729930e241238dcf95039d04561d581148c5318a458c4709958e063c1ac8f008d973fb4333c7d90a610e663fb83988cb3028c3ec43778f720ddc77b46558dca093c447461f8cf2168a301c345201d154611a815112a511ce1b78cad04722b641a288d323d22e7c6ff8016879b14d41e6445388a621c21e6c7b908e6154479c8d3d0b0a0f322a8cd4106b641ba239c7ff0c050f364ef87b91686226c2078d3d03020f3485185cb126215445d4861f04aa0e842398453105a06c441a461f8f7233f469b85ab0c050f363dc88651a7a) (ReplayFast.packedGroup 6 0x20456c8af71606001413e90c502e22c641468ab313be30d456390471fda221460942978cf2371c678843901b630ba14ac28d156605c458c827d15ee2c0c0408ad9000a277c82390c5162622144c7847b07ea0a3e7c286791b8e33e426a8b6e851b020456c8af704fa001458190c5198a31d4667828d218e0a3c017891d208e1f641918a44851f020456c800505e22b1c0b88b19051a15f490d8af7160609f41a890c9198a043463a90c508fe50741958a9d208e21c4589828f1f0a1f4c37988811b8d0a3e4ef8b0f0f761372146caf701022b640028b0304fa0d448648ccf18ea43144ef85cb123e073423f9047131d05c6002827d01022b6457b8b0323822214428817084fb02049334273a7d203a43858b5e840f22bc41a41e5a22a3b6209cccf12092184c2c484df0b86235c1ab8280800b2c540028ab30272326c58c413981022b6422a8af713be319445c8c551816079420781390c3237344628171040e0bfc86d413981022b6457b8b1508aa31940f2840f181631544ef8b03087e14f42e185cb188a250c35680870271079623e889b08f62274660831513a100160408ad9162a0bc45638005228e2c62002c08115b210341a88af7195a226c3438685137234cc30482d5000a0af20f0c7d91382291a0e3c5871f4905c658189df22ae319423541618f623f3a097c8590d9a216a07dc0811a322b6204ac5e30ef2217a00ac40d22520d4400a40818102514404a40c98bea21a2062c7bf0f4502560628b19025e03ec0648ab3012a2c543df87c113be2bdc53485cb012a2c5404087f70c72314450e40fb81922acc04a8b150f721efc3e089df150a2bdc0b080fb02e229a42f689b100d6225c4ae84eb0c2d03160f080c91566232c06281df150a079445983f50846071a0f2c8cb03c2371c21a88aa818b232c0f0809501920314215860a818b232c04087f7018a371c21a833f1b0a12a2062c8cb03c2025458a80810fee22cc37084230b9a031441988b90636468a0f0c7b7025e2c640f081dd066107863db812f1632232c04a8b1501021fdc0f0861b0dc1078634d8330825f025458a80810fee03245598899219a226c20a81e4812b020404a883b03862c64097867903c21c9c26641e18d3e349c04041c3907620f446987e318462f6434d81dd09521b8418b81c30b92005a097cd43012b04bc33c809515d2032455981e1012a190c57441e195ee2a14657863519ad04be0f08b11012a2ba42f188d30c8604bc58c846f153a09f454280c915660584139427d812a18d4574427395ee032455980810fee277c5818cd726e633c465c86850d0e041428382b883c3025457485e311a602043fb8b8b03ae2fac370412f81922acc04a8ae911a604bc459864307ea108c54281c7958e4d9457b412f812a2ba42378a9d0bc6234c6e3834310c21de43b68b0f16221b94a0a8080812b025458780810fee22dc0978b1110122c4a097c8b9035a1b946bb8d15049e241204ac095162503661a288a681a33d9c85c81030b0502a61a88f00812b1c0c469882101021fdc0648ab308e2277c21b86f31cc22c640eb88b70d3e001c563846708021b8433c889d07ea105420984c50952383c2be8843068611cc392408181922acc0978095162a036458c80d1010202a458987cb0de6001c5638e0f12b21eac50f808307da0dac59b872a81c7178c3bc885681032c4c0648ab301b22c640978095162a2c3c0718007158e034446981c712b2020415a82af0bba178431f801700fa0c6c1a2885502aa2a741f6821b04e60804437824d0ee502064ac8e0f161e020442b885d06360d1454e8791043609cc37c82430f56020c1f6886f06d6132c3b041c781922acc0978095162a036458c80e315d2034480b88d313be1edc477889b113207742548345153a086c7cb8ef70e0d038e0688095162a036458c88d3025e032455989df0bc62d7454e821b000e2b1c58982f51f2e405c0e380e309520c6c13981e10f6e40743878ed5113221945df870683c3215c3b6824d1621038e06c8b1901922acc4ef81df03ae2a1400b80e30b4a0a520e3c8d3067a47a414d92e881a3036458c8095162a032455981c70bc2487c06841c787ea071c3db80d904f9071e1fa8095162a036458c88d301922acc4ef885710ba0d1424d833d153a22740038679158e1b8490f889b0d3e36942be8b03038e2c3c10d9017225a0e044ab87110c1a36b20e3c8bb13be1de43b18ae9162207846e78fc51856142c43185f5035216d439e40d981b23ddc58740d9825e025458a80d911a60a3c0e3828d0d9e213c25441c7851e025458a88d3038d0a3e04a8b1511a6032455983f508462f6456385e10fc621741a28a2f1539036646980d917b21a642f087e30dc2126c42e40d991a603641468c23109e37ca146c5e111a646dc96c88552481036646980d911661c9c6114095962602543458b18818b0edc384409581922acc06290cd012903165348af6812b2c4c09780c91566277c0628ac71cbe0a5c3db87b9161e1bcc3d587ad056a324c151889d07ea020c1f6836b06ca15bc59b80170e56075c315828f051a128a041c2b5055e020c00b856523aa0252151c9df0f7e172c44b8dad18a2032455988710ffe28740fa863915090a5e44c81e50ffe200414b868515ed0a5e0648ab313be0a5614b85c283cb277c45b88b91c6e)) (q (ReplayFast.packedGroup 6 0x3bc499490ab0475006600c93da879b00645c343c7803251021e2c0190a990f0e00c83c6877f006446a43b980320f0a1cfc01907890dc600c8648869b006443f434980321e4a179c0190f290bbe00c879085cb089c9e442778aba196a02ec05d0ead09a637386e90be5026639783511126026443441bb8bbe15620dcc6f5098e1caa0b3c0db032d033e1b58bec81431eb404187aa8047183c30880e516b5006e55f8aa9195a2b4200cc01b170a008c31b864500324f141ac8e27074501fe13482f280eb327423f8c0b179e28aa023c1fb2055010e01c865e8037006c00c802280372bf403a80cf0046006400d86f300861d941778047036623443208be90c6e157a023c0230032033c1e680048087008c00c8afb019e008c00c86370c820f9a00dc0230032267c03a801b0366010c429807f119a36d455740438046006400d81b315aa115437c8043155e44a41218d7923a1010e011801903662b5422a80cf000a01d41b8862d006f20a457a401b8046006457c80cf00ea2a641df8afb073e2bfc01b88d115aa11545a28e99155e0fd41b886410e96011c446834d05de097c00d40378046006457c8a99019e0efc57d839f15fe1ee437c8037102620540b380a103720d8c0218ad50b720cac36341b982ce008c00c80cf073e2bfc3dc899f155e2d1444d8ad507ea0be40eb908909520d24320807b0d3a4c12050c02300320efc57d8037102a204c0b38af9019e0e7c57f87b90df20ee405085bd155e2d1444d8ad507ea035e17c8f1e8143033c0118019056e00dc3fb80050bfe447457a4037819e008c00c83bf15f61be457c800500ea035c15b82b5040202843ac81b90bfe2bd432280368373033c1cf83b9056a008c00c8aff0f721be403a85bd155e2d1444d8ad507ea2cac43b852307c6286c0b340d78046006457c8a99019e0efc57d839f15fe1be44cf80750f5a1ed4a4485950372475c5b287f50ee23cdc1728ae50486035c5a2821b15aa09dc92b8a8081af008c00c80cf00ea2abc1b183711c2206ec26880d6873f1be403a8809119a1dac5db8757073e1d621dfc0230032033c00283bf079b2b5422a8829235d0efe011801915f22a640218641155e19145728a81009618c21cfc20123ae1ed2177c6f9056a43b40dc8284808f033c1778046873308046d883ee814301d40504389821a239a050c0a10ead0dde6428ad686d31c041b4434d819e30a21a3c02900560e020ddc1bb07d50cfe4c78481283a102465f43398e023652064c90906ae0322198c0bb1e4d0c5648787d91f860bfc1d342c5889e274423c89170b960b147b242f198160d6405f800911bd0b663738514857b120c43842b990c6425a151c65f16b6242c24a429790d20a5639a8626851f0d5c46b428d90fa1d5a13ed10b0329069e43e86f908920be47018d7e8343219439a80fb820628a2063c40506710206032840b050203a41c0886706aa0d5c309861109ca135c0bd88a50902249c1958220806322240ac400581022b640028af700622acc4ef89b306a2413c22a90c90502090c07d8a9d0a96020456c8af700622acc1788ac7018e277c31a887d15d2056458787af250a14941b58e5082b313945d690310c26183c07088eb14b503ee063808115b200c4559845515ee2c4c1788ac713be26cc58c86190c46068445d40318102001407d8a9d02b200c458892670f09056607d8159153900c658980c710fa03ec54e861915ee020456c86f900622c64214862306e206842ff85fd1a560adc70787f70ea900c61b180c710fa03ec54e800501022b6401883cd161e310c72885e728aa0adc31a808115b203ec54e800515ee090c68386f906562ba4777860f0e9214e46ec87ac82b32b1c0408ad9000a0cac06386190da605640c7c03508fd05c61578dc681f7020400280fb0a95053e0e48107025903ee063808115b2001457b80fb13be18d443e8ae9029e2c6429e8171161e1bc46538769073a167c27b87b7171a18bc3fb8199105a20ac63285cf131d05c6002837715ed053e063863515d2053c5878b130df205c434d86d511f505c6002808115b22c4c0638619228205c461a88b1158e1b4c1fa8eb5192a05640d387f71ef20f420b8caf7000a020456c8b130f6e2d2c4518ef720ce083406d88511ed2437c0c7414f846a1da41df40c7851a2acc0b88b19029e2c3c063857d00222bdc581828f1625053e1468ab302e22c64063857d002201a457b8b0322ae020456c80050f76139c67c86790b0a34dc415870d0e262a7425b8b1310ca1ba4106821f12f6249c7b48d551331031e14b87b715ee2c0c0408ad9000a0a54587827d22ae277c86284f9029e031c38790bb0a25031e57b8b0301022b64002829522ae0a5c3db84f904fa431458789df10ca1ba43738851110a1e844178871131e246c49188d7169e031c23f414f95ee2c0c0408ad9000a0a548ab82970f6e13e413e90c5161e277c1958cfd1a6e11fc15188650dd21b9c40088850f4220bc438891b1246235c5a780c7839a037c082814f018d0a8e3878ca92176276214bcaf71606020456c8005052a2c3c1468171163209f44ef90c5054619e46e38cf919e20b0c26f85cb0cbe247c4858297153a0cac23f857f01be04ac4e28278852f2bdc581867919e2036c0b88b19051a2acc6e3869901022b6414b8231267e35546738ac68547) (q (ReplayFast.packedGroup 6 0x2bf403080308d871b0c56f8aef15fa2eac272802b05aa2c249cb85e90b1a09cc52d46c395de32a457e413d827a371c2b18afd024e036c9a8844902dd0e8e4d08b6b204d04f621488b10f6e0dbc58e813d10c621945848adf15de0d2c5948afd1e2a0e8c85190c50eee2df40868e66827b2c7421488b10f6e0d8c387820d071e04f486f444d8a2e1b0a09ec13d06e1037606e810302590a3e1aa828e828f051c22645bf8b7e15d2448cda71cfd22363dd8ce28dff405406444b9801612e450445698dfe15a43d5483b9076058c73048878ede09643ad488195621a8468d487f82ba2fc243dd331173121e671c882917ae2c1a2e0c36111b1114e0f484a28557113c56741c988f611f40e484528457001476785bc803b0aac723828b003900661ca822b003115e635c8579013a17045054019872a08c400c46dd9d6a2b7a00fc021204e007c04d8e1f051515b62b686dc8ff71b943fd8bd2812706b404944538396263a228c45108a501fe03f83a085d722a445682eb081616f45c788e290e7153420541838bba00841b58e571a6a0adc0c184210b8240b437048618042395c69a80790ae9217e37887670a3e295242ac6f30e022992256c5510d6648fc1a187d10db612b2330c6610c160e5a427c51d0f65206e1c7887310ea3d34395860b09e24cb20dec005081606f46cc43119bde206c18889ec9087107436890ed05f2005c0b18c06907705744088e5702c911164698551088a1a5417c48118a7a1bfc3d5480f8dfa35f23f1c51d28850fc643986ff02ca0fc23b5c6d10a3a477c002840b037a1daa3f0c2af271a0be42db91e68f5f1bc46b642539c32094c37588d684a7386439d873904a62d8a3d3c6f10e3a4064205436998a222dc4d788b8845308a412c83688f4b1bcc0ef832d05f21c2420f8fea8e13077c35986ad0a3a487c078807c8d5b4f548b380170a2e15c4205432d8a9a17348b3870883a7250c4c1832d010e022c3564117a1da1e7440982f9002e074c08b816303891e7687686f906721eac2a6853d0a3a0be400b921f019d0e4e40083928da31be440986d08f2b1a7c20547938f1a1eaa3c8c7ab054e1e3628e807c8f03232c2b188b28eef205c6e688708ee71c3438986e905a6128a3b8c67d0d291dae00b9229050903c60ae84e9032e145c078853d00091d96167889a8eab055c2de471d8e3a145a3a5c6f118911d2603e815d0b791cf602e8a031446145c359840a8e131acc28b86f58a9a1b762b7840a8dab048419946d38a3a102a368c54d0f551b3e0ae80048d9b0be41f646c791ae25ca325c5630c95049e33c81270ac51b0e0b285bc86130c2418b812e8d77452452e46b980421bec29285ff09a51ace2a8856500f91ac60eb8b8a81b3234c06c46af8ec6272234ec5510aca34944698dff10c20be49204699a65a123234bc8d302c615c40eb85bd0a260f3234ac5dd0ade1b82349c3ed10ea16f2348c39f094d1a3e3b183e48cef3d4c0b246758ac630d2339d1e9002d19c62f18d6e8cdf1dec469834503ae30945cf466d82ae0f9a265c4cb1f3919ae34f85bc8ccb0e441ca82350785190643e8a548b270f8c2de859323b908f61b58017056208f4320464b8a2e102a324c16307c50cee3b486f11022096c19d875b10b610ac39144c78ef6218440f8859062e0c441f783eb02ba21cc64f84c68c8f0d043f041119c46312c08845b98de21da45ca457f8b7215fa322c391071e2dac023464182ca0fca31bc513174d18c64d081348c5b1bd443b457f8afe01f2023ce111ee2011a315c8c9271118a62b9854b002d188e45588a90afe2f6230dce19149d182e20593a5000918263688a8e8bfb0ff444b8ae11a7a2b6a056c67d0bd602b22d4c7230e561e0450f43af982a0eba297c5a9218e14bc4824587905a161c41944fd95ae482456a426990c609a2031c06309f90cce49d833289bb0d5426e44cf90ca133a1ddc525077517ee4328bbe8be717ac95345db80f630f2050c3390141082643782088bb3233c361449990fa1262245c87d0915173603b8f48803b192c00e401f8c96007a2bcc64b0af115d632585748af7192c2bd40058cea00122dec671000916ee9e0800482cb0594002415b82b600122b6c56d000916e634b80048b6f199400245b58cd600120abc157000905760ae800482c7058c00245918cda00122b3c567000915fe34a80048ae71aec00245718d6600122b7c6b1000915ae35780048acb1a4c00245638d2200122a8c68f000915362b880048a971ae4002453f8ac6001229ec573000914762b580048a2f36a400245138bf60012288c6fb10fa00842928a5484d32194134450780522eba27ec58911d5022633e8088848f0d1c27e4027804e298a006c00d048d1376001899287771bfc1dd44cda26213721e8c67d0f4d02067a683d080c3018404044c990fa3d7a263c77b1ce91316014892485170a2c2dc410984e20422261c02d16b5128e0158b50893700b453744998df649c2249c3630a39062637b81888083232c0204491901e2dca245c6f91afd121e2c884c8890b0eac8a844838ece4722239c6f90b750a1637c8284887f0ec42a84083856e020a21cc7d70a2110de37e88c0886b21f45c6439d8de20e72215c4c30931102e337800487cf19cc00243e38cee00121ebc3d7165d03360668dae851b1be414643d180fa) (ReplayFast.packedGroup 6 0x29441ed8abe827b1fa409e43dd8de61f4c3fb8e5f0f561eb4720932d1b8e004c7c2820d07b902d637786f30fa611243fb87f90ffe0e4c72f87ab014239044b4932d17f6371c00987231f0a08e490d87690afa15a458380b501f910266e3856b0a2606242de851d02ba01f2001c455000500c640a881300620fee2b88016800714fc017800311721bcc3e987f70ff21eac3d6932d00261c8c10682db03f6371c7c283fb07ba0e145658349046a32f479a43859ca21ebc1c2823887bb0fd461a83dd1ca234cc79a43fb8fa61bcc3fb87ad0f564cb400982db1b8e3e141fa81fb0ff23a6445d869f07b220a458387af15350f6637987d31022136428b82d982b616f2001c003117105e64ec883280c3158c37c80311c82176a018c8151026005c0b183e70a3a1e6490e40038a7e00bc0bc80310006018431d8ac91d6a06ac7b340618a7e00bc0bc803100062bac1c987f9163621f437c89e30c3220043ff87f700c22b245c882f1087a1232030c9e31c821a4c21e80bf156a30cc03090c90b9502fe4fd83d90bfe3b0c15b8dc08007102431d8e450356000c7b38ac0800700d430c87ff0ff2000c23f80bf12c2375c1fd40bf904e20948e582d91951000e30c80031e8e02fc4e543fb91d2063c2728827104a0cac2a18ca920ce013406f88e682ef17ac31083fb169e11f433f81770c21192e52885f88c4317ac76345f98ba6263c41a44098ffe20044178bcd07261f643fc87f70bf218642048ac115da0d6443e8b910bd61b0a2fcc7ff100220bc5e687d9072618643fc87f70812274c57686f910fa39046e386930bd61b0c432803909be37aa204c4e5172217ac5dc843d27d2172c52890bb1ded00c6017853f006205e21c1cd37043d00c63ff803109c60e4c1c189e315922bac58283591d6a10249e744e3821e08421c1c8010ffe0e4c4178bcd09c62b04573835919d236dc90490c5167e393a018c7f90fee00c458d8b050df220a472085630bb6136434f842d0706188454340318ff21fdc2fc8031021e2b9a018cbcf0332221444a89db160e1be472085db09b215bc0b6842d02ba005c01882b51c222ac2087c6ab021e34122fcc8010ffe1fe43fb839309c62b9c57688290df239045f285da89c71f6427184e50fb2276c5c885eb087a4fa44c785cb1726294423d81b70ee5138e63485e9218a3c54528833111ce32a226ccb4b0f2505e63fc8afb0df22be457289d70ffe192c30c887d02f22b0c1ac8c6b212214041c982f109c612320bcc7f915f621f430c86f915f22b944eb88010ffe1fdc720863b1b8e20bc3ec8bcd0d26136436188630bf2281444688df0b3207244128a5102f211fa26cc9d710ca00e426c8dea8d870e844348c5d1c9e099c17946938ad6176a325c7f915f6275c3fb8af51052192c56183591ece268c4428869021a239c1c9464b8ac61be472085db0d3e15c42b78383002e2a0415a90ed21ba2da4310c1db01e1176e2b1864b0a3a14f490d807d089a0574274453f805e1a4c56782ab0a7e1f4c81786f3192a1fdc3d687ab265a004c10682db03f632f46e38abb1f0a08d46a78385069214747288e388a7f1a4c1558acf112a2bc457f8c0b192a22ec58f8f670bb614fc0d586190c411a4e8fa8693005d192e69a864a8d271a4c45c87f70d851bbe37987d3065a158c1ba86ad0a3a486a361c6f30fa639043d58dc7265a3e1461a801307ea452c55d469395fe22542ed88b90c322c7c57888950a7e18ec7e486208c772f3c2b585630a2606242de851d02ba486c4bd453f963e2bc417b895f193a2194433853f16f51886272808d02c2266c67580ab0f9210f45c845db95e22bfc58f84e516164b7c26d90c519f214fc43286e5095622e229fcb1f15e227bc5d58d3b177642ec53344ab895614864af816087c321941a8835b1776337a017c02f15de2ca45668afd272a302c56f8851117222ec4f58f6706b24244438840907c20bc4270848d87f60722204d0c50c4237ec5a743e1981621445c888710bd610f49f48b4e87bf239c43443db9dee32a47a788651f3e239a1bac56311610cfe33f89e0831315ac2b1813f8a26102a017c02f165227ac56f8aef15fa04fc58e81890bd610f45e78851067e2ae4030922d0f4220bc4c794851246102424081cd206232ac26b828e867f06245e787e9186a04f43db8bf126621bbc0b6882d0d4a263a09fcafd16522bbc56f89eb112a04fc55c8061111200c421e8bcf245a148209fcafd15de04fc2f58b7b1e2a19e406d8c3521be1edc1068ef6831315ac2b18513031216f41ed815d2441062631d85630a261a4c458840b0b7a486c21683df07c24cb40b1853f0ace2e9c00b844d0dee06241a4848c827f0d8c017856b0ac6144c33a840b0b7a165443f87ef0bb618e45b5413d986a2fc41b184291ca24a1409a822f06e900be09e8b2915fa2ae456f8aef161222144288bff0f42248c56f888500c227ac1a5813f198a333c310802f1bf60cfa349cbf111460574349413d827a1b0c9988429270211246038b9910ff21fc33a46c3827a098c36147e99b8e049c11b8f3c8d870d8c21486750fd22fc40ae8719008e4a1409a8375871e03dc1e1413d912a04f455c8b1d0d862bf45dc85eb06ea21945848bb10d42205c56f8b5521260a042e5437590d22bbc5d583751e291b0e55c86c310ca4fd456f8aef1652)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ebc40b88851176214416f4263a3ea38e20bcc1710ddd05de56f8013000605dc120923b25822bf45948bd726621ffc40081790ece1bc44f58b09159a15142f4810f06b237741c9886902da245c49c8b4f19ce36dc0ca806903e20a820bbd45f04c6000c00987670de205dc594872f18be05e657e87ff10022ae4584834b1fe60d44087882f179a0a04667904f167e02920bbc56306c610a42a2887f0cea2fec38c8f710fce303476180210aee0f9a06ac51f2221007e56789ef01aa0d64848801e827b073453a40bf8a3e0a32009c0030c6a004a05ac47f14da11f200fca1110d1004e009923b0026007c57c8b0509762c7c40087ff15924d2456d88851d6a0e4c046893515b6278c05a90c5169d02d62f48adb1f7e14bc69b83591b6e21a4052c1f104a9007e009801f15aa2b8456b8abf0bd2028c1c98ad7139e0d647b3838909f9007e0098003014a48cc4fc8c690a66221445e86a10d5202d41c989290d5220043ec88b5218a294400f80be816b17a45678b251a922014372887110d225a41b0890911b2137c2608ec119d5029600980a516162bd4562844f10021ffc4ed84e3072605dc5c840a5a0be31a444280a50ffe20041c987d9027a02d42f48273003d02d605a8ac2817f1f644b78a51017d04f6052813d110a158c001853310021ffc3ec896f072624a463492c11c8a43146cf80bf8bf2139c29787130e1a1ba405f413d910a0e4c5618c69016b0d644d18ce7071221a2052c8850e5e2b3c1558a4305fe36da00cc58702f1004e00c80b515aa2b6c56b82cd223a004c09e8add014a2aaa166cad50bd2273c77a80130d42028c1ed41bb8a3a168a05acc5f016a0f2400c80030a661fe43ff880103760b3416d8b05163617a400986a11f5e2f3c41482df8f6212e41bc42db90021ffc3fc82db160e279c79a85e9110a007c3ec827384e6294216dc8010ffe1fe400985eb179e0e4c046893520be276c558901505b62a6c10d884d11ce12c446c42db84ce095482742cd95ea2bec82f80128377006409e81bb20be2c120ddc0b50ff206ec00c813d06c6000c29982cd186a01846e386f924722c1c2248828859b1edc5a5816d10021ffc5e787d90bd60a0c02384e70cf61c4c7a586148377006409e8171a0be2bd205ac01913de2bfc58f8b0b25be05c455d80b5223a44240098b250dca1ce418e86fe816b2c7c58584b7110a02d40528b2482e32c2c00c8171223a04f621485630cea04f44bd879b02ba38420b8cb0b00321fdc09e91f5105104f621483630ac619d44bd87db02ba176c7b884a10ade005a05ac72f0026058422b8e388033000c31a8019016a2b7c57e8b0915722b349ca83f711761a8409cc783192902fe41a8d370652087a05ac019016a2ca45848afd15be31a440b8851110a1f6458e8a51272a431205ac01916520dbc4f58adf15fa2c745848acd272a17a445d88171a921aac7f68871125243145a7806909ce431c1c1871280a71b9c2624019800618d458480190006014c55c8afd15be2ca458e8bf90bd21ef43dd8273102e2144442948480a72c2456f8b290a662c7405a8afd0bd220b441591090646431c02940b598d22bf455c801f911217a440087ff16c222141c9882f0fb204e407480e10999006600c801f10f619d200fc01900062b7c2998b2916124cc46e887b7003e112422c845722da0b7c03e857d15fa17a4415805389f222ba00fd33115fa20ac4169109208e431c19188ae80330064131867480332b7c1a58018803b10a41b18dc70ac6326400e801f01e60e8a00cc7b7000614cc5948019161231a457e85e909f22c748628aa319fa043c69b8801218e1f64023c96f0c9500666e8842906c6014c1d190df0032011c113807d0f122c242a481650b3e145c5ee40538eea0d8c1d8930b00a60e3c948804705d203cc3af851b09de06ea030c363085230d40b88c728063214403a402f90d23f4c5d540138df2158c03080310ae215bc72084d9002e10b40ae82b51ee21ed429e836a801317442c68834800700bc0018ad3017e0b34960802f00062b4c05f86ef15aa02d445b86a5059a06b42f587d3139e118441780092562094c00984d50c1e184c33c80e1186a2aaa009c6f30fa62b540098723041a0d2411a884d15550026017800315a602fc1668ad50dde02d445b81ad0d4a11843d089130f62447456b85eb0e5e04f4555835110d2002481881118c7229f2004c70309aa135c0098903041a00240f88110816b2b5437785eb07920b342248ae110020f7456b80a301690b3637987d3117222ec3fb8ef50d3e1eac3d6932d00260b6c0fd8dc707b23e14414838515ad02fe56d83cf25822b6c1e78ad515c213944e7846108c602fc45b869f0812123431085eb0d4a4fa43ec85c314a220b41668ef6891b1a7c48280610ff64ac2204d11d1aee018456e40bf88c611845708ad5139e1fdc77a87ff116a1be43ec8e4107b62b5c43e8409017e18842f58aab27d22e4a1edc5e9001d0f3e57083db117220042468abf1176302c56a84e5139e0d6429f86210bd61a9c5bd93e90fb2193c1e785c28a7f0d648488b90891b22e41ed8ad715aa2b844e787f71dea1ffc40086f910fa390405f8409155617ac6499219198a3c5443880b711cd0f6e56a84e515c2273c2f48bff10523c549f488b91176028c77a880107261a7c3ec893900c2) (ReplayFast.packedGroup 6 0xc464843311fa2602020c639012600740018041079e369c1738afd0bd6049c43487b702de30ca093c0030bd621a4619919b0c5619e4093860f09ca0ed20e1c003068a23240e1881f22720c5c2f08bd924824b6216fc0031192188c3f28c230afe31fa049c01d061e2bf400e830f163a007431c800300820c3c464809305bd12e617c84a884ff17ac657867f0cf6312c0fa82d304fd024e2f58092861f000c46488090f9a3562069c6f901a61dd428f887d0ae60c3a25bcd9907c512c62708616892f091465d448d8de61f842a685cc886f132c367442d905e2814482432390fa0c8a214c2f1168d108e289862907bd0f66649835118a21a9431081bb0bd60f62204c6790b790f2e58d87f91a2d09f675f917b1ece0d6422d827c81a7144c21b86f910fa0f2c069900b023214f41f143df90e616f40b18016817f1dd405f43dd963a2bbc295906687b72b245618ca915810eee289853d0776134a1c4d00b07c50c06473870c803b000c507801c83130bf476f401d80061a2c00e40a5903202948bd40ed94f22a4474b8aac814f139478a8b9301c228d2049c52b1e2a2bba00ecb1d01262ca461d801d10ce0f6c00188cb08462bf42f585631159007600e80931b4e029c0498da7003a2bf45a993310006232c55c8b231c3203b48c2401d8126007494a4093963a2ca418082dd01260e24433818907b72bf42f583831599062657e85eb03110e26594830105ba024c1ed919b15722b346498383245a0e221edc30116522bf40498189245a188455c81bb05ba0d446498c5107b321a443887d9105e239c5c985371099062600184231196158c0c4856b0f0218d43db859515de419c7bd852a86032c7400e83011652024c57e85eb0602392435386a5071321f45668fed105e116c5a38bcd06b21fdc31a86c2803b000c465801d2309024e001868b01260e2455c942f11210e26049887b0603000c2b1922680c32c2c3508aff00c220a47d78d05060216cc0d4816083f32abc2f48ab08127024c2b181f900061a2c58e8b2905ba0e22049c0030d16024a1e7c68b00050e261d1922d18a20e221d1c5eb092d0e261d18351192621a443888e705d60e2457a43a3955e2ac4087800e8713038415c884c87073fb4848845b1c862d1c7b38b910726043430e83de81270e0c049853303f21cbc58e82dd16122ae457e838597fe0d44087920918a22d84373882f12c6235c25e810d01850e0e3be80028127000c345809285d704344e6400f955e2ac4350800e82df21941a8870d1d9a2aba049c1f905ba0bac0b78afd0bd62c2404986a1001e2c72175c1f915722ca416e838323362c74724869f0006232c85682eb07ea2f642f38d3306f615f480a8869043a014c57e43838006232c21188b30f6e2bf458e8b0915de17a408784db1e2a32a480a8c51105e038437388d683f3000c34583830ac6315c00ec69b00061a2c465801d03f10e0e913800286f3283c0014375905e07de3a981f710d10dce26282b906f90c8e37c82090eae1d6443b85270402370213bc363078619120a5c5eb0c1e137c3088bb90c4221a41ac8361123225ac0a5827683b32dc42f5860f09be40540ec8322866b202419a43658946299c5d4400d801a084c5d5436190ce436401c43238bd60c8a19ac87d1e1d0c8e308814b1fd10c1e5088306805700b4014802b22e6271a16ecc37138d0b365fc89da84e714cc8338ca90662218c43288e712621b0a0fcc4291155030606080fc837717ac33f929681db19e46e381270c1e0b0c26f84c4813313948704003800602640dd82e704e6326c3e688c7228e1bcc5e288a901da370c0fc8dc684e7000c04c82dd05ce326c1398ad515b62b7455586e5243109ce001809905ce326c41091472582466c0fd923b18162f3c18e93cf074220bc12887370e660cd43c540ed918e292451080ec83f72f3c12041bb95be000c16687dd01320b7417381fb037609ca174c7f701c62bba139c27326ba1b8c3bd8725159a3a9c55c42cd85ba000c04c82e703f6369c16642e7918e0b7e2b185130ad60baa16ec1fb2582000c64d919b0e5e208416dd09104810b3657e85eb1f3109ce57e85eb0bed09067808a428133000c46382410f9a326c04c91470de62f144548dc31b8e158c16e81f985ce36ac3d983730ae9026612081f903f6000c64d919b27ea4b046058273110220a457a8b070bd60262139c8c70ac629220fcc0030482326c3e688210e5e202437c87ad053e07e4960919b2476302c1398ad509562b5a139d19b04e6138c290427395862f8455741f98df220243e688c721da0a9c6e388b3243617845db876f03f10906001914725822bf445d923b15be2b3464d824104e62ae214ac1630ae216f2139c3f70f0507ee8a380028377326c001417995f62adc6558a8880232bfc55d8cab1519000e0018635002105de86389d880c3447458540138bbe13d40dd401180c24b0400981770de61f4c001923b1c8a1fdc34f87ab0f5a004443c876719ca19341b29115013e15d2008c6f30fa61eb43d5856306ea147416e801107b216a40fd855319c903d61a88ff30ea61bb446b810d052901860bb806100261bbc07a878715c103d60bb80130dde01841e480030a6605e413182730449018600986f30fa601840018767227a339427a84f1243603d41b58a1f18e509ce2f586a11a72)) (q (ReplayFast.packedGroup 6 0x3c0578af915f6000c58089d7202e093c73f886716ce0f3a020c00f01da0104033810903c618e454341e380062c845758007159229a44f1882101ce17cc2b585130436078c65782150cf2369c2de821d82ba23bc41d41e38006039c59089e31362104c2e188f303c62c7461888990cf20a6a10dc68509c2344a10aca6919aa32bc818886909ae0d541ab828f114a197c2098247113504260018b2115d62c6c4f18b050bd23cec66a8ff302122b6c1118a528213000c4f18b210bd23cec28581ef02122a1c35f80071592234c0ef82150e8602c4222921e842b278c24f8a9e821317a466a8f830a1629a4818810509ae229408485c3044636ea033c00f01da01047f880030a662c8458d89e30bd229a47f986eb0dda2314111806b098a257427586128083208400780ed0082085403386e518760c5a033c9e715da139403388630dd21b9c78a8e55202e131210ac003104227d4579929d164e1b94033cbab0436085410e802f10ce2eb4479806711d225bc1af90e7030232ac02644038fee4ba21e7cc93111d01063218040862f2d8418b404181da003c2998041000627d45478b2701ce1b941a8886919ba2d8487485ed136223cc10d821d11ae23a40288c770cbe26dc5dd8616808330ec80b8a6916c20c5c43188650dca016c84f804115110c5e80b8a69277a170c479886906ae130c7e9871081db003c55a8ab701da0c5c31c8003156e2ab49768abd18f22ad42728ceb0f6e2eac16a89c714f20f3c13383dd10ce42e4447868701ca36421eecb7b10d227cc1f043cf94f22ab455b92ed024a2a449eb82ef11a63a4c76d4317801e2adc55a863501d9059e3888ceb05aa114a076c003157a271c55881f91e764f84051888f0f8a2db45d4408f8cf21dc2031c0071599003e0318af9001e023c049c63915e9023e0018aaf1602001c56180930246190c0478ae48127000c58089d7036626cc56a408f80062c04557901713ae2a643608f9712ae0bd426e85c314e6136c32c4063801e18e418b8063011e2c144628ff3021e205c9f082230152520a047c0ed00c60c5c0b38809001e0b74534901701d2234c04980b1011e3562049ca69202e024c5b0805b01520ddc54d8ae7043627744ea84c486ef028c23540ed80c60c5c0b3800f0246208407689e304d60c3c4d98ada81db048c41082dd04d60c3c80b8a6901d303844d98ad681c317a446288170146172c054887080c7000c18b800f02462c34590936b06a203b4579929d19f2405443486130dce03a40708063098a087480d82d70e250c5e55a800f0c72000c4e38123157a2ac40fc93e10146016c1bb82670c862ab427283170f8a0de63b9889a86ef2a440018abd00b62ac405193e1138e048c3218aad09ca0c5c3e282190e250c5e32f8269121643a424a426b85ba01ba0b3cb1d02de2ae400780ed02ce009444d83f5081a2b7c0d3c3b70c05059e0128cb50e9a4b12076c643001f000c00780ed02ce275c57c8a8116020d4457e87fd15ca001c4d990171a462b0c56a81b315321b047cb914f24ae275424b4167800603b400781670df220241358b21150e30cc0738ef319562b6c2018ac9034e0a9c86a8e5f0d6615ac289829b881614f4226426b801e059c3fe88090df203b443e882104d60a6c4df800700de26cc53d851314fa1e74595946f05cf14f435c429b8df221f407382dd21aa405c53490f10a2621dc1a78d21057221a42f788f3136e170c342861684d7000c3fe880910fa2a3c94e80e712a22a9c3b78473101e3b1421a8da50bfe17cc30b92610b7610220b3c00f02de009431a83dc81db000c007887d10422af455a8aaf15721be440487fd155a3954076876f101e10d452685ff04862cac8bd8aa881db2ab42728a79138e18643978a9101da3b6c87085010b4e25bc4b8910f1bae090c28a92570bda08649f485ca808301042e14053884212e2007c00305ce1be4404800f00a62be45408b0115ea042c418835115aa234c0038ac3199e27340d982a70f3a11241cf8a990d661f3c47788ff1942487c0ee816680a7000c007805313c609ac59040538006003c173880905360b745349017062e039c029835118960ddc15c9208862f2a0c462831680a7234c80b8a6905ba202486a830f00a635643db906711322b9c34283179fe6324c134430f91a6202437c876d0bc6377c5db8ced067a01f435981dd0e4e1a541fd429b80062c34547936b02160a6c9be8cc48537000c54780e706a2000c6508f15154e2d74579400f85ce271c55a8aaf14f22ac40fc810b0c4e043c6828501001e1a7c7b78aa9053604941818d5119850a6e37c8809054e1acc469879d05360f32173cab915fa05bc012889b05ba104c20a86690d0a170c173826b950e2c142f4810b04d50b9e545804181ce43c447986130bf6010216fc65f13aa235a0e1ca3b157d05be0018b2c8277058c34b90290d65014e0018c7d14d24c840498a97202e016c808821b0b86028c60082f50fb1010643489f306aa0d5c261400386f2000a00eca7b1ae62b12001c01d19360074001868b05be010455180531639049e17c801703ae129a029d14723362bf455c8acd043617ac5b08e770c420ffc029837c8127302410d883e808300748a38041079e2c2404983cf140d024e16f801c808300740498041000623243bd84fb0fba180409d81c28127) (ReplayFast.packedGroup 6 0x994210921f0f221474406837284cb144c1328623067a18a228dc5f70a350c6633e85eb195e01ba132c513043a188c274854b0c52099417c880d063118be2618007158518ae0518a691a623fcc111846a8c4f19f465b806e821308745e587ad0f561e4440882b50a9a10840844623843a0f8c29e854d06d61b32057c0af1571187655c834b14762b7a30ac49f1581182604f880b0c7d0e8640083930896118c1d044999b9a1f62245c25b102a119415a90ae87331be443e83990ec2122c24c926105f2033a001c0030c11171600185c487af000c1eb422d800608b200dc00300350ece00183b2857f000c15f460180063b422fdc0030d8914b6001852c8bf3000c35e45f780064df22f9c00320e9177e0018c628bb7000c93645cf800617ca2d9c003253916a6001936a8b4f000c8bf45a380062dd22c1c00320a915fe0018c908aeb000c4ff457380063caa2b1c0031355154e0018b568a93000c4d645458006515a2a0c0031ab9149e00188528a43000c8c944438006110a28dc0031c0d13f600192f089f7000c7c344f980064e7a277c003278d13ae001939889cf000c81d44dd800627d21dfc003077d13660018ae2899b000c55e44cb80062a3a261c003160113060018b2e8973000c593449780062bca24ac0031619111e001844688e7000c3fa445380062c82222c0030fd510ce0018aa6882f000c56841d58f8a0752204ccad168616340038a3b1e76221418e88710fb225a44bc898d123a1f1c0328a7505aa1a240e6914f01f90f662c18253116a0e821abc8d306ad0f3e6498eac870b08741f68f7105f218a42a683e286e718a41f140b59a2a02f43728d9b06e600d422c8a410efe02d21b9c6e5049e345432a808d0822251c6c4889c86bf279c4d94357a5d218fc2f082b5243e25621aac6a708c622ea197c32f080e27c2197c1f30dca093c447831788b627a2042c8d31cc2215c42c85dd01090c2e0388e830b850bf61a98be085ef0da441942f58f7e1a0444c42db8656214422a807484e70a54123c6d11a99070e96082dd000e070a0f1c00315c62b449cc835307ee325475a837f132e0bdc51b894121920cba00ac4550029076637c88090f5a1db42f1804d10b60c2c8d441d395c247d451d41598e5e018208bc5f10d42447460080a30f3e0582084c0cf002d02e62f886a1141900ae69e87b911360604628922d0d0204242e580b9179e00aa084cd3d0d0231443dc82d3059e1c3c416886310ca1b9c848802b105e25a44738bcd0aba393c1d083a5116a3a0206ec1dd00a502e62e58a5712620d6422d917b1e02166412a408b98a206043dc808b10ca1ba4848802b122e24e44a689790d1201a4150841708b606547b340b788b60b6a033c04b00cd029e69e87b91136060491680b30d02029c52b85c310a22f3c3ec40a785a60c9c389883504f214e46ea408b83021c3c5dd82d31b59021619e801680cf172c32f891f121632c4077404d8bc61db442b402b90e20e4c5f18f38801f00ac57c800f15fe000c5808aaf168a2b543dc89d71a7a001c80b889b158610540d98a990d823e5c84582f51b5a172c2e1886310ca1b9c51a922d10e2259c650855d01721a9c32e402b8056013455a800315b62c844f189b2809b003c015804d000646b461d80a700ce2d1483a4067a02e2b8459280bd0dca093c529404d809a019c001802b009a1cbc00789f5165e2b8c5b0888910a24df41a8904f1926302c14087d9011a170c49a8fa904a901360018abd001e2aec3dc802b1556271c69e86850d0e285c42885cb06061ddc45c8ab10fee21f431a8273155900ae0018471001e02140158109016e278c5908aeb163e2c6c25d8d3914d2433428788b90cbe01ac3a285cb035a23b44c589231962022c4bf89af2906094c2a0850901ba0132045c8b9035a022c8ad82fd10661cec39f850b122239c205bc02b010a003c05b41098006003c015808508e214cc05b89e316422c7c58d8a69219a143c25d8bd70b9622dc0d6810912fe26bca4187770e7e20cc7fd824d03a50426045915b003102de03380a7800630ec7688b2714c222e460f88b70dca06b42d883068057000c238800f00562c8405b808515d629a458f90cd13c6143c2e5891f1962001c56480a70c32314464994830726173c91688b7106620ac2b581d30f6e00940b48117150d029e0018b21001e29a458f90cd13c62c14017c5e918a20dda015c00f016e0214015802f00ce000c43e8b2d165e1be41a881090a260e0c2b5887715a20dac29e86490c5d00be001800f0056019c579929d165e4dac08493e9005e056403480a6816f000c042800f016e2c8458f8a6900062c844f190cd0a1e31442e587771fe105de2f4881702ee3a341bb40b7810a18d405b410980062ee40dd86210bd62cbc1ec922d0152324c1a88e4303b21f6443485fb172502de00785330e5e019c00182cd165e0e1458640858006003c2388abd138e2ad455d87b902122ab42728d3d0d0a1a1c65490671dee226c37486e705a61dcc2e585c314ae271449b8fed010a02e405b82a115623414061897f147d04260018533156a2af40078abb0f72271c69e86850d0e1c7c31a8ab101db314444d810f102e0ddc3ec82cf12de314a033d01700ce00ac18b406790ca019a057c06302dd019e43186e90dce016c1b94041882a3b8a007c041155e))) (q (q (ReplayFast.packedGroup 6 0xd04119839b173a1cb204fc1630ae21d8c378829507ce21b428b84d117fa47743e5822903b101760f2818d0ec62e2c08e812f00ba1594359813b0fda027c0f18016825f1d8c43685171916067a02ec11d00ba1d8c2b78144823b2e2c3b186f10bc604bc0e1811c825f21b4248812e823b178c5c587630de208f402a848317fa0dcc170807d02ba1b3c08e85bc847b2e2c11e80170676222c3e587ed0fbe10da11ed2030ade15b412c844c83cb06343b186f103ca026c2b881630c86067c0f7c29507c6159434c419f8e3a067a0f2c7631716190c09d809f002e04bc02e85650d661fb40f1c33710b21b6442d412f90da0ac428b405d97161bc43b18017027603640c68145025e0574367805d176a21bc3ad8da304020fca097c7630de21fb4097830905820cdc182886f088e0faa04fc18d0ec61bc404f85dd0ade067c0a281c385c21aca0cfc6f110da157a0a2c6f10b7a102c0ae869882772e2c0c687630e3a04ec00b825b06760f943f68bb50aca1b3a09dc7630bba15bc09d86470d6504ee3b187a70b7a05743f6411d8ade15da06cc18d028a03640eb857108ce058c09d81c5023a0daa06cc8d30ec62e2c06c81dd033d0516469818d0ec61bc40ef864301b2070c2a881450d65070e0b18571052a0f1c1f3886d0802017206cc8d30ec62e2c06c819f8fda215c42c85e11a490366469856508421a5433940b191a6036490f80b0831b1d8c378887d0ad6144c624818d0a22067c0b182950b26159440487cb0f21067e3b186f1075e08f20c6c7630de23124289856b0c6a21f489f801702c60a541f185650d664cb43f6947480c7014c00787031042018c2668aa9031a067c5559419089e2ac426689c7155e231444d8a411749067e00780e11571063630c863914f204e6554919b08b63c040c6406380a61cbc4108063033e04e426c8495082e13ac0f1888506fe0c7c521419f80a6018c31c81390996136420b83f706a632ac261413980a6070c031c00f01c205bc00780e100c503a664980a9172103863b1820f0f964ebc0f240538272003c02989c7155e133455b80e9156207e49f080a301c22aac18e846b081e226c1818cc081d3014c09c800f033e2ae2070c1091571014e070816f00a6038456f840d068e1872070c0530272003c37987cb043a0cb4382801701c2279c25c8add195a19e451d829508922f2c28b40e1801e1f2c09c832d0de61c1400b819900a6067c41080e109ba136426184951e760c743d087b10fb225f44ba88e901d2125c15f8dfb0baa14ec26b8a5e81d3136428d85330986099c3218051099615042778f330b121a32070c703059607bc0708a69059a1f2c19686f30e0a005c2b8821d0ef61c742de86b3058603a20f7c703059607bc07042cb9042275c56a840915e9038616689b314d20b3456b8a9510d603820f7c7790bc61f2c196924d002e15c4321821d059a07bc51d8cad089219e45e5851707bd07be56b8a7d1da62fda0cfc7cb043a1bcc2b585130b7a0f8c2b286b30a7a1e44157836b0fee4d9a029c139001e0424591800f02720424029819f03de099657e82cd15462bbc24f8b0883df04e4007810902de003c09c810900a6190c02a819f0ef2178c2998afd11a61c0c2958aa306422c2454585e9118a33c45fb867909aa32e42ac81050a02126c7d793730d3e0ba439387ec82131bcc3e5821d065a0be40848bcb1cc2145c14a81a38aa21234359419f88e204e400786350346067c31c805302de29a4990852b06a20dec2098aa315de2a2c10d81690b96247c658405381b21dec029921f0aca1fb434e41a395fa067e37987cb04c904e641086490272067c00d86450999067e007819f099a12e42618497092a16a420b82bf1bf63b940b78d0f09b61aac20b84dd08ba193c438843307fe172a0cfc8210cb2271c5578ab715522ac40fc8aad27c21174462850b1e76028c6b187a110e21ec41bb81ef123625d420281a30baa226c29d82cb09ae17041e941398c92197400d84cd09b2130c20b84eb07ee04e475a401ba832006c4e38aaf156e2aac5548ab103f2113c520889b08ba33041bb401b800e506455f8acb13962b1456188c500363cec44d868714a60b541688d111906067c18e8a2a8cbb003c32e816f0c97234c3bc85e30f96152c33881d70ae20d0c325465d91a6003c3bc85e30cb2271c5578ab715522ac40fc93e10146117423582c30d662ae42a581d70ae21b8232cc00725ae2b2c4e58ac50c562b0a325c6b30dc1192600787031042192432c94190c96271c5578aab1552113c5208bf511361a145d2464b904219243258659899a078c133851a8627113c189845d1721192e3248007179226cc55f46498c922ae4324816f00c6192600786350c962adc55486491f122a42324c77b0c91192e007864b0972105c263864f8f96234c3bd916f0fee13e445c464b801e1f2c31a88d30e062084324877b0c5e001c5348bc915962b04549864b0cf21acc44e889905860d0c1fa8c310db612a466a844910ce2de2325c77b0f961bcc289856b0dea102c2de932d0e56287c3d6880d1082309a324c7cb0de630147cd46458972136424b8495082e13ac0f182bf08ba22141bf8f3b197a09bc523463b8ae23982263cf890865014e1a280d911a6487c26387ed03ba1a54029454b8f9602121b9c20f143e3b5a132c513043a) (ReplayFast.packedGroup 6 0x2aa2014c2651645006e031802900361cbc029882101c202c407f40e1892a17dc41440b1824620841358bda80c700a400d872f00a6208407f806300a6006c00780b106e605bc091882104d62bf2031c02900361cbc029882101fe048c07092c100c603e207fc11701fd0386007801b01c2014c091882102de018e1358063155d03fe1d1849515622a0c1598af481f320a424a409b8c5e2aba02fd11d19a500a6007801b00a6017c07c863901fe21f43b18a13024a18d404d86f110424c8401487f70eb23f6c5d14029917217dc18c802881ff003c00d805300be03e431c87630d6e18d402b812f07720ea404d81330f961fb43ef8e1f02761fdc41e80ff053a1c842bc413b82aa17fc21a836b023236bc0c8828a8267015c1dc83a90bfe21f409987f7101203fc2928cff0c66402c2dc8ed91b9208341f785f907ea435c5ed40ff8bfe0dac08c815f1b5e03fc0c5871682671d8c43e86f1086a1d64407836b02be04cc08c8daf01fe01e427b8d5e825f003c00d805f0ec621f437892c30eb2090c960851881f3003c3b1874b10fa1bc45c5801712920ac460b8435227e0b0400787630de203e43ef84f71d4903e6007876310b610ac6af405f80a6006c00786350e06208402f89c7099a2ab4557867d0bd6184444e817d19aa03e444c405f801e017c35b81d70136234c3b1874b025e19bc31c8a1306e615ec1cf812707ea108490f85e11c0a04ec3f6861e8277227426190bd099504be007882101c2018c0b7411d81ce184c8c08d2080bf234c3b1874b10fa1bc400b89490562322489f842b1d49006e029800f0e06208400d81450276027c08e818d195a19f402f840d195a226c09e86810d063d1c7fd831d00e225544b785c30812175416a8a75025e2b9a09ec40d108a32b45a18347179e0c740388681123a04f42e1413b828a006c029800f0e0614cc0a484cd156e2aac5578ab10cfa1a84462882919f23ebc22b8459027505260a484dd0972136424a84c30d4220a479d85c5116e115c22c850d0e6220bc1479208829320840c68149104206347a1870310422bd44eb8408831b273c18c8ad482933d0c57d41478b16103c61841458036014c31a8145138e133455b8aab155a0c7455790d7087a103c1854145803605144f384b915ba4ac451d41458c6a006c029814509b2125c7fd831d179e20bc31c84cb09b22f3c7fd84dd0bee331445d835102061d4c1ec4145801e1c0c41086391ff64c8418c8a8115aa2b941d9874f081a2d0c18e86810fb20c2c4aa896f1a220b542ea812f870204ac27640dd8cfa17ac44e8899081e104418e8ffb179e017618588710b16160448b8d5680532b544eb89b28037006c029800f0052133455b80dd15621e5c02e8aac81bb133431a8aad138e11c41e48639155e29e42f590d7127a10f406cc9f3143100a6029882101b200a404f805f01ba1e5c4e9862715c903764ed831915e9017e4f38afb0c4e2c1a014c0d908e2006c029800f0e0600a40cc866f0d6e18e402f84cb09ba125c21984c301ce17ac65790310cfe135c19080dd02d1017e007866f03ae234c3818821108a4c8418c812f00be33ea097cae515322a0444e88990826071c618405f88ce075c46985e1243e1a42014c0d908e2014c00787030052137424b84c30bd606ec31c84cb01ce40c426b805f086605a402583211f62067406ec1cf028e0a3c490405f8ef604ba014c0d90036014c31c8029151200cc57d4029a642003c01488d31042017c06e87cb0c120c6418d8ae515324e8476f8a8081bb3984469801705f20cf406e87ed06ad017e02f8afc805320840d9867d0bd61844014828881b3234c029800f0bc61de406c84b90c6a1254350816f0f9611bc07187f71fca140425284d50c8613ba06cc00f0036014c02ec05d0c6a119c007866f03ae1de446980af21ae24f41fa87b70952038c1a18ff51c1e033c11c84f10e5902be4698af515fa1a843e58d2701c5017631a87790a9614cc4698afd127a1edc1748b988037017400d819900a6036405784dd099a12e426c84eb06a61d4c65e82fd0ac611747fd81e702920bb2057c0d900ba014c0078703104205144e380ae828b001c06cc05d262a105a02ec053001e1c0c410805d138e13345548aaf0cfa31845588635155a10f444c80d91139017600d84710332014c007870300ba0d4c00384dd0972130c2f58145092e1e5c8a184950dda06ec0a386390995051e07390311a420dec27082d30b961ad448f892d039e05a41104145800e234c31a8495097213740b787cb08de038c21987f710390176410805d082d04ee79d850d057904be2a5816e823b2adc55687971561027e25c84950f2e125a00dc053001e1c0c410801b013e271c2668aa9015f2aac2278bf514821a045d28bc2813f006c029809f09ba12e426c841709d60d4c2a981471ff6117475a865302920dd200dc01b00a6003c3818821015e271c2668aa9155a2abc21e893d21ae03662028407186102be007809f0972105c0b7854b0ef6131a04fc0531042018e003805d93960c64561401b80ba18d4029801b092a13ac414405d801e1de42a580ae80a7003c02987630de2018c0c681e500ba15c40b1809f025e07ba04fc1630ae2027400780d9031a178c04f86790aa215943598541113a1fb41fa8e470a2e0f8c08e805503b2120c2bb411d8ec6)) (q (ReplayFast.packedGroup 6 0x143c0678a91009603940b481390b961a1c0cfcc77113904e63e0832711360b4c72e40e5806a35d2067c01b0002003c31c8619032229e409c8011155e143c62882dd0de211c413381a3116e22e40cf81ad089205b434380e5120a2ae444e86170b4a08a4245903f07ea135400b83bb019d068e000887d0fee2ae4467879d08461f5c359419f98a203d405841918c7218d42898011219a001c16e8001001e11c40968c9318a232940c8809b0016247c1c98871196222dc1b487a310661edc0cf81a9021a2a2c0d18272835329fc1da8cd11895067e53d810d158106465408a9915ca063602581690b9605ce3df85d11132162476d4169872621c47dd88b6825b0b74133800708e205a409681b282d32b0c096cc9318a23294005412581d20042044c5ad011103a68668845186e31446498082806719f42f5922d0cae026c6288c9310e1004600d8abb002218e4546803315fd004600d8abb06a227bc000800f10fa186423886350a2615ac5788639151a2bfc00880e901ce29a4209846108c6312c0b487450b96248c438810d19622f8c552812d0ed204043198501024905a634284b0824b0834381853b09aa12d4270872d024a1edc0f588990c0e08520afc76910fa176440788cf086a033c93040d98bd6435c06c893c828b3d6445d410d81ce080c0b440fb923e32c445b88bb025a06a41c940c9892a1cbc29984c30b8a12f47f94083a45a0bd465f400ba19a057a000c001001610cc00d84b9099a020c26584dd0c0222dc45c81ad06a2093445f898701f6388a005c0010106132c0058495003612e426684dd0c0214b445b81ad021602a470c8de10e6a0322005c2670036000425c84cd010611c430c86010152386445c84cd099622dc0d6800f0e06006c26084dd098617e40fa827f05a624141108be3125625140054083803600040418433097213743008639103a1252041c00f0106006c00086010c72125445b86a1026605ba041c0010036014e26084b909f22f5a005d3fb066620ca000c00108e2006c04189c7156e3cd45eb88b7035a014c17a922d1a623864438882f140a25a407a800b0b96347c34186eb113a15740b9865a801734c43ec896f128221c44b4882f1c32281417a815506661a0c419889d0ba605cc129865b0016157207ac7c10eca20b2029c083156e00045eb801b1e6a22dc0d689c700a603d435493731a623864438882f11b200e42fa810d052d03d65eb88b7035a03d45488d310eb903d65eb8ab9116e2abc28781ad138e003c2388267026629e4698890517c6093c9fd886313e602c2041c0f50002051404180f5160e00041a88b67031a2a844358c5117fe06420c6c001001e03d41a88b6701062c1c029801b033e22dc35586a918a206348668eac833f0d44583933110021ffc0998a89219a348c0c8cdcd1d5a06364628afa83170abc35940f58106000407a884505ea43343fc8bd70dbe48b445b81ad13b60ef207ac0f50002020c007870308e21fe41a88bc7031620740a48af48317433454c89c3153629a42879373031503d607a800083171ad432f892d051e482437684c504420df207ac267219a11c43fc83511a6232945e380b10f7e143c44c8ba11055020e000808301ea05161a882f5245a2d9c8668c51079d03d60418001108a433417a87f9245a22dc35383511a622f1c65f40c5a19a0312041c61900a6003c000801b01ea279c0a28aa110d631446528c931722112459186f315f6143c04d8ead07260da42d2882b0f6e510c28e853d06d6487c1f5808307d905e620f87e11c1e11320a2c0f506a2279c30c800108e2099c0a2817915f6105420980e908c611840afc50f01360e4c058414581ea014c0078133164503d600080f50c3211c43fc8bd7116e05140a4cbd70ff222dc0d690cd0a1e29a41a88461178e24145988154828b06b49d0898708c2241207ac00100a6099c86684710366143c53480c586a22f1c0aa409ba19a143c53485ca80a7014c00081490136001c5e48acb15262b143fc881c8137052400080c5028a0bd48cd800716ce43345e48ac50cbe17c407a809a818b099c0008471028a466c0628b67219a2f2479d909102aa1fe462886d50b0d05260008149000e43345e48acb1526057c42282f50b96466c1268b791c4606a47fd8c5110e1057e0038acb152618643fc8bd7116e06b41268c510e5105260008267029205148cd847105ea2d9c8668bc902ab1fe462880b08293099c30c800108e20514062d19b00362d9c8668bc918a24f4464987f9120a03140584145800e2b2a09ec2950dea005a000c01b027a2a345928abb00022a944f78aff01ce0c841a8824d217234c4711898710e2040c47a8a28827b006c5928abb13de18e45858aff25be18aa000c26700362aec5928471000e2b3c09e81b300362aec4f78a69151a003c38183511a62324c66680010436052465f40019896324c698835114d2039c0a28c2b100616c400088630bde17b43a08251130a0882000ca6901ce32bc30988690d0a00042c741499006093c70c88630dd604943428cae828b1e84417892311da1c6c78b413d80362aec0038acf001e27bc0d9831902772ca4099c3b703be1e943eb903f0d661084078412f8d56117c45d41258d6a197c4968221229e235a07fc5130da502c62e58a6b05ed018e29684b880a7006c55b8abb1d7e) (q (ReplayFast.packedGroup 6 0x3fe9e2853e81f700543728d9b187611c41168ac321d203ec44c889b0d0e295a07ec01521ae0c3486a40fb800200543db86e50c6a2b042728bab0c7229ec02b80fb15260f741a281b50806186a07dc21313761b1c87040e9a1222412073c3fd17ea290434281f31d6a32544cb8c3f08f503462f5867d21aa352406f802281931edc0128e6110b903163728d9b1132226c67584070e0e137c2e1871f0d75029625c84530dca105c26e861908ba093c1ac8e4322f6424443482510859026e18b832f1ff64f4c1ac845b22f60bc43a980d0806705d46e9401b845a2b2c4e58ac9104202d200ac36f0001003e632800b90a20dda000c00b001e2ac400d8abb00022aac42884cd138e2abc0fc8c6518060dda007c00100162aac00d8abb001e2a441958851099a271c30c83031482470460588bb08fe00d400a400f8036002c55d80011556214426689c7001e2ac44428bff10e20c0c3f98aae801f00cc005801b0002003c3b48abb1556214426689c70c3221f418188b91482470460588bb0fee233c2ec880f24c2066400ac0831209002e00584c30002006c00a8495098213641a88ff318ea0a045ff84551df6413c59f8c7500661cbc5ff8851209e41cc41740158016000426c845506a200cc43e84c30036130426e800f0de20a048648c931172413c3fb83930486305c2e587611dda125a005c00b001e1c0c019872f002901fe42880828017006c0008ae101d2000400d8ae1139e2b5404d891f06a22d9c007803318a2324c3bb800b15ae099c28981fd15a6043408840338002006c05280c900fe039c56e89cf1dea2b54019881d118a29a406240e780fe032407380a48067000456e8ad500660522073d06106bd01fe06480a5003627bc03f40c98002006c031c5f700c50296000801b136901fe000801b03a500660569023003101a620f88f680a3154437987d50a3a0cb435640138aa21f5400940418ad61bcc013807b0b9a1f5c29e854d05f205e2013c5130ad61acc07f8748802314f42054007a8fe0e62000c00700361304266800108e2004421988dd008212545ff8c9318a221c44b484c30b52009c0288068804f12547f98bff1926314441789630e5e125c25e8cc9004d01a61a880a5129a01fc0348fbf218e138420c88350a8609bc699407f814a25e426e85cb0d1a0c9c10b8cf9108e09e429c8834804f12541a880a517fe324c628882f12c621c44a687d909ba1cbc29980c9004e01a47df852f083220ac41a8d33116a01fa052d0c31dc5009e01383270b95010600384c300361304008843318a2133464988dd08e218d431c8497099617e402581f5042e05a463b894d08310046000800f000e006c26084cd0e5e099c1a88011092a130c904810f102e3144438808d12d224d4052841702de01043218133092e014641482eb087a03f2020c5f90afe07ac12a4011800e133400d84c106a2137431a8497192631442618011245a06ec21e88710b9618e426585f905a632aa008c0070002003c31a84970986006c2608c51099a324c30c83510ed22e4422484f90c72132c2fc8cab041a0fd40af87f7116e24145f187a30b6245f429d400780a2001c008801b0082271c55d8ab114f22a4409680ad8272012c0568c77113a05ec0bf8c7a80830004008800700a2003c238804101ce0dc45ff90cd26421bc4299876706a2324c62888710fb2026c48e8a811532389c1f48ccf1a46090c6588e33026209b400c40e7a642003c5418a9b15ea0d446498c51194a04ec04d80e71896143c3b3887101f6239408e87b70f4502b65ff804b02e602b42e58124827743349908a8315ce2a6c1a890b918a232940c64125872621c445c915b031102b6355814480a3000400786f1002201440928ab10d4222dc3fb8ab9015a2aba092c05101d20144000801100360562028c1df000e00040078011003601444e38abb15622a445ff8c511b9a1f640fc8aaf27c214c41bb8aa905861f047da86b311361fdc55c83f5024904b60fc8aaf118a4f840bb80a98f8203b2028c1df000e000400780110036237402890cd186e0d446498c51194a02a400d932526ae4b5c1bb40a981522ffc438809b16ce172c2be87bf243e226433c858510561fdc57e81258f3a03c481f40a998a2324c000800f0de22bd45c8809b08920e4c1b48871116e20ac2d2869f0f6e2c24384938d00f614f40bc4051802201061a8801b161627bc96f8aff00823fcc08782231e0211aa003c011000e02a400d8abb156229e45ff89c70002099c397847118a23734085808d105e24d40288aad0a0600e41d2825503e24824557405180362aec6288bff1b9a1f6448e88e9021614cc0288aaf02624f8465840a9800e004405440d9961635cc54640a9825a000400787690de2006c4f78b0b151a0d440858c93199e02a46918ccd1c46090c71988b70d5221c42e588c515fd001e008801b000e271c55d8ab117fe31446e687b112da036417a80b310520bac07e40d98036001c55d8011001e2ac46288bff1b9a1e8448d882f179a099c13e8aa902662ae2003c011025a0004397801b1616045c00d800f000e04ec56740cfa7c20dda008c0110c72033c09289c714f203645488c510c6a2ab4025813901ca020c341819e81b329e44e3847101660bd455480d90365049609280cf8c72004431a82dd03222ab453c8aaf18a2) (ReplayFast.packedGroup 6 0x1cbc3fe864324764adc17f8a431b9a084207dc0010076004c1ce80fb00bd04962ed867d1a7d03ee01d85e300261db4410872f0ffa0e6c1a08e450d3e049435980fa824b045c071828681f70e6c1a088090df21b443d687ab01f63c6428e8a4d00fa21b43aa40fb9716492c00b40e38bb619f45618ff715e9025635985710cd9017e0128d00809b00043b686f1289e2ff403e856500bd00ee00080130c8618d42f1876d009a1bc408a944f17fa015403e848300761edc44c86790e4e1a7c02f867d0a9d017e000876d0de2513c5fe807d03ba18d446981110d2a2e2c00b833d012900ee000876d0de2513c5fe807d247e00ec0ee88d301c6272476c87f7045e0e2c0a9819700be1aca026c0130c86013431a80250cd2226c33c83f501f60154090927d022104863b68b8b1392377c273833d068601f400b859f0bad044646981d70ae20f32086c21914ad03ee0008b5d0d6231b2026c63511a62024187804d0f6e23bc44c81dd0cf219f41e69081158503ae00a90d70cfa226416b85eb157e3194308874500d624344b683d101d503a65678bf515c103762f58662819f27bc0378afe818b272c5678ac30a1e03f2048d28f0001014e0378a8080372f0c2ed40138026014c25c84eb0a5a00040298013003613ec608816e80a70314029809113ce2b2c0598b2481230244062c05300264b040628acb15ba0d6441081fa818b004c96080530036031406e88210e06033a062c01b00264b0406280dd80022afc1ac8b79152a304456f40cf889e0ff406790d717862fd44eb80e8818b014c4e580dd1585014e02980130aea014c048c0132582155400d870317ae2b3c4f7810c80ef43f4370405380a62b2c1ac8afb00264b0441080c52476302c255405380a601dc1a6801300364b0c00087cb0de620443d58f4d10ee145c1178c4d0e4a1de4996407780a6004c960801b0de61f2c2b585130c3248ec7228c0b0fee201440887ad0f56241428e854d0332005c91482a90d660b6403e40538026006c3819395159a27ac0868ade8027004c0298013082e006c00084b9026e131a009c01301f601dc048845b10f1024603b801b022204c42a8807901210446000801301f601dc00d8125075608d491f81310242159482c935f1ed20a640888f4c824b02f40478125025e205c3658b251f122a92098c01300ee3062090c001003601f411b923f01f601dc1a686f3207e10e476e93d10d3e04841a4932d09ee4164a2181b9013a12da090c00100fa08dc76e86f30c8613c47a6932910ee268428b41118a7a182a087c0010a7a1982048c6f302221474048903f2885024604e856f01220f9a063cb290d962bf203bc00101f6004c00d8703104204dc03b83a3011e049433e8fe1127a435c063860e811f0b344eb40778002006c09b80fb00260d3405e808f024a17a401486f302421f2c03c8077021e313428b91df10ee04b629e8f4c8243000437987ed02420084626932d09ee165c2ce87ab0c760f1a090c0010de6145c088887700fa0d3c7a682370fe214f433c81bc811f000400988d3003604dc299864b0bc604945a387f705d202543db87ed067a22640ee85650e4e023c1fd40fb8c32004c0908317025a4f443528359168e3c047b380fb13f21f644178271020617ac29881f702c104b600081210026006c3818821026e04947f0867d21ae24f42f584050cae198a092c2e315f5048630c80bd002504765b585bc822301ec379903f0a3a477a087d32d054a13da07dc45b08510126000881b072d004e00a84710036004c5628ac3118a012449e803f21ad012656292d71586028c9f089cb15960124567809b01cb3144235404980022b144e58acb026e2a4c566864b0c29004e4e584711586004c33e90d7127a17ac16b84bf01f9004e000801b0c322b2c0728acf0ff22f5c45b8acd035a004c5608d31120a2f8c4c385091f7620cc1218a9300920c6c6ce401380021864009923f1a620f044828b31152503960008acb08e2208409b863515262b0431c8a7b009634c4064c24d01ca3f444c3812081371fe407a401f8cf2350a00dc01b0192026c00f8b1b26922f5c9a489e315922b6c06780fb269d04365eb8bf5019e03ee5e180e99982163461840d1958a2afc96b8ac318ca221423540cf889e290204dc01b0136032625c841708a612543728359134621a204dc0010036007c58d8ac9160a0d6422d8b7917ae2a7c58f834511a63dbc5438643210e48fc6308e430aa2178434f83c6803f006c00f809b003e006c3728c3b1b36345419780a4803f006c00f89e715962c1c57d810f06b2116c1c18240803f006c3728c3b1b363454127801f014b2b1496b80cf1585026e5658c61160d007e05e812f111e101c019889c80371864052801f00362c6c56d8ac915f20ff41ac90d70625006e052801f2582006c04d89e715ba039c57d409b814a007c00d86191876026a00dd2c11596272c55f801b1ed607445208fab0ca9007e30c801f16362b244f1809b813602f622d8359017a390a00fc619003e279c5658afb018a07cc06880b300dd0316565845b06b24f3405ecf01181603a200fc6190dca14d405e8c3b1a2a093c07d832f01fe031422d801e818b30ec05e832f018a00943db856b1a2a186431a863900ae032417780850332116c5c840c98002234c01283ab068a06d425688370191))))) (q (q (q (ReplayFast.packedGroup 6 0x2f54141400f8036003c0b4800f02be0076009872f013a2b3a00dc00f1042004c005801b0bd619f400e882100431cbc04e401d95822dec564401b80261cbc04e8ac2801f006c005801d00261be40108057011e02dc55f8acf15862b1456492d7142e003a05bc08f241a02dc784889b17863f747f6818115b62b5456b871f06ed02de2fe80b7163e4d2446d8ada816f1ee457f8ae10556039a02bc00105e621f428980568043006c005801d241a004c39782670042023c065919501a5008633c83bf0a2615ac2de840b28961b8431c90fc803b006c009872f003a00843db8283016e006c00580210f6e0a0c009872f04ce032c069c0151132226c0c08acf15822b0c564850f019b13943b94021803a006c009872f011e008405bc0b7019702f4097809d17fe1b2c57c80c786b20e0a05bc00b011e2b3c5608ac3232a2b1456483db1526138c28793e1036e09a2010c00100360074009800b0da21be41d58021016e19e42a885651132160c242919501b633c405e4021800221b443a85170042096411385290ec20e3c3fb83f527a6379c93c40b780020eac00986f9026200047a6853d021e10c40de401d8002002c00986f910fa144c05b801c81032dac2424057841221da00ec0010026144c43e801b00161be449783bb090e13fa00dc00b0026007404080570f6e23bc44d83f500360dc400088750aca076c07b8197072a16447758b9a8037000400d800b003a004c04080570f6e23bc44d846925820fd42b287d1018e0f0c9f18d8b0d3e0472063c00111de159437a946f0df2076c07b81970286031c010853d070e2e6c269840b072a0a7c280869f069e0f5421d40c791de055c00b88090a52056c12e874710961d6a02bc0010102004c00d801d0016202437c86d10f561eb44088bb51dd63d34100876110da015c06385bd26c61acc22182ad11420e5407983c2818f006c84e4057800220447a687ab0a3a1eb402b807d08860ab4065839481030004009800b10121be443e8513010202dea3782e7125d020600080b70025015e4088157275a056a00ec0010036004c40486f900161dbc234801d1c8a1a7c39e80570f6e23bc44d83f508820dc202bc8090ede1be439e886d0da21eac3d68811176a221c661825b1e32005c1a08ced0b760e6c36c85bc803b1dbc40486f910fa144c1468435227e203c9308629023216ec0e286d70b79006e00d8057003a23bc066800b06e10076000801b0016004c02b880910421be43d587ad102214745da8eeb04023d3491f801d0ec221b41ca80db16d6004c39793e30d3e16f433c809d2699015e000800b00260eac3b78345178248fc06387d1034e015c94c92911e322e6c29e8080818f20245f9401b8026006c06387b71132000433c88ef10120c8c469856b03ba212437040cda3de0002063c0010026144c43e8809016f1be4408892e813b0d6405b401d800248fc1d6839701e603dc1b6401b8002144c43e88090df21dbc89f880f1d8a10d49308f4d023216ec066400b8036007404e80d3011e4d0c57e868700161b7458492db18021aac063409d8002034c00981150ece1bc400e801b10fa147c60b8b83013a172408d8f4d174e394459991270c7a0f0a069c013022a007406986350746038c44c87b7227a135409940d38002004c08a87670872006c00e80d32582047c4de808f028a1edc07d8f08828b000400981150ece1bc489e872509ea13c4117807d0a2e3bc40ad816d1b5e3ca4005c01b00162b3a08fc001003a004c08a92c101a6006c1ce843f0f6e40fc0b6808f1e12302c0058c51017a04bc3338d1c81a700043b3863701a6082208ac01d003618d490680e30291034e31e80d281f7007444c889b030214cc0058bc3080a2a5456b817715a9002e00e8abf15862b1496b8c030015007600d801d0f6e03ec3218899264219f401d40fb800200743db801b002605142228545022a190c44d83f5113206040a980fb023d054e3188000828b000400e87b7002605243b38115207e1f5c3ea89bd02da491431b811fa642226400d853302762b3c5618ac525ae1a14076401d8036004c321801d2642047c01d85eb0cfa19a430784d5227900ee01d8ac2823f000400e8643002605143788767022a44f439289bd09ea13c411b822f00fa145c778815b1b5e03ec726811f013a2e741f140fb90fa217a00ec6430036004c39786f902a64c8407d817300c202cc00e41738002006c009887d0a3e05cc3b38725045e217a0b9c01318d605a65619195127903ee000801b00261cbc08a863500c202cc07d415f816605666338f6682a7000400986f90c8605243b38115227a1c9421c89bd09ea13c4117807d0a2e39440ad8ef11b5e39342b285bc8293190c0a2c01b264218d407d813b817a04bc09d8bff0d963dbc540413b9ede2a3209cc87d0a3e31aa098c6f9026201ec3b5413180020eac91f838f021e089c118808081f7006c2998acf1586465456292d7118a4f84076405f8002145c1138298807702cc57f401b807604c400080130eda03ec4de803b03b2190c1e1805f0036357c89384d51ca20e8c071813280370094566801b2685017e000803b0026190c07d83c300aa07642f1876d00be1bc45fe81370906449c722807d0d66145c0ad866a826f0004378944e8267183c9b740fb807603ec098c7b71a0200ec96088210026) (ReplayFast.packedGroup 6 0x400581b30c86012424b85b30022130422984dd04ce0eb420e847102de01142f5843d0b9e4fa406d8397041a15cc77b89d50e5e1ef45288c510b9602c46eb87770ffe208c28a91ca808b190c24b8453008a12e430086391aee1482024c0110c86002c0d984710246012406780598cfa17ac00583c91a7a183c4f18aeb09c203f43e0893c80930044321800b0366099c024866925f21a1c06640498c86004400581b304ce11c409180450bbe30ec31c85a30bd230049f080a319aa01242858d3103c2026c0aa40458002107402288428043227444c82d700160f243e184e501f50046000800b075a107404e80370c8601643d48639092a004401040378002002c04e8821075a1074091864300b2077c46987a9094e112431c808f004201bc01b409d8002002c1d6841d0c05025e0008513083a0d8c1c240878c1e00b403740818002226c52c870e80cb1ddc54d4057902615345114049802a2c9458d850f09ca1ee41bc403d80021bd42a685650aa202041f1403b8002096404b40118b360042019c79715c90086000833d0686007435980cb26ea0f1a00ec56f07f5004e00083ab058d00460ef84c30282036c2e7400f810e0bfc76f81cc8017002c20b8013001e1304008802109f2007407c801518163fb418b87b112ca1e84491890d11721fdc438887d06b21bc424b917b1ece31ac12185011d0e10cc122803309b20cac03a8e9907f23be2019c0150c32137439784710c72132c02581031f223abc46c882709ae3be403280e6803b00cc24a8bff1fda04bc8bd8f670f42023448d893f003900ce000851310fa1bc42648c6a8043002c00784c10022105c26e801308a63fb427c83591c862d1c8bd8f672122302c3fb87a1011a20bc48d8935127e0074414849510fa1b0c3298a0503da0f5200ec359032a07b415082c900ca3dca008c00b0026004420b86f10c86132c7b781390929004600584170026004427c8b4722f620a40b787f70486035424a40118016003c2608453082e1374063400f80162084010841680170004009800f007a002c01d867d113200443db839d01d21efc86b82d70bd6195c059803301d5002e009800b001e00f400883bf003a226444d867907ea36fc00086f1021e48ec72287f70d3e01243d583e7081640fc0c281350a2d0126000851d28964cb43708b6f05f60dc200ec0010026003c01e80110f6e0e7400e9343034a2b3444b8afd1fc22b7c2278aa308f6265c23e8e9913de0b1200ec013001e00f4008801d022a48ec3e0808f1002034451280bd15aa4f84088403d802200f402481251131012600080130016003c3b1809d007a00443db839d1abe135493e81330bce0e8c1048ba6807b003c0058013013a00446808001001e002c00987631dde04dc00887b71abe4cb435985170f2a3912019c01101662afc54988510656408c5e780828023015c01987b71132034c0088acd02b200cc3db88990022226c01e8acd080a0604052403d8022015c59440118066015c0078013207e1f5c3ea8115011e0124008813b016d004600081dd0aca10c41d69245007a21d47a686c900210126000903f08621bc43b4804502d500ce02b8471006600ec33e90d711320b5c062867d0bd6195c059801c806701244f580570066226444d818100922b342028b29014b3fb408c8afc809300040058057001e004c1ce8033113601242028115011e007444c8181017a3fb407f81110b862b9454c93c5174216240048fe31cc501260008057001e004c1ce801d022a00cc44c867911360fd405b80a5075a03d402487f7045e204411f403380261cbc0198acd1c922d1c1ac80bd1b9a1aa457e895f18d21b2c0b0403380ae003c009801d0f7e1f0401988970172101c08a808f00ae00744fb80ff9fda03fc08cc11101790456000887d0a2615ac31b84c90c723d34319853d071104462f4837681ff3fb49e280ff208e126205cc001112e11c4007801313962b0c05c80fb0c6e13541738f4c8067015c0078013003a227433c810f011e02947f680bd025e2ffc3ec80330b8502960478c510149043e00085130ad618dc096840a81cf1c6c07740b780164c845678ac1152629ec0568ac4812b000405b87ed03ba234c2188763026e1acc777809501ce016406581110d2a005c19e84a908922f941e640b9802a2b0c01f8ac4816f1d8c378811480af004c007800b013a02dc02b80010026002c007809d016e1d8c77788210de21cbc3db872309aa1abc0cc927d021e0e8c30780b915e9043e00080e70ec61bc42ff810e816f0004007800b00261d8c77780e700b2027408c8899113619e41fa809501960dc204ac0e70ec61bc42b58511016e02541f3815b0fd90466009800b001e1d8c37887b7022b1c8c9968094821f132432040958ec61bc4391813711a61abc2b881d7012a381403e40fb802a2274186861681cf00043b186f1073a05ac11a820b1ed21fb2071c2430a021a3a04ec763026e20241078ed71f363c6488a83350c0a1d6a02bd27d1131003e0078025013a226402b80d38cfa00ea066c015004a2c7457e8aef1caa033202bc00f159a00941418057018e2c72065c00111a60eb43d481df067a0d0c34a84a7002e06fc2b88141078e03dc24e40b791a621f428891dd0bc2165437081d7139102764108057801e2b34010c021002500ee4eb803a8037)) (q (ReplayFast.packedGroup 6 0x4b720c4c639001200a42d1852718d217a451c881718ca22140bf87c110a211aa0bfcb1f164a1f14447414181b605020becde902a901fe5e7807e82f702f43db84fd004e0abc05c80a718e505e6027814282eb1edc12384fc82e72a5454c8aa103362a6a0b8caff15f6027c5eb40a78e020fc200ac015014d00ae00a802a82d700541b24167802a059a033c01500cd000613b800082d300543b94161862200020afc8430001056e332800082b30b940004157982200020aacfff0001054600a82a2829b05440004149887e00020a2cd610001050e1638000828330bc000413f93da000209ac135000100fe00a803e827750cc000413989260002099cef1000103ce079800081df0054077413185260002097ceef000104b67088000824b0e74000411f8382000208ec0150945046ea2a80008233005452b411589120002087c719000104369a8800081ff4d8c00040fba0b6000207cd177000103de8f8800081e3005450c40eb802a106a074d1630001039e8b2800081ab30b400040d3980e0002068c9810001033e07b800081972d2400040c7802a087a062c391000102f61b180008173109400040b7883a0002059c237000102c611a8000814b089c000409187560002027c3b1000100a6004804f005218e4070408b869a0042027c0091042048c0148639011601e2014c0010c86002c02780290de21d8ca2780911db2357c11786b30a2e4cb401b822b0d9e19da048c0010f961fb4213815d01ee04d481340298002190c0058363009e0244052834d0052004600080110a2e3582052c00100160d8c02780910012186405288b90fee02c45518b23117622e46058805120a06ac0e840b18de60a9c01340a5801611241a5800106c608748148026813f115456a409180020ec411a81510121026e00087cb0de61c1421c8f5080f305c456a405d98ca2f3c49e90d705ae17ac33e865700160f2422b92b11ff6017202cc6b3006d013e00a80090246013c26c84530986190c2d985f7181622e402c8bcf0bd6173c41493e906620c5448340598986125c31c85a916f6002c33c803702dd013e00080590c862084091800b009e026c44e88990cd20fd43db82d7013e1be440480a1180e1124414863900f22bd204fc123014a30ec04f40a580f22be204fc009024601e456a809395f62f3c049409b8012048c33e86830bb61a044eb8af9142e2f3c3a285c308aa315449188b9039a0e32027c0010016026c0058679006e2c7400a8009001619e401b802511362bf434281810506048c56f871f008632d450b8213054618e4027906708aa0cc204ec67d0bb61a044eb8a9915f22bec7b5824b0615013e047809d0e5e20840058679006e009444d818115fa1a1458e800902462b7c50b865f00d623b44d3804f08aa22e46058aa31fae201a04ec0010016027404dc89d0cd20fd410e809b006d027661d800b0cf200dc58e80251b4e2bf438f8bbb0e1e1c346cd86870a6e197a01bc00106c6087400880368137062c70840938822195202cc0090246099c02c809309ba136422984c30bd6190c24b85b316f64fa43098bcf0bee20a445c8c0b06620f8446f409380b22084043c123010e022e33e8078810f002456a84551052024a03cc5eb010d01660058059008a05ba02cc643001601140128267050619a457e8049963a010e00a8685113606043b9871f196a137c30682b905a6010c434404580020d8c148821d00221acc01bc517000a04f428e878e804315ac09f40118002087415b84e90e02458c3e7884e801300041d6800b06c6107400483911ffe50cc03d838f03fe155c07980210022077c022816e80230004010800b00120eb4a198363083a0e442ab80f309e61f7c3218d5f002218e404f402180020eb40058363083a00241c880db1ffe50cc03d838f03fe155c07980370042077c86a8afd008b000403c800b083a0d8c1c7903f22ba15a492a87f71b0d008600083ad00160d8c20e80090722155c07994330a2e077c2a882950ada0be40a6801680230004004800b083a0d8c7ff83ad28660e442ab80f309e61f7c6af807b071e07fc28b88770c720d32004c011008a008426e843308a6130426180090bd6190c24b85b3087a4fa40db8c510b9618e43bb8494801300040058011008a0084261845308660eb420e8643092e16cc0048da11e19002624b84c1098606dc26e800914b64fa431c85a880131eec2e88fb700110086008804508e2048c3218021019e016400a89d71532029c57c4021802a0004022800b002211c41e480490036008458f850f0116227444c86690f6e2864421817d220a0f2a045c021163a005400084710016004402280490d0e19e40108643163e31442878a9f15d6006c17981df075a10741b183c901e2022c44d8a5705863ed404d904b00fa21543fb8b1b048614743ac8d3504762282045c0010f6e1f044218b1b0f0a1424231948280430044022864308e2012400d80210115006e00d89ee8043005472a84e508e2002c1e480210d0e027401292f9014a32d204ec0151caa1394238800b079202743dc889b1dee02960868772813b000400a8e5508e2002c1e48aa5013a2c9442187b71136043477b409d89ca09343728bd1183a43a428289c48117274c5788d3d0f72143c343871f01da18e4573404993ae2be457f8d3d0f72226c00a808a808b) (ReplayFast.packedGroup 6 0x149c61d808d0cfa17ac86a803521ae22647e389f301be103c2c5806b0e8a0174283896d1236302c2d7408d807a008c043c00b017a144c043889b11320fd433c8423056a15ac05381590535021e0bd800a804700f41338821005230ec032867d0bd6435c44c82d700de00d486a8fc718ca037c2c58c3100460d6c84f406595aa2be405a8afa807b002c23881b3007a369c012800b0792226c61d86690d0e1a14032403d8016011400481b3012211c405e803500be04f400e86b3007a0be403440358cfa00d444c40758016002404880b700be087431192bf0195019608c8d9b1639013e0688345024e07744778608808b119415a813e806b17ac33e800b07922274018c60f05ae00b42c580fc805f002453e8d7315ad00a6022800a8013013c01a802f001200a426084d90246002c05e806502f210cc195803080cb00bc03284b8809f00d401780090052130400580bd00ea17dc219804f02862f5c25c4075801200bc26c802909820cac01a8123001602f403284b90c6e12542fb8c0b010d019601780090bee00a42964035805e002401484c109b2048c0328433065601d42a48d370b5600d424a808789b217dc4288a32806b002401784d90052130419581230c3200d4018c4d90bee00c201ac4d90bee214462a847f006a241203ac02f00ca10cc004802908a613043dd87bd0bee002401784d90052130419584dd00160f2474c8c9d01d50196004802f09b2019403a905f092901d6032802f0012130c2f5808704ce00a422984c109b2048c2fb8bcf10a248b45eb88b900ea023425c87f7065224b449a863510fa123c361408780ca00bc00480290982136409185f710a222e4412807480cb099c0048029005e114c26084d90246002c2fb885102de2f5c45c8c0b09721fdc0328087092a221441787a1098624ac5e68923218a112c0e6906f030e11fa043c00b0052002401784c102de17dc5eb84b911721fdc0328453017e125c261802720ce02e40a040658df202f43db817510220ce405081130a2e03cc6d7402f805e18e40048123001602f403283a3010e028c49e8c6915aa226417a868311360fd420787450b96248c0638af902aa033c54c40c7805e002403280a3127a2b5444c868318d2021c17a889b081e1d14491865f179a24ac2e585c30c720e8c09180c7019f33f41958d370b56114423f81cd033a1a8c31240c79136103c2478869214628d47278d8e814701940178639127a2bd200ac0151531019601780650d423154051406580ca1ee43db802f01ca18e40048123160a049456b82db1535028e03287bf005e18e4004800b0792176c56b8ad5007e2272032c02f0c7200240148262805f002c00480c7005e226433c863911360fd406780fb011e04ec287818101460524428840f0b96019467e832b0ffe05a41c9414987920464161807d00a22b7a067c15d019e076c0cb413b83022b5454c8205081e36b2017c0090c7203ec09d87c1011e05249f0802e82931edc07d80090c7203940058ad716121154428824703322e4209dc7c10f7e023c56a8af508aa21445ff8885148232fa07dc0a30e0618e40148009011e2b8457f91f5161603ec4628cc118ca30c2051c0a3029218e40148009011e28c43dc87c10275028e31c80290012031c047812315c22bfc55291f516164b7c58f80fb118a028c6608c65242609a487481508293052407d80c702e631a42f4889b102e430c28780a3031605cc00485e90146143c44d90c3102e002c1e48adb152a04640db83271f6a20d440088ae82e718e40048b0515ae276c54d8d3d06561a143438a1719fa34dc42887ff036205a6525818e829303ec063800915aa275c54c8af91132226c50b82050e0d03ee0638639001200a40918ae115fe2a944f78b0b1132231444d8687081e205c08887451496221418f8a70818f039400580bd009e050c13380fb02e6031c0a48c690bd2226c40b90c30a1e028c0c581490bd20024051850f1136430c40b800b07922b6c08c816918a20b3c272820682930394397863900122c1456b89db08aa226452086850fe6226c50b88b9126205a432f81490741031e0b980fb01ca002c05e804f0286099c31c800915aa275c57a8af9013e22642cc889b142e22e444287070726162449480c70e2505ce07d80e5001602f4027814304ce1cbc31c800900522b8457f89ef23ea2c2c58f88bb1482231444d86a9081e197c0b488b90956052626f803881f7039400580bd009e050c31c8009005228c407d87b90f82278c09dcadb160a11545208851022103ee005802901ca02f4027814302ea066451886390012048c57089ef23ea2c2c96f8b1f14821f140ea846b123e303a072c0290c72002407d813b011e05cc0728c031dea3ed207dc0fb0c7200a40a485a30a4e31a40c640fb801602f407d817c831b0024014850f01f6226c86185e91472205c051818b90a206ba0c4c1e90239052600580bd01f618e4004802915c227bc5928b0b11360fd4207841102aa221432a8b1e81f718e400480fb011e04ec3e0817301cb18e4047800900521c540a4814d27c21aac2f480e4829b089456b4149811e2bd457d89f9103904ee31c80290012023c5708aff154a2c948fa8b0b25be3194442831d064a11aa07dc1890f6e18e400580bd009e02c40a4813b029a03ec39580db09aa13cc99680f322ce))) (q (q (ReplayFast.packedGroup 6 0x114c25c86e50986137426083d70c0214b439c81ad0b620c1c60d40158016000405b80090996003c6b98015092900664698045016e024402740158002002c26180b7001e17ac22986e510d20d6c00484cb0c4243a426e8ffb1a620d54438814b11b219fc26f863502ce26ec24b400f817a08743288058800f060c4304001800e006c00780250cd2000433e801480030024012800725f20fd4007800b000200942388afd001e006400380250cd24be41fa80290302006c00583c90d0a04640218b1c803b02f47b8801d0b7900a60058679001221f428986350ad6008414a82f3289616f45ef802902ca1bf44418b9702c238b41e24029877e01da012c00f000e006c012802d002b2be400a8afe804b003c0048019000e002c05e8025078600a444d889907ea00bc28b855b018900be33c800b017a00bc09e82b51ee216d4142402f801600242de83df08162dac876851d01ee11ca014c00f004a002400383c300321be400580bd0f6e05d487686d102c600a444e83f508da128427482af0a2e0a6c06283e303261e32014c7b70cf200a435685170a3a03a4274402580160064011c04502be1edc44c8679027a007e05b8517056e13a4707859117ce0be2007c00f004a007c1338afd00762b7a007c0250012001c00f801b006a008c06c802f11363a0c00740358016006401586f9017a145c01a889b11320fd433c829b094209ec09e82b51ee216d43da4035801600640158517004a001c05e87b702ea43b4014889d07ea11b425082af0d660a6a015c6f9017a029412c8750804b007c00380090032006c00583c908e206cc048803500be00ac01292f90cd20604342811905a600f458e4043a5f20b4c33486850302009400d803d8e3e3bdc58480ed165100ae005804502be1edc44c80298cf204f200fc267003e2c743348007004a006c31a804315f9007e00f8267000e006400d872f010e00b457c802b15fd007e1338007003e4be433481810c6a033200fc00b003211c40d98035008a057c00f8422801f103c03f400587be0014606851d023d001e0078025113619a40c08283000e20840148afd0d0a2b7c20785cb12e200f4024800f15fa001c0148adf004a226c334868503020a0c00c8b1d0a66226c20785cb12c21cbc38f800915162a8c5848111102e115c18f88b908fe3f5c094812b085e030a024c00f004a0a0c334889b15fa1a140c0800700522b7c20785cb12e2208431a803d963a00245458aa301322bba014c00f004a19a4141826715fa0124007826715fa18d4014803b804a226c334818105061a14207865f1256115458e8009091e4d6a014c00715be003e003882100321cbc0048029264200ec016805315f22a6456a8117142e2f3c57a87fd15ca012c741803d1132226c34085cb0cbe247c48580ef08ea11e445c800f148500f63e1804b03aa197c4b8890b21c203bc3858e5d08ee274201dc01900161be440482a700b100a60048019000e20843978267264200a40168af915aa027c03c8a17148207ec3fe886506b60d74572913b023a0b7a003c471000e00ec01a8afc80770024003803b00aa0064012889b0cd2060433c828308e2002c1e4869715fa1a1408c82cf05a6048465a8a87153e3974575403b80120064012889b0cd20604141800b016e11c41e4876f012206cc01d80350d0a0464161810f16d6058c0b2811517161bec6fc82bb0eb2148c60a813e800f0064410872f00161be440482a7000e0164016811715e9001e01e801910120024238800b012e1ff40168ae513ae2a0454c80070f6e23bc44d889902da1a041248066800f1be405b80a10672001a01ec00b036600b403a4023805a28c200cc00b0032369c0128023001202f401e8b1d0786020201ec01908e22c7461d8da7004a002c1e488991136366c5dd81810231006601e8019005a149a00cc03d00b6168c29380690be600242fd802327c230ec00c8b251542300c056817680334f8418e8019142e0442034c03d00b6168c0058045016e028c33c813d0a2e383c27484490b2222e43fb8d3480333cec54f8b1f09760cac039801880b700f400580bd0a26016c013856b02f602e41578899014e19e46398423004201b414d405b801602f405b8045084619e444c87b7004e01a415782f9014e36aa01ec03d00b600240168065950235cc57a405b801600de10e803700b61aca01ec023007a30ec032809d1132227416b802d15aa024c57c406580160874013805b81720abc096403d9876002c0118097007a226444e87b705ae18d4011882100120bbc0168053010a2be457d8a9915ca06647fd804b18ee223a01ec00b012e11c4004867d0d021a0c4eb8a8115f22bec54c863515ca3dac033402d8bd619f400583c9006a22743078411081e00b486a88990b1601ac3a2896d1236380425980888047099c01e8023004a369c02d882115fa2c742f992f911321c3c208840f0d0a04740f4871f10d1016e0118da7004a00f413388991876226c58e806503021c7c02d8d9b0e1e06244344023807a099c004808d1876008c2fd85a30a4e17a49f080a30d0a042c2d390ff0be602d444d840f0cbe170c49589990072123c2868b1a816b00242fd8897110a11540e4817e8147149c9f085e91876002c1e48899113a3efc07882d7110a300452581111e0605fa046c03d0012002c1e480230bf6) (ReplayFast.packedGroup 6 0x400580b701aa10cc0b7824d06ce011400f8d7311a6125431a84971dbe0c6c31f860901ae3982002c0050026003400493210032001a006c00d00260014004800126421c0c410801b1d0600c457e401b80362b5200cc01d16510036009800500124c84238800d000f002400583c916522a2c57e82f5000d0036006800b017a0004238801310421d8c00d80210c6a04bc728401380260034000800b017a18dc00280092642006456f8b0916522bf41a58c510fe61dda00cc001001602f431b872f10422b7c0048a8b16120d2c085802f11720e9c17f8a42802700340058001017a18dc009800500322ca457e8b0927c217a4287800926422a2c5518c51015a02a40884019800a00340008009009a0252003d0d7127a001c078400580020034008872f00160064002802300c2083c3b18157101208047cd809b08561d6a011c00b07920bd400e8ad515ae435c01f893c803b00249908e83180601fa002c009001600141e180f9004e145c02886b301d201f40ae801c800b02f4058812504521f5481f851701d2057407f81451ee2001200cc001001a0044005800926420f2423880170032036417a802b0043002403240198046002a00bc0bd00261bc410787630f9620241008f9b02be1eac3ad864d166e16fa008c00b001202f47288ba7045203e408d82b704ba0f0c09c8017016e151c2748185026900360008009001602f4008801927024b3c006844906960d3458480b70d42032c0ae81530a2e18b40b2400d80320044000800b07924e04224834b08e200840068afd0cfa17ac86b893d000e195c0d280f08043002c00480b7019605745b58153021a0594359807d0ace008200cc0110002002400580bd00320d34621802901b2009438a86a1029900960058001017a00641a68c430052004400480d905ea0f2423880d5004a023c015d0d7127a0b5c07e4029817a145c08d82b704c2095c01580d501d211b200cc01100021c0c00c80290e2a1a9c352803305ea00d47418851005a2f5c02e809e806b1c54353800915aa3bd453e89cf01ea31440038082806727bc5708aff18ca00c633e90d7127a051c7e3402da5624704756402980320044000800b079211c406a80250cfa17ac86b80311279009657f8afb13ae27e49168bd718a2118c012882e8033186400880010012002c289802d00521c5434f8033264200d400c84490aaa2f5c3f98c0b10a22a240178870806b1bcc28e87d50fc6459c1f1856102c900ce0048b25151a2b848fa831d005e2e42016c02902e100ae37987d5109d00a600580410001009654c800915024e8468f8e190e7e1bac46b81030e69006607480bd01a60fac0ae934480230064015801115be00345918b0906963bec08588b90bca133a008c025001200ac00c8001001602f41a68029002100ae0128019000200ac016402f8012002c05e802e805b18644108001005a2b7c004800d001602f4591834b063a2e44017c997029e0fd406d815a805b0004381867d0bd6435c49e865705ae006c63280dc8057002400580bd006e00a686b83f50b8e056a012c02515f9009e03d80b301cd009600c8001004a1bcc3e5800900162bec5408ad515ea0c7479d803700160f2488e8829139a17c435087f7020a3e2c50440258002055c00c8009004a4c8457d8a8115320c749d0809f2426315483781d1117e21941ae81070f162d8c31a8ae4804b2b5400cc0010016035400c802500120034990802716462a8c584824d1a06207445a90da804f002c410847100020354012800d0c6a2bbc5918d311546012c06440258032002c23888210002006c00fc0970115006e004932100160f2433e85eb21ae01bc44c8fc713e6162c078401995fa0004005801915f6006c57a8109015e00ca00dc0010016035454c84711042025c7fd863515ca012c9d08d3106aa09d200cc009150100360048a8a800f17ac19f4001800205bc00084c30012132c00384d908a6137400684c110a2006c5e785eb245a18843ec8871003214cc19f80468037002c00080090996114c261800709b2003403184c110a2137400a84330656006c24a85a9102e22143ec8977003e294469b90c70d1a2dec023401f8396430c240401b8df202f443e8635004e0bcc05c82af1071005637c800b0bee00ac45c88bb0a2e1fdc34f829b0d6602e41578a230b6e04b2006c00109860024265800709b2114c26e800b104200dc2f58621001a045c25c84950df220243fe84970b664fa400a84331f2243842808971221e3df42e540158002130c00580370bd6001c00684b909b2208408b84950ffa16cc9f48453092e2dec5e784dd04ce17dc52183e11e01003600084c3000e1364229800b006e18842f58bcf104213743728d15049e01c43d8882f10d226544b2896d0036125400a8433001a007c46b845509be02ac3e48cea803f02ec31a85ce802b002c01b882104ce005200dc00b079220a406089cc802b136431084dd0bee0d6c1b080ab0cfe05aa003c00102de005400580010012132c00384c1001e0d546288d73245a1f6443884950c6a006600084c30bd60024265845309ba16cc2e793e901be2944180400f8df2011405e801f02be04f42d086b300ae0be2003c0150df2002c02280b700020024265880911a6003c00c800704be35cc24a8131221d005600084b9003600540b7401b8002)) (q (ReplayFast.packedGroup 3 0x360058005000e003c0b740038012001400080070de21d8c00685f711721fdc00980e110fa18d421a8f0f1746090c10680b10005004e0008005000e002426584c3001a17dc45c87f70ec604dc00580bd0c6e12540858b350d660e9c061886d052a038a006c00b002e05ba003c009000a132c26e8001001612e4003860107ae14b42fb846301aa10cc12688bf1a3e261c0d0873e800f002400284cb098612e426e8001001602f400384d90bee0c7462a802f1172302c417887102de1fdc379836702ae028419c8433049a484c5bc81d1117e436c432835d007204043c58495132212bc2ff895a800f002400284cb0972) (q (ReplayFast.packedGroup 1 0xbc45c8c0b0fee05bc4179079002212540708efb002a014401c83c301d201f425780f902660312006c009000a132c0038001001a35cc24a801102dd) (ReplayFast.packedGroup 0 0x8009001602f400284dd0996001c37880030982314400684d90bee))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2430839 : (runProg 6 (evenMask 217) (s2430839,get4 s2430839 0) p2430839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h27 h28 h44 h52 h53 h58 h59 h61 h63 h64 h91 h106 h108 h112 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2430839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z2815 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3943,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1487,(R u121 Z2107 121)⟩,⟨⟨(R u7 Z286 7),Z3052,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,(R Z4021 u106 106),Z983,Z983⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),Z2337⟩,⟨⟨Z474,Z3386,Z474,Z474⟩,⟨(R u7 Z1130 7),(R Z4121 u106 106),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z653 6),Z3750,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u6 Z1915 6),Z2689⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3961,Z868,Z868⟩,Z1510,Z2188⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3198,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4042,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1633,(R u63 Z2394 63)⟩,⟨⟨(R Z526 u91 91),Z3471,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1170,Z4151,Z1170,Z1170⟩,Z1783,Z2586⟩,⟨⟨(R u7 Z695 7),Z3820,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),(R u70 Z1951 70),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2891,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3982,Z897,Z897⟩,Z1530,(R u112 (R u108 Z2266 108) 112)⟩,⟨⟨(R u1 Z382 1),Z3301,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1056 u69 69),Z4078,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R Z1661 u161 161),(R u112 Z2463 112)⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,Z1202,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3904,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1423 u91 91),(R u71 Z1999 71),Z2768⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2911,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z948 u91 91),Z4002,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u63 (R u27 Z1552 27) 63),Z2307⟩,⟨⟨Z431,Z3323,Z431,Z431⟩,⟨(R u70 Z1095 70),Z4098,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,(R u112 Z2485 112)⟩,⟨⟨Z619,Z3644,Z619,Z619⟩,(R u57 Z1235 57),Z1879,Z2646⟩,⟨⟨Z786,Z3922,Z786,Z786⟩,Z1462,(R u112 Z2051 112),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z837 65),Z3947,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1492,Z2124⟩,⟨⟨(R u7 Z296 7),(R u108 Z3088 108),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z4026,Z988,Z988⟩,Z1617,(R Z2351 u48 48)⟩,⟨⟨Z481,Z3413,Z481,Z481⟩,⟨(R u71 Z1144 71),(R Z4127 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1752,Z2551⟩,⟨⟨(R u70 Z668 70),Z3756,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1306,(R u6 Z1923 6),Z2693⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3967,Z875,Z875⟩,Z1514,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4049,Z1034,Z1034⟩,Z1637,(R u63 Z2399 63)⟩,⟨⟨Z532,Z3489,Z532,Z532⟩,⟨Z1178,(R Z4158 u53 53),Z1178,Z1178⟩,Z1794,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u7 Z1967 7),Z2745⟩⟩,⟨⟨⟨Z141,Z2897,Z141,Z141⟩,⟨(R u27 Z903 27),Z3988,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1534,(R u108 (R Z2273 u106 106) 108)⟩,⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z4083,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),(R u112 (R u108 Z2467 108) 112)⟩,⟨⟨Z599,Z3551,Z599,Z599⟩,Z1212,Z1828,Z2627⟩,⟨⟨Z745,Z3908,Z745,Z745⟩,Z1428,(R u71 Z2004 71),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,(R Z4006 u53 53),Z952,Z952⟩,(R (R Z1582 u91 91) u127 127),Z2315⟩,⟨⟨Z440,Z3351,Z440,Z440⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1715,(R u57 Z2497 57)⟩,⟨⟨(R Z628 u69 69),Z3663,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u121 Z1260 121),Z1884,Z2677⟩,⟨⟨(R u1 Z800 1),Z3928,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1471,(R u57 Z2067 57),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2839,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z847,Z3953,Z847,Z847⟩,Z1497,(R (R (R Z2140 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),(R u108 Z3098 108),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z4032,Z995,Z995⟩,Z1621,(R u112 Z2358 112)⟩,⟨⟨Z496,Z3425,Z496,Z496⟩,⟨(R u71 Z1152 71),Z4134,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1768,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z676 70),Z3773,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1318 u122 122),(R u70 Z1938 70),Z2697⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2883 u64 64) u184 184),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3971,Z882,Z882⟩,Z1519,(R u108 Z2205 108)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4053,Z1041,Z1041⟩,(R u1 Z1644 1),(R u112 Z2410 112)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3500,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,Z1187,Z1798,Z2606⟩,⟨⟨(R u71 Z714 71),Z3896,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1415,(R u7 Z1976 7),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z164,Z2902,Z164,Z164⟩,⟨(R u27 Z913 27),Z3992,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u27 Z1539 27),Z2283⟩,⟨⟨(R u65 Z405 65),(R u112 Z3309 112),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1073 6),Z4088,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1684 65),(R u112 Z2471 112)⟩,⟨⟨(R Z605 u5 5),Z3603,(R Z605 u5 5),(R Z605 u5 5)⟩,(R u57 (R u27 Z1220 27) 57),Z1837,Z2632⟩,⟨⟨(R u112 Z769 112),Z3914,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R Z1452 u61 61) u157 157),Z2023,Z2783⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u121 Z2942 121),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z972 u28 28) u148 148),Z4010,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,Z1587,(R Z2325 u125 125)⟩,⟨⟨Z448,Z3373,Z448,Z448⟩,⟨(R u7 Z1113 7),Z4109,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1722,(R u121 Z2516 121)⟩,⟨⟨(R u6 Z638 6),Z3690,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1274,Z1892,Z2681⟩,⟨⟨(R u1 Z808 1),Z3932,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1479 u125 125),(R u57 Z2076 57),Z2803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2854 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,(R Z3957 u106 106),Z858,Z858⟩,Z1505,Z2170⟩,⟨⟨(R u71 Z310 71),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,(R Z4037 u106 106),Z1001,Z1001⟩,Z1626,(R u112 Z2369 112)⟩,⟨⟨Z513,Z3445,Z513,Z513⟩,⟨Z1158,Z4138,Z1158,Z1158⟩,Z1774,Z2571⟩,⟨⟨Z686,Z3813,Z686,Z686⟩,(R u27 Z1333 27),(R u70 Z1946 70),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2887,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3976,Z892,Z892⟩,Z1525,(R u112 (R u108 Z2256 108) 112)⟩,⟨⟨(R u1 Z373 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),(R Z4058 u53 53),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨(R u108 Z566 108),Z3519,(R u108 Z566 108),(R u108 Z566 108)⟩,Z1194,Z1812,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3900,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1419,(R u71 Z1991 71),Z2764⟩⟩,⟨⟨⟨Z190,Z2907,Z190,Z190⟩,⟨Z928,Z3996,Z928,Z928⟩,(R u63 Z1544 63),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z417,Z3318,Z417,Z417⟩,⟨(R u70 Z1086 70),Z4093,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,(R u112 Z2475 112)⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,(R u57 (R u27 Z1229 27) 57),Z1848,Z2642⟩,⟨⟨Z777,(R Z3918 u106 106),Z777,Z777⟩,Z1456,(R u112 Z2039 112),Z2787⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3027 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),Z4016,(R (R (R Z977 u28 28) u52 52) u148 148),(R (R (R Z977 u28 28) u52 52) u148 148)⟩,Z1601,Z2329⟩,⟨⟨(R Z469 u106 106),Z3380,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u7 Z1124 7),(R Z4116 u106 106),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,(R u121 Z2525 121)⟩,⟨⟨(R u6 Z647 6),Z3743,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R Z1902 u69 69),Z2685⟩,⟨⟨(R u65 Z821 65),Z3939,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1483,(R u57 Z2083 57),(R u63 Z2811 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z2823 63),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3944,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1488,(R u121 Z2109 121)⟩,⟨⟨(R u7 Z287 7),Z3083,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z4022,Z984,Z984⟩,Z1614,Z2339⟩,⟨⟨(R u27 Z477 27),Z3388,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R Z1132 u151 151),Z4123,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1748,Z2541⟩,⟨⟨(R u70 Z661 70),Z3752,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1297,(R u6 Z1918 6),Z2690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2862,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z870,Z3962,Z870,Z870⟩,Z1511,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨Z315,Z3199,Z315,Z315⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4043 u53 53),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1634,Z2395⟩,⟨⟨Z527,Z3472,Z527,Z527⟩,⟨Z1172,(R Z4153 u53 53),Z1172,Z1172⟩,Z1784,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z697 7),Z3823,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z1952,Z2738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2892,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3983,Z898,Z898⟩,Z1531,(R u112 (R u108 Z2267 108) 112)⟩,⟨⟨(R u1 Z383 1),(R u112 Z3302 112),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,(R Z4079 u106 106),Z1057,Z1057⟩,(R u65 Z1670 65),(R u112 Z2464 112)⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,Z1204,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2623⟩,⟨⟨(R u71 Z732 71),Z3905,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1424 u91 91),(R u71 Z2000 71),Z2770⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u57 Z2926 57),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z949 u91 91),Z4003,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u63 (R u27 Z1553 27) 63),Z2309⟩,⟨⟨Z433,Z3324,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4100,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,Z2488⟩,⟨⟨Z622,Z3645,Z622,Z622⟩,(R u121 Z1249 121),Z1880,Z2674⟩,⟨⟨Z792,Z3925,Z792,Z792⟩,Z1465,(R u112 Z2054 112),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z840,Z3948,Z840,Z840⟩,Z1493,Z2126⟩,⟨⟨(R u7 Z297 7),(R u108 Z3095 108),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z989,(R Z4027 u53 53),Z989,Z989⟩,Z1618,(R Z2352 u48 48)⟩,⟨⟨(R u27 Z484 27),Z3415,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1754,Z2560⟩,⟨⟨(R u70 Z670 70),Z3757,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1309,(R u6 Z1924 6),Z2694⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3968,Z876,Z876⟩,Z1516,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4050,Z1035,Z1035⟩,Z1638,(R u63 Z2401 63)⟩,⟨⟨Z538,Z3491,Z538,Z538⟩,⟨Z1181,(R Z4159 u53 53),Z1181,Z1181⟩,Z1795,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1412,(R u7 Z1968 7),(R Z2747 u125 125)⟩⟩,⟨⟨⟨Z161,Z2898,Z161,Z161⟩,⟨Z905,Z3989,Z905,Z905⟩,(R u27 Z1535 27),Z2276⟩,⟨⟨(R u65 Z399 65),(R u112 Z3306 112),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z4084,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),(R u112 (R u108 Z2468 108) 112)⟩,⟨⟨(R Z601 u5 5),Z3598,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1213,(R u108 Z1830 108),Z2628⟩,⟨⟨Z751,Z3911,Z751,Z751⟩,Z1431,Z2005,Z2780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 Z2936 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z954,Z4007,Z954,Z954⟩,(R (R Z1583 u91 91) u127 127),Z2317⟩,⟨⟨Z442,Z3352,Z442,Z442⟩,⟨(R u70 Z1103 70),Z4106,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1716,(R u57 Z2502 57)⟩,⟨⟨(R Z632 u69 69),Z3665,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u121 Z1261 121),Z1886,Z2678⟩,⟨⟨(R u1 Z802 1),(R Z3929 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1476 u125 125),(R u57 Z2070 57),Z2800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2844,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z849,Z3954,Z849,Z849⟩,Z1499,(R (R (R Z2141 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),(R Z3100 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z4034,Z998,Z998⟩,Z1622,(R u112 Z2359 112)⟩,⟨⟨Z501,Z3427,Z501,Z501⟩,⟨(R u71 Z1153 71),(R Z4135 u53 53),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1769,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z677 70),Z3774,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1319 u122 122),(R u70 Z1940 70),Z2698⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3972,Z884,Z884⟩,Z1520,Z2222⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4054,Z1043,Z1043⟩,(R u1 Z1647 1),(R u112 Z2412 112)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3501,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,Z1189,Z1799,Z2607⟩,⟨⟨(R u71 Z717 71),Z3897,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1416,(R u7 Z1977 7),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z187,Z2903,Z187,Z187⟩,⟨(R u27 Z916 27),(R Z3993 u106 106),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u27 Z1540 27),Z2289⟩,⟨⟨(R u65 Z408 65),(R u112 Z3310 112),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z4090,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1687,(R u112 (R u108 Z2472 108) 112)⟩,⟨⟨Z607,Z3613,Z607,Z607⟩,(R u57 Z1223 57),(R u108 Z1839 108),Z2637⟩,⟨⟨Z771,Z3915,Z771,Z771⟩,(R (R Z1453 u61 61) u157 157),(R Z2033 u48 48),Z2784⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2943 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),Z4011,(R (R (R Z973 u28 28) u52 52) u148 148),(R (R (R Z973 u28 28) u52 52) u148 148)⟩,Z1589,(R Z2326 u125 125)⟩,⟨⟨Z450,Z3375,Z450,Z450⟩,⟨(R u7 Z1116 7),Z4111,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,(R u121 Z2519 121)⟩,⟨⟨(R u6 Z641 6),Z3691,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1275,Z1895,Z2682⟩,⟨⟨(R u1 Z809 1),Z3934,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1480 u125 125),(R u57 Z2078 57),Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2856 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,(R Z3958 u106 106),Z860,Z860⟩,Z1506,Z2181⟩,⟨⟨(R u71 Z311 71),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z4038,Z1002,Z1002⟩,Z1627,(R u112 Z2371 112)⟩,⟨⟨(R Z521 u91 91),Z3446,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,Z4147,Z1163,Z1163⟩,Z1775,Z2579⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u27 Z1334 27),(R u70 Z1947 70),Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2888,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3979,Z894,Z894⟩,Z1526,(R u108 Z2257 108)⟩,⟨⟨(R u1 Z376 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1655 1),Z2421⟩,⟨⟨(R u108 Z568 108),Z3521,(R u108 Z568 108),(R u108 Z568 108)⟩,Z1196,(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z726 71),Z3901,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1420,(R u71 Z1993 71),Z2765⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2908,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3997,Z931,Z931⟩,(R u63 (R u27 Z1547 27) 63),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4095,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,(R u112 Z2476 112)⟩,⟨⟨Z613,Z3637,Z613,Z613⟩,(R u57 (R u27 Z1231 27) 57),Z1852,Z2643⟩,⟨⟨(R u112 Z778 112),Z3919,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1457,(R u112 Z2042 112),Z2788⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3028 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z4018,Z978,Z978⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),Z2334⟩,⟨⟨(R Z471 u106 106),Z3382,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u7 Z1126 7),(R Z4117 u106 106),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1743 u106 106),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z648 6),Z3745,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R Z1904 u69 69),Z2686⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1484,(R u121 Z2102 121),Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z2824 63),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),Z3945,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,(R Z2112 u106 106)⟩,⟨⟨(R u7 Z293 7),Z3085,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z4023,Z986,Z986⟩,Z1615,Z2346⟩,⟨⟨Z478,Z3390,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1749,Z2547⟩,⟨⟨(R u70 Z664 70),Z3753,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1300,(R u6 Z1920 6),Z2691⟩⟩,⟨⟨⟨Z35,Z2863,Z35,Z35⟩,⟨Z872,Z3965,Z872,Z872⟩,Z1512,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3200,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1029 u5 5) u53 53),Z4044,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1635,(R u63 Z2396 63)⟩,⟨⟨Z528,Z3475,Z528,Z528⟩,⟨Z1174,Z4154,Z1174,Z1174⟩,Z1786,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z700 7),Z3824,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),Z1958,Z2739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2895,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3984,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1532,(R u112 (R u108 Z2268 108) 112)⟩,⟨⟨(R u1 Z386 1),Z3303,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z4080,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),(R u112 Z2465 112)⟩,⟨⟨Z590,Z3547,Z590,Z590⟩,Z1207,Z1826,Z2625⟩,⟨⟨Z735,Z3906,Z735,Z735⟩,(R Z1425 u91 91),(R u71 Z2002 71),Z2771⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2927 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z950 u91 91),Z4004,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1562,Z2311⟩,⟨⟨Z434,Z3327,Z434,Z434⟩,⟨(R u70 Z1099 70),(R Z4102 u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,(R u57 Z2490 57)⟩,⟨⟨Z625,Z3651,Z625,Z625⟩,(R u121 Z1251 121),Z1881,Z2675⟩,⟨⟨(R u1 Z795 1),Z3926,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,Z2060,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2836,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3951,Z845,Z845⟩,Z1494,Z2135⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3096,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z990,Z4028,Z990,Z990⟩,Z1619,(R Z2353 u48 48)⟩,⟨⟨(R u27 Z490 27),Z3417,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1148 71),Z4130,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1760,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3767,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1312,(R u6 Z1925 6),Z2695⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,(R Z3969 u53 53),Z878,Z878⟩,Z1517,(R u108 Z2198 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4051,Z1037,Z1037⟩,Z1639,(R Z2404 u48 48)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3495,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,⟨Z1184,(R Z4160 u53 53),Z1184,Z1184⟩,Z1796,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1413,(R u7 Z1973 7),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z162,Z2900,Z162,Z162⟩,⟨(R u27 Z907 27),Z3990,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1537,Z2277⟩,⟨⟨(R u65 Z402 65),(R u112 Z3307 112),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),(R Z4085 u53 53),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1681 65),(R u112 Z2469 112)⟩,⟨⟨(R Z602 u5 5),Z3599,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1215,(R u108 Z1833 108),Z2629⟩,⟨⟨(R Z761 u48 48),Z3912,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R Z1450 u61 61) u157 157),Z2011,Z2781⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u121 Z2937 121),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z957,Z4008,Z957,Z957⟩,(R (R Z1585 u91 91) u127 127),Z2320⟩,⟨⟨Z443,Z3353,Z443,Z443⟩,⟨Z1105,Z4107,Z1105,Z1105⟩,Z1718,(R u57 Z2503 57)⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,(R Z1263 u91 91),Z1889,Z2679⟩,⟨⟨(R u1 Z804 1),(R Z3930 u53 53),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),(R u57 Z2072 57),Z2801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3955,Z854,Z854⟩,Z1500,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u71 Z308 71),Z3158,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z4035,Z999,Z999⟩,Z1624,Z2363⟩,⟨⟨Z504,Z3441,Z504,Z504⟩,⟨(R u71 Z1155 71),Z4136,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1772,Z2568⟩,⟨⟨(R u70 Z679 70),Z3810,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1320 u122 122),(R u70 Z1941 70),Z2699⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3974,Z886,Z886⟩,Z1522,(R u112 (R u108 Z2254 108) 112)⟩,⟨⟨Z368,(R u63 Z3231 63),Z368,Z368⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,(R u1 Z1649 1),(R u112 Z2413 112)⟩,⟨⟨(R u108 Z563 108),Z3505,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1191,Z1800,Z2610⟩,⟨⟨(R u71 Z720 71),Z3898,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1417,(R u7 Z1978 7),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z188,Z2904,Z188,Z188⟩,⟨Z921,(R Z3994 u106 106),Z921,Z921⟩,(R u63 (R u27 Z1541 27) 63),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u65 Z411 65),(R Z3312 u127 127),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),(R Z4091 u106 106),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R u112 (R u108 Z2473 108) 112)⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,(R u57 Z1225 57),(R u108 Z1840 108),Z2639⟩,⟨⟨(R u112 Z772 112),Z3916,(R u112 Z772 112),(R u112 Z772 112)⟩,(R (R Z1454 u61 61) u157 157),(R Z2035 u48 48),Z2785⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2944 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),Z4012,(R (R (R Z975 u28 28) u52 52) u148 148),(R (R (R Z975 u28 28) u52 52) u148 148)⟩,Z1590,(R Z2327 u125 125)⟩,⟨⟨Z453,Z3376,Z453,Z453⟩,⟨(R u7 Z1118 7),(R Z4113 u106 106),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1731,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z642 6),Z3696,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1277,(R Z1900 u69 69),Z2683⟩,⟨⟨(R u1 Z811 1),Z3935,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1481,(R u57 Z2080 57),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2857 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3959,Z863,Z863⟩,Z1508,Z2183⟩,⟨⟨(R u71 Z312 71),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z4039,Z1003,Z1003⟩,Z1628,(R Z2380 u106 106)⟩,⟨⟨(R Z524 u91 91),Z3469,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1167,(R Z4148 u53 53),Z1167,Z1167⟩,Z1778,Z2580⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u27 Z1336 27),(R u70 Z1949 70),Z2732⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2889,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3980,Z895,Z895⟩,Z1528,(R u108 Z2258 108)⟩,⟨⟨(R u1 Z377 1),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1656 1),(R Z2434 u127 127)⟩,⟨⟨(R u108 Z569 108),Z3522,(R u108 Z569 108),(R u108 Z569 108)⟩,Z1198,(R (R Z1821 u44 44) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z727 71),Z3902,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,(R u71 Z1994 71),Z2766⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2909,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3998,Z937,Z937⟩,(R u63 Z1549 63),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z424,Z3320,Z424,Z424⟩,⟨(R u70 Z1091 70),Z4096,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,(R u112 (R u108 Z2479 108) 112)⟩,⟨⟨Z616,Z3641,Z616,Z616⟩,(R u57 (R u27 Z1232 27) 57),(R (R Z1875 u5 5) u53 53),Z2644⟩,⟨⟨(R u112 Z781 112),Z3920,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1459,(R u112 Z2045 112),Z2790⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z3039 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z4019,Z981,Z981⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),Z2335⟩,⟨⟨(R Z472 u106 106),Z3384,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u7 Z1127 7),(R (R Z4118 u53 53) u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1744 u106 106),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z650 6),Z3746,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),Z1905,Z2687⟩,⟨⟨(R u65 Z826 65),Z3941,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1485,(R u121 Z2104 121),Z2813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2829 u53 53),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z835 65),Z3946,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,Z2122⟩,⟨⟨(R u7 Z295 7),(R u108 Z3086 108),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z4025,Z987,Z987⟩,Z1616,Z2348⟩,⟨⟨(R u27 Z480 27),Z3412,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1751,Z2548⟩,⟨⟨(R u70 Z667 70),Z3754,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1303,(R u6 Z1921 6),Z2692⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2869,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3966,Z873,Z873⟩,Z1513,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3204,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4046,Z1032,Z1032⟩,Z1636,(R u63 Z2398 63)⟩,⟨⟨Z529,Z3488,Z529,Z529⟩,⟨Z1176,Z4156,Z1176,Z1176⟩,Z1789,Z2590⟩,⟨⟨(R u7 Z701 7),Z3825,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u7 Z1965 7),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2896,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3987,Z902,Z902⟩,Z1533,(R u108 Z2269 108)⟩,⟨⟨(R Z391 u137 137),(R u112 Z3304 112),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1675 65),(R u112 (R u108 Z2466 108) 112)⟩,⟨⟨Z596,Z3550,Z596,Z596⟩,Z1210,(R u108 Z1827 108),Z2626⟩,⟨⟨Z739,Z3907,Z739,Z739⟩,(R Z1426 u91 91),(R u71 Z2003 71),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2928 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,(R Z4005 u53 53),Z951,Z951⟩,Z1563,Z2313⟩,⟨⟨Z437,Z3328,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4103,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,(R u57 Z2496 57)⟩,⟨⟨(R Z627 u69 69),Z3661,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u121 Z1252 121),Z1883,Z2676⟩,⟨⟨(R u1 Z798 1),Z3927,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1468,Z2064,Z2796⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2838,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z846,Z3952,Z846,Z846⟩,Z1496,(R (R (R Z2138 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z301 71),(R u108 Z3097 108),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z4030,Z992,Z992⟩,Z1620,(R u112 Z2357 112)⟩,⟨⟨(R u27 Z493 27),Z3422,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1150 71),Z4133,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1763,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3769,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1317 u122 122),(R u70 Z1935 70),Z2696⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2882 u52 52) u184 184),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,(R Z3970 u53 53),Z880,Z880⟩,Z1518,(R u108 Z2202 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,(R Z4052 u106 106),Z1039,Z1039⟩,Z1640,(R u112 Z2409 112)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3498,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,⟨Z1186,Z4163,Z1186,Z1186⟩,Z1797,Z2594⟩,⟨⟨(R Z709 u143 143),Z3895,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1414,(R u7 Z1974 7),Z2749⟩⟩,⟨⟨⟨Z163,Z2901,Z163,Z163⟩,⟨(R u27 Z909 27),Z3991,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u63 Z1538 63),Z2280⟩,⟨⟨(R u65 Z403 65),Z3308,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1071 6),Z4086,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),(R u112 Z2470 112)⟩,⟨⟨(R Z604 u5 5),Z3602,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1216,(R u108 Z1836 108),Z2630⟩,⟨⟨(R Z763 u48 48),Z3913,(R Z763 u48 48),(R Z763 u48 48)⟩,(R (R Z1451 u61 61) u157 157),Z2017,Z2782⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u121 Z2938 121),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4009,Z963,Z963⟩,(R (R Z1586 u91 91) u127 127),(R Z2323 u125 125)⟩,⟨⟨Z446,Z3372,Z446,Z446⟩,⟨Z1110,(R Z4108 u53 53),Z1110,Z1110⟩,Z1720,(R Z2511 u53 53)⟩,⟨⟨(R u6 Z635 6),Z3689,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1269,Z1890,Z2680⟩,⟨⟨(R u1 Z806 1),Z3931,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),(R u57 Z2074 57),Z2802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2853 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3956,Z856,Z856⟩,Z1502,(R (R (R Z2143 u44 44) u58 58) u170 170)⟩,⟨⟨(R u71 Z309 71),Z3178,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z4036,Z1000,Z1000⟩,Z1625,Z2365⟩,⟨⟨Z507,Z3443,Z507,Z507⟩,⟨(R u71 Z1156 71),Z4137,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1773,Z2570⟩,⟨⟨Z682,Z3811,Z682,Z682⟩,(R Z1321 u122 122),(R u70 Z1944 70),Z2727⟩⟩,⟨⟨⟨Z88,Z2886,Z88,Z88⟩,⟨Z889,Z3975,Z889,Z889⟩,Z1523,(R u112 (R u108 Z2255 108) 112)⟩,⟨⟨(R u1 Z370 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,(R u1 Z1650 1),(R u112 Z2415 112)⟩,⟨⟨Z564,Z3517,Z564,Z564⟩,Z1193,Z1803,Z2613⟩,⟨⟨(R u71 Z721 71),Z3899,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1418,(R u71 Z1988 71),Z2753⟩⟩,⟨⟨⟨Z189,Z2906,Z189,Z189⟩,⟨Z925,Z3995,Z925,Z925⟩,(R u63 Z1543 63),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u65 Z412 65),Z3317,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1077 6),Z4092,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1695,(R u112 (R u108 Z2474 108) 112)⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,(R u57 Z1226 57),(R u108 Z1842 108),Z2641⟩,⟨⟨(R u112 Z775 112),(R Z3917 u106 106),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1455,Z2038,Z2786⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),Z4015,(R (R (R Z976 u28 28) u52 52) u148 148),(R (R (R Z976 u28 28) u52 52) u148 148)⟩,Z1595,(R Z2328 u125 125)⟩,⟨⟨Z459,Z3378,Z459,Z459⟩,⟨(R u7 Z1120 7),(R Z4114 u106 106),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1741 u106 106),(R u121 Z2523 121)⟩,⟨⟨(R u6 Z644 6),Z3742,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1286,(R Z1901 u69 69),Z2684⟩,⟨⟨(R Z814 u145 145),Z3936,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1482,(R u57 Z2081 57),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2858 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3960,Z866,Z866⟩,Z1509,Z2185⟩,⟨⟨(R u71 Z313 71),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z4041,Z1004,Z1004⟩,Z1630,Z2382⟩,⟨⟨(R Z525 u91 91),Z3470,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1168,Z4149,Z1168,Z1168⟩,Z1780,Z2583⟩,⟨⟨(R u7 Z694 7),Z3818,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u27 Z1339 27),(R u70 Z1950 70),Z2733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2890,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3981,Z896,Z896⟩,Z1529,(R u108 Z2259 108)⟩,⟨⟨(R u1 Z379 1),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z4077,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1658 1),(R u112 (R u108 Z2462 108) 112)⟩,⟨⟨(R u108 Z572 108),Z3524,(R u108 Z572 108),(R u108 Z572 108)⟩,Z1200,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u71 Z729 71),Z3903,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1422 u91 91),(R u71 Z1997 71),Z2767⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2910,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z945 u91 91),Z4001,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u63 Z1550 63),Z2304⟩,⟨⟨Z425,Z3321,Z425,Z425⟩,⟨(R u70 Z1093 70),(R Z4097 u53 53),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,(R u112 (R u108 Z2480 108) 112)⟩,⟨⟨Z618,Z3642,Z618,Z618⟩,(R u57 Z1234 57),(R (R Z1876 u5 5) u53 53),Z2645⟩,⟨⟨(R u112 Z784 112),Z3921,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1460,(R u112 Z2048 112),Z2791⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3050 u91 91) u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z4020,Z982,Z982⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),Z2336⟩,⟨⟨(R Z473 u106 106),Z3385,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u7 Z1129 7),(R Z4119 u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1745 u106 106),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z651 6),Z3749,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1912 6),Z2688⟩,⟨⟨(R u65 Z828 65),Z3942,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1486,(R u121 Z2106 121),(R u63 Z2814 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2430839 ok2430839)
