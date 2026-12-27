import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (lf 47834058006599) (lf 16712016041)) (node (node (lf 9961593105864873607174) (lf 3309923) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 6375989319) (lf 61030076833839)) (node (node (lf 7895918115861830975622) (lf 11274616837) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416508055) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 4228112407) (lf 14362484822) (lf 4228112407) (lf 4228112407)) (lf 139100906021037) (lf 193520355475536) (lf 3227913))) (node (node (node (lf 873787397950718084) (lf 3391811) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6789194545579406164104) (lf 136354877866086) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1477224663142154308) (lf 131407411765419)) (node (node (lf 1187977) (lf 3309935) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 7583965263) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 16107044869) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8120639513) (lf 120960977551514) (lf 141304224522429)) (node (node (lf 270367) (lf 102264782405656) (lf 270367) (lf 270367)) (lf 12819325087) (lf 15772475619) (lf 3227925))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 129207314800843) (lf 13429734148749316948012)) (node (node (lf 12013723795) (lf 3408249) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 51132995624981) (lf 1657386792662171696)) (node (node (lf 120409073868947) (lf 12483354682) (lf 120409073868947) (lf 120409073868947)) (lf 11584825526706189451290) (lf 139103053717709) (lf 141304358756543)) (node (node (lf 12013838499) (lf 126455112319016) (lf 12013838499) (lf 12013838499)) (lf 1441185969646010400) (lf 127558517031076) (lf 3391773))) (node (node (node (lf 9887797121271134814212) (lf 3424599) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009381) (lf 14832738507) (lf 139104396091565)) (node (node (lf 954848892909928580) (lf 3383707) (lf 954848892909928580) (lf 954848892909928580)) (lf 12550824083) (lf 52232641470535) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 16644104312) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 122610245099727) (lf 3187075)) (node (node (lf 56627600613411) (lf 14227767368) (lf 56627600613411) (lf 56627600613411)) (lf 15235342531) (lf 131407277777063) (lf 3506473)))) (node (node (node (node (lf 548883) (lf 3522875) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 131955757547606) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 56630687948871) (lf 61030211084387)) (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 14027448519) (lf 69826438291503)) (node (node (lf 10330428900450345598996) (lf 589829) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819161239) (lf 136354006221012) (lf 140754200232120)) (node (node (lf 12819112095) (lf 15436226662) (lf 12819112095) (lf 12819112095)) (lf 138551150198940) (lf 193520221159456) (lf 3244301))) (node (node (node (lf 303109) (lf 3342661) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 136355146301546) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1477224663142137864) (lf 1071986469458493610)) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 7583965257) (lf 140203773452495)) (node (node (lf 32437673631771) (lf 16912449541) (lf 32437673631771) (lf 32437673631771)) (lf 66524279021593) (lf 8389369941) (lf 140754468700348)) (node (node (lf 88521290514576) (lf 14630977560) (lf 88521290514576) (lf 88521290514576)) (lf 17114325167) (lf 15772442787) (lf 3227927))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 40134926082057) (lf 40134926082057)) (lf 129205167022243) (lf 1679437) (lf 139104396091627)) (node (node (lf 1677893651) (lf 3506553) (lf 1677893651) (lf 1677893651)) (lf 1080961229026295952) (lf 1531274456545771540) (lf 1657386792527724592)) (node (node (lf 1286173) (lf 14228185172) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 1135028616763703452) (lf 140754602934462)) (node (node (lf 12013887651) (lf 138549740404776) (lf 12013887651) (lf 12013887651)) (lf 1597507) (lf 61029808365639) (lf 3178789))) (node (node (node (lf 1286277) (lf 3277149) (lf 1286277) (lf 1286277)) (lf 11611234469) (lf 15906513101) (lf 1957999)) (node (node (lf 47830836387863) (lf 3506559) (lf 47830836387863) (lf 47830836387863)) (lf 3825508373) (lf 1540278906820018198) (lf 679987)) (node (node (lf 12684861589) (lf 17046757502) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 140202699612319) (lf 3260675)) (node (node (lf 10847144907794593103878) (lf 15704342600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 46734143692867) (lf 1071984270166999206) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 15436824678) (lf 97318121824421) (lf 97318121824421)) (lf 127007486173379) (lf 61030076801067)) (node (node (lf 1695903) (lf 3391851) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 14966972619) (lf 132507192090831)) (node (node (lf 119307280507029) (lf 14362001413) (lf 119307280507029) (lf 119307280507029)) (lf 104465954029718) (lf 122610379350219) (lf 208915598770268)) (node (node (lf 14966579355) (lf 16107315312) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 6913024035) (lf 3162383))) (node (node (node (lf 1351813) (lf 3342663) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 138554572243056) (lf 58827831861283) (lf 58827831861283)) (lf 113813212455107) (lf 68727060930667)) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (lf 7583703087) (lf 5839167571) (lf 8855513644349823500462)) (node (node (lf 102815008792731) (lf 1187847) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 68725718556749) (lf 69826438225983)) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (lf 4228358193) (lf 15906660549) (lf 3424537))) (node (node (node (lf 684626317392527492) (lf 3375445) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053944579064422562) (lf 5436448837) (lf 15906726093)) (node (node (lf 5704458261) (lf 3375485) (lf 5704458261) (lf 5704458261)) (lf 417827) (lf 121510599237781) (lf 141303419347177)) (node (node (lf 2214830101) (lf 1785991) (lf 2214830101) (lf 2214830101)) (lf 105015911276715) (lf 6376054863) (lf 141304359002353)) (node (node (lf 2751766563) (lf 117660227125306) (lf 2751766563) (lf 2751766563)) (lf 5033746499) (lf 1612349146651181094) (lf 3211559))) (node (node (node (lf 1679517) (lf 3342687) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 8707854109071898132676) (lf 62129856929839)) (node (node (lf 118207768879251) (lf 1089543) (lf 118207768879251) (lf 118207768879251)) (lf 1387139474911428628) (lf 122610110881943) (lf 2039929)) (node (node (lf 1302559) (lf 11275477032) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 1004422578034032798) (lf 3350935)) (node (node (lf 15503532199) (lf 17046683720) (lf 15503532199) (lf 15503532199)) (lf 11953868503918561476612) (lf 16175145191) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 128105521160359) (lf 16913219708) (lf 128105521160359) (lf 128105521160359)) (lf 1035941177349128326) (lf 131407546245323)) (node (node (lf 139273) (lf 3195245) (lf 139273) (lf 139273)) (lf 12819243183) (lf 16040845519) (lf 132507192058031)) (node (node (lf 119309428007061) (lf 15435874309) (lf 119309428007061) (lf 119309428007061)) (lf 466969) (lf 122060556427466) (lf 1711436585126035516)) (node (node (lf 8191210140627843104918) (lf 16912621692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216705583) (lf 1892579) (lf 3293455))) (node (node (node (lf 188423) (lf 3457353) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 139654889193596) (lf 102816082665643) (lf 102816082665643)) (lf 129206375243971) (lf 68726792478765)) (node (node (lf 10134659219) (lf 3506547) (lf 10134659219) (lf 10134659219)) (lf 7583703081) (lf 5839151123) (lf 1974385)) (node (node (lf 120409073885339) (lf 10201653272) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399019) (lf 139103053766869) (lf 1720444884026638398)) (node (node (lf 6644129827) (lf 11274879016) (lf 6644129827) (lf 6644129827)) (lf 4094107681) (lf 15906709669) (lf 3162395))) (node (node (node (lf 630801) (lf 3490133) (lf 630801) (lf 630801)) (lf 4094009387) (lf 7315497029) (lf 16980517101)) (node (node (lf 117108525670547) (lf 3473789) (lf 117108525670547) (lf 117108525670547)) (lf 1532083) (lf 120960776315028) (lf 9445818464107210014928)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 8523603999) (lf 141304291885296)) (node (node (lf 11611185315) (lf 131953878499386) (lf 11611185315) (lf 11611185315)) (lf 13356277955) (lf 131407277777123) (lf 3375401))) (node (node (node (lf 385041) (lf 3473761) (lf 385041) (lf 385041)) (lf 15906349229) (lf 6376005711) (lf 69826572574799)) (node (node (lf 10671546515) (lf 1089553) (lf 10671546515) (lf 10671546515)) (lf 12416606375) (lf 122060287959190) (lf 25233924152)) (node (node (lf 6375612447) (lf 1187912) (lf 6375612447) (lf 6375612447)) (lf 8389107757) (lf 6376104017) (lf 3514795)) (node (node (lf 15503581351) (lf 128657088397396) (lf 15503581351) (lf 15503581351)) (lf 954875284410613892) (lf 132506789404841) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 26940786663433) (lf 14631485526) (lf 26940786663433) (lf 26940786663433)) (lf 56630151028807) (lf 136905372803241)) (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 7449731143) (lf 69826438324303)) (node (node (lf 1253401) (lf 11275378728) (lf 1253401) (lf 1253401)) (lf 12819259559) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 6375596055) (lf 1785873) (lf 6375596055) (lf 6375596055)) (lf 139100906021021) (lf 193520355475488) (lf 3326217))) (node (node (node (lf 1089541) (lf 3490115) (lf 1089541) (lf 1089541)) (node (lf 8560118009301034123428) (lf 138553901154406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12101424440460528091144) (lf 129207851638955)) (node (node (lf 1319057) (lf 3375473) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 5436448841) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 16107217008) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 122060489179290) (lf 139104127525053)) (node (node (lf 2214830105) (lf 10201137176) (lf 2214830105) (lf 2214830105)) (lf 17114325179) (lf 15504007363) (lf 3277077))) (node (node (node (lf 1368199) (lf 3244363) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 129207314768067) (lf 13429788191944845393964)) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (lf 132503030833321) (lf 46734814781461) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 589831) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 139103053717661) (lf 140203773386943)) (node (node (lf 11476983971) (lf 128654135607336) (lf 11476983971) (lf 11476983971)) (lf 1441185969645944864) (lf 129757540286628) (lf 3522845))) (node (node (node (lf 1286289) (lf 3473751) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 15906480331) (lf 16980484301)) (node (node (lf 954848893111279748) (lf 3408255) (lf 954848893111279748) (lf 954848893111279748)) (lf 3825623061) (lf 52232641372183) (lf 9445818463007429755056)) (node (node (lf 14832345243) (lf 16912449543) (lf 14832345243) (lf 14832345243)) (lf 1548349) (lf 140202699612375) (lf 3195139)) (node (node (lf 56628003282983) (lf 14362001480) (lf 56628003282983) (lf 56628003282983)) (lf 15235375299) (lf 131407143526599) (lf 3522857)))) (node (node (node (node (lf 548899) (lf 3162431) (lf 548899) (lf 548899)) (node (lf 10920724715757726105608) (lf 136353804124246) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 98530627489893313900199942) (lf 61030211084331)) (node (node (lf 1433735) (lf 3506535) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 14966989007) (lf 110620845065368920025317422)) (node (node (lf 10330428896601853558792) (lf 1089608) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 104465954128038) (lf 119311374647448) (lf 136904768684216)) (node (node (lf 14966595743) (lf 15704342545) (lf 14966595743) (lf 14966595743)) (lf 138551150084252) (lf 1859683) (lf 3260685))) (node (node (node (lf 565253) (lf 3162439) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 138554169589866) (lf 1400875) (lf 1400875)) (lf 1663051) (lf 1062978719843958954)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 101553901283135817486237712) (lf 140203773452463)) (node (node (lf 1270031589472165906) (lf 16912523388) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12416524441) (lf 6241820701) (lf 139104060407996)) (node (node (lf 88521290481808) (lf 126454038577176) (lf 88521290481808) (lf 88521290481808)) (lf 17114325151) (lf 15906709731) (lf 3277079))) (node (node (node (lf 79790579942186610048679940) (lf 3342673) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 837765199746654370) (lf 5436448843) (lf 132507057873101)) (node (node (lf 1946329107) (lf 3539321) (lf 1946329107) (lf 1946329107)) (lf 1080961228892078224) (lf 1531270608053633044) (lf 141303419363565)) (node (node (lf 2214830107) (lf 14362001415) (lf 2214830107) (lf 2214830107)) (lf 103916399648939) (lf 1135028616763637916) (lf 1153061708313116862)) (node (node (lf 15235113123) (lf 139649252048936) (lf 15235113123) (lf 15235113123)) (lf 4765294659) (lf 61029808365607) (lf 3195173))) (node (node (node (lf 1417349) (lf 3342685) (lf 1417349) (lf 1417349)) (lf 12684992683) (lf 14832738501) (lf 62129856929895)) (node (node (lf 10256524826167014998022) (lf 3539327) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4093943829) (lf 1540282755446259734) (lf 203416228479026)) (node (node (lf 14832345237) (lf 10200743953) (lf 14832345237) (lf 14832345237)) (lf 4094124061) (lf 140202699579599) (lf 3285391)) (node (node (lf 11342766243) (lf 16107044936) (lf 11342766243) (lf 11342766243)) (lf 46734412128323) (lf 1044962122311188646) (lf 3260715)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 101716168335525) (lf 15705260138) (lf 101716168335525) (lf 101716168335525)) (lf 127008023044291) (lf 13355938164705535475786)) (node (node (lf 1695919) (lf 3441003) (lf 1695919) (lf 1695919)) (lf 91277957943850287122169894) (lf 16040714443) (lf 132507192090799)) (node (node (lf 119307280507017) (lf 14362386518) (lf 119307280507017) (lf 119307280507017)) (lf 104465551376534) (lf 122610379350171) (lf 208915598770236)) (node (node (lf 12819095703) (lf 16643981329) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 7181459523) (lf 3211535))) (node (node (node (lf 1613957) (lf 3375433) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 139654083887216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 120410416455883) (lf 62129722712141)) (node (node (lf 3422740499) (lf 3391859) (lf 3422740499) (lf 3422740499)) (lf 3288703017) (lf 5704933443) (lf 9372026984762365821102)) (node (node (lf 120407194837147) (lf 1105937) (lf 120407194837147) (lf 120407194837147)) (lf 136351858360472) (lf 68725718556701) (lf 210015244632158)) (node (node (lf 6644080675) (lf 138548666662936) (lf 6644080675) (lf 6644080675)) (lf 4228358177) (lf 15906660517) (lf 3473689))) (node (node (node (lf 756683911430455428) (lf 3391829) (lf 756683911430455428) (lf 756683911430455428)) (lf 1417261) (lf 6241787981) (lf 15906726061)) (node (node (lf 5704491029) (lf 3391869) (lf 5704491029) (lf 5704491029)) (lf 417811) (lf 119311307415701) (lf 141303419347121)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 8523604055) (lf 141304358969585)) (node (node (lf 3020234789) (lf 14631256122) (lf 3020234789) (lf 3020234789)) (lf 5570617411) (lf 1612345298024710182) (lf 3227943))) (node (node (node (lf 1679533) (lf 3375457) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 1695823) (lf 69826572574823)) (node (node (lf 10671562903) (lf 1106053) (lf 10671562903) (lf 10671562903)) (lf 1387141673934684180) (lf 119311441649815) (lf 3080313)) (node (node (lf 2214846491) (lf 12482723857) (lf 2214846491) (lf 2214846491)) (lf 499757) (lf 1144036915530088606) (lf 3416479)) (node (node (lf 11745419427) (lf 117661971955796) (lf 11745419427) (lf 11745419427)) (lf 13758931139) (lf 16712016103) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3506497) (lf 1335443) (lf 1335443)) (node (lf 101716705222821) (lf 17047437438) (lf 101716705222821) (lf 101716705222821)) (lf 1035945575865442438) (lf 130307900137643)) (node (node (lf 270353) (lf 3309933) (lf 270353) (lf 270353)) (lf 16040468655) (lf 1712209) (lf 140203907735759)) (node (node (lf 119309428072601) (lf 15436128358) (lf 119309428072601) (lf 119309428072601)) (lf 991289) (lf 999920078253801626) (lf 1711436585126035516)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 69823216705567) (lf 1925347) (lf 3326223))) (node (node (node (lf 319495) (lf 3490121) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 10403094675) (lf 3539315) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 12470386349580669698066) (lf 62129856946257)) (node (node (lf 102815008776339) (lf 11274616839) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051498) (lf 121510733455517) (lf 1720444884026638398)) (node (node (lf 87650737709102135901454371) (lf 116559507521576) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4094042145) (lf 15637979301) (lf 3195163))) (node (node (node (lf 368669) (lf 3539285) (lf 368669) (lf 368669)) (lf 7315234859) (lf 7315628109) (lf 16175177933)) (node (node (lf 117108525703317) (lf 3506557) (lf 117108525703317) (lf 117108525703317)) (lf 1466531) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 85837127663781805736280084) (lf 16107044871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 855787295844221082) (lf 69825364418639) (lf 141304291852528)) (node (node (lf 11611218085) (lf 136351925076026) (lf 11611218085) (lf 11611218085)) (lf 13624713411) (lf 128108608643271) (lf 3408169))) (node (node (node (lf 647185) (lf 3490145) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 7449747535) (lf 69826572574767)) (node (node (lf 118208171532435) (lf 1187973) (lf 118208171532435) (lf 118208171532435)) (lf 12416606359) (lf 118761685827734) (lf 25233924152)) (node (node (lf 2080595991) (lf 14227767313) (lf 2080595991) (lf 2080595991)) (lf 8389107741) (lf 6376103969) (lf 3547567)) (node (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1630279) (lf 136904835915945) (lf 3424565))))) (node (node (node (node (node (lf 548871) (lf 3391803) (lf 548871) (lf 548871)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 56630687899719) (lf 1117024664621465768)) (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 7449862223) (lf 69826438324271)) (node (node (lf 13745439023113) (lf 12482723845) (lf 13745439023113) (lf 13745439023113)) (lf 12819259543) (lf 136903762043033) (lf 140754200363224)) (node (node (lf 6375858207) (lf 1786001) (lf 6375858207) (lf 6375858207)) (lf 103916332482716) (lf 1585318752055590944) (lf 3178765))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 139653412798566) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1477220814650114056) (lf 1071986469458690250)) (node (node (lf 1450129) (lf 3408241) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 62127843418185) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 16643981317) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 1810525) (lf 140754468831452)) (node (node (lf 270365) (lf 116558433779736) (lf 270365) (lf 270365)) (lf 140200551866543) (lf 15504007331) (lf 3162391))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (lf 129204361715875) (lf 981897982156300482) (lf 13429788193594314162220)) (node (node (lf 801725406134829203) (lf 3449251) (lf 801725406134829203) (lf 801725406134829203)) (lf 797232803100295312) (lf 51132995510293) (lf 13577312605488510795824)) (node (node (lf 981871590655615122) (lf 1105992) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559987) (lf 1135028616763703500) (lf 140754603065566)) (node (node (lf 12013854883) (lf 131952670539816) (lf 12013854883) (lf 12013854883)) (lf 1441185969377509408) (lf 129757942939812) (lf 3359011))) (node (node (node (lf 1417361) (lf 3490135) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 14027432133) (lf 16980484269)) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (lf 4094058517) (lf 1540282755446358086) (lf 811091)) (node (node (lf 10805813397) (lf 16912539772) (lf 10805813397) (lf 10805813397)) (lf 499771) (lf 122610245099679) (lf 3219847)) (node (node (lf 56628003266595) (lf 1785928) (lf 56628003266595) (lf 56628003266595)) (lf 1017924579749298371) (lf 131407143297191) (lf 3162411)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277119) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920724719606218145800) (lf 138552827412566) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 98531217785703672605851654) (lf 59930565173291)) (node (node (lf 1695879) (lf 3539303) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 16040730831) (lf 132507192090855)) (node (node (lf 10330428900450345598984) (lf 14227767301) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104465954128022) (lf 136354006220952) (lf 2072701)) (node (node (lf 10671579287) (lf 15704662122) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 7181492323) (lf 3293453))) (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 139653681234026) (lf 58827831877675) (lf 58827831877675)) (lf 58829174300739) (lf 1071985919098699946)) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (lf 3288719401) (lf 114912791199888) (lf 9372026984762366017742)) (node (node (lf 1270046982769172498) (lf 17046683653) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 16711622825) (lf 8389369933) (lf 1153060608667254972)) (node (node (lf 1335331) (lf 128653061865496) (lf 1335331) (lf 1335331)) (lf 1144019321196232862) (lf 15638225093) (lf 3375385))) (node (node (node (lf 79791760533807327459983364) (lf 3162451) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053937981860438178) (lf 5167996997) (lf 132507057873069)) (node (node (lf 5704425491) (lf 3187075) (lf 5704425491) (lf 5704425491)) (lf 1466419) (lf 1531274456545656852) (lf 141303419363561)) (node (node (lf 1946378261) (lf 14362402902) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 1135028616360984732) (lf 140203706269886)) (node (node (lf 8338730055520019054755) (lf 12482838586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5033730115) (lf 61029808136231) (lf 3227941))) (node (node (node (lf 1679493) (lf 3211615) (lf 1679493) (lf 1679493)) (lf 15906218155) (lf 15906480325) (lf 69826572574827)) (node (node (lf 10256777031044682629126) (lf 57349) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1387141674337452068) (lf 12617996332616565440534) (lf 1859763)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 140202699579551) (lf 3293443)) (node (node (lf 11745435815) (lf 16643981384) (lf 11745435815) (lf 11745435815)) (lf 46734412161093) (lf 1071984270166769830) (lf 3309867)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 16107913328) (lf 128104447402149) (lf 128104447402149)) (lf 127008023109831) (lf 13355938164705535475754)) (node (node (lf 927837191354318982) (lf 3457387) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 14966972615) (lf 140203907735783)) (node (node (lf 119309428007063) (lf 1785861) (lf 119309428007063) (lf 119309428007063)) (lf 1515577) (lf 121510733373595) (lf 208915598639164)) (node (node (lf 14966579351) (lf 16644186232) (lf 14966579351) (lf 14966579351)) (lf 8523341871) (lf 7181459491) (lf 3244303))) (node (node (node (lf 1105927) (lf 3408201) (lf 1105927) (lf 1105927)) (node (lf 10994736874783114616866) (lf 138555109113976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129206509478091) (lf 62129722712109)) (node (node (lf 5570224147) (lf 3424627) (lf 5570224147) (lf 5570224147)) (lf 62125695672361) (lf 5704933395) (lf 9372026984762097385646)) (node (node (lf 102814874558611) (lf 1187975) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 12839492372788570325020) (lf 210015244632126)) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (lf 4228325409) (lf 15235326117) (lf 3490073))) (node (node (node (lf 237585) (lf 3424597) (lf 237585) (lf 237585)) (lf 3288703019) (lf 7315529805) (lf 139104127639757)) (node (node (lf 83418980732527781374738436) (lf 3416479) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840803) (lf 121510330671253) (lf 141303419314385)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 6376054815) (lf 141304224751857)) (node (node (lf 10773096719422698307588) (lf 126456320278586) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6644359235) (lf 1612349146650951718) (lf 3309863))) (node (node (node (lf 918828892453732484) (lf 3408225) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 5436465227) (lf 62129856897103)) (node (node (lf 118208171548823) (lf 139269) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337337364) (lf 122609976533143) (lf 25233924152)) (node (node (lf 2214846487) (lf 12483436602) (lf 2214846487) (lf 2214846487)) (lf 499741) (lf 1144036915530023070) (lf 3449251)) (node (node (lf 127005338427555) (lf 14631469140) (lf 127005338427555) (lf 127005338427555)) (lf 14295802051) (lf 15638257833) (lf 3309873)))) (node (node (node (node (lf 1597587) (lf 3522881) (lf 1597587) (lf 1597587)) (node (lf 128105521160357) (lf 128658296356966) (lf 128105521160357) (lf 128105521160357)) (lf 44535120453701) (lf 131407411962059)) (node (node (lf 401425) (lf 3342701) (lf 401425) (lf 401425)) (lf 11745452199) (lf 5436465229) (lf 140203907735727)) (node (node (lf 6789122479188201341064) (lf 15704342533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825541145) (lf 122060556427418) (lf 141304224653533)) (node (node (lf 2214846489) (lf 17046839422) (lf 2214846489) (lf 2214846489)) (lf 11732696719070832476190) (lf 1859779) (lf 3178773))) (node (node (node (lf 581639) (lf 3539273) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 120410416439491) (lf 68727060930605)) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (lf 97318524526761) (lf 1744981) (lf 62129856946225)) (node (node (lf 120407194820755) (lf 11275395112) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051482) (lf 139103053766861) (lf 141304358887647)) (node (node (lf 11208532131) (lf 117659019165736) (lf 11208532131) (lf 11208532131)) (lf 3825606689) (lf 129757943185604) (lf 3244315))) (node (node (node (lf 630813) (lf 3359063) (lf 630813) (lf 630813)) (lf 3288703013) (lf 14027432139) (lf 16175177901)) (node (node (lf 702645114753925252) (lf 3539325) (lf 702645114753925252) (lf 702645114753925252)) (lf 1466515) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 16107233392) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 69825364418591) (lf 141304157634800)) (node (node (lf 774711505958748292) (lf 138550948364346) (lf 774711505958748292) (lf 774711505958748292)) (lf 15235326147) (lf 128108608643239) (lf 3424553))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 1433647) (lf 5302214727) (lf 69826438324327)) (node (node (lf 14429642899) (lf 10200743941) (lf 14429642899) (lf 14429642899)) (lf 12819308711) (lf 999917878962077846) (lf 141303956185305)) (node (node (lf 4228112411) (lf 14228267092) (lf 4228112411) (lf 4228112411)) (lf 8389107757) (lf 6376005665) (lf 3383707)) (node (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 47833655337027) (lf 16712081641) (lf 3473717))))) (node (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 128657222615126) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630687883331) (lf 1925227)) (node (node (lf 1695889) (lf 3424615) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 14027448523) (lf 69826438291535)) (node (node (lf 18143619768329) (lf 12483338298) (lf 18143619768329) (lf 18143619768329)) (lf 12013854871) (lf 136903762026649) (lf 140754200363192)) (node (node (lf 10805829787) (lf 15435874321) (lf 10805829787) (lf 10805829787)) (lf 138551150198956) (lf 193520355377184) (lf 3195149))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 131957099724906) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1477224663142154248) (lf 1071986469458690218)) (node (node (lf 1712273) (lf 3441009) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 7583965261) (lf 140203773485231)) (node (node (lf 1269787) (lf 16644087928) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 6241820749) (lf 140754468831420)) (node (node (lf 270361) (lf 117657945423896) (lf 270361) (lf 270361)) (lf 140200551866527) (lf 15772442819) (lf 3211543))) (node (node (node (lf 1122313) (lf 3178833) (lf 1122313) (lf 1122313)) (lf 129205167055019) (lf 1053955576194228418) (lf 16175177963)) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (lf 1080961229026328720) (lf 1531274456545771588) (lf 1657386792661942320)) (node (node (lf 981886983952621714) (lf 14227767303) (lf 981886983952621714) (lf 981886983952621714)) (lf 105016045559979) (lf 995415378645057692) (lf 140754603065534)) (node (node (lf 15235080355) (lf 136350717116456) (lf 15235080355) (lf 15235080355)) (lf 1441184869865881632) (lf 1892455) (lf 3522851))) (node (node (node (lf 1679505) (lf 3539287) (lf 1679505) (lf 1679505)) (lf 11879686315) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 47830433718291) (lf 3473791) (lf 47830433718291) (lf 47830433718291)) (lf 4094107685) (lf 1540282755446358038) (lf 811059)) (node (node (lf 14832378013) (lf 17046683655) (lf 14832378013) (lf 14832378013)) (lf 8389107771) (lf 140202699612367) (lf 3227907)) (node (node (lf 10846892702916925472774) (lf 15435874376) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1613893) (lf 1071984270166999238) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 10920724719606218129416) (lf 139652339056726) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 118211393151171) (lf 59930564976683)) (node (node (lf 1433759) (lf 3359083) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 13893198023) (lf 140203907735787)) (node (node (lf 10330428900450345582600) (lf 14228168788) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101167016493206) (lf 136354006204568) (lf 68726792364093)) (node (node (lf 12819095707) (lf 16107044881) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 6913024067) (lf 3326221))) (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 136355548954736) (lf 58827831894059) (lf 58827831894059)) (lf 1486230763086635074) (lf 1941613)) (node (node (lf 5570207763) (lf 3539313) (lf 5570207763) (lf 5570207763)) (lf 62125695688745) (lf 131955422773392) (lf 9372026984762366017710)) (node (node (lf 87421711769747) (lf 17046741118) (lf 87421711769747) (lf 87421711769747)) (lf 16711622809) (lf 8389369885) (lf 2089087)) (node (node (lf 2617548835) (lf 131951596797976) (lf 2617548835) (lf 2617548835)) (lf 4228358201) (lf 15638225061) (lf 3408153))) (node (node (node (lf 79791760605864921497911300) (lf 3227987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053944578930204834) (lf 7315497035) (lf 16980484331)) (node (node (lf 1946361877) (lf 3219847) (lf 1946361877) (lf 1946361877)) (lf 483379) (lf 121510599237829) (lf 141303419363505)) (node (node (lf 6241361947) (lf 1785863) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 1826911) (lf 141304359002361)) (node (node (lf 1351717) (lf 116560715481146) (lf 1351717) (lf 1351717)) (lf 6644342851) (lf 1612349146651181126) (lf 3309861))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 15906611405) (lf 62129856929871)) (node (node (lf 10268893331) (lf 1105925) (lf 10268893331) (lf 10268893331)) (lf 1387141674337452052) (lf 122610110881991) (lf 1851570)) (node (node (lf 8117414157133615939732) (lf 11274616849) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 1144036915530088654) (lf 3326211)) (node (node (lf 127005338443943) (lf 16912449608) (lf 127005338443943) (lf 127005338443943)) (lf 11953832472922519257092) (lf 1071983720075411622) (lf 3440943)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 128104984289447) (lf 16644784248) (lf 128104984289447) (lf 128104984289447)) (lf 963883583311200390) (lf 13355938164155175485482)) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 16040714439) (lf 132507192058063)) (node (node (lf 119307280490633) (lf 1785989) (lf 119307280490633) (lf 119307280490633)) (lf 466985) (lf 122610245001371) (lf 1711436585126035516)) (node (node (lf 14966841503) (lf 16912449553) (lf 14966841503) (lf 14966841503)) (lf 8523341855) (lf 13060772241828601151522) (lf 3260687))) (node (node (node (lf 73735) (lf 3424585) (lf 73735) (lf 73735)) (node (lf 10994736881380318609451) (lf 139654620758136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 120410282221763) (lf 68726792478797)) (node (node (lf 5570256915) (lf 3473779) (lf 5570256915) (lf 5570256915)) (lf 7583703085) (lf 5839151171) (lf 9372022478413690945710)) (node (node (lf 120407060603027) (lf 10200743943) (lf 120407060603027) (lf 120407060603027)) (lf 34638710399027) (lf 121510733455565) (lf 210015244501054)) (node (node (lf 3422871587) (lf 102265856147496) (lf 3422871587) (lf 3422871587)) (lf 4228259873) (lf 15906709701) (lf 3522841))) (node (node (node (lf 368657) (lf 3473749) (lf 368657) (lf 368657)) (lf 3020251173) (lf 6241755205) (lf 139104127639725)) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (lf 3959840787) (lf 120960776315076) (lf 141303419314353)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 8523604047) (lf 141304291885304)) (node (node (lf 11342749859) (lf 128655343566906) (lf 11342749859) (lf 11342749859)) (lf 97322144410151951708749891) (lf 13208364209366475784230) (lf 3326247))) (node (node (node (lf 253969) (lf 3440993) (lf 253969) (lf 253969)) (lf 15906218149) (lf 5436465223) (lf 62129856897071)) (node (node (lf 14429659287) (lf 1187845) (lf 14429659287) (lf 14429659287)) (lf 12819308723) (lf 122060287959238) (lf 25233924152)) (node (node (lf 4228128799) (lf 589841) (lf 4228128799) (lf 4228128799)) (lf 1024061) (lf 1144036915261587614) (lf 3482023)) (node (node (lf 15503515811) (lf 126458065109076) (lf 15503515811) (lf 15503515811)) (lf 14295867589) (lf 136905372803303) (lf 3375413)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 128105521225897) (lf 131956831289446) (lf 128105521225897) (lf 128105521225897)) (lf 40136939708425) (lf 131407411962027)) (node (node (lf 663569) (lf 3285391) (lf 663569) (lf 663569)) (lf 12819226795) (lf 5436465225) (lf 140203773485287)) (node (node (lf 7969714099905612644488) (lf 15704563818) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8120639529) (lf 999920078253801626) (lf 141304224653501)) (node (node (lf 2214846489) (lf 92369177608216) (lf 2214846489) (lf 2214846489)) (lf 12819325103) (lf 1859747) (lf 3195157))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 129206509461699) (lf 13429788193594314407980)) (node (node (lf 10403111059) (lf 3375481) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 51132995625029) (lf 1657386792662171728)) (node (node (lf 120409073901723) (lf 12482723847) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455803985946) (lf 139103053766813) (lf 141304358887615)) (node (node (lf 11476967587) (lf 14631108648) (lf 11476967587) (lf 11476967587)) (lf 1441185969646010416) (lf 129757943185572) (lf 3277083))) (node (node (node (lf 630829) (lf 3408215) (lf 630829) (lf 630829)) (lf 7315267629) (lf 13758980293) (lf 139104396091597)) (node (node (lf 954846693886673028) (lf 3359103) (lf 954846693886673028) (lf 954846693886673028)) (lf 12550824099) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 16643981319) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 12913288357382309134366) (lf 3162371)) (node (node (lf 1368103) (lf 139650460008506) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 131407277777095) (lf 3457321))) (node (node (node (lf 647199) (lf 3539297) (lf 647199) (lf 647199)) (lf 3288719403) (lf 6375989323) (lf 61030076833871)) (node (node (lf 14429708439) (lf 10201636888) (lf 14429708439) (lf 14429708439)) (lf 12819308695) (lf 122060220711062) (lf 141303956185273)) (node (node (lf 6375596059) (lf 14362001425) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 6241787937) (lf 3178761)) (node (node (lf 26940786663461) (lf 138552693194836) (lf 26940786663461) (lf 26940786663461)) (lf 56629748359235) (lf 16175145129) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f0c42c89290ef21d3c3ff870b125a0bc416684e297132ef401480270e162e243a7892d09c60b3416c82f1120a1fdc1c9877d11be2dea271c0e500520094186830f071a077c30089011212138c1054b8992520ddc5c4852509ae0fd42d688f50ddd2f0646a87da972b249400088fd01ca24442828bbd178224345ca8bc312512e565e0890d17421dcc41a802b004a1d545ca8920974300ac014802717412f0e1bb852917112f060158025158e13ec1fd84951212109441a87730ff22ba25aec5fd16b92ba6014802705e22b94166890515d20c325dfc5fd0eb12e26014802717112ef6000832f11f92eee2a98b7b17732b4c2724bb7918a21825dac8e110b92a0e283890d16762a0c5bd4bb38572083a5cec7350eee239a000c001124a0c9c5ce480d8f2e227c4064bb183be17525d7c58d175b10142e74bab8b36189a5cec001124a009c01286f711921de43da8b9c9753166c3774b938a721caa23dc47908f52cc6015802517251e6e015802716611dc604087710f35000618c800097370db419e4b5b8952161a59fc88311c220ca000c0e5173603a400081a70056009c012810f0f5e1dcc4298b71167e0d8c49487290a4a13345ad890c89c700ac01287d90fc21df43bc88df10761cdc2718424967f0ddc5b84001834e00021d8c6ed0c4d00060128027021e1ecc3bb87df0f621dd443b87ad0efa237c0148b7106ee0d9449489050eaa1d3c16c8921125a154c39b85870e660e341ca83b1094219cc1868001167d2e9e0a0852297370c645cd4ba5862a1c225b5cb6b09992e8e42988d510e92e6e4888b9b0a0224340158029004e00940d3810f0f5e1dcc5d0c7f910a60bc437484ca973f15fc2144b9b81ca2444013802517361ddc3d98b9d834e043a5cdc4fb07f600ac0128839084a24225ccc3d908312e5e1bb83c0972b24245c9c4a908512e460a08360971f196c03a47e38ef61f8a5c6c6470db92e2e34387328fbb23143ee4b8985ea2e1e5238714970b2d9417a4b5b8a72245232fc65f16b5291e52387fa96cf14a45b38b3a9707291c42a4b8185622b7a5bfcb3b12192df60f885e895330b6454c4b7b8aa61cda5bcc56b16ef1aa43a24b758e662dce57e887296e300a40138025021e0bd45b7cb610f5d2c5e3a38b170e912db6151809496d721542c48b698eea21da5b3c8590e2a1de446d4a839506237a5b2cb6110292d8e3da877911921bda23dc47b0e652d8646a87f896bf2b9c3994b5d895224825adc66100e92d664648b5790fa1ed25aacac910e52d4e1b1835a8baf19f42eb4b518eea230a3dcc8cd0f712d3e46188c5102d2d3640b8b4b8eea230c37a4b498e6e121439a47bb919e1eea5a3c4e509061cca5a2c6790e652d0e3be8b4191be1cda59fc32d040e240259ec2d906192cee0158027167312c42654b378eee1f7a59ac5610882148a599c66500e92cc629484cc965f1a543a34b2d882613fa595c8c1165323544694b278a021c2a592c5010e112c8e3b988849643153c27c4ad995b2082a577caef0fbd2c7e2b284fe963b1cdc4964b1b959e0bb258cc4430a4520063bd8800962f15b434e8094962b19643714b138ee62c4646086f6961f1de442c4b0d90b22c2e43e87fe961320d4583c8d510a52c163398b038df62c0639a8aff917e2bf647088de95f7173c57ccac9117d2bde46188c5114d2bd62b184fe95e7100c2e74af190722bbe45588c695cf2b9c46f48f591de008c476c2dd05b60082000c8f5000223b404081e90f2a1f4e45e87d295db0cec401c77d10052bae1078ad995b21f7a574c8f711de0e841cf809495cf1df445f86f895cb0b3c571c029004e0bc2570cadb0fc12b7e04087650f252b762f9870495b71de441d4ad98eee231c37d4ad78c9e1c9a56ac40909ca12142e747658eca1eec0954ad390c22314472482f917a20ba568c40508492b3e37c8a9b95361fe2566c7bf0fd7227c3f54acb859e0db41764ac991c2220a556c46115592b1e28084f8958b0f34226842f07de20fc466882488db17042df846d0cba01d2561c5c10b7e11b41fc4ab9892e2ae2560c6ab092e025255fc2490c592af6346862c95772344447c8e1111d2ae61538094956f1d4c3a24ab58b4a0082559c46304da01d2558c3a30e992aa62ce8aa8955f220c47087d8955b118c3924aab869a1472554c59f00412a9e11c835c954b131c1fd83e707c92a8e2d286ee9543167c3774a9f8d362a763a8874495372354460488991562222526ca4d00192a661d1835a952f0bb454ac1cf0b852a4e16c835a95230e9c2b6874c951f0d2c3774a8d82821472545c4e709922a26541885c950f11bc3124a858b421bba541c77d10a12a062e185bd0c02077253fc53d00e929f61c18a5694f70b7c170802094f3189c316827908c601d253bc74f0e9129d63c98a7380c21d943c34a718cd61742537c761019a1d7e3af800c94db169c221862a94d7169c2d4802094d30034030875f119a1e12533c74f0e89299616c835894c71d3c3a34a6190ba297e3be8a5d917e1bca52dc8830b9d29661d1835894af195c32a807494ab1104529c5670a3129463768a3e949f0ddc3894a4d81021d8c467879294971e4c0404a498e22291e3ba88d6948b22c447088be94870f741ed8624948303dc27d4a3f83e217aa51ec143001e01d251dc02f0176057c0a1808300e9) (q (ReplayFast.packedGroup 6 0x31744c64c99810a0194327859b0c561bbc16c82db0495325e2f986b4992b323c649cb690de5324606882f0991f12a42c04c7381a231ca591cb23116532364728c8b918a221a5f5cbeb0df131f605180a1062a0c8463e4c898ce619b44c4898d0b42189263ec96d01ee048a552c06700c61532429c0870106214c2bb4a8b8dee230442ec77311a62f9a429c06700c6153404180870ae214444be89811516153c63e8c8905b62654376854f0a4a24d447d82dd00422f5c25888bf11821df43b9885d10a62a942724c8992fa32143a78707130212c44c085250be617f44c489791322321e20284a909ca21743be88730b013216197850a9907019447d81c103b931f604180870ae2144c545854f0a4a31f2640c119022a031263fc85f11aa22ca63ec6ef0b3225f44c084b1126a23ec4c4859d0b3e00844bc850b080a139442e877d10a2314406380ef018931ee429877310ea160a55ac93511f6168c55a4c67818e047c6334c758b321bba545c97d130231d44ca8a8b0a9e149405180a118f225b4091811f062a031c37b8b7f18a131e619381a70dee160c5b4cb69118531d6043808300ce018c63a85770e9e153263acc750e1131de15c820c98eb26042a7852512fa2fec639c32f12d92fee0688c5110a61dcc43a81a70b052a2e072897d130212c42a7852501460284545899509ce31cc42e80c701a21df44b688bf17f52a2e4be85250a9e03944c084b118ea25b40688a8a98eb028c050806311f603bc19780e102492fee5fd812498e712c45454c71976a22fa637c1c903961bba636c3e3088931ae2e78c69880a25e2633c0d112d9319615c86c098c714943924c618962131a62fc0a501420cb45f04c5d8cda1cca62dc6690e65316629c851898af0d340a14c55865a0c3a629c2f506c61caa628c4b10991313e0cf8586989b2eb44c44c4b814a028418a8be0948b12c43758a450df131260fb85ee988f069c5ad4c45888e148a621c7510e4d31063a88724987f2b3c17a481d91d60f043bdc77b103930f633e85ce987719b461b4c39933a30de2a987328e3312c429484c917061c6261ac1a7163930ce191810e98632ff43a44c2f895225e2616c4a90d7d30ae25486c8985310142e94c278cfa1742612c1ff077d308e25b875e8ed701843c5876b10d214d2610c5290e21307e292872a983b14941f384dc983718bc3954c19896612d45344c1791c21eb260ac74f0e49304e00687d10ec7233c3b14c11834e0f1a607c1a514eb29d40404c0d8a7215c2605cb3f0841296e20284a90d7e228c4708a5a9813185c30a844f085d301e29c8984980b033c1774b3981a22ce252fca5f1105300e18d8c01859e0d941764bff93022ff62b189848f0b1e140304bfb862a1be25f7c54f17dd2fe61bb831b17ef2fa438a4bf589622fce06884c897e30c8437b4bef8a3226123b0c38d06b11d7e3b0875e97db10142724beb91922c3c2644be99696235a5f3c3770e292f9606882ee97a318c4388883f97a2234a39cc3930e710e26466883e870f0e24037838697c71ca439385430cbd2f860f8822697bf11a423285bc97bb1a640fa85e897b72ab42224ae9882a2ba25ecc46b07f12f06020804509fe25325d0c5990b812c7618e8049021d2c4e507850114012bae291851909fe02fc29f814294ff14fc53f47df97821fe23bbc50309f5138e3bb890109c61f7c1928029004e1bdc57588c112421dcc3fc82f506c60ddc49486590e4d1dde58e800111fa0cac2718909162624440728029004e1bdc3bb88c112321dcc0f887f9061e0b341784b1389c60c6c00088fd1742140c4868b1309c52e8607284fb07f6138c5d0890897af0c6c37b47df89c60c6c3ef4bd583d60c3a5e9c4cb10a62f463b98bcf91821bca5e6c737179723945e4cb510de52e860158025174120e6455883895a32c0437947778eee2b425d0c4250eef20e43bb88c70de52c7618d84e28fbf138c3ef890d16272c4c5d04ae98d2e179a3efc7df09c60394014802715d2244437b88bf11821df43b988df0ff20bc457282cd120a0c341c683a316f624b2574c4e3000223f4072850309f613e424a8acf01ca2ba23efc4e3000223f401480270656240458e89110dee2bac46089210ee61fe417a837712521d4449685530fbd2c7600088fd01ca140c27c854f0fbf138c0728029004e009437a88bf1182231c3be87730eee237c3fc87df05e22b9410582cd120a077c189838d07462c725d2c62f0b792b46015802515a12dfe58388c096bb09d403a4aeb8052009415c8aea95070cbc38444e3924a138c541800111fa2dfc5ae8ba4978f174c5e2c1df061d2d7601580250a0e1414486890912222d7459d4bbd8efa21742724b7f862a1c1a541c4e3124a2a0c18b860112012d9e5e1871095070c5400088fd177a2444385850716fe243448488530ee621d45b389290eaa1d3c490892d09522a0c2a983b50b0d2d9e1bb8b6697872bf44684bbd800223f45c4c5050e15138e49284e3000223f45c48911065e00ac01287070e122dfc4848b5d90a61dcc41a8b5d08512dfe2838b7e972b1a3c55b4b89800223f42828bbd0e111de631786c489c724945ca800111fa00a401384e30a0e24344848b3b17422f0c42c877312521de443a87550e9e1ffc490892d05ea12a454185530766161a271cbbd0052009c5c4890d1676) (ReplayFast.packedGroup 6 0x2e72535c9810ee6261460b8a6b0b3a349a535c7731302305c27f88fb126a03f45354d2789fe021c0338d471a91305e49a8087182e0f842cc8418982f26143b98d3483970ce44ca8ca513021dcc27c81cb0e9e1d2417f8708839726144c087730672265427b83fb09f20394652853912fa23ec49a899d196e03f44b68b550dde162c535898d156a072c4c487090cfa0c542e780d11106069c60b8108839726043b98339132a261427c80fd194a13dc5aa86ef0a7225f465b896d133a039439087551322069c0e5838d01a20c646a1810911ca1ec646287b096ab34ec69388ec8397020c03188fb126a021c03386ed03962d541ac81429a97352c4734d2787be148a5aacb550ddd32964c08339132a1dcc03188fb00ce15342808ac709ee32dc07e80dd09b60f646a44b5594d60f846224a7b918a20da19cc33916a9072e042806511f624d40e547f982a6160a3dac59b0b79178e37786250c4e110c0e48a7a8673260419c89910ee61ed427f87f9082623b437785db0bc632923fcc9850ee624d4043841907c21fe23dac9850a7225f44c080e501ee25b45f88327034e232443e87b51a4d352e44485ce9a9323ec49a802111da2a826a3c01d017e31126a2c6f3118231f646a88d3197d0ce619c8c7d12f212a4281896d0a4a1bcc46188c510ee348a6a1cd410e69188e31183609a8319cc33689890b4226320e5c1cb14d6093269bc08300c634e2554c66b0b9d0ce64c287731a6e2aa419c8d359a7a1fe61ef85231a761bba19cc773130a25f45aa8d3713121bcc46088d5155222443fc86b9010a020c04384ff01ee25b469a898d0d62163433586ef059a0b64182897515d61d34215899d0642034430b8b0506720bba69ac08311f624d469a4d3d91da1bba554c8fb126a34f427f80fd155134f649a808707c2106269bc9850ee6021c0338d3701ee13fc20988ed1a7a1bbc29185a1088d34fe578842091db23ec49a88ec9a7b31d469dc08300c60b6469cc2dd028534de63e86f10a1d34d63778d3389fe03f416c82db15d6110c0104d31810a021c3778307060a17bc3a486b29a531a7c3a24c7d8a4a34a44cc8c7d151534be3178d2d8cd2189a695c6690d7d343e46a8d0e9a531dcc4c2853912fa1bcc464887d0f6a13e407b896d01ca069c1938d2781a20422692c4a91a47069c2c44d218ea21a543a24d1f89ca173c68ec88910c5346e68388189a33262433e898c9a2f0c541e083bf034e0ae44b6833112e132263348c889a2b047c4b64d138be617a2688c8d50c5e343e46987109a1b07042e14d0b860a1bba684c6c71a0f22ac4544d0587ce25e4681c4051a0312a42104a7b94f6092a5bfc6f316fe131a67fc659014e02943aa8cfd8bfa1b8a585c85916160bba67dc3930e6933e6339840517721cca67bc5af0ddd33d62fa85bc8f2b1e540404c4d8cd21a5466b8c4c99e710142744afb95f61bca678c5f10b7933be2ff897099db2dcc2c14c4b8652312c4b84ceb8b1233a643e887a8c3f0e8c30f4ce78c621c42637c01d02823112606c2d90ddd187e60687730c3e31bc672c68f0e9931be532808500ca31bc1264abb83921bba3becabb0c29187e6068773010a020c03280630e9a0b641ac835b0efa051400d861f0ddd1df60a0877d0ddd2cae595871a99c7110c53683570a4533862de85df07c93036390806500c60e2a3bec087010a24d447d8ab514d61ac230fc61f04991dce60689990efa26442a7852517ce234c3b9887519bf30bc2c04cdd862e0bba66dc62f0b7d33664cc8cbf8a4a2f9a659c3770e351df66068cb30efa1d4c4ca8b558a4a214e5fc89988efb30346598cbf1302214c2a785250efa26542fe80a7014a1c1437085070cd21a5466b896d12f226240d384050b062d542e7477d93323364334869519ae1df44c44cd98de623043b988d30e2a0d9c4ba8c6b87461d1a3bec6f3117e1df44418c6a99af1a5434789890b1a2632606ccbf10a6021c0418c0c9997029c0528cca99ab2b244684cd391be334647088a2999f1ad43124ccd97861c52665c6e30dc218bc334871117861cca664c36712e9331e3398ca6998b069c661c5831983217443a4cbf97fa32ce4ce8cb31332153c292808701060194031838b06ee1c54468877d11be1cdc1c6839312ea0b642ba851306b532f62c1871519772ca443a4cb98eb21c1265bc0a3014203dc65ac32f024532ce4298087010614e42ba4cb185b61bba657c66b0b1a173a58ac38d0e8d1dd643a88770ee61dd43fc883705e210a40638b14995719a43a34c998146028418a832712da03dc2818122968303dc3bb43b38766160a58ac3e709b5214e033806310a62c542b18546962b2a942a7806700c626742a385110a2632644c88b41162932a6282896c96832d0405280a70c921b7c3348ca919561df446f873b071a0e4c4ba82d90dde32b630f8360995722fc37985fd13292d066548649010a019439086cd0eaa18a4312899503961bb4379824b117e0d6c3be838d168132a632480a7014a329433486e30eaa2654653cbcb0e652c564c6899d162a1ccc334867d131217c4652c0a7014a1b8438e86dc994717dc3704b15814e029446f877d117e1bcc4ca87550bfa2c52650cbcb18b932664ce8aa500ce018c2a385110a4a153c64c8978993f221c64ec775193723943994c99991e21cc3be88df1932))) (q (q (ReplayFast.packedGroup 6 0x14621d8c3b106b1209e46788269b430fec2754d9f838a070c1ac4d9d8dda166c2cf824d06b1366e3348d9987f6179a469c8d511a61c4a6cbc69f0e993656334874c9b270a741b04d918c5e1b8a6c7c67d0e65363612483589b17077c1134d89839e088a6c3c54f09ed36162b1874c9b07066c2c34d81827e066264ecc9d0b9d35fe300870699a31afc441ccd11105327637284e8918732744614d7d8d8235ee3898d79965222926bbc36106b2058453c4d7581021e443bf4d738c5e1b225c7c65d171d20ae466882a9ae307c41854d6f83ee0c4a6b6c5390e5235ae28e851904f2058455680749ad310143798c7109d51fe646b88770a5e1fe438a4d67882e122424b86dc9acb0e8455c4d63854209322a0c5430a8201d26b0c5510b0e11dc2724d5f80e201cc1c24d5b895219ac31886be9aaf0d9c4eb4ac395862f0601985c088d311a42564b17978225446ab8cff0ea62c5c1d48d5a916722cc3754d5d883a16026adccff1aae356a6a9c1d70b7d2f066ab8cff0ea6137c2b187490e8a2e545e0869d012a063c0c9851d0a4613fc29e8d529ab70eac04a4b6d80862db26acc69d074a1d1a6abc56b153d3556017803309b5354e1ef84469aa3254404a4d4f8bfa17126a6c271070935265b782ee9a77140426c4d1792c2025268ac19309fd33662b683ab0e912c8e20286eb1646173a3c8c8cd0f2132961ed844698ff00bc0b4865e98e71bac63f84e4987300bc01984dc954b1d743a24a49810203ac3cb889f0f55221e1c6874c90c30b3c176461f87460c4a19cc4211612131a083c1070ee6072c19c861f0a4a221c430874f0e920194031864f0e4e237e1d1838490c3072c19c89890a4a187c4ce8553132219cc4304887932226240428087131a1ac43358a67133a154c430c73311be23844398c7312f1187e67f8107820e264455281cb0ee6149430f850712da25e42fe8999194a266405380a50ea62adc371862f1492221c626461f820e26442fe861f133a1ed63a987048c3f041c4c8852503960ce455285fd131225e42028999014e029405180a1010a021c39785530c3e1b7433486b7186e166c47288df0b7a231447084d510c221cc275858301ca069c68a461f8c5e191c4c6867d16ce30da2f1c62f0e21041e4c28999067226243b987b5020e19a43358673187226344ce861f0e9a25d41c6836719b2236446988ab11aa22a440a8d170bc61c2a682c1df0ba5178e042806511f624d42cd860112f2178c4b884a90c5e20ee15c86c8820f072c19c8999131214944bc84a9020e221444188d511c2234c451883319ce1afc682898d0c5e166c69d4107867226240e58979080a14944cc87b50b9e162c08388d511a61c4441d8d490c5e3532083c85f014602842e786e512f212a408384e912da039465a483b8e2a34144bc883b106e12a443e88c5115a21dc36383bb0b1135363008c17990a170a3dac999154a072c19c89890ee61494267850712da25e425484051a9a1b943da8c390b9e220c47088731a451ed605280a10e021bf43da88d7118a20dc44384270ba601240ef8c168f6b1c44673862f0f6a26326a6c33913122a944bc81cb080a12a4283896d1332149442e81069a93162c6a1cba50e2134ee2e185bd0c02321664186ee820f20d442f8875084e13a40838588987319a4339874513392d5616c831290f732143834339867217cc2d089850396021403288fb126a149443d89990a72193c4be85bd09620f9c263885111c2237c5aa86690d3e30e25aac5a10bc521ee19c85f3171a26442d0898503961dcc042806511f624d429286ef12f221ec4ce869f16aa179a5c6c0a7014a1a345c6487b8aa6323c43a887b11aa21f446988e90e221ccc31786690bc5215642a88c511ae2f9a69acb83098d34ce46288549a630d5c3774cdf898e292442a4cc58d7e343c4524c73932226742a98c8e867317cc19c898d0396149463989990e0a331466f8d2790ba238a66fc753133a2dec1c98599199730344ba4cc5931a0ce46398999132218c40e585250e160c54662861f12ea0d9c38b88d311aa205462f832f12e225b415c8c10998b26644c88631133a154c5b38c5c98e7072c29287050e9e1d544ce89910cda154c39988df11c221cc66f43398b320ce260bc22712e10ce62f983391332072c03180670a4a305c2a6850712da31cc3a98ca5933a154c6624c7380c6019c19c854d099e019433385bc982f0ce40328067182e199c03180670a9a133c2de4c17814e02943708695133a072c4cc85250aa6332a19cccff06712e76432887d11d21cca19cc1cb130a14e44be85f309622634042808713220ce43a7899d0d66154c33685e70e660fec5dc4859976e139219cc5250396261429c897d0be61c1c4c884b109be0ce4393862f10b2142a535c2cd0ddd216603288fb126a021c198897912e20ae461588a7118a215426383e70b82077400f81bd082e17aa19cc3150396261429c897d096214941b187230b7a16fc1f381cf098e216443e87ff18e60bd20e5c9850ee6020c47d893513020ce44ca8ca50396305c27f8a6b0dde0c1c6998b9d131217ac37e85f71a612e7649a88fb01061dcc4c28981194a0ce44ca8a6b0dde305c27f8d33131a16342e388ed05b22bac1ed842b12ea0b6c182808500ca021c67f8a8113221ac4317866b0e9a184c4ce88950726) (ReplayFast.packedGroup 6 0x2dec724c8e511c623ac3fd88050ef6391e177833d1bbe0f040a580ad02e6391609580d50f421ef2721c58d0cfa207c47187329c831e7406a4e3f892e105a71ec5990be6179a71dc5bf0c5e196451989f11c730ae46154e37855e29d271ac7e50ebe164c11a4e3387ea0f92706c31f1c1938c62cc85bc9c5f12242564e2d863e1bd2715c507150538a63b18e278f4e03aa712c7a10f11388e25484269c43027c04d85869aa326146a84e1f99d2139441585809c3b0fbc70dc00d105120ae1ea84770992131c066841d08a220aa70cc2cf103d385e3b387bc9c2b0cbc383482b87de2094415875f0b221032709c2db03f5384640f88e29c1f1eec5254e0d8dee22fc57e8e0b87261cda704ca1b0aa6280a703c23b0c5138162b5856d003135de1248d769c07129c2508a749c030a8415281cc9bff07d42f74dfd849237043134dfb9b8218926fcc093092237de31688cd049537d603680690a9630e26f9c089011a15c26f8c045008213ea6f7c9af1356356c4d144af891612ba613c58d184d37b633586129bd706440a14bc180622f024a6c0130b3623bc4a64de9936a272c4f88de789520124213456f8ade12642ba808f032a1ad42ef84fa92d3126435a8573811e15da2b7c573012215ba4b2c08d011215da4b0c6cd0da218924aec5a70ddd25660ca810092ab168c2f349518142014a4a6c59b07ea110c26e8625119a14843288a3a929324f44e9494589b605ac26b48ef8ee614dc477494181fa0c3249ec36d0e2524e65238712926b010402183109267011402185ee9257189c479c5c3117b06fc45e48ef8a2214ec466807491c30b6c16e889e91ab166c1fa88cf88860f92466c62504da18b2462c1a706460f1a45ec26903b9008649180209177244c45d48b9921e22e245bc92b116d22d649388b4916724bc45948b1923e22c244fc90b113d226647f88989103246c440487d920621f2437c90710dd219648b8864812b23ec04a484f91f6213a426c8f9109900fe016803e806b23c401a481180462042029c02d00a501460168050809b0264026404b8132012a027c099009d013601b804c809700dc025404f806e013a04ac8f30129006600c8094802f005c04a4015802a0252010c95d004122ee4a680209173252401048b792ca008245ac961004122ce4b4802091632564010489f928a008244cc939004122064aa802090fb24f4010486f92820082432c9510041213e49a8020909b24cc010408b81160082044c0890041011602280208087010c010403f807e008201ac035004120464778020811b0234010404180820082030c81100c10036408800c8faf20443eb478390221e0a040c86f01011db6437876c8f17227c3c5476f913e1dba3b4c89f0ed11f0645e87c08ecf22f43b347cd917a1f323d4c8bd0f511e8645e87a08f0322f43c04841919e2262411c8cf10811f9e46787e68f97233c3e5479f919e1e7a25dc8cd0975202e466880a8fcb23343f247a5919a1e923e3c8c50f8d207e46a88b287af23541eb415b91aa056a402c8d510091f1647087c48f2f23843cb41bb903e06ea3c7c81f0f1d202640f88088f6f207c3db479990fa1e62410c87d10c91bae45d86ea8fdf22e437547c7916a1baa3e2c8b10dd51f0e45b86ea8b2f22042cb44bb909a12ea3e0c84f09750f5e41083d68f33208c1eb42938fde0a4a0ddc7c703751e5e3e281ba82b71f040ad478f8f86056a040c79901011e2e3cb808080c31e3c03047898f1201823b7c78b00c100363b7800c8edb1db400647698ed200323b3c76700192afe2d48abe99c3168c6704d67808a359a6e3c59b1b8d37963358bae8baf16342eb4d65808a35926b7c2db1add2f762d28bdc958301145604abd8b422af215dc09d0575035601380d483ab00a40ea40ed807203b2075c03901d5079e01d81e683d300ec0f4440b807a102a206c03d08190fbe01583ee958b00ac562404d804a0132025c025009512ae04f84aa809f00940274469814e11a265bc505196d2e362f88b8c973301145cc4bd980662f6262fc5fb18bd12be05384ae882f011420b441b808a106a20cc0450831014e01f8052895b029c25640dd805e037206fc02f01bd038601780e0858b029416242c9814a0b22165c0a5059506ae05181aa80a300fc0284ab9808a2ae2080c04102010fe601983f881c700bc07142c7814a0b1a0d4c0a3035107ee02181fa83bb00c40ee4ca588be32926f1c6010e15378616c8d709bbf069c18c83c09bbb05b42a68ddb80e60e2a6ecc4410a31375e220862a9bab10542f74dd3888218926e8c49909161b82246c6db091a1b8a455cb730b0d225645588949b8b371437b4dcf83be0fec2f54dcd95ce30da6e5c8bf15fa31726e4c389085d36d617687fb918a1fea448c1db0b7d1e4e46a88908f0f36dc34180810f26233c3c38db50c7218dc0304dc78ca2189422f85bc9b8b234c4604dc383220d6a6e0c64b0c9a01d26dfca570e4d36f612083588f231e440404dbb880a32726dcc46b0b850fc6213842907960fc26dbc52f06fe1c526dac7130e220dfc1be852d00c136ce2ac87369b63033c1bf82ee9b5f0564177478d80c221bc3c64dad9792229a6d5c6310e2522a62c388a9115621e26d4cb2910bd20de4628837084d35ee6bd86be9b4f31746d2cbc319cd203640680808ec71d8c0064da38a4a)) (q (ReplayFast.packedGroup 6 0x27f44dd831f128e25ec761ce490ab2155c75fc6f51adb23044658b61100a1dec167839306ca3b0a51dcebf062e14e4394872504f230e419a8e471c16153c6b6851d0a32019c0438a3b09ba193c6524ebf938e2f2c29c8c3912e235ac2a78e0a9c5f12fc71789ff139228e418b8ebf0aa628347538e470bfa17cc764ca3114463b1e3398cfa9d8b0cbc4d94ebf9c922722742ca310ce6288a723c8eb0ef6238c40288e50ff60b3c1c983651c8d38be717899d1d7a2802717c2cf1d0a25f448789bb12f6251c724854f0ab2155c2a989f31ad614f453f8ebf0cca0e4c1b28ec51c5e1cd440b88150ff62014177833d067602b40a68adf85162b7a762c365059e239447188eb0ff620143bd8ec385de0cf41df8ddf078202b40a582ad1d8303543d087949d7f0c5418e87090a0a2692717c72706c609c41c983bf1bbe1cd415c89a50cd227ec28286df1c5e13da6b5c7291ad61c92724c2cf07260d9418b8e490e6d39160568e449d0b3a1475ec5390e521c9413c8c391ada193c33180751d7705840b4852109ba3ad62488ca49d0b14e4394872504f20cd403183849cd3202447544bf897e286a6cdc3e71336259c49681cf03a2170c3af87670c5e193c32c87850f2a28b451984510ce21afa396c3d909fd12fe167872d1b3626fc25f831f1cd215642ab89f5122a253c4c18a190dee230445f8b0716c22bf475a8a4b0f2a3a1440f8eb71d72131c26483cf019a1d9c0d98c029d7314ac2938a729d6f0c7c73dc2cf1cf53a164fa894f122a12cc25a876703a2300a734c9bf063e1bdc45f8afd0e6628643348e691426317433e8a15142216642f88ae91d063a1225fca19059e12fc70585590aae27d448a894f1306285c75a8a4b0f2a1e4441387a9150626a418e80d11d6e3ae45f9885b10023a6a75cc0d1063a0b3c2bd852b0a4e1e141b481d305ea1fdc3ff87c5161e2d5c2658b1d079e0fba75bc559096612d44a789150ec6074416784df063a034417887ff16ae279402480ed02153ad61cc87350cd21a147348a12983307440e98c189d67292c0588762950714145414e63961a133225fca1711ce341c47284bf13ea398c2f985fd142228544f286731cdf12a47384e639306253c48a87fb0f6234cc16787050e0e141418a89a913ca034417882ef163a07440e9836b0af62fcc2668eab07da1e1225fc8e919d227d425f8a131cc6193c2fe8e6f0e493ac62928c8e897f260c4a7891511d233a447287fb1a660b3c25f85051352279418e80d105e20bbc0e781d103a60dac75487851d56390c2658a111d5f0f9c756c5f317413aae25984b50ebd3aa62938e8c897f23a467488e514f60b3c38287090be617f41978a11142a27944d48e430952323c02484bf08513a9e28087049d4b261c4a98a749d47069c0864ea1918a3a7e19789b49d23140c48bc0f709f11cb6748854f0e5a366c50d85590aae26fc50c8a17122e26145ed8a13063e260c4a78915097a279437b88c1118e23245b08d07107222245ab8ea11422166474f8a150cb217c474985be9d3f12a43368e9e9d432d841678983129e245433e858d184e173c40f81e303c20fec1ff87950ece02d405784f705e2140c100810b13513a7e167831f0d8e1afc15a82af0c661e44412878507e20dac10282ec9d3b078c0f08a4c9d233a4450d4e9b86ca0bba74cc19f1d2f1e444124e958a06135a749c1cf18053a463968e0b11ca2d44747c6f3142d3a3625185809d170f9c744c5c10b7a3a1e13b81dc9d0b196436c4e8397be12b2740c9c71c9e28ba73fc2b9077d39f607b830c9cf70da473cc1d305d907a6107820d035e07a2396cd9b0e5a286273ac2b911891cb628087050be617f46aa872d0a9e13dc1fd8e75133a272c5198a2513e22f6c2548a2d0b1a19ac2e78ac91cef228c7384e75930a2854508867317b6284c2c685cf1112239c67d4bdb8c9e2f6c2a087249ce712a447387759a0e39c2396c2cf0a021c2418a87050be617f46aa872d133a272c5198a2513e212a473985250a8216045ed887710f228b46458d070b1a19ac2e886c703fe080c3ba4e738a021c1426b85b70e4939c615c86c68e5b0b3c28087050bfa382c47288e90ff633a43968e6f8a4a160450a8e6b8952279272fca27095227a25edc6650b361c9c13a826b0b86189c31583f509262f6a725c5f30bfa39342548a1e8e5b140438483150e0a34ec26b80c70b6e0bbc1b1872c9b37392c6cd8a189c3f12c447288e91a662edc70f87c69b37286c5018e091cbe39ac73182cf13ea26fc50b8a1309620c7c72186f7142222fc2cc8bb515fa13946cd8732977b2ef445f4e6d99d21602735c2cf13ea285c25886f3118222fc40f8bb515fa139439986690b9239a45088a130be2317450a4e698b36193c31287250e4e2ab47304e5f9436397c5014e6796ea323a72fce091cbe398c70482cf13ea284c2588e4314221c1c18a832f1352034470588e51a661fec26582f11ccb0f9c0e78ba09cc7166c32787250e4e16f42358e6182da151a72fc5f30bfa27d44f28a15142212c467c4e5d96f6377c72dc77b11d5396667c89ee9c97392c50d4e57893e29d2631c5fd0be628cc51289f1080a13946398bb50b1a21cc5168c8f0c9e318a72ac58d1ca7101468f4e518bfa16fa727c2b9062e0efa726c5f313cd392e50182cf097a26fc1c9831706ca) (ReplayFast.packedGroup 6 0x266c4b3892f0a9e11e42408d6b14fe27c433284c308423c2440f414b85ce052c780831b138d3c0618b814a9dff3be40fb84ff0ac23b6a77cc1f7082a3b6a773c099013a083a740c28b14e92fae37b88c1160e2faa2cbc6f7117e2bf439b85570ab21cd44608b611dca201458381d100520b3c7408805160e074c0e88029059e149c75c8c190f1a292c40f86850d120a2c2cb83cf06760bac2654e8187d63a0425984c7079e207a740c7690ece1efc3ca812b05160d0a5f5c7910f2a292c3c28eb907361d9c1f5c4b5019a2faa1cdc4b307d6131a0a5c2e707363c042a9854f1dd20e4c39a814b066a3be4031806503963bfa0a5c2cf07260d94173839b1dd21cd43348f010aae15642a78e8110c21fdc4008b611006232c40a833d06760f041df812702960a2c04d82ab05720acc37b8a2f124a257c36f87910f0a148c2248f109d030b9c1cd8f010ab2155c2a983931dd21cd40e981cf0a9e0cd439387251abe149429f8d4d059e0e4c1b28ef11dce200446586f71d0226c2773c2cf07260d947788ee505de033474089b112d624dc37b88c1100a0cf456f833a9d0319a41b28393059e3c3c3fb880116c2200c4658815067a1bdc0938ee71d013c4624384ac9e1f0744334836507260b3c77282ef019a3c344038817067a0cec1e083bf02560a2c04d82b90f7e1fac3c5823512b619f436d85f112a53c366998a7b16a21bdc4af8993141603dc27f83fb13da130c3e38f0b898e3c262c58f0787ce170a261c0291832130c25184209e033ba47054eef88f61602774c8e50ff639ec77282cf15c623ac3bd88e3100a2d441c9836506d20efc19e833b10c20bbc15681b1019a1bcc095895f1c5f1ef43df87670fd63acc11a439b859e25bc49d89c707260d9477486f70e6a1cdc46085590aae2d844028ee505de0cf419d80cd15bd0b9e1738317073532de43a8c8e980325b465b898087370b9c717839b066a3c04600854f0aa61cc477c8eee9e0b049c28e4eef866a3c0433482cf0e4e1c941b18d5f0a7e21841c287f716c209c44018815067a049c77386691ddd3c0e2d086269ddf377c1df82b91ddd3b9e36f84ad090e148a600c2e7073630044728e0a87370e6c19a8e0b0a9e3c042ac8ef91dcd3c060318065020e3bfe1c287289df33bf43328a7f1ad53b9e19a87270e4a357c29f83850e4e09c4392853f020e0d8c39885530a9e19a419a8ef916c220546ef83bf05723b9c7774ef98e4e09c4392853f020e0d8c0e981d10cd20b3c19a8ee505de03340688ee71dde0ae4336867b077e2054402833d06762b360958acd04693bbe03589af1dde2822773c5fd0db50e6e77c839b1dcd3bf63278659123e19b44914e2f9c5e33ec4728c018ff63002717ce2f19f53bee0ef8c269c5f0b9c77d85570ab20e4c47287fb1dca3bf4475877b06ca0f041df809b057238bc32c895a9dfb23943fd8ee511c620140e981d1059e0cd4393872506c6041c29f82ef067a0cec1c280cd025601ac3df87bb0fd623ac3bd88e51916073c1e083bf01360ae415681ff149608d4613895312b616642f9846c9df71ccc475877b1df60e6c1b44e358a4e13043c28e350f8d3bee17387331df32394471880511d61dec77b42af8d821afc1578e029def1fec77282cf15c60e4c1b28ddf077e2184177833d06760ae415682b303a2033409587bd0f7e1fac11a8eb30ece24dc4ad8ef5865e17f43834eb38966164c3e342e785ce154c4de8eb3062a1c242828ef38632267a759c97112060b9c2a78553137a35ac53f853f0a7a0b3c19a8eb30cd21cc41b28eef133e3bc60688ddf16ca0bba777c50509f213dc07a80f10286148c24783df088e37c452b8ee18b5208fc3134eb392e2240c173854f1ad629fc129855907263b8439a42e7927624044b782cf05ce0e4c1b2873711ca238c4758bb7100a1dec19e833b1bbe0a2c4cf8ee9062a3bbc3848505137a12c43e384e509ce06e424183d51d653ba6475877b11c6201447287fb06ca0e4c43083691dd23b82775c3931dc21cda173c73311ca2edc471880505ce0e6c7758eef862a0b3c1b28319067a267c0bd87090a0a26f4776c4b109cd3bae173839b0e663b9e475877b06d30d940d083c085cf1ccc4738d0711c620144818971059e0b9c129836914fe1c94773862f04aa08b436089c30c922712774c369059e095c773c39306750b9e39988e919d20b9c174c52b05d1389e25887c685d306942c142e78e660b9c4748ce911c6201447287fb120225bc167839306ca0cf417980ad02561efc3b78ea913710b9e77383150e66238c40288e5176e34cc480896f059e0ba4173839306320cf44cf87090a0a26f42588c5109ce3ae40588e269dcf1ccc770c8e50ff63b947708c009dcb0b3c1b58ee381a60bba770c8e3100a23943fd82cf07260d94177833d067603340d88edf82561ef476ec7cd03a938be475877b11c6201447287fb059e0e4c1b2833d06760bbc1df80ad025609fc7074a3b897e38bc51d8ebb14713b6e00c801500853b66177814d06793b5e30a844f0c2d3aee4e48ebb14693a1e2e085bd037a3a1a76ac7bb0fce08d41a08ed3815a04aa761c5990c8e3b0a768c59b0ca6170a767c4a31d9b01242144ecb8b323b0e2f885be9d770c7c4cb89631d8528ee19a8a3b125e267450085390e521c946b582790c9e3aec1c24a3b9476)))) (q (q (ReplayFast.packedGroup 6 0x1efc3d087eb01aa08d433e86110f8e1f040028f6b12fe261c424c5f31d4d000e76c82cf06da2f9c389852d15da000c39b88e511c623a43d887fb100a33a4571886105de0cf419d81d1015a388453987890f1a2122001cbe70af6154c2a78525059e0db45b88003013225fc7488d3b158e25ac06380e51a920432001cbe70af6154c2ac854f06da1c4c576852d1db20b3c7b3876f000600e401b894b0f7e3a440958937067a04343d888069db30b3c1b68ed890933cd442487a10fda3dba7a0c2cf06da3d0446b88d10f621fec4018afd15c6218473d82ef067a0cec5bd87350e6e0744056828b0ab204ac3de87bf0f421ea43f580d501da08d430887c70f8200147b5809b013204327a0c2cf06da2f9c38985250a5a2bb47a08f5f0e6e239447188e90f621fec4028ce915c62184177833d067629cc3c2876f03a202b479a88490fca1e8c7b7c07d00fe05ec0b980d5046a18c42c3810d009212aa7afcbe706da153c2a9857b1ebe2dc65b889111d2223f27afcf5f1ece1bdc4af4f619ec23d9618b8f649db336dc46b88d10ff6200c76c4f65928e25ec48682cf1eca3db47b58f629edb36dc5238db09ed7155c2ac82cf06da3d9c46b88d10ff6200c57e82ef067a0cec39a8f6981922b7a7b3c5570ab20b3c1b68be70e2614b45768a730f1a292c44d8f670e6a239447187fb100a3cd419e4f678d0a19ec3204aed859e2bb27b2c97b121a0b3c1b68f650aa62dec47288e30ff62edc5948e7b05de2f9c6db8f570a5a389671280d49ecb3d1c2a78f639c8e1cda7b0c97b121a27f418f86f51ebf0b3c1b688c1117e2ca45b0880515fa2f9c6db833d0e6e14b42ac8f349d1b14b47464f5d8f4a03aa05ac4eb09ca02d40754f5b8a9e154c74889bc9eb3031c1794f57815612e42734f558b36170a7a9c67d14413d4624f85869e9f153c2a98e9114153d362808507134d3d2e30682349e93009c012800102153d1e4d28b2113e53d1637a89929e8703dc0904f41859e0db44c9897b0132027c37b88c1118e2d8441c82ef018e13741f38f3f885225da79ec8611cf63cee0e88a689e7312e405884e69e6f0fd426b4f35859e39ec177876f015a1efc0954f31959e3ada790c14b1e42272c18b8f309e6705dc2c14f318a522f9c46b8b510ff634cc4cd8967125a0b3c1b686f710c23b9473d82ef146e074406680d1136a2a0c50784b118c21f1c1e7875f0f0a3cbe1f689f09e43052c1c98f209e5b0b3c46b88d10ff61f1c401833d067606e4308823500b6074c09580cd05e52bb673d825b15da1fda791c2cf11ae23443fd88031e560cf2790c2cf06da14a45f388d110062bf419e833b0e6a1cdc1458f210a522f9c4688afd0e6e155c2ac873506da0b3c401833b05160cf446d8ce911ae1fec699879b1e523c8c4b7893b0f16292c3df812b01a60bcc26481b11e313c8e18b8f229e4b034c1794f239a663ca439b85590a9e1cd41458b7b0ff60b3c4308ee51cf60bbc0e880d11e462c847924f218aae15642948be711ae1fec69982cf06da3c844b7893b0f22292c3e487bb1e5204ac02d80d305e606c40ea4f2b859e3b9417780cd02553c862948be711ae1fec69982cf06da1e6c790831f12be264c52587bb1e5204ac06982f30992074478c4f29896a03342644f218a522f9c46b8d330f36236c67488d115fa2d443fd82cf06da1bdc4308ee51cf60bbc4af899303a2033479047c391121f0a5a3c55b168d3c9e24184e49773156c5dc8b8a9e4b252c4bf8f209e4725ac49b8f2194763bbe2ab8eee94771e4451d8a4a9e3f16842f74f1d8e521c9c3328a7e9e370fec2104a3b8f0a0e6c3b145978aa63bb20a5c2cf1476052c4e48a390b2e26cc18e839305cd3c6625984b50ec52e7e5cf8b1c9e2f0f9c2e04f158b3616fa787c5991c7a104c5614ef78f22292c3ca87670f0a3ae41cd4d9b8386092a2cbc9c9062e165a631c76702f61ef409545979392165c51a8393150628345bd88e511c623ac402877b06d23bda590c505122d172e0728b208b2f265c4b186f711822d841c984bf8b2e300a0a5ca3b029612fa100c3e716fd052e0a589cb062e0b3c7878201136a0b9e1b28ef084033c3c4e582e7146e2a0c50784b106ca0b3c197870713e2172c0e985fd18c617cc51985550aa2289415c84a9080a0efc10088171032162c2c787fb14f6341c77282ef084203346cd4f138962283a787c9cb05ce28dc4cd8967125a0b3c7878a0f09623c4c4da80d106ca0e3c1c881a705de1fdc3ff8b61176a2c3c674881518a23584462852b0a4e1e4415987849e27272c1738a371e1e283c258899b12ce24b41678365071e0e44197870713e2172c0e881d30bfa318c2f98a330aa2289425487951496101475c82010b1e1d9c0668f1196163142100c81f106a221421382010ba5172e1b282cf10c21ff43fb8d07166e1f142fe85f31466289415c84a90412172c3634f0f859e0d9454189b501a2069c17787ff16ae2c744f842e79336259c49682cf063e1bdc46088cb160e2d84402877b1dca39ec1b28c0305de07440668f0905ce0da4095833c9e131ef43df87670ede149c1cd42e7863e1bdc4608b61059e266c4b3892d06ca0bbc0668c0303a239ec77288c919d2231c41c838f07222fac17389f11d52127c60c87850b02207c3af84c507aa1082780c2db05ba22ca173c1cf133a) (q (ReplayFast.packedGroup 6 0x112252c4a50c661afa7cec2db1f3716a43774f9985b62a827cbc363183512fe25f8e0a9f2b01242124f939ada14827c8c1910a413e3e16d887c9f1b37ac16d85210dde16a46524f8b8b0e114c2c14f8983f217ba7c3c1f3061535b60af80bb01b912fe25f854f1ada28d450b85390a3a049c1c986111efb0b3c1b28ddf067a3aee40288149adb12fc25e8ebb1efa0c8437b88c1100a153c25f82cf1ada26fc29c851d024e0e4c7864d6d9efa0c8437b88c10aae156425f84bd07263e1c4a789831ad93e1e402854f059e14e428e81271e19388e01e80371c46250a7c2c5391872135c26c851d0a32031c0af80bb02860f6c22f82ef0122020c1b1844714ae1caa7bec4bf0aa6153c7a08f7d12d63a444bf436b859e0daa7c1ce091d2226a27bec5530a9e3df449b8e9112953df618f8e2d0aae156425e8d6c95bf0b3c177833d067603340bf8ade961b0fb420644bf961a253c4c189bf13ea285c1c984be961b2c347be8e0a9b5f193c395436b86d636ba7bec525059e153c7be89c713761474093893b120225bc2ab855907261cd47c18bc9100d3e0e1a1833d04b20a2c7c0ceb914953dfe22d8a729efb15ec2a78525059e1474093839306ca0cf44018813062e0f02786c365067912fe18f8e2d11822d8425f4b0d961a382c1678f0d138e26ec1908bf101a223045b08e9a9ef7193c2e14f0d8aae156418e8f0d12f6251c4fe8d6d17e13de6167836b18093c3618e8f0387260b9e16782e69d7f027c04d80990b12043c3d88876961b2c344e389bb1c1624ec480896f059e15642ab83930e6a0c6c1b283eb0dee23045838b61100a300c772833b0362095c1458a3a961b2c347054b698456189a586c5590aae2c344bd894713fa0c7c75f4b0d800a0e4c39a8b0d013e026c4c9858916d238b2586cb0d0ff63c0c18b8ee49e072c345a88e2d136228d43fd85530a9e0b3c1b283170eb6218417781cf0cb23c32586c6690aa6153c1678807161a0dac7bb833b067a28d44d88a0b0456049c07b851d0a4613fc38e853d07be123c20c8f03088d2c3640b88070aae15641678365062e0efc1e0833d055a15f47bc895f14961eec0958f2b161a3ca27bcc3eb1c5a04ac46387bf10721e2c01e8037084e250a7bbc31f0dee2a6c7724f31863e3cc27bac36f0e26096c19d4f7187263b3a7b3c33b067e0b5c0954f5f85b60c32790c45d09593b3e1b38b9f834e0f02567c52917cd183e29489f4833f29cc7b8414b93ee19cc4fd40059e4200144e58a0102960c7c18e8b9f146d052e79080051402272c4cd892d059e052c1b6860f1db21e6451b8acf0fee1ffc400880316ae237419e833b17ce1c4c12d852d0ede1efc6f48e2b136a27c4024810d0216067c7694de982f602c40954acf94021e6451b836d159e23743bd8ddf14022e7e71589b4959f0db416782ef018e3b644cd8967125a2f9c38985250a5a34ec26c84dd141e141c1f389b513e203240248f3d096e0ff47af8e7b0f1a1fb443081d1059e0cf419d8f3500fa05fc7a58c728f332b3c545836d059e0bbc73d8ed9133624b42968b4b0f12201c3d0833d0dee27c479a80ad119205ec0b980d516ae0124086460f9e42001450089cb059e052c1b68f5b146e183c46b88d10ff629ec401886105de38ac4da8b9f1eda0b3c3fd82ef136a03244e5886103a239ec53d899b12ce24b43cc878d1e7a0d043f68289046a164c3e384b707a6283c75385fd1bd228ca5cfc0c7039e28045cf8b1313e201242518ecf07ce10a2767c427080a3ab45124b9f89b60f9c76789f08c1f28044e58f5b146e0db45f38db70e2614b4317860f0ffa1ffc59b883916ae2e7c12986390c7a28b4519859b0bfa16fc0ee81c10ddd2e7e500899b12ce24b45398e2b136a2e7c58989f100923d9c7b8828d1ee70a0c1064f7194963dbe24f8401084d3d9e0c081770219108e24f840108453d860c2855114952e7e29284d909ae031c1f389f100922e7a307c5251336259c49682cf10c239ec17781d10f1a031c3f68d3b09b21374507850707ce26d44f880c900923cf425b83fd0c1e1e641a08f5f900e29ec5db84230af213923ccc17d1e69183e14482351e96183c3cc87ee9eb72fa41b68be71b6e1c4c292852d159e0db450082cf1696201c4cd8967125a218473d82ef03a21e243c680c70f421fb426e83e70dee27c446088c710723d6c06a8f3d009210941ea83d3103d3d6e05680af0682207c1448f4a9de71fec40347df83a639ec12f87df041d2c960ac8aed959e0bba002cf2102960e4c00289bb15da0c54592873711ca2d4437989c71de6141c3844f4f802e21f2592c3150aa626f47a78b25138d3d3e1908f419eb6267a576c90112de0b3c1b68ed915da1cdc47288e30ff62ca4402886117ce0cec12b81b10a5a3a0676e878895db3b6449d896f059e0db42ac855715da235c46887fb10062bf4177833d06761cd40568ade95db154c4de85570ab2153c76c893b120225bc167836d17ce1c4c292852d0af22bb437b89c70a0234ec26b84f7018e0f9c1fd82ef137235263fe8b7190721082576c2cf118222fc5b0880515fa218419d873504c63a02002c31700091fae05680d48f83005c45a46119e9e26c2002cf61059e0db476c8f410006235c46887fb10062bf457188611cf60bbc19e833b16f61cd439b81d1015a0a2c2ac812b0f7a) (ReplayFast.packedGroup 6 0x147426e872b0856117c093816107ce27c403a826b1c7628b419e8ed5071e032c7b0876307fa12dc2c983d69c772674497859b14f21b3471d4ed5824e155419a833d071e3d843cf8ed501aa181c0548ca50122050a7a0c365059e272c51b831f05de300c0e88967125a0cd408181a71bbe23140648333071a0e44102810d01ca3d0426f80ed061a1e9c78083c90ec53d062a78e090a1a3e123b5c003139628dc51c876b143626d418f8365059e3d042818acd018e0bbc54d8e2c9e830d9418f82cf169621dc25e8967125a283c5eb88c1117e2d845da8c0305de07447ab89f11e4a03543ce875f1e5b0ff47ec4f25834a05642c14f038f4a1d7c1fe80b48ed70c7c5f88c791e6223044638b6110723de43b54ebf8a72286a724c75b0009391e06384dc9c8b0f9c7d589f098fb140c26c476b897a266c496876b08ae114c76689f0959b14e426c44bf83723d2a001c2cf159a1c341b6800312de24ec25f89bb0a522f9c46b88d11a66200c57e8393067a0cec39b8b490e6a05fc145854f14961eec4df81271376147429184610a9a0524794812a92073c0c2f344bf80062b3438684bf000a0cd41c989bf1c8a27141c389030e6e2dec2a789bd1e82040c18c8ecf1f7a31f440a4903937e12f4481897106da0b3c47288e31c8e1fec5948805062a0c645f38713067a0cec4cf85250c5e049c115850709b2135c38580c701b61b5c17981cf04f601d422f85209c8b391439b8b7b0e6a153c4de866d0ce6140427b8ac71386270420985a10dde03047c74e45937e24044b7836d059e239447187fb165220145f38db70e260cf419d8f750a4a14b43178631024e08ac3c4876f0f1a270c3e687bf0fda166c313851d0a42124c722812b000e02b40ea82f29c8b05c403e8577046a34ec0d88f5880072b341b684bf059e000c1c98e451eca14a45f388d110062bf419e873716f62d2439a817f0a9e3922722c36d059e3dac18e8e451ec5392675f8e49059e2344401833b05160cf446b87fb1fae02043c58a4b0fda1efc79684b51e3204ac0e88f249edb0fe42e14f6b8a523b64523ca4717cd391618e8e45059e3db448689471ed53b6618e8be49d7f24dc590894a9c9325ac590897e9c8b25ec29480d11d7d000e566836d097e0b3c25e8e490ab20e4c7ee83171db2000c46b88d10ff6200c1778e4506793f7625e831d00060c7446e877b1d9d392625e8e489fb71a1c2018d4b17153f6625b84e49faf009c01482f29fab02743634fd3880a13aa7dfcbe719761602701c09f1c053bae2f9870a9c6b13ac43188391c452b3625f8acd072638d44dd8eeb0a9e154c4de82e71642267a173c31905cd3bae4df83930e6e23ac3bd8fa7133e0b3c1b288e3100a0cec19e88e5127624047af89bd1dd6141418a8b2101ee15944a88121024605940d44eeb859e0d941c9873711c6201419d88eb0ef623943fd886106d2095c7754f5f976e0b3c25884e51e723bb43e383d502f606e47144e35897e2b344e483351c6a153c2a989bf137a14e42808ac70a3a13640c680bf1ada036c0a14e35959a12fc4e483930e6e26fc475877b1f4e267c28382cf06ca0e4c4718805067a049c29c85210a3a136426b83db0922035c6528f9d10f92b3625f80051ebe2b344ff875907260c5c17389b31f7e0c5c1c982e713660d94494899712c60b3c39b88e511c623ac2fe87fb100a1dec73d8ee510c20bbc19e833b077e074405682ad1c6a387c5068fd1865e2e22781c3fb1c5f12c42724acd8eaa3c0c56688e511c623ac402877b1f4238ba7e7c0f70a0a048a65ac0f70a0a32d27e6c32f0e1538be3fd82cf13f6256c490839306ca0c5c1b483bf05de218419e833b1cf60ab405681d11c5e3caa566c2cf1f9a382c2ac839306ca0c5c15c8735077e19ec3368817102a1fec4028e7b05de218419e833b015a05340e88acc9f9b26bc1c9873716f6153c5908a089f933b9456f4f03863a3c0c7e08fc89f9712a43634fc9863a0e4c5bd87350cd219cc7e487fb06ca0b9c43089f313ee073c787c5f31e1d3f2640b8fa69f8f18947c1c71d0a313c0e78189fa9ebf3d7c7c18a189f8b0c747bc8e7b14e53e0e25f80050eaa3e0c475877b142a3e861c98e4f86ca393a7c1cfa107261cdc2a78f829f43001425f8fa11f8323ac3bd8fa69f430c743aa8393059e1cdc39a8b490ab2253c4c18a1506ca3e9c7be867b102e1e2c3fd87bf1ef20bbc064812a9ed30be43774f5f897a0e4c7af8fa10e6e2dec2a78a0d1f821cdc2ac8b490e6a265c4b182cf063a0d947d38f7d102e20543fd88051ef20bbc7b4833a9f1b0b6c45b4f5f872612fc7e284bd066a3e8429c873716f6153c7a685190a3a136426b8d6d01b6035c1ed832f1f1a050c45d818f031a3d7a7e2c539097a3e847be8737024e3f0e2a7851c9f7f153c2a98fbe9f833a444d94fbf964228327decd3b1ada14727c8cf910a3112fe00284bf0e1a1d5a7ddc6470b793ee63d080d49dd314a454544bf897e2f2c4e383171dd13ede2e18fb5917a18aa7d1c52b01a63142774c4bf1f462f2c4e38ee913f93ece20988b49f63162c2e84faf9bd20cf27d6c2dd0ddd3eae2548ecc9f5317c42cc86590b7d3e9e1c98fa586ca377a7d1c4bf179612f44e38fa1862e391a7cfc4a9191e05542c34f8d8a72140c26c80d701b6135c61c8e910ac203dc27d83d91f1a))) (q (q (ReplayFast.packedGroup 6 0x3afe1918f709d5f0dbc1b887851d4314b431d871086e314bc1b887149d3f0b6c7c34d8390ee1fe4746878486df0dbc680c63d0e252ec665d8710973f098c3894b7181d6139a3efc5f30b7d1e6619181a70789130e1fd8bb087fb16440f085d087af1474065cd6d09b9014e1c98b9e800b001400189cb01960c5c029419f9e021bba029c9cb07ae28dc1b680530ffa1ffc4008b6110722d5c46e881517ce36dc38985250a522804317870d133a24bc0cf89b50a0e130c26b80d701b60fd41fb88b300ea167c0ec8bbf0b7d067e29489f10a5a0db44e5899b12ce24b402483fd16263b3c462838f07220acc0cf43fd8a5228044f884c3018e30d2029c9cb07ae28dc0298a010a522f9c46b82cf06da272c76c89b507fa153c6808d33059e0bbc0668ee51336259c49684c70f8e0f3c7978f3c87fb24b44e58acb03a214a45f388d71a663b944cd8e7b12ce0db416782ef019a3c2446e877b1f7e330c0d083fd077e0e3c51d849f13e10ff61db8f2280a70ff44e583d7146e0db416789f1097a1c344cd8967125a1d642fe80530a0e2c4c4da85550aa236c40d387990a5a128c5f38cbb0b111e667e28f3514960e3c7be405395960db416782ef018e27c44e5899b12ce24b426184db17ce0f9c46b88dd14f61dec02982ad040a109421484810afa128c1e0839114963f1474f870a87fb1c343ac86b913960f5c51b836d059e0bbc4f884bd1cf6266c4b3892d0f32141c58989b51b6203240d38cc30a5a1e3479e889b096e0ff42728c7310be164c59486410e251e66063836d1396266c4b3892d09862f9c7df88db11ba128c24f8ce90ef63c942c1805314e606841568a4a8987149426c43d7863e3ba47ad87988197000c0028a390196360c2a789cb0eaa28cc15c831706ca266c4b3892d07ae1ff43fb87ff16c2341c5da8b0f102a23141e38ea1077e26d40cd81a502f215ec1c7895113e23f3c6158e09141e15447b087950f52130c5008f291a02318407583ed09d229cc20f87de8987153c19a84c30a0e14e428e80d701b6048c0c6814287af272c18b836510c207440e782cf05de031c73d8d830a9e1d54519899b12ce24b42618a011dca3b6406689b516e2205c40a88131a6629ec4028d011d5e0f5c516864f0b3616fc37f895101ee141409043d79a660b3c17780cd1dca21840e78e7b1d660f5c3e28f3d098e162c2c683e707da39342e04eaf925a266c4b38f09141e15542a8812b1d5e28b4327859b0b7e170c2f983e713e2340c5124eaf87ae0cf41c78a3a9a0312c45908a0e96e3272c15c899b12ce24b41e383bf00a605e42bd857d071e14144f88a0f0aa23d8451d8a730ec6215c1f683fd16e1130e2a789cb0572130c29c8e090a0213dc02984db07f6205c1f38a7b1a0227c2724c7810f1138ee29c84d69b07272c3aa8a3305720c5c1b28ebf1402360c3fe87f716c2341c5da8815118a0f1c75089b5033625444f884a90d8e19a47e78a0f096213941fd84051c7a28926c1c9cb062e0d9443081cf059e0bbc0638ebf14023b644da875514660ae471d8a2d0c9e166c2df86fd0dfe014c4a889f1103604942548ce91b0538ee4e583171dca0d9416782ef10c23b644da8e4903a2073c0668e7b05723c0c71d8873191e27c271dc99b12ce24b471d87c510ee16346998a251d5e131a781c9cb062e0d9443081d1059e0bbc06680c71db226d47728e7b1336259c496852707ae1e1479e88130b260f1c029881f0342141442f89f11e06283a724c0c713960ae418b83651336259c49684b10982306450784a70a0a160472480539396267446283c71d4226d40cd805302493afe4e5875514660ae418b83651d7e1fdc5b08bb5102a23141e38ea1136a066c283870b12a227c42f98123144a039407b8fd3141d3afe4e5875514660c5c1b282cf05de031c75f84c29c931dec43f4e45871e29d2261c2b909ba136428389b5118a205c53d8e44893b16040bc85888197000c51c89cb146e032c71688cb0ef6231c41c88c1100a2d845838a011eee22fc18f82cf000a12742a78e490cb20d946018ed905de073c4da8f311e963c2c32c81cf0e420d94500899d1336259c49782cf0962283c50d8a7f1e8216742cf88b301e213fc1fd84c29e83170c2df86d704f62f6411583db0682049c2914db98b3636e47a04f4b9402073c32c82cf1e1603340e883650a9e266c4b3892d059e12cc50d87670a3a049c19e838f07221e5424084c3898627c2798c57b0af213141e38205085227c2795c4a708b21afa783c1cf1e0d0f5e26083d70b2a1f1224ec003139628dc71688c919d223044028b61160e22fc500899b12ce24b4002875b0cb23cac29285830b020684167831f06ca0bbc0668f771e62300c0e88f09039e1272795ca01125a0b3c18f836505de03347bb899b1e62259c60181d11e12073c32c83350e56357c7a08a2d07ae160c2c081a1093b1274785cf0b0f89127660181d106ca3ddc798831f059e3064795849d067a0e3c5f54f418b36170c2df86cd1dab290c1fc4e3b87ae160425387851d561d7c3b5c5930f890f5e29384c10f121f142c987668197000c4e58a37063e28e40028e490dea230446388c911962d846838b570ef61dac2a78f41136a3a442a78365059e0c7c5b082ef018e300c0e881cf1d6e201432c84bd133a266c4b3892d125e382450785390a32) (ReplayFast.packedGroup 6 0x23044028b61062a23e447882d9120e35541b2839319f6243c39b8b491f9140660c48315203128f60c48315002600440078547116a1bd40098011001e28f44978669117e2bf467d9022947b062434e869b012a28f417b8748868b0d141c2502985ee1d1a80cc0130022003c2a386f7116906260098011001e151c45a8033005e062445c84dd0a4a40645fc88b6a0330044009800f031222e4019802f203135560098011001e151c45a8033005e1374292831b0dee23045948be71aa9409e0098011001e151c7afc6f3116906260098011001e3d7c0c44bc1832e06441ae41898022003c0098547116a0c6c16681891f0e22620c4c011001e004c812892f0a8e22d418d8069005e00b45e09027117640a408e9009031206a2814c4f101ea399c3a25027802600440078547116a01a4017802d0dee22fc4658bb50ef6409c08e80e51dda153c1828748a04f066c1e0838d20121d225e0c0130022003c2a388b5005e00b409080e51782244c37b8305117e1d245da854f1dd9409616c89070726004c008800f0a8e22d418d88f911e21bdc46088bf16c2201457e8ee50e6a1cdc5a48adea03323ec26e50179dda244a77ec1a70782205c5a88bf09ccf1a7434d8094947b004c008800f2051172e56d881a8a8f151c51e85cb11fe14145e086ff0a8e172c7e888fe8b97003c00880131cce22dc51e85472016243c0d380d106321d3c497875500421bb4019806d0062242c2548f6d0b8218bc77e86fd0d7e172c456501380d600b4018822504520a5c16345cb96ae33a408485cb0b0d28f651e90130a8e402c48780d1150623fa809c0130022003c300887d0bfa008415c8547062e17cc4408e67116e1bb4018806d20163db4327891f0cd61634317890b121e0b34035806920260b64483838506ca1ca417785250ffa133468388890d8610742e7501380260044007860110fa17f401082b90a8e17cc4408e67116e1bb4018806d20163db4327891f0cd618bc42b8d070d813d7e1b290229e870ddc15c86731af9399e2a3900b202d2f06017802d1e8528f63768bc0927324e41774547a04e244c2a3892f001e00440099019116e28f47af85250dda409448784b120620084819891b1216323c43b8bb709ca0fec8098e66a067004c008800f0042243c51e889f190f12c46435031947a1bb43aa90130e0d40be32486249ccf28f437680130022003c38385e70eaa19a47338020a05b2dcc64750279226151c497800f0022004c80c88b71ebe23ec37680330062409c815c71d0b85409e37690270e062f02813ca3d0dda1c14809c90f0962004c03680311eda404c48550259ebe003c00880132032355645b88fb8a7221922a3cf5f001e00440099019116e23ec3a7806900da40943a38499204e1aac04a8569032a151c6aa841720561c1c2f08310a0571bb417c87030bd5409e00780110026406445b88fb204e40a62b48864a04f244c009800f002222047af9019116e23ec3a790250e8e126451e82cd012a15c43538539123e243c2c684b118e6101444f5025801e00440099019116e23ec0cb902507520252812c0130022003c2b3886491f70b640098011001e23ec4324a3d80260044007854f0aa624bc432874f14ce1d2415388fb074e0d4c812809491f7299c3a78749054e23ec035806900da0eac04a8a3d204b124c29150199ebe1494489806900260044036800f0e1a15346aa85071216406444c471b86ee162465d871aa0470b6443750218ba603a474e501f8d3a40761d48746a037063c29150198dda00cc0098011001e00c42e085c30be618042fe86fd0c5e220443e8021080a01242548427107229ec43c88a7191e1afc2a785530cd21d144974f5f802600440078c391ebe22dc80bc90f0a522f9c46c8d070dda00cc01885c1202e17f449150178dda00cc009801100da003c0188f6d0b8218bc300890b18560ae443e50158c5e170a806c7c511a13d7e489900d125e154c61c890f059a23c401182d9120e0d941c98b7b05ce2394471880506763d7c19e5013802600440078efd0be6193c4408e55123d40462c68d1ea01f1244290500d80d601a43a7872905b20e12805c5011aa906260c48748a013062c0d4500783520472802c6530ca201d2801c4e91a3a174a800cb3f084d3ffe203840914992d7639387250b7e05b45ae4ff984ea3fe27fec1390a413fee25880d11616132a7fcc16107153fde1ad826b06c13fd635f8ff395ee1bd27f8c287036a08ca0d1c37b03460f1a7f7c6e705d93f9601e8fe49fdb238c7f5cb29149d3fa628084f69fcb29cc7f24fe78b4616944584fe589023f8e0c28a4a9fc307c419682248193032416982ee94e316345384df78dda37da7efc017003201027eec68d0bd13f5e25b87629fab13ec24a8b989fa7125c5cc4fcf87ee33c279fc09f01323cfa723c3e71c8d3f1605c80dc9f57031c5764f8f9efa0cea7c3c0d117e22a6c1774f85863203527bec1b104ae08d20d9c1b303a9336e0e78cda9eef03440854f6b900e239419d860b0e692dc625880cd16e12ef637a84b117793d965f38809901223727b1cb0f0fdd2f9618c8be49eb712c44dd4f5999162edc7844f4b81a22c727a0c09f1fa93cd633d87349667198c5994f318b36193c01880330b853cbe01e803909d13c8e2c6881e9e170d9473f4f09880a3c0e2e786e509c9)) (q (ReplayFast.packedGroup 6 0x1a401980311a9e17f41c5862f0c8e17045d08a4f123e162c44088d911a219f444a8afd19f6185439a876110dd0256011892700d600cc0188c2512461d4c2fe870717420cb46fa83a907560b1404a8e671ba22ada612c013001e004401189270d7201b42f98881184a21f445b9015006600c461c85c30b36247c74dc66b1b930ae41bb8d7c987301b401785ab0ddd01b6035803300da00c474d4c25865a1804809491b8e26241e59488148047008c48d8599005e1bba016c66d19f5008e01686f1006600c42e38023120e18bc30285c4920f004c008800f005a21f418f86f5118e341c4608b290046008415c89070d8219ac4588f310e2622da483c0130022003c016887d0046008415c831f06ee1bd445b88c71e62341c61c402380260044007802d10fa0c7c01980310046170c3178659116e23e637a88f19fd62302011c0130022003c016887d063e1bec465877b118220145b08b290b36247c2c585c711f223c40118c25122640644978dc9071a0e8c1d483ab120e02541b28c03059e0cf4239833b169e0efc0e8881f016e05cc13f84b71499406645f8afd118e2224460859b123e162c0098011001e00b443e88f911e2008c33e87350e6630f4613839709c212042038e9d05a6207a6e4c0130022003c6fa87511b920ddc45b4df5805e00443a387491cce1a740ca81fb062537260098011001e1d4445b90190e2930964608b2900260044007887d063e3094334867d125e37243a3874d0ea2158c45b8df50c1e2f9a6e4c8051652004c008800f071a0e8c1d483ab120e02541b282cf0ad60cec54f860b149e22da612c8c71112004c008800f10fa1bc401785d103be30946aac30b062603dc1994c2591961dec45f8afd11822d841c68735125e0e8c4838365184a300a61cc91f0cd61b02016c31b0026003c0088c3911021bdc46088c7117e1e4c444802d06c60ddc1b9837506ca22dc798891f0b1a3554010866b1b9217426aac6591aa93726009800f0022220448f858d10de2bf447c80230b9e415c82a800b036a3b5c30b878508fa372282ac1fd20aa1f440f35057805e01ac008827d051a093439a8a59125d415647c80230fce29cc7f88ed6805b1bdc465877b118e22244608b610026003c0088c39110207f44788033004600c4016862f0b8635542c5859b0042247c48586350cd6173c2e883ff036e3de40f387d10f961d8c0ea82d305d93de61468f78836f06dc0d782ec9ef30a041df402d8dee231c4448d0711821e4c5b08013001e004461c888103fa23e40168023006241540108dc5116e3cc448f866b0b1a3fd436086130c2a174415582b1056e06d40ef81e704421f4c225832b0fd21e2444c8f791fe130e6019803118713dee2cd8f7aa0ab004c008800f1aaa19646e288b6a0a710142555015802600440078631202a166c4584e7986e639e2828c3a506b109761b982ed04ba0efa827c375034a2d3a826c68f0eb9412e12383609c93392402550498902173a823c247074a0d82822c377077d3cee0e98f3a9dc70dd47714b4f8dee2d3c1e050438cda1cd2820c5fb0e1540c61bb80d10a5240ae52382eea04f15447a84b0b81a22c2c5fa5025898a1082811c5250e29405e34187908ec308ac3b05007853a0932680c37d1a013f2663884e89d371714333859b0b81355601980310bfe171261cc5f517410f361e6842e91ff155479945478f8a29720c4c51910c900be0098011001e062401086ed006600c481388c71a0e00bc2e1862f185a242a017c2d9120e00bc4978d55204a243a017c0130022003c2a388b5204e0b6448383650cd200bc29288cb0ef63f243768033006230e447f8e9b20561d1a74dc2f7200d30e66ef8c79071a306e2a7874c805f40c474d88ff1872243c81388bf176a41044979023202e00bc334902711822d84007801300220b644838c39121e3b94465877b118e341c7e48189004223c4035806900460e14395862f0d7e1b0415882b71c060da61c88368805f409c4608b6105b2241c61c890f1dca3a6c47f8fc900d601a41c28c1b204e232c3bd88c71a0e23045b0800f0026004416c8907031200842a388b511e2008c017832b10fa0ae47858eb70d920e3c1c88e02805f01a4017802d200e0474804874ca02f039407b9016a00f01a4017802d200d408e820892f204e23045b082d9120e30e44878ee51d3623fc7e4806b00d200bc016854f070a1cac31790230cd21d3417b900787560c1480350238022003c00982d9120e0d9481388cb0ef6231c683818900421afc360857d05620adc81183c0a08330e448782d9204a241a74dcc39121e409c4608b61002600440078547116a0b6448382cd0642034474d4f8786423e1a81fc3c502a60efa229c45108a6318281ec8c919d2231c68386c7076e162281dc6790aae1cca81cc34b04953f260098011001e3f2281bc36d1b8940d641f87129d2f3a5c1f75023871a004c008800f031200842a388b511e2008c2a781850e9a380c3348ff4a02b00cc01890148313003c0088013204635544878189125e40961b29024a0670e4c8115031802600440078547063622d2814c2470c4d40660098011001e14942948c39117106260c4800f0022004c3a88fc9916e151c45a8033005e0c6c77488b909ba14945454a3d8a7213720c4c189147a3f24814892e9f93062480c88bf15fa) (ReplayFast.packedGroup 6 0x3174334898d0c4e425c75884d8a12f25c4063909712da0ca4024810aa12f1cbc06b8005109e09244ba4c4b862a048c625896ca12b154c37988c7117e22244bc8cef976a2bf449880a7014a025c47b840517da13ac78186e5097212dc33486730cfa1a1c39b85d3132226340c086471d3a33bc36e50938a3a3542848c5191aa1423e3ea81e6a11b19441f98625092e0f92845c60321130cb43834095861e025418650879d760cea842c2490c553cd61418f34a0432b245da8f0309ca13ac34386e5096e12e48104f0395922ed478150838b3e170a840c50109ad41fe237816d00e941f61c08726a0f71ca439283830cbd41e62fc907783de17a20a9ce8d0b02160c24f815314e92fa65f487150af62d3a83ac7351692008c1428a4aa0e723f44b5878ca0e3018444e8640a01f403c28e506f81a60ba45d18c50a0db25b400b8019002a2262835c4a70a4e415a834ca091c9e2742833c74912b20c4a46fc7290e8e019403188dea0cb14846a8506387820f1c141905d856e29d27ecc3cb1fb13f7e3958363078d003e0078fde9667003c5995005801e40126dfc00f1b7d2d760078b5c9ad7003c6b54f1d801e3c7277cc00f1df13b6e0078eda9dff003c77f4bdb801e2f6a6fec00f1bf935de0078d768117003c0454965801e25926fdc00f1bf523be00788ee8113003c0444041801e010249ac00f12690236007808c8087003c0214df1801e37c2022c00f008924ce00789328a83003c2a04b8f801e2e3a6e0c00f1b812f8e0078be28cbf003c32f4a7f801e29fa559c00f156511b6007846c9503003c5404075801e01d253cc00f14f1295e0078a5694fb003c53e4df38ac635423b9c5210ee6148a605c16d02c60d7247dca5f1bc91dde0b480dc8313003c47d8777011a193c3318447181637cc0c44c0b801e23ec82e88b5113e40cc45d87770c9e22c432c8021109e2ccc33286ed00860114045803f0952418c26e83e70b6e17ac4408aa98b1a10146058aa8a0c71bb426981690e521c0437e82c7044e3a2282ed06320ba37ce007808d0eee193c3318447109e2ccc47d8df109b2057c2908df2a0bb003c44f88fb0eee1964010864f116218bc3768043008a1bcc4638d0720ba13742db85eb110219ac616505d801e1ddc32c80210de6232467486f1109e2ccc06d905d0a19418e00788fb0eee198c046864f088e0622819c00f20651dde47d877710c940e622f8444955709ac81c4777801e02243958aab0e4a1ddc3768041008a418c3a78af50e7a1d0445a89330de623045b0906509b2003c16688b50de623045b0836306360bb40e789350a1a1bb419586050b7d41961b182cd018e0c6c1775063801e0224046875b0aee40ce2808df08eef003c0448041008a023447d87250e5631043aa8363116622d48198865155615dc3bb88991dfb0c9c77e4aab8a3a2aac830c1610285417e128827aa0bb003c020804509fe1ddc2a78899188e227a82dc2690495416600790589fc711e47f150598cd219cc4998880a0af154c2c0505589d212042735019801e010c02082cd059e187c4374a47948e2b2a80ac69f0e8d404e3a88746a017063408050038bf22df27f0c0ff1e63159427c4ead83be0394189480d901a0e72751c41909fd24be024892e9ccf03fc1894df58ab62e2a6e8c67d0e6930e634e8c25873e1d325e2c0e5178904260d38108925f0ffc212485590aa3182491c5291245249e0d08a74924740c43748bf2923f0e3418649138ea21d22487ccbf0a391d862948c6080db17ec7f04069896213a2019c51900631264312402f8d4a159c3a6402382ee05e439b401385320b1a008c74d0d9a1d22007c0330062008c4938069001e248c32c8d4e801f004c00780110046249c036888100d23cc448f803300621ae433587610b8a18bc4879013005d243e01880330ec2171431780691e62247c009800f0022008c493806d110219ac196802f90fa0ae401786c092171dec42d47618022008c493806d0c02242c009800f10fa01a4798891f110219ac25482b90d8e00be008800f0026008c493831700da00bc1c680691e62247c440866b114622bc57e877b1e1621bc1d18735125d025615181fa80db00cc0188eac805f1ae40348f31123e008c4938033002600440078031110219ac03685c50c5e00bc04a832d202502560ef8013001e0044440866b10fa07ec15c82a50d82229c6458c2714c624ba017c011001e004c017830b06260c54197832d01ca226443e82b90d82229c3d880130022003c7518049113d01b60348f31123e004c0078011110219ac2c68023124e00bc300887d12160ae418b806d03f60c2c189832f1132012404a80ff12261014254900115510256009800f002222640728095020101b6008800f00260c5c15c890b0cd600bc047806d06160c4c19780e5113204040248095a016243c068810b0f66341c7e5406d811e00440078013062e0ae42c681df054a0254036832f1132012410687d91592309c3a3892e80db00bc036830c812b19ac3a7892f0952309c44186c680db0394007806d122604042028e2b200612c4487406d8022003c00983171506402c44c890f009203440d3820d00d72c745ab87e080d3004400780130046249c45b8095125e01a4010806d202a18042f9887d1e862202034c095125e003c0088013116e008c493802f00d6))))) (q (q (q (ReplayFast.packedGroup 6 0x42d61ca86890e692ece0248323176542ce47288e31a662ca46a184c6974b0f9c5d250b180c221c269bc51d0a32110c37780c31a6e42be16f884ea15b11e424286bea157110c28c50a98cf6292a852c24b0c5928fe2fa8a3ea1430ae41e34c5b95fa316a84ec01d01b93abe21585189be733ec6654d4192ea0b64654c0f10ddd30be1de8c2a97fb0f8420c4bef8d7a0f0a55ac25f077d08661898219061903c603380870b3616742238085010603c4292909101e2149484e88e50b3626342cc8989195226545f78981156a16ac5fe8c2e956b16645f78981195226544c4859b131a2ad44cc90a5185f42844c84bef8a9e427447285990b362ad44cc80850106021c61790a517dd30be2a780f10a4a427447280850106021c2d58bfd17df26446a08df3133903c684e88e5156a26642cc859b1d5e42944c890a903962fbc4ce8981010a020c0438df3213a2ad44cc85990b363abc85289912152260443b859f0b3a213c04380f112da069c617858897df019c043859b0b3a111c4c68bef18b942a62cc8ab51332166c75790a5132232a44ca8989131a428637988c711124282852c0a7014a021404386590dba1b8c3a886b69d5f42744728ca9132a16644c4859b131a2ad44cc858b014e02942d586f3118e2224757899112f22ff40e584050b9e30f4334899d0ea21b7a5fec067010e166c2ce8447156a2664620899d17de2ff2850cde512f13abe2c58599131232a44ca909d0de6231c444859b131a19ac2e783fb10ee167c2ce884f12f210144c080fd09fe36762a78c8e956b32a44ca86f311822ca455a4d1982820d7a55accbf156a0214041808700ce166c2ce844721212ffe167836d05dd03c60788ea2978f03f427f4ab5956a26742a78bc7117e2bf45fec7330b32166c68c4bc799521bcc4ca4ab58e1a2ad42cc898917fa2f1c4bc4bfd80ca019c2cd8666978f2f1c55a80a7014a16ac3708669195226542a786f3118e22fc4448bb51e122ffa5e3cab50c5e32a44ca808500ca1d0437988c116521c4c1b183671b3a25d255acab519522fe44ca4ab592f23abc5fe852912fa135c26e8ca9132a260437988c711121bb42c5850d0232035c0888ab5131210145e3509d99522f244ca4eaf810a020c0438df307ba021c2cd859f0b5a3294427909d132202a42cd898d0b3226244c0854f0106021c2b88eaf2141427605380a50dba1cf43714eaf995226542c58931012e23dc33586310de6230445f8b290f263c0c7578615080e08c43af4ca9995225e26c3c52919bf18c466f4ca980ce021c2cd859d088e041c04280831952352e2a79090995342744ce8d4b132212a42cc89890b3626343358d87020e42944cc874f0e4a18bc35f88a7115a322c6748de50b0e26040d38ca8a14b12a46ad88a7115a322c6748de50b022604294850112f942766a58991095216644c4859b131a19ac03380870b3a111c6c381070b1624c404b88f717de1ccc7ed88e511ce23a46458d0719d2379461384a50d7e1b1c2c08587130218d414081550a0a29cc4b6819d1495352e2cc859b0bfa42943178cff1332361c6a589810a0214144be896d0a521c4446b88d11a662bf484e899d0ea61c1c18a8922a13b019c043859b0b3a111c4c685991312041c33e909c9a9716642cd85fd131a26242c580a7014a101485486e10ea6267433e8d4b186d42a62cc8989080a166c2fe90a50c5e33fc4cc858b0cd2429e52788d71916173a852c0a7014a021404386dd0dc61d4c35b50a39112239c61b4e538962394a84ecbef0e65361e0838d8712fa135c1ee84d9010a020c04380670b36167c223884f0176419284bc907078135066a087329b0f166c4c685991312167484b80a7014a0214043909d13221d543a985fd1332267435b86dd0cfa18bc29487110832234457e8c370e66361c4c050a192ea427e0a08520a13b166c4c6909d133216644c4909512f1427684b909d0e161d3c4ce832d12e225e425485991312166c4c6866b0b3e167442780a90b1624c404b88f705721b1c45388a319162bf461e85d118ba0ffc20185591d3942762cc89890b36263433581070b5618044bc8971213a26643958363057212a436388a7115e322c3bd8de5118a300284ec60112e216644c4859b131a426e33590998c62372284bc1070e0a16642cd85fd0b5616b44c4898d13221c944bc84d7133225f484acd5b0a5222945948ce69d6333a46474c6791b2293a625c0a5014207c41958226930b2bf45a248c3a12a26242cc88c292070d3c39548c3a12a262446180e518961bdc45f8afd176a26142a987330cd2319c481897c98cf3cdc26f808718a7105c2f34985930a26644bc90951312230c0728c4b0dee22fc57e88c11652029c05285250e2218bc2a987330cd21b7484b8990930b42544c488c301ca312c37b88bf15fa26143278659131a30ec4c84985a12a262446180e518961bdc4608b61160e16f42df83e7039e319c4be8985018e13546294c67814602842588c670995261656689849897028c0508c4a9a870f9c6a148c39d6242544c4855314c213ac1fd86f3118619a42cc85e69d6325e484a89890be22644758909912fa425c26b50998de622fc5da85969d633ac42a98a6109cd425e292855319293ac62a9909513121bcc4648ce916ae22fc57e84b112fa0fd42db85f1132217d42cc89791186) (q (ReplayFast.packedGroup 6 0xd143a34c5f8b1a264433580850106021c4ce86bf114a228c3c98afd0c2631742158d4a9897085462f80f1190a170261ac0490646083a461c21509be30d44c480f10b82230c6258c5f1d11312e0788087003e06f420b85ea918703c410a85bd1a6e26442548c351312137c461806500ce03c42de8d371952199c60385c10dde07046258e88918734dc4c8899500ca019c65486670c5e137c07880850106021c4be850909621bcc46188c7117e26746838bb50d7e19a42f383fb082e13941ef854f0e8a3e0c6a84c35842a03c42de862f1a6e32a44c8898d11bf12a43358cd11bc9085610a8995186a26042fe89910c0225c42f989891cc6267408380f1010a019404380671906170c65486670d621d3c46f4c838c02320a731c4050952154c3398e399e0639da10acc35042a17d42f889911c7225c425480f100ca021c0ee8e2d003e06f446384171a0e17bc3348e709c7308542fa89710be2264407885c30c5e305e6d68e38842b30d44c080f11312305c4c8821514ba2b246f2898d0b8632a6317864f1cc5085618d8c351302262460b86f10c0a1bcc4608b61043a08540e78ca9133a33bc601897499df0b641d1830a9953154c37d88c7117e22246774c35986a264460bcd370bfe03c460b4c83990632a2854c01b01b934de31786591cc530d626f81cb1a6e265430085f3210226244be90a9114e137c4b890e30952300461a80490f662cdc41c842705721b1c2e6820ca15334dc4ca860109be072c84087b112fa137c61ac9711802034461a4d37979234da731c0a1133134de731862f09be072c69b90a78e5603c4032806321d934de2548e6310ee137c0e589990c62263469b8c8f0b0e14a40d3897d1d2a25b269bc4df039603c40428083010e153c69b8d509db3239481d88771262025c47b87f90b0e1ccc53980232151398e45384a901421afc36489990cd2137c0e580f100ca018c15c89710bea2624335898d0c9e189c6d78a8f070930668598c368143028465449398a620fa479e40a1a14e02844ca81a3863640da051c36d1271028616e80a112e2068c4be852901e2320c87f896d01a2306487c85c107ce398c050897121fe25b40d1897d059a028c76c50f98bfa264487d897898330c7406882cd0a5224c404b88f71a661fec5f984cd21f236c460c83ed12f143fe0d1897d0a5232cc46b8d330ff6068c050897112fa040c2948931012e23dc47682d918020f244ba84b118a225e41b68f2901a614c418b8f3c8143068c03180e1014143e616680d105e6028e1b690a68143180416681a312fa0ddc52788d70ff6028418a8331206225b2050c2cd014a028c0508229044e073c17980d112da0c1c08e50a785b225d20d1d0ef132a041c0d18d3d09b9068e87789950346429c86fc6011945429e03190df01b9424e2ab8b8a989717d462584d69c8f021404180870a9e154c0e590929897312c2864ca38a0e31a6198870a834725c40d1899501e21bbc16c8975171b0c7c81b426185b22ea20d1c97104c214044c08c6913122e341fd85f301e2179c334897921f225b40d191011339068e65189910646068a5c6c97104c231a44c48501130225e487c896d0092391c4c88b8d194626344ce90a7084a0f9c651899d130243e44b690ff0cd244067f68c36a1ff0c8c0d380f10be617040e789790092041c2f481df041613743f080c716ae043a853c5531262025c47b883510662ca457e8bb5186e2dec275829103021e1a723c97104c231a44c485f30a0225e487c896d009203c404384a9084e29ec45386bf0cd238f420b801f07ea3a22634c501130225e487c896d009210146348991095220dc87d4c698a0226042fe8979080a43e44b68107014e0294634899d0ea61b843348cd7214d31a619181a7080a0124498809711ee154c723426192e20984775898918d2264487ec5fd0e1531a64bc90f912da012408384a921f629ec766842707ce31a48408980a1f712a4453883a834712a4024809711ee068a130c97121f243ea0d1c1a7057220ec45388ad115e1f7453d8ce90ef608341078ecd084e16242c383c7078a068c146826108ae3f9287dc96d034e0c544bc89710092041c52788d70f62043c06384d8a1f3141c87c89910bfa3f3287cc979095220ec7f588a4a1ef38ac4b650f5959e26626bacd75009543ce3d180d4a1e3092431350ef86ee40d2876cc0d070943ae0f5830aa1d329ac17650e787820f1c14182ba8fe70f041e38a7305061fcc15d4ca38ea6328a872d0d30a39304e60981e69a0b322c68250e3863a3002870cccd0e69437e0788fac9c8f40843d68833021e391c21250dd872e2dea829c931012e1e543b887a91096414c05a50d7810a020c043854f1aa2435c28e50db84be09941e350d988b611542c44f518aae3d4286bc44321a5248e18c8922a1ab03c46f950d38106018c869801b0492050a869c08500ca213c0a0824aa1a30f7c20c50cf8c921c92866c38d16a934f607883f51a79432e12590c98d6a189a863c7370302139a299c37b0a661c52298c53107da131a82ec2b120b9431631e82b70d8133261c68cc89c270c347098310967b0e8c59e50c389622dfa860c0e5023d328e05380a50d2a328a85fc5f30e0d42f68108832a177070c1b050b981a2043a85bc3790c7a3712664c3bf07463322793c4851e4d2d1e5da8afd168d) (ReplayFast.packedGroup 6 0xea460d4c318ad61a943a24c1b8d4e1d1a60ac2a70d61301e03180170032005445b4c018ef6377a5b8c299044d2db60c98ab895570a9404b4a599302269a04bc063012d2676031856d1c0a005c00a804300820c4a415c6e5105525060fe80028863169c21846af85ba2502356c06302be01d22a4c6ad01261aba2a2c54500e215224ccc0d116e1265601e8ffe9323191c6dc40038e5e000a4c6c03b1d3910c6218908c931324647524981863240c24bec3171cf125e632d8fce92eb12646fc49718b1a30f24b6c69920f124c604f8fe291ef16946ff48ed8b524212429c69f1e3d213e16c8a58897f096c25f48498b3a38ca1abc29d1b350d1624790d0842b072455541bf837e416a100c5a11fcd072e0318017002a006444040f1817e402a053c063002a006400b8932814b271c0f88a208143018c5b64097802e3b6a043c52917ed02164ff8a390b2e2832041c1dd0b85018e031897880cf1edc42d4065871a1cd2031c067132a01944cc80631a6e33f43a9899d014a029c2fe86dd0cd203c4041831506321c2c4b68c010a0e30dc4be8529096242ca041c08300ca26641bb8067132a018c69b80f10bfa16fc0e788e50ff643a2041c067132a018c69b8cfd0ea6267405280a70bfa1b7433490d480cf018c0528d37014e019c36e85ff12e20c94032899901e2085437788ed07ea3ba44be406780ce025c10a86f3118e22240e58063010a020c04386690d2a335c34789890ba23294050873d21210286032899900ce260437988c1012e232c3bd8b6100c634dc07880a7014a1b8c2ff8971064a3034618897519920ddc0ff8860812f019437988bf15fa1bc40318d3701e2029c052899d0eae1b7c3348df280cf019437880631a6e029c0528067133a1d5c36f8669179630da033c0631a6e029c05286f3118e22fc4448bb504021b742f88989080a025c03383450ba5025e03289990de6231c44488bf176a232c3bd8063014a34dc05382010dba17fc4b885f113120c9441c821507ce10142108097084a012424f80a108aa1ae414782031992306c6b49053034206041e2434580c6029469b80a70dba17c44c4821501e2021404180870dca16345f6898d0a9e290c31390e51aa1025e24f80651332028422a840500c61ae449880971b763c242e785d5030615f42c681e321b619044208a4a8403313403140678a4a214c032c0631a6e08541f38cff132a01944ce8c410a4a072c60390c312f90196031872f01e201942ff8005199501960318cff132a1bcc4608b611a6e03c42df81cf18063502031c21506ae0fd41008c5f01e201940318067180e1cac392875b068a17cc2df86ef03820e14170884e868b2644100899d131219cc04382151732317c0338357180e1c943ad872b07ea12a41f38773130214041a28d3a8ee7154c20284211e0620ca1a2c0f100ca018c27d86ef017242bc1c2410785be1bba033c991040208541ab83f5133a317c0438067068a11146448106868b26444cc8e77131a028431e863b04021d6410a835707ea267462f84a901e2041c33486730c4e26248698e47068a26543798b511db10d1604385f31c7a3a9c20b4107840226741ab8991133239dc4c6875918be12a43b98995020e1ccc4748ce90b0e069c87b4107820e26742a98345109226023b9c991014218f431d8201133a12a410a83e7012e23dc3798ad1118e2d441ca903d10723b642978fe508410d5e10a806707f20f6c00e820118be264407880850106021c6a88357131a39dc4cc8c150dde020c0318c570ee530563958727020e1d6a1abc083010a021c10a8c5f00ce0fe41ed8d51003e03c4032862b04961bbc1ab87728403317c10a80f1010a020c032808700ce08044c68c15132a041c69e83f9003e0f6c377862b04960d5c8324c159a7a317c100898d182a0854078808500ce0fe400f83db0c562aac3774c159322317c100898d182a2624254821507ce34f44be86f31182231c5948839084210140e5872b21e932662028d3f0de5305610a80f1010a019434f8a430c4e398c54242019322317c73b8999182a08044ca4c0f8342303a60ac107182908064c88e771332317c10090a698bf2644254821507ce03c43178ca90b6e263462f89951f0634ac3798c99118e352c41c86690cd610846cc89889a5708541fa80871302105c25480f111f61bcc4c488c70bce341c6954f83932a32a44c682150b6e18bc10a806707f20f6425486f3118e341c35f86690cd625544c44c5f9952263403280670cce18bc4c884a9042a021404381071f061d3c3598c5f1a7b34f410a4f83820e01940338ca90cce1ca410a80871952329407880850106019403183850dde0d348324c5f87f20f6462f4e778c620282731c1c9109e0b841254c5f9c7a317c4c44cfd814e029467e4dad8e2a160c13281538046054a100c1cb180e25f42588525040208526a5c62f1a6e2644668c4a91fe9321617682f505a60352641cca50a31312e31b8a74868b03c404280870d6a189c86b8624842b312c4c480f1042a16f469b8991068a2654254862f0b821bcc4638d070d7e19a42f481bd16fa3a22625c0f1042a16f469b8991068a26542548ca9131a18bc33588c39b5a1afa1a2c0f1042a16f469b8991095201940338ca90cce263431788c3010a021c62589890d62072c078806500c6317c3a786ef0e52))) (q (q (ReplayFast.packedGroup 6 0x59407051a58b1a17428d1c9d51f4a26aa8d0c9d905ce26ba8cfc9fb096228228cec9f90b1a27da8cdc9fb167226ba8ccc9d10962273a28dc01f0036146c0a1807107f13d4e7a98a28a32f28dc51c9181140146563798a20a32728dc51c831b06ee2d3a8c8ca23144227dc1d78a04a31f28e42a98a0ca31b154c502518b9466154c5045189859209ea8c3cfe31bc946166f789aca307287c20289ea9b0f28bc5148d8713f946062948b7ea2ff167c606517d8aa6282a8bdc75b0e4945e62d28106a2ef0d2439551758a522f428b9c38300e9416623283f884034164339866d040222028b8c53b1a7545be0928de312a145b61708360a2d7166427d84f9092a2ff28b4c1e322cf1a042e8512f802e44ba3e1c58d0f8545968078ca50a413eae7d584dca2c7403c2908ca509b9458636f86d9052a099c2ff82c4a2bf223c3d6515d8b3217d40eb8ac2974b341c41c86bf174a1082724c1a5034e39228adc80f073945662cc85eea2af16642fa85e89cff0c9473f515581de0cca785c2dd1c0b0b6c0c44de783220b641b08dc304d609325a6c9071c9d26764d98de7146117962f2856d0ad62d343a0873d16b2267437680a696b315b42b58e0503f22d6437682db226e17ba5acc1f906262d6427a88f69c0b0b7400a81f91d392d362f2856b0ada2d3407e82dd1bab00541d490ae969b17942b5856d169a1d1c1d48599014d2d362f285630ada1aac7028dd510c917962f28f0b0e8a1a545a645e580362f1c2f283a90756449a2f2cbc705ba1d342f28e9c9e173c2c3a691331ade44dc27f511180860c4a785c3a907561cfc6ea91271e1602342d19111061217ba785c00f22452d365bc874922920c6c1c683a307520eac8058dd5002a21f40108b4d1e15454e16d8088a2a30d8414e8312a29f1a74809514d86da36aa8a5c1ed062545261d483ab0031451e26d894501b945160f683108223137408884d6a2870cac89e4e67978e15b473351118032103c888514185ce26aa89fc3ab01f20c4a89ec3ab227703cc18851398886189289bc413008944ce07f91129ccf2f1c2b5801496b3399c1898e9d22262d6489980409ccf0eac73351358656254408f4a3f8b3228fa899c4130bdd44c614c86dea25f005400c88b2a25b1f343c4512b8ada03fc2f284fea253110c8294d7d857235f2893c413082a00540224dd583ee169400b86a91ba9449600c8015002e22ea891d0e9014e176c27f512183f23be427f511f8eba1d2288ec5251e09446e34e869b001d4466113822504de0b1a5acc5a50b460102085c32900921bec5ac810aa22f1edc46e51158a1a1362889c6a90d56332a888ce0509fd2dd634982c10db916165ba8584a02f148428c81910aed3f2634290169cab19f472a4ced89623f2437943b99ab21d1c34d8cca876707c418743af8aa614a48888715075e1bdc45f88c915fa33a41d98b7a875f154c1d783b919da2dea888c5290aa6235c46888db16a22bf467486f716f60ed42c1510f8dae1b4413d4f7f8a3a146409c843b00e905561bb881711ae239482283c1149e2f9c12f907502aa3dfa5b2cb6505d936f61c08dbca21b30ac6bc893ca2170ea473151098cfa327c613510785721e62882c5e91c7e17aa122c245002d440e2b8874ca2031aac3a350ff8b1a151a87dc72b21f30e0c1c08074a1ef1ca43928383166543d63a8907a956b099455a50ed8dea2bfe57f8cfaa0ff1a44349801480c7018c83f507b80c641ea007c063001d2cce0318b32a00b018c8024dbf80c636fa5aec06316b935ae0318d6a9e3b018c78e4ebd80c63af277cc0631df13bfe0318efe97b7018c5ed4dfd80c637f26bbc0631aed005e0318016802b018c00a401980c60062702c0631c0915060318540971f018c5c74d6580c635926e0c0631b8131fe0318c7e97c7018c5f1465f80c6197a53fc06314fd2b060318ac09567018c559446d80c611b2028c06300a12ae60318ab880eb018c03a4a7980c629e252bc06314ad29f60318a7ca1d3018c04b80150032005c02285eca1cb0ac414586c4a1c7018c29d853700e9151e167854682531e240948794a1af0cac73e50d586320322869c59d0b3e22d23e0c06300321f0268bc0630ace15a468b50d18ec629cc168897ca15f1d1c5558312a14f018c2a08666a123241c49e508d80c601d453f84370a313d3e03180191e9d2db6031830f0bd62db42f45085892641e62918af50a3241960b18cd69b87065c6e14e9987e23a642c3505b8806127c21350538c561894150824aa0631a941d5900b80c6005c00a801910dd3ffe3128fff0c5137ee031868f1bf618a43a38fff8b523f9e14f824a9fc722244738fcf8ce630da7c1c55319f13c8668e84ea9db7123c1ef84449db3007c21f824c9d4b17ec2f44e9d81fa0c4a73cc1d71c0139de00e81009cc71aac3a64cd7831a335a723c197031e1472719c58d0c2537fe34d87449bf30afc36f40fb81f602226f9c193018936e62438f209b3733ec6cccbc31279352e0fc85e89a8309d41ac4d3f927a34f65e18e0a9a6f11842234d2b896240343884cff8a4614640b1814299fb01bc2a64cd7817e050a665c063002a003a664c9f71953248c4d54c8991ae29ec2104c7b8aaa26323e1c7c3195d317e0d38c7b17e5315e0f6830a8213034418c8108989b05a41c54c3d865a0d840e181fa9837) (ReplayFast.packedGroup 6 0x339a920c539099e14941c69241247a48b448b91c3241948b6916923ca48317d429c838d23bd4826910817b246e17fc2f885fd241148fe00289d713aa276c4db89df160719f418f8b02a41314e44a884cf09aa14ec1c683e7247e13dc904921f0352047a91fc41901221224913522182f616b4910523d945228d44f68a21145e483c91dcd791ab548e651589ef141a288c6f28a30a46f2f640bd5235a35648ce0029231939e46645bf522f939e000c500522d97f247e2910c3a92442375e91186ee847f08fc00b85a91bad48ae7ce8193031e022416e80c49013202419d5229818a0222913c3ad0eae44c61539130a44b00741ed82fea4470b6c16e808ca443487c652801505fd487e048818f194a148a90ec57701260eb27cfc6ef1bb30c1427d4c978de627f46308a0a85ff0bfc291435393fe28348618a3486a3159c8a442ff82c6063c0a1417b871a3e6417f817b0b5a46dc64b83f51c8e37641a99217011a0d0c2fe85f30d6a0d426ecc3530e860d4631383510ddd0d4e28e83531751325e90e819702f60bfc2d691b71f3e3e641c691fb1bb2126400c8c97068548768fd85189f3f0e8c0bd4dd98c520d54290417b85fe3e641f385ad236e487c1fa8e471bb2487490f83f51f32391c17f85ad236e0f9c6ec8975002a22dc0bd83ac8687005490c417ba43e391c17f85ad236e3e641f383f51bb225d48058015113e011401a884d102202842a7838d0e821d0c2b188530c4e22ec3778465039608ac1258405059a094c13386df004212a42108835106620e44028bb51e0621e41a184eb0cea19dc7468f9f02f629d26ecd1b70a3a3764093814310de052403781611fce1cac31388b724420eb264bc5fd192d48863348dd9113e01040218045006a2134408851908820e3457a88530d1e22ec0e580210dde101416684a9084220d44198a7b100a2b2478188a706860cf42ea85510aaa1afc14382590f2218ec3c2521f85fe16b48db8f99243e065c4ba80192435487690e8724a30300543e080191172158c8c088baa43f0bfc2d68f992156486a6eccdd90029486e8fd921b07f148763a083aca43701cc82952199166153c90c42ffa42a0bfa90cc737179622d290bc0150922427a90ac5ad1819484e45988b9117622c444f92011101484654691db0a3146062589180a41f276c5148a35229a28ba906ca2d13e228cc51288fb141d477e8d5920d000a1bcc4eb89dd13b219b48ef520d93be2e3651c89cb23da2e32904d1ef0de6230446388bf16a22ca4402883911122bf490491f11ba2482c51151f193d2270c50e8a0723e226b2905cdd113aa0b3c1b68f6b127948264ef8a2d147227c45128a0f059e0db4389858d080a173c305833aa40f1c5429489f91b5627ea902ca2d147228044f88a33212a2892901c8c1117e2ca457e8737236b277c8da8a38a3eb27f451491f5146945d68ba8a38a40312c472a5175945a280451b9175146547fe35980a6a3fb000c4ee51fb88be0f6c1fc51f99472288c51a8a3113660c8458251d789f2475c27b51f793aa19cc4ec51f399962e6427f51df918222fc5948afd0e6a277c8daca2d229a28ca17fd1b50b5a477c1d68093194a0bfc395852102c23eb40a151d593b60b3c19e42ffa36a477c1d68f990b5a0bfc1fa8fad01150bfe8ef82ff0bfa47062f9860123c9384600189d089db28248c184ec994328b44f88a33141e289420284b10b1a19ac68f42ffa3aa153c8da91df075a0a8c15380930b5a0e3417f91d30bde47a45e68e1085ff477c8ea854f1f3246d41d68299054e024c23287570dbe0bfc5158a39146a328451842ff8a9e46d41d68093194a0a6415182a70b7616b41c682ff23e603dc18782cd05ba1484045812707b217bc8e089fd145247d64f68a21212a28ba8f9c051044200144ed831b23e90bfe1c6831505fe47cc19591ab23eb478c00286f5120a24fc4b98b5102a947ce199850f0bea2e6427d51f1880a3e528ead1b523be47541d651ef946e28a44f68a0b144237442028c8d12e13d267a488fca3db28b43188a32a3bf46d42d68f99071a477c1fa9165024e46c48ee87410ace3af437782cd0186050c04588b7007e0104437815d06ce0bdc19e811d100a41b440a8ddea3bf16ec2d691df0ace32943778521018637ac03891491ed947ae18d8ee8a36b024465291b49e1b0b3c7864e1193fa276c5148a0b14420b3c258858d1c2237428f4ca0113be28b45078a25146e479e167831b0b1a291208fc11f05fe04928f2d1ad23c6000c4e789d7139a275484a89d8a3c700144ef51e195ca24128efc5ad1f324776377851d0a32030c8edcca507b602328ecc561003200546f851d781fa103c02251d58126320a8e9c3d9082d474605f8100a39f28ac33e8a2288cb119425651cd802a00828e5d0610e5547260b08cd6a38f357c39551b1817646c28e2c8d91279361e4fe8a35141612c46c351c3979646e28e0c6f3118222fc4028afd0e6e2e6c4ef44ef89de105a8dfc9ef1456288c50688fb146146f61d283a7002d46ee1cf8016a3731cdc39a918b0ce646328dbc2a7053e189a8dac197031e147a8d9c3ab0752005a8d8c15f028546be2fe8601000a27344ef89d113aa275c8c389d8a35b00144ee51ab800a276a614ca0f144a30a44f851a9859e2e6a554c4a91551469e6f281659106356a090c1210246)) (q (ReplayFast.packedGroup 6 0x1bc9254e0183da0c4405f804105b6380493251c3a3e62f1c94386ee97ff154c4e8477389b2031c92f8441068a4abc28e854f0ee613ec92882fb24c11dce5ff89ed144228dc5178a0b095219cc3b94bff8de622fc57e8bff13ba382c51c4bff86361bcc4608b61117e49f45ff91c3072647da5ffcbff13bd4abe93191b0847749ec28b816f00ea08ec15e827aa55b402c705912ea4fb2d7c5128a0f13e21014781521ba3f60fe490d86250c5649ec038801b24fa024435a52ab82c234e2952c09124c6159428e529d8dde3c04816c2db2059320e555831091eb16b447a872b253a320c95252a99bca2742953c51d0a42159c65252a58dde0b6c16e91db20c2148294ec8f50e561c942d68a55253a15a439e86ef24ca189c10a92a385ba022a950c341253f0cec0be812aa53b295447a872b0b5a147428c816108be01d493a918124954a6e363825f0d7d4a664d28e7513754a5e1a0833d051208d294ac9bd21422822194c761139e0db41b8890d139e27dc4d289bb17ce24f420383290192116c79e5293895210143b08b0908414a469458be691eb23d4947c5ad2303454c3774c838ad202446414e25802a04dc93a807491eb23d47128a55023e1d7480a87490e8e153c2b186690d4e005468b8017224a072c44f86f3080a3c0c45f48f59c4a16b43478a5524ca17fc2f8811f002236142a788f49697434452548f58dde0b3416e88f511c222dc43788bb109a00d445a887d11022f5c18d8367169635a446088bf15da21dc3fc8b61176a02ac7468f2d1e7938968b28e250b5a1bbc061903785b6008445b886f116a22c418d8631206d38968c091652362136425e85ad023e49c42a785630a1a040c2ff85f10dde34e40618149059a0b6c47a88e1116e220443788bb109a22d443e88b11ad20db418f903715da18e431b80ab1c494a364fb89f317da2782944c9fd0a523d8a638cc711dd92a265448eeca30316b48c08a5525114a2e29489f2a51347ec90d927b002d460608f83e7244e49c42b38ca50a42030c16d8567230222da943c2db01154a16652926d0ace1d2a941c0e504314a0605388f7126549fe05c8040a4fb050c12284990a3d49ee31282a10c55432e00b90ca9c0f1a9c7035279941a27fc59c89b2a4c7023c35a9262a4ef023c35a52758d4e08ec3135273827a02228a9c2dd22a53b867708074801f003c0f6830b06260cac8e852718e9a49b428c526f81fa37c2936c493194949ae1b68340a4d30c54188526789f602e46f852658b5209143135263826604f492ed25d00e94556189830b22aa0102930c4fb0dde03f42d48040a4bf14649298520a4bb3b84044525b941a288c5f689eea4b327044ea918d1c19495e503924d16f549568b28acd24a706448d8400f802a003c04b8312a4a315842b284fb0d5e332c74f8df0a49f0e4c4ee524d8726275a925c015028517762ee86ee991b492439a8c8d2495492692486730cda2872925c73511ce341c3638a1f13d628245d78a26a493287c33e8a26a48f153c29152299fd248a427d5245853e0a6413d519ba336282291fc52302c6153291bc2410c5548b61ee8c0ca457154c50352298ac2332a90fc197243d489e2d686ee823f485408f521d9ba24632904c6ed0b5248a28ecc01723b1480e2b184f692eb46dc12086270c56110435a41a994fe0e043ad8f1c82f729fc1c08f1c823f05ec2d6811f236e25d40d4502d85ba000c4374975803e0bfc4ba8197003138467088a0e9f3f133c5ec41a98352047c2d6817b17b213548db922b07590d4661b89d08353047c2d691b70b7605ec2358525047e0bfc0d485fd0c023db429c83510ddd20261b3880917cd0d461c683ab24460b6c16e900b180e0d9c010887d1c9e241c38a423f8a221d0c31241a982f6047c17f85ad246e14ec26a84cf21c646dc1c683ab035208fc377922305ba0bdc3e0900b007e04941b28efd20d90bfe00e844305fd047e2d6817b2412047c1ec83f506a240b47cf91df8be646ba7cfc6010bfa153c292838d1f3e14148f1873711d233a48ef89e1191e27ea8efd1a12263001464789cca05b0d449048197243a0d4408f9209032e05ec2a785bb0a4a0e342b0801908ca0a7c14c91df14fe09ec3909131240628dc4f68a2f205a1cda901c6f3117e2bf439b89f1192a28ca8efd20906a2477c2a7838d247e17fc90151df86a2047c1fa83d902f648242d6852507ce17d491a81970ac2028400c82a70bdd0d4608f8351241137664f18a07140a4254504411fa41205ec2d69237099e047c8ef85f3235e158437784191bb1477e08f9209032e487408f91df02f648dc29c84cf241214941c6856108ca1064913922ca40748f490186f2a45b29049165227832e489a8efc11f02f648dc29c838d0be217d48ef411f82f648dc26784d50a7648242d685250e82159c3778465023e1c2417b86ee823f1d0408f81970a9e0ea48d982dd11c21f0464a8020823f065c2a785ff226225448048017002a1f0408f8c791131490e37991aaa47727fc2588a0ca44b48ec6c3518181164602904c17b244a4822910c9f92442280291dc83f17ce48ea7b1c9fd13b628a45058a21096231842c682cf1ec5490646b88d116a22bf43798735146d48ee4ff90c3141948866e889f6a41305ec29292370a72488490492410c0217cc00289d713ba27544ec89cd2476) (ReplayFast.packedGroup 6 0x363616f8d8ca1934b4428b92b70066153c1a583610482091c03a816921924b3c90b50c9916a220401088b324d219cc5af434b85c20d2c04590c8a587153c949851706b60b8445a8021116649a496152d18a420d3c31552b785be4ada967c19501894b362b482e10282411c90b52cb8962390a964d2490e6546568ca9196a58f146428e845f027201d2934c041008649a2962c5a118194b0e1008b5e9faf292c25c8fd6a3ff0e0439551f185be47fa7c1c9e91f06289a584d1f1161248623bec6310efa36aa59fd201167e48e28ffc08b011a02248ff52c19d7e27ea95fc04322a94af63c98614a5770ddc6d552b5a56a008295cca272142270a95bc24906c12be651a8a391446283451589ef0de6163457c52b591f622c2959c52913f1337e50f89f7143a383466f4cd599aa36aa958c32516bd4a8e90a818aa53b23b404692938c4a49ec35a52858b2e28122b9c0930ae549f692f84d8a48f3a7c04551d1a4fe0252650cca11401462633985d49f1b497c8b28ca51c9702448d8418b831618842d686012539333e93d8033199d18860c58e4b0be61882725c18b0e9e3af4392872708d629fc13a85ad1ed9352630e86ee9907392c7df462183164a4c2d686ef0c0217f42dd811f070e320c292853b21c6188493e8d4905b60b740104d49a2a6238469c84a9248e3efa310c5110e9a49b435386212311320e0c592930b5a17f430086ef023e0f9c6a486fd0a0e140438192850e921d1c2908f910ace47446414d49859a498c26c80c71f1a27344db89dd13aa27644e8840509520ddc6a44f8d817a3e3405e92a305b60082951c0bd25460b6c44052858dfa1c0c3a48747250a15a42b386a723b94a8e1b380bd018e0b3416d88e110fa22ec20284a91a930c5c6a482eea52716b45ec91fb0b763db40388b4d0ddd4a2e4e689dd13aa273c4ec929313a14a1e42b8d331072235c5f39200a06f38344fb4f9fa516283275fc529146138362948a22969b14847c88d388317062c5a6853917b12d360c58e0d0be217d475f9287145e28dc4ed89c7146a14941c98b4d17cd3b263bd8e4e9d7f38342f885ad023e1bbc3ae90150e921d1c2b485670d56005481b4e0da546062c7cf85250b5a3b242ff8bd91c1a276c4e38a37146a2f9c69e88dd0ef63afc3084d3d9a7a2f9a706c5251c1a1bbc16d82dd1be1383637988c116522f9c4ee8a39141a27242a98e0c9d934a8c0c58ec9144228dc5178673146a276c29292a8a55f276c954cbe7178633ea764d2a30316149437988c1117e2ca457e8be713ba3b2451c52a3823e062c7cf92630a4a16b41f3928714164aa400886ef1a2e0b6c95152a9944227b42028a35145e12a4210885d10694a1e0c585250b5a4a1a947c9ef175e28aa943cbf90dde49f616d82dd116d498e9018d85092e1062900ca23141a28c468189eea11f2f9c91c4dd793fa2154505418b83161cac2d688f51bad3c2e37988bf15fa2ed492b908f1e164662847cf0b139a27544e8855317d93c2e1c9921d1c15375e6af83f891eb3c2c377451b927e25cc4e689d513b22744805867317ae101413e88c7117e3c0c444855b0aba2eb42ea80810b22423a269c98d0ba5062e47a8dd70be217fc269818b023e0f9c900851b000a276c4eb89cd136e27744ea89df063e19f47168b5f1182231c2a78b2910723a444d08ecd0af22f9a28dc51b0a9e00148f189db13ae26dc4ea831f24b319f45af451b87f201c48fd851b0a3e335c69c84ff0626106404981faa40323d46eb85f10bfe062c1f3920124a3486c51b5201a4021bcc45f8afd24ae08ec33e9258a403277c51c8a25139627c45078c29080a1bcc1b383251182231c4658b2910721dec38a8421084a15fc10183c695f319f457c8baca32b49448ca86f3145227b44fe92011415494646088bf160e2bf439992190cfa288c502876113ed48665158a070ec227e283fc73720fe49328eec09719960c4283fc67d23e53c0624a841895e32bc47664eff8c621b026ebc4d3031623d42d6811f1bae3bfc302907f04323c0416d82dd23ba21bc1c992189dff16b408f8eff20ff03f465880409dff494477f91ff24460c4a6ebc8f50316375c2fa907ea22b275c61389d4a0ff41fc924921b0de622fc57e823aa02f000c4ec4f5f8006275a6ebc11f0b5a23d40c584d31ebe18146eb90171962023493f80ef2229405e6529016a4c302fc0204dd7a4a2375c8ff525d95b622b27afc3e71b0e1bcc4608f5f160e28c4504876113f549466b781f901160b741894b8d93be2e3451b521b93b60e4c8f74c29946e28b451286f30b1a231c4448c28a41b277429489cea32f3c4c8cb51f387262752269c18b09a5470e4eb89cd13aa4aa44ec517da2fa28da7afc8c1117e2ca457e8f5f2369432e0c684fea0ff483451b4f139e2628027afd2571c0319b411d44d3812232947c8418b8b5a00cc47a818b0bfe4a3c23284d30eae0d423b9c1370a39134e334869320fe402c8978f4f0f8233ec1928ae686a34584313423b99f60d42019c4410065062e0c588f50b5a17d494e418b870e23d42dd85ad023e0f9c302921b07ee1dcc2698e01031600c411d88e50dde2d4416d82dd1ebd00c622080308477153c2bb92ad0a0606ac11d418b8122023c8a9818b032a064435a80c502de4972700c51d0a3211041a29263238614341958e012196)))) (q (q (ReplayFast.packedGroup 6 0x2a2625489e0924f249c50349659516282a493ca29218627e2310d1a50baa13f620289e8869716342e9423da46e090428a8441047a3fdc1a5835c88eb011402084fc82cf148c11e8ff705c2476a092d0e30c56145465340e184d618aa043c12501c215942b08563010e249c09185130a22153c2358525023e0fe42d685f30c02489c00c929302ce29fc55391e3259223a46749131202d059e16c91c0824b038409190e30ac2021c289811f0be6489c1fa8b990316490c11e82e10115038649380870246153c292811f07ce25942b38569024a29fc29f85390e9e40243938747070209ac3348aab0c4229b400e8df901c21804584816708ea325c54480e506221c0c89a8d0913c22fec4d14d09975e3ac44454c979c9a27dc6478c8397463182584ca0913c626f464784a90572342443c4a8982ce11d454489e109da27da544ca8918c113b65d784051e4111d64f48a1d190e27e2225c9cd139e321c4ea4167944e287c8cf918320210496091846b023e021c4b2914d0a9a059c0b581490ad2159c49385110a9e14941f385ad0b7617cc30092271eda254416683c9003209f493d8b3f05b22c246f78be725160cbc09288d711b2320c943811d0dfa29ec6838895243203943a38f3f0cd216346458bb706da174427687c7007618c43be86bf218a372405b8613046211d422589010ece04a24b2c927010e048c288846b0b5a17cc4b4862512ca0fe491691de92cb048c289811f07ea438c0c5823d1fee0b844b249278bfa021a232c7531b95021e64b89270ac6047c0918513010e29fc9519289154e11942a7852522ea17d48d591e3000a405c64a89cca2eb45d451789ed146e323c5b992c8a2eb45d437988bf15fa4b2464a89f0a2eb46545194df98ace15a48808018924f1194091808714fe453464b92a307ba0f642a78525023e0f9c2dd89270ace15a400c8b8d0d5644042f7872117a30a749734b8d971a27f45058a21145e321c4f64b8d971a430c5048c9513c52e364fd89f913c227cc55489f6924f048c043914d08ca325c2a78525023e0f9c49392350bea32845c68a5d2435249e53f8513194d119664b8465023e048c289808714fe4a8c5e89289154e09f4129914d0a9e14942f88df9124a257c4c98a2913fa28dc51089ed20fe16347ed88e919d23aa417489270b0537e62f880872546325c08f81230a2629fc5e89289154e153c9768465010e17fc08f81230a2629fc9518bd12512478c553c381154d2f462328123010e29fc8a68c970a26047c5e844658246021c53f92a30ace15a43a8846500321a746fc4bd18a9e17c46538b8d117e1bcc9284087a29a325c95181230a9e14941f38087244a158c1ee9175181a465c2fa9017235646b45e88f5ea32f45d48fa919597964b22043d195192e158c951914d07ba153c2ff85f1181a021a8cac12308d645342a6816d192e144c292854f232a0f9c2f8835315322fe47b1519587ce17c48ca514d87ea4a8a830c51321c6329e16c8ff6992f4a8c1ee801f0246144423583e7148629b4018927b0cd24a2400c8569194e325c829806f04d61534830875b15ad41864b08726992f15a42a78525048229fc8cb873311ca34cc5a88c96994f4a8c091851107ba49ec01880190ad2290c334854f0a4a14e48308a35194e28e2830cbe711ae23445a88afd0de61ccc51b423d85be08f41b04123a54600741ed83dd20c2048c28c50618e5614847c886ef069a4182091d14d25460f6c1ee92d50246047c96e92e50ace15a400c827d254e00746f5815d0292049c1ed925f0ac60f9c1fa9227059a37be2f9928b167e18044a8836d16120cbc8b7811d0dfa03943a38669240e235c46c88d11a662edc6458d07100648648d4926b072208b46f789eb141236ec50f4def8c621afc6e489011276380a276d19f09d92c2659f928b06da2c2497788d711b223746998d070ef6466c94c89811bdd4bbe5f38dab25814b9696e914d25460f6c1ee92d502460fd48e052898ac2159400c52438aca48a62809228a3971264359514d8bfa048a6e5c5670ad21d1c34e801882474a8c1ed81230a31361e51589ad1aae49346ef4123a5460f6c00e92dd024614847c891ca971b2bf45da907f13e2283c51283299e262fb2091d2dd25460f741ed811f1f224b545c685670ac60064091875d22020f9c1fa8d870de64b944608b0716524864945914d167d048e5c6856725460f6c7c880190ac6007c1ee92d525ba00742908deb00de093c0ae811f0d3a0f9c1fa85f10bfe14244a892270e8e1b5c15481df060e0be40918b0906524a2451a43298de623044638b0716522d8441c888924f22f9c79f8cc91f3e14a42c685d3128e0ca25c6d2a307b64b741ee92d50a9e0fd497792f10bea2e3492190171b963d7a978c54f240a4bb48fa52ef87ea153c2f885ff010f4bbc4ef8a37147228044e58367064a021a977d2ed13b628d44fe85291a794bb65e5907fa0fe1cca975c7d303cd4b8697089e8a5d327e408489aca5cf0a5c13d52e593f64b048618a08a5c707e41544a6193d22984970c9f9143a281c96fc4b117d94b7691692a28917122c24c86dea5b7329c3998a2913da288450592d991ca163496bcc8b17594b567c8803324f60062969ca1d145a27a45038a2724923f8e7f18baca59f1d4c6ac5269930222e2698cd310c55188e37685170c45) (q (ReplayFast.packedGroup 6 0x4940ee4d939602054c2ff80870b3635040bc88f31b2536b691d925a9b2729b4313862b0cd2145c6c9819705b20d826c9c54f002e0054958887c9603054c2ff80871602364a684c1931a11364e2cd81791a821f042e1813f117a29b46c981dd07424ada6c9c27503b20d7c17088b48f8300543e04d0982d60312580c1530b3635040bc85ff010e166c37985c3117a189c315866916020e3421d88bd1b2604fc28e8d09181615326c9c8bd002e077413a8a649a831a4c8144c9f89fe03d42874c299a82077257cc34509fd134e00c8ccb1d4505e622086910c49054e0a989f10bfe272c51b8a2d144a24b44cd81790a9e134c5078c29080a35a437988bf176a3c0c7968bed0cfe12e44c681750302464a269c5610aca44bc16c8c0d073e16742cf88b30282364c74e43298652283a0a9c15302f2153c2ff84d3144227b45148a0b0cfa29a664f8bae89a7153c57c86f309a6230445f898712a6246450e8b2915fa1ccc6e5873689a71bcc46388bf11122bf45da87330e6e2e2c33e898b123a27a450389c31e5a10146b484d317d9054e0bc854f0bfe021c2b0856502a62884514910903be0b6460690d31d3a0a361cf801482a70a34534898712a6246451189c113ce28740e5831f04fa1be45af88c1117e23245948afd19d21e1c39b81530302135c26e8503018e042c4d54a69851a12f437988c1118e22fc4648b51165220e457e8b5719d21ccc39b8b8b1c420a4433e8957123a28ac4f489c30ff23a340a984d709ba140c06389ad0216012458e81811d32292c2bf8a7306fa1c520a9c7370e660a4429290e30e2a160c1298152851b0a34492895f132628844fe89c713da28d451485290cfa442439981e111ca238c4748d3319162ca46748f29023e30846db8ea907fe18e4534428d8de6230445f88c916522bf467487330e6e3884148828d0cfa254c48c8a2313ee1e1c7068f32851b1cdc39982911c42255c48e8a2b13d227e42948dad184105e60438179051a28dc51c86f311822ca42dd8c2903be0b6465f84d709ba143408c8111061d0a360bc85ff0b760a3451089ed1452282c33e92d9186d0a3657c86f3118222fc5948afd051a261c4a98919143a46345a187331b971a141cb8786851b1bcc45f8bb515fa231c4448dcb0a3210ac146898b123a27a450389c316f6154c2028df51ad22fb479684d383021b9425c84d2851b1bcc46087930b1a19f430986390519372e37988c919d222fc57e88c116522d4429290e30e22094c146898b12ae24744f48a0716f6154c61b88ff1bea360c3448790851b1bcc45f8afd118e22244608b290cfa25c46138dd10c6e30dc399828d12fe24446db8fe48b7730342ce859f0b76367e5e38b8c9aab3fdc8714d098a3a0d7413a90e299fb3ca41ff898c8f2f074416881e10f2d2f4621e808c974f10f400c453380e633f20bcc5ff0a6605e25bfc59d0b3e484c2a988ba82f32be40bc8a0123d628da0bcc17915f246445bf8a2922fa19f496d4b7fa3220c6c5eb88bf15fa259461b87310cfa29824b2cf9f12c914ce2998519068a2dfa5c6c12309fd2dfe27f8a7789ee03dc28745338bfe14942998a3717f228e2299c5250eae14cc1c68a77144228d4514867d24822f9a53bc31b17ae22fc5a88afd14ed14ce16c8ddd06b60d640b1854d00e6119c8b082a1049a367c6aa4179a3de20fc18d8bd71182231c45f88cb16a22c1c4448afd176a1dec53b9221133624b44b38a25145a272c61489f11472283c78991930a66163456a81e3149e14c45f681790f222ad43c24a8b8b3a167c95f4a7794ee37444c38953123205545114a779316255c48e81551455264613a838a8b770d145d380448a2b048c606412584ea0d72091c59d0b3e010208fca2112e228a2043c3390be60494043811f06721d2428a81230e4214e453f8d970e9a49b435480111cc616ec2fa8bd90592007c0c5905e8a2b047c04381250e9200443ae418b803204fc291416793e23f2c5194125810e048c08f85ad1322438c1fa818b14ee14540b38241024929de091899106720fd40c585ad21c617c40438523246e05048f8922693230ce42fa85ad010e048c235852507ce47ec1fc801d07b2148c0b18c0d19ae050c58f92348673021c08f8339132229dc0918991229a48540c5808707b20ce429f83db0a46335c27f85fd0c0200740a1808f0592007c0488a7f0b7616b408f83e72526094413d8363244e384c1668315065e001491789d11ff626824c8d21503160f6c8a68087024611ac91f435397a207ea19cd21503160f641ed801d229a021c0918525023e0f9c1a9853f0a46049c0a18091011e264483c80110e9a489c35882cd151629b41158b7f144227f44f68a0b080a12a4258833896ff48c437988c1100a0d941a04991a42a062c00e812306a614fc1ed80870a46050c04885ad229a14941f38b7f13224a4c5c6917d1e1647a24c8d14d02460d4c90a818b16fe16ec53f8d09132229b413587269a1317fc29283e72466486c8f44b7f824648540c583db06a614fc043852319ae1cb21a9d21503160f641ed914d010e048c2928b7f20f20f9c1a98bf91bad325e358874c96ff48540c583db010e148c091914d07b214941f38c97148619a45bf835317f2329e9578a36992f148c29283e716fe0d4c5fc925096ff058c66b84fe951728bc4fd919f16fd) (ReplayFast.packedGroup 6 0x78c4f686b50b3628840858a2f0ce616ac4ed8a350672333c0198a0b080a35f447288e3176e322c5948805175a17542c881df046a0e341888df581ca36ea667c31519f62a54471403383c61ad42cd85ab13b628d408583391afa238c594893d17ce18bc2928e99199e00cc21d92a50f8246dc74f86af126937be2918163200935f60f1810b0b56276c5108ec7145d1ad60f1810b0b5648f21b7c3671af908d64ed8a35145e264c492920f17ce0dbc303859b127a46a4758845b0c5e053c11586270c561e3422087ed0d6a09f411a4d2d81de010258dc58f0b9d2bfe8568481114e322c4b845e38c5e293a0f1c6f30b56042c0f185e30b360e4c1678afe952b2d84594893d159618bc54a45e38b360ce44ee86f313b2275433988c1117e2ca457e87330a9e1bbc16d82dd10de42ac74c85250bc52bfe45f8afd0e6a3a144608b2916a20db449e862f15fd078e2d5810b03c60c6c92490ec84331bb46f780fd04312c0e60590e30195078e4ee89cd13aa27644eb86f315ee356a085c5ab0216078c51c89df0bfe191c2cd8339059e0db42e18a3713960c7c0e78b1a83c716ac2ff81e323552bfe40388e506761cd41158d2c83c716ac08586470bfe0ce40f18df50de6166c5818afe9d630db4167833a9beb166c482897313ba27344ea89b713a22c0c18f86f5117e2bf46fa8bb5118e22242028bad1b762d7c2ea86e70b1e060c4c680ab1b4b0ddc57641e3a35a078c413c00513a9078e002859b160626dc18f86f5117e2bf44e68973127e24145af87350a9e078c4d08e91241a2fe20f1c557030a0c7c37a88c919d2231c41c8b3711822ca402481e31496209c5278be7159e069c86c857907e1078e0f18f72960719a449543398b6e0ce2085c5ab0bfe478c581810b2355346609391d482171bcc00288bf15fa231c44488c116522d444828973139a27544db89d7222a0c7c33e920b12e22d7c5d783fb09020ffc2a7818513a2263416984ff1e46039407b80af02162682581ca23146a277451589c907262c0a684d2490e6916ae01885ab181933f6871900e9817438c28e4bd19ad23bb44fb4b7f96fe27ba4b2c3a30bfe00442b3859d0dda25940a08ff706b60e2c038816d1517111c84f49658dda2a2a092c58d0ba604944b28715080a2dfe29489e09687485c54646d597a2294a11ec5671bfd041e0188087020e170a092c9ef080a2832083c5ff024a041c0ee41258bfe22f4092417b887a148a092c275109d00c60438031024a166c2e1817b03523a6411e8a7f1b5e0e0c03a843b213e4a7211ec59b04ea25d411e8dae8353166c2ff86cd117a189a0bdc17b0e4904960928031035245ea2ddc3a123750ca60ed8a7f22f50a3673f89c2824b00c42ff8c0d0b161bb42ce859f024a272c5168a25146e0c944f886fb118e22248b488bf176a22cc0a0828d0a9e16ec0cb839f225e485c2b08539065116ee7fb8cfc851b2ed40a089f1064a28944b3892d13362a34291853d14fe14e4223825307023fdc5008473039a0e3411585bb0f2e283c789840509d2413c5f6818317d50496606859f0b3a1bb401885ff024a434c5148a21051a153c88481df22aa0e341d0839f23de158400a428d82822a342dd8a7f23de0e347fb4125981a16bc2cf859d0dda00c42ff808706362dfc2a78b43024a1c9439586d507060e0403a84710a2e302c67e83a1051933f61b0900722a9302e4589259110104962928a7f0a72144c1c08ff71b862f5c92288c1118e22fc4648015160e222457e8ce902492d0e0488093011a158490b814114fe3fdc5eb838d16852dfe2cf859d0dda302c5bf8a8d0e561474091804306920c4a5bfcbfd0a7a14e46378b8d16fd302e0468141151a148c53f83451fee0e345eb8bc7168722fc1a1cafd168646346e8922a839b0b8468c41259162227c440884d102221f445c8971184e37441cb8eef19f900c604381251b4a166c0e68c0b06863a644598d0900623ac48db8197225d302e60580311d6246dc0cb87c0839b166c16f88ed0492073421d84410c4e076403a86b5027246dc95b4c0b9d32342445a43439b4a166c0928c0b00624a4c2218eb1071a46dc0cb801706853ac601892930886145c288843b256e43249614c0b8de636942cd8125010e22fc57e8f551d32342475888b7253a288c518824903b210ec3398f7f00ea1cd41c68c0a9e430e3410c4eb1810e04946d28f5511822ca42cd8e991a124a74758843b088209240ec86271efe01d435a91b71815342617081411bae2a342918975236e10ec22080751a120052758c0871d32023404586b50c4e090465f8f7e9d33110c1f28625092e4a4a0e6c8ed049207342208627054a1ad26d2c1251b4a28e451b8a2d14662f3c59492ba96cf2d9c39a4da5824a30346d2854f2592239c6838e991d61369637692491e4228bc51a8a2921a6375c546838d0a4a369439a4f218dda49246f78dd7071a2b426f7c59f0b3a048c046888111620114044808b113e008427f8dee9d6328844f68a2f146a356c5144e998a9e46526fcc51d0a3204e421b80749bdf23ec8924dd782822a347fb835b0a46438c0b68dcb88c215326c9c12322212c067fc836082a7021c2e14125810e17fc0a98b010b3605e46a0912f027e0e8495b81249603054c2cd8d4102f217fc0438b011b261f0409f8197256e065c092c5c3117a))) (q (q (ReplayFast.packedGroup 6 0xce401881870cb21d449288c4118862a7c53f853d0a7e09c413a84ad0b861b7c2ce869d00223114223901a830f00c46a2801082bb061c0ae924aa5db1bcc463888911822ca49768be7175e14a44fb4d458062351419c92310de6231c444930307560ea4984530b88c2148a984c23d0e8a449400a81cb002e006433488b1175e227a983c36d20154c0e347864725fd35162ff833900621b443668d450de6230446388cb16c222243bd92ff260624a44b189971446277451589ff139216348b483ab0752301c2399305864a300c75b83691dca07445f55303871a351437988c117f2149490688051e0a46a26a2c6cd00621b441c685ff06724bfc8d8853b0a6e35144948963132e288c4ee8a2b139227bc2c683250df6230446388cb11121dec8b483ab075231142398fa513663a4450684051fae174a6a2c3391a8a46c628e84dd031e46c2980c59f04a14bfe2cd91b7259b189c0df85c28cc329fc330907ca47b48f43688d58a47b091c34e83a51a8248f43144f4f9a2e1a741d28f4f259a0b846aa51bb888246ea928c75124a14bf66e08178a5f74bdc00852f98d3a1d1a97bc3ab075208f43e052f586ce2ca4402893d067618bc5b44d19871a3462979c2d907714bc64c390ed12ed0ee61d183b9215d4bbe87a8a7f0cc20e046214d558a263552976ca2b10ba4b9e9598a2aa5cb27844f184b1219d4b764ea89d1139a46645f64c45a496006462252dba58608f434e84d2a5b30eac60352d58cfe1a047ebcb61059e0c6c1b28369103e06dc7eb52318ac648c411e80110d3a134c961c563257f064c0c78af90a454ac61b2831b255f0b3c7d552a5874a35dc04552a3a54614726f9c015003237ca951d1b109b933961d18ce4a50f49442b384ac9bf701c40398dfaa4b312b436f52518d1e1d12921c5a708864b52920c031247f0e8c008523d8c460042919c015003248ca91ac9ef16fe2f9a919d125039622e496f889ea463158c3a24dfb9bf601d2916ca0d1f3e2f9a915c8b71ff22fe2912c139153148861d391bd0032005445c521b97ce27ba6fdc43b1bf5127633b86bb093a292a90cd25f09b9207640e8dd0a42f1ba477152158f0620a2909cd6d09b1482e19089a0a3e3050404651ef8dd213228f4c53d0e49477e21d90f8a3830a1c4ea51bb919a3aba7bfc0631efd466e29687109d8f28c476389dca32f268476389aea32b02bc06a51938a5221728c8c00705aa06c4950517586820e440954dcb8a4605ac6e5517385be0d7a8b1c29f06b5433e16787c498ff08e41ac4be38a722f8c86787250cbe31fc0b09162a29b049c1c98f0ca2730d9478683c3034a04aa89ac36506360efa898c09f01361622894c1271e1943ae16d90eaa22b149469e51118a1a135a7a7cd771e9e22d43268dc10886438c7fe50ed813e02644bf8405084d432637988bf15fa47cc39b50ad811a111a82fc711127a4832356d0e31816146421d86ad09b940a62d481792052005a827c01f0b4e44a2814c69324c940462d38443119923b621d88eca00f10ec0b580749ff314a445c4df397ce22da6ebc2e11bae37cc00a4fdf916e3f0e56788b89ee716a46a080169eab3fdc6054f4f9aee22d42d391389aef16a416f8d76989f0b846eb484b80c229cc4258c4e9e671a1c20485ce989f292c2558c4e9e17077c1854ec987420e7c3e04eafa1c63dfa742c09b013a0f12668c0151e9d31ee28d8dbd22e5304e42384aa8a370d6c1ac81390a352a6e04e85890a4a3f7a467c5a7119d16ae2ab8559149636dc539451b848201d2270c03d0076174a23fca7f1efd0f4e1ca8734879b06942c4432988fe0f3210ec48109c20f4c205410b86ea0f02019c9d50cfa275a018c10b146e00cc19c821d0b36193c01885c313be073c143cbd71536300a10ec10b050e27c40fe8a25145a163410e8a330cd628dc4b3892d06362f5c46088c711962d84444877b195e29c41ff832913be300c2a382cf06ca06bc5768f79015e304a194c10b146e00c43178cd0850f181410ec10b006617fc32c803123c5047e1f48c7a821700cc19c810b0b56047c2cd864f0b8608745108a2f0ce60ca44e389db145e08d667d83931d9223aa10ec3390066047c327859b0b86073c0858e990b5608d40fe81d703b608748298a7f087636bc03a81611796414c22082870cd2189c18d8fe704961bd449a808f11821abc5b08c030a350a1e7e18732843326542e7411f843228a42d589db021628bc5109249072633ec47288e311ce23ac64588051a0e1dec08f8c271326257c49282cf1e1a0d94727833b050e06d411681e713da1f4c2528403025135f653f872a999f33ec4e74b8d9182231c3c98d07171a184c2c689e7185a287a5c6ca271cbe1afa10cc10b249216ac0198bc91126239483f8d090432153c8f9924d0c5e2ccc2c686130d6b14fc7574219846a16ac0858d09071a41fc2a7803306721d6c3928ebd14fe3c2c0ed82190b8508d6085860483c72254473410b8066196401885ff0672042c0028905127e25cc4ed89d5136e27344eb831b17ae19f42c688c1118e22fc5af8b611112153c2a985590aae25c41fe916913a2292c1fd83ff178e2e343b185c305a6073c3e280af05e1042e32c859b0b8606a43928f1d04ea29fa019c5ab021600cc51b81e3147220fc2cd89df067224f43178e99033d078e41f91b48067) (ReplayFast.packedGroup 6 0xd9c38a88d71a6623441678bf50f8a406e2c88e289bdf42ac939851c9a572334360888f11452e362948d2a8d5b389c50545b9943e467c7e18a26843f004410f86048593273c08489a0843f00c4356801120360ce410f908f25b219a41648d6b0a3a146439f842b09261ac4555829b0a1e003c37992ab0e5618bc5c6450f806214641a2851d15f2480c66b850f022a044c0b082210b721caa164c03100221ab480d8339043e29fc29e853f0cca076c2e186ed0b3a37bc79082c90a453c8624984468593049c66b8f21059137be7128deea3af2ccc39585c319ef09d41c244f39a72488c0388446843f00c410f86ad0a3a004480d821709e52f260d389ac89e7049c1dcc74d071a0b265e49085100e3c3210fc0110d5a406c01882170672087c53f86650a7e14f492c92870e8a3114164872124960ee49118cf6843f29fc332833903b61d143a68721071a49141dc82ab1792421440b9134842f00c494182170a32087c57c42178062085c302421f9b0a4a1c07e8305174e2a8402042178e8a1c8438e853d14fe361419c81db0b864914376859f1bde367c1dc91d7043e085c279830ea5b314e495152d59ef23f5a957ca050cd62822943c3a90e994a0e9618d84a4b30eac3a6524b8122007421e81430a4549066d7851d04ea48f60b08074a0371ab491e80310b36193c6e983390b86073c45e86270d4e2f5c4608b61203648fe601900aa47b1ab419c8bd197a229fc6d79233870a058428e522b81fe332a8e2ca271ce2270a88ec9d9136e426c4eb4b9b859e2ca44028be7223a2e6a887cb611805423e048808f0d6142164ea89d9139a274447d89d6a03729b48c04dd38d4a374a7e1c58d219d3dce3c98b29150e2f9a712c4972109351e60a911e950f1494960903725ce14643188a8694c302fc6a3852308c21472356cabb00221ab45308dfb982a447c0184def8b3a2ff4223907894c31ab455d80110062125c24990791bde1bcc46088c71652222491c8a6117cd37be55d84970062124c83c80910d5a0ce400892a30a4a37b637988c1118e2ca4444908e9b5b166c37791531a8b42ac2998c409a2300549154c9f921e166c8c0490f9882194c768826984d229b2356c0310672004430286ad0de622fc5da88c711122aec35386a50cd22f4464f841b119e243c5068a23180e27bc6dd83ab22a64a0a487c33900621a9435380110c0a1ab45e88c9f0836233c37988c11652166c4798d110b86075c044813d121d344631790050c321c4409985250a3d327e01884d32586310420c8c9f24c5310622190ab1bde413a356c6ad17a3076c7684abb80222a940184a8788562332530d2c116fe3e7c81b8de525cd25962cd92cc92574994712808a91e7005c00a8fc28497166c04984410b5e18b455d824a919b16346f646d78a76438c8028ed104d2189a2d7c4411199138e80292fe87733b442e1930104f506ee3a482a725b105ee21d8a86824b11bc28c410793fe2fd450640118062049451089ed00224bbc51a817b0a9e158c68b83b9141648f44fe92df0a5225940838d1110bd05ee018923f0023049401880110ace345c34e817b0cb21d446208c4314fe14f4138925882f7049451080310022345c34e833902f606a697b874682f728d43a086d70da227b42b18a0b080a345c34e854f13b617fc4958a290b1a05ec0ef85d3110a222c4468889191620144108ce917da3cb474686e909720d9c4c9895f124a47143fc86390f0a1ee43af8231232206ea0bdc2a911e61bb42ce859f22a90046092803100222a7c0d44011824a00c497d8125006206a409286d102f228a4239817b006228d44ed89fd0bfe271c4c9895f124a00441c6852917ce23743bd88d11006235c3fd8d331d620b3c79483171dc60da412e822f046228ea0bdc03102f609463a88be282f70494018817b035306a400883ab0f8106a61d4801082f700c411e80310672024c04881a9002246c429d90e304a21bbc9118d3902f509462cf85af04a20e1c88741a98b361a3c32393030b8606a43a5412580620494271854f0ace15a42b183b90de622fc5da8bd114c24bca5e8c647247a3dcc91943b98062158c2b485670bfe0ce44958a610772041c32e8b8f21c6251426e80db0a190ee601886ed0771298601892ef0da2259408344e3a48204920c3c3a7189e02220bcc59b02f1049601881870a9e159c2b48563024a19643a88c41188629fc29e8271095a1bcc36f88c7117e22245da8bd0824b00c40c385630a9e17fc19c84e314c21bcc45f8bb51b5a04941a8c59b0d1e191c6fd928706a129862b185690ace153c4958a6126112f46334869d224a00540e5801700323c2444f4a618ac6159c2b486f311822ca418d8be711e21494387901b07524abc805492b8b361a3c323892a89c700c40c385630ad2159c2a785ff06721b443668d452612492c092c6f3118222fc5948bb5246a48b45e884e3024918264fb8e0d17cd049637988bf176a23045949235245a2f4401c92dd118e20e497888cb0ef62224530831b17ce23c41b392ed0c1240dc96a8124a61324a44b189971446277451589c913de301c506858d04fa101419286fb1182231c45f88cb11123c0c3bd85d30cfe3f5a925c031030e158c19c874120371bcc4608b2906362f9c47885250e1e137426b850d0222046418682cd1f5535162cd892a830f)) (q (ReplayFast.packedGroup 6 0x2dfe486897b0f0a1ee45008f9f0aa6382c471880511ca2edc1c98f9f16fe4a3420286e91f5e13aa634c50518d144764ca84e4a10726d4768c2cf1301305660a89ce9c9b2f9c5c1cb83124529665f388d70f8e12c452c4c1593fe28044f985531a792c8e4ea8a23260228924d1c46f08ce1b8a0b2d18f24b5047e0b2811f0e463af429c86fd09b2147426b815f010e295c7c64723823e059472687230e9e35aa391c1650bfa3934984811f0e9e3c741b1860106721d241c68a670cd2149453f872304ea3b4484185c3182a162c37684930a1e025418a832f205a268c4ea914113ed2c2e4e88b0b13e5268e88e91a113462c2e17389a693470b3c2588b0b1646268a8d0c9d1136e27348d089a0a23b27844dd89f315122694202911ca3431014254911d80924002818c9bb05ce267a816c9c513b20d9418b82cf26313f068d089fa84971d241d582a7071a092c35291492366005483682e711713d1e00e8f210a45393608f81650c020ce46d691e90e061bf478e82171ad614fc53f872304ea3b4484185c30dda16749898e3981fa02526d6c5fd0c02209e992882723c619cc00289d1136e27342028553095238e266ecf0311461b1a49cd1f305cd067e4e78f471f8233ea08fc16525da047c4ea8a1f144624e40cf83390c0233744e04939823e27549768165033e180472693091382281418b893899ab426450e493993ee12c4511836d059e261c4a98919206e2f9c78888d7019a034c69987fb1272318208fc1650672047c976819f2612180466a89dd146227bc4e48a0d095210141b282b911e6141c26b84db21c6035c6d692391456322c33588a70d8d36b64878ed103b222da66ac1650672047c976819f0c02267488e930902ca0db46d68cdd137226f44e18cd51bc933761b682cf02ca40b41c687490dfa135c26d8525018e2f9c46b87fb19b940b65cd88151c9d36b61b682cf141227144f58a27062e36b437e84d709b61494063902a9b5b1d243a2838d0cd22e6c4428bae933b166c48786ef05b60b748a9887d10de4a8c18b852521c6291c0e78ed0921726f484c8a06823f4bb40cf9309023e277451889ff13de283416784b1080a242c3e1c7c31455242e9768165033e4c2408f89ef0c022724506840513ba0d9447991af06dd23ce51882b9136626742e5c5cb11890dbe3a286a50375047e9768165033e4c24300902d023e273c4db89cd212a0ae41bb89d7049646bc4d0892312162312125c7490e8a306c818411fa5da0594300819f261240b4167811f0496240449d89bb1eb626e44de84050a524c9c567411f859e0db46ab811f06de376418a832f25ce2c2c4d6424b82ca4bb4300819f26120b3c81688f3235e1bfc12586a70e7e1a946d691dc84971d3412583a9075645248d9906d002a49a28d7c1650dfa180419791af0d4e1cfc3528e1301e647728d7c165065e18044a8874d04960ea41d58ccb002a0482479c7490e8a306c1c683ab0d4a393c8a4890711e540b64ec8a091242256c4c789fb233e27144f592c106ca2f9c167831711ae1f1c7888d330ff6163c06680d30a623cf20cfc165205a41940b2860125da067c00191e50b36351437782db05ba21ba0cfd2050b3635140cf502d82ca180419c91af23c6166c487902d0ddd4c269848164a64f321c46b85551a662edc3e38c5109d2163c9015325a02e28ca991ca310ce628e293bc09124ed4c864ee89ff263f28e498ec9b32637493c1734107820e26ca98cca0913f62c2c4d7531789620b3c3e3531591c61e4c4665313811202340458c44a62349243358a2ca61f058c69c4d5793f24c3c4f0411f92a2047c6ab836f8cd618c498889cd06de26e2988d095261f469c4f94d5793d227e45038d5725ce12c420292071cbe235c46d8d33176e33a462884e90b12031c072819b023a2f2208fc9d91412289c490898f13f6467c4e289eb2582460c2c68be711ae34cc5db8c8b0f8e1d845f68ad50ba60b5c08f5001a002173a969d2d3140e1b947c1530d99162edc4f985531e114c268f486fd25871d2410f8745258630c415384d2a603463469e52fb837a010a5ddc40517753d6e7ad89bca3d347a427c52ed8bfa0592941d2570cfa08ea832cac720ca3fa2851d0a317594916166881ea3d313dc832c3450a1d37ee507867d140d2f464fc867d14012aee29c8d6a843f1d148328748842f198c8f441658062004410f8bd1145e28a410b89ed02ca2aec7128dfaa0cb389460a4165946a28843358a0b02ca2eba287c51920ca148a10bc21f17a228a419c8011145e00c492281fd13da085c84792d913fa3e0471286b1182a2aac150829b0e92143c53f87210e3a076c13d4f8189522884335858d1326257c4928a0b175e1014258888b1916347c56d8ce9114e15542a884270d8e129494d8e4905623e042c44217843e00c40088bd1145e49144f684a903fa2884514866b13262494443821714162ebc20288851116322c4028adb19d2229c21386bf094a4a6c724862f0b12149428e872b024e0d8c8ea5245802218128c0ca0b09622884335858d1326257c49282cf062e1bac3e186ad0f8a0e4420488a70fee1e446328ee51cf6327e31987848dd70b3c727877b0dd52f4619c821f0062166c64f864f1ba6170c5e888bd14da189c35391810f81327e018821f06722aec35286a7193e1f02901c0ab0962) (ReplayFast.packedGroup 6 0x1df686787f68497085c32c8b5c801b1df40068c2f148e092c38091e8948f3b144ff424b8496003408f87050a0a1df418a8e0f0b3635143778ac31846073c0e0886f1ff2291a125c00d023e1c142828c2f0e8a092c10f4c2f8efa047c3b68c2f0ea63582617c11f0eda1df418a800d0e0a14146c38c2f1c1e277498e89fe9c1f30bc9028c63139e26944fc83670726069c40e4d878e8a4b6c3a44d619ac2468223ac4f90b36191c37785bf0182070423a4d618efa0034590832d185e000c63189ce985f30bc5004d2f89523312611c0c301822cd4751477d801a047c383870b0a0a1df461187590eda30bc631931d13b9318e9028c2f0a522f9c46b88dd1a661dec6c3867d2552248c4d04c2f9472420c4ef4c238efa003408f87070e16141402887531846277451889b313de0d9416782e701a2069c2548be5071a1ff43ff874d1a0e2d5c3348e25185e1b1c58e921f0556272455582269847003408f87070ea61df43858505240a30bc7b988a5184627644eb9095139930be006859b1a8a3eb437782db126a488c04591e498470b3c4c091848efb003408f87070e1614144ff89cf13ee26941b381a706321df43ac8a010eda0e4c40e89f88efb27fc4e7800d023e1c2c28289a513ee1c1c3a9877c982b12e46114b8d8ce64c325c0c46b0b791db63b6880896d319cc6cd48098b36191c2de85bf016347ec7da400d801a27fc50684b11446258c49489dd059e202451c918f249e382c47288e31c3e2edc3e388050a5602142c785911e1a02c46314809801a27741b282cf13fe28342588a23132e258c494811f101228c476289ef080a12a43e1859b16d214948558ac3039e2e0440b8fad116e4bec16d81d7061627241c68e4e97031fec53d902505e52da608f8c870aaa15442cd84a910aa0d941678b23100e205c43b88a70b122da41c683b70e9a19a43634b69834a12a41b282cf1e1a0cec1158b69077a30bc69786c696d33c441df80cd17012c8e6998b8d1e2e318242ac365059e12c40d380d106320b9c5f28f1107220e3c3fb87ff16c22ed467488151ac20f1c52582b71d71202655b87530d3606ea006c11f001a27dc81b8a0517ce236c67489e71646287c64784a90aa215545028be711b633a42c481a71356235c6998c51018e23743bd88d110062364683885507ce12c44ea898712a60b3c794832f16d216f4960862f076a0ef4404913921ca383a5b4c6ed0b3a167c44080ef061a03141c691289647003481b89f717ce23445918a050962275408f87530e0e433c18a858b25810036006811f16fe0014844800d16fe047c5b44b7fa41a27444ef8be70aa6235c5db92dc96d320dc2948be711a22bf45b4858b0b364a0c78990ce96d314a45f388d115fa2dfc50782cf07264aa494188090cd2191c5b44b7f8a522f9c4688afd11ae34cc258876107ce16f432392831f8628b241bc36713e6280460a83930aa614bc2968b7f16f634fc12d88e3100a3ac23b6c59b0c8e16f42df91fb03b6075c829400d823e21ec41b800d120a25cc90689d1139a276420284a9212a4a2c4eb83e707da166c2de862f1966235c46c88db14f6341c674842718561db42c44b8d880a12c43fd8bb70f8e0bcc96f84e90b1e164406681831c512a1e20284b117ce34d446b83e91a662edc62892df09d2060c901400d823e21ec41b852917ce235c5438103001a162c2cd93171bb100362948be711b633a446b8bb714f634cc46888d906ce047c850800d0dde351416d82dd11750036303879b1a0e14a425887611e5e0f9c2de862f200a05245c6800d080a14c42548c2b0b124bc4213876d90764c62006c79b100614a497282cf1e52163c2c88769001a1db43df88290fda0fbc02f8451252e3efc0bf812a971b12c479787610f3614a44f59183059e3ca496f83e909d22e342aa901aa14314a45f388d7176e23446ec84b1059e1f1c79785b90b1a262c4f48e5f21412a1e08f887b150e20da43dc7b50ea621ea98cc2b71c9120de4f9811f106e38543a989fb1aae166c4f08a89020610144e7894712f6428429290ab15864c6446b8a4f0c5e16f4992d1fb24f749ec0df862aa633073c16783670ff629ec56582f308420c5c06383e7137616f40eb9005117203bc16e8137018942862028be71f7e235c46c88dd0aa2155453d8ba50ef6109c33486770e9a1e441c6877f1c9e012a41bc9f313c210144e78367023e42844d2850b13f61c2c544832d13764a640248837102d42263ac9088a603235c4688afd25063c4c516858d0f8d481e4d283931f4e396c5bd4a87950e166c6a286ef059a0b6c16e898111312a1e1b3920711ae23643fd8895150e0d9c1678be5135a163452c477d8efa166c6a286ef05b64bb616e88b88efb0c640d382cf06ce27ec4a3890d13f246747b992070c6219ac3be822f045a205443a88d901460da444a80cf150e380c2c452c1948e34d478bc1cf1e2d34d669a8be6a43f0244847874d031e487c28e85230a66118433384470b3a16f2934c6ef038216fa850c7530e922adc34d869d236645241d5906d002a0b3c9344ec5946227747628365059e0c540d380d105de2d8419688152142272295fc981134148164ea89f71da226aa8f2d2bf09a546be1d591249c4f389c47251a193ba27fc51c924f235a0b9c19889b2964740dc591514189623ebe7058e1911c5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5441b89dc985f166c5bfc647236d2c5635a8c2f0896153c58a80050c062dfc89f87551c2944fe506914114712dfe5bf931ea2531d548454b158d6a30bc22585670ad21d4c2fe88370e0e0cbc58a4ef18ea6422a58ac2cf1366301c1b28ef10d3a2c52644c2710dbd30be225883713fd2dfe3aa8a59a116001241bc5fd185d112e2a7870d106e29644e889d9241a112a52cc54f14b220dc386854f16fe32245048f9f2522448e46d911d99d2323c4f14c89859e1c3425887c5103e234442f92df24692dfe2b388370a9e27ec4f98b7f0b362a2420d89e11f7e101429286ef1f5a0b6c45c9243119e18bc1f38c8912792dfe6ab89fa906f1c3441b8b7f1b23159c2b48753203e402a41bc54f106e296652c911d1a7f1c347cf8d3d141d2966167854f140225ec4f9890d1a7a382c69f83930a4a116c29788e511c61f1c5948805097246a47ba81270f0a14843dc8491025605c42bb4837906e1d4c1a84837859e1c3452c9301245a4474386883694b3153c3a985fd059e1c346c8911d1f3e385452c511d89623f026c8c5fd0e0e0c5416789f321ca38544a3890d12f60d9c4d281a72116330c6c889bb0a5e14b40648f3ca1cb12dc2038c729b230d9c3ff8b610ff633a440a88d70b0e0f1c527849b05563642853c8e319f52a1e1c98a368e471e143c4875f0f9a033417782f3062e075235ac00d14421ad42c68a2913b6257c4928a0b13fa1c8c4f690a10a522a1a650c0d30a56132235ac00d141627f425889db1f8200344ed8723146a328435a90a1860e28d2650c00d13b632842c747878d0a1e1a84ac72f237138e600d8e38a0f314e483c4e49813639225acc3a916b1379e0cb8de689e7454c27950898b4e482280dc6b92035420e16e913e9d3b0b7474e4bdb9d7a2f6a7ebc03b1fad2b7e2428ade909738844254e278136389a157cf41055d375e0a08dd6a0eb027483a4ef186323bc2415c03d105526162ad8984977310245dc4e3985ba38e283cd2551c7539260128e4896b31aac5ac506f9996448a6f3c08f1bcd3e36295906e89e70b6427946d78b361b5a26ac4d51f19416600f915ca0a716348b450398ac641e2051c2cf0145409635392a4a037171c98847978b221e5a806c2cf24d50bfe17f90aa989316946244ef988de429a73cc59f1cf137f60fc8ef8889b16a46fe4329889a0ca2277c49509dd3b660498ed892f316644bc434d869a4aaa7e1c3db2071018e13c806283cb29cc3c28a4b03ca1d7a7e0c2cf0a5224e2795cf2b07dd3ed62be83c49ee70e440d08b4e843b1bcc4608b611806073c18d88cb0ef60da44648ce9118e2224167836515da033445f894b12fe244468c8f05140e433c6578a71096613040db8763105a292c10e84a10b013c5e04d809d078d1dce2e285c1166616742cf853f0ee622c2782c64f1e293b165eb88cb0ef6231c44488c106360d944a3897b121a27dc4fc919d195e29c420492d49cd3034c2958f109c4f06842be911c9ad715540d0858283cb19dc0f285d09a3319dc7bc85d0900f19d452546b5801a163c6b58317138e0b3c4fe8a29144216343568893100e0d9451786b51a32076c53f92330e5535ae00689fd141612c41678a291442163486787f70d5a224c4038a2f06ca163c43081cf1a321ad63178b330d6a233268cc00d023e17141f38f630a4a147468c92709a8b0e54344873a8b1f24944af8a2113fa282c51b917d09620b3c1b283931c16239447188e9176e1f1c4028ce90b2e163c2c891d505d237a479c8e169a57154c6c74ca1801a2c5e3a892f7122505e63238178930302b494b4939a01a2f9a413c2cf13020d947c38a3480d7472457c400d801a01ac32fc11f060f166c32785bd264a16fa0cfcea313b101ae0cf806b0a0a47a2035c65f162e067c0818167249201ac183882713a90c1e0cf865f162e040c0b3924900d60c1c41389d113ae461c4e648279e0a15261c98cfb1cd23c32183c9d9059e0c1a0b3ca0f144a259c4cd8a2d146627c4335858d080a37942548ca12002322c2a88555114e059c15c82b11ae90c1e8cf8a272316390a0cfc06b001a2c5c32f8549104e137c28e851908562be40728cd7017e03fc037816102461cac377862f05b60c1418384f3049e2e9c15482ab1a8a49240cf893913aa34ac4ec49399d4649246b589391a5734ac39a88e511c61ec43c988cd25d134ae695924c9ad726ac4d69315232d35165008a25136a28b451988cd22be0422413c65f104e35144ea89d1233227642a98d6199f227326a2cb17023e0014196850b0e15209e58b865f1c4d01ae6b0800d0e3a29fc29e865f162e047c0358b211ad6209a035cd61001a1c7453f865f162e047c6a281cf03b600144e789d9134226dc0d380d1057227340358c349c4f28046c389de96170b3c1c98cfb1c4e2c2a751c3931f81361e507892d12ce266c4da8855146535ae0ed85bf0b8a16741fc4d459a8a16fa6b0c00d023e35ac29e853f14fe3c74599827516ba35162e2859d17b1197e0068755023e197c6b54c2f8eaa3c7432c824b0e4a167453f827504e2353c82c86e28cbf14f429f8a7f0cbe1c9c1388c238dc612342564b17801a1d3c08f8e150e0a2c5c961850a962f0034533874f0e920a9c08f8b1724a208f438383151c2a45241d591b3224a41b400a900b0396406445c84b101a222c41b2858d05de) (q (ReplayFast.packedGroup 6 0x27ec41b89ff1a7e280461b88e316522f9c2968db7149e1e4c645855312f6243419a8d430c72358613089f89a871e3403087ed11362114320858d221225c47998ff1080e302269fd2cf0ea608f43f788670ad21d2269ac2b9062e3e3425887fb176e322c27283fd080e1ccc47388e911d6341c674877b0d8e1b048358d35156a436c4be839505a6389a69ac78d0f0a226c3af864305a6390a476cdbd18f629fc21d88ed213e22ea68ec1a10b0d32ae2c58c0c991b0b64197830e879b0f345394c7381ca077c61ec2d918a92eee1c682d91b7a31ec4ae8a7f0caa10ec476909f00412dfe5f689ea962b0ac43604b0b95121afa584cbe7148f2f0c61b4969874e224a415c82b05c205048234893827e4adc0c3c08f0ad2061c0c5c443031520ae3538247204a169c221862c8fdf0e9491046618eaa198483d46b585b20c3461e83128d5b1cdc399838d0cd235da2c7c529160e2ca46a1876087ab29fc28e43bd9f0227b20dcc51114fe1c7470341a98b363eea015c1b9144206a42c68a290b16276c4fe8a0b0d6a153c2c785670ad2345c35383bd005628d21dec64f24ca0f520d4c1b913fa282c25889db1f821ad42c78a35035228bc68b83bd1452166c3278cb107ab3eb493a904f11690ef62a789fd141628844ed84b1059e1fbc4108eed01ca31cc20484050f8a1fdc356889310ee43944c9892512be21544d88f8d04fa3f0451a86070cd60f541de87410f8646044e347c3865645121eac95f1326282c7b185811ad6129c74b43bd86ca0b3c29285270e4a18bc30a822d04621c8a0d4cd170d3a1d440d4423f8c9e28b20dcc6b50a9e0ef437286e7047e254c4fb8919140a275441583650f8628948f98e0b1f1a23944718bb7100a165c272833d06760f5479c8de90372385a3e1c9d506ca261c48c89f712a61b9c2c5854f0ace15a43a788370396287c42a8f8d13561f0c8b48a1d1382279c2c98595057212a44b485250a4e1c9431786c9114e1fec4be872292d30c5c1b28f11191e033443b887f0ec62edc3bd87a71dda0da4075482b847e28144fb854f0056288a3b6c6e51472396451844b387de039c70d423f847e1634372854f096627444ef89d70dd635844ec46eb8bfa1db2259c23f0ae616342c5854f0dd625a400284b31a7e281c50686010efb193c78281bf0c4d12ce11f86eb000a1b942c684b30c020c1c7c18a2c8967001437284b30a9e1d648b4802b22b91bae11f858d0dce1b9441b84b3000a180c3b693010dc32b3c51544b3939e27cc50083931776278211fc5690ace16342c5854f047e1b84375874f0efa12cc4eb87c320151df650387c3224912ce259874f0b1a162c3be91690f8627a472f89c3144e101415c8cdd075232aa3bec0150032005c01088b10c9e46143928525190d12ce3a784b30efa16342c587c3135a255c48e898b10a91f0e32786a7236e1d1a3bec0150032005c836884d006a204442a46eb8dc208fc2b485670a9e1df437386e50056291c3e1402b8dca14a45f38d351f7e235c0158d33176e20ac27246e18ad2159c2c689650dd511a637084690db51bae3a980150032005c1a888b0847f15a42b386e50b16153c8ce88670d4e1bac4ff874f0c9e08fa375c8670dd627ec35389f315122784946840510be218c5948839149e108431783e724ca49d454046eb96fe112a1dec6b5077a28144fb84b113aa153c3758faf14491bae50285690ace072c13e89d513ee12c44c3891912a6153c7e08a2312ca1d3c50f8855135645a44f386eb138108fe3a3823f0e491bae18b8f8d059e12c48678c730dd621cc3fb840107223aa473d898892cb0ea42254867802a00648af477d94123e7c891922c88971d4c97c43bd8d6a153c2258b15077a27448cc89d90efa35844ef477d93ba153c2b385690e9e402c60d92dd1a3a470a259c365228240b21dec6b5162a2594167844b0a9e1df489f886713c628244bf8a0f1222252c25486731c163ebc1b283931b5a239447388e909660c1c3fd8c8b1a0e33a49698c8d0ba2129494d82e90b0e0ef40db872290cf219c08184b11f5e059c6d6830690cf361c751867316151df635a8b1512ca0b3c225854f0ace15a43be886714122834892874f06ca45a44f189bd09520ae418b83a90e8e19a458486c7114e1fec3e384c105dd219e25882cf065e1f0c3a791691fbe461c20292df1a3e219c334877b0e8e0e341d48e4f19a1461e258918507521d1c55591869fbf460c63947c3883628c460389ef24b60ea4202885f10c63a7c3e18b291072166c9008fad07ce233c7ef51878622039440f885f1dd9461600a8019002e227a3bec6b5089615a42b38b1512ca0b3c2a7915d0e9e3c741b1877d134e069c18c8be516c2450440a92948efb12c43a782cf228240b48c2877d17c9461625882cf126e23f4836899f230a3e3413e82b90cd6433c37588a30fee0e44363897d1c0540b616789af205a2f9429287f70e4a193c2dc5185a0da306c4d6515d9252265c5068a3112c621544d949658a9e27ec4b28a011c1623945c6cb8d13c1259622589ff13e6153c3a7915d15122784202916913760ae470a833919ba19a4335874713f20ea43278964a2d30cc46bf515f802e22e28aec74f06ca26940d3914113764a6440c881b1a0e33a42c185250e4a18bc3278c650cd627e28a0c32d0a161c2258ac6b50896) (ReplayFast.packedGroup 6 0xe84606859d1686010a3bcc525077e0f141b1857f0ef21caa42cc315062e0c3c0f589c0905f06842c384a913cd208620089e687d312c42728f8d130e254c48c898920ba1e5431a87a9105e1b144cc84a909963f6420641078de200ac083879b0cd21fbc1f4882116360ddc29484b11562153c2b385690c3e4b3c38a918310b2235a30fc09719960b6430f4b1b8de200ac29484b1167234cc53d89231e524bc459c8bb71e5e19d433b866916962c6c2734b4b86ee29240d08d6b030221d443f8b290ef62fbc6594b398cd221dc46b8cb30d76160458dc54f15612086334882114624b3c3a98ab7047a15a460348218cd219ac515859b05b20e8c7d6895d1aee22da1f4c7ef0de200ac083879b07d2208458d8a331336259c29484b114de235c46d8d33176e33a43b089231e523c9c6b583e7161627c451684050d0229242744b1b8d0e1a2443dc5530a5212c45f38bfb11ae236c6998bb719d23ca479785971ad6388452448218de200ac083879b147209848e743e98d7219dc33a86730eb24c8c4108d330ff6248c4da85291e521d842588ca11336259c49689f1190e14c41f491690aaa2d2c4e5482191ae29ba3cdc669106e36b44108a332492166c327879a904336b4334866b0ce6406c11f859b0f37189431391fb0482092454044b3a1f235f210cc2d9065a0c34077832d096607b416c830d21d630340788ba9024645b40b3cff70499041e378802b0f3636b40b3810711ae229c3f78219159e27247378a310bfa21ea3cdc1670fde041c47288d7114e1bc4015879b163620842548c370d8e0ae44e54b1b986e29be5678a38948f0ddc73a479b820e23943cd4821906e28cc8c58d2b0e762eec51341678fde041c47288d70432059c2858809865a378a0b3c6f100560cc40b384b1080a2024445882109d2039459e43cf89520f3a0b3cc3702061bc401582d9181a2ea42c581671ca620dc567918e84331bc4015810711ae239410c879b986e27c2259c2d906150f3e82e86c6843336b491a41658d724b3c3a98219047a248c5c68c06820f322c3f78165020e2edc378802b148e1e6c60c83cf080a36ec2ea80e503be32321e7c79b09622edc7978d3316763284645876914f61f744dc84b325e20c5c15c83fd0a4e0f3c1f78a6f09951da62038b1a87df1dfc3c2804d03a6083a1e7cc8b0ff60f3c1f78b7f10520b4c4be80608967322c4dc83fd05720c5c2588bb71e5e34cc59d87dd098e3ca41e78b7f09661d7c3b4805903421dfc3d5804d01d6083482a898c8f3712c45db8f2f1a662cec64587b101a20c640d38bf502122ce4087852701ce0f3c3cd92df163a154c4e5479b8f360ff470e4c199a66319c2588bb71e5e2cec4da896b133e154c69a4a4799162edc378802b148e10146dd8c730ba9291e378802b0fde041c6458bb705b227c45d4859718e618823cdc04f242a0fba259c75f104a387479584a719d622b2083c6f1005636b43f7879b148e27240838c8b176e0b641d1832f061a37d44f7410799160ff44b189290f6234cc4d9810724f203440d381090a4e0f3c58e84b2948f322c3d88a47066220244f74a479366042407282d907460cb4186479b82ca1e6c3f74809880a17540ef8cee8f3734cc2948f2909622edc797876112461e6c65086f10056322c4048d43079e291c5bf84050baa077c1978cee96ff38741fe89b8948f322c1e787fb133e25ac1fe875f1c3a1e145d686e712f90f3e20383cf0b9d20263788809005503be60680ef02452026645832d19de30340ef8fb0843326bc9678753047a2e3483641658fde08645db84b110122dfc5db8164901334cc1bb85290ec20f9c4048b0b1466291c38a4b0b8bfa06a2404cc8b1a7d0866378802b1b5a2c2c64587ef0432306451885fd10124a3a60ccc8b176e34cc3b083e718320b641d1832f061a460c0728c9c983317f43da8753047a1c1c60c858b0dda16742cf8bad113e05046404c198b8216f474488bd171e46f416f813906c10866378802b161634cc3f78b3b1b5a1ec410c8a3113664b3c3a98109047a039460383a3027e1ad210ccc8b1a6614a449187611e5226bc4b5899f07ce17f4967875307fa06a411e89ad20da1634829817104312c2e58587ef176e12c460c8b7f906e462c5bf4c19976e12c40b28601191634cc25885290ec20f9c69f859b035230645194d3f97ce234457e8c3713e22ebc5164c678a52248c58489b496171fbc378802b1b5a2c2a5c6c56916470e9c3a44b0b8c02322c5db8d3309622c2c08191690ea62cec7978a311d7e460c4f583770b9e162c3738b2296172c2c7788a30961734cc4918ef1135d1fbe378802b13ee34fc5c688a711ca319c69f8c37140236b43f78b0a971b1bc401589f71a7e2e34378802b13ee319e3358d60971b1bc401589f71a7e319c5c68a0098cf34fc6d689ff0fde319c6f44e178a5e14b482e4e0786ee0f1c40a88191652341c65985790d89319e1bb8c6713760c5c15c8c651c0e22942bd8d0e98cf18046ab89e11512166c2028ba518cd381e3608d1b078d37a66458bb71e1227823f7c9ff0c5e18c44fc859b1056374c3f7889310cd36b63a78d879e3a085e10b90f89a8718ec253852d198934fe4fd883713fe34fc50085531a86235c4728be7149e30dc292862f17a2490c2cd86ad1f5a3fe26a1c9fb1a7e350c1308bd09a87))) (q (q (ReplayFast.packedGroup 6 0x31ce00f8e8898c72a3412182391bf2022a3f7c2d9181a2d2c2ce81410fde427a62bc2d9065a30f4050830c8fdf111c7fb87ee842f085c3944bd1961616f42318074969745fc16c8c0d0b3a364a59cc02307812c2e2e082770b7929be449813f189e4adc0444893811e02440c548378662378a3f7c071071503b61d18748801b03b40328563001a45fc6d68563074630346278d9f0b3a01123e4cbd113ed199e48e8957131629d2237c46f0ccd1eb6022804109fd1e6e07b832f0f3639f2375c3ad23b9182616081ed044d038e3048a2280cb03b403280e30bfa20dc37587c900ca46b407689510f5a14145a547c998d24c843d6cc631c1e0c644d24661a2c60d7a278c6e30db20a6c162406581c6198427880ed00ca28e450087ef136a2e0c537406596161f24071866109e203b416c8c0d00ca27dc4fc89a5137627fc19181a706ee20741c687ad028203f459c86b48f5b16742cf88b880cb13c403280ed0b1614a46338be7135626b446b867d191616742cf85cf18ae0fec6cf406585b203b44e489ef239e26cc18b80490b3a167c44988b70f5a050407e8b3915fa019435a47c981c61f240764c678a52393262bc5650ac20b648368b3911312c2e07684f10fdd298616f8f9a89e3038c076883709e1224e4d981a721711f262cd8b0b0c8e47ec6a08d310a4614849448bd889e30b641968c0d16e616742cf8779028203f435780c50742224c5a185611b95067e3e481d481c713c4071800d0a9e03b46338505033e03b4633850509e229840718c5698cf13c44a88a6101c600342a780ed1696067c62bd1ad0b361bbc166922f000a4afa619c759183129862788a6101da038c006854f186614140cf4c3389e2254453080e3001a153c0768b4b033f067c5128a011466272c4da89f1203601240d380d11cde22bc3db8c32833f067c92492c911ce341c0028b71939a39bc4db4b4b81ee0cbc090ce39024113c619680ed01c600342b285611012141427880510c022a040f68b7106212a0604b911894c3038c076800d0ac2166c32783070dde4a4c19c82db0a22170c54082751b5d134e126835c81c70b640768a610a0a0984606859d0b3e134c0a080fd018a2d2c0b580e298330cb46bf4bfb8a4634dc28e4befa4de45aa5eacbc91cbe161a5ddcbc91cbe16225bfc5610aca47625b9c2d9073e315a5b7c72b08e243e25a5c141151a427c2b084f1088e031403880e2916714fc53f8bd91666076c2e244d3916200844598881011a022c0448899113e134c0d384a90a9e161c5b98d8e94c330342cf859d0dda09840768df1028229842b08565002a202459cc1410fde03f41cf80c506b605a40714b1b96de0422530c4f709f229842478522961310dc87c49998a7e29fc599889092eb13dc1a2851891db0a6c113489385c203f41cf83a1012e0c3a417c2790715208607b8bd48fdf0b6459080f7065e39f42b085bb01291e6e050830e8ef30104021830e8e330fcc2de451588821482259cb8d0c3d0fa65e492b8865305ec10cc1870c3d05ee4158017237a224a0b2c17b00e9046e038806f0ccd04564fb89fb1aae27fa083c5c301df021c2df40ed8de200ac08389f301da36b47cf8dad141a0ddc1d180ef1bb21c542fe875311ae3854699816481df20ac0178893224903b60838a050de200ac50780ed01de19a46fd8673141217f458586471b8e3b52077ca0d13e63e7c5f388d71a66248c4d388d115fa1ccc39a854f071a313c16c832f0a2a0c32076c107106e2824378802b140a1e6c507811b022a281c07682b1072a37444738d071f96278a076c9f3106e282419485570ab20b644a5897f0f2a1ea410c8d330f62322c79480ed0212269c1978c2703be03bc18742198ab220dc504894b1222205c45388e51ba20e3410c89bd062e0ae436086c70c6a15f4701837525290ca66c7911d11d1045616c859b0c9e257408a88ed12ea29fa08dc8371412283c50289f3129625fc48886f100561494293852b022a281c08d83e90ab2155c2bc857b20ba0ca452583951ba2239c4758d070ef61b147cb83c2865314942a78a8d0af615e4699858d129625fc48888231d72094c1b986351bf21b1445d88a5115e06b43c9877b1e3223341e387c706520b8c26543e9922225fc4a589f30a56149c6c783e90966239c68383cf13c512ce0d08d8f11d233a42c384a913c50fa64f1858d1fb5046e2958527114e23946c78dd10ab2155c2bc83951496417475c86350d89045616c859b0c9e25746d78fad23be4a72083c6f100561fbc08383e91b5a288c81b83770e2a235c46d8d3319d232a408a8a1f096619a45588d9d13cd04562fe87b5259e1d4c383823d022a046c0e58569074e3602259c1070de200ac3f783e90d7236b45118377206e261c4a9891909620e8c2598a1d19be4aec31888d911b61c646838ce901a6279c6b58c8f09520fb42a8905d0d8912ce415802f1126072a1f4c4b10de200ac51283e90966288c81b8be711a22bf45a38b7b052221ea259c669106e49242cd864f0c4a189c21d824109650fa651283e9144640dc58443e9944a20dc50f85531f1a261c4a9891909620b645d48a1d1876239447388e911d634cc5db8d0719d21dec2cb84e520d60394410882f20ba0fa413e83950ef231847948c8f1c3e3f6442cc2d11c391de616c85250ef20c5442c830f061a) (ReplayFast.packedGroup 6 0x9cc0c38f9d13ba166c66e8fad06ca22dc47983f5121e0cb44ac4273847a1d3c0218753146227bc2548a23141a10145159239167e19ac2c68c8b07ce40044538cdd008e39bc4e48601065a08664ac8272808708f43a9874f07d208647ce859b19ba1bbc7d68043065a1bfc17b87031d1200bc045915311c2008443e889907ce4c1c25482b90b963b32021ccdd00a20fa42cd8fad1f3a08f43a78219008611943a0873d129a24d2232c23d0ea6166c37782cd1f5a3e743a78219133a0f9c1fa893511c2008443e889910de0e3439f84a91d9a4bd441a4043847a1d4c300895904e60fd40458043223108661d1882b14c200bc10c43e99f3208f43f78cdd0ea611942b385690e820fa437e870112b247743108fad1d120fd40454621847a1d4c66e84650fde0fa438089590ace15a43a091dd0a9e3e642c586ed191a025418580f10172077c485852517ce235c46c88db1916341c6748bbb0c42287c50491830ba518863108c8f13cd1886335862087d30ddc7cc8a81062a0cb466a83e709aa0fd426c852517ce235c46c88dd14f6341c3bd83e91372162c2c68fad11012a061bb8de30e160ce466a899f86320c5c4cf4465847a1d4c1bb8f990fde3374028811f08ca1c045cd8b0304e601cc585858b0dda167404a877901e2143c28e8f47085614943a68be7071a236c46e8ce90ef62eec5408ddf135d2a063188a80973708f43a98cdd0fde11941f383f5099e4594938851909e60e3421586ef0b162f244ec89af173620547d24bc9950218c450e89d7140e27a472f8b9b080a20d421042739606076c11482730b892a0652788d911ba2ca444a877b1792184c4668669110e468a232c11f06ee3e643858315065a11947d6858b19aa0f9c26a84d90a4a2f9c46b88d911ba29ec683877b07d226e668f86311372279c2548a809a3f28244f59183135e3e544e249b99d3619ac4dc89bc99ab135c26d8525018e2f9c81588d7059e322c8e1446588ca01bc039914707ea4c4a3f7c23d0e9e0e8c16c8cd50282313c54c85671aaa1fba66ec23d0a0e0cbc385833909ae136c06b8cd5023e159c2b487410a22106c8ee8849248d33561d18b4a8c4318845048d5b13c52f2648e89571316281c4f48bc9110525662b385690e8247740f6831106160b744ac4cb18ace15a400c4187905629840c388ed180d2a0650f883b138123b62b386a5088246ec29185a723e100fe00a8019007d061e0488186910712a443a88a5204e161c2c48c2b0aaa385a276c66b1af5119660590e324250d465408aab11d908f660c8465183608f45c683a3005e187a11ec465183638ac11e8ebd06a213b43a48747005e153c2b486692016301c0e5801519a200648369125002e0d9c01082b9118a205c7ac918489db306c1d584ed0e8a047c3528707002a0bdc6a48cfe89db0eac1c685670e86402c603906d1f4a0b3c40a859b25e912ce20284a919b90d462b19064847b11945ca8569047a4bcc1a8846588ca159c3a483a308ca159c55d823d0e8a124c28c8523024e149404880930e922ae49148669071a047c383832d1d2e12cc51889c913de48e44418e6e89673d948d4446589da119435887450e8e15a400c8015002e22c4010861f071a3af48058c071c560d9c318906d2122377a232c4b31c561192259d2311d4d11965f184ed211612cc65887490e8e11942a785691b2219a40e58015002e41b46039185224a33441b383231162204401a884d034e10142c68f031a3e330c3fb84b9096e14bc2968f3c99630e341d591492366072c00a906d180e44948058cd1064622c44088035109a3b3c0d383670b1a205c40a881b059e1fec3e38b2919d224f486a8db1096e436479e44ed92ca13b252dc5b1010d13b680e8e2b14b6023c33482a7155613b43a4856312b232c4188808b065a1c0e1fa8e890e06451a52dc08f0cd20a9c55584ed0e92158c376906689db13b47d6490ba54e1372276cc190dda162c75e87490ac6153c85780e51216288c51589ef09da2832485c90b143e27ac51384ed1411242e4858a5b19aa270252dca5b0c6226e252dc9e917aa3d6443b49b994b637244dc4ed58ace2dda75fcdfb1a7e148a751c6a320ed35c620b8d4087f32b0c74481dd00e60fe25b6c1f1065a2db46b84e9793b226dc4eb909913b939d669f83df1a81398e351862c9cb30114021808b1afa17b42d086b289a704fc1d38569011e14746dd853309a523de00f8017082e1aac47b4e43874a398a713d29913f523ce4e488f313dd104635484110bcd387603186dc951736b46ee8a8a9c370a745c84e0f811e0224170816697bb2f7400b4ccd999a1cca6fdc4950932179a0b3c16706c10a5e14d82970bd137d614e82a10bd137a66e489ca9aaf355c4fd4ddb827e2fea6ebc2410c9a189a6e5c9eb0cda27a2637c14118de2a326ddcddd0a3936b60388dda98df4c2c6374d9d8be600326c9cd4101422ae42f44d818cc2375a6bfc2a70d65078e30981e30e6935f602180450bd535de249848f1891358600c80170f590a962f585e7054a1aca6abc66d13f1350e1968de09a8317ac55585e69a7f124c24785e69a6f17a424b85ea9a6b0034698c5991819337e1d383a50c3d315e6548ccb18ad32a61968b728c2b163430a4c9d886e11c2646c59d0b3e022a640c59d0b3e02325c8c2e117212f0e39b8bc30e25)) (q (ReplayFast.packedGroup 6 0x45c121804304d60ce41fa9165023615a42b3875d0605046e6f582bd0236167c9344303818602fc6ea426b822e137492f856704d6007c2cf84470dde118c686426b89ba158c02184d70a1a035c06d8111022e497c121815704420af4181859d17a218141d487c28487045c021856302ae41e4286824307ce09ac4f68a0b145228bc5548a2084d7010c2b1811720f2143412183f507ce055c1358f990bb109ae0218563022e41e4286824322ca049c1fb83e702063af439e87410ad2159c2a78157097a02a40618137002a1bbc59980750b161cac1b1826b04e20aa40ef8437210a0f9450e8a0713d2397c64c4437943e28248c18a5f0ba50f9652f81df059e0c6c37b88c111922d84402881f19d20bbc5718341046229c44a98a051e4a3054720424389ba497c06d80d723ae2ccc2ce859f0e56357c85641178ad2159c2b1815708ea045c19c8eb507ea0fdc8b2909f027201d415e82df03b2005c12191bd0b3e16fc4178358857b22c401088bb113e22048d388b6844328a45178a350c62062a08bc4dd0ac6010c26b850d01ae11d40ab917f022e0c0c68b4117a2fe13742b1804309ae143406b811701b604640ab8567083615a41d2808b191a0f9421b8bd10eba01d4302874703b60af45558220860715a42b385631962072c181912488eb12bc2b1815700863af43a0917f08ea0f9c75a83f5213e176645880211176227c554888088eb137426b850d01b6035c59989b916de2a8c045851702cd0c0e95a9184831727b45058a29145e237c510415782ae158c0c58d9706060bfc2ef85d90be24c0c26784748bc33e944ee45df82ae062c18185630da217666cb85a114aa14748d8818f19ae364a181c69f0b42158c72191bb152241ba0c5c1570ac616640c586950be2361457485e11b25062e2cc81570ac60c0c35486ab0316176487185390bbe3114585850f099e13e22efc1570606158c2ef913309fd17662cc86ef0a3214749368cdd01864a8c89b90ca83171664377856322fe0b843d683f5126a062c29c8ab68607055c2b185d9060636142cc86ef0ac6146428e8bc92362063c061906f19ae243a2ecc5630086176455285390315061e2b18093082a2f1c0c345d98ac6390c0218a91154a43a429c89588317158c28e85190086390c546813f174e1eb42ec80170d522a920abc1570d3e16840c588ef0a761b5c36892fd23a6230a477c1571a62062c6cb82ff0d3e168452a91b1082e230e66b85e68317055c542869f0b4234c42b3856911de062c4a684172502335c05e84dc8da31a7c181c7450086267214fc69f0b420a7c221841710a6028414e90150da2189a14fc5a11cc6258414f901482af230c0ab85990dde2ec434a874d060617a25d8cbb10b321bbc0ab88c31a62311428c85230a76438c69c8b0b07ea454a622c5991a7e32942de811b17a12ec62cc8157118634c429c851919aa34fc65247ef8e921a543ae45e181221fba182c5a30b4a0222178c31b15d9055e4618d31008616642f885f50dde0b3466b85e10a4a14ec87185370a72094c4708d1f0cd21aa46228171060a18bc2e181cf02ae28a451786311469055e37988c1118e23245948b611a0e33a45f38929132e258c5188a0d13de28ac4e48c8f0952129418f82f105da154436381571c6d0c165d886f30609347e0218aa48bc3335c4618d31008646c495184dd09ae1d342f0850d023244f266ec01f03823c8423185c299af16dc0434cd58a3a4a8c09991d697931464049808f194a4a8a5d8c8c1118e2ca46838711146230b44f748e18d562a92461c8c30be2062a381c8c111922ca4674921b17ce38844948963141a160c2c08d6b034a128c72b41ef8d5607bc2f487030bd9062e2b3856911ee16640c583f511c1230e021854f1186149429c8bc913da28a45178a35191e18c45d84bc997f22eee518890b992a27ba461c5670ad223dc4858cb1230a005401088b10952230c5cdc5991611230e0218d170ace15a4334873d1d7a301c31888c29217166435585670ad234c43778b9b082e242c9404b9b87ea13747c483df24bd2e365948805149e2cfe78689dc921702f4061890a9613159c2b480a6956f010c00c875d1719176655186ef0b4a1764856874d08c645da551c2df03112a0660a8d8293732ccc3958b0916dd267629c875c926716641fa917f12661bba4acc519151a243a208c5a3082124d62cc917f0b7a2c2c3778ef91bf224ce1708d7c921f34fc2d286d4860b27b45178d2f1469086687185370a2608e415f84ad1c3a0d720c5c5690ace166458585c111c235040ee8cb1158207bc8ab4043808608642b18ac71fd21054209818b11e62a141828d9691e7143c2238bfb00e2335a0c5c0430ac63fa420984150a0245e40c58c6f1be1062e0218a850d3e1684530882b05c223b44998cb1031523862b385691ae122660d283c09107069c59488828fdf1d340c78bfb0a461cfe1ef89548e07168c20b46218d2a2ada2e5d0e307ea486210cc04304e60864197832d0b3217cc7d687031af91196045861e85ef3b545c683e90c3d0866021827305ee01442cc85f31f5a35f438383f504323a221f4c3a922010bde02185071dd509ce16d8aa2830f061c67f423d83e244620c3cba71aee42b2021c0430ac63fa42809065074630341f09262808708f43a9874f0086288c50689ef080a) (ReplayFast.packedGroup 6 0x23247b98aed176a33a47928f5701aa1e743c8867508123c0a0c5c4bd0a72497c51e83e70206050c386841b0de6230446388cb16c220e43bd92f10316252c8928a0913a209f42548c9506361084214836b06d2100c3b8879510d61e0429a804b08b6305a0c5cf9d0de622fc5da88c7111214e429084051ad22fb407286e50ba6077c18980c311aa06220a1c953130e279c5028a1f13aa0c6c0e584a906ca2f5c167827d192a3dcc57688c7117e056441c8bb508423d5c2008ec082471cf43a085390ad220ac5a18a61196206243778c7b0c46195431489030a4102ee85b81e4807f050c02180bb031628d44f6803f02ae048c8f489db0222140c1b389b1043214948718253034e276c1b3899312be24945f382cf0632236c46e902b19d21dec06785891f4a0da424f84a31c890866021815723d2140c4d885190a3a0d1409384ff031a02fc88d8d85071a475475d8dde8247050c0c5803f04da048c0ab85190a3a2a341a2813f09fe446c5584143808602ec10c89db02ae062c11086b9141628a451a8a210b1a27b44c9895f124a00fc16781430a4a438c5f3893904a6235c46888db11ba12dc25c8c8b100633a43bd8d6b080a16345d685d30cd21a0433f898d0e9a02043c5838d0fea1efc15d91388287010c05d821913b60b3c0c58387146a0d9c0ab82210022282c5148a210b1a27b44c98925007e12f428c851d024e0af4296852f04ee135422f83f5194a49b426c8091090e1434081821f028634e403a8b8f003602a412986dd0f1209bc16187a1138e0d4c06a831722aa0bbc1c687f71006475210fc04302ae02ec0c5803f0a3a088400882770a3204dc10f42bd93b60b3c1b3899312be24945f3893911a2236c25b84b9100633a480691d51ad608bc11887631ec2292c24f8580843302ec02181570316088401f82190247048c87142198176010c0ab818b044200fc28e813f18721f0434d8ab0831702ec01f8157008614e455d87510a3a14641a2818b12ea13fc281818d017e086496c821f9f32476a10cc5390a321474558926d1ada28f20c5c9ed144228bc514866b095216344c9895f1416062c2028de50c6a18cc800888b19162b6c67488a708423f2c73783e70562392451e8587204e35b42aa81031ae904463ae821e817702ec29c821909be438c1298525007e055c397811123d2140c5fc8929132e27bc4ee89b306ca0b3c18d8bf1034e31e457688c91196033c674877b0b120da423c84a32162157a091c3a3024509b6021875d01d9086605d85390222055c292815f97f2288c4948997141a27bc51589dd0b1a2f5c20288c1118e232c444877b175e174c3408302822302ec8718111074600fc091c2d915623fdc34e869b027e187a088c043017614e43ae83a3007e1d2205dc03f02ae146428e83450176044427f80bf031a332c7cc86d48223010c091815f007e1464652848707b649b4088825102ae004428e812724e20e3427986ef0b621b74155831b0dee23044658b29100a1dec59f8be7171a1c3c1df41d9927a336c565415f808604440ab801107ca048e0ab80430222004401f851d0272048c90892c7171e05762cf81d90b7d048e01f85190176147409f8ba702722a340ab8043022200445c784dd09ae2f442e28d6d02321bb409192fb061d044605d8157007e14641a2851d022213fc05f818d19961b545d392231541044601f8519008604440ae926d154905760ab803f02ba047c02183e482bb055c0888043017600fc28c851d151a04fc5d382bd002e124c5524111808600fc28e81270a32055c088811f07ca49b41dc411d900a3c3208bcb3300ea1cac13a85be822300fc05d851d0a32055c5468139027e2e9c551811107462e9c1ac90f90866072c8929185002e4ad2088c34f15661caa05dc0bb007e14640498ca5011e30e495140bb808602ec3ae803f0a32024c652808f25460e943a440bb812600fc28c8ca5011e147451e8e3b2546057c05d80dd0232023c0498ab1155633ba01fc567007e14dc25690e30a4a045c128804302ae158c2b48011023a1f044f68a0b145228d4510869d057e0444202858d08d21b744ed83670e8218bc13687170552341446b411d822e055c01f90e304a6149412885630a9e047413e87030de504762b485670ac6153c65881cb224a00548c28017180e10144588811006a213437988bf11922d447818ce91b0619fc3408d6b0f2104462b3869d074a086201fc1170ad2159c2b181570086004401f87c104ee45941fa83f7095a11d45c781371f3222d201fc11702ae010c008811104a2158c1f284d522ca0fd41fb84d90a1a040c2b485670ac6153c2ec81cb224a00548c280171996402c01f8c0702ba35a420288b1006a213408e83670de60c5445f8f73176a3c0c5f6867f0d0212e452445d98ace12b42b1854f08ea18bc13e90ef08c911d634e86dd057e01d409b8c8d24d2022a232ca231252265c50689ef14562774202858d086f2f5c46088c7117e232c4448f030ef60c0c2e943e589ba135c92f850d01b6035c5e8859d0b3e4ac443743038cfe3f5a13bc4dd09ae143406d80d7171e434c2de426b89d63ab42e941118ad2159c0888eb5213e0fd48bf84648223158c02184dd09ae143408881191679090e161822904ee1b7208bc0430ac6055c08b85250a7237b4110411b86da288a08bc1570ac6)))) (q (q (ReplayFast.packedGroup 6 0x3be08a80ef14fe07bc2cc86ab1a9507be2cc86650d56335c2fa85c304ea22f41378f1d0e824b8a0f2ca8913f5045607785670ac615a435581e5022a1d0415185991e3a4564377834d082e0f7c29041e58d56159c2b1856911ee07bc2cc85e723a63a2208ac5670ac615a447b86ab0086335c2fa859923ae01bc12782cb25c5010e2b485670ac6153c01f83a500861cf43558aab022a0d4c10b4115822a08848df831b05b20c4c6ec86f701ca31c2021c3a5007e158c2b3854f0e8e1d741a9804306520dbc00e814105c22e4484f8447254e08ac21584630dde162c2e281e511790dbe6468c0c86a729fc2898aa68653010c1d285670ac60ca400e8b91082e0a742f64329808602ac6a54043874a010c8bf83a5095e00fc2b1854f0652021c87d8471193a10ac28b808b22da0b8411586ef0b16166430281e583fa07944f68a29145e3e044fe41e58de6230446388bf0f2622245da92e1069e07940728eed255e185a1a7c9f313f627846f289f686530e943a3871f244a2cca181ca73071e3d8214ac6d3052a189a15fc9db146a26c45f389071f490af60bd852284ef1a7494341f3875207cc16d831284db05643b7884b21e5099e353928684a31af410fcc1113410866048844119fd07961d4914a83b302f40c4417b891e0f7c5fd4179874a31fa0bacc6320a1055e1d3813f1fed046e08d89d4827b115c2288580820b433c4ee40ef8eba0fa2055c5a30b4a022a021c75d0e8d00fe01f80430d1e055c0558175023e05e2021c04301de05d40ab80ab023e00fc082808f0b3604f429d90e3200a057458585bf07ea076c45a81fb210504f685585190a3a10ec099813d00ea40140ae88b4820b00fc2cd810514aa1a942d790e2820b055c02180ef02ea02ac08f803f0f821a9c082417581de02ac01f80431d5e20ac0bd817512d21f02077c0ef03b2055c0218011007e1a3c0bcc59b0c8e05e474185bf0c4e1b740df82c11179076601f80ab19c9062e2cd8b0a82f71a942208abf11d9048e5fe8b990b7903be02180ab02f603bc3ae86f311822ca4091818b17ce149428e818f0e91062e055817b01de010c3ae836f007d048e0ab80ab024605ec077803f03161a9408f80152016301c67f8bd7063618744608b2916c207620c5c17b01de010c0558aa481df055c055811f007e14e40778f9d1bdd05ee01f80ab1d5e05d4091817b0d4a0ca20bdc043007e02ac75781750eba0e8c3a541758a72195c8ff41238086055c055803f1056047c353808f020b2a94077c53925b20fdc9208f04817708ac95040ab808600fc2b380bb0d1e055c00880ab1a2e3d3c1288a3502ea158c2a78011144227b4505840504ee0f9c4ed82cf06ce27b40088647020a1ff440c887911b22f9c07784210b0e20d42cd81d9076a4bd2082c8390842126c36e8295175503be24d857f0dba2dd415589c7062e0f1a055c12307ce00fc2b380bb02ae010c00882510d72158c20d85690a9e03bc46a817b020a062c8058015230a005c8929307109a204401a84051ad22f5c18d82cf1b8a2bb405588c1118e22fc46488cb16a22ca45b08839176a33a43bd87f91be6300c2108f2d1d1a098c2bf8f3d0fe5062e303827d031624244bb89e3139a2f5c18d8365059e230445f8b5111e23dcc3fc8b2916c220145da921b18060bbc29682631eae1e343b787ed0f7e3df4095900c83171a3c37988c710724bc4465877b119233a44608b61165223c413e8e8d031624444a589d106e2300c18d826306d229cc525849f080610820c5c62f0de6232c3bd88c71072230459484050842126c5f386dd0e1e15fc155831b078d04164cb896313de283460389dd080a35a413e8bd706360d941678aed118e3dcc05588390842109424f8105149105ee48c8953130e279c5028a2313aa046c0e5817b17ae18bc46088bf11922d443fc902916c220145da8ce90116300c7968e8d0152098c3c287b923221d7a0bdd0ef144503be2b485670ac6153c4158cb101dd048e01f856701761a3c0ab8043002205d41288563083615a42a788cf01de048a0bac53b21c614dc2888dc1095a18a413386dc824700441f240ef905605ec00a9185039644946039019109a204401a840517ae0c6c1bb88c1118e22fc5a88b6111122ed41768bed0dca37142e98263035e2a0205dc0430ac6055c2b3841b0a9e00fc05d895f132627b468b8a21141628bc13e882b0d4e1014254812308420f9c07781438eba306a091c4a9080a20cc41c8bb51e0621e45f684eb0cea161c25c8175034e2922077c539147a38ec467925f0a1a10ec06b80db0116295c77040bb8246153c37988c1165202ec0a1852517ce2eea05dc0430246158c0ab803f0ace15a43ae80bb0de6231c41c88c116c20f9c9008c1b11e248fc31781cf0b3603ba0a1c0430ac6444401f81570ace15a402181230eba02ec0a1874709ba036c27141438d4e4ac480540bb8ad2159c2b1854f105605ec6588015230a072c8928c07109a204401a8021080a35a418d8bd7203236942548c95118e22fc46480ab02b214b44448bb51e0633a42728f2d0cea161c37281a10175048e75e803f0086055c2a785630ace15a43a0873d0246050c221859b0c9e1bbc93282dd0311050e29c927d0a1a12f429c925f147a0f9c0818143031627ac4a1897713c627348c286f306360d94167827d117e) (q (ReplayFast.packedGroup 6 0x9dc13583a5006a2ac416c82a102ea2e441c18381211a45fc045400f806a09dc01a8267006a003c02180931a8e4a1a135c035074a447a08ac46d03b601d2007c03502f2137c021803f006a003c08f802b04d604544ec86f3007e16e445f426b811e024c353859b0c9e371c93a904f12560f5208ac03f09be010c08a800f005600d408f826b0de623045b0828d23ce3a4c08a8093006a1dcc1f38ca51b46430a146c03f09be010c842802a84d7047c4ea8a1d096209f437988c1118e22fc4658b611a0e1dec077c953130e246418d82cf06ca0da48678c0315da162c2c98595039e03343b185bf149618bc250866f0d7d003e08a8043011e024c01a800f145e309455582a1144220ac514866b1326257c19a84df04fa1cbc07785550aa202043c8880f04d6271c15c8317051a205445286c7073a3ed2146c9c7062e0ae43358993124a0cd4258872f160e32841ce8cef109e0ccc1b190f902060efc22488170fba322c5d783ee84d728a40fe83bc81df20ac514858d0cd6394c4f6400f806a30941508669022a20ac25880430de6230446388bf160e341c4448bb516763cbc077826b001e289c136cbaf13d5003e25886f3117e2ed479788cb0ef6231c68383a510560cd426f827d011e024c3978f4104da15542a88081101e0b64427839d06c20d8c007828c84db1bcc4638d071e8222243b484b1117e2ed479788c1160e2cec13e858d175e2b542aa8771149620a479590c30af24a6c75c426b930e287450f85550aa23e8c10b89e6849f319473886351c05085e25283ce81df045425886f3117e2ed41d280ef09cd045601a811502f31a7454e411582f2010c01a8267007e27ec08a89fc82f300fc02189f713fa00d410b417582ea05e453f4217807e20ac4fc83a5042e27ec47d89e0842f1a743a8874a8087442c01ac03f0ace15a40218cb1002a005c0228035001a050e2f985991a8100d602185670ad2050c0e58d17002e32c400a884d102200d42b19125007e219c2a7861f201606e61678f8d17ae0c6c1b288c1117e23244658f731f0e2c1c5b08bb519d21dec1778eed1c5e03342048a4901d60e3c3d3825d042d050e0218d17196215a42b38015002e187c8058563224a00fc433814300421a54584831b059e162c5224143996215a42b38015002e025c02288531162187c805803f10ce158c892884d102200d4665854f17361cf43a190af23ba0b3418a86f3148a0d9442a88bf0b2616545768f73176a3d5c7148eec8087010c0a1803f001a168435381f91a25057e01c8a4882a716842fd8ea2828700fc2b1815f02a6010c415802b06de00fc2b1815f008620ac01586f3007e153c2b1827d008620ac0af802b02a6050c0dc824f04d622fc46488cb069e2ed4674877b007a0fec2048eed01ca07cc71082a304fa0c6c4138369149109ae379920d18f225cc49f88c1117e23241a78b07176a33a42048c511dda35ac14f424f944640dc5fc41b9807e153c2b18043105600ac35c827d0ad224344bd894713e627dc4ff89cf0de606e446088c9081210145948b6119d22f9c49e85250a5a18bc9219029117202a41b382cf06362bb4565826304d906e601f8043105627fc2b189f3075215a42a786f31182231c45f824f165222245da862f17ce139481485250dca490c976826a82a7010c2cd815f0372010c01f882b0ac6054c01542a389621bcc45f8bb501523d5c0458bd307ce233a0a9c6f311822d8460181cf0c9e054c78241b9808600fc2b1815f183606e42a7882b00561bcc45f8bb52332274427380e503e6193c9218fad10dd0a7e7ab8a4882bf158c02186a70ad2159c2d0815f03f20a7c2f4415f8086168401f85631056153c0af875d202a0a8c8db88530c5e0fec12786f3141627f44ed8a35096213941b38da90e25093e460834f165227fc49e89ce82bf0ea42b18043202a06e4353856703f23c7c3279243082d011e5038a09107e093a021c567007e010c34e8047001a112c3a985f7053211a2082c367118222fc5a88b29100a2ed43fc893d0c7218dc3c28105103e139416b82d502bd04163dc86e90972305411892a081c7230445f8b2901c61b842c68acf0209092e45f89d5219e162c125415f880e1d7a023c563059600fc13e854f008e00ac1a6835308ca14a40af435380860b2c008869d0ace1d442348299229d0d36486897b13e627e48ce89f7139e27842028436808f0b2c02185630a9e00fc1d2804706a60d345058a2113da28d41bb92df0a5236a438a434d807e010c1a98563069a0dbe1b88bce869b2f5c2b38043069a00fc1a9854f0ac60b2c1d280470022230445f8bb506dd0d361a68c8c86e33e7c42e8a0c86df158c2a784b10b1e496a1a9c3a506a643d2023c9fd13e646744fb89e11ad210145eb80e5118e222402385d28597010c34e85f105950d3e46088bf16522ed4717922c869b007401f83a502820b848a78a8b0cc1010e021803f0653003435585f3059716646a5424f9f3e339c5064221939a305c4db40ef81ca0b6407742179d7229cc229858083df27cc08acec5139d03be3778c8d1c360c4a023c1df16a9010e01f85630a9e142402180ef0056421437988c7117e232441c8889176a16e467492e106360d94167834f022a2bb47c38c950952031c26284c10b0e10a487f819b008e28144d590c11dd904564f3858d25c9) (ReplayFast.packedGroup 6 0x1df2021c011001e00d402183a3005e29bc30f40438022003c01a83a305b200bc6de8c7b0c3e29fc21d813f0a3d0046008800f006a00fc071804300562ac41d182d90e921d7434d87c1027e36ec0234043806a0044088838d007e038c50589fd146a14a4007810510ea35ac51484b11326257c4928be711ae2344699880319423ca402189db07563ac43e0822f046208b42398ef682231fbc3a64043806a010c34a8ab0820b28d401f919313f9038e01f801106de1bcc08284b103320444008803f01c5044608291eb00220664007803502221a542f8874d071a0eac603831b0dee230440285991d7e049c59f41118eba2a945bb81ba820b00440cc803f121a25ec4a389f313fe27e44e7811113ee46745fc852d0a5e0c6c1b386f71b8a041431c830317d1044601f89ff001e00d4088875d0d2a1d341d588670be22fe429285991a7e294a088cb7702221d220ccc03f0022003c01a8ab107461d243ae869b0c3e03be269813f003e2fea023c13f074e0d6a021c0110eba0bda008c011007e003c021802b006a2ac458b81f3008d0046007803501de06640088a0912262a7c8d74199944e244c54f83ab2366452400a88b08023010c077803f006a066454f801113b216e452e401181de00d40218199153e0044558866917ae231c444826c833300442c6803f006a003c0dc84b103a2066448983ab0a8e402a0ccc199192d074655883a312261ac20dcc9fb12262a7c088c3ab10cd004601f89f7143e074425887510022092c5eb40ef808600fc01a86b9043a047c07789f3140e4abc502821713a103be01f8043043a03bc01a800f023e088423981ef049e275c4c586f311822c1c59d88cb0ef62d840888c0306360d940dc8fa306d2073c3b983e7124e149c2bd9062849f12c435c90ff210907be01f8043043a07ba110c6b90d621d341d591b32292402c433801523ce22c2077c0350d72003c1108473007e27dc25889d5023e1bcc46088c7117e232c683877b100a2d8450e895312320c6c127838f01dd08863589259039507ce24982d903e50876021800f0d7200d455886b109260b6401a81f38dde148c0a08c80808f1ac402387c083a34bbc50f41578812055a0bac2b70c6a1b02023c3a70e99010e01a8d21007e011c02189fb141228bc4ec8a27233e05d20ccc3ab236645248e641759242256c4c785c706ca0c6c5eb82cf1cd23dcc46088bf148a3e1c5838b61176a164c2ca89af05de05e406689c50ec63cf43d3882d0a4e03ac6309055161a13a2021c047006a00fc007804313fa282c51489db02ea0b3c1b289c7062e39a40e881990f821aa44438e4f13da205440c84a9100a341c19d883b0c1639ba0ccc9c7062e16647d683ab0e9a19a40cc41d186ca0b3c1c7822f210e393a0ccc17105720d94167895f124a066440b88190ff6341c73d8e030d8d06660b882b90b32257c49283c7118a066c4d880f31ade066445a8133211a2ccc1298e030d8e229c3fd82ed039e041a0baca3f04ee05d456040438636011c01a8d21007e1bdc46088c7117e232c5838b611a0e2ed43bd804313f224744ab898b140e275c60184b11f4621541b489ad02f2270c7278eb703a20e3c5f58e031e4e47120bcca3f03e209dc8a18ac0808700fc02380351a42003c0218171075605d43a6866902f2088437b88cb0ef63a1445f8bb500d205c44638d0711822c1c13582b920d239c410e83c5207e2cec2be857f034e07cc77683eb1eb909ae37b88c1100a26dc1b28f0d20622d3c09380f303360662110c6f7117e2ed403488c71a0e23045b082211ce208741358ae51dca0e3c701426b918e341c5b84221976a01a44db89bd1eb624044b782cf06ca21541c7826a82f31bdc465877b119233a44638d0711822d844868947139e26ec14f817906ca0ae475b8e71071e0bc41e38e030afa3c92021c6f711961dec02184730d521d341c68277053e1bdc45f8bb500d2232c3bd8e85118e341c4608805160e0a8c15c90691c9e39fc1e2903f16760dcc0d0822116e218cc3388a74854726dc7ad8901049d0a7e4e78e4f137509de0f8915680d300f401c8069129509ae86782ef0b26165406687670ec61e543d380eb20a9093e74282cf06ca0da47869135219e2bb405682b10b261654526421d8c6a0ad436041f3993e0aba0bcc2b9071a0e3c19b874d078e19a40d2824e8087166400a80a70cd2010a0bac5990bea266428e81331666471c08b41578aa238ba088c03d007233b44a54047806a003c55882d90d52187c09f815707a9010e00b85990f8200648c28d7100421bcc25485f5118e1dd4668400f807e0ca4021817513b600d40078a0b007e27f40478093250e0ea43538aab1d3a33fc0bc83df15ea039407b89b1059e0d9458d8be4808700d4133803504ee00d40ba803f001e010c02388e1022105e604988f303e6022a023c277008d010e01a817904ce024c047803502ea08741d4928715563a7467f8ca50086047c37988c104d62d844eb8e930ee509ae049808f006a05d410e83a9250e2aac74e8cff194a19a4021811f007e2304463888904d616342e783fb051b29dc57a426b96c227546468e930b8108760ba800f006a00fc4f98a0714122744885811f140a4abc10bc6f3118e222465788cb0ef6341c4608b610b1a252c4bf8911043a0b3c18d83691dc6100c10b4175806a))) (q (q (ReplayFast.packedGroup 6 0x154c1a94201808a2f2c3e041cb8e6a396c8224045a30a0f548928017002a006402280210402072c1de82f1225d080600b801500320114100887d0bf60ef472c4201802e005400c804500420f548928865001e44bc2a982011ce61cca1eacccb012e0f54282906d002e006400a903311720f943bc831105b20e34173886e87cb0f54282906d002e006400a9033117203440228021230a12a44268811065a33440d382b900922c743d987b11a0e20e440b8877185639bc21388c5220e161c86c826505220dd47f243d58032005400b8df087730ef48974045877a0f9483681a7002a005c00c8045206644946658097063244bc1ea832d07d20ee445b8be31aa10fa61ea832d225e0f9483681a71996025c18c8019002e00543aa8701180e37c489283b9800621bc16c8313071a2dec72d8b96808b0ee400b8019002a01140a143e5865e0ef41eac019002e00543bc82d90dd50ef60078d50877300346a84371896e164c40f436f8032005c00a873716f6153c1a9c7ad22490d3e384870b0c061d621a6ca010a5228e219bc4f5032a3502194ca3f082607c42fa85991a6e09dc74e8d7d05b635bc73c922a860b2cac37940e180c605b42d385c308d60f6c07080748607260c007899a85ff39b447442f7857212a402481a70b1221dc43c87dd14f6341c63b84270b9a3f2a178c6732146154c3728cf8842738f420985990be63c3c0de821307f10b5e037854a85ab3b6c312400991fe137c717876100d2357400442cb8e7e0afc69f8c52857f169418280ab011a43a2157c55316f62b4c71742a39e26003c14fc18f13e90a3e04982c48287048c34b814280cf019c087428d904a20a43c8806109064a6a143cff7189a0d6a136c501101109ae2808fd5158d09a60488195049f2e647f440b989b6451c05c801d158e3c0427d424b801a286a110c1bd220908761708aa28433073c17a4217963a0acc0678a7283e70ffc2018a4c83df17ec38341d1a08207c41d985fb022644620e6cd3f088d07260ca81ba80131dc441884b11dda13945248009081906ee2b8800f0aed00c600780308373063c0c384c8831f12c450141878c1e28620bdc2ad071e1e62092c11d01260a6c74186d8823b123474186e2820b3e7493340ef9a6a286a071c00d13a5029e00789d28147028c4ed4047801e18b40e48df71fce024c0479102808709a4827403f8c6e18e43c44035a3220752017c1cf186900461d48748801f00fc01a800f002200340178047014d00be01a8011007e0034310802f1a6a17cc2cc8c450dde14642918043261d011e01f800d0b3217cc2088d3715863eb497d4043807e0044006802f0be631142cc80350a32148c299846f02662e0403a402f806a00443a78749075600bc01f8011001a00d43a78b77028500be01f8011006a1d3c3a4800d14ce0eac5604011806a00440828047008603bc01f802f0d4a110459a8a55043204dc299854d024a3ffa021c0e3007e27f40238a350a5204140088035008638946c2838d023a2bd407b82be823b0044082804301c600fc0238415030e47d2023c0e3020a00fc00880350e1a04749288047088240e420a930921410476071810513b600fc4fe8011006a05ec7128d85071a047457a80f705ce26c208eca9f145e28a4712818f144219ac08f8d85071a276c01f848f081e27b428c85231166049c4e38e6f023a22920bdc0e30022003c01a87c102f6361448986b101fe44ac57a8d6f21063eca071c011006a03bc07181051c4a3614552818715ea367c68541998cba1b720c3c0351c4a36140e88187023e0244007803f091e103c2448cff0a32148c28792230a662f6409b8b8f0dba1714162821b04220c3a0c3c091082a061c2199038824716642f885e681c703bc0088035024638943a280e30882166c7e340e3806a004407781231f32024400780e315d6399c219843d2159038e01a801101de048c0c7811f1c4a1d1454f8473012200fc1fd848f081e33fc28c88b31f5a149438e8bd90b16171437981cf1182231c46488cb01c647045b0888919d21dec2708afb0ba60a3c8988199195e276449093051389066660189d6831f024420a818708662baa091c1f3156104464f38e6f1381041601a80ef002200fc5588497051903be008800f006a03bc021804707560662023c035001e00440218047020a047c01f8306820b00d400780a7008700d4007801101de010c0bd8d850e92041408f86b10d9603fc0918af4820b00d4008800f01de05ec082811082f7064c0c782bd15e9041601a800f002203bc6c289130d6244cc8958af51ade3a7489b40ef802a3582023c47f0cae09041c081cd14da011c6c687ac808700440078035007e31bc023804301de3582023c3a7237a00643d640438022003c01a8d8512261ac4021813f0a4605ec07f8b1e8087332c5608af48023003c01a803f0022010c082802b1b2e1a7c2d08745037206ec0238aa4837300440218035007e0414015800f014d04160218011006a04140dc86a5005e1d143ae81d188821a9401f821914aa148c29981371b823ffa0ddc4410b422af42d7896106ae17a20dcc035001e004401f81050086066417f91b3075634420ccc74d209a1d22082c011020a166c3278dd2820b004401a8043001e00fc053865e81c70a1c4e740a79b2e1a7c2d083ab014d011e32792ff19ae) (ReplayFast.packedGroup 6 0x14e48b283f50e5616c459986ef026e38120c4c53907ea0fdc2cc9105022e1bbc0e281370311037629c800f080614042838389147a0f5c6b68573201e15dc72382e101ba1ddc037835d22fe0932170c53900360b821c4c5390711100e29c84d7159a45946b6832f181a296c3854389a2ca04e41fb8b3321f50b86007814105c22a3480785730aee391c0b34299866207ba10ec3a7002d08062f98e1483d743dc2a0866520f902fe16c83a301da1d1c24c908f0d6242bc150884f06c20e0c05f814483b315ac6ff41d18d4a1a9c00b40c189520ae473788a70fba29ec1004019830604942cd864f016217cc060800d0a9a1d3c37e81d10c9e166c1a280191fa618920e8c4f709f606542b7857509221892060c0b10be614045d480b90be60fd413580c105b640ca058c64f03063c140e880b10a022ea40e081d9043a2b3427940b18b36193c2de80b11e0907462cd864f0b7a3c141fa81d0830709b430081eb0b3a060c3278f050b7a07461f983db03a1060e1368467001a27d4092826d0c0231a4233800d03d6167450883c91426060c37489a913ca285448a894f13060344254866b034e0c6414c85270a560e243d987fd10f20424648858701ca073c2a7872d0b810e26335858d1a0e222444a8ba502ea29c4201878507123aac0da8c088533069c2548d2516d621dc43c87b1174a107c08741838c0231a4136812508ce00340f5859d142628440c189a9034e034418c8a1513ca132c33584a907ce16f431786bf114e1ec4645810f083e32ba0c1cb0710ea216c3db88571a0e1804634826d024a119c00681eb0b3a284c5088a15122a253c4c189a913ca19ac08481a7095234947e58587094a2e942958481030641720f5c26d08ce00345088c190e9e09b4233800d14360cb414c81eb01121abc1c682dd175209b40928467001a492439a88e51916285414c81eb01120b745d481df04da119c0068a7114250a663008c69024a0cb4028822722320a6474f8e9d011111fe3a7847e88cf28fc0f88601082a16646898c6900a2049419682a8858b1c9c6af82c484370e4c4e940c5818a022207cc2cf13bd010607c8040824b1d542fe8659024a1c1c392872702da09c403a846b08ce353c10d84f0877b0ef439241258cb217f43aa87251346308a08ec11d024a16fa2ecc3f50b8500b64e289b7005a270a2e6c5bf0b8a16745ec872a85ff0bfc70545679862306c66c80168a9b15342b345b9832e06ea2dac00d14310b163928e610e4d0496092826f058916be2cc8cf08b270fec51f4571893206ea2b4c59b0c8e39422b3c59b0c9e2b5c392816d00ea09d40708f6c83a3166c315927b117a43e40e88dae8ac739bc6698cfa8a9b19543928aad08d600622a5c2e10111151e24a8195002d145e195913a8a23422c89484bd0c060cb43858b130a02040c02886090632144411482250da60b0c0f58d4f0b7e133c1fb83f50b3601d40448a1b026e4592288c1a714720ddc4f881db03ae1444297852d0a2d144638a88d711b61fec67485831c12438c2884517834e28e41bb899b12ce24b42928a1b0a221ffc5b087fb19d2205446b90271bbe0f1c1c682830a2e277c1b4893d0f22436c3c2451785b22d2c6278ba91bce2d0a288c1cf15960bd44ef80c7181a16d426e450f936a27c451984a900a20c645a889b517e228dc53d87fb13be0db41678acb05de073c06384dd07ce1084202806d144914264ef8809000913ce2cd85bd0b7e49ec45e84e99f86124c31344e3865a166c5308ba91d120b84270c3f50111134e69b85eb220a474c63944c58d221a4c00b44b7873e412a257c2b9107618bc100447994a20eca1f6c38d1a85074623c8d350a8a30643a7871d0eaa14940e88a1b07da26a40d3858310ee21cc3d88afd02121cdc07282d9065a247a1f6ca15135203441f68a110bf612bc26683e71c6112be5838875091f34944f243ed929e260c48a85590aae19cc4f280d10632069c2548d2516d621dc43c83ed1a661fec6838bf3242e0f3a0e8c1d109070cc42828de283a334d42a28c190e9e149414f81d113ea382424141d19a6a151460c874f0eaa149416c8ca913ea07442478d350a8a30643aa8a1483a30cc40e8448f9c1228445018c8713c9120e62f89a888ff2de466f847596f211d223ccd3513e911d63a4910108e315b400b446f9a4a28ca236c0d9011111a68558a8d011111961249172855344640478350848b329c51a41f5802e07d412286a305510cde27d833709ed115e4da866d1359114e6fd8d4088a3168404986a12149023689b85ef011a0282225c5e91a6e1aca046c1971a29022e3368a2e81130224046808b002d10f63888a18886f04cc290441783e217e420b44338d321a5c00b44178b423f72208c00f1429103e0078a1687971d8c78c83cb099510361ab862c881309dc19481f1147e2ae40c9830f0826454a200d0e324310fae39982910e6d0fa62fd800287cb2cdc41c8c771b9e10921eac59b0c9e1c942de83bd88d62d721dcc32d138506ae35e83c682df0eac00b4147828e06ac0b7436f9356287c62389e686a716743774201986a3c1c7664097827a131a00cc64f0b363eda00bc3b9002b01143e086f3117e2bf43978017002a22fc57e873106dd005e6658097255a433439b4015802a08043978ccb012e4ab4866873a802b006400b80150a9e)) (q (ReplayFast.packedGroup 6 0x26a20b1c1a7136504162b3864f002a011c2a290050b3630343778f9d070e0b7404481051d121bfc090813781be051c04783ab01fe384a082c5b707b21c2c17d84fa808f40142cd80470dde140416d82dd128a0fd48194047820a194c2cd8c0d0dde3e7416e808907ea3a2437e80470d4a186420d8848808f011c3a3843f22910416802859b0dde3e744a282dd09c1028e6638a2280c728e49918ad0802b018c329859b002a01160b1802b9f5a3e7404440158c9e018c00a80a3005628d44ed89fd1da226c2015c00f0c9e018c02291ad0b3618bc3278063014600ac2f98045026e48344e789a10e22034446b8d33020a133209bc00f008a0012082c2731d1501163278063001e191c01580a30b36194c2f9810502a6011406c850b0dde1594620915281b31d6456e40a38146005400780632356028c015864f0c8e018c329859b0be603640828d93008a37d414b8e6303ea110c1fc410588821a842068d3681b30b2c00780d923c646b47088553000a48bc90689cd0b1e32da051c0150056003c32780630ca6028c51c8a3513fe41640a9811b020a011208dc44108a1028e327800f0c8e046c0518a368237193c00786470236028c4fe411b8c5e193c031864720be236c67488d11006236468388d71a6640140a4811b145e257c4c989db13da14a42548c8f1e5215642ab81370cf60e64362827f1d6104de52587bb072604ac786411b8c9e003c32380a38eb20a6200ac00f0c9e00ac031859b014628e44ff91ad0bea28fc5be8ea3092e00549908105947e0fec0f8832b08122834157838d0a2d028e327862f00c620fc82f40659a6e0aa2015c00f0c9e191c03190050c5e0084015862f00ca27dc5118e0d02360c12032c0650c5e43ba032c4f3147100ae007802b00ca28e451180a308ce140c09b40a38de2003c51c924f23f1019600781a313be275433980651342482c5f88ff516be23042bc8d0e80cb003c23385030a3d00ae27a8a308043003c32380630ca6166c0158a2f00ca058c7cc8fad004100ae007864f00c6401401580a3001a27f451a8a37144219cc29482448147003c23385070a0627b451b8a2105e2282a015c105001e193c03186530c5e003401589fd146a28dc4ed8a21235626c4339852901a20db466690e10146153c1c6831518821abc8758088820b003c327864700c6194c802862f21c6058c082846509ee14045bf8fbc89ef003c27b8a23144a046c8c691f3178513de00784f723c6277c51c8a0f127a143c46b44f7801e04dc28a851e826f19cc8c78542820b194c0318163001e193c802809309ee10640828573026d152e51c918f14464c8c2a1ca0d13de1db47f141378ca6018c0b1900521c604da28fc9df139a0bc44e841058a0204148b845158ce63664399854f026f147409b8f99011113de317846489eb068c4ec44f38de622fc57e8ec688cb28d451b89db16d228820b5c1370111058e22185ca80c7018c2328d3480c7003c03190050ca218bc0b5846509e628dc4fe8c2111a22bf416c854f02721cdc1c681630a3605b428a44f388ca05ac007864f00c6153c31784f306ee2f0c1a6830489e7401409c838d09e60d8c54944f382d618bc81a4465a00a04e4329846482d7193c3238063200a28c40b58a3488cb438c2908443086312945d4416b8a9e04e40b185150a4a242a0b1c13905b212dc00b8dc3074205b41b0861b086d018e802813900c64adc232816d0a3e11042dd4063a00a04e458c84a50ca6193c23481630112018c0b58d8082c711a4220852302c6050403a84310111129616f854a84331cac2e2836304310f5e208918a86731bb418781c701290b2e1eb83390595048607b832f12a20482233c0db0a76136219cc4110672141c71587591c76285219cc507065e1c2c1eb83391429118e07b826a883f10445194381883e0e0453e85410e49107e39485431b7d100e70589d887af0e2450a85f30402104469a8759060e02aa1c4c507065e3baa1b7cb8705d902c605880aa811b0cbc2828917148210541b78197011a1bb43cd436f8d5e0dba046c5051482105448b81970f362ae416d82dd01190dbe89b84f51add0b860cb8d928597003450a42bf8e1602ac0078bbf0e110a960d2858684e328744f490a3140d07066c781c112e107be516836f146507062a783fb1fd103d628383312081036628280f51e61030e3ac81ee815702ac29e853f14fe049406c800d001e34d42f985990cca16f40ae86ef018637ec15283d917b1030e00780c307b2492c15240c3839a0224061852283130cb482040ab8156036400685991f5902ae06c800d015609c400f81890be61bbc0e08ac284e317cc0c480891f2214642298dfb082606ea0c4c5a30b4a0222055c125001e03640068271015606243958d351abd09c606c8d9c8313049406c800d001e118c2f980ab81561cfc15f81cc81bb104c4aa40ab89261acc790808f015639d206cc125001e12f429c80dd1d7a062471d9081147a141c37e925f085609c4395862f1666199406c8b030a9e15cc8e582cb05c228b45198b1306df27c446f8a2485c3492496488e311d21e4c6748bd51c660dba138c1891c76037451e8ebd0dfa1c7c2e281c582d233da0c4c0dd1d7a14e426a9165159a34ec28386fd0e0203c402883f70312071438f8161070a045c13a827102ba1bb41148094838b) (ReplayFast.packedGroup 6 0x3a242e085bd037a1b2c689408380e6198c04145bb800a34d403745b98cee201a2dbcdc9137915e64d480d113e915de001806e8ae717ec5be421d8d3608743a4456f8cfa428a2b5c3971b65156e1cb8b388a9b425c38a45438a02150a2a2c5010e16150e19780b88a3f003c50944718ad611c228ac6391b1e37447f28970899b133400b450f981a01ba266c3a1058d12762b28561002d123636d848d0d6d114e002806e8813104c20a80ff17ba03f2200c32b01ee11e41d98413026900762ae90c6803700740c6801a803b49840c6801c879b16042c18455181d0e6633a86bb079a127208dcb8b0d0e4122071c5f50061029e196840880df038c2cc85f3139a00244ec84a9014e277c037811b13ba274c10f89d70c6219b4662421f802a00ac02185be8237038c2f9821f02350e2624885b884e721d42cc858e82370c1c266400984e6268400480e30bee3f32004c12513ba038c2fb821f139e01bc2e389730712040c28289d123321664100811b0ea6235c46888db2166277c6998bb719d22dec5a38553072a002208dc12502350e264d08273824a277410f89cf00de393210fc06f120a25cc49f851513420c6413989b7071204944ee8377034e2f9c46b88db11ba1ec4674877b043e377c15685890b062734251821712610e264ec851504e626dc07185f3134201bc4e683059a4a0f9443c427381c616642f9851504e6019609281f104ee0cb4028806484e7038c28a89a100de27740d38be711b633a40c485010b0627442a98398823701bc5f389dc8203064c080406f8a1e273c08d89d901c6274c292806f0b32038a037c5f70dde04d4182806f04e50c165a683db051b137426b8507213909ce377813504e60a341ed83df14a23a22146cf91080214641ec84528237143c4e7852501c6029c4ef851f051a14b44ee89d3015616841c486571f3a23d408d90ab088649f47c883048713038c05389df0a3e0a3429689dd13a602ac2d086ef0a4a0e2228fc52501c6052429789dd13a602ac2d08a570dde0e269218134851b0a344e642eb837a0772146c0e30a1e273c1c4851f0a1e273c25486b901c6268402881a7051a17ec13689d10aa6161c439832d15fa08f461d815313ad0a36254890512e624fc4db8b71009219ec175887f107a13dc213828d07e10bae19180490572069c3db87e30ef6043c5d982eb1189147e28789cf0952149445388ad14f633a428f89a1034e161c2a7855313a242047f483e71e35147e28789cf0a2b0e24071450f81c612f490689d30a1313cc05544f78ab23472279c5f3060d0f9619180490b322cdc1f28e65176511462ad8b4481c7114407141218a0a0482271c3f50835133605589d288a3029c27189b7099a276415c831713aa277c339845116e227743ac88af06ee38ac3bd821e899b273427189b7024a27741bb84f30a0e14044d089d1099a0e62279c12513ba0ddc2fe84e3136e0c5c4ea89cd120a25cc49f87b50e16277c19789a10092069c27984f7035a13344e880b904d60f9c072810d0f5e1ecc3d88b611072055486a905b125e0e5c1ca8a4c899b069c4ea8317120a25cc49f84050aa6408466188d110e6204c297852d204e0f041cb84cc89ef273427189b7009227544828973127e3a241f383f509ea27442028553217a109227ac0fd04d513ce4e689d50b16166c2cf859d0066428c5f789d089c718044ea8809065a306486f8501139a01444e88405014e277c2a984e30dda04d41fa85bd0c5e051c4eb8d8f11be23944ec8c8b0da6362c2eb44e38a0227444ef855313aa273420284e11752275a270cd8f11ca2edc64584eb178a175a266c319149e2e5c86d839514e912de1f380b8890b0cb41a744678a0e1c2a232c6010b7d11464e980218de202ac0108539087f490c21ec1351751106e09a86ee881b155c1cc43d3890a0a143c8402b8b4200aa1d5c67b07a50e6605389de825f010409780c4870f107426343058a0206ea033c06709910bee7728ade8243023409040bf801e02fa0dcc4bd03710bde09a915485e3003c74c429585360a5216ec2db10410b1e09d8e0e8533338c252414585b212da09ac2db0289022609a8088825f04bc044413b8276022207ec0fd0111035e06b80888283050404440bd817a02220a2c2dd011102a60548088803b00740a2401b80360512080c01b0201099e19182f68453024c04781bb04cd051e00a90050292193c323862f052e037c4fa8a15030e0a7c0a38a190e22235c46c88db1a66341c67484c9004e280c89885550aa2253c4f2853120ba30aa0a3c187087a28540c388db19d2323c4f240df852e011c3008015200a194c32786470b36061c6348a19181a01441968545070e0ddc37782cd05ba037c0a3808f058e08a40e7836f063226a214bc04704da011c86f859b181a005432786470c5e28545018915130628644a789e51352220c4a4427f89c614220fac00313a504de3998e0b23ed011e3278015008e2862082c2cb135d011e3178647002a011c50a89bf1e862842023c015143604143278015008e1514802859b03ea159c2828701181a38e41c3813683eb041402380150c9e191c31781f50a1504163278015008e191c317810503eb28641658187137e279415c8cb3034735e46154105808e0414323864f002a061c3178a03143232cc1bb88d711ba34cc3bd8e2717ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2e5c4628283000a13ea017c46303de049451c8a2d1396120c4da831d13e201240158a0f133624b44b387db0fc22cdc5948b5719d220640d38377149e0fe46db9027172e231431b863901d20a0c53a400988c607bc2fe8125147228b44e58483136a0c744f880490056283c4cd892d12ce002446e888d107a00bc51285990c1e134c76583e707ea077c0de81cf08460774103825304de359c0a18db702e2293c1568c4a805f07bc2fe8a2d0092283c2028baf084e1094334849b07ce1b746a782ab005d002623181ef024a28e44e58483136a0c744f880490056283c4cd89670f6e1dec0d3837700122e5c4628283000a3dbc27d400990662b24400846303de17f40928a391396120c4da831d0a3e183c76581cf159624cc004451f8ef61edc0f78125147228b44e589f1090626d4024802b141e266c4b38a25175e414c002867f09f5118e2cd846289f70ddc1fc8ddf01d22032241c483143634d48f144f99d0e134a241c06d0bfa38ac3ac84830043008450d448383de1684231cc0d08a5102660691e280572544015850508122804222c08d082b118c65a8917128a4022204c02b097a04821f8c06f06da40aa015c02b136a272c2048125069a272c19181a7140227c402483f10f5e42e2204c9b513e228cc0f78019069a099c51285f306090fc6092885d147100ae4e589f1136a01244cd892d12ce140401584fb1fd2039407f854f034e0c8c1fc87af0f661ec45b0883910ee0fc40928a3902863a342c18a250a4a14bc8408d3b07ce031c497837705ea435479d43f196b628ca015c9cb13e226d402483fb07e20f9c015826b01ca109441e87b707f3069c191810c80570fc41ec81350a02105401585f7081213e42cc82e1062607e45bf8a1a87e30fc420983f9005700ac0f743f98a02136c06390810a4a272c4f889b50092049451c899f034e043c88b8be687e3140405c43b9a17e0c067b484d284ff17cc13f8eea85fb041c50d42d58c4e18ac249844484e719a413982d50bcd0a6e1ac83a1073e005a0f7c62d034728b45198a390c62068c46c8d0701ba27c46168a328347068c500862d053627c44da8a2d146628e4318899b125a03748da8d011b6e1c442928a1b0a5a018441482fd139618041368a0f03de31144998f9309b90bf62548049185a49741f8429b81ba28cc3168a39145a18c46f481a321be2802073c0e901ce2932009c01317c20a6c11e41a383461c3425e861f1435068e50d800f015628e206ec3010906188433482fd0cd2188424180dd07f211fc180800f03460ee223fc1890ae607c4009850b0dda044c62a41a393ca284c0c389bf0572286431881a287f30c0400789e50c420c04036800f07f226a217eca6714c61d3c1d481970e0e005c17e84950bd90fe63348621090601b40288013001e26fc1dc84a909061884334804906460fe2237c3230092069c2548b5715b633a40878ecd1a4a031c60e43f98b3238f423785e8860309cc31089f107f20c044e5806d136a012419183b904e627c44e580dd0952120c31086690b3238f4269846f87f6077c32b406d865e119a009c06d0ae607c41968be10dda0c2c137801287f309cc31680dd090603643ac82010a150c0624182c58cd209da109c4a50ddd037624186210cd203741098b270b3217a478781bd04ee0fe2109c2c5090618843348212858b120c2cc8621058a120c33485e70bd20c04563856d1bf90c0624186210cd20c042f442138b32084c2f442c5877209cc310851f058a194c4da8a390eb23a9c1a68ce7197611ba162c621090602ac334865d0c461d3c5338a6308fe14041628b7905c216cc787465d84e618b232bc42715c231da329c08d0905147e139851e8c471d3c3824483877209cc328800f14220ee41398651001e188a20fd2bb14250ee620f827384e6041432b8a30820b1c34139872f0c4228543ac81050bf21c1a139c72f0c42195c1dc82731aae141c65c42738cda12f413986531ebd09ce1dc84830cda281c25e866d0cae28ac92486211b964b9c254827320ad194e69a865288af0e5c0ce8b9687731cbc22b866d0772270c32b8a2b2492291c40b88190b321f7453d8d071b96397c25743b98e5e195c3ac866d0c4207f41dc87068caf02ac329ca150cda284a316c0ab143518862f986208347068c6734621a4921884328800f0c59194680d8a248c5b2844311c66b14251886924841e8a3f147c516461f9a6a46d230dc2d912ba186a30ed3231445186e6068f9d08d205040a28521201e005c72386228c1f17cc718448f8c36183c43b848e8c37236c674848e8c1f28544f289bf095214144d4804914f610a41f387dd0b5a1c44673862f1426166c2e181cf1765123e2d685051352123c50a446f88de27c22d6c5010c1e003405385bb0c1d0df6346862681870cb406142cb86fa2e7c7f741cb862e0ab41ca868503950416606870d001e1d6408282cb0dda16b430d861c8b5b04140d38d35001e0b2c6b6861f0a4a2f9c46d8ce90c4216b426d46218a02462c2c145ad899e16b4382461f859635b469a84dd07ba167c0a0461d8dda34d430e851d201e148469d84dd039206ec8448ca48c3b0ddc29290e317ce3fdc46e838d1801186e1bb870d1ada0a1c1c683a1073e377c00b8815201e2ca481146199ada0a1a2fcc41100de28cc19680028bbf035400389808b97) (q (ReplayFast.packedGroup 6 0x1161ef86cb07b23382003c0bb000a02dc0fe80450052038c4028b2906da0b3c49e871504c6116c3b787bf02fa02bc00381b122e902de05d80b7018628dc5b08b2906da1c5418d836a82fb01144028eb1036202ba05bcb2906da1c54022880507263ac48d481b1029e2504057c045165224f4131836d0e2a116c07180291d0101165b082cf06da0bcc01380b701c62014594893d0e2a116c0ac8045015e1dbc83887bf103e183417240af859e2ca405d80c3100a3dd48878a86808b2d84167836d05e62ca438a8159127a218406180e3100a0cd426080af06fa094c31c825b1eea0d040be812b0f7a1e8406a8321145227f450b859b00890df605784c102b2116c013876f0f463e1205bc0bb016e07f400240b786fa119c594836d0e2a34046d58805016d0df619a870d1652030c35c893d0c5e0db438a8525142e10fc90740b7816e053c806837d03623b743f440b780522ca449e836d0e2a116c6808dab01c62014167876f0f1a06cc3df87cf0fda207c0ea837d016e06c494f446786da2d8418d886086fb0db4167833d201a0a247be42fd92be249452640bb801e030c0718b6116520db438682cf127a1c54317845b0a4a061c50b89151b6e02ec318803f0c7228543d087cd0f0a0c6c56582ef039e3b2c5088f2305ab031c25e8fab015e0f9c26c80d513ca040c5f8850d118e137c41c84bb001624bc0ea40bb9652003c6db80c306da1c5450b870d030e284c17e831b0b362454594836d0e2a24f422d862f01c620145b082cf15960bbc54a8263015e0fdc1fa878505aa1ee405d42fd801e2ca41b687151426166c6db89150186285c3868187097a24f422d80e3100a2d84167881f06362b2c1778a95059606cc1f3878d0f1241c44f287ed0f421bd42548af10bbd06ce131912d0365068e4da85110011030e03e870d05fa0df400780090186003428389b508ce14440d14467801e0034232c0090c02051c1eac59b09c616f2061c37d001e01f417e885d0e1a0d3428389b5001e002428880c285c337ec170437d80fa286c17e8b2906da1c341be893d0e2a36ac31781871426141c2cd84e3152a16f4300899e86fb28542fe87531de21c1c70a831506e32d8456581cf0ad20db416782ef15c60bf40718b2917ce26fc4a789a9142615e449e8db708b643542808f3d06e2280a17ec07d1012002400782fd0bfa2854594836d00fa202400487150a4a1c3400781871e6e36ac21e8a1285fb01f44048009001e2d84594836d066a1c2c3da83150bf224f45658dab0c5e073c78a8a1285cb0cec1a0817d1da50ac620284e08547061c5f341078b420df203ecb29149e0b3c40283931eea2f9c22d80e32352053c5b0807d15c61e345658eb10f9e0a8a03ec07d062a0c5c8c981071376267c28390fc820f2ca45f38a4f0c5e01f48c98319062a1ae440283932352053c22d8eb1059e3dd4071836d0e1a180c1588b8908ce061c083800c856341cc49b89a511fa202444d87851e9a19041188f6b0c1a30543e34107947e09dc30783d91c7d01f65948be7100a0e4c8d4814f149e116c75882cf1eea038c5b0836d020e009c056878d0f121e143e787ed0f421ee4158886106320354260812b00fa12fc40f42b1836207545f3814f066a07f480b92bb1efa01f409542a3836225040ea410785de0bcc18b802903623a02071cb6116520db4167809b013a464c4bd80e313260c0c527839317ce041c31783c30a4a263c40992bb15fa262c151859b018e0bbc1798317039e11944b74107a32625ec0718993013a026c5b08b2906da1c34167872f149e0e4c5f3862f078614944098afd020e25bc15180c705de0c644b5850709090a8e69d8b7b12fd041e1c9807b00f201dc02c809b00aa015c1b683171596073c2b48ecb0cce20744c440e38de2464c4bd8b6116520db4167833513060c0c49e87150c5e149400180e3020e13741f3831b0545041e06382f3039e041c2e2859b09a90a8e37a88c710723cfa149c00f129d08fe0a0835e8447484475a8520833f0b948f7417595ee1b22066c0cd147205d431791ed0b3628dc37988c116c228e418d82fd039e2b2c60689de82eb28dc06686f311822ca45278a38819b120c3ad91e3146e0c6c07c80cd14023af450d40cd83fa277c1b28a37146624b44b384bd0dee3e1c46088c7136a2d8468388891806073c0668a2504460384516865121fe05d4755819e81c3193c56b8f7b0e4a03845ec4223839e16440d78a710ba228b411f86691ef61c945218bd8819b277c1b288c116c20bbc06681cf11961dec1b488bf118e341c25e85990bea0f542df8a2d0c5e0a4c1118595219e10041514223925a259c26982228527232c3bd8b5105623de41c78671045e0a4a269c7631e321daa111c99b12ce292c250866f0d8a0aac19581f10445120e3ad8d871435118e37682cd152d10de21d86550a7a4b42211c16d02d210dc22180c4837b40546f380ec828718dc28a40438b36041c021841a81d3166c782864f117a16f4274862a805f23a467488e5176e34cc6308b3b20d63f6479488591c3d00ae09281ef09e6092a004c9cb13e2120c4da804900560c740048a01054603440d3806714360d3469a85090019002623181ef024a120c4da89f10056283c01780090c5e28e44e5831d0092266c4b381a706ee293c46b88db11ba1ec4674877b204e) (ReplayFast.packedGroup 6 0x1bdc4648b57007101a605b809f1276251c0188953117e2ed403480df8bea100205bc09d016d027e04e895f064a02744af86f5128e00c44a9803b006e23044638b29166e082c0e78c7712b63ea45678962807300dc01c8f76813700e401e809a813b027c4a5829312ce027401c803d0aa638d204ec09d013e252c4ad8039007a154c275885f024a258c01889530b32030c287409f813e037c380803112a6023449b80a7127617cc2cc8943006e00e41fc87b307ca256c57483370826106a06fc03112a6023449b80a7127617cc4a180391d4e251c08487af0f662c1c1f2892312b604944b1409f8062254c2f98b27129e34d449f8b89126e251c2cc80d1059e029c10f893b01560c744b1852907e100c6018809e80b300dc01c81a700b1027e4af809d01be250c04f803b006e00f437988c7107222242138e230bae175424d895b12ae19a432385ff0db1037e06f893a81c70cac16e40df864a027c01d8037007a1be44638b371072222410680df0bae1754155895b12ae19a432386df1286126c213409f813e027206fc03b007a462205bc6f312bd027e39780310eb600f401d895f06361d5c32c86f71182231c5b088890bae255c2cd809f000a303449f409f8bfe16fc0e78c0d180624fa018c031013b0a4c4b34031813a02dc397893b0062252c2e3803b007a0c5c04f895b0bfa001403780e30bae255c06f81a90ad222f42cd862b07b610c2071c031129617f44b185c7110a2ca45f385250b5a14a44a385451e6e45fc27a409f807600dc01e8673013d02de04e893b007600dc01e812512b619cc18b809f8baa2abc63b409d8062252c2e3826d001a253a018c94f0062257c4a1803b007200f437988c7117e22245da85d30dca33ca018c5c7001a003c4b38031007600f42a9809d10c62edc444887711ca175c4ab806d126e382c0d3806f0b06149430d409d801e259c2a98039007a13aa04dc94f001e259c2a984ea806300c44af803b007a17f44ad8e2310662b245da85d30dca3cba018c5c70de200c44a74099874e0d6c6c6895d027501f61248241027604c421c807480ef28540928a1680ab00ac012803714e900ae03e802b12fe01dc710887714f64bc2015c055132600ac4b7826d00fa0154071899280fb01544c9802b12de062404e897f060602644cb872f02a6026c43a838d00fa350c4b9409d813200ac4b78055132606244cb805513261414280896b18ce25ea04dc09b013e01dc4558b7a813301544c98125013202dc04e897a816f00ac4b78055132617ec07a805100250276015896f00aa264c04c85fb0606026c04f809d12fe01dc258858710ee2edc2cb84e501ca0fec23c409d805625bc02a818313250266015896f00aa0cb44c9407b811201d202ac31b005625bc04e809901361bdc02a88c9119601dc5ab8ce90ef625fc8988f17078a05d4292836306ca0e344cb897305b20d6c86b8d6d12d6043c068897b09ba1cac2d886ee80f3001c58840778aa60c0a02ccb630219015604d809f00a9015e31884ec80ab324c2c3402b816e264c19280b7132600ac0d189970dea232c3bd817480570c0c03b807900ae01ec02a80590056262405b8993131e19cc7f98f408347026c04f81a31192232c674877b0cb22a6a0d1cf45016f00ac0718977016e265c092898f00ee01e402b807b00aa0164015898913060c0c05585390ce6158c4b98daf0b3610dc87c417d8a0e111205bc0b7131e01dc03c805700f6015402c802b1312027404f817d114e1b1c339830282fb07f44bb807700f2015c03d805500b200ac4c48a7b034605f409090ec82fb01dc03c805700f6015402c802b131229ec4bb90ed0056068c0be81fd12a210520d1c02b02fa29ec3d88977013625ac7a5897b1e7e12dc978417d94f61ec4015809901364bc4282850112d625ec18e90b882eb0ddc78b40e3801a260a05bc377062e3c5c40b8a7b0fba068c3178ee7039e05d46a7402b98ea0b3418b80b7132600ac092899706ee068c78b817d102e073c6da402b805602dc4c9898f03de00ac02b807b00b201e402a80770cce18c40d140b7816e073c07141ef840e265a05bc05700f6016403c805500ee00ac33381ef13260c7c11e8997016e263c765862f03de264c18f823d11f2265a05bc09d013e18c405b423d83de264c18f809d0132027c7d4898f0b3225dc37a88c71a0e2cdc41c820d03be109c79f83fb07ce170c31786c30cd245620f7c1ef132e00ac103c0ab130507be0be81a386ee0c5c48d8f1682fb18bc2cc87de82eb0f9c79f41539336388489885530b5a25fa05bc1750de900ae05b802b0b4216fc00a8982816f07f445e81cf016e265c01585a1013a026404d8377062e038c1e38993102e20543ee87fb0186081c176897303be0b342f48d370bd60a6c6b28b0081df191c08340e3863e1bd45778ee6816f07f4015864f1e0a03a445e8a6d087900ae2f989770be200ac4c789930b42027404c809f0df2231c6838b3710723b9c21481cf07ce35cc2e1402b8be60c944c940219a5a0312004c021001207bc015827f0056002423281ee801300ac0048021024a068c198834e804300240158507136a1444004832d004200240f781530056141c2fd8051047900860158507136a00242888c33004200ae00480b7147203bc01540b78e1a30643ac824b0b3228fc13b80af8836))) (q (q (ReplayFast.packedGroup 6 0x125c18883071afd01962f9859900c903b63978e090de201dc4df873311ce02fe6838e6f13c900f637880770ce6280c3978e0919363d644f24019817e0024378803d143201dc4f28019140603b471582011c120a7c67c8a1081db006460c80ed142216642f983b881db02fc0048c19137e1bc401e8a1900ee279433980ed0ac601ba00cca83135202fc0048019142216642f98c0d1d4e01bc10d82e713e9006601e8a19024a306405f8a830032037400486f100ee26fc076823500dd03b64d48c19007a28644f286f100ee26fc87b852504cd00f660c89bf017e00240768a15007a123c56e8a11213607d4064c261142500f660c80bf01da279400489bf142a07d416c803d25762ea4509403d9406234457e90dd0756235c64587fb0fba0ddc18b82b9122a261404087d5028e38ac4d48049019231dc0f4803d0ce61da20a3ca0311a22bf41d5898510f627d208ec1d300b103b660c85fd1c2a26a42fe8707062a26fc05f8009122a319c4fa89e51d4e280c70480ed149e18bc08e858b0b32166c508856f142503b61bb81a7197a14bc29688d711a2236c3fd8bb715fa33a40648f2d07d615ac8138303026102fe05f8147024a17f450c81bd135208741b380ed14063a9c4fa818717061c52076c147024a286405f821d06ce06f44d481a70bfa1c1c18a80ed1426245460c89bf06e21ebc40a887513ca2c74462836902f6409c06782b302120164207852d09461c6a10ec06f259e08743a241bd9dea051e07680dd142a02fc3a4838d028e06f44d489e5183226fc2139106837b03b45098a1101ba28548b489bf13ca39bc4538c8b150637945014147817e1d245bb816e817f02fc85f83150b3217cc6fd82e1183238544d4874708ea15c450181c91ade06f4744806f07ce138c16783651ff627d205fca110a9e03b45098c19137e051c03782db142a02fc84d8a1885b70e8c3a3849912ca4bcc0ca81910d69051e60c89bf122a051c09285fd143238544cf8367017626a43d7881510ea069c1b4817b118a3e2c2c389e5042e127c0984147983226fc0768a1501ba051c54189e5135212a473781a71151051e60c89bf142a0ae450880ed01ba0b6c50140ed8b3611e450881471832159c4df8a0301da153c1c486690d1e285415c82db89662792076c0ed172a0b6a23cc59b0be611e469443898e8e0e24312447985c2405216dcc1b0e8a0b6c3a444678c8e17fc31284870db11196049808f03751116975810c8443166411085be875b229c4518c8b15fa070216dc3ad0d4a05ba01cc2db007102e62808437101210fc1fa80b8887f04d407e809484d309a413543ada4ee0eb221ec09d1136190a21cca0913d62eb450f424f8aea093a21bc43707ea150a21bc5431f3213d216bc59d1a5a0ce2039c07305ad109e68d8e6e884b0fd425240118376004400b44238a9e316450b428f89e2308c14784ac82330fdc08c43f18b32172a1d4c3fb024505be1d4816e838b07142e1428995d210cc6a58016850316343398aff0e6623944718c8b0f26173c23e88cc84471634339822311ce410c79a828907e23bfa111c6731a0e22243608281184d070e0a082228117037404541198cb61712038c11900e2224c22185a71f22438c120923704f22f0208cc071003e04fc048c08f05b20e840b34071827e01c460584a507423fda038c071094a065c0ca8d5508463e42038c4a50122376c0cb8d551f22111c038813f06c20b1c0e1813f22ca135c26e8195032e42a408c83108117022c5144423827e0d6c7fb843b256e108c03a44158b3a167c11f44138cee2c5207dc0fb0189103e31c863700b11006207917c87e34af445243ef94222fb44f243df86ea22621e9c13b00b10bf60848058805700ac17e41b3805606ca018c02b20e100be018802e81cf00c401580e6828700ac0a14399805600c41cc43cd806200ac1e643cf806200ac2dc43cb805600c41e943c580620f2a0f9c031005607ca10bc02b042d00fe015803e82bf00ac0af437d806230521b6c03100561c8a1b5c03100560f3a1a7c02b07dd0cde018802b20b90c9e018802b26090c86018884a863f00ac01885aa82ab00ac0188154863b00c40158fc8825300ac0188128860700ac01890d085f700ac018902085cb00c483a42dd806224c214dc02b1b050a4e015899484ff00ac7f2424b80623c6211ec0311d55087e0158eb8841b00ac0188f3c841700ac01882fa840f00c40158bea83df00c40158a3a834700c4701417580621d8a0a9c0310ecd04ee018875e826300c40158a4a821b00c40158794821300ac0188790820300c40158770816f00c4015878a810300c40158080813f00ac3b7409d80561e32030c02b00c1026e015878880d300ac539405980561e1201ec02b131900ee01580310f0d00e61878101061500de4ed89d1177a273a018c09d12be00e449d83250062254c01d8037007a16644a186f900b2231c0e78b37107231dc212895b07ce17c42e04059813a257c01d803715b100e604e895f00720164034894b1682027a034c09d00d2257a02cc09d12be00e4018895301360c6c37a88c100b224dc19583b3059a0b6409a893f07b20d940038fab12c614e44a74059813a01644af409b813a257c04d809f926e01661938058813702744af80f7129601a637988bf176a026a01cc09d12be251c0348937064e) (ReplayFast.packedGroup 6 0x3a428280d881d328c400a89c9136617cc4f780c314720f941828819030e441c69a924e810f003400c40158a0228c44f780c314721d643828add0c02288c30e89c90ac639bc4ee83ad145628642cd8431002a021c17840dd9a6a4c6c037404980920fe2047c08f074e059a057c59d07b616f201cc6ed02f9004600c8011001e002401c85768023003c004803900de0e4c008870d0eb2180c06e800d082e07c40748ea5015e17aa06ec32d00221c3400787590c06002401c806f0726328c028860901ba166c7ce806f001e00242a786ef08362c6422181271bee19a42a440dd8c06328c028800f00120484074811f01ba463208fc32d0c062f84367857281d30484007800901d216648c640e9801e002406ecdd1012b001c4714039801e004438687590a9e34d403880dd181a00e4366806d01d2025461e8c57038e124c29181058b3a050204ac54f00221c3400787591a6a037401c86cd00da03a40388433181a025419c40e99a6a01c40788e770a46124c5fd403980221c3400787590bfa0044386800f0eb234d406e80e9181a01b401c8095862a0ddc090800f001216640c1811f034e269a01ccd3500da0044386800f0eb2002406e80e9181a1c2c04a81c70071025616c854f012a0af428e85231816149426883e31fee03141c683090bda2f9c1a188d0812b0b6407881410b460252074cd35181a0b64038854f0c060cb46518c5700a203a4078830d06920d5420a40e98a46302c243824281bb01c42a78eaf098a29843268241202218a40a08441028a005a008c54f002203740908b951c12041403780e91a69041606e81210022153c5ca8a5881bb0374082815d1c561c1c382899f06ee00640078009023e3d340d381830b320c020c1c00f0a9e4634002881d00de0e3416c86ef22fe05f62ce81411ea9057606e8019001e16ea06ed08b0023030c004817d0c0e03740ae806f0022366a0bec12102ba030c7048043802a010a0aec011020a153c00c8d350e0a05740908eaf14c211a4267818a82bb006400780091a6a1c143838315231619b408f8f4d034e0cb44de82b91c0d048608f8a06802318bc082854f07ae18c408f8a070022166c2df85bd008638243a2927b0d4a3f0a08fc55301860022008c54f140e048470487490e8a0e9c3528010820b153c0618e090012154c2fe83d7020a18bc3188a070be6047c090c299175104161eb80090aa638242a7810500de047c2fd89bd13c60ae4886410587ae00242a98105258a28143398120820b0024082812187ae00242a986010b6d03a60388eaf14c21314326824120220a64314823f1b723222061c00f003103061958d2d061d02e63d4810c80ef0894137822680cb0de486d8dc4808f0064747403d8a5a14bc17e4019807a002400c874f1432011c5018065135201dc4fa81871c9901de01e800900ca26a400c8753142a1d3c50c8501101226fc523881b08de2792032c505101225440be8120808f01944fa804707ea01dc02389e507ce006401e80090ea628543a78a191422340c41a8b29017602e420f40778b32106a023c06513ea006401e80090ea628543a78a19008e17cc3078ba100da18bc0e789a9149e0c640d388d711ba1fec3bd8acb148e2e5c03783ed137d011e03289f509be006401e80090ea6011c4d480c100ee2792060c66901ba166c1148297181a4b3203bc019007a00243a98a1509521d3c50c83771af618bc3188a130b3616f40608601137d011e5088019007a00243a98a150e9e286486f89bf13ca426c509859b0452011c13085c300de06fc0618627114a19a4737406589be006401e80090e9e28643a98a15122a14a40c78be711ae236446d8d331a0e33a44918c61037232846b589a907ce031c19789e5095214c464785890aa2066c19b916f0dfa01945088fcb185618f41cc40658b3205e427c403d81d228542fe807700ca3f4401e406581d228542fe806d00ed00f601e8a1900ca01dc0748a150bfa05745018b7b11c605ee59482a282bb0e3410d832f00da0b645c489f5061a280c072859710be163c2cf859905ad03a600c803d0e5e1ae43ac40b984c201ba03bc065007a1cbc00c87590bfa01dc05c859909c60fc205cc0770e5e26a40328a11000a01bc1308a130cfa1634074859f13ca02e48518a0281db22f461440e9807a01943978a11000a01bc50c8261142603a43178a4f11ae23446458afd1a56070450140e9942200640d3803d14320ddc03289bf06461cbc002806f04c2284c40e83970b1a19f40e587590bfa24542de89e507ee0fd402490a3140613d4134826b02ba093c072807508e60fe40a481090f5e103c7f5406580ca27d4300803d14321cbc0748c6914060a7c0c38e0917ce234457e8b4707d621ea074c06500ef27d401e8a1918ce26a2032c9e50c0200f450c872f21be26a41968b27140638241bb8e5d071a086c16c8ba9142637841588a10807b00643788077007a060c4df806513ca39bc457877b1f4201bc8bf80e9181a167421f80fd0e0245aa074c599007a060c03289bf0de201dc4f28e6f115e1dec7d0850e80cb0494378807701ba19cc50885f301d100f6092803d142216642f980650cd203746e3864f04e5019601e8a110be61664397812501da0194198883701ea2df451f81f1028e125c08982a8828f17cc2cc812516da2df451f81f105b2)) (q (ReplayFast.packedGroup 6 0x3f2a024c019142e0c6c37b88cb0ef6232467488c71072341c5098a191436023c024805f08b6128c22c90d91a461604214842103421014240855f10da21c442087830202012c15683bf052239c431f408f8032285c18d86f711961dec4648ce9118e222448a83df034a0e341e38283011e28542548b5b035616240c2815915da1b9c16882d30299023e34790128093006450b8a131432008c4e98a1b122a012450a807f8d1e1d440d7874680930c6c37b88cb0ef6231c68384a9087a2ad415b929b02ee19dc33a81c0806b006450b831b143624541bb803513ca1bdc5fc8dc51182231c465852f0a5a2ca468388890ef6012403f8d010952026c03487d3031639c40c781b3030d01fe00c8a170636279437b88bf176a231c44488c116c20ddc6e2862f17f214b42978a130e1a008c4e98a150d1e023c03f8093048e0e941d886290c4e36b4636408f9426285434780231562274a03fc019142e171c18d89150a9e11c450183ef1e5a101437286e90972174c17681b704c60f4a024c0bf143500fe1698152806b011c00c8a1711822ca45f3852d122a36dc5278639013a1fd401f87a1081e202c01a83771436023c50892bb11961dec4648ce916ae231c4448b61097a0c6c011817305da0bd416980d5034e377c8739053073a01fc0c2818100920c820b9c9150032285c4608b291b6e293c01f87cd0f422f9c296863900d2103c29288cb0ef6231c44488bf06ee163418d817305a20b4c0ea813b20a627941ff85cf069619fc0ff8177026105ce01a83770032285c18d87c505aa2bb201ac70d003200d450b416f82de155c098416f918222fc5948afd00761cca0a8c84f1562091c23840bf811e284204fcd3113a500d601a86f702f62302047c08f02fa119404f80bf0046274c16c8313032a151c8898853189217bc0b385a324c102fe05f82f918e902fe0fb809f011e05f4232802313a60b6418681950a8e444c2ee8a8512aa49840b3409f8746027a047c09f1c860b641d18ab11b2e1aa400b80bf062606348bc808e817f006450b82d91562390c35480170d2a28541d18d970cd207c40fb89bf02ce063418683150df602fc463414d83e6173a05dc8bf15fa231c444867308a210145d685d50b221112056c0d70665027e01189d280fb12e440f407b848e090403e8017086a3b6403d403580320c6c50b401b86b20d841c1801a80470b3c1b28023066a02b410d8a1b071e0e441c68019142e0c6c02388c116c20bbc60188c919d2001c01a83b705720adc05d854f0e9a19a47358019142e3fd448a858921b205640d9809f103e21a42608534806b0d940118335015a086c50d838d008e232c3bd8019142e0c6c1e380350a9e15ec2be874d0cd240f205dc3b7056e02ea01ac047118202b419a821b14360e3c1c88019142e2d84601831b059e0d9417788cb0ef6232467488bf176a231c6838805004624541e38151034e00d44df897d03461b1c41d814d142217945018f570b02116c4f28f2d04190536167897d06360d94177866b031619d43cf87e7064e177a01ac3c7034e26a40a8891503fa05e4508803504c6095c360834102de0f3a01ac1a30d8e1b240c587bb0f9600d205dc9151e4a06f2056c3650032285c18d804711961dec1e082cf11822d8417781510046393c12e8c03100a0cec78681b102e602b476f402386ca0b3c19a8019142e0c6c05d8a1b04362f2c67d8e0b169204841e083bf00460f2c3ce804711822d8440282ef04163c340d281a70fd504861b282cf102e20543fd880505de0cec786828b02fe02b40a681208177285419a81b90a9e02ea0dcca150032285c18d86f51182001c0ce8a1882df02b43b240bb8032285c18d86f513a6230445f800715fa28647058a1b13a61d4400c8a17203e06742388a0302de2cbc3a38a110d1e284c5eb80bb080a27920b7c16f071a006450b875113a60c6c1b28bd711961dec1df82ab0cb206e20cec913153e05ba05dc8c116c2006450b831b059e0d9417788cb0ef60da445f8bb5100a280c05d8f5709d606743a3838d02de377c19d8473045e057a0cec6690d2a3c0c50840bb8032285c3a88a1917ae02ec460419187460b6434d8571039206440ce41d993fe2fe44fe41c18102456a0dfc42508c506f60d185868373122c54f41af874e0e9400b869b0c922a7c2488629068e1c9a0cecde721760c4a0cdc1d91ab2005c2388b22831f1bd4465877b118e22244608b6105da3fbc1688d1903ce17420c5c6bd079e05de1df8177078d061e86285d1013606bc76e4025804a00a410740738b3e1bb445e81dd082a01ca0c1c4dd018e0862061c19d072e2072006c0c3001905f65ac8470801b00640048529097a003469a806f000a0b14954415d91d233a4647802f13c50486095811f8f7604c206cc47b0212304a050c1970141005600a8a0d13de030c51c918f0242288c06c82d9175228ac8e78a6881b3005406180d91366463c08f8a388243036406180151366463c51c8599181a047e037924f1c1623ac3bd85e081d3022406240d98186036470a806d0eb2021c022800513ba037669a8018808b16645b68b7d147e011409a40d9802a030c2fe85f30a9628c200ac01501b203a44d985990bfa006406e85011fc20a2206ec0c3147203744ff40e9811a036600a85fd0032003421b8b26802b00542da80a70186) (ReplayFast.packedGroup 6 0x153c00c80150cd213141228a6f071a0ddc8704015801228d44fe808d008a00642a7809311ae23446998803002a002451a89db06ce003c01183930032153c00291d51246049c4d885231632038c20b80fd15f10056041846900720054299814d163212941ad40838b52020c226824905be375c09c8f7f06bd005623480390a66053458c84a5002900e609c80390281005659a86611632005400b4093801228d456789fc808b00244fe8529001e008c30386b91a7a011c053856b0e661cdc1f5838d05b202ac040808702621fb4450868b008a017c224823701260d8c28d80188127002429489250e2a32f446b88d111b6069c6998ce9136204f486b84c7138e1e5c1254045801234f402382d90e6e0e34022892500b20de438a8cbd11ae236c0d383b50fba33a44d880f721ae0c4c4e381df012502ae6608eee814f00244fe85291a4d02360048a3513fa003c0118a0b08020ddc03740878ad60fac084406f896214a438a8cbd11ae23440d381a11a662edc57e8b470992139c7ab805187d6057a022c37b034a32f201cc5a72022059200ac1970326148c80380c480270024199401197260062006c0cd0013002425e808700a2002400680b1002900260288045007201bc0558009002227dc1b2808d014e269494c89bb13c2079440b88190fba29ec6838599095d002605580450072287c4fd801301ba405c00440dd808a1042055c0f100a2171c136808680a300440438011007201bc37880ab01ba014406a40dd801e0044022803900de0024001815107d203ca055c011008a003400a80ab001e03742fd80f388fe06240f885fb065e01142cc81471a6e044c079835081570044285818901e1014690389f280870e4c72e4011801e03c401c80110032010c055401381ea014419680450bf6004a022c00f007201bc00281250bee01148454125824a021c00780f10023002400a84850a02004401c809500dd055629c801882a31d6410040b18be602c400c4095812a382a082c22d06d903c600780dd8072114a06ac00f004501de29d8018801f003c00c40739ffa0062038c4a5195a084a036c141003100e616c8ba900da0064055801505b20374377800f001201c42cf85990b3a10dc0a08039071a0e7c1a1801711a232fc80740398b3a167c0a0816708ca00e2036c06d05b2006406e86ef00e614045938a5b2102136c4a2807707c2176c5fe8495087e2c84854407781ba006403892291fd20e7c830407381ba006416c86ef00da167c2cc859d06720afc93f80770e0e01cc26781c280e7006416c80dd0dde01b4055800f09ba14ec3ac8b8f1a9e264403940778b3a167c2cc833924fe003c05580150022162c00485fd19ae188496484dd04e223942928da7191610e2036c01901560054007800901ba01c416c832d18ae04141c6860100da2c9c028807707660d0c4688cbf020a037419680190c022c9c16c807118ae01b402880770dde30f40e3900f027203540a04077861203c403b8cfc820b32a4196801905b21bbc875810502cd05360b6838a823b4a144fb402983420e5c1e04027804e00a417a40d58dde0f74146404780de276a011c009146d006e161827a803300640118a128033011c50c8019142e006c48a809f86ee0c6c5fc86f71b8a14bc29688bf16a218e457e815500d215ac1ca816e8047166c0118c0d13a50266323859b0c4e18946dc9160810716a4878407d85260b4c03e407b85f602d2023c0190036011c45f8afd0ad6026450890b5212604343e981311046231c44488c10f26008c4e9872f00f638240418735071a0b641308a130b1a027c05f80c9984e002e0f381b50016302205fc1fd06663c2c613409f81ee3bec189408380360264508802313a619f4064407b8132284402388bf15fa008c4e98019142e006c39b87331b1e331c1c686691426285416c86ad0c92166c313902f00f60d6c87c845f1b8e17fc04140998046027a049c3950ad6160c77783b702120474104408f85b2303454285a50b460b1c07e91210625012e18f90d9233501261c982e507761eec03482551ecd006e50d801b017d00d639583631f55006e01a8a190032285c01189d30636286c02486070096285437a88c7111229c40ef801a80ff16742ec401b87460b641898f990dde006c2ce926101fa3fdc0b38d6308ca4a1a025c02313a60e8c3a88913033606443a340498046274c50d83a3143600d450c8a1300920264049804b0c9e023a025c0930032285c01189d300fe285418d86f5118e341c20988cb0ef622fc5da891500961ba416882d3156205442a78a0309ca139c14981a103020f02025c09301aa27d4327804a81ab008c4e98daf07021c741d882410a81026650d8019142e008c4e980351432284c03f8a1500920c6c37a88c71a0e104c465877b122a43e422480990cd2074435f86c102e2128419b81c107bd026601189d30706166c01189d3151e29e2024c03500922792025c019142e008c4e983b1048e0c6c02540938046274c0e882d90131023e1b18019142e008c4e9872b0a4a0c6c37a88c1160e0ec412382410a8227d40cf804b809618942c58a450e9a11c4501404b8046274c6c6807b153101263178a190032285c01189d30636286c37b88c71192341c674804906c6310c04783a30095023e3178c1f1431012e50a84a90b0216242a783bb1b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x25e401c881d071a034c1ad413b8c6e18e43188083034e03cc0a4840f013a04ec3fa83c921ce11b40448817018a2edc07280fd01260594273411f8bfe038c03f8ecb0b7e046401c859f1846207416182c1071a01d4044816681d7003c00e862f016203ac015802303d603c42ff811f0232004687c8010823f020c18c85ff034e038c0ed85410e560d8c87c83f712f2060c01c87f7103a2bf41c680ca81d702c4007801d0106069c37482cd01e618bc04682cf0632034402380eb039e076c08f81250e561ae41b190f905ea11243ff8b61161e205465090db00c1047e0d5811e81d7023404180eb21f21c9c07885ff0b99062e03680c481d703ac62f854f0336303455081b90b3a01b2075c525024a17fc2e285bf07e6117c2cf806d003101460b98338803b003c00e808d059a014428180f722d61bba028c09302060074046802302261ba407180ab1caa00e4698802b859e011a00ec6e7059a038c079862f003a003c0118051016200ac292845b0a561cac3928c7501e200e40b886b900c203ac1c6839321ae011c07b8c0d1f320c4c2ce81fb053a01b41b040eb84b60d8c6e888e311d620143c9877b0c2e2ad421583150032049c19f8047069239f2015c0510162003c011801d059a038c0c580eb04a6097c131825b0c6a0374015819110a22bf46e88c750071064631a80dd0dd218bc26383e70b5e1ba426480391ba223ac3bd82e3156900ae01186e7059a038c1c68395072e39f486b80f7062a03d418981df05d60b441698fa9007205c401587d9041100ae57e8ac9111e424c2eb861707a200aa0c5c6e90dce0b340718449089e1164263885115fa223c63a803902e2374467d8617071a011c0aec22b21f20d62075c0eb00cf02c401186e901e618bc16782d302ba1ae4033806111ca34cc650415d82ba011a075c0b1004603cc3178393072a0e5c02380eb0d720576078812502b71c9c076c19b21f103ae16982d10dd21b9c3228061112e32843f2813b063a04244288233085a223c30b4051801e008c00e86e901c603cc317870d038e18e431b852900a20cd416882d317ce235c46888db1a662bf46748ca10ad6019c777839503dd0146066802302a219a40b885990be21b645748e82803b040c0ad80b102ca024c37482cd01c603cc31782cf1f1a011c0ae8847112e067406e8191004607dc322801d00a223944758d33176e1dec2728477095610741c384cb0afe0b8c86d405181ba024c5bd8733071a19a40b882770be23b2c0c580ec803b0b4c16780470322008c00e81650126160427b852500a22edc4728b7b071a0772028c2d305a21ba407984e701d61e9c0ba8f2d0155007604986e910ee21cc5db8afd168e007402841f788aa116c22c8c8320ad067631a863300b10576167804702ca024c7c682d305a202c437480e301e604ec0ae837304be18d406e81f7004606463a8819d032231aa0fbc1f7102607e41cb81a1078507e63d280eb063a2e742cb41f795fa2d1c043415d8162024c079862f001e008c0ae806108aa116c1cd8ba320ad0186030889d0c89057635c81650046049462e852502b9056e0b2809306ee01bc06a40518dd2024c0b2805109cd04b60cd872a821735b426e83f522fe01b2069c35300d9019e0798dd10e6a15ac5a481f700ce00e434281a500b21eec10f810b01a60dd4096815b1029019e39a868500cd047e0cd807480cf15ac5a4813080ab0e5c1ca8c5f00aa155c08f812c80ab034418c81a7072e0e5462f8bf300ce155c42d805506ea1e3a085c0f30e6a2d240fb86690d0a069402c81d9021507de2b5831d0e6907d60c49253003107a675a8ca51c9606e20f2c805028d032e0aa80e303ba02fc01c80cb1b1d077616c80e3012634ac01c8c0d0b4a168c036816708ca06e205fcc0d011e169405f85a3031e1332065c54f02b206e422f80ca834b06940d082fc83b30c5c13b80f483a3069c4d741c781c618c406e41c38b1a3de48b341bd8b1a19fc57941798d2205e200cc521003106e628e8018836749cc00c416b82d600620d7c537003106ae29f8018826704cc00c419f8a26006209cc139003104fe09f8018833714f400c41958aca00620c9c4410031063e2b08018831b110c00c40578876006201ec6310d7219ac25486bf114a1e4c007800d0446228c57e87330ab2424c4538a7b1662185402b8259007a3312012c025069d018e03180b08317007c11041798b36119a097c31908ad04562ff8114818304d406040e7826a04ba000c00101cd028686b80a102f1062628c8018830f127400c40b98a46006205ac6f3080a22fc5da8f03016a1a1c34480b882ff0c6c058417d892e2aac35b82a7062505ee27f8489083105e607b832b061d05de06e8fcb015502fe37685a503f2168c05f41738b3a167c07e40a39462028c05840bf81fa0c4a004c009017d05c60048f52815b0024056416f801207620b2c009080105660048422805700240154037801200da0a8c009048905360048ec8828f00248ea414180120bda09ec00923550496004917a814b002405241138012184207ac009138d03ce004892481e300243ad40e3801228a206ec009145d033600487568163002451a40ab801227b2053c0090a19024e0048a0a811b00244fe4083801226c2022c0090c0900e60048a20802b00240468a3513fa14a40078023008a) (ReplayFast.packedGroup 6 0x32e058817f16bd030602a80ad80da06e204dc007214d01762cc85f10511010609a80ad23a100765a08f011d21000e06a801d0006030a008c0b9037211840e64003800600742cc872f0c5e17d400881c7016216f407883bc805707c422540118c5e004400e85f50b320234015843300aa16f40f88a3f07b204d402080c10626020c1c68d6505ce011a015c59920050076008808d0e5e007407180f30c5e00e40b8809b00ba016400d80b1019a071c31c86370a5217fc015827d05821b8c065849b06c6333438a855711b60694675402b811a1cbc0b880e30072016400d80b101ae17fc29480cd091a0b0c12680cf06c643841c682d921ae00ac04140d78bfe0152067c37721c20e3453240cb8bfe1b8c24686db054e0a841ae835902721bb45ef811480371634397806101e217fc02a80bf0a9e061c6c782c111c61e4c06580cf0356066c390807503b608e400d40cf8e56006487c842b015e117430b84a50dba08ac15383608197067c036872b0b3a1c6487c40bf8bfe015405e813900da167405785bd022a11ac0c440bd8bfe06e405c81ab033602bc2238f2100ea121c161819880bb011c00e8011013607f407180390b1a05c4397808d01e633ec1c988e511c623ac75987c7100a1dec25a80a90e1a0d9419d833d00ba08bc12d82310c6605d40a981290fa2155c0f3910880bb12d419d833d045e096c118823d02a61fc444b87bd057619141e1805d034204aa054c0b10a52054204dc03900220234071801d0006011c02c82d9181a45fc2ce817300da01fc0dc818f030e05348a8407f80ce03b46ee406785b230348bf80d30cc2061c6cf8345017101860ad90f680b3024c0b292ca80ab167c6a940518b3a0fd42de40218b3217d4448401181c60074010801100a200e40b8806711d233a4471880511ca322c2c68083016218bc0898055008e02ac0aa872b21f20fdc74a8bad012501560588155072602c439780f30c5e1cac392836301e20cf419d86b9045e096c055805508aa127c030814f0799015615282ff08b60182028c021016205542cc872f0c5e1c9407885f10b7a0fd447a401180a2069c08180210162038c00e80f30c5e0c6402a8059008e01fc86d80111bbe0e3404d82d91a622394471803902e21fec3c9858d013a3014030409d8892057476b4011804202c402c804701c6014402a80f3002204ea03fc059008e038c01080b100a201540d3810301e618bc40b881310361fec57e8ce9013601fc86c813a81370e340aa80cb21f501fe18c81a7103a00e40df8c7480b3038c01080b100a2015406e8319034e00743178fa707260d94021881510262074049880515fa00e419d859912f217c430585bd15d21cec1fa844702b1015639786b901e207ac0238fa7103633a469280aa80a30084058872f0c5e1494092801d00420c6422d81a7016203cc31786b902760144030826316ca436a028c3190a4a069c08180e30292053c395805121f20fdc4bc84dd007235b484e8fc5215202f440e838d06c2059c14e914b028101460238fa70726079440a4021803a038c079862f038e18c431c863700a21494387852f0136016404e87a10f9a1fd40108103034e1cbc38680cd01c60c6402a80c709ba0fd41fb80ab00fe0bb40e78ecb007220741c68393008e04d4085811f244e3fdc147407f834e1ffc5b08ce9102a3d440978ddf072a042202ac319034e038c17787fd0fee1ffc5b0888915fa2d5c40a810f1ee2377c87383c70406011c1c68c2703ba02fc01c4021897a038c04180550072163403388e511c61fec3e38007008e465417982ef039e0c5c16c807f03aa06b406b806d00410156041872f0e1a03342cc89790be23b2c2de8c2307ea09bc14780750422036c63e910480a3038c31b8639038e12f400e80f30c5e01441bb8be711ae23443fd8afd00aa03d42ff8067007216644bc8ecb022a16f40e781d702920fd417980a91f72026a033c1131b1d01565f388d115fa0c5c1b78113039e363c765803880a3038c31b8639003a00ae0d380f306ee0c6465e854d205615642ab8395019e0bf200ec055005603d40078023003a020c0d386e701c603cc317800505a20b4c023801100a2149407580390306019c2a7810b0371060e1b183770e5602c2075c02b001e0014061cd31008d019e191867d1b1e207406188e511c623ac1ca87b10ff61e4c3bd90db078e019c067809b00b2054c3f28109046610b430b4067821e081417a405181c60074041800f004601540158005008e004416982d101ea03cc0288067016207ac69880f100721ae4075813b86e60dd403040eb8646069c40e80c3072a03ac43988130b06436c16e88410c8903ae57e8ac901b207cc4b840678646069c079863106ee072c5f3854d11ae234446e83970f622bf43bd847b01b20f1c10b813080a3001402380130106069c0118d3102e216140b280511819004631784490c6e00440584055803a020c01580f50646003c0d380e3011a0014068806700aa115422d845916d5019e1318265170a436a02ac0670d72008c63382d30dd203cc030852b00a9019e0118c6701620b4c374862f01ba049431a86330a4a015602a80668057007404180eb0056319c046402b81d6071c015800f0e1a03340fe8023003a020c0d386e9059a038c317837705a20b4c18c811f03ae076c09d838b00ea)) (q (ReplayFast.packedGroup 6 0x18437b83650bfe061c4608f87058207b45b089b518060cac6c44033804200a45078033004200a40338a25141e006c18d86f7117e2ed402992df13e1014e37b88bf176a055c4608b61160e00bc4638889066a24b42a7855500a6272c82981c1148a0b44169807d040e33b41b98efd02bd019e5078d31006703e418d8a44804300a400d8021006e0c6c37b88c1118e22fc4448afd009a41fc2a78061000a26dc01989d5081a24142ac8735071a0ff485a80098f2604c408688230fa6092c922800880c3006c32c85ff00c21bb409a85bd07e602bc08a81ab0311018600d8659017a17fc01b804d1f321bbc2ce81731b3e05ec0b581b302fa1b741618d4d025a01d2026cf9905b230342ce817300da01340568187073e4542026c06b0e42019a01bcc7500ba04d40ca80ff16590086014801b000200dc18d86f7117e2bf403082d90dee23045838021117e2ed457e804d07d6363c399856b140a04743418a45177a02cc0af813105a203441e2404d8dee2304583802111961dec45f8afd118e222459b879316c2153c8c680530cfa374485a838d030a027403f89bd0aae00bc098810d00d225c41fe8781009901fe52282d100fa25c2030c15b02a500de00d80011f52073c18d86f7118222fc5b08afd1a6201843998e0b006e19a41d4406198062ffa029c659017d01361b9897d03a60acc169820f118a07cc02640298002280402989f7063600a437b88bf15fa363c695854f13e630347cc859d00fe02b2029c00100363ea42cc81cf06361bdc4608b61180630344e7403580460e4c00282e701bd002e2b5881f01b202cc2c381a702bd002657d91a507f6002c00484fe803703c4035801b01e2193c3928ad702da00041c2827501c100be90b8ca0805b149c253903c805719e404340219676244200dc0f1001a000400d80dd011a000c071808b005600e401684df0042239447188e719161e4c6838615119a3194616828114e2104c65781b507a200d2010ccfb004100b6071858d0006024c0b28d2b11be12c401788e31c32011a015c00d0036022c01688e71a0e014c00180dd18ca00ac07a4053805a239c68388e5176e003400d808b0006000404680dd0126059425884e507f6014a017d0f70a4a00ba029cc65147e03d2016c00d0036022c071800301ba03c461d8093005603d415c86c1115e1dec7d0802180d6011a00dc6f311922d5c45f8afd118e2224006801b249203c40008cfb004201ac09b806113ae27542a78caf07f613fc07280f70591008603589d880371bcc06d801b00a6003400088c1118e22fc5b08d0715fa15ac1d5903b0212041c010866d19f624140158c75005a0b341928c651dc60672010c05301e20034926802113ad041e6ab8cce81b7014c06d40218e6e153c08f819b035601d459980210009006e029801a81b72f2c030c00d24ae38041eb840280a703c403080f100a643da035d0f700c2014e0d58b3280870b3c1b28f8f1805002607b800880531f2401440358816079c3eb8830805716642fa827706520a9c01540299796333a00dc1511466037437988bf15fa1cd4684866904ee405a000c00f003600042cd864f02aa36bc271812a803705d4000c0010046000c071801b008e0e4c014803902e216342a481e3024e10ac0aa80188053006c2cc80290002008c0aa8149020e140c07880830e520c6402940298002008c00d804707260d940498b7b0086238c0418805028e049c0aa814f09ba036c8eb401b8002008c05581eb01e219646988001007205c401480e302aa006c39590f907060fdc26e8e951f8a004c19c8c0c8053038c2c680931a564b5c4724001801e04640948659022e0c6c0aa872b06c6357c37a88c1118e232c0008b61100a22243bd89f113be478c07c8a2518060da40fe85ff006a073c782815d029e28b403a8127038606f41298341021a06c476e4001822e04640aa81290cb21cac1b180011abe1c9445f8afd0052153c0ca8187031e41fc2628c2f095a49942cd862701da0a5414e86dd0bfe0502014c1b900d60622000c31b0dee230446388bf11962d84402888915fa2ed43bd81830052382c4ea89cd13a235146b4840517da3c2479686e509721a1c2e9815f036e000201fc2d1007d04660948659022e0c6c0aa872b06c643e41fb84dd018e30fc09981cf0b3a167c08c85ff0081045e0948d31020f17c432c80511f5225e42cc81550e56045c13a815d02c204bc083868d037213bc1ab85ec82530c6c00680f117b607ac0b4839306362b9c094416993ae27643368b5f02aa05a20c1c54f17fe45340dc417582aa0e040ba80f082cf01b4232816681bf037c041408f981a1694606808f0b460e7c1d080fd224e13fa0bac6490e5643e402bc0570032042e085813f0989029e09c814f09ba135c06d80a682d3153c08f415d82d205840a784dc82b70e4c0accbff20fd054e90e907e82a328cc1c989d88293052426c414f80323ad40dc4129825200320a4c1f503d2135a095c1c509b9014e02383630116014c4098afd02561ce209dc0a709b104ce2e181cf187d04be03a854109b205a4395412b82aa1cbc2a780f1023d04a60aa872f01e2047c092c54f0e6d047e392872904f206240dc8aad2479043e0c98188821704e4076844d00d903b60c685a70c4903ae2cc8cf48183014406040d7826606e2067c3190105) (ReplayFast.packedGroup 6 0xcc00280090162008c01c808d008e14a41bb801517ce038c001817111b20b642c68b67199a22541c6854f0c2a184c115842b06b203340c440098032010c35c8019006600c437b88c1118e22fc464888915fa2ed46748ee90192037c04e807f212642d42b5800b007e02fc06d858d1ba2363c1fe838d0a9e002201fc053028a01cc01f4033803200cc0588023011a14a41bb801518ce000c0b8808316ce02a4666838d01960592019c0190066010e04b80ed17f100ce35c8019008607f437b88c1118e22fc3c9888915fa00c4774809d216a15ac02f86b90dee230445f8afd176a232467490b5001602f40298179007d002e8498b070116038407880851c5e4b7c39980330b92002a01fc2d9028a00fc00b80cd07420d6a018c6f711961dec45f8afd11822d8459480af121a27dc0828a4f1b6e424c1bb809f216a15ac296810900621e740328263034e3212021c1fd0dee2304594801b159e012200dc0af000e273a00cc0190162008c01c8043000a011c05e80410126014404c86910d26053402992b70035010e01c802301620084023804301260156130805181c6000c7f68d2a808702f401c80230162010c071800302e2163452788d911a2225457e86131b1e10ac2a782d9017245fc06940438bfe191c0d4805107ee015a010c0b1000e238c0854019803200845128097125a272c8f183771c5a2fdc46088c7117e14bc2968b2916c222245da8a4f0082283c0218a2d20a6103c4f88405037a0d2c08481e10aaa0df45f64043812e293c49680bd0d72181c04c80310cd20b2c5d689f080430064002805500da1bdc45f8afd006e010c2b580750042424c85a80b70f5601c45da891d13d2281c202855300f501d648c809f143901c66958911013d00de05e803680db0064002805500830b64606917f0b3a05cc020818a806f026433487330e6a153c1c68053006e01c202ac6b900fa0ddc48289d5136e38b45fb88c1118e22fc297852d16c2234c4448afd216a050c4eb80310b3629ac4be4021938634ac4de401980421bdc4608b61165217fc03a8097000e0ddc5f38a4f13be149431780c100aa01440df806d003212440dd81c9032e03cc062407580421bdc45f8afd03fa1ae403a804304c2012203ac0210dee22fc57e88c1165202f400380750bfe0b641308343071a2f9c52785250c5e030402a805102cd01d611d81590cd20262021c09d01c2363c05f40218042025c04e86f31182231c45f8b61100a1e4c4448afd212642d42b580810fda010c037c09d03fa0b645d4805f817e16340374057894a17fc2cd864700be045402a84c5011211b407d40218bfe01e437b88c1165200844ef82d917f2293c292862f01820154028818701fa0e7c8a540218bfe02f403c80c705b22ea401083f707ea015c16c85ff00aa308c07e82c300ea11b407440218bfe0b6437b88c11652178c02a80510b8a073c0ed8020818f0ddc4828dc5013e18bc1ea89d680af2e3c014c13900ee053a010c06d004201dc014402189ba03040638187004230fa014c1af00e9006e16c805700a603cc7fb835b00ea05b40148019031a064c00d410b8162001c1c98e0b102a3e9408940cb85b2435a000c001019502a600080a8820f00040bf40a38002028a00ac00100290416000816e8203000430c40ff80021872031c00100c503e6000816281e7000414340f1800248ea076c0010699039e00091fc81cb000476340e18002463a06fc0012359036e00091ce81b300047cf40d18002493a042c001010903360008ddc8193000449440bf800228aa05ec001019902c600080b0816700044d940af800227fa056c001146102760008a22812f000451c408b8002283203fc001139101f600089dc808700049278dd10085015e0d7864b00ad01ce0c38193017101be0008a23023604343e98101108a28ac8e780c880d700044f7404380022774927804280bf1b646dc862480b7478404f841724ad0126000892913ba493c1678365179633ec7058b49024244d42ad83c1050a0f2c3f882bb00b6017c12e8ef30091019e000802301620594037809280c315745e681811ad101661bf8b2517ed014e09c8dc1021501362a98bbd0dee0fec45f8c5b0bcd00fe0c38028806f063405c4029821e06e409f80168003003c000401b81ce06ea000c01b00022ea4014859b0c9204d4076818d0d2618ac93d82151e0a1b3456b40298c92042c014819b00ad00a60a282d921f20d6c1af83a10482005c03a8193035601ca010c3630cc1000601080e30046006c000808d01e600a40238393059e0d9401b8039000a374402c88e511c623a403087fb1d662014674854f01560cec1748ea90462041201bc023006e024c0028593055d00ce29380968053008407180230002000c04680f31a6200e40b8804d0b1a024c0b280591a5612c447288e31caa2ee46998bb70f2613943098407158a00fc63088430a4e10ba010c021145a00a44eb924d1796495c39b854f00c20012014c01b005200dc0264029804200044fc8a2d140e34c42a98a1d063613f45de4021803600842c68033005200dc51289d5000a47cc5e5812500c100a601980210b1a00a40298a25231a4322029c6e5003619647d485af039e0f9c18d86f711822c1c5b084c70a4a1cac1b18fee806732ac010c029003600840198037009a277c18d80f923c6))) (q (q (ReplayFast.packedGroup 5 0x2762000c0010022001200ac00306361bdc45f8afd007a002a002c003000a0032008c31b00061bdc45f8afd118e20e44608b2916a2040c006800b002200dc6808c370aa62cc4015829a80030054081831b0006003400e801b0192027405680ff015e01fc37b8b0500022304463802d072a0e5c2ab8b0716c2341c59b8131021200bc7378022803703dc18d86f51182006c16c8b2900761bd445f8afd118e222468388c11652007c088873516be0e342a78313098613fa00fc003006900767488b41092a140c07b801d22d62e6400f8028802b040c0fe8031002900f661b83af029500ee0018acf13f5002e001800b14110056001800d002a004418d86f7117e2bf44608b2916a234040058451006e00ec48c918d010e0a6a01dc31b0dee22fc57e8061075602ea01bcfcf13cd002e18d86f711822ca468088bf15fa24446db83ab0ad6002a008c003143e0f5c4f58011141100c618d8003001a1bd446088bf16522bf4018803305b2435c1c6873501fe00d6567814a8067000c00d80e5013900c60018e911682153c24a813705b20282014c003008a3a22012c0ab007a09840714023804a0ad403440199a0236dc005d03b02623a840344009801e025a002c0e10145000e002800b0b8e041c00481d9062e0c64334868d0d2a10cc07a80a50106000c01185170742366c023400b801e002c0048165012600e401180b1012a0154023401581c2022c04e806b0023018405a400b801200440048005004602c418a800b011a14a400a800302e22d9c054838d05b239f2008c0cf0009002e7488b41092a008c08181130a0602c418a8187062e03d45b98b9909ae4454023400986360016007800501620024008808d06ee005c01a800b008d005e033808c8023001401180090042030a005c5f10b3200fc02e81950021001600b80090b3200140058408800b00142cc8c0d00f9002e0048017001616646068005120a027c4eb4017802e010c00b80090be2166400c80af0062002400b80190d7207f402485990051006637b88c10b32006c01486f71182006c20b86f7117e2ed457e88c1165217c42cc8b7d05b228fc00c84331aca1c5409f8b52805325b40c3808e80372ca45f385290035005e004859912f2045400b8097082e0ddc6e286f70c5e230407580070052277a00bc00903fa1ae400b8d310091005e00489790b32045403b80170dee22fc57e8033006e029a019c6f7117e2bf44608b6100b5005e4bc8599022a01dc2f88016802304fc048801f002100c6026808a802f2ba44b6818701ae005a00cc529256603644868dcd0aa62dec334803b024606046d0400b81de22f476140098032) (ReplayFast.packedGroup 4 0x23400b8c670a5202a40418be721c20b6446c838d1a0e435c0bb82b901e9001601c80030042011c06e802501610006001800d0022001400a800300220034002800100160c6c00186f7117e2bf484a838d0aa604dc5fc82d90202149409d401180020c6c001800d00221bdc46088c7117e23244658b0716c2341c57e8b570ef63d2400d801301f202b407f80af0ad60eac7388c65005e436c0d1401383fa0c6c37b88c1117e2bf401982d9160e3324009831b0dee23245ab8f49117e2bf4463888911822ca401d8a4f1a0219cc5828cc70c760e3418581df0ba217543738059075609fa00dc31b00061bdc4648b571e9222fc57e88c71a0e23045b08b07001a006c04e80f9015a03fc05780b30ad60eac8498063217200bc084802d0efe0dac027401b86361bdc4608b0719920c6c37b88c916ae3d244608b2900762c1466381850dee230459488bf15fa0072008c0010636000c0068011013a02b40598bf1160a230446388bf01a20e5c1ca879311122bf403780408023000c18d80010dee22fc57e800d00f2004439a8b5f030a0c6c37b88c916ae3d2445f8afd11822ca400d801d8756006200dc31b00061bdc4648b571e92232c3bd8ce9117e2bf44608b29143e074485a806500950046465877b11822ca418d8003249209841bb8a4f04a2)) (q (ReplayFast.packedGroup 2 0x1cbc00080050279000600180010b3217d45be86690186000c04d80b080070c6c00186f5117e2bf400480011a62000403e80e7058a33ea001c001063634c4007837700061bd446088bf11962ca45b0800715fa1dec01389d913be0eac2ad8018800b34c4000c00f0006003400080dd007219cc0588377000a) (ReplayFast.packedGroup 0 0x180d50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h32 h44 h45 h48 h52 h58 h59 h61 h64 h90 h91 h100 h105 h114 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z954,Z4122,Z954,Z954⟩,Z1751,(R u114 Z2688 114)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3773,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),(R u7 Z1976 7),Z2819⟩,⟨⟨Z522,Z3905,Z522,Z522⟩,(R u91 Z1356 91),Z2252,Z3097⟩,⟨⟨(R u7 Z703 7),Z3996,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1516,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3353⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3623,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z998,Z4155,Z998,Z998⟩,(R (R Z1820 u44 44) u52 52),Z2742⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3824,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),(R u48 Z2019 48),Z2844⟩,⟨⟨Z577,Z3931,Z577,Z577⟩,(R u26 Z1391 26),(R (R Z2327 u105 105) u125 125),Z3200⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4018,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u91 Z1572 91),(R u121 Z2525 121),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1039,Z1892,(R Z2776 u50 50)⟩,⟨⟨(R u65 Z408 65),Z3859,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1196,Z2124,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z625,Z3952,Z625,Z625⟩,(R Z1453 u61 61),Z2372,Z3247⟩,⟨⟨(R u65 Z826 65),Z4042,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 Z1610 32) u64 64),(R (R u114 Z2591 114) u122 122),Z3452⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3719,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1074 6),(R u70 Z1940 70),Z2794⟩,⟨⟨(R Z472 u90 90),Z3881,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u121 Z1261 121),Z2181,Z2910⟩,⟨⟨(R u70 Z667 70),Z3974,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),Z2419,Z3318⟩,⟨⟨Z902,(R Z4102 u100 100),Z902,Z902⟩,(R u65 Z1682 65),Z2627,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z973 u52 52),Z4128,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1763,Z2701⟩,⟨⟨(R u71 Z308 71),Z3789,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),(R u71 Z1991 71),Z2824⟩,⟨⟨(R Z550 u44 44),(R Z3915 u100 100),(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1365 91),(R (R Z2270 u100 100) u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4004,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1530 u90 90) u96 96),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3641,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4159,Z1003,Z1003⟩,(R (R Z1825 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z368,Z3829,Z368,Z368⟩,Z1158,(R u48 Z2028 48),Z2849⟩,⟨⟨Z583,Z3935,Z583,Z583⟩,Z1395,(R u48 Z2341 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4023 u45 45),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u91 Z1578 91),(R u121 Z2532 121),Z3425⟩⟩,⟨⟨⟨Z161,Z3690,Z161,Z161⟩,Z1048,Z1905,Z2781⟩,⟨⟨(R u26 Z424 26),Z3863,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1214 u96 96),(R (R Z2140 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z633,Z3958,Z633,Z633⟩,Z1457,(R Z2378 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4046,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1640,Z2606,Z3488⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3746,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1089 70),(R u70 Z1947 70),Z2806⟩,⟨⟨Z481,Z3885,Z481,Z481⟩,(R u26 Z1283 26),(R (R Z2194 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z676 70),Z3978,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1486 26),Z2424,Z3323⟩,⟨⟨(R Z924 u27 27),(R Z4108 u100 100),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1695,(R Z2642 u123 123),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,(R Z4134 u45 45),Z978,Z978⟩,Z1784,Z2713⟩,⟨⟨(R u71 Z312 71),Z3803,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R u71 Z1999 71),Z2835⟩,⟨⟨Z557,Z3919,Z557,Z557⟩,(R (R u91 Z1373 91) u123 123),Z2304,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4008,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),(R u57 Z2503 57),Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3651,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z4163,Z1022,Z1022⟩,Z1879,Z2755⟩,⟨⟨(R u1 Z379 1),Z3833,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1172 32),(R u57 Z2067 57),Z2855⟩,⟨⟨Z609,Z3940,Z609,Z609⟩,Z1421,Z2346,Z3231⟩,⟨⟨(R u1 Z798 1),Z4029,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1589 32),(R u114 Z2573 114),Z3434⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3707,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1056 u69 69),(R u6 Z1918 6),(R u114 Z2785 114)⟩,⟨⟨(R u26 Z437 26),Z3873,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u57 (R u26 Z1225 26) 57),Z2156,Z2896⟩,⟨⟨(R u6 Z644 6),(R Z3962 u45 45),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1465,(R u48 Z2387 48),Z3292⟩,⟨⟨(R u26 Z847 26),Z4080,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1653 1),(R (R Z2616 u52 52) u59 59),Z3500⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3757,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1952,Z2810⟩,⟨⟨Z504,Z3897,Z504,Z504⟩,(R (R u26 Z1293 26) u58 58),Z2203,Z3052⟩,⟨⟨Z686,Z3982,Z686,Z686⟩,Z1491,(R Z2430 u112 112),Z3328⟩,⟨⟨(R u91 Z933 91),(R Z4112 u100 100),(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1718 u50 50),(R u114 Z2674 114),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z986,(R Z4138 u45 45),Z986,Z986⟩,(R Z1795 u100 100),Z2729⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3811,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R u71 Z2004 71),Z2839⟩,⟨⟨Z569,Z3927,Z569,Z569⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2323 u105 105) u125 125),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z735,Z4012,Z735,Z735⟩,Z1549,(R u121 (R u114 Z2516 114) 121),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3656,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1032,Z4167,Z1032,Z1032⟩,Z1884,Z2762⟩,⟨⟨(R u65 Z396 65),Z3840,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1181 32),(R u57 Z2080 57),Z2859⟩,⟨⟨Z616,Z3944,Z616,Z616⟩,Z1430,Z2361,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),(R Z4036 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1599 32),(R u114 Z2580 114),Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3713,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1065 6),(R u6 Z1924 6),(R u114 Z2790 114)⟩,⟨⟨Z454,Z3877,Z454,Z454⟩,(R u121 (R u91 Z1255 91) 121),(R (R Z2166 u105 105) u122 122),Z2906⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),(R u48 Z2392 48),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u114 Z878 114),Z4086,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u65 Z1670 65),Z2621,Z3508⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3761,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),(R u7 Z1967 7),Z2814⟩,⟨⟨(R u91 Z512 91),Z3901,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1350 91),(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z695 7),(R Z3992 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1496 32),(R u48 Z2437 48),Z3337⟩,⟨⟨(R u91 Z942 91),Z4118,(R u91 Z942 91),(R u91 Z942 91)⟩,(R Z1741 u100 100),Z2680,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z957,(R Z4123 u45 45),Z957,Z957⟩,Z1752,Z2691⟩,⟨⟨(R u71 Z301 71),Z3784,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),(R u7 Z1977 7),Z2820⟩,⟨⟨Z527,Z3906,Z527,Z527⟩,(R u91 Z1359 91),Z2253,Z3098⟩,⟨⟨(R u7 Z704 7),(R Z3997 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1517,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3359⟩⟩,⟨⟨⟨Z35,Z3629,Z35,Z35⟩,⟨Z999,Z4156,Z999,Z999⟩,(R Z1821 u44 44),Z2745⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3826,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R u48 Z2022 48),Z2845⟩,⟨⟨Z578,Z3932,Z578,Z578⟩,(R u32 Z1392 32),(R (R Z2328 u105 105) u125 125),Z3204⟩,⟨⟨(R u32 Z751 32),(R Z4020 u100 100),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u91 Z1573 91),(R u121 Z2528 121),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,Z1895,(R Z2778 u50 50)⟩,⟨⟨(R u65 Z411 65),Z3860,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1202,Z2126,(R Z2882 u52 52)⟩,⟨⟨(R Z627 u69 69),(R Z3955 u100 100),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1454 u61 61),Z2374,Z3257⟩,⟨⟨(R u65 Z830 65),Z4043,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1611 32) u64 64),(R (R u114 Z2592 114) u122 122),Z3458⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3721,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),(R u70 Z1941 70),(R u114 Z2796 114)⟩,⟨⟨(R Z473 u90 90),Z3882,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u26 Z1272 26),Z2188,Z2911⟩,⟨⟨(R u70 Z668 70),Z3975,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1481,Z2420,Z3319⟩,⟨⟨Z905,(R Z4103 u100 100),Z905,Z905⟩,(R u65 Z1685 65),Z2632,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3606,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z975 u52 52),Z4129,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1768,Z2704⟩,⟨⟨(R u71 Z309 71),Z3791,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1126 7),(R u71 Z1993 71),Z2829⟩,⟨⟨(R Z551 u44 44),(R Z3916 u100 100),(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2271 u100 100) u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4005,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1533 u90 90) u96 96),Z2488,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3642,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z4160,Z1004,Z1004⟩,Z1852,(R Z2751 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3830,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,Z2034,Z2850⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3936,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u91 Z1409 91),(R u48 Z2342 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4026,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u91 Z1579 91),(R u114 Z2568 114),Z3427⟩⟩,⟨⟨⟨Z162,Z3696,Z162,Z162⟩,(R Z1051 u69 69),(R u6 Z1909 6),Z2782⟩,⟨⟨(R u26 Z427 26),Z3864,(R u26 Z427 26),(R u26 Z427 26)⟩,(R Z1215 u96 96),(R (R Z2141 u44 44) u58 58),Z2887⟩,⟨⟨(R u6 Z635 6),Z3959,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1459,(R Z2379 u112 112),(R Z3261 u125 125)⟩,⟨⟨(R u65 Z837 65),Z4047,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1644 1),Z2607,Z3489⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3749,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1091 70),(R u70 Z1949 70),Z2807⟩,⟨⟨(R Z495 u27 27),Z3886,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u26 Z1286 26),(R (R Z2195 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z677 70),Z3979,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1487 26),Z2425,Z3324⟩,⟨⟨(R u91 Z926 91),(R Z4109 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1698,(R Z2644 u123 123),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,(R Z4135 u45 45),Z979,Z979⟩,Z1786,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3805,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1132,(R u71 Z2000 71),Z2836⟩,⟨⟨Z562,Z3920,Z562,Z562⟩,(R (R u91 Z1374 91) u123 123),Z2306,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4009,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),(R u57 Z2505 57),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3652,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4164,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1880,Z2756⟩,⟨⟨(R u1 Z382 1),Z3835,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u32 Z1174 32),(R u57 Z2072 57),Z2856⟩,⟨⟨Z610,Z3941,Z610,Z610⟩,(R (R Z1427 u90 90) u96 96),Z2348,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4030,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1590 32),(R u114 Z2574 114),Z3436⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3708,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1057,(R u6 Z1920 6),(R u114 Z2786 114)⟩,⟨⟨(R u26 Z440 26),Z3874,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u57 (R u26 Z1226 26) 57),Z2158,Z2900⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,(R u48 Z2388 48),Z3295⟩,⟨⟨(R u26 Z856 26),(R Z4081 u45 45),(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1655 1),(R (R Z2618 u52 52) u59 59),Z3501⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3758,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),Z1958,Z2811⟩,⟨⟨(R u91 Z506 91),Z3898,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u26 Z1294 26) u58 58),Z2205,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3987,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1492 26) 32),(R Z2431 u112 112),Z3331⟩,⟨⟨(R u91 Z935 91),Z4113,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u114 Z1725 114),(R u114 Z2675 114),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3618,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z988,(R Z4139 u45 45),Z988,Z988⟩,(R Z1797 u100 100),Z2736⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3816,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),Z2011,Z2840⟩,⟨⟨Z572,Z3928,Z572,Z572⟩,(R u32 (R u26 Z1388 26) 32),(R Z2324 u105 105),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,Z1550,(R u121 (R u114 Z2519 114) 121),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3658,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,Z1886,Z2767⟩,⟨⟨(R u65 Z399 65),Z3841,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1186,(R Z2086 u45 45),Z2862⟩,⟨⟨Z618,Z3945,Z618,Z618⟩,(R Z1450 u61 61),Z2362,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z814,Z4037,Z814,Z814⟩,(R u32 Z1601 32),(R u114 Z2583 114),Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3715,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1067 6),(R u6 Z1925 6),(R u114 Z2791 114)⟩,⟨⟨Z460,Z3878,Z460,Z460⟩,(R u121 (R u91 Z1257 91) 121),(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,(R Z1477 u125 125),Z2399,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u114 Z884 114),Z4087,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u65 Z1673 65),Z2623,Z3509⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3762,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,(R u7 Z1968 7),Z2815⟩,⟨⟨Z513,Z3902,Z513,Z513⟩,(R u91 Z1351 91),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3993,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1497 32),(R u48 Z2439 48),Z3339⟩,⟨⟨Z947,Z4119,Z947,Z947⟩,Z1746,Z2682,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3591,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z963,Z4126,Z963,Z963⟩,Z1754,(R Z2698 u100 100)⟩,⟨⟨(R u71 Z302 71),Z3786,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),(R u7 Z1978 7),Z2821⟩,⟨⟨Z529,Z3911,Z529,Z529⟩,(R u91 Z1360 91),Z2259,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),(R Z3998 u45 45),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1528 u90 90) u96 96),(R (R u48 Z2459 48) u64 64),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,Z4157,Z1001,Z1001⟩,(R (R Z1823 u44 44) u52 52),(R Z2747 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3827,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),Z2023,Z2846⟩,⟨⟨Z579,Z3933,Z579,Z579⟩,(R u32 Z1393 32),Z2329,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4021,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1575,(R u121 Z2529 121),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1043,(R Z1900 u69 69),(R Z2779 u50 50)⟩,⟨⟨(R Z417 u105 105),Z3861,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1210 u96 96),Z2135,(R Z2883 u64 64)⟩,⟨⟨(R Z628 u69 69),(R Z3956 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1455,(R Z2376 u112 112),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4044,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 Z1612 32) u64 64),(R (R u114 Z2593 114) u122 122),Z3477⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3722,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),(R u70 Z1944 70),(R u114 Z2797 114)⟩,⟨⟨Z474,Z3883,Z474,Z474⟩,(R u26 Z1275 26),(R (R Z2191 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z670 70),Z3976,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u26 Z1482 26) 32),Z2421,Z3320⟩,⟨⟨Z911,(R (R Z4104 u45 45) u100 100),Z911,Z911⟩,(R Z1687 u105 105),Z2639,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3610,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z976 u52 52),Z4130,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1769,Z2707⟩,⟨⟨(R u71 Z310 71),Z3792,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),(R u71 Z1994 71),Z2833⟩,⟨⟨(R Z552 u44 44),Z3917,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2274 u100 100) u112 112),Z3158⟩,⟨⟨(R u71 Z723 71),Z4006,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,(R u57 Z2499 57),Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3644,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z4161,Z1013,Z1013⟩,Z1864,(R Z2752 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3831,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1168 32),(R (R Z2059 u100 100) u112 112),Z2853⟩,⟨⟨(R (R Z606 u5 5) u45 45),Z3937,(R (R Z606 u5 5) u45 45),(R (R Z606 u5 5) u45 45)⟩,(R u91 Z1410 91),(R u48 Z2343 48),(R Z3210 u122 122)⟩,⟨⟨Z792,Z4027,Z792,Z792⟩,(R Z1584 u96 96),(R u114 Z2570 114),Z3432⟩⟩,⟨⟨⟨Z163,Z3697,Z163,Z163⟩,(R Z1053 u69 69),(R u6 Z1912 6),Z2783⟩,⟨⟨(R u26 Z431 26),Z3866,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1216,(R (R Z2143 u44 44) u58 58),Z2890⟩,⟨⟨(R u6 Z638 6),Z3960,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,(R Z2381 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z840,(R Z4078 u100 100),Z840,Z840⟩,(R u1 Z1647 1),Z2613,Z3491⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3752,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1093 70),(R u70 Z1950 70),Z2808⟩,⟨⟨(R Z500 u27 27),Z3895,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u26 Z1291 26) u58 58),(R Z2196 u59 59),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1488 26),Z2427,Z3325⟩,⟨⟨(R u91 Z929 91),(R Z4110 u100 100),(R u91 Z929 91),(R u91 Z929 91)⟩,Z1704,(R Z2645 u123 123),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R Z4136 u45 45),Z981,Z981⟩,Z1789,(R Z2722 u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3806,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),(R u71 Z2002 71),Z2837⟩,⟨⟨Z563,(R Z3921 u45 45),Z563,Z563⟩,Z1375,Z2311,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4010,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1543 32),(R u57 Z2506 57),Z3385⟩⟩,⟨⟨⟨Z88,Z3653,Z88,Z88⟩,⟨(R Z1027 u5 5),Z4165,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1881,Z2757⟩,⟨⟨(R u1 Z383 1),Z3837,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1176,(R u57 Z2074 57),Z2857⟩,⟨⟨Z612,Z3942,Z612,Z612⟩,Z1428,(R Z2354 u45 45),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4031,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1593 32),(R u114 Z2577 114),Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3710,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),(R u6 Z1921 6),Z2787⟩,⟨⟨Z443,Z3875,Z443,Z443⟩,(R u57 Z1234 57),Z2161,Z2902⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,(R u48 Z2389 48),Z3301⟩,⟨⟨(R Z868 u50 50),Z4084,(R Z868 u50 50),(R Z868 u50 50)⟩,(R u1 Z1656 1),(R (R Z2619 u52 52) u59 59),Z3505⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3759,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),(R u7 Z1962 7),Z2812⟩,⟨⟨Z507,Z3899,Z507,Z507⟩,(R (R u26 Z1295 26) u58 58),Z2214,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3988,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u26 Z1493 26) 32),(R Z2432 u112 112),Z3333⟩,⟨⟨Z937,(R Z4114 u45 45),Z937,Z937⟩,(R u114 Z1727 114),(R u114 Z2677 114),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3619,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z4153,Z992,Z992⟩,Z1800,Z2738⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3817,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),(R u48 Z2013 48),Z2841⟩,⟨⟨Z574,Z3929,Z574,Z574⟩,(R u26 Z1389 26),(R (R Z2325 u105 105) u125 125),Z3198⟩,⟨⟨(R u32 Z745 32),Z4014,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1560 u27 27),(R u121 (R u114 Z2522 114) 121),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3660,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1035,Z1889,Z2768⟩,⟨⟨(R u65 Z402 65),Z3854,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1190,Z2117,Z2863⟩,⟨⟨Z619,Z3946,Z619,Z619⟩,(R Z1451 u61 61),Z2363,Z3245⟩,⟨⟨(R u65 Z821 65),Z4038,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1604 32),(R (R u114 Z2588 114) u122 122),Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3716,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),(R u70 Z1935 70),(R u114 Z2792 114)⟩,⟨⟨(R Z468 u90 90),Z3879,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u121 (R u91 Z1258 91) 121),(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨(R u70 Z661 70),Z3972,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2401,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R Z892 u90 90),Z4088,(R Z892 u90 90),(R Z892 u90 90)⟩,(R u65 Z1676 65),Z2624,Z3510⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,(R u7 Z1971 7),Z2817⟩,⟨⟨(R u91 Z516 91),Z3903,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1353 91),(R Z2221 u123 123),Z3095⟩,⟨⟨(R u7 Z700 7),Z3994,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1499 26),(R u48 Z2444 48),Z3341⟩,⟨⟨Z951,Z4120,Z951,Z951⟩,Z1748,(R u114 Z2684 114),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z4127,Z972,Z972⟩,Z1760,Z2700⟩,⟨⟨(R u71 Z303 71),Z3787,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),(R u71 Z1988 71),Z2823⟩,⟨⟨Z532,Z3912,Z532,Z532⟩,(R u91 Z1362 91),Z2265,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z4003,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1529 u90 90) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3633,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4158,Z1002,Z1002⟩,(R (R Z1824 u44 44) u52 52),(R Z2748 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3828,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),(R u48 Z2025 48),Z2847⟩,⟨⟨Z580,Z3934,Z580,Z580⟩,(R u32 Z1394 32),(R u48 Z2340 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4022,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1576,(R u121 Z2531 121),Z3424⟩⟩,⟨⟨⟨Z141,Z3689,Z141,Z141⟩,Z1045,(R Z1901 u69 69),(R u114 Z2780 114)⟩,⟨⟨Z421,Z3862,Z421,Z421⟩,(R Z1213 u96 96),(R (R Z2138 u44 44) u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z632 u69 69),Z3957,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1456,(R Z2377 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4045,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 Z1613 32) u64 64),Z2594,Z3486⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3724,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1086 70),(R u70 Z1946 70),Z2803⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,(R u26 Z1280 26),(R (R Z2193 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z674 70),Z3977,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1485 32),Z2422,Z3321⟩,⟨⟨(R Z919 u27 27),(R Z4107 u100 100),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1693,(R Z2641 u123 123),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z977 u52 52),Z4131,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1783,Z2710⟩,⟨⟨(R u71 Z311 71),Z3801,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R u71 Z1997 71),Z2834⟩,⟨⟨(R Z553 u44 44),Z3918,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 Z1372 91) u123 123),(R (R Z2275 u100 100) u112 112),Z3178⟩,⟨⟨(R u71 Z726 71),Z4007,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),(R u57 Z2502 57),Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3645,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z4162,Z1019,Z1019⟩,(R (R Z1874 u5 5) u45 45),Z2753⟩,⟨⟨(R u1 Z377 1),Z3832,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1170,(R (R Z2062 u100 100) u112 112),Z2854⟩,⟨⟨Z607,Z3938,Z607,Z607⟩,(R u91 Z1411 91),(R u48 Z2345 48),Z3211⟩,⟨⟨(R u1 Z795 1),Z4028,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1588 32),(R u114 Z2571 114),Z3433⟩⟩,⟨⟨⟨Z164,Z3701,Z164,Z164⟩,(R Z1055 u69 69),(R u6 Z1915 6),(R u114 Z2784 114)⟩,⟨⟨(R u26 Z433 26),Z3868,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u57 (R u26 Z1223 26) 57),Z2154,Z2894⟩,⟨⟨(R u6 Z642 6),(R Z3961 u45 45),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,Z2382,Z3291⟩,⟨⟨Z845,Z4079,Z845,Z845⟩,(R u1 Z1650 1),(R (R Z2615 u52 52) u59 59),Z3495⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u70 Z1951 70),Z2809⟩,⟨⟨(R u91 Z503 91),Z3896,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u26 Z1292 26) u58 58),Z2201,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z682,Z3981,Z682,Z682⟩,Z1490,(R Z2429 u112 112),Z3327⟩,⟨⟨Z931,(R Z4111 u100 100),Z931,Z931⟩,(R Z1716 u50 50),(R Z2646 u123 123),Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z984,(R Z4137 u45 45),Z984,Z984⟩,(R Z1794 u100 100),(R Z2726 u61 61)⟩,⟨⟨Z315,Z3810,Z315,Z315⟩,(R u71 Z1142 71),(R u71 Z2003 71),Z2838⟩,⟨⟨Z568,(R Z3922 u45 45),Z568,Z568⟩,(R u32 (R u26 Z1386 26) 32),Z2317,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4011,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1544 32),(R Z2511 u50 50),Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3654,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1028 u5 5),Z4166,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1883,Z2761⟩,⟨⟨(R u1 Z386 1),Z3839,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1178 32),(R u57 Z2078 57),Z2858⟩,⟨⟨Z613,Z3943,Z613,Z613⟩,Z1429,Z2360,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4034,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1595 32),(R u114 Z2579 114),Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3712,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R u6 Z1923 6),Z2788⟩,⟨⟨Z451,Z3876,Z451,Z451⟩,(R u57 Z1235 57),(R (R Z2164 u105 105) u122 122),Z2903⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,(R u48 Z2390 48),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u114 Z875 114),Z4085,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1661,(R Z2620 u59 59),Z3506⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3760,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),(R u7 Z1965 7),Z2813⟩,⟨⟨(R u91 Z510 91),Z3900,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1349 91),(R (R Z2217 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z3991 u100 100),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1494 26) 32),(R Z2433 u112 112),Z3335⟩,⟨⟨(R u91 Z939 91),Z4117,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u114 Z1736 114),Z2678,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z995,Z4154,Z995,Z995⟩,Z1803,Z2739⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3823,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),(R u48 Z2016 48),Z2843⟩,⟨⟨Z575,Z3930,Z575,Z575⟩,(R u26 Z1390 26),(R Z2326 u125 125),Z3199⟩,⟨⟨(R u48 Z746 48),Z4015,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u91 Z1571 91),(R u121 (R u114 Z2523 114) 121),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1037,Z1890,(R Z2775 u50 50)⟩,⟨⟨(R u65 Z405 65),Z3858,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,Z2122,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z622,Z3951,Z622,Z622⟩,(R Z1452 u61 61),Z2365,Z3246⟩,⟨⟨(R u65 Z824 65),(R Z4039 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1609 32) u64 64),(R (R u114 Z2589 114) u122 122),Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3718,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1073 6),(R u70 Z1938 70),Z2793⟩,⟨⟨(R Z471 u90 90),Z3880,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u121 Z1260 121),Z2170,Z2909⟩,⟨⟨(R u70 Z664 70),Z3973,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),(R Z2408 u45 45),Z3317⟩,⟨⟨Z898,Z4089,Z898,Z898⟩,(R u65 Z1679 65),Z2626,Z3512⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3764,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1113 7),(R u7 Z1973 7),Z2818⟩,⟨⟨(R u91 Z519 91),Z3904,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1354 91),(R (R Z2222 u105 105) u123 123),Z3096⟩,⟨⟨(R u7 Z701 7),Z3995,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1500 26),(R u48 Z2450 48),Z3351⟩,⟨⟨Z952,Z4121,Z952,Z952⟩,Z1749,(R u114 Z2686 114),Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
