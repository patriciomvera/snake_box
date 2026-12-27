import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 131956025983066) (lf 548883) (lf 548883)) (lf 12617949348) (lf 139103053766813) (lf 3522835)) (node (lf 1712273) (lf 1613893) (lf 1603340847750348836) (lf 3457387)) (node (lf 1302559) (lf 129206509461699) (lf 139104127639725) (lf 13422878792)) (node (lf 58827831877675) (lf 981902380739608722) (lf 140754200363224) (lf 12483625018))) (node (node (node (lf 73735) (lf 16644915306) (lf 73735) (lf 73735)) (lf 105016045559979) (lf 69825364451407) (lf 3522875)) (node (lf 99516339658901) (lf 8412670172895966150788) (lf 136904835899593) (lf 3187075)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 7584211023) (lf 2031751)) (node (lf 3288703019) (lf 999917878962077846) (lf 1720444884026638398) (lf 14631207002))) (node (node (lf 368645) (lf 139100906021045) (lf 140202699579551) (lf 3375445)) (node (lf 972865490711134344) (lf 1646665) (lf 131407546245323) (lf 1474565)) (node (lf 11476983971) (lf 14027448519) (lf 1144046262788374702) (lf 14362001425)) (node (lf 1433647) (lf 9150593986187843240136) (lf 141304224751857) (lf 138550948364346))) (node (node (lf 1302673) (lf 140200551866543) (lf 9445746397716005126304) (lf 3318163)) (node (lf 837756402579759250) (lf 7969930299079227113608) (lf 68727060930661) (lf 16107044869)) (node (lf 1368103) (lf 132506252353743) (lf 132507057856721) (lf 17046839422)) (node (lf 8781505959783715651750) (lf 1810525) (lf 3416479) (lf 128657088397396)))) (node (node (node (node (lf 1597575) (lf 15302656100) (lf 1597575) (lf 1597575)) (lf 417831) (lf 139103322218701) (lf 3277083)) (node (lf 1812127763) (lf 46734412161093) (lf 130307497435301) (lf 3408241)) (node (lf 6375596055) (lf 1053955576194228418) (lf 139104396091597) (lf 14362402902)) (node (lf 102816082665643) (lf 186922681532436) (lf 208915598639164) (lf 14631108698))) (node (node (node (lf 1122439) (lf 138554572243056) (lf 1122439) (lf 1122439)) (lf 104466222637226) (lf 12913148743045081579550) (lf 3342661)) (node (lf 7822122132367603810436) (lf 4899528771) (lf 136905372803241) (lf 3416479)) (node (lf 123705863938201) (lf 15906480325) (lf 8523735147) (lf 17046757502)) (node (lf 4094009381) (lf 136903762043081) (lf 140203773386943) (lf 16107602032))) (node (node (lf 1286289) (lf 139100905971869) (lf 9371950412022486253726) (lf 3490133)) (node (lf 32437539397651) (lf 1477220814650114056) (lf 130857723322570) (lf 13422362629)) (node (lf 99517145063587) (lf 16040714443) (lf 1974385) (lf 1835025)) (node (lf 3154468903) (lf 52233044189259) (lf 1157564759124410608) (lf 119860189937736))) (node (node (lf 1433735) (lf 139650796044446) (lf 7181475939) (lf 3391845)) (node (lf 4093878293) (lf 8560262142083443753096) (lf 68727060930605) (lf 16912449541)) (node (lf 96218610196643) (lf 8265082710607389065360) (lf 8892402629997261095088) (lf 13423018056)) (node (lf 132503030849709) (lf 68725718605901) (lf 3547567) (lf 139652204838996)))) (node (node (node (node (lf 873787397950718084) (lf 16913268860) (lf 873787397950718084) (lf 873787397950718084)) (lf 3422871575) (lf 8265136760400524181660) (lf 3326245)) (node (lf 10403094675) (lf 97926681079912863791333380) (lf 129757741613220) (lf 3359091)) (node (lf 12819112095) (lf 5436448837) (lf 8855504637150434525356) (lf 1835143)) (node (lf 102816082649251) (lf 14832803989) (lf 140754468831420) (lf 16107503728))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (lf 104466155389082) (lf 140202833862875) (lf 3457353)) (node (lf 5838725143) (lf 5839052867) (lf 1117024664621449384) (lf 3359103)) (node (lf 1335331) (lf 5436465227) (lf 140203907735787) (lf 1474577)) (node (lf 12684992683) (lf 136904298930389) (lf 1153061708313116862) (lf 109963645616186))) (node (node (lf 1417373) (lf 1564735) (lf 141302345490641) (lf 3473751)) (node (lf 10404368998033204142098) (lf 119311039013061) (lf 1941613) (lf 14362001413)) (node (lf 125906229436579) (lf 8781650092566125297862) (lf 1657386792661942320) (lf 15704662122)) (node (lf 11879702695) (lf 1558297154224209946) (lf 3162371) (lf 131954818023496))) (node (node (lf 1695919) (lf 1597507) (lf 811075) (lf 3359079)) (node (lf 10537361557) (lf 58829979607107) (lf 132507057873125) (lf 1187975)) (node (lf 128104984289445) (lf 1794261) (lf 811059) (lf 1835160)) (node (lf 1080961229026328720) (lf 12839352759550854397980) (lf 3244301) (lf 128657222615126)))) (node (node (node (node (lf 1122437) (lf 16644866148) (lf 1122437) (lf 1122437)) (lf 34638710399019) (lf 1826911) (lf 3309867)) (node (lf 46731190509587) (lf 125908377215173) (lf 196819963920422) (lf 3506547)) (node (lf 14966579355) (lf 14027432139) (lf 1957999) (lf 15704580202)) (node (lf 837765199746654370) (lf 188022797295638) (lf 210015244632158) (lf 12483723322))) (node (node (lf 7379454313395251101828) (lf 8389107757) (lf 140202833862815) (lf 3342667)) (node (lf 963857191810515078) (lf 118211393167559) (lf 59930565173291) (lf 3473791)) (node (lf 3422871587) (lf 6375989323) (lf 140203907735727) (lf 13422362641)) (node (lf 12684992677) (lf 136904298930377) (lf 141304359002337) (lf 125356808634426))) (node (node (lf 253969) (lf 8523341855) (lf 123709622460577) (lf 3440987)) (node (lf 120409073885339) (lf 128106595131529) (lf 68726792478821) (lf 1835141)) (node (lf 125906229502117) (lf 12396716465226540220432) (lf 132507192107217) (lf 2031761)) (node (lf 16040452267) (lf 14967070923) (lf 3227907) (lf 117661971955796))) (node (node (lf 663569) (lf 13356277955) (lf 59930162520133) (lf 3506535)) (node (lf 12684894365) (lf 129206509478091) (lf 139104127639781) (lf 1474567)) (node (lf 1044928033423917192) (lf 1761475) (lf 17181909224) (lf 2031768)) (node (lf 417811) (lf 139103322218715) (lf 3162383) (lf 139652339056726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644784218) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12617949332) (lf 123709890928845) (lf 3227925)) (node (lf 1204243) (lf 55530236715075) (lf 130307766132933) (lf 3342701)) (node (lf 2080595991) (lf 129207314800843) (lf 139104396091621) (lf 14227767303)) (node (lf 58827831861283) (lf 1744981) (lf 2072701) (lf 13423149128))) (node (node (node (lf 188423) (lf 138554169589866) (lf 188423) (lf 188423)) (lf 105016045559963) (lf 69825364451359) (lf 3350935)) (node (lf 117108525703317) (lf 8412670172896167501956) (lf 136904835899561) (lf 3219847)) (node (lf 1318945) (lf 14832771277) (lf 7584210991) (lf 16912449543)) (node (lf 7315234859) (lf 136903762043093) (lf 1720444884026638398) (lf 1835188))) (node (node (lf 368669) (lf 139100906021037) (lf 8265145767599913156766) (lf 3391829)) (node (lf 972865490711117960) (lf 44535120453701) (lf 131407546245291) (lf 1474693)) (node (lf 93469629776035) (lf 14966989007) (lf 1080995317913600174) (lf 14362484822)) (node (lf 3288719403) (lf 8265118743802991411352) (lf 141304224751841) (lf 139650460008506))) (node (node (lf 1433745) (lf 140200551866527) (lf 9445746397715736690848) (lf 3342687)) (node (lf 981871590655615122) (lf 8560226109437932765320) (lf 62129722662989) (lf 16107217008)) (node (lf 3154436131) (lf 123709085556937) (lf 141303419314385) (lf 1376408)) (node (lf 1450033) (lf 51133398294605) (lf 3449251) (lf 131955623329876)))) (node (node (node (node (lf 1335443) (lf 15705309290) (lf 1335443) (lf 1335443)) (lf 417815) (lf 139103322218653) (lf 3178789)) (node (lf 3422773267) (lf 55530505183301) (lf 129757943210180) (lf 3441009)) (node (lf 6375858207) (lf 1679437) (lf 139104396091565) (lf 14630469639)) (node (lf 102815948431523) (lf 1531274456545656852) (lf 141304224653501) (lf 1835176))) (node (node (node (lf 1237127) (lf 139654083887216) (lf 1237127) (lf 1237127)) (lf 104466222637210) (lf 12913288357382577569822) (lf 3211591)) (node (lf 1237015) (lf 47834058006599) (lf 132506789159081) (lf 3441021)) (node (lf 725166411895472272) (lf 15906611405) (lf 7449960495) (lf 1245201)) (node (lf 7315365933) (lf 119311441666201) (lf 140754603065566) (lf 2031796))) (node (node (lf 1417361) (lf 851282596235411612) (lf 123710025212121) (lf 3359063)) (node (lf 50031738724379) (lf 1477224663142154248) (lf 130857723322538) (lf 13422862408)) (node (lf 125905424130211) (lf 14966972615) (lf 1657386792662171728) (lf 1835153)) (node (lf 7449468971) (lf 1558297154291458122) (lf 1157564759124345056) (lf 15034024008))) (node (node (lf 1695879) (lf 139650795946142) (lf 6778806339) (lf 3424613)) (node (lf 6241361941) (lf 1663051) (lf 68726792429645) (lf 16912523388)) (node (lf 92370185240710) (lf 8855378520966094717072) (lf 9445818464107209818288) (lf 14228324436)) (node (lf 132503030849705) (lf 68725718605853) (lf 3383707) (lf 119861129461846)))) (node (node (node (node (lf 172037) (lf 17047486590) (lf 172037) (lf 172037)) (lf 4228177943) (lf 9298167940976811278492) (lf 3162411)) (node (lf 10403111059) (lf 125907571876035) (lf 196819964149830) (lf 3391859)) (node (lf 14966595743) (lf 6241787981) (lf 9298240007368015970476) (lf 15301640199)) (node (lf 129204361715875) (lf 990910679573102740) (lf 140754468700348) (lf 2031784))) (node (node (lf 110512261243017) (lf 1548349) (lf 123710025195679) (lf 3490121)) (node (lf 118207768879251) (lf 5839118407) (lf 1080992018976014504) (lf 3383707)) (node (lf 2617548835) (lf 5436465223) (lf 132507192090831) (lf 1474705)) (node (lf 15906218155) (lf 136903762026697) (lf 140203706269886) (lf 116560715481146))) (node (node (lf 1679517) (lf 516155) (lf 141302345490593) (lf 3490135)) (node (lf 102815008792731) (lf 128107132035269) (lf 62129722712165) (lf 14362386518)) (node (lf 99517413531813) (lf 1712209) (lf 1657386792527724592) (lf 16107044881)) (node (lf 12819243183) (lf 122610379350171) (lf 3187075) (lf 16644636744))) (node (node (lf 927837191354318982) (lf 4765294659) (lf 811043) (lf 3408231)) (node (lf 12684861595) (lf 12175256455500821782594) (lf 139104396091627) (lf 1245319)) (node (lf 128104447385737) (lf 1745091) (lf 24831082546) (lf 15302066276)) (node (lf 1080961228892078224) (lf 12839492372788972978204) (lf 3260685) (lf 131955757547606)))) (node (node (node (node (lf 1220741) (lf 138553766936676) (lf 1220741) (lf 1220741)) (lf 33539064487979) (lf 52232909938767) (lf 3424567)) (node (lf 1243008891726479364) (lf 125908377247941) (lf 136905372803301) (lf 3539315)) (node (lf 12819095703) (lf 13758980293) (lf 7584211051) (lf 16107044871)) (node (lf 1053937981860438178) (lf 188022327394326) (lf 210015244632126) (lf 13423247432))) (node (node (lf 237585) (lf 8389107741) (lf 140202699612367) (lf 3178833)) (node (lf 88520954912905) (lf 927851487757353094) (lf 13355938164705535475786) (lf 3539327)) (node (lf 6644129827) (lf 6375989319) (lf 140203773485263) (lf 13422960712)) (node (lf 15906218149) (lf 123709622395033) (lf 141304358969585) (lf 128655343566906))) (node (node (lf 385041) (lf 8523341883) (lf 9445746397716005191888) (lf 3277149)) (node (lf 102815008776339) (lf 128107668971721) (lf 59930565189709) (lf 15301640197)) (node (lf 6641602578041397330052) (lf 123709085573325) (lf 141303419363561) (lf 16912449553)) (node (lf 12819226791) (lf 14967070875) (lf 3293443) (lf 119860995244116))) (node (node (lf 1187977) (lf 13624713411) (lf 1603340847750594628) (lf 3359083)) (node (lf 12684861589) (lf 120410282221763) (lf 130307900350669) (lf 1474695)) (node (lf 1044931881915957384) (lf 1761427) (lf 17181909208) (lf 16912679036)) (node (lf 3959840803) (lf 123709890977949) (lf 3211535) (lf 15034171482))))) (node (node (node (node (node (lf 1204359) (lf 138553095848026) (lf 1204359) (lf 1204359)) (lf 12148048020) (lf 139103322218709) (lf 3277077)) (node (lf 1812111379) (lf 55530505150531) (lf 130307766132901) (lf 3285391)) (node (lf 6375596059) (lf 129207314768067) (lf 132507057823949) (lf 14228185172)) (node (lf 10994520702001000833058) (lf 186923151433796) (lf 208915598770268) (lf 14228455508))) (node (node (node (lf 319495) (lf 139653681234026) (lf 319495) (lf 319495)) (lf 103916399583387) (lf 69825364418639) (lf 3522881)) (node (lf 117110136316053) (lf 1630279) (lf 128108474212521) (lf 3375485)) (node (lf 123705863954589) (lf 15906513101) (lf 69826572574799) (lf 16912539772)) (node (lf 3288703013) (lf 136904298930391) (lf 141304358887615) (lf 15302295652))) (node (node (lf 630829) (lf 139100906021021) (lf 9371954918371161129118) (lf 3424597)) (node (lf 1269787) (lf 1477224663142154308) (lf 130307900137643) (lf 12482723845)) (node (lf 1351717) (lf 16040730831) (lf 1144046262788145326) (lf 14630469649)) (node (lf 3288719399) (lf 9150562459341049888920) (lf 141304224686305) (lf 116561655005256))) (node (node (lf 1695889) (lf 105015844126878) (lf 9445746396616225063072) (lf 3514795)) (node (lf 1286173) (lf 8560262138234951729288) (lf 62129722662957) (lf 2031621)) (node (lf 319523) (lf 132506252353741) (lf 9445818464107210014928) (lf 1474712)) (node (lf 7583703087) (lf 68725718605909) (lf 3482023) (lf 16644735060)))) (node (node (node (node (lf 1597587) (lf 16107962480) (lf 1597587) (lf 1597587)) (lf 319511) (lf 139103053717709) (lf 3227941)) (node (lf 10109040946669330530323) (lf 55531042054213) (lf 129757943210148) (lf 3457393)) (node (lf 10805829787) (lf 5167996997) (lf 139104127590605) (lf 14630838362)) (node (lf 129204227498147) (lf 14564368581) (lf 139104127525053) (lf 15302197348))) (node (node (node (lf 1368199) (lf 16913465468) (lf 1368199) (lf 1368199)) (lf 855787295844155546) (lf 123710025195735) (lf 3342663)) (node (lf 47830836371475) (lf 5302198343) (lf 136904835670185) (lf 3473789)) (node (lf 1008894837821505680) (lf 8707854109071898132676) (lf 8523735119) (lf 1245329)) (node (lf 11879686315) (lf 136903762043033) (lf 140754603065534) (lf 16912908412))) (node (node (lf 1679505) (lf 1135011022429847708) (lf 141302345490653) (lf 3408215)) (node (lf 50031738707987) (lf 128106595147973) (lf 129758144315562) (lf 14227767301)) (node (lf 99517413499043) (lf 16040714439) (lf 1657386792662171696) (lf 15301640209)) (node (lf 4228243495) (lf 1558297154291458074) (lf 1157564758855909600) (lf 125357748158536))) (node (node (lf 1433759) (lf 4228358193) (lf 6778806307) (lf 3457381)) (node (lf 6241624093) (lf 58829979623499) (lf 68726792429613) (lf 17046683653)) (node (lf 95668787273862) (lf 8855446076609906966672) (lf 9445818464106941382832) (lf 14362542166)) (node (lf 132503030833321) (lf 68725718556749) (lf 3178765) (lf 15034138710)))) (node (node (node (node (lf 303109) (lf 128658162139236) (lf 303109) (lf 303109)) (lf 1396149972701069334) (lf 9298154428528259072156) (lf 3195179)) (node (lf 1269907) (lf 125907840311491) (lf 196819964149798) (lf 3424627)) (node (lf 10671579287) (lf 6241755205) (lf 9298226494919463764140) (lf 15301927012)) (node (lf 129205167055019) (lf 1761367) (lf 139104060407996) (lf 16912810108))) (node (node (lf 6198790635083801870468) (lf 8389107771) (lf 140202833862871) (lf 3162443)) (node (lf 118208171548823) (lf 98530627489893313900199942) (lf 1117024664621220008) (lf 3408255)) (node (lf 3422855203) (lf 6376005711) (lf 132507192090799) (lf 12482723857)) (node (lf 11879686309) (lf 119311307448473) (lf 141304359002361) (lf 117660227125306))) (node (node (lf 1679533) (lf 8523341883) (lf 141302345474265) (lf 3359067)) (node (lf 120407194837147) (lf 128107668906181) (lf 68727060930667) (lf 14630821978)) (node (lf 125905692598437) (lf 62127843418185) (lf 132507192107241) (lf 16107315312)) (node (lf 16040468655) (lf 14832853195) (lf 3195139) (lf 138551887888456))) (node (node (lf 139273) (lf 5033730115) (lf 7181459491) (lf 3424615)) (node (lf 14832345243) (lf 12175328513094859710530) (lf 132507057873101) (lf 1376263)) (node (lf 792726454291169416) (lf 1745043) (lf 141303956185305) (lf 15704719466)) (node (lf 483379) (lf 123709890978005) (lf 3293453) (lf 16644751446)))) (node (node (node (node (lf 1351813) (lf 139653278580836) (lf 1351813) (lf 1351813)) (lf 11584834534455804051498) (lf 69825364451415) (lf 3391803)) (node (lf 99516071190675) (lf 7822338331541218279556) (lf 132506789388489) (lf 3252619)) (node (lf 14966579351) (lf 14832738507) (lf 69826572574827) (lf 16107233392)) (node (lf 1053944579064430763) (lf 1540282755446259734) (lf 210015244501054) (lf 14228553812))) (node (node (lf 368657) (lf 103916399665325) (lf 140202699612319) (lf 3244369)) (node (lf 119307280490633) (lf 963880284776317062) (lf 13355938164705535475754) (lf 1245317)) (node (lf 11208532131) (lf 7449862223) (lf 140203773485231) (lf 14227767313)) (node (lf 15906349229) (lf 136904298930329) (lf 141304358969569) (lf 131953878499386))) (node (node (lf 647185) (lf 69823216705583) (lf 8302034753247350751392) (lf 3342685)) (node (lf 120409073901723) (lf 128107132035209) (lf 68726792478797) (lf 15301910628)) (node (lf 8412490009117514285188) (lf 123709085573321) (lf 132507192074449) (lf 16912621692)) (node (lf 16040452263) (lf 14698504347) (lf 3326211) (lf 15034122324))) (node (node (lf 1319057) (lf 1630403) (lf 1603340847750594596) (lf 3391851)) (node (lf 14832345237) (lf 129206375243971) (lf 130307900350637) (lf 12482723847)) (node (lf 1044931881915941000) (lf 1794243) (lf 16712007896) (lf 17046896766)) (node (lf 3959840787) (lf 139103053766869) (lf 3244303) (lf 125358956118106))))) (node (node (node (node (node (lf 1335431) (lf 139652607492186) (lf 1335431) (lf 1335431)) (lf 103366241058964) (lf 123709890928797) (lf 3162395)) (node (lf 3422724115) (lf 55531042021443) (lf 128108474179749) (lf 3375473)) (node (lf 4228112407) (lf 981897982156300482) (lf 132507057823917) (lf 14362001415)) (node (lf 10994736874783114616866) (lf 186923151433748) (lf 208915598770236) (lf 14362673238))) (node (node (node (lf 581639) (lf 16644964464) (lf 581639) (lf 581639)) (lf 105015911211163) (lf 69825364418591) (lf 3547567)) (node (lf 117110136348821) (lf 47833655337027) (lf 136905372803273) (lf 3391869)) (node (lf 123705863954585) (lf 14832738501) (lf 69826572574767) (lf 17046683655)) (node (lf 4094042157) (lf 123709622509721) (lf 141304358756543) (lf 15704948842))) (node (node (lf 9887797121271134814212) (lf 139100905971885) (lf 9371954918370892693662) (lf 3473749)) (node (lf 50029859676187) (lf 12101424440460528091144) (lf 131407411765419) (lf 12483338298)) (node (lf 1315075282931302404) (lf 14966972619) (lf 1144045712696787118) (lf 14630920282)) (node (lf 4228259887) (lf 1794139) (lf 141303956250849) (lf 117661166649416))) (node (node (lf 1302663) (lf 139650796044462) (lf 827491) (lf 3375461)) (node (lf 1946378261) (lf 8560262142083443769480) (lf 68727060930637) (lf 2031749)) (node (lf 385063) (lf 132506252353737) (lf 9445818464107210014896) (lf 12483493946)) (node (lf 7583703085) (lf 51133398294557) (lf 3514795) (lf 138552693194836)))) (node (node (node (node (lf 1597603) (lf 2031840) (lf 1597603) (lf 1597603)) (lf 4228276263) (lf 139103053717661) (lf 3309861)) (node (lf 10134659219) (lf 55531042086981) (lf 127558718357668) (lf 3482023)) (node (lf 10805829783) (lf 6241755211) (lf 139104127590573) (lf 1835015)) (node (lf 129205167038635) (lf 14564368533) (lf 140754468831452) (lf 15704850538))) (node (node (node (lf 1630343) (lf 17047683198) (lf 1630343) (lf 1630343)) (lf 103366643761306) (lf 123710025195727) (lf 3408201)) (node (lf 5838659603) (lf 5839069255) (lf 1117024664621449416) (lf 3539325)) (node (lf 1008894837687255184) (lf 1695823) (lf 8523735087) (lf 1376273)) (node (lf 11611234469) (lf 123709622493385) (lf 140754602934462) (lf 17047126142))) (node (node (lf 1679493) (lf 1135011022027194524) (lf 123710025179297) (lf 3424599)) (node (lf 10404224882845128286226) (lf 128107132035271) (lf 130857655943338) (lf 14228168788)) (node (lf 125905692565667) (lf 16040845519) (lf 13577312605488510795824) (lf 15302008932)) (node (lf 11879702699) (lf 1558296054712582170) (lf 1157563659344281824) (lf 128656283091016))) (node (node (lf 1695903) (lf 1441185969645944864) (lf 876643) (lf 3506533)) (node (lf 10805813403) (lf 58829174300739) (lf 110016382146554406048989228) (lf 17046741118)) (node (lf 95668720124038) (lf 1761493) (lf 9445818463007429755056) (lf 14630977626)) (node (lf 797232803100295312) (lf 68725718556701) (lf 3195149) (lf 125358687682646)))) (node (node (node (node (lf 565253) (lf 131956697071716) (lf 565253) (lf 565253)) (lf 1531963) (lf 9298167940976408625308) (lf 3244331)) (node (lf 1220629) (lf 125907840344261) (lf 196819158614054) (lf 3473779)) (node (lf 12819095707) (lf 7315497029) (lf 9298240007367613317292) (lf 15704342535)) (node (lf 129205167022243) (lf 188022797295686) (lf 2089087) (lf 17047027838))) (node (node (lf 7379382255801213173892) (lf 68723570860077) (lf 140202833862863) (lf 3244363)) (node (lf 963853893275631750) (lf 118210990497987) (lf 59930565173323) (lf 3441023)) (node (lf 2886000675) (lf 5302214727) (lf 140203907735759) (lf 12483436602)) (node (lf 12685025453) (lf 136903762026649) (lf 141304359002353) (lf 15033909306))) (node (node (lf 918828892453732484) (lf 1040447) (lf 123709890961569) (lf 3391835)) (node (lf 102814874558611) (lf 119310502109321) (lf 62129722712109) (lf 1835013)) (node (lf 125906229469349) (lf 12396576851988690042896) (lf 141303419363565) (lf 2031633)) (node (lf 12819226795) (lf 14832853147) (lf 3219847) (lf 139651399532616))) (node (node (lf 401425) (lf 5033746499) (lf 1876069) (lf 3457383)) (node (lf 10805813397) (lf 120410416455883) (lf 132507057873069) (lf 1376391)) (node (lf 1044931881915957412) (lf 1794263) (lf 140754200363224) (lf 16107372656)) (node (lf 417827) (lf 123709890977997) (lf 3326221) (lf 138552827412566)))) (node (node (node (node (lf 1613957) (lf 131957099724906) (lf 1613957) (lf 1613957)) (lf 11584834534455804051482) (lf 52232909938719) (lf 3440955)) (node (lf 117110136283283) (lf 8412670170696942895236) (lf 132506789388457) (lf 3449251)) (node (lf 14966841503) (lf 15906480331) (lf 8523751535) (lf 2031623)) (node (lf 1417261) (lf 1540282755446259734) (lf 1720444884026638398) (lf 14362771542))) (node (node (lf 630801) (lf 103916399665309) (lf 140202699579599) (lf 3342673)) (node (lf 972861642219094152) (lf 963883583311200390) (lf 13355938164155175485482) (lf 1376389)) (node (lf 11476967587) (lf 14027448523) (lf 1144046262788374734) (lf 14228267092)) (node (lf 8707709976289488486564) (lf 136903761928345) (lf 141304358904033) (lf 16644522042))) (node (node (lf 9961593105864873607174) (lf 8523341871) (lf 9445746397716005191840) (lf 3211615)) (node (lf 120409073868947) (lf 8560262142083443769540) (lf 68726792478765) (lf 15704563818)) (node (lf 8412526040113757855876) (lf 132505178595529) (lf 141303419347177) (lf 17046683665)) (node (lf 16040583343) (lf 999920078253801626) (lf 3350935) (lf 125358553464916))) (node (node (lf 1450129) (lf 1663171) (lf 1603336999258325028) (lf 3441003)) (node (lf 14832607389) (lf 129207314784459) (lf 139104127639757) (lf 13422362631)) (node (lf 1400875) (lf 1794195) (lf 140754200363224) (lf 1474728)) (node (lf 103915996881045) (lf 139103053766861) (lf 3326223) (lf 128657491050586))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142420880fd040e051420b847d051a199c34887b08ea316ec3a848958b760f843a8c7510c49224e01688b290b30a34324c3850c9215cc332869890a714e413085ac887f10fc42c475583d614e42b6474f875222b21b4c5670ada14241b446b188ce1e0c3c2828d06471ac42b9404b8ac20da4191858e809316ec1ca80490096256431285930e9e1d542d6824b072a256449085928eab16ec3a8c5550af11d3e2dd839512b2164c12087328c97192c24a473b87be09fc18446f1855e15cc44a84928bf31a842fc46b190a61a5a336c27b061119ae249864b8cda11ea22ac573124a0e5a20bc385111a11fa109c5b50b5501364a9841312ba1d74225808100fa0124026841704262514231421392b20e54040807b0de201941f084550b7a171c3b0875504261cec325874f08ce13844498585054a1aac170869f050219ac23d464b89420ba41738293057d084e3b087550a3e256420983e1055e084c35986a50b0a0f543a842138c9619c4358839b0932084c2cd496589c2258e14689618b0a22f645e83848c8b1a7c322495f8d3e19aa33bc6770d71224e270889292b325643a1495d87ea1d2a2e9c46709c2174a4adc519099525661bb841292af215c32849558d6e235a43fc4670a3e15cc2cc887f0d2910562ce84150d6d251e1b787429127161435584158d3e19d445d441392a60124026841506de104a2f5c255113a224c3524413889602044a3807d009201344a9841308c617ac49e87608bd71d0c3a3841d0b2e254c3ae83e111ae1ad43548657079a03142f5495392a61d62346c68f0d19254e4a3844b010201f44a984630e95254e2e1874a917f127445f49518b5614644a7c2af1171253628f894b855e252646a8598928f1d643a58945877a1cb22fec5fd00bd193e34f864f1201250e1578941872e194433bc68f0cee124a49fc4d50b09219643284bc927b16f43ac46a7876215ea2f0c5e10d4e161249dc6b1125f1acc34347518eaa019403184d109aa24b43a845eb8ec2018c030826b11ae1ac42f586a50b1208cc11a892e92730294061493791ba162249ac8dd0b3124ce28d846f0925112e225874a8b43095c2d04931875a15ea497c22b0e6d178e33a85e30d6e1662496c545099124ae1c288750c8111361d4857c8897112c226857b0eb1225644a86928c371a7c30d49298d6e249e34f8674924b1934354869292470abc146884f872e213c1c24095812a038a490c06300c20904132491f8862118248ec51d0b31246e20c85190b5524661fc8592922f16dc2c846258b6e163a2f4c5e90c49242629484928d2317ac3488908922b242c41bc8370cd5244e294849492230a2c23d490f8b8a163a26dc46909b60a3c23d490d87c20e12485c4d90b0d24260fa8572920f16d42c7490588d2134c23d45d58d4617522f7c5ef00bd17b62f680468ba70a3423d45d18ba61742481c5eb0c962406157839691ff13642c248399072191247ec47b11f720e433548f9851a11ec47bc88d0709032e0c08183079a0f2c06580cd05e20bb4422459f84aa167a31ac6a10c6923d613d831b054123ce2c98591081e22c2478c6a50bd61ac442048ef864e0a72476c3270541212e200884a91d72214352456f8776118a0eac56f03aa1592474c16902f118c6347863091cf134424548e585320e4a471c1b900ad238612b859a91bf161446ec8890d49236e1d6857c9127147c44948d98a62218a46bc2570b392356440839691a71a7c32748d18d66192a336c8750ccd1796336859b0bca1ae2467c157093e1232466c46f11970abc24948c982ae127c278848c8bff198c2efc05f0bbe17fa282c50500ad231e4448666918b14b42cc48c38d6217ac333847e911f223c43948c189a2161a443c017002a221a45fc299091522c628488b0917b20dc32248bb8a3e22e62338492916f119c24b48b588ce147c24a48918b5a22442d748b383b601ca334c6a90cd122c62858056915f21fc2cd48ad894e15da303c6a10c0d22ae28f859a915312b42be48a7823e09aa452c4e110e1228e28f859891430904115489f8d6217ac343854c913b08d42c4489b8a1e015a44cc6a90d4d0e8e1d1857a859f0e942de843508c60e841bc83410aee0b3c15d4897802e004c1c448958bc219ca449c5eb0d62166a448c4410a7201ca2f3c5e70c9122162f58884911f0e24446c66d0d1e191a321c6a90c85222e296859a91131acc358488788ce11fa442c6910ae518ce2f3863291070ecc2bb48818c9e21fe34f86b690fb11bc2b9487b855e0b2243cc41b05660e5a43bc5c70aed21d6359867090e70a3423f487188ce11f2437c5bd10db0ef42bd485d863a21720e1c1c3030921ae247848d06520a72434c197099d219e23484d309792196352867b8d6619ea431c5bb0b55218618f81b300ad217e0c8823090bb0c7c2c7485b84c6098403948598a6e20fe2db85aa816302c4057883e90af1a3c33b4855812e0e1a429c47b10a31794336484f8c9617ac320484d8922122c251815a90970ffc02b4849848a13fa2fdc4cb099e06f418f80568bdf17ec2ebc0470bae17ba423c51b092917462e88002908b000c02385d10d4217b2421c5f90d4218ea27fc50109fe015a420c25b0b3520fe0b28167107b000c02f85d50d4617ea41dc5fb00bd20e62c288378bc61aaa41ac37906f60042419c1490409) (ReplayFast.packedGroup 6 0xdc43f249978c421aba2ffc5c3080a0e4c232845f06860c842bb82d303dd10a62ff8428843308642cd498f8d1a152a293c079131d097612e85270b35226e286889a920b0a34482444b932e01f4040844b08c9265e03e808108c5265601380230735264e28e859a8c7f0d5c023863e93230f8c1c24237846e13a42c34187830e0872153c2a7072d12e61ac87d6827704ec25c48c5877e1a8233bc48d0922128414e452d86de0dc438042ad8a5a0ab433b88c4931f01dc2a8498d855e1fda0adc15b0999262e32a83d0931314a4411498789f216524c2c4f909211cce0bf84ca8e0b08dc2c381a30439196e39980050012001c330410391322272068c7050d490226081808901a10b2e15782ca87e30fc42ee865a9307001c0394981800e1a524bfc529104112e625c818692fb215c2f948d5884a2354462497b8a3e1ea24bcc5930b22143c42542c9851a0b224bbc52910151d0e1cc874292eb0634265497380120014016497189fa12424b7c46f1015244e28f880c91df04fc24848ed8a52166a208c59110ba03fc208474788de250a394c46f10291c9629488148e431adc38ec1f50bed00a63a38009000a001c014471988821ad238ac4670bed1c4632689008e1b176431b470988ce2022382c8890da91c0640987fb083a1fb237dc1970a0d1bde14d84908de707640ee81428ddf065c4ac84ca8dd72564264434b86960afa373c46f12251b7e36f882509b22072371c51b09751b7e41286d910391b7623384d908f51b66234847a8d7b1af440f84d9102d1b5612d859c8da701b42a246cf869e151400ec06d088d006e00e801b04091b2e2ad855f09911afe28d880a807301ec01c46bd89aa138440a46b380161aca34fc4c90d3e145a0adc13f02b51ace04f86a9840a080c0dc815c8d470ecc350c4a10af91a7e26481b3099d056e0d7815a80231b8c008469d8da61a8234dc6cf0d3d1a66375869c8d2f1b6434d46958dce1a62342c6ef0d2d19ae36f86948ccb1b2c34246618d8619aa32bc6bd0cc9188e36e866080e71afc32b40298daa188a00cc019005100e600c8038806b006401a4037803200da004c00900e5001e0038072800b001403940118e3a0042350c70900211a7e38280108d3b1c94008469b8e22004234cc72100211a5e39480108d2b1c6400846858e020042335c6fb0021199637980108cc31c5400846578dee0042311c70d002101a6034801080cf019c008402f805e0042016c02d002100a6014801080d701ac008402b80560042023c623008d000e31180028c23188c30845db8cc2176a2eec6850bb9176634e85d88c1b1a7430646038d3a180a30ac6a30c29184e35086128bef1a7c2fb46558d52195a30ec6a90c39189e3598654811b189c04646218c4e1882329c6650ca515ce34d85728c031a642b945f78d2a15ca2f9c6970ae50236300808c808f17dc02345f18be2011a2eec5f3008d000e2ee80028bb7176c00145d98bb2000a1b6c4670cd502c601180b086b3146c4664147802a051a15ac02705690a4600b829086af01e41ab409b80f20d62009c0130135007e00f88ee86d7007c47642bf805e0afa15ec02f05790aee01782ba853f007c14f4039805200e20f9c08106d907be040836a8153006c054407f80fe07ba0e1c07f03e504ae03e812a806b00a401a412f80fa04ba01bc029006d06860d081c2816f00ac05b416d805a05b205cc02b01710a7600f829c83e301fc0f8415f803a057a096c07d025905ae016816a82df00b40b742a1803e0a82151c01f0545057600e815c82b700740ad466d863619b247ac01f11e925b6251857c92d715c40fb814708f921f602a824e8d271aa4349887c92d30b0c2a5468f86060d42340c68f0d01259e01980c292bb10743ed467d8d5219f24acc4f509ee015a4a9c4ff0b2117e60c7822880bf17e402f492f8366066a492c4350b5d248618d84908beb011c33085f4922f10741cb48f989aa161a2b6c567064a15b2479c3a50af517562ea80028aff12b41df857e9167050411448af80660efc06048ad80660ba244ac8dd0b0d22461df857c82cb059423984949087210c02f486b832e08a242dc47d0a9a12540a281e302c205d241ac4a30af11d4627085868e9f13843584671925e19c2226c4ad08991b1e23787e08d6315342c388990d11141e118822901e617ea282c5070a091a460fa825b043d09a602980510a21099e134806d04cd19d62b886770b35163624c88af0ce91036207840d00ad10fe204840b00ad0da6029805504950b3e102820101f602a2027c86b003e123a025c46711f1012602485bb033a1bda024c43f009216ec448843f0b761d3c024804f0a72074c2d5843506d212a42dd80490e9e10fc1bb885b009e14e40e985ab086a0da4167804b0ad61a443638799116209242c988f307c216343d946918b7601243a7843f009e14e40e985ab086a0da4167804b0ad607d4268836f0d61110635486930ae50b3e24d878c809f012421f85bb0e9e01cc220811b06f20aec1d083ad009e1a4424d8772809f16ec027819d895215e2027c43f009201cc220811b0b761d3c1bc82bb07420eb41b78111059e216c3b580490b761d3c1bb843f00e611042d588d90ea222540b684670d22155448b80ff0822013c02a8835033a050c0a28417051a1e0a348c5bb0af1163623384d10b1a)) (q (ReplayFast.packedGroup 6 0x247c3c54a2382ae0812510c36f06f602a2201c04d0806101c02b49d3925226e20ccc4cd099207640cc4301809a0ffc200801b12a5032602689d30b1d02660078301033502362eb85d5013203240464a1f89aa1e9a50ec0d9045d286e0c784ca94331ea43d281a70f59285e11a89b0942b10dc509c5370b55284626883530ac9085612d81f50429283e2c28a0d91ba235a505c08b019d24d642088dd13450db6146836c91ff24d447f408381061742083c4270b3a041c1cf4a098a520db2503c0d1134528161468a03855e0db2500c1f50f3127fe475858493fb1ef427087b893cf1ea43ce85d30f3500ae02680050055272623388fc92e71f741f287fa928f25f449949458a7616aa484c1df0a85238e1dc84ad05bd224e02680070012001434c42e585ca0b9c19082a0908b074c0bd4743809a1d0a2a0c04d01e2015a29fc53f00e215023b0c57111c51d7623489e6834711bc484413b834604ea3acc13f13911d2e02688928e87001c4b9473f88e2211239bc1f50d2509fe13f83068e5b0294102464f827e05722f0c2410b2911b60cb84ca889708e42c3413388da04cc23e4449926e166a209c15f0285020626c8469121611f403ec233028a0802032c4e50bd90186279858e809b1d2c3ac804d0e7e251c22585bd00fa104c040804d0e7e0ec422e806500c20e541b8844888f3193c35b4413809a1cfc1fa84128513178432640ab84760fbc2c4407b87da0a241c2404d809a1d62031c2810715013623c876104ae01f439683bd00f611e43b0804d0102117420c80c10156167435b86b511a61d0c32a889900fa0134040872d077a117420c8479128a1d74031806100ca10b4135802907ca26c444e83cd04661cdc062822a927b13a40f3854c88f324f4225429188f20a424fdc3570aa527e60a8820691cf0df414e433d8d6e1ad43228899070a161414088e6866b0cd419e854a928b112c2e1875888971d644a2844a93ef11bc25e49f581be08ba4f9c4d908f927c61f2893e91fb138447e496189aa25824f7c3e50b0927b6334864c93d71c644db408f8186030404780b88ce30b9c33882e893d3090411449e789a612ea4f2c19709992776102820101f627724f1c20113c308f411f805693bf0814100848d091e03ec19489dd837a015a4edc1950452077c26549d9865603fc02b49d793aa102c21f88b1048616424eac5930b1e091445849d389fe09242c949d186ce0ebc22d491189d62442240c017002a1202471c9b303ee176232bc72d000e0024002865686830ba41a082e484e709cc1cb401b8036238a015c01b0055226e00d889a933b006c4ce49538036254a107c01b041d1cf600d873c8227006c0894979803625e24b9c01b12e51bbe00d86ee8df7006c37d4069803601a2375c01b0dd5019e00d806680d7006c035402d803600b2017c01b005d103600d840c8a0b006c282443f803610fa283c01b0a0d256600d8958859f006c16748b1803622c2425c01b1095218600d8860909b006c42640578036015a2fdc01b0bf513fe00d84fe9093006c42447478a361d1a4e7c41d0b31273618d8306939706dc0f8490f81e60382202c405121d27260d781988a17142c2c849c781ea038a4e2c5b90b1d228e20e88a2938712a443b45598ab211824e0c3b90aed26fe20e8398937b249c45a49bb8b7a15ea4dcc4670929096612c85ee936f10742ce49b58a7610ec2d9455b8b66156c2d749b383f21102361c46708f5006e00d86c293630f942c449af83be09aa4d6c19504c208c24d5c10f0171240e481864093530fb42c241c98392017a13ac27505e5269e2dc85aa8557109415549a5886216ba4d1c2350b0d268644488e088f322642c28643088211e41c2446b88d611b42e8457588c215d422e499f834e0042227c28f050e2112097c12f0256113c08885ae933b13f427d805693370294101496980a6014428a49578736255c24b434184fa0d0415f48e3848e092402b473d8b22163c24680ff11c51a1e1cd84410c9919c613c82be8c7f1aac4af847a8bff094c3e14465845606c41184137839204dc0c24355845608bc0eb892e8627055c246426d8b0e161411d8239062618fa089c4050b1e164c0de826d00ae0c9422d8465022604aa136c0f901f617fa107c15709fa13ec100820501f6015a0e3c74b000e001434b41a789c2119c28f83550b36069c2498673124e2264345858704da15320d3c51f06aa166c23381a70d16249c45a820f0bed069e28f83550b320cec0d380270b36071c085846709c2149c2a5805f0c7619c423d88510d5a161418983568ce30cec188835686ab147c23384e10d6e1ad435c895f124e2264346887108f6221c45a85850b0e149c0d48133062a03b4145c5f50c1e051a0d3c51f08ce13840d385990d6e1ae44af868d12d211ea0d3c2af0a3e0d5428f84e1051615340d388870cce214444486ad0b3609b42c3428b804e147c23384e10d161a24343895f11322224438847b110e16142c3859b03520a2c07681c70bae266a1aac5270e821a2c4af85d306de1cf20d3c0270a3e119c270854b0a9a0d54161847b0cce214444486ad0b3616142c381c7133603b40d385d6838f147c27081cd038e22d4338854c93370cec085883a908f11bc423402b800e00240154949883a2402292c5c50b250aae29282ab1291263e4c786ac9333) (q (ReplayFast.packedGroup 6 0x267c3424a8d91ea29d45458009000a0a7c4c084ad130529b6412882b14da1fe43eb866710ea0d62545c37d06fe01aa544c0090862071a543c0f7150529be0488a6e950b1ab44d14a8386fa0dfc0344a7f8d7a161a41bc837134529de0d3882694db1b7c41842a385a60c8415145a780a6015412642cd859a09e414f40f786e203da209c6bd14da206a07bc0f7001e169c2098487123e29cc00380dd023e0f7c33682ff032e0a74265849d0a8929ce0ed8a558322050a48fc26104c6001a209c5a701ee003c1288281054223d414f805513ca295408f80070e960644130891f095a129c53985e1082529ce20c87290f2e1e342ce86b712be11ec35e8a6d9046134c414491f823e001c130891f0bc21eaa48fc9e504a2247a52ac9e504a229541ef80dd044e001c3a582610286051448f84ad094e1e5c529c7290f1a11fc529866714da208a529c47f0cce22240d388ed103d169e07b8a7705a60b542d38487094a0a5c250849d14e619b453e800714a6047c53f82669503244c2cd4a7f94fa05b40a184c70b56173c2ca801b0efd29f60ef81d70995169e07b8a7705a6003c14082a111ea29d40298a7300aa001c0ef84c90b4e099a53dc23511f1247e463882e8b4f002c07083df000e074c0ef85a7086215ac096858f123e057c25687aa923f0524394891f0f82206c414882314f3134c53c491f8e521af4406891f14f21eda48fc91f0fbd29e60fa832294ef003c14f829d090e0c6c539ca7314eb047c08b83de94e7001c3a581d7028529c63e187b9034e1ef2537c0f101c129b644488ec94d71e7c3d383590f3503de07b8a6980e201bc1324a6788de1252532c43b07bd298e4af892714b2205640a87ef0f9a298615781a294b31b743d340f786e203da463c821103220b447688c70db9295e2df845a81ef03dc52b8961093a10ec29b837714b1295e00780f711ea258421d853714ad282635e882b103e205c3f98a5d14111d1e3a387f894bf20ac081881e94bb0abc3e847478fae20ac3a3882494b7040c40a472988ce1ca2528c16d028528ce4f2853f06a103de07b896180e201bc13545a58b9a163a07bc071001e10ec51980f70b4a128424384a302da0dc40a1829d044e0c6c1ef45a586e2003c21d8a3301ee01bc14082a111ea0a7c029832113ca295c16a84ad0b4a29440968811101a1f7448fc91f12c21e3a519ca5505ee28ca52ac3df0446165207bc37114aa121c21d807101ee296c252816d0286089c1ef83490b55296e243800f053a0c6c1ef8223044308043d540f7890e10ec03885a50b9e0ddc52c82d505a6129414b845d02da050c110818b00ae03dc09482070ec92966007829d06360c8415e835094ab10ec52c822314aa0f7a52cc4b1147e1eaa52bc37105420a7c19082cd06a129561b888f494a710cc088845c94a3077c492845d08b604442d280070a7e0c0c4f242d185a20c8414e499f933e188a527c32b09911bae02b82ff0dd5293626584f512b228762ac8a1c9497076c1354093822a024c05c42c5855e0b1431986009493030c4b68038948f19f43394a39800e28e24a3c46f128d142e123850a839f15ac2b281cf035a127c03f4a4580da01bc2a1456f86ce15ba0fec1fd1109290e0a5804e9483074c2b545258b1e14242924a39800a00243424925869e047c0ef800691570c140cc473f80120014003869c836b173c2d7417b82f605e40da81f08def054410246af8a6a07ac2b4462187ca0f3a2fcc2430bf108de2dc8924843f052c24740cd84aa0332081c5290bc61b9a066c36f14721fb4066859d0832040c10f88ab0fe5087e1b787f50b8e15dc2b088ed08b61fc4203895882070dbc1b887eb019a18843fb82350fda28e43fa81f50b36146444581030fe6171c2bb849b11da1fbc3f88467099617dc0bf86f6820714643a087070da2147411b87f10e660872066c36f06e218843fb86b5020608d41ba83730d3a04c40fa87eb07d60fa435a861d11321adc3a087070da2087c2fb8705019a1cfa310c36f0fea1abc1b787f50c4215ea51fc149040128f62c9858f0a13142400d4a3986de1fd4357c3b10fd918862e187ec84bb054424842378c3a188435a86af04ba167411b858908460fa41f585ee8327064c00346f78c3e08721c8c391048e092437b4391840e28e41c8889b0b29158e2b1845e947708bc08b80e29473029c1034a3780de28d62a185b294671654518c2450486015a37bc05711361bda369c06f0da528be43484cb109206f418f851693af17144eb4a2d88d2242c26c886494570abc22a49d9899213340ec85331305013602689d893bb01344ee49e3809a278a4ebc04d13ad275602689d493bf01344ef401b809a006a44dc04d11352676026899c92a701344a9420f809a083a39ec04d0e79044e026811292f301344bc46ef809a1bba37dc04d0df51bae02686ea800f01340034005809a0012004c04d00111036026840c8a0b0134282443f809a10fa283c04d0a0d2566026895891630134458484b809a212a430c04d10c100d60268034806f013401b4057809a015a2fdc04d0bf513fe02684fe9093013442449c7845e08a408b89c693e711a44f94a29809a006c2c88a278376081a4c0c04d00122602512c04d02ae0c4c247832913b9278612b882a8ab301344f045578aae15624c1c04d0012260a48fc3e50f12) (ReplayFast.packedGroup 6 0x1ca2c6c797157e163447085a58d6e249c373458d8f9e1fc4157858c893f295400340bb901e047407b84c70176127414e80530b4a0c8402a849f0d960ddc3cb86eb84ae2a7a365c37f0dd61b2c56d853314f2260a2d2c49d053a0c8421685a5023a03dc54c855b08760f6c42f81c6885b10c452b40bb823a178424380f7098e0dfc1408541053a014c1908201046602ec216880e8b9327940358a50885b1724216845b083210bc10280971206294455f85990d6e1ad44938899150e209c47c882094a3132456d85448177047407b837f0a820a74029832100aa02ec40749a580ce071a05dc0f7098e12d424382010466178421883df08ba0374112812b0b66133410289ab017607c40ba81611042209c45ec82d11f21aac49388468a83121c14b8559156608a41158aab0a81131e18d88f50ab2121c114822b1566037c2a0818f03162a4a08ec371098e2694560811d0b1e170c14f84ad0f150076038801c898f0dc4263811d134a0a7c256877e898f04744d2829f095a129c15088bd14a20a0447a80550b4e08040a2815d027e13343cb84c714a5294608e89a5053e12b425382d5054622f407b836b11ea0a8402a80530b4e070c100815d027e04f400584cd15c22b5c29f842f03c2267a4d2c371134a047425084a3003e163c2e1878a8b1b095c2c649a586e204742438677090e169c10088f189461dfa45ec37101ee047445e829f095a06d43c548bd81ee04740da822189461e2a0dac5bd134904760da811d04420ff455b40d181a222722e7c7bf07eb23c444e4221901e047414083f50fca20b43df83e1117a227208ec221023a06d41108a51156a2b3c24f85ce959f163c2ca8ab5096a1714365831b159d2b5624f8792954714a455140e187be0dfc07049038fd21f5c3fc8903071129465288221023b06d41bb811c959b13542a6442d8b9210b41ef845b074e2b5208ecab50239287e50f87a8823b2b344174115823a045254dc7c310622a6c4d14acd8f7e096c54f4115822a0f7a528c37114a12a8e42087b694a306d4528849d090e2a8414e8aa30992133436583210a66064c5668a7988660f7c086846094a3088452885cf86e2173a528cab5036928de56d89808b9f2a8414e8aa30992133456d805300162b7c0378544898f09543db42d391961f2a110c221138a203a110c1b5090e03dc169806d087a16942e7837106fe16cc0338221094a0a5c2638a50844306d4243829d0b4e0882263c4c7031a0f7c06a80568b9f10f40368a368b4b10f407b855a85a70dc40da848701ee1694218837f0b6626ac16983df15420d24252898285a7038402980ef053a0b54169845c8b4b06d407b85a5136a071c29e8acb150516961bb837f090e29e421d8ae30b4a001c37985cf0b592b8e24e84190f7e20843e987f5055e11bc0fa845495131f6448087c494f316bc2ad85ce93571bcc54145a588762a220daca7900da06d41b888f50b4a13343ac837f00ce0504560829f05b216544d584b1139605d22d2c1b515820dfc1b882a311ea0a84029829f05aa29e457089ab0b4a01b403780f7087a28d253cc3710542015402988f506fe06d45608a790992133456f819894f326ac14087290f7e20644108a79104d2b4e0fa8440836b26ac07b8ad306e20dfc1b582a1053e0a8c47a805300aa0b5426484cd15b6066456f81b515c310cc56b41b580de151421e81b495bf03840c9834f07bd2b763ef8ad195a21f9a56dc4c903b213324cfc0051126001c4cf8a3895b3215c5424ad393560a04209837106fe0dac150829f054623d402982d50e52203c56b841908622b4a56bc3df08ba04340704ad58b921184086812a95a720bc55f85990d6e257c23d881895a3069c3f14acf80361e8a566c7a30b4e0802565c19309952b260c684cc958f1fdc48087d493570dc414f84ab0f251ace2ce85990a521eea061c0c30d6626ac05f4ac584aa1ee2561c2550f811eee12a87ba95830ff41b54abf8a3e14a440f4abd885e0d4255dc1d703a606fa347c43b0a761a3a55cc53109952ade00f8ab5894a1e4a557ca7d031e132c26683030a892ab60c783d509992aae0c58694952f0fec02b4a8980d22a2207bc37d01ed2a563f088ed0fd103fe07e80ff040d03de1b880f694d729ac3d44a8790461f543fb8359105116a60ef85aa81ef16a424380f7003e129419386770f25265e4cb821c9483077c52045a986e203dc1be836a81ef0dc454380f706fe16a425082930d2916a654a811f152e2a1c53e85a901ee2a84264834f00122aac5564a95952e2a1c53e8487152a03dc1be837f155e2a9c55a45a9952e2adc2d483d909912ade54a8263152e2a1c53e848701ee0df41bf8aaf156b01ac17f867713012ace2ac82069563129c2a24aaf87be089c2664aad800a1a52555c49b0a892a9e1bf806695472a84551829c94ef20644178a7710592a8e02a8198952f03dc5438a83152e2a8c2518aa6955324a44764aa786fe2a2c4c14aa381ee2a545418aa3152e09aa552c009038d2a8e1308a9706fe2a2c4c04aa1863609ec14e4a9f905e20843e987f5153b23b4157892903452a6e41284d510552a661be837f0d2d2a5e037866d14e91c66237871911d92a5607b837d06fe2a0c0338264950f0dc45434a938cda09ec0354a8d92be249c23d8814950f2a1c07b8a8c95230dfc1be8a8f8d32)))) (q (q (ReplayFast.packedGroup 6 0x7f42e842d189ea2b9a165c15d027e2b8a085c10b105d0a9e2b08ae9116109660eb822a8217042c40785250f5508f61fc880e82171e4c25587d30a860ddc3fa82af0216206423382ad0eae1b9411e86b711a6249c45b82a701620e7211ec98d0b3901d603c807505961d020e6c5990b3a14bc12c417186ca2b7a085c5430f2612ac1e387d302e226644108529103220b426c87570e3e0a341b688c70dba280c19d810b0cce10a443a81cd0dcd05c61b8817083f7059c4dc41718f561e4c2558419101e08f43c98171101e10640fd88ab017622f416841fb82e220b40cf87bf0f2612ac3e9854310321f9414684670eae1b941e286ab12be19144888873070a17dc1f781fb05150f160cf87bf09561f4c3f2828d0eae1b941be837f134602ac34a84eb0bea04c44ba860f0a32051c461884082e305c43d5423d8abe158427b83c512b105c63c98419047a05c42af856112b228dc40741718f2605c4407423d89ee08f2168cacf00ae227c16843c5917a116c230812906ee0f1244fc4ab0292227c092832106ee2baa44fc89f1596001a455c00f11552bae1e280a104092b2e29a8aca946f036445e8a3715d303e42304ae785fe2792571ca1d05fe133250eca1d00ad05c605d8171159f0d94567417195ce05c44f1423d847a07b45714ae795ae1564571805701b20df4117819703ae2b96553826a95c7063c0a981be85430a941504983800a260a199c33309252b8600d859495af1564115822901b22b5a56fc4f501762b3a225c4ed08952b5e0c78056959f13d417f83f706592b0e0138025092d2b0617f832c8c9f06bc32742598156096255bc28f09d611ea292c3f90b8a1492040c6691132020255ac10d155703bc09545438a8620ba54fca9f02b2212c4c34a9f837213e40a8801b05fe0662375c8410f791a3e03784330e75150e2a1868f09f21e4c25286ea952f1a0435c4543905e2b54413851f0a861efc4168a5510821ad444c87930f56055c54b8490841f055c1078490953320a428f8ac30b352a5e26889a29527121427d89dc951b11c42494a57866a0cec34589270345256e268861f0d6e08742cd817f12b5295624180ba8a871a3c2a18a5389f626743d580d90ab20dfc1be822f032e1a5251bc3df098a08ba519c59d0b32147c4f04543956a150a375c3770dd5284e55f859a93b31adc4938a6a931b095c4174397931a0e5c3f6498d8fda260615787ca928310ec509491d86fa0dfc0394915931a1f52483c3d914a1237e4f2819702860c0c26581dd0a89117e46f859a85b7118416d845e920700144c048e786fa2a9a45ec3f7152d227e181853309912196294894090bf08ac11781d703351b2e2ec86168d1f0dfc3d580bb09220df40a88694890f06e412742a18346208205dc0bb064e0dc4243837d0541173e12a85fe8b1b173c4174487890e0dc405d83270d1e1632354c3d708c91a3e1be86768b1b2ad41b880bb064e239a1a8c3611579071e29f82bd06a2071a05dc37d0175158e2e38a788a8302a435444c78e522a321e0c46f11d50c862b1845c85ab16ec42942cd89b2202a151cabf0b3107c6410882d085a20620afcabf11c1047648e851d113d03de0c581428177047405d837106fe0b5447a80f713ca198207bc0bb03e20c841b881f107820b54150805501760a7c256815f094e014c16688f505460dfc08e80f7151e093c11580dd0a810f060f8837105aa0a7c25382a100aa014c08e80bb01ee0a0448381b50e52104c1278809045208ac23d817f07b6199c2d9867b0a32202c43387a885ab0dc40f8837f023a03dc24d84a115420b544f285c9036a1a5a16ac1f101760b54190c58f0b861e8a16ac1f106e2121c33b832100aa014c1bb84a1057a2a84251849b023a02ec07b82d5078214fc263878a8a8308ac45983db1466127a263c64b157a127c12788b2878306d43d142d989aa219447c42d586fe1982168c37f0d2907c605d87aa8387065c11840bb86e2047407b80bb064e0dac00f8559094208ac06f8540817702ec16a829f06ee070c11083c0838702ec16a829f090e0dfc0e183bd059d070e07b811d098e02ec16a829f053a121c02a82d1038607c416c854386ee1bac41742d98862156a0f8c37f13ca1a520e1c377078a178415e837f096a080410280bd03861a5432581f10a7e2af40038169093d07c6119843107be089441088270286058445e41c393ca2b6c01681f102e902ee08e80f7098e0dfc2f0828101760a8414f82a3059a015416c84a7095a070c34b89e50a8608cc3948413101211ec42886ad14fe1e522a1c229027e08020e1c37f0bc206d43258a8f13ca1ca429f8abd133e064411482330f2e070c55f81e102c212543ca8673113229fa216c9150db90b6640780bb023a1784151829f01ee131c1bf82810c960b64255842d13b220bc12b88c685b3047407b84c70c9602ec14f82d9054201542f082cd05460dfc14084b10a862a3c4f281490a7e2af42c6464b81ba10cc1ef458d893e05a44cf454386fe178421883df01ba16cc2c6864b02922a0c54585428c971ca42098519135607c40ba81610c9620622c6c68f146d02ee08e80f7098e121c05d849b0946128433b8055064208043c5837f036a17241bb82bd036a14fc55e86cb08660f6c118858d02c2127c541819a8d9706d41bb837f07be08942c681610286) (ReplayFast.packedGroup 6 0x197e374875b1052206c3ea87f70c4603921eac81107aa2022311c8290a3e20c2286ca710a1a1dda307c8170a3e2072258c9e70f4910ae0d3878c83630dc40d8410b82161e1a188c42b0b5d086655f851b104906c610c80bb01360c440d884b10c1d06c610c80bb0136295431181b50b7a16ac29e837d04ca0354248837f0361188e04d860f844202ea10cc3770176026c25187950c1e02ec04d84a309420c443cb87830f022afc3c886110f0e08643c7461189aa1e3a10cc46f06b219cc42b88990cfa1ae447c82190979183e05d809b09461e5405d83110136128c3cb80bb094629542ad879109a2128c2b9878082530ef40508129149115ce28f89348ab712440ac815103320c0c54185450ab50f5640681a710250aae14687d681370ddc18880bb078e0f5404d86e90eb620a440d87e70fee15cc2de85ab0a320aaa2b9c81b062220a43ad86e901760f1c418851f055703943ea84ad0f290396146894f140619cc27284e301c9026e1ea83110136104c2b98a710556207410d89348ae702ec258c1b50b7a10ae2d58a6912110aae04d8311017610ac25681c9034e2b443e8828d141107263f487d7051a29b204dc3d50176026c3ef81c910de1dca0e4c7ef0622205c05d881d0f1a12b43e682af129a0aac213851f0f721d3438986db158a08d449a884107ea19d427484e70d6e1ad41f789270c3a17b424c81c90439026e1ea80bb062212c4256809b036a16f443785ab0a3214f413281010eee138408383230f6a28143d8432389c20c8c36486ff0e721f1c046823506db079c3a7432389c20db2083c4e10f662b6442d409b817612c42568467062229c428687f310561c6c3a987e30fa2297414688d515a607d432686730d6a0c8c162894f020e13ac04d852f1085143627081a70fd20db43eb44b187aa0c4405d84b3077210ac0da85bd0b56146429e826502220b6c23183e106a61e4427084af931e1612215c3110f2e10a60d3879087ab204418887b707aa20221f9c0050c450f56233880d0713138438e436d906e174a19ac3230bee256a198c4a90f2d030e05283b701850c4605d84a90622171c4368762827b0a341018201012e0514447402d827a00b2188c0bb09521e2a170c809051a204c40584d90a52280c3f640e58c8603941c242dd8fce1ecc3f087df0fd207c426c893485b30a3452c40e581ca0e22159c729119619cc42b86690d72166c54a828d0dbd086e392881c83e31f8429487e88217249c08541758be6215c085c8cb0f05042615784d906d902360fa84670be615cc1918857051e0a1c249849502ca0acc0b380b1011a20ea075c50d05c1039607583f2817710a405d80e5104e1efc41081090f2612943e98377105a135428d846f0fea23341578673113219f425e882d11f2086c4a3410981ca10a40ba810a81cb02ec52a80e509f2124454f87aa81cb1e4c05d8a5506fa0dfc34a814b0922267407284d1094a1f4c1bb87f506e21f943df84290216165c1e382af105a209c3ab871f0dca2a144d1868d0d561914469807b12020e6c08483350856197c33185d70bbe148c49e40bb88521efc413810b078e02ec0f881759156203a05dc8c7085212bc258810b0a7a230c1be837f0d2a0b643d581490c1e13fc10080bb15c2272c17f8ac1099a0b740a0817485b3212c1ea8501159107c640c882109a6146c233882d134608d43a786ab0d5a07c416c81e712be1a343408183114a152c0778311066209d431c8611028d231e461810b134e203a461c81908ce10a4413882d09c21efc416871d93461b7638e86aa8d3f0f5436e869e83cb0794291874e86130d2418448ab8b720fe44d38a4506fe24642d7890f12120d241ef489f89822712371c4670f4903564ce84c107f603541ef41b182a2019a077c46f0dc5038607780e0823717ec0d8824c8183044408d80c08e6713844d146e78b0a162411a89fc8dbb0bfc52745cd94d216ca2dbc05306560382214cad50851156e2658759092110a608585cd0216156c085842904c2098c4818941021616fc4074429821610a42db85cd8862203a2dbc10b0b6e1b9c425850b0f5510a641687bf1032119c085880f086216fc11a81f50bee1aac48585cd10410c5611a88990c3a268c10e84d10e6506a644c8669121613644f986dd090206a203ac0750e7106a618a81a901da10a41f84623800e0024311485b8fb2253c3e246e78b56155431242cd859a202232ec2610df601a22e6c5310b55165643888088abf1f2c14688088a87098c48f8009000a1a6a0e2c8570d1a148c4dc81c50a99042e417854302162062200c4ff080221242c944f7831e27d21b1c3ff14621642085c10b0f550b861ff858e854313fc2ca423d937a1ada085c7790a86042c25784b10066209c28f846709ee157c41084d3047a0a8412087bf10821adc35c895f124e1a3442d42a1904e208426980330b2616542e6826907760804233814502a611f402b866706c60ca443a82a105c108f611e84f68abf0c042e6858b0abd183e12482008abf0fe427f80bb0abe16522c5c3bb014204a44b3455f87f2032400d858b06c62b02292c2410bc2080c05084fe86030c0406444f78216150c53b44299132161c0558441047217c409a860d028d0fce023865d07e50f160cb8142859f0dfc167439d87ee0d8c22d433b8fe6069c3fb41fd8bda)) (q (ReplayFast.packedGroup 6 0x11bc2b8830d1026202c40886d5062a1ad2180c7a3087616d4180839d0e5110ee041843d087610643f6870908de15c44058aa5102214f432e87708beb020c20c85f50f4614242338809093611bc34a83130f151a5626884f11046281c41245f58b7606742fa85bb093615e22fac4670f19115622a87b6803b020c00e851102ae0fd40b78177139608022e2c82b0e4228ca22ac083083217143f681f5130211522e2c78b11520efc3b844db8b8a1dfa179c75d09b60bca0eac3f90b8613e42c7415b83aa056a09dc5f50c3204ea0adc6950e22126c0ad87bb0fe21b7c3e74711958a1fbc3e686df88f2167234ac81d104a126c0ad425b88a6023a0eac4f10b8e129c1b381d483d707ac12d465d84a6231418a87110f95173e00280090b9d17ce0028009000e19922e7c0070d3517162e0819c84b712a42b3408984b60222089c5c3022508662a482188a171714285843f147909b603c826c8b6f014451b41138762044a240c48112d514ae004899e8a1b065c517449580aa28a20b1c47302c5035621980d486d314f432e430d842e173a13dc431134d0266038809884eb0c3413a421384f62732026c1bd0099058e29181630929042e295816714cd020e04d80830d2a042c1b4837704250da62e183f90b6e24642c7836909fe03cc07c857707be11841dc830303dd084e34a80830216143410983c70136160c191880d0e4a2022191c4f909160c8c246450d8be6204a153c4f9153e1232085c3770e761b7c46286df0136020c2f98695054e170c28688130dd6055c08546eb86fa013a36fc0830d2a17cc15385c310262afc36f87bd103e1bac23787208a1b020c15385c30f6e0a9c04185c30be61a544098abf10821adc500850c8e77020c15385c30ee11a56041809b0c3717042bc45f38106026c2da857888e30c7c24543f582a2277a041c09b0c36020c0ccc5f30ef5056e0cc815a820f28943c040838136041c30d8083144a17cc3b143c187822afc42089350d6e13440fa831306690f064128a9b061307d41e042cf8b0228943b14083859e0c2408387991402026c3ce87a90d821be439887af0a3e210449a83f50efe1adc26884e709d20fbc2fb848d06fa17b423884730296020c33043098c36041c16783088623118455583de8613026c2de8577077206d42d581df0622099406a848b091a2a8418442cf859e186a0adc4f109161234550815a8d231a4c35a419989e2122c2468aa102aa052c0cc461b8f46041c04d8a250f1514364b785f6866b17dc237878e86472a8456d83098eb21332109c09b042508562e58578842722443b8410786ee041c3f3881b08ce1f04109809b042a20c4184872115310c263fb881b0b8e0b6c3ea81f501d7119c07542db8b8e270210ac213013616f42bc410786ee084c0838323042a0ef43b942158f7208d416d88170e9a1b6c10983c7061216f440e860f158a166c49a83f50d6e1ad427384e907de18742ee85f50c121864044c61b03ea1a442fb821d011204ec0b382148647041c16d821301360c8c4fe8a710f6a16f42d58519140a1ec41dc83ff14e10c8e19a82db0426026c19185bd0a1a17ce1de857c86470cd408382db0426026c1918581877a1602191c777034e1df40da85ab0a32077c191810104c90ffe2de8576866b084c1dc809b0af90c2604d8576820f0b6c109809b0f661f7c3f18ad108ce13843f482350b7a16ac2c385190d561ab4083895f124e1a341dc847b0926152c14082a506a60b7a170c3a50aed03ae4be80ea85b7084c167c09b058b171c2bc4213902220243d1809b0afa084c3ee87b7101a13844d186ab12be174c45287cb028a0efc1674213842616ec153c09b0af1084e1bb821284970a34216421381361dc42be881110121f7440983bf0f960b8423388110fba0efc3e5828d0f6e095411a81f5066906e639086d481d7119c2f98851051a253c162847b0a322842072c09101e202a205dc46710b1026e1b8809b01760b6c072849b037216d407589790b5e084c2c7837d09f2226c184890901e629920dcc0bb01ca126c16d809b0b6a25e452a884b037225c418840e58176026c16d85b507fe03941fc8919138a06f4153824b115603cc34a40e5813602ec16d82130b6a16bc0ef85190b060f1c3c584ad09520ddc1888265022e1a541f0873b01ca202239dc7f30fa21f8c40b828d1256253a39cc79d0f4a012c3cd46958b6a084c2c784c107bd156e3d284d30f4d0ffe04d80bb05b616d4284830106210cfe1ff884b003606ec2c842db8176026c16d855b0b860fe448c80eb0b1e13e444d80f301f21cec1ef833f08c1156e04d80bb05b60ddc288c7a30942126c2518a550a221e5c085cabf101611bc08586b71545144627c855a873b25e4075801a85b702ec04d839d0d2a170c1fc89190b1e0a9c0de83690496144407980f907be118418182db03dd1c9628f80e58fba1b5c3a487cb01ca1fb234ac7a3073b026c05d85b70dbe02ec04d85090f7a205c1ce8467095a0ddc34a87d08b6f170c1fc89190b1e006c18f832514f216da36fc80910261edc28f84670d931c8442046958a1207d441587f30de22afc40685c306010e7605d809b0a1212cc3c585c3077224641ce801a8a131704285884b147906c62848592813706c405d88f106e2026a25cc4b90ff1198e3f1881700961f420e4c1c91039) (q (ReplayFast.packedGroup 6 0x57a054c04f00de01b42a2801d06620b7434f837d01ba0dfc53a8aa7039a1434117404f803a0cc406e8115024a013c2c48251022205543cb8abf0b361adc35a892711322a1c0548a750d1e11c418c85748b1303741bf80b70242115c325868f15420bec18f806711de08c2027c01d06620454037806d0a8a03741be804f05ba0944553855b8f2e065c21e84cb045e1344119877b0b0e1a94444897b0b35013e1be84a3009e052c5534125803a0cc408a80dd0ab605543cb8abf024a0944088859b0d6e1ad44938899150e02a42cf8a7481530f841fd88bd0b120dfc0548a6b04660564103412581ba0dfc05b8121024a0df4118846500ce22f402b813f0c960c7c4904155894611c445e81550dd511c606e864b0d1e2a84238455b80de01b42a2815d0ab604944ce8a1b00ad045600e83bd024e156c4b68039018200741de812701ba048423288bd022a167e22e83190d1d156e037806d0a8a05740f7845d07f622f44ce8a1a8663170c1fc891906620914518832510ba118422d864b077a04aa28bca190f5d014602980510a2d149636d87130e9a17ba12cc259045d14262d2859a89fb23b43d34401894605e20dcc46703710f56259857c82f71d0c0bd401d86ee00721dfc80b0677095c0d1caa903450cd62ad87a8861724dc51941bd837a093a153c3a9095a15da0e3c401066106a63278228827b119c09e415d82ba13ec17f8a8b14a1057627d8ae6803b00743f6409382ae080200ec78b003a04b404987dc825b16ec0ce40938f460074284815d0b3e1b5c38787491012204c405881104ae14a426c859b0e321ad40fc81f7113216142c380ab08960fb411985f106fe28fc2ec82710d2d00763c587a30fba00740d48a3e803b1e8c0ae859f003a1ca40d482010406054c27e885f00a6037404980e5025a22bc404813d0f9506a60ae859f003a1e8c0e382a708261ca410b83c704661564185880903521b5c387880d0d7e202c40889ff11fa28b435881f903ee0a1c36581a083532034405851b06760cd43a488110b0e1ac40d483ef085a1aac0f38673050e17dc2f88165067f07e42ec42a7848216d42c9833f0401071e2cf83d5038e1e8c00e8241147e1e2a0e3c59f07aa1e8c0ae878b003a0904100820302a6212c27e885f0bc20c7c0728325003a03741be8a8307b60b6c0e3415d803a1e8c0ae82a705a3065c1658a4d0a66001c06e822f05a21562153c37f003a0a9c0ae42cb8a6a065452642a786fa0a9c03489a482bb00740ae82cf05660efa0aec01d0f46167c0ae83d5032e09044f48a3f045e036427f8201155e0b2a0aec01d0f462a4412082010a4a05740dd8aaf0bf1149612081530406212c29280e511420df45418ae48b3f1e8c0c3878a8a87014c2a14571891a123c19489e28a870144289451182a20f1227ec55900ae036442f4473855e19d438c44558ab2278c10181590142015a21ec151032e237c27e84fb143910ee16a85bb12820e7439f441593421a921e0c2b115190efe1868aa4873b10f41c4c2630b5d0da6365818486c70b542dd8941055a173c21e85ae8677225c4468886866b009c011802512ad0cc61b1858e861b098c16e42cf859e037c4d642dd81ba070c47342db877e22a2167c53d032a0da418284ce85670c0c29d886915150ab61308542854f0c0c299837d10d201aa152c4a7112107463ec87df03e21f1412b82b2839b0c140cb806683330cec3f7415b95ba1fa2083c467054d0226041843101121e643e1815b033210643da87bd0a3e166435b88d312021ec425081068333056c24d810682b7020c21887c30f661ed420c87b902b614241fc85c30b1e1ef42c984d10a3e006c12b8a0506520c9420a87810f620a94471415b8f72119c3e187350d8a1ed437e87c114e204ec3d889011246193446983ed055a226435b844b039904ee25382da8113056c044813b0b860e7209dc331059e020c20c81d108621b5435a861d113215c42178433061a0b740cc87410da21fdc39f889d134608d4055870503820fb409d821c8333106421886d50d6e234c237842f12020cd41e0819908321b541c486b4878312842518782871322644d184d1120d0cd63e7882309420f02167c5c709360b3a198c083083206e40e8430189460c4a16ec76b0f0a07ae1de896c83a3020c21881d083ab0ee435041d18f2e061e2518a248113056c04184310832022428483f90b8603243948187157e0c3439085a2830f170c3a387970afe1df2044c0830862061c20c83c703a215c4233881b103a1d3436d823501a2281c12a86d507da0fbc35b86b51132187438285ed0c0e184c04441d1810610c420c81d10b8a06e44188389103907460418431083206e42e3877d066216020c3c083086210643ec87e90fbe09540c385090b861f8c20a82af0f0a1f142bf876a830f020c219842f0b9e10c43f484190fce0b7456e8a070b8e14d426881eb0f09056e0418431085e10cc20c86c10e621e7432d87af038209540e8857108ce11bc23986e30f4e07540ad87ad0f5225ec11a80d1140e167c27483ed07de1ad42f6861d0c26061a0e8c08308621ebc20c81b882f3055c1fa816f82fa05e40e8816e836306c4312401d803a203a153c1f5145500763db845508de119c2b88083083217d418087a30876202428882a7104a1acc35b801d066910ee04186cf0832) (ReplayFast.packedGroup 6 0x6d413182610b7a16ac437865706920d140548310803f0074027843101060cc40da82630b7a16ac04483bd00f614ec1a48345062222f41be8a8b07ae007c0a7818b092201541174089886206d413085bd0b5615dc251816d00f60d1422d88bd1516053c07b407b84c6098432d40758b8e12a42c0404f86ee0074044801d009e0ee403a84a710ed01d600e807b00ea02dc07c87950f2e10a43c640f98b860fe41208592816f01d403d804f094224740a8857080eb007403a804e80ff095c0c4407b809e1dfc00e8075877222a202ac5430379013e00e8089009e00744eb85c7022a04ac03f806d02ba01d429a81d903be1ca411482330ab20d941fb80f90832015203ac01d009e171c08a812b02ba01fc0e089d7016e09440e981d702420b2c0a683650ac2156450e819f157605143ca87970e521e343c181d110e6199c3378851111223442f386330d5a16743c3888b084e02ac4ca889700ea01ec2f7414d809e00744eb807f02ba045409585c7016e0b2c52084d1029a05c420c87970f1a1e0c0e8828d098e25520b8c17104b208040dd88bd08b611841de8ab482e31564111804d063e0f7a0a6c8311312071a090c56d0ace048450e40b7803a0534119855906ca02dc20c81710e5201560c880550fd21f5c40e824b104901563c6878303a20a343c388d7085a015435b41918fee20c43ea8989128505360a68228831322542ce4171832a132c4ac80d904610576095877e816f01b42e380f9117a06240f4856b03c20134459816a80ff04ac08a804f003a171c0f781c900fe02dc2ae815d04d603e41fb85590352278a0aec55d00de05742a3811105a205c41be85750ab2019c27b88bc816f00740278115025601fc0f781c9016e0d941b0819104d6001400480070e7e17cc51c8ad704ae2a7433541918ab20374117814d8c9e080205bc5c7016e09ac0c880f90ad60fdc45e81218376278a05bc5c7016e04442ba846307ee0fec45e83bd06fe278c0a68540816f03740c8822b08ca08c42b5823f117a2184325407f803a013c09581ef039201fc05b855d0aaa09ac03781110a8e15d455688bc816f01fc00e804f13ae045409581ef03921e5413580dd022204842ba80b7117a06dc0d6822e824304ac08a804f003a275c0e487950f5e01fc135825106ca158409088bd14361e0c0e8878d051a298c35b84fc824303741bf864b0d1e073426540b78f5e00742e385750ad60f8426881210f0607444b1878c80ff007402789d7022a04ac0f781c90b8e01fc2ae815d01f20f843ca87af130614cc3c181d10f1a0a3447b82d880ff007402789d7022a04ac03f8191043101fe09580dd016e01fc0db81ad0459086600e821906c2196a10cc01d03de171c2b5812112d206f410c822881f303e41de845a843324bc430800f000e0af41a841218b6e256205bc12b009e00740f7837f0392171c06e82dd043202dc090857b08b2115c2b1856b063e1a3a10cc01d01ba0ef4093832108ca22f20f7c42f0866260a0e4c04f058a00720e3c7f70fce206c50287d4832301fc0d681b70451057603782dd0a8d04ae00e804f024b171c0ce40f988c22ad409580f90455045600e8115009d02a61fb80a91179045624d82c4809f0074027808880ab234c0e4404f803a013c219842f08320f1c08a83e107a60fe402a852b02b6197c0f7830b0466096208ac01d009e10bc219841900aa04543a381250a56104c0ae823307b60962092c04f083204543a3801d0b86164c1208190822b013c20c8055003a071c1e3815b0cbe07bc0928115077a10cc1be829f0af61144229857d011e12cc0b9820113c608cc56084d102b907be3fc87d71056207448089ed0ba504960928a32838f170c0e341c992021f3a0aeca330d6e1ad446988990b0e2b1a02ac01d009e10cc20c81c9006e05743a3805508021e443c3894d0f05015602a874683232764151415d82ba064421e8ad7150609aa0e4c01d009e10cc1de896d0072096c2bd419186fa0dfc1ed83d90cc221a44d781c282ab291c25d41158eee069c3b940a982b2278a02ac9d902bd013e027801d06620f1c02a815b0cbe02a420981c9022a29fc119837f04ae064450986b702aa28fc3c1878d051a131a054c3c702b6197c1be837f151e065c05489af04d6133c28683dd04b102a61bf837d03861bec43583dd0a3208cc2e484d1015210542c340a98ff21f5c502881c80ab013c00e8055117a02a41358a83029e29ca054c01d00aa1aa445e40558152013c1bf805504a205541358a7302a21ebc0c8cabf13b2166a0aac37d0cd61994008869d0d0a0864239405586fa0af41bf80a90a7e013c00e833102aa07bc06c83dd00aa08a40c5819100ae001c1ad8abc80ab0df4119829d049e121c0de80550ced0a760c381510dd6295424884d10f2e1e5408a858683df0f7c23282311542064409f800709220bdc28941558cd6199434e8685055e0cea054c01d01520fec45e899d155902a61bf837d015203641ee899d0b9102a600e815d06fa0a74027833107be0c0c0f780a904a2292c4d7826b032a29f45418259028626740a580f908ba0ef42ad40a983862b5c2328231098a2132027c01d066203741e3804f02b6197c05486bd03922afc08a8a7f0b0a08cc1f0837f0c961a3c17d8067045608bc09f82510402166c092c6b712be12c208ac6a51112))))) (q (q (q (ReplayFast.packedGroup 6 0x662c18983005602cc0048007000a00640bd84a3151d00ae552802b00120014018802f07620e02017c9bb154900a6015873f000e00240028aa507620ee42f980b3002200741278028805700ac1d28aa48057001c0048005005e00ac1d08073086a2a92039c007000a002405980111472147c017802b074210642d08073001200140038377005200bc01583a1088a0dbc34d80b3016e224c54783e5067901ce03985f31472001400380090166004428f802f00560e8420c85a10d6e19141bb844502360fcc251898282370024002800706ee00a41b7869b051a0e141f2869901d3170c2bd4073800e0014004802f00560e841bb844506de00640ea82e5095a01ca059c0b3033a260a059c5c71549021e1d58033016a02cc08d802e810b08b41c24047806a0ba2000c8990c8626c42c28385035603a418b85dd008e18143148683010a004c0008087052102163218385062e195414684ef0026021c0428441096e188212dc001010a18841e6833905e9093e20e894c8363050413588b3046208fc071407f902601fc40840ff87c200c42dd81b1036d03d63ee81bb0709020e2e089d50482164445880ff01ea020a125c2570bfd08b63ea828d1035087e2e382e0843312a42be406589c601920f7c01d100d067e1c283e1033e163a0e9c5930a0210fa099c8710a9a04cc0d2828a83a30de40168200836f25cc40841b58b8606662c8858f048610fa0bbc475088105762218031088d04c641388471041046e007814907ea23a400380b905720b9208ac1990ff103ee2e185910b1e006e204801a81d70e0c00e40e1806612940bc40d58fd20aac40e408d838e1f92018c371003a03840758031036a10c407083770fea0dc43f285ab0b5e14f4298890304c604c43df809b105a1eac046879280630ddc0da85bf0b72057441687930862026c01889030f7e0dc43f280e10fea1eac046837d154e0524100820501f6046a046c101046a209c28c80d510320db404640d581aa0c4a046c8270eae1c7c372881909c20232018c1b50b7205743df81f504a620b41b880e1086201b429e85b3062a1d2c0e9862f0f26026c1bb87e50fea1eac3bc8177022a055c0188033038e21ec3e9415d81c20b3c0ae4131836a0fe413d889f14e9049e1ae88ac81d70acc038806f04ca26d2070c1b701d603844a0882681c30ddc07581b7104215240e8882d09aa11bc0da8431024e1efc0fa89ff07c203842d541278dca1d5c1b887e5104203ac0db854903a220b43fa812703ee07e410b871f045a0dc407581b70a92074441087e5105a085c3fa87570e3e1b9409841d1836a10c410c88aa836f0ddc3c986e50eae0dc43f2882101d606d42df88270b7220b43fa81270f5607d43df81f703f2146c26a832f0e3e0f1c0db86ab0d5a257c493868106b203bc3e981ef043e20640ab82010ab20a5c0e8422d89aa146c356868113ee1a3435589270782042c49e8368843f1b0c1e0870d04e907be1ac87d30a361c7c37284a50782206438682f2836f1b943ab83710fca208407581b50b7e209c2dc882d0fea049c0fa81f703f21c7c098c8f9043e02ac11c85ed0c261744158851b09aa24cc33989270cfa1a2c4fb81a11599049e28d846f09aa0cbc34985f713fe19cc344867f0d560fbc1f6835913ee23e44d1826d04722a2c2a785ed0262184c0d040eb86ee07bc0db8903045a0e743df81f506e21f943fa87ab036a10c404d87930ef2049c2b787d301d620640ab86ea83df06dc481822d073a1efc0fa81ef104211bc2fb86ab105a29ec413422d904206d42dc882d0b7e209c26a822d0f7e0c244d1422d836e240c13181b50b7e10c451a40e1868a0d2403781b50862299407084608447137426f85f0843f139c4d44219836a10c42d783f904f60d245328223123107be0da84310b5e0fe408b8a7510ba1a3a0dbc1b5086207bc0db821910421efc23781f5110a1a9453d88270a7216aa0dbc219105a06d421881b7115508660f781b5086209842d741fb8d56249c49941ef836a16e42df8821105a209c23784d503de1c743df41ef86fe07bc3c987ab06fa01a40a489aa83df09840da84310b6507b629181fa83c314ec2e641d1891e054454541cd835e066a0e4c1e709ae15320e3c7d3051a20620ddc55f0fb906de29c883e836b0dc400e880e83530e1c3ee419f89a21b0a0c8c505117d062e0268a2682fb22e440d4171894a087a0aec30d120505563d887b9129e1ed20a9c7ed129e20220a7c46f0a3613540aa8358829b07b40a9817c8257208440c84d9105904861db896c822b29a4132874b108904261d988a881f30edc2bd40f78942220a05bc5c30aed02a654b84be811324dc2cc40838c9e08ba027c05310f9007e25d8a970b350076027801d0b7a007c03dc3b90af5007e00e804f0862020c19885bd0b5614640da826304c20ddc00f807b06c6250446c843b0be6247c00483f3000a224c084866a80f70074027843101060cc400f85bd0b5614640da826306ee21b403d80890a760d241a2872908260c440e383e107ee22f433189e3028a054c054895f08fa1e32054c6ab127e1e3a044c26304c217cc48f82ad00120fcc00288930e7e00442708a0480f710c42d5826300f614ec1a4834508260c4402ac3e10e71007e00e804f0862020c0da85bd00aa007c4a0807a80ab013c00e84310106) (ReplayFast.packedGroup 6 0x1e5c28f859b0d6a22643ca878513de1e22059c0a7080e0ec40598ab2814300b427d84550ee100b6016899d09f213c405085cb106a1e2a050c0a7080e0ec41c984830af900b627c8011133a13c4268824b0142128425187970f2a00b40db81290f120f943b540a1842a02e42be8795077a028205cc15703d605e205ac82910621fdc402824f0fa9028612587970ed600b41f28788805b117c28f8790802301cc278882700e600c427c801109a220b441785730f7d00460398a52800300041de880c800300040ea857a800300b4008801d10020b9c3e880010c9a02843f98949058a20aa050c02d11b500063218011003a20043f1882907ca1d4c3708000805b00443f182e70fa200b400e880110520f943c884a3102e04f43d440718c8600060008386805b20ac008801d10021f8c41483e505ce1f443d489e100721fcc050802d14660c2c06886b504661ef432a83cd0406031404e826d034100b617387d100221f8c00e880110520f944f080a1105600e43f987a908320de4159802d05760e8405a802901fe1bcc0a48151096500b6159802d00e1028641587530e361b8440f8abf1426068c38c844908be1ad4154823b0ec2088a038c071031a04fc0cb820501420802038c19302860524259402d80e201bc1bd82b306f200740b6802d028206c40e881130b4e08cc16789dd05962afa01cc41d08f226da008c7a905ce029401c837506e620cc0084039807204e41db8939021e0dd41b780b885cf0b6c3c842c587fe2032151c06d0539090e1518243109210342c742a38b26103c4a9429192ee204a0edc2570f5d07562e1880c8357170c0d5419b83b605b20c9c143090a0b2a0bdc17b0f461ea43b283ad020d05ee0bd8765075a03a43d1417b8f460acc1bc836f0eca0eb43bf85490af6044c2de8516823f10d42d541138946290a083c5c70af503fe15981930589032629d853d0051030e25188db016e1dc2041c4a311b60a8c200406182260126024861b095205ec2538039020e0dbc06184da8093012430d84a90f0901261c1817b0b820324024819b010603f426d850b01fe01841488809023e0a3428c81d48107020c06480490706186c25385c113ae0f0c2bd40838c3612a40bd82e70106136a173c2e709b50186039817b0b821ca403084f30a62104426442e783360324024838302f6170443780ff01fa0a4408f85190a621ca4404828d03ab0e1432481d50c8221d44a7419b8c36129c25487828193186c25380c90336142c3cd419b8c36129c3e580c980e6136c064850b0ff5032606481078c3612a43b140c989b60b9c01580730b8224c4285870101921fe408387c281931fb423382af1246066c1f080c910150b9e0bd850b1011040e08187f085cb1e3c3c18a610f0d047e2d6811f0b550a46014815d0a72218a0bdc503093617040bd42498f1e13643c640c181821daa08dc249052103ee064811b009a03ea170c5c30b010b762e180fb05ba092444d424785ca091c124889b05c10b962dc82dc85c310fc4e242dd8b22164c287843e85af10dc16e4179894605e44b6848f05ae00da16ec43900510b66299853500510b4629083330a950b3e2cd84490d6a0f9444c88010ea21ff2133c7a10f5e1e7c3ce841d07ca283a03fc53109e6256426085350a6600a403f8117098608bc133407f8222047c28c84d1009a29d42ab823310220b44128807f036e0b3a168c23f04cd0b3e22487ae80ff0dbc380807e8597132c1a484cc858b0de41bb82bd8996133c18f830685730804101864f045e03c451042b386f606861bc806682730edc05280be823b170c4e040cb88ce0a1c1478017124e22d428f88bb0bee2b0c2cc81390d6a1ae432a867d0d1a0f341e5852701160cdc2ec86170c6e0bd4269811d10ce032c0d042b18272119c1f183e70266113c158847e8267139409942b182720a2a00dc0c90036046a156c28d0a9216f42e188310dd21d6c28f846711c21adc4af85f708f611fc09a84e509c60ab41f3828a855b0a3423b851712be191423f838b028a025c102413d851a0e1432286ab0c8e2144096813d0ba6200209ec9b1046604f2155c7d10faa069c3e642a3889a00da14fc02b0f450a761178229022e09aa148c2690b2109ee1318261005109b60cb822e84cb16fc50a417186ea0dcc033829902e109362c6882c80d7123424581590536015a034c37f06fa019e033806b00d200a2122c41d100907560fa87b480130eec0198008814302841264087856e021a0e9c029086e25120d7c41d128506ae0cc889b081609142c9419b883a21920bdc58f09160c9c39e40b7874a02da08dc5930816254a07eca690b5a0d3c2d740c1851a1da2039c371003900ae03985c300561dc2059c489072501ce120859300e602cc1fe801c80e709042c885930656002c039895300ae0d540488494816709042c885930656271c0d9805700e703f4101402b8482266c1008203003a028404e802b035e015c03985910656164a039c241040602844cd801d013a00ac100813f035e16d4059806d033613fc039805700de170417e892c8167038c12c826b045501ce035806900ce0012015c241005500be060826a805728ec4f44029800a240a00cc5b9138a006c2c84007800e0662004c36709560b9a003c84903a500160048007000a2a9400c86990b8600ac51c80290af5)) (q (ReplayFast.packedGroup 6 0x2062dc819880f3051c23f40778e5a052405940678a3e01dc03c81b4800b1e5c05b88130f2e019c05c85c701021ebc00283008173019c41a879680cf204c3cb806700ea1df2033c7d700ce1fa400e8807103a204c415808101720a2441880fb0f5d0a261f289648173019c00e87e91026170c05c406790260ec42be8813051a170c418828910561e5c251881d0f5e019c355895f0efa229405281450409019e144882b09c21e5c2c38233147e0dcc0338202851b1a9c409428990260ec44e1879680fb199c352847d00fa161a134c233040107561d881d484c31c7c372883c84971d7c124c0550e9108f61b88744845b003c0ec4183941a1b9a050c0a10f2104be27588fb156d02863ca80a108561e5a08ec1a71009028605088c50ec9035646e89ee814300743cb80a1157e128408e812f01aa1e540c18800825f1e5409787e281ab1e541f280d513c20cf42cd418d92ba1f62050c0a109421234245815902a208b414b8057052625840c6855901ae08aa0c6c11d031908b600e821314a106360aa801d0f2e1e543c8818d0bd504763c584a1023907f60cb80b283f7045c00541ef8166065c2fd826c83b3132c2668349060d02261f2841d011106d612485508307007409740818f2e209404086ab124e060c4b6881310560ee41d284b883070204355895f104a20ac40e8183089a1f5c482836f0fd1060e412808110561aac49387f906b21f5c05bc8a90772204a040c7af030606d44188825103a11a405b87e902f21e5c08487d706de02043fc8673119506d605b87e90326204a0c1c0b70fd2204c1d8896d0f2d03de2e580f6816f204c0da80731062201c05b818309461e5a0c1c82b02f220743d7882503061f5c2568796830700ac0aa84690ebe1bb43938905051a199c337867b0bce219c3ae83850302060c18782f107ce07f205bc11d016e076416e87ae83b31fe4412881d1056134c0bc8a050fad06d6412882b09aa0e0c2c283e503dd06ae3e387f70fb225943f74193876203a20bccabf032605e44154193957e146c41280550d7d001e2e1800682f30154406417583f624fa094c41b083e17f2087c23d1145025616b8389005100061b7817b074a15ec2e1800100aa02544b68129003a043c0aa824b0f2e147c3ca8235031a1122087c3a512da15ec2e1800100aa0074087812f0f29043e1598151032e043c37981790a8904be3cb818d01ab095c55f861108bd025600e817b11b60e942bd85c300020154259815b01720aac12b809501aa183c167823301ff28fc15940d5834e000205cc831103a0354403846707ca23f204ac5c310360ab4402405593760e941de876d00aa0ef42de819280ab0ef43b9805502aa119c0fa84410b7a0ef41dc8095005a106433989510ed10256233864d00aa2b4c0aa405581fe06ac05c809504c6098401485bd05ae16ac29b8519068a0ec41dc83bd02ea1dcc0ec802b036a1344134812f00aa11820ecc7e70faa104c1168a02835702e41de81ab0ef505d61d287f700561e7a05cc09504c6098401485bd05ae16ac29b851901fe0e941d883b9077a00c405c81750ce622643bb867d0eea135407787770ede0f2449f4175812a098c13080290b7a0b5c2d58537077a1ddc1d283bd0eda03fc1de817506b21dd20bac3b9077a1da205cc76b01721f3c3e387d10f92135401683e5051102e60ba87770ed602e44b28773032720d43b141758ed619cc33c88990ca600b43f587f113e21fca05cc3e50fd623343ff40958b7a00c405c81750b5a064c2d78a4505ae0764118822901e602520bac17502aa0aec05c83b9077a1dd439b867306b21da20bac175077a1dda0bac0b9077a1dd415d83b9077a16f4237817503ea05520bac6010ca600b420c85b10a3215e4254817485770e941de876c832716f416a8192849324ec4e741f38b0604ac12482cd0d7a01d40f942a984ae26da13ec40313a1099e2df885305ae16aa127c36b08b508561f2807082ef07dc0bb41f38eea13643b941eb85ae16c20f0c23304dd075624d887682ab1d9c0aa878083a70edc2be41558f6e01d43de886f0f86147c0e987c10b860b8447089310afe128c35b892702a9074e03a83bd12da29c20e8c367036312ac3aa41a187220544059419385ae16ba099c0ef07921612089c2c307090116022813281c7119c168409f801e044a033c09f00cd035e06b806681b7036c033409d813a019a06fc0df00cd02460488066801b0034071400b8016038a0c6c78907ca1e120bcc99d0595052e41886230272166a051c0a3080e2392008c01109f21344002814b02f2061c13387ac830f001405087a309460ffc1de876482f3028425188db000a1d920a5c0a109460dd41b980670296123c1c6896c8287234c016413d80021dda09cc25710610286002877e805b24043b44005805a004427d84f909a2061c050855901fe001408780b3036e080c04b8811107206a2087c1510a221bec539816c800b14f429d84c3000a098c11440ff8b7a02e4131826103a5028654980a081a305440a140b98b7a16bc2d6853d05ad02860c380a1006a00b427d84f113ba15f41fa857909120acc2de80b3078602e4171827d057e0d2c0f040b983e60d0c0f040b386ea0dcc03340a1805a061c437878a805b00b40c384fb08aa00444ce84f909e2134405080b30172095c3cb40b98eee) (q (ReplayFast.packedGroup 6 0x160c1c1800501d601d41f281ab083a095c2ce80a10d6d02ee05a813c813f021403d8383016a027c02e8055000a007405d8001052502ee03d80850706027c3b140b580ba171c436819d0ec502be1f2807b07060286322838501821dca042c05d00aa00140ed807b0f360e0c00e817b04c101ee02e80550b060e0c09d83b911520282039c16b02da066c0ee86fa80c7025c0314071944600d202ec05d00e223143b8407190120e0c00e897300e2203423384e100ba0b0436b858511fa27fc35586ad050e0a3c0fb81f90042257c493868d047a18f4071860b06ae154c0f3848080e30174152877080c3007403a405d8f4601cc1c1801d00ea0174406849b0ee20e0c00e897300ea1b5c46d806100e21932039c383003a25cc40487cb08ce04bc1c181bb0dae03d402584170176191427681350d5602ac144406181360e5a02ec3e50706017440481bb139101761c1809f0f1500e601f805d00f6021405a806100aa00140aa82550b8600e43cd80fb0f9e11bc39088ec807302bc02a85c301f601cc0248179000a01ec2bd83a511c21adc4af80e702aa095441a803881cf1dd43b589050ee502d601f8049027902be03d8764810b00fc03d802b0ec901ee2e1886c80bb00fc2e1807a807f02140a78085007e0ea44548794807f017400e87f7007e04cc03a88310c46273a01fc0b5103601743f387f7026601d435b8645027220c401f80e70d721a344af80af105220c43748623008a043a09cc28f1321039e35a86550d6e19141f3838701ce0f32057c7f7026601d441886b711a626fc05a881b0dd2034c0578267041617da042c77b010a0ef440840858f2a086402e87e70266007403a80b51036119c41886e91052188c0a586b70d6a1ae44af8645124e17dc4d9868d052e021202ec77b0f2a04cc0e984a901f2172c05a87950266074c25482db106200041b8805c816b04cc418815d02a602d400e8138816b0dc40a9881103aa04cc05a815d82ba126c10f881082bb20440a980010ef5054e462877a829f04ec408413380aa204204dc78b00e601d404d87010b76053c40484a30fda20343d1815702a6202c0998645124e0d643e582050d46025c4b981a88267135433f86ab0265054e0c3848c829f1e8c0a9814500e601d404d87010b761fb420f841b0dae203427088a5029e199c4288239047621d435681ed0b0a017c1f480d282a701cc03a809b0e0216ec3f6841f08361b5c4068269029f1384233858703ca1aac35681b500be257c2fb868d0c1a008431d86c3114a12041418285034a27ea04dc5790832026c0a781530b5e16ac131853702b9053e0a7815380e61c020a7c7ed101a106401880750b5e16ac131815d0a76202c3c584ad0f960abc0a783c902e9026e20c809b02aa054c23382211011054e018807502a61f7436e8a1682a71fb420c85ab0a3207d43c586f1023b04243e540f18d0e19cc10688b681d3054c3e540e584060804327822f05460394078800b001a027203ac7890ff61dbc1de80e90ede01d44008055000a0b1408e87fc817b274c2cd409f813e055c4b6816f006e02f410242c58f120b14163809f0f420b2401b816f82ae128c0b742c992da0ef43fd42c7858a048401b84010f410b1616d876e85870a641a0409b81361c02052c0a50dee02ca0aec15d005216a42d742bb814a288a125c25d016502b6056823c81df11bc28f8a570b321adc35a89270cfa124c19b80ee81db03b412542b1804e2212156c4df09ba034a0ebc0290e96075c06842a7847a034a14bc28d11690a4e12b80398f0e1e2401c878284c31e7c01c87a082731fdc09c880500721f520bec9db0539017601f8623122a178c0be40218042017201dc03b04c104a6010803b0251085601d821480e300ec038404580760112146c02100760ac2032c03b00c90a2e010803b089d0a2601d828a844700ec1114267804211aa125c03b07e1092601085da8007008400142458042175211ec0210ba106e6010803b107506d6010803b0bf9017e01d802100bd069e010803b0bbd066601d85dc81b700ec2f840d78076175a069c03b0bd902c601d80b0817324a44a7406b89361414035406793ca0c74116402783ea1efa012c82f0f7e06e440c4023899e0d1c15e40218042119c033871280432b0c03387130cf218cc01187070e3e009401080270dea0a9c37f83a305921c0a033c0670e3d009638f86f9004a1c6c2e3870e804b035c39380670e2600940d3851f116a1c8c42b802b0d72210437e40678dea008c38380830df1008e05c870b00ce00940108023004e1c7c069839f0ca218c442b88b7092e1264389846f0a321c5c008848b0502035c393851f0e361c3c2e3856506a60d9c16386fe81af015438740b980e61c7a033c025004e02e43898067116d034e387841d00aa001205cc70f0e3e126c38d84a3004a009c02a87970a3e1264033c6790ca6265202ec1f7067d016e29481a304ee007a02cc197031e036c06982fd00ad00fe12287f6807b001408482aa80771d5c397872b007600743a2803f0ebe1d2403a803c807f09243ab403b8eae092c11e87570e5e00ec3a984a903a500f63a9803b8076019c3a0403b8e9202e43ab805900b600f402e803b007e1cbc02a85c30b8e0e943af875b0ea625b40d3852481731d5c4798748812b16fc13388530a6e025205bc0d700ad) (ReplayFast.packedGroup 6 0xb60008778805700043e987e500962062008c0070b7e14c42788011039e0d84264803106ca09fa008c4f11571001e000880e800b00c403a4001802200bc3f680010ee200ac16d87cb0092001c0aa802d055e001412a89131502068c35b880b124e03a42518121064500be0158001009200443b8800702aa24c406185b51012001423389130d91000601580110ee200fc00087dd00ee00443d1402d80221dc42da802d0c9a19cc3c5883505b60e5c48d80e8805b16d400886690c8600ac07c883505b61f740dd819f101100ae008878a803b119c47587328023004400e80390002014401c80010b0601544e1896d02b5007602780118762041c00e8371000e055401c8055000a0ec4008896d021201d412a89b70d6e234c2c18949055500463bf8011014a1d8a011c37100e90076003815500aa0334002401180220ec41ea40118072015400286a3085604f2007c13f0399001e030802b000e160c01c87dc800f00ac01a8477000e01340ad4007800e00d401f802b0fc2008c00e8011025a00140f8818d11fe06dc00789c2804700ac0168055004500b6015801d00ea0044003803508ce11dc00282570f0a1e1c20e859d13d6000435b80b711a608441cc402b802200b43f6802d000e00ac0178037055e04b41df8004806f00bc016811c805f1e2c016c02b0022001c02a83b1138604ec002878304ae1e1c15781a30f1d00ae01a84770022001c0bc8037005601540c9802f022a02e401e402b80221fb401a80370056119c008829f007e026c3d1810900fa234403b802c805700d423b8007005500de01a80370f1500ae209802b066900de02a80390852001201ac035015e0154029880900ce04840b8803708021e8a033c035015e01543c54053806a02bc0298001007e00ac02a87a280a700d4057804d80aa1f7201ac05304ae019c35b88d3009a01ac01a800703e6287c0ea87a2806b095c03386b711a60134035800703e602940368109006901b612b80670d6e234c026806b000e07cc0528011006e100403687870136050a035c00703e60004008801d031a2a24462876a809b095c03386b511321adc49380010022001c035804d003a1f6c36687e10fb21b1c2c2858713d6059400f83eb047207e4050404d800e095c03386b7124e0044026878d02122052026c25700ce1adc026806d8762249c008800712da1a8c172404d84ae019c003806b0d6e249c2c1859700221e8c02680f7017501360088007014a01340388401006a02ea035c0010b2e001c55f81f10436075414840678002165c00880071426166c54a88d70436075404d404d814e01aa008c36f009a0dbc00880610046015401c83a50b0608640ad40618002014e01f8039053d00461b78011009b0134027c03900021e12026c36f00470a7c026401186de030c041803f00021e72007c03900020142003c023007200040078785000e004401180390002003c180879c800f008c01c8001000e0154007804f024a056a028c3bd0ed5013e01180390002003c3c2404d807e00043ee4023853e00fc00087dd001f003c011851906e201d4059886b038603cc0628053009a035c27f80050a5a279447082eb13161ad2026c00f01660dc4028800f016621ac2ac805306de00fc1b881c3009a03cc11980230a320184268899d0652019c1c981ff078a01cc454804f0b0d019e01f838f040a161c0a286ab12be1652030c00f0166014c1b7803f01360dc403a81c3018a279417583d10cb2234c03083b3076e00b43f64061801e02cc0e180c506e201d4029836f0136279417583d10cb2249c43580f3001601bc109804d013201b40118519072607fc1e2816d115203a2029c00f0166070c1b8886b01e6002c086804d013e0ec40c9845d00a21564192831913c901460e1886b01e60182027c6ab124e03a2011c00f0df602ca007c0b3001e089c1b8837303f6014c0ec811701820af4011896111b2035c028400f86e20324059819704da003c116846d14fa0b2c48f804f00921512007c0b304da2124268823306de065c00780c906e209440de806700fe247c29d802311b201460c3805080ff00fc04d81890009019e0598371032e003c02a8961057a030403f86d2809b065c026806681af16d412140c986e200ac1b9825101660dbc0fe826d0466156411f81ef0a3224940ef80c100de044413180050b361adc35a89271132032403389e501320c6c18c80d7057e03a41d98ab105bd035e1d8845c8193230401f40c1819226ba030c1bd00c102ee40587ed08de0b4a05bc03f0092001452d8a5f021e040a02ec05d136d02d60aa87be815f001441740a185e20bb415340298df6141c2788099099200a4115409f90d6070c08c80f3001501d603a88028133156414d824a810b063c0be405984a2264a014c195031e016401482f9013202da03dc4eb01ad00d601a84a107660dbc1614047893a0a641d7836702e2011a030c19710d6013c116405d9102245a017c05502be0012000c38300c201ec05a805d005e000404f8085015e1aaa042c3e5010a01ec05a805d005e000404f89b10dce08cc07f82b8805f027c1c180a1003a017402a80b50b06045403a83e500ba0ef4042857d00aa02d4002841d030600bc35a82a8805f0f941c188990caa26c41e68233018a03941008259045605cc01740a18176017402a809f00f6)))) (q (q (ReplayFast.packedGroup 6 0x6a032c03d0b7e0d9c25583bb001200cc0d882e904f2053416b827d049d017e03b803c80b703b42c340598a3613544fb810b02ca061202bc0d50b3100c61b3803080ab003c000806108bd013608283ca8017002c03e40398016015201ac00b0099006e0058514803313b403d400d8186256403a400b807a00d40058247000d002e0038035003600340248007006a006c028850b009e091c01b8729000a16e408d800b004e221433380b5088217dc33f86730c9a0064268805310f2042c28d81650d8627dc23e80a10302051a00dc5b90035003601a85b90a1608dc08f811b001603f4484400b803216e400282410b2610fc0d9818b13d208bc131800b001900d600380350a1600f201ac0350072010601e80cd005900d60308037014600fc02780af00a600e402b83950582011402d859b0d6e1ad435c895f124e1954346846700ce22ec45a81650bee26cc146804100b2017c21183cb079a032c13b80c7006a11ea02fc46700be0234305828700f1016e28f80ae80b3108419b83ca80af02bc02b80b500ca210435b8037004e1c5202bc03d00ca012401b804f00b2015c470841d0d6e249c45a820910fd015e12080a70102015c15084c3018608ba02bc0810a02015a02cc0af00b21ca455f86c901690166057800f0072016455f8729009e0e5410b82c100a203bc03089930346016c35b86b50d720ad4493867d0d1a18ac03884bd0392185409b4059807a003c0578abf006e01240178059028a052443886671112273c03440598482080201cc03d009e02bc28f8085016a210435a861d0d6e191412a806b014601641918039007e055c4c28281154202944868986814b13e4266817f016a08cc013821c810b016403584f9010a00f204fc0610b3502161208084812702c424c406b80c200f401b8467009e02bc28f80a3007e01ac02c80930b361adc01385f68127090404980858bc2021421f40938a3e13442f286c280af024c04f8a3100ae01a4061826c812721a4034405980a202bc02c804f0a3a02d442086b5004e1a4a02cc059007a0904049802e80b300f4028804f006e02bc55f800f014600fc03586d90cce19ec433817f111201644f4407580ea030416c40a3807a00b403b802e812f027c266409187ca27fa03ac0c301221bbc03a409181461322033c25f0a5e059c05e40658a3e013a01ac23d00c900860d78048801b0034048400f807a00d406e800709a20204033800f07c20294059855900ae0564103809701bd003e268800701ba00d4040804d015a019c0548021012e081c4fc81590176003a054c4d1000e037401a8081009a02b4033800500c2156405480b701b102e630981c1030902de0028061015e014418d8295016e01d406881610002142205bc0050462020c03488a702a229ca054c55906ca0014057817f044a02a418d808300d202e405b81510282127a054c051065a0004175846f015223b2010c4d1000e037401a8081009a019c02880d7007e014c06483ef0446008406cc25d00d10086028800500c2008407282590456258445380d881cb01d40a8820080430014057805304e2008438c40c989a2001c06e8035010201340568067000a037c0648229054608bc4b081d70177030c03a805701760d9414a832c8193134400380dd006a02040bf8035000a01340308051015e035c01f80530191037e268800701ba00d4040804d015a0014033806100a202bc06b803f00a6037c0ac81bf02fe0326000846f0e3223b422481f703f21adc35a823b0c8a19f4156838b097e18d411e82ef04e9020605385e0806b037406b803f000e01442688035009a0394064804f010202bc03089930d6e191401e85e107c210fc204815910aa2aca072c0dd006a01344eb800681bf06b40f4829c806b037c057800101be035c01f83e501ba085c02880af09be014c03084490b3608ec35a82ad0c0e00d206fc0ad01ba025400340dd807a001c06e80670a16032206ec4d101be02d41298027000e0144056804f009a091c05786911325035e01e84d101ae037406fc8cf005d037606b80ad009a068401e40d98cda020a06bc00709a2019c20280c8819b0384017400f845e096400740c980a2013c2698036815b014426a804e8143182c306805f02520e6413980ac811b0ad4315862d048a058c0d34047808e02340c840358caa05dc34981f9014200d2021c8eb13610106021804080170f1c005400d878e003203ac0df00e9030e06c80748183037403a40bb85f601d205cc43300e902de217807481670fec03a40a787f201d2052c3f700e9028e1828074813f0bfc03a406980d201d2022c37700e90106020804481370f9412d4017802e0a2a00ac015051102661dd8126811b0ed4051408387be01d2000c00112fd01fe00082b0804f0004013403b800200ea012c001004901f6000824c80e30004098406d80020232035c001038d019e000812a80c300044c64055800229da029c0010dc901460008820809f0004413404d800220b2025c0010fa5012600087f4807f00043f2403d80021eaa01cc001096900de0008818806b0f2c1e78105141500be00087928023000440780010a6200442df8035012a07ac01781d10f2500d600085310b7e047c008826504f600bc1b387930ef200c62558033077619c2017c11f0002009c3fa87d310320abc233844101e1) (q (ReplayFast.packedGroup 5 0x144237800f000a002404a8026801b00b400680a5005d003601a8001000a001c008800f014600fc1f2802b005e01940164009806a024401f4001806a02bc004800d003600fc00b8049083a00540004017806a003400d803f07ca02bc02a801701360022000c00f0002015a00dc00d001202bc00d8051000211bc003804700960dbc010401b802e002400680af09e222fc025836f00921074157801b0a32252a00dc0490052094402e400d815e005c011800d00a2003c0008019806a014c237803f042e02bc030809f08be1c6435a83ed07de07dc44c867d0b0e12f4119823902fe034c05c829c802f02d404b8009002b029c0174009805e00d402980a3006e005402480af002e107401f83e500f6001c491804b06ce009410b84670956002404489cf00ae08cc11c823b0d6e1ad426884eb033217dc32a86af0c120f34062808b0456033c080826a801314640168035002a01240578017083a00dc051803f07ca248c02584ab00f6001c0128031001200cc04683bb00c201bc04c827912b21bbc46b808f00d6027435d812303c601f42f481e0802f00bc0168025002e00340078015009200dc01f80af0002281402584ab000e0d9c018800900660eec00d8061013e01bc1a685690d76023c03481e30bd2048c038807704dd005e01a80530706009401b8467015e0034028800f0002018404f845f003e1ad418788990896016a00ac02d005e00d40298007004a00dc057854900be00fc0308045002a108c2108019002e085402886b511d9006601a803f006e119c025806d00ce06d40dc860d003218fc4f7401980a600d42768019015608ec355804312be07dc0a38872802f017c1d3836709560024019808d05d2021c15b895911ea00f405f4015806a00fc1f2846711ae283c35b86b509da13ac4af85f7113226cc0fb80ab002a005c23f4025806a014c050803f015e02d412a8235006e119c0548049004e01fc01285f70d4a109c212861f0d6e268c055821d11c200640e581b8815300d4050803f016a08d401b8467004e010c02240a1815e008c1b78049083a009204bc035015e003c000893480f700d40578051000223fa039c0690142065c0398169012e01ec14e409789f6025a04dc0a7013501de1198076813701cc05082b28027026c009403d93ca0272014c0290079029e464803c814b0aec01e409d813a00f2043c08700790286288803c811b162c01e4085841e00f2040c205007901f6101803c80f7156401e407993c600f203bc201007901d60ab803c80e3052401e400d80d200f4006819704da156427a809680d70d7c2998568803700f41b383bb01c200cc0a682e90652) (ReplayFast.packedGroup 3 0x36c31a860300160f94009838a8017000401a80a3001e000c26880ad00ea124455084c914a21b4c1a7800f01462a8400180750016020c0398a6f0101002e00380af0a3e0f8419380790015003e0208002801b0004003803500a2146c05680a3012e006405a4009800e00d400180a3007e02bc030851f08be24d41f280730169000e0008053006a001c01b803909c2119c0028009042e028c01f83e5012223f42c281f903ee0a1c14786ab0d5a1a941248003124e1a3434081c50c4e186431c80e30076003417a851b03920162006c03507ca01343104009806a001c01b80b5004e0072003c04f0003003400080070022))) (q (ReplayFast.packedGroup 2 0x2b4268800f0096028c01f807509220a04550800b000a0f9426684c902fe146400889e5056601241578385109e190420d887511a20e6c1e08092802300d405a8027046a094c4cb889c8017001c02980350006134403a84910502139c27484d5014600fc05780610a3e166c35b86b50c8a226432a80ab01a6) (q (ReplayFast.packedGroup 1 0xf942c284af0d56191449381131265000e01a800300ea0004051803f001200141f285850d5619140408063010900260048001805e000401a80530006) (ReplayFast.packedGroup 0 0x8003005d000601a80070002003c02580a3007e0144006851b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4136,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2365,Z3410⟩,⟨(R u71 (R u70 Z345 70) 71),Z1693,(R (R Z2567 u52 52) u58 58),Z3806⟩,⟨Z686,Z1890,Z2788,Z3956⟩,⟨Z1013,(R u105 Z2112 105),(R (R Z3104 u92 92) u122 122),(R Z4034 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4159 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1456,Z2396,Z3596⟩,⟨Z459,Z1744,Z2687,Z3866⟩,⟨Z735,(R u70 Z1944 70),(R u51 Z2812 51),(R Z3974 u60 60)⟩,⟨(R u6 Z1060 6),(R Z2221 u123 123),(R (R Z3236 u59 59) u64 64),(R Z4054 u26 26)⟩⟩,⟨⟨(R u6 Z259 6),Z1514,Z2427,Z3707⟩,⟨(R Z578 u92 92),Z1799,Z2729,(R Z3907 u26 26)⟩,⟨(R u65 Z830 65),(R u71 Z1991 71),(R Z2854 u115 115),Z3995⟩,⟨Z1110,Z2270,Z3301,Z4088⟩⟩,⟨⟨(R u71 Z301 71),Z1575,Z2485,Z3756⟩,⟨(R Z627 u69 69),Z1847,Z2764,Z3931⟩,⟨Z898,Z2045,Z2897,Z4014⟩,⟨Z1158,Z2329,Z3331,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4140 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 (R u27 Z1324 27) 28),Z2369,Z3446⟩,⟨(R u1 Z379 1),Z1704,Z2586,Z3827⟩,⟨(R u7 Z704 7),(R Z1901 u69 69),Z2793,Z3960⟩,⟨Z1032,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4039 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4163,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1476 u89 89) u125 125),(R Z2404 u48 48),Z3641⟩,⟨Z469,(R u51 Z1749 51),Z2691,Z3875⟩,⟨Z778,(R u70 Z1950 70),(R u51 Z2817 51),Z3978⟩,⟨(R u6 Z1074 6),Z2257,Z3257,(R Z4059 u26 26)⟩⟩,⟨⟨(R u70 Z271 70),Z1526,Z2434,Z3713⟩,⟨Z586,(R (R Z1823 u44 44) u52 52),(R (R Z2747 u113 113) u125 125),Z3915⟩,⟨Z873,(R u71 Z2000 71),Z2859,(R Z3999 u48 48)⟩,⟨(R u7 Z1122 7),Z2278,(R Z3312 u96 96),Z4104⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1583 u91 91) u96 96),(R u57 Z2493 57),Z3776⟩,⟨(R u6 Z650 6),Z1851,Z2768,Z3935⟩,⟨Z925,Z2059,Z2908,(R Z4020 u12 12)⟩,⟨Z1193,Z2337,Z3339,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4145 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z1336 27),Z2377,Z3496⟩,⟨(R u65 Z399 65),Z1716,(R (R Z2592 u113 113) u122 122),Z3833⟩,⟨(R u71 Z720 71),(R u6 Z1918 6),Z2802,(R Z3964 u48 48)⟩,⟨Z1041,(R u105 Z2150 105),(R (R Z3206 u122 122) u125 125),(R Z4044 u20 20)⟩⟩,⟨⟨⟨Z141,Z4167,Z141,Z141⟩,(R (R Z1480 u89 89) u125 125),Z2411,Z3656⟩,⟨(R u27 Z493 27),(R u51 Z1760 51),(R Z2695 u115 115),Z3880⟩,⟨Z792,(R u7 Z1962 7),Z2834,(R Z3983 u26 26)⟩,⟨(R u70 Z1091 70),Z2261,(R Z3261 u125 125),Z4078⟩⟩,⟨⟨(R u70 Z277 70),Z1534,Z2469,Z3721⟩,⟨(R Z602 u5 5),Z1836,Z2753,Z3919⟩,⟨Z880,Z2005,(R (R Z2884 u52 52) u64 64),Z4006⟩,⟨(R u71 Z1142 71),(R (R Z2302 u41 41) u61 61),Z3317,Z4109⟩⟩,⟨⟨(R u71 Z313 71),Z1640,(R u57 (R u51 Z2502 51) 57),Z3784⟩,⟨(R u70 Z664 70),Z1869,Z2780,Z3942⟩,⟨Z990,(R u121 (R u105 Z2096 105) 121),(R u57 Z2927 57),(R (R Z4024 u12 12) u48 48)⟩,⟨(R Z1213 u96 96),(R Z2351 u48 48),Z3375,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4150 u60 60),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1430,Z2382,Z3524⟩,⟨Z428,Z1733,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3840⟩,⟨(R u71 Z727 71),(R u70 Z1935 70),Z2806,Z3970⟩,⟨(R Z1051 u69 69),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4049 u26 26)⟩⟩,⟨⟨Z190,(R u32 Z1496 32),Z2418,Z3670⟩,⟨(R Z526 u91 91),Z1777,Z2707,Z3884⟩,⟨(R u1 Z806 1),(R u7 Z1973 7),Z2841,Z3991⟩,⟨(R u70 Z1100 70),Z2266,Z3293,Z4083⟩⟩,⟨⟨(R u7 Z285 7),(R u32 Z1544 32),Z2479,Z3737⟩,⟨Z616,Z1841,Z2758,(R Z3924 u48 48)⟩,⟨Z889,(R Z2035 u48 48),Z2888,(R Z4010 u60 60)⟩,⟨(R u71 Z1152 71),(R u105 Z2313 105),Z3321,Z4113⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u65 Z1670 65),Z2547,Z3791⟩,⟨(R u70 Z673 70),Z1881,Z2784,(R Z3947 u26 26)⟩,⟨(R Z1001 u92 92),(R u121 (R u105 Z2104 105) 121),(R (R (R Z3100 u92 92) u122 122) u123 123),(R (R Z4029 u12 12) u60 60)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2358,Z3382,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4137 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2366,Z3415⟩,⟨Z368,Z1696,Z2579,Z3817⟩,⟨(R u7 Z697 7),Z1892,Z2790,Z3957⟩,⟨Z1022,Z2117,Z3158,(R Z4036 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4160,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1457,Z2398,Z3613⟩,⟨Z460,Z1745,Z2688,Z3868⟩,⟨Z739,(R u70 Z1946 70),(R u51 Z2813 51),Z3975⟩,⟨(R u6 Z1067 6),Z2252,(R (R Z3237 u59 59) u61 61),(R (R Z4055 u26 26) u48 48)⟩⟩,⟨⟨(R u6 Z261 6),Z1516,Z2430,Z3708⟩,⟨(R Z579 u92 92),Z1800,Z2730,(R Z3908 u26 26)⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1993 71),(R Z2855 u115 115),Z3996⟩,⟨(R u7 Z1113 7),Z2271,Z3302,Z4089⟩⟩,⟨⟨(R u71 Z302 71),Z1576,Z2486,Z3757⟩,⟨(R Z628 u69 69),Z1848,Z2765,Z3932⟩,⟨(R u51 Z911 51),Z2048,Z2902,(R (R Z4015 u12 12) u20 20)⟩,⟨Z1163,Z2334,Z3333,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4142 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 (R u27 Z1325 27) 28),Z2371,Z3488⟩,⟨(R u1 Z385 1),Z1705,(R (R Z2588 u113 113) u122 122),Z3828⟩,⟨(R u7 Z706 7),Z1905,Z2794,Z3961⟩,⟨Z1035,(R (R Z2142 u41 41) u58 58),Z3199,(R (R Z4040 u20 20) u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4164,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2406 u48 48),Z3644⟩,⟨Z474,Z1751,Z2692,Z3876⟩,⟨(R Z786 u96 96),(R u70 Z1951 70),(R u51 Z2819 51),(R Z3979 u12 12)⟩,⟨(R u6 Z1077 6),Z2258,(R (R Z3258 u123 123) u125 125),(R (R Z4060 u26 26) u60 60)⟩⟩,⟨⟨(R u70 Z272 70),(R Z1528 u96 96),Z2462,Z3716⟩,⟨Z590,(R (R Z1824 u44 44) u52 52),(R (R Z2748 u113 113) u125 125),Z3916⟩,⟨Z875,(R u71 Z2002 71),(R (R Z2880 u52 52) u64 64),(R Z4000 u48 48)⟩,⟨(R u7 Z1126 7),(R (R Z2297 u41 41) u61 61),(R Z3314 u96 96),(R Z4105 u48 48)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1585 u91 91) u96 96),(R u57 Z2496 57),Z3778⟩,⟨(R u6 Z651 6),Z1852,Z2770,Z3936⟩,⟨(R (R Z948 u91 91) u115 115),Z2060,Z2909,(R Z4021 u12 12)⟩,⟨Z1196,Z2339,Z3341,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4146 u48 48),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u27 Z1339 27),Z2379,Z3517⟩,⟨(R u65 Z405 65),Z1722,(R (R (R u51 Z2615 51) u52 52) u59 59),Z3835⟩,⟨(R u71 Z721 71),(R u6 Z1920 6),Z2803,Z3965⟩,⟨Z1043,(R Z2169 u122 122),(R (R Z3207 u122 122) u125 125),(R (R Z4045 u20 20) u60 60)⟩⟩,⟨⟨Z187,Z1481,Z2412,Z3658⟩,⟨Z504,(R u51 Z1763 51),(R Z2696 u115 115),Z3881⟩,⟨(R u1 Z795 1),(R u7 Z1965 7),Z2835,(R Z3984 u26 26)⟩,⟨(R u70 Z1093 70),Z2263,(R (R Z3263 u123 123) u125 125),Z4079⟩⟩,⟨⟨(R u70 Z278 70),(R u32 (R u27 Z1535 27) 32),Z2471,Z3722⟩,⟨Z609,Z1837,Z2754,Z3920⟩,⟨Z882,Z2011,(R (R Z2885 u52 52) u64 64),Z4007⟩,⟨(R u71 Z1144 71),Z2306,Z3318,(R Z4110 u60 60)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u1 Z1644 1),(R u57 (R u51 Z2503 51) 57),Z3786⟩,⟨(R u70 Z667 70),(R Z1874 u5 5),Z2781,(R Z3944 u12 12)⟩,⟨Z993,(R u121 (R u105 Z2098 105) 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),(R Z4025 u12 12)⟩,⟨(R Z1215 u96 96),(R Z2353 u48 48),Z3376,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4151,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1433,Z2393,Z3575⟩,⟨(R (R Z442 u12 12) u26 26),Z1736,Z2684,Z3841⟩,⟨(R u71 Z729 71),(R u70 Z1938 70),(R u51 Z2807 51),Z3971⟩,⟨(R Z1053 u69 69),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4051 u26 26)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1497 32),Z2422,Z3689⟩,⟨Z564,(R Z1795 u115 115),(R Z2721 u61 61),Z3886⟩,⟨(R u1 Z811 1),(R u7 Z1976 7),Z2846,Z3992⟩,⟨(R u70 Z1102 70),Z2267,Z3295,Z4085⟩⟩,⟨⟨(R u7 Z286 7),(R u27 Z1547 27),Z2482,Z3746⟩,⟨Z618,Z1842,Z2759,Z3925⟩,⟨Z892,Z2039,Z2890,Z4011⟩,⟨(R u71 Z1153 71),(R u105 Z2315 105),Z3325,Z4114⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u65 Z1673 65),(R (R Z2562 u52 52) u58 58),Z3801⟩,⟨(R u70 Z676 70),Z1883,Z2785,(R Z3948 u26 26)⟩,⟨(R Z1002 u92 92),(R u121 (R u105 Z2106 105) 121),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4030 u12 12)⟩,⟨(R u57 Z1234 57),Z2359,Z3384,(R Z4132 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),Z2367,Z3417⟩,⟨(R u1 Z373 1),Z1699,Z2580,Z3823⟩,⟨(R u7 Z701 7),Z1895,Z2791,Z3958⟩,⟨(R Z1025 u5 5),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4037 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4161,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1462,Z2399,Z3619⟩,⟨Z463,Z1746,Z2689,Z3873⟩,⟨Z769,(R u70 Z1947 70),Z2814,Z3976⟩,⟨(R u6 Z1069 6),Z2255,Z3246,(R Z4056 u26 26)⟩⟩,⟨⟨(R u6 Z263 6),Z1517,Z2432,Z3710⟩,⟨Z580,(R (R Z1820 u44 44) u52 52),Z2736,Z3911⟩,⟨Z845,(R u71 Z1994 71),(R Z2857 u115 115),Z3997⟩,⟨(R u7 Z1116 7),Z2273,Z3304,Z4102⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1581 u91 91) u96 96),Z2487,Z3763⟩,⟨Z633,Z1849,Z2766,(R Z3933 u60 60)⟩,⟨(R u51 (R u27 Z913 27) 51),Z2051,Z2906,(R (R Z4016 u12 12) u26 26)⟩,⟨(R u32 Z1172 32),Z2335,Z3335,(R Z4120 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4143 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 (R u27 Z1330 27) 28),Z2372,Z3491⟩,⟨(R Z391 u41 41),Z1707,(R (R Z2589 u113 113) u122 122),Z3829⟩,⟨(R u71 Z714 71),(R u6 Z1912 6),Z2796,Z3962⟩,⟨Z1037,(R u105 Z2145 105),Z3204,(R Z4041 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4165 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1478 u125 125),Z2409,Z3651⟩,⟨Z487,(R u51 Z1752 51),Z2693,Z3877⟩,⟨(R Z789 u96 96),Z1952,(R u51 Z2823 51),(R Z3980 u12 12)⟩,⟨(R u70 Z1086 70),Z2259,(R (R Z3259 u123 123) u125 125),(R Z4061 u26 26)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1531 u96 96),Z2464,Z3718⟩,⟨Z599,Z1828,(R (R Z2751 u113 113) u125 125),Z3917⟩,⟨Z876,(R u71 Z2003 71),(R (R Z2881 u52 52) u64 64),Z4001⟩,⟨(R u7 Z1127 7),(R (R Z2299 u41 41) u61 61),(R Z3315 u96 96),Z4106⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1589 32),(R u57 Z2497 57),Z3780⟩,⟨(R u6 Z653 6),Z1860,Z2771,Z3937⟩,⟨(R (R Z949 u91 91) u115 115),Z2061,Z2910,(R Z4022 u12 12)⟩,⟨Z1202,Z2346,Z3372,(R Z4124 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4148,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R u27 Z1348 27) u59 59),Z2380,Z3519⟩,⟨(R u105 (R u65 Z412 65) 105),Z1725,(R (R (R u51 Z2616 51) u52 52) u59 59),Z3837⟩,⟨(R u71 Z723 71),(R u6 Z1923 6),Z2804,Z3966⟩,⟨Z1045,Z2170,(R (R Z3209 u122 122) u125 125),(R Z4046 u20 20)⟩⟩,⟨⟨Z188,(R u32 Z1485 32),Z2414,Z3661⟩,⟨Z507,Z1768,(R Z2698 u115 115),Z3882⟩,⟨(R u1 Z800 1),(R u7 Z1967 7),Z2836,Z3987⟩,⟨(R u70 Z1095 70),Z2264,Z3291,Z4080⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1538 32),Z2473,Z3733⟩,⟨Z610,Z1839,Z2755,Z3922⟩,⟨Z884,Z2023,Z2886,Z4008⟩,⟨(R u71 Z1146 71),(R u105 Z2307 105),Z3319,Z4111⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u1 Z1647 1),(R u57 Z2506 57),Z3787⟩,⟨(R u70 Z668 70),(R Z1875 u5 5),Z2782,(R Z3945 u20 20)⟩,⟨(R Z998 u92 92),(R u121 (R u105 Z2100 105) 121),Z3095,(R Z4027 u12 12)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2356,Z3378,(R Z4129 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4152,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1450 u61 61),Z2394,Z3591⟩,⟨Z450,Z1741,Z2685,Z3854⟩,⟨(R u71 Z730 71),(R u70 Z1940 70),Z2808,Z3972⟩,⟨(R Z1054 u69 69),(R (R Z2195 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4052 u26 26)⟩⟩,⟨⟨(R u6 Z256 6),Z1512,Z2424,Z3691⟩,⟨Z568,(R Z1796 u115 115),(R Z2722 u61 61),(R Z3904 u12 12)⟩,⟨(R u65 Z821 65),(R u7 Z1978 7),Z2847,Z3993⟩,⟨(R u70 Z1103 70),Z2268,Z3296,Z4086⟩⟩,⟨⟨(R u7 Z287 7),Z1549,Z2483,Z3749⟩,⟨Z622,Z1844,Z2761,Z3926⟩,⟨Z894,Z2042,Z2891,Z4012⟩,⟨(R u71 Z1155 71),(R u105 Z2320 105),Z3327,(R Z4115 u48 48)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u105 (R u65 Z1681 65) 105),(R (R Z2563 u52 52) u58 58),Z3803⟩,⟨(R u70 Z677 70),Z1884,Z2786,Z3951⟩,⟨(R Z1003 u92 92),(R u121 (R u105 Z2107 105) 121),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4031 u12 12)⟩,⟨(R u57 Z1235 57),Z2361,Z3385,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4139,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1320 u89 89) u122 122),Z2368,Z3441⟩,⟨(R u1 Z376 1),Z1701,Z2583,Z3826⟩,⟨(R u7 Z703 7),(R Z1900 u69 69),Z2792,Z3959⟩,⟨(R Z1027 u5 5),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4038 u20 20)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4162 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1468,Z2401,Z3620⟩,⟨Z466,Z1748,Z2690,Z3874⟩,⟨Z772,(R u70 Z1949 70),Z2815,Z3977⟩,⟨(R u6 Z1071 6),Z2256,Z3247,(R Z4058 u26 26)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1525,Z2433,Z3712⟩,⟨Z584,(R Z1822 u52 52),Z2742,Z3912⟩,⟨(R (R Z866 u20 20) u26 26),(R u71 Z1999 71),(R Z2858 u115 115),Z3998⟩,⟨(R u7 Z1118 7),Z2276,Z3307,Z4103⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1582 u91 91) u96 96),(R u57 (R u51 Z2490 51) 57),Z3775⟩,⟨(R u6 Z638 6),Z1850,Z2767,(R Z3934 u60 60)⟩,⟨(R u51 (R u27 Z916 27) 51),Z2054,Z2907,(R Z4018 u12 12)⟩,⟨(R u32 Z1178 32),Z2336,Z3337,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4144 u48 48) u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z1333 27),Z2374,Z3495⟩,⟨(R u65 Z396 65),Z1710,(R (R Z2591 u113 113) u122 122),Z3830⟩,⟨(R u71 Z717 71),(R u6 Z1914 6),Z2797,(R Z3963 u48 48)⟩,⟨Z1039,(R u105 Z2147 105),(R (R Z3205 u122 122) u125 125),(R Z4043 u20 20)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4166 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1479 u89 89) u125 125),Z2410,Z3653⟩,⟨(R u27 Z490 27),(R u51 Z1754 51),(R Z2694 u115 115),Z3879⟩,⟨(R Z791 u96 96),Z1958,(R u51 Z2824 51),(R Z3981 u20 20)⟩,⟨(R u70 Z1089 70),Z2260,(R (R Z3260 u123 123) u125 125),(R Z4062 u26 26)⟩⟩,⟨⟨(R u70 Z276 70),(R Z1533 u96 96),Z2468,Z3719⟩,⟨(R Z601 u5 5),Z1831,(R (R Z2752 u113 113) u125 125),Z3918⟩,⟨Z878,(R u71 Z2004 71),(R Z2883 u64 64),Z4002⟩,⟨(R u71 Z1139 71),(R (R Z2301 u41 41) u61 61),(R Z3316 u96 96),Z4108⟩⟩,⟨⟨(R u71 Z312 71),(R (R u32 Z1611 32) u64 64),(R u57 (R u51 Z2499 51) 57),Z3782⟩,⟨(R u70 Z661 70),Z1864,Z2776,Z3938⟩,⟨(R (R Z950 u91 91) u115 115),(R u121 (R u105 Z2093 105) 121),Z2911,(R Z4023 u12 12)⟩,⟨(R Z1210 u96 96),Z2348,Z3373,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4149,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1428,Z2381,Z3521⟩,⟨Z421,Z1731,(R (R (R u51 Z2618 51) u52 52) u59 59),Z3839⟩,⟨(R u71 Z726 71),(R u6 Z1924 6),Z2805,Z3969⟩,⟨Z1048,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3211,(R Z4047 u20 20)⟩⟩,⟨⟨Z189,Z1490,Z2416,Z3665⟩,⟨(R Z524 u91 91),Z1774,Z2706,Z3883⟩,⟨(R u1 Z804 1),(R u7 Z1971 7),Z2840,Z3988⟩,⟨(R u70 Z1097 70),Z2265,Z3292,(R Z4082 u48 48)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 (R u27 Z1541 27) 32),Z2474,Z3735⟩,⟨Z612,Z1840,Z2757,(R Z3923 u48 48)⟩,⟨Z886,(R Z2033 u48 48),Z2887,(R Z4009 u60 60)⟩,⟨(R u71 Z1150 71),(R u105 Z2309 105),Z3320,Z4112⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u1 Z1653 1),Z2541,Z3789⟩,⟨(R u70 Z670 70),Z1880,Z2783,(R Z3946 u20 20)⟩,⟨(R Z999 u92 92),(R u121 (R u105 Z2102 105) 121),(R (R Z3099 u122 122) u123 123),(R Z4028 u12 12)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2357,Z3380,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4158,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1451 u61 61),Z2395,Z3593⟩,⟨Z457,Z1743,Z2686,Z3861⟩,⟨(R u71 Z732 71),(R u70 Z1941 70),(R u51 Z2811 51),(R Z3973 u60 60)⟩,⟨Z1057,(R (R Z2196 u41 41) u59 59),(R (R Z3235 u61 61) u64 64),(R Z4053 u26 26)⟩⟩,⟨⟨(R u6 Z257 6),Z1513,Z2425,Z3696⟩,⟨(R Z577 u92 92),(R Z1798 u115 115),(R Z2726 u61 61),(R Z3906 u20 20)⟩,⟨(R u65 Z824 65),(R u71 Z1988 71),(R Z2853 u115 115),Z3994⟩,⟨Z1105,Z2269,Z3298,(R Z4087 u60 60)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u27 Z1552 27),Z2484,Z3752⟩,⟨Z625,Z1846,Z2762,Z3930⟩,⟨Z897,Z2043,Z2896,Z4013⟩,⟨(R u71 Z1156 71),(R Z2326 u125 125),Z3328,Z4116⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u105 (R u65 Z1684 65) 105),(R (R Z2565 u52 52) u58 58),Z3805⟩,⟨(R u70 Z679 70),Z1886,Z2787,Z3955⟩,⟨Z1004,(R u121 (R u105 Z2109 105) 121),(R (R Z3103 u92 92) u123 123),(R (R Z4032 u20 20) u26 26)⟩,⟨Z1312,Z2363,Z3390,Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
