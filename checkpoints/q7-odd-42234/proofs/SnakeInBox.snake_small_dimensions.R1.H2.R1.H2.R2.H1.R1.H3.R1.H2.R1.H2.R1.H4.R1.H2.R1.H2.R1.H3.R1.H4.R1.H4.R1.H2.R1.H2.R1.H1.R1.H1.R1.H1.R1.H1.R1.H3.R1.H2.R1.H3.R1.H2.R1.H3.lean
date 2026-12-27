import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 128104984289445) (lf 56630687883331) (lf 128108608659657)) (node (node (lf 1302673) (lf 1916935) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 119309428007061) (lf 12482723892) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 14564384921) (lf 141303956054201)) (node (node (lf 12953329823) (lf 136354877866086) (lf 12953329823) (lf 12953329823)) (lf 17114325151) (lf 140202699579551) (lf 3162371))) (node (node (node (lf 303109) (lf 1089588) (lf 303109) (lf 303109)) (lf 129204227498147) (lf 8486466154191170060422) (lf 132506789159081)) (node (node (lf 1319057) (lf 12482723857) (lf 1319057) (lf 1319057)) (lf 1532083) (lf 16040730831) (lf 140203907735783)) (node (node (lf 120409073901723) (lf 125356808634426) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 121510733373595) (lf 8389501021)) (node (lf 1351717) (lf 141300197744817) (lf 1153043565163249824) (lf 3162383))) (node (node (node (lf 40134926082057) (lf 1917061) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 119311039013061) (lf 1071986469458690250)) (node (node (lf 29138736029715) (lf 16107044881) (lf 29138736029715) (lf 29138736029715)) (lf 12819259543) (lf 16174948557) (lf 9372026984762097385646)) (node (node (lf 14832378013) (lf 139650862661696) (lf 14832378013) (lf 14832378013)) (lf 139101174472891) (lf 12839492372788972978204) (lf 69826438225983)) (node (lf 1026915284316102788) (lf 13624713411) (lf 7248584772) (lf 3211553))) (node (node (node (lf 1286289) (lf 425991) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 129207314800843) (lf 132507057873125)) (node (node (lf 10671562903) (lf 136349643374616) (lf 10671562903) (lf 10671562903)) (lf 66524816023577) (lf 6308945990) (lf 132507057856721)) (node (node (lf 12819112095) (lf 139652339056726) (lf 12819112095) (lf 12819112095)) (lf 11732696719070832476190) (lf 12913288357382577569822) (lf 17249067257)) (node (lf 15503581351) (lf 6778626117) (lf 61029808136231) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 113812943986883) (lf 132506789404841)) (node (node (lf 1433735) (lf 16643981319) (lf 1433735) (lf 1433735)) (lf 132503030849709) (lf 15906611405) (lf 69826572574823)) (node (node (lf 7969822190145161576596) (lf 14630469684) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399583387) (lf 16711885001) (lf 140754200232120)) (node (node (lf 7084274890716363292816) (lf 16644915320) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356260897) (lf 14967054497) (lf 3227907))) (node (node (node (lf 1351813) (lf 12885991488) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 44535120453701) (lf 8855486620552901755048)) (node (node (lf 1543675923) (lf 13422362641) (lf 1543675923) (lf 1543675923)) (lf 12550824083) (lf 14966972615) (lf 140203907735727)) (node (node (lf 1286173) (lf 136351925076026) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 120410684874907) (lf 68726725247036)) (node (lf 29140078370853) (lf 141300197728441) (lf 15504023779) (lf 3293455))) (node (node (node (lf 110512261243017) (lf 16644087928) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 8560262142083443769540) (lf 1071985919098699946)) (node (node (lf 3557007381) (lf 16912449553) (lf 3557007381) (lf 3557007381)) (lf 101167016493206) (lf 14430134467) (lf 62129856946225)) (node (node (lf 8117414157133615939732) (lf 126457259802696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472861) (lf 139103053766861) (lf 141304358756543)) (node (lf 56628003266595) (lf 15235342531) (lf 130307766132963) (lf 3211559))) (node (node (node (lf 1417349) (lf 12885426183) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 1679437) (lf 139104127639781)) (node (node (lf 14429642899) (lf 102265856147496) (lf 14429642899) (lf 14429642899)) (lf 16711688377) (lf 119311441748119) (lf 9445818464107210014896)) (node (node (lf 14966579355) (lf 131956025983066) (lf 14966579355) (lf 14966579355)) (lf 140200686117051) (lf 14967070879) (lf 17249067201)) (node (lf 26940786663433) (lf 125907840344261) (lf 60480052314150) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 1089543) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 127007486189767) (lf 136905372803301)) (node (node (lf 1695919) (lf 17046683655) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 6376005711) (lf 69826572574767)) (node (node (lf 1269787) (lf 16107044916) (lf 1269787) (lf 1269787)) (lf 855787295844221098) (lf 1117012018962432152) (lf 1040509)) (node (node (lf 23092294615075) (lf 138554572243056) (lf 23092294615075) (lf 23092294615075)) (lf 292768064666468384) (lf 14832836817) (lf 3211529))) (node (node (node (lf 188423) (lf 14362386518) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 43985364631560) (lf 131407546245347)) (node (node (lf 10403094675) (lf 14630469649) (lf 10403094675) (lf 10403094675)) (lf 32989107363860) (lf 1712209) (lf 140203773485263)) (node (node (lf 6241361941) (lf 117660629778496) (lf 6241361941) (lf 6241361941)) (lf 68723839311917) (lf 990912328639266970) (lf 140754468700348)) (node (lf 88253503491431971867082756) (lf 9445602264933595545776) (lf 15772475619) (lf 3211543))) (node (node (node (lf 237585) (lf 17046741118) (lf 237585) (lf 237585)) (lf 12684992677) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 85772108734596) (lf 92369177608216) (lf 85772108734596) (lf 85772108734596)) (lf 35737953542185) (lf 981902380672499858) (lf 508967238280806448)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 1135011022429847708) (lf 1135028616763637916) (lf 140754602934462)) (node (lf 11342766243) (lf 1613893) (lf 128108474179749) (lf 3309867))) (node (node (node (lf 1679533) (lf 14362001415) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 7315529805) (lf 139104127639725)) (node (node (lf 13745439023113) (lf 119858042454056) (lf 13745439023113) (lf 13745439023113)) (lf 106115288604825) (lf 122609976533143) (lf 9445818463007429755056)) (node (node (lf 8191210140627843104918) (lf 126459138850916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117039) (lf 17114587343) (lf 17249050865)) (node (lf 252227970163589128) (lf 1026932878448541828) (lf 131407143297191) (lf 3342685)))) (node (node (node (node (lf 873787397950718084) (lf 1187973) (lf 873787397950718084) (lf 873787397950718084)) (lf 1342104577880981547) (lf 127008023044291) (lf 136904835899561)) (node (node (lf 270353) (lf 11274616849) (lf 270353) (lf 270353)) (lf 8855234388183685070992) (lf 7449862223) (lf 132507192090855)) (node (node (lf 120407194837147) (lf 105565599039546) (lf 120407194837147) (lf 120407194837147)) (lf 855786745484361882) (lf 122610379350219) (lf 1040443)) (node (node (lf 12013854883) (lf 139654889193596) (lf 12013854883) (lf 12013854883)) (lf 106115691421873) (lf 17248755921) (lf 3244301))) (node (node (node (lf 1237127) (lf 15301910628) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 128106595147973) (lf 131407411962059)) (node (node (lf 14161207443) (lf 15435874321) (lf 14161207443) (lf 14161207443)) (lf 12819308723) (lf 14027448521) (lf 9372026984762366017742)) (node (node (lf 12684861595) (lf 15705047104) (lf 12684861595) (lf 12684861595)) (lf 95509714830349899919622172) (lf 8389369947) (lf 2089087)) (node (lf 125905692598437) (lf 9445602263833815416992) (lf 15772442787) (lf 3195163))) (node (node (node (lf 368669) (lf 10200743943) (lf 368669) (lf 368669)) (lf 1433647) (lf 120410282221763) (lf 68726792429613)) (node (node (lf 47830836371475) (lf 119856968712216) (lf 47830836371475) (lf 47830836371475)) (lf 66524279119913) (lf 557076) (lf 141303419363561)) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (lf 35738356244511) (lf 52232909938719) (lf 141304359002353)) (node (lf 15503532199) (lf 6778560579) (lf 1044961022799544484) (lf 3309887))) (node (node (node (lf 647185) (lf 15301640199) (lf 647185) (lf 647185)) (lf 16040583343) (lf 13758980293) (lf 139104396091597)) (node (node (lf 252219172996694024) (lf 131952670539816) (lf 252219172996694024) (lf 252219172996694024)) (lf 1116998273120665752) (lf 999917878962077846) (lf 15168323762)) (node (node (lf 10625473221738958618640) (lf 138553766936676) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17114325179) (lf 122610245099679) (lf 141303956250817)) (node (lf 128104984289447) (lf 56629748359235) (lf 1071984270166769830) (lf 3178861))))) (node (node (node (node (node (lf 548899) (lf 3342703) (lf 548899) (lf 548899)) (lf 128105521160357) (lf 56630687948871) (lf 128108608659625)) (node (node (lf 1433745) (lf 1917063) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 119309428072601) (lf 12885426228) (lf 119309428072601) (lf 119309428072601)) (lf 105016045559963) (lf 136903762043081) (lf 136904835801273)) (node (node (lf 10805813401) (lf 138553901154406) (lf 10805813401) (lf 10805813401)) (lf 9371810785588751483038) (lf 14967087321) (lf 3187075))) (node (node (node (lf 565253) (lf 12482723845) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 8486466157489772093574) (lf 136904835670185)) (node (node (lf 1450129) (lf 12483436602) (lf 1450129) (lf 1450129)) (lf 1466531) (lf 13893198023) (lf 132507192058063)) (node (node (lf 120409073868947) (lf 126456320278586) (lf 120409073868947) (lf 120409073868947)) (lf 68723839311931) (lf 122610245066955) (lf 8389500989)) (node (lf 29139809902627) (lf 141300197744801) (lf 1153043565163184288) (lf 3211535))) (node (node (node (lf 79790579942186610048679940) (lf 16107044869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686315) (lf 128107132035269) (lf 1071986469458690218)) (node (node (lf 3556941843) (lf 16107315312) (lf 3556941843) (lf 3556941843)) (lf 12819161239) (lf 16174948553) (lf 9372022478413690945710)) (node (node (lf 12684861589) (lf 117661166649416) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 14832853197) (lf 69826371108926)) (node (lf 1368103) (lf 15235326147) (lf 7248584740) (lf 3277089))) (node (node (node (lf 1417361) (lf 1105972) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 129207314768067) (lf 139104396091627)) (node (node (lf 118208171548823) (lf 138548666662936) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 6308945942) (lf 132507057856689)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (lf 12953575611) (lf 14967070935) (lf 141304358969537)) (node (lf 8486285992611741450374) (lf 97926681079912863791333380) (lf 7382818886) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 118210990497987) (lf 136904835915977)) (node (node (lf 1695879) (lf 16644104312) (lf 1695879) (lf 1695879)) (lf 106114751783081) (lf 8707854109071898132676) (lf 62129856897103)) (node (node (lf 7969822186296669536392) (lf 15301640244) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015911276699) (lf 14564270233) (lf 136904768684216)) (node (node (lf 1335331) (lf 16913350780) (lf 1335331) (lf 1335331)) (lf 35738356162593) (lf 17248805073) (lf 3326211))) (node (node (node (lf 1613957) (lf 13422362629) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 44535120437257) (lf 9150634525732254580904)) (node (node (lf 1812111379) (lf 13422960712) (lf 1812111379) (lf 1812111379)) (lf 31339638464533) (lf 16040714439) (lf 140203773485287)) (node (node (lf 2214830101) (lf 138550948364346) (lf 2214830101) (lf 2214830101)) (lf 35738221977645) (lf 999920078253867210) (lf 141304224653501)) (node (lf 55528357437477) (lf 141300197728417) (lf 15772459235) (lf 3326223))) (node (node (node (lf 6198790635083801870468) (lf 16912449541) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 83417800140907063963435012) (lf 16912621692) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 104465954029718) (lf 14430134419) (lf 62129856716849)) (node (node (lf 1302559) (lf 15705112648) (lf 1302559) (lf 1302559)) (lf 864795044787617948) (lf 139103053766813) (lf 140203773386943)) (node (lf 10846892702916925472774) (lf 14161633475) (lf 128108474425541) (lf 3227943))) (node (node (node (lf 1679493) (lf 12886007872) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 5436448843) (lf 130307900350669)) (node (node (lf 14429708439) (lf 105564391079976) (lf 14429708439) (lf 14429708439)) (lf 12416524441) (lf 122609976631495) (lf 8892402629997261095088)) (node (node (lf 12819095703) (lf 136354072559706) (lf 12819095703) (lf 12819095703)) (lf 12953575599) (lf 14967038159) (lf 141304224751857)) (node (lf 252227970163589156) (lf 918844288368394372) (lf 128108608643271) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 1106053) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 127008023060679) (lf 132506789388489)) (node (node (lf 927837191354318982) (lf 17046757502) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607917) (lf 7449747535) (lf 69826438291535)) (node (node (lf 10404224882845128286226) (lf 16643981364) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221082) (lf 1794139) (lf 1024091)) (node (node (lf 11208532131) (lf 139654083887216) (lf 11208532131) (lf 11208532131)) (lf 292768064398032928) (lf 17248788697) (lf 3227913))) (node (node (node (lf 319495) (lf 14630469637) (lf 319495) (lf 319495)) (lf 1417261) (lf 43985364615176) (lf 131407546245323)) (node (node (lf 14161191059) (lf 14630920282) (lf 14161191059) (lf 14161191059)) (lf 30789882642452) (lf 62127843434569) (lf 140203773485231)) (node (node (lf 6241624093) (lf 119859653066816) (lf 6241624093) (lf 6241624093)) (lf 68723839311901) (lf 999919527894007962) (lf 1153060608667254972)) (node (lf 88255274378863047984037892) (lf 9445602264933595545760) (lf 15504007363) (lf 3227927))) (node (node (node (lf 368657) (lf 1187847) (lf 368657) (lf 368657)) (lf 15906218149) (lf 8560262142083443753096) (lf 68727060930637)) (node (node (lf 1237015) (lf 10200973336) (lf 1237015) (lf 1237015)) (lf 35737953542169) (lf 6241689621) (lf 62129789599792)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 1135012671898615964) (lf 1826911) (lf 1153061708313116862)) (node (lf 127004935774371) (lf 4899512387) (lf 130307497435301) (lf 3277117))) (node (node (node (lf 918828892453732484) (lf 14362402902) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 6241755205) (lf 139104396091621)) (node (node (lf 18143619768329) (lf 125355600674856) (lf 18143619768329) (lf 18143619768329)) (lf 136902151184553) (lf 999917878962176198) (lf 1859795)) (node (node (lf 1318945) (lf 15705342052) (lf 1318945) (lf 1318945)) (lf 140200686117023) (lf 17114587295) (lf 141304224686273)) (node (lf 252227970163572744) (lf 1026932878649892996) (lf 1071984270166999238) (lf 3162463)))) (node (node (node (node (lf 1089541) (lf 10201636888) (lf 1089541) (lf 1089541)) (lf 102816082665643) (lf 127008023109831) (lf 128108474212521)) (node (node (lf 401425) (lf 11275477032) (lf 401425) (lf 401425)) (lf 8855301943827497320592) (lf 14027448523) (lf 140203907735787)) (node (node (lf 120409073885339) (lf 109963645616186) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 122610379350171) (lf 745531)) (node (lf 15235080355) (lf 141300197744829) (lf 14564335777) (lf 3260685))) (node (node (node (lf 1368199) (lf 15435874309) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 128107132035271) (lf 131407411962027)) (node (node (lf 12013756563) (lf 15436226662) (lf 12013756563) (lf 12013756563)) (lf 12819308711) (lf 132505178595529) (lf 9372026984762366017710)) (node (node (lf 14832345243) (lf 131954281152576) (lf 14832345243) (lf 14832345243)) (lf 95509714816837451367415836) (lf 6241869853) (lf 8523735135)) (node (lf 774711505958748292) (lf 1597507) (lf 8634112179769926238370) (lf 3244315))) (node (node (node (lf 630813) (lf 10201653272) (lf 630813) (lf 630813)) (lf 3288719399) (lf 129207314784459) (lf 13429734148748914294828)) (node (node (lf 10256524826167014998022) (lf 125354526933016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 66524279119897) (lf 6174572564) (lf 132507192074449)) (node (node (lf 6375858207) (lf 15705227350) (lf 6375858207) (lf 6375858207)) (lf 69823350956091) (lf 69825364418639) (lf 17249067261)) (node (lf 11745419427) (lf 5167980613) (lf 1062975421309026468) (lf 3350935))) (node (node (node (lf 385055) (lf 15301927012) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 14832738507) (lf 139104396091565)) (node (node (lf 252219172996677640) (lf 136350717116456) (lf 252219172996677640) (lf 252219172996677640)) (lf 1531963) (lf 999917328870719638) (lf 2039929)) (node (node (lf 10805829789) (lf 139653278580836) (lf 10805829789) (lf 10805829789)) (lf 140200551866543) (lf 140202699612367) (lf 17249018049)) (node (lf 128105521160359) (lf 47834058006599) (lf 1071983720075411622) (lf 3195245))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447385737) (lf 98530627489893313900199942) (lf 136905372803303)) (node (node (lf 1695889) (lf 16107044871) (lf 1695889) (lf 1695889)) (lf 62126769446957) (lf 14832738501) (lf 9298240007367613317292)) (node (node (lf 6789122479188201341064) (lf 13422362676) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399648939) (lf 119311441666201) (lf 140754200363224)) (node (node (lf 12953329821) (lf 139653412798566) (lf 12953329821) (lf 12953329821)) (lf 1581121) (lf 14967054545) (lf 3195139))) (node (node (node (lf 1122437) (lf 12483338298) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 8486466157489704943750) (lf 9150666052579048063176)) (node (node (lf 1712273) (lf 12885426193) (lf 1712273) (lf 1712273)) (lf 1466515) (lf 14966972619) (lf 132507192058031)) (node (node (lf 837756402579759250) (lf 15704997946) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064504365) (lf 122610245066907) (lf 8389369917)) (node (lf 55528088969251) (lf 106115557171377) (lf 1153043564894748832) (lf 3244303))) (node (node (node (lf 79791760533807327459983364) (lf 16107217008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11611234469) (lf 128107668906181) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 16643981329) (lf 29139004497941) (lf 29139004497941)) (lf 104465954128038) (lf 8855378520966094717072) (lf 1974385)) (node (node (lf 14832345237) (lf 119860189937736) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 16980353243) (lf 141304358887647)) (node (lf 56627600613411) (lf 13624729795) (lf 6778552356) (lf 3227941))) (node (node (node (lf 1679505) (lf 12482723847) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 981897982156300482) (lf 132507057873101)) (node (node (lf 14429659287) (lf 139648178307096) (lf 14429659287) (lf 14429659287)) (lf 12953526441) (lf 5839044630) (lf 141303419314385)) (node (node (lf 10671579287) (lf 126458467762266) (lf 10671579287) (lf 10671579287)) (lf 106115691405487) (lf 14967070927) (lf 17249067249)) (node (lf 1384489) (lf 125907571876035) (lf 7382818854) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3342715) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 127007083520195) (lf 136904835915945)) (node (node (lf 1433759) (lf 16912449543) (lf 1433759) (lf 1433759)) (lf 132503030849705) (lf 1695823) (lf 62129856897071)) (node (node (lf 7969822190145161576584) (lf 15435874356) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015911211163) (lf 16711884953) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 17047568510) (lf 2617548835) (lf 2617548835)) (lf 292768064666533936) (lf 14966988961) (lf 3350935))) (node (node (node (lf 1105927) (lf 13422862408) (lf 1105927) (lf 1105927)) (lf 837765199746654370) (lf 43985364631620) (lf 9150666052579047833768)) (node (node (lf 14295127719955) (lf 14362001425) (lf 14295127719955) (lf 14295127719955)) (lf 33538661720085) (lf 16040845519) (lf 131407411994831)) (node (node (lf 6241394717) (lf 139650460008506) (lf 6241394717) (lf 6241394717)) (lf 35738221977629) (lf 999920078253867162) (lf 140754468831452)) (node (lf 55528894308389) (lf 141300197695649) (lf 15369789635) (lf 3195157))) (node (node (node (lf 7379382255801213173892) (lf 16912523388) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685025453) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 83572884127876) (lf 17046683665) (lf 83572884127876) (lf 83572884127876)) (lf 104465551376534) (lf 14698569923) (lf 62129789829200)) (node (node (lf 2214846491) (lf 131954818023496) (lf 2214846491) (lf 2214846491)) (lf 1135012671898730668) (lf 16980353229) (lf 140754603065566)) (node (lf 10847144907794593103878) (lf 15235375299) (lf 130307766132933) (lf 3309863))) (node (node (node (lf 1417373) (lf 13422362631) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 5436448837) (lf 130307900350637)) (node (node (lf 7895918115861830975622) (lf 109962437656616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622825) (lf 122609976631447) (lf 9445818464107209818288)) (node (node (lf 14966579351) (lf 138553095848026) (lf 14966579351) (lf 14966579351)) (lf 12953575583) (lf 17114587351) (lf 17249050873)) (node (lf 216195324652584968) (lf 8412634141899923931268) (lf 131407277777063) (lf 3195229)))) (node (node (node (node (lf 1597587) (lf 1187845) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 118211393151171) (lf 132506789388457)) (node (node (lf 1187857) (lf 10200743953) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 6375989319) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 16912449588) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 6241869851) (lf 1024059)) (node (node (lf 11476967587) (lf 138555109113976) (lf 11476967587) (lf 11476967587)) (lf 292766964886405152) (lf 17248788689) (lf 3178765))) (node (node (node (lf 581639) (lf 14630821978) (lf 581639) (lf 581639)) (lf 3020251173) (lf 114912455614661) (lf 131407546245291)) (node (node (lf 10403111059) (lf 15301640209) (lf 10403111059) (lf 10403111059)) (lf 32988905898004) (lf 62127843418185) (lf 140203773452495)) (node (node (lf 10805813403) (lf 125357211287616) (lf 10805813403) (lf 10805813403)) (lf 68723570810925) (lf 1810525) (lf 139104060407996)) (node (lf 125905424130211) (lf 9445602264933595480224) (lf 15504007331) (lf 3277079))) (node (node (node (lf 630801) (lf 1105937) (lf 630801) (lf 630801)) (lf 15906349229) (lf 113813212455107) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 102264782405656) (lf 47830433718291) (lf 47830433718291)) (lf 66524816023605) (lf 753732) (lf 62129655382064)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 52232909938767) (lf 140203706269886)) (node (lf 11745435815) (lf 5167947843) (lf 1062977070778040516) (lf 3309885))) (node (node (node (lf 253969) (lf 14630469639) (lf 253969) (lf 253969)) (lf 12819226791) (lf 7315497029) (lf 132507057823949)) (node (node (lf 252219172996694036) (lf 126455112319016) (lf 252219172996694036) (lf 252219172996694036)) (lf 136902151184537) (lf 999917878962176150) (lf 1859763)) (node (node (lf 35736342749209) (lf 131956697071716) (lf 35736342749209) (lf 35736342749209)) (lf 12819325103) (lf 122610245099727) (lf 17249050817)) (node (lf 101716168335525) (lf 1630279) (lf 1071984270166999206) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 11275378728) (lf 73733) (lf 73733)) (lf 129204361732267) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 663569) (lf 426001) (lf 663569) (lf 663569)) (lf 8855301943827497287824) (lf 14027448519) (lf 132507192090831)) (node (node (lf 102815008776339) (lf 117660227125306) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026805) (lf 121510733439179) (lf 1702429936700833850)) (node (lf 15235113123) (lf 106115691389089) (lf 1153043565163249872) (lf 3293453))) (node (node (node (lf 1630343) (lf 15436128358) (lf 1630343) (lf 1630343)) (lf 4094009381) (lf 128107668906183) (lf 131407411765419)) (node (node (lf 7748434236364146507923) (lf 1916945) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819308695) (lf 16174948559) (lf 8855513644349823500462)) (node (node (lf 10805813397) (lf 136352327729216) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 8389369933) (lf 8523735103)) (node (lf 1026913085091496068) (lf 4765294659) (lf 1876069) (lf 3277083))) (node (node (node (lf 630829) (lf 11274616839) (lf 630829) (lf 630829)) (lf 4228259887) (lf 120410416439491) (lf 13429788193594314162220)) (node (node (lf 10268893331) (lf 126454038577176) (lf 10268893331) (lf 10268893331)) (lf 35737953443865) (lf 1761367) (lf 132507192074417)) (node (node (lf 10805829787) (lf 136353804124246) (lf 10805829787) (lf 10805829787)) (lf 69823350956079) (lf 69825364418591) (lf 141304359002305)) (node (lf 127005338427555) (lf 55530505183301) (lf 1062977070777794724) (lf 3195205))) (node (node (node (lf 647215) (lf 15435874311) (lf 647215) (lf 647215)) (lf 1450033) (lf 15906480331) (lf 139104127590605)) (node (node (lf 101715094462613) (lf 138549740404776) (lf 101715094462613) (lf 101715094462613)) (lf 279256166205571098) (lf 14564384969) (lf 141303956185305)) (node (node (lf 106113677910169) (lf 15705358438) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 140202699612319) (lf 17248952513)) (node (lf 128104447402121) (lf 56630151028807) (lf 132506789404901) (lf 3309933))))) (node (node (node (node (node (lf 1204357) (lf 3162491) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 98531217785703672605851654) (lf 132506789404873)) (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 15906480325) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 14362001460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916399648923) (lf 136903762043033) (lf 140754200363192)) (node (node (lf 12953329817) (lf 16108044400) (lf 12953329817) (lf 12953329817)) (lf 35738356260913) (lf 17248805081) (lf 3219847))) (node (node (node (lf 1220741) (lf 12885426181) (lf 1220741) (lf 1220741)) (lf 129204361715875) (lf 1646665) (lf 9150666052579048063144)) (node (node (lf 1204243) (lf 12886089792) (lf 1204243) (lf 1204243)) (lf 12550824099) (lf 16040714443) (lf 140203907735759)) (node (node (lf 981871590655615122) (lf 131953878499386) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 122610245001371) (lf 68726792364093)) (node (lf 55528894275619) (lf 106115557171361) (lf 1153042465383121056) (lf 3260687))) (node (node (node (lf 79791760605864921497911300) (lf 16643981317) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992683) (lf 128107668971721) (lf 1062978719843958954)) (node (node (lf 3556974613) (lf 16644186232) (lf 3556974613) (lf 3556974613)) (lf 104465954128022) (lf 14698602707) (lf 62129856946257)) (node (node (lf 14832607389) (lf 125357748158536) (lf 14832607389) (lf 14832607389)) (lf 139101174472877) (lf 14832853149) (lf 141304358887615)) (node (lf 56628003282983) (lf 14161600707) (lf 59380406452260) (lf 3162407))) (node (node (node (lf 1286277) (lf 12483354682) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 1053955576194228418) (lf 132507057873069)) (node (node (lf 10671546515) (lf 11274715176) (lf 10671546515) (lf 10671546515)) (lf 12953526425) (lf 51682885550102) (lf 9445818464107210014928)) (node (node (lf 12819095707) (lf 15705260122) (lf 12819095707) (lf 12819095707)) (lf 106115691405471) (lf 17114587355) (lf 141304358904001)) (node (lf 26940786663461) (lf 125907840311491) (lf 6912786470) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 1105925) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 118211393167559) (lf 128108608430249)) (node (node (lf 1695903) (lf 16912539772) (lf 1695903) (lf 1695903)) (lf 132504104607919) (lf 5436465223) (lf 69826572574799)) (node (node (lf 7969822190145161560200) (lf 1916980) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 102816351084699) (lf 136903761928345) (lf 1153058409375531192)) (node (node (lf 2885984291) (lf 136355548954736) (lf 2885984291) (lf 2885984291)) (lf 292768064666533920) (lf 17248805025) (lf 3178761))) (node (node (node (lf 73735) (lf 14362001413) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 40136872591368) (lf 9150666052578913616040)) (node (node (lf 10134659219) (lf 14362484822) (lf 10134659219) (lf 10134659219)) (lf 32989107363876) (lf 8781650092566125297862) (lf 131407411994799)) (node (node (lf 4093878293) (lf 109964048269376) (lf 4093878293) (lf 4093878293)) (lf 68723839311925) (lf 999920078253801626) (lf 140754468831420)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 15369789603) (lf 3162391))) (node (node (node (lf 7379454313395251101828) (lf 17046683653) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 85771907383428) (lf 17046839422) (lf 85771907383428) (lf 85771907383428)) (lf 1515577) (lf 14698569875) (lf 62129789829168)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 1135012671898730652) (lf 16980353181) (lf 140754603065534)) (node (lf 96218610196643) (lf 8338874188302428700867) (lf 130307766132901) (lf 3162411))) (node (node (node (lf 1679517) (lf 13422878792) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 6241787981) (lf 139104127639757)) (node (node (lf 1253401) (lf 117659019165736) (lf 1253401) (lf 1253401)) (lf 16711622809) (lf 118211661586583) (lf 9445818464106941382832)) (node (node (lf 14966841503) (lf 139652607492186) (lf 14966841503) (lf 14966841503)) (lf 17114341567) (lf 14967038111) (lf 141304224751809)) (node (lf 252224121671548936) (lf 1026930679425286276) (lf 128108608413863) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 1089553) (lf 1597603) (lf 1597603)) (lf 1342097980676988962) (lf 127007486173379) (lf 136904835899593)) (node (node (lf 139273) (lf 10201735192) (lf 139273) (lf 139273)) (lf 7084346957107568115856) (lf 7449731143) (lf 13503584176538181550126)) (node (node (lf 10404369013426501156891) (lf 17046683700) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846779546229620890) (lf 423388948615217178) (lf 1040475)) (node (node (lf 11476983971) (lf 139654620758136) (lf 11476983971) (lf 11476983971)) (lf 106115691421881) (lf 17248788641) (lf 3195149))) (node (node (node (lf 1122439) (lf 15301640197) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 119310502125765) (lf 130307900137643)) (node (node (lf 12013723795) (lf 15302008932) (lf 12013723795) (lf 12013723795)) (lf 270246767524872212) (lf 12396576851988690042896) (lf 140203773452463)) (node (node (lf 10537361557) (lf 126456722931776) (lf 10537361557) (lf 10537361557)) (lf 68723570810909) (lf 6241869901) (lf 1153060608667254972)) (node (lf 125905692565667) (lf 9445602264933327044768) (lf 15772442819) (lf 3162395))) (node (node (node (lf 368645) (lf 1187975) (lf 368645) (lf 368645)) (lf 8707709976289488486564) (lf 120410416455883) (lf 68726792429645)) (node (node (lf 47830836387863) (lf 105563317338136) (lf 47830836387863) (lf 47830836387863)) (lf 31339638497305) (lf 753684) (lf 132507192107241)) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (lf 35738356244527) (lf 69825364451415) (lf 141304359002361)) (node (lf 127005338443943) (lf 55530505150531) (lf 1062977070778040484) (lf 3277119))) (node (node (node (lf 385041) (lf 14630838362) (lf 385041) (lf 385041)) (lf 16040452263) (lf 7315628109) (lf 132507057823917)) (node (node (lf 252215324504653832) (lf 15704850472) (lf 252215324504653832) (lf 252215324504653832)) (lf 136901614182553) (lf 972895731106496662) (lf 1728691)) (node (node (lf 35736342732825) (lf 136354743648356) (lf 35736342732825) (lf 35736342732825)) (lf 12819325087) (lf 140202699612375) (lf 17249018097)) (node (lf 128104447402149) (lf 47833655337027) (lf 1044962122311188646) (lf 3342687)))) (node (node (node (node (lf 172037) (lf 425989) (lf 172037) (lf 172037)) (lf 102815948431523) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 1187977) (lf 1187892) (lf 1187977) (lf 1187977)) (lf 8855301943827363070096) (lf 14966989007) (lf 132507192090799)) (node (node (lf 120407194820755) (lf 119859250413626) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 121510733439131) (lf 2072701)) (node (lf 8338730055520019054755) (lf 141300197744825) (lf 999920078052524192) (lf 3326221))) (node (node (node (lf 1122313) (lf 1916933) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 128106595147913) (lf 129207851638955)) (node (node (lf 1220629) (lf 1917073) (lf 1220629) (lf 1220629)) (lf 12416508055) (lf 14027432137) (lf 9372026984762365821102)) (node (node (lf 12684894365) (lf 138551351017536) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 8389369885) (lf 8523604031)) (node (lf 1026915284114751620) (lf 13356277955) (lf 59930162274341) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 11275395112) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 129206509461699) (lf 13429788191944442740780)) (node (node (lf 118207768879251) (lf 15704719384) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023593) (lf 52232641372183) (lf 141303419347177)) (node (node (lf 10805829783) (lf 138552827412566) (lf 10805829783) (lf 10805829783)) (lf 69823350956063) (lf 12913148743045081579550) (lf 141304358969585)) (node (lf 15503515811) (lf 6778593349) (lf 1892455) (lf 3227973))) (node (node (node (lf 9961593105864873607174) (lf 15436144742) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688745) (lf 14027432133) (lf 139104127590573)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559987) (lf 16711885015) (lf 141303956185273)) (node (node (lf 10805829785) (lf 131956831289446) (lf 10805829785) (lf 10805829785)) (lf 17114325167) (lf 140202699579599) (lf 9482770506747171700928)) (node (lf 101716705222821) (lf 56630687899719) (lf 136904835916005) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc4678af111962ae438a88a3117e2ce635589d0966f2bc45934b358ca2170a592c7570e990e5e1cb854516492cce3258b31850e1b52575c0a5013e0fd41ff8aea964b232c4da8b2511762ae405280a10a6a2cbc2d2850911560ffc59888c30bc61a1c344874d119d2cc64ea88b7014a028c30886f10cc222fa597c761165b1c444674b2b85420b32592cab9117e0e5c59288cf16531514593c71111950c3e18786f8964b1d8458942bd857a1c22591c7630e112c861438392936b26d44574b1f8c7e0c5a58ec63f06312c6e3448b1991762c5e2d888be95d319a45744b1585ca0ee257ec2a5024926d657e89b496271aac3a64b118c9a2a0a4dac39715722bc426384f501d2232c40c88570e2a22fc45189b5161f0a8437c4b0d8c962c2e343864295ff02d41894af18a8a0e5e55c80a50142018403288b3072e154457f8af0961306b41594b07820e225a582c71511452c0e05280a10b492c063b6870495ff1d6c2d24397872e22bc57ec5350a022af257dc3d109a92be633488be89a3004c00b84d095ef14d455d43979166164c55c83970aae233c3a883790e36228a57ac6030ba91e963d2807e95e70ffc272439791660e5c578c717119d2b8e16d889e9597034c08243978b262ae4050809f0a6a138427180d315e2135c26a80bf07a22b2c285810511560f7c1ff8429116e22ec2d4874d0ea21a1c57188c30da61b34325872f0baa0e5c30188a7050e226a578c8b30e26232a3dac07f0f4e20043da80da959b206442b8acc95df1aac45f4aab85c62aac44d4aed8eba2992575c44b11552ba637b8463136e0c3c2994ae78c9a1702572c3790e9d2b8e34d88be95c30c8c4514acd81d22b32543c0a301421d7454349f38b7227ca55ac3f515692b560d685c295732ae42b68ad48c7718ec18c4adf854208b256ec64b0b812b6e06382b295b306b41574ad595aa233a56bc0e505ce043256acab90ac61c5c4594ad38b5622fa568c013002a16ea567c0a5013e021442b8065103210941f8844c959b26d445f4acb957e225a564c5a90df12b1e0868896958b06b42e24ac3850e07c2560c55309c52ae645785530a6a160c55c80d309c52ae6050809f1576225c55c8106957f031c44f4abd912e2aee544889e957302fc26b4ab7850e1b3a55ac6870bc52ace1768a809563133c0924aaf85da0b22556c31b0e692aae051809f059e2a02554c1df0bf52a9e0ef85f6954b15143984aa38eb21cb2550c3ff0bcd2a7e0f3838c953b1dc43964a9b8c961cd254cc50307be22aa062c177018a03d23c2c80b0f091e5e3cb807e952f08f411b8394952b031c26c4a93841a1a1c548c1c30bc92a3e16a8a8d863a0aba3cac1d905991e0e3ca805e8f031e0c3c04a8b87fe1382544c0c709ad2a1e1b783b6950b031c1584a8387be17021a7c3c108f20fc21a6c34f00da0d32540c1d9042128461a48a1094ff1a940ee85f494fb0b941624a7994f229ee2a6867d0e5929e650d8a778e5a1cbc2a78a1094eb1224039854f0d0529ce24283ea94e312141f84a6d94d219f433f8a6c94df16a42ec467b94d219ec33c8a6d938601cc535c3490e6129a6396872f068e270a533c2d7008203ea4e1c54b138529961b7875094c70bc40c3810c94c310442f94a27828212245134a5f83a20b2252ec56b081e13e252dc25100e52966177870894af16c42f94a5583860b224fbc2ef13ed294e34d89ee94a31e9c40087d6949f070c2f44a4d8962168a3d1c7a30fd9292e1ff85e28fe716ac37c47338a8a1cca3d5c8090fe51e3603f878d0f55292637a8642948f048c2994a29898e28a2522ca41106d290e09183188ceb19d40394a41804600842e24a3f8cf2289a51ec3ff14771a242f14a398d12179250ec363143928de0ec85f493af0a844eb4a35850e07ca519c57f14631ad43a64a2f882617ca516c275012528ae1fa85e29453158c27a4a278cf601ca512c61d0e09288e20984f88f6f20243db47b990161ee2510c64d0b85287e14a83b6943b0a8416349cf8682273a50dc67f00e52866350874e942f008c00f84d8942b118c2994a138a9e01ca508c34700e5283e2bb84fa87fb0ff42f147cb900a1f2a506c2e90e0d282e010801f056528261748708940f17fc3824a058cd21cba501c40309c212642f14a01882617da3f2c8050fc927fe2aa840309c127f619482ae93f70f7c2e249f98ec227de286870893cb11ec4f249f58bb2175c243867700e527c625589f093e708ac32449f184f2024a4f7c75f0e9927b623e824900e527ae0e1819e93d3089418c49e788fa14c24f2c47d0e59278e37b83070a59278635387590e99277e0d085da93bb0c4c0b7852c93b7048c29649d986ce0c4a4ebc379062527561ef84d493a7122432049d186f21d524e7c2a1062527362d886f893971a6c3a749c98186135a4e3c5e5138b070c16649b1800a06bc4d849c38a9201ca4e0c345135d26fe321864904aa11f403949bd86f20c424ddc2a106211e8e40587c08f2f1e8c3c3c05f0f0e1e5a4dcc78301861e063c08004936f16dc2318646936b16dc2dc8018936700144d8c05f0f0220243ca49af8ce219bc03949ad88c215ec29549ab8dea266a4d4c41309e5117622e83ce934f001403f878510161e8a4d2c7a300fd268e1e183c10c812686175810c933f074c2fb499d81ca13da4cdc1d90bed) (q (ReplayFast.packedGroup 6 0x306e0ef841b180930661ef84d8982f025c04d81f284bf097c13181ea87ab0f5426a4c158a0629da609c689126d304657c88b6981f176c606c5ab108129ae2a58a6a981720e43348840981316e41108642864f0c9c603c0c905613016008800d00752fbe2ec85d503262fba5ffc5a90cc22ffa601c5ab0cda176a600c5a917ff17f42eb45c7835a171a5afc7310e5a2d7c29648b397a615242a588b297fb129459e4bcf8a6e2f3a5fdc6990be50c9616c832497af141c5eb4a598a0e29625fcc65d00be1ffa5fbc8b910fa1e5a5fac0e509e92fce0e381c5134d2fc62ec85d517df094c0dd4bed8ce61b9a5f5c28707192fa607282c6864b0c945f3c1a9055d07360f981f1031a07325f2c2870da52f8e158831b0e6d2f8614382d107192f7e17a870e97bb12ac20e4bdb8b5217525ecc70905d20bbc46b4a778c161c12459c9af14ed1f864598011001a003c3fd400587c600143f04bd785ea1c225eac7190e3625ba5e9c72d0e620d244d74bd18f661e925e7c3e109a92f365e682df05aa239a5e6c8eb05b2240a43dc31d10f52f2e38c8717123d087610e8644979315fc2c08010978f08ac33b4bc582d2049a5e1c27304ee067a5e0c1dd0bf52efe5c78640977b0244252864910de08b25ddc71512492ee625484a5079d2ede01e803909ed2ed6254842497671c4c4b34bb182d204924fec9fd130d2d560148b54975f1b6436f864096f31c54388892c94f305b4076404f813e013a4fec64d12e5273e3898715123d224e01c803b0595223e0378124911700f401d85fa910f190443786849107176c433c19510cd21fe0d689fc90f70b4456c487788c60f3a439c6170e1521be32082490c91219e12281ba90c71dd453c4019908a006242fc83110cd216e4148862909b213442f48579092216a42ac85110ad20d64208854901f20b4407480d90422032405c81b1015202641e8808900f20e44034805903a2012400c82510011fee41a87fa90330d8c4e740939032024a3fac8190fe91fb640b87ec806f009401b402d902200b23edc01b0fb521ae0148b789027099c5d7404f804a013a025c02500950136012804c808b025c0224043812e010a023c097008d01160178044808700bc0214047805e011a049c813012500460088092801f003c049400d801a024a00cc8870031219e439801890c721ac00c485f911e006242dc88b0031215e449801890ab220c00c480f90de0062406c8630031202e42d8018901321fc00c480790f60062402c85f0031200643380188ff721dc00c47f590ae00623f6c855003102260448018810f021c00c403d807a006201dc03b003100de01b8018805b00b400c47db901e0062045c08b003100e601c801880bf1f6c02f40058fb6001203fc7f500fd1e6e400879a8f1720043c54789900a1e223e2c8050f891ece40287b28f2720143c947cf90161fea3e3c80b0fd91eb640587ac8e3b202438e47af90121f3a3d4c8090f8d1e9e40487ae8e3b201c38e479f901a1c7203fc7a900fd1e6e3d3807e80bf1e7c02f47998f32017a3c5c79b00bd00163c580048f131e240024a278142289a33dc7730cf5031616980c496bb00f45ae4b6185462d8253fc5b514fd05e604c8178836300840d841b3804206ca06dc03101b5072e01981ca839b00cc0e64405806a1012203c035080d0f8e01183e2896f027425b4045803a0112021c01d0085011e00e80468197007c0654b79848a2de25d7c0a3175d29ce0158a7294e300ac5384425807a109220ec03d0839108601e8420884700f4211441f807a107a1f7c02b07dd013e01b804e898b029426240cd804e0332067c027019d0a660518298852f028c14b429d81460a7214fc0a3053d06260508188809700dc025404d806e01324f8c03d13e103b601c80ec87d700ac1f540d1804e034214dc0a30535070601481c083c700ec0f143f180560fc21f6c02b07d90fce01583f2837f00a40df41bd805206f20ddc02903752dee0138b7a967b11e459e434f80560d3a5d7c24305352eb61508b62975701c41a94ba988c214aa5d3c4610c8d2e9620d85fa9747168c2ce81870a212e862308640973f12b424f86ee973b11842d886ad0c812e6e0248450973311842574b978aa6167a5cac4fd09e52e4e024810e972305a41894a278e5e289c3984b8f8cca199c0394b8d8c961b3a5c5c9af0e5d2e2611183108f431e8403f4b87849208ba5c2c56d0ea12e0e11f82ae8f3b017c3fa879c97031bdc189459b8b361bc2528ca5100fd1e163c280049493292418847df900a1f7a5bfc7e90fbb202c3ee4b7d86821cba5bdc0b1026e033a5bcc195037d2dde0248104833306640cb831096eb1aac3aa4b738d0e1d525b8c22b06212dbe18d81a1055d2bfe1548afe96db131c37c4b6b8c3e1c1a5b4c6190e0d2d9e311870a96cb0fa42ea467786320c4409c89be8ceb19dc33a47e390121f8a5b1c1d905892d860ef82cc96bf14ac12a813913ca01ca553c5b5154d2d761bb89f0942715345094b5b891e13821d4c3a907360b125acc06f00e20d2a5abc16f07052d5601585d896a7198c47b4a2d807628b25a8c37916552d3e354837b0e9d2d3630f8b4b85da1c1a5a4c3df12952d1e3548b4586fe1d3a5a1c6110bb92d061c08750967f131c29643cb8a5a14bc1e584668f4320243d04b3d8782119a59dc8bb166f) (ReplayFast.packedGroup 6 0x64013802505ce2b5c0c38831020a034c16084e3076e154c68f4d33800e002c0048ce50a8a1fec150871b104933de672875b19ed34c60638d2f8a6a135a696c68f0ab61d0a695c775154934a63ad874c9a4f11b423784d49a4b34841c78d23825a04ac26b4d21826604bc26b4ce580160024003884d0e2a339268fc5a31a3b09f425886d49a33159c3a84d098d6e024a673c78702b2269266cc02b005233625bec1af06560aba15cc2b919ed2c3616a8820958308a432142b98eca1bd401580291a3a2b0415c88290016002400382cf05422034412831d10f6207454282eb10350ae65608b0d10a2339c15c874e96ab134c1594b0d8016002400387110e3220d442688010cc62df256fc1510f2d2b065608adf10a20dbc6844adf801600240038c0b10ae2b0440686f500d200940148adf05b2207414a8d030c42182415082090c2a20b440481c303aa20e41ef85e5045a1704586883495bf0024003800b15821bd4034802500522d5468c8615052a18843048839041220b440481c307be17942e088350d0e192c321826f15bd346600480070016203437a802b0052201468c831b055e06b468ec8390bb6346e33088409a330024003800b101a2b045aa88051a320ee40b98d1b1016031c53382b3101e06b430988389a372b040048007001620345aa88051a32061c1dc4d198016002400386f5005600a437185db107206b4157831b0e5e3446388884c96ab0024003800b101a2b0437a8027004a2d5441c8d03100a06b415782b30636031c40d818707660b040824d03804a00a46884ac180160024003880d10522b0418d832f1a06213268bc413107934562b889e099eb15cc0494ac18012001c005880d1052302c42b82d515822a144054ac18012001c005880d105233d44288c0b10ae0b5468a8ac10a02217a560cd151052009c0128d17020a034c5604d1782e60e3c1aa85890ea1345601380250216034c617883115830b0456087509a2705cc0824d11852a084a687c6610bb5343627188309a171aa435380929a13339c3a74d0780d20094014820f042609a414d4d05958a2012681c72f0cc62102680c2f70e1133fe3258c9b0e5d33f614381ea99f706b45104cf9850e1a243674c2f804e00946174cef8b461bf42cf4c0b8012001c005880d19f2202c0638cef0562001c005800918162134406832919c933e617789f919ef214467ac2a119e533be41082cf000e00240058c0b109a33bc40d89f919e31c444284cef800e00240058c0b109a0b3c16982d710b620743bd8a0d16d2188c30f8839105a2c4400c4c0b80160024003876d19de1cb467887090a1a1424405882d101a2a541ef8c0a99e31db4677873100d2019c15082e9069533be29a8cef0016002400382ef19e2202a677c00b0a6a1db437a806b00521c24284882d13aa33bc41c4cf38e322092678ca89104133be2de8c0b18d933b62fa85fb19d7182c20e4ce98702024a673c69b10813396150880099c7193400c4ad995b22012670c9c9035e069c66fc0c919bb0f8466dc3d913653366325864d0bb620e20bec027004a05f4070810499af19b4335807299ab01bc0368682934f100420189a694b71cbc39685d7028e296a1c4c38901e9334e1df842499a3130c2d34ccf835a23fa666c313048e0c62665c15d0b3d058e0b181889363069c4d84bfb8b622fea664c3290561331e35a8754998b1da45c24cc38b6616d441a4cc183b20bb41074cbf81820ac265ec779186132ee30d8049089d32e62e785d1091532de0078011007132d60c3810e99670b6456c4cb18d3217d2657cc93105932b614986ec99571a246344ca9818e03da653c0c30f11329632686d48cb71e7432d4c77818631da651c2d31509328609f82550695327e21c83bf07d932760d68c9b86360aba64cc3c50946107264bc54f0e6132563bd8a089927031c60c4c878ef614245044bd397a6153c6434c91805e00cc43c81ad03dd31a604e8c68991f028405289b50b45286e33e8a1a991b305c0d688b49917061c17383b299130f6c2164b038b5619a4014802b0bb52ae658180a1014a2ae42d34ad7830e2b5a643cbd317160d1c5094c85806a00c42724c83896e017c3f549b9856626e43c14c8187c2193c2e34c7f87b614dc26a4ad78a022b5a63ec2d905a224f263dc31d17d531e60638b08935313f44d44c438546310a63bc0db09c531d60e285e498e70f0423c83ec98e31e4c3cc4c6f87ee1382623cc4702f121ce287887298db175c2ed861707d531ae16b8a8498d3026c369465b8ffa196a633c5ff0e1531961fa84e098c70bbc3854c618a0626a262fc31d17c131761fa83ce98b72ec42984c49989214aa62cc6610ba9315e2ed8c5590ce191a629c4cf18a30a9437c4c4f8bfa16a433985d6989b0a8c625c5b90df12a6e18d8a9a989305a42984c478f361f0a622c1e10bf5310e0ed82c4988319a439a4c3f886222a261ec1a3056530ee33485da9873227c0068011001e203261bcbf30bc930d6008800d046b003c4024217801e215a0c7c18f046a085a3d3c7a701b530ce05484e2986318445064c2f81ca042a616c1a313651c3630e870c9857125c2704c298b6217ea613c9110d122432612c7310e5e19fc4e14c2387be10ba610c5ab0bad307e0cb822c983b032406187830f321e043c981c5008a07ba57dc53515f5))) (q (q (ReplayFast.packedGroup 6 0x941aa82c31a260e42685c2cf004a00a4685882905be207430481d9041d342e1678d0d103a18246814cb5859e0ae40058009000e32d441e8d0b16c634ca685c6c51a1634761b783631a3934ce68688049a1f0ae416485fb01a60fd420d84e51061342e16782b900d20094014882905be2074674c1d916c62e7c1044cb5996a2c344144cb58df60b3c0058009000e2b5e565880b05b62082565c02515ae32d42858aca99cb142c65a4cd98a5630c62568640981f1ac42bd8754973f09ac14d4a6f8eaa1b643a849ef85ce039450e47d781ca1404514468186fe33a207ccd3701f113a613a81e281f30024003800b01f2212415c884d0d022144274801919b2355c30c85ff100a20243448719156e200442d82e906c62a44162468181f22124034802b00521a04422875f186218443838a6f05da33941bf8381052e024c6858b9f13dd1a063eb80f910921b1401580290d02303a617c27703c51a0666c85ff185e0ae4034806b000e172434086f91a1e0b1416682ef0dfe1d442768a789a1f002c004806b03c6024413b826f0eaa343c3244cd980d200ac03580291a7930be1768b690c3230363b18d068faf001c004800b109a0de40f4c715104903e6015800b0012001c0148c2f100a34340f4883d14de17f400c80f90fae0d5466c885106de2fac41447d7981a00ac01481e9107a16a42ed864b14de1804416800b0012001c2fe8019185e201415c87d70d0e17b416282cd01a634340058009000e1b3c143885b05ce20344058041195130360f4883d0b520ae437c47d7805600a40f4883d0b52176c53786010bfa01a4005800900d61f5c6068d37045a1a0466c864910a21d545de8d0f8a461192606c2b9001602440f085fb059a13bc20e47d78fae00ac01481e9107a16a42ed8a6f0c0217f461786fb057201a4005800900d60c641898d0f0d0208bc1a0809104de17ec606841c9a1f1f5c15c8319045233644288cf50ea91f5e0f4883d0b520ae437c8b030eaa1f5a581c067000e14945e240f9801600240038c2f100a34340f4883d005200ac53785fd0c0220b415c831b101a20d4581884d065e216c194880106c60c440348229053203e43b487d799b221421d7c2e7030e0eba07cc31b0572002c004800719160ed44058173008203ec07c82ad01a627140f741e9805600a46ad800b0012001c61788051a1a07a441484e900320a1c40b88111a1e1b3c1ca838d0d121a2c3468151106a1e6c58187d7109a1c541b04d0f83d220a40058009000e3572672c2b900121d3c3a88d0b0d5205b40f182cc953f20a40058009000e201437d81c3181a0d5454f4c0d85720b1416680e505f12a7e1bc8825063a2a7c54741e983d22114274cc0d1a1e21020f4c00b0012001c40682b919b221441b78ce51a66178c2f284b103860b1416682e7181a002c00380091016034c6178805038e0fd46868c750d8a177c37d82b9102e20440158025003600a42ed85d90df2192c31686cf089607a427480f7106203b4060814b134d34ce0058009000e30bc4028d0d101a1b34369864b1aae21343ae85e50e5e079c64d4d0d85b2208266cc00b0012001c3888d4a985f0024005800719b2216c1728d331012357c30d86fb057230bc5658d0d01ca0b1c50e836f1a3b209438c88509a1b002c00380091a66202466c885b101a359c00c8d5f1016031c6b14acb905a009c01288310a220ffc0c38acb09c930be0048007001634cc4048cd910b6359c00c82e5004e00946b2881b185e042c41880d31a3a34342724d65801600240038cd910b6359c6b280189acf0b9430a8d029acb0024005800719b2216c4068d331012031c6af8d6399ca358c3258d57109a1dd4697872c9ac70b9401280291ac62a441044ce58d0e1a24428876919c9358e15c827d03f21b3c53e86891ac30dbc4284d5f805600a460685d89a3b00ac01280290c36177410984530c96347266cc00b000e002466c8d5d901a0cbc6a54d5b8c96303a68dc2611a3535660c682ae9a37096c1c64cd98016001c0048d1b003233646a5c84d1a6f2c0c4204d33805600a469b4c3b8b5630ea66cc00b0012001c66c87110e2a1c4c29a885110021fec41a8d4b06f234cc3aa4d0f805600a46874d3385721ac43598d330125355e0058009000e355a66cc00b0012001c3948d4319b1355e3268cd999b220d42d5883899eb15c467a4be786562f9a6aac32b055e354e11b838c9aa3030c0564d4f84520c620d9c7c50365342635a8d089a9b09bc3214d4b8572019c0058009000e15c42b98567178a024c3fd871b106a2004616c22906f60c620d4c1a91859301e1968c069a93156c1fd84e08e1718343854d47865e2a126a2c0f502e616826a1c64d0e5134d62868d348e1b1de43864d4184de08ba1eec3dd08de10b269fc02b004a130c27e84529a7b177434085ab0bb1346e68d802b005218542ee4d3b818e205c00d8a8909b204cc2398d3986721f4e3c587d29a6f180c5374d3585ea32d2657c50d0a1232bc4054cb5804e009465a47e58452024a203c7e5080d34ce090852f0c7a0c6268fc04701ed34361ff882c9993031c6644cf784da0a62672c36f0e9d302e06980e51a190ae60058009000e302c42b880d19ca34cc67b873106360ae440582c185b62a1215cc0070016002467282a100d2019c6998cf70e620d2c396864b0572) (ReplayFast.packedGroup 6 0xa0e14181ab03d507e623a8cf0805303e441c802702fa002c0048007070a0b9c172880d101620140d68ad5005207e442843d581d60b32014c36f01f220e40058009000e00a4426864d108a20d43b389ca80531d7401441f982fa1c4438c82af048234ea0f4c5450e5900a607c8839035a33fc56a402787aa0ae4014885106de0b1c16280270ed21d3c3a8816d185d009e005800700120ae41ea802910a20dbc5b18809004e07a465a801883d3188468140298e2200a20c0c59903c500a61ea817d01f220e40058009000e213440681e910a20604227880b005231e44024029804a002c00480070052083c68181d90386006451c880883030f540f4818110a107a615c836f15da07a40b682c683030f543ba817d089e03e441c8009000e002c40682b909760db40c082c507660edc18d81f915b112ee00383d5004e12ec27e80ed143a33ca25dc3d50eea002c003800910162034013817d057212ec26d82c701a6031c6978d4489b71dd40048007001620341b58093097234c42ce44bb89760d8c67944bb857200ac0128007058e0b1407684f10ad6112c049858d04d20eda227c02719ca0f520f4c2b906de2bb43ae82c50e9e09dc6064027801600240038ad7089e12ec41883d5004e009426d8acb030e20f408280d31816154c0f4884d15da214467a87fb1a560d04586882483d30f54416868103d203e41b18bad19161df431746818e3e03e441c83df0012001c005880d07aa01a4033835106c62eb468244db81f220e441683df0016002400384d91016031c41044bb905a002c0048007057212ec16380e51016136c410459984ee353226dc0f9192620e225dcd1d07a9113e41683d5057200940058009000e00a4227881d041e07540ec8d030386202400c8a390bce344c42883ff0bca0b1c42f868701d6024c2bf8754889f20b407c8839001600240038caf10190f561ea882d09b620821eac8290016002400383d50976341c40282b914ae21446598831089e0fd42728a5501a620f416384110d01113e0058009000e0064143802b004a113422784b10daa2f943258687106a343434085990e9d343603480090122127c24d87550c8a0de41164cb3805600946598d0989fa113a659c2b90016002400383f5081e104c3408809058a2dde0e185e694af20a40058009000e0f5425d80191a0e201452b83f516ee28ec68b885e94af00ac012800b0012001c22684b117ca1a1c344883514ae20f25bbc00b0012001c25d801905720fd451d84e5107a034c20882c719d232ca25dcd09104a20a400480070016203418e80f9107205f415c84db101e12ec65982c7058a21ec158881d018e07545bb881a996720944148009000e002c406831d07aa2b5c42b80f9107205f4012802906aa32cc40e821304fa0e3225dc3d500160024003802b004a12ec22683f5081e10444188a55101134261ea800b0012001c4068d0910be136c69f880e99d30ddc1ba809289b70f540058009000e20a407c8839004a00a41ef8ce9103a083c0ec8213101209f44fd84d9018e0ab440d8d0d09b534260048007001600a440683d5004a34244168ce9103a083c0ec880907fe2952684c3d5057234241fa84e514aa034c41e82c70592078420883770125342601580250986113252ac2b909ca179c0698a5499eb155c27143d587aa20825bbc0e10125182639084d487ab05f40058009000e03e441c88291022006c5bb884519ea20743108609105a20241ef85c113f608fc0d384d90186031c0648d0908e211dc1ea84330f021e3c0214d09902e204400d87870f061e443c0804307f210ba67ac0f91072002c0048007035a33a44078607101217141f08cf187b203e441c81ad102e204400d82b317ce031c60e4ce981f220e4657c1ad13f52dde0be800b0012001c56b80f9107220a415c86c516ee201431381ad050e21ec0f588351002070c2d882c506ee0dd404986ad1a1d2dde362817d001600240038ad701f20ae465788090c4a2ddc65accb5058a001c0e181d50bca28e434388510eaa154c0b68c0b012615fc53c4b778016001c00486c5195e20244148069004e00940148355173e08240e182c3147221441bc8825063a2a141c7881b02e62dda657c2b900d200940148ce895af03e441c800b0012001c4068ad7109a1db4657870895af33c43b081e905720de43a782c50ea209dc67a48498eb21d4226dc2b9058e034c0728af3106105f6004800700160b3c56b8849101a0ae4699885109b6216c1b78763058e05f440582d7103a34d40b6875082fb0b3c15c80090016001c26d885b06de0b143b1817d1a6a1d3c617c0091a1230ba69ac2cf05720024005800709b6216c1b782c50ec607543a8874f181b12b404944db8012001c00582cf101a0b4440e84db181934ce004800700162b5c424880d1a6634d44024d3395ae2124167800b0012001c26d8d331a0e1c44426876f0e0d34ce1678d32981b1c1c3af8c0c9a6b0b4416b885b1a6a206a699c7770e0d344e0128029041e070c0058009000e00646838a391ac1136e07c88390016001c004861f0c4600644168b1107be27ec42685c10c96203415584db0a6a342e3b6872c9983183466047e5981e1f9265ac2b9058d2c3615c871910a22bb41b782c70aa6302a56bc6fb059e002c0048007196a21146858809161a2b5c42d4d0d804e)) (q (ReplayFast.packedGroup 6 0x28404f889701b604340ab814f05ce2c844534b079a5e2e3a555c8b7158e22ac5db80d307be2c1c44f43f7960622ec58b8ac711562c0c45d8bb701a62aac5df88b716762e3c06988530142027c04a881507be138426a84d907ea0fdc05f81311866041c44b80f1086611bc2fb81c303b2226c03581ee977f2c9c57c8bb701a6020c04080850baa0f4461c8b078142027c26c80bf018e2c1a555c0a1013e2aaa5dbcb0316762e3c2714b8b85b22c22563cb0317162efc5db42e3859e0b8c5634bbf91762cec5c788b7013e183c44d80a5010602040428c65089630e41e88ac4976f2c0c59d8b8f014a027c6328450971f02940508b9697172c0c45d80a5013e1804228845307ea0f4405280a109c2154c2cf8b298a6a1352555c2cf021a2aac44b4b0390a6029404f8095102a2ca45818a8b1156138c27083f50802100c575845107a2186c30984d91136230c61986890e86055c61b4b298102020c04285570fc202842a980a51652167a581cb03116d2d7e175889a96072ae437d8b03113d2c362288cd308a52c0e58688a7014a027c38888cb0ee2230c51d83f507fe2bac45583d108a217140d38b02961b1dd45934b038bbe16f442980a50142025457887710b3e230c31385530d1228e451d81e50e860ae4201835d00fe1f340e54ad98cd60f9c32084ab079d0d261a4882c95af0b2427482c6959708ac32348038f1a200a54fc229062209e43214a858912051c0394a7794ea153c4df89af06861cba53ac7310e5a0d144d74a6d83ae17d2534c3730ea1296e261877d0b4d196e16a832f034a27241578609180e08fc0b884750cb502e605c8a789017225c0078011001a202a381c6f7058a0b240b580ec819b02cc066420d8146027c10687030411295e1428796818b06bc0624007800e32da50dc007143529560038cd694a3001c5c54a3f800e296a513c00716bd28660038c249167001c4594a13800e29a2508c007183527d60038c0493db001c5e34089800e02224e5c007177d021e00380868073001c01c4893800e224a045c007011500ee003803a9387001c5db403d800e00f2445c007111527060038a268ceb001c33a49bf800e284a33bc0070ced26ce0038b8e9363001c53a49af800e28fa431c00714d921460038862908b001c508467b800e19ea420c007138520f600389ec9073001c4fa4073800e01ca418c007137d20b600389ae9053001c4e04825828e04ec18a482199c2135a40ec47908c9206e16a82b0902f04e409248118d0e17ea3f2c2450459139e00384e68a2b04f41da44e78d0e1a2444588088127001c04942b98aba0d7c3a141ab8eb61cb20d2c32f0e5105c61f083d9136103e6272849509c502b60e3825f0bc9024e3ba8bd280d706ac0d289b280d30b941b18bac80cf0b6c542872505b6031c01384d907b20f8454282b31a4206bc3c587990fde1e242a080d50a2a02b2013c1a7056500961b7801b85ca0b2a005c50914ed002630f870e800f21040348851000e002c00480f91072009c012881b101a0bac40281ad05ce20a41778857151e200400d883d0b62019c15d8ce90d5a17ec2fa8411094620443174067800e002c00480f91072009c012881b101a0bac40281ad05ce20a41778857151e200400d883d09ce019c035864b173a05f40b8809282fb16c43578ac082e3009440d800b000e002401382e710520bbc42b80f910720bac402880d035a2a3c40080e1024205fc0b8406b81f22b5441c4067800e002c00480f91072009c012881b101a0bac40281ad05ce20a4177885702fa2a3c400801b107a16c403488510572019c03587e50626049c04780e108ca0b340e181eb050e211434c88118c82198c68847e5800e002c0048027004a206c0be80f910720bac4028c9d1019139e0058009000e009c012881b05de215c07c8839101a0bac40281ad05ce20a40be8a8f1002006c41e8c9b0b620ae41898b030df101a6003800b001203e441c8027004a206c40682eb100a06b4173882905de215c5478801003620f415c806900ce0de427388450d4228643aa875906a626f44eb8bc502d221041bc87e489cf001c005800901f220e40138025103620341758805035a0b9c41482ef10ae05f4547880106f2006c41e82b9050e07ac41a81c3153e16c435585fb059a20c43aa83f501a60cd62a984e6804b009441041f98eb21d3a062c335055d00ae0b280ec804b03e441c802702fa002c0048007018e009442d82e516122012012c0c701f220e40be8681018e03e441c817d16120092014c76d0a121c12012c01b107a05f440e80c701f220e401580250016002400382b3180e069c26c83e107be0f6440788250c1e217c2098d088037001c0058009004e07e4406802910520bac40580f9107205f40638681150a0c744008c071a8e031442f84d709b2001c004800b109a03e441c881700360f843c587ef0a821c5c428856d06f209763ad8750818b03e441c817d005220a400480070016009c0fc880d05d6202c063868103ca205c408801b140613641f083df07b20acc0d38825065a34940628177197e0e5406b878504ba2692412c8171022006c3c187870f021e4406a8d1e8d030cac0d782b68b33107c27d44db81a60b3225dca5106c1113e06b855909c507e607c8839001600240038805005220a40be880d15aa06b42e289fb03f1) (ReplayFast.packedGroup 6 0x229c467806300c20d2c5788c41063616f405080a50aa6167c38f8853012a020c040808518720b5416088970a02142c45788ab0aba156c0e2820d06aa0d744d287a10f9e1efc1c58395050e226c1758bad149622ea1c5c38b02f21b3c02c805b0cbd08364298095071a0e3c6928281188d07162ad855d10a602543a08691071e349462340a38eea229c4678af10106020404280a3116e08341ae835f117e310418d8c3905aa09fc0778853012a020c04080850e2e0ac43f081c50a02142c45788ab18ee35245e841c5814a02840e2859e84ff0b0444b420d919e028c45b8065010602040428743117e1c6438b86870cd2228c3f086410c861514231822b18821fd418484cf0a5a161c0e2c56304fe22ba051c8c3014616f43ba88a710a602540e288af041a0d741af839701de142c4558d4909c60f7c3d284d90f6630cc06d4397915e138c06988a706b6228c1aa873d05421bec16682c70386179445d81d905f1083637d88c300ca1d0c343868909c2138c45d83f50be617ec0e181d9113618bc16f82870a160e4c0f880f3112d07160518775114e2bc428084fd112e22ac17081c50e860e5c54141c580ca020c040808506b6228c150871716da1f82051caf1014a02840418081010a167c13f88af0ac61c5c3f0406596322b4c45b83bd041a019405188cb15e213f44558a830c961cb40d581c4877b083403280a311962bc41de8ab90ada07163b881c4877b019437984f309ea0f2445f85b9077908362a980650bbe1bcc042820d07ba0f2420f43dd959a13ea1dec0e90fe9083603280a311962bc427e8b8e80cb2b4c45b8853012a20544578a0300ca22ac4fd8a8307be0ffc545823f09aa13642f185e709ca0f74098826319cd019604285df077a2b4c45780651636028c4658af10de6029404f808301021134225820d01a6138c2a988bf0b7210942db87f50fc202d4296442589c6154c05188cb15e202940508cf5119e1d6c2d143bd87921092106c20d118e177c05188cb0dea0ef416782c9058e070c0cd84e90c42230c51c88cf150e229c16a889e877b0ef444f80a311962bc4325873506361964157487f84760e3232ccad3116e16fc26c80c70a16225a1decad3116e17042e188bf0b7216dc3fa80a7113e2b4c45b8853012a2054410817109a604cc15843978c961b2439a831b07190cde16681fb058d08663318a9c838b230c58388ce81472b4c05189b5166e14d445b806509aa0f7c4558b1b014a027c26e8085117e16dc212844b0a162af20c8c123062d028e54c80a1014a028c2cf40c581ba0412051cad3010602040318085116e22fc2d885b90b6e22ec3fa80a703220b3c61c81bf01460cdc0628219018e071219bc53d0cae0e5a0e2c0c5043203244298095102a0cdc1ef83d902e2071460e889a866f18242e0421990a6025440a802709ae136429f853d19b5034608080d0814722dc45f85b111760294051809f00ca0f4455585c10b8a1114325864d035a230c44d8a930dd5071605280a3013e28842e189fb1186192c4558621089a2ad43754191916e083446385b1117616dc2dc87f5014e2a64041808100c6021461c81bf077a193432b865911862b3c44d82d910fe06b42e280ad04320f6440a80950f32214c0c881c50f11086619b82ae8323214c04a88150f321e0c3c487af04320642567c8bb0fea1bcc051809f010a084c1048621038622ac20f85e707fe22bc07484fa877b16c445d85b70b721fd405388530146027c04a8815072e170c2e08ad5035e069c239889b0412070c2f383bd0f0214fc3c14a99965a020c04080850f63159c38987e08c63020c04080850ace14e43f043978b6e16e43fa86f50de6020c04080850e521c4c38a831b0fc2228c0918b1f0a6108363d88b17041a230c2de8b3b014a027c0328b1b072e22ac281861d15310e5e3188b3b0dfa2c5c45d8397014a028427f85a3158e22ba318c20d1186029405188bf159e18c43bb86f0959f029405187770ddd2a6656783c90899083644f85bd16760e5c051809f00c622fc2d885b9041a06fc2818a99115617042e28b110c9606b4465889b0e5a1c0437e8212841b22bc2db8bb7115608345908b1111952c861cb8b210e59083645d83ff0b72018c2de81bf1676192c56a889b16ee08325dbc5bd16760e5c56786230dfa226c56a864b0c9a1cb44654b3b95722c863b68761165a232a58dc3c307e12c1e58d88bf0e32228c2dc85b70fea1bd43798083010202143a1871706aa1f840918b1d0a612c0e0918530958f154c5454aab87860fb23d8c8bf0b5622da1fbc4ff15710b8e457856d191d09fe56388ab04fe31bc5c782e31a5d09fe5db80d30142027c0418081010a09fc05f8107112e031c61c42e3976e034c04f80a1017e041c44b8af7171d09fe58383f7176e034c58188bb1556180c44d82e310a6028404f80830102018440a808504fe30e461e8789014e035444b80cf020d09fe56388ab160622ec1fb8aab0bfa230c6a48bb701a6180c44d82e30f6209fc61e889e8f63034c42980a1013e025406a80d9112e1e94086869105ce1d0c1ae88a684ff2edc0698b0311760fdc555860311360b8c42988150f0a1ec413f42e38142027c171427f958e22ac58188bb07ee2aac2fe88c31a92180c44d8bb710a6025459080d700821e94348827f0e8609840f84b2181a6)))) (q (q (q (ReplayFast.packedGroup 6 0x14ac597c13b15792cb60b78b90964f2c7c26784cd164321343888854963f2c5c4cc8b198e2625ba58bc7110e2e25b2588c9910e22264a583c6470c8209cc1164b058d620e0457cc061001e003400888009167190432285b904e208b23b7c0610ede22ca004c2f30ef2002257bc5d50bba114c2d7804903752bc625183c508c92bbe030845b00e6151c08c852c9403183c5004aeb81d20b32571c1b517852b8635b8754957b059455e4ad382de2b4a56cc3df08592b4e0b3852c86670e041bf8c3886630cc4142838c810b0ccc0428728959f1a9c3a6429385260ee2566c16b01792b2e262859c8b1b01842c6818513661bb223dc47b08cd2afe493864d12412af605a8124957701843a889db0e992ae6030800d000d2aae0ea82c4953301240854a9382860d4a543c2ed14c30c640cb81e2945b0dfc5164a578afe28d6358874c945b1acc3a74a0f84f21af24fac6b11315277e030800f0022003442649db82d627c24dec277113526d607584f49137018444d49a780c216045e4800f001a1aee01d8039059911562db84548d731ae404886ba80d700840354171804205c24cdc035134d115622a8ad8919f20ec5fb48cb85a22f9a463c4ad1779230e2da8bc0917f16e456548bb854226f23f2c26f183d0afe25182be832b06543f248b78b62330a457c061001e0034008880891570184007800d0022216a453ca61114500ae05a802a914701840068011001e222a44fc0611459226e00789f4912f06ec2ed487385de21ca429c3410e61205615386f881830304159480385aa0cbc15747f785420de416247f585521be211cc23d047207aa3e9c2a10fe50cee3e9833a8f6328ac22547418456190a39fc4c7141d1c9e34385e48d2f0744162469185d6084a32cc7a9039518c60c685c28c5f200c34b44e986de29f2226c4751a710f6e0d085c287a710ac07d43bd85de03b21c8c2a116d90b8e3288782857f0f1420f40a18cc61cb204fc3551655025632589de810b04b41c740818d82190a032c2d903e1018603088cb00ca2cb2033c53d07b61352032c06701de0184465806501021d943b488c3114e0b8c042853f0a7214f4318809f1176028427184e501f20fd404a815b02a618bc5778391077a1d5204ac739057e158457787ab0eaa0d5404a40a180c2232c042863101421a1c2268754812b01844658095102a1efc3c1817906620e4215fc853012a2054052c28114ad028604f88bb01020184465806705c61d9446180a1010a14d405286310b3e142c45585390a7a14fc3b488a70e7203bc0328095102a028c3c187990f161eac3c987c3057e13841fa83fb07a6055c0a784e90c5f0a1c44d81d915de17ea274c6cf0e4e0e421e9c0611196214c04a81790f420a0457786cf0eaa1c9c1aa8390857f056426f8561096610c45f280428147195414286ce813f020403088cb00ce0b8c3b288c30142021429a80a50c62167c28588ab0a721ce41ff8a8b09ca05642f18853012a09fc34683f6810b019c17184d507a2021404f80a31175027e050809f09ae02fc083810f15de034c15f88bf09ca0fd4614408589aa020403088cb0b0e22fc38a808511462ce445d42e3915e1404171408580ce0f4404280a305c7029405088af136a15b42cf40a38142027c57584d709ca02fc0698106810b019c42980a1013e025440a85010a1622bc45583ff07a6138427284d701a6056405480bf020a280c2f38bf316bd0206033806111962ae4171850b115622fc04088bb1516154c05140838baa176c101862c8103018446580830102021435587b10e99028e226875080cf019c44b80a50142028c57b85a2889b0de458240a38146233c44b8061119618c455d4425899a1be21fbc78d0fee15821dec37915c109fe24c8c2a841b133c4ed40678102020c042806111962af429c87e10a7a14fc29a806709ba02940508095102a1c4438a8721119e228c45f87650ace1da43b088c30b3e229c288842706f21d5434386ab1176280c36786cd050a320a0e2c04105ba28d2033c061119622bc03388c7165e0fda051c061164d019e44b80611196020c040808500ce028c38888cf0ed2229c6a38c388147018446582e31659019e571889680c7124424c86cc80c302940508af1038a1db43b8875b118e028c2a9859f00c222bc280889700c622dc1068c41117d018e0e287710eda231c3ad80a115e2029405185530b3e01844578501112e13f4455806700c6083618d82c1113d019e3258a8280c307143b688c70eb61dc405180810106021446788c30ab615743ba88a700c2018c18d8c3905aa019c077873f0419019e0e2876d118e0214041808100c2018c61c831b04fd01860e2876d118e028457880a50eb61dc405185530b3e0204041808500c222dc325844d0a16225c4298095102a2afc26b806718710e2e231852a838b2ae40e2838b118e0ef457188970a1622ac3258a8318210ef60e2864b15720ef445b8425115e13f4226ca831155109644f88b7014a028457885a30aa62ae42718731063607143258a8310a6025440a88ab0a16225c06a80c71512136415b802707b205c40d68785025a1e4402380fa87bb180c4cd43bd95f207121cbc28707290e2e55c850d112e142445581c515f222dc1ef80830102021454a8c38838b2bc4396406395e21cd2030c0a30eea230c45f8af11882) (ReplayFast.packedGroup 6 0x59c2974d6b8026003c44f812504e214c437b819e983b0e0460e4137826e04926b3c961130a2a844a94d379a6e024404780171ace16bc2e88d6b08ae118424d84a518da0fac222861b1ae60e0c2ce83a30b3d35ce1aa859d0b3e06ac3b48173131626245e68d73123233fc4804d7392720c8c1c74d7191ea248c49b8c5f121904f6085810d027a033a6b7c4c709e535ae69b85651ad535b642287349ad7023c00b80130a5e35a6092806f026a0fac22284430b3d359e69b808f069e004c00b83f100de04942b2852e87371cd41cd872c9acb15ec2974d6392e635862e2890f1a8b06b447b4d3d8e22262a69cc1a10b8a25ca69bc5651a6e34e469e80170c260fac23c88bf1a8a356e6a6898a9a7b184c2bd86a71ab634f269cc5651a7135766ae89169a73005c69b834f07e211fc1f784451a721b642ce4d5d91fe2b144bd4d379a6e358430b85651ab9358669b8379002e0fc41a783ef08fe10e430585651abd3536388898c9a6f15946a683791aba111421c84430c0234dc6afc8bf0d7212ba6aecd5b0ba216bc1bc82a7002e0fac69e8479117e14bc35c830d0bda067a6adc5af072134de2ce859f074634da6abc5b50df135362b28d4c9aa707440cf4d4d86f2005c1f783f1088a11fc6a2859d0b3e0e8c3bf4d4b8aca14aa6a3ca9511bd351669f845717e534fe29783030e6934f62e885af054e005c1f5847908fe14bc257830d084234ee2f7819e9a730fc41f7847f087212ba69bc457002e34d61f8861717e61dfa695c34500e534262b481610b3d1106220880988fe0faa273c4e70d1222dc4044d03859e0b224e5c07308b6272a66bc16b02ca0c6265ac9830a72259264bc2a906310e2e266838a90a31dd464b88509967003c66b428b851631ee1b583b698df02fc1584beb89e613d420d80e315712f1e3ec836096bf16a430185f494670b7c5f549a781ba0be23ffc05f0ffe197a350c3810ae61d522f8c16905420c645968247045d105620a85810afe17c43a487450d42269c37a88a28d4316042bf86a103c228cc37a82a31a1217ea519c1e1059a340c27888c28d430a9400681e115d517c620a857f0b0217c407482a5001a0dfc5c745f1882a15fc2c085f10e9e2d7c1bc837f06de0ccc6958af91966228c45585a910f6201a2f8c4150b021adc3558bc7196620d220ac5f1082a1d343508a328be3004c66385f106fe0e0465a45f1998e0a943aa85f115d5105620a875515c232245b08d0909f631bc37b85eb80760b3220ac37f07021d1c6598cb50bd6022c2d98415058617ea2f5c0070bd528ce5198a650ea234ac5e6835506f20dfc1c0833315f232cc00688ab100a31ec00c4d338546021a0fcc6a903f134c60ea82cc9a570dfc1c080109a3f07541654d1d8c1e10344d54d0f85d6343a68bc5711a511056008841518dd344e1c080e70599343e1c08d0d81c20b2a684c419007932260758c889a0f004441a4d0387aa0b345758c89191e33a401c43d587020f5267fc32f071d33ce175804f020d336e6698cda99e326f42fb43dd8b520f72674c4190bf5339e2d3856b098933961b1831299c3211439b4cdb82de12b413c8cd7801a004442a4cd3895a05bc13c800e998f03a426584fa99871abc3568ab8997f1bbc373824f052d1f163e28798996f118c5834cb58832106c006803c9967077c2da800f0d6a2e9264ec13f0311217e008800d001e217a2f5cbbf114617ac37984fa9937078450884fa85370844107824b0535323e2da85b30071322e1bf82c499131ad435b8ab898ef013c0864c6f978e132427d4aef8ad22bba632c2690531311e3228641033a08b261ecd27191130de1738a1c986b2d3c3a786a7157130be0ec82c8985714b4295811b08b601ca612c6f30c9221bc3f24b8986862e220b1c5a702c61672381c70303a200ea60fc37f15c12f762fa8bdd0bed30761bf800e844f089c0074231832e08c40488bc30bf617d4300841c98371adc3a74c1183be07443164c0d94361cd2605c19305991b9637285a0980b0dd40074bf7867e0cf40394bf38e6a2fa61a2834300e52f9e398872d068a286a53bc77114ed2f4e37986b50eaa12a42fd4bd18ae2331a43fc24110fd08f611e8d529793087c18843498d3a1a7c006406180c20d22542c061150929de0308a7694eb018453a409380c2024a003c061000d286e0308a1a94ab018452a4a5180c2294251fc061147d289e0308a269433018450c4a1380c2284a508c061142127b603089ec939701844e5400f80c2003a006c061001900460308010978f01845e4467580c219d25aec06116b926fe03089be8cef018433b49b380c226ca4d8c061136126be03089ae90c70184431485180c22142422c061108919ee030867a90830184420483d80c220f241cc0611071012e030804a809b018402649f180c227c2039c06100e520c60308830905b0184416482980c220a25e2c2af0566171409784750f3117e60d785c304820aba208c6070d4610442fc4bc192da1c5c4cc4bbf80c2226c0068011001e00f42fc4bbd84a206fa5dbc2eb17d12e461698cbe842f01840088216971f1d3c4de82cc96ef16842d2848109892d7e030874f0e9a28cc0b7837f18692cee030882d0c852ce6030834506860c0c039884108b614ba11ac061002208d24edc061059217dc4ed85f4966f129c26385330e7e)) (q (ReplayFast.packedGroup 6 0x8c26b4c57d017629ba505ca0b103d31461a485d10b9602ec2b38c510dee133c3aa8d7d1ad214bc25389bd15720b32628c5670692172c295852d1b421114221859f026a31426ecc6f703b60b326bec6f7178634da28ac1430a291f166be890083631f140d8413189b204c426a4dd39146230c4454dd18aca158c0034349869229c41f8806f00e21cb439a87750695351e6a3890e869336041a486f3099e29c41f883ef1a120d3c0378071088a19043238b07024a15a46ec4ccb823e14ba092c125044e12b4297434994e20d242b483ed0a5a11142218cca86930d246c08dd114e202ec6e985650ac6379c3138df11bea1bd41a789fd0a6137d66f8834f1be7190413986469bcf379c6c04df193be37be3888cb29bdb073c0cf4deb801a277c007880715ce00626f4c08d0d8134ce1528d329bcf16c45ce8a7107e20d3c03886471892089c5834007800e27f60ea82c5059a0bac4fe4de58efe168c0ae81889ba329c41a785670a552ec62538b3c975f1bcc050834f175d0d266e883490de629c41f883ef069e01c43208647175e2c1c34e8bb1044d378e2dc82270c850d2653883489bc316e411086469bbf18841f7411f82ca047c1668197010d269e16682c5134e00e21a4cdd101760d225d8c5691ba90d261f8834f00de01c4295853102d22ec457e8abd069219143f282cc9bbb257c4c18a8b12a1376e16382c50072076c55c4dd98a5e332c0924dd783ee0b2a6e8cdd11b0d001e006800711360b326eac445088616726e9ca71069e14aa1f6cc7307da12142954dd18176159c5374dcf835a24526e6c00d0249372e2b284ae9b93003c41a4dc78c2218741f64dc58446191a581c3c31605370e4bd899315ce26626e0c6150c420fb26dfc6f905520a9c4e14dbd8b961be26ddc2a703792e662bd86b1173136e62bb8d6e9b6f35ec1118db58c86191c6d9c4610d8136c6388895e943321041a18a189b5f00dc1044137899a005423181369b5b151c0394d8d84f21d3205dcafb017535b60cf80889a231d744314ba78442003c2dc8ba699b71c544904ba9957a14ca463c0110647003c6c6427585460a9404541378a6604ec0b38124817702ec09b83230b9609d43a4cc4106860d14180807308f2191a13ac0bb0646172c6bd813704ea1d245d4816f1b56231c1f28b20918f2ea40b7813701760c8c2e58d7b0e9236844634ba98e9202ec09b82750716083459048c7861a12b466d874b8e22277a3a4c379026d0c8e09b80bb04ea0d3c6b9839b06461d24186874b19b612b40088d111a72191c1808734861b190432286f3061a14c23a4c27913460222191c52b0a5e1bcc1868646826f02ec09b85cb1af609d4191816f118e004410e83e91752277c3968d6d0e912ea60b783a38e2a2be2191c0bb026e172c6bd827506aa0e2c10e84450886186c1f486170c260e8c5d4880510ae00641918c411ada0c6c519885a9753133c5d4800c8747059c04384cf0a590c8e1aa884d1002201442b859f0b3a05cc1d1885b06460b7c1c7421d9b4208741f54d97826a167a09bc0bb04ea04da3a4c74907052c6e15889169167265c447c711132904de1a78d73026e223c6c9852b118e12b458d80711165223e1a7888f002214c41f886f3043b01c4583413784f2087445940bb84ea04dc6cb80ba9a7f083469f852a9b570034252839a9b2f172c1508d970df136a61cd883496070a84212439b899e2c0a05dc0bb073636026d3c97d0d12261a6d2ccb30e322be26d1c6bf1145368623c83c107d5367e4948d9d8e32265a628cc510249366e4958d998e32266205dc0bb1b0d365e2668d95899e20d205dc5670175364648a831d058102ee09b85d10b9609d41c080bb0dee1334267803b006e00e469f82c90a5e02c4092806f026a0fac63684450c36041c17c40bb8df214b429580bb1a7f2cf41e0808a97c310e41df841c93fb02d4076439d931625cc4fe85c086170cbc5f04137826e0d3c1ce830b04ea34fc6b985651b1d360e0068018873b09d41858d5b069e35cc6ca8d8e861704dc1a782751a6e14c4091830b1b06022209bc275073a0d3c6b98d91070604dc4478d931a9504de684834f0a621bdc26684cf07de00e401d8445026e0b226c8c34f1b2a223c6c84d958af614ac6c9c4cd099e022a6c8cd651b1d223e008800d111e0fc26c7c0111b1b003441a4d8b902e1cd21cec34f04ea34dc6c0852b073a361a6c4c1391579361e4c68d858e3224921cec7490e5904de1cf839c816302c409b4d8387861be26c0cbbb131534de26684cf01110e761ce85a69a13110c23f83f298b710e41df83ee84eb34dc00b8c5b1a1216bc2e88d6b04ea003c090816f0a5e2cf422d822b07d6190c30086130d8109d615382751af308940cf4d6b86f60df40074d0998b634dc1e8834f1ad634226bac9fd131535ae0b78c049a731bcc39a83030a61342645f82a70a5e14ac090830d0de6227c69c819e98b7005c0098d090de6172c1f8834f00de316c2954d099a6e35d422184451af217446b58b3d1af634240074d7f96f21c644954d7d92520b0446a4d7b84f209c43214d6b9ad635ec0b7800f113e09c4151819e9af714bc08c800f113e09c40cf86f70a5535e669b801707a20fc41a78d7300de35ac00782790c8234e26bbc77d0dd935d600b83ef07d616bc2e8806f08f235ae6b58d7382de) (ReplayFast.packedGroup 6 0x131c37b823b095e149418c819709b627a211dc6f70de62e5a100c125073a1cd4396823b01fe0d3c26786f3040219043238afd0e8a2f4a100c23b01fe189c0928c5b069e342426780bb106a0ebc35c8d7d1b962ec4007886b040207dc13d43af8dee133c07f823b024a0e7441a86270e6a0d3c37980bb17a20ebc0cf844184061fda1d7c1d10c4d0e7605d812501fe0e741f8807107de18840e0844500de316c1a78d09075e35f422045ef9b9e23f2220c6f70de638541a9877d1c0e37921d7c3ef0c42133c1e883ad901a3414403439d847603fc62d834f1a12133c37981250176189c1ce8b2115fa1ae46be8dcb1be22ec411281cf040209ea1cec34f099e1bcc1e88299117e37cc5cc8d8885330f441ce423b81fe0fc40388c5b069e34241f784cf0dee049405d86070c1e070414c8735068208ec1d688bf1c250eb66be84cf0de60eac6b885651a750a6607f83f100e20fbc30781c10c0e111462d834f1a12133c09280bb07a20a641d688bf101a201c4268019100a19342e343ad899e1bdc37983ab1bf635c437b85651b96167c2ce85ed0efe0eb416243ab8112022c0438da2853303fc11dc34f024a02ec57040ff899e1bdc05d86bb174617bc30185fd024a0eac2228da1098e35f41f580710a2211042e884cf017622fc11d8be10122159414c8d3b075e131c2b285110efe168c07f8b609747133c37b80bb0d7604942e883ab088a11046d084c7180210846be83eb00e201bc37b86f3017634d47058d470efa2e8a6a3c4c71afa144437b86f306a606646bc8dcb0db2168c07f82cc9a6b368409288bf1c21300626384211afa133c3798a77035634d21d5c4cf0dee02ec35d83ab0bde18041f5847f00de36842fe85d1099e049405d83d1117e08ec6be8c0117c215942cf81871a8d34ee70486f70de614bc25783091a75382637b86f30bda12b40cf8bd3861214ba11dc6f70de608ec704819917a635e22f7c4cf0c061bdc09280bb0e6a0d042f78e138076269a2f7c1250e6a18041f5847f1b4217f42e884cf0dee1bcc05d88bf1c1235f45f085650a5e0c240cf85ef0bda372a704c6f70de62f4418c819f0a4a17b43aa43ab8ba2133c37b80bb0756382435d81251b4235f41f5847f00e201bc26384210dee1bcc05d8e131c2a0d4c3be8ba30aca379270acd7d0dee1bcc18981990a4a35e42ce86d91b95384e6d08125117e35f41f5847f1c23131c210862d1762372c3438e0d929625f4525895a9c130eac1f5847f098e10846d085d1099e1bcc0928a77035635f469ac62d15fa1ae46e5883517631bdc3798e0893d3154c221c4e312b50eae26786f701761aec30983e90c36110c37b812501762ec41d585650ad214944f4800e8757110c37b81250176167c2ce8d35075606147064bb18dee159c2cf87510eaa05cc3b48bb1117e14bc08d8073043e0c4418d8989179a0e5e4c38939072e23da5d8c6f7176214a4707c22b063138365e480729c1715942c38de49c13003c0e78d78847704842be823a9bf716d4047808d02421afc18c81970bf537960078d79178609a43764dc98112022c6c4c0871bd535f60908d8897a30c24112823b1aca2f426b6cd37045d2f8626385d10b962f846b84c018ba230043bf85cb024a0e6c6f2859d1bce15945f08d6d1ae22c3a6bccd79001d35c66e98d7d1b4535b66f98df097a315f40074ae18736159c5e8852f16ea2b840908dc8972f003c11281db033d272e34d89ca95fb22fc0458a738c8237cc3604a719bf203b20afc1e1058904960af812507de111464a815f024a0fbc22283f100de0d3c6848a71017635b457e82c71bf22af429785310aca133c6ed412582be185c2ff86110b962e5c53981251b0d35b637f82ef02c52c8e1748b229ad318e437c4d1981760d225cbc0bb0692057a57ec6f70a62312457e43498ec234620afcafb02bd068e4ca87151251057e0af83491ad21cb439a81a30eea2d641f54439947a24720d1c31b0e3e0f4428984450872110c300861b07d2184c4228d6d1b3e068c6ff87a30d1237ec6b847a39bfe2f3438c88e9123a240448c84d5152a04c414382b917ca0e5469381790f4615020d1cbcd119a213c4968993130a23fc4b089171282317c26c82af050e0d641ab80c303460e544cd8173172e1382703c5650b3903f616280fd0599381644d8ab90595380e26385630a5537963bf85630a5e16742808de49c03133c14e4dff8e32249a6fec0b5007137ee491835b126d37e60b681650a5d36262b4852e823f047c6c482cc9bef05240394de78ad214bc0ae85a299b3118466c4d9b844e31426c4c16d0a5d30c62308c309827245c16a8940843b304c49d41259b420fac10e86410c8e37cc0378013024a023c3604d6d8ac6131c2968d8909f135a60af8d4b96f2366a665c4611a95314632189bd1ada1b0214ec6f7059a226c6ec803a84771d545d8852e82bf06ac0af42318da608ec366415f8692174405d8c51011a15f46b482311bce1bdc26787510eaa021c3b48ccb088a110c30d83e90b3e0a746fa817302f6057c0398257058e0c6c1678df7132223f41cb893e9bef1c544748927072e24626fac63d044214bc08c807299970d242e580bb1b42332c3234de798a20d242e58b3d9a661be2118c57d011a023c2e885cb167a14ac37b84c7099e1d5404386bd0c0217b41f5819f00e2))) (q (q (ReplayFast.packedGroup 6 0x2f4a5e4c5ab054e22fc1158bc908b6118432181b700e61b0408d8d7b13d120966ad85ab043e209461883051af605bc3a54305986229cc23185270a46146422d89e9060a2f42412cd5b0b56087c05d8b110e22260c34485e50386209426684cf164e2bf411584610a522ff2412c5ab17a6184c57e884d08b61184153822b104a067a5fec9e90c8635ec3604825836e190c61580730d8235ec41246138552048c5b8820d0a6636dc6bd845b08c201cc309800c97c32c0c6154bd388c60f3c32084ab14e52f2645f822b033e118432182770d812ec62668b978a5a14ac08d845900e52dc6091820d1647333458146bb8b5e16b437a85eb8d7617aa441cb03088d1f4e05d85da888f168c22385a0843f02ec30a8d5b043e16ac5238ac1196604841bb89e90bb61b9643386e50375087e10f8d5b0c2a02ec2d58ac1148e220c32385270e9605bc15083188c2705ac3094217801a085a309c1450179087e6ad86130c2a02ec3e985ab0bb6219c32186870e22087a560c69f15812c0e2a18dac8fa7184c26387d295530afc27d459980222ae42cc4a4788c21a7432047d3872216b42d787d3198e291a524c5ad0b5e20d2523c6bb09f5272e12883528fa70afc523803c8dcb094418a46bb8b5a16bc01c45d1899a004409085328b971bdc28f8ccc893f2e142c98db8888b369c4c643f1897a372a10fc95f12a2292c4c140819b8a088c2908461043e3334040831487df00f401c84f887db184430e83f2875b091c323439d97ee0c5205dcafb0175087e153821f06310c3e55b88fc853315942b4801084af0b3c100c97311ee243c63c88de824b1b942cf40bb81760f042668015024a08042988c491b15080605d812507820f0c07f8d80833b252c4be8a8b12b5049658180ba823f127c25686ec81ff13346248cd91be6004205dc0ff024a02ec295811f069d02ee1008d0b024a02ec07f825717fa14c4183811b040206746de83f107de01c42228b2306a5067612b8d5a8177095c07f81250176067469f8aa9054e2f220cecbfd1b520a9c188819d161d095e10080ff024a02ec14c8257041a14ac2968c2b0ba2278c0908251061e35a43aa430f88f2371c2308125164216e41ce8d9a84af080468580bb024a272c12b829904020d2405d812513962ebc18780bb024a272c10080ff094a2c74639860b01021be2187c0bb024a272c10080ff0b9617fc66c80810fe50a6607f812501761cd414c8c2b044626ea14cc0bb024a1b7407f830f07da00ec01c8b970a622dc414c430f8176049436e8bb1175d0a66187864684af080430881250c3a31cc1cd88070c3e20141e88ac51019080614c820101fe049405d83d104ae1f4c4e583ad0d76292458e839b0a623124044808b0612191436087450e5a37aa524c3d1149211e45f489cb060a0fb46e446bb8fa60eb405d81250532095c4e583d10d762c7439a839b1b911aee10087d3075a02ec092829904ae272c07f83d119b21aec1cd8a730c821d1439b8dc88d770a643e983ad0176049412b89cb07a2149c39a8313055237221d6c3ad0176049414c825713961f4c07f86ba939722fc29389e88d77272c37a8b1d07361aea58ec6f50a4e2c724e5c34f14910eb614c80ff024a02ec36e83ad1b8201bc03884790736312439a803b00720224426808b13962dc637a82cc9397272c6f746dd854e2dc21d6c7d304ae0a6409280bb0e6a0f4436e83ed07591b761e88baf0a4e0c4c15483ac860b292429389e919b2020418c8223045201cc0a18b210dba36aa040c2a9060a02240404bd194e62ec6293831305522c825d7c39b16412e5e29389d68fa70a6407f87d30249292629883090c8d27a61538e0e8dbb05b405e43ed8afa0aa40918c2d1b55095e14c820101fe049405d83d1041a14ac2968c2b0ba211e42308121044627a41f68c9f088a095c6e086dd06220a9c0448dea8dbb088c090820d13c6094436e8c510b722c8236ec1211b72001a12bc9e90532049407f8c2b044614b4090852b08c2080405d83d10c4e2e5c1888a491b761b7412b4b97841a278c12883ad0b7227b45e1800e93d3049414c80ff1856088c05d89bb0532049407f89e30fe50a6614c8b971bbe2e5c1e88d628533049407f80bb04022e5c4f4829917fa14c46248627054e37425d1c1d1058a080c0cf4299854e2aa410f831106860a625cbc0ff024a172c40a89e895c30a9c5cb4aa98a5614b423c811b00e527a607f81251a7e2ff46d4460782420c622e8c0ff024a30ac1a18734840303fc100812509b716c4587447f8b6a2aa21d7c4a9095a17ea100c20101fe04941f883ef069e01c4307839b189214ac0e088350aca0a9c1cec5b51af20774007423b843e067a100c12501fe047e2e58b0e81ff049405d86f7099e08041a7839d01fe342c1d784cf040203fc08f83ef0c3a2c8435c83f100e2188c0e0806f18b60d3c68486f7024a02ec6be8dcb047637c41a982250ef60c642928dd4875f346407f420181fe133c37b81250176185c6d08201073b22fc35d42018de603fc2e88c6d08fe131c08f8617084236843088125017636541a486b9040108ee37b86f3062606642928d5f1af1080637b86f31afa372c5cb411f8bfe182c1f740ff899e1bdc09280bb01fe0fc41f78d09069e316c038839d0e5a08045d786210db2070441a823b02420c640cb811e8477) (ReplayFast.packedGroup 6 0x1b863b88aa48dbf02b4040897b18121b7c67c423b854e08ea36fc98d132e34144f186df0dc2095465649e3931a0e2c10688550456278c523812106ee0c62682c31b0a6a245c60989d5055e254c0d6862111fd30266048cf9815a224a604c0ad18122634672c20d0716215411582a70dba0c5c0b3811b1366291a604c999131a1c544968ac18a8e2c0c4d98c0904462b0434e869f032232cc42a812119730a9c18b4c0984462b04604819110a929d62a28a7486471b8419189ae956309c41894a9d8a562ac4297465d95a21fd2056ccb9010225cc056865d0a8a2a0c3258a9c815b32e405686211295329e3c88ca6998f210428c851b0686088c6e286f5062d32e610c865c98b70c7416a838c8d2f0a8c34b401b81a6070c00d48ad813a025c45683ff08612b7e5fb8c308cbb020432e80ac8927125c2498ad88cbb1e8c31086c50e22212c464895118b624541ef89fb035e2b7c23b865d19721ff2447c6650176223a656cc5113652cfe6ac81ca8a232c0c2ce85a3030604d459f8510948f16e45238cad001d32e6098879c996f005c2db8cb6995b1a7c6f14ca7808610ca64fc5b708c621ba639c7151245316e541895098a3046c58183230d752dc622d88be959b0aa45b88acd00192b062db8463148e2b042e84c49854e354a56fc9d512a1223e2608ade815b02b44c48219111d27b62dc82a713d9223e056888e980322fc36e845b17ed2ff61548b708d271a4c20185e288870cfc221463797ee0d8c31b4045808a07ca31bc2a11861184e04c809b072502b631b80ad04323012056c637043202b211ac00d0469163624785e2876b30c45c48d2a815b02043d18bfd0c6e020431584c31802184c2b48565178a02b46bf8711127e277c3be8bf70d3e0a3c1b2858d07692f1638888c88c27020431b862b10c602b45678a4109863004388893f178a2454343861298630c4c188811b172d02b65678a410d8a1c440568914980b1c444c14c018cca02ec56f4bfd8e2223f25e9c0d301e921de2db887697a30f8426a8bc988ee17025e2c4c30efa2f143338cac978b01cc0c28882972f088c0394adf8cca116c2a1848a959f00d401985e693d70fd46b74863913a0b6464642198a8a08623fcc45b09151e8e3888978822f1edc3c081171aa11dce1e88add0175195e1f086570b8118de04086c51ab61c7c45e8881107e25cc4be890f11ee2b540d6864b0b8a11d405689390ee618dc1198325108224941a087368c6f0b6432e87fd0f3a03241594613835a0b642e283d915aa31d42fc8612815b06b416c85c515aa11d405686370d261e8c1af887f0cba1ff4603879c8f470b643d087f90bf2197231bc1ad05b217141ec8ad518ea232c309cbc5194e0aca102c15d018b04d40c440818c26218c06289970c2617344a082050b5619a404085db125a0e460d08a8f122d08164c680c5872220942e6861313d619a42d585db0c6e2f441c887a3036a06e41028203160e210422d8c4100e60c6c0a1813f0e32200406287c48f47173430989eb0cd216ac2ed86370722024c0d086690b561c7c28989a7063609445e68867037637fc321864703160a8c343846116da1b043d18259004631a438c89231202246448e82b70572030c4cd85e290c71dd44314a198e3224024f5c3911b0d1726047856907950e4630980810c6e19a46d385c913d6186c1c88e0c93d7184c0408a1b023618dc334864b1b4e206449c8987156e23da31bc6130ce6151454e46138c6e184c449c9990e2a24b2412c71912511ae66d986428c2b037401c4181830218540ed8db48cd713ec21e84f48c6f184c6bf4615832e06022e6c5cd0175184e040864b0b92173c30a8d5b0cd62954336812902360a8430986b90c362c0c31b831b104a26044c7899711f633e449e4825979a2094466884f112226144cc88ff1282245c4c9872916620a1c519846f0d9e0e5446582650d162b7a412c711130623f449f8cf913211ae61c88b03023620944c2895312c22b1c35c48258e22260c4a889910db328f44af4637862e18dc29886f7062e08ac59346bb985614bc37b8637062d1ae6615852f0dee131c593863713d6359a30ac0810cc2356a309cbf708870a846724323827e168a182c3cf01110a7e6d5820c843f15ec56740818176087c14f85ab0bb60c141918bd101022104620834500e6116c1cd8afc810316ac1288db701023102191c5ab0c2a1b644338642860b2864396429f931a0c1414f85ad0de6087c2a28735068a0d0c03984431a722b4c22b83750645110e37a8a49041a154c2b18443066d0c1614f8613043e02ec31685af0b5a1bd46d385450e5a1cd43ba8345068601cc25f848b060a154c293874306aa2092182c6f3041a14b418186ba853f0a7c4c442ff86ee301214fc21f0176176c3098da7053e06d40dc81f7040621043968735068a01cc18286b906aa0bfc44985530e85224e106803905911ae6449820d0aa6158c165844381a6110a182c4cd172e11642c58cb8853f087c05d85db0c261ae43168867179206dc0c988410e5a1cd43ba831b068a0a7c03984bf0916115c18283551272261c51988f69793176c0dd8251134f151439a4825863235044d3461394ee087a182c2a7063209ec090800e83230aa40c8421f8176087c6ad85ab179220945e88855099e184c61883051af605bc6594bd1899a)) (q (ReplayFast.packedGroup 6 0x2a3a0cec01b0fe206142bb86a90aa60672551c923123a1b5e545891a8d53006c3f88ac1030a1aa429a85f88d531d3436b8aa28bf325cc4ea894a8aef131c2bb85f9043e29bc3548a750b312b060c28d8095530e044ef4a758aee05ac0b385330cd62aa2531c37b13da0222523c7670ace29924d3c545014121de34d874c81ff16dc23180fe903f190c37a83188fe31d9400d479f803619661bc8a6e8bf315dc3a64443899a21da12dc0df0071061600d87650d36159c3a640f58d1a179412d86ce815b0acc040c5bf09b1018611187b1136e215202dc0c302e1006e040805b12f602b4448884f119a006c3128061122e263438f851301ea192c41681290e05018602d898d00b62504040897b015a265c448884f119a006c38f86250a260184325882d0252245c60985c3035e170421d83e10186017c158831d0f3d01864c98941122e304c4bd8891109e233438f85130cb224b418e8a8f064e17e458d80c3087605c4327805f0fe2150426a405b80b6020405686270c4a006c4bb897312e225d4344890b0886207c49a877501ea192c41680610d9e061413e8b1481eb1dd42a280bb01ea338240fc8db05b615144b889750d121c6449086590c9620b433888290c561b3c08d86bb0aa6163c3a18149070e31ba221c5450092142c38c89210cb219bc41686711052046c0c184428cb3151405d80f517e504b638c892080b7016c09689888c5720b42a588290e6110ee2e181710b8104b602d89130876006c096882d0252192c47088c5108e1c7c289862b012624f2315c5c107c20b4c0638a890d0226e2096c01b0a8a016c05680810c4a02ec07a89a70e69016e02d897d00b6006c096882d0252243441d887d1172192c38f85130e05016e04080ad0c4e1894213812d0c96207c48789871b4e0794315805b0b861b3c3668a3b1472069c12d848f096e19643f3481f815a0204312801b025a192c4168129103e109c523862b8d1229042e185c118d21b3451d81af08da18aa523c71f0a26230442188850e07170c2e081af07c205c402f87031391207e4888c27103e227421385c30b821b3c3668a3b07c208dc315c48f190504b621d801b025a18ac487873506360b0446f462b825a10ec29a890f1512237a096c081015a189400d843b017604b407a873506362fa431582c114311fe648082db11a91ec611181908a9315245f4872e8f47048c045443b810202b43138625003610ec17880490a8a1dd40c3850b14c6111c2b2856905162ae221dc43b12fa020405686250a161ec4313843b130e012400d87a30e3212fc5f489248f6310ec3d8897d0c9602b421d87f9130d27ae2a4872c934f2fa441247b1934e006a21dc7b10876006c523864b105227aa523c081015a189428587b1087604b43138049003602ec07a8be91166291c1a5818302860bac0874a47849a094451c81c305d608223d8c43b025a006c04080ad0c4a1dcc3d888291bfd1ec607a8be91bfd10ee096801b010202b431286270876062c39a864b0f6227ae3fc88b38e32248a3fcc081015a1894285862700921a2436684b10f451ec60c1806d00de142c024811b08871aec2b2856905d6110a3d1c6890ee61ec2221c10d15720a841ba8c3088771c7c488818b0e6a192c2e185c1035e37fc0c1812910862304289811b029202fc1f089b909ad062e4168734825b151400d4117926e0b5448640f5897e1fe2057c5b90456312200dc0ad0036264c040897b1332193445986270c4a370c48b8715125a03d408b82f1030e142c024810f021a02bc5bd8443019d045e47280f785821c9454440f5922e2504609832f034a134c158401b81021e8c602818b015a020431286270e2203d44c88689147628e43a183f501ee36c42718355003503de2638563172903d6056871113221a24464888d1096062c04088b30c4a109c31381e50a261dcc51d83f5122a10ec6d88bd10aba137c20089eb11c6031c16d8a8901ea03dc013812d008e1c6408b878e93d70bc40c3850b0092043c086844b017e02bc06784b109ae04a411889b980be1c0e3f885408877154c21d465b899a133c381443b89fa35ba119c22b033d07262dc819e831702b404088b30316158c2b28569180a1e8c6d88a41159e1a4c58887110d1231a449f8bd1122a277c15c82d504b217e460387968317301404087a31afe02b404088b30c4a072410682331b6229045678b111a7a1c443448c69147628e41c5893f17a2245420081c316420b540c582a70b7208ac0cf85f9180e06844dc4233810202b431281c90efe13f42ce843b1add072629a8b030466196c6d884d500460f841ec84d7159e1a4c58887110d1231a451c893f122a0ae44e480c90f061e040e487a08dbf0b54469465b89fa2c444f58a3a8c571c6446a421991aa1c5447140ad815a2614315862112a6196c10c462b815a020431588ff12f61b7c33d89408dbf245c3b8887b14ea24b2315c62b015a08643108953130a196e2b18ac712c118ae32d80ad010218ac10c85650ad2130c65986df13c723fc4bd8ad5122d1b7e147864b131a1a7c6bb465b810202b44a089990d8a25ec47f899705be224442788cd122e357432d84d31611086636f867b04311b7e0568893015a086436f898d041a33941c58bf710aa19945b846df84321b7c19e8b028dbf02b4560898c843302b436f82191319) (ReplayFast.packedGroup 6 0x2474525891a82bb019c263815d0cd6140c07480eb09e6103c2058abb15720fbc37f837f18850576263815d00cd1fe66ff89928f3f023c6f4476392a2292c4af46d99322254436c89988dfb122434245ef92f217bc2e14599801e360a0aec1350dfa1d440ae874d14ea295c13c85988c6b0f7c4a9419d801a06722cbc76314c90976033825d14a6224c033825d14a635fa2a5c4ff026b131c51484f3057e04d212ec0670c22187c30e897312960f7c6b0415d8e9a05743a840b78cfa27aa033c067016e26220aec7f9141d04d62958b2f0a6502de0ae85cd00ce006c2d581350cd202dc2ed854b10ce190c3598217070209722a5c5ab0cd2176c1d081b5108232dc42b8b07099e116c3cf415d80ce26240ae887700ce006c35886b30106085a0aec0671312019c43b815d0c4e006c09a854b0de61bdc26684c7099e215c31a88410a3a19c46f0454b826a019c43b801b13020574313854b0d661ac42cb82168a97210433880bb0a95165e1c5852d15a6059469983368a97152c35986b1042e1a1c1c085970df234cc515844291071c544ca405b8192016a43bc1351a52006a09ac1a300cf057400d8067026a216a437ca1b0e6a176c128834a90b71d6c2a28d2901fa21bc2678aa50ea2205c42d8a0e90df15143ad8a2690b7129c297480d86fe1d5209ac06702ba006c09a86270cd215140d5479f988214b4128813900e5189661c88ab151e2be209ac067003604d42e686690b560e8468885db108232dc0d081b518820d2c09c852d099e216c4008a8f101904d6033815d003618943ad8545088e34a435886b3026a14bc3a3c633035518d63588635105a18cc29781190272001c3a387308c6b1acc358872d0e6a1d1c5ac8337157200e46fa8ba28b2f1bd431c8ba9066d12be0758ab8874711cc5e443718956129c1e7808a81fb023c04686bc80cf019c6c040a78b2614aa042c7c102f1020e3b48a6880cf0214257801b0b560574033862d014e1acc04189df06e217342ed8195136e03f459e4083803612bc35980850b560574033862d014e17341d1808301fa0dc652a86330a8e0dc207ec4cd099e021c37b86b30b56176c0ca81b70326191c581845b0a5201cc0bd88830ed21d1c1a6814901fa0332041c5ab0df2020c3368c03048a26dc69945118ed22992257c01b010a16ac0ae80670c5a029c2cb801b02ba019c3a687550ed20d5438a892711d2240448c8373865e28ca053c6b108c21fc458180a6816f1ac45d04067810a186c0ae85ab0b9a006c1d08b0307160dcc20f80b700ce260c4a8895f07fe165c34386b30bd2277c0e180830dee133c42681b5033e18d42ed408396062bbc2954067803602142d585cd0742186c581838b02ba0dcc04184cf00ce1acc1d18087036a176c52a863306e304642974067803602142d585cd0742186c581838b02ba0dcc20f80b706e21d54350879f0252019a041c01b010a16ac2e683a10c362c0c1c5815d06e6107c05b852b08b62bbc2628073025214443b484af0d6618cc4de87471572020c16544af8c361d54033c65906aa22b432587151046219449189271236247457c8aa3120224640338af304b2056403182d506621e5a05bcb030716131c27d86f9016e0a8c01c4373871616ac2e6808f012212343588ccb08c20dcc263874d0c9214bc54e87550c9610843b48215022204a41aa84af096221bc4958915127e0c7417e486f8e2a208c4328923124e228448d891d1546240448c86d515e6019c0ac82d506620a043cb47f989562cda2e7c245136d0e860dc8c02873f103c6dc43738b5621da1b8c74d0eaa0dcc1b883a1073e22b444f800f001a173c6d747f188c221ba3cfca551159021600d80850fe21e7c3a647f1803602143f887f90ea209e41c083a28ff31ac46c047f1803602143a6479f93ea1dce3a88279155108862308886810b088400d815d010a189c4c18769127e24ac2cb86870bca070c6c086b313be343c6c888e28b2f1d5421fc6a106fe277a110cc731b02006c042815d0c4e10fc3a38cdb0d661a1c2f287730bc6070c1fa8443074634cc16283371a26080c01c85b9033e18f41108b031bf110fe00d80850eaa1c54350837f15f110f6006800f19c6201a13ac45b13a508b61b8837313bd02160428d80814f12e404784af1aca2a7421e8d96810b006c3b4801b08c21ac40ae808f010a02c444387550c4a12e45cc843d087e1024053821998e6260a058c06f09122a72053c08f04ea0d541fa84610de616e44d68533007a14d42a38597157a02c405381070432179c56787f10386340c3cf408582ba118400d86b10122023c31286410c8a1bcc2dc85b7045a1d544d68533011601b41aa85350b2a2af405880a70ed2372c2c98597087e041c10c87f10e2a2afc66d8865114224043fc80848fe32a2448a479f8e2a2afc66d88a11202021648c80850875087e1c0821682bb05742b3801a82bb1e7c0ae418586fa2ff4043415d8036159c00d818514dd04d60ae81351b99061600d81850fe21734523838106fe087c4634ac198720ca457c4a478d361984456c5ab1af621de32181950bb51aa63ac8876830b006c3b28567030a21dc4c441858036291c0c24577854215da32cc8b9115a22a20c2c01b030a159c32c457786f230d45c7419d801e00444034185830a0674310892512e6243c49c88f7035a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc2678b2104562b1c53584610c922b363438711130a25845258952958f133c59086f313d21b7408d852914be2bf2560c2a1084a2a1c590812317fa14cc2308a6a957f120c6ad4abd8dee376c14e82ef005517ae40a82a1161e16b42f54abb95760bfc5904abb93d200e414e45d98bb2094c2ea46d98db2260a538c50f02422ff44f480868a1f0234047850e87df048404682a106ee131418c8ccd17fa0c4c0708b0314e20fbc2e4851580de0d4a241c76d0a8a2a9428a8853068a2fa424189e50b4616746be850d03110da61b4875095630de43a8468580de01b434240d18552048c00680bd153e050c0684797907e220445e8796955720dc43c88b50f2d2aa601e803909f50bce179877916d52a8e1c18e04851b0a340ea8210902b16bc40a4a9f95620c5a54ec6f10dce09b414b4a87854e312a542c2ed16cd29ee1768b6888f714cc23d852c94eb0a841ba8aaa94d70dd41bb8df094d308ac0c088bf0c861dbc23082790d81298e12981c094bf09541a94a5381ca297a523c251153d28ae3158514944f00e401d82c893d71de44f54a1388c2364c2984a1182362952507c5ab06c60a84174842518a6287416280390332300419f8a54861f24fc187899084eb09d403949e78d0a1bf44f346bb82361aea42ac39b10a902ee2ed80bb0bad282644d8ab916a108be666822e93fb0a1c47f476f85420b12386c4010bc51b5e08d83188c4715f41be8750816f02dc5f445d1899e2c3a2d3cad118a5152614086ce8a2b1524396418586fa0612222c4450552048c6164185824227a4046857d030a143e23185d0888b1acc11484450b6e118c32444c585420b1c54382cc884b16dc212449b80b60aba1f7c4630456021a1d3c25d0ace1c6448b436b8b5631621a5c3ef02ba24a42b38d9c84330bac68f415d87de159c10c83ef0ace154c0ae891d125a0d2c38684ec869724b427685450eda1cb43988255069604fc36b864b0eda24b4284836b0b4e249c25886890d9905761f785670aca154c0ae85450eda1cb439884c50ede2114241849b0a12169c1d38708898b1db42a2872d0e62095418d8b59069604fc2878515098a169c2868719141114563b685090c961c646c3866912f62b5447f86230e09143e3b685450e621cb412a834b027e198c1b5849b92b62a2c4a5436b8a1233420aec3ef0ace27f2087c77b0936061c17a850d0a1e187c027810f021a037455c80cf051e0dac28a400985e605740044a099282328c47249fd8e2a36624fac9351946236a386c76f1249143e17a850f0e1927ae30e8a0c901f0034008800f101d274e4058a2d11bd26be3118b4a934f1dac5a64883863a328c43d88d0904b272421d43ef904a097449488830eea0fbc5094825934e151412e8929127a0c744ae8981131220944cb87630eb61a1c35986b11496085c4a789af194623824d7c50b02fe16824d6c50b09862e6a4d3c25d034523e632881af0b851d26334874891272ae444945f182de17c2172c6c505c923761528aea90a31dd44288a7b1089208635587610e9a159c2d885710e9e05bc44f85fb114609c43248d7b08fa2bc2011c023104105763be815c9167048c56648ad80da3142449c89b1a0521de04689fc8be302342f8443d802210f242bc4cd1c0121061538d78903b33cc08444458d66298a041c57301050b962ef8444826f04dc1c5428b85ca0a2a402c5af15c51fe60f08a108ec7159c69444ed8e7235fa05cc4ed01711c3e1e0881c8dc3095454246c38132026c1ca46958cd2308233dc68d1a361792335c68b1349102e1ae86950e850976033825d0cd6102c3b7876d0a8a2a943968b59105a04e409f87050a5e168c28484610989165e2d586690baa165c2eb440b84ba1db412e8545154a1cb412a83ef16b2102c1a5466b84ba1dac4d3825d0cf61dac2a28aa50e5a2d644d7813f0272168c25e83ca8cb70f7c48d425d84ba019c2a5425d84ba24fc4958067122a0c742e68ca311c50bde28682f684bb09745bc45cd8a1a318a12ec7610e2a097449240c58b460314297459b8b5619842ea85d71b42315217bc2f70e1d165e6d081959be60654323454b8ef6283224dc77b0a1a2f7a223c971121a23d419188dc86531bc437786670d850c8e16b8c7882bb0a54108821303262ef40df83b904a6166a033c06702ba0ca43ab8545154a06ac12a832307de0d2c42d81390eae2c9439686330a5d103e06388de8653019c0ae83290eda151455280b70e5a19a450d840b827204fc1e5852f0936168a1f7caa50a8a29ac42289e50906379c54e432980ce057419483ef0d8a019c0ae86290eda15142848aa5088e2824650872c87df019c0ae83ef0653188c176876d0a8a152c19443ef80ce0fbc30e87f887df057403386290ed61b842a283230e590cce4ea8952865327dc32d8a26843322cc4c2415d8432019c0ae8d4b0c3217343b0859713ee0ca449588fd122a0c2c49f831d07dd0ca6199890f124a23dc19483ef98d6237a199c7610e9a0d241c089f104f21ac42218333183a2b04006880b18d62012185c74d0d621dca12ec7510e9a28b4582415d9a96019c12e859702ba0d243b083550e9a0fbc311830b12f223f448a877315aa1ac46ba430b861625d449088f31216317c49a430b88161c54474891906162402205c92711f2244443d893a87df1a1c3b186870e2a) (q (ReplayFast.packedGroup 6 0xee01d803d0bed095e20b845c8487129c251847e83bb00440078aa88337245c47f88e5064625ea0c8cbfd14e205f4008800f007a06420ccc9ed0d5e003a0c8ccf11ba506062fa81dd032e181c5df41638bf6374c0cb860682bb17dc4de85f2821f129c25185f281bb17d425585f6818b0fa45f44007800e159c12e80b786f20d22025c7770c3e0bda004c0710a8630aa003c0070ac609742418d5b000e158c12e84c709062b02003c6fb02ba002464380068013001c28480090eee2892004c009000e14241bb8375150a031406e810f1be2159405b837706ea37c415084251582118402586f3099e364c15d8afd0456298c0cf410f800e031406e8509150a00241ba83770c2e356c15085ab084a314c087864b0cda2c0c0c08163196506062b284611421058e00788ab046a00642738ab6821f16ac2eb8afd10ce1ae2062c0070a122a14004837506ee21cc4fb82ef0eda37c42b2804b016f35d405b89851326250447f82e5156d02de6ba87110bdd012e56086f31b2629a432585ef0e22278a004c009000e1424542804b011a031406e810f131a369c05b85a701d902de0878d750a122a1415082cd038602da087c08d01220a8411484250632048c55e8a8701110376284876d0a8a1cc41a28be9097e058a062c2a113ee0bbc3b682c5058e310c0e180dd164210946ba898d1b4e02de2f2893712fe2adc47a404b8a122a14150804b016e090c6f8856509722ff407684c5059a046c10281e303320d4c2cf819b0b962c3a05bc76d090628ac2b2856905320fac00785bb161d012e2848a85054227dc177876d058a0b1c12181e3033203741de819b0236297c0c08d5a8013001c2848617016e043c0c8804b0e0a095c048808d018a2c342ca858b041a002212bc10f000e02dc121825717fa15940064257816e090c28485eb01da131442b82050a3e149425c859e848715a41f74191800e1424542410f90e6001a068cb0308ce0642004ca49021e0a9c11283110632002408d8a5f0bad031604885ab0452031413b80d1021e086e1548a4281a3034436e410f97e20f9404440c5845216ac33b82a90189034615380091081031611485ab13da19245f883c1011102de2a280b68013219c36b89ca800f1bec0ae80c506c6001c06280090122023408780d0832308941848d6d0a6103461748371143a2ff40764009800e03143bb8cbd00120a8417489f7143a0b140158a6080131ddc30f800905ee0132062c0c5000e1ddc068827304f209dc14b40d1818a0dd410d80c50122108c00380d10eee06442c2870504ce034428a80070eee27dc12b87088323086c06280910846001c53b80d10eee0644133808d012229dc3bb82a113ee0fac32e8a79059a09bc13483110632090c37642678452223c1d383ed103e048c19941918dde1b9c1338289074e33543418a5f08fa121c18881910dea1bdc1538304874f19944d983f30236325c1994297854227dc166802b0631086e0628375052e03140488423000e03445fe821b1a120ccc0038a7701a214543bb89f71a9a166a10dc08d0eee0e9c581821b05121bb437089ba852f031414b8006866727b42218088852f023453b8777054227dc1ba8bfd01da0b34137826906220c6437482438236297a062c00714ee034428a86750b06090c36d877713ee0fbc2cd8589094e031429a8711066625ea121c00701a2145433a858314ee1ddc15089f707de162425e83f10dda0a5c126806d04860f221f8c4bd14ee0fbc3bb89f705421b6466a883914be0f260c4831719de148428f83f1161e0f2421043a7874e14342ce4839970e20f400b800f08420fc236cc8ad136519d62a985650ad2217c4078a8b115d160e0038a7701a214542c1859b0eee0fbc2c484bd197e1a746a6459b92f2245447e832311c516264058235033a0c8c61c4583800e1ddc4fb4515800e1ddc5a643c396062ec21d3c5a3040a0624296813f17010346003861114ee1ddc4fb8a7b0e0a1c1c2cd83a70aca15a42c188c706ea0fac2f583c315fe03421f5c0b910ad0f0e1508b0f0bd616b4091851507350e9e003877714f627dc3088a7707de0e9c04884bd197e129c06285430a8e2c0c33a86f104962d0c41c83c307d50e9e0038a7707de18443bb8a7b0b3627dc1d3837505fe363a1d3cbfd0bd603b442b40078df6001c0aec15d074e24021b8c77b192a0d8c1748589076e1dbc1348e04800f0dc42b280070a36151458182a114d6333234bc5ab0446295432345d98a1a34043148704800f17646ad85d906e21a5c3b687310e5a27dc5f4847d073629e415085690aca1b642988303058e001c12b45d985420dc42b28425106a29ac2ec8b1d0b722eba41ac76d14551b6626684cf0172215c17f88348d2f02dc34b8d5a8a2b119c6668514816f1db405b87308d2f16ac2ecc3710ad215941508b0f18a610942928aba86e3120c1b88d5a85eb17642ea847d00e5042617a81870a1a04221b8cac70906283c34b86d90a862c0c5fb87b115a20d9c1b28df1159a1bcc2dc8370959b2b341104ad196061ec436e85cb06e11a5e2418a0f158e1dec106838b16420d8c1748a0d0d2e18a2507ca0f158d28461c5820d0b562bf4508852e86e32c842db84630716150c1f9888708860dc42114ac789062b1c6ad43bd85420c641128197098a0ef43b74ac78542120c36c84251582) (ReplayFast.packedGroup 6 0x23f413e82eb0426082c02481c31542254223dc45d0d6202442b3857d0161117623086b10ace27cc6c98be10a66327c3d143498eb61d9406782e50692108e49387151321103e00885988693033c14f875b05ca1da41a4893f07ef1c5448c429f8ace0e6c19984c7053e03ac0ee43498ace033c3ad82e5073e1c542b3875b05ca0e7c1cd83331306257c4ef875b111a23241a4835705020fc662d891486931a8434383810296159c39c8513140617942f183f703860fd427184a301a60d221e5cd2704ae1b321cfc39b066624ac48e892315f20e7c350868707960b5448043cb95f2052c45088651046349450184210ca61c8c211439f9142219439c83550eaa1a1c3598af90296280c2f2826109750cce5ba837f09890b962b3844508f50a7e2b38a290e7e13f42c9838b083d095e23a847709a9033e4c480cf17760a7a088c163118d03b62b3851102c622aa067c0cf0ace2ac2067c29f0222033c5dd8333098e159c09080ed03b904d62b3839f026903b62b3849e819f0a7c38f80cf1b01018e0318b5b0d99033e3b4829f019e095c4be893908ba256c3b289870ed224e445e883f091a159c39c851301da193432a86530c120f2c3cc87830fbe1eac4e882e50d0e1c341f143cb9272301c48740ed811e159c1bc89d105422ff434385e5156e070c47b87f7059a0bac07642e595162bcc0ac856084af033c35a856713a1033e3b281110ace033c35e840f118d033e088829f118e1c7c2b3837d17fa095c090876913ae2c3c06782e50b910a7e28f898b07e204442b3829f0796216c68a88c687970fc40888a090ace1d442a28763094e35941818aa4853f0fc42a281110ace065c14f800d154a205c29789e507950fc62b387510a8a059c6b989e50b910a7e2b381970ea215140888623053e0fc224fc37913a2129c255849f1c0515f62b3875506aa24ac20688fd18be24522bdcc070e0514962b3876304f21d42088c56702220dfc3a845159b1a2e121cbc6b70e99044608889888667131c2b3852d0666164c27941118eb604444c587d711be03dc48741118eb604446c0434b8696244a088c567101a09dc139868706fe14543b48765054222ec3fb82cd06320c6c16780d3022221dc4ad825909ca285c487897d09c6354445e839711ee054c63a899a8a3f1d6c4c545158ace307a0b1c57d168102c62d88b75098a0e042308b9d0162058a20ec3c50839143e2d485fd0be5077600681dc8937126c26a44c596ea1aac2d883811145128e1c58afb088511ee1bc8c0f14e22822233c93908bb0b54487443d956e2a6c5194423814a0e32210cc69142e1b3c3668d270149103e1be8754881b07645af43f3806a00c4272887087e335ac68343ef929e0f7c4bb43ed8c2602943c3831f07190116143804487d717fc2d4815c879300c43da43c38cd21f4c34a43bd969213621d7c94d150625d2199c3330a65076e1bf81db05460b321d5c2eb00920a321d3c89d191a22621cdc6b310190dc61bf8d30869334cc166433389460f1423d4305878a2ed217bc5b50be90a4620683ce830b061410b428992e2251c525895684df286c039873504a2175a134c2910426094c37542578b6616d404342218b66095c008421b83ae2d7a015c02b0599066616888d0806f00340088036832f15ec51841918d5e29b20b1c6ad044103460ec82ed13b62d8a05bc6af0c91002605b80070012058c2d985b50b620344090816f0321034600381630b6216d42d986f501a20d8c174815f144e048c11740d1800e058c2d885b30dea00242b288b70246003454f8123001a065c1ba82e50436333406841978eda15145f489e5073506460468087055208ba0b1c0090ad2058c004856506e1058e004800702c618140c0819114fe003c0b7816d16c10646003800902c618140c081910d322fec2b4826705ee2efa0c8c0070012058c2f886050302099c0c8803b001a066410d41918c0a060400886a504d21ddc13786ee830312a425685f282c7002400381910ba2065c00b82a71aae2db42928305011a05bc4f486bf030233ac0b14197800e065c2e88b0f099a20d41d54197832200240038b0f0dee1334263852505120c14046816f063227a40cb86bf19d90c1600782250632099c13c860b083a230a144cb0f032200240038d37051218342ff85690532003445588a313be08d400c8687087a2ada117c22f06310bde35782290c92086c231803c84d309b413485f484df16142c58704833309bc13985f48323002400383af161e077c6c940098906001c00485b11ab5033e2e58b028013001c0048abf052e118435687f11b262c0c2954009800e00243028777019e064400b8a7f001e048423d84c70e0a142420e8aa68323001c004860505122c3a084c5910e09033e3bb86050d322fec0848be10786131c06741098446199c32140cf8e0a142420e40098906356c003800905fe29c40cc400989062c9c00381910bfe1834241800917c201b417b8349019e0c1419986af198604242c44349841a1ec400686e102f90cce18286870d5e277c4558011046a10f455b8018860b222c23188868323120c003828900122f84182826717fa064401d866d08c600443578886860b001c14482f78a1e1fd404342e580de2eaa15dc40f121d0a5e23086ad13e50a2626684cf0075099e0ae889f13e217d212eca9f1165))) (q (q (ReplayFast.packedGroup 6 0x22400c4119823214c2179c53912dd0bc63ba884507650b962d88cb08483142c0248450846b0fac2ce42178e321c6c4a08037126507761788a1e834700642b88a34833b068c50d854f068a1cc20cdc5ab0cd21cb42ea8485147d042627f8b0082070e0400c41018e62153c528409f863a220c4fa403d8eda198c050854d0a9e151439789bf049a091c04f869d0d3e1a6401e820b02020ca430f861105de2f2c0cd41018eda1b6c084409f8c8a20c437683cd097a119201ec76d014226fc331872f048e151434d8d150356190c322854d0b6e1192012c0250e8500b614382dd03d5009638b868912d1006e5ee83c70bed0066222800d8e96003422e88aa801f0abc2e185c5056604bc120844c801b00640ce801b115e231c2d880250022003c00687190e2e20043fd83c3037615141a18c408033231c006889b001e004455c801b115e00b41728217004a08d416f87ed0fb6040c407803d013e154c208885f1a4a156c080869900322adc5f283cb10fe320a01ec00f0022003400d88af118e226c01e86871851040e0128235118e1c7c00d88af0022003c00687ed0fb60f7c08186870d32006438b89d5156e193c32881311371040e4638101803622bc006889b001e004401e8c2880370044007800d1572226c1798cb3090622ac0168011001a003c172802509060bcc65985df1572226c46387110e2e1c6442687fb10020a8400d885f098e0b3456b81dd1386154c3a186870d12103c3318cc7061a116c29382f917d20c5c0818101044637da00dc2f31966006c545873b1495006e40785df05e60b94006800f002232cc38b87fb00361c644008711109a009424188c70a8a10f4331877109861cdc1a18a9c887b003c008800d05e632cc388884d0e2e1fec2a282e5042e009411a848311560064344843c89070034007801105e6120c659449f8cd216ac62b4025804a11161798cb28417082c0d14025804a1d2a016c35506b62cac4004025801e003400884450032009401e8ab9113600b44638c29115e1a2404f87190aa61c5c40087fb0542127c5c4829d17c1127e2a287390706003c008800d007a226c61488af0d12027c2a98b390e6a20b433886ba805b003c0068011088a1c7c1728217004a22ac39c803d0fda1f6c0168ab911361a1c35f86c10e32027c1ee88010aa61c5c61c880705421fec16a82cd0a8a2ce439a864b0af51116008800f001a1c64222409f8e722ae444d8da5013e1d0a241c7110e2e1c6442687fb118e20043ba83410c561cca228c4c30c421142012cab91136120c0128cb289071ce446380931be1082e414820a85cb0bcc659800f001a004417280191572226c273871910020a8416683550e2e1d0c3fd87110aa6120c42642f3806e1f84007800d0022282438d880085cb0044007800d18720b943bc8cbd100e2834179861d046a32bc40742e58eee003c008800d098a127c17684a3101630e401e84bb05ca162225dca89000e1f840078011001a14d429c84bb1099131661c88ab0946202c1698011001e00343af8577100233244268a890a6a12ee05088c689470bbc4fc849f8022003c0068a2705422a8a23dc06d04462cea22ec093118d111653b8800887f1d343a78571087d108e2a9856d1bb9104627e8a22841321ac4098208881b13c40b6815c80770f7420c81d90c0616a406e840d11ba00ec1518b61100a12ba1fbc59d0b4a0fae0a08188875b1b840a385b707590f0637081470b6e176c1d6c48507820eb4039439f81fe21521b9c8b1006e23321a5c41115710d2629c8966866725441ef8978861714e449f42e58a1e1a8c1f542e383aa13a215fcccd15260c4a14fc71712cd087e2218ab5193d084e32782e284171cc433889be827b039409e41e783420ada0d8c5c30d9e18c411b81e70361068e397872d068626fa0cbc60d0e0d06162d8860d01a105ae0398a1b16c9059e37a86f7079d058e01b801a81830b6c06041358b5218042ea4111894212b42d240ed85da1c2c00340cf8d621aac20f40b18b9e32da053cd210561019e31a897a806f00dc2b38761000e065c1cb8821022100de067803700ce1ac422e87630345019e01b80670ace033c3a687510d66087a033c03700ce033c2b38333053e0d2a033c037019e11140c24037819e159c0538a35019e029c01b8567145a058c3a6869b081d00de06780a70ace2c4c0338037145a03b2033c567098e2e1428a81dd02d6059c0334037806e0b9405885670e2a0e7a058c5670615019e514873f0a6613f415f40378ace1aa42928751026a103c01b8093115500de1c285670ec6151429286ab0ea20d540588067026a2be40078c39006e0c7416a82c113a61894519838d034208d413e8690826b15143b187471ae502c63158b390e6d029e06787650eb60d2422e8423019e0d2422e8769026a0fdc0678349026a1c54067834908ba159c3b2875b026a02c4033890105aa033c1a4813508ba159c3588c0f06aa1184480832f055e0ac467f8a33071a1f140d080bf02e623a413e82eb0426082c02482c3184a029c40e40b1812211742b386b1181e0d54058840d0e2a23a41b98900826b1da422e84610eb61d9449f847b093e04d42c98e02893f127c3ad8769127e0b5448a449f8eb61d943b4845d0ace303c49f847b1306257c033892b06aa245418e8ca3055e317c62d88e30342) (ReplayFast.packedGroup 6 0x4ee09d8a55023619b458185690aca00640ff8463039e11120ffc1e71a6e14c20f3c9e919a627ca09dca55023604ec4f483cd028e14bc0a2c46105fd04ee52a811b07d6073c336820d0276021c3708145099e097209dc20d1b261184299813b024601cc22a8086839f0a9c15441bf8e6a177418d81e68333006435688a6831313f452e418186c60d04429872f09120ecc1d88141049e01ca0b0c3e5010d04f64c88713162200dc4b440df81be323a06ec26701ba06041618c9a822318341768110823f047c517411199822a0412581be82130bb438540b5816a00dc0048d86816b0a3c03780b90eae02d4084811118361492088c28f06f201ba084c75114620e5c07ec37d003102e65d9898a816b01bc147803d0eae023e150837915621d3c25680fd0d7a2e3c13988bb06320d1405a812680df0a7c4c6404f80de114437b82ef011e294c027408f8a0e132c177813c80df13fc64a836d09961324228806f017215bc2b581110212023a088c06f0ad615bc00c80b908a21bdc08881cf155d0446037856b0ade02e427f84cb099211440928111007a18443bb829d05fe06240ff871504990446037856b0ade13fc0b08629068e04420b0c06f0ad615bc05c84eb0996132422886f31ba6334c5b0411186da02e426584c908a2023e6a582ff053901be27f836d098e1144047819900de058417f841b057a1db458f406f8c0a11440ef84ff0dee2d8416284ef01d61bfc23f806f0222128411a41618c0a11440ef84ff0dee02440b086ff059213bc075847f04f200620b0c06f02c22dda0ccc36d098e042458f408f811e1db4263836d163d049609288d70332234a092c12505ae0b4c475412592060b74473408f89fe132438482ed011e0af427c80eb040a01bc01e836d09fe1c2417687050992023c27c80eb057a081403786110032131c22886f70de6049403681c117862b84113818903fe0ee42fc41ff922a23f41918978831307fc46a4125831204942d284c10aa101be5bb806f0311081627f836d0dee0e942d08205193a1cc41cc43b98a721c444b743a589fe1c141b684c70dee0e940c485a5097a120431483470aa10e962a7813b028e0e661898d4a811f107c24e808f07ed0db6228836d0ec213fc2b6874d183a12ac15ec2bd09f1089e228822708b90db626584c906da16042bf80b905390db63b0875086a31ac43598018868f0d1c33f8a1b0cfa00f43b689bf0e6204fc67385a0868f1bcc264876d1a161cbc2a689bf04a231b2194c76d093d0ba60e98a00840316c41388c45083a02da0ffc8db11a22f6443d88d2807b00f417482010ed607fc397872d0a9a21120ffc6790dc621144e083b8807b00f4100876b168e07fc53789e1020507fe01e876b168e149204fc16d186900f6100861d007a187c0ff8a77068d00f6100861f03fe1dac1948a59007a242c479893511b60b4453b809f049900f6100861f0ed60ca452c83df007a239c54a88d0807b0ca4657876b00790ca619482010c3a187c0ff876b06da0d4448b897b11fe019c562436d92c623c4484832313ee23621a8ca770402181430f81ff0ed60d442ab89f71516111a01ec90f09fe00f4384435192ae2474483893110f623ba1a3c947120a246c476887b125d0ca61008605000d0936480892118f223a20fccd1503f22d1c08142018ed61c14286876b0e0e0b3c4d3824d0cc607fc100429392660d6c48f40bd817a021a0fcc1f90a4a2122073c74f02de1d3201cc0e700710a3e492871b12cd09363b5872d0e5e051c382854d00e609342c886f083ff1dac3088673051e1c1c396872f028e09341d28073090a12045a181ff15390a3e33986110ed61bc438285910e59047e281860b08263184256832880df2ddc0378141159504164738bcd059e0b6c082877511fa1da408f410591a2061c082828f076e0ecc147824d19ee3194149874f11fd0a4e14787190ede23a2147c36f06c623fc38c88e8820b23440c38105051e23f4149807100da154401b811e85270a3c47e8b030e2623c2147c293137d047e38888fe820b061c147811f068e00641b680e107660edc12683990a16013c0828143186e0d421ccc18714b631da1a3c187097a168c2b282f18ae22c7a08fc187051e15841498019097a168c25284ad023e0ecc17883410cf2159a149c3470525047e5a987370732047a2b3cc4711ed15860c3836d05e2153433c872c851f0a3c63d408394ca020c2b880188a4f024c4b9449f893e149a2adc669134630ea21ac435101114962b8852489a3134440a45278b5619a4502872d028e01cc12883c118d9127e337872d13ca121424f45258ae60062154c2a9010d147e0b680188a2b0bac686450f8e1e129c32144f1845616ac2ea84a30e1e22fa274c69d0d3e0062273c2d116110ade3b689f68267114456440c1818e194426c80c705b6009c2df80c1056e04cc66e44c58d16163436644bb8f0a0f5c3c344a38de6120e32184a70c8d11f63568ba488bb1bcc26484c70c86192423e846488a3132c2648086889b05bc00c444586ea353a048c08f01220e0a21ec76d135d103e4d58c2e836323e432881b08337066c4c6440d8b020062106c38b041a021a1f5c4cd14290f361158cb8879716cc20c83c789e615ac194c4f7081a13ca0aec18102b90c36357801881170d9c00c4089899e1334043c0870116)) (q (ReplayFast.packedGroup 6 0x15146a58037131a0a842a38b030d2e088c2908461081e0c6208fc12113b104661b28df308b62b7a022c1ad05b22cd43ce87990faa1e4c0228338819b02240a381430232118c05e40bb81ca0b345b081e10032140422882ee805300a430b854a8163047c2098aa708a100a601480b10176002405c40bb861e0ca2058c8730052185c2d5841f000e002410280b1069a02ec09a80cd0112219c0db819507d2190c03985290a3a1abc0a4817b0331107e0148b1e883b16ac34a866910ce175420dc50f0c8d00a630b8028881f04741f8c37700310ee60e786f8865326341f8897b06520ee46a5440d80122c621f8c98d11fe0fc44cc83b70126002c4a0840190f6245a1f8c71f07e10fde41883cc87e30ee45bc43d38c86191c253846487972f0c36043c386220ddc1ba80188773002458f430b99820c2c0ec82ed15021bd4162824b173d0ede3b6820a876717fc5ed43b18d32190a1d2c3a5153e14b429884a500310e9609089dc8747183c540439f8c1e28da1ccc9e913da0a5c090830c872f0ffc497437180e219f444b40fd8a4a03f21b6c99912f6019c57343478d1a19aa126c761049a02d21a0c74d168a1492073cd1701ce2d1400c4323818e236214ecc1b05390c3e38c800a8617183451b40fd81fa1d42177c56f13690b762f382630bc50b5e05a8988858715fc20642bd8eca2d3c292874c856f15ac2b780188547292c4be42858af215d400c415d851e13da071c2eb0509037e14784f709e6038c06f815c851f1bcc4cf8450850b03942078c2f0832035a11ac3d11771089e2928752802b00540b28012802b37f40b2801483d3017423b846f050a171c65341dd8a0226720c2c1870efa0772088c4d709aa272466f40b1840a07a405885d681a3183406881850b9a0a8c08841e98b62089a0c2c113030906ae06b87f28223013408840ad830e0b9c1db400b815a002c0b8c235051d02b64958d4b006e273a005c00b034624b2005c00b015a002c0f48bca8017024c3348921034624b45e5817112521db415b88d5000e2404005865b152905c648c81a3125a2f2c33489210356240416a817083570e8c29a871f1046228415e81310b8a1704325823f13721c5c0d5892c857b134c48082c305aa0af2161c71f05860ac438b831b125a1d6c08042c39256029c41188a1123e00dc2a28d87058624845e88171137206bc5aa85c482e300dc6c385450586248449680a71142219426b89c909aa126c0b8831b0b86192c0568736814f032405340ad89da2f2c2a287191a1624a448087391b0e1dd448c82d505ae24843b88927180e23e441188a110ca1c5c388857b0c9e02b44dc8aad09350b5e2a282c38b560f0c5b78c40857b024c48c42a983b2044c16641b9837226fa152c56f01c6104211ac0371b0d068e3ad81a304690a762928750850b170c2e081a70975093e2808bf4845b10a426a41b180ba06c2047c037011d088601b839e80c300dc03041db8546294a0b0cae9039d049e26483ca82471334110411d85421112089cd1d01af0a8c06b4087823a021a074c0e9010d03be0918086816702cc04340d7854a021a00ac015024d004e009812681ab0c2c49940cb8cd219844c8824f1306035406580d7040a192c58f80ef0d9e044c1aa856d16e5044e33486611322093c32580d50d9e1a1c0658669132a24fc2b689d107e224aa077c669040a2c7c0778669040a25b42b682a881df19a449f866113220a1c47e8205163e25b42d5871b0bc6179449583f5038615b427986f708a206d411940d78cd2081458f84fd0cd219844c8893f040a25b4464888d10962954094864b12a231fc077856d01ad03be34386b30d621b3436780190966052c05240d78cd22654102896d0cc226444a88c7f127e2324446884b14aa04a432587550a02238c17080d70d9a1b3c25980a502ea245406383d31529035e334893f132a238c170835501de05d406b838e81df19a433089910d160d5449f88c9111a212c52a8129014a0e3406bc66906f224fc495831d1229035633480cb040a03543b48b1e81ab2c7c6628a570459032e33486611322260c102896d12be295438b8999111a04a432589ff0196138c2a985590a220af449f40cb8cd208144b680cb17820de414e40cb8cd2257c06588e301aa035c069820512da260c4ff8661132223244468a550252192c38b899902261b3436781611496178c26f80ee82c3096414085250a2224fa077c9a50f1a1ee43f580ee8227260c4ff88c9111a1a1c3468b73087e26943c685530a4a108c3b485870b161ee43f58a8b09c2076c49f83f501de2cc447e861b06e21124152816081df12dc235846f0a2e1c6c08940cb8cd208144b6824f132a198452a80cb0e2e2664041c769145a020a065c1830252192c49f80ef12be26444c188c9111a212c2de89ff0e2e266416184e31516377427080d30a16100414288fd061e2cc43468d27096e0b5c3f48157029e0364065428580922682065c7dd0f5a1e1c1f1828509b20e4c16a80ca85af138c4d287b50fba30cc26c84d70a6e0f8a161c9ff111a154c2ac82bd88420aa634389d1053b1c6c49542678e32247a127c669040a093c58f425d817e034c085424f8ec2093612681a3945a0e040d1424d8ec208d63a8874f0d661492113cc53189a021a0c8c1910331081601b86690276352a0ffc1b51bd9) (ReplayFast.packedGroup 6 0x313c44687130fae21d2014c9ef10ca00a438c8890805300a46428871009e2224567841510f900a66428871159e21f401780350ada024443680290c0601da014cacf10fa3214438856d0122218404b841900521bcc22881d30bea033c4404029959e21f404b84190ada0244436802901322162014c56d0a0213d4014825b0d6e075c17b4099959e21f406384d907be21e42d4803b0702037204bcacf10fa15b4048886d051e13cc2808859018e13641ef83dd10f10246209860f051e26a203cc60f0826141406f404f809e0fca03bcc2310f101d601780351845013e567887d005e00d4027887900ee305403a4077849a1db44488711111901d6611886c809f2b3c43e85a90bfe01d4058804f00ee1c041778127078e03743fc80d70bea0b34661888080ef2b3c43e84ff140d01d6567887d09fe319a032c2d910c1015617581da809b216443082db006300bc0188ca8808f02441c18279040100f600589cf0e3625b2014c2c317d50076003801d18e2011a003c03d118a00a400388b1007a23141268717119900a60148899007a231430682ed021207640cb850d0ef614243bb804d15660a6c136830a80a71bcc22881930bad006e379801a80a31d9415e8b4f0d4e03f201ec051007a2302028c051114a227404f86c3063a22840688a77119100f602888a5113a027c06888c9013a00f2028c07900ee01d402a805100a6019415088a10e2a03b2032c0ad119a025c1b18064812f227404f8097013a230204bc0291132025c04c8185112a031c07d40ad805222643b482e30a4a0da457688a10e2a232204ec09d18d1027e04f889505b6227204fc0291132227416a88a5030e027c4608c690d0e0274466876906de0a2c113409d8d0e00a444c8097013a1a2445e88b903b216c42fd8a3707ea183c61f409f913a0b54452802911321df40c280ad06c60194466403d919a068c45e4029807a00a404f8bc4805300a401e409f807a29dc032c719114100f601e88c900ca2304466809b8eb207e201ec89d00ca2304466803d118a026c04b82d90e2a07c445081c306f20a8416680d1114a1d9c04f836880cb233401e88c50136027409288c9113a33ec0328715116a070c45088bd0b560de415086d30daa0b34343864b0c8619044e88229094a147a092c8cd007a231404e875b024a229416f86c306362ccc397412580a6015403a807700f20144092403d807a0662014c8c1005201d403b805300f2014402a8cab119d03b609288c8807b01d403b805300f2014402a8029119e03b4464803d19562302092c0930f2d03b607688c100ea01dc029807900a2015401488cf013602743698689033103b607688a50ef200a404c889d13d622a432c8bd7112a031c53340ed913a0b44068c32f0d8500a603c807700ea015402880530f2e0344464809b00f201dc03a805500a202740298125118200a46528aaa805300a406888c901da16c42eb82050e2622c2032c09b012e0192092c029113a01e403b807500aa01440298bff155604940e181ad0136025c0f6412581da0b92014c5b103ca01e403b807500aa0144029886700522aac0de81c10326094c09283b11181049606888c901da16c404d809d0c9a0582014c1e510ce22740768029024a0dac4604125913a07944338029034203b42d8809b013a049446283b317de192c0b0c5f50d0e1b42014c1a10ba6049446285b103ca058401b8647005236820b0c5b10c86191c356870e824b0b6460b40d183ca03b406888b50b6219a42ea8695083a219c2898b9d0c86191c1b986af08f21c6400c88a10a8a15a40b08749076903460768125118a05ec16780d082f716f40cd41258b7a218a076c1e5033e03b40bd88c501261db44fb812482f705ec0cf40ed9192067c07688c502f70b6444e40ed80a6015403a807700f201440768aab01360274302817a8443091c4df419f81da066e0f283a681db03b42fe88c10bfe23142d8809b012e227416c81f103862044634411f8b6217ec66182c881db0fd430088a9012e0274218407183422882030c71f16f2353458f819b00e204640e780ed117e08840308b0280e31c7c5bc8d4d03362c7c08f864b040a25ec03882a70b7208ac12485c30342067c0e1832910621a1c4de86ad067317944c2432983861b741e6889f0a520a5c4f9872713090926102897b04920d8c36e4249845616e432586e11062332c4de83db108101c638f8b1f1a9a08145bc819b13662c9c038833d13ce0c1c21280ee80e31c7c5938b1f1a9a08145bc819b13660924150807117c20a641148365062101c603886368493073c07783170492279a0cdcb1f0a8e046c19f83cd164e0ce2030c33d00c1047e2b4836714e104662db846301fe371458140ed88b603b45fb80730232047c5d3806081db16dc2dc80ef0dea18fc22d8bf7062d012e0258509065210f44cc80ed1631012e48b804b065218640cd85cd11c9066e1a0877b1282012c0cd899905a61034664892c8683012c53d832883370ca430c876d033503463b6870680970ca402580d11319012e03383290682012c1a6c8e5152a245a1a0c95312f6264c1a085d9122e324c47243418eda0db2110c8bf04410ce629883a508c6073a14ac765042b1a6c1a041b7842a106a0ccc24d119905ee65288c0815b0b6416d8899112a0a541b780ac81a316c40684149806e)))) (q (q (q (ReplayFast.packedGroup 6 0x247c1508967015a01ae0358962815b08a42d5867680ff25bc5168966807f00fc4b281e112aa154c4b486891496063c49985e309c6100c2f2840b057201fc11c87eb015a000461981a909ae13645f28473096d02b6201883301c602b40c68adb121100fe388896d12d207844aa8025001a154c12586f30dee00fc27084e307ea034c19b85f2807f1bdc379818f126600940f481c103c22554006855311e20a1c38c891f12ce27b410585870b1e138427183f501a617ec0e18ac303d60b1c01f81a112120be40d6810712c6156c059424b8e32247c26d896683c315b44b78b1703c209260c7893312120194123ca77123d07862b6896f04ce25a42b6896f056e009415081e1059a091c00a41e18386078451c8964848f08a44b34025804a0dfc4b7826706ea00960b78355031e14943f08b57094a12a4012896914ee2c7a012c18f12660bec0068553004a08e60c7893303d30704037896a804b1b140e0896b12de20cc0128967163e1c444b28c290b62070c0ec864111e2192c4168669166228cc09489630472170456a846d016100362568249001a091c4b741159212019448f400d97962c5c006820b12cd00360c78933038225ac006806f85aa2422006c745163e1dc44b4896f053e07a425682a1022a01bc360800d11e216c40b4816d165a27a437282cd06361cac48485ed055e175c0d68962849309e422642478a4a1acc4b3421b972e0f4a0fcc27903e305bc2568018831f259c0c7809312d9063e38f818f163d022e1b2808a836f1c7c58f418f8106259a095c12b1211053615b824e825707044b582d503f224ca04fc2a111e20c8c1758bb7175a25544b286890bca1a4c04f401586220c641a28014822b0a841398277023a0c440f882cc80df1b1415084ad00de04543608273023a34c40f88310822b12b40ec86af0a3e0b32055c75b03462b9404787510d6e1492032c38505f61c544b68065052625bc0d18966813f06340d44065838225ac54781a10e2a25b416a831d0562086c17d8d55071e0e3462f88f1050205c403289630b561a543348c3b0c06186c4b28945013e06dc17e409f8256053405581150f7a1ee403c819107f90196095831d1066069c032818f05fa053405581150f761ef43db809f00ea06141eb85c080cb20cc3e887af00ca08de0c2823387c21702117c05902f1086e10d8968844f1b4c367823f08e2013210dc71512da1c6404d896e842708bc4e741f98e3e2ecc0e4c083163d028e29e84d508ea0692035c1c112d619344aa8715123e072432b871f0146084c55b84d709aa170c3438b1f07b201ac4e885531865028e32680a3065e2422051c1c112d61ca42e1890905aa028a0e4c53f1a42350a031c27f00c506ce4c2803712c906c64b1803712f5065e153823282ff01dc5e340d591e200dc47f40a38e3e14f429f872117662c7c38a891f045e04f40e0896b044e0c8c0bf876901aa072426982c111e217044b180a3196a086c0d8819e814714fc29e8833032e028c34581b3046e2a5c0a881f8836720cc29e853f01461a2c4b181a111e201343c880990086054413e86cb0866251430d80490d2105461c681510729028e05185e5009e06340d941c990661a1c35586b30d6232d400c85e302961b34367848f014905fe38f822f027a2c7c5d987210a6a072434386b30d62149400c817f149a1b32117c71f163e2ecc3b2869b039103de0e080f712d5089e39282b084270b7c14382130e4a0e32109c2130e422ada109c2df050e084c0a88395065e14e4484421384ca0d5429c821300ee1f6438a871106c1084e38f84990d161a3c24b8cb505e613841a48b750ada2552042c04d010906e65f48c4103721a52107c05508a1074643f823d0b8504361078644816b05fc070810c80130024126830f0095002612680090169064e0e8819283f307e40bc420f88c20062100c07f0fd507e603c87c280bf12dc02f87ea83e304e400a40458186032402241ef823a00620f6cad90d8e2a0a0f4cbd5179624b20edc20f049608420ebc2eb1725074e080896683932b9458f41c1849a02d602580b5163e0edc5e541bd8b522c3a0d8cb1f06f200f20b3c167039d06a604b87cb0395067e29287548337192c0cc8d7482070dfc08141998b72191a066cc4112cd0236090808d199a0c4c11780cd06a5065e3468548832708ac0e4409d811203bc2984045813a00d2003c007008900a6014800703d104460038029022106460148007068d061e00381b0818300a400380c0830b001c109417b8052001c4124161800e00a40d4400f800e003a092c007005218ba084c02907d903f60038029093503b6014842081c7001c1e440058052001206fc00717f1037600387fe814b00a400380a480b7001c014805a81a3001c4dc40cf800e00a421d40b1800e0cea035c029000e01aa011c0070052008a056c0071335027e0148788813b00a43c040998052001c4d240978052001c3d24091800e00a43d0407f8052001c3c640798052001c3cd40778052001c03f4075800e1e2a032c0070f39017e003805e809f001c3cc404d800e1e1a01ac0070f0500ce30785b1032100c623e830c805f005427b4029809e2224026802910ba2b3c43e83f300f221b403a88790c06038a014c3f3009e22240328acf10fa00cc01781ef03422184648803110b200a44348ac3110a) (ReplayFast.packedGroup 6 0x94c11d81c3113e051e14b8a39130504ae0a080371a9604ac077852113e504ae2a380371a9604ac11585b907ed04ae044812b006e07bc6a54141806e352c0a0812f099a118c2db8535160613541e88333043e0a444c1414187d600dc6a58141193e2c0a0a0cb0305320464111825504f20c52097c1210236133423185b702761a5c6f9807308aa0062045c0371a9604bc0a08089142614c4045845b08c6073c56f4141806e352c0a08363001200dc6a581cf132a0c4c48a831b058218544714141806e352c2db846307d6053c0b6808b02ae0042097c147025e02fc697412f811200dc6a58141006e352c150812e82af08a46f98489073904be01b8d4b029e022c1f5812f063208a4142412f828e02244af80371a9602f41f5814f01160c4c1d6812e829f15941f541478012022401b8d4b132a14c422d8463039e02f41d280bf06362fdc49f881b122905060e780bc825f02242a9851909c20fd42218167017904ae23085650a6504560248621006e130c28585250b4a16742298141090a154207bc717000903360e7863b077100be1118311062a1bd40e78dc5136e0f1401740b3828e0d4a051c5b9032d012e0258996810b191c32184a7078501be16a8b7c80d706b456a8b8b055e04bc0c2406593a22c7a012c5b90e810056228800d8456128a002c1c112d6063c499800d000a2424032891f002a009415089d106f210546448794804b00540c78933004a2424032891f0d8a0a841bc80ab00d625b200ac1c112d6063c499802512120b54032891f000a00344b7801500de259434480cd010a028c0b988d906462f4a037c06f002a25bc38881c112d6063c499890905aa00140068833082226a420980e508a223645448a95154e11cc059860112c503360378005002a13f44b78711031e24cc012890900ca247c00688330d12021446c8a89152a14d4239859f01a212c411840a389fa0a840c484f909ea0fd422885e905fe2712042c4fd0542093c0728451031213e417f83f5149e0b32037c1c112d6063c4998053121100564b787111212063c49981c112d60054029c2d5180d00564b68945031e24cc012890900ca247c15088330052258c0298085059a01bc00a408586aa0052014c8f9005101be0e0896b031e24cc48482d5000a034c07288d906460e2416040538382063c49980251212019448f82a1000a1b144b386690fe6014c6088450802b25b44a281c112d6063c49980251212019448f82a1000a0b5436288331aaa259c01489630cd21fcc228822b09e2128c60882ff002a0b32014c3df152a136426a80c300520342035c9670e2a247c002800d12ca1c444b789d10d0e0d4454883d4800b0014484401b8b862a0c11e805e800b006c4b68005038225ac4aa818f1266009441982d500ca247c692806f010a258c035819d0a9a19f43ad873512de0c6c696838f071a02942ae8095829e138a042c06f031e24cc0e0896b05aa001401289551a4a019400d883311f200d406884d509ae2a2401183df017e0c8c1578945000e1c7428588f11a5a0bac0eb8049021605cc069839309c61574052406f88d201ac5e8896280d7063c4998065123e006c4b68be90542259c62086690b56153c4df821b04461a5c22f83c2803706dc4b38025000a04ac0c789330662349400688330e2a247c4e883510296242405180f7010a33fa002c025031e24cc002896d00d616f40e08955031e24cc012806f007e1b14002877f12da003438a801b123e01f4140826504c21b4c36789d11a4e259c39086ab09aa259438685e9045a0f8c5bf84b6807f055c0ad84e28037006c002896d004a01bc36281c1031e1dfc38a873912aa1c84031817e803700144b681c1031e25ac49984d507a2259c2d58909034a02544014005831e01bc1aa875b12de0a4c1508005041626fa002c909031e01bc3ad896f052624cc1af835d0e3e08e441980cd06361cac1a18be9068a11a40028963041e00fa002c4690e3e255400285a909a22c3c00d86030c020dc44a283d11a92135409880990f8e1502002c5bd08d224240e0818f12660094362800d12ca1a24386811503ca0a1c63a8be5072a12c40b9859f000a109c316841d12cd00160c789331066251428588d9152a2e440024115921200944788a3d128a0fa425f861b037e0c8c2858af6803716a42eb816b0376076400d40cd8e6a192c066803f9212063c037875b12de0a4c499835f06ba08e41aa803f12c501be0e0896b031e24cc037818f126607844b681d303d226fc1a1811483d30d5400681e90ea225ba0f4c1d303d207844b6818f12660d54419835d06be0a4c5f38be912c62424234803f041f027c03f80b301fb03f426b409f826203242df82b2807f063c499802512aa20cc03185c3012206b404f803e83a707840e9896c83d307844b6818f126600941aa800d06360e1c0f489bf041e1d4c39786871719083e1aa818f12de0a4c150820b9712259a0f4c31b03c21cc44b641e18e3e00344e78ab1163d06be107824e804b00941098968804b00944b64107980e2f4403f80b309ae008c07e85c30656037a059c4d30d02034203fc4d50b8a06bc068403f89ae1a0426c8473180e00d2012c24912d10036006821312da00944b7800d0e32091a012c00d0eca08544b3400d807e25bc292818f126625a40f08025001a01fc3ad896d0e2a)) (q (ReplayFast.packedGroup 6 0x384023892e81c3012428580b50219011e1678bcd12060b6c46b811d1826076402380e10a2a05bc617837701ae1c5c49c81370009011e1678bcd120604746098939059e0b6c46b80ff084e04740ec804712320a845d68a75185e047c4498b5d1932105c4f98614808f24c40ec82fb0e2a24fc0238b630596035c0698cc319ea30a400283f50a8a0cd41c5411d83b21fdc48c87151272068c49f410d83b2012408640ff81ca015422880fe819b012430780cc823314ac00241158a5e0012089c29512710436089860f185e0334146834a81ff076461782cb0dea035c20c8ce903f213ea06ac6210756012405a84c3135a1dc400c84ab09521b9c5f682690b3a198c4d840cd83b2044c1d181db173e2d8a05ec0e500aa114412781dd056e075410c80bd04e209e437a80d7078a1922065c62107561d9408a40bd81ca0bac16440b98b5a16bc074400980120fba05bc00902c502ce0048d9e815b002463e40a380120be204ec00911f5023600488468117002449e40878012263a038c009129d0196004895c80c3002448940518012238201ec0090c5900e60048980806f00244bb4011802202e401b8d5a802300440028b1f007a1c4c028868706a21aac1be89830542271c00880050e262c7c01e805106a21aac1be806112f200e4150898301a60594075831312be019457983e512a1019600880050e262c7c01e805106a21aac1be806500c225e406585db002200143898b1f007a01441a886ab06fa01940308979019600e400b8251037617540fb8440807300440028713163e0144355803d06a20df4032806112f2032c359807113d200e40e782cd058e078c0fd81f50bad00e6008803d163e01441a8837d00e227a401c4071802200f40e78b1f00a20d440b2808700222c7c02886b1007a001438986ab06a20df4032806112f2032c45f870f1816176a032c6f30b7216dc04380cc80c30184038808b002200143898b1f00a21aac4c1803d06a20df4032800900222c7c0028713063601443558983132a1a6c09e835102961ac4343884b0e362c5c0b680e101d61dcc471895f0bca070c1d48a03127e19ec048807702fe1f341c78a33039605dc0c28630811700440028713163e01443558983007a1a1c1678a910fed01c600880050e262c7c02886ab130600f41a8837d06260594032c687138d018600882a1007901460328011163e00f403080510b6e190c114852480a3004458f803d00ca01440e78c2d0a4901460328011163e15b4004806502d2154c038806100220014389803d163e022c00c805115ca161c1bd822902fa162c3228305069e377422584490c4e081c0fe827a8117004417880658022019401e4071802200f458f89d1002200f403085ab0c8608a42928b1e80c3004458f8061007a0a841bc80ad033d0186008803d163e0184342837900e2067c1148a5f117501c600881c880c3004401e82bd163d004601b8d4b011600440e780ef045616e40308649028a19da030c0371a96022c00880ef04560184290809d0331018601b8d4b01160484274813d0166144c00881cf01de1c44051808d00c216e4665801900e22f0a051c1210236052405140b3811600dc6a5801101de073c090811b028202cc051c13b117e14a405140b38116050401b8d4b024213a400880ef0b72073c08d8513011a0184051864b0c6614ac66984ad07320f6c1e540a38b722dc466c80730032291c5e14061806e352c045812109d20044077822b0a52066c289808d006e352c045812109d204f400880ef0b72073c03087110b8606840518bc30386051c44d40618a26023401b8d4b01160484274813d0d0e004407781cf133201844a08ab7144203540d08192813b081401b8d4b011604842748687002203bc0a086fd0e22094c05181c303be0ce2008c0371a96022c090811b0a26118c266812f011a00444cc80b30a5602dc34384e9027a0464326809d0b8206cc1e886af024502de2db8c9f04e902ce01b80110a26352c045812f011a118c2db811b0a3603fc14c8229016e19244c28687013b192c26684630b6e055c03985e3090e3172008c513006e352c045812f011a133423185b7002e048408d87110282083407f864b136604f42e083d1079e2ee41fa8011147608a405b8982811b25e438881b0811700dc6a582a1011a00dc04584cd08c614c45918d4a811b00dc04584cd08c614c429a83eb0b6e352c0fc816f0c9208a4008823509a9022e01b8d4b039e022c18b8223079a022458183a4811700dc6a5809d02b600dc6a5808b0e2204ac0e780b3041a284c08e801902de05b404640b3811200dc04587111a960274095810d0636073c05986e1029e088c05f8645017a118466b81ee825700dc030410d806e022c388804b00c2304a045c10d013a00dc6a58bf708b627cc045410d813a00dc6a581cf023a056c044812b017a050c15f8a5f06020ddc086412b806e352c04e815b023a00e400c812b1425056e4f9814513d1027601b8d4b039e027423086390c7a18cc18c8d7b07e1053e01b8b1a813b00dc6a5809d0a6614bc044822b03321b841e6409d806e352c0e7814f03ce2c0c04e414f8446333418b827904aa191c37981f10a65050601b8d4b029e050407741578b820f4410f414f8a4200dc6a5812102362664153822b0b7227cc0cc84e909121b844c880731862) (ReplayFast.packedGroup 6 0x24bc099893b0e3e008449a4025804a0c3a020c12f023204ec0d540258082032c06a85ab0cd204b41aa82a10049010606580d50cd204b41ae835b06be038c38f818b0b2e247448d8d4900f2025c03b87c30f961ff40758717023e0c6c0b685bd1246180c47482df050e2adc0e68017072a197c020822e81d716ac33486870d12190432189231b4232642fd8c3b048a1f9206ac12d06b6038c065871f01aa2484010891a81ab0d5406a82a117121c5c05dc9bf029204bc08c8005026e046c03940a38d5e1ab408580190176028c075879481ab0d741ad835f06aa1cf406a8921123a208c07b891a81ab0354091882b128e250c38b8145022a2524501890502de06be603813d97a20692091c0d505422e244df81b10e2e0a2408ac6af0d5a04f408a40f787be06ba06ac9ed0e2e0a840918b890b6e03dc06a80ef02ae07ba0d8c71f00431c5c01041af9a9204c4048818501d904f60ab8018825b032c096813383160c3a096c0cb025a04f438c874312421c5c2a98145033e04cc144413d8196038c09681af0e321d0c38b813d001506be38f871717a2008441589431a5a0ae40d28d2505aa24120d2c0ed014a19440afc05f0da500865e883df13aa2a0c4fd81310a821944010815e827b154c09e419f828a16c408a847b01ed045635786ad0032048408a81370c662fca0cec187061d066e3648a82833306140c9c4b7014a1b52096c0cb01c61a24343819312e216c438b81230259064e06580e30d121a1c18787170326048c2d8894883271c5c38f83df142e13545e889fb03262a0a0cbc1850b81044e4168112824711ec15080f702ae053c00c822906ea19da07bc145024604dc09d8be900e603dc08d83cc81c737fc065818b032d0096587803b002a114407186c10049065e4a688430e3e25d41ef871713aa2f444fd83af032704c411f80d083171c5c036412393e602da036c5ab0cd201b40a2811f024604dc5f441878e2e056e0a4813d828a04ce0978119000a04dc08d8be90315032e0658170823f051439a40958ab20252065c0cb05ad00ee099803b03be064c5b041198292051409781188197061c4c6811f12e61c5c065411f930e252c49c898d107e1c7c48780530e2e00a2065c149028a04bc06580050606046c60640cb833a051409780cb0e6a04640028be9068a0c1c1848da1024204f40ad8ac9003203dc2d7811f007a0bd20c9c2c501ca028a0c3c2d7131a1c5c0c3895b1b4e0a8c4a54187830e16a438f8145121e24e40b7883f00a6063c39a831b17d20abc23481a10bb6175c1e8860309aa23dc46580d08197286c395811b0195063e0de8089054205140ce8a1b0e56046c18982ff029e090c08a41878e3e0b5c487816f131a1c5c49c8a0b12e6252c4c38c07005103de04480f683070cb40c240af89e613d420c80af04b505de00082e10dbd033617580cc82e728f401c416d8e3210e40b6416f85aa00020b6c99306b6249a0b5c71712a625841fd855509c105a62e0897a82cf250416f88fe82cb23fc4338b0b17c9057e03a87ee828f050408c41438b522bd2091cdf3117e00640448157023101b60a0806d117e0352089c641026e01ca06ac0d5011205040a78118816f051405b410b82be12bc16340f781de0012071c6f708a208946ec8c4301ca047c05140d58286051c03940cb86261bdc00240b781120462040c0c705a6020456d40af8b6a36fa02ac75b0539011e2ea85db0c36219a00bc6cf08e21b4a000c903179a0b6c46b80af179a011c49b890305b6235c00b8055015a0b3c26e80b7125e1884024850b09862c3406a80cb12821384246800081c3060c0a3859e8003157446b80550002139205bc90305b6235c00b80ad008e24dc5e68055022625045458af31a920564000c5e705ba06a400080e280ab0fd402a8241072e24c200bc90305b6235c5e68017015f24c405e8938802f240c5e682db008e24dc00b892f015e24ec49c8a8b0aa60e6c51e8940815f24ec46b80e11262292c34386891282039c008401792060b6c46b8bcd008e0b3c00b80b7015e24c4070c2b7035d02be2858049016a006405783d109ca097426c40af89ba12e422584ab08122ed4057894113a20382057c937147624ea00bc90305b6235c28582cf179a0124023893707ea005c0088217123202ac4a08939043a17940e1805907a2136405f82ab0216171430a8935036a02ba02cc50b0092112c65d84bf097208245f48122802f2f3448182db11ae142c1fa80f7126a005c4138011042e2f4438f89190156250449c87170b6e022409d83cf07a204c403f405780b2015a055c379015501b603686968027144c00941638a261192002c52d000903be07780048237046c0024121824200120b0c5230009056e22c800482af15a4002414f8aca00120a4c5630009051e2a38004828b151400241438a8600120a0c461000904f622b80048277118c002413788b60012044c089000904be263800480af015c0c340458042089a00fc01f008904ae0108160815729dc05540318b6200c2091c2a10785047e2d781fe81cf1d6c073411d8b6a0ba208bc11700710436609804a820b0efc21a40ff820a027207bc3e5197502de07f8bcd12060b6c46b81d50092011c1678c8b18260b141358211016e03da07fc2a101c3085c48c405580aa11440ee404792060b6c46b8bcd059e))) (q (q (ReplayFast.packedGroup 6 0x664c98941109e00142138025007a2f3c01f81a5091a155403180f909c2192c069848f02fa2f9400c88ff06ee0aa201fc14b001a00cc4fe403d804a14ec26b80c9122d00e617d89610e3e09fc01c8985122e1a344b0827f109e23e40538bd1005200d438e8559001a138c36480d9019d00e634382fb0096213c38f85df0b6200941cf8bcf11fe0a1c006812504ca098c12f8d2514660a0c0d680b0801b00fc04a8392800734940c2823302110006187800100ca000c00640378ca200ea006c061006e021c045808d0016001438b8025007200f416980ad00a20274349800500161c5c167850b009202d400680ad0572010a006c50b028a096420580190aa612e40a080e1028e02dc416800c808723e403b80290f9a0cb406482b5034e072c51c403d8e2e009401c8693011a109c15c81ae8077005c0af40298132024411b804c80070004043800b0d1200a401c400185f61c7c0018827127624d438b8001120623e400780a717a2069c06881108007002c38f803b007a000c41b8957121605bc38b82b9004a25c4053869301da095c06e832b1705000e01e803b001600142138045105e241c0b78717180e00944ac85e30bca000c03e84c5092a123c0c2874317ca1b4c3d48387167d000e2f285e3008601ec1af874302aa05640a98d510726033c14381850f521f8c0e580030809010e2f28043081603d42af87ab030901160028427142e1c5c15c802517a201141678177022e2f342f1869314720fd40d281c302620f4402c4045804a051450b8005084e1c7c022890d0d2606940948d25026220b41aa83d105422e2403984bf009f04dc245404591f2301c02781a501a21ecc07c8a891392036a021c09100d606a431881831ab100f601d800b000a1a2401e802912e100f63478689084e1c7c38b873b0e7a00944ac883b184e045c69288f909c22f4403f804f07b2101a01dc71f108625d4488816f0e2e041a011c41309fa0474307812701d20572005c98d0e3e002c16b890f02de261c4b98a170c961c7c328864f013e1c5c0a280d1155a03f2005c2d700162632010c03f1a49002e4c38973142e243c0b788f90e2e2f4405385c30b82034401140098fce0662002c0cb000a0084025818b0165001601d8021006e002402580cb0e2e1c640058add028a04bc08c80bb029200140a3813b0686088c090801901de073c18882791bc500ee010807100ca021c02581730042032c0258029061d007e00f80d109ad00a638b80258b6205140cf811502ae053c23d811300320d1408d8229153e192409d81ce8043032c01080250086019c0148045007601d42cb8053007901d62d5866917d2245c54a88e500ea175405e803c80eb14042d58da107ce19046f98a73117e096c15b84ab09f100ee4a9804506aa250404b8597125a01d43018c7f11fe1364098891700762a3c06180d7077604aa04bc66902fa0adc48b8a9511ca140405786f70075019e02180cb004a00844c9802900cd01d62d58145025e04640a480051b4204e443740679282011418d8a3311fe014e48b8a95017a2392022cb29188100a602180cb004a16ac33480211326254c4a083d1187617540d08029007a06d448b8451151e2c3c4964043804a00844c989531282213c0658961008a26145458af307fe056461e805309b21354098842d085e02a4078853509663104052831b0f4e1e3c3df804302f20b7c1ca405380a60d54010896112a6264c0658025008a261457980d30b5619a41e88c3b0baa00f41018dd680a700844b0899312a6032c0128045130a16ac33480531b4219043438a4a80a700844b0899312a6032c0128045130a0ffc61e8af3151605642d586691282213c61d85d5034200f41d08917021a26fc0298a8f188224b418d806d00ea0e32022c96112a625042ef8067007e025c2cb892d0c060d5c0b388ff050e028c26a81310a6a310418d839501aa038c0b58091013204943df8045038a05e2071c5970c0623fc496884f0e3e0344192891681ab12d423b86d48147025c496894107a20e4461d409792c2254c033803f1282213c0368c7f012e1354098853518820c6c48b810d152a05ac052839502f21efc3e0809104ca0114157409792c2254c01f85df0cd225041e88c3b028606840b388ff02d60a1c0f581f304c210ac09286d280cf25040338597125a180c47f8c5f122d019e4b089531282213c0368c7f00521354098853518820c6c086838f071a05ac04a80a4805316ac334894107a230ec0a181a102ce23fc14381f308560592012c021005224b403381310e36009203ac16b014900964bd8993004a254a014c02100ce264c065802901c616c404b835500ea0a8405189170cee27b454a822908a205344724075812e019c4bd89531282213c4b084d9026200fc0128bcf122e043447c8a9502d601d405287c313f605e41568394812f019c4bd895301aa025a071c97b1326254c4c281690bc61794328864f13f60fe40c68c19003e245a06ac917152a23944fd80bd199d025e033897b12a62504427896109b204c40128bcf122e043447c8a9500ea1f0c4fd82ad071e02540bc402980ce25ec4a98687092600a41aa89ed00f211440f683f503ba0d3203cc265109e2584098803f0122065a014c95312f6250460c8917021a066c4fd82ad07190096427871f0052245a010c0cb004a) (ReplayFast.packedGroup 5 0x1efc3f3801d00ba0c7c0c98395047e05e40f9802d01e61784272401d806a007412b8b30803719a4496884f0e3e047c18d8917180e0abc0d086951876186c1e888ff09aa0c9406882571a4e2cc200cc01b00310096001898c803f000c4b08993128200042de8005084e1c7c00f898d00122614005891713fe1a1c01188ff050e2adc5f28017096e1fa43e788cb0cbd008e2d586690c362d940dc401f80da263200ecd2700bd000e001830e803716ac3348601026a1a541f483e5032a043c0b14019828a19a400c811f0b56180409a869504de0f940ca813f01ae27340448161154e10dc082859e800700040c58d8512721c5c0028001130e16f438f80031b4e20fc4ad897d05721a4c4878c0701da192c12b811f01ba0c6c5c14003831e000a00cc4bf07d2013a005c5ab0cd211ec32189bf008e03146204009800216ac33480050c0204d434a83e907ca2fa40dc81cf10ce0212001c11f018a04d2000c0010032012a000c0030002002c0bb80bd1799000e0058001000606744a040078e3624b2001c007000a002c0008003125a13f438d812f0292046427a813b189a03a2003c30f000700140058001003e056c001884f12f6008c4c280070672178c0e183f5122e00244728081151200945e784c50d9a1b3c29d8b91070e006a004c2a101ca07740c482cd05fe1142003c98512f6213c0ad82fb084e1c7c345868d122e23e46038009003a23fc14384e7190205440638006803b079405e88e502ea031c07d8bcf003900960408a890a76033a011c00312f600140058001003e104c2d88023122e23fc0d68cfd038617ec3438031156e0a9404088e4803f264c00cc30f000700040c3800a800300040868019000225ec4c989611282002c0028003003e018c0138be511fe00945018984804f123c24884e0804b250406688e50102245a00fc00b000225ec00c8003125a264c4b08941109e0014213871f004a052c1ac8d25004e23fc019898506721c340e88917063a1c6c6ac8bd1003d009e55b8287006d00964278427004a04f2001c9931282000c00240218642348c1ca4009812200a402e8008800724b4427871f00060d6469281d1122e0c7438d8bd101a203f2001c021130a1a344b0827f109e109c0c88091000601e41f08009004b0c9c48b40218d0e16c41cf840111fd0066000810d05f600044bd899312c22504427800b000a109c01c8019130a0ce45018057004e23fc14381c700760084012402792c2015c50182fb109e109c38f81e5122e00f40128bd1014e013401a87c90e3a072c2ac844f004e138c47280bf01a6142c1758a98807b0a0468d832d007500960bf8d250051)) (q (ReplayFast.packedGroup 4 0x4049898d000e261c000877500021c644be892514720d8c40c82a10302070c173802a800f000400380931319001e0008775000e0b3c0c0830e800f00042938001012629044878001070a1c7c38c830f001e01a46a240058126000600081a3015605c2001c0e700aa1ad408140018002002c0254001800e002c000800512f6245c0868941109e198c3b886c50e3e000c496832700de003412b80de801b170c2e0817b00b614d45f1400b8002002653b830e800b198c3b88004800f000453b8170800b1cb40a286630ee229dc2d58a050e5a001c5ac8005137d001e3b880a104420402002c2510906191c1e08162800729dc000c003000200140048041061e001a004cd87000b000c0008005001a19a42d5800900161e7c0098d7b161e00543604013804601b433484fd0026310436e89bf0a9e114401740138b562fa41a283e906e2004c4f4400d8002000c00284fd001a1c5c4c6400d825e052458780b909e9000e00680b3001a000c086816f143100360018001000a003401180ff179a02b4030400d85ae119c001c00d0006012a006c001000a109c001884f1282264c4b0801f125a009400c8985003627fc01388ff050e0074010800d156e2f9400b803b10fe12dc1ab8200804f186c34a891703422a3200ec68d13fe0a1c010800d0122) (ReplayFast.packedGroup 2 0x880010006026c002898c80070024000c00101260b5c00380010eba000c005808f02e1002e0008083000d000e0018007800221440008093131a25cc0038987001629146d38001121e25f438c85e5124a070c1b182a113de29f415d88df11ee135c0608ad480171c5c0a4812f049e26a415d83bc800f))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h42 h44 h52 h53 h58 h59 h61 h64 h90 h91 h106 h112 h122 h123 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,Z1760,Z2676⟩,⟨⟨(R u71 Z301 71),(R Z3969 u53 53),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1172,(R u70 Z1946 70),Z2803⟩,⟨⟨Z569,(R Z4049 u90 90),Z569,Z569⟩,Z1456,(R u112 Z2256 112),Z3097⟩,⟨⟨(R u112 Z775 112),Z4155,(R u112 Z775 112),(R u112 Z775 112)⟩,(R u91 Z1579 91),Z2427,Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3908 u90 90),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1037,Z1796,Z2692⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3987,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z1994 71),Z2837⟩,⟨⟨Z622,Z4083,Z622,Z622⟩,Z1484,Z2311,(R u61 Z3166 61)⟩,⟨Z845,Z1622,(R u112 Z2484 112),Z3382⟩⟩,⟨⟨⟨Z161,(R Z3930 u53 53),Z161,Z161⟩,(R u6 Z1077 6),Z1836,(R Z2747 u125 125)⟩,⟨⟨Z424,Z4007,Z424,Z424⟩,(R u91 Z1360 91),(R u112 Z2051 112),Z2857⟩,⟨⟨(R u70 Z674 70),Z4101,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1511,(R Z2353 u48 48),Z3231⟩,⟨(R Z897 u90 90),(R u65 Z1673 65),(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178),Z3470⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3947 u90 90),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),Z1892,Z2780⟩,⟨⟨(R u91 Z506 91),Z4029,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1394,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2897⟩,⟨⟨(R u71 Z720 71),Z4131,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1560 u27 27),(R Z2406 u48 48),(R u112 Z3296 112)⟩,⟨(R u91 Z942 91),(R u42 Z1710 42),Z2613,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,Z1773,Z2680⟩,⟨⟨(R u71 Z309 71),Z3973,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1193,(R u70 Z1951 70),Z2811⟩,⟨⟨Z576,(R Z4054 u90 90),Z576,Z576⟩,Z1462,(R u112 Z2266 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z786,(R Z4159 u53 53),Z786,Z786⟩,Z1590,(R u112 Z2468 112),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3914,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,Z1800,Z2696⟩,⟨⟨(R u1 Z370 1),Z3991,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2841⟩,⟨⟨Z633,Z4087,Z633,Z633⟩,Z1488,Z2320,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z856,Z1626,(R u121 Z2516 121),Z3388⟩⟩,⟨⟨⟨Z187,Z3934,Z187,Z187⟩,(R u70 Z1093 70),Z1846,(R Z2752 u125 125)⟩,⟨⟨(R u42 Z440 42),Z4011,(R u42 Z440 42),(R u42 Z440 42)⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2104 121),Z2863⟩,⟨⟨Z682,Z4107,Z682,Z682⟩,Z1523,Z2363,Z3247⟩,⟨Z911,(R u65 Z1682 65),Z2568,Z3500⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3953,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),Z1905,Z2784⟩,⟨⟨(R u91 Z516 91),Z4034,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1408 91),Z2200,Z2907⟩,⟨⟨(R u71 Z727 71),Z4136,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1564,(R u112 Z2412 112),(R u112 Z3300 112)⟩,⟨Z957,Z1731,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3897,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,Z1778,Z2684⟩,⟨⟨(R u71 Z313 71),Z3977,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R u7 Z1967 7),Z2815⟩,⟨⟨Z580,(R Z4059 u90 90),Z580,Z580⟩,(R Z1476 u125 125),(R Z2273 u106 106),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4163,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,(R (R Z1611 u64 64) u160 160),(R u112 Z2472 112),Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1054 u69 69),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2727⟩,⟨⟨(R u65 Z399 65),Z3997,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z2011,Z2846⟩,⟨⟨(R u6 Z651 6),Z4092,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1496,(R Z2327 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨Z866,Z1635,(R u121 Z2525 121),Z3424⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3938,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),Z1850,Z2766⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4015,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1386,(R Z2112 u106 106),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u7 Z694 7),Z4111,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1532 u90 90),(R Z2380 u106 106),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u91 Z926 91),Z1693,Z2583,Z3524⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3959,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u6 Z1921 6),Z2788⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,Z1418,Z2214,Z2911⟩,⟨⟨Z735,Z4147,Z735,Z735⟩,Z1569,(R u112 Z2416 112),(R u112 Z3304 112)⟩,⟨(R (R Z976 u52 52) u148 148),(R Z1744 u106 106),Z2639,Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1028 u5 5) u53 53),Z1786,Z2688⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3981,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1212,(R u7 Z1978 7),Z2833⟩,⟨⟨Z610,Z4077,Z610,Z610⟩,(R Z1480 u125 125),Z2304,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u65 Z832 65),Z4167,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1615,(R u112 Z2478 112),Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3926,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),Z1828,Z2738⟩,⟨⟨(R u65 Z409 65),Z4003,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u91 Z1349 91),(R u112 Z2042 112),Z2853⟩,⟨⟨(R u70 Z667 70),(R Z4097 u53 53),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1505,(R u42 Z2335 42),Z3211⟩,⟨Z884,Z1639,(R u121 Z2532 121),Z3443⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3943,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1110,Z1883,Z2771⟩,⟨⟨Z487,Z4023,Z487,Z487⟩,Z1390,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z2890⟩,⟨⟨(R u7 Z704 7),Z4126,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1537,Z2395,Z3292⟩,⟨(R u91 Z933 91),(R u42 Z1701 42),(R Z2591 u122 122),Z3611⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3965,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R u70 Z1938 70),Z2793⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4044,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R Z1427 u90 90),(R Z2221 u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z761 u48 48),Z4151,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u91 Z1573 91),Z2421,Z3308⟩,⟨Z984,Z1749,(R Z2645 u123 123),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3825,(R u1 Z17 1),(R u1 Z17 1)⟩,Z992,Z1763,Z2677⟩,⟨⟨(R u71 Z302 71),(R Z3970 u53 53),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1174,(R u70 Z1947 70),Z2804⟩,⟨⟨Z572,(R Z4050 u90 90),Z572,Z572⟩,Z1457,Z2257,Z3098⟩,⟨⟨(R u112 Z778 112),Z4156,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1584,(R u112 Z2462 112),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,Z1797,Z2693⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3988,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z1997 71),Z2838⟩,⟨⟨Z625,Z4084,Z625,Z625⟩,Z1485,Z2313,(R u61 Z3167 61)⟩,⟨Z847,Z1623,(R u112 Z2485 112),Z3384⟩⟩,⟨⟨⟨Z162,Z3931,Z162,Z162⟩,(R u70 Z1086 70),Z1837,(R Z2748 u125 125)⟩,⟨⟨(R u42 Z431 42),Z4008,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u91 Z1365 91),(R u112 Z2054 112),Z2858⟩,⟨⟨(R u70 Z676 70),Z4103,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,(R u112 Z2357 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z898,(R u65 Z1676 65),(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z3472⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3948 u90 90),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),Z1895,Z2781⟩,⟨⟨Z507,Z4030,Z507,Z507⟩,Z1395,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2898⟩,⟨⟨(R u71 Z721 71),Z4133,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1561 91),(R u112 Z2409 112),Z3297⟩,⟨Z947,Z1716,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,Z1774,Z2681⟩,⟨⟨(R u71 Z310 71),Z3974,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1194,Z1952,Z2812⟩,⟨⟨Z577,(R Z4056 u90 90),Z577,Z577⟩,Z1466,(R u112 Z2267 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z792,(R Z4160 u53 53),Z792,Z792⟩,Z1595,(R u112 Z2469 112),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3915,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,Z1812,Z2697⟩,⟨⟨(R u1 Z373 1),Z3992,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1283,(R u71 Z2003 71),Z2843⟩,⟨⟨(R u6 Z644 6),Z4088,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1492,(R Z2323 u125 125),Z3199⟩,⟨Z858,Z1629,(R u121 Z2519 121),Z3390⟩⟩,⟨⟨⟨Z188,Z3935,Z188,Z188⟩,(R u70 Z1095 70),Z1847,Z2753⟩,⟨⟨Z442,Z4012,Z442,Z442⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2106 121),Z2869⟩,⟨⟨Z686,(R Z4108 u53 53),Z686,Z686⟩,(R Z1528 u90 90),Z2365,Z3257⟩,⟨(R Z919 u27 27),(R u65 Z1684 65),Z2570,Z3501⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3954,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),(R u6 Z1909 6),Z2785⟩,⟨⟨(R u91 Z519 91),Z4035,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1409 91),Z2207,Z2908⟩,⟨⟨(R u71 Z729 71),Z4137,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1565 91),(R u112 Z2413 112),Z3301⟩,⟨(R (R Z973 u52 52) u148 148),(R Z1741 u106 106),Z2623,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3898,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,Z1780,Z2685⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3978,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1204,(R u7 Z1968 7),Z2823⟩,⟨⟨(R Z601 u5 5),(R Z4060 u90 90),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1477 u125 125),Z2276,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u65 Z821 65),Z4164,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1612 u64 64) u160 160),(R u112 Z2473 112),Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2729⟩,⟨⟨(R u65 Z403 65),Z3998,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z2017,Z2847⟩,⟨⟨(R u6 Z653 6),Z4093,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1497,(R Z2328 u125 125),(R Z3208 u125 125)⟩,⟨Z868,Z1636,(R u121 Z2528 121),Z3425⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3940,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),Z1851,Z2767⟩,⟨⟨Z474,(R Z4016 u90 90),Z474,Z474⟩,Z1387,(R u42 Z2135 42),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z695 7),Z4112,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1533 u90 90),Z2382,(R Z3261 u125 125)⟩,⟨Z928,(R u42 Z1695 42),Z2586,Z3602⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3960,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u6 Z1923 6),Z2790⟩,⟨⟨Z532,Z4041,Z532,Z532⟩,Z1419,(R Z2217 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z739,(R Z4148 u53 53),Z739,Z739⟩,Z1570,(R u112 Z2418 112),Z3305⟩,⟨(R (R Z977 u52 52) u148 148),(R Z1745 u106 106),(R Z2641 u123 123),Z3750⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,Z1032,Z1789,Z2689⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3982,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1213,(R u71 Z1988 71),Z2834⟩,⟨⟨Z616,Z4078,Z616,Z616⟩,Z1481,Z2306,(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u65 Z834 65),Z1617,(R u112 Z2479 112),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3927,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),Z1831,Z2739⟩,⟨⟨(R u65 Z411 65),Z4004,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1353 91),Z2043,Z2854⟩,⟨⟨(R u70 Z668 70),Z4098,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1506,(R u42 Z2336 42),(R u61 Z3225 61)⟩,⟨(R Z892 u90 90),Z1640,Z2537,Z3445⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3944,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u7 Z1116 7),Z1886,(R Z2776 u53 53)⟩,⟨⟨(R Z495 u27 27),Z4025,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1391,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z2891⟩,⟨⟨(R u7 Z706 7),(R Z4127 u53 53),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1538,Z2399,(R u112 Z3293 112)⟩,⟨(R u91 Z935 91),(R u42 Z1704 42),(R Z2592 u122 122),Z3613⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3966,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R u70 Z1940 70),Z2794⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4045,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1428,(R Z2222 u123 123),Z3052⟩,⟨⟨(R u112 Z769 112),Z4152,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1575,Z2422,(R u112 Z3309 112)⟩,⟨Z986,Z1751,(R Z2646 u123 123),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z993,Z1768,Z2678⟩,⟨⟨(R u71 Z303 71),Z3971,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1178,(R u70 Z1949 70),Z2805⟩,⟨⟨Z574,(R Z4051 u90 90),Z574,Z574⟩,Z1459,Z2258,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u112 Z781 112),Z4157,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1587,(R u112 Z2466 112),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3912,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,Z1798,Z2694⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3989,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 (R u91 Z1258 91) 121),(R u71 Z1999 71),Z2839⟩,⟨⟨(R Z627 u69 69),(R Z4085 u53 53),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1486,Z2315,(R u61 Z3168 61)⟩,⟨Z849,Z1624,(R u112 Z2486 112),Z3385⟩⟩,⟨⟨⟨Z163,Z3932,Z163,Z163⟩,(R u70 Z1089 70),Z1839,(R Z2750 u125 125)⟩,⟨⟨Z433,Z4009,Z433,Z433⟩,(R (R u91 Z1370 91) u123 123),Z2060,Z2859⟩,⟨⟨(R u70 Z677 70),Z4104,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,(R u112 Z2358 112),Z3245⟩,⟨Z902,(R u65 Z1679 65),(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178),Z3491⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3951,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R Z1900 u69 69),Z2782⟩,⟨⟨(R u91 Z510 91),Z4031,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1406 91),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2902⟩,⟨⟨(R u71 Z723 71),Z4134,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1562,(R u112 Z2410 112),(R u112 Z3298 112)⟩,⟨Z951,Z1722,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3872,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,Z1775,Z2682⟩,⟨⟨(R u71 Z311 71),Z3975,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1196,Z1958,Z2813⟩,⟨⟨Z578,(R Z4057 u90 90),Z578,Z578⟩,Z1468,(R u112 Z2268 112),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z795 1),(R Z4161 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1609 u64 64) u160 160),(R u112 Z2470 112),Z3328⟩⟩,⟨⟨⟨Z88,Z3916,Z88,Z88⟩,(R Z1051 u69 69),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2698⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3995,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1286,(R u71 Z2004 71),Z2844⟩,⟨⟨(R u6 Z648 6),Z4089,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1493,(R Z2325 u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨Z860,Z1632,(R u121 Z2522 121),Z3413⟩⟩,⟨⟨⟨Z189,Z3936,Z189,Z189⟩,(R u70 Z1097 70),Z1848,Z2764⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z4013,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,(R (R u91 Z1374 91) u123 123),(R u121 Z2107 121),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z688 7),Z4109,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1529 u90 90),(R u112 Z2369 112),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z924 u27 27),(R u65 Z1685 65),Z2579,Z3505⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3955,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R u6 Z1918 6),Z2786⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,(R u91 Z1410 91),Z2209,Z2909⟩,⟨⟨(R u71 Z730 71),Z4138,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1566 91),(R u112 Z2414 112),(R u112 Z3302 112)⟩,⟨(R (R Z974 u52 52) u148 148),Z1742,Z2627,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3900,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,Z1783,Z2686⟩,⟨⟨Z315,Z3979,Z315,Z315⟩,Z1207,(R u7 Z1976 7),Z2824⟩,⟨⟨(R Z602 u5 5),(R Z4061 u90 90),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),(R u61 Z2286 61),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z824 65),Z4165,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1613 u64 64) u160 160),(R u112 Z2475 112),Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),Z1826,Z2730⟩,⟨⟨(R u65 Z405 65),Z4001,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z2023,Z2849⟩,⟨⟨(R u70 Z661 70),Z4095,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1499,Z2329,(R (R Z3209 u122 122) u125 125)⟩,⟨Z875,Z1637,(R u121 Z2529 121),Z3427⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3941,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1879,Z2768⟩,⟨⟨Z478,Z4018,Z478,Z478⟩,Z1388,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z701 7),Z4123,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,Z2393,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u91 Z929 91),(R u42 Z1698 42),(R Z2588 u122 122),Z3603⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3961,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R u6 Z1924 6),Z2791⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4042,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1420,(R Z2219 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z745,Z4149,Z745,Z745⟩,(R u91 Z1571 91),Z2419,(R u112 Z3306 112)⟩,⟨Z979,Z1746,(R Z2642 u123 123),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3906,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1034,Z1794,Z2690⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3983 u90 90),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1214,(R u71 Z1991 71),Z2835⟩,⟨⟨Z618,Z4080,Z618,Z618⟩,Z1482,Z2307,(R u61 (R Z3129 u53 53) 61)⟩,⟨(R u65 Z837 65),Z1619,(R u112 Z2482 112),Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3928,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1074 6),Z1833,Z2742⟩,⟨⟨Z417,(R Z4005 u53 53),Z417,Z417⟩,(R u91 Z1354 91),(R u112 Z2045 112),Z2855⟩,⟨⟨(R u70 Z670 70),Z4099,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,(R u42 Z2346 42),(R u61 Z3226 61)⟩,⟨(R Z895 u90 90),(R u1 Z1644 1),Z2541,Z3446⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3945,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1118 7),Z1889,(R Z2777 u53 53)⟩,⟨⟨(R u91 Z503 91),Z4026,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1392,Z2170,Z2892⟩,⟨⟨(R u71 Z714 71),Z4129,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1543,Z2401,Z3294⟩,⟨Z937,Z1705,(R Z2593 u122 122),Z3633⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3967,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1163,(R u70 Z1941 70),Z2796⟩,⟨⟨Z556,Z4046,Z556,Z556⟩,(R (R Z1449 u25 25) u157 157),(R u112 Z2254 112),Z3095⟩,⟨⟨Z771,(R Z4153 u53 53),Z771,Z771⟩,Z1576,Z2424,(R u112 Z3310 112)⟩,⟨Z987,Z1752,Z2674,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3865,(R u65 Z21 65),(R u65 Z21 65)⟩,Z996,Z1769,Z2679⟩,⟨⟨(R u71 Z308 71),Z3972,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1181,(R u70 Z1950 70),Z2806⟩,⟨⟨Z575,(R Z4053 u90 90),Z575,Z575⟩,Z1460,Z2259,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u112 Z784 112),(R Z4158 u53 53),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1589,(R u112 Z2467 112),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3913,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1043,Z1799,Z2695⟩,⟨⟨Z368,Z3990,Z368,Z368⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2840⟩,⟨⟨(R Z628 u69 69),Z4086,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1487,Z2317,Z3178⟩,⟨Z854,Z1625,(R u112 Z2487 112),Z3386⟩⟩,⟨⟨⟨Z164,Z3933,Z164,Z164⟩,(R u70 Z1091 70),Z1842,(R Z2751 u125 125)⟩,⟨⟨(R u42 Z437 42),Z4010,(R u42 Z437 42),(R u42 Z437 42)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2102 121),Z2862⟩,⟨⟨(R u70 Z679 70),Z4106,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1522,(R u112 Z2359 112),Z3246⟩,⟨Z905,(R u65 Z1681 65),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3498⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3952,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),(R Z1901 u69 69),Z2783⟩,⟨⟨(R u91 Z512 91),(R Z4032 u90 90),(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1407 91),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2906⟩,⟨⟨(R u71 Z726 71),(R Z4135 u53 53),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1563,(R u112 Z2411 112),Z3299⟩,⟨Z952,Z1725,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,Z1777,Z2683⟩,⟨⟨(R u71 Z312 71),Z3976,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1198,(R u7 Z1965 7),Z2814⟩,⟨⟨Z579,(R (R Z4058 u53 53) u90 90),Z579,Z579⟩,Z1471,Z2269,(R Z3104 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4162,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1610 u64 64) u160 160),(R u112 Z2471 112),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1053 u69 69),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2699⟩,⟨⟨(R u65 Z396 65),Z3996,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z2005,Z2845⟩,⟨⟨(R u6 Z650 6),Z4090,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1494,(R Z2326 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨Z863,Z1634,(R u121 Z2523 121),Z3422⟩⟩,⟨⟨⟨Z190,Z3937,Z190,Z190⟩,(R u70 Z1099 70),Z1849,Z2765⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4014,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1375,(R u121 Z2109 121),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u7 Z691 7),Z4110,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1530 u90 90),(R u112 Z2371 112),(R (R Z3259 u123 123) u125 125)⟩,⟨Z925,Z1687,Z2580,Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3956,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R u6 Z1920 6),Z2787⟩,⟨⟨Z527,Z4038,Z527,Z527⟩,(R u91 Z1411 91),Z2211,Z2910⟩,⟨⟨(R u71 Z732 71),Z4139,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u91 Z1567 91),(R u112 Z2415 112),Z3303⟩,⟨(R (R Z975 u52 52) u148 148),(R Z1743 u106 106),Z2630,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3901,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1027 u5 5) u53 53),Z1784,Z2687⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3980,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1210,(R u7 Z1977 7),(R Z2832 u53 53)⟩,⟨⟨(R Z604 u5 5),(R Z4062 u90 90),(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1479 u125 125),(R (R Z2298 u41 41) u173 173),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u65 Z830 65),Z4166,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1614,(R u112 Z2477 112),Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3925,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),Z1827,Z2736⟩,⟨⟨(R u65 Z408 65),Z4002,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1295 u58 58) u154 154),(R Z2033 u48 48),Z2850⟩,⟨⟨(R u70 Z664 70),Z4096,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1500,(R u42 Z2334 42),(R Z3210 u122 122)⟩,⟨Z878,Z1638,(R u121 Z2531 121),Z3441⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3942,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1105,Z1880,Z2770⟩,⟨⟨Z481,Z4019,Z481,Z481⟩,Z1389,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z2886⟩,⟨⟨(R u7 Z703 7),Z4125,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1536,Z2394,Z3291⟩,⟨Z931,Z1699,(R Z2589 u122 122),Z3610⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3962,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R u6 Z1925 6),Z2792⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4043 u53 53),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1421,(R Z2220 u123 123),(R u121 Z2944 121)⟩,⟨⟨Z751,Z4150,Z751,Z751⟩,(R u91 Z1572 91),Z2420,(R u112 Z3307 112)⟩,⟨Z981,Z1748,(R Z2644 u123 123),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3907 u90 90),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1035,Z1795,Z2691⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3984 u90 90),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1215,(R u71 Z1993 71),Z2836⟩,⟨⟨Z619,Z4081,Z619,Z619⟩,Z1483,Z2309,Z3158⟩,⟨Z840,Z1620,(R u112 Z2483 112),Z3380⟩⟩,⟨⟨⟨Z141,(R Z3929 u53 53),Z141,Z141⟩,(R u6 Z1076 6),Z1835,Z2745⟩,⟨⟨Z421,(R Z4006 u53 53),Z421,Z421⟩,(R u91 Z1356 91),(R u112 Z2048 112),Z2856⟩,⟨⟨(R u70 Z673 70),Z4100,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,(R u42 Z2348 42),(R u61 Z3227 61)⟩,⟨(R Z896 u90 90),(R u65 Z1670 65),Z2560,Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3946,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),Z1890,(R Z2778 u53 53)⟩,⟨⟨Z504,(R Z4027 u53 53),Z504,Z504⟩,Z1393,Z2188,Z2896⟩,⟨⟨(R u71 Z717 71),Z4130,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1544,(R Z2404 u48 48),Z3295⟩,⟨(R u91 Z939 91),(R u42 Z1707 42),Z2594,Z3635⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3968,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1170,(R u70 Z1944 70),Z2797⟩,⟨⟨Z560,Z4047,Z560,Z560⟩,Z1455,(R u112 Z2255 112),Z3096⟩,⟨⟨(R u112 Z772 112),Z4154,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u91 Z1578 91),Z2425,Z3312⟩,⟨Z988,Z1754,Z2675,Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
