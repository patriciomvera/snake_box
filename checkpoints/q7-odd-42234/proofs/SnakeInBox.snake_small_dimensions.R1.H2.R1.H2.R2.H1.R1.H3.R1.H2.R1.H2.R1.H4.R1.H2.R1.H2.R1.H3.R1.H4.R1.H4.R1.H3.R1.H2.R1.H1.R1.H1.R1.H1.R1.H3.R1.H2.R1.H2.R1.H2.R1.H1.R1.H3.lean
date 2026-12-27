import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375425) (lf 155653) (lf 155653)) (lf 10994736874783114616866) (lf 6912925767) (lf 128108608413863)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 5839167571) (lf 68726792429645)) (node (node (lf 32437539397651) (lf 17046683653) (lf 32437539397651) (lf 32437539397651)) (lf 66524279119897) (lf 122610379350171) (lf 16712016057)) (node (node (lf 270361) (lf 139650057355316) (lf 270361) (lf 270361)) (lf 1564735) (lf 6376103969) (lf 3178773))) (node (node (node (lf 368657) (lf 3195211) (lf 368657) (lf 368657)) (lf 7315267629) (lf 1663051) (lf 8121032805)) (node (node (lf 30238247673875) (lf 3482023) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 121510599237829) (lf 8523735147)) (node (node (lf 1946378261) (lf 10200743953) (lf 1946378261) (lf 1946378261)) (lf 33539064422427) (lf 68725718605853) (lf 210015244632158)) (node (node (lf 55528894275619) (lf 128655343566906) (lf 55528894275619) (lf 55528894275619)) (lf 96114251522628260181950494) (lf 1876195) (lf 3244315))) (node (node (node (lf 647215) (lf 3408215) (lf 647215) (lf 647215)) (lf 1433647) (lf 6241755205) (lf 13355938164705535475786)) (node (node (lf 100066162573463) (lf 3539321) (lf 100066162573463) (lf 100066162573463)) (lf 828761849185206420) (lf 1540278906820018198) (lf 131407411994799)) (node (node (lf 12684861589) (lf 15435874321) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 1135028616763703500) (lf 3187075)) (node (node (lf 10847144907794593103878) (lf 136353804124246) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 4228325409) (lf 130307766132963) (lf 3227943))) (node (node (node (lf 1712273) (lf 3473761) (lf 1712273) (lf 1712273)) (lf 11745452199) (lf 7449731147) (lf 1071985919098699946)) (node (node (lf 119307280507029) (lf 3539327) (lf 119307280507029) (lf 119307280507029)) (lf 100617327796375) (lf 136354006204568) (lf 202317522370608)) (node (node (lf 10805829787) (lf 125354526933016) (lf 10805829787) (lf 10805829787)) (lf 8389107741) (lf 69825364451415) (lf 3211529)) (node (node (lf 828759099600830600) (lf 138553901154406) (lf 828759099600830600) (lf 828759099600830600)) (lf 1859787) (lf 57731273252903) (lf 3522869)))) (node (node (node (node (lf 73733) (lf 3506497) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 15503843527) (lf 1071984270166999238)) (node (node (lf 46732801187861) (lf 3457387) (lf 46732801187861) (lf 46732801187861)) (lf 3959840803) (lf 5839151123) (lf 130307900350637)) (node (node (lf 10404224882845128286226) (lf 12080021511) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 122060556427418) (lf 2072701)) (node (node (lf 2617548835) (lf 119858981978166) (lf 2617548835) (lf 2617548835)) (lf 8523341883) (lf 23623090208) (lf 3162391))) (node (node (node (lf 1286289) (lf 3375437) (lf 1286289) (lf 1286289)) (lf 90673421238059478307651620) (lf 1486246156383649867) (lf 136904835916005)) (node (node (lf 47832447000599) (lf 3391859) (lf 47832447000599) (lf 47832447000599)) (lf 11363464594523139899412) (lf 120960776315076) (lf 7449927759)) (node (node (lf 4093911069) (lf 12214255633) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 8389369933) (lf 1720444884026638398)) (node (node (lf 10773348927599370608644) (lf 117661971955796) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 140200551866543) (lf 1876069) (lf 3522845))) (node (node (node (lf 1695889) (lf 3539287) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 13758980293) (lf 13355938164155175485482)) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (lf 31339772698647) (lf 122610110881943) (lf 140203773452463)) (node (node (lf 1302559) (lf 16643981329) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 1135028616360984732) (lf 3252619)) (node (node (lf 15503646887) (lf 126458467762266) (lf 15503646887) (lf 15503646887)) (lf 4094042145) (lf 125909316706469) (lf 3244331))) (node (node (node (lf 5570207763) (lf 3309923) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 14027448523) (lf 7315742797)) (node (node (lf 119307280490633) (lf 10200743941) (lf 119307280490633) (lf 119307280490633)) (lf 828762948696850582) (lf 52233044189211) (lf 811059)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 122610245099727) (lf 3195149)) (node (node (lf 1044936280432230536) (lf 139653681234026) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 6778626117) (lf 61029808136231) (lf 3473719)))) (node (node (node (node (lf 73735) (lf 3227975) (lf 73735) (lf 73735)) (lf 128655344107691) (lf 7047012421) (lf 1071983720075411622)) (node (node (lf 117108525703317) (lf 3342701) (lf 117108525703317) (lf 117108525703317)) (lf 12550856883) (lf 51132995625029) (lf 139104127590573)) (node (node (lf 120407194837147) (lf 14362001415) (lf 120407194837147) (lf 120407194837147)) (lf 12416622745) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 2886000675) (lf 136351656640566) (lf 2886000675) (lf 2886000675)) (lf 8523341871) (lf 7181475939) (lf 3375385))) (node (node (node (lf 1679517) (lf 3342675) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 14698537163) (lf 136355080093924)) (node (node (lf 47832447049751) (lf 3539315) (lf 47832447049751) (lf 47832447049751)) (lf 103915996995749) (lf 990910679573102740) (lf 69826438324327)) (node (node (lf 6241624093) (lf 14227767313) (lf 6241624093) (lf 6241624093)) (lf 103916399648939) (lf 105181121517887267174711324) (lf 140203706269886)) (node (node (lf 125906229502117) (lf 128657088397396) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 55531981545509) (lf 3457315))) (node (node (node (lf 113261375897744) (lf 3490139) (lf 113261375897744) (lf 113261375897744)) (lf 4228243495) (lf 15906513101) (lf 130307900334251)) (node (node (lf 31338296188951) (lf 3506557) (lf 31338296188951) (lf 31338296188951)) (lf 93694038668630720082395158) (lf 122060220711062) (lf 1144045712696787118)) (node (node (lf 6375612447) (lf 17046683665) (lf 6375612447) (lf 6375612447)) (lf 33539064504349) (lf 8523604059) (lf 3350935)) (node (node (lf 11208532105) (lf 139652607492186) (lf 11208532105) (lf 11208532105)) (lf 1441185969645944864) (lf 130307497435301) (lf 3440941))) (node (node (node (lf 3422773267) (lf 3457381) (lf 3422773267) (lf 3422773267)) (lf 401455) (lf 14966972619) (lf 59930565189677)) (node (node (lf 7969714099905612644488) (lf 14227767301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655861) (lf 52232909905947) (lf 1851570)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 140202699612319) (lf 3326221)) (node (lf 58827026571307) (lf 14295867589) (lf 13208337187768711561254) (lf 3391803)))) (node (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 180324605132808) (lf 7047274597)) (node (node (lf 116558702772373) (lf 3375473) (lf 116558702772373) (lf 116558702772373)) (lf 33538661834789) (lf 1531274456545771588) (lf 1135037413930401964)) (node (node (lf 119857371906203) (lf 15704342535) (lf 119857371906203) (lf 119857371906203)) (lf 1116994424628740248) (lf 6241869853) (lf 16980484285)) (node (node (lf 87650737709102135901454371) (lf 117660227125306) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705591) (lf 7181459491) (lf 3490073))) (node (node (node (lf 385041) (lf 3473749) (lf 385041) (lf 385041)) (lf 12684992677) (lf 1053962173398221003) (lf 59930565173291)) (node (node (lf 100615985504407) (lf 3424633) (lf 100615985504407) (lf 100615985504407)) (lf 101716973625493) (lf 52232641372183) (lf 69826438291503)) (node (node (lf 14832345243) (lf 14630469649) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 139103053766861) (lf 2081020)) (node (node (lf 56628003266595) (lf 119861129461846) (lf 56628003266595) (lf 56628003266595)) (lf 1144019320927797406) (lf 13134568226422340206628) (lf 3227941))) (node (node (node (lf 401425) (lf 3342687) (lf 401425) (lf 401425)) (lf 11879702699) (lf 8707854109071898132676) (lf 1071986469458690250)) (node (node (lf 10330428900450345598984) (lf 3408255) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579666835849238) (lf 136903762026649) (lf 7449944113)) (node (node (lf 4228112407) (lf 102264782405656) (lf 4228112407) (lf 4228112407)) (lf 4094074925) (lf 6376054815) (lf 3514795)) (node (node (lf 15637880997) (lf 138553766936676) (lf 15637880997) (lf 15637880997)) (lf 1663173) (lf 1062975421309026468) (lf 3391797))) (node (node (node (lf 29138736029715) (lf 3408231) (lf 29138736029715) (lf 29138736029715)) (lf 1466419) (lf 16040845519) (lf 7315693645)) (node (node (lf 7969822190145161560200) (lf 15435874309) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639543) (lf 12765570287955624935450) (lf 25233924152)) (node (node (lf 2214846489) (lf 126455917625396) (lf 2214846489) (lf 2214846489)) (lf 1135011022429913260) (lf 1004422578034032798) (lf 3260687)) (node (lf 58827026554915) (lf 125358554316997) (lf 128108608643271) (lf 3277117))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 286725) (lf 286725)) (lf 10994736881380318609451) (lf 56630687948871) (lf 131407143526599)) (node (node (lf 29139004497941) (lf 3359083) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 6107603027) (lf 110016824868412175078228012)) (node (node (lf 50031738724379) (lf 139271) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 121510733373595) (lf 16711884985)) (node (node (lf 88521290514576) (lf 102266795671606) (lf 88521290514576) (lf 88521290514576)) (lf 4228341815) (lf 23623090268) (lf 3195157))) (node (node (node (lf 630801) (lf 3244363) (lf 630801) (lf 630801)) (lf 4094009381) (lf 58829979623499) (lf 860261)) (node (node (lf 47830433718291) (lf 3506545) (lf 47830433718291) (lf 47830433718291)) (lf 11363464596172608782372) (lf 121510599237781) (lf 7449960527)) (node (node (lf 4093878299) (lf 10201735192) (lf 4093878299) (lf 4093878299)) (lf 94902964506261946789871642) (lf 6241820749) (lf 210015244632126)) (node (node (lf 55528894341157) (lf 136351925076026) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309487) (lf 15772475619) (lf 3277083))) (node (node (node (lf 9961593105864873607174) (lf 3424599) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719403) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 117658348617879) (lf 3187075) (lf 117658348617879) (lf 117658348617879)) (lf 846776247694688404) (lf 1540282755446259734) (lf 140203773485263)) (node (node (lf 14832345237) (lf 15436226662) (lf 14832345237) (lf 14832345237)) (lf 846779546229620890) (lf 995415378645057692) (lf 3195139)) (node (node (lf 10847144912193109417990) (lf 138552827412566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 4228259873) (lf 128108474425541) (lf 3309863))) (node (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 6375989319) (lf 1941613)) (node (node (lf 119307280507017) (lf 57349) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 1794139) (lf 202317522337840)) (node (node (lf 10805829783) (lf 126454038577176) (lf 10805829783) (lf 10805829783)) (lf 68723570810925) (lf 69825364418639) (lf 3227913)) (node (node (lf 1044936280432230564) (lf 139653412798566) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 124258371551428) (lf 61029808365639) (lf 3359031)))) (node (node (node (node (lf 172037) (lf 3522881) (lf 172037) (lf 172037)) (lf 129205167055019) (lf 15503909063) (lf 1071984270166999206)) (node (node (lf 83417800140907063963435012) (lf 3506539) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3959840787) (lf 6107586579) (lf 139104127639757)) (node (node (lf 10404368998033204142098) (lf 12214255623) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416639129) (lf 999920078253801626) (lf 208915598770268)) (node (node (lf 2885984291) (lf 125356540198966) (lf 2885984291) (lf 2885984291)) (lf 4228309039) (lf 23623073824) (lf 3211543))) (node (node (node (lf 1417361) (lf 3391821) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 14698520779) (lf 15638257893)) (node (node (lf 30238650327059) (lf 3424627) (lf 30238650327059) (lf 30238650327059)) (lf 11363464596172608667668) (lf 120960776315028) (lf 7449927727)) (node (node (lf 6241394717) (lf 12215001142) (lf 6241394717) (lf 6241394717)) (lf 11584825526706189451290) (lf 8389369885) (lf 17114718431)) (node (node (lf 12148121765) (lf 119860995244116) (lf 12148121765) (lf 12148121765)) (lf 140200551866527) (lf 57731139264549) (lf 3359007))) (node (node (node (lf 1433759) (lf 3359067) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 14832738507) (lf 131407546245347)) (node (node (lf 18143619768341) (lf 3416479) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 122060287959238) (lf 1144045712696983758)) (node (node (lf 2214846491) (lf 16644186232) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 1826911) (lf 3260675)) (node (node (lf 127005875364007) (lf 128657491050586) (lf 127005875364007) (lf 127005875364007)) (lf 3825606689) (lf 130307766132933) (lf 3260715))) (node (node (node (lf 1812127763) (lf 3375461) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 14966989007) (lf 7315742765)) (node (node (lf 119309428007061) (lf 12080021509) (lf 119309428007061) (lf 119309428007061)) (lf 855785096552431766) (lf 51133398278219) (lf 679987)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 140202699612375) (lf 3244301)) (node (node (lf 1044936280432214152) (lf 138555109113976) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 6778691653) (lf 13208364209916567371846) (lf 3506487)))) (node (node (node (node (lf 188423) (lf 3375433) (lf 188423) (lf 188423)) (lf 128655344124075) (lf 4765294601) (lf 1908841)) (node (node (lf 117110136316053) (lf 3211631) (lf 117110136316053) (lf 117110136316053)) (lf 102266796671155) (lf 51132995624981) (lf 1135037413930598604)) (node (node (lf 120409073885339) (lf 14630469639) (lf 120409073885339) (lf 120409073885339)) (lf 16711622837) (lf 6241869909) (lf 1711436585126035516)) (node (node (lf 3422871587) (lf 138550679928886) (lf 3422871587) (lf 3422871587)) (lf 8523341855) (lf 6778806307) (lf 3408153))) (node (node (node (lf 1679533) (lf 3375445) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 15772278987) (lf 1925227)) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996995733) (lf 1761367) (lf 61030076833871)) (node (node (lf 85837127663781805736280084) (lf 14228267092) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399648923) (lf 121510733455565) (lf 17114833145)) (node (node (lf 125356406571173) (lf 136353669906516) (lf 125356406571173) (lf 125356406571173)) (lf 1144019321196298414) (lf 57731139018789) (lf 3522851))) (node (node (node (lf 1187857) (lf 3277149) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 14832738501) (lf 130307900137643)) (node (node (lf 18143619751945) (lf 3539325) (lf 18143619751945) (lf 18143619751945)) (lf 11437260579666835947558) (lf 136903762043093) (lf 1144045712428351662)) (node (node (lf 2080595991) (lf 17046839422) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 6376087583) (lf 3416479)) (node (node (lf 15637733541) (lf 126459138850916) (lf 15637733541) (lf 15637733541)) (lf 1441185969377509408) (lf 1062977070778040516) (lf 3522861))) (node (node (node (lf 5570256915) (lf 3506533) (lf 5570256915) (lf 5570256915)) (lf 401453) (lf 16040714443) (lf 68726792478797)) (node (node (lf 7969822190145161576596) (lf 14362001413) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 52232909840411) (lf 2039929)) (node (node (lf 14966841503) (lf 117659824472116) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 140202699579599) (lf 3162383)) (node (lf 32438613270563) (lf 15369609413) (lf 13208364209916567142438) (lf 3440955)))) (node (node (node (node (lf 9739988966106397196292) (lf 3490121) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315234859) (lf 1477237857080344584) (lf 8121032807)) (node (node (lf 116560313385109) (lf 3408241) (lf 116560313385109) (lf 116560313385109)) (lf 33538661834773) (lf 1531274456545771540) (lf 1135037413527748780)) (node (node (lf 119859250954395) (lf 16643981319) (lf 119859250954395) (lf 119859250954395)) (lf 1531963) (lf 51133398294605) (lf 16980353213)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 13060772241828668530722) (lf 3522841))) (node (node (node (lf 647185) (lf 3490133) (lf 647185) (lf 647185)) (lf 15906218149) (lf 1679437) (lf 61030076801099)) (node (node (lf 118208171548823) (lf 3449251) (lf 118208171548823) (lf 118208171548823)) (lf 103915996881045) (lf 1540282755446358086) (lf 110621361574202983892762670)) (node (node (lf 10805813397) (lf 14630920282) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 139103053766813) (lf 2081016)) (node (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 4228358193) (lf 13134550210374361710628) (lf 3309861))) (node (node (node (lf 1187977) (lf 3375457) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 1695823) (lf 1071986469458690218)) (node (node (lf 10330428900450345582600) (lf 3441023) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579116744491030) (lf 136354006221012) (lf 7315726385)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 4094074909) (lf 8523604047) (lf 3547567)) (node (node (lf 15637717129) (lf 139653278580836) (lf 15637717129) (lf 15637717129)) (lf 1859781) (lf 1062977070777794724) (lf 3424565))) (node (node (node (lf 46730922074131) (lf 3424615) (lf 46730922074131) (lf 46730922074131)) (lf 3691421747) (lf 8781650092566125297862) (lf 7315693613)) (node (node (lf 1269787) (lf 15704342533) (lf 1269787) (lf 1269787)) (lf 66524279136281) (lf 12765561280206010400794) (lf 206716307046456)) (node (node (lf 270367) (lf 128654940913716) (lf 270367) (lf 270367)) (lf 1135011022429913244) (lf 1144036915530088606) (lf 3293455)) (node (lf 58827831894059) (lf 1630279) (lf 128108608643239) (lf 3244351))))) (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 12027736550504854511622) (lf 131407143526567)) (node (node (lf 46731190542357) (lf 3391851) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 5704933395) (lf 139104127639781)) (node (node (lf 50031738740763) (lf 1187847) (lf 50031738740763) (lf 50031738740763)) (lf 12416639157) (lf 122610245001371) (lf 136904835801273)) (node (node (lf 88521290481808) (lf 116560447045686) (lf 88521290481808) (lf 88521290481808)) (lf 4228341807) (lf 193520355475488) (lf 3227925))) (node (node (node (lf 237573) (lf 3260747) (lf 237573) (lf 237573)) (lf 7315234853) (lf 58829979639883) (lf 8121032805)) (node (node (lf 30238650343447) (lf 3539313) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608782356) (lf 119311307415701) (lf 7449960495)) (node (node (lf 6241361947) (lf 12080021521) (lf 6241361947) (lf 6241361947)) (lf 11584834534455804051498) (lf 8389369941) (lf 210015244501054)) (node (node (lf 10773132750418740527108) (lf 138550948364346) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 105015911309471) (lf 1892579) (lf 3391773))) (node (node (node (lf 1302673) (lf 3473751) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 7315628109) (lf 13355938164705535279146)) (node (node (lf 117659959230615) (lf 3219847) (lf 117659959230615) (lf 117659959230615)) (lf 846777897163456660) (lf 12617996332616565440534) (lf 140203773485231)) (node (node (lf 14832607389) (lf 15704342545) (lf 14832607389) (lf 14832607389)) (lf 855786745484361882) (lf 1135028616763703452) (lf 3219847)) (node (node (lf 12282355879) (lf 139652339056726) (lf 12282355879) (lf 12282355879)) (lf 4094107697) (lf 128108474425509) (lf 3162411))) (node (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 7449731143) (lf 7315742821)) (node (node (lf 119309428007063) (lf 139269) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530086) (lf 52233044189267) (lf 202317388120112)) (node (node (lf 12819112095) (lf 128653061865496) (lf 12819112095) (lf 12819112095)) (lf 68723570810909) (lf 69825364418591) (lf 3326217)) (node (node (lf 1044931881714614408) (lf 136355146301546) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 1613893) (lf 61029808365607) (lf 3408183)))) (node (node (node (node (lf 303109) (lf 3547567) (lf 303109) (lf 303109)) (lf 102266259734699) (lf 127008023109831) (lf 1044962122311188646)) (node (node (lf 83418980732527781374738436) (lf 3539307) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282405043) (lf 12470404365078758055954) (lf 139104127639725)) (node (node (lf 10404369013426501156891) (lf 12482723847) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711622839) (lf 120960977551514) (lf 208915598770236)) (node (node (lf 3422855203) (lf 126456051843126) (lf 3422855203) (lf 3422855203)) (lf 4228309023) (lf 1859683) (lf 3227927))) (node (node (node (lf 1679505) (lf 3440973) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 15772262603) (lf 16712016103)) (node (node (lf 47830836371475) (lf 3473779) (lf 47830836371475) (lf 47830836371475)) (lf 103916265447603) (lf 118761551593620) (lf 8523735119)) (node (node (lf 4093878293) (lf 12482723857) (lf 4093878293) (lf 4093878293)) (lf 11584834533905444192282) (lf 68725718556749) (lf 17114718399)) (node (node (lf 15369347237) (lf 125358553464916) (lf 15369347237) (lf 15369347237)) (lf 140200551833775) (lf 59930162520133) (lf 3359011))) (node (node (node (lf 1695903) (lf 3391835) (lf 1695903) (lf 1695903)) (lf 4228243499) (lf 15906480331) (lf 131407546245323)) (node (node (lf 13745439023113) (lf 3441021) (lf 13745439023113) (lf 13745439023113)) (lf 30239992635415) (lf 122060287959190) (lf 1144045712696983726)) (node (node (lf 2214846487) (lf 16912449553) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 6376087639) (lf 3293443)) (node (node (lf 126456052433063) (lf 136354072559706) (lf 126456052433063) (lf 126456052433063)) (lf 1441185969646010416) (lf 130307766132901) (lf 3309867))) (node (node (node (lf 3422740499) (lf 3391845) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715651750) (lf 16040730831) (lf 68726792478821)) (node (node (lf 119307817394313) (lf 12214255621) (lf 119307817394313) (lf 119307817394313)) (lf 855784546461073558) (lf 51133398278171) (lf 203416228479026)) (node (node (lf 14966579355) (lf 100067638165556) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 122610245099679) (lf 3260685)) (node (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 55531042086981) (lf 13208364209916567371814) (lf 3522871)))) (node (node (node (node (lf 319495) (lf 3408201) (lf 319495) (lf 319495)) (lf 1417261) (lf 7047012361) (lf 7047274597)) (node (node (lf 117110136348821) (lf 3285391) (lf 117110136348821) (lf 117110136348821)) (lf 1482805) (lf 46734814781461) (lf 1135037413930598572)) (node (node (lf 120409073901723) (lf 15301640199) (lf 120409073901723) (lf 120409073901723)) (lf 136901614280857) (lf 6241869901) (lf 1711436585126035516)) (node (node (lf 6644097059) (lf 139650191573046) (lf 6644097059) (lf 6644097059)) (lf 34638576148527) (lf 7181492323) (lf 3424537))) (node (node (node (lf 112161730035856) (lf 3391829) (lf 112161730035856) (lf 112161730035856)) (lf 12685025453) (lf 129207314800843) (lf 61030211084387)) (node (node (lf 84023517438318590189256710) (lf 3375481) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 99517816152213) (lf 52232641470487) (lf 61030076833839)) (node (node (lf 10537361557) (lf 14362001425) (lf 10537361557) (lf 10537361557)) (lf 105015911276715) (lf 139103053766869) (lf 17047716088)) (node (node (lf 1368103) (lf 138552693194836) (lf 1368103) (lf 1368103)) (lf 1144019321196298398) (lf 59930162274341) (lf 3178789))) (node (node (node (lf 139273) (lf 3342685) (lf 139273) (lf 139273)) (lf 7449600047) (lf 15906480325) (lf 131407411962027)) (node (node (lf 10330428900450345598996) (lf 3359103) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947542) (lf 119311441764505) (lf 7449976937)) (node (node (lf 4228112411) (lf 98966247473176) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 6376054863) (lf 3449251)) (node (node (lf 15637880999) (lf 128658162139236) (lf 15637880999) (lf 15637880999)) (lf 1441184869865881632) (lf 1062977070778040484) (lf 3440943))) (node (node (node (lf 82814444134824463330082835) (lf 3539301) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702701) (lf 14966972615) (lf 68726792478765)) (node (node (lf 7969822186296669536392) (lf 14630469637) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 12765570287955625001034) (lf 25233924200)) (node (node (lf 8191210140627843104918) (lf 119858847760436) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 140202699579551) (lf 3211535)) (node (lf 58826892337187) (lf 15369674949) (lf 13208364209366475784230) (lf 3522875)))) (node (node (node (node (lf 10201727113) (lf 3539273) (lf 10201727113) (lf 10201727113)) (lf 3288703013) (lf 180326886850568) (lf 860263)) (node (node (lf 116560313417877) (lf 3441009) (lf 116560313417877) (lf 116560313417877)) (lf 29140480991253) (lf 1531270608053633044) (lf 1957999)) (node (node (lf 119859250970779) (lf 16912449543) (lf 119859250970779) (lf 119859250970779)) (lf 34638710399019) (lf 68725718605909) (lf 139104060407996)) (node (node (lf 29140078338083) (lf 125356808634426) (lf 29140078338083) (lf 29140078338083)) (lf 69823216705567) (lf 15504023779) (lf 3162395))) (node (node (node (lf 385055) (lf 3539285) (lf 385055) (lf 385055)) (lf 15906349229) (lf 5167996997) (lf 61030076801067)) (node (node (lf 118209782161559) (lf 3473785) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163571364) (lf 12617996332616565440534) (lf 140203773485287)) (node (node (lf 12684894365) (lf 15301640209) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 139103053717709) (lf 2064632)) (node (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 4228358177) (lf 13134568224772871192612) (lf 3162407))) (node (node (node (lf 1319057) (lf 3408225) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 5302214727) (lf 1071986469458493610)) (node (node (lf 84122774184073) (lf 3473791) (lf 84122774184073) (lf 84122774184073)) (lf 105015642841255) (lf 119311374647448) (lf 202317522370664)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (lf 8389107765) (lf 8523603999) (lf 3383707)) (node (node (lf 15637881009) (lf 128658296356966) (lf 15637881009) (lf 15637881009)) (lf 1663175) (lf 1892455) (lf 3473717))) (node (node (node (lf 29139004465171) (lf 3457383) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 14027440272) (lf 8389501005)) (node (node (lf 17044376608787) (lf 16643981317) (lf 17044376608787) (lf 17044376608787)) (lf 3825639449) (lf 12765570287405265141786) (lf 206716307046456)) (node (node (lf 2214830105) (lf 136351522422836) (lf 2214830105) (lf 2214830105)) (lf 1135011022429847708) (lf 1144036915530023070) (lf 3326223)) (node (lf 58827831861283) (lf 5839118407) (lf 131407277777095) (lf 3309887))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3473729) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 129204361732267) (lf 14430101703) (lf 131407143297191)) (node (node (lf 46732801155093) (lf 3441003) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 6107619411) (lf 130307900350669)) (node (node (lf 50031738707987) (lf 10200743943) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 122060556427466) (lf 136904768684216)) (node (node (lf 88521156264080) (lf 117659958689846) (lf 88521156264080) (lf 88521156264080)) (lf 4228341791) (lf 193520355475488) (lf 3277077))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315365933) (lf 1486237360290627659) (lf 991337)) (node (node (lf 47830836387863) (lf 3359091) (lf 47830836387863) (lf 47830836387863)) (lf 11363446580124630417428) (lf 121510330671253) (lf 8523735143)) (node (node (lf 2214830101) (lf 12080783412) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 6241820701) (lf 1720444884026638398)) (node (node (lf 10773348923200854310916) (lf 139650460008506) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 140200551866551) (lf 1925347) (lf 3440925))) (node (node (node (lf 1433745) (lf 3490135) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 12249124504285601153092) (lf 13355929156955920744490)) (node (node (lf 117659959279767) (lf 3375485) (lf 117659959279767) (lf 117659959279767)) (lf 1499191) (lf 122610110881991) (lf 140203773452495)) (node (node (lf 8117414157133615939732) (lf 15704662122) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 1135028616763637916) (lf 3227907)) (node (node (lf 15503581351) (lf 125358956118106) (lf 15503581351) (lf 15503581351)) (lf 4094107681) (lf 130307497681061) (lf 3195179))) (node (node (node (lf 3422724115) (lf 3539297) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 7449862223) (lf 8389501035)) (node (node (lf 119307817394325) (lf 1187845) (lf 119307817394325) (lf 119307817394325)) (lf 855785096552530070) (lf 52233044189259) (lf 811091)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 95509714816837451367415836) (lf 105785658223678075989245982) (lf 3178765)) (node (node (lf 1044936279761125512) (lf 138554169589866) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 5704884293) (lf 56631493189671) (lf 3424567)))) (node (node (node (node (lf 565253) (lf 3342661) (lf 565253) (lf 565253)) (lf 128654538801323) (lf 126458200178887) (lf 1071984270166769830)) (node (node (lf 99516339658901) (lf 3309933) (lf 99516339658901) (lf 99516339658901)) (lf 12550840499) (lf 1744981) (lf 139104127590605)) (node (node (lf 102815008792731) (lf 14227767303) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 122060489179290) (lf 208915598639164)) (node (node (lf 6644080675) (lf 128655075131446) (lf 6644080675) (lf 6644080675)) (lf 8523341879) (lf 6913040483) (lf 3277079))) (node (node (node (lf 1417373) (lf 3195219) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 129207314784459) (lf 16712016101)) (node (node (lf 47832446984211) (lf 3506547) (lf 47832446984211) (lf 47832446984211)) (lf 101716973740181) (lf 120960574849172) (lf 8523735087)) (node (node (lf 6241361941) (lf 12483436602) (lf 6241361941) (lf 6241361941)) (lf 105016045559987) (lf 68725718556701) (lf 17114587327)) (node (node (lf 15369412773) (lf 126458065109076) (lf 15369412773) (lf 15369412773)) (lf 140200551833759) (lf 59930162520101) (lf 3391779))) (node (node (node (lf 1695919) (lf 3440987) (lf 1695919) (lf 1695919)) (lf 7449468971) (lf 14027432133) (lf 131407546245291)) (node (node (lf 18143619768329) (lf 3473789) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 118761685827734) (lf 1076488969238724782)) (node (node (lf 4228128799) (lf 16912621692) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 6376087631) (lf 3326211)) (node (node (lf 12416508069) (lf 138553095848026) (lf 12416508069) (lf 12416508069)) (lf 1441185969646010400) (lf 128108474179749) (lf 3391789))) (node (node (node (lf 5570224147) (lf 3424613) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 13893198023) (lf 59930565189709)) (node (node (lf 6789122479188201341064) (lf 12482723845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 52232909905995) (lf 1859763)) (node (node (lf 12819095703) (lf 102266661453876) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 140202699612367) (lf 3293453)) (node (node (lf 32438747504683) (lf 139654889193596) (lf 32438747504683) (lf 32438747504683)) (lf 11953940565911115702276) (lf 108202919607636519910162470) (lf 3359035)))) (node (node (node (node (lf 581639) (lf 3424585) (lf 581639) (lf 581639)) (lf 3288703019) (lf 180326886850628) (lf 66527500755045)) (node (node (lf 98966516727957) (lf 3342703) (lf 98966516727957) (lf 98966516727957)) (lf 31339638579221) (lf 51132995510293) (lf 1067481769849749676)) (node (node (lf 102265185861787) (lf 15435874311) (lf 102265185861787) (lf 102265185861787)) (lf 16711622809) (lf 8389369947) (lf 16980484317)) (node (node (lf 6644129827) (lf 116560715481146) (lf 6644129827) (lf 6644129827)) (lf 34638576148511) (lf 6913024035) (lf 3473689))) (node (node (node (lf 253969) (lf 3424597) (lf 253969) (lf 253969)) (lf 15906250925) (lf 15772377291) (lf 59930565173323)) (node (node (lf 84023517546408279781031942) (lf 3408249) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103916265447573) (lf 47834326425623) (lf 69826438291535)) (node (node (lf 12684861595) (lf 14362484822) (lf 12684861595) (lf 12684861595)) (lf 105015911276699) (lf 121510733455517) (lf 17047716088)) (node (node (lf 30239724199971) (lf 139652204838996) (lf 30239724199971) (lf 30239724199971)) (lf 1144019321196232862) (lf 13134568226422340206660) (lf 3195173))) (node (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (lf 91277957943850287122169894) (lf 15906611405) (lf 131407411765419)) (node (node (lf 10330428896601853558792) (lf 3383707) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437233557518980268054) (lf 136903762043033) (lf 7449976881)) (node (node (lf 6375596059) (lf 100065759117336) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 8523604055) (lf 3482023)) (node (node (lf 15637733513) (lf 136354743648356) (lf 15637733513) (lf 15637733513)) (lf 1630405) (lf 1044961022799544484) (lf 3375413))) (node (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (lf 97318457409680) (lf 16040714439) (lf 8389501029)) (node (node (lf 7969822190145161576584) (lf 15301640197) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825655833) (lf 12765570287955625000986) (lf 206716307046456)) (node (node (lf 1318945) (lf 125356405981236) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 1144036915530088654) (lf 3244303)) (node (lf 58827831877675) (lf 125908377247941) (lf 131407277777123) (lf 3195197)))) (node (node (node (node (lf 237585) (lf 3162443) (lf 237585) (lf 237585)) (lf 4094042157) (lf 180326886834184) (lf 8121032807)) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (lf 31339638464533) (lf 1531274456545656852) (lf 7449960551)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 51133398294557) (lf 2089087)) (node (node (lf 55528357404707) (lf 126456320278586) (lf 55528357404707) (lf 55528357404707)) (lf 69823216672799) (lf 15772459235) (lf 3195163))) (node (node (node (lf 647199) (lf 3359063) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 7315497035) (lf 58830516477995)) (node (node (lf 118209782210711) (lf 3506553) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 1540282755446358038) (lf 131407411994831)) (node (node (lf 14832378013) (lf 15302008932) (lf 14832378013) (lf 14832378013)) (lf 855787295844221082) (lf 139103053717661) (lf 3162371)) (node (node (lf 10846928735012479320070) (lf 128657222615126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 4228325425) (lf 13134568226422339960868) (lf 3211559))) (node (node (node (lf 1450129) (lf 3440993) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 6375989323) (lf 1062978719843958954)) (node (node (lf 101715094462613) (lf 3506559) (lf 101715094462613) (lf 101715094462613)) (lf 105015642841239) (lf 136354006220952) (lf 1657385143260479536)) (node (node (lf 86441664369572614550798358) (lf 119856968712216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107757) (lf 52232909938767) (lf 3178761)) (node (node (lf 15637815433) (lf 136354877866086) (lf 15637815433) (lf 15637815433)) (lf 1859783) (lf 57731273482279) (lf 3506485))) (node (node (node (lf 46731190509587) (lf 3506535) (lf 46731190509587) (lf 46731190509587)) (lf 3557187619) (lf 14027423888) (lf 8389500973)) (node (node (lf 32437673631771) (lf 16912449541) (lf 32437673631771) (lf 32437673631771)) (lf 8120639541) (lf 122610379350219) (lf 16712016089)) (node (node (lf 270365) (lf 138550545711156) (lf 270365) (lf 270365)) (lf 1135011022027194524) (lf 1144036915261587614) (lf 3522835)) (node (lf 10994520702001000833058) (lf 6912860231) (lf 131407277777063) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x10045bdc58f0be12de65b388d516ef1d7442d85570b112dd658c88f096e71c245b8c71f0e712dbe2c786a716db18542f64b338016002406d87910f2a1d743aa88d5100a2cca5b5c1c90c152da614883a7067d2d9e2ab8724966703ec1e783d316ce240439988ff16660d3c1d388ee96cf0094472800111c61c9439185630ac209245974a7794ee2d960c08b638606002c0048b40967b07245704a77804a054c00088e314ee0b1c05b878b0e8a1e7c0848181013e23f459e8381063e2c4c47582fd16b92d862c2872116bf2b1c42d4b5d801a002c00480db05562d6e5a48792967b23f401281530002238c53b82c7016e1e2c3a2879f021604244798181013e2cf25acc26700a12d5e41b8b558b162d3e3aa885e967b2d3c007800b05fa23ac5898b3d12021ccc39788ff151a0d3c28b88f1093e2d4e41d870f0eb2234259ec00f00162cf447885510a261c9424f8a5594aa23525a7c00b0012036c3c987950ea61d543ec880510be2aac4758a991626099c5a74b518a2e16125a7c31b079e0d3c47f873312020edc0b98551151a161428988f0969b2d244014b4b8f321d6445f86f89693232c3ec4b47801e00245a2c613083d2d0e465886c96831be406d88bf167f21943cc4b3d801e00242698a8d159e133c2a5861307f61c9455388de96771a9c5644a7794ee23ca59cca9510b52cde35387228beb1ac42fa4b358fc62cae46b8800964f1d5445c479d91861e72581c8b91176201253bc8ed05ee06040a9800b0012036c3c887950f321d743aa875911aa201445f8b03164e23fc1c0802511ca000447183cf07a60d3c47781090f3e1d143ba8a7712021c94391824908ce010a53bc8e711ca238c53b845b04e2010a593cb2711d92ca639284670e452c0e3cc8759117e1e543aa885f100a1e4c3a988350f221d7446a87e302a62cac59388ff013e003c0058b0312020e3c39282d30df2152c37588fd093a2a344784b0382a603ec04f802511ca00044718b33079e0e2c1c181090f3e1d143ba8043160616242a788f4964f2c9c480838f0e460f4c1248b289657054c1678b2b11fe1e543aa880501f60f3c599c34706ba0d3c47588ef16630a3c19f4b2b8f321d6445f87950eaa20143c8875d11aa2caa597c04302161dd4596c8c50f3d2cae1e9824516522c9c4804b29804a239400088e30e4a1c8c23380430eea1d143cf855102152c9e39986f911f92c9633b861515212c8e21b850c964312ec2328720963f1ab43904b1d8eba23543924b1b86da0cfa58cc00f00162c5258bc1c911f12c56240849c96270a3418482e696230d3c3874b0f8dda1f5c46b88a6961b15a4585c4350a1d2c261f884a8960f1a4401a4b058a4a127a581c56b1603143c57fc3dd09a12bf63878afb916e2be646588c895ef145c3a988c90e1d2bd6269870695e70c340e4862d05d2102c5144a9d801e002c54e4af194761f5a577c86d0bda1d4c43c4add8b1e2b72576c5510e492bae2a584cc95d315b426847e18eb61f82573c75d11aa1c8a572c2a715c71f643a988b70df12b86146830505d12b7e3ac883a95bb003c00680090b7621b43a9881508360fec2674adb90e2228441c4ad990762b5e43287de95ab2054569c8cb10692b46353841f0e462b1c4094acf86261c1a566ca610fb92b2e35386fd15931c8c45a8ac791ae2352562c5eb15872a5445a4ac18dc62afe45c88bb11392af637782bc957715ac2684ab98a2e1c3a55bc3ff0bd52ad62c785ba9567206445088bc956322cc3e04aaf8eba1fba556c8e7074a0e8c0284aab84fa2aa6006800b054d2a9e20d8aa58eb2206a551c4030976119c2f54aa1908622ec46d48119166204254fc4010835157e243855f080612ea54ec483093929ce53987d89537120c4784a99851a0c2417447cb8f4622543e54a9784fa0d4c1514a9591ae21da549c3eb0b752a462c785b8951f05142a3844b08ae197a546c4d309992a2e13d88d511b61d743aa87d710021f9c15283cf01960b52544c24303fd29ee23b8a7a950f1b2423b8050950b16443328642950718b43064a818b2219b43204a7f918e29f646b888294f709ac0284a79840a0d0253bc3ab0752014253ac86d14e7232c45b4a71816202bc50f4a6f85a617b4536c7e914d7228443e4a6980ee126a533c2a303361762532c3ab0aea1cc2531c077054d29863ab887094bf02a416a4a5d87d6126252dc4bf0936296652a883e94af168c3784a558eba20ca529c62f0ba528fe00381a3147d294629c8034949f0dc45174a4d8cb6198411e844d0069292e3ba8769804e1d143b44a498d3e17b2523c73f000d29162d384370cbd290e0448a41800e28fe013873f147b230c3b34a3b91ae1f8a51cc6210b7128de41f875d146b22d437a4a3387f612ea518c8770bd528be346868b006928b621a8a2b8ade141a514c6ef1419289e1cc8722944b19dc511c35d0e19288621883e2943f06ec0de8a1d800e010c3a188c50ee9286e3ba804294331c2c50bc755119928561ed83d90cb1284e1fd85f0942302f42674a0f8c361bda506c1c90c19282e38b84ae9413188437b4a0787ea12b2502c0930959280e17c86f89403186c37a49ff835e175a4fec61b12f127ee4fa81af13ed27e630d89ae93ef0bbc15e89f585f20bfc4b649f393e6275c30a89de93e7188430d89d293e304d408b80450069) (ReplayFast.packedGroup 6 0x2b2656486f4953f2a7c30f8bb8977b0be44764ab5977a2ad44754bbd975a0bfc1df4bbb88362ee640c8757117a1bd255ac09f000223a426a84cd175a0bbc473809301e62ad42554bb78cc6174a5bacb7516312ed62a68584956b04fc55a4bb383920ba25d8c1b505a52ebe1cc8b66953f003c004861f153d2eb61df86f9117a1d5c40c877c97332b4c45b4b7590761bdc3ac88be95bb152c2c24aad871e1c8a3bac5a30c1112e60da82e8877f2ab447e84b90eea184c317862d11ee23e418f886d10de1d4c3aa889b119a289447f873312021a9c37183bf173129565c7870a8eeb0bbc00088e915ba23cc38384d916ea23c441a875310ba1dd447f8733120229542ab83c10b111dd61ae8774971f2b1c4634add800223a4472c4d70e0d12e64758aad11fa2b7417784b9013e2e3c47288ec971f184c164862f0c5a23dc47c858f08020c7c5cf85f095bb23cc47e8aad05de23ac25c86ff0c26027c317862d11ee2b7447c44b9800223a438384d7097223ca5bac4d916e92d4e2e9871709512bbe33186e0956b059c0c14aad91fa2ab457788eb000223a4006800b156a13644788b19171e2ebc41d875311fe1d6442e87330fbe24041558a550aae0ef42c44ab5975a2bbc475800d00162d4c4768ab511e22c645d7883b11fe1d6439987df0e0e2404153827917612ad65a988ed175a2bbc475800d00161c1c55a873312022ec413c8291054e23bc3eb83890eba23545b34bb1813e0b9c1c08b98956b003400588ff06ba0aac55a87db0a221d544668a2509520fd447b4b53975a2bbc475800d001609ec15387d70fb61d743aa88d5119a2d14480873311fe1c1c5128b52975b000418b88e8968b155c5d54aad91fa2bbc475800111d2027c47984d7175a2ab44788b8f0ea620540078009168a1c1a5c7c00f001a002c3ec8835171d2ebe1ae852515692ab6007800d0016002454684cf0e0e0fec23a8613083620543a987d9054e2ab413d88ec955b003400582a7155609e44778aad05cd2ad6006800b15692eb600088e909ae2bbc475809f001a002c18788ed04f60a9c3eb87db0eba1d5446a88cd099a152c5d589010e6615ac47f88f506ba2ae25d5c38f0e492ea62008557174f2d9c5d2caa109752e8e45d884294b3296425d4ba191ae20fa5cec837168f2d3c2c14aef95de12e4309862f0c5a23dc47c831f16862d1a25cc00111d20c540078009173a240439988ff0e0e13644788b190a4a20d43a9881510ba106425c8582973b00044748315013e2e743838a5589b223c458c8a5516cd2e761c0838f162623b2577c8f3000223a418a84d70e0e027c4738aef12021ccc5ce88ff11e214943a888370eaa2334385867716a718bc47b4aef91e60004474831509ae1c1c04f8aef11da2c4c54c838115a22d4a577c6130c5e18b45cc88f711f20b3c2c786a715de0c7a5cfca9510d52d765ae88f8973b0c5426b8093151a03cc2558575027e060a5ccc6130c5e18b447b88f9063e1a9c5b2c8710e461d5c46e4b5d863e23da3fbc8c50fed2cee20085ea960b167c3784af3801a002c572c27b15c91fbe59d86f4800300045b288fc8efb003c0048627083d1d46007800b1609034602187510ef9000657980a911da000404f8b5d01a21fba5bcc353064d1fbe5ce8b9916262a640da82ef0192072447c83810fde23fc3998ad112011fbe1c0828d0dfe239c5bc88ef069e00742008b9f0eba1fbc43b83270dd218742f84b9f801e0024400881307a2106c137861903d606bc47b4b798702003c00483a712022d9c46a88db0eba1d54409887b08021bc420d858d0c3217d45bc88f697332e645cec2fd11d52e6e5b1872097330bbc38388e59532184c00780090c5a239447c4b8590ee235c4094b5d95e602a404f88ed170a1c0c0c080090016036c3ca8755100a1e443ae88d517322c4c17388eb05222d741a488ee97330e041e78b6712021ccc1d388ff069e23ba5c2c18117092e5e377865a970b002400580db0f2a1d5440287910eba23544768b8511d62d741ae834911fe23bc39982911202155c3928b9187022e2a5c2cb1315320a3418483810e0e0f3c1a381d305792bce479809f170a034417b82fd15e623b4475838116252bce5c884d311e22e5c48082f711da2bcc56888f8972f003c005873311fe14945cacb57093d2e4e41a88cb10b92b4600780090c3a2b425c8c8e705ee0bf447688eb16262a640e284cf099a11d40b98050971f0a9c5c6c6eb09392d1e40a8b4697170c341734b898d6e1c825c3c27b054d2e16479809f001e002c004818101b61e543cb87550eae217c40c85890832152c1fd84d096ff152c2c44b798b3e23ea5b1cac710d52d4e47c8601099d2ad61558a7796661c3a000c18100022d8c47e431f801e003455a4001830229dc05488ed013e00041c08b13063e23aa599ca170fb50c7e1c080fb05fa2d741a3831f11de2a9e148833e800329dc05488ed0302054c04f8b7900022402472cb7f08022a9c43f40019666239c39988ff05fa23ac1468a99162606d40e481c5075e0e9c47c805111de116c1a780010eba21dc30e840111c717c43cfc58d0de11dd62928b531631009650b883680030094472800111c6200442d83d104e2010c3ba87450f3e042c2a68b5096f306045bc8a7697071a9c5c0c58f0bd52dfe30981b5039218bc47c88f716fb)) (q (ReplayFast.packedGroup 6 0xf1607e89470b2201dc1e2892318ce24cc63484d7126e12041f5849d10721d5c43886650b7931ae3128a9f152531a64a5894701fa2dde310859116ed319e2c884d9129618945bbc6f5116e1d4c436880b8cca16e23b3c3470e390f1603b880b16ee188c1e247418902126a1e2c9470b2203f44a785b910da21bc3a987550f26217444d88cd182e1c2c0988529120a239c02986e50dba092410f86a3004e1d9c3a0877303020f1402180d502b61622632ca9f0b71318e31086fd14ea16e2630c73312953176016802918b9317e56d849e98bb128c2a14b7796ee03242d4802d005600a434b871d0946026262dc3030df131661c48aec96ef251c3328b7698af0e24626c181079d2dde5bb894b068e01dc07e8c4d124e0c0457182aa989b251c2c882bb056e31342dc886d0ea622dc628c3030df5313602f805b0c2607aa5bbc0c900522ddc49b84d30131202e33289468eb71d6c4054b77868e31344a3873318a2254c46a818116ed315642d858898a71ac42f54c518e66254c627c6a11881313607e89470b22253c3368c17119a1d544378c4b8c4616e2623c9531883155c390471389021494389849a81fb251c2c8819b01fa1d4c43c8bdf1296311c6204713804a1c4a624c1811245311e5ef87031295311633286a10db9310e14182d49883017c02d81e103d606d4309862d1492250a61fc6ff03d5285e50b886e987b0c2414682bc97bf03f43a988b717bd30ee30b86f4987310042f84c378d6217b25efc19b00be016c37a861317bd30d61f485b69867060406a4c31815230be1c182d4985b19b4292870a9857198c614c5110e39309e1f284ae9843198c38e4c178cda1c32603c49d17eb149c3e0c485148119be2c8866f07da16da3d5c7e311ae1e423ccc347057903f60cd805f00b6301c4a180fd129618b438181ea8e8b134c1f5893281fb03f44a3886d0b6517ee34e86088b67164433286210b6d03f6603894310da066c4a3859100be016c1f285b30b6a03f449581c903c20bbc182830b0dfa2f6445c89330eaa217c49180290302162c28882fb812e12ba07ec5b50b66250c4368591120a239c37a88b90eaa217c44e80fd05f617ec1778bd912661b9436e84d50e8a1a944918189038202843a4c0070f7e1d0e46287428e8b08742d986f511721d5444e885f116a1d743f185b50b222414473805317b20fa449986dd09aa1a8c35086a51246254c5fa80a50702010c3b987410ece009c0be8c268bf7027c2da85b303362414473805f00b6014c0f081eb0c0213442a583e90b12160c37286dd029a04ac10e82490d46292a17dc5b30dea22fc3ac879911721d5444e88b50eba1f8c2da886d0b22241447385fb17b224cc37284d5043a248c17d82d704f6305a2fdc5b50b66066c48288e700be016c02981b5031207841778bd907d224cc37286dd09aa0874124892303821ef43a087670f6a009c0d2815f810605f406a40fd8b661bd445c8755113a22d43ae87ab0b6a250c48288e700a624dc2fd818907d21b9436e821d04921a8c0e087bd0f7e1f043a087450e921d9c3a18777004e001c021817f015e03f42ac838d02bd17ee49b85b30dea22d43ae883f0fc61bcc0cd805d00b617ec04f80a91246308417782f501de249c04984da9843066c2da85b30dea22d43ae87e3107e17ec45c8755113a217c4028c2105a60e041c789530dca0f0c36e8c278d3a30965bf8730984705fc525ca4b0085308648288e704f60b2c60b8c1f8446307610e83cc8bf724dc60e8923183e12fc2a5855712a617ec177831105ae09ec49345fb80be016c0f081eb0bfe17ec39886f1070209e416d4c1f8dd60be416b4c1d8de6032426f4c1b87f6130251ec027147a1ef260cc0a90981305e0c68287182b069452387b49827088c10e83d4982302a416b4c07928e1644332869f180d303e5c28416980f185443685b7180e252c606c6f5181722e43aa8c09913a1b72603c61507d624cc2698937180b1004518c6dd1132235c5184c0384f60b52600c6490c8610fc2134bff82f60e341e94bfd862607aa5fdc08305492c560438b1497f306042c44bf786920f3a5fac90511ce014c16982d9031a0a1c0528a1c97e7027c2684bf1830203625f7c2ff04fa0d241514bed8ece009a5f5c2f50df12fa61ae82ff0e1e2f9e57d86f897cb286445c4be3916e2f863a988c917952f7e0f582ef0df12f762408bdb810e126a5ecc62517af0fac2db4bd586021be25e9c8b717a31d4c4648a22948f1d045234bcf880212ea5e6c8bf15be126a5e5c35d0e1d2f2604382a4978f0fac2db8adb0931207e0fb81fd09ee13d4081810708462902393c3890e4d0dee461881e86f30dec0178378978b07240f44bc388a2113c2e94bc1937618544de4bbd8b3a175a5ddc9c509a626da5dcc50f0a0e14ec08b4a518a762942441c713118e1d7444188a70c8213bc3764bad89aa133a58bc2ff0df12a7e53a86f48fdf0efc5d68bb9077e2eb43f788f3153e23c458c88350ea622dc37a8bbd077e027c57081c90c3623e23f7c3bf175a0bbc04f8b170c4e0be4476828d15c20b9c0e4838111f2134439787ef12012c5e1fd8b17081623e258bc61f17752a7e5d683bf153e2ee255acb270de92a7e55a88f3077e027c5e088ed15c22a7c58b4bc1877e0be45d64bbb801e00245dd4bbf914220625dcc2ff11d5) (ReplayFast.packedGroup 6 0x346c65780ef09aa13641778937129615345a74b47968e22e2691c85f0b052d3e3138b4f0b0532be28889231a46252c26989370e66254c2a684870b06217c42e88631176232c4328843109a237c63b84f50e4231a449584210d3a32bc4a34d23924614446938d291a4624da694c8b91176217c2a68c9a9a4f1bcc26f8627197a1bf2692cb5f0b09346e2888d1b09aa134c491894b1a4732f4690c6271a3f1bf45aac8b903022d5268ec1810b0a2d3e5a786fc9a3724dc243854d126e027c25f8c9d993a20fa68bc58b0ebb2194431475392560be41c08a5b0df222d445b875d0ea61f8c4368d17126e133404f82d504f21ba413d86f1124e346425682c307ca066c2e4893f0c4216ea68cc0450126030268bc5111a1315346544755805a00a43aa854699e734244a14cd98cce1c2a3aac94f0caa0e9c495838114b6144401680290a9233cc3788279051e0cdc493850f06ba0bc41ec870f119223343a98755100622dc3ed83cf054a060403b8923095a136466c4cf3929e169c28885a5128633cc686c5a1127d33ce4a3869f0cce1854663c70b195723243a9889b0db9195652d8049008e00b4015802919e6331c399894f0e62151c2a486550d321b3c65589470cce1444023802b0de209e4148828f1256083c49382f106820d742818715119a1d543ed886f054a0a8c03b8d0d127e164407e84ad07ca188c2db4655929e296c288802d0056195419e82790dde0a44147892b1a22249c17886630d360d741fa8715119a1d543ed82a5054601dc0cd84ad0dfe175a32ac6550c9e34443784d158eaa01dc3ed82a49a1706bc1614cc794b61cc46858cc69a1f2bec38a4d0b92960a3c493829112560bd4377827914b61cc467985110092011c022802d005600a468787171a16150c08c8341041e195c35e8943039a283c45b88b90ea61d543ec885f1a2a0fd41f185d903360a9c03b840f095a1354624cc490b15345602f805b005606cc689c63103c9342e1478927052224ac17a86ef04f2296c0248047005614d449986f9116e1d4c4368d11128e1b3c10783410a06342c49f83eb0b65342e37c88b90eaa227442f88b70ea620d445a875d0fc61a7452d85111a160f941eb84990902189c49b858b0dc613441e1809f05a9344621b8a450676143a687c28f124e0a4449582f514b614440168029129e15242a38d0f0d7a10dc4a1850f141e0cec45b8a450ea6198c464870a9a1f253c1478927052224ac17a86ef0a220124023802d00561b3c34c820f068233bc281893f1a1b0fd4685c5d30bfa0f8a679c02b00521c6c679828f06fd34262ce893e99e7296c3988cc78de232ae02480470b4a169c3674a5b94b6331c655854b0a220124022872f0af214044a78d090b0621743a988c919e5337602e805b062a136466e4d09929e249c683c35d0e1e341646487531a0721742c14a7794ee0a8a680c18118ee33fe678858499fb14443874cfb8662197a67cc3530e1d31fe01680290a8d31f61818c7f1246024c63e4cf7851e1bc2679cb11125e33cc5984cf59796249a679c3470e1d33c65d0885a94b732ac52d8049008a14d42bc4cef941219dc5f24ced952a231a675c6e90bd933a602280df0181339e46987e1054533963908ce38dba338646a8cdf91ae226266ec09301f1336e5c7870e99b31be44a54cd7971e1c8266ac28d124d32ae6558cc7998e1ce2669c94719a3295c4a14ccf8b0a1c3c666caf910b9332e02e805b017a332618780f6998f296c02480450a6a15f2655c029005a15ac2a3854b0a221ccc6554cc5928e330e34f8cc18b2a17aa65fc27b0545329603b8ca48eb31d644314cbd80ba016c17782f9060624ac49180bd09aa03da65dc0bd175932961f284ac94b700b40148a5b194a15ac2a14cb1835e07aa553c92f154e24aa652c02d0052150c27f8953191224cc2a58511194a32c44954cb98d3a1c8265bc6a70e4132d643d875511b61c82657c0470056169c657866099670c343834cb18b06216c42e875d0ea6235441a886d196231a44a34cb1996224fc1f5862309321b9c39085b70d3a1a9c33186590b46250a658c04700561a142cf865f195f1bc4148820c994b254c2a58ca4995b198c2db4cab929632a63138ca78b062d3c37a4ca58b06216c651c75d11aa2eaa650c721193f235464ec75d10b6160a64dc1810b09326604382a6992f0e3c5d582d3192b236c3f3c8bb0fcd324e46d8c91917621ea647c8df15be1262645c05d00b60bbc1808c8a991b168c32c4c8b924602f407b4c89805a00a42a44a5b809201142bf802d0052296c2a44c8786920c9a3acc6e50eb2228a641c84710ca1faa52dcc8314b5321642088cb1151320e63086f309b531fe02e805b05de0c0c07b892294b724cc49b8c7f1296296c2a5851100ba016c640892301ee03c417780770df22e643a04c818606060437c8585169f2d3c45c4c7f8092011401680290afe1ccc2a44a5994b21d0252dc9330a9614440248045005a00a42bf854918c224dc04f848114b612fc03b883f18fa1d7449388b5162d31f602e805b008a030c063830701f1296e2408a5a98f72e8445a4c79869224ba63bc0a9097d2e6e4a9894701fa2e6a63ac481093131ce02f805b18e30c345e24c6f97421f5a636c733129d31a635087209737155c2c886650d422e6c2dc4c678666045a3abc30d05d1))) (q (q (ReplayFast.packedGroup 6 0x250c679ccf311b931fe06080f9013a0a3c4f88b3787ba143a3f6c9531256027c1778c7f05aa1fb440688e108162cdc4a14c7f925609ec493831518fd36166c28d6b129624dc014802d09a615226c2cd851256253c49b8a5b0a22133404f8d8b124e36346c8892f070635fa6c8c5110ea624ac52d8937099a027c26583dd0a1e0cdc32a89531b1f0e3c6bf4d8d94b624dc62e84ca9b1732246b5894b14b624dc2668d85008a33740604d7f84f62f2c1788d7e9b130d7404382fd1796233445d88370fb60a946c3c6eb0935361649b8d6b1296296c014802d0a92134c2658ccb1b0a025c1eb84ac9b0b24dc52d84cb051a31726c1cced0e15360645d88169aff23343f382d49afb20343f64d7b9176236c3914d79927e35de2cf85d29aeb10dc32c4d6b863a24da679ca6b0bd5335617086f091731bd445b88cb119221b62888b1119a92066379873c863b0c7445c862709aa248c2888b550de90c7645c831d103222dc465886d19e616944a1861b1ae933ce2d3831c998b1f8c39148198dea28043108cf28fc71a9c35089430b46251a18ec8190de2296c3a984d1013e0c744958c89117209e431386f5116e22d446588d710da1f8c662828f124e0bd416a83810caa0e3c4a94cc59256134404f804501820394313827900be016c4978bb9052610dc5ef893f07060b6c0da81af03c12066205881895970114014811690330fec3a98c891266296c02280291286186c50088bd1142206443e86f107ba143c08b841707d624fc66286851a210c763a988b914b635ac4a18a01116e232c4368d77063a0f742878d6d0de10c7652d8753117224cc6448d6b1286280445b88cb10da35dc44287d90c36011c022804909a202f44918d79128e1b3c2ca869f0de209e414882df051a24bc5dc8731124e10844a98301010e1924565831d054935e60228d690de135de4a1861b0b4e35d65ef8d0c9ad7296c6b580bd1ae7102c2684d719566105a6b7c30b05d135b602280290522045a6b5c8b90de613826b4c291086e2ee26b2c59d189135662058d0981821342624c28d0de12f8e2c7867717ad22e628886271892253c45c8d0912862f8c493828d0dea22dc46588c919b2359c4a34c8b8cee1c2a5f1c94f19162f8c5074d418d3a196a684ca5b19a533d634e86dc9173296c45c894319a7102c2654cbd87d6127a45cc92b197a027c624894f0c4e1d4c52d8511099622e44a982f90dee22d466988d70d3a1f8c398838105aa0a0c66ac755125d334e1fd8045116e22f446588a1119221f466c85eb0be6251c2c6858f036a1c2c49f86630182017c02d8cd3062233d2669c1e1035e1bc46888292917324ac35386f5117222ec46d8aac997b296c2664c4994b6133462489530a22296c3a985351266189c37a88bd114221f445b88cb106a32f405e84cb12460fec6698d590d4e17ac373849b0de2021c66a4cd38b1a16946a08942997b24ac62489530c4e1bd445c88bb116a235c3f188db05f224ac04f8cbd05aa09e43918acb0d42334a65ec38f125531fe02280c09893144452d86270dea22e445d885f116a235c3f184cb099a027c62480bd12560be463f82d507020e0c32a892e98ff09e462ec3df0de12a9e1c083d294c706042c54753805200b42a1893b0a222a9c4a587531a1224da3a9ca5b18ba132c6ac8a5b18ba144449d8a63127e31fc553894b1aca254c26583fb099a32f4310858f141e22f4450887d0bd61a7434f8731128e1c6c3a982df1acf169c3784d658aa232a26b1c4011ac312ec2f58d5f94d621126aec2930de1356e6a488069aa70bbc1e78181062e248a553cc7f14c624fc62e893b14b61c6c39989530aa22a9c49b8d5309960fec6ab8d598816250a6abc6151706324c3924aa798fe24ec39989530aa21c6c2888583090e154442e88631196219442688df09ee2d9c07d8aa69aab18b43834d418d4e17aa531c029005a298c2a34d218e420fec5d248439176210c25d4aa787020e3c1c48aa6968f0f9469e4a639a82252c38d8a6318ba24ec52d8029005a14446aa8543168e32f439884cd1a42248c05e87529aab350439d4d5387020114014838f071224ac497829102320cfa6a0c62f1a81354646e8d4f8dc63526450889e9a83298c6a0894718ba24ec52d87070e661c5c4a985511a9a35242ce860b039e17526a4c94307ae132c6348d49126d35362d085d29a970f946a34d4991b60f9445d88171a8f18746a2c401082d35063428c7d8b3e19641ec8a5294c7011c0148049005a3504531894b0e2e1ccc369862918fa174a6a1c7330da1298e6a0871714c5350602380490b3e16743674d3f8c4e34f637a8b990931298e62e802d0052296c2a18a63128624ec2888d3d0ba617f42658b469a7b00b40148c7d87ea150a5a3c627126e15345a386fd162e31f44934a63805200b42a1861b18ba24ec52d851114c60f5c26589371a77121c2a68d39880234de2c18cf10975298e2ec819b035e249c37a8ca9116e153446589370fb232f437884ad04f2298a56bc59d035e18ac2eb483b90762b5c1524d3587121c8a699c6a7080234c65d287209a5f02a417b8c77071e320c16a4bdf928e19945ef8d2d8b2216e2695c62b0ba534a616a8a7105a51dde3bb80429a4f2f9437a4d1b88021302657c62719b22bec37a4c5d9276017402d8029005a14442a1854718ba) (ReplayFast.packedGroup 6 0x33625cbcb97067937b6123824505a537ae03b82a49bd319944d84dcb8cee372a6f3c69d07f61822670cce10dbd379628b870a9bc706d40f14de1954231da6efcb8f0e19232646588c90e19377634e87309bb706ec2cb85ec9bb315446ebc6b10e4137561f285ba91ab09bc46a4dd38a96132a6e8c56b0e61373e1378dcd836a07826e2cdc50bd5372e1a3870c99bf1b7443bccdf10ed372621983e29b8f121c4d54dc58dce13026e1c6df1b831c346dfcaf9113536f602187730ebd1a5633186e48d271a4c01986949b7707241724db985060e641934b2b806200bc34b43b582de05cc54643b3876a012c1d9483f85ee060463b83cf165620fa6dbc61f08021bd463d84c29af7338c513487b9af621ea6daca73054536ce29f853d006936c62aa85889b5f00c401983769b5b05cc1db4dab8d3e187433386dc9b53185c37b8ac30be1369e16082bd028202626d2c34f13412f1e2c78bc69b470a0c6d0c38305a5367e13c86f0915322a43764a6f8b2a29ba6cec48314b9366e13e827b1305366626984aa9b2f05bc2684d958b1e16444ee477391861dca6c9cacd054536462f58b9f0b6d32163768c850975362e17c82d4917336446c589531b06253c06788b91295364649f80cf1b1b18844a54d8b9b06033c38f87369b07033c4a5893f0c4217e43a9853512661204067894b0a2232226bcc04301661de444a878e9aeb0e043984d5384fa0a8a6a5c49915b616ea644c3eb1a791fb63998952819f033c39987ec943318541f58871882e2b5424c47ed8a2217e44a98557193e1fb44a186a7188217e2436c27b14bd218e336870a8fb3198c38540cf8ea6253c3f6894314b600ac01680cf0fb21a7434f86a7128e254c3aa8731125e0e041a788631192232c4018d530e0e18bc34d85a71ae9218e4a787ed12861f64353886d12a51f662fc87ed10c6253c4a185110802322449f87d910f221dc46588d7119222644098cd90dba352c4a38663102f167c52947d98fda250c2fc8401191224fc288894f019e218c2f587d91196232440b862f10e11f6642087d890df16dc50c886e9913253c33b87ed1286163c2888863188f360c2f548638c3a250a3ecc85d120a017402d805311ce17cc2f586e70b06218c26085551246027c53887d901ed206e30a85b6902f1c3c6a5881b102e187443288bb1146217c371887d8792162a067c94f191217e43f689430a22128420080cf0dce187402f805b0e061bfc43e88cd117621ec2f888d5836a07a243ec70b19b2198c33b8d79128d033e3f68943191218742fc840109b2248c25184a1129e296c0238045005600a428888631196232406787030dfe21c42f5869d0d4e254c3aa873107620df45e58927051a0afa438c58d0b1e1c2c5db893e819f21dc43e88d71142216c4098845019d218e40a884110ba033e20e84c1019e162a41ac8bb07ca21bc2db47ed8ea61fb443885a314b61bc421b850f15961c5c68847ed8fda21c42d1875314b61bc4015802d086e143c565869b1a211fb643888350b461d4c2fc85110fda253c29a86851266174c24083e5093220cc46b88d510c61a7435e8c4690c7168c6ba47ed90e220d42d187530bf2296c02380450a221c24378886312a61af439886090eaa1fb41d848638aae160c42e88631196219446488df0e161c84331869d1ae935a633b8d689b0b009424c4837917620da6b5c33b0de135a61f58d218932286441b48358c5224fc41a894f0cee00ac016869b0c2621c42d187530a2235d434e8cc6906b18a449f85f90ea6144429a893309020fac24c8835119621743998953198b155c2c148718c5a21c263fc2910de121c64a3887118fe253c33385f90a221c1c6628755125e0d3c38888c91196200c6a9838318e624aa662c94f0cce254c2ab8a5594aa31a263fc5f90a221ccc4a986a10aae3282438c5a510e131163118c7f0e1521c637f8029005a21c42a484a1129e251c01585110d32311433385d30eaa24fc49780fd0b22188c5888c7f942e16e262fc8bb10dd3116016802b10e21a642fc80290a9212842e9893f0c462e6a438c5f90ea614d449986ff0902251c02380490e66254c36885570d42348430447d9861e24aa2fcca5b008a24dc6b5894b0bf2135c3ec84d110e21bc406082e1188a250c37f860c988b1d4c6c28535126624dc6b5894b0bf2135c49188710de2296c3ec84d1008a03041468927010e35a44a385110b2a317c49f80fd1889317e0228a5b0ea624dc6c28d6b129621c437887d909a217e426b80c105222ee41ec871714a531163a2861918be16ea438c93714b635ac4a587530fb213442fc84d71246361429a8933008a00a4288858d0dde16944a185a7018202642d083e1127e2ee43a2861901fa16ec43888a11072127c043892706120db415f47d987be0fec3a9893714b6011c02486f10fda24ac1ee850f15960cdc19d828f0caa102c1eb892712861f6436986608fb324dc6b5894b0bf2135c49182f30ea6361429a8933010e1bc413c894712a61ac42ca861d0bd621e443b88cb11ae1f6444c82a70dba31140cd86630bb224fa2fccd6b12963614399893714b61d4c2fc84cb0fda31723cac8bb0f291fb66b68b368bf3254c52d8753126e35ac4a58d8509960fec266853500ba016c022802b005200b4495838f0fda1c1c3098c7f0de216342fc8cc50fc6)) (q (ReplayFast.packedGroup 6 0x3be624089c49def0e0c4ca483b90761d0277ac0fb0a113bce3b98a1b17da3b241f6849e9de31ddc50d8ec90e8e3bbe24280811d9d39de16a8e151cee02d2639c92b124631cc49b4eed8b46196a775c3eb0b7d1f2e08587cb04013ba635089d49dcf16444df4ee5810e38b4771cb4d05493b8624084be9dbf0d2476ec17b079d3b6e24087d09db302241524ed78c8610fc3244ed58b3e1a242ec4ed38cf21b72597c24f165d3b4604687850eed3b3e5e686f89cdf146c7374ecd8fea2382765c3d709a13b2629385230ed13b1e1538ec58dce12542dd4ec3977e1e5a760c485148d3afe29185829d7b122c3a34891804e224275dc941122e292a75cc4d51d6f02f42664eb589aa12a2759c19b17dd3ac628a85829d5f02f41734ead8916041450e4eab97261262754c6a719411e3e3a5878e9d4f12046994ea595421c82751c51309353a865b38e2d1d3f1d6c4704e9d87320b5274dc5950d6220b474cc8d90e413a5e3c0808c9d2b167431486089d270fd41f14e918cd61da2747c59d0ba53a3637782e69d1702343a587869d13041c5204e878e861e2c0594e858f0a1daa741c0570b113a064dd854d138d24ee49d80509cff163c2c889af0d7a26c273ec58f0b22272435e89ca9cf709f44164e798e8e1e8273bc78d0eed39d646b8e73905a2362738c5231cdf0fb424c4e6d92ea15344b94e6b935615344d44e69906e213a733cb2d1435399624384be9cc33984731c5510aae26e2730c9c50a9a274272fc28305a53976103865c9cb712b472cc3d7099d395e28b89cc9cab15cc2ba80509ca70f7c2674e5187060c9a727c0a9098539360b681189c97013c2388e498cc208c41064e4788ea11c41f14e459b56258a235c46b00c130de2ca8c369c87145c4e54b83970639061c487249c6738cc71fc9e90cda276a71ec8d718d2263a71dc69f0c8138e60b681169c6727a44f889da99970f1449f4bdf9b2a19b42db4b839756260a4f8c5910b6d22b62cf88511159235e1cc87249197267c4c6828307320c92462c57708f215f402581710da617f426748c388f21b4c2bdc04b0afd15de2bd804d0aed22ee0b880c29167169430448b18cce19dc4ea48af929600d2456c59f07ea10dc25786590462143434389f09157257c05489889153229c2a384a8914f12b40a184a890a3296c299885091430f641f88856912b33e4385867712ed21a6599870c90cb00c408b48578cb208c434d485189fe14dc1188034909b10dc1f142318cb208c4330484b8a2e266a423c7590b0d20c613d8e32905f18845ef47ff8c2a2e0a12cc2591995006e02a80110035009e3ff8026800f1ffc00347658ffe1d92021c85700851d3642b874c8edb22543b6474f912a1d3a3a5c8950e95209644a88248e8f22cc3a347b991661ee23c6c8b30f191e1645987848ec722cc3b1448d918a1232410c8c510411f1e46287c68f6f23143db4783918a1e0a3e2c8c30f891ef646187bc8f13230c3c447d191761f42416c8cb11511ebe46587ae8f53232c3d447a591961e92099c8cb026520ae465884c8fe3232c3f847cf91ae1f3a3bdc8d70ef5203646b884a84532034114477f901a1dfa3bcc80d0ef101d640680748feb20343fa479b901a1e6a414c86510a11f564328846833322840cc46ed91621bb23e9c8af0dd91f4645586ec8f9f229c37647b3915a1bb22cdc8690b351236417848c8f6320c424644479052111a3d7c82b088d1eb6416844684af1f5412b42298fa608a23d4c7cf04511e9e3e8822883331ec40cc47a58f5e06623bfc7b303311dee3d6819882671e9409947798f5204ca3b8c7a7026501d63bf807480871dec021476d8ef2010a013c771004d1dae3b580268e9f1db401340078e9e001a3a6c74d000d1d2e3a580068e8f1d1c0034a8b85e62a2a622c677188936462c78d90978f18645e34a71802629c250fc015143d2f8e30e8be28e7f003439f4da98b1e36a2224c59f0891057e17e815e8beb16542fa4b1b851e2c6a579c2f515e502d600980b4811b002c04641a5801a06920d4c00d0351069e00681a6816f004c05b40b3802602ca0e0c015038106fe00a81be838700540e14405802e101200dc0090035022e005808a9c6308b40d94ccb80be38c2639c4d7199511f63168c7280c3018423e447f80c211fa0c2c05d0309061e02e81869513085c544427780be09da0c1c05d030538de317870698370b6416a81b50dd6306c3074e358356083a39fc58f0b2e001c0d3873f11861ed2719c6e9050a06942dc4e31845609da717c2911b7538b60c082fd079d0dfe0a2854900660dfa715c4350cb138a63128ab49c4f0b4c64a87229c4b10d42d186bf0cb1388e21a847a9c432d7c2c448899142222270fc3fb0c191f6e45d87da9c3b199c464488591962212224c6870cb211242e948c98df2232445b4e1b84120cf23b9c77300853866118820e9983100466043ef87de107a70bc52b06ca1c3a70ac25504a60b4a709c55d0e49020e041836505493846614858a8edf009c42b876e9c1f1584706c4870975382e37385b69c13199c3864e078a2e26aa702c3e5082d380e6718c409c03006413781ea9bff162444fc89f114221826fec27b01520bcc16b8c83098537066e086dc9bf72edc36e4df9836a37de04f82d69beb163c4d64df38ec21d0e3a180069be314442834def8a2e) (ReplayFast.packedGroup 6 0x105a63dcc7b098142be2a8872509ee0e0407d833e8ff31d3c3fc50ad8c562ef2855c58f19092bc616a8af105492f9e17a8be6a15302c425f50a78f9e22d2852c54b0b05428e1c090a18a961cc284fc6630db93b7e1c38ede9c270e74709412987a604a41e6509d84e23854371509ba1360f3c09581270e81426e098812d0e813d767ae83cca13322fc3ae88bd1a921b8c1e1858aa12f0cc4106509584e2385436f4d318ac634c2849c34f0e1942462a6858291930d4c4644be597ca1be2847c76902b6286a846c1a306b20a8a845c20b0cb5422629a84aea10f0e3c1695085892e0a9a841cad3105a16b424c508182fa162a83fc17302da0d0283ec09f02ee03ba83dcec120f31ed40d25077954a202283ac593148d41ce0f381eb04b609da838c6e7093941be2c98a40a0db135c835c3170e0d41a66a486e490d321a415250678802330a832c0f901ea058c0c14d39890234e2800c62d2001418e0c08bdd20c32e4c2c2505f973a126282ec2dd0c21416e468875d14c541660c0905786ba162c6668714a0ab3edc2c150539e2a068c0d0808920a30fb4520504f8c5e175a826c7cf118d412e64f8b44a09305dc2c250478d7e3922822c4710a19410e7d183ce82cf059c0c150418aae2e0a696c1a31a591a1e3448687006940fe04982bea07b130481dcd5f0be140e65c2841ca06f100c50e503586e60dd401a50339afa1bb2818c1130a1940be03b84aaa05b1554727502b815225aa814c33f045e0d12813c6dd204b2afc37b5023849606440ff4e1996620d0c1318e18a04306bc2ea4ffd9ffa16da80fcb431135407616a9003071a1dca80dcc5f0fb616e480cc6e90545405e1848a9905ca0e940615015874e0cf27eacfd50b6d404e2c9827f0fa128fe0d08a3ea0230ebc061500b8b2609fc4164ce58cee163c30a86a720161c8c67285eb10f2324457c889d0e1a0eec36f500f86120b92802c0172009402e35386150b1e19dc46d88d911ba317c6488af91a922a442db831f16de1c2c3868fd10446062422081310ede1eec51181a499cb1a9c30a867719ca10041fd86a70c2a152c8058fd1126a227462f8b2717c624c437a8949201b134c265500ba01a005c35386150b1e19dc44e889b1132317c57c8ac7152216dc18f870b0e1a1c8c11183e90262402c802c7692009403635386151fd1402e35386150cee09441238b6f10ee1b7a56cc2a515b2126a804c5730d8e1cc2803c16901814016231815d1435400e16a825105ad40060e4830d03cd3ffe03c8281054929262ca8a489c931bbc7244ffd87ca12a27fdc055083d3fe62b089ba9fef120c27b4ff5810e2f54539ca7305493fce0c58219040134c635683fd1a613fc60c781a69fdf189c37a4fed81021d1a78ec00b00120efc5548f1d11d13fae3cd88489fd319dc36e4fe78fea234a7f2c107020602327f1cadf0fa53f8613883cc97930bf45e44fdf99223f765d18fc09fb71c8463486a713b93f662d98fd796c631a27eaca610f653f4e6a486dc9fa301643714fcf87361abc3914b078d1e2c1a7e6cc5f0b713f2e1f384169f93005c00984c09f8f16544164fc58b223f0e33285b69f8310047dfc5eb0dce12ea7dec7090e713eee1aa8fb98cfe1c327dbcccd0e153ed628887669f6706041e94fb18cf61b7a7d7c5091f5b3d4c2574fab8cf219ec7d4c7630ed53e9e1f28bbc9f4b06040464fa38eb6219a7d0cf7d082d3e7e2c18f9d82a2162a7cdc4430db93e6624184989f2f05fc09785849f2b01dc2574f9380c602d27c8c4d509553e3e29a84aa8c73065c31c4f8d8fb60a927c5c4450db92cce5998cf899e72ccc1524b898d6e0ffc6798b889f132be45754f879d7224d27c2cba309893e0e28b8f819a0a33e27bfc51719f13df65d088129ef718a43834efb85fa3bea7bcc3fb1eef120425d4cc9817a135c6644f758e2e141a519c7d10b1a28cc3064f738a22160a7abcf570a0d3dc638487369edf1e140464be78a4a2f9a7b6c52701121d027b5c58d0bd93d6e28c8f5a9ed327942c889d69ecf23843ad8f6587123d8e1a48e2c9ec3160c09585889ebf19a436e4f5d868e30827adc10309ed3d667a9850c9eaf05b42864f55839618427a9c135012d3d2e7a586f888cb119420b4f51826a12ba7a7c7f110053d3600b801108392cbe13e82a5064e0c940408157165d3d2e45f875d1d053d26342871c9e8f3b2450d4f45888a1da27a1c6850bb12fee13e835117f53d0627084cc9df709f477d4f3f8036107279ec1ed0cb53cee1aa870d04360c9279cc3fd08393a761418e9c9e6f027c2664c4d869e313279ac92700a1381e2928e069e672e3c39249038852209c0138903000d3cc60a9806b02152f9e5f38cf89e5f05742aa8a1a9e5b2cb40854f2b8e9e214a571cae305493ca6032808c95e72bcc4764e859d0a0232793c063091212fa792c0771b313c8e26984d912b918e631c82008003002c004800101ad3c86377860a9e3f26144ad8f1713513c763ef8b3f01ad3c6e244806b097d3c661fa84a89e2f135c75b4f15890a020424d4f1394d61eca590c56316413c4623284ba9e1f1a9c4bc4f0d8d4225ea785c3fb082d20864108a1a9e13164c3a14f078aae3b82782c15b05a93c0e1f285d69e03167c2ea4eff88163a5277ec74702a61e840854aeb8fca236416a8725013e2baa77dc3491dc9)))) (q (q (q (ReplayFast.packedGroup 6 0x29d42dd43c58ece253c2d08d83095e24fc25485a70789472629a8752a38b1bd445e8a6b20cd46fe1ef84ca9a431bd44a547678b8e252c3138d21113a16944a18dab0ecd34862e38ab5129521be33b886e9a1b14945cdc6671a41171e2e38d0c8fc736ac28b91be8e8b1c0c0f445c78c4616a42e380cf07b61d1449984af0b4e332a3a2cb9b0e8a253c33b91c912851d163a289371736250c39989530fc6155c8e291d19fbe236a5cdc745126e474449385a90b8e1bbc2c685a3128e332c8a383471736202c53088cf182e31b23a2d1d1124e16a42e386ef0b1a134c49987451286168c4a38ccb101619948a38a61237a0d1c46787e3182e31b44a947458b8e134c49991d1124e1d144358ac72392033c3318677129e1c74399836d12a624bc3f18d348e8b171c3a2858d00be016c2dd819b187d47462d485c700be016c0158295036630fe3818c3e9017251c07e880a8b8f033c2e38933239f0f6c25451cd94c2233c51251c3a1f60f3a692c1811a49171e2e3893f0b1a470c31183eb0b6e298446791c91286168c4a391bd0fc6254c399894f2397149466c51c98c4616348dd91bd129e1a9c3f651c78c462f5a8e2c7e30e41470e2e3893f0cca1d9e2d389468b8f167c4a385c7129e16748e089428b8f18bc383873312a60bbc2ce80cf00be016c023804500920c3418983171256073479a8923071e09ec0f28ee50b8e1d9a8e0cdab0a4a46fe44d8af919b146f61f586dd203e16da8ddc52507d621ba8dcc07701b5195630e8d62839f46a44a98049008e011425982c7236e0c4479a82ef0c4e37e41ae894f069224bc1a3827b005600b40e786550cc61a5c2d191b88cab22e438e41cf868e0bbc2ce91b90cc6175438e81cf0caa1cb430551b98dee22d451d88bd1a92409c372869d07762ec43054df98dee22d451d88b7169209ec02f805d00b636d4152819b00ee07946fc80f0a36f017402d8045235d46d602f805b03920c2c0f44b1f958e2c7a8d9c1c90c2146c61f285d2a35f031c07b51ad87ca2edc38551ab88021a9c7df51a98de61c7c39d51a78a0e24ea8d2c0930955468e1b6828f067946863328640a33f050c04c519985820af40a09198a33b0a3c15e836b86d20dac01a519b85820af42ea85d7028211548ccc23d0069465e0688896a32b1b1439851938c5a2b3a8c8c70b0e1e19f41ab8bec9f7f2a545d08fbea31f044c0a3518d9052237a5ebc66517ad462e26984a8a313115c0a28034a30f0a3c81f5185838e182a340c681186905463918b2902a2092450d45bf801e00342df5183a1e20a143a351818b5e40628bfca0914ea16ca8bec095023141168228508a2f702248b98b930e81209621488250f4545e64918050a15709ec855517784f60bc416951758a4633128b9c17f0a4e16128b8c141012d45be34f897a8e0b079438281e0a2db16a46c1830303022824460875b22d71d9c1e75169879e0f54123916784e6292a8b2c3e5095e01dc8b1c41301b5458633186d722bf1c74565c34707a9296e2868a5b0a1d22be1ee83d707f6296c4828053008a00ac01488e7009200b42a586ef081615e449b850d159635b4199833b051e24ac493915f129e1c74399872b0cc622bc33082f119521be43138947204e22f445a88bf0d4a1a8c6a48bbf14761d743728417218e3d8413984411495457e377915f0cc6197c3338946a2bf0a3c384802920aa149449984af0952025c26c873ca2bb051409c8340a0a7414c3a0515b8122137a8acc5610e41455e2c89155a14e1bd284bc22f212d454e11a8276a2a304dc08b514f8cee2a428a6c22d0419452e09c81189b6b0bd413d8db50ded45262d186bd0c21451e18982bea28b41a440351438b4618428a0c56507261ca289fc35d0e2944f61f68a3ea277130423184bea273068413f82a6a26f02a406a4b9997321272599cb33152d422e2d186c1211544d60b480c2a26715846345131919a288a897c3eb093944b6200912b890e44a62a684baa24f06d404f82ec95db22d45638aec9d47021c2418ea2a24b02fc176512397463c1a88dc487223544863588722a23f09fc523511d84de0f3225cc09f0971446e2b084bea233149485e86eb17b5445e04f838105cd44562b08724a227121c2a684bea223100481e510f8a4a31d2886c4811059442e24084c0a213141c883c4790cb14416361856f0e6105460a781510e49440e30384d0a2030b8c26850ff84ba09da87ec8770dc543ee57c8802a1ef094487b50f9832606241514a3d947a06fa87bc245079943d618282e4a1e71a7c8134f438b3e3d0a878c287090a20b2838c3eb20e22f62877c0a91dc1306e3f38ba3183543b61b682c2a1d7147438750e98906147424d50e791b62d12872cac71689438e1d4833ca1c31d240e04c1d86b2307415150df8efe0d64101460f838e183a86ec08100e9436e1ad82a5025e162a86cc35b02fe431286bc4d50959435604f8d7ea1a714945e54fa99f52006a868c7b9034d433e5f08802a19b09ac1dc50cb86ba0f32864c20f0685431e13d82f1071a02c416a4ed986b63b62862c6f916060f3a861c56307fa12ea5fbc2f107062fda860c6a10e4542fe2a68c76a17b0d74043852521770a943ed90b9919a2f2a85bc6770e2942d63508a84873f0e7c16a815b0e493ee6032810886c70d8c7dc50b3873e029416a50b187d2) (ReplayFast.packedGroup 6 0xbdc63681c3129e1a6c3a489470b221fb44998d19126e02a43fb86090d3a1b7444e8c5f0f2a202c81780d48fef0f5c2548ccb095d1fb61f5852510dd1d2607e86bd04a319641ee8608838705f44a58ac90fd905f656489531032188c2d488b903020c0c37e88bf11821d743ad85890a9605f43318665128e1af4398838122d505f60c0862306061bf445f875d0b12152c2c588c10eb622d451d88bd1a922b244a988190e1205f448280530dba1b948ef869d04e209cc3988381079e04c40e1892b1cbe0b648bb8367014a1fda0e1c1810c460c0c37e88bf0eba16242a58ac912a6206445e8d490dba1a7439883810dca09c4460875b177e16a407e802b005a072430883fb22da42c4449869682fb188c0da80fd04a218441fd81c312560bdc2ee805311ce1d2442f889d2412252c50488b7117a2d0c5a48bbf082e0fa490989470cca2ddc81386e52436087412981c10f7e1edc3b48831034a05f486d5213836a03f412886112426198c914c3dd0cb1486e2c981890b71485e4828053232d484e56481c312561d2442f889d2412252c0da80fd04a218441fd82f7141222f45df902704a6201420b83e91125465e8cb86ba91271b944a986330bba014c473818104e616242c5854b23be1cc435d83811126486c1e7520984a24822636cac912a619dc6365209836a03f43fdc62d0c151d260da80fd04a2182c0e1892b05ee2c9c504862d129509465648953038624ac17b81b50b521a7435e89470cca1b7444e8b271412252c31692088387485c18182c7120a011c02288e70092070c14682911e6a24bc1a48a09116e23045a4875b1ffe43e487b8749037d070e0248047008a48a479a8ac912a60c0c31282c7036a1774482805311ce060437e88b7117a22fc4608b491a922efc59f875d0eb648ac176809f02be484c12881c30f7e1f0c55887fb0b1205741d0804317de119c2318c13082e3e6c3b452139ec6484a915c381074e3d8c4975229860606d45708305013e0b941c08a09030222fc4608b3f0eb603541e7922780ee0d1c15f522587ca16da90ac19b18c946de3eb82a2a353324c3944ac9a36e46a45649214a4472d241554ac98d4e2b22910c4450b15487e18582e6a43b156c2c4521b82621da2564cac9235346a44a54ac9a36e11f456486151285485e23e894aa42b11f44a15213a42e24ba639c58f0bd92b26564838918e624ba88cc2fd223147462a8872098e7485c8db4ac9a426250c56489370aae47443944ac99592252c90989430b1e46dc16384b318e61c8c46d88e119221d6c2f681b5242e485290cd0d31e69485e07e8c7ea42b1c7c0238045125e0edc7b28927201f0a348075213a36e11f4564894aa42319b42c88c170b720d1c0cd82bca41f19ec5f647f78fee286a904c05f00b600ac0f281e9062606ca8f3c551175546de38f873b0e3e16a407e80470056012406791b71266479c9048923062e135c8f48acf0e72184c31689430da61a9c2c791bd0cc619944a3920d8cb61c741b6820ca413479c2d491b7126624ac1c7890500a6239c0c082f723fe152c2ad855d2412201442f83cf07a6087c905c27114363b242c55209819201146c0862307d6105c1fd8d08a40b1d742c451e78b5246dc499892b126e155c24091e7124631dc873cba321cd479e2d491b7126624dc240855712560e3c02988e70192188c1f592051066216c44c881323ce12642c4841f0b8e006c33d92079d921d82902c55701fa2b1c5d08729179e12ec34e894307f6480e3168608a3cf155c48280531066216c44c88011026426c2c49175083e105c0bd801b07fa1d7c8f387730d5e1b8a8dbc92b1a3224dc900892309b20c5c8db52018aae47fe1c78c5583022c7462a4d19819e017c02d80470056462c2698d9907ae133c6748d190e0e06cc31691fd839a07828fdc077054a024c49351f986ba09ec15251f784a6286a8fac4870ac22f3a8f9c0fd0de122861fa88a0a3e310046e251ef890234f28f6c52f0e1d47ae29683e7093147a602e805b0052027407c51e7920a014c473916784e2459a8f2c67f04e61b7a078c09f01e115960538565097d3c462338f1096432e845638b20a3c70f945db51e19796009487451df88ce1b728eec19b1521476e1c78a5ea11f10dc2834d8b841a1982506c62b1419308630881d50c111d9e1b68c208b8f0f2c37240fd81fa16944a143c587d645fa07ec0fd0b8e252c2d0893f0c2e1bd445b8b430b4e20ba07ed1db211e168449f85c71296185c2ee83c512661d9c4a78d830b1a011c02280490dea22dc45a8b4314760f7c5498bd907d6133c0cd8663013e1c741a380fd017a24ac6c58f3505ea18c46fc4d8b8ece253c2e3894b06da24bc14183831b1503f61a385c712960f1449985a1127e185c37a88c10eb622dc56980fd211e1d9c4a786ef008e01140248923171a249c1b68da7125e0bbc62b8c8112a6144c2b5893a971b0c047fa80871719476e8df908e81fb152c84785a1127e171c4a58617078a24cc2c686f5116e2d0c54983df0996168449f85a701f9476636b83d0a11f168449f85c71296185c1e289330b1a241402988e7126e120437a88b7117a22d45a18ad3177e29ac5d08aa315262f641f58401179e089463a849d0bd617c426090b1025e094c84751d784420f328eac6630dae1c741a383cc878b0f6c1e251d38dea)) (q (ReplayFast.packedGroup 6 0x47cc0248047008a334479a862b052224ac63088cd19462c9c34a8beb129531860248047008a3182651cca3118d334605b893f07ea2b5a5fec1af17f931b61a9870c95cb0bd45724927816e24fc067892715930fd42574927816e24fc014892709b2129456b8096924f02dc49f862b00523dec5678317012d20be26c906a8d2b033c2a58557126e3664269870719d22a32232c38f22ed02de34a88cd18be11946368ac912a61ccc4a78927105e033c05b8923062e1c1c309862d1286163c7fe46958092011c02280b7124611946368cdd0d2a3cd2636cac912a61194399894f124e20bc05b8923126631b418a87070c2618b44a18c798b1e46ea636cac912a61194399894f124e02dc491831723d1249e23280b71246136426b8933126e1494482c4811ad120be63684648ff30f7472447f789ae031a34acac912a61ccc512894e88cb1a5449584651296363437a88b5174222dc5a180b7124603f402e805b008e011402487f701de03e404f80bd105e24dc889893b0de235b421b8a5a8fef252c0248047008a1fdc79a82ff0d2a24ac6c686f5116e2d2407e80770de209e41488c7905491fde34a892b01fa312234ac73d12960be42328d8d0dea22d451d88b716861fe449787f7036a1a54169917704f22414493819b06da0af234ac7f9125e119439e83810d2a249c1b6828f19a20af234ac73d0fee06d44a582f908ca363437a88b5147622f46a488b7169216a46c180b71246017402d827b05ae027c0778077054a0d1c1dd86950e391fde3fc892f08ca252c6c686f5116e2d0c2d4805f00b600ac0f0819b120a1fdc1c081b319a3066c4a58d8d0e7a1bd445b8b430b52360c023802b06da0a3c8d1871d041e198c5488cd0920b1cf42d48d831b1a1ba413d85b90ece249a457c36d0e391fde02d805f08ca07840cd87f9125e1cf44a582f91b1a1bd445a8a3b116e2d245698b430b52360c05b892300ba0b5404f80ef00ee0a9c493836d01261fda3fcc73d12960be42328d8d0dea22d451d88b716922b4c5a185a91b0602dc491805f00ba016c1c1828305a60b540da809f03c203bc0cd807717de249c04982bb0fef1c74499866320e111964a58d8d0dea23043ad88b5147622dc5a480b71246017c02d8047008a01241778465125e1fe4495828307060b4c16a81b506223cd45f7834917ee066c0d082a521ee05fc0f280630fee02dc2d4808d0f0218c43de85dd03811fe605b830b1245119605b892308ca0c2c4954465816e248c2328311124d0d9e3fc836688cb0bbc4a58d8d0dea22dc5a4827b08ca24cc76c87f7929622f45df88b715a62d0c6c680b700a6239c1f5841f0fee3eac00d44658e7a09ec177894b1b1a1bd445a8a3b117a2efc6a488b716922d0c2d48d83016e248c4828053115e0d1c6da91fb095620bc26a8937218e427423285b5082e107c1fe8d139b7a006a457c73d04f60bbc4a58d8d0dea22d451d88bd1a9222dc5a185a91b0602dc491802b005a1c743318697212a119445781b503aa45dc6fc83bb0dc91196319873d116a28ec45e8bbf1a9222dc5a18ac90b52360c6c680b7124613540758937218e1b7425783e50b6e11942c79216915f00ac56489530e7a00b42d48d830e3a1a5c07e88af0e5a12a4378833507b21982457c5a90e7a360c38e802b1592254c39e802d0b521a5c3318d831b1a03f425483e50b6e163c4a186bd14ae184445787309997024c2574c6194463cd2621c0930585301e04f8aba8e932b4c5a1874897af0e0c62147f7816e24144738bd920e2164c0bec01b010237ca05bc0b714c222f40be8ac912a616a43fb873313e634823fbc0b714c2233c02380450092253c33b87f7144a3cd23fbc0fd0fee1bc2405c40320591fde0c0828f051a24bc495834f05ee0e0c8e1870c816f05f44a1858f016e253c33b86150b6e0f948a7819b0e7a033c40584a90fed202e02f805b187d1fde8dd8932816f2b244a98c61060605f44a18c3b11821d6c45f8b3f117a29ac2d48d830c2a163c3fb80b70302202c63985eb036a2f5c331871d068e0db41e7892f07020e0c495828d21e92f5e0be89430b1e301c2db480b8fee05f44a18c3b11821d6c45f8b3f117a29ac37985a91b0618542c7805f00b606048b08a910b6e066c603880b0be102de0be8943187623043ad85a91b06011c02280491e6a02dc5eb818122c12f5e3fb817d128630ec45f8b3f117a29ac2d48d830c2a163c54885b703362f5c2f88c07830245925ebc17d0de616a402f805b101706d468940b782fa250c61d88bd1a92185436e817d1286185461d88bd1a923b4c535858f0bd631cc460875b117e1d7459f88b7169216a46c1890500a6239c331867b0e3a0d1c7ff90f90302162487b8e2d08c605748028777206e057c3c682cf016d1fde0be89430c2a30ec45e8d490fee1a747698a6b0b1e17ac639893311821d6c45f875d0b52360c02988e71016198c33d871d068e06042c490f722da401445cc5270b15202e0be89430b1e2f6449947f792661fdc4058926912703f4023802b2419202e0be89430b52360c30a858f01fa011c0158bd717b2251c331920c8fef24cc0be8943187622dc5a48ad30b1e241402988e7010e44e45ec83eb197a19e433d8c068e93382c24c41c384f60b5a0bec5a911722b244a980fd005600b4311817d12960604316847d1256) (ReplayFast.packedGroup 6 0x277a069c02916b1033e4da89ef1e0e270a05bc55902b23b8202ec79b1079014e1f285da80930e6472f404786ba01161788cbe805b0f2c2c44029816e24fc06983f5005100ae2ab8401082e3efc409402981a60f64499805312a600b41f280fd008e011402482ad127600ac4a3805d129e033c37880450052319c52d40cf8e3a033c39d402b808a011c02480d307ca014c4a98933005a0f64156893b01fa00ac32f820d0de20cec52d42ad8aa2120c289905e80a700b406983e501fa011c022802b0092014c4a382ad1296033c399894f126e24cc29283d90de2197c106833b051e143479a893b06ba120c6c290ea8bf318bc2ea42ad805a014c4a382ad01a603f402383d90cbe425c37842ad8c4e00b40298947055a250c06983e501fa011c022802b009224dc4998a0107b222dc45e865f15f22efc1068417080217e438e86f1129e0a3c90c42ad81a6017e35e8a1480a700b402e894f0e66252c02988930e39014e016805d129e1ccc4a58627124e19a433580b7127e034c1f280fd008e0114024834700a6250c31585d52042066c79a8b171b6a22f44958bbf0392387c20b405b82f6308a029c627016e24fc06983e50d3e165437a88bd177e29ac20f85ed036a0fd437a88b716922b4c1a380d307ca03f402f805b00a6011c02288e7009224cc3788be504f2078417782ad1e6a2e3476c8fa8924f28d44938942946b01744a7802d11261c7405b893f01fa2f943a9c62b0ba900b601687529247352467a475392961d4c4a380b7127e034c2e5866301a60f5c3138fef117a352436e869d0d3e22cc4a1402d8ea6251c015802d0d32198c06980b7127e011c02480cf0e661b444914937816e24fc1fa80d292470f5c491405d8cce0172497cb5f1989248e74a89430c3a248a449c5f9239224cc240851101a60f9469f447d80f20a9a069c47d126e24bc4a180fd016e24fc06985d31126252c31386631fde22f46a486dd0d3a102c304492f81fa02dc49f80d30ba6224c4a586270ea6251c33189278d3e3032449c0fd016e24fc06985d3005600b43a98699128e198c23e8893128618742fc87331247165434f8047008a01244a986dd113622644428ac70c8231a4210854b0aa2469a449c47d126e00ac01680fd016e24fc06985d30ea61a642058a348fef135c18a870688fb02dc49f889312862b5c0698893128603f405b893f0bae24bc015802d0ba61d4c34c819b008e01140248f3508fa24ac13d8a3507f6249c49987f70902248c04382f3183231bc1534a35816e24fc02380491a863a52497c0fd016e24fc06985d31126250c259894b0c4e24bc015802d01fa02dc49f85d30ea61a648e48ae4925f252c015802d0ea61a6433180fd008e0114024893309021bd445e88b51a922e8436e869d0c120fec25d83dd0a9615347ba893a9127034c05b893f01fa174c3318753128e206630e869f19be419a069c0b7127e334405b893f0c56206449b8613016e24fc07e894301a628d454a9067128e17643a9c0b7127e198c342889281a702dc49f81af1962206449b8613128610040248047008a02dc49f81af1e6a1bd445e8bbf083a22dc5a491c5128e07640e985cd033634644a980d31256073c5f7892e839f0a441d382e481a7012402380451e6a1bd445f875d116e2d243798db504f60d1c15380d306ba253a069c0b7127e3d2428887530a6a162c0e780d3124534662ab86fd235622d2674c55709862a845b34cdd851a02f418382e8903302dc49f881919a318bc4a54c618d563d1a40cc613156a2062449c05d129d20664498663096617e430980b7127e03f440c871d0bb22f960cd834701fa011c022802b0052012437882b11e6a0ddc6da8c7f1255224e44e861300ba1b744a780b7127e1a7425985f901fa00ac014862b12861a7c4a386850cb63d24449837711930cc437841cf816e24fc07e85d30bb2076426d91e880bb47cc0e789330a4a011c022804900ba252c6308f35119224bc148892b05ea2f92464c049008e011402e894b18c23cd44648cb18092011c02282ff1e6931860e789330a4a02dc49f805f00b61c2c4668b270df21bd4177861319612ff61a9886897a7021c17982a480bb073c0148bd3013a0124023804517a63cd405b893f0c5e09e40e7893306ba288c46687db00ba0bbc18b90bd1245017613c805f00ba016c0f581e903360aa4151808705e2248c49582e101dd1fde0148bd3013a017402d8045062e47a43fb80ee839f02dc49f81cf1296033c5fe8ac897c32f844204bfd839e252c5fe8bd30052025a5fec0b7127e2fae317882e97a702dc49f862f00be016c5fe469581260c7618882c0839f073c05b893f01fa017c02d804700520fd418e84b30bf212a425784d5012e06bc3788c49055e47f218ec0b7127e0fd4379831d095212bc34a87558126137a34ac1cf1286011c02280491e6a187c5e986f4863b14440e789430c3e349a0e7c0b7127e1c2407e862b0d2a0fd456b892712960c7449b8ae50de2073c25684df236a1d5414941cf816e24fc3158029012e128c8da81cf12552b964a58049008e011405b893f15ae3cd407e862b0bae066c25484af09be01dc8da8ae512550c76014831d095212bc26a80968d2b02dc49f862b008e011402491f319a23cd434a892f052631b423e91b5119a252c4918b2717a91a5605b893f12a6))) (q (q (ReplayFast.packedGroup 6 0x4c0633285911fa94bfe2008481082e2a943e943978c2e31cc56186f6872b0e541cb8a1aa5fb221443c4df38b2a37ca97dc3eb16862b4c3378a4395263c54521849ea1db0a3c87652f987b21432571c4af00ee2b8a97bcc750932120c4dc52f585161f3a979c6bd0e614bc637782c0a5df16743158608a5db29f43c852eb87ca2b5a8f1cd49177e1b748f18416a5d313548d252e789aa4b8404984ab08a636cc81a92e583560b12971c4cb099a103405d82ac9f5305fc0c08fa88ffb1d8400d43a18ffa0e82970c09321ad409681286e4a5bf14448ea526f8b3a49ba744c1031d114b762d286109f2b14447ca52db9ae64ac63958c6f03964ac437792a8a563072c9584d73a5b21cc49598d72a5b30eb41d7872d0816169495e82e30c214b5e4678a22a5ab3f9c19347a78fb61e9a969c51317b54b461a98e08a59f071417652cd875a4b2e1d782aca59312b44538096a58f02f475c830b258b31bc961c1c505d54b0625780e109514afe18592b6a57b0ab4203928ca5773bec4b152b98a26363295bc3af256b02e417552b3817e4a3a958d125251e4abe2d292a8a24b0ebc89252ad86ba0f3a506c59d14191016202841ca557481445f52a988161842953c42109e94a960b9847904d60ab2951c7b90ed5440e2ba80bf22054a8621b820ca53f458419e529d851a0c146dd4af7869e313457b8802a53729d4493529983d2079c1198276a52f1b0c3985295851a0c146c1529395f23792948c1cb075a0b92947c6c70d920ab2946cc6f09a14a2e1d3873082a30624125821902a131ee2408c7b0de94a2628e84faa197120c2898ece9e8b36648c5814108aa00d23dec5090a0e044c217803482a307043de81a682570d7440288cd11b6432c1e78a23179608840a8812b1e894a1e3f38d28969b0f345a682a29c370dbc70d528586060be44ab528386062592755c51307d63aac8484355875a47f2194c32d06520a24145835706aa290265ac6b1196a30da940c383064949fe2bc8730a4ab165492a527d916a280293dc59524ad49e61a1927782d6046293ac71d24e70dc4938c36f006949be315860aa4db108c525526b871e261a934c6771bc9475e11391d6a3130ce490b4029805246228ccc02923314676014919ca06b00a481a4b0780522c1a343c0290d0d36ce0148db294a300a45284a8780522a1a00ec029003929ee0148a7a806b00a401a4a4d80522932517c029145d293e0148a4ea29705ac8a552678902429e85386f8a4cb121450f52638c2e068c5488227054549862c786170b6d497e138824f0dc114ce01485370a6600d292ec09324b704fc255525985fe283a92bc27d05fe49568538a0e81ff1dac07f8776a4a708e40d9525186163aba927c2fd1ffd0146014856f0ae201428cdc029035e466a926c6e905ad492e6618a6d05a90dae014836aa49305141be5247847a08ec1625245805228bc32d5243805200d4528842b0a0d334601482e90c1a334430552418e121cf291fc473247b143c55d8507247704e48fd5239931a28044c8523787520cf413287309f433e8426052358e52324c63951a98d4e46a45b752338a661432918c38f0e5134be2ab8d2e841b197c32c826504193ec61398fb0a45f485c32e522d870648ae17c8d28a4331e0c3c5521784c60832909c143057d483653588dd0d4e3102904c5571a65357e200892b1abe130a080c433041d01d63b4874300fe040403a51fd8d921cc28fdc169022d47ce333897aa39305cc8e451e98aba286a8edc34f12dd47260b58508a38f1ac44bd4ba789022e9a8dec97d05f225b28ddc34f21d546d628989708f7b1ef43da51ab837606928d3c5950c810d7e1af91a184e60f328c1cbed0ed61dcc3dc883121293ee627d84f502ae3ee28b7c39905060b6a8b6c3eb0c4645ae43786e71ad1335e66b870a9947328c38551658ae23cd28b0c1ed0c85453e2928863119e352433686dca27b424c87acb8f1c81437e720896ea17b1d2440a50ab87d6100430c8d90a0e312045e3506b92de0a0c4b64c2f85e230ba82fd04d0e1540de0b783b0a05f143c28390178272045a80ac02f0a913fd633b899c9f5725b44aa896f1e8f0bdc1c18c4c9e272f2c4bb4ebb8c463a4e1f584169cab098c3304e4b8b1e206a70fd16f12f1382e4668d81082d290e0d08a429bf30f6428785070272114c2a44df39e26330a6c6c18120c22f6a6c1c1c505c935b604382fd1865350e178827b090218542c790ab0dda1ecc4168d3f08061f84535884107060e2c1c68ee10eee010c0578a710e8e1f3463981a10d3e437c1514d3f8902321437684031afa34a2696c4810c2a10041f58fa1179d3486178827b0152021c0c08a5f0f56035268ec6630cb222c268cc25d03d133460b78a7a997f066c5924cb184d20ab263cc93f12ad31be0148e5498cf381c3854c538c3231e2611c3011fe92f7e17b91da90db18cc5ef46cd85e621b2338c6711a591b2e014813500691516365804f0d9915062a080310a892f96374918296b3188c8de4ae58cee370a3f6c6230fd9296e006913c946b005c81b49538c3e47124a7c291202d22861ed88a0929723e475d4947860634724a1c591234124fe17e90bc926f11e472549338b2a314a495c61d20cd249e2c891c68c730a4480a421b843618e2473c5a11d25224e130820c855b00a402840fd8392) (ReplayFast.packedGroup 6 0x504e1c18984a8232e640978d3ca81f0a0c4c8540d850620b2a05c1bd281302bc51a4a7394e61bdaa03c65904ca197aa02c99d144e262aa01c99f11ae263272ec6c51cb9500602586d2a7ff1b14103865aa7fb19dc63653fb855a071417282ed0616030a9fcc6c9038e18429fbc1ab05794fd6672898a82db4c2c97c816d09554fce98592f9095615c49a453f1871e260a9f7c35306554fb6283816d0a1941ae4e18bcf13c1366e6cd906aa7d726fc9cd8b66a7d30e644c253e7a5f23e3c0b6c16d26914f9606182e6a7c7072c17653d1871226729d9c389133d4e861c489a4a7370e244d04865a75a1c3c4318da4889f113c31788649aa335449b5c6a70d4227726a8cd510e454d2e9a08ced279121969a593a307b60f6443293a10a6a4dac39c53159b2a23344678c5f111216dc4ea8e3b13a5113e9a5886508a60f641eb93a3089e173c98a8a5106de4e2c156847f0e764f7c9d95315889e0fd49a593a307b221942299314a717098c12e823ea6d74f7c9b553158a220e042a481130a1e152c9ef93d0a1930e8c14890c89c67143c09c8548889f4d2c9c593a307b60f5c1ec886508a614441c083e50c26113c250853508fe18c49f193e51c664cc498a855726194e2e1ed83d90cbe4d3c50a83390a1e05cc9c5444f889e0f5c1ec934b27461cec1d482ad0ade4eca7e2d3991f8a26b44d985b313613f169cc930d273647bc7e289e4a7cb4f3426553e387520ab42b786c708f54f862db8b4311361b7a9efc3a90ade0ab29b5d36b0a1d4f76104865ea7b731fc1dc53d98aae26fa9d1c17327453b9e77389ba9c4715bc3618e22a7af15ac265538f851e4e3a9ead34f0412196c32f84350da54f4e333898ea79f0cd4197823ea7574e5c49b817305594e9e04c82c495fb2bf437a5397886e4e5a9a5d3ab0c5e4d2a9d2c9b7130236344b5534ba74e4e940b9934b27564e940b988650b9e15a4156826304ba4f3c528871b047d4f4665489ed193e1c929e7d3a70e6d4f360b9856901a60ab41358610a79726fc8e089bca6ef4f2c9bb870aa78326c49e089b6a79733e49e4ccd912f54f1e16182bd060e02629e2c9b3134627944e089df12fa120463a859504fa3f8a9e1c9b523de270a9e0d121135d4efe0a1814505854ef61829372a77736fc6d553b993ce270c49589e0a76f265c99c8d3ca76b0c1c9b953b38e5a11ea9d8c35319f23f9c19253af8a6a1cf29d6cb1113394e4622983f907b214dc9c8850e9c674d4c7ec870b119a231c62f8ac70e4a38ca9d5c86527424e9c9d4c5350e714e9e39793a4953f2a7c4f853a590ca0f649cb5395a6a64e529d1c16b07b2143a9d0c865273f114c1fc534ba69615fa9ced0351ab94e6e4d691ef13ad4e664398a6115be22f437a89b318ea27029cbd3930a1d4e565a18af90e163f0a9c9c139272305ac08b538f86d60b0a9c6c2f90ded4e2e23c82aca69b0f6c106486590ca4d342e1936b25f14e266499120a70f1c3c2928e0913614e1626884cb09ae401a968c9a725a227ba9c1c47f08f53c367868980a703101c26553718d4e267a968c9e925a226029a6d34d07b24dc438e91510a194dfe4d1897d04fa0c9a9b8d3710e714df64f489c513c64dee20084810b2a1a7c6b05379851a369a000c00111d14dde33389a0a69b0f649a64c8784fa321a9bac97912f647044b84aab955623ba9b4c04f076121969b491c910ca1c748a892f8a03f407c4f75373851a0b028e3d1c712f136462008d9090cb21948e49371076e4dcc027857f0e6e36649a492f8a6e70f64285886500964d2425593710dfe1cda9b8c72f26154dbe4d0899d22fe268a9b6c311057d4dae19b86f090cb21949b4c3d90a1a0cdc9b1536785fe0bc44c853658fce2c9c37b8c0313214d8e1ed86f090cb0f649a68865076e0f649a68a2b05594d864ed89b713d227bc2c887eca6bf454438e486580960f64432850ca6ab04dc8fd53378b6e3f545309355267134364d989eb138212046864e3f9b2a38fc39288db11b2317c57c8fc311624cda7e1c9d91f86279a9aec8b10e1938fe4ed89b713de278c71f8c529c6738cc4f7486590ca0fe2227c44f07f14d6e1ae8976a6b30c448c3535793ce27844e189691326357e0548d5ea6ab233c84953539162276433289e6a6a31c9439186a726414d3e13582630cb54d360b9816b0a154d2e02783b6a69304d408b534792f225cc4c0920d268130e64e28c3913c52de613e8b78a68b24ac9a1c8771b554d064bc8973125625ea5cccb990de94cfe2ca85eca67b267c4bc8f6312c54cee4d88595135d4ce64cc8481132d4cde2db870b266b14944d6533393aa26ec4e9840112654cc64f689ef0dea29d4719532f8dea277a996cd951162407c7ed88db18be32442db89d5265726ec49589d2a6530c4c15e501f93d2278c719901f1b554c9e4f7855713854c969908ce52647155c4dd53218aae26f298fc9ef1386279c4f0931da41a24aa98dce4512c936566ca89d50b2a274a98cc9c5221e26da686c9e51a1a26ca98bc55713812d8e5b185b6a62b21ac5308ac7117a1bd44f290c113d94c4e49f8960a6230af4161831101314c3e2c891d29fb327bc4f589e71fb22762986c9c1137616cc4df530b87b2141a984c98f1b5626325e8c8b117a14c1e4be896d12f625dc17c917ea60b0a3c7a95303943e0b4a063c169018d)) (q (ReplayFast.packedGroup 6 0x584686844f07ca184c1ec93dd07ae143c08a91070de209e4148833b0e6208fc34e826f04ea0ab422d828f203e1fbc560932d1fce25244e08a71181d441e1ec850f022a4f741b78abb18fe1bc404f873104f20a3c19d869d047e09bc13a82ad08b6407e80f8ac195824cba80fcfe711fa246c4a489b313ca25f44c8859526ce1b8c44e889b0fce32449b290f12006376c1c68a1c9fcf2b0437a4d9182c2343452a845307b238ca5c2cb85137d35ae317873a970b27948f789b082c3343452a8511089e0f9430984a10a6e129c299853528ce407c39887010d3a52441eb900d1ad60f641ed850f0de203ec8fd811704f2013402581610d9e03cc522801d03da08bc115822d058a07840da8d91138627844ec947d170a35126c8cfe7220e25e44cf835d1b2242da883cc73289a21e27f3c977133a4eb46c8cfe727dd35aea338d0d14aa114ca4883d7201a407c22787310d3a14d429984a70a22184ca4683e507b20f6c2878d6b0de231fc199833b26a6441c137823f03364d2c4e189e11b2227629a5d34b26a636549ca870b11362334984931f8fb6011a883d3531b2a4f844dd89d3167621dc372501fa8ce343452a949107ae403429a85370a220f94309901f07b20f6c2878117009a51846ca931f10de441a80fd4671a1a2954a4883d7201a14d41f28613203e14cca4ac209148952463179466a91b4e3c147822d292151f62c78b3aa8cf4ebc52a54438c520fe29e1c22f0cbd343668694430e664f0a9e3c9971a72267a9e1ca5508a64f1c686862d28864f0c52a85330ae215bc27f851107ca184c1568e5d1b2a152c9ca8d02a887295422987390a6a4f1e1fc93c38c5e3432883d33313a53436686856b0e753f5e132948c9a1b29547eb91070a220f943098fc514aa34345288fd707b60f5c2a585110b9e1cec2b78571055a4f0c36486110e360984a4a53c3995226cc4e08d3913bd29e61b78a78a6630a349e34d0d9fae441c52a851107ca184ca338d0d27861bd445b8ad315f23364a214fd7a20e0f6c1eb8a550a220f9430983f50a6a18c42a58fd71fb34fe40284fd7a6a64cc47ec8d271fad441e1ed8a5509fe441ca0382ad0ae21cea52ac3d907b64d7c52a930aa7e74d248a89146a6c313648d2535f8e3a14347ab86f10666454252ad35f14aa1ce431792f91c7200c41fc86ff27e538fe2b4856d05592f4623c86d094ab0f6428681131eae0f6c884935f089e0f943098a550ade15ac1568e3f0c5e18b4a388bd119ee4dd25e8d47117a221e46ca93531446233462f88370b6e4caca214e3f87b60fc437880350666527252ac3d90a1a044c2a583db22124d7c22783e50c265284a3e862f0c5a2954148830d1b0529569b093531c7e51b4a4b8ce514a952861ec8f5707ca184c15685690c5e5282a51c5251309525e4f389b5292e276252ac9d5266a2952a50c62d203d51f61f2861307ea0fc401a862d04ea1514a37834728f94d7e1ec935f0a0d524e18282bea6bf0f64a49873d0a1a3d5c9af4c11930a30444ad549f87062672a20d4410e41527613a872b28dd526e33294978b221a845ac5493a9260f6c1ec850d292e1c727ebc9e513ae19947eb52718e3a0fc4938549992f626c46b68964a9270f641ed91090a1a044c7ab83d70e6e15bc2b582ad29264fe4318549786661bc2a49c3e50b9e0fd41f98035040a18aca49549584b608faa49c6131a1a1bd445b8ad328862be4a3882751c120d1c11f549186d60cf27ebc9e513ae3f5c4f8548f98d25212a46c2610c21522e5d5898aa91326c44ee89bf290f12045e7546f840a51bc11f54859756263a884cf572212501c15653339376276c9069332a90727744f489bf26d652069068b3aa8fb3654a3e936b0e42236c46c8c5f15f24d747e1547f8676197aa3ccba128f135ae6b5865ea8fb276c4f4886d13dd51ee1f2917ea8f32f3c37385f0a8ef0e3c4c7547586de1c72a39ca1b09121d0a670cc690d423382a38cd45170a4ee2a37c1d304d92dd65ba88f0a8db0e3c4c6546b86ba3822a34d41d130d519e2b58736982f14944d8486d90da285c60b5465935e2774a298b9aa8c710047d054618cb2501c369532da84226422bdc04f0af54c969f684aaa03f407c98f93252659517e672899ca8bb072c172537da6fa26daa2dc3d927d951662e186f09abf267c4cc89591306357c4d054578706263256ac9a5133e265c56a8998a8ab514c4d75417a82e270aa29c52513c1514616182bd062a0262a27c50d1eae045a87ad0f51621513657c9448a8971a9c69a54498e1e0d3c5e5896e9a8b27846a289c2a88f0d3c1ae896ea88b1c3c38586671b49510e4f389bf221e26c2a20c72527361ac49d94e3d9c7a31a44d0543f80ee0352a1ecaa511453bde77b89a6a87726942928996a62f4c5c4f6543982d2134277ccef9136d50de04884aaa21310d48845107886a441aa1ac2ff130150ce1468305057950a6a148972a863006c20f542f865650b61928155021550ae539841705a6018c1ff8a1ea85335144bc5427937a31dc4b142218dc6088436e542586560c9c126820095ab10048878ad5082d508e4cc941719f1303e4ef89c10802303c2f95421931a263c4a989869ae31bd42008d70a83f2aa4475541ba836261a728c2831ca150765e7898ca83735144c65419935e2f3c4d454178a4a26a2a0ad2a30349) (ReplayFast.packedGroup 6 0x562e18e82c3250a0d1c37e88b7117a1fc45359587064e0a0c996558983022592ac3c99f1342419c4cc4ab5aa964cb41c18ab4ab0b03ecab7873126920e0455a953d835e4ef255ac6f5156a22f4aa587f314d6321c9a041dd8e7a55ac39d8631160207729c5c5a11ab90776528869128b2184c0d685d90e621c6c1c0938b2a7a09bc0ee85c50dea2ad445e954b100a29aca62934096031cec58095830a12141c9a48aff2b0a47ec80381370b421c7437883dd0b9a4f5c14980e505895616ab98d90ab071c5c5289459035a56062d085d8aaff14d4a87557d86e65552abdd0f728e555e66b68960aaef0be44c755718d3e26f2694c9af135255c4694557596561c72694c9af121e24c44d48d2913094da60269368aae70eb439855718806330a580cb011ba155be1d78730aadb013421881170a1d55ae39e863128b21a142cf8ed50bb229440d78f492ad30ddc09b8508aacf10bc28347cb879a0f3c121814b0f9555962f689d2aac70fec4265561930a25b45ed8956aabf52c42178658a95b1104a56555d92ee163c4bc555b8502499aaacc99d133e265c4cc858f24cd555e528871b2aab06aca19555384e23bc2aa8c3070185553e23b847307c55536026804b0d9d552e4cf899912a62682715c6c31c554dde4428af92a8a4dda91fc477247d55162889455182e141c3339544aa93423c6869490aa8f08b45225491886e423ca4892a09dab06b476a5545884238eaaa1c5970e8628d479784baaa8333644ee45c58dde171415e4e3b8b2a38eaa9fc435046154f676a8213047d48b6141922c845f2934117837c81ef05940b780f6aa7719dc84955398e161c3c1a78ff4aa6f274ca2a8c8aaa6b4c2ca87553395f222143868e3b1b4954c609b837caa5f12047e3552d8a1212bc0b59348aa1f543c284552b8b3e4d3ca94c65b229a1762a71c43529c5549e9c8930aaa4b1224a91c559143d3cf61a78af90fe2424c19286631e795486a5f8940aa3f1a749454c17982e279aa89c9bb1316544c4b0551d9326270ca898968aa37274c4d69487137554664cf899926722f3aa8bc9af28fa26a2a39cb4904fa0bfc1a48edf105a43e4a395515a1262672580c56b02de05ac5805513830244daa88c34905fe09f4571550fa69212ba884c5a7086e44229b2c02f26c9542e51d82d881eb0c44a8580f4aa1b0c4407c950b83b60b12a84c9c3282e2c444cc550787560ab28c4c72f2312143aa82ca6b1a921aac63982450dbd540e33c8bed22720a9c76085b509393e7e3558f9f143554060408a5aa9ff4fb425754fd85fa2d0c5698b490e922a445ed8f1514b653ee3758ed8a9f3163c5488a5b0b6d53de25584a91ea64be28eec6651fb632d467088db036a09bc62f91dd03c153d613081cc9d3339ec74c4c9399261ffa11ac239046a0782a79c557246153c62c78c64955b34d45568982a9df28bc38e54ed85fe25e2a75c68d04b209d4922865f08e61b4a9d3c1ab274d53a638e936d29cf023c51754e5835600d2a71c231296953869238532a9bf0a742dd54dd86d214ca17ac2f5180504f609d813d057d512ea258958a9b733944e154d980d2023297acec125ea291aa17c0050512062ca1754d7948616eaa6ac5bb159a0112a69c263067d534613e87ce8a171084285516194fa4582a67c2050679488e24089849d8f488c45b4bf596862d24763882c948709f40d08a4317ea20b2a66ca5109fe1404a65c36f04124f743778342a993060404554c78692321c1e8817f021553161a482ff0799530e4cc827d12e5530602b858aa97f015449a8401083952f62008e4ea97707141564a4387d62d0c5698a42a973127c24c80890f810da61b481ab051e0af2950c5a7254152de588899ea96b14cc3de54b380ae01641e954b1a06a1c728afc51122bd52be04f80d4909b169c42654ad888a16daa55c017002a17c28f6ca510f7932b6217845886cb0d948f641618c260f9465681609dbb1da41b38edd143552a676494a782fe162a908cb4315f24842883c88515f2218c8838a80a94b52940d88a511e91529611c86850b3e40d4217820ca943294438e549d9a6a25baa4bc283190e30bc0a9806b143d14be44488dc8a5b14bc2968beca923143c09c8686a917023c16253e1800e1ec279fc7631e7d3eb69f085331f594d9604a9364a8cf2cb4798546186a609f419254598b960582a26c7250e421a9ca365429a6d61c8a9f0c5330a114f662188a2aa76f10044e14b1d958e2c74990912127b14e5645781b114a14d9629984aea69714242838113085600d2997c3fb1985441e28890158842141a7f3c4811a351d562548755095d364621882ac9a1b00cc80a4c0f96620d0c131820e94ab2f2c4c0444f82c218b452a84530e7a14d422783f895830ab408a850e90e3317c42f45c3a646522a227c62b02c30584227939f14a9113e3178ac107ae0f642e181611a1a2954288844f07ca184c6c8853b0a1e03ec08b804d00961cec91e873128b21a743678279148a07b44388c491fce23f44a489df136627044c88c0f0802120469c8fa1203f15545384fe7a76e1bd445b88bd0fe22efca0d8383065921c67f389df13662704200848110e13f9e9db86f5116e22f43f88bbf285238ce1a4832a9ad70e2477b4ac182c2343452a84531ad62b041ec87331c652b066c88a5514a20dbc6b585cf0b86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c5a48aa50eba22740b08d4521621b7411085b51f520aa47ca858a956b173451f87390d3a1a7c3988b0b13cd17360638a3f0e7208d43098ab511ee245449e899d12ee26ec200827d0b9a262ca4f82f1266e525c37f9390a92f233446392870aaa3efa9c8c99d275a31b42888663089e12a299bc2f1293e267413e893d122a23dc34e86a90e62373c28893ad250e23322e6c0c7137610044bb8613061a4cdc9c89497167617cc2c68d95036a1b148478437275617341755497933a24f448a88f70c2621e443f8c9115f22a943ae889d275a385c7dd8417083a1b8c7cd85110ed23ea413895351b62052450d5391933a25dc13e86130e620e046e78511275a331c9d888cd0cc622c40f68c910cb6163459d53378d3a1a7c39889d516174e5c6e74ab5818e28fc39c848f046a138c2c78677156a366c585899911e624444b9898706a61c344668c5f0fa24b545928073262706849f04b0b9b3619dc3098b0b130625bc1788d150d3a4c4a68ac35d0e621bfc6e78511272242dc2568d151199373e8e49534961719dc58590929b9b0e0ca4b4b0b8c261c046e64ab58cee163c0638a3f0e72184c55a8999212623344678c5f1a9205846d586dd137e1a7439886ff075a0ebc25682ad26922c2a55ac30d0cee184c6e78ab52627337ca3e4ab58d3a1a7c39889a10dfe0eb41d782ad2a4e10d455a4dcd919a317c592819b119e35246488d810cee163c3728401083a09bc2f880191b99406e200920d0ffd3f76620920d1fba236a51fc0c72b3e184cace95c1046a366c063861309c628fc4bb89ad2b7e0c5c9894a3fab8208d43098a3f2b2e265a51fc58f2afe0d3c33b8d9b11e224c44878971130a289417892d5119a4cdc80d8bfd00ca04841f48a3eab83031c11a84e32b42184c186959d2b7f56fc47b8915127a26b44ce897713764cd49d68481080234e44668559106e36045d187411f96564426055bfaad6314cadecdcf132d56ce284850707ba4e12ad8c2670399566635389daaa67143c118811728030134a00531588ae1a6a11ac2350c5e031a97ec8d9110a38ea60ac1b125e2491c2ec4235ab32031c18995bb2b665664ad880c7062656ecade935326ca568414a86130a2214cc10a86ff140a0074ab6840f046a1bbc13c83e308424c5460a89e727724bf471d5315931626ec4b089d5293e1004054924b85ee492a60acd950e16417ca9988cd118e4c5443c889b18be2abc007958729564c24548834f07064b5419280730316305211ac6f127ee0f8411a850f039a012c08b55bdab424d94adc55bb87b2113c28383f10d36129c92355b9909a55b420755b7aa9a1cc2adad36b0d3e27a2ad8c0c70c5e56c2ad9c6ff095156c606395990e7256bead58693089e4d94ad6c28d0de255b41f092cd0b9a2c4aad5c28d1acd5666063862f2b314d164d89345135156a66bd8984a07340e42f555a7a90626fcad2c6e72411568e6488ba31352155c7e05599ab325686063959f8dfe30b2a2fd45f134d566630995992b3b27644da8c61938612042c7894d123a23fc1f584011a5a351450c85550ab220544098b43152a2a4c2db947d044a3182acdd1c113a9566606386132b2a265c4ce959787d62b52acac3132b2a26b499a89bb080212049d688cd11a220dc6c08ba30eba126c20e84c10b1601dc00c809f019a05dc0778960ab2b0c4c6e7956aaaff19dc84988cd18be2f8aab5c9a918a719dc6294dcf8cee100484988cd119e317c6c08c911a922c9420e8b7b0dca066c00c8dcea7d331d401294b6a38f134c616d1c70999285e6168a1713e148ee9f48996a38f132c1ee85cc9603471c4c046b193621ac44db40758506163c24087b30dda3f5453583ed0bd617b46ed8403037a29c403a8a1a956b2ad425640c7818e1cf22e6c5072476143a063c0c72ad6279431894590e76184c580954d2afe26cc905923f0d9e32c4132825f0b9a294438d87172b2706b411f520b93be1a7c2ca8949123623f44e08cc10802120443f8c911ac22a943ae889d0ab2155420e86e31ebe08847d4920a9603031c39d956b0c62277c4f2869f28b2252448d88fd0c2635d458089c11982100443c887f19221fc4552875d113a107436e86e31ebe08847d4866304e236c42c585890a221564284871d143603ec1a38ec926fe1d544d9559180c612041a7870f119a20dc463827d17ba02243e785970e8e1d0c3d0876b0f16042c33f92d50165142e332858f04fa142ca688df3070a0e1c4358833080628d450d86711d923c52a7ed4fd0f2635b2285c27d0dda1ecc3fa8889190e38ec07d850aab1f0224a80558b8dbe561653e889895e302bc0408af0ab071fcc1935399a73253e296ac283069e424c1c192d49a533b6c4e04ae584e21aac5724c0b94a21c5c0d885d8956b4d24287463d97de25ea0eec99712de35b44ac40c78e7a55ac063954d0d3a184c0ee85090dea454438e86631815173639d850707ba142457f93d723f6138407280e3026e07842e6871c83bb1cf4ac1863081eb2c1c38e85d904720dda063c73b03ba1cf4284956b0c622c0430995850e62516430980fb156a1d5426d81af018e0e048e493492b161bbc13c91510bb203d433192850dfa22f445a88bf14d628ec59f9587000218f4ac6898e8c7b22d451d88bd14d622dc3f8832d181618f4ab892671a5156364df8a5f12c9) (ReplayFast.packedGroup 6 0x453432f55c78c3a1004a248f81119a233c2aa85591b02478c20e86ab1a2556fe06395bb89ba32caacac9711352243c49888f1132e2614a0993452b2a565e288908eab2b0bc413e94491f0223342aa92869f2b3e542845545935226dc4b8953792b60e249d6cf651d3e2d9a9c3d54903020d3c9bb938710ba233c44495450b154e8e5998d8526f3066c7814d859b0a512299ad3690e614bfe0638d4d2492571c3778117006200bc09c869925fe141a924c5090a1e3434225854924921a640a182bf0dde4bfe1ec85d29a9b5534398816b274614242878d0d08961a646a64f8d8706255a630c0c502e930c6a09898512b60bdc4d4898512b6313444acb350e1b0a0c17b8c308bdf1c344da85ef112a0c4c4bf4895934a3e3477d8383061a264a2f7c70d13b226d463087390e1a031c38389b513b222544b485ef0302278430a858f2b92144468683eb2492162c5ca885f00ee317c162819b152531864f08c538c2a318244ac9e10c2a135c63045ef934a25fc1a4827d13b2278430a858f136a3bec04382fd07020e0c152873113261f743ef869d14d62cfc6b6809f05ce0bac37781b5038a37e4aa785ef2ac61b3a386c8950626225406387070e1a274c4ce8c5309ae1874aca4c53a66a4eb4468875d120b298c4b0470d818e1c1c38684d718a6149497f890513794bfe292956b2427120450c4c53818e1c1c26b89af13521854ade470d8e1a1494629953720b6258a7cac50f1a1a112c92492130a91314e2c787ed0e1b22544cb89af12b60d3c33b870d119a234c62f875b164a066c9bc94132b2e261244acc531f2a56ecadf92ff112a3e52addc31718a5225629282ef061a56ec4b78fab21f62252addcd9b0a4a56ec49f8958ab77366c2c7834f19f2233433b86150fa221a424a886ea5ff0c5c9894f95932e26b44b88a25061a0c5c469941325fe256a629cf95185a135c6299313933e26bc4bc95bb12c5314e7ca8c2d09ae4c4c62995bf933a25dcadd8960a6273e5425984e3132e23c448789ad12e20d3c2c78a2504fa573c466895b18be1f6c3e882fd1ffe4c4c5924f95ab7e3e544e955bf89c61874adf55d1853a126a76dcedb11b5573e06388e49f1b0c5c4b4412b9f1a04aaae6c4811cf7390473d88d8ab9707f483d55c9818e1c1c26b95b3051a1424ae3c6f12b864bc415f81ab2a61571634e8c40ab8704d404c55c186125702534c2790dd629a415f55c1851a467c15f55bb84fa24fa11ac973046a25faad7c0871979568677b959f92d63bec4c0559d92b2155c831559785ee3132abfc58f07d64cca11ac55721e9031e0638235019a14d437f95678956516c2545343933226a477d895c819b031c11a873301994bfe3ad8f629433100450c4c0b92ee19944bd40cd818e18bc06645c598161c6c2e240cd818e567c06652bb935e4aec4bc4e93932e25c4a09895b1a6a0d2454540cda5fe03346cd82350c263a4c4cf88f9122e25044d789e313a626344bc89bd073212045d78d3111b623744708c5f106e1f6c3f387d11a921d6c1a482f11ce2426c60e90c72302460a749cd15133a276c4d689bb13160e649a14d159a2a00ac4d389c51df226dc4ca8d2d08023a4c50c881d0b021d6c5fb52ff818e567c97f54d7933a25dc4ed89ad12c20e2477d5497935e25e44b19483a7663bea9c8c981136e25ac1f59337810e06045ca4f1f932e25c478f8f671a694bfe97f939113a54bfe063830d019a184c97f899f135e278c4bc89bd264212041f593b31c823bec46d88df12c641f641b8d8117461d7424e907d083d4bfe309858f0056269c4c089c5136e09f41f592fe8057163c353920d29064cdc33d867907d600ac4cc88f3126a244469a88db11b2317ca6b5483a0de25ca99bd20d0b1e2d62906c9a9241a545a999cfe30931033611a80c70c2603341899337274e267c4d789e313a626344de932107320fac2408b6711b6237c41b8d8117461d7424e841f284e41f6783858900ee006483e40cd818e184c1849333133e26bc4f189d3071256844de932126a20fac24088db11be20dc6c08ba30eba127420f8f070b1201dc00c809f019a05dc0778962a74f0a5468a89db264626b475389ba9a2b163c68a89c51df226dc4ca8ef707d610047498a191f422054409881d0a222d0c54a875b0b6e30e42f582c923a9345635393a71a2a26629d3c6a70b1e34d446d8c5f192252aca8b85ed063e360462f83eb1526506c2db822503120a0c83d87d0a66f031c18982352b6630b429c853b14a2135c81a93a6a667184cad094972b6a365499994830cca549c99b8d3511b6317c64889272a2d549e5ac89b6a92f08d4a1ed557211d4e464ed93d1135a26ec9a1c48117514cde4cc899720df155c6964dcfaace40d2656ccad29613456906947c846b031c3178739018e41bc11a89e1133e184c4e98677266e25e413e8c6d119e23446a4875d0dba1a743988dcf0a2234542e3858aa66f08d44f080c720de274c33b899f2b4226f418995bb266e2634141909307061bfc4668a050fce258c17b8a5ea66f41bc39c95af018d41be063862f046a274cad08f95937a26bc4f0945512092c2e040906e846b031c3178234956b4d049a1897a947f37cc4f345cda87a107211ac0c72b3e173451f89c3134a08d44bf827d080227642c7894d11fe184c1a48ab528fa40e443c887f1922)) (q (ReplayFast.packedGroup 6 0x265474dc28320661c3274ccabd019e3a6428485071db600bc8fd8afe9d334d0c0678d95157a3a649b58e9b061a14242838edb005e47ec08b816b05ce09e49c38e67933e266499c8e66a70f3a649f495449db7350c38e813706ed3a6e74c8d9b1a5e55146b58eda9a87113434b4abd819e4d0c063851114a21c6c38b8d43270e0c54aab88e51d3606c455e85d49d370c5450c9531133e266499c89a10aae3a6c0d58279057954c650c936b1b2a34d446d93a32a4e26f44c6848105061f42a93c61d274d4e1e6a180cf0e2e1c6c52880c7270e06c42ea86ef26514e1e6a180cf0e36294428893431b2a57049bb936b2a4e265c9c3899caa4f4ddc9b58d3511b6317ca9395312a93274c49389dcaa6334d446f875d11b2221446d8d95052a08545318c5f12ae23a4483896512c20a0c3328a850c2a1f44ae585b8aa4f4dac4d789b1135a1854a4ec6652b514dde6ca89db13c627a4ada86652a4d4bee4978d349e2f258c4ab89610c2a29c46394d439a86033c38b8a51018e4dda74cc9b72692269a6a1cd430a224d0c6ca92fb1e2e4d1c50c936b27464e842408e99133e2674015c61500554e864de8bc1005626ea74cc27d1d324ccc1f59322943328644db52fba686033ca6b8d951a860b1c52882150a225274259939126d64e849b58d951e3e4bec6058b58a5f709f41a483891a6a236c46c88e10fb61d6c5e4933d124223a448389650c2a4beaa4ed49d132e26644d3959d12dd5276aa2934926d654c44b98955293a155c69255319b2a531e13e93e987123b6e69a8edb26254d264e28901123e25444b58af11301350e0678a51042a1c5c9a180c726924ddc18b88e527d23454477892d133e265c486899d133225bc4c185571a8534569b58d951b3634d446d87d11a2a4e8a9f4cd951b36276c4e289b713c6269c480891f12a227a44c08ef7132a56d430a866505e234fc2ac8074a693033c38b8a51018e4d249bbc1ad0b4217529a4c511268636549a4937729ad345624089bd1376185468a4a1993b627144f18ef914314e8e4d789b70d6226b430a920ca6ef4e449b593772743265c9c3c9a126f319945ac5377a6d64d0c6b58d3511b623644708795192222143ad933d0ffe0fec9c284d10a1e027c210894329314d266cd8d2f2a8a35ac9898481105a1f3c46c883326a2126c4b58087130134be4cc9339134e25646978982a6871ccc0675313a68625ca97fcf63166a1b322f7c79d0215033e2f780cf0e0630b22f7c7392626033c2f780c70e0e135caa492fea6271ce49a480cf0bde031c38384d7003a4c4c4d289e112fe25a41a4827d1df618745e483810fba1cc46a4869d247e4e1c3718d4d04de32c40f45313819e031c9a4870709ae4c4c9c3937711364de48e089a0a70f55242f75379a6ea09f449f931aa69326d44cb80cf0bde031c38384d7270e256a993c489148d497e353861d2b45492622985d2982b30544b24e67934230562ab8e9a87830bc417b8954819f031c2f783c1019e278460a8e671325305630e89c3080226d42408c151349399e1848d418b42565260ac2832ba628fa56ac19b0589033e1e089b5138612044f0891d11fe2694271897f04fa2b544f793272742390446d88d9193e2e8c3e887f10a4e033c2cb8c8700d63bf256ac3c1134a25fc13e89b5138612044f0894d123a23fc2f78ad5058e100430e8a3f2b2e031c69c85590aaa167c30e8af1069209f460a87f3100a217c44e858b1a820e041e187310d3a1b8a6a0c17f069209f42718c87064a07b44ff83cb0b8e1b8c3318d4093ff20ec1e6808113fd305641b959126f231d2578c34904fa060404382fd1df62f2441d8387070a1f7c5a4875d100636c41ea8a1b04e63b2256ac3c113c2270c4da8481134a25fc13e84010c3a28fc4c9894d123a23fc2719597070609f41a482f115e220ec69c80890aaa156494387f3100a321c1e689ff821609c473343c18bde031c2718ad5133e26bca2a89bd09024fa4a5b83e5119a234441b875d0e8201dc2c185550ab2162c0c0896307820c5460a89ff051a565415f859f06fa04dc92449ff931a0a0c3e8858d13fd0f064de94b711a21d742c588cd106e234c3ad88c7155e233c6a493e907ca12044cf8941122e25e413e8f150b42174c9d1866307820f2c9d894c724be399a56acad50e713e562e985d507b206b41064ad58bde031cae78ad506120a3438384dd2b2a167c6a68f9526924ed415f81b12a615656146919a95ab031c2f795952b7623bc496943b133225bc200861d23822b544d083e507ce167c2e98663227e233446788d11b0235243ae841d0dca577c2c55591880212043ed8ba30fa20aa4a4384c10b2e02040ad8e869b0b100424094491b0a23341f3883717461d04a4384c102b65642addc5ef2b2a1494a2488cd2b760324ae3858d0b3e4f2c55a848104fa1f42ae3c0c72a92571aaeac0b30b2e1e3aae3c525289223345d193cb156a120413e87d11f9216544a295c6ab77031cadd95cfabaa56542f795d9062a031cae786ef0b3e35347ca9349035e0c72ae7c0c72b9e5772aefc2731f51577629293cb288a2334aedc1af106e175c1f2910eabb3575406395d789ba2b3aaead38b0bdd56562f79595018e4d14ae9c59f2b9f40843449490ab2b26a42f780c72b2a56fc9a2859f019225c44cb890f1262565cae355c9a80e) (ReplayFast.packedGroup 6 0x148c9cc46b98d52286a285c0cf136625f44e0848113be27942ca94d110661ae47b6850a8d73033c4be827d136627944ef85951a52221c55e8a43035a2944ab4871c8a1712044ef859529a220cc4358949123623f44f989d70d72001478a85110a152af63318b071c7614ec80a4a43819e031c2ed83e5278a144498546b993be252448d89f313ae1994a7c46b587221ae4394456591fa246c4ef89b3138225f44f69317090209f41a483891c82236c46c88df17461f443f8875d1e0e165c9bf91731e623c6c73c42df8d6a06f499f42118aae375a0bec0652849033e0679343042205f416f943d2b661c5c52142df818e033c108817d268630b417084d729ae0b7c2b2899f132e25644b786a70b1e060404383eb16b22e5433185110a0e142438e935515fd159616f817d185a135ca4b8565058e033c10880c7268605f461684d705be0b84a6b84b30d4e3c7c3e0c3890d4e163c5ac867b0c2a1c8c56887c111ba237c484892512aa35243ae81810dc6162c2c4921d04e23b248f44a438b4e423c21b92a10a7654ca3e0c6a70b1e2d6433c867b07d618543918ad111b6236462f8d8115263fec7a68a428acb033c10880c7268605f461684d705be0b84a6b84b32b6635ac2888a51042a4aec6cd86a70b1e185469a88db11ba317c41b8c910fa2352418f8b6f29563f442b283eb152616dc0c48679297241ea2b2ce931e3d0b7e9a180c7019e08440be82e1185a135ca6b9597272105f69a180cf0422031c16f82e102fa1f044cf89af137a4ecc99089d30aca12049a8862307d60c5446d907d11bd1f06067821126860b7c06382e102fa2af42b295272aae0a346e794e88acb033c108934305be031c170817d0de61f042b24abd932e2664837899c82fb2af406493a11a5e23e448b89af12f24ecc4e9848126a20fac31188db106e3604809849d02fa107a697d3a1005626b49918ea6957b1374a6b8cb3157915966b5856526a226bc4de9321131a236c2408ba3284d1f06067821106120a34aab85090a0e570c2179035057d15963538d351ad6236c46e88e10fce32446a4875b27d2159447989351222261c5e089bb2b220a0c6ed8ed30b1e0d2c1a687c10fa115963538d3511c21d6c46f875d11b6237497d8ba309023f2464887e70d4e155c78391750a4e3a0c25d83bf08063c5c0c0870d0aca028c4c5858f0c2a1f441448a350e8e09c4a82876b044e0f4268ac34900892af66cd8d2f1ad655149a8931311b6238424087d10eb6163c99e4a198b3e1a14a5285d485bf033c10880c705be0b862cf86851f290b7e9a182112b2e2862108c0c7042241b410880c9157a033c9a180c705be0c3c3fa936b1a2a27fc6ca82e11c03274c6f1c9af1bc34de44ee42e1a6d636549d182e1137e4de44dd42e185c24e8a68ad343042203243fa936b157a4d1c6f08d15133d37861089343268e03243fa936b157a34544cc931d1341345677a883f871234d47668c868feb27144f1891f12a227a434f85950c3a1004495937d207232442aa8559113a1b8c1388d1285bf4d0c1088abd019e031c16f87f526d620fc4cf88f9122e25044d789bd27664c844ee898d1a6a0a0c46d88d911be2e8c3f8875d1e0e45d48b980af0a1203ec193832d069607f45204c159b2a20b241fc83f018e033c10882df062a2af44ffc1af1197141c1ec85d70bb61bbc3479198907f033c9a1952705bd1fd618a89c513c627a434f85950fea20fc44e81af0c3a10043718e01207120fe648892a8feb278c4ed8615274d0b7e9a184e31b360b7c73384e32686033c16f936b1a2a35ac69a85a911b623643ed87e70fe21fd44bc898d069245dc022815111951fd6271934305be4dac69a88d90fe235ac55e87f512e63bd464347f5a686138c16f936b1a6a236c92f82e18902482216fcd9b138a26dc4f189a71202247c4a889e91df23bdc4ca89810b2a0bc41a48d3f29a21bb42aa8559106620043fa909b17ee0c9c2c089fe84232af406793430a8a20fc60a84b30a12141cad98421058e2bfc04f91fb017e00bc09b85a10e3a1bc4624866305be0b841088d9104da09bc6f0936b1e3e378c74c899e9bc74dac6f18e99290625e274cce990e46236c46c8795110a38eca4c4e99a73638ec30e958a9bc7258c4b292fd289537864db89e312d627a44c08e3b25da35b260ad5bf268630546f089a6982b4d0c41f8abd1ad6378c9a888e10eb630549899591068e06bc1898e98982b4d0c6b58de326a2236c5d187e727d2120474d82830e1a30544b14e9b8aae507274cc2c52b8614226f1c9c513c625ac4f48ef9132a165474d483f957a3a6441f85072b660a346f1483f9d322af441f828d0a0e378e1f086f0907f033c9a18e991b2a2af40638edb26d6378469a883f11b600cc3f394b127d208ec11b8de31316258438689ba9bc734d446d8c9111ba4e1c4de8b6f0626378a9c3cba3090254c26f0c999267225644c189a10aae3784627483fa686365476d936b1ad634d446d88dd11c21f9c5d1875b270e0d1c9f49591090220fca98d53126425676a13898c907f262c4b09323107d54c66a486151fa254c2ac8c98712ba0bdc62b553199221ffc00b861518be0c7c5d1848108061f4414182890516255c4c787430aca1994a828a1aa7d326a44ad870d13094e1e0678abd0e3a2cac6a1944e9db727144d3896b1df2))) (q (q (ReplayFast.packedGroup 6 0x4f1a2b2c0cf0a9600ac2b28dbd0af636b487a920912e627148078e410d4e06d446d8c910c3a17b2904cdbd019e15ec6d69209201e2c4c0da809f0902152c25f8845174629ac46d8e410c3a30e2904c48113020e245d45123a246236a87ac02b0aca36f487a920912e64ffc5e093a6a41300ac06785651b7a48249d093ff8626033c2bd862f035e07340f1915304ee0af411b86ef20414e8601580cf0aca36f4904952721e94826240854b1302366c73990dea1eb1ce46dec7331b793cf663b8c830e1936f606785710ade152c6de8f3d1f2a25fa79ec0cf0a9615bc2b88dbd1e7a25cc7cacc3105593cf6067854b1e3714942408b11119a234441b8ba30fa21d7458c87411f920a2c14491730b0a291c0c08781011536f678d89c3129a2474156899309020904835884510922e8c200861d177e35f442f8d61083a162438686a9003605ec6de4f1b9c16120478d8283294634e278dc401190938168d889da846b26044bf852504691596067854b005625c4a46947d019e15c42b782ad0aca26b4697d3450b3e1b1469783090c5e5652697c59f1352504c4c282830c5e06bc79e85d70802187440a8e048acb033c2b8856f055a1594618c3ad2529159630a89a918620c44ade450b928619bc213402b8056277c697859513ca163c4eb858d134626cc285854b052a138c2b280511e363e0634293ff25413c6e4d193a113d534be01589a30a16138c14a856500a2152c4d989c113be268c697848104fa1f4c3ea8ee1013e252447e891b15e2259c3978d3f86164b0a697c27d1236252447e899126ce0e0c69f4a3f93b61a144f448c397922582015c50b0a96138c01586e91186245c4d788f9137a267c51f83490e66278c9d98e4122f6236c46c8ba30fe23c1c19383251e363cc40cb8e78947f230c4d7854b13c2514c7c0899e918728fc373854b118635444cc48c3947e15ec2ca858f0b1a152c4618d2f21ea26ec4df89c30c5e1a14753914d0cb534be51f82950dce16542c787391a5e18bc170920913d134be69789da947f1ccc7ca856f0a9628fca118998947f382c37486e7147e4e862928f809f2b163c373858d0a9626b4a3e89a92832100430e8841108a2be45df8a23082e198c1f28a528057142c01589bd135e12044cf854b1f2a39ec4f14f95937a267c4d784811f2a4d2639989e09c17505c68295088057142c2a58e0b0056266499c8d451aa334cc4d34d458e662692015c50b290609f4705854b052a3514a139349126a271447989110c3a1a9c9d08e4100560d241c4862f11b6237446f82e10fb632446a4875d2b4e35442f68f5f044245cc2c483cb21f24f329a4d3490192120473d87f51a5a276ca63c62f05c14d2614a93490d4e531a6a2c50b2906382c2a5856f1a8a1ccc4e155038d3e4de26a2c48104fa1ccc51fc40f20d6100430e8845147e2efc6a2950187ca2132a65cc1d1f51525e17e8956a907152ca41948d936e390492f88daa907382ca3ec73313693a2e1788045054a068474554738c2a1a7c33286dd1f7e2262a2dc69f1361509e4e195cd13dd382e70589990e12508ea1d854b278d4f9e78a94f89c171c2439c87090a96382c9f394171a0a508a705c56f0a9626a49a2840f1f02100430e85112212213433183e51c16424a9f7c589199a424a9f4c30d05d543d6384941721ea27129f3c4811f294f7e44487b2a79b2fb43b58a470f7202040d382a89b0b0e1c643450b819e277c285859513ca163c4d1891b129223f44e089b3019a0a5427193a30a4a36129e2c0890a4e126a9d8ce7114861da476493ab8112126a521c67b03462a42285c0cf138226cc24089a31f2a033c4ef89c113460a5420089b30902246c4a488fd019a27ac285861d27460fac75d9213102a2d0c5698a93093a0204097829f14854e8e4f582e113ad4e763739542a3233eec8c853438a6a4d0a7d4c0571f514e6e34694caa7331864a3e52fd88164bf2973c31125cd4a262419288a1bb0a0486e4f4580523d12981c2d5016202bc98151838b7e460a9cbc01528e54e4633d95029dbb52cc76e50db82fe436a597c467165d4e1e00495dea0a7003c829537da4e64e72755c4811d553b9617e8ee4956b177455a4b1f84fa4ec22b1c563163d20c62df883095cb185457253558c2a541283dc00d20f5303e1478c0ea6874f9c8624fa980123ea2990c627204945ee293917a9c330a3c70c41b98b2e06e298ec03329194c4e253945aa5fb16949e652fb8b4e4eaa858c62321614bb62899090a47b15ac91e4bfd84fa2ff2617c27b185d436617f90d8a1bb121486e50418636410295dc5dd2b69498e13e93eea3f74e5c84751e982e64f7a7a2c23d1e89466630b86fa9ad70c6c6b550c58a6a12a2080c04f020141f621e8426a09b129c8cf4029847a00a280ac76917da286c0dc8a469f2b09f4292904d19f13c7e10e82250dc93c5e7798777033e1d1a780c38702f6431277ac61b24c653e40d0867914813b6e02b805907a93b362d085d69d4f1a147804e9b962e23043ad88bd14d622dc17f8349121e24c447889af13624cec6618a49080655ea74cc0890a4e20ea733c55915a305ec2c241b98d5606e42f64a438692120452187dd0fae1f7c5a48a6114d62e8456f880329f22a8c7388edf0cf62fb43b98abd8d5643dc2f64a43869209f41528d5303460684a808a410cf2) (ReplayFast.packedGroup 6 0x44c642f889d0dc609c4696855d0ab6286ca5491669a5b236c44e885f1a5a162261cc3eb0c2a163c62f88370fb63604549841f034252e428885271d921c745f68761068e291c927801a8d5b3ec47ca8c390d5944be0bd85888d5b278c2ab917b122e23e43118b1510be227446d91750b1205ec69686af0d5a252c837c2730cf61b92696c72907861b8a58ac3eb0902317c41b8d81162a127420f808100361d7c83a8a4703422a4a629d4a70ed130e67d88f9520de163c240861518a624044a88d2d21ea15542ac881510262d0c5698a95276230e48fb9398a1eb100475d4feb9ada3fac770503d85221d5a7d8cf95135e26b44db86150d4e48327cac733053d01ee05484810f2a2e8c648913718ee44ec639807b2a45388e13886de98a7005c009801520790a7e379802b053e25e44b8897712fe33944c08c531d0e388c7998f3498a725e430a897b1c3e453a14fc29f0e712e3e5e58b8f18810a7e14f89e1136a314c4ec47159e660ab214fc6f300560a7c38a8dcf9c462df238ac9d528d6233c6a4871496fb3ccc74382ac8e2b373c4e9429f96fa0a7c4de945506ba19dc38a88cd106e0fac887429f8cee0a7c8984f33809615c478b429faad614945d1883718be120424d93c51e2a3f2414f4f17886e2b025bec6f3005626bc5be89ac9d0f1b141058e758b4e397621b86609c4715bc88284350d8628ac2878d0d262a0ce619c865c9c170ea4a834b7d8c2a0d742c789a9121e24c44788a2515ca233462f8c91164a06846d68985061a073c0da8b7c8d6b163c24086151ac2100c42f889d11b645d435a91410ee63ec45f64dcf9b56275214fc35d0cee185485b8b2529f2234c14f875b1db536f668693149b5b32443f3827b218e1f442448a350e8e17ac35487769aa30bc43f38ba3218e45dc16a940b097534beac782a29a533ccc5114ba9a9b626ea534d3f51325232e0589408904318bc81045c58c5e2b3a11ac2831ce903362928ad315f246b4887402b846a00ac39d4075835e1eaa015c235005625f44ef89c100ea16342c7859513ae279406685658d0a529450c94590bb103364ef858f13ae16344d189b313d614949d08b110a96233406695da80eb08d4015897d136615944f5807510421712445ca510a1120860d783052aae3e5406688ca8b8b270424089a31322208430980c728b2152c79e8967062211ac2e2920b13ca1a146564821943227944ef861d24151eae0f581e704b60732285ca51035607ac0f38275039911a60c082f70e1a1eac89b419f89fe294438b8e5c80eb08d4015897d136615944f589f313ae27040cf8075060a08d44d989c1005625f44eb89f30a9601d44d1943d138215642aa854b13e6275c4d989e508d219944ef869f138215642aa891b129223f429386dd113a226c62f8837192234a4442881b0b7229241458a85092e092c78b446993ca27cc4eb89c1136612044ef891b1292138c23488390f6629a41ba8373248511a6332869f14c222249aa88210a1501d62ac854b0902268c4ef891b129223f44c882830fa61bb43d98adf1afa22243868967062201d44f2846900ee44ba234d08f14a21c6c97240758d3e199454281f700e9067e11a802b12fa26cc4d189f313ae277c48d894911fa27040cf89911f2a138c015823513be268c4be89b30aca27ac4f989c111fa252448d89d7033e2644445830513220a344d984692b2e268c144828b123623f44d98d2f14d21c6c5d44d2f90662b4c5d0885d1dc2399c2c281811d0d2ea66e78a6888d312043e98c850faa1d741fd8ee1013e0ba41738267075e0ab471184691be2160a445c97d1366270447e89491236275c0cf8991051a12044f2869f0cca3584201830517520a2c1448a470e8e1e04411888b0a4e148c5f6842704e6562c4a1488b9f8a41f44a18887111620dc3ae874122e653242c24ba989021f4c3d987d514d63b8425c8a48833f120414187d30f66321456f87d50eba298453584031ce23b848b980b1015e29c480a8c730cf61aac548819f146915969208235819e152c01584e30aca08d448b89af11f225044de899f12f22ea42bd89e31b5a390446d88d911be2e8c3f8875d1e0e45d48b9809f162626340578d2f27fe274a697c59320ea1d1c5f687a106963cc46dc4ba98a961ccca2989e11a0a52da11ac5650dce033c2a5823513323544067854b1b7908d62b285950b1e1b9c067854b005634bc2bd8dad046a1ce45d4862f14324cec4df89e92882236c5d18f07013e2c4c9ff4ba99376276c9e88ba8846b25c411a955d298e25ea697c0cf0a9615bc2b892090e66033c2b8856f0a96382c87a8d2f0b2a1b9c9d089e720d6103c42284010c3a2efc9d3d501082d4e861a785250e1e23345d194869a5f0ab469789b4a1eb163c4d689d9127a23dc87a824105594826475892512e625c479a824121ea1ccc4bf50f58b2e1b9c1a785250e1e2334468883717461d743a08ee10976399c0318a349e370c24aca4565819e152c0158565135e26f44cf897909023c6c2bd89e31b5a390446d88d917463c1c04f8b13281a263278dc9af133e033c2a589bd1e364d222b2c0cf0a9600ac2b2899912de265c87a92090af6269c6d686a71626027c7528f06a413033c7cac56f0ae23e5287ac0cf0a96260c87a89a70d4e0e3c39488db1746546287ac0cf0a9626646dec7332876)) (q (ReplayFast.packedGroup 6 0x375a108c29f0de600ac3568481042223e448b894112f210bc39989e128aa0d7459089dd0e1e233446888370fb61d7478a8e670e261a7435286a3143631f44c6827b008a1f440c7874298fb4294945471384221bcc015829f0d5a25e4217873313c251541ae8b2113ba1c3c4668837221e0f944678d490fb612043898667131a09ec02287d1033616342eb8b8f8c261b72590c59f1d0e20ec1d582ad0d863f2a389c9790e6627841ae94551282245c47c8481074e20ec4ee946528d6199c46788d10e2635243ae80891cce160c1f3855522ce1b82577c5550ab21ddc068882720fa191432081970e8d20ee74391050e2910be24086f30056278c41d842f13c251545e588c7158e2c845b3825518f910be34e936b0b3e1a1432c865b085e08246e2483b93c620ec4f09455171d20ee4f1883b0aae45ec4a0891711f253cc1c7827b05e2236c46e88df11c21f6c3f38d490eba1d6c863917705aa45d460e80af0ed62bbc0db874695df250447c876b122e252c6d885830e8e1b541e490f8907746b44c646d58a220f341a38aef0e39178e240827b05e2431c3e782a50eee165c7f642118de600ac14f8211147e1ab480f85e30de600ac34e869f0daa20ec4bd859f1d0e346c2b791649a373a1c39883ab1f963cd241dc6a90d56149434e835d05e242e43f38ba31076015c76d8fa30b1520ee2408fc9218e09ec1ae852505e220ec040800b1a36152c398838122ee06ec50e4d1b8a4a34e236ac69f0de600ac36a897b1f6225b236ac525090242e441b8d8122323c5468d805720ae1b54a904d1ba1722e8c7e486a90d56346c1ae8d7902f6399c0ac885d10ce2be43ad91d9227d178e48e894d11fe25fc34e84810d3e1aac35489e71f62264c13d82f11a421f9c5d190c7250e1f442f1939d015e1302690c97f13ce3ec44c9891d129a23fc42f91891cce1ddc3b18d2105e209ec7f5801b080218742a5841d0e62204c1c08a3b26054626402897f1a420bc448e894d11fe148c29391891fd7217c30e8feaa313152c2ac85810e62459c5534feb8802521c2c4884502f63cfe5df8f3f0eed34860548d2121463faa80fc29f042228fc39c4c7d8aae14942408bcb20c6233446388d1106e2e8c563875d1e2a3f247838bab1cce3a0c6bc4a3f8e661a742d4869f0d4e4aec51f8c7c9f9754fc21a91890cc1371693994a0971740a410746b5a1a627ba108c6ad0d6a236c44e885f0422249448488eb17161ccc4bf861d0a4a1b742c58e670b0619f40bf93c697bb0e2c13883d2971731044c042118c3a0a7c31786ad0d6a236c466889d10be2014379802b1b8a137410887331c6e0bbc1868bdd106620f454a879b00022e2a5eec733080218bc2408b19278a497c5c5cb3b24121ba44ab893f13250846620862f04222f744198a951676407c5c54bdd830236c424093c517ba148c7ca920c9b8b100431786f300560c5c8fb87331f9620cc41c8a9517423efc5df85f3248237142aa94bf077e29c27e5c40109022c649e292d705e2482443f8881154a1f546be94bf1f963f24a4390c7278f15547b5520988022cec2f99209290e37142aa82cf296629c296bc481278a2c64200924124bf21fc55287d5297e3f2c7e494870aaa15647b55241880217cc0da81cf21a6264a8fbcc410c5e47dc920899510662a5480f524189024f1462084010c5e47dc4ca901f10fe220455287d51afa3f2ca4390c70aaa48364a8891f12023daa80fc9511202100459d85f32412521c80f8dc4a41316348f18844a3ef0324379802b05222c143fa4f6ba2ce1b8a108c96b0aae08443948965071e167c63f89568d6b1874356883716321ad46488ba31b021bcc0158401290e47c4a5f85f30aaa155c04f81b514e240f44ca4b8b8b1a31fc4ca46b58d5a0a7c35a861d106e1ccc4bf910f07ca14943178ab50b3e174c3318cc68d6b1bcc01587330d5a1ad430e894d11fe32445d1879509022e2c18b906b080247c42aa85f314e206d40e78992971725a404382fd1ada547404f8291074e2e2a35ac29f0d5a187441b8525221e44643a8835d07ca20dc78a86f300563604240862f2a421ad47b591ad8b4231fa7b5c48117463f24648941d0ab22cecaea91f098230c340e78c7f036a3daa35acc9117461f9c3ed90c7008a066c2eb858d0bda2a8c50f46ad853e1bcc01589af12e21ad442f889d119a236c60886a90d4e26dc39986ad136a44fc30e85290a56243c49888f10dca459c8a7c17b1f2b15642c446ad8e661ab2608cc41136e187439986ad0db91ad614f89af12e21f9c6c08ba30d6a1874379802b0c5e26bc35389b70d3e26c4743859f18220c5c200841d00324a6463f81cc98231a744ad82fd18fe2614608827b2146297a608c95b130a09ec72785e918211ad614f86f3005626bc35a925f136d1ad64b88733136a1ab430e86b49c5714ac29491668d6b18bc9a2859f0802478c96b46ad936a198c33389b10b3e3a1c7158714853f1bcc0158f95053e249448488eb12f225cc4b889772aba260430a84811e1e155c6b086ad10be45cc35a46ad880623ac4928ba319223c1c5b7809f036a29c481e896c853f3e54379802b053e276c4e993232b3226ec35688db189e48c44ea914193163ec61488d668d5b2e8ca8d429f9f623e5414f86ad11e624d448889bd138a163c30a86a716b2198c33c867b1872) (ReplayFast.packedGroup 6 0x34b45ac88df1b0219e433d875d1b06107a1dbc3b7134e3bdc4f189b71202247c4a889951302276c1788b390d5230e43f38d8122ee17a475d4c398692201442f8edf079a3afc8b9916696730d242c783eb29aa068c1788951123e24045ac86630cf230e4402885f113a2fdc76f9173241a3ea41ff9038876f0edc4d788f1121e48ec4d6898512e2265c2c791a90d4e39ec0dd883f00e64f821dbcd9b076e274ca0193b3131a25e446d88df11c20bc41f587db1b021d743ad8589083e3afca6543b79b361a9c59c8e4111b6236446e88df11c21f6c3f38d8119221fc46a4875d0eb63f441db897707d63afc20f82211b073ea42c443b787121a9c1a4883f064a0edc5fb8c2f008a376c178817f00d6307c3e543b78d4e262c48588ed076d2ce635388ef121a24b44b7899d076f163c7f142638e720c341318211013a033c2b685690a962ce426b84c9003a360c309862f076e2b8657080d31625360e15681c51a320baa59cc30d013a098c10880cf0ada152c71b87071b2a4ddc309936b1c023f6c46d8c910bd60fec26780bd076e555c14686f127e60f8428643b7803a4ddc9b58e011fb6237c3ae94d723ba4d12131c211013a033c2b68569061a2ce426494bb05d20bac37783b704c609ac72e4b39861a084404e8b39019e152c71f87071b0656aca6b8f35134e26dc4b5898104fa0d240c08bc90b121d743ef4f35a72a3cd44d753959e6a4e269d9896312f23bec4cf4f358c261a9c2c7872111b6317c64881612ac617aa6c1c0bd1a7e133c131826b07ba0f7c3304b398b3e1a14170945914a5027604e87388d5b083c1a0409d9e6a1ab404e93771b0608449b58e0109ae2ce42a5924111be4df63ae937c9b073cd410885451b0538066ca8e00a6fb365496b93452a06378c4ad5345ab12162296bc9d512c2378e0c0842e9673084426b95b30a2214e429d8a51167249cc04c83fb25ad2ce684f8d9526d61ac46f186150bd62ce4994838f10f5427e84f8984a65356242c546b1a6d6274c4c5838f0c3a1ac296bc4d7003a4e1426880c1009605bc1a0931d1c6209640e687049b0731fc186893307be38fc186893318fe134405f82ad07c211fe283847b0a7211fa04ecf350d5a084404e8d8322ca152c2b68de18182133c1fd93772482236c46f8c910eba37844d787ff135937869b58d95253e378430a85eaa53f2fe44b052879b2a184c2f58e00a37f198c38c929e9b07084463f830d126638fc8df493385220e8c6c1487ba71224ca358c9d313aa21ec499409d8d5a3cd4108809d135e26b44db89b10d62199430a8dcf130a0e3c67193c0a13f36549a2898e813b3cd43568211062e23943098dcf25ae0274147836d26da4ca404781ab14a2490c457854b250d027679a86ad04220c5c47292d726d6373c3098545013a1bbc1f083db07be132c2a58e3f08d6490446e8d4926fa427c9af537d94a2140438d820506854d7e38e845924e54d164c595031319300e1788c02a4bf262c332898e813b084418b88e51b9e184c378925f0a9615b471f809d250f198c943409d862e463c29d8a510a0202740c18a7904ea4f3c0ed80f8a5af36544f189db2a0627a2943d36b19c6490292fc4cb099a443c1ee840701760ab429c8a5126fa1c5c2878275066e51ba356c5a10d594906852946d214a375ca3b52099a921fa28c7d35f0e3a45d621592728d5b084463f86ad0c5e45d426b809b23b256cc2b68185240e2c1c1b8918ea40f174c38e91f787e649ca8ecc53b14a22c1c8c4c1ad0ba945ee3819298a2eb18bc63f8e37062e026c8b2856d030a030426783d70ba62c1c38c8717231d459626584cd07ba401c2875121851e359a887c4cb07ba141a85cc25f03d142ae22a83f8a0e3034c1744f359e6a1ce27f1c3eb16b219e433d913118be20dc6c08a93083e068400d920729713cd66b384371e6a28bc38b90309e6b4424a668d109b9f135c690c0bd1ca631fa60bcf3527b92f067f18bda84231bcc0158c17042234845e08dcf137e1ccc9a99571282e331c4e1501f835e4ca27e5c2f7016933ae67582d2982f305c80f82110e663f2a60bd01f1a42084439993530fea305c240907113c20faca324c17a8a6305c34f90aa98970a1c3a347f593a6566c4ec42118e72407c69086f3005608441b68d95051e0c4c99482bf033606ac5288c0f115e4d2cae186630a9615ec0648e350fea468c9b583810e522c7446d886b1746312ca8d50a5a6d61ca252cc48114b1373e3998dcea03f169c379802b19ee0842690c5a11a413fae0188fea9fdb20644f34feb805e1a62690c2110de634840154fcb935e4d144da4a3f8b3e28fa690c28f147f18bc189919a86d70a3c1b5919d057e06c404780348d5b0a3c1b686ad147e1c5c29d939528a128fe1b688af160e044c70c46ad8b3e1a149ca829f8bb2113c2ea42118de600ac14f821113521ab439989c316424f2a356c21112e626f414f86f30056271451f86a71386505c5e588c7158e1c8c1c786ac947f08444e2829f135225cc4de8911126a23cc379802b063628fc690838f04f60bc47e589bf0b2a448446d88d911c21f6c3f3888521e21d6c76c9177183a06f40dd87470f921dac0ff8ed69f97167c3428dc50e36294410493dd27aa3cd628183409b8b1a148844d2184220a7c37986ad00551c4e30e86e28d5b46b44c3442f9c42)))) (q (q (q (ReplayFast.packedGroup 6 0x4f040698a7b0c153446281847f1a2200b2135c26b0da114be320852f0e45344631686f1278e0cdc29d850f1a220f749ea53f5818a061c0ba538987ba4f02845cebb13a936f62048a208a071694016447f805a4e2428193f508fe36f46fc85a5211638949ff508b805a140c23f85a5271237e49fa8dbd21164ffe686840b07c6112c2a4915d1fae083a845c7f521160ab223fc02d0a064fd49c493ff0b4a11fa9ffc5a5182e102c31693d4a7eb14242d28c7f270b102c9c24503805a169428145c3a646327c2e145038a0600b49fa8409271211fc027804d1b2237e41f1447f805a013c026853907f2553c2048d9108fd4fd628193f3809e01346c88506a7c325dc13d898a8a07140c39c53d58c1a182413486d0a7a318b40e3860ca79f1a844d84c178a7249cc528853b145e082460b53cb8aae4f5258ac30d1c5d140e01685a5005a18b49c493cb0a2214ec29c83f918fe1bc413c828f1a222c5452883dd0a06182453c86d0962b00b43168ac107c6071c1fd860b0d3a4f3c9eb93d1162a26a44db892f29e52c569bc8b1512f54de62c89378962b26fc47d8b14a7af26144c7898b0b222d629e7d3cf24bd4f565d294f2a79f302c17893cf283e4f4433289b1137e2c5648c89e929e6188c58a88daa7a326ec4ed9323193e53ca9e7c7dd0fae2efc5d093cf0cca3aec4d853cf935a26ec4ed93231eed34465178d10a79718b49e3c5070a120f7408a93c18c1a32c43045389a7121ce29cec47308de18229cac60b08ee18329c4c02d0c52481e2ce91d926961a4490353818782525a9bec50f066e4a1e2d086f0a47744d41735235861a24ca911c5950c85483621584589ce709ec739481b8b1e2b6c40d51dd92f251ac4ee51a9839a4a628bdd15303d542ee0f6826c9bbf377c3924dcf847606ca102c2052695353653485d3089a00d2608d223130d2f4e2268a5297532ea44de4b3984f62f4a534c5d70476174a518c99514d2263246ac27b05e242ea3fac04b009a3c5a3a2c1b10585084618b8e36819f570c161402d842200b42b580cf11aa2e7c3a287f5042200b43a286ff1a991fd6027906d01824af23a2c211005a15ac0678733173e2354ad98745055a0ea47438dd126a636543fa869d04ca38048ae86150a92112c59c83fb14612e7e0268a651e66553246ac211005a15ac0678dcf003a4a2c34e87330e8a0c3446a8fb1126602fc15693531c024f649c08d0d0dfe09dc0f5819b173e1fd63fa89ac973f18545488b9f1821353620393d68e8b0844016856b019e46b4399862f20da459400e8d4d0e8a013c0e6917a8e8b0ab41d48dd11962097c3a24d4d809a3ccc6a6507192f226044bf8ce512ed41be04382a8a07b23ec48c894514953cd647b8915127a292a749c4570d31397605e830f20e23aba6f1d4d3068537861f083df16734e1428743b7931625841db897691ab23541868291207a134417383a5080e034a46ac30d126638fa285c08701b50ede13d893e84c72f2c4b6409d8f6a069a016c73904c60274067854b005a23541db937717064dac46f937d1c010ede04e80cf0a96098c0168de111aa007423583b706261bfc28587ab03362ce44f189b712d6276c2c7861503022a4c43885889673378c59c89af2476256c3538e930e512ce614a8e5d16723a4ca014b398c2a32b44358ac71c822ce2656c58f152216ec33183e5195939764b186151cb9378e4e995991e6a258246ac01d0b5218bca638cb51bc63f8c46a95a1134d23566f18fe31c7a235446f875d26893f8e4ad82f7130932d6317831300e9235671e88dd1a924dac00e8de327120bbc30e871311aa32d26f0c02d04c6084404e80cf0ada152c7f18de10b5238dc17783131bc71f0471e88e10eb6378c4ad898512e2265c0c08bf69bc738f4470875b11be1d7446e8d4911b64dac9c4906f1bc64d12837c7db1b3625644aa88e91242241c4b289571f1a325c1a48c1d1db218747af81bb27993f8e04e94c7005a033c13182110ada152c1db8acf1fc6269c77b89e3136e240448f8951132a25ac4ed818105ee0a0c1f5858f0b12217c4338c5f0fce36043ad881b05aa3aec1e783d30cf202941ff834d22cd3f8e7f1895b130a265c0c08e2111ad3f8e7f194031d26258a7f1c613052a39743538f350c262ce41c48d5707f603042674f35a80a3a4e0c08e209cbb1a9c4ac944b120e255c4b08f8d1cb90ede1db87c1934e3bdcacf89b6876f0edc4d789850d4e3a4a1dbd4d7271218543e08b38805b0274067846b04c6152c10884d7062e239471b8613076e4ddc920909f26d6236c7008c91250e0fec267809f005a26b44d8949d132d00b69b5924111b6237c3ae88dd1a921f9c59c8e9d005a1c4a73dc8850cca2a1454881f720f620b2448cc0312e10ede30980c90e1212cc2718633076e22444f189b713b6163c73d885f18be36040b095631d7539ee2c185890a2205dc73d8a2f0e32023ca864e7b889e32b272ec3eb246a35ec2c788db037619ec11a8c5f20f616ea448c613112226bc4e9940311b6237446f83eb1b0235243ae8589083e3afc8378fa89123184c448923b135a26144cb86a71af6198c6ab844f2ac5224631986130d4e2ce4720838911b6237446f8c5f1a921d74448858f1aae0fec0b0884c91233f4447b898b1d7e45cc6bd822111221a0a59cc6a7133a260c1f5858f2462) (ReplayFast.packedGroup 6 0x3474333867f0cfa26fc4b29589080202a47d591850aaa15641c5903d02be2d6c0414d1d85e234744df85952145347640c88fb128a259420080a905e209ec0c09185071a0d745118869119a01e43f38ba3015240b450f81c29a372814a364ca58a2212aa436cc5f16491c5606587330e2a21b45bece8716fa2ff6156856f0d86169ca714183830604ec92d4b7d809a3cca436ca0509b24d4c55a835d16fa27744c689d30c460bc413d886c96fb281455a8d5f05e209ec1ae869326a6136418b8707089e12a4256851100ee28b6679913e90db21b465288688e2b032c00e90b91d0e073497f871512f2258c4de898d10764e0468e47158e2a0f04743861d16fa2484483895512ba2584200858f0cee301435486ab17fa415c2888a2d1e6645e25fec6770b1e18740bd817f0eee1d8c00d841d102a204c6c08b4314762274521868123052df6743818116fa20ec4dd8973075619dc82b82ad0a2228b25bec1810152346c33b8b7d12ee4f845fe91049a37060468d90570a2228b45be4d1b83021874aae8977121223ac4928c051c561a745a185b707ca169c21b83e31a3611d420747159d0e255c4b6898b030219dc82b8511145a1c5297fc28f06d20c4c378853325321bfc8e750b981961ccc9a990b911f2245c4a0896313ba26f44e981810c4638ac57c91dd051e0c4c9084e2b90ba226c6d885890b161b942ac8e2aa1731ccc9a98d951abe42e41e08ab521470d7430e920512ca428c4df52058d3e3702851c1810c3a09ec2008819180a02a47d5869d214646128d7c1a1264d42e66af80cb06260a3c3999353235e206485c8964a35f18744df8dab113648444dd50b986d214cc20088191f56152c9a54faba68a33c47274d5f9abe261a68ec181015209ec5fec3812309034e1c08ddc8197032c063882f0196471c065873301a626944c9896913860e0c0c082f70e1a02a497f87eb167e036400c91af1a39034e069946d2715034e00e80cb26ae034c3988d1d17fa55346d6c2931acd2ff6065801d1a3a1cc40638fab05de36b43988bfd28a21444a9a4bfd996200745fe819b03ca097c1564d1d818e0c4c68e8fab8e62031c68c8dad88e640ba68cc2ad196242e2069d357018e0e048d78d9b01a605ac284851128a2233446788d30fb61f9c3ad8fab267a0d749c08e2d05462aa49ed8edb12ae257448381a10b1e18549aa8dac81a7366c9b483810762034c68c825d05de07940cd8bfd212626644c1895912de02a40c09184a35f031c1898d191a3b012c8d44d19a6d20ec40698d1881971ccc2b5856f0ae21cbc39580cb1a3a13642a589e113860ab418b82110e0e2764200947313ce10dc99285370a66059c8d281d7235d4696103827504d9347650291a51a3a167c6ae4d1d89b2152c21b8d1d1fea481268ec43727de51542d38d1ca8ab10dc2a5909325aa234407d875d1ee614328d2ca05156a0d74a2a93ee940b13648d28093062a538426c8315140a113c383545589b20c5c10887070d26113cab38a05095a144455a807711a94fbe26c898d130e357c108854b086e262c33b9205a0aa14449924d5fa7a620644c740cb8ad61ccc2a5856f0e56032c4568d5f134a264c4b489c303021c3490287ea9abf357c9abcff50cee25844dd88951315357e2078d5f1332267c4c1945512b1357e6af895721264b5446880fb0eba3dcc97c884c9abf06049f740cb8ad6152c39993570ad61ccc2a594651b36357c55a938101964f4c333838312ca26fcac480a923095196a32946d803a32d2a32d35326ae357c84988cf11a635243ad93091e8e4c6a44ac8951e8d51560c084011c9e514e678858897fb366c46688d30fb61d6c5fe8faaa5ff26944c9896912fe4bfc4e15451a12644fc4b7539d87b20f6c330436986260da28c2c2d5166a4ab26bfc9611316267423489ba97fb0d7415140cb8a9615ac6af93571b362ad484980cb119e14446a4930905e24b545fe80fb00ee4612065cd5f26ae0d3c55a9449119a233c46987e71a921d6c9848bf705e223541c18d7f2b1a032c7225185a5f212ba55acab512f136ee349844e8d831b048c24cd183920c346688dbaa7134e749c45423805a508c227544b8cc6174c9a954178d8219821bfc02d08fe505c2b883ab25e61ccc08a83ab0ae2012c5c5828f0a120dfc68686aca82f00b4316847f282e15bc01682ad28871b24a1ec5a52309505e016862d282d04f609e8182a84f0ea48fe541788fe00b42d2940da80629ec8fe82aca8071b1c204860888ff00b42d2847ea31f18b401650b58fce300a66dc43707c64e7c7ab4c1799b61c822e1c987182212ea29cc47508f2182223fc02d0e72500c23f918f022a05cc2e1862d0a71170e60b8b228a731ce463f847f2806463c2b6802d0a964f541fd83dd1eae4764288853924e641fc0f685c3138a3be469b45c3a91e170c46d88d91b02221485a908ba11626c297ec62313b5463e016847f281a0ab42bf840b25fa3f5c8c78a7906822944a0b9272a31f00b42808505231e0f8ca11c4552885505e215850ca81b15fc20593c097172e2c1a2540b84be096c305540584c20994305540388fe00b423a847924054ffe4bb93db9376262c366896090af27144c089950d9a25aa281c43710ad0dfe1bf850888ff140c23f4d118b221a84297447f88fe3444027804d27b53446688873894f7)) (q (ReplayFast.packedGroup 6 0x20c532873d055a14d49ec450381064ebc065856b0a0e14241ec85030bee17f4a1c95348bef15ac2fb45038ad62d6a13ac1151b21032e28180cb04ea181406586bd04ea22b2281c0cb04ea181406585a30d7a2144028827527f22df421b85030a1a00c471c4f8d8b3a0f642e98feb1a9917fe94286f881973ccc13a85ff0196020c28383d90eaa3e327d5c62313ad3e3628385a507ba1bc451482929e6714d451645cb8b96113a065c083275e032a540d35315f222146e1935d1b4a2a04a8a4dc393ce250c4ec45f7aa5a1cc2065c0830e7a020c2ff850707b21d5413a90c5211254b426f80eb0e6217dc0658d5c8bff17fc041854b1b86144429a862b1d193c863338fb69d1b4d4c654905513d5370e2b785711b860ab2606c6651819370e2d28a2d04ea4fe45bec3d707ba4fb4844427596fa09d26ddc5a51b7a0ab2679c5a507c61434300833b04d909d60418275275e2d6ea138b5a84eb33cc31582749b072c1c6bfc71d22ea4d7a13ac27507ae0f6c7ec427580a2020c1d493af0eaa33cc0e386c908d6152c30985a527f20fec1ee850d0e7a1bc49af8c7f0676198c136826f04ea1a5c21d8d1d13ea4c826afc6f520d222f268ec9e513ae25f4372889d1146317c6c0875d0ce2360c20e4d1b8b4a500a679c5ff284e28b429a8b5b8a120454560d3d905592ad60e3926e945b020c39e45ff8ade15c4395943d0559037e7c689588107020c06f856b0816403206fc08301be168c35e8b7d0c0a15bc2b885ff055a0f5c7eb939c8c0b47ec97945ff81be2df404186bd0b462144257843727d9037e30280df0bfe020c2d286f106260a4a302c60507b2037c0418701145a509c2d29403158128b606f86050e02020c2b7857107ae16949e048bb82fe0f3a432c18115f238aa302c0df0e060c5c18992c881bf037c1fa80df01060f6430284a11eae141c2b78a2c8c0b1c1c3998dba81bf020c45d80df0b3a18a453485d30a661ccc2578699089a4fb206fc8bb010617fc06f801d156a18b46aa8b5b0e66012c9a99299194a1a7430286f119e6219428884af0a1201dc7a982b503d609bc6bf86230dbe370c44d91071b4933ce4c989c313b226944b486230e1a482436e486590ca233c4688d490eba33ca67ac6230db933ce36e858b0c4632ce0c08960994b1cc40b5850f17fb0f744594b5b810617fc5ad8b9f8d8e4cd25adc2ad23fa1bfc2d28a7a95c3169437848bb91762ad6041856f0ae228b639582ad038e16943fd48bb8bfe037c041862d11761694a018537278d22ee2d2940d075604549fa483b84f60d7451645ff810617fc2d186bd18fe10dc11885330e662284a7f45ff861a17fa33ec3ad27c517fe04180df003a17fc3148d6516b517fe04180df0bfe19f41ec93131076128497c85071eae28ac89a86ff07ae4f043978e8c90771c1c7c78dba8cfb020c06f85ff003a19f441d856f0ae21bfc397872b055a072c790945c9077020c1aa86ff0d2519f633e856f0ae222ec57092c88d27072494c467d914e56b496445ff874e0a441739291226a2e2a06fc08309b23552065c3550d8e17fc95b82ac8107032c2b5900d0106471c1ef8c7e8197032c041883b061a037c34940cb8e66032c4f0861d1386100404189e727723fb4a38869f0b2a32449a983e52072227433e80190e2609bc317830d01be07ac0d78ab496b7037c1fa8ab48197020c18680cb1076020c06f80cb0d27020c349883b16b61c1c5fe95ab173d2ff6250908e973f020c349883b1f5a00bcadc4b5b81be031a41dc0830d2613641878707018e15bc2b8872f0e5610dc1569325038a46942994693874e20ea065c08301961a4c590c5a118911a4e04180cb0cfa1a4c46a870301bd23561868e368d27020c06586930cfa007406388d50e062ad41fa80ca956b3eb40d681eb046e176a54cc6411c761a746ba933c91ab031c6594693a35a020a33ec08309b20c3c3839459095246b4063856f09fe103c47340cb81061ccc9a9869301961364502830f0e0e2ad4309844f0952144489f88cf1a9219f40638cf5251519f62b785710e5e13fc20782ad038a0b9408bc6ef07c5032e041830d01be032c94583a7052255349f240cb81061ccc0658ab5061a037c9a98a2315f2045c210867d11f2245c4a089bd13a6258c31181811c5519f651188cf11122be471d88fb123225144df95890c3a38aa08bc5070a1e14dc9c995b7022d037e2b785710e5e0ab40e288bb05d5032e041828d06121bc406583e1038a0f6c9b280512b5a537428340cb86120a3454c901105c9020e39980cb01062df406f856b09a640341fd89e113ce1a7c8b2861d1986324444e86dd04224d4a06fc0cb16fa1ccc04189e10c3a270c2008993123a253447f93b91fda279c43f888119224d4c334866b0b2a1a7c59f875d1afa227468d903912fe3ea417890c70b1636c45f5951d025e3daa041c0cb010615ac3998b9f11aa134c8b2910f140a1444108900d151a0f5c86b807701be19f430988e491ab3a1c5fe467da6a619f44c689790e2b0d7446a467d8cfa1c541ae913f04f60bc4679471592ee387c4bd9107113636aa33ec96d131e0d74902408381961c5459087151a362ad41ae808313ba26348ee866705e209ec46688690fb601dc151819b0c5e2fac00e89630f5606043818ca520ad020e38a8d1b156a357c178827b17d6) (ReplayFast.packedGroup 6 0x26b44d7869f273103c6028856b0a96136c19985050056189caa586f5117a22d445f8bbf14d62e843ae934129120bfc1a4827d19e629cc6118ca900ee125c2498589083e49ec0bb8019137a258c0788ee08a0b01442a585050a222d6c653c62b28852d6e4388ca714f3184ca21487193ca275c4d9858310e2249a282c73d288618ac2b886c90666071c57086ef0c220f74286846ba89e4544aba43338e560cca1fcc6451b5e27c2199c3a90e7a141468e83f908d60cca282ca510a0229e2235c56b1a3a1cf423580510a9616342d08d9113e61bd445b88bd116a2d0c5358ba12912546c679850524e61c641ed920c8a0b1c743318bd886671cf4199850d25f21bc41d48a790ad6152c13c8291085649cc01a92750d2e198c2eb8b5b033627d437c88b7117a22fc5a48a6b0eba4d041538077028e05dc2c443338ad615bc207873d00a2141408986f106661c741f18b0721553476a2183f98e7a11ac1fc844f1afd33ce4d49067135d170649389ba87f30ea438c80510b822c1c68e8631006629e411b906907f2141467945c18cc6184c1d480510ad609042a58b2b02261704286833f16d20d0421083dd04f207b4130861116b61bd4a1089f5116e22f445a88bf15a62d244428bbf14d628ec5d0875d283e54849a094890c8a55c48638d4309023b847888fc9143641240578ec90e860d642cc819d21f21e92824c74100ee41240a34d43903226ba68ec6630c260ea42a58b07006a18c46a1843b08aa169457083e319e60fec1378d5f1a3944de30b81e503d606d417785ed15864662887c0d91241441e1078638a20b0eac398507d851a41f2623c6770b1e311a87dc9d917022782871cced16f542e634e9098a1474d9c8de507d875a4b3a834c3a9299d081610290e2a0530eac08a902894ff190453f935ca073060417b9136a02316743784f8b875a0bb26d7c45d20f935c62c891af29a1110622085829a2718844bb4a2d9b5e1c72122c99d27322662075c2210e26163c1cb8ed30bd609145f683ff0ee501465168051010603aa656c5350d1a51d2065c441082d020e29a908e80b7163c2db4051810615ac065856f081e152c075805b11fa246c4a4805113be270412084010c3a1aec9d348979f7643ec1af46bb8c3a10044098bbf152a2e847df8861179e130c35485890dce12240a681810be229c46bc405b81061cf429a870908d6020c2b580cb0ae215bc2a580eb0c66123c38f84e32022344c3aa83e5112e27cc35d86f5117a2efca9088bf0eba22dc5a18d7111e6244415689bb0b0609042c78e4b195a52b420b8589044a0ffc02d4ed1860e0b9a35dc917128226f415682410d75225e2e58a188d77189c65486f5117a22fc6a48bbf0eba105c7b0858907fa05ec0688855112e14c435d8f8a9a2703ac04180cb0a9615ac2b785710e5e404421b8535264a137c247853527da42241f280c91da2187c37a88bd11822efc3ad9521207241a448882ad133225cc12082ff082e107c76f83ff1a2541a630f86f5116a2e8445e8a6b080236dc5e7809f0dce17c40da830b05d540e630f86f5117a2efca9088c10eb622d451d88b7169227d46cd941f283635c44cc8973185e3b7c1c18349285535c630f8d709da3245c4a089bd12f2267ca7682ad0c4e0d2458b827d048232a47808a73117a22d40978bbf1742105c79383fd1da1404674380509d1b06ac0f24d4d880202a460c91f10dce1bac24486a90be2297c560c38d143d09d62f4841680a706c402940f583564e3a075c083275e03ac07a850707ba142413a84d102d22b0213ac08301ea141c0658275018e3a341ec8d4c9fdb2c1c01a871d04721752746c3d91d1909d607a80eb0a1209d42834d8387521cc2075c0830e7a013c03080f50a0e0f6402585090196020c84490c52a1e04d41d482052346025c07580e91b060ea4025804f0c6234643984fd98dea22f45df9521117e1d746a488b71686365447c891713ba274c3328ca91ec230343728589295a1a8c799c17b22cd353625784a927da137c04885a11a992df661d8a7524c103d6041856b0196152c07a85110a6a32a45be4e398622466a456cab3083d03d607a8a2c84db0eb469f40f5810615ac13688ad2686137c1fa8755095e02442d080f496fb27944f5866716b522b6516826d08d615ac04183f5095e12a426f80911b0509b62a5808316fa09b42b8856b0196020c79983e525f238e44f98d95115938e68a895751c713cce136856b0196020c746c75513e6364437a954b117a29aca88934084db020c2a5826d16fb144429a8e8c84db09b41ed80cb04da020c8f4856b095e12a403b84df01d603a425484df25821bbc1738b7d1b2327944eb866516b52df63aa89f30c621bd4a1089f5116e22f45a48a6b268209ec15385f783361eaa136d1e90e56020c06589f31b2a15ac2fb83e504da22b69a98b5b0dea22dc45e8b4314d64c342db89d312562752136c5f725f2044c1f28083019627cc2b586f124e20cec02883f10cc61a5c11b826d036a22b45adc9c113ca20644ef48ad9b2a1bd445b88bd168629ac2db885193a629244ea45f781061cf4065856b0ade103c0419089218a137c048805107c614142158a790069140eac286dc81973ccc28180cb0ad6141c28483d92a1e05a42058ae88a07032c281856b010617dc36385a5275e4f1a2fbc56b284e))) (q (q (ReplayFast.packedGroup 6 0x9048a18edf224d450e50d8d79190206042918ec922ce0d2c1ea5127813e029c69f8954a23f120437a88b517423c9ca808b98a21b1bd445a8ba11dc2027c45b8ad31632005c4bc8af11a7e258a849c6f5117e1d7474188b5174222dc5a48b431eee26f447989111deb25cc8b982ff069209f45f78a730336020477a89bb1b8b1a1475385cb0bb1067e07880510ad6072c7df85c3033e31242a58e8700561bd445f875d1d0622d45d088b715a62d0c99c88ef121a267c4cc896f097e45cc6e2899d0b1e290c738910d17da01b488f507d8b2e1f3a2e1c5c3002e01442a5856b048203c4743802b0dea22d45d088bf0eba3a0c8248a3b117a352483e89bd11e6261c17c83831cbe17a4779507d87f6005c028854b0ad609040788e8700561bd445a8ba1117e1d74741904911821d6c51d88b716922b4c5a186c5163241f4201922d212615940cf898b2abe163c33195010b6d424e7708d9b13ea25b41a48c23054a3b7c7938d78a0fb1bd445f875d0a9645cc45a8ba11dc222dc5698b190902005c51d88bd1a922d243628e870482263417c83831cbe02bc83e89790aca067c4e9955f1ce2198c795507d802e0d2487c90e08b8701442a5856b048203c4743802b0dea22d45d088bf0eba3a0c82488c10eb628ec45e8a6b116e2d245a18f770b8626f4479891105f20e0c1418e5f05aa45cc0dd907d12e615944dd858f0bd6424c0cf91d4a1272a447258c1f0882505283ec28307060be41a48045054a3b7c60e80631de21cfc35485eaa0934ce4477899f1332260c25d84bf05f202bc0588a350b2e0a149334fbf81e23a1c2b58051039600ac120854b135226bc4fc89971eaa0eb47df858d0dde1bd445e88b514d62e8420084c3224e17c27dfc0510a9609042b589a91d0e265c7aa86f5080223043ad88b5174222f453588b7135224c4478854b1f7e12ec35486e70be24e5c62489709eab243c49888f1130a504c17c82830dfa22d451d8e5f05aa06ec05780b1146a3efc354922c83971cf40e580f100a226cc2b589c10902168c362854b1eaa204c9fc83fb038e49bc75d89d69eab2e844e085a3209212ea0e5c0f10b46072c83e86f483973d5445e8bbf01e215ac3628e87033e424c4cc9175130e072c8a89142a2eb15ac45a8a3b117a2efc17c83831cbe06d48a491519b8a0fec75d89baa12703c445a8ba10b46152c7bb904987f64fe27aac05101e2424c74389970dea22d451d8f5507f64122849c5a320fb184c3604f558b461b148a48f55036a2614a0982f91cbd4126078819f00a215ac4d4893111e21c242a584e31b8a26b468e8f8b8cc6442268ec8b5174212ec37388bf0eba22f46a488b7168634742db40f180a203c433ec67d005935fe184828d252119f6316944281e315ac02880f10cfa35fc0158f8b1fb227ca7c5c67d1afe3e2a7ecc28f250d3e2e2a589df00a215ac4e089b326f627926bfc56b0cfa01442a58d7f137a23cc49a8911135226fcab88a010c3622f445f8d4914d61d746618ef3a2e63afc38983ff1de535fe313867d00a2152c6bf89b10dea277424088b517422f3a6bfc67d01e209042a58d7f09021bd445b88bd116a22fc5698d4917421d7458c84bf1eee3f247418f971f1616544c680b11d353e5e24086f5116a2e8425f809f20f93e2e2b5867d1afe152c37a88b5174222fc3ae8e83116e2b4c58c88bd14d635241208f3389023f247bb84bf265a02c474d8aa314e2292274dd1731d7e0ff4795866b129535fe33e80f100a2152c4d7869f1a87329c20186f514f324c447888bd116a29ac51d8ba1149206d46a184bf013e29c453c89849a8724c44788ac118622612560c4890dd60be45609302994f3efc93e4a79851a3e2a51ec24114790cce37a88bd14d60ccc4d84a3d8dea22fc3ae8e83116a2e8445e8a6b1a9222dc5a18d952a363f64a44831f19e6120477091730cde2a8c332869f14921b7c90d8a7110e309cc51e467d8cfa329c4eb862300a219f42b5854b13ca275c33289b3138212044a4891b11fa249c438886b10e62d0c291852717421d7444d8f2b097519f653c80f116b61b24028856b0482152c37a88b7116a22fc4608b4315a628ec5d0875d0eb6350c4d889bf134245cc2408f771dc20fec04f867d2aee263c141838301620b4c0da86110b1a16744ea8e7115260ff460f903c9a8703c45ad86c90ad61bd445a8a3b1a863a6c4cc8f330b3a3594378898704f20be41c18d7e9e67244437a88c10eb622d451d88b7052a26ec773866516ee3ccc4c383ad25393cce5a182f905060e0c41682d3183e486c83d4e9b81e22d6c6a1854b1d353cae1fe86e51de73ccc2c44e9b8dea22d45d08e9b1eed19f6146867c9d370fec2d293f89b5f249c4ce4d4380a2152c37a88bf0eba3a0c45a8a3b09c6265c6a189ad0b3a01444cb86c91aca1bc44c2941304f20be46bfc2d3036a49ba6a1c8f10dea22fc3ae88bd1a9222dc57c8b430cca16cc8498d1d888232a47b086e50a6209cc7954b5b851e2b82282cec90b05136e4d4897113f23a6c4cb43f98dea0bfc45f875d116e2d2437583f906b63e5c53943f98d3e0bfc81386630cd219ac38e8bed068e43e499340ad96ee068437a88b7168619942df866f0ce216cc18d88b51742221456984811f923ddc770958f1eda296c5f680ad0f8a0dec77981ff0d460fe224bc9a90667) (ReplayFast.packedGroup 6 0x3c1451e4f3381e2178ca1383a91d0e072c4de94ed1ba21be434e826504be22f46a489dd1e66189c36e86631f020dbcac94f8194a24d2a799c9f31be330344e9487180a203c42f1942707523a1c0e5824111e224c44d489af13624cec4b889f91ba20bfc92c869f04ca22dc45e88bf11822d245358b3f0eb617ac99f83fb1576027c6f882c7017a18e44ad834724e606040af90f9087621c41ea4df18d3e496445e8a6b0bd622fc3ae88b51476352445b8b4905fe243c49888f1130a09ec16a838d07fe436c51e456b8b2e1d0c0578fe687f3156485441cb8e7a15ac0e583f91963167c7c043f980a212cc88683f90ad600ac0e580f1018e32c4500861b116e2d2479989531be2066c0d7863c9be30fe40788ecd07ca0f646f891ee9e670144259910d0056280445e8a6b0c36561a658c0c7133e189c4ee891711f2120425982410096013c37a88b7117a22d44608b491a921d6c5778ef5131a55cc1d68cb11a853bd645a8a3b116e0be41c182831b420b5441680af0b324382577c917128223e4a76897904fa0d2476f94d117de29cc2c68599033602043a185d51436198c35186dc83970144259910d0ad600ac4f980f115de1b14ab986f511821d6c45f875d117a35240e5805700b23f44494892d0dca162c17c838325bd072e271824100a212cc88683f90ad603c401589f315de1b14ab98e9b09021bd445a8ba11f9222dc5698b19147622f45df81cb0ab215543bb8be51dea43d44c54ef58aaa48b25f2cad3163212cc4c182f917ca55620e5c24100a212cc88683f9005603c4362957309021bd445a8ba11f9222dc5698b19147612ec0e590489d37120437a88b517423f24460875b147622dc5698941133e274c4c68e7105f20e0c14182d5016202bc77a84bb07fa330658c8fbf14352bbe886805109660fe42b5802b13e61bd445e8bbf01e2138c5778cc11b0743d44ea4d43851a0b94aa882ec99830fe402884b3221a15ac01589f309c603c457789f323892bbe6ca84810dea22d45d08fc9116e2b4c58c8885168609044a089dd133e274c2d994d10cca30544bc828305162634ab98f970d3a2bba2b5c3f9221a15ac4ef861d1d0e12cc90589e48bc70a3c1b682048ad7189c1d480f11b0609948d1869d07f23a1c240910d0dea22dc45e88b515a635245d08b191f9215ac6a184810dea22d45d08fc9116e2b4c58c88bd14d635245a483a923463a1c25982410096013c7e88cc10ab21554834897b05fe263c2f18ddb06b23bc2660c6f5117a29ac6604d43928227744bc85590aaa3db451ecf5f1ed515ae88683f909021bd445a8ba11f9222dc5698b19117e1d7451d88bd14d615ac1d480f11b0609948d1869d1d0e090425f84bb1d0646b451e8d43131e25ec8638ddb2811350e25983f90dea22fc3ae910d09023a1c1d488b7117a29ac5698b19116a2e8425d8e8301e215ac6c1826523463f248d68a3d1a9209042ca8f32947b1bd445f875d1d0622d451d8979131a431c37a88bf0eba277445b8ad3163222f46a482411d3515ae1fc83a91d0e4434028824113e6350c34e8265234628f42b5506985224fea59dc481128a27544bd85592762286a51ecd950dea22f453588b716862b4c58c8481116a2e847e48b3b128227744e9866f1479350e1d48a7981e21cc22f1ca3b131e178c4bd4a3d93ba274c4bc85590aaa19c47b68a4a8ad712cc51e43f980a229e44cb910d01e2031c1fc8555135e243c49888f1136627e42b590691a860eb46538984a0d301444cb86c514323a9cab98971033626141a48db49a8701444d989f9132e26bc487893111e212cc26d8ca7252a2612653c2f90dfa22d451d922c8ad701444d9910d13f229e44cb80f107f21554498890f135e23c437a856b116a1b1451d9573245a261253cc051221a26bc53c89b2840b08148348a5094f301447438953136115ae4d989f906650fe61fc910d00a226bc4d984b3048203c44fc856b2ae61a7436289b11a86136a1fcd10d00a226bc4d980f113f23a1c4d8869f194e100c1d4890f126223c44d986f5117a22d453c8a6b14762e844b88a49036a447c4c28291246e0bb438d809f07f212fa88fc403158229c425f510d8d9203c48fe82670096509c61150938f9e21ac4934fbfa1363c0277ac5550ab2120417c86f9116e22d44608ad30fe228ec5d0875b16323f2484d94b30eda286c3b987a302163bd41418e5f06461c347df8bec86470d2c1e6821706453efe3b687870df222dc5a485231d9e2874045818917dd3c06a5991670ed20d2c1e64ef58df222f46a488b715a626743108e711e121da478f867b18c935e61a58768984716942b786108ae336bc4d0456f87ba40ba078c56f0ae203c4156450584fa2c5c17f8349116e22d445f88c11e02308c5a48ba10eba1d6c1528ee11eee02042018d7901660e143c58c1d0a09067e0098d7881e303c40cf8051005a232e2d1862d0d81170e24088b7116a20b45d085971eee232c770419f833e1cf22b5c9a913f23d544cb419f81e2169c0cf41cb880648b4a0e419f81e23a1c0e5819f1f0227ca0cfcfbf0396067c07885c3189201442a58e870ad600ac37a88bf0eba3a0c45b8b491686424c00b910d137a23cc77a510d87f6005c1d686f5117e1d7474188c10eb622d45d088b715a62c64770809f221a100c88f912705de4b0a893d173058e)) (q (ReplayFast.packedGroup 6 0x1b1c3988381173e35c477e8f11aaae4fca77ec6f911821d6ca59845b116e2d2477e88fb123227544bd863d034209f476f8c1d2aa6531277ec6f9116e2d0c2e0845b0df223043ad88b5174222dc3f88ad31686120458c8fc90cfa3ccc6d3d4b304fa0d2476f8c87298a5344539806504e2166450e4d718df223043ad88b70fe222d4478890f135226c44d6862116ee066c6b8897101bb0a3459e81c9277a50cc1828da701ba454c0f04d7184fa43641a48f631ae2321c53987811e512e7e37c88b7168615c44cb48718ee6291c057913a878b08141e280f101fe2e7c1568a2d0b3a18ac8ec902110e21422516c59d0c5647642848111160e28b47f6487182222c1a1e2c051040a0f144d989c113ca26444eb89a309020a0c2c89092896b15547bb43c580a208140788b9f0e1203fc27184b5055a05241e28919128a26fc4d0898f13aa55dc24083830c421be445b88bd116a23045a18ad31a922efc51d8ba10eb639c484d887105060e0c2408e151e22330268ec62122ad0f161e282f924be262c31085910dea22dc5a18bd8878b177427186f9116e22d44608ad30fe228ec3ad83c50d3a30344dd899d122a262c47b8fab1a3930363108c0c878b1be4460875b116a28ec45b87f115a603c42ee84e30e620e041e289bb133a24544c588f71a3b120484d828305aa0b4c77a80af03f606dc77e832c896f1be4460875b16ee307c45b8b430c4219942df866f296622d45d08ad30902426c60687690d4a3c4450d44b591e224c44d489971362504c4c289ad05060be43108a090b22199445a87cf14760b5425a84b71a393efe4d08383131d31ee00b801318f624427d5d49f1315222e98383eb12ed081607880ff040a4a2c14886c7055a0454814888a840b03c4102862b240d3e067d4841e9e0b0fe451e4e878756346c1564df1a1da0af403b83112072256a102c0ff01e208141d58d43855a32c602893f3273e36ea438cfd10efa0fac75d8f6b07fa4c32102c0f10e621b1c34e80ff040a167415681150a12143c7c083d90e2e1c6c2ec822d0681081607880ff00a20ab408a850916361444102867d8c4e3eaa102cfc50396099c37a89f5116a178c51d820502ee05d48139099013e0bd460545e3a4be4f5a133c3eb13ad081637a8d17117d072e4d989b1181a26b207fc0510cfa1cf407f80f10396270410282670d8a301a133c0ff040a03c42f1826713be031c4f2861d0d3e012c2d0902f08420f642e986630a0638ea133d1fd0d92099c93745e393ca01444d989d70b2221c4132d50313bd081607f80f107521cc412f82651f7e509c02889b313be3a1c4f285952a06275a07fc73d01e2081407f86c50bc6301e8fd8dd0976f06ac16145e381e2081407f81cb0d8a01442f180c7196227cc4d489992ae6261c4dd89bd0dea22f417c8383050622d451d82d3177e163c8ca825d1d760fac20f8c6b0bd200640cd91368bc703c407f820523f647f224ac9971d76267207fc04b01e208146a180ff205e0f642f180c7176e22dc45e88bf092a2d245358b3f1342277430d8c071d9a1684624819b0c79301e4ee95730d3a0eb40288d950bd60fec55d809f017a4a54a4c4bb78dea280437c89f3164253b224ac04b01e208146a180ff2ae640bc1ec84210d3a178c0638051116e22f453584950b2a186c2f583fb0adf2aec26580bd09c112564428b49133e250c4e985a11892175c759897881ff08146a180f10bc6012c07f89a113ba55dc4c7828314020e0c45a8a3b0add03fe2f180ff140648e207fc2051a8603c42f180ff0c36267ca2b8df081ff22dc44280f1018e012c07f8495180e2edc6f8c8b51476012c4c6828305f215be16a809f0ade2aea603c99f13060be46038daf84f24a1a24ac8bd14d622dc44280c700960e04398849528ae2ede5dc842107b216845db8e3a892b031c025804f1e0a267a07fc8bd14d603c482480c70482012c6ca8daf20d237441c0826704ba03fc66183fb1576132c06080e301ca07a207fc8c10eb622d451d88b7168623e44a08917131a274c6f8828305f243c45bb917f0cde1a8c41682d3183e062424a84911d821d1c5f680ff02fe0d34099506981e2013c45e8a6b018e012c34e8df11e0b330c1fd8abb09963c140604daf916e2d0c6d7504980a226bc4cb941313f2261414182f90dfa301e45e88b514d628ec66182d507f6301a2f1c205009603c42f14f33924e25da6a1c2050396012c0788051135226fc4cc8871018e26f4ab88a010c3622f45358a49036a3ccc1d68f971a8625ca7cbc61b140222f45358cc311821d6c6a488b71692244449a88f304fa0bfc76f8ed907fe28f2799c9bd137e186c50088bd14d629240da8cc31a9255c44c38f331f2e25cc7f3c1af1fce09bc3894fe783c60794188801c9f2f280445b88b514761fc449a88f307fe3732799c9bd0c3655c460689ba90e3012c2f1d1fd0d92099c61142058e7a03c42f18291040a0dc41b792428bc73ccc07885e3075227d437c88bd14d621c46e8826504be3e5c7dfcf8106de1a44ac94f978752374434e804f01e23a1ca13804b1b2a27cc2f583fb1576132c06086311e0b038c0728d1890e303c42f189f510e2072ca138f330df222fc3ae88b5147622f45358d49116e2d24743824111e624d448889bf12e6261c2ca95710c3609ec2f58ed91de63d7c1ff8221200a) (q (ReplayFast.packedGroup 6 0x116c23982910636138c52481b5039e0bb4177809f16ea125c03d93410c36280445e8a6b0b2a52ac6a480ad1fa222dc56988c11eda1b74334901517da1e7403f449780a2280445e928714d6125a086c0ff01e24a2c367845b08e61a7402889af13ba53b44bc807b0c4e04322b5c36d23462c6c0899331096b08b4107410d8df222dc5698f6d117a352448b894111f228f203dc6f9117e1d7473385111455010606e8051008200ac07f80f1096e01ec177936712fa0a3c1b682bd035629449ec407b81ba01044e0899113ca01ec43c89e51256277a03dc0510056277c4e08b43021a25f4147836d096a21243cd807b13e606bc87682bd00ee0c4481c8966896b25f41b6828f00a226cc24089df00f627cc0d790ed057a01dc18889672b8602a481c8b1b09821e441c085e12a150f160d78311057901ee4be8051136601ec7ec89d680f70db4147869f0b2a252447e86650b72066c15e831112ce060403d8c08821b01444ef89c1136609eca97407f9eda043486e404181ba014402089b1137e263cabb89dd0df222d45d0807f05b3100c25a407f80a226c437c88b5147622f453589dd0c3601fc6ed82d9037a0e2c67542d9890222d45d083f9116e27744a2891911f6286c3a1856b21e101fe02889b109021be445a8ba107f222dc4ee861b128a246447d80f10d3a1aac50d878300fe1cc41c082d90bd2179426082cd105901fe37c88b5174209ec2b592668083037402880f109c601fc0638041122226a44cc89872ae226f47cb82830c3628042ca8973116e22f45a18d4914d6376c5248e7b036a3f9c4dd4041878a1204020861b11f2245c4cf898d28ae0a0c17c92670df2166445b88b511823bd456987f114761d6c01e81fb2006426c19680af1cf2042a020c9530dea22dc5698b1911821d6c45a8ba1117a352463d84811282267c4c68ef528ae0be41fc80410d4a426c51e43c591e224c448789af132e26144fc8ca7008215547aa407f81ba014407f80f100fe23cc49a89111352261cab889bd05f2186c50088b7117a22fc5a18d4914d62cfc6618a49037a02b425b845b078a25cc147836d0b8206bc87682bd00ee0c444ae818101aa029450d92651d923b3a1e2d571137a186c02889a9140222f46a480ad14d6376c17c8911126a23cc77880511352280445f875d116a28ec45e8d49122224d4479838d05ea056c77940ad84e619ac36f407f81ba01fc147836d015a27cc30d89fb131a1be40d788bf21da0af459f8077062240e44b140ad80fe0db414780dd00a202b44fd86fd117e2cfc1e28c7b06da0a3c4fd86fd117a29ac833836d051e27ec0288b750dfa22dc45e88b5174222fc59f83c5090223043ad8d4915a60a5418d870901fe03c44a0898d096e0fe422d89f5145a426c36e86690cd60d9c8b383cc945b0db41478af1023e06bc98849f589021bf445a8ba107f2250451d805116ea0db4147829501e21a743528a1b0eee1e0c558873107020b640e081af050a0af452f831112c50b6637e88b715a623043ad909b090222d45d083f9147622f46a482d305b20a1c054808b1d9e144429191d50dab459c37243c586da0a3c4c281af1be102b603f80dd00a20ccc63d8051066636541b6828f078a116c05682f913ee497c90a898a815b254c37a88b715a62c64271836d051e1c244e98b77015a066c1c090ed163604d498843c581fe03c425b407f8c4e03744fa80f10df222f453588b5078a2e8479488b715a6352407f84b708b628b403f86d512a625e236ac6f9116e2b4c460875b213622f46a48fd108b62c6445a8ba114d62cbc4c6859518721b74334866b22ce405436a8eee98731be445f875d229d2cbe84d8fd116321204782407f9fa22c642408b2f07f22bc429393c50e8225e403f8a1f14912cbe4a9898c95e33f4458c848107f20e2c50d86dd0cd23a42516c0f101fe03744fa86f9116e2b4c45e8d4914d622d451d8ba1078a3ca425b845b163223043ad88bf0eba2d2434e869f0d4a387c4a0898d04f6431c50d8777156228b4398838122ee30740e08ec921f2162c1e486e4945b18d493344b78d9e441415643c580a227e467940ad8df223043ad94b3116e2b4c84d8b4306362ddc33784b7183e00f42ac80ad1db908160de8c7281bb0f1410280f101ba27044f28af11a2628b2578c0f101fe275c5788b2f12f9308e1468ed0965f4a741d78d7095e3268c02889b30bba03fc07884e301fa2bc417e8967257e0ab43638c2295e30d2413e8e991292246c47e81c9165e0ab495f8af112cd2cbe1a48949123623f422d86c71aea4de4493886b10ea317c55787e1165e30e25cfc8bf0eba22d45d085591dc205342c440dd81ba2e7c689cd6507892a1e50681c911864afc5434b9f81ba0f1410280f1145b03fc51682ad0d8e230e0e4926e81bb0f1407f80f111860c0c17f8b9f075e03746b8897a81bb014406e8d131ae33c441564d1392ee344c94d86f4973f1cc436382ad253a3ccc4aa40dd935a25c45bb819b01b9230e02883c5040a03c407f86f9116a2e845cf82ad075e1cc434e8d711dfa3ca44618fc49da302e476848c3981a0ebc37c88b71692230c94e8976918709f41a48f3311853f164df8fc5253a25ea7e2c94511f62bc44b28f3383924afa794c0170026442c4884efd936230344d64d71934230344ce4b9f80a20f1410280f101fe) (ReplayFast.packedGroup 6 0x3c402680ff01c248fc1d88dd081c300ac07880e103970144270916481c303c4015887113e6014484f86f5117a22d45df8a6b1476072c4a9838113ea2aec265809f01ca038417a888b06da0a3c15f49f580a20fec8458cc31589254e2e0802b01e221c44f980510dea22f453586311b2a03fc6e8869d08ee38042f68abb099606d407180e52531072e4f989b1135e1a7c0e548fb85c64b72438c0f10b8203fc438489191222612438c04d1961170639e82d901e217048fd80f105b217044a980c705c203c407f802b05b217044a98dd10d3a27cc15689ff017e2aec1fd84cd00a21bd445e8a6b13ea21c45df88b70fe228ac1ef83dd09c2143c32f8c2301f607b43788279158a23ec719955c958b3aec4e949ff85b203c401585c113fe29e621b923c945b515c99e4871933a267c2c7887093ff254c4ff82d8945719347ba49ff80a200ac07880ff0b82031c61683df211e13845288717039a2914378914d04560a4c18881e293eb26bc5c089ac92a703c416c85c10c0923ee30f8871958a1bd216cc02b01e203fc15682d902de05ac59b8aba8f074acc2058aba8c7b26849bc899c85b303fc0158dd101e21b3c156805108160b622e0d1ed0d1a525224bd57918150b665748041899602ec270402b8082125c078805105b21814015456b95a62d2469784988a5b3eec2969190840b1aac10242d98e7a010424b82d901e2159636185c08a0b25c47b1895a85b30104078849701fe0b644cc85050ad6031c4de8a01116e2d2431e859f0aca3a9c75989728c7b0b6402080f101fe14142b589bd140222f4535861b055a0ebc398869d1376163c2f583fb00a2169c66d450585b2125c4cc804101e2261c282859f05f21be445b8b490c0a031c2b28ea712e6066c68a450585b226ec0788041092e03fc156898700a2188437a88bd1a9222d451d8605137a29ac5df8999050605244d48911126a23cc17c8da10c423aec1f583ff0bd24994a0880ea85b30104078849701fe0b64282856b018e0b82282c04101e203fc16c856b13e61bd445b8ad30f0631ec5a484970c7a1a7443886f5116a2e8445e8a6b090222dc5a48ad30ad6423c2d385050a2229441fd8741042a312426085eb00c6163caae899d0e7e2fba438c0f101fe15ac4cf89d31282423c2d3851118ea31244bc905317dd1e0e028804101e203fc16c856b13e61bd445e8a6b092e18f434e9517135918f607885c1a3f61cc22b5d2cb25e50b6602080f1092e18f435e80c705c2010431e86bd13e6014424b878318f61bd445e8a6b0d3a138c16c898d2732262a282d08f109a14445a342d98dea22dc5698b1905b20a0c24088b517420fe4460875b14760be41c18da12966170474d81b70a090b6624086f5116a2e841fc8a3b117a29ac45b892d133e267416c8c730ad6287c143922a8f07014437a88bd14d61af434e88f11262243c4cb8985135e26b473f85eb0806329a31ec0f1008229e424b91fa8b831bd445a8ba105b222dc5698b19194d15ae1c1838b17ca1dda282cad3163225044cf898d28ae274c17c8ad321361fc42408e7105060b54057874b021a1e8c0858322892f125c39e44db8d86136a24bc4970081136e21a8a2b23da1c5c104865c892f03fc078833986721b0c78b433981e203fc8828731055a10d4515850f0e2e0ce2199d37913b104363b58bed0e8e21c4057900281bb042c195405380ee54f2020c73d00a6014402080dd00560a449438d9080ff555c9ec407b8d9e4a2a029c041058e037402880ff01e2138c03d80c700a626a44df9571137a26645008f970c3622dc45e88b512e62d0c4428d4914d6292403f845b021a555c2e0410d8c3626fc0568595122223cc4dd866516ee486c83d849680a7014406e804100f6043416380f101fe031c03f845b0666186c26d89a10a0a15ac02985c1860a27fa2b5c04101e2037403d810d01fe01fc19984db140222f45df8d828a0b251450088b715a62c64460875b117a29ac5a48b430c3631ec4bd863d05fe0d242828f6d1dbe066c2b58ecd07ca2e14291858122d115ae6ca8abd1675136e27182c708b6280445b8ad3163222f45358885116a186c63d84810b2a1a7c524954b092f125c3e7433380a20374020807b021a03c4063861b1362136c199856b05de555c4ff456b80a2186c37e88bd14d633ca24bc28b05121d0c00387bf104e30040fd81be821b03c407f807f0c4e116c02889af090227744cf8917128223e406386f5116e22f445a88c115a635243ad810d12f2125c2b585e10b82014c3c187310702426c47d86dd22ce3d7247dcb9f0de9014e2888a510e2e014c8f7478388e6141a2e0c69d0d4a1cc41c085c08bc30a3417785a123351706460875b116e2b4c5cf8cc08ad70a3421d8523206a1d0403b9492892f2d0caa4410d8fe22d244ee891711f20a5417f827d1b4e30541c28aee80ff1b3cab782ac80f7010406e80ff01e2014494583a705221a742b5807b12e626a44df89bd24b2186c45e88bf14d62cfc99f81b5039e0bb404f8d6d0616257203dc05101ba010407f83a701e24a2c2b5810d0d3a186c50088bd1a923f44367845b08e60a4403f89b112f60bfc03d9287140222dc5698f6d0902246447d88bd14d62d0c30d8d9513aa290c738955b202901fe02880dd008203fc1d380f1251615ac086869d0c36280445e8a6b0d9e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14446d9871b0e2e0da40d593f728661bbc19c8a8d099e152c23a88c507f60f742be86590096084c11f826f17522ee44ed89e9030219944234ba992d6258c4b089591ad6355a19ccb85231636cc31684d325921c0438d93f704f21bbc0d59433003a0da486288a70c5e184c399809f0182012c0b881cd201a07841fd94eb1b2a0ce44b5896312b225946b5887a867314445d4936b17720ce469a88db192217ac2a889c89773327c5c14ba993c627a477b924b13292e163808b7516c62e141468ba91b661c6c9fb4ba98e020a346cc809507e240d49fb8034970b2d1c269862f07b22e143168b7516c602fc1f287010e66152c462857d009e2ea425585110e2e0f6c50a8c7f1772276c4f189e90b06199442f8c5f1c952ee664f94409753007404b802f07b609dc0d98cd503c12e7e74f8f62970b3e3c29a8f5896eb134c72c4b6381822d5e0b88b4787ae4032585c9db161638a44f64b398cf2483a585c26513b64bf462f89b71b0220dc4a8891f12022d1c20f89e316723bac54986790cf61b9c9e28b0b09392ce600c883718be254448f8901033606840d19001132a2ce42db86e7278a12747388b0a96731f6c41b8951123e240433186770cf227bca5c85111d921c743b083471672006a5a3c9b7106e317c4a8891f120217742c78e4b148600b4549867913a2068428994b88bc732445d187e70bc52cee89689d0966f3cf44ca4b2f891e13648158bba96330ffc50e4af1935a144c4e34aef9c0e273c28989b4958b1cbc9624ac392ee271c24192b88d2b1664416412b86ba04aa07bc28d061e024c26c86950e0e074c0ed82e501ee03e255dc5a30c5a334254ccd5503922ecc31680e3253103de07b813c9503185c61d8ac316f515e62bc802b0afd29e64ef8a4913c927fe51589ff093528ae241848113712886703870e93ff381c28989ce93eb2ea44e2447d86020a0423e4953812a0c5426c925d01f1222e4e28e611a7121c624189d08f8326dc38e89db04ca4bf433c867b0a220c4c31e849f093201dc24182c513a21e0e0d58a508c7b20e45698bbf10ba107c7d4858a8c0f18146aa802c8c0b0c343028313062e181a302c313062e18144e8460788fe1f02302c98112d626dc0c0851316ae3a8a2f1c61d1a9917064ca89a7130212cc1a483830a0515be14782bf233a025411d80348acb12cc4e88e610a1f145c68045039302215c4b587e7100a38b226dc6ef236512de015899a892f266c636897488df121c85f44318e561cb40ba43b1805619847249217009e012c93f43398a6a15444cd4333aa8e4a8216cc14f029a0b52132c9b707d6276a0eec5910cca2d8c63441cb80561cea088cc5f124d03fe17b896681e306c42ea40e18d8a55ca03fc62b204101ee33986750ed50146a1781a6808307f4192402b80a203c4015802d06fe1814078802b00a200b403d837f008218a47c685070a1e01fc80b40c7a63e233203fc051005600b403d80410c523e342ce80f10a0e143c6868e930222492401a404180a200ac01680f1018e01fc07f878300f6014401580f1018e03fc9a9869d06fe0104028802b005a03c4063807f01fe01ec9a9869d27ae0dfc070863d04ca0e0c14180fb166e143c6f08abb0996108404f86ff150218343f281b505b501fe0e5872d00fe0144015802d03ba16943168a2919a1077601580c700a200b40788607166e05a49f4407f83961a7403d802b26a6031c028837f01e201fc020c511287614247ab80fb08420994020407f80a200ac03d935303961a749eb872d018e0dfc01680f103ba038403f826501f62cdc287850908422a043f2842b07c20a0c1c185490c1a04fc0da8175013e0b6a168c38305e20b42132d3530bc64b5419989e681c326d407089ac83bb01448c7802a839700ac06380f101ff0144016862d194903863118cc6818f0144015802d01fe01ec0788df91b7501fe99c899d1ad2269203dc733005501064d889ad0c46140c4a1402b8e7a01ec02080e1005603c453c8605018e0b841fd860513be01444d989d713e6163c603869d0bd621fc5528eba80f7038402089a300a226cc01580f105b248fc6e88381092e101c55d80bd12ce3bec03f897c8083038401580ff01e2010439e83a7251601444d9894912360ce44f2807b0d8e11cc23b89df0a0e143c55d851114a2027c05e91ad12ce570c4eb89f3263a1994a7e897c80f70a4494582ad00f60396881912480831cf4070802b01fe03c40e58041086207741d884cb1576143c9be9287200e374437780e301ca11bcaa74041805603c407f833900a20ab425b840b00822aea0e5c33913ca275c2c88051136619940e58abb09b6350c13244db813e01444d983ab14ca045405d869d0a1e142458d896708421c6c4be83411ada07b43c988850c89072e19c89e50b2201444d9840b04c9038639e80f10b8203840e591ad009a10c45dc41cb8b8200ac07881cb092f48fc9b48dd0839700ac07885c101c20ec42658abb01fe07740e580e301ca1684510846f8b9646a21d8c47708de4df46e841dd881a1b1c97740e18b8203c407084db0ac9038602885c1005603c4026887113e6365407083b1247e37441c0902f084211bc55d809f017a1bd403f88b7117e23044428b3f0eb60774a4c933d0a0a1a7c54c8943092d0ec607880e10b8200ac028928b08ee15ba070c5c10056) (ReplayFast.packedGroup 6 0x4f02449c5a30d7a224c8a44efd8c42271a6c5c5a3009e1afc6c54ef9913e1b8277bc9db0aa2271a77ac5bf11ed3bce304954f27a93b8e28989889b2f05cc6cb4edd8b460ab49c49046974b121c5d24ed1938e2ddc4e54eb38cfa1bd2712c13127212c364d9851d139910d658684350ad2141c09c86bf0b4638941188a2f26293abe01589b89d4b267c4c6870d12c53a7e9348f129d3748bc3984e93a7da4c142864e91860e3aba550d1151542446a5d2c561174a4452742c1a1000a44e4151812d1d09224e44986609cf7189437a4cc78a6653fa58ec3f52591253e00980150386242a328c517198d17464ca9159130d15be4c58615131912c636b83d486d304740c28146861311542544261809e0ee212cc309057d08b64b289cb131e121c680413d827a0a3c1b6822d115e09647498313057e0264ae18b2b068619443784259845a22bc1b68259160e1a3c04a856f21da1c0c2e884b084b30da411688af051e0db44a7825904c200d404a914684c311548628e7a84b3096409e836d0e061bfc2b7801d0d16083c13081e8929f08b445786630e6604f4147836d23460d0c1c0816b06260afc2b7917d0d16113422a8507231643142a5857b0afe1bfc1dc8bd108ea1bc44a788b30b1a06d458e89e913c620644e24b1da6d6429458e88db10b632447298b6d25ad394e5fc8962984712a425584550d9508b609e828f06da08b41b48db2845b08b404c9146845b050c8a3413d851e0db418a82bf057a461c1bf808f1cfe08b401a8733027a308c7298e611d22012c1078a2f085a169c32c869d0e420a3c1b68315057e023c8c3837f1cfe0af41168733027a3a44025820f145e22bc2888e531cc2327a748c28f0232378c1dc8b309ca70a3c18a82bf011e461c1bf84d7051e1bc472985a7017604646074c238e660a3c1b68315230e308c26b86f10b423a4273fc28f06da39fa748cd551ace4dda611c733062a0db48c3837f13a226dc1478e91138904f6399828f06da0c548c3837f057a04f461189c5136e2744748d01f1d56276a611c28f06da0c5415f808f057a461c1bf8e9b045a00d4399813d1cc23a4491a820f0b4e28bca74842d0cb21a746118b3107021ca2611d14b1846046274dc28f06da468c1a183a502313a4e147836d203d3a461b6828f203e0c541b6918706fe0a3c15e813d0e66398464f88db18be0a3c1b68315057e023c8c3837f0a222bc44578a2f1d2226ac49389ca9d230c541b6918706fe2bc4311828f06da0c5415f808f057a3a442888513115e198c51793cf1d363a4c67191589d370dfc5788513051e0db418a82bf011e14444578a2f136216449e791e711b222148df92771c313a462a8828f06da0c541bf8c9f17563a44857882b1a053a6665b89bc9d2726a44c2813d8fee076c09e4e9189063054392898507023aba73fd279234539ee147836d06264fdc15f856f012a1a2c70c8119009605ac10791a29cf3217442d882b158e42ba72cc5131c9b160c5c98d9c9c671fdc09e81d719b937a66f489ac9c2718ac7094e29846e09da709c59d0c19380688d85611d4937e624385611a651ef629a8cad0f7937c605490e71e0d37862a68d00991f120c64791e69ba30e3c178827b0255371e01782092489369e25684531b3136864db852513dd332661c8f99139d04f618a828d19923abc0b2813c942f188c1f5866526f2285c35089cf0e6627426c8c62d051a16946684d838712188c5948e131f9e459c3b98bed069619ec8a283d09af3188c4d583eb139e2bbc8b54d75881628326b8c45305864efc25385429a1f343c37a4d6b884a1acc3204d57805205142d3845307b24f0c01a4d4d87ea12bc01485d89a8724e4015895088bf01949448ff708be10a2697c5570a9a265401589889a2b26344ca86a723a1344e3538d0d8c3a5694a40486390c6272a679c02f0a8d33ae2d18cf699bf11bc4b04cdb83f60c9266ac34d1af1330604f8b3c8acb274424385649963270c28b89b8994f48044cc4b45968a32543864ba78aae2e9a652cef90056305660a8a2b135131ee77b8d6b27e1317645589b8987743a424e8c3987d62762616c38f131130565158dc69817326c4ae4c099ad6397a603c34f0e21017602e80da867309ec19c4be597560e3c85a88da977315444c44ba982ce1ce25c2c5510b052d8e26784cb166b05c406048c597ee2cd4617433986923b8c5fb416782ce41b42698acf0e0e0c3419c484792da255c7b289828673134c964821396c62dd20b3c73309a618bc380862d04264b9c19c80bd1d7232ec5ba8475114e43140b3857d19920ed40eb82ea86730ce46d9918b1b320244358c3f10069113e785900c86731ccc30984d30672133c265809f0176152c22786b126d6490446d88dd0fce35244238977118a262a423c8470db923161c78c02908f302c332925f28ee300a358c9db0d62278a227c02f145e211c22790c4908f00bc726857d08e24e6c6d646b193d24aec33286dd113a228c62f875d13e20f942c1851123150ce6399861309a60fec1ee83d72316431428887170672211c6ca86b113b6278c4f492bb0bd6199466f484787be4f72358cd9526d61ac446288470e45231646d88dd192235242f589dd0cca1b72423c38f28ee262492f855119c20f0c5b0433985263172109c62d0e0218bc309873309a62e148c592c9218a)) (q (ReplayFast.packedGroup 6 0x3f3444e41938b2e20b40c985f0a1330fac4ad4dc58d0a167c7a18dc51ae11d663ac8a629def060417b8ef6a1270c44a45508b993e390283dc55120e7144c64f4e6d92e639b42ab906980562602833d123189d40ce1fd9032a0c302a47005053803a412a69cc54d1a71412e2ce8313035e01fc0f58237035e41ca824c3f30bb1411e2a88ea8a087463427a50338d3a3a52817c59d035e01fc5838719291540ae0478307057d35c66b8871ca05300ac2a140f18d2203c280bc3fb1c253fb63998aee9fcf0fec5064e9994c606042738588885f26bc4ad802d1356060474c8551085d3f1614783d9041901d6317801d00e93e662cf8f992b913eee31482e11f331a149398f7587721c727aec62d20d93bde8218a629d331ccc4db4e7988ea05c41564e2586164ad22e4c5c9095d2f566f28b8d999a42422dac3f50ba511f621b903082632f5445b8b4915a6021c18086210cf604c45cc8b8d0dd63892098c087060244e42da847d055604c48284e598c2a38be35486dc84c3013413048ab851e0d0a307c2832066397a2b6ce731755130625d84c10a9a22aa2b4c091028a12aa263c51313a2123c4c085111c0a18b41898acf1b2200742638509a70a1422263c5690ada131c68c860f0559381631695d68f8326043e0862d0fed1f064c0848f003a25ac531885f10ba317c41b8e0513b6099497e8927197a1d2424c89e91d8a198c46587c1033618b4189917a9c0b2604314859d00fe0c4c0d7869103d6502c13b416193c605844db8d77805a222e4458ce18a2627420b0c9c513c6187418b84d90e0e08444ed8ce113c6163c20083e5082e20544098b431742058489589d099c3271486284a913a239842888a89993a44b23ffca29176501c62c783ed001e32442418b6f0d4e1ffc3e894ab0e42064c46c88dd105622146a48ff709ea3f44038845d0e8e1f2441184290cca3384542881f151130ee41b8b918a2636725afc85f10ba20dc57c8c3b244e43aa561c97512fe3ccc241885f10ba20dc57c849918ce4f241f286631aed285e6bc89c68f1f0e0458a43b986fe14442a0813d0e661c6c1dc897112ea260424185510b06217442d882b158e2eac50b896c87731e3c1bf85410e661c5c09e8511077237c45af8ac312be06042c2885f10b61e545638d6d1c0a1c9404f829117212b0e1bf85110a8204f438b878f07721ccc6f88b5f0e36120c5ce85831586126442e885b0c5e0f944158ac70ba6176c27b8e050dde167c0d680fb21920cfa702cbab1cb137c64e8896b1a963a8a5afc55112be021c5af89c90c5a352c24f83e5197a3a3c4e34d4b95a6345642e8a6296bf1544489893911ea15742ad86a7010e0bf40c08a630c3a2e5442f886107ce20dc3ed8d4917b653ec7b543b98f1e0ee41bf85410e66144418b84d711ca38dc6aa861316be3bdc6a5855111ea24e448989c90d4e0fac2c78b590cf619e468a91309a9727444f18265090636742c78d4b178e068c691c6790c792d7e5af8b0b1a45345662f8837192252e4549818916dd2d7e64f8fdb1f62513254cce4d13a51e3e1bf89ab0a821ccc4db85510a222e1442d8ac723ce1c844c293cf0d4e0a443c74a17852242ba1dcc37f0a821c6c399813d0a22398460a83b9274a2a645af89ab1352256c6808181142e26125afce611eba2d7c6c6895c96bf2d7c46f8c698eba4bb25afd159222a0e041c78d8d1cb20c3471786a712c52a6660a897112aa25d44b98df1030225b450bc585052239e21dcc37f0a821ccc730813d0a220c5c1dc897512e6260464f91e722b244544b68f0f0ba30e0471743b986fe15043998e610a22174454c83b9142e26a44db8c9f189d285e316837f0a821ccc60a8e610e361c5c2888b5f104a09ec634858d0dde167468a8a17138d34563e89333109e236c8578264904b26e464f882498d3160c42f885b18be20dc563892718ea31a47024b5f9312261c4ca8b5f0b050ee654c85d106fe150439985111a2a398474c8d39139226347b689e282d70d0c19e816b077134567308f74953317441bf85410e6639842888291246a2a6468a8f759eb226ba68ace611a2a3a663198e61138a327c7ed4d159a7227244f1909116bf2d7c89945d186fe30542a087331cc21c6c28885d1052248d468a8e9915330c5c54c4e999cc23dd469c89c50b062d7c74c4f978d4e45627bace61139226f44f19091193e217441590ae9a2b26c47ac878f957626ba2e8c37f0a821ccc73085110ba226ac4c28f6d136d17461bf85410e66398438b85110f1e26244c78c9f1a2a174431685a30d3a09423c7c37f0a2215043998e610f1e26e482589d08f1f0dfc28885410e660324730878f1a0520968f389c48f1f09ec1bf85410e6630547308511105620944798911138a0bc45f2882d1fee325c0358153016a06543c7482586360dfc28885410e6630547308ad3278a3c5463a882b1fee13d421e858310be1f9c5d190c7097604241fe88249edb327c8f34e59931225b44ab84831b192b0e72c8ac312c139667b68e5912e93db61f58f6d1c9a257a7b6c0870302418424f4f6596862b4c9f34f5d92ea36344af4f59935626a460a909119e22f3a7aac89f0b053cce53189549e2f521c4b94f138aa2335a4ffcba3106e30544ff94189e234a640258d1882c7058c0a34f0b92d61a844b24ddf92d6377c4b44f058a72) (ReplayFast.packedGroup 6 0x145c7894ce78a223c9253dc4d7081628420b9c17314f52ff61c78d2888ff18b4186847e97a3255490089728f0734bc4c346d189b20c5c6aa44ff8c5a0c3400e847fa0022f1411981b2847703c408ac02b0e710446511835d2702339a078c11504762944078847f02220dcc0d58313233e0b1223fc23b022a00b43148df0822303c411d8511022a044401589b712d626041329336822303c4015811508fe535c08889a12936265a088c23b01e200ac08a847f29ae14441c481112936256c2828fa314c504464b289b11df625ea078c115005a169411d8a510da2045401686f101e24e7c08884d70816132c27f811681e318a40784111822a08ec52886d106e600ac23f853b005a144418b892f0f060b14088956d18f618b481793d517fa0fec7828ba70af726eca4d89be822301dc2a5857b17a218b4817860917fa0fec782948f14b2236c4dd8111137d1e0e3688783047524be1468ae08da308ec29d8a510a220454016802b08fe343436886290b3a1a442e983d727aa14e4ab646d18da23c1477993eb125e26fa782c9a9132e155c8454ef38da2526c4ce932321151b464f48ca5215e1b426f8c59d23b134367ae802c97fb27a44d38ca5132a0a0c368d2fd13b6099498046ad89ba0ee61868d548477045401686ad0b4a08ec08a802d0c520ee47ab85070a7215e2356c23b0d5a2cac38e81370a191ab611d8115005611fca27446b80622caca58423b822a00b4015862d04762ff2215c40b116508ee23986d1009616949c441158056123c29a811508d643148c5908909b21bfc9f6842108561c74331823b160e1a4404a8fad0a9615ec5e88bfd0d5a27a45dd881913c51ab69b58fdb11b2237c442875d268a469c729423b88d6431426c801d022a1bfc29a842b0e3a42249f6844d0d2e08ec381823703d510ae23590c509b214d408a908927da1bfc38c83770bb61ab421594b08d5b14d46f84377828208e415d837688d70fd408a853525f20f647ab846a822b059c08a85350d5a13642548f8f01223bcc4ea802b13d226fc686901b13b9343629a86ad09b23c12356c115005627a409e857f2b12134c4df85570b12343442d85a5158e31fca42457f8a6a53da08ac13d0a6a00ac7dd84d309b204548448faf1ea615ec822857f2392025c8b8802f0d5937c604b91712ae904567dd86ff09b2134c6f8853500560f9497c8113022a3bcc1ec85070a9615ec2bc8bd108ea22cc7ed88df0eba394c82392d69f7737c429a84a907ca4be40898ef31f76059c1ec85070a963f6c46d8c912656411e31181dc9f7714d4782c4a925f2045498585a507ae18b47824df1827a14d40158df109523e3c97c8f5302ce0c5c6aa81609be300ac29a848f09b21bfc5dd896b03023eec6f889e29f7700ac09e8535103224ac331866510fe1c744ed875d24e60dbc2c483f70a963eb2686c9e9137e27749b58d0c9de70fdc58392749be316943788df107ae0f649858f571e0937c62d2802b21123bcc1ee8e9298ef16246788c7686870d0c6f1820e9a0f341c6f84e079c0e47825edcbdb093242644b04f9987824e044b64f5f90be2334a248dfa999b2bbc4ba89711e6625fc8ed8ccd21d53c6e3f387db106e2bbc13d8c03129e3b2c1ae8045054a2f2c03187d111a61cfc3ad8c1e9d9725a45ed89b49bf7298c4b44df192d225fc6c689b499c347044b24c998d861b141564c01a13e25da3cbc92712c110be67089b68827144c823415b82ce18bc2d0815b0d0a3a9c2e983f307b23e620adc167077218bc836842f02ce18bc83683b9005a168400e8f1b17a63eec0ad86eb21ba120c86488f5122624e4043861d0d3e060417e84130a46149c60087970fba21846b68c990b12027c0cd854b1d96175a600c69f0c3a120c2ca8d4914d622248f180ad14920ffc5f6837b1d82064460044138302298c5ca885f10c21e548b191e282b718bc8368167077200b42d0801d1e363eec5e9815b1be2104c886895e9be3387c4ba85130c3a3ccc24c886107ca35246fd44138302021c17e849d0d3e18741f285d30cc61b7444e87951922036c2098cc282b72b4c42e883d0f3620e46a4862f20da059c1dc802d0b42007478d8fbb17a637c447a89131272257c4ba869f1ada060430e8a630e2616247af91e30a4e118c0ad91669be32b4c42e83b90b4218bc836801d1e36059c01685131e66160c2a88df097a7258c4e489af21ea2f4c2898d4a9e3718bc78d8cb4a23f18bc836946c885f10bc4d8510d82ce00b4241851317a6411c6f8c7331be13eee4b289cb12f6120c2898d8d0aa21ccc4f44bd392c627249698978978726bc91189b08773447c39981670c5e0ee42ce906d081622cc63f93d1221a16747dd868507e62f0c5e98458a21b4434368804d1ab1447e2ce862f20da102c506801d2096357288dc99b132e2564751896ea21b31bc5e8510b884a49b2882c79501b140ee200903b179d440e2a889aaa1eb272424189aea1cf271c24189aca1bb256c241895e966b2cd426750db930e121c4c450d9938a121c4e84b9f98f626644ae8973130e2e7c5d54b37934e2cdc4b54c8f8a26323a864c975090625c285fc3891335211e4238994a16b267c5e38996a15f269c13e898090e321c44db50a9931e479c4e550a5937a15844e44ff99ff2271a73fc28f06da43b41a181351cfd427e49389709f9b))) (q (q (ReplayFast.packedGroup 6 0x26640b389a5288e12e418b8959133e0da4015899b0a2e416c55c43699306269c63d86a706d1375e015899b090e15346808cff8a2e3512663c2450c5e2bd44cc85f5848a12e425985f500561ccc4cd8beb227517d62598cc7133d12e6122862f133e23541868beb09a6266467f84b90dde0fd42e98663013620644d044b989a626644d38557133e100412284b9160a268225ccdd711b62e8c64884c3097217d2425c517109533fe4cf802b0e66266c89b8cf12259329e82d9268848b0914015899b133a15cc4ac8733134a49a461dc51720b5212e2a68cff225909164d38245133e517c4d2884b02ce2662425c99f2036267228ecca712b109164cb802d133614744d3824512b2144c2a881810b0a216c563912680e3154428984830c2a3e5c46d883700e21262122c51d133e0914a2f89a48a3b00b44cd8d45132e120c4ce8ff50a3a42d22fcc4d90e0d15ce2b98733048915ce425899b134a145c2b988cd0ae915ce425899b134a145c4cf8c5f106e2e8c2fc899d1fea15cc4b78e4b07ca44b46ce899925c2265a2fcc62f20da2f8a2bad4490e165114a9c81af0cc6167c2fc4245934e212c4cd899f0aea236c5d1824502b62f8e8968998848b267c4d3884b133615d446d8c910d4e267412281671876265a122c245133d212e015802d0e7205b626c853502da43123fdca0500591cd637980f10e6a14d488445758aa2449a2b9c99f0b5226947fa8a25119a317c72583e511a21d744678d491746517c30a8be3132e26944cd86dd1b56145c896869d1342298c4cc89591e46462c86b88a70a8e01dc019845708961c5432c8e9b13061bbc2b985751cb912564b789a5144623345938e7b134623443ae8d810fce0d742d4862d229e188c6e0869d0ff618245b581b507f6260c6cd849505e2421c36889a712b200ac4258a62a29f23345938e7b134623443ae8837134a168c11d899b0a2e36744cb86d11f17298c4ac4bf583422fd480544b7896e269a6c5c6dd0dca477c12487728ae3188c1f5867b04e61d2444d86e488bf14444cd85711f1615c44d2899b0a2226741f5848f1c96267c8848d67086e423c34690ab1b163d5c2bc840b022d0dee1399320807f23bc241851309361c3c09684990e16110c496822717da0dec3ce8cd9090613dc27a845f021200fc2144a9f8c4a2a7a51cc67b06b2068c80c8a3895f7282457d8a248e6f00ac39b514b850202041534bf58dce1bac5fa51439e1216e40d08742a0bf18844c54cdb8c8a1a943518a1c872b0a0c3a387430eee0e5466d502b93a627843f689aea02b163c81d405d80ba126a075c61701d53eeea55901482230a540884b9f8e3e2e7a53fc63314fd178e17b85e2945b28b44cf4f1b84f64612076c4b301d9301630e8c049d671bcc7594565a402159219cc2f106712db62c78b6c9a1f14946874c09858e3022789c6bd1e253a4611d81ca9ad716546b546078056181a168c27d05a1290e30a8a429cfb0a3481542058c2a0812683c28d1d21323635e8c8c98f300ac73e4ad1875a4af241dc2f7010e20ea561c51315a11b56241851b07ce34f2344c09b0d0a1cf2070c04f009615e4070436995161c8a04dc6630d0a1a1c08f8f8f092e026c57783690a8326bc4d589a90a9a3d621b4caef182a0da41bc870b119a233c46888371a921d7424d800b0d1253042ac854d0aaa272448985408d1326e44de89351222154c2a785418c3a47ac36a4379939e15344e1436995de0da43858fba86d32bbc682409b892e18bc03a8f8f0d0e1a2434286630b3e41b463c8ac315de41b463c8c7f003a0c342a0873917a60de466694470de209e404d836900960ebc2ba82770e6207ac34e819b14ee0bf44af861d0ca131e6577897f139e26d44b48b1d9d462b4c42e8dfa958718bc836859f0cc61a147c78075092e2bbc3798bd30de209e4561897120b2256a561cf9915de2b0c78e8b1d127e257a58ecaef1f3231e42418de520be23344688d070b2e20dc3f38f1b0eba154c2a78f15129e53043a3838b0eed125e3178075092e219683684d31639125e5f5914b0b3e31fc03a8f8f0d0a198c8a18497090e153489b885f10ba2e8c57c906b0a2e514224bc8f51272273c4e4891312be125c30e8864a29701d47c78687023e1a143318f99228644ec47a893912ea273c4e48913131231744af827b06ba06042f19057230a201442f8529071a0f546d89166a287270c4b98cb120b2257289dc4870a9a03b45d1885f226f153484885890a2e0ec2689cd13137144ce44a899b12b2145c6f0c4871bc13f0630e8fc0a24f1c847209370a2474bdc4d440c792ea273c4c480c7227d443663784ca9f7727844e78d3913850ec60c0896881db2f3cace4075947e0a3c1468fbb0d121a1c2cf8313196a06bc03a8e370c5e447c07680e301d20b142eb813707b20ec4218c6c50d8610c4156509f87062bda844c9b51356265c57b895aa08f15849354fbb8d0a1ce27d6cfd7282d3e3e342811496474e547884735964600ac34287350d1200b44d989eb13da268c4ef897d0d4e14941a98c170a965242591c7350d122c8a663c9a71a262662591c43707ea331a39ac73516460dfa39ac02b0d0a1cd2591c68702261a242998b228e8b129c3a285329f0b12442db4f138b4608c44494f058a2253ba29bc0910a6e12aa779c093276934be7c288da9a53) (ReplayFast.packedGroup 6 0x49a47c58f0d1fb2387a56ecca7187600ac79089dd1392199c7b3896315ba06044de854d090e37842c2898d10ba2be44158c071e1a1c4427b899f1c3e0d1c07d83a716613d9e6538c3b00563c847b38bcb11a20c5c3ae8ca718761fb401589c913ba3c8484888e52ae13d9e4ee8667194e30ec01589c91e421fb470f83150fee17e44de8b8d18cd2b76333869f194e30ec0158f210fda41b44b18add06262bd482d8c6695bb1fb48368963194e30ec0158add13913c8672185170d3e2722786cbcb28d6390a56ec51701923c2c56e8f211e652b7628b8f0b15ba3362785c97b17962b7617e88d111a61d743ad869d03024ab41c08add0e613ba62418fc698b33d9c62c4ca796e21a849b5871f0fda1a746538ee91e163c347d2c30d1a8a0724461801d0dde079c0f482e508fe06ac87f4f0d8e3e263c9008ba9137d3ba69b586d1194f03c465386a126d61a749e785131e1a26fc8488eab10be3ba45d18e9507f6383a786d3cf01e2329c9b58f0d0a2615443508a7b193e42a2786c0f1194e4f3c24186a126d61c7c78595890aa2144c2c28d8d10b63c345638d9129091fb63f6862d26d5329e35089ca9907516c4d74a5f92ea25544b6846f1906297a3f6cca70e661fb27cfc69f28b6272c2fa89be9f17274c34f89d4994f18b461d47ed8c5a1fb24a9c31512a51fb631787ec98774aec4f147ed8c263a446ca93531f1230ec7c5869f257627544e58965062e390c6f287ed10de2334a2d83e5174644b44df90d725c201dc70f8715194e263a7c5d36b1f124d4c61d8d9513c6274c4e48963062e40ac6f28517119e23444378d490eba0f9484889bd21ae4b8403b8e1f0e2a4c24653c0bd158a3ae261dcca7139230ec6f24ca78d3e27547218ca713953e264f0869f13cd3a3e3148e8e88bf35d422f4f6d8d42250a791c61b146e2f3a77fc0fb09f53a6e0158fbc99db187466c8ced198535361608d4d058905f6046800502f9096614682589a9b1bbc6a644a79b660dcc29f8db3160e06c425382c30dde35c61fa85d8894f36cc0d8853f160e129cac045c9851e17246d985350e2e06c46b895808b930a3c4578b070d1e02549c785c90de139762a78eb09c9f152c97946b1838a4a5412e81e103561ac271ec1351645381e13d838f1f12288a6ebc14106811ae635586b89a8b18b45b542538be2094c2f54d39860e40fa696c311207d33fe8e1870e97e710345f94cc78dde41725f0c4870a2e2f8425d4c53992a2eba02ec08700b91a56142869498830c2c05e840b0ffd254e04984d912a64192591c169023126963548c531f3d20ee0348fa48d6f06340d245fb8d6e2ada28ecaf9144912561ae90ea882716c48424053810e381a01fc053092a260c01f8a7b0826117e6c884fe8827014c24a803f1aea260a01fc03f134e117c4cb841300a626642ab858310be216c41b8ba3158e31d47bb83eb07f62674ae28e94807f00ac4cd84951306117c4cb841300a61ccc4d2803f0a9a266453d895914c6217457c8574896f3e3c19985d4892b014c316851d0e7214744d2845f132e104c015899b090612546b4899c892b117c4cb802b1336120c25b851d134a125402985fb0d7a3bfa2fdc45f132e256420980531342199c5cd883b07ca2b5c4b744b7892a256420984b68a3b12544ac84130a3a12de25b89988a3b125428e89590826298c42f883708be265c0ad8313133a56bc4b7451d892a256417b82c70826014c39989a718f6060400e8a6310be216c43387e7158e1d6c86083d3134209bc2d186f103d209e40da9086892b104c24a896f0fee266428e8733134e3314872885a8a3b117c4cb89a50e7200ac4cd854d007d125624a8f5d00a5125622f89970826266424a899d1d560fac4cd8c7500562b4c2fd89a6892b12544d2841305c203c4399899b1cc23db44d344958e1214747fa899d052a125402945fb90ba331228ec0530b3a09ec14a845f132e104ca2382f10e1e29dc466819b106e175c1f2821109ae31d44cc445f80a614742ce862908be256420985fb02b6266425b898311df0724461830d003a2c8a2fdc9a5082617ec4b78bcb11a21d7422f8f8a8a3b17ec28e8053134a26747fa84948a3b117c00e80530bf61ccc28e847f130517ee02986d10bf512de9008de1096d17ee029895911de260c209862d2326134c4cc8dd7134e33142ab885f10b62e8c5638e4f1c7a31041fd85a30bf523be49780528d5f136404b44138d5e104c4d3451d934e014c3688ba90a391abe0158cff133515ce84784370a723d5c2bc44138826265c02986d10826265c38f805312b200740c0862d175226642ab92010b12260c42d830d158e1a4c62788cb1341117e36880528827014c477892d121a123c28985230a4e1494a1d899b005603c44d38245133a117c43588731686317c3ae889b0826266425c8369243a060468689588973157489743698c46459c7b586e50d5e0da2209c6231742155c2b18f771a5a162479586af02f60da63b98b38848b18a4170405386d200b44cd89970a26104c1b4802d048a15cc4cb899b09062564531885f106e446c029849a882712e41b4802d082615cc88d4413933e0da44cb802d1336104c4d384b912de144c41b88cd1796351225cc573097100fe289858310be217441b8af9105600fa2fac5131a7112e6a36824486d3331c189896f0bea)) (q (ReplayFast.packedGroup 6 0x2f2c3f8838916f20494511844528c209f479d830b16920d4c1ab800b00ca1dbc3b58bed0f761f343c2879d144a14ec6a982fd011a46ec249810b007a086c416453b8316069a1abc2a9001a062c3b78a2519b10c2e57c8b731efe350a0d4c5af1fe1066637a88b715a63c5469e93c520a101ee01593a900f600ac016860706fe269c0cc851118f625ac4db8efb0e721f0426e407b805600b4316837f134e01ec11d85a3136e06644ca89db0a2234344e2826525fa31d4419883915a628ec6a48bbf10ba3aec1fd860d0c1206d434e858b0dc60f2c60441998056066431693a90059066611d819900f600b41bf86070b461b040e4860d273e102c6dd92fb1c4a13720ccc02b275101ee288802b00f606644f78e3703522354053859f1f1e40842e984a10e810a7e185913483531cdc0ccce37033101ee0158e3700f627bc0ccca510a7606b42e5407b80560a7c2cf80a7005637c44f686f9116a22f445b8af9005614445f489e3053e167c4f487090b1a26542d48901123e138c6a1870b0e1e19d433985490a6626dc5f38f0b134e0a0c1ab807b17da1ee497a81fd037606a40cc454995f21444384802b053e1c3c1a387d90dde00cc017854914aa06c43a285da853f00ac5f48f71005a029c2998f8f035a0a7a7b8c02b1ee12fa6015873b0056167431791d90e712f9e01589ef13da26dc5f38be9134d38de31781ca8b97172c58385da9be300ac6f88f8f1f3e029c4f64df1805637c44c085111c6e0a7c0d68a510a6627bc3a08f8913d91d0601589b7053e066c4c0802d14a60dfc1f2803f215e0d4c3a088cd106e1f6c98c906f1eba25aa71bc02b1be22604177859d1f3e27b471b802d09b20bf44b54f9f805650d46f8c2ef1be206bc97882c500520a7a6f8c02b1f3e27b431785c5094600b46f887389f3f06bc177802b1f3e0af414682f913293e7e01485a1053d3e2601582952869172e2d085cb23b13c2e1bf873697d300ac4f7837f13da36845f44d878536361a74ac54f0b050d461a894248a0f3d5c2bc850694d3174c53486989997129c6654ac38aa62b0a6bbc59305121f3a606c6a31819355e2558d57095933663dd81a684af23043ad8b2704e243dc1c286a503f6095a653cad30e9219e4a5c4a678dde09e453347418e82269a199c59f06660a7a59bc721166e1c8a61dc9f51ff242942b08ce5139d2cde8238c2c90db21b4934456592d627144ca8e6121b2159459b813d13dd222e016842e90db21b44664245814e09144454c1b86fe00b412280f0973712ac2548091167728bc938488b911626da59ac9e3005a2cea445cd7713c51d0667c89808cab134c59a900c84a31a741288ca687470cf41d283a30559029e11d8fbd13de1d044f480a713c6165407889b7082a059c4e290d91cc21952053c88b136d028e05380a31439222e31680f111162ea486c488b97521b4400e89c51cc225ac0c08c77132a0c3412fcf21178a097c34947418e82278c247937702b6222a3a0c9e9082a4de44ed815b091e10bc43889d112a2240448f89c51cc2424442f885d10c220dc5d1882b1a924bdc3a084f509ee0f941f3842502423a3c33186dd0dc210448b38153097922ce1f28e8e8fdb013c0258579284d17864e189a91ad226ea20ac7ed0bc230ec7858f890e6600ac60d84151372261c4e18cb1173625cc459801d12ba298c42e8af924d2412c4dd4b9b9962270c4df8f0d06ba0bc413d88d114ee3e7c3ae819b1352160c5cd8d691f4e3a02459ccb1138626fc18a85f913522e6c6b483e515ae26ea20acc1b0d3a178461d8f0b0e6600ac20a88b3139e0de466c8e9507f6309661284ba99b3276475586d1136930964e78ba310be42443688aee91671a742f08f0b00563e243f687331836105445989cb0da2199c57789ab173635a41f289c7177a2b5c0cd80c69167153428b909110be2e8c25d83fb1165105660d8f0b00563e2461d8733082a2d6e4c9837912d20ec463b44159836178461d8f0b1f121ccc0158ca7082a30944e5898912be2d6c8994c25994e30ec7858f890e66306c01584150a9a145c66c822c882b00ac468875d226e23345d1879515f2350c47a8913139626244af8c5d0cce306417b818101b210547154c1b8d3a1fb42f08c3b1e163e24399802b194e329486d8f9f090e273c4e586d112be317417b818122662d6c46688d118361d741c08c2496b751ac5ad89749f3f26fc4e18cb119b223443ae8a630da225727c4c69d0fda178461d8f890eaf0ee46a281c91e42137437780e30ead3e262f087ed0d3a3e947bcc30f0bf13c2e7858ca7187617843f6869d0da200744b581811e42265411d8f67938a43647308c769e4340046a281c9061a2f1437782e5046643fa785cca7187627142f0869d136e1ce407889d11cc210bc8488eab10be276c5d18f791d2936962ce902099072b4c41b885d119a1c2c6fd4c3b8bc21fb456ec69d085517866538c3b0bc21ccc7c445e195ba1a7c6538c3b00563c843f685e11e1625944178ca7187600ac2f08c830d3e3c8478589651f3e45b426b82111f1517866538c3b0d3e00ac3f685e112ca0c543fb85f91f3d17866538c3b00563c840648a63194e30ec015869f1396217457c92691f16219c3ad89651e421fb4ac48f0d1c3e1c2c7b3803f1b4a3d1c25885e1131d3d9e6538c3b00561a7c42e8af91396) (ReplayFast.packedGroup 6 0x24c449a92ed073910be2a6839d8aae350a1cdc3390df10d9619c805507d6189445686fa8227248419c805500ae044c49e953d00ee2d02089c9210672015402b8113013e2d2c06c411392420a34182833900aa00ec01c80370046015c00f8021167a252c8cc88bf167e036c03b82bf06724664460875b02250ce617f892505f224a41818921007600e401b8023003e008419c8365073624d21b2c36505f224a402b85570b122184313835286cb0ce417c892905fe249401d8039006e008c02b801f0042350c1ce89350a9a162442f8ba32226027c59e8364873b0ce417f892505f224a41818921007600e401b8023003e00841cdccdd03920d96500894a86730be449483031242015c45f875d0b1253042a583651a86144c2a6833886cb015c45f875d0b1222f417c8929060624841a985570c26186c49a8c4112810d4e6a48bbf1fa21a7402a86a10d4e25144a081c90b4618441fd841c86733e1c498430b8eba5302180c09f221d017602a80571262120c289805c85530d7476d424589062d7a0d4cd5b07a505861fa8cca824b1ccc4a84113868e3b6a065c5d307b25722053c0cb024a029c36883b9232625ac5d489950e7206042bf8f66814f0494053811313b618bc24b859f0b69044e0d489e3024a029c065858f0c2a1ce40b0807b218a0f64286932502262cea0b0c9c50802247c4a889d121b239840b0912d1ac205ec0c088450d561aa479f41a99752049606589b70c0e2744217812510e206a44f1821113b618541328d9d04372f1c2b88d228353049418b80cb1aa904964b581a90c5a222c09241a9819618143834125824a18bc585885f14c504964db80cb1302464c2e2802d04ca21c42178d4b0931032e38180cb014e232c09284d912d606a44c082fd030218b400e848f1776134c34992990e7226540da80a91ece070c2e087eb195a52d43ae8b7e8353032c316812509b200742698313014e1ce446585a3027a1a4c378856500f605f20afc62f1a81032e39c812509b225ac0af89810196029c269848f1776278c0c0816100f63ec44d3873513b606a40e5c54b26163eba0d4c58f0692187417e8181080224044a8858910be219c62f87db1b0232447ef875b14862fec7ff90b10d523b7c7dd415f824a13644b5818113c6123c5dd84d302be05864e88e6128a644b20afc1250e72029c37f89e30c3a136400e848f177656ac4f180a7027a28644ed858f00f6269c189896b132a1eac234870d033601dc3f284af16863752092c9b702be2604092831310be217441b8af902c213740d489ef1b422c4438789a7068e0a3c1bf901f13a221c45af41a9936e056c13281a9085e131c01641a9936e1f0424c802d10e105860af812510be2e8c41b8981062626dc26b89c503522cd439c842f25ee40bc132415f82be135c0e5885f119a05844f78da1179505864e289b702c2029c31685a325da274403d8572839727144db883717462c2c59a8fbd13de0914053837f0d0a10bc45992f682bf26dc26e815f10be21745858af902b61ad2092c12509ae27140d489d1085e42420d4c07b005a0dfc31680a70b461b04378817d886e3d5c76e4125936e25ac092802d098e298a0afc96b02be265422f802d0249057e4b589b7010e060419c89a706fe04962178a628197278c4b589951202254424784d3165e2eec092885b10021f5c3c88813019606040238bf713de269c05385890a961ef473040cb880226544b582f3052a240448f8951030240e40af8c131b620a84281838b071a286c3b4861d0196298a092c40101520bcc51d8ba103863064a5e880b2a4903760068a4080e70d5c18587f116922be41a9827d18da1c3c7048363088a01cc24780dd09c614840928d530552002c3a7876f0f0e1f340be83011cad049606e87f115f20d4c70483630e1e31b4222830b0a4200343b787cd0e8213b43dd827d035220b206ec12506ae072c4e6407395f20c2c1ab821b11fa14e44d9852d0f8a1e741b289ed0bb60d4c3878c6d0fe22d2413e80730552124c040839b105a0374193421b8bb6049657c8c6d0cee0d8c1a98e090e1e1fc410d8073024a498c3a0818b21a21f22039c00d15f231b433b83530e1e11141b18e0906161fc413e874f0ede172c3d187bb0f9a20b40d3874100e6062ca16439b95f20d941a9870f18da1fc413e8493010220b408581550a91086e57c83530a721c24387851118da111433183631c120c2c3f88b4904fa0a5418d8d5305520c04005812f0e9e1dbc3d187870f9a05f42498081105a152406e92d12212274206ec39b073a086c06e4549a8c22de42a4821a8bb72be41a983570e1e31b422283631c120c2c3f88b4904fa138c8758521161a23c4487874f0ede1dac3c387cd0bb6354c154830102f9176e57c83530e1e1484636844506161fc413e85db0e6d1d061a9827d064e498c1268ff28e6f172c41646758b1e26ea339c91b11fa28722edc4ed1d7a062c931453995f20d4c55c802b15f20d4c38783571cae0bfc015851d15f2385c47a83530e1e31b4222830b16922a5c1128bed0f3a1dbc3dd87f100a10d5e1ab853915f231b433b8f7f138d172e11292a303510d5e015853906ae276c57c93fc8a733a6c2e541738a7205ca2e5caf906a61c24636870f1c12198c5778e430b3e0fd45294549807a042a29dc70709560bbc6f5435795f2)))) (q (q (q (ReplayFast.packedGroup 6 0x4a9a1cec33f12360dac48984870966004c00b8733123e39846978f96867f0dac4898487067d0dae015891f0aae0dac1cdcba311b632da1b5c02b123e155c009801709850d4e2598f28867f28dc7e44339850a312a185c51313510c0630985d313e505ae104810f085a00d2089c04b009a0e8c0b540c7904e10a202bc0571325016659b837f155901567188dcf0cb500ee02a862d119600ea02ac0550c5a1af418b88cb0b46351401b871f0da23294399802b15de18241fd805908920dac1ee8c8d0cc604940cd82a90226031a154c9c306f23092092c3d70bad044e31685a300561af46a288cb006e0154368873315de0c5c02c844906d618241ee8c8d0cc6044c38f8ca507f61c2c4668ba32251044e4c389b9135225cc6f282f104f60d744668a77106e066c78192f680b31c7c652802b15de178438f8ca50b461af430483fb1a6e152c74392f280af35a44c540558c5a168c35e87331a8a182c01b81b50c120fec015805700b2270c4e783791326121c02a8f3d12fe33dc01f405980ae18b435e85a31a8a18241fd860b036a00dc0158059137231744c48895007e044c67b8974822706046fe825f00bb152c1c092f280b3015c31686bd0b46351401b802b00b2436c3c185170302161442e8af9105613d42108de50cc6323202cc0570c5a168c01b851714c6145c6f0862d10ba219c57c875b17963d1c4b9803f06260a3c8cd92691375015e31686bd0b46351430480370e6600ac4ae896912be121c28b854d07f6327426040558a9a37f201dc5a30d7a182401cc7f90de100de35e842a804731bc971402185222aea004c01f00120044525401f80ba253402c8935006e00e4010803b003e008c02a894b00ae212c49c802b0e720176089894900ba049449c80f10a6a0aa449084d9173605b2154c059126a04942178d43006e00e4010803b003e008c02a894b24023a0c49488610c3a0d4a092c1131292049402c8935006e00e4010803b003e008c02a8df912950176089894900aa00b449c8931006e00e4010803b003e008c4a580590bea24d202cc0550226252402c82ef06260c5c4928921055225340b3802d00ba24e2154c113129201641898925061a24a413d831712420bbc1ae82a9100a200c3ed8af9054a2f2403b893119fa366202cc1131292016401d8039006e008c00f802106022bd40b386130c5e253439c8f350e3e19dc6a186e51b7e3792180c05502262524498802d1272144c18094c1127a217c42e815b106e2be44a690e9162243ac5e58077125a0d1c492828f228d0c061f580370072008401d801f004601544a586190a2618f46ce425f85e23c6a02ac05516e20c0202ac3010226252402c803b007200dc0118057003e0084185825f12620154492813d125a0e2419c893502b636447ae8f35125224841f5862305ee3fec83b83d28673015c2178e2116cd015608989490616097c4988d550602015c02a82fd05e2248449484d7039224d421784810b12217c4308ba306a612ec311839b1279097e180871f0226252431686d11752248449a801d2402097c494405582262524185862d0602015c02a8935085e12042c4885f10ce2e8c3ad8f07097652cc04f83fb071e1ffc49440558226252402a803b007200dc0118057003e00840ad8f5d1e6a24841f58623010e3fec76180da86170c04089894900b2015402b82ef06260c5c1868925124224a41c7827b07a620143ca87e717be24d40b3850b12610c06089894912a20c04399894c8603350c28b8301022625241778313124a433c15443019a86044c4a489510a2e0c04185893100ae45b449e858b0b3a217457c8bcb0aea33dc492430b822625246a1862d0da22bd4490801d126a378479089288603016401d8039006e008c00f80210d3a1af481e86670dc20c2c45141138042008c01b80390076007c0898f350c4a0ce40108023006e00e401d801f02263cd437b88c10eb6140c34e833f12820c041ce895086030c040e3833900b2015c553873118de1432089c30102260ce401d8039006e008c00f80210a4214b44a5861b0a7225142cf8a0f117a35247e8869d29ea196a29cc0370072008401d801f004614b44a5861b060206d402c869f21fa2922296c6270672167429086f7117a2efc31591b11ff5148631386630672016481244698c3643ca1cec11312520ce402c8057071e0f4a1cdc3fb0802384c4a04301873a0c021b2c4a715910c0619c80550df222f45df830107f6189c20e43018736152c19c86f9117a2efc45f8b3f060224f402b875d0b16144401d8039006e008c00f80211c26252c30f8ffb07ca0d94498851308d2350a1b2c9350672015402b84cb09aa12bc8dc8920860324d419c805500ae18941b2841d12620fec26584d506021342286c39d1269140e19c862114122afc7e844c78c421994813433f8c36044c494833900b20cfc5078381071e22f445f89511a921d74371869d0e62152c741433f822624a419c833e88d30ce402c861f0dfa22f43538d4e867f4e3458194b2853f0b9414f82ec8227044c492833900b2015402b86f9073622fc460842f167e1d743ad893529823b6c1e98511068e0d241c0892d05220cfc9288f531242036c043893126c612ba1cec42f07370ce47a5411382260ce41cd828d00b2015c45f88c10eba1d6c2c48edb07a60d1c1c08d391a0e) (ReplayFast.packedGroup 6 0x2541b243a585220e9415647f59d221fd421b85a71eae14cc10493dd047a41fa1d2c3a51715247e458870a84db02f41368c6e923b1aac711491b8e3249cc1f985d29233270498b854d0056273248bc4fd09f21b0428c84c08bdf05fc0bd85ef096d20960538e61289a236c5d18c15104a237c3ae941925da2f3c4e448259cc226e44d485131049245675289bc85770aec15b81ea9227298c4ae49119b661c72487c5730f4522ee1ad88ba921b25cc2438974921737d44d746758cea26f2484c3eb152616dc11287bc8673143425b40dd937a272483089628023004419c401f8022007c06e4673803e19ca2e5c01f0b950666008801f0331241e00f8011194d2406008801f1481028e008801f014522ce00f801113491ae6008801f0d7122b6008801f1b150e56008801f0729224e00f801119b5222e00f801122150da6008801f06d121c600891429097007c66a41318022007c0984849803e2ce240fc011003e3d9240ec01f1d09204e008801f1631202e00f8011232d200600f80111b051fae008801f20a11f6600890e08f83004400f8dd08257004400f812a8bc7007c2f140eb803e004407545c3803e170a3dec01f28291eee00f8ac0821b004400f810c8f23004478047778022007c50e456b803e00442b54773803e0044795476f8022007c51e46bb8022007c35d476d803e0044715476b803e4e1a0cfc01f033d1da600893268e9f007c6a8474d8022007c9e6474b8022007c7b5474780223a2a3a2c01f002244c23a1c011003e459a3a0c01125e91cfe00f80112b1d1cde00f801129f11cd600f8dcc8653007c00883288e1b004400f8e888df7004483a4367803e0d9a360c0111d791ad6008801f14b51a8600f8011203918f600f8a348c17007c802460780223b02302c01f1d91176e0088f088b83004400f8ef08b6b004400f8e768aff004400f8f2e8aeb00443a640078022001a2b9c0110e95159600887428a93004400f8eac8a7700443a345398022291a296c011003e286a290c011003e1dda286c01f00221dca068c011003e0342285c011003e1db2021c011003e010a281c01f0e9d130e00f876e804f007c01344c1803e1daa25ec01f0ed112de00f8bec8893004439f442f8022007c40f441b803e29c21d1c01f143d0e765fe907087371b7430e89dc86a7236c19fcc91174652f49cc896085e7100452c41d5a81e268a06bc611085607540e982c4802f2c8c2674015864a0cb40918f308027189c36e40118022246c313839a8023035c19f891700221b4448340118022247c17989110aae0bcc4888013002e130c4228bbf002a24247a686230892245200ac01705e6244400a8dfd1216005c17989110022247c00984c31746236c4228bbf067e245c7a68623122a32e4461401181ae0bcc48880110026005c0158913090e153425e884510922efc3cd8f4d0c4624542248beb1212241c17e8bf081af243c06b83a31229035e19f891705e6244448780110026005c1a9841907ca3a3c06b891f0e72419c342891881af0cfc48b801705e62444487801101ae241c1a9841907ca3a3c331848100561ccc4898aef17aa0aa2092c3151ef618a42ce8e3920962b5c6d281af205e0a3c07483d908aa491c092873911261a6206bc2f3067e245c06480d705de0e7426e8f7a873b0e7448a43a387d60bcc48884810022005c311841b0746204a06bc0c9003a0bcc488890f067e245c1ce89150c52035c825890881af12040088013010e035c3c883a397423f221cec2f31222243c008801707d6188c20d835390262e841a942f3867e245c7ae82f3122a0cfc48b86230022004c48381811e9a20743cd80d905ee117c485435780761ce2179c3a305e624741ab89131216004c399891f073a15445f2890885e70d5c489890b05e60bbc1ce8909129e1f9457c8b49179612548fc85111e4a243a1cec31305e50d5e179831302b62474015891f05e60bbc484894f0fca0d5c01f839d06fd0bce19f89170c522bd4179891306fe167425b8e9b01e22472179c33f122e18a4472890715ea243c0088013085e20e441e8bbf0f361124484808701ae0bcc6ba890a88930cfc48b8011002e4bac20c442f8a26120c19f89171d461264975890887470cfc6ba891687373fbc5598f4c867f0cfc48d861b067e246c1cd890b05f20e8a1cdc39b121210bc5908914885f0cfc48d8015002e2a021d1c33f1236005400986f7117a22d45358a3b249a52aa1cdc33f1236186c19f891b0bba005400b82ff1b521bdc48a88b7117a22d45358a3b295617cc4a7858d0b2a1a7448c86f116920a4448683490d122854533433f867e244400a8017073624541d1891f19ca2dbc48e887f154a059c75d890e87470e6c48a8015002e00ac3998913123a1854871926887370cfc488815b123a0e6c7de439d82b62474317801309a62bd446a82ef1216253c13d8d8f0fca0d742888b490a750e6e19f89110c5e41b4483815b123a177400880130056244c28b818106d624245e582fd220a23321b5d11f0626057a19fc013002e0dac48984870736247c19f854d098a2e8c42f8733123a145c2c1433f9236186c19f439b802e0dac4898487002615841cd84c4867f0dac48984870bba00540098017067e246c1ce891d0a9a13144208845105629ac5bd85f10be624542c685950d3a246404d86590a2e)) (q (ReplayFast.packedGroup 6 0xf9404a867719ca392c35880a710e631bc552844e84a303240a2851104a226e424bc2132315094606c89c704a2272430c8989028a23d41cc89cf0a5214ac0c085e30cee217c44e8db10dca3e543a143998e66125c0534251931203240888975062618b457a89b918ba09444e7813d0e6600fc5a280a684a303644e386230c5a0c4c06488f50cee094401d89cb030244cc3b6828f242109460538e030d3a10542d18cf70c12094401f411181b2032414a851d139213fc1cc89b9131209ec06c89c70192051447a9201014e1ccc01d89cf139622c478685290a5604442c888cd034606843e88769096d14761cc89b901b2271c47a8615092e029c39989cf0cee060428e876c892f036480d89c687330514288816709a6462c6cc89cf07ca01dc1cc89c901b2271c33b91cd1c950e6647a83b91aaa262417787c123f2029c3ed803b119a3c320a2c497135603644e38145139e059c39989b9014e39841cc895f0da2406c4e4439981b2271c90081811312161442d8ac72036313c72089c91396008401f4145892e26ac0a289c9073223443ae86d114c6257a0a2c0d9138e19dc0a28975092e26ac89f88cd119e2be462f8c911a92290c72583e501b2271c30a86770e1223d46d586dd0eb2272c34e89b9231608bc50c93150f2b112c2d386588eb318542c786770eda1a049cc817b02fe0d8625e86b8845f134c8c588a70a8d051624b89ab01b2271c189822f02ce2bd44e7836114c6257c4a992e101264d840ed84530a8e051416243618cee3eda117c9b9045e273c09e8733007e0c760538e61211508be06c89c70cee1c2424b89ab045e2724368895f0c4623d40c087390eda00ec57c8862845f125c4d5831301b2271c47a858f0802406c0538733139e19dc82a8ced180a15644e5869d0d721e54383836112be254c04981db063a0b14978828f0ad208ba1b0c6770c4606043ac876d04e62d0c57c8681216e0d8425e479581b2271c24b89ab2036029c39989cf0cee188c18988f509b21bfc4af801d03021d643b6826f168632fc0f54497892e123c3c7c0d9142d125e24b895f01b2271c1f58733014e1e3c4e48f5d25ee39845ce478f81b2271c2b8862311ea163c90986a713722d6426b86790e8a360475d8ea907f6374a24bc49712ea1e3c4e7813d007e03644e388f50e66029c3a4c18107d6188c5318b9510ba216c0428749158e19e4400478f81b2271c34cc709091e35e224bc08701b2271c6a58cbc8733036464589c684a30e641fd8ce881b303644ba8251014e1ccc12fc62f062606bc2e2825b003a03a409292f1058a20842eb823d07e601d434c40d981b2257c12f89b906c7135c108425f84be09440538733139e0d7424b898906c623343ed8045033620dc259827b0f1e26ac60a8c750fa20f942c6904e8f1f03645f5895e8aff1a74850425f81b2257c12880a70e66097a1b1c0d912be09440538733139e0d74387825f97d62bba06cc497131209440538733139e0d7447a80c903021e3c4dc8c5d04be0e2c1c680d90e1e0d8c70b8529097a15fc296858907fa217c5d1902c81b30944053818104f60bc439989cf06ba233446987950fb61f9c3ad80d9008a0b5c1ea8019033606d4137862f03c91e3e12880a70e66273c24b898904f624fc4d582f109a61e3c3ae87df119a1f6c8fc80770956205e2888a628fbf134c1ae870f0a223c623c7c2f106ba23443ef870f19ce47e224bc251014e1ccc4e78497137215544af8a4713562bbc6c4455589ae235224bc55513560fd424b467f8b3e31fa24bc555135609440538733139e125c3148e8f177a3de4331819b12be288c17e8181119a234c3ed875b152e4ab43c7803e892f15544d584b304a2029c4e484970c3a19fa24bc69d082a167c070849718fe54a233fc251014e1ccc4e7835d1b82198c3338817139515562598251014e1ccc4e788f50a4a28ac5e588cd119e234441b8d490eba44649e28e6712be47ac2c185550e862a1c4e4861d0e261b9433f88b284b706bc317831303ce07ac12d904b22a630f43d5425196e2094409e90bf02b626e45b388db192218bc0d78ea713960c4c4dc892b139240bc829425182b6344c4e4859d0c5223bc20a868504a123be68989c90c52167438f8e61137225d4477831704221b4460a8ab316d628340e48ab108ee038c7884ab3931230b413d82f124624f2c46d83fb0fce2ec47094ab18c5216746688b6b141a0724148847705d60b8413548ef8c5216744af920111de2622556cc9117463f022bcd453179d013e027804b0af12a06352888a94e3050c1ba82be94b7148455881be94b301dc1554a5583f607dc4454a4b9392277428b854d0cce276a523c4d311a929065ab8b7488f74b34396872f08f528f6261888f0d05227e44f86dc946f05fc0bd888a946b05fc0bd876e943f0e1c4454a1d99c6376250dc0931b661c6c4f44a19806633ca4f7c28d1a7127a618892e493c71c5ca1b8a2e847f1c7411f8db293b73d5436e49c597f225724dbc9c719be262a4d3c4d5004526962ce8c7128161a4a4b5cbd112d9254677c8588929f212c296494d8816239a4a4c093062206bc6a64945a3ce32548434941835e464c1898ad7094a353249ec59f2b92176249cc3770bb124d644e885f0c4e162449286e49263437c4c0492d8122051a494cc9b12c124960bd87429243) (ReplayFast.packedGroup 6 0x2904806918b25920f741ef8a1919ee0832117d3530cc600ac2278795045d139e57789b51bf62e4c6644379882a1a74015844f14324c543ca84150d3a00ac117c8a1045d0d861bc85791385090610d80d913b2188c4b4802b022209044f3841526a60aa636e889b114622143ae8e991285090601d89e084370aa44f0802b022209044da848315de036430e89d9199230e410d42418552278430e802b02220d844f384150b2a09041bc89c3276e121c6b04241855227841b0861d01b2279c2ca84150056044447f89d926a61b7444e889b1146317c64888850eba370c5428fc315220f9410c918b0a22139c2a58c6f0b0e090451b44e7a65e40321b0c36101b210462d384111142290464c4411805608bc8c5803308964c5432c94070d8631bc15680bb15190d8615489e10c3a00ac088837913864edc2438579225a05fc0bd8841108a2e8c5a18bbf14d6217c20e8eb10032254c4bf80d913c223fc4ec90fb14860d82154c6d1136a036401d89d913ce10549bc40d981b2097c4bf40d98c5e0aa483689690056044406c89b515de2c72154c02b022203644da848315de0de41548c9d20d50aa64e1802b022203644da8aef0c5e167401d825f082a424442f8861106e352463a83e528960aa436e40d98c5e0fd4208859d00763e34a25841501b11046015811109ce270c24383790c5e20bc20844e78c5e2bd41898864882341ac5d1885f005644dc08842a98c3a27842ce944b082a00ac088897f0c2618744f08f8d01b22bbc4da848305523d746418eca855300ac08884830c3a27841bc89c30b06363442f8969106e31d420882a881b300ac06c882f003a0ec44a6837913862544243826f18e22d6a23ec40925dd069602583ab171503a674d81110a9a03a474d81a51d0218bc3848cb108fa167c04d90210ba639b41f28bcb119a20dc1fa912288fb3a6c08880e90aae1f8c23e437d8b3e026c2ea41a581d2155c74d81110b1e069473686770c2a28941ae88cd119e231c5728c5f1a922c9418f91df0342154c290852d0d82159414087ce834b03a42ab8e9b022206940cd886c843b087412c42c1868e0d3c12c803f043b0e9c5b48e3d1625069674d81110a9a0a5407485570b523a6c0888e610e12152c2a9854f035219dc30a886d119e231c6a48aaf123a14843dc821d0f0630f49de834702820b040d2818d03160df434e865086fb4a2c398803f05b70e0419242c18e1208548f2951f06f9087674d81110a9e154c730867701d2155c30a85a90e1206a44678d49123a14843dc878d119a32443f38c5f10da163c2a582c10d3a1cc41c082db043a1b9216dc1a5106246ac00282db1f960b4a160c5ed23ca46aa074ce9b0e121a4c12f8e811d3604443168693159e0c4c2a58e6106aa1e0c01d847d082a16a4336851d007e1fb414784e7057a0b048a981eb01d20072273ce9b1cc200ec23e81110b221ac4273819b18891ac6349854b1d3639841aa8783007611f420a81110e121ac40d581af1d024d4c28e8591007e29fc3f6828f068e38d48a38343067a04d41d581188d631a4c189854b1d3639841aa8783007611f420a81110e12097c74093530a3a164401f8a7f051e1e62349c54b1d3639841aa8783007611f420a862d0bba39b4333835d1e1a233446787db0fce2224178804723f209ec55486931286190432281510b32086416b81a700c614e43da4693833611f474d841502221c2421284e7110616342c885991d022ef42ea8feb08aa00d410a81a70f6a14e403186a08bc71d0c1ea45cd8102022448043558c5a0c341aa81c907721a4c00e84d901c61d5c39682ea8aaf0e644de451d869e3a042c892d509e629fa199cf8f066511f64df83998aae1534053802b022109466558c06846714d423e94ee83d3101c6e441dd9d8e1bda0d4c9c3137627d49348eae828b079c11981e88223094439983990c5a036428e906d003a04446c8847e82230e64316851d20da257c0c080a7022226ac0a285230a4e03644e388f5131230b417b81dd0ab615743a181a906d107760538c2d073218b428e906d12be060408889ab01b2271c31183eb03ba16244e5885f10b6168c6c08ac71d76379c394451d814e04444d580d9138e188c1f581450a46149c1cc862d11ea26e460a8e6103ba272c2d185cd185a147442d8899097234c41b445cd8732168c3168111135633440108a29217e0fec5d3451d958e2e843948de71eed0e6612880d9138e272430a858f022226ac0a2851111ea0fac29385230e66029c3538b590cc619ec424871d0e8a13041a38c5f0fb6360464887631526107c5b7818900362424927853884a31e3c088c11112be1b444e480d9138e0944053901b19ca26e40b389ce84a304444af882f01b2271c36889c90b1e184c0a285110e66273c33b8251180a1b744dc889d106a462a128c11112be20bc06c89c70e66273c33b81450a5614a430986d11392136428888f50d3a105435586a904a2113c4dc84010732156428687430ebe1b9400d85cc889f22848c543998802162435d841d02f6097600d87630a41094606c89c70cee163c42f8c5f1ff90446064811112ea0c4c00e8251073218b494e8bc504ba1a4a1ccc9c9022225d4064801d04a2113c4dc8399139e03644e3858f051a19dc6028d670829113e06c89c70626272430c81450a22059c8c58d99139e))) (q (q (ReplayFast.packedGroup 6 0xb47718bb91d5104562d48025130a1c2433b8623022a2634518802b1312145c9348651119a234420a8ba30eba44b453189870822255a08ac709022a188c33b87090ca20d5c20a45e1886e168c84784af126e0f5c7d682ac8a4b0a3452b451d919a231c557880d09ee13d40828107084a1f442cc839489933ba44d9449595361b020dec1bd07160b4a1dbc8c10eb622d451d838d05b20f3a0dfca0f11821d6c45e8a6b116e2d2430d8db50546406413f8abd037e17b21d7c6d70d72053e1e6814f07a90eb63098afc86d70be413d88b716920a94460875b116a28ec60e82f51c5a13040318f6e86c71b1463742c185820d564d7802526910b065f589630e6600ac4e489e10a2e2784531885d15f22f2c4bc95410b3e099604d8820848b09ec801422d8a2a298a05fc61723ae307ca7840578a76208a029c06305a9011e02a86591c5207aa012c047004a0a5402980bf1f7a00ac08884830a4a1c241b5916d045a015c4e988f71f5600fca9c8265069e0a0c46688c7106e1f44557849b0b2e0c9c0838103011615cc3c3422d804a4484023802500a602fc292822d22da447c4ea422d808e009402980bf0a4a47048b6911f13a507d62148fb8808f1c247de802b0222014c01280e9008e00fc12f84830a4a123c3848a9927421782023c709004a3ef414780e900560444292831304be09142c14025845a07d41b18025045a014c7de802b0222120c292848f26ea026c2cf8f3310be18bc41b82c0804b08b40fa836306aa08b405f8fbd005604442418525091e009486988cd0c5e09ec0298fbd0056044424188370fb61f4475180470b2a066c1be8964804b098c012956086ab08b40fa8053017e263413d893f06c6258a116cfbd0056044405f805303ea12cc1aa822d090614944e988f713164f8474f82f10e2a24fc46688c711a602043f387d1101a1d6c2cb85650a761e2c3d083ad09ee0ebc16c838d25590ebe05a8c2f02110eb63c5854f0aa614b405a900286ab25dc116c52522d907d61d681f501d20d5210ec85d25d907d60298fbd005604442fa8978819b26dc4dd4053819a123c10e80e9017e3ef401581110a4a1c2431681f50b3a097c3a2805317960ebc4ae41f59f7a00ec066821d01d202fc0158111090614941db8295082a247c46688cf118e234441b8ba3111220343ae87510936126427b8c0b22e611043b68065045a26dc3c08787150a14e40fa8502876f3ef401d80cd091e087407480bf005604442418525076e247c46688d1106e1f6c3ae849b0932558464d89550e7e011a10ecfbd0076087445880cd017e00ac0888483092a14943848c8309320fac1db44959f7a169401d821d1162033405f802b0222149424787091906247c3b48cf7119a00fc62f87290a3909660bf8742843b3ef42ce803b0c5a03340158111090614942478709003a412c7c6842b08160f8c36483e5251a126404f883d106e1e6c46691cb293103363168fbd00761494384906d01d2096410e825f075a0334681421d8a4a08721d7cc6911a10eb6074897306ab0d741d642598a4a167410ecd05123d02fe7de80bf043a09643958a7b091e18b43ab42599f7a02fc10e8a7b06a9087605f8fbd043a4ac47de80bf1ae6087605f8fbd0056044429283af21d61c2c1a3866304b235fc61e821d229a511435e8eec84b314947de83af005604441868258875f1494468875d01d2160a160d1b1093109668759449068e0a441d3923b16d102fe05f80e91f7a00ac088825905810eb61d68fbc84b302fc0748fbd005604442418525091e1c241a3858310be21744ff882b00ee13dc12c80fb16d2511a1d6c02b02220b062928d0521d502fe7de80bf0f2e1e3c01581110906149424782c10d622f6c012849485830c343838fbd005604442418525058243ac4668837093601dc9de81d3201e4b341d68407221902fe3cb878f1f7a00ac08884830a4a1c2405f848f051a0a446668f5f106e2f6a05fcfbd0e061e5c00e86ff017e0b8e1d683af25320b8c95e40bf8e063ef43cb878f00560444292848f05ce0b9405f84c9038a0ab494b8d951162247c20a8799119e23449ba8d490eba0b041cd8a7f1d3239123cccfbd005604442418525091e2f6c41b88cd18cd1e5e7de879589ae02f41878ac51d6d1e3e2aa836b091e3ef40158111090614943848bd30f1e18bc6668f5f00a620dc67084990136167c8d8478f85223ef40158111091e2f4c582937500a633823baca7b08bd1db624188cd118e234441b880d0eba126c27b8c9b22e60194045410980ca048408447699b3a262a3acc10b165a14b23a2c95512e625b4066884121dd045608a81108e530e0c289801d05ee2bdc06c82651bc23bec0ad825b12e5099617b848f07062bdc06c85130906298c42f885b106e2b1c24c91e70e66099235dd1031c42479a358c95512e225dc2898d4b1b391a4e4ad896121ba144cabf466d8276061a28ec9650f2e256a28dc97b16ca3002223c51b07ce108c22344e7884607dc480444f8d3a1dd420a43b198a63a721b0ceb71422152c1fd8c930e41090603284f68437217c42d8ba3158e383c819915881b31ce4120821b005604441d880d91386121c1b040d98056086c06c84e707622764311896906f208bc36e88a30eba298c2c485110a962d1c8c5422f89a600ac3319353045e1b0c36282ad18de) (ReplayFast.packedGroup 6 0x4444e685a91dfa04444e685af0e122bbc33b8d268e03126424f807715aa3b122d7c111139a16bc34cc2f9131116be2498111139a0a347f788b715f216bc24982ef129240fc6e589c68b5f0c0c4af44938222273417f8974870f0684631424f871a14b2121d21b050a0b4a0abc6991355042e00494ad0b15014619e834506e22c8a00fc27d06920c6c08590bf13a21d141c08111139a0bfc0ab88b716920a945f788bf0eba01cc00f83c304e601442a587310d3a04444e6902711ea162c910812f0b96140c4168853092614c200fc3490636042c85f89d10e8a0e040ab88c10eb604444e682ff07aa007c2a5858121721cc2028c3c30b11007e0ab88b7003e042c1c18989063642fc4e88387022227345a48bef05fe09f41a482a511821d6c45e8d490fe20f540c0895f024e16a454389c900a2089410c86df06561c0435c40518dc61b941d78b2d0f6e014200fc10b0222273417f827d0692055c45b8b49054a2fbc45f875d117a35244e381a10346162409383c30dca19e42d7882d00d2007a0a5c1110c62393c2c4410b869204444e682ff02ae23043ad83cf04fa22dc5a482a5024e0f3460e8bef0fe20c94643818b0296019412187cb02161e843d187b90a16069c35184c682af044458b89cc82430d2413e880510061f6c3f882a5064a321c127815700ca04843ac47458222189c4e6470180ca3cb2358c2710085178e2cb853a8bc3044437c89cc8adf16c400887ce8ac71274a08808a8a57233446387e7158e1c9442b43a1a80a083a131c365094a5602021c0430741034e352852c8167098c4c7802b1312028c4c888ed0166255c313830303021bf445e88bf118235243ae875b14c6162428c85150a96153c2a9876f0e86034a1c9c517195d02ce131898f09aa03243c1802b21b6261c4c48393116e22f445a88bf105635245d0875d222644ac1fd83fd1d62028c4c888ed0c4e3d842c4814d016601b40358d1d09fa262c21088e6816702cc0cf878b0d4a088425e439381460e4c4c842638146264413184d50f060e443ea88bf072739ec58b898b129225b21c8c02b13120e4c42f8eb1113a0e444c990db130e23b4895946907f61af42d193f90c12184c8488f610ee6295c28886630e3a425c32d43938056436c4c38989014626445d18b27225651a473d83fb0d7a4bbc4c5439180562624051852b1321098e051899112ae098c4c6861f0722167c4c580a3132239ec460875b117e1d7445e8d490056262447683030302298c5fc822d0a32152c2a785530e861d2c069c0d307a50e4605189910c3e0e441c9830303024aac37e45298de21cc432d83350a5114ae28b8ca88a530fd4a954393805626244c580a31322187c2a9854f01462644476830303021bf445f88c10eba1d6c53185110a2e146428a89930e862b2c7a443918146264430f802b1312163c73d88bf0eba0e44378827914c613948aa43918146264473d88bf0eba2fe2131c95700562624051899111da137c01b862b131639ec45f88c10eba1d6c11683030302298c2c485190a96153c2a992f30e862a9a119c3f514cd086e2c78b7b04a6296a08acaf509a64b2425682b91d9903b674985e081471c044ab80ed0726264c0c081150f06162442f8867106e1d6c0518985182213748c987332ac2098c42340a3822a1e0c3808957130e03b41c9899303021624433875b10b62b1c31680a3128216743998995108e086c6278111131e246c11940a3931604543c1870112ae261c1c989930302162442d8ac710be2e8c42e88ed0e6626542b18c4f2082263c01f813d12da14244c490db222a444c80583910145142629a82330e3244221c9c56f004a2614076894112da1c0408a89870f0614244ca896d12ae23b47cc818106ba16246678ea110b6219c294852b0726158c3ad85e28a131c044ab80ed005600ec4c493d30a2e416208ac0ed0e02255c2848995005600ec4c481810d62264c01293d30a2e04544c290571316134c2e2896c8d6303b42848995007610544c7816702b626149bc898a8a131c7c0768ba9130a00944c9815b13161c044ab88ed0d6225b409e89830e92144477180f1119638fc28446b18e02255c0c08ba9130a00944c9815b1316021c1f58b951dc60dfc4c18c7b1df5098e1bf8ee281db1c044ab80ed0f0606044c687450ed21622076c0ed0a221ac4380849681db098c3a880ed1326447c2b7c115131503b63808957030215bc3c180ed130d15be3a887390ea2264c358876d01d2152c80683fb131a098c88f898b0ade0de462342638ea2264c380895720b6098a3b6c76d130e1ac4380895703021d444c98ccf0b0a0d7442e896d15f2447c385822f0e711db63808957030212cc86d85850ed300ac42d8995158e51323a8c6b10e02255c0b387830ea2436c01589951a4a51323a8c70112ae1ac40b389870f060604076c58510be2e8c07646b1930a00944c987330d611d163c1898721b615e2380c7510e021d1426c862f1aaa262c4c6811513261ccc0b389952036261a3a8c82f0e8b261401289930e6626543a2875113123b8c5dc858317261da23a8c985004a264c399874513160dfc4c18d0d132a26144768783130e30448208d312116237446f85230a4e35243ae84b906d11d1618b8985004a264c39989950d6218a4472898718362624771821b21211ac64ca8985131a)) (q (ReplayFast.packedGroup 6 0x2d24569882d1ce2066420985cd173101a64e88051139205a44e780eb00d2271c3488b070222273417f85e1117a35240ac8db300260fd478c869d095e18ac215915a82b3271c583811f0d0a272c08889cd05fe1784460875b117e1d7445a8a3b117a352445b8b49009e262413d89ab02ba0edc107837b02b1083e08889cd04f60bfc15280810a46160c2c5854b041e45dc1c083c30e621a74370420f8222273417f88f521f243dc3bb874523bd057608889cd13560bfc1ac81590a461da20acc9ab0222273417f89c70bc222d451d88b716921674027898904f623d425b84c10f72056429c8695182a102c70993f9036a37dc946415985fe00140d3914a80d303ac08889cd05fe01444e489c713a205a44e785e1116e2d24027898904f623d40ac843b041e26ac176835900d20572176c111139a0bfc2f088b7169216740278989008a0a660cd8752841f00cc6d983f7037f1c741a38ae282b304444e6801f13360bfc2f0813102b222dc5a492730e3a14440df902920221da411941bf8e3a45741d4872d037d03ae02889c9138e27440b489cf0cc603ac09889cb0cd619a40aec111139a007c4cd813105fe178445b8b4902b2057455a81bfa5de11f41eb82ad2022299c1d5834720fe1cc20aec9cb0222273417f85e1117e2cfc45b8b49009e262413d88f50d8e1b24156805b13563b64260853b0d2a30542058c6f09a2027c05d8d6d12bd05662ce8159041e00cc017836f0e3a016c81441598fda102c7eb40eb8cc6271c07589cb02631af464683dd25dd03ae4e38663009e262413d8111139a0bfc47a866b0cd2178445b8b4900d2016c4d54069800a0bfc76c8eef1f6a1d3202dc59d07ea34aa028c169139e04444e6801f13360bfc4e888f500b61654075861b141e1a7c33586650cd222dc45e88b5138e22146a48a6b1476330c52481b500a249548d689891bb6015c0378069180629cc1dd86e2825f16846b8405785fe14e42ba87b5096e1f0c0d3835b037d014600f899b11ea09e413f828104f626241d382ed00a207b4324845d00ae109a075c111139a0bfc234405b8222273400f899b05fe274447a80eb0c36283c45b88bd116a352451d805b07020ea41d583a71276262422d827b180645dc04f8101105a1eec95e89b88203179436e405b93a204444e6801f133605a44e789cb0c3603ac17f8a0f117a352448e88bf0eba22dc5a188f50262057402d835906b604bc342868b0d1a271c2c785b70b7239641f28299105a04042448485137226ac2d381e914ca05ac49d84af04161b2c1a041018b1e16e40d085b710e21cdc29c80070a5a1ec425b85590881016e0ae8111139a007c4cd861b05fe283c45e8d49123a23043ad88b5174223d402d86eb04fe0a0413d898925161d642a589b9097612fc31e817b02b20f3a02dc15d0222273417f8a0f116e2d245a1861b14e6111402d89ab01021cdc4e386850201016e08889cd003e266c17f816b1e922b8c4e383e500b505ae38b816a888b04444e6801f13360bfc08f8ed9145e26ac1d7c71d02d72e5c1048db282bb04444e6861b05fe283c49188bc826304444e68169139e272c07582ff141e22f46a481310d3a004a098c01f13360dc42d3801f1336232452640eb82d203aa080c111139a007c4cd8b9704160bfc080412f868e04444e6801f13361c7428882ff141e22dc5698b97041608246d989ab1b0e040608086590b1a499c3988c6f1371040608889cd003e266c10582ff141e22d451d88f502022da439889890a9631bc0de85c3137103ae08889cd003e266c17f89d111ea187c37c88bd116a22fc6a48bbf14761d74075834706b204c42c5812f077a0f241d38713131222cc8bb844304e904c63318c29139d04be2c1858b0a960f246ee871281d704444e682ff0df222fc3ae88bd177e187c09780eb088a110c9108a630b06107c20b817b0802118c2b388590eca006a097c111139a0bfc37c88c10eb622fc3ae88bd14d6187c47a88bb02fe0f5412385890962162c0ae812f14e61ba413f82810d3103ae08889cd003e23d407582ff0df223043ad88bd1a9222dc5a4861f026205ac51e40eb8222273417f86f911821d6c45e8d49116e2d2430f801f11ea03ac0b5d1d704e60894110814f008a1aac354804281d71be4460875b117e1d7445e8a6b1a92130c01384bd111e21541d786830a6203ac7ce8ca882d318140b489cb06ba04444e682ff092622dc57c8b491446198c0b58afb138d1db6140853a8c0b0d7408889cd05fe18120b4c709022205a2302c1111c3a2732098c3eb0b1e185c7f78c6b16fa22dc45e81a303422efc483841f026218143fe440d881a23ea3b4cfef264222fc1e48d168eb318e4945820b18dd1d460888fef13990bee088873c834b11e4a00857c82e3044439d4169939a0eb437c88b715f22bbc5e5404f82d24ac402781a503920bec4cd829105da05c473c928f25b90bee0d2801f05f506963978169839205a44cd81a50e62169496684090c21069600f89750d8e4b3494e4169a84e0a441d3928b25e61b1c15681c905da05a40d24699902617aa0bcc179014a03522d7d4df17310bee94e8974806300c41fb82fa82d708cc5824101841608240b581010559124e2f083ad8222273434c84930ea2271c0d78111139a16bc3848aef051a50cc1a3830312be16841d68e388ea3) (q (ReplayFast.packedGroup 6 0x257c62d88c10eb622fc59f88b716860604181801f12ea23d4045819b18260b0c03b80d5013e02dc2db83ed025a3054248894702af152c7a0412d905a3b3c0c685270f7902de37385b11731022e02889ab02222734037895f18b622dc5a18eea80df04444e680511356007c4ba806f011602dc68789cf025a266c147836d062204444e685a913561bd445b8ad3057e0af403b808f033631943738ed11e0a126a0a5c28f060e0e9c73e8b6916460b9a096c06f00a226ac08889cd011602dc37a88c10eb622d451d88b70fe22d0c4e888f5025a262402789c90b1e2f62096c2f905060e0c5eb83cf079a0c9c192824302fe01ac10b87cb0cde17ba05bc1110c422732045c111139a18944e8801f12ea19e4331806f0222273402889ab0dea22dc3f8808b0b1a1b9c374858f0b2231e484189c913961444577804f115e262432d899b03da4a02045c9d100a226ac0378111139a1bd445b88bf0eba23043ad808b016e30540a58481090a1bac45a8a3b0fe2032400f897511ea04b41e791d702f617bc26083270f1a266c05a82d513120e9c683412d916a28ec0648111139a23d41c08d0713120edc33d84c10f1a14ec05a82d7031231aa05bc08b00a204444e689ab0dea23043ad88bf0eba22d45d088bd14d622dc569806f0192007c4ba89d111ea39c44168279016e262487882850cf604b40a5c17f117104b626087eb0f0a158a05bc111139a39c447a804f060e272405b89b919ba341c0da8381259a0e5c1e783cd23ae116c0bd817f04920ce205bc04f139204444e68e7111ea2a8c05b812d07020b9c172809f036a3b842bf8396825b0f348eb909b096e143487b8249072d02de0bd80b7079d022e0288111139a26ac37a88bd14d622dc569806f003e25d44e882f91312013c4e4858f0116297460a8cdd017a06d40e28c6f14261342045c9d10222273417c8989009e27242c7801f12ea0eb44e7805113561bd445b87f1168622d433188f50a22149c457899b10921e7404584910c0e50bc2dd408b9aee1d02037c111139a01444d5801f12ea27441a3806f05f2262402794331392066c2c78c6a80df007c0288157139e25d41a38111139a16a403785110e3a00541a582230116539c7684015822227342d489d1139e007c1a385111dfa1c7433180511356148c29386f9116e2d0c45a88f506ce12dc00a8d770b263e1200ac7c50f3a04444e686f9116a28ec45e8d49116e1fc447a87410dd2163c2c889c9009e26241c18bd7212a080400a406f80a226ac08889cd0df222dc5698b43025a01bc73886e70cf22f62096c8b715a626ac0968cbc80df01444d58111139a1be445b801f019223d41f5806e8217027c5eb408b92ea266c147936c80df2b4c5a18499093e1b9c242808b0f0e140c11182270b79014617d8111139a16a44e8801f12ea3bf4028858d0dd2163c2c88c79189227244e5898919d60be49c6899b116a0e0c51d8e5f05aa06d4954914918ba0f741eb809314163232028c111139a16a400f89751dfa014417c83031312257c0378a750ea1014608889cd0b52007c4ba8efd141222dc45f88c116862cfc3ad805113120a34182806f12be06040a582bd277a0d1c0859117079d052e08889cd0b52066c6b38ed080df3bcc049819b035616ec6d98c2680a304444e6801f12ea282445f8b3f00a20a141418287133601bc1c082cb021643b498e819b1b661d9c631410b80ee024c619895e80df25d408889cd141223043ad88f500de318c60f806880df198c33288af0216272a028c111139a007c4ba88f500a2198c33289cb00de266c457810b9b6608240d58e7e80df198c50488b7105a23043ad88bf0eba22d451d87f10706368c5eb806f01d60f3c1a38e1081d719e433d817f0bde212419681910a71014608889cd003e25d450488b7105a23043ad88b5147622f46a48b430b523bf447a909518c6066c028899b07062f5c60f824300de01a629c907880a304444e68a09117e2cfc45e8d49091e0a3c87680770126257c0c081792072035403786f1091a16942968e591391007e4e88111139a23d400f82ff133605a44e780511392013c4c4827b00d216a477e80eb141226ac45a814b0f9e042c0ac8386829704444e682ff141222fc3ae8b3f116a28ec45e8d490b5227444e4804f131209ec00f899b0b1a164463c89cb1b8e36cc0ac86f1212a05741eb939d2292182419a9321036a052c1e1917682bb272c4e889c9009e262413d8111139a0bfc2578ae300ee0d1ca77809112be06040bc90270b12119c405410b8222273400f899b009e262413d88f50b523bf407589ab0dce056408589cb022227342d48efd05fe282445b8b430dce16dc45f875d11ea09ec0ae851126420fa43b48c0d0b160edc12c415d822227342d48efd05fe282445b8b430dce16dc1f28b49147223d407589ab052a12bc2548ae3068e0d6c38e8b2b012e13544dc848907d22402085c111139a0bfc50488b7168616dc1f288bd1a92013c4c4827b116a28ec84a8b49147222fc3ae8b3f003e266c2d186bd1b8e36cc2578ae300ee0d1c1ad94ef0122257c0c080db02f2042c8ef858882b3198c33289cb0b461af452b8dc70cb60cc448840eb85fe1be445b8b4316923b6451c815917ea03ac303884882b30bfc37c88b716923b645a1862114722fd407586e7090a1fac2db40eb97ea) (ReplayFast.packedGroup 6 0x4dc10481130042028c13083d708ea12bc39885111b66029c06c80e91945098609b86531ace059408b83f104c21c24450426181b21ccc2bb9382840304dc3298d6706620a3c377811302ca082c104802104021ccc0b58685145e1a2c13b857700aa02449c183d70812007425494f50e09080609b86530cc6359c14786ef0226059401080a301b2228472381170e621024053809b18760e720c1c4a91152115c225865882cb082c10487f50a660ab4822833b1acd04de73a8d6702ca04dc08986ef051e19841ec84a909b2025c7a98dd682cb044c8ae818302ca28bc2a341658b4e196a09bc13702ca060e22b844b0cb90596089813722ba059492288a10a8e12ba0b2c113006a1bbc70d8547026d044e08983371acd04de9ce84ae8227044c0108d670b4e0cd40b283b5026e19841ee8433201a382c2be41659ace0cd419782790b4e448408980150702008405182ab0e66398405382610e4a236441581650306144438b934f0cb6197c369842107ba13d448682f1128a06d454141838e66029c010872511be1d7446c882b11b61f9c3ed8d6704f2169c05194ef1e9224b41b3818305da19820c1c421040213d20b2c165030613640c24367823e051c49680771f324ffca0f82d512d614541529139054e088c260853b015e02844ae42ab9ace0cd42d38113002a008406c83670cc2197c34e81370cc60eac05382ab166d0d9e06c8d67066a169c8908113002a0e0401080a307b210cc70580a706ce12a4256851100ee108400a871512e624342b0904322290d9e01080a701b2136407487250a56237c6f2875d0cc6196c28b82ed8d3a0bb460542cb89a6369a09bcc992199044e01585090e7100867d8823b052200841d3830d246a0b9c7d88b8b164600bc09b9106804300847de80d9027a0b2c08982fb8da213fa176c551193e4562100c4871815044e0108fbd01b20a4416582ed09a6359c0108291027a044c10083712ae90bb61658fbd01b2008414886f102ce3ec408991ce85970a440108b050de216740538a471cc23f6c186923517d618bc46d88df003a32443ae9299268a06d4729861d186d0ac622588a885574a4c46c42878522295a142c9bb13520c2c72642498a260052010c28500421ccc1bf8fb10491096654c85131d510086186837f002a0a44010877503922c545d981cf0702027c0538aa104b226a2142c0d9004a46b44d6867706fe2bbc38588cd1746324439c80d9004a46b44d683a7162a26bc2c78615061a0a441d382e7013e2c544d781cf036a48d41bf80150bda1a749458c6f222626a2124c0a70492056c7308c151fb6236c5d1941920e60052124c415002a029c12489ad136226bc6f486151439092605382490029096612c8775082a0054730857b20e6456212cc2910b3a18a46684249882a15442898ca0848f144c54c421f8fa2560a10bc8f70c2a0c7a107c00b001a0aaa100c6f107b6063625486af095d044e07887331cc21bcc0ae8fdb11b2221441585770a8a105414885110e3614fc29e86f107be0f840898de327060e92089c01501f6046427b8113090e07b44df8a85137505c644e8772806f0bc43a18179100a201c5938d490df205a4399803702e105e63a182f107aa2f741ac8338806f1ccc01586130c3a277c2ce83f5129a174c68d844d006e10e20b8c6e50dc6198c34e871d0e620cbc8088b0513be1a7c4f24169807e268a0b0c38317ee3d3c643415d814e27b20acc4231201055e14188b7116a23044168a3b0eb6121c24582d317ae15943c587bf038200f46f68fb3016904b60cd8f4282230bfc84640db8d4a388a067c3ff011728d42c540678c3638ba029c1b5229101462868e96809f019c0294015802a1c7c0b84015802a0bea00fc0771a15005600a89c70b42007c4ba8015138e013c4cd8051206a10ec1a38111139a23d4624898905f2280c1418383116e22d446087f114761d6c5eb8325064e0f3c1e6821700d617ba042c6ef05624122028c9d100a21bbc1468085035e022c4908b07025d022e4af8181022227344c482f90bfe22d445f8a3b0eba2f5c04f8c5d02ae1622042c161035e424c583871d0bb20fcc814405180a204444e688f5060606040d782c32866371403b898913960e0c2f088bd116a22fc4608a6b14762cfc3ad8da317ae036c0bc8bdd07a606d4050801904de1d140f2862b139206ec4098cc2809f007c4ba8015138e27441b685c9009e2da40a595c32a79013e00f8975002a271c1b6828f009e01461e2895e809f04444e68015138e007c4ba836d0b9226ac4c48a0311821d6c14789fb06361c2447a80c903020144027821f07a60e0459895c300df06bc87640518302032408889cd1312280c460875b051e27ec1e78381166206bc067404f809e149c2918366809f2d545014015802a014408889cd00de257c18189cf15de33ba00ac111139a01bc4af8c5b11821d6c45f875d03020c0c00f89750e12013c146828f1312266c1c183cf069600542c5404f80a226ac08889cd00de257c62d88c10eb622fc3ae8b3f117a29ac0c08303003e25d44e888f501160d1c1b6903507aa0f3c4cd843b048e0e041c18989009e272430b858f04e60c1417382e5013e06d406a85f10b120214305408b8b5204444e68efd02222734037895f18b622fc3ae808b0cc6205c38e408b80a226ac08889cd00de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c41bf801500ca1054333865080cb01944b88709005226c41bf801528d623443ae8aef2122298c4d48f5d12b50196384825f008f188c4d64029a24200a402380d9004a01ec03284b311e20dfc00a8aef0042028c4b8827b17960d741788715119a233c46388d111a629dc3f38c911a9220343ae875b007626bc0de80dd02020e04087854b0a9e1cc4290869d0f72044c08b84950c3a376a08bc7d1031e14ea089c7e705e209ec002848b00c61f440e1858f0bbe47940d3410f821e122c120410f8226326c087808c822705fc2c3410f8f023a54286410192e20bc444888bb009e38b404692190169037616c838d19fd019602380d9004a00a4478837f002a2bbc01080a30636305407489a9224225c413d8bcb06ba0bc438a88cd118e29dc3f387d1101a431c0c784f700ca243c08440bba12226a203dc739008f00a40238f75008e49cc2d3842d19f61bc2017c0150616028c60a80a71756236c5d187e7097e02bc37983bf11c21d6c3ed851312e20114178856d08ca00bc0c790f70fb10166399815c805f177401740478b4e011c6b3827900520dfc39980210d0a198c09e864d00b201ec20580ba80b30084014837f0e66359c326869d002a029c3428e6100b2236c5d180bb07f6383c14240bba156045a023c6850cc600a4399813d06fe008402386f104f201ec205920280f7005405385510146513446d88dd1a9201ec4d689af0c2a1a9c36e407b802a120c3e8955d048e0bc464b85df0201011e05380151cc200bc051920307f60a141c78ba4805f209405140298052044c6b385a7067600bc32f83d9008e45747a840478052359c19d85a7005e197c1ec842d0842059414780fb031a005405d80470d3a14442a38733014e398427c918d0e4100be08980291ace0cec017915d145e115c33180bb008e1a7406c851101d2151c66b807a805f359c1478029005e12bc25481350d5d00be3318d67051e0fc41fa8dcf005e28bc01a823701ba12ac03b828f005203ec05d8021014603640748739005600546f288c7101a145c27b87151219037626c801d187d00be023864d0cc600a419d80bb0d3a044c0109031026e043c26c8c99014e398439088db11ba2e8c6a48cf5019900a602381131ace0a3c017864f068208f40148a4f01ba0fc41fa869a81bb12bc25481410d5d00be0898d67005e048c10084ad095e04ec26c80dc84030fc4184803481bb059406c80bb01d200842d380c51ace011c34e81130a2212842a38a53085a501c08b8477081e1af405380dd02ee2d820b5c4ab095a0fc42a341238226011c0b28015005e359c14782790b4e02ec34e8021014601dc04b84d902d60364074820104c2082432b803508760fc408b84a914a60fec28881230d7a1c544bb89790c2a311a091c3fb0d3a029c051848701b21bcc39088db11b2335c60b8ba30fa220ac113935b098a13dc2c983bf015e048c48042618b4e0d0432f8a8f07b212a20b2c1651489080605d8d67051e25cc08984d902d6036401080a319621c520b5cb9b02771c6c6d98209068100be08980470176008401781410286024409d834122121c74062820b0cae05ac1fa843101bb0364074869d0146029c2bb8175055a1afc39080dd06a627d20b5c113008e359c05d811708ee103c15686bd05d900be0898047005e0f6432b915d095d00be01780471ace0a3c2d380bb0cbe501c10084d9003a098464686c3081e239c718816a84c302ec0108113008e169c10084d9018a197c0b280151ace0cc4a03869d014e15dc73082610e3a051c06c81770e420aac46f4261894204fc08b817508ee0ab2100c0470b4e197c0b2802f01761a742558a070a2236cc09f80d901d208042188ca1014d08066b3828f01b2005405d80470d3a008406282010c2620ba100ce9f119e23446a4875d1fd2069684889ba8177011c0108201034a134c45385a707b20f5c32a9407099e132c29b910d017611e42be41a58402098401a82cb065e011c6b385a707e210b4147811703d2501c919809708160ab405d8a8d06c60692197cd670b4e10b4a3f42618402134c13084a91ace0c2637783d927b9098608984d30402005c1b78209006629142a3401784120cf41a086ef27ba29141ee80168403134c02381130042028c32582010c9e19347a286f119ee0d0409b8035145e1a1c06c82610a220c2408b84ad081601dc7a984110e2a41c2184c4d307ae132c2808a1884c3134c25483d709960d8c39c4137805e45746114047804204dc1048d670dde011c2698055040200d445383d70caa02447c88db31141080622b830880ab196450a842d114e00d2023c1371ace0a3c377820b0412011c32c8a1514a610b402a8035114e136400e816b8e061bfc13b81ea808f04dc6b3833b0662044c0b2820b00420804156804707ae0cbc399816b145e15dc257826102763182197cd67008e0f5c09b820b04020ab419d811302ca008419a84af0952136420780c50cda0cba19acd67008e0f5c09b820b04020ab419d86ef02260594104802108ae060c01a84d9027e103c062832f82ea00ec2bb4047826e194c6b38117008e2282176c57702e90aae3ae8b50808f359c09b865311ce082408b83f1006a082c10082ad06760cc414786ef02260594010873302d615dc13080c5003a05d409d84ab0e061bfc023426189b22e6a100c2010cc6) (ReplayFast.packedGroup 6 0x7bc290408f819a005439980a7015212cc01080dd18f62a8404f8399007e390446f875d0b1205dc5d283fb182a028c11a858d076615dc37883150042464c31688cb0c1a3b7404780ef02ea074408d83750589023e04780e7023605d206ec733051a295c05380cd002a10546608e00819b00ac39c83990056029c010803f1c82237c3ae80a901e2168c25986f1019a232c7b980ca819b03c421b85a3284621346de85fd0a0e08c452840a9815200ac01086d10476168c37893a9086e3d5c07640a9928203740518015090e00843688399096600fc0548733014e2ebc46d88d911ba237c5d1882b1a921d74066846f1eb623a475890c307f20da2054c35701510376ad580a98da2044c04f8b3d0de6044c1df8015090e0e64010803f014602a44b2811501b20374314859d0de20d9415a83f517790456141834f0cce145c28e871081bb008401f80a305060372089c01507321bcc889884117462be442f88db082a4d148ac815d0e6637bc06c40f980421a743fc844e819700840be409b80e601ea014c029004203e42cf809b0c5e032c1be40f9858e00a4018861d11e6008401f802b002a19d44dd873301b232c40d4867710de233c96a812307d2352408281030d521d0c3724031805600840b38031092e286407c8137262a050c2a3844b0b4e083207cc62f07ea0452018c16717d61042014c0290e6600ac00a80d90a2e036420a80f90c3a00c207cc021007e0e0c06c84d3058e4d4c88f8beb259247cc86a8b7480630084128803e805326fc0158021007e105430e873301b232c43338250804300a401280d90042045c2d48134805303e401089a900420dfc00a81170b523aac0a040218226045c01484150062185436e8899004203e409d8029047610543798ac7166e016209dc029022e00c411d86150226005420a81238ca20362089c1170b5200a49a9803101f21bcc33289bf02260162018c1230de6057408b8623005600c407c8029082a26f4525807a824700c407c8557022e00a44ee8665082a26f401080a31fb6480446e89631a922e3c417411780621bcc08b815d02761bcc08b815d0056005407c80290e66036409187e3137d048e379811702ba00ac00a813d0e6603640c680f901d200c401080a317d6007465a840117c2048a0c6c0f9005210540188d95137622c4602413d8de6045c0ae813d02cb009403d413d80621bcc08b815d02761ccc07c802b1cd62bbc7ac413b8582274a08bc031004203e401480a30e3e2dcc06c80f1104a03e4018802916e60084051838f01b24d44470875b11b61f9c078871f1cc2005420a86f3022e45dc60183bf05e204ec4de89bb137e06ec2ca88bb17d62574716818101420d1c1ac81590a5e30ac5b0413b8042028c5b980d9022e03e4018838f26a2236c3f386cd027600c44e98beb12c504ee5b9811301b1045e09e80290e3e03e40189346822704f4014871f01f200c49a3802901e2005424380f900620084051838f26a2236c3f3871f1cc21bcc13d9177180606ec1df874e81f304ec0b380d9022e00a411d801501f222c40188de5119e3524089897b1b5625e2089c8cf1a92045c09d81670052036420a88b109a62e3c56740f9822e00a411d8015082a04ec0b380d90042028c13d8295006222c42698d951bca0bc41ae88cf022621a46a4888900ee0b2c25684ab0a8e04fc09b906d062e0f5c07c839b099644340eb81df0c861cac39790ba827704ec08b8141805237a420a89ad006226bc1bf80150c3205044b88651027a03620a0c021014609ec4d68031135e186401488f106fe00546ca831b082a37a436e889d1136317c64887d1110a290c5b68ddb09162f0c2ba87cd204504ee01280d9022e04d639980210146009406c8029082a04f41bf8015090600c40538d95071e146c7399428822f045c1bf8031005200840ad911f01b200944d889af12e20d7457793bb0e1d045e5f584d307ea12b445385a119ee025a089c0310042029c26980290146381c5808d2880cb09ec3a3403180ca00a4018813d2326250406c84d3116208ec07480152526145c681403182261ce403281170226036436880211f3200a4051802b002a00c44588de5119a23443ed875d026a04dc03b91f8826f134c10984ac826b145c7994117805208ec01880650da2044c01480210146036400a88b11bca23443ae88cd01d2045c091c015121a25cc2878954822f09ec5d180150a2e03346058ba3022d00c62ce81130c5a0194368802907ea3a3c53484570061044e03286d100423e643168029014603c40b384150e66029c59b88db0fce25ac13d9087036a044c2ce926f1c264e5400e83d71e221c0c5a941138042028c7cc8733014e00a420a80f1166e236c3f3896b04f6421c470875b11b222145d187db002a03340898117890e11bc3e8859112c9044e13d8aa9137e25745428f6d071e307445d90b30496222a087c9bf137627143328623113d037620a896112ca164433286231fa61eca032c065004a036439980a700ca0dfc01484150042028c1c7872320f60052032c37f002a00a401080a311e226c403280d9027a10544b8827b05e20374053838f2206479c4a288db11b223840da87db110a1d6c60e88bb021e26b46f485911a222a142b6842303221254260410f82b6384c60a89a907f64f2a06ec06500f71ccc06c40658052)) (q (ReplayFast.packedGroup 6 0x4140818368822703dc417861317d602c4010803f0056005439980d901d2145c0398cf910ba226c46681a518be163c18f867710de1b9471783e9018e161a07bc10f0162039c0038021014e1ce408980150a6a072c07b41138042029c2a880f6821f008401f802b002a1ccc06c80e91f0502c60738007016225e2073c6d1003a039a058c6f300e200740738557016200ec0ae40e7861a001c31689a505f502c6010803f137a258c9d993ac80e3008401f86d117d623e42ab89bd13a600ec053873907123904845816d11ba237c00a8d490eba2e9428a851909720ff41b4403b804200fc01580150e663e0c06c40318e1a0332003c007082a00c401d80e7005a0054038851315de26bc4d8933b0c3a02c43fb8733014e28743178de8816330544d48e6b1ac501c601d80e7005a00c4010803f00e21fdc2a0802501b21ccc18e40718c2618bc018800701ce00ec0168015021e1054010803f0e66029c03885510e4e028c46f8d7b0eba02c2087c41501b24d4c32840e780620c544a985f909b2024c50281db01ce0b142b4816a8063001c01d8021007e0c4c0188415022608ec00a80ed021e059c57a80d9045e184c28b8250821f001c089823b002a00ec6ca8415004200fc087854f0aa6045c2898af10a3226bc4d888f10c3219943b795850195045e01d80070226105408b89af1362256c4d68a630c32199444f4117807600c40b280ec821f00ec018811301da001c11d8733002a03649a98aef2526340a076cba901f100c6003803b0062008405380ed2882237c3ae88db1746105411d80150226043c8fa8e528227007412d40ed81d2398c07880d8806300c41898007007600ac00a873301b203a428b815f26a64a4c42e889b19364c6a018c03101b21ccc07640318076007465a80a3000e008401f802501d222c40188113135200a489e80a68227008401f803b014600c4003801d196a22c40748d9508021c241418383069e22546428ddf090e012601580148063258c44a89bc800f012401d8007006200b4010803f002a044c0518283024a048c08b4125802a1a4c4b1412381460084394803e822f00c4003803b005a044c05480a3002a1bcc4ad81810d760162054c0d9015200947f141158aa2029a089c021007600c40168007022a03e47f6873301b20094a9c905b12b503e60168015004200fc053811301f104561468a3e82271544289895b0712315207cc02d002a029c2a88021193e449a018c03102ce00c439980072b5603b207bc6a7224e236c46f8aad0eba2712076c021014e007401d80a3196a31ec9a888db11ba237c47087e71a921d743ad89150d4e1874076833f138903b6010803f0732156c2ae932311e62574769808280eb145c54440318e720c4c01d803100ea134c076407580421c1c03a81ab01de12b425583d9262a4d32077c2b51acd01d6015802100ea167c2e795c9056212a2076c02b002a00ec37f80ed00ea167c0d885d31f8a359a076c0d901d2145c01080ec8063036401580150a2e008401d803109a61bfc074837d01db3414a9c40318056001c01080ed0cda02540778c3d057a00c437780c5023610c4450818281df0acc6b34007862a001c4a985f909b2024c0ed80ed9aae0b12003c0070c661ccc010803f0056005401d80d915de00944d788f1069e2c4446688cf118e234462f8ba31a922abc3ae912d13521fdc26b86130b8a26b44858b2515ca3fa433b86810d3a1aa437280c70b0e152c2a987310a5a1d0c1c087c702063fcc19440c782fe2492003c0070093167c01d8264800f008401f80a70c6600ec3fd80150aa201c40518b8311b6236446e88df192220ac6a4875d0e72039c02487f70c26037411a848b0906439c87a88f10d4e08146ed8b8904423b4c2a48007018e033206ec0dd1215039e50d93608093012400a407180761fec00a8e3301ee012660a80a70aa20084893828511b62e8ca0c951b0a2601c454c403b809200ec3168adc819b245c28a84f8807701247ae803a816303c46f480150a262e1201dc0b1007603c400a8049019a008401f845f0e66028c0538a270aa2237c3ae85890b060604289895a8077012400e80cd004200fc2d183130c5a117c01d88cb0de2028c63d80a7253209e451381b508163b7446d88df1c4e1f9c3ae8fe322de027c2688ae90a96005406ec5130b05033602481670161032e3218a550c81020e17b818117ba253c62b40498092020c4d480b10e66029c8c9862d004200fc26e8125137615ec1f586230b46232c0668285002a1bc484585110195033646585a30c5a1ccc0538313004200fc2a58e630de203e48478d350a221c6c46d8c5f106e1c02041c0b10e66029c02486d1019a152c73180830475033600e862d004200fc4e2885b158e235c39380a30d3a3c82058c049004200fc06c8025016226a407486d1138a217457c953b128226ea058c62d01b20094010803f0fee1dd41898af50e72256ca098fe300562bdc00a40a981b20094010803f28264222047c02b213e0052024c021007e02a40668015009203645778b8d1621012625980a91c0a02a425980cd182a00541cc8021007e1bcc39980a701ba028c63d8e41046a2e9455088db11b2237c2c683fb077e02bc05887e70fe21d742c4862d0c1a06d4024808f27aa116c1e380e70a2a3312073c2831b720c940cb853b0e1a) (ReplayFast.packedGroup 6 0xfc1a487db1aa606841c187e7000e366c152804f210e083c01d839902262ebc470875b117600b4053848f0e8d00b600c80a300ea0bc4010803f07060d245d788e10eb60f341378bf702ee1f6c6a987e7000e366c8438399036a3a7404f819b054a01dc38f803b062e03cc0f184d90c5a422c016802e80e701cc00c80a300ea0bc4010803f06920e0c01d80071b3626ec99188f7175e0ec464b88db11b2238405787f10eb60c9487b81910fb21a9c55640738032028c010803f0106235c03988da810700ec38f80e91cc2023c06c40738032028c03a82f1000e00846cd87e7210e06d43ed8073007e0d241c1803b11ae2e7c470809b0eb64472039c019014601d41788021007e0d241c180071b361bcc1cc8baf0762236c46c88e1077e02bc64b87f100e61d6c87b832501b206440478015090e020a053cbaf11c21d6c178834921ee236c1d880af0706048c2408082813718bc010803f062e078c0cd8d5280eb00ec00c80a3000e008401f8e6d01360f0403a89770c5e2fac4b8802501b21ccc17080a701e20924845409b8032028c003803b12e639b4010803f0706366c04d89770152029c498896b192e236c5f581b5174625c478b8f77202e25e2054c007007625cc01080191b3600ac52f8beb02ca25c203ac0190146001c01d89731cda00841e0862300ea029c498901b11b6237446f89791b0235243ae86d10b1225c42e383eb1d7e19ec7c04075800e00ec4b9802b00ea005204dc007007625cc00c80a3004200fc1c18d9b0de6026c0ae802b002a297c03aceab12e21b4403a8978813700640518007007625cc73688eb004200fc1c18d9b12d6437c64b83b111b2237446f80af0fe235243ae901b0b06188c7b0858912f21b444b88513174e3afc0758772811f008419980f081071d3c3ec40598136200a01dc083007601642ee802d003218bc0ad906d0151020e0418733004200fc01d80590bba00b400c80a30966001c06c8aef004a511c510941312e2233446982f10e2a1f9c3ad8edf0201020e010803f007601642ee802d002a006405180071b36029c07c855117061a9c46d88d911be41b462f87e719221fc43ae861301ba17b43e885eb21ce43241ff831f0e69016601d800700b200b44d78bd3002a144c26b821106aa045454c4059804200fc0038019014600ec02c80a718f6023c06c8f5d1f3202e40ad94d701c623ac4aa874923fe149c291855b0aba0da46ad808281c7008401f80070032028c6cd803b00b2029c63d808f01b23d747cc80b902b6535c31686f306923c7477d90990c46323c00a823b086a18cc46582ad0292038c46d88d911c21f6c3f88bf50eb60a9476c8c1d190e0c9404087ca81c700640518c8f004200fc69a8e4116523f3c22781210a1a0fec5fb88bb10923aec2c090bc817325c4282895b069220240c091ff18b22a2c3ae921d0163048469a408f8032028c0538021007e31ec01d84b3000e366c012944712e223c4178807302561f9440188d9073e040202cc03b003200ac3998f5d015100ee2598019014600ec2ee8029175100ee047803b0b5212cc058801500b2008401f801901460bc41a48383000e366c0398517213e33fc3f288030e2a29dc58f817b06be062c0a881a705a21ed43c48f92816300ac0ad8738811f001c4bc80070032028c010803f0706059c7ae8ba901b225540158015288e145c77b403b8032028c0038021007e00ec4bc81671eba03645d48f99011e255201dc01901460bc4010803f06920e0c269848f000e366c379816701b201cc4018aeb189a22ec0ae802b002a145c55c8715119a231c00580770fb62abc09b8b790da2041c3a389d28033006401d848f016200b400a8513004a03640ad80b909ae3adc3ca854b04b2029a05cc03b004a036400c80b10e6603b2058c775003100ee00c803b01621dd44d740b1817200641868af50c2602c205ccba9003101660b380d8807700ec003861d016201644b840b180321e54015801509a6059c46a80d9045e0de43284059803200ec3ca802b004200fc4ad873301b22bbc0398d148077006400385dd004200fc0538ba912e200b4353801518b2256c2aa84d706c226b200cc0b1003200b460a803b135239ac4d7802d002a1bcc5448aef1a66016201dc0b1003200b400a8513004200fc01d855706aa422c053403b804a03640588019005a00542898733014e3984754401981ee02c4010803f0de6038c00c8123021e057200cc0b101c626a41cc80f7007602c407189a9073223c40038021007e029c39c862d1c821d5c46d88dd11be1a7405c8d811a921d7423f89ad1ec212e400c86231da63ce41b440e38162001c010802501b204941878165014e18b40e483b90eae02e423f80e301ce0bac1fd860308ee0e040b9826b23f600547308ba5050902e61dc81c90c5a0c3c2ce8ab1272a038c05c8d18824b02c43564123aa6e26a207bc0b1000e25c401280d90e66001c7368973016225c4010803f014e0e247208ba711b60fec5d18f07013e039c78b897881cf0c3431687fe8163001c07380b101ee25cc736861d00ea029c7878fdc80eb001c4b98e6d0056005403a807a822f10042438c8482270e2475040f7804200fc05880e701ee20bc5f586130226029c39c816d002a398c72088db11ba317c5d18c911a92085c89686a70cea26ec41f85fb1da6))) (q (q (ReplayFast.packedGroup 6 0x25dc054813d141222fc3ae88bd14d62efc6a489790c2e55744758b8104a61aa410090b102f605fc3a182118a1a083e42486e4833f012401f955d015225dc09e8a09116e20b42438973090625c42458979117e1d7445e8a6b0c2e23ac04f81e907f62e045bd82530d52067c100c58909ca162a0f7c2cf00d1067e0bd81810746067a0f4c4d1175a152c5fc895480d3282445b882d091623043ad88bf0eba22d451d8b430c2e0b4c0dd853900d22a4442481e382fe14642c5406985a606ec60f8068827b04f405441d38b2a1acc55b4143890e3c8a01fc0a9028625e4475804902821bf445e88b5117e35245df8ba10eba44b44b981d303b21a7470f8689007e152c2c185890a2606044b884d512a900fe2cf865b0cb21cc41ec803f2a55076636e86e304e207641ff81d50aa614843b181df018e06047cd943083bf162c91081db8a321d0a0ecc6e304e2088420e84171f363ea40ed41d3828602a40a086fd117e1d7445e8bbf1a9201240ec841d082e074c11086e31f363ea413881db8b12162c2a9854f0a3200220e9c0a90286050437e88bd14d625e40ec8cc312f61a242cf869d2452074a0ecc04912f2050c05481410dfa22d45d0912d12e622fc3ae88bd1a920fec1ff81d91c3e1a240e941d991d61b8c6e981d483af031c2c541d58b123ac406341d3809225e40a180a902821bf445a8ba1225a25cc45f875d0d3a387c50a8ed50996152c2c180552369074606c80e702d2044c243860e80e31b9c03840558b4e0152001c27f0005072e02c951283631b1c23e41a989c6150a08dc4e3023504662718118823b138c08e41a789c610e200ac535002901c637480708017002c48040d78dde035a001c0031039065e2b58ad8831b16fc438414b85fe28e2015c02b0295060e30e8e2e82fb19a42234175801617320b9c311205d003e00787ea82db169c0f4400d801a172a0b5c6ef1f89059e57980ec82cb417c073407f8b3a01fa0afd57701d5056e94180ea82a31df4076414993f202c20a1c9fd0151050617f813d827a25cc0a08142827b0c0c4aa812b05de02f40a494ed0c3e04f40da81c502be1a740a8925102ca0a44535896f0be60fec0ad928d071250d20afc12b027a07140af8167130231bc398416782560c0c4aa82ef017a0524a76813d02be05945359251052225bc0e281b50c3e0e2461b815b0ff225ea0b2c8bd1401057e09581b505de0c0c4aa80bd029253b430f838105ba056c1fd8a01117a29ac471415b8256071417780bd029253b42688c6f1c7e2804a1a8aed002904f6177812b0606255405e814929da04f4175829102a2056c2688d970a96280445a8ac715a224c20adc38102560a4437782ef0606255405e814929da187c1fd840707ba4b34a1a887b12f63954724415187020bbc095830312aa02f40a494ed0d3a4a94268847714024b3445a8ae7286905260e48bb305d61bbc20592a9254a13420a1c12b05de12cc736814312f2052445a8fee829312cc09582ef158e2e840a484bb097e0fec04f82eb17660a4466389310d8e4b320a4c12b05de24340159435126217443924143896628046db88b5013e2b1c5d082eb179e0e044868b6720d105062598e6d025606d40e494ed0c3e100437a88bd116a29aca3c413d817a35ba09dc713014504de30d85ec826b02f469f4007800e1322095c0072145049600389188247001c0ea4121800e19ca08ac0070601044e0038f68821f001c133410d800e19f207fc007274503f6003875481f3001c9bf40f7800e4dba079c007261903c600380fc81db001c47e40eb800e2792074c0070631039e003899081c7001c4f540dd800e137a06cc007138102e600384e08163001c4d940a9800e25f2053c00712cd028e00389de8137001c318408f800e275a041c00713e501ee0c0943e80eb31bc880873080d320b4245806880e7189464440718b26043202cc007250a03fc4c8403f94ca082c21982ac8077001c6488b270dee29e2017c1d303b2073a016c0070e7900a61b685c8804b001c39d40218c32405200ccfcd0db9001e01d801901461bcc016815d000e008439980d9004a26a4368802913790086003803b004200fc00c86f3005a057403a834901460e0c4ae80591c59001e00c80a300ea0bc4010803f005e1f9c00386f3005a057401580150706366c366848705aa02bc039807112c61ccc06c8517112e2ccc22487d080e301cc010803f0032028c1c1807505e200bc3f38e5f0de600b40ae802b002a121c003803b1b3601ec3e885e700e20d5203dc399108501ce010803f0032028c1c1807505e200bc3f38e5f036a1bcc016815d0056005424383991746001c6cd862d146500be010803f0de600b40ae802b002a01d41a488cd157201ea016c019014601d4010803f06920e0c01d80071b3600b43f988db064a4d4469a81ed0c5a1a7420a844f0b460f74330402d80ea006405182f1004200fc1a48383007600b401785510ab601cc4ae8e2d151602c2039c03b005e03a406c871f1cc215742ad8551005a00640518021007e0e0c3f3807505e2001c6cd83490fb60a940278e9d019205b42da8f93135220fc3c58ed928cd00be0168019014601d417880070042366c3f3803f1d3a01cc1a487db1aa606841c182a5009e083c46b88e115161d6c76f8f930aca1e2a016c07500e6006405182f10042) (ReplayFast.packedGroup 6 0x92e0418d950dfa22dc5a188bf0eba0a0c2db9155046e080211ac28301d6028c1c1869f14dd08860d592e7003a2d8c1ef86f1041f0abc3d5420b8c6600dc076864109ce190a0e9c59d1a5506b610586c50cb505866ed853a80fb03b4286812100fa12da0a9c4830dea144c5e640e39fde2afc00940978b4a102c1f1406dab86303a01bc20f01c601b4047824102ba0984075823501461a7c33485950092092c3318037113a226c45188a5174622143ae875b225a036404b82650cd219ac0768663014e06045318e990b12144428c86490aa6153c38e84b703be0d1c286824d07a1025e1308235014609040ae80490cc601b4047824b041e038c075866b0cd200dc44e88a50eb6228c3ae8c911b02187407680e705be074c0ad809702a60584054812b07aa2ffc1ad817882a703b40ad83e50b16107c2c485190441025e11a80a30c3a198c036808f049609040ae820f01c603ac335866904c200dc44e8c9101da039c16f81d302b60124451875d0b12154c0ef403781d6028c34f8595009204ec08b828507ea00dc75a85a11b6606b42ec403782c202a407380a30c3a012407580ed014e060404b8cc310fe22043ae875b0b1616245fb85110a32152c2a9854f006d025e0b080a7030202a407380a3009203b41ff815302d204bc0d68db30e3a12bc1b8809682c3129c0d782630951054e1a48383118a058477b815303b50a161fa85a104cd09ae2c484e9064d099e2ec8c7f035a36cc38e8377095d09961368eb884c303ac11a80a304820574024824b019d022e42e889b1d2a022a067c0b10c3a144c241869f01da001c6f9885d1136033a08bc125022e036211ac06d011e198c12f823481cb4b64072425f8b3a18ac50683d70ba508d6120815d041e038c11a806d011e167412580eb0cc6039c315825b074204ac12f86630c5602a42ce85d302d20e0c1f285d5033619a43358349169a354c36d87dd16922efc401841f1f520f3a12fc62b0b3a174c12d91f70e3a114c0d880351c16457212dc59d0c56462212cc015225a0364129c4d51a4100c60fe8030849310ec1248ed684a30d1c1ae871d01c5092e0368daf011d09260f692730679091e1d3925084831c7c012423d8cd619a425b423b9156378c25a422f86da2c6cae1949282b705fc0bd833881730db41478c4281330414296406d8b5208ba01fc03f00ea009c1468083044e026405c830500d902e611786fd18a2056c4b04099845e020c14683070dea01b60418d95009222dc45e88b514d62e84889809f0fde0ba417381b5259a0e9c22d806d1f165592036cba1222620ac2a684870cca19ec33c882d134201b46bb8f5b120600c203ac027186200fc013802d0cc60124ad580750d9e11b423980b9047602646d994b107e2116204cc66306e6026211dc22f01061bd445b88bf15a61d746f48b910a26241205cc72d1a0d01d6ad5822f18de020c024807519ba3ae40da8de91d6622dc45e8ad314d62e4442840758cc60c1404c871b22a602e404d801d05764a6425783d700e902e614686f107be02e48864099860a0a3438e9433057e29c40d58db30131056e332815a846f1994ac442218aa6002201fc221004e00fc331823700fe08d496c804913aa188411386f5116a2e846609112846f009c11092cd0d8e116c0248665167a230c086809f11ee08dc20689ba846f153488988451746352442f858902f6034a11ac0eb0cc6199403f808e845f03ac332808e844f26fc33289ba84434a7401340e5a562402439891fd01ca0ab2107c66701d500fe2928027804e198c024820f12f602a40a088eb0df222f445f8b271a921d7401f82179d6208467b08220807f02a402480270cc6050437c88bf0eba22f45df8d49041e25ec01f85dd11d6154c2a7854d0c4e085a013c20f12f602a40a0803f0bba23ac02486270dfa22f445f8b271a922efc3ae82111d622d3c2c48f610a26060411086650cd612f40138761101e006c1f74221926a1a8c00942118152189c37e88bf0eba22f45df8d4911d6154c2a7854d0422085e99088ad01b61d7c290881103b6298c00d840483b714540ed42118a9e154c05486270dfa23043ad88bf0eba22f46a4839312fe23ac069858b03be457a069c66b0cd205fc51a84bd01a5083e0548141007e177447580490e3e18cc31386fd116e22fc4608ad30eba1d6c0168709041e152c2a9854f1cda4bcc1c082130cc6475c10889710a262e4436a858b02fe28f2108c03f0b464d3c35e86f1042214444d38f328427189c37e88bd1a924c8400982711015084632d871d269e425a107c02d0152050431386fd117e1d7401f86bd0c6617744758049169e16242888513030225c44aa81d712e613544f18a150951075e31386fd117e1d742c4817b169e14447b080491d6223043ad88b5174222f46a4871f22560ff40cfc7730e96202c12a91d4827b075c99040bf82f6154c2c3403f833e00fc4bb80a9027a2824460875b117e1d7445e8bbf1a9225e430b955d11d601240ec869d0d521aac0f4854b0aa61cc435c850d07021edc05f81290dae1adc63141298252083a0f4c58903aa3d840bd8210833f00fc4bb80a9027a282445f875d116a28ec45e8bbf1a9222dc4bc86172aba01244168483090e25c44b9819f04260fec0f4848712e623ac0ec82010bd2060416b8955017a25b2109c049007e)) (q (ReplayFast.packedGroup 6 0x445a8a3b1a3e25644b089631b4607bc5eb404d8a7a0054026840b09422d8a05cc10d0dfa22fc3ae80dd095a4ca4a3d81a4812b00a46d99555012600a4251904d094e14f46d98015009a026c110409380be008401484a7021a1bf445f875d002a14442c1854d1225013604b81a7009a11c46ac40358a7a03d46d940298052009404995ab0069024e97480fd00523d2438e8663021a017c010802525d21bf445b8b431dea22d45d080490c660f94049809524c226f42a681d6812b26ec89689d281270f5c1ec93591e2500d602494ef012a44840f384af07ae030c946804b030a04740a3402980be0084014871d021a198c01a828d13de1bf445f875d01261bc43cf83db095e02e494f8c65033650ca05cc663021a0a343cf86f10a9601dc37e88bf167e27bca19819b07be31942688961196652ba049c28d0de20f6c07e4035804a1c74014810d08d6012402f80210172024c97486fd116a28ec08c83e501ee0f5c5b180b3094a092c01a872b0216134208cc66325d212bc08c809b0356152c00e816b0de20ad4107416b803a05ac02583df1a1106ae08686fd116e2d0c77a88bf0eba4d1494f81ab088227c20d5c6fd117e1d7445e8d49164e084208cc049012e11340d393692011024e012871d0052012402f80210232024c07e845505821a5a08cc663021a1bf445f8b3f03ce01dc0e5811907ca03f208cc10d0dfa22fc3ae88b7168627c4079854d268902e6012802908d61c7414780b925d21bc400e85a507b6026c257811902d705ac15c91a88233012402581191bc505ae71481cd03c902e6147871d0052017c0108d2d021a1bf445f8b3f116e2d0c147866303ce01dc0e5879f244a03f202fc05f2b56017c05c957d1b65058e81a836d0d1e0fdc2d08939095d02e601b80eb00be02e40498f9101b2206449780a28173017c0128029021a24bc156405f817200a4012805f1436024c7c880d902c60dcc38c84af02d601242578a5707ca028c8968f7d1a8d058e38e86630092024c7c880d9090e049404780e701da04349ac84af07ca0f641eb8f130146163c602840120761aa420d8fa080bf02e401280290042017c2888db30e361c5c0738049014e378406c912102d20e0c0c0801d14c6219c3ad83d304de06ac11f820718de058c9798d590816365a0b1c09b29ea079202fc0b9004a00a40109121009205a407383830246029c0c0805f068e08e41e7405f8246039ca77871d012a198c25783e507b20f5c78984ab0146037402f854b09a2030e80381630181017e086858900be217c3f38d8104ea0b4a05cc0b91b66030c0aec093058102e6120815d0052044c01b80eb004211ac061804925d203642438125011e039c076810d1032028c05c869d0d4a1a8c135834706da40d4091816908760e0c10f8105020614b43a191450f2109ae049871d006b12bc2d2845507ae00d461092468173121c07686dd13b6227444d851918be2e8c44283f9019605a42dc819b0171030e120815d0092039c053818101860364092848718ed08e640188090fe21d741358ef6818709040ae80a701d6012401b8029011e043412682a90d3a1694378828f08164fe4637928d206e1cc202fc10d1bfe1b72014c4a706ca16840148095160e52c438e83f71271008611c805f055608e417780210186017c012828d0de216842c68033052a01d4072810d05624a5413b816f0336319418189608563017c010801d004a0bbc14686f10b42039404d82e2855714f406e8b0883cf03742554059812601620e2c01d013605bc0f381c522a508e6010828d05de40d415f82bd012a5392061c0c300bf024c01089ef00be3bca061c021051a0bbcabe80c3206a00d404a82be8187008411c82ef004255f46d98b210186027c14682ab0e3a113422880250de20b9c1ef847a855b093402442ab86da0ddc17780211642030c04f8b3d2afa0a3404f82e721fe05be00e809b03d5030e010828d004a0124086957d1b661bc4061809325ce169425780d901460f94243946281870084012810d00920a3406180e51ace0932061c021051a1bc42c6810d0092036424380c3036a444407840c385de008414682e905ca05bc0614239851a0bbc9b982bf00bf08e481a8db300b30fc42574021855a0084120815c80430ab4010805925ce036404982c11b6612bc1f282bb05560124732810d108a2e8c6a48bbf10be351c02f80a28043016404982c11b6612bc01083f120690086155805925ce024c1608db3095e0f6415d82ef05621c7422a83d704820ab401a815d011e039c06c80490592121c59580211e26028a160c37313d1017e02490910b1214442e384af0cc6017c01b42ad8482016497382bb05560ab417c88bd116a22fc593899511da35245d0875d00920e44758815f24be084215dc12505f21e0a158c36d230d0ab617c8e7b13150aae4a48058850b163c3548ab683bb174c2ec861303360772131c5530a59093e1c5824e84c30bfc460875b11760daa004c08300921bf445b8b430011086e2a9821a801300244ee89d30cca2a7a004c0830dfa22f45df8417083e22fc59f80010eba35246ca81d907fe1a7c7c586ab03d2562499491d324c2154c91085191e3e0022126c0eb006e028c053869f0dba226c45188850eba3a6471d424b81061bf445e88bf1a922efc59f875d0002092c4e98f8b03b1) (ReplayFast.packedGroup 6 0x382a06fc10d0dee22dc5a18b5d11821d6c45f875d117a29ac5df8d4916922c9c6ca814b0172037c0ec82850d561a7c0f4815b131e154c07a858a81bf27744c68665181a09ec108813d09ca20b2004c0af004a00540a080fd1f6200241f4810d0dee22dc5a18b5d117e1d7445e8d49164e0124077854b0aa6153c06f928a81fb009400a8141015e017c013810d0dee22dc5a18b5d117e1d7445e8a6b177e352402480fd016626344ab8b6303b20a140c083fb0d5607a41008193043503f637b88b716922d0c0a588bf0eba22f4535827b01fa163c14282050172056c100915481fb1bdc460875b117e1d7472989630aa6153c0c08a6317ba08b428c894a815f00540a08025021a1bdc460875b117e1d7445e8bbf116e2d2402f8027009203cc057898b27c203dc26a8cd30a9632a42c48eb10a2212ac254807707ca0a9c539841f04463ea207bc8f719664a7c48280930aa6145407ac51902f102be012805f015e03ce14880e4815f017c01280af01831af4532840b255e071c637910d09aa3562057c015004a009c0b38141021a1bdc45f875d117a3524593805f009202bc26a8cd30a96030437b88b7169209ec08888bf0eba22f45df8ca90b123ac42888eb507ca3e02060c98f24be085a057c167021a1bdc45f875d116a28ec45e8d49015e16449a280c1131d02be024810d02ce02bc37b88bf0eba22d451d88bd1a9222dc5a18b27017203bc060898f12ae34740c0820081df4d143328210818301242a585530a9e030439880df8d3a038c371823703bd03061c08e0b17e60bd2057c10d0dee22fc3ae88b716922d0c374827b04fe0a044ab80b90296298c28c890080bf009400a80270092043402f80ed011e036409280c1014602bc06bc2ef025603c40e740c1890e44b4200858f1a7615e44208d610a2a2d0c35586a91486056a057c1250182012406c8487011e03b4073827b01ae217c43088670fce2e8c3e890131a921d6c8638e65097602bc1fe85db0a7204841278ded0251035e13d85dd0092121c04780ed0e3e123c75890911ec21624288817b0302035c31980ef07fa037c3f487e71a9220140cf40ef890e383464288451a922efc20b841d0b5a1dac37240df84f6012424383fb07fa45240da91770386093c1de80af0bb62c3c03240d79ec203b401b81130fa205c464240b98cf230d202fc01502820094086805f017223dc06289ba817300540128141021a1bdc45b805f117e1d7445e8a6b177e35245a48b43004e012405c8b5d018a26f4758858902960a140ec86ab02b5031602486f7117e1d7406188b51742444c89588bd1a92050c04a40b9817203062d28c7e8173009400a8141021a1bdc45b805f117e1d7445e8d4910562d245a1831b004e01242478167018202e44e289871d6232a42c4814b019209ec1c6838b000614641de83c303d212dc2608a730dc611843ce86c1021213f205cc5dd0dee22fc3ae88b5174222f46a480490172030e0bf8519176903060b386f711821d6c45f875d116a2e8445e8d490092123c45d80c1130e3ac4654858904c214441a383c90e3a198c99040c18bba02e602491132256059c04ac0491d6216240eb83fd0ee60534069405f802a0504012810d0dee22fc3ae88bd177e352445b8b491686230418d80270092152c2a685530a9e23cc4dd814b00be19d44de81d90d3a1ae4ab886ab25161f1c2908783040609ec416848b0d820e8c0d0877e80bf01242a689bb0a96043405c878300be0e0497980950e61017e37b88c10eb622ec02f40b9850e4a2c04ac9bf0d3a131a02fc6f7116e2d245a189bb029622d451d804904f645dc0da809500be4bca04ac9bb11e61bdc45a8a3b116e2d0c4df80f3044e34741f482430916240202fd1490812382a02cc4250241014e29081a10d8100861ec83db0cbd005600a90350a7a016400a90350a7a058c1b6805f0042014c1468025012a56ac072800907ca12bc1bb82b70389025600a82ab2069024e2a7858880a700541b680250042017c1a390350a7a058c049805301be043437e88bf167e0004460875b0eba01240c083d5161202cc1c68a630b12153c0ed4053821a10ec58480b30dfa22fc59f800111821d6c45a8a3b117a29ac5df83cd079e09cc0c080c719663ea44ac8285083a397c4b183fb00a5024e00a90350a7a058c1b6805f004210ec1a380951f56037c08686fd11821d6c1a38fbf03020f541378b7722fe066c1f284af056e024c0b74095821a1bf445f8b3f000223043ad83cd079e09cc1389589196630340ad409385662b82026c58f070601a2025c049034e11c4239933480530e8c1694015805236cc0ae8014806b1bac27d4015809a56ac04980210052017c2538025021a1bf429f8187003a01346d9868d002a144401a8bb70dde09e408d80b9012a026c060804b039a3a3445a8a3b0456197c32d83d9086212b404f80b305aa2d5406f40c18dde030464c92bd040e491204ac6bd012902e606e80c5095a10c450a40938052129c00e804d0946169c62480930de203bc5b182af0816026c3d540958816035a026c0291b66057401484a7004a0434288805f00420a5437e88bf0eba0254026828d007e1e7c161819b18ca2412026c095005200942538db3002a144402f8021052a00d45db82790172013400480c307ca02cc25640c39b2a043437e88bf167e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9436e83c30d46076c2c340e181d600dc09280ed079a1b7435181d48133006400a8025004e00240b4805310063b7c3f283490092039c1c18e2d079a22ec0538dad04e205a407383830692023c076803701d602643ee87d714c2222455780cb01f21a8c36c8107031a14b204cc5dd02d20d2413e808f054a0a8c03b81a10132435c1ed8d5c813305a4073838301da074402787d880a7177400a8025004e00640048169069209f40478b4316921fc441588850546068c0d0805325b603c401c8113013100e696d86bd0b46038401c9148819307b416d40998092036424381251eb6023c076803701d6019c086806480cf00f435280ca80cb03ac7ad80ed00ca041c6438a1f01990196075803701da082c0ac818d0d46026427e4053802a00940138019011e00240b4827d06922d2415181a103461fc402480ed01ce0e0c07c832503da014c2c68113230216c435e870d0cc2145421087ae80a71fc400a8025004e006400481690692012413e80e7070603e45a4808f01da123c4168103020e0e0c1a484f109da01947b18fa3193500660048015004a009c024848f02820064029899d13a609f41a480830dee29cc45b88bd116a22fc4608b490fe235245358a3b17421d743ad8bef1dbe032407780f7183e304c1128219070a0604033832b0a161e1c7f240f797de01dc1a4804901ee1124927896109aa02f472d40f793761534793844881df3b7c1a4827d11ee495c55e848b01de1b0404e8521044a019a077c487137606240c585f106560fec27884ed197624a204ec539013903264ce8b4917de09f447b8fab1316032460e804f089103261a4827d16921fc44168bef054a321c192848b09e2040c276818b190215cc3c394d880bf09f4360870d0f920d44260405380a6006400a8141001200940138049091e032431980830dee22dc45a88bf16862d243f88ba10eba2d7407b827d069203bc08882a50b26163c02f8107249e018c643896322260e04963867481ef005401280270012050400c80830dee22dc5a18b5d117e1d7445e8a6b177e35245a4899f029603da074c58f01d103de2c7804901d3076435580fc8193009c6ca80e9116e2d2455580c901df009c1a4827d0092123c5a4882d17de0a9424581a10d8215cc3c380f701d20d2445f88c10eba1d6c76f83cf070a024c29040c9933e185c37b88bd1a922684332869f002503062a48e5080a7002400a8d9b0032050401280270092123c077863301061bdc45b88bd116a22fc4608b4316921fc45358a3b0eba1d6c5ae811100a620b424580c10092260c085899e80a7163c4cf898d145a515c1a480c91176014a085c1bd01fb02e4142802081eb1b043e440ef801200546cd80190282009401380ef01d222dc5a48aab16920124245848f117e1d7407a834917de0a940d085730f0e080407bc17f107503d64d0899f0cca038e34f80e281df365441688b701d3020c37b40c58aea166a00cc0250032002406280dfa5b6168c35e80e114ae00e426d405f8df615d43c087cd00be5092062c019002a00246d640c186922fbc53981a10d8214e43e48781284a13c42768c811fc902be0c08bdd0126037a02fc70d045a3f9200cc5dd002a05040048025004e0124247801925b6366c02f88f7133a3eac4ea898b06921be404688b70dce1fc40208156811b0d2437c88b7116a22fc1db826116921fc434a8a3b0eba39741528c0300c60e5202fc0270092123c0a086f91b36017c24588b716922aac460875b117e1d7445e8d49013626844c78fbf0692023204dc62116ee303433281a101b61b04290855303d1023645d8e2d00c9017e37c88b716922aac460875b0fe234744d0898f1f7e0d2445d8e2d00a7321c08380648033002400a8141004a009c024848f00321be445b8b49155622fc3ae88b5174226ec4ce854d0186121c13e8bef06925344152818f1e4e14e43c08bf90119006600a8009004a009c02480530c420062029c1410df222dc5a48aab11821d6c4cc94c31dce26fc5f78edf069220b412b8c0d00a5006600a81410012009401386f90092153445b8b491556031200bc0490a9a0312004c02500be006400b8008804713542658363142900860ad858b0b121464057401d840a29b40de4009804a017c00c802301360024051810d011e03b400a8027009200740538fb101d2060407380c110d621cc43a8a950eba1d6c1428a630042162428a855302f1030604780c10cc61eac92981b3028a0734ad88269075d0306051858f0bee16e2011c0f3018100660048025021a023c076805f063600540138049006e03ac08980230146093434f82650dba006409580e7113a226c6a481a3034209ec3d987e7110a1b040de86430f9207fa011c009004a023c00a80eb022600dc086805f01de135401186c9038e4aba077c0f3004e03b4024801d014e03a40c082a90d3a1a8c53280ef10e62d0c3ae889b14c61624372855303b503be02482a90d461a940c080b90b7219c40cd80df10c23524372826f03c207ac0e3860118de342206fc0210b1202be25e826280130024012810d002a050437b88b7168602bc5ae88c10eb622fc3ae88bd177e352402f80270092274c0ec8f8b002e03dc8a040218a324202004c0af002a050402f8025004e0124004801704a6037a00bc4d513c62e6c6d9853f0e36082400b802102da) (ReplayFast.packedGroup 6 0xbe40cd8009132e0e0c14180690486055a004c001004a0db414790ed057a002445793bf205200cc188806c8013000400440a98c423baa050c28301de0c9c08387d881332b4c78a84832016243c046409582fe0d341e74093811a00e43d0408d89062b4c04640919686017c3388ad30b222fd4303882d0502003c24e829d261d0236415849b02123fda03ec27b214d017e337805e80f353ec9e2406782ce23aa032c6f514060592030d1731d7e12da02fc671096d016e241851f2755008e296850d097a21241f68e4a80130db414790ed057a0c44004401785f2368a00ac483141223043ad88b715a6004c4258791079e147c0938ece8027120c7374009ab863862000c009002e1a142cf80130012005c01280150002008c6d6403b8d0a04c2011c59f0d0a04c401183f502da0184033935f1e9210b493940238146012405480d9024a121c5e78d3b108221142888b49177e09446a383e50ba617640cd802f025629642574017800200940248015015200dc075801702d20d2402d80a30c3a165434f86dd11361fc444280b91ad638ec911805f084607ec0fb81fd02fe1464081807d0265005e0128049000203ac01b8009002a02a4076831b00b6028c30e88190d3e093436e80d9113a226c26a8ba3110a3c649118db304b2085409580e7007609ec0dd902301ea3f1a009c3f504cd00060008015004a009c0a0800900ca1a142cf80170c4e1bdc45b8b491b3e004c3788023069208ca011c59f0c4e1bdc45b8b49155622fc3ae88bd177e35243428049133e076434e86590a520f742a58b4f0b1214440c081bf00462562009c6270dee22dc5a48aab11821d6c45a8ba10fe2012403c834917de02e4077819b1e860f9437b88c10eb622fc3ae88bd177e0124009841f082e26f41ff80df04b901e65f1899e80cb000400a8025004e01240a08009002e189c37b88b7117a22fc5a48d49177e1d74555806504fa0d245f78a73033601dc09786911b662b22032c627133e268400cc69f03b1005e00b801880830e0c1a486f9011a22dc45f83b704c2122c3f8875d1cba01041ca40198012167437882791fde002400c88b7169200242ce8015004a009c0a0871d068e0a641514017801216740008015004a1bc400b92db0525005e3488db3160e2b2404880dd1e31004e31380168003002400a8025028201e43138009002a0504012802700b6000437c80651b66085428888bd1a9222d45d088bf0eba004c51d8bbf0092024c04a815103b232a434e869f0a964a2c398898f26520e0426a8f371805025637c88bf0eba22d451d88bd1a92012447c89dd1952298c74a858b0a96154c4b180d309aa3adc99084cd131a0f0c04f8c028127024c47989bd137e19a445981d880cb1c741a3927307ee12bc03b85a103b9004e02480c300c90006583811f0e321a4438b8663004e1be445b88bd116a22fc5a48d4917421d74032809307ea12bc2548eb500ee3d4c5b483430b4202cc13c8b870336175c309802715c61be445b8b49095e01dc2548eb51ea62da40598b87044622fc59f80010eba22d451d88bd1a92012400981bd03061da428a802080271be445f875d117a352445b88f913ba004c06d93210d4609cc0ea80210aa6108c28a87af0a421da41f2803915c501963138064812726f423489be80cb01242a6912d222644ac47c809480b7002402d802500121c5c583868f00c901e601380670b3e1a1438e834724e60fdc257807703b9019e6d983f51da9019602483f503623c6425781a70122025c06e405580f2028406a403984fe1db200cc25b1b6500260328019011e00e4051858f002a0094013800902d20d2413e804901da020c02a82fd014e099406c8125090e20b43e987d10f6621e444d88290fe629847ad80b91486019c1c286ab037203e4769870c80cf163c243882d10f2026202fc0ed006e03ac34f80ca80ab006401c808300ca00540128027001205a41a4808f0092019c060805f1006217476f809309aa3ae465d89e306c60f7c1ee823100a9024e053818101da024c06fc18114c6076c1ea405f804a019c00a80270032023c00481690072020c051834904fa2d2415181a100bd02e60828d8480bf00540138b4314861fc4319858f04fa0124076882d0172017a060c0a30b1e0d2413e80ed01b20494243882d0fa61ecc40188791052298476f80ef1eb6290c04cc0990cf2212425e850d0d72100c5c040998b1e1f4c414882d11363f5472c86e503b61d0c21e84f480cf006401c808300ca023c051858f002a0094013800902d2012401b80eb0d3e019c132824c80cf028c13e80ed01b204942438fc70fa61f444018829110e3b7c7ad80ca80cb006401c8015004a009c0048169009204ac0738dad01d600dc1c1808f0146163c1a4827d01da020c11a801d0d3e06ec032880311363b7c1e688bb1cb23b4c3a140658fe222144168d6b018100e600a8025004e00640048169009200e409592db01b20494243810d01be014e04780370226014c42e889b0b8e1622029c0eb006e03b45a187f1105622142dc86711eb6019c0d08064807300940048019002a014c4208039022636b496d812501b2177402480f122920fec70640398032005401280270012014c401889b10ba02640b492db0bba0124078803901c103be1c28fe081c30d2476f810d01d600dc09280ed01c2)) (q (ReplayFast.packedGroup 6 0x50401280270092000447889b1135a006437c88bd117e35243ae809a806700240a08025004e012438f8001194a00640198ee702821be463488be80671be445b88bf105a1d7413d92ed130d00664d88985135a164403e401783460d64022400980322c84004401187ca04b2004c009004a00cc00c80110b3e1a1400b80a301ce05a41c18049024600040588513090606bc7a183d907ca197c32c849903da1a74419883915a62abc6a4885d064a21f438940338012005c0518025009200440918001019e03aa00bc019002e1a1403f40178012009400c8049000202c428980170096000400480b1004a00640248ad310ba144c0b98a63014d00460048019051e00440518b05001200dc07585950d3e0094024828f06da000400480b10032144c24181af078a43b403b95c3093622ac8b088328033005c0128001001202c414a808f00320a3407280750092144c0518483178d00c641b8770803300940248001001202c4289808f090600c40518019024655fa00cd121003100c60048025000202c400c8ceb00530124289808f021e04345c8857110722b4c41b8bbf10ba3aec20f858b07f63ea4789867908421eb200cc00901d60094024800101620064047401f8a9e098a00ccb9115b6249a00bc001001202c4012804901b200640928513002e54f46b2807705e6028a00cc00901b2009402480010162005c00c868500fe17d40514019804a012400480170032048c075801f0146165408b401f8012009402480d9002e000405885130906039c0928d0102e6029a00cc009004a012400080b10a26120c07380d9024a3404053836d051e0f1200bc009011e00240128049000202c475580d88013002459080250092005c24180090032007c17086130a2634f41f281af1e85007e0128049002e120c00480190d0a0db414788af13f6144400f40178002009400480190d0a01fc2cf804911e226140a489af05f2283c45e88b5117e35245df8a3b0eba33dc4cb8017035e3d0c1f284170bd2076200ccfef007e00cc01280490052006445b88bd116a22fc4608d49177e28ec3ae875b09062b4c24d8a9d0062263c0af89a11f7e27745618e951b46013c1d1403189062b4c54e806505f200c2032c065131900c601880658d3e186c0ec4031933e515c00b80950061007e00f8ece809700440128049090612641f29011012e012c347844b010a1c7201fc02900120094024836d051e27ec865807700dd00ce0128009005200640248033116e05cc2ff403389062b4c9758498805300640128009009200044d8898505f21be445b88bd116a22fc5358a3b167e1d740148033135e00fc7e3848b009b26bc4d888f102923a5452480bf074500fe00089af04f20a0c4cb836d0292292416681af078a43b403d895a8067009400089850b3a00444cb8da317ae06d404f840b09a218443648c6e80630a0c442882b0fe21a5441680a1069600c408381050e1a0c840ac8669112500c627d863f065900a617c86f9117e1d7405d4019804a01242898009004a000402488f11362261417c86f9116e22f445a88bf118235245df8a3b0eba1d6c0148149003226ba014c82b0fe200040128049130a0be428a88f10bba00444cb94130506368c01484e509da13ac1918031065900a6012804905061fc417c869501420d2c425870d0f7e0cb40fd81c080230a3c8084009801256ac01280090c6601240008011006623dc4d6898b1f56267403284830a260be414188b7116a22fc865882d14761d740278e5f15863a540148195018900ce00880250012000401f8033004a01242418072807f00440128009009200042898033852a01244788047130a265c37a82f9050622d40268a3b174226bc00b81b522920fec895840b135100a63748028802b144c0d24011a24200260128001001200441468295009200fc00a88f7135a27544ce851309063acc45b88bd117e35243ae8033105a365407281a48067144c74a828b051214ec015c62700d1005614a803f051a012400a8eb3116e2d0c310815300ee4ef40cd80a8802b00fc38f89b1008e265c00a8ca501ca038c4d740158dea22f46a480db117e1d7445a8c0d11e2012468e8d77051615942968553225d0046146802500020db41d3802b045d002601280490002002447b89ad13aa262c03284830a260be445b88bd116a22fc4608ecf0fe220ac44286951a9228ec3ae875b15863a540088fab133a025472f804f05063f1c05085650a720d2c296823d02b21a940fd8644802301242898e9515860be42418ecf00ee275447b836d051e43b411d80fb09f6108c313813d01a6162a004c0250092188437a88bf0eba22d451d88bd1a9222dc569800909062a74008831b1aee144c74a8033131e057c7df8ac30506005484190950a5900ce31084830a263a543328d1d051614ec0344011804a012431086f5116e2b4c0048a9d0026120c45f875d116a28ec45e8d49105600cc4c7815f1342054c561851306da0a3c03b8e9521da08ec07d84fb0852209c41180d10022420c84a4033804a012431086f5116e2b4c0048a9d090622fc3ae88bd1a922d0c45a8b770cca16cc0198983181a15bc034c0db15861482019c025009200242418d1d04f22ddc0cd836d21da27dc03b90ca801300040128049052a188437a88b5147622dc5a188f1136237a44c2859116ee) (ReplayFast.packedGroup 6 0x124009858304f61be4460875b116a28ec45e8d490a2a076c0bc8d5f0dc619ac70a815a80271b9c024854b09de4274398850d0d3a08f4320400d930a09ec17f86f9116e23c445a8a3b0bba1a54006803d071a224416980ab0fb1003613d88f10082189c37c88b704f620b445f875d117a35245a480130a9e39743518589204e1b8c00683c90545004e37c88b704f620b445f875d117a35244158013002a13d42c284230c7618dc06386de802b1be445e8d4903b6357c31a86e2802709ec37c88c10eb622d451d88bd1a9222dc5a48013213a00541ac8f1f0545005637c88bf0eba22dc415852d0a1a222c596823d0b16357c7dc83c914e5004e28a858102f1003e0c0805517ba159400f85888007000c04780150146009402480010162144c0418013001e205442e803f0b15003e00180250012009c00780010092023c00a80a30b1e02c4289848315a6126c14b882c801f000401280490012009c001808f002a020c00782c70162144c241871f002e200c420885d10f2226c5618e95003200740bf88bb06b6012c1ea827d0d61007602485131d2a2b0c051801301da00743a18023097a1ae409d40138cf20fb440d80128047290c0d183591b2500760248e9504fa05a463e827901da1a746398ed3036a1d0c89286df193200da00cc0490a26036409280c120c6444c0b480a7013e0a441d3921e802f009400080490012009c001808f002a020c00780a30162144c24180ed16862b4c5a48a4300b6004c78a84990982207c35a8039006e0a8c1a48fb102d1003e05180b10a26120c07680e7025609ec00e804b001e21745618e950a1a005c25b802315b6004a00bca43159a005a007c0b1090609ec025801d0b1e03b45a18ad3000e065c40f8a431e2a12641a48849001e1ad43e281bb04061e9200ac0250092000400180b10906002401385dd002a035c095816925b60494086802900a500560128003000200240138049016200543f2885d1136006496d80678a26017e84880d88033012405885130906039c13d804b021a0062025c08906b62b6200cc0e7009202c42898e951586006201fc3eb0ae23e0200cc27b0bba023c07680490e3e0064319804f1da61d2a00cc27b0906023c076803701d6044c84a850d0f9e21ac02f40158092023c5698b908007009400481410032012c0018027007e005437c405d890615345e74015917a352402488b715a62a7402d89d3117e1d7456185131dde120c24c80831d2a019402e801480cb165c2b286b900c501760248ad31d462584241882d24ae09e4123899c807f012c00481410032009401380490df222dc569805b090622fc3ae8b490106144c8658ac31dde126435a8bef00ba0194088803e80cb2b4c24185130026016c54e882b007202643d088230a9e07d202ecad300b62a74048404b8002009400480270282006437c88b7117a352453588bf0eba26b40248b43177e23c44d786171692052c0744019800600240a080250092006402586f9117e1d7497692db1375012e00c8001004a000c00481410096009a01fc6f9116e2b4c02d8b43007e402c8aa8281001e16ba025c04700921be445b8ad300b6004c54e8b491686052c25b851321963bbc24c873f0df631aa00cc001004a000c02380191359011e38f92db1949006600080090282009437c88b51742012400c81c922920fec89589a925b24ac49794019804e26c42c88d1d29a209e44cb80e5074e07243f6829f1715000e00480250002000c00c4033917e1d7445e8d49097a007c35c858700661b8a001c141004e012437c8067116e22d445f8a3b0eba000c023848300964f844c589d30a262b0c74a81bd1dde14842f1882c8097011c241804a808f020c37c88bf0eba22f45358bbf1a9222dc5a48b43130a26b44d7801701d100ce1e183c904c1000e0a086f911821d6c45f875d117a352445b882b16922d0c45a8067004e012438f85dd0d7a168c0198483130a26b4023800302fe146445d805d0b09000e24584830dd61b9c51d863300ca3a540018ed30b06154c0274003802e28ec25b84bd0a721a84127800303420294034824280cb005c24186e709ca13b427594ad019a02bc0014033804e012438f8065006501a6331865b1d2a07b428681b70ef501960a085dd0df222dc569805b117e1d7445a8a3b117a019c319804b27c2262c2898ac309323a54027810d1a92018e7cd874a809f3854405404b8df222dc5a48b43201600fc416827b02ca144c0a58198802b22fc3ae8014807f1ba437c88b716922b4c0098111201605d415385ab016d00ce0a08067130a26b4023802704f61be445b882d0092009c37c88bf0eba1af438f81e30df222d451d8ba1117e1d7445b8b4904f6044401989a911821d6c45e8bbf009600fc2a98eb080971be445a8a3b174222fc3ae88b7169209ec088803313521774460875b117a2efc319803f0cf23974109403f84f6044425b84c1015e1bec3b1803f00c6070c0da92ae807f2e1c00d85b1083d00ce2a690c701863ac40384019804a012401980190966002401381410df2019c45b8ad300b600fc37c88bf0eba22d451d88b715a6120c02589d51316144c8658ea315861a5474a8eef0a761594290878b1f260912025c6f9116e120c4168b4915a6164c009811102ea432a01fc6f9116e019c9f0827b02ca02444c740198012))) (q (q (ReplayFast.packedGroup 6 0x1600680090256002c07380190fca217444d800b004a012400080b10a263a545618009004e03b401180050026028c1d1858b077a45da011c00b004a012400080b10a26000c00480270d0a007c78a883d0fc2452c0cd8f431d4e184c2c583c900661b8a00fc00b004a012400080b10a263a545618009004e09ec00980a3037a048200cc003004a0024013800b001a1a141ac831b0b3e18cc02480010162120c073827b0256144c02580ed0b521c245698f150932126c1f282a10032045405183e7097a130c51e84c102ea1f342cb81bb0f4a080c01e86b90dba21dc0b0400d804a002401380490002002c058848301ce09ec095851301da03ac006816906920e0c56c8ee50102005c3f2880310ba3b7c07783cd1d2a148428682730f1a01842a680b5185d005e1a4851309061fc441580b9064a07f40fd842f0a9e1dda006c00b004a00240138049000202c4073812b00060c6c006400f81d600dc09082710d4a1b82006c0eb090609ec28980ed0b52003456c80870102003c2ca85990146159400f87e510ba2b0c74a80170966005200fc48315a62d2424c804507ca066c85640158a2603b406c8125003d003e13d84830a2603ac0068ad901021f443768015100a217c3f08ac31d2a011460e819d07160482006c48304f6144c02580ed06b200542cc8023096600a43c987e5100621745618e95001e003478a8833107a20343f0914b0056108c2c584fb077a01ac16a402b89863362014c48315a620ac78a849b0a7605643d08fb88047120c07680d9024a008c5618cf107f1008e289801f843a2b4c0468f15121d0056241827b0a26012c07687d10fa61bb45e0884f10be2b7c6be8ac31d2a3c5424d80670966005c59684bd08463ee2006c565002d002e0008009004a009c17f86f9116a2e8445b8b4915a6000c024800d003e120c751851309320f9400a80230d0a167c7a185d303362fbc15183471e92002c02e802f133224f44ac80bd089606a409c813f086254ac32d81352299002e0128009004e0bfc37c88b71692000c5698049003e120c289849907ca008c7a1819b17de167c00a800b18fe267a011c0250012009c17f86f9116e2b4c024801f0906144c24c90cb010222fc3ae8ac3169201e4006941f117a352474a80290012009401382ff0df222fc3ae8049003e144c00588b7001a120c74a90cb01022b4c5a48079283e22f46a489dd105a166429d8539047a00aa00ac009004a009c17f86f9116e2b4c024801f0906144c24c83e52196020445f875d15862d2403c800d283e22f46a4800b00061c7c00a86330d0a167c7a1811503360a8c1ac8e9500461be445f875d0a263a5445b8ad30906126486580811d4622d451d88bd1a922634976804f002e3e6c25e40158df222dc56984830a2612648658081117e1d745618b4900f222d451d88bd1a923a5400a80298c36008e032882c802b277400a898c803f00240008025004e0bfc37c88b716920034a0f88bf0eba22f45358bbf1a92002c0018049135e052400f80230d0a00a4151819b1e8600e450a403b8cfe000a014c0030b3e0094004802700020d2463f8996804700040a489af00122d24012802705fe507c00185a90092516c4d8933b026e02b47e3848b0046265c1a48bef21f20272011d1ad0005007e0058001029226bc0048025004e0bfc37c88b716920034a0f88c10eb622fc3ae88b5174228ec45e8a6b177e352400185a9009226140de801f13621a142cf802314e60edc014810100760e0c0d689968053030c014403b930a01244d4810118de0e0439880398d3a0762019c69d142900a62a6855f08de3c9c02840238006000401280490012009c2d4800b05fe1be445b88bd1a9229ac45f875d001a2d24a0f88b5147626bc0de801f136205245df834706b60d647a485111d2a160c2a980330a42162c3b1818107920ef43718d5f05a6110c00d85e90831007e0a489af0c663f1c34f848b009a02b46ed851500ad003613c92870005002e005802525b60124004802705fe1be445b8ad3001a22fc3ae80031d464bb4543895c803b000c342825e802f1e2c29680b50489002e01280490012009c17f86f9116e2b4c0068a9d00b6120c45f875d0e3e432c2898ac3010212641f28019002e263c74a800b105a16642b285390a5a08f41389320801700940248009004e0bfc37c88bf0eba144c74a88b715a6432c0408ac3153a016c460875b117a3524442871f04f21ba46cd827d04fe361c00e82710d4a0f341c086e1049219ac005401d8b82010c8d04017a196020437c88b715a6016c45f875d116a28ec13d8015002d0066001868503a5005e37c88b715a6120c2898499117e1d745618a9d116a28ec45e8d490bba3a54027862700c5005613d8ac30a262b4c7518a9d09061a542b2853b25da1e2c3d080b5185e400c00f808c801b00040048025004e0bfc37c88b51742000c024800d25b6011c4d4854d1fce12ea006c0010012009401382ff0df222fc3ae80030092004c4d881e30019004e001803b00490036013898504f623c417f86f9117e1d740248041132e00340d88e0b0c4e004c0bd820080271b9c024827b11e21be445f875d116a28ec45e8d49116e221441580130a9e3a5421286a309da162405686e30c9203341e1819105a5004e13d88f10df222fc3ae88b5147622f46a488b7110a) (ReplayFast.packedGroup 5 0x120c07680030012009c01b80eb000e05a413e8349001e003413981f70022200c42e80151d2a2b64077852d010215940ce87a7054500460fb8273069209f40768ad30fe222143d48f15064a06741c280591125003e56180b9155e216a006c0250012009c005800702d20d2407580370092000405880050a2603b4001800d1006217474a8011002a03bc007859903fa00840098a7d02f90056024851301da009c17e80a7150e028c34f861d0115003e2898e95069209f424180ed15b203bc0408776801b09f40248513090603b4569882b110a016c78a8017070a222c71d84f501464b6c0924007804a012400580eb006e000405880050a260b1c24180030012009c38f831b001a001c401884110ba2b0c74a8019001e09cc1e6804304aa07c400f80230b320c6c02480eb006e120c01185950029008e9ef8642803f1ba43218887111a20dcae8822880330e9c148802700920bbc17e82e7014e494404f911301b1003e0078001004a01240048027001602c40028003000e226c42e8ac30a263a540068011003e03ac01b848301da166400c87cf031646da007c001004a01240048027001602c40028003000e226c42e8ac30a263a542d4800d0022007c1d3829101d6120c076800f01023c5456c8833107a035c53e87e10b2a1a7c124874c803f0a0413f800e8023012407580370a2605fc02d808922e620cc41e812514fa1de496d84f31c76028a003c0b1001a03ac024851309062b4c751849b014e00441398007052e007c0a78fa31585007e13f831b0092144c07680930a9e007a003c049150e001c051401f8092120c569849b1e2a03ac01b829d0f5207c409040118092144c2418ad300b62214415800d074e0a4418d80eb006e03b401480110aa605ec56184f710ce03ec0aa875b17160f3c177893280231664024801303da07e41a2888b1dfd003602480eb006e144c076834706b60d645b4863901f607b4006885d1586004418d804901d600dc24180ed003216542cc8015814603cc00a40198f662224009c6431502191a008c483050209fc14d8159093639a401a400d86360124415888500523fdc2cc854b2a3e190a002c00b004a012400080b1090603b4004802701ce04ac13d8513001a00140b4834907062b640088ee50fca200c42e8bd71dbe03bc1e68e950a421434139878d00c215347c94005801a009400480270092000400580b10906039c13d812b0a26001456c8087010200443f2885d0016009402480010162144c74a8ac30012009c13d80670966004c05181bd0a421e3400f80b50376070a008c0250092000400580b10906000c004802715a62d2424c80110089)) (q (ReplayFast.packedGroup 3 0x2c4006885d00cd004e13985131d2a003c1a4827d09062b640778081024207cc0ce87a71aa500460248027016205a4008834904fa18cc289848301da004c51e8443087e48849768583093205dc0c080d90a9620cc05380bd155e203427d80fb0862196c0648730802702c40b480a30a26004c2c583cb0dca184c07f40138a263a54007834904fa120c0768ad901de021c28680210ebe006c1f3861d083d00461a4851302fe016c0448103006100360128009004e002c0028007007601240018685000202c4289848315a620ac24c8ea307ca029c49e842109ea152c09280bd15fd001e01280490002002c05880050a26) (q (ReplayFast.packedGroup 2 0x4c112800f05fa029c00b805e801f01242898e9502d2003c1a4827d0146120c56c80ef1aa602043eb907d0241004e00587090002009400480030b52001400386850b3e007401d800d1006205442e889b0022085402480b1004e05a400982fd014e005400bc59f017a09b457f820c802b002c01280010092) (ReplayFast.packedGroup 1 0x5a000400580b1000616a40128009004e012438480050a26001c342859f003a00ec0068803102a217444d8011042a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2209013 : (runProg 6 (evenMask 217) (s2209013,get4 s2209013 0) p2209013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h36 h44 h48 h56 h58 h59 h61 h84 h97 h100 h105 h120 h122 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1027 u5 5),(R u36 Z1754 36),Z2630⟩,⟨⟨Z431,Z3792,Z431,Z431⟩,(R u57 Z1226 57),(R u57 Z2067 57),Z2770⟩,⟨⟨Z586,Z3937,Z586,Z586⟩,Z1391,Z2306,(R u128 Z3096 128)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4062,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1534,(R u48 Z2439 48),Z3412⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3663,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1073 6),Z1852,(R u56 Z2658 56)⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,Z1286,Z2154,(R u56 Z2808 56)⟩,⟨⟨(R u6 Z638 6),Z3979,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1436,Z2339,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z854,Z4085,Z854,Z854⟩,Z1560,(R u121 (R u97 Z2522 97) 121),Z3445⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3718,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1110,(R u6 Z1923 6),(R Z2721 u61 61)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3864,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1319 u122 122),(R (R Z2194 u44 44) u59 59),Z2845⟩,⟨⟨(R u70 Z676 70),Z4003,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R Z2376 u112 112),Z3318⟩,⟨⟨(R Z921 u20 20),Z4129,(R Z921 u20 20),(R Z921 u20 20)⟩,(R u32 Z1593 32),Z2568,Z3501⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3761,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1148 71),(R u7 Z1974 7),(R Z2752 u125 125)⟩,⟨⟨Z557,Z3886,Z557,Z557⟩,Z1362,(R (R Z2275 u100 100) u112 112),(R (R u56 (R Z2883 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4025,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1497 32),Z2394,Z3352⟩,⟨⟨(R u84 Z998 84),Z4156,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u97 (R u65 Z1685 65) 97),Z2604,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3618,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,(R u97 Z1784 97),(R Z2641 u123 123)⟩,⟨⟨Z440,Z3806,Z440,Z440⟩,(R u57 Z1234 57),(R u57 Z2080 57),Z2786⟩,⟨⟨(R Z601 u5 5),Z3947,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,(R (R Z2325 u105 105) u125 125),Z3158⟩,⟨⟨(R u1 Z795 1),Z4068,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1538 32),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3422⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3671,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1079,(R (R Z1875 u5 5) u33 33),Z2675⟩,⟨⟨Z484,Z3835,Z484,Z484⟩,(R Z1294 u58 58),(R (R Z2164 u105 105) u122 122),(R u56 Z2812 56)⟩,⟨⟨(R u6 Z647 6),Z3985,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),(R u48 Z2343 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z871 u20 20),Z4113,(R Z871 u20 20),(R Z871 u20 20)⟩,Z1575,Z2541,Z3458⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3724,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R Z2726 u61 61)⟩,⟨⟨Z527,Z3874,Z527,Z527⟩,Z1330,Z2203,Z2850⟩,⟨⟨Z686,Z4009,Z686,Z686⟩,(R u32 Z1482 32),(R Z2381 u112 112),Z3322⟩,⟨⟨(R u84 Z933 84),Z4134,(R u84 Z933 84),(R u84 Z933 84)⟩,(R u32 Z1601 32),Z2577,Z3521⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3773,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R u71 Z1988 71),(R u56 Z2756 56)⟩,⟨⟨Z568,Z3903,Z568,Z568⟩,(R Z1372 u123 123),Z2280,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2419,Z3373⟩,⟨⟨(R u84 Z1002 84),Z4161,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u36 Z1705 36),Z2613,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1055 u69 69) u81 81),(R u36 Z1802 36),(R Z2646 u123 123)⟩,⟨⟨Z460,Z3817,Z460,Z460⟩,(R u121 Z1255 121),Z2122,Z2797⟩,⟨⟨Z610,Z3959,Z610,Z610⟩,(R u84 Z1415 84),Z2329,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4074,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1543 32),(R u57 Z2493 57),Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3706,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),(R u97 Z1889 97),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,Z1300,(R Z2169 u122 122),Z2817⟩,⟨⟨(R u6 Z653 6),Z3993,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1459,Z2354,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z889,Z4118,Z889,Z889⟩,(R Z1581 u96 96),Z2551,Z3483⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3739,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u7 Z1127 7),(R u70 Z1947 70),Z2733⟩,⟨⟨Z533,Z3878,Z533,Z533⟩,Z1343,(R (R Z2222 u105 105) u123 123),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z695 7),Z4013,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1487,(R u48 Z2385 48),Z3328⟩,⟨⟨(R u84 Z980 84),Z4139,(R u84 Z980 84),(R u84 Z980 84)⟩,(R (R u32 Z1611 32) u64 64),Z2586,Z3530⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3780,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z1999 71),Z2760⟩,⟨⟨Z575,Z3917,Z575,Z575⟩,(R u32 Z1376 32),Z2289,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4052,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2424,Z3380⟩,⟨Z1008,(R u97 Z1724 97),(R Z2618 u59 59),Z3591⟩⟩⟩,⟨⟨⟨⟨Z141,Z3656,Z141,Z141⟩,(R u6 Z1063 6),(R (R (R u36 Z1821 36) u40 40) u44 44),(R u36 Z2650 36)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3826,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1274,(R (R Z2138 u44 44) u58 58),(R Z2803 u120 120)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3969,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R Z1424 u96 96),(R u48 Z2333 48),(R u128 Z3199 128)⟩,⟨⟨Z814,Z4080,Z814,Z814⟩,Z1547,(R u57 Z2506 57),Z3437⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3712,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1100 70),(R Z1902 u69 69),Z2707⟩,⟨⟨Z506,Z3860,Z506,Z506⟩,Z1309,Z2188,Z2824⟩,⟨⟨(R u70 Z668 70),Z3997,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,Z2363,(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z911,Z4123,Z911,Z911⟩,(R Z1585 u96 96),(R Z2563 u58 58),Z3491⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3757,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),Z1952,(R Z2747 u125 125)⟩,⟨⟨(R Z552 u44 44),Z3882,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1347 u59 59),Z2265,(R u56 Z2866 56)⟩,⟨⟨(R u7 Z703 7),Z4018,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1492 32),(R u48 Z2389 48),Z3337⟩,⟨⟨(R u84 Z992 84),Z4151,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u97 (R u65 Z1673 65) 97),(R Z2592 u122 122),Z3564⟩⟩,⟨⟨⟨Z424,Z3786,Z424,Z424⟩,Z1216,(R u71 Z2004 71),(R u56 Z2765 56)⟩,⟨⟨Z579,Z3927,Z579,Z579⟩,(R u32 Z1382 32),(R Z2300 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4057,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1529 u96 96),(R Z2430 u112 112),Z3386⟩,⟨Z1017,(R (R Z1745 u66 66) u100 100),Z2623,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1028 u5 5),Z1763,Z2632⟩,⟨⟨Z433,Z3801,Z433,Z433⟩,(R u57 Z1229 57),(R u57 Z2070 57),Z2778⟩,⟨⟨Z590,Z3939,Z590,Z590⟩,(R u32 Z1394 32),Z2311,(R u128 Z3097 128)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4063,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1535 32),(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3413⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3665,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1074 6),Z1860,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,(R Z1291 u58 58),Z2156,(R u56 Z2809 56)⟩,⟨⟨(R u6 Z641 6),Z3980,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1449,(R u48 Z2340 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z863,Z4087,Z863,Z863⟩,Z1571,(R u121 Z2525 121),Z3446⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3719,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1113 7),(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3866,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1320 u122 122),(R (R Z2195 u44 44) u59 59),Z2846⟩,⟨⟨(R u70 Z677 70),Z4004,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1479 u125 125),(R Z2377 u112 112),Z3319⟩,⟨⟨(R Z923 u20 20),Z4130,(R Z923 u20 20),(R Z923 u20 20)⟩,(R u32 Z1595 32),Z2570,Z3505⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3762,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2753⟩,⟨⟨Z562,Z3895,Z562,Z562⟩,Z1365,Z2276,(R (R u56 (R Z2884 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4026,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1499,Z2399,Z3353⟩,⟨⟨(R u84 Z999 84),Z4157,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R u97 Z1687 97) u105 105),Z2606,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3619,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1045,(R u97 Z1786 97),(R Z2642 u123 123)⟩,⟨⟨Z442,Z3808,Z442,Z442⟩,(R u57 Z1235 57),(R u57 Z2083 57),Z2787⟩,⟨⟨(R Z602 u5 5),Z3949,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u84 Z1409 84),(R Z2326 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4070,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1539 32),(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3424⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3672,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),(R u97 Z1883 97),(R u84 Z2677 84)⟩,⟨⟨Z486,Z3837,Z486,Z486⟩,(R Z1295 u58 58),(R (R Z2166 u105 105) u122 122),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z648 6),Z3986,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1453 u61 61),(R u48 Z2345 48),(R u128 Z3245 128)⟩,⟨⟨(R u84 Z882 84),Z4114,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1576,Z2545,Z3460⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3733,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),(R u70 Z1940 70),Z2727⟩,⟨⟨Z528,Z3875,Z528,Z528⟩,Z1334,(R (R Z2217 u105 105) u123 123),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z688 7),Z4010,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1483 32),Z2382,Z3323⟩,⟨⟨Z942,Z4135,Z942,Z942⟩,(R u32 Z1604 32),Z2579,Z3522⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3775,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R u56 Z2757 56)⟩,⟨⟨Z569,Z3907,Z569,Z569⟩,(R Z1373 u123 123),Z2281,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2420,Z3375⟩,⟨⟨(R u84 Z1003 84),Z4165,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u36 Z1707 36),(R Z2615 u59 59),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3652,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1056 u69 69) u81 81),(R u36 Z1803 36),Z2647⟩,⟨⟨Z463,Z3820,Z463,Z463⟩,(R (R Z1263 u73 73) u81 81),Z2124,(R Z2800 u120 120)⟩,⟨⟨Z616,Z3961,Z616,Z616⟩,(R u84 Z1416 84),(R u48 Z2330 48),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u1 Z806 1),Z4075,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1544 32),(R u57 Z2497 57),Z3433⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3707,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),(R u97 Z1890 97),Z2700⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,Z1301,Z2170,Z2818⟩,⟨⟨Z656,Z3994,Z656,Z656⟩,Z1460,Z2360,(R u128 Z3291 128)⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4120,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,(R Z1582 u96 96),Z2557,Z3486⟩⟩,⟨⟨⟨Z315,Z3746,Z315,Z315⟩,(R u7 Z1129 7),(R u70 Z1949 70),Z2736⟩,⟨⟨Z538,Z3879,Z538,Z538⟩,(R Z1344 u59 59),Z2252,(R Z2857 u120 120)⟩,⟨⟨(R u7 Z697 7),Z4014,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,(R u48 Z2386 48),Z3331⟩,⟨⟨(R u84 Z981 84),Z4147,(R u84 Z981 84),(R u84 Z981 84)⟩,(R (R u32 Z1612 32) u64 64),(R Z2588 u122 122),Z3534⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3782,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z2000 71),Z2761⟩,⟨⟨Z576,Z3919,Z576,Z576⟩,Z1378,Z2291,Z3052⟩,⟨⟨(R u71 Z732 71),Z4053,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2425,Z3382⟩,⟨Z1009,(R u97 Z1725 97),(R Z2619 u59 59),Z3593⟩⟩⟩,⟨⟨⟨⟨(R Z162 u20 20),Z3658,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u6 Z1067 6),(R (R u36 Z1823 36) u44 44),(R u56 Z2652 56)⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3827,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1275,(R (R Z2140 u44 44) u58 58),(R Z2805 u120 120)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3973,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1428,Z2334,(R u128 Z3200 128)⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,Z1549,(R Z2511 u33 33),Z3439⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3713,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1102 70),Z1905,Z2712⟩,⟨⟨Z507,Z3861,Z507,Z507⟩,Z1312,(R (R Z2191 u44 44) u59 59),Z2832⟩,⟨⟨(R u70 Z670 70),Z3998,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,Z2365,(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z913,Z4125,Z913,Z913⟩,(R u32 Z1589 32),(R Z2565 u58 58),Z3495⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3758,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),Z1958,(R Z2748 u125 125)⟩,⟨⟨(R Z553 u44 44),Z3883,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1348 u59 59),(R (R Z2270 u100 100) u112 112),(R u56 Z2872 56)⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1493 32),(R u48 Z2390 48),Z3339⟩,⟨⟨(R u84 Z993 84),Z4152,(R u84 Z993 84),(R u84 Z993 84)⟩,(R u97 (R u65 Z1676 65) 97),(R Z2593 u122 122),Z3566⟩⟩,⟨⟨⟨Z425,Z3787,Z425,Z425⟩,(R u57 Z1220 57),Z2005,(R u56 Z2766 56)⟩,⟨⟨Z580,Z3929,Z580,Z580⟩,Z1385,(R Z2301 u61 61),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4058,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1530 u96 96),(R Z2431 u112 112),Z3388⟩,⟨Z1019,Z1746,Z2624,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R Z1772 u33 33),Z2633⟩,⟨⟨Z434,Z3803,Z434,Z434⟩,(R u57 Z1231 57),(R u57 Z2074 57),Z2784⟩,⟨⟨Z596,Z3940,Z596,Z596⟩,(R u84 Z1403 84),Z2317,Z3098⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4066,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1536 32),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3415⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3666,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1076 6),Z1866,(R u36 Z2661 36)⟩,⟨⟨Z480,Z3832,Z480,Z480⟩,(R Z1292 u58 58),Z2158,(R u56 Z2810 56)⟩,⟨⟨(R u6 Z642 6),Z3983,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1450 u61 61),(R u48 Z2341 48),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z866 u20 20),Z4088,(R Z866 u20 20),(R Z866 u20 20)⟩,Z1572,(R u121 (R u97 Z2528 97) 121),Z3452⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3721,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),(R u6 Z1925 6),(R Z2724 u61 61)⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3868,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R Z1321 u122 122),(R Z2196 u59 59),Z2847⟩,⟨⟨(R u70 Z679 70),Z4005,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1480 u125 125),(R Z2378 u112 112),Z3320⟩,⟨⟨(R u84 Z929 84),Z4131,(R u84 Z929 84),(R u84 Z929 84)⟩,(R u32 Z1598 32),Z2571,Z3517⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3763,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R u56 Z2754 56)⟩,⟨⟨Z563,Z3899,Z563,Z563⟩,(R Z1370 u123 123),Z2277,(R (R u56 (R Z2885 u40 40) 56) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4027,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1500,Z2401,Z3359⟩,⟨⟨(R u84 Z1000 84),Z4159,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1693,Z2607,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3620,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1051 u69 69) u81 81),Z1789,(R Z2644 u123 123)⟩,⟨⟨Z443,Z3809,Z443,Z443⟩,(R u121 Z1246 121),(R Z2086 u33 33),Z2788⟩,⟨⟨(R Z604 u5 5),Z3951,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u84 Z1410 84),(R (R Z2327 u105 105) u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4071,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1540 32),Z2488,Z3425⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3674,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u97 Z1884 97),(R u84 Z2682 84)⟩,⟨⟨Z487,Z3839,Z487,Z487⟩,Z1296,(R (R Z2167 u105 105) u122 122),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z650 6),Z3987,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1454 u61 61),Z2346,(R u128 Z3246 128)⟩,⟨⟨(R u84 Z884 84),Z4116,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1578,Z2547,Z3477⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3735,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z2729⟩,⟨⟨Z529,Z3876,Z529,Z529⟩,Z1336,(R (R Z2219 u105 105) u123 123),(R Z2854 u120 120)⟩,⟨⟨(R u7 Z691 7),Z4011,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1484 32),(R u48 Z2383 48),Z3325⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4137,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,(R (R u32 Z1609 32) u64 64),Z2580,Z3524⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3776,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1158,(R u71 Z1994 71),Z2758⟩,⟨⟨Z571,Z3909,Z571,Z571⟩,(R Z1374 u123 123),Z2283,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z727 71),Z4048,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2421,Z3376⟩,⟨⟨Z1004,Z4166,Z1004,Z1004⟩,Z1710,(R Z2616 u59 59),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,(R u36 Z1809 36),(R u56 Z2648 56)⟩,⟨⟨Z466,Z3823,Z466,Z466⟩,Z1269,Z2126,(R Z2801 u120 120)⟩,⟨⟨Z622,Z3965,Z622,Z622⟩,Z1417,(R u48 Z2331 48),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z808 1),Z4076,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1545,(R u57 Z2499 57),Z3434⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3708,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u70 Z1097 70),Z1892,Z2701⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,Z1303,Z2183,Z2819⟩,⟨⟨(R u70 Z664 70),Z3995,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1465,Z2361,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨⟨Z898,Z4121,Z898,Z898⟩,(R Z1583 u96 96),Z2560,Z3488⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3749,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1130 7),(R u70 Z1950 70),Z2739⟩,⟨⟨(R Z550 u44 44),Z3880,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1345 u59 59),Z2253,(R u56 Z2860 56)⟩,⟨⟨(R u7 Z700 7),Z4016,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R u48 Z2387 48),Z3333⟩,⟨⟨(R u84 Z986 84),Z4148,(R u84 Z986 84),(R u84 Z986 84)⟩,(R (R u32 Z1613 32) u64 64),(R Z2589 u122 122),Z3539⟩⟩,⟨⟨⟨Z391,Z3783,Z391,Z391⟩,(R u84 Z1190 84),(R u71 Z2002 71),Z2762⟩,⟨⟨Z577,Z3921,Z577,Z577⟩,Z1379,(R Z2297 u61 61),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z4054,Z735,Z735⟩,Z1526,Z2427,Z3384⟩,⟨Z1011,(R u97 Z1727 97),(R Z2620 u59 59),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3660,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R u6 Z1069 6),(R (R (R u36 Z1824 36) u40 40) u44 44),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3828,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1277,(R (R Z2141 u44 44) u58 58),Z2806⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3975,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1430,Z2335,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z850,Z4083,Z850,Z850⟩,Z1550,(R u121 Z2516 121),Z3441⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3715,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),(R u6 Z1912 6),Z2713⟩,⟨⟨Z510,Z3862,Z510,Z510⟩,(R Z1317 u122 122),(R Z2192 u44 44),Z2843⟩,⟨⟨(R u70 Z673 70),Z4001,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),Z2372,(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z916,Z4126,Z916,Z916⟩,(R u32 Z1590 32),(R Z2566 u58 58),Z3498⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3759,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R u7 Z1971 7),(R Z2750 u125 125)⟩,⟨⟨Z555,Z3884,Z555,Z555⟩,Z1359,(R (R Z2271 u100 100) u112 112),(R (R u56 (R Z2880 u40 40) 56) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4022,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1494 32),(R u48 Z2392 48),Z3341⟩,⟨⟨(R u84 Z995 84),Z4153,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u97 (R u65 Z1679 65) 97),Z2594,Z3568⟩⟩,⟨⟨⟨Z427,Z3789,Z427,Z427⟩,(R u57 Z1223 57),(R (R (R Z2062 u100 100) u112 112) u120 120),(R u56 Z2767 56)⟩,⟨⟨Z581,Z3933,Z581,Z581⟩,(R u32 Z1387 32),(R Z2302 u61 61),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u48 Z752 48),Z4060,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1531 u96 96),(R Z2432 u112 112),Z3390⟩,⟨Z1022,(R u36 Z1751 36),Z2626,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3617,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1034,(R u97 Z1783 97),Z2639⟩,⟨⟨Z437,Z3805,Z437,Z437⟩,(R u57 Z1232 57),(R u57 Z2076 57),Z2785⟩,⟨⟨Z599,Z3943,Z599,Z599⟩,Z1404,(R (R Z2323 u105 105) u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4067,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1537 32),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3417⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1077 6),(R (R Z1874 u5 5) u33 33),(R u56 (R u36 Z2664 36) 56)⟩,⟨⟨Z481,Z3833,Z481,Z481⟩,(R Z1293 u58 58),Z2161,(R u56 Z2811 56)⟩,⟨⟨(R u6 Z644 6),Z3984,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),(R u48 Z2342 48),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z868 u20 20),Z4089,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1573,(R u121 (R u97 Z2531 97) 121),Z3454⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3722,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),(R Z1926 u40 40),(R Z2725 u61 61)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3873,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1322,Z2201,Z2849⟩,⟨⟨Z682,Z4006,Z682,Z682⟩,Z1481,(R Z2379 u112 112),Z3321⟩,⟨⟨(R u84 Z931 84),Z4133,(R u84 Z931 84),(R u84 Z931 84)⟩,(R u32 Z1599 32),Z2574,Z3519⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3764,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R u7 Z1978 7),(R u56 Z2755 56)⟩,⟨⟨Z566,Z3900,Z566,Z566⟩,(R Z1371 u123 123),Z2278,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1506,Z2408,Z3372⟩,⟨⟨(R u84 Z1001 84),Z4160,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u36 Z1704 36),Z2610,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3641,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1053 u69 69) u81 81),(R (R Z1797 u67 67) u100 100),(R Z2645 u123 123)⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,(R u121 Z1249 121),Z2117,Z2796⟩,⟨⟨Z609,Z3957,Z609,Z609⟩,Z1411,(R (R Z2328 u105 105) u125 125),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4072,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1541 32),(R u57 Z2490 57),Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3699,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z1886,(R u84 Z2688 84)⟩,⟨⟨Z490,Z3840,Z490,Z490⟩,Z1298,(R (R Z2168 u105 105) u122 122),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z651 6),Z3988,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1455,Z2348,(R u128 Z3247 128)⟩,⟨⟨(R u84 Z886 84),Z4117,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1579,Z2548,Z3479⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3737,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1126 7),(R u70 Z1944 70),Z2730⟩,⟨⟨Z532,Z3877,Z532,Z532⟩,Z1339,(R (R Z2220 u105 105) u123 123),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z694 7),Z4012,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1485 32),(R u48 Z2384 48),Z3327⟩,⟨⟨(R u84 Z979 84),Z4138,(R u84 Z979 84),(R u84 Z979 84)⟩,(R (R u32 Z1610 32) u64 64),Z2583,Z3528⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3778,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1163,(R u71 Z1997 71),Z2759⟩,⟨⟨Z574,Z3911,Z574,Z574⟩,Z1375,Z2287,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z729 71),Z4049,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2422,Z3378⟩,⟨⟨Z1006,Z4167,Z1006,Z1006⟩,(R Z1718 u33 33),Z2617,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),(R (R (R u36 Z1820 36) u40 40) u44 44),Z2649⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3825,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1272,Z2135,(R Z2802 u120 120)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3967,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u84 Z1421 84),(R u48 Z2332 48),(R u128 Z3198 128)⟩,⟨⟨(R u1 Z811 1),Z4079,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1546,(R u57 Z2503 57),Z3436⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3710,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1099 70),(R u97 Z1895 97),Z2706⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,Z1307,Z2185,Z2823⟩,⟨⟨(R u70 Z667 70),Z3996,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1466,Z2362,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z909,Z4122,Z909,Z909⟩,(R Z1584 u96 96),(R Z2562 u58 58),Z3489⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1132,(R u70 Z1951 70),Z2742⟩,⟨⟨(R Z551 u44 44),Z3881,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1346 u59 59),Z2259,(R u56 Z2863 56)⟩,⟨⟨(R u7 Z701 7),Z4017,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,(R u48 Z2388 48),Z3335⟩,⟨⟨(R u84 Z987 84),Z4150,(R u84 Z987 84),(R u84 Z987 84)⟩,(R u97 (R u65 Z1670 65) 97),(R Z2591 u122 122),Z3563⟩⟩,⟨⟨⟨Z421,Z3784,Z421,Z421⟩,(R (R Z1213 u96 96) u120 120),(R u71 Z2003 71),(R u56 Z2764 56)⟩,⟨⟨Z578,Z3925,Z578,Z578⟩,(R u32 Z1381 32),(R Z2299 u61 61),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z4056,Z739,Z739⟩,(R Z1528 u96 96),(R Z2429 u112 112),Z3385⟩,⟨Z1013,Z1736,Z2621,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u6 Z255 6),Z3661,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),(R (R (R u36 Z1825 36) u40 40) u44 44),(R u36 Z2655 36)⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,Z1283,(R (R Z2143 u44 44) u58 58),(R u56 Z2807 56)⟩,⟨⟨Z633,Z3977,Z633,Z633⟩,Z1431,Z2336,Z3211⟩,⟨⟨Z852,Z4084,Z852,Z852⟩,Z1553,(R u121 Z2519 121),Z3443⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3716,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,(R u6 Z1915 6),Z2719⟩,⟨⟨Z519,Z3863,Z519,Z519⟩,(R Z1318 u122 122),(R (R Z2193 u44 44) u59 59),Z2844⟩,⟨⟨(R u70 Z674 70),Z4002,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1477 u125 125),Z2374,Z3317⟩,⟨⟨(R Z919 u20 20),Z4127,(R Z919 u20 20),(R Z919 u20 20)⟩,(R u32 Z1592 32),(R Z2567 u58 58),Z3500⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3760,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),(R u7 Z1973 7),(R Z2751 u125 125)⟩,⟨⟨Z556,Z3885,Z556,Z556⟩,Z1360,(R (R Z2274 u100 100) u112 112),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z709,Z4023,Z709,Z709⟩,(R u32 Z1496 32),Z2393,Z3351⟩,⟨⟨(R u84 Z996 84),Z4155,(R u84 Z996 84),(R u84 Z996 84)⟩,(R u97 (R u65 Z1682 65) 97),Z2598,Z3569⟩⟩,⟨⟨⟨Z428,Z3791,Z428,Z428⟩,(R u57 Z1225 57),(R (R (R Z2063 u100 100) u112 112) u120 120),(R u56 Z2768 56)⟩,⟨⟨Z583,Z3935,Z583,Z583⟩,(R u32 Z1388 32),Z2304,(R u128 Z3095 128)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4061,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1533 u96 96),(R Z2433 u112 112),Z3410⟩,⟨(R Z1025 u5 5),(R u36 Z1752 36),Z2627,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
