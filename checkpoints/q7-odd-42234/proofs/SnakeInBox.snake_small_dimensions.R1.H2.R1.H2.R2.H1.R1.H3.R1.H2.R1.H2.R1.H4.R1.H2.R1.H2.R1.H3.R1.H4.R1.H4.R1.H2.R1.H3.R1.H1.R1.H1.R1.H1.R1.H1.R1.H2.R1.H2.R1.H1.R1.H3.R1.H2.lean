import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2115874 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 10847144907794660253702) (lf 11275477032) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 118211393167559) (lf 9445746397716005191888)) (node (node (lf 647215) (lf 3391797) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 123158724870216) (lf 12684992683) (lf 12684992683)) (lf 14832738507) (lf 136904835915977)) (node (node (lf 18143619768341) (lf 3342687) (lf 18143619768341) (lf 18143619768341)) (lf 12819259543) (lf 990910679573102740) (lf 62129856929895)) (node (node (lf 4228112407) (lf 1089553) (lf 4228112407) (lf 4228112407)) (lf 17114325151) (lf 14832853197) (lf 1851570))) (node (node (node (lf 73733) (lf 3326221) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 15436226662) (lf 26940786663433) (lf 26940786663433)) (lf 12101424440460528091144) (lf 1876069)) (node (node (lf 663569) (lf 3522881) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 14631485526) (lf 7449468967) (lf 7449468967)) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 101715631349909) (lf 3424615) (lf 101715631349909) (lf 101715631349909)) (lf 8120639529) (lf 122060220711062) (lf 140203907735787)) (node (node (lf 2214830105) (lf 15033171973) (lf 2214830105) (lf 2214830105)) (lf 1450199766641705027) (lf 69825364418639) (lf 1040491))) (node (node (node (lf 1630343) (lf 3424537) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123428) (lf 125354526933016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8560262142083443769540) (lf 1062977070778040484)) (node (node (lf 1677893651) (lf 3457353) (lf 1677893651) (lf 1677893651)) (node (lf 7583703087) (lf 126458870415456) (lf 7583703087) (lf 7583703087)) (lf 53331750395977) (lf 1071986469458690218)) (node (node (lf 120407060603027) (lf 3457393) (lf 120407060603027) (lf 120407060603027)) (lf 105015911276715) (lf 136903762026649) (lf 9372026984762366017710)) (node (node (lf 11476967587) (lf 1187975) (lf 11476967587) (lf 11476967587)) (lf 55531042086981) (lf 122610245099679) (lf 8523604031))) (node (node (node (lf 630829) (lf 3227943) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 129207314768067) (lf 131407143526599)) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 139653681234026) (lf 1466515) (lf 1466515)) (lf 8855446076609772716176) (lf 132507057873101)) (node (node (lf 10537361557) (lf 3277179) (lf 10537361557) (lf 10537361557)) (lf 12685107373) (lf 999920078253801626) (lf 132507192107241)) (node (node (lf 6778363941) (lf 15033491552) (lf 6778363941) (lf 6778363941)) (lf 8412670172896167501956) (lf 1585320401457348688) (lf 141304358969569)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 13422960712) (lf 127004935774371) (lf 127004935774371)) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 1695889) (lf 3522869) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 131954818023496) (lf 15906250925) (lf 15906250925)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 10330428900450345598996) (lf 3473761) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104465954128022) (lf 1540282755446259734) (lf 69826572574823)) (node (node (lf 10805829783) (lf 11274616837) (lf 10805829783) (lf 10805829783)) (lf 4228325425) (lf 123709890928797) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145800) (lf 16107315312) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 114912455614661) (lf 195719848296484)) (node (node (lf 1712273) (lf 3490115) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 128657222615126) (lf 12819243183) (lf 12819243183)) (lf 14966989007) (lf 7449976939)) (node (node (lf 119309428072601) (lf 3359083) (lf 119309428072601) (lf 119309428072601)) (lf 16711622825) (lf 119311441764505) (lf 132507192058063)) (node (node (lf 87046200935750735069642768) (lf 15435874309) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13624729795) (lf 12913288357382309134366) (lf 17248919773))) (node (node (node (lf 79791760533807327459983364) (lf 3162395) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118009301034107016) (lf 136349643374616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 1946361877) (lf 3195211) (lf 1946361877) (lf 1946361877)) (node (lf 7583703081) (lf 139653010145376) (lf 7583703081) (lf 7583703081)) (lf 101553310987325458780586000) (lf 1941613)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844221098) (lf 136903761928345) (lf 9372022478413690945710)) (node (node (lf 12013854883) (lf 11275395112) (lf 12013854883) (lf 12013854883)) (lf 125907571876035) (lf 140202699579551) (lf 141304358887615))) (node (node (node (lf 1679505) (lf 3408169) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 117660227125306) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5436448843) (lf 1071984270166999238)) (node (node (lf 10256524826167014998022) (lf 3424599) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4093943829) (lf 186923151433748) (lf 130307900350637)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 4228341807) (lf 53332555767885) (lf 132507057856721)) (node (node (lf 125905692565667) (lf 15436144742) (lf 125905692565667) (lf 125905692565667)) (lf 47834058006599) (lf 1585320401457250336) (lf 17248952545)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 14362484822) (lf 11745419427) (lf 11745419427)) (lf 8486430125394151096454) (lf 15369789635)) (node (node (lf 1433759) (lf 3244351) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 14631469140) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8707854109071898132676) (lf 128108474212521)) (node (node (lf 88520954929301) (lf 3375461) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 122610110881991) (lf 69826572574767)) (node (node (lf 12819095707) (lf 13422362629) (lf 12819095707) (lf 12819095707)) (lf 1441185969646010400) (lf 14832803997) (lf 141303956185273))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 17046839422) (lf 128104984289447) (lf 128104984289447)) (lf 114912455614601) (lf 128108474425541)) (node (node (lf 1234000593027235859) (lf 3342661) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 16040452267) (lf 15034171488) (lf 16040452267) (lf 16040452267)) (lf 16040714443) (lf 131407546245323)) (node (node (lf 7969822186296669536392) (lf 3178861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1531963) (lf 136903762043081) (lf 140203773485287)) (node (node (lf 1008894837821505680) (lf 16107044869) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1613893) (lf 123710025195679) (lf 17181802716))) (node (node (node (lf 7379382255801213173892) (lf 3277089) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 116559507521576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1486246156383649867) (lf 1612349146650951718)) (node (node (lf 83418980732527781374738436) (lf 3178833) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 136354743648356) (lf 132503030849705) (lf 132503030849705)) (lf 123709085556937) (lf 59930565189709)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 855786745484361882) (lf 9150593986187843141784) (lf 62129856716849)) (node (node (lf 8338730055520019054755) (lf 13422878792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 117111747322053) (lf 9371954918371161129118) (lf 140754603065534))) (node (node (node (lf 1417373) (lf 3522857) (lf 1417373) (lf 1417373)) (node (lf 3020251173) (lf 126456320278586) (lf 3020251173) (lf 3020251173)) (lf 6241787981) (lf 1071983720075411622)) (node (node (lf 10671562903) (lf 3195229) (lf 10671562903) (lf 10671562903)) (lf 169328817504276) (lf 121510599237781) (lf 132507057823949)) (node (node (lf 14832607389) (lf 3506559) (lf 14832607389) (lf 14832607389)) (lf 8523341855) (lf 1567303803253391388) (lf 141303419314353)) (node (node (lf 1026915284114751620) (lf 16107233392) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 56630151012419) (lf 141302345490649) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 15033573472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535120453701) (lf 15504007331)) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 7449747535) (lf 136904835670185)) (node (node (lf 101715094462601) (lf 3506533) (lf 101715094462601) (lf 101715094462601)) (lf 3825541145) (lf 122060287959238) (lf 69826438291535)) (node (node (lf 14966841503) (lf 14362001413) (lf 14966841503) (lf 14966841503)) (lf 1597507) (lf 69825498701911) (lf 140754200363192))) (node (node (node (lf 581639) (lf 3227927) (lf 581639) (lf 581639)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 16107913328) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8781650092566125297862) (lf 131407411962059)) (node (node (lf 1270031589472165906) (lf 3285391) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 105016045559963) (lf 136904298930389) (lf 140203773485231)) (node (node (lf 2885984291) (lf 17046683653) (lf 2885984291) (lf 2885984291)) (lf 55531042021443) (lf 140202833862863) (lf 140753327849660))) (node (node (node (lf 630801) (lf 3195173) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 125355600674856) (lf 102815948431523) (lf 102815948431523)) (lf 129207314784459) (lf 128108608643271)) (node (node (lf 117108525703317) (lf 3375445) (lf 117108525703317) (lf 117108525703317)) (node (lf 1080961229026295952) (lf 136354877866086) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 8265082710607389065360) (lf 13429734148749316948012)) (node (node (lf 4093878293) (lf 3162491) (lf 4093878293) (lf 4093878293)) (lf 4094124077) (lf 121510733373595) (lf 13577312605488510795824)) (node (node (lf 6778298403) (lf 14362402902) (lf 6778298403) (lf 6778298403)) (lf 7822338331541218279556) (lf 53332690051153) (lf 17249067257))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 14429642899) (lf 3162463) (lf 14429642899) (lf 14429642899)) (lf 12416606359) (lf 990910679573102740) (lf 15906676941)) (node (node (lf 2214846487) (lf 1089543) (lf 2214846487) (lf 2214846487)) (lf 17114325179) (lf 123709890977949) (lf 9445818464107209818288)) (node (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (lf 98531217785703672605851654) (lf 123709890961617) (lf 3252619))))) (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 12482723857) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 9961593105864873607174) (lf 3424565) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 125357748158536) (lf 15906218155) (lf 15906218155)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 13745439023113) (lf 3375457) (lf 13745439023113) (lf 13745439023113)) (lf 12013854871) (lf 1761367) (lf 69826572574827)) (node (node (lf 6375596055) (lf 1187973) (lf 6375596055) (lf 6375596055)) (lf 1144019321196232862) (lf 14832853149) (lf 2039929))) (node (node (node (lf 172037) (lf 3162383) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 15704342545) (lf 26940786647049) (lf 26940786647049)) (lf 1477220814650114056) (lf 59930162274341)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 123159664394326) (lf 7449600047) (lf 7449600047)) (lf 7449862223) (lf 9150666052579047833768)) (node (node (lf 101715094446217) (lf 3457383) (lf 101715094446217) (lf 101715094446217)) (lf 8120639513) (lf 123709622509781) (lf 132507192090831)) (node (node (lf 53328528777241) (lf 15033475168) (lf 53328528777241) (lf 53328528777241)) (lf 13356277955) (lf 69825364418591) (lf 1040443))) (node (node (node (lf 1122313) (lf 3473689) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 126454038577176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7969930299079227113608) (lf 1044961022799544484)) (node (node (lf 46730922074131) (lf 3490121) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703017) (lf 128657893703776) (lf 3288703017) (lf 3288703017)) (lf 62127843418185) (lf 1071986469458493610)) (node (node (lf 120409073885339) (lf 3482023) (lf 120409073885339) (lf 120409073885339)) (lf 105015911276699) (lf 136904298930377) (lf 8855513644349823500462)) (node (node (lf 12013838499) (lf 10200743943) (lf 12013838499) (lf 12013838499)) (lf 97926090784102505085681668) (lf 140202699612367) (lf 69826438225983))) (node (node (node (lf 9887797121271134814212) (lf 3309863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 139649252048936) (lf 129205167055019) (lf 129205167055019)) (lf 981897982156300482) (lf 131407143526567)) (node (node (lf 47830433718291) (lf 3539285) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824099) (lf 136355548954736) (lf 12550824099) (lf 12550824099)) (lf 1744981) (lf 132507057873069)) (node (node (lf 12684861595) (lf 3309947) (lf 12684861595) (lf 12684861595)) (lf 12685107357) (lf 120960977551514) (lf 141303419363561)) (node (node (lf 88255274378863047984037892) (lf 15301640199) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1630279) (lf 12986944728738600452128) (lf 141304358904033)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 14227767313) (lf 11745435815) (lf 11745435815)) (lf 127008023044291) (lf 9445746396616225063072)) (node (node (lf 1302663) (lf 3359035) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 136352864600136) (lf 12684992677) (lf 12684992677)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 10330428896601853558792) (lf 3490145) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 101167016493206) (lf 188022797295638) (lf 62129856897103)) (node (node (lf 12819112095) (lf 11275378728) (lf 12819112095) (lf 12819112095)) (lf 4228259873) (lf 15101305037) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3293455) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218129416) (lf 16643981329) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 119310502125765) (lf 1603340847750348836)) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 131955757547606) (lf 16040468655) (lf 16040468655)) (lf 16040730831) (lf 61030211084363)) (node (node (lf 6789122479188201341064) (lf 3391851) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16711622809) (lf 123709622509769) (lf 132507192058031)) (node (node (lf 123705863954585) (lf 15436128358) (lf 123705863954585) (lf 123705863954585)) (lf 15235342531) (lf 123710025195735) (lf 17248919741))) (node (node (node (lf 79791760605864921497911300) (lf 3195163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 46731190542357) (lf 3244363) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494582086001678942224) (lf 126459138850916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 101553901283135817486237712) (lf 62129722712165)) (node (node (lf 120409073868947) (lf 3375481) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844221082) (lf 9150593986187843240136) (lf 1974385)) (node (node (lf 15235080355) (lf 12482723847) (lf 15235080355) (lf 15235080355)) (lf 117111747289283) (lf 9371954918371161194702) (lf 141304358756543))) (node (node (node (lf 1286277) (lf 3424553) (lf 1286277) (lf 1286277)) (node (lf 1053944578930204834) (lf 14631256122) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5167996997) (lf 1071984270166999206)) (node (node (lf 10256777031044682629126) (lf 3473751) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 169328817668132) (lf 186922681532436) (lf 15906726093)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 4228341791) (lf 53332555767837) (lf 141303419347153)) (node (node (lf 125905692598437) (lf 15704342535) (lf 125905692598437) (lf 125905692598437)) (lf 56630151028807) (lf 1585320401323032608) (lf 141303956250849)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 1785873) (lf 127005338427555) (lf 127005338427555)) (lf 8486466157489772093574) (lf 15369789603)) (node (node (lf 1695903) (lf 3309887) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 1695823) (lf 136905372803273)) (node (node (lf 101715094462613) (lf 3391845) (lf 101715094462613) (lf 101715094462613)) (lf 466985) (lf 122610110881943) (lf 69826438324327)) (node (node (lf 14966579355) (lf 13422862408) (lf 14966579355) (lf 14966579355)) (lf 1441185969645944864) (lf 8265136760400524181660) (lf 141303956054201))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 128107668906183) (lf 128108474425509)) (node (node (lf 10134659219) (lf 3162439) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 15302606948) (lf 12819226791) (lf 12819226791)) (lf 14966972615) (lf 131407546245291)) (node (node (lf 7969822190145161576584) (lf 3309933) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455803985946) (lf 119311441666201) (lf 131407411994831)) (node (node (lf 1008894837821472912) (lf 16107217008) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 55530236715075) (lf 123710025162959) (lf 17181802684))) (node (node (node (lf 7379454313395251101828) (lf 3359011) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994736881380318609451) (lf 117659019165736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1486246156383641666) (lf 196819494158374)) (node (node (lf 86321931657363) (lf 3211601) (lf 86321931657363) (lf 86321931657363)) (node (lf 132503030833321) (lf 139653278580836) (lf 132503030833321) (lf 132503030833321)) (lf 132505178579145) (lf 59930565189677)) (node (node (lf 2214830101) (lf 3473785) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 9150593986187708924056) (lf 62129722499121)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 125907840344261) (lf 9371954918370892693662) (lf 140754602934462))) (node (node (node (lf 1679517) (lf 3162411) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 128655343566906) (lf 3288703013) (lf 3288703013)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 118208171548823) (lf 3244381) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337337364) (lf 119311307415701) (lf 132507057823917)) (node (node (lf 8117414157133615939732) (lf 3539327) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11732696719070832476190) (lf 123709890978005) (lf 9445818464107210014928)) (node (node (lf 1026915284316102788) (lf 16643981319) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 56630687883331) (lf 123710025179297) (lf 3195139)))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 15301640209) (lf 1384489) (lf 1384489)) (lf 40136939708425) (lf 15772442819)) (node (node (lf 139273) (lf 3440961) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 5302214727) (lf 9150666052579048063176)) (node (node (lf 119307280507017) (lf 3539301) (lf 119307280507017) (lf 119307280507017)) (lf 8120639529) (lf 122060287959190) (lf 69826438291503)) (node (node (lf 1318945) (lf 14362386518) (lf 1318945) (lf 1318945)) (lf 4765294659) (lf 53332690001951) (lf 140754200232120))) (node (node (node (lf 1122439) (lf 3277079) (lf 1122439) (lf 1122439)) (node (lf 128104447385737) (lf 117657945423896) (lf 128104447385737) (lf 128104447385737)) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 12013756563) (lf 3375433) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 16644784248) (lf 1450033) (lf 1450033)) (lf 1712209) (lf 131407411962027)) (node (node (lf 1270046982769180699) (lf 3375473) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 103916399648939) (lf 123709622493337) (lf 140203773452495)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 46734412161093) (lf 140202833862815) (lf 2089087))) (node (node (node (lf 368645) (lf 3227941) (lf 368645) (lf 368645)) (node (lf 129204227498147) (lf 126455112319016) (lf 129204227498147) (lf 129204227498147)) (lf 120410416439491) (lf 128108608643239)) (node (node (lf 702645114753925252) (lf 3391829) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1080961228892078224) (lf 139653412798566) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8855378520966094717072) (lf 13429720636300764741676)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 4094124061) (lf 122610245001371) (lf 13577312605488510795824)) (node (node (lf 3020234789) (lf 1785863) (lf 3020234789) (lf 3020234789)) (lf 8412634141899923931268) (lf 53332690051105) (lf 17249067249))) (node (node (node (lf 385041) (lf 3178801) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 116561655005256) (lf 7315365933) (lf 7315365933)) (lf 100344827939109294114947140) (lf 136905372803303)) (node (node (lf 14429708439) (lf 3211615) (lf 14429708439) (lf 14429708439)) (lf 12819308711) (lf 120960776315028) (lf 15906676909)) (node (node (lf 4228128799) (lf 1106053) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 121510733455565) (lf 9445818464106941382832)) (node (node (lf 56628003282983) (lf 10200743953) (lf 56628003282983) (lf 56628003282983)) (lf 113812943986883) (lf 141302345474265) (lf 3260675))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 12483436602) (lf 96218610196643) (lf 96218610196643)) (lf 127008023060679) (lf 9445746397716005191840)) (node (node (lf 1302673) (lf 3473717) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 126457259802696) (lf 11879686309) (lf 11879686309)) (lf 14027432133) (lf 128108608430249)) (node (node (lf 31337759301653) (lf 3408225) (lf 31337759301653) (lf 31337759301653)) (lf 12819161239) (lf 52232641372183) (lf 62129856929871)) (node (node (lf 6375858207) (lf 10200743941) (lf 6375858207) (lf 6375858207)) (lf 4228358193) (lf 123709890928845) (lf 3080313))) (node (node (node (lf 303109) (lf 3211535) (lf 303109) (lf 303109)) (node (lf 10920724719606218145828) (lf 15704662122) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1477224663142154248) (lf 195720318328900)) (node (node (lf 1319057) (lf 3391811) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 119307280490633) (lf 3506535) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 119311441764553) (lf 132507192090799)) (node (node (lf 6509830173) (lf 15301640197) (lf 6509830173) (lf 6509830173)) (lf 13624713411) (lf 12913153249393488019486) (lf 876603))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 128653061865496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8560226109437932765320) (lf 1062975421309026468)) (node (node (lf 46731190509587) (lf 3539273) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672361) (lf 131956428636256) (lf 62125695672361) (lf 62125695672361)) (lf 62128917192781) (lf 1062978719843958954)) (node (node (lf 102815008776339) (lf 3506545) (lf 102815008776339) (lf 102815008776339)) (lf 105015911211163) (lf 123709622395033) (lf 9372026984762365821102)) (node (node (lf 15235063971) (lf 10201653272) (lf 15235063971) (lf 15235063971)) (lf 97926681079912863791333380) (lf 140202699612319) (lf 1720444884026638398))) (node (node (node (lf 1286289) (lf 3326247) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 1053955576194228418) (lf 127008828350631)) (node (node (lf 47830836387863) (lf 3359063) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 139654083887216) (lf 12550824083) (lf 12550824083)) (lf 51132995510293) (lf 15906726117)) (node (node (lf 14832345243) (lf 3342715) (lf 14832345243) (lf 14832345243)) (lf 103916332482716) (lf 122060489179290) (lf 132507192074449)) (node (node (lf 95119098552483) (lf 15301927012) (lf 95119098552483) (lf 95119098552483)) (lf 47833655337027) (lf 1585320401457348640) (lf 17249018097)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 14228267092) (lf 127005338443943) (lf 127005338443943)) (lf 127008023109831) (lf 15504023779)) (node (node (lf 1433735) (lf 3391803) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 139651399532616) (lf 15906218149) (lf 15906218149)) (lf 15906480325) (lf 136904835899593)) (node (node (lf 10330428900450345598984) (lf 3514795) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104465954029718) (lf 188022327394326) (lf 62129856897071)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 4094042145) (lf 15101304989) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3326223) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 16644186232) (lf 101716168335525) (lf 101716168335525)) (lf 128106595147973) (lf 1603340847750348836)) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 136353804124246) (lf 11745452199) (lf 11745452199)) (lf 13893198023) (lf 13355938164705535279146)) (node (node (lf 7969714099905612644488) (lf 3441003) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614182553) (lf 136904298930391) (lf 140203907735759)) (node (node (lf 123705863938201) (lf 15704342533) (lf 123705863938201) (lf 123705863938201)) (lf 15235375299) (lf 123710025195727) (lf 17248788669))) (node (node (node (lf 110512261243017) (lf 3244315) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841543503907) (lf 102265856147496) (lf 25841543503907) (lf 25841543503907)) (lf 1663051) (lf 196819964190790)) (node (node (lf 5704458261) (lf 3342667) (lf 5704458261) (lf 5704458261)) (node (lf 97318524526761) (lf 128658162139236) (lf 97318524526761) (lf 97318524526761)) (lf 123709085573321) (lf 62129722712141)) (node (node (lf 837756402579759250) (lf 3408249) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 8265118743802991411352) (lf 62129856946257)) (node (node (lf 12013887651) (lf 12483354682) (lf 12013887651) (lf 12013887651)) (lf 125907840311491) (lf 8265145767599913156766) (lf 140203773386943))) (node (node (node (lf 1417349) (lf 3457321) (lf 1417349) (lf 1417349)) (node (lf 1053944579064422562) (lf 123157785346106) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7315497035) (lf 1044962122311188646)) (node (node (lf 10268893331) (lf 3490135) (lf 10268893331) (lf 10268893331)) (lf 169328817668116) (lf 1531274456545656852) (lf 15906726061)) (node (node (lf 12684861589) (lf 3441023) (lf 12684861589) (lf 12684861589)) (lf 8523341883) (lf 1567305453124878364) (lf 141303419347121)) (node (node (lf 774711505958748292) (lf 15704580202) (lf 774711505958748292) (lf 774711505958748292)) (lf 56630687899719) (lf 123710025212121) (lf 1157564758855909600)))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 15503515811) (lf 1786001) (lf 15503515811) (lf 15503515811)) (lf 8486466157489704943750) (lf 15772475619)) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 5436465223) (lf 136905372803241)) (node (node (lf 119307280507029) (lf 3424613) (lf 119307280507029) (lf 119307280507029)) (lf 466969) (lf 119311441649815) (lf 61030076833871)) (node (node (lf 12819095703) (lf 14227767301) (lf 12819095703) (lf 12819095703)) (lf 1441185969377509408) (lf 1826911) (lf 136904835801273))) (node (node (node (lf 188423) (lf 3162391) (lf 188423) (lf 188423)) (node (lf 128104447402121) (lf 102264782405656) (lf 128104447402121) (lf 128104447402121)) (lf 128106595147913) (lf 130307497681093)) (node (node (lf 10403094675) (lf 3211591) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 15436824678) (lf 16040452263) (lf 16040452263)) (lf 16040714439) (lf 130307900334283)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559987) (lf 136903762043033) (lf 131407411994799)) (node (node (lf 1335331) (lf 16643981317) (lf 1335331) (lf 1335331)) (lf 46734412128323) (lf 140202833862871) (lf 17181671612))) (node (node (node (lf 237585) (lf 3391779) (lf 237585) (lf 237585)) (node (lf 102816082665643) (lf 14631108648) (lf 102816082665643) (lf 102816082665643)) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 117108257235091) (lf 3244369) (lf 117108257235091) (lf 117108257235091)) (node (lf 797232803100295312) (lf 128658296356966) (lf 797232803100295312) (lf 797232803100295312)) (lf 132506252353741) (lf 62129722662989)) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (lf 499771) (lf 122610379350219) (lf 1657386792662171728)) (node (node (lf 2751766563) (lf 14228185172) (lf 2751766563) (lf 2751766563)) (lf 125908377215173) (lf 9371950412022486253726) (lf 1153061708313116862))) (node (node (node (lf 1679533) (lf 3195179) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 131953878499386) (lf 7315267629) (lf 7315267629)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 14429659287) (lf 3277149) (lf 14429659287) (lf 14429659287)) (lf 12819308723) (lf 121510330671253) (lf 16175177933)) (node (node (lf 1302559) (lf 57349) (lf 1302559) (lf 1302559)) (lf 12819325103) (lf 123709890977997) (lf 9445818464107210014896)) (node (node (lf 1368103) (lf 16644104312) (lf 1368103) (lf 1368103)) (lf 56630687948871) (lf 141302345490641) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 3260685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 15302008932) (lf 26940786663461) (lf 26940786663461)) (lf 44535120437257) (lf 15772442787)) (node (node (lf 270353) (lf 3473729) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (lf 6375989323) (lf 9150666052579048063144)) (node (node (lf 119309428007063) (lf 3359079) (lf 119309428007063) (lf 119309428007063)) (lf 8120639513) (lf 118761685827734) (lf 110621361574202983892762670)) (node (node (lf 53328528793625) (lf 1785861) (lf 53328528793625) (lf 53328528793625)) (lf 5033730115) (lf 69825498701903) (lf 136904768684216))) (node (node (node (lf 1237127) (lf 3375385) (lf 1237127) (lf 1237127)) (node (lf 128105521225897) (lf 14630977560) (lf 128105521225897) (lf 128105521225897)) (lf 128106595131529) (lf 130307497435301)) (node (node (lf 801725406134829203) (lf 3408201) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719401) (lf 17047437438) (lf 3288719401) (lf 3288719401)) (lf 53331750412361) (lf 129207851638955)) (node (node (lf 87421711769747) (lf 3408241) (lf 87421711769747) (lf 87421711769747)) (lf 103916399648923) (lf 136903762026697) (lf 140203773452463)) (node (node (lf 1306066984232058915) (lf 1187847) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 55530505183301) (lf 122610245099727) (lf 8523735135))) (node (node (node (lf 368669) (lf 3162407) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 128654135607336) (lf 129205167038635) (lf 129205167038635)) (lf 129206509461699) (lf 131407277777095)) (node (node (lf 954848892909928580) (lf 3424597) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1532083) (lf 131957099724906) (lf 1532083) (lf 1532083)) (lf 8855446076609906966672) (lf 132507057873125)) (node (node (lf 6241624093) (lf 3195259) (lf 6241624093) (lf 6241624093)) (lf 499757) (lf 122060556427466) (lf 1657386792661942320)) (node (node (lf 55528357437477) (lf 1785991) (lf 55528357437477) (lf 55528357437477)) (lf 8412670170696942895236) (lf 53332689952801) (lf 17249067233))) (node (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 117661166649416) (lf 11879686315) (lf 11879686315)) (lf 14027432139) (lf 132506789404873)) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819308695) (lf 118761551593620) (lf 8855504637150434525356)) (node (node (lf 6375612447) (lf 139269) (lf 6375612447) (lf 6375612447)) (lf 140200551866527) (lf 14832853205) (lf 9445818463007429755056)) (node (node (lf 56628003266595) (lf 10201735192) (lf 56628003266595) (lf 56628003266595)) (lf 118210990497987) (lf 141302345474209) (lf 3285391))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 13422362641) (lf 11342766243) (lf 11342766243)) (lf 118211393151171) (lf 9445746397716005126304)) (node (node (lf 1433745) (lf 3506485) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 128656283091016) (lf 12685025453) (lf 12685025453)) (lf 14832771277) (lf 136905372803301)) (node (node (lf 10330320810210796666888) (lf 3440993) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104465954128038) (lf 188022797295686) (lf 62129856929839)) (node (node (lf 10805829787) (lf 10201636888) (lf 10805829787) (lf 10805829787)) (lf 4228358177) (lf 15101305045) (lf 25233924152))) (node (node (node (lf 565253) (lf 3244303) (lf 565253) (lf 565253)) (node (lf 10920724715757726105608) (lf 16107044881) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1477224663142137864) (lf 195720318328868)) (node (node (lf 1450129) (lf 3424579) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 126458199326806) (lf 11879702695) (lf 11879702695)) (lf 14027448519) (lf 1925227)) (node (node (lf 119309428007061) (lf 3539303) (lf 119309428007061) (lf 119309428007061)) (lf 12416524441) (lf 136903762043093) (lf 140203907735783)) (node (node (lf 6509830169) (lf 15301910628) (lf 6509830169) (lf 6509830169)) (lf 15235326147) (lf 12913288357932668928030) (lf 207816154234938))) (node (node (node (lf 79790579942186610048679940) (lf 3522841) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118009301034123400) (lf 131951596797976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 5704425491) (lf 3162443) (lf 5704425491) (lf 5704425491)) (node (lf 7583703085) (lf 136354475212896) (lf 7583703085) (lf 7583703085)) (lf 62128917192777) (lf 1071985919098699946)) (node (node (lf 120407194820755) (lf 3539313) (lf 120407194820755) (lf 120407194820755)) (lf 102816351084699) (lf 136904298930329) (lf 9372026984762097385646)) (node (node (lf 11476983971) (lf 11274616839) (lf 11476983971) (lf 11476983971)) (lf 117111478853827) (lf 140202699579599) (lf 141304358887647))) (node (node (node (lf 1417361) (lf 3375401) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 1679437) (lf 131407143297191)) (node (node (lf 47830836371475) (lf 3408215) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825508373) (lf 139654620758136) (lf 3825508373) (lf 3825508373)) (lf 186923151433796) (lf 130307900350669)) (node (node (lf 10805813397) (lf 3416479) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 1810525) (lf 141303419347177)) (node (node (lf 125905424130211) (lf 15435874311) (lf 125905424130211) (lf 125905424130211)) (lf 56629748359235) (lf 12986944728738600452128) (lf 17249018081)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 14362001425) (lf 15503532199) (lf 15503532199)) (lf 7896134315035445444742) (lf 15772459235)) (node (node (lf 1695879) (lf 3440955) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 117661971955796) (lf 15906349229) (lf 15906349229)) (lf 15906611405) (lf 136904835899561)) (node (node (lf 10330428900450345582600) (lf 3539297) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 104465551376534) (lf 1540282755446259734) (lf 69826572574799)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 1441185969646010416) (lf 14832804045) (lf 141303956185305))) (node (node (node (lf 1613957) (lf 3522835) (lf 1613957) (lf 1613957)) (node (lf 128104447402149) (lf 17046683665) (lf 128104447402149) (lf 128104447402149)) (lf 119311039013063) (lf 130307766132963)) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 139652339056726) (lf 12819226795) (lf 12819226795)) (lf 14966972619) (lf 131407546245347)) (node (node (lf 7969822190145161576596) (lf 3506539) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136351858360472) (lf 123709622509721) (lf 140203907735727)) (node (node (lf 725166411895472272) (lf 15704563818) (lf 725166411895472272) (lf 725166411895472272)) (lf 1017924579749298371) (lf 140202833862875) (lf 15906611389))) (node (node (node (lf 6198790635083801870468) (lf 3277083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 109962437656616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1486230763086635074) (lf 196819964190758)) (node (node (lf 5704491029) (lf 3457357) (lf 5704491029) (lf 5704491029)) (node (lf 132503030849709) (lf 131956697071716) (lf 132503030849709) (lf 132503030849709)) (lf 132505178595529) (lf 62129722712109)) (node (node (lf 981871590655615122) (lf 3424633) (lf 981871590655615122) (lf 981871590655615122)) (lf 846779546229620890) (lf 9150593986187843240088) (lf 62129856946225)) (node (node (lf 15235113123) (lf 13422362631) (lf 15235113123) (lf 15235113123)) (lf 125908377182403) (lf 9371954918371161194654) (lf 140754603065566))) (node (node (node (lf 1679493) (lf 3506473) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 3539287) (lf 118207768879251) (lf 118207768879251)) (lf 169328549068820) (lf 121510599237829) (lf 16175177957)) (node (node (lf 14832345237) (lf 3473791) (lf 14832345237) (lf 14832345237)) (lf 8523341871) (lf 1567305453124812828) (lf 141303419314385)) (node (node (lf 1026913085091496068) (lf 16107044871) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 47834057990211) (lf 141302345490653) (lf 3162371)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 15033171985) (lf 15503581351) (lf 15503581351)) (lf 1646665) (lf 15504007363)) (node (node (lf 927837191354318982) (lf 3375425) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 6376005711) (lf 132506789159081)) (node (node (lf 119307817394327) (lf 3457381) (lf 119307817394327) (lf 119307817394327)) (lf 991289) (lf 122609976533143) (lf 61030076833839)) (node (node (lf 14966579351) (lf 14228168788) (lf 14966579351) (lf 14966579351)) (lf 1441184869865881632) (lf 53332690001999) (lf 140754200363224))) (node (node (node (lf 319495) (lf 3211543) (lf 319495) (lf 319495)) (node (lf 101716705222821) (lf 109961363914776) (lf 101716705222821) (lf 101716705222821)) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 12013707411) (lf 3227975) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 15705260138) (lf 16040583343) (lf 16040583343)) (lf 16040845519) (lf 130307900137643)) (node (node (lf 1269787) (lf 3211631) (lf 1269787) (lf 1269787)) (lf 105016045559979) (lf 123709622493385) (lf 140203773485263)) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (lf 55530505150531) (lf 123710025162911) (lf 15839494332))) (node (node (node (lf 368657) (lf 3178789) (lf 368657) (lf 368657)) (node (lf 129204361732267) (lf 123156577386536) (lf 129204361732267) (lf 129204361732267)) (lf 120410282221763) (lf 131407277777123)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 131956831289446) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 132506252353737) (lf 62129722662957)) (node (node (lf 6241394717) (lf 3539321) (lf 6241394717) (lf 6241394717)) (lf 4094124077) (lf 122610379350171) (lf 1657386792662171696)) (node (node (lf 55528088969251) (lf 14362001415) (lf 55528088969251) (lf 55528088969251)) (lf 125908377247941) (lf 1843297) (lf 140203706269886))) (node (node (node (lf 918828892453732484) (lf 3244331) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 136351925076026) (lf 4094009381) (lf 4094009381)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (lf 12416606375) (lf 120960776315076) (lf 16175177901)) (node (node (lf 2214846491) (lf 1105925) (lf 2214846491) (lf 2214846491)) (lf 12819325087) (lf 15101305051) (lf 8892402629997261095088)) (node (node (lf 25841275035683) (lf 17046683655) (lf 25841275035683) (lf 25841275035683)) (lf 98530627489893313900199942) (lf 141302345490593) (lf 3227907)))) (node (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 15435874321) (lf 22542605918217) (lf 22542605918217)) (lf 1477224663142154308) (lf 8634112179769926238370)) (node (node (lf 401425) (lf 3506497) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 139652204838996) (lf 4228243495) (lf 4228243495)) (lf 6375989319) (lf 8855486620552901755048)) (node (node (lf 88520954912905) (lf 3408231) (lf 88520954912905) (lf 88520954912905)) (lf 3825541145) (lf 999917878962077846) (lf 132507192090855)) (node (node (lf 6509830175) (lf 1785989) (lf 6509830175) (lf 6509830175)) (lf 5033746499) (lf 69825498701855) (lf 1153058409375531192))) (node (node (node (lf 1368199) (lf 3408153) (lf 1368199) (lf 1368199)) (node (lf 6789194545579406164104) (lf 123155503644696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107668971721) (lf 1062977070778040516)) (node (node (lf 1220629) (lf 3424585) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 125359358771296) (lf 62125695688745) (lf 62125695688745)) (lf 62128917192783) (lf 1071986469458690250)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (lf 103916399583387) (lf 119311307448473) (lf 9372026984762366017742)) (node (node (lf 11208532131) (lf 1105937) (lf 11208532131) (lf 11208532131)) (lf 55531042054213) (lf 140202699612375) (lf 8523735103))) (node (node (node (lf 630813) (lf 3211559) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 131952670539816) (lf 102816082649251) (lf 102816082649251)) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 954848893111279748) (lf 3473749) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1466531) (lf 136355146301546) (lf 1466531) (lf 1466531)) (lf 8855446076609906933904) (lf 16175177963)) (node (node (lf 10805813403) (lf 3219847) (lf 10805813403) (lf 10805813403)) (lf 499741) (lf 122060556427418) (lf 1657386792527724592)) (node (node (lf 6778331173) (lf 15033171975) (lf 6778331173) (lf 6778331173)) (lf 8412670172895966150788) (lf 53332555735073) (lf 141304358969585))) (node (node (node (lf 385055) (lf 3375413) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 14631370824) (lf 11611234469) (lf 11611234469)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 1253401) (lf 3318163) (lf 1253401) (lf 1253401)) (lf 12416508055) (lf 120960574849172) (lf 1957999)) (node (node (lf 6375596059) (lf 1187845) (lf 6375596059) (lf 6375596059)) (lf 17114325167) (lf 121510733455517) (lf 1859763)) (node (node (lf 10846892702916925472774) (lf 11274616849) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 127007083520195) (lf 141302345441489) (lf 3326211))))))
set_option maxRecDepth 524288 in
private def p2115874 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xdec3e887d90b7e2a8c5638785129a200c440894b101a23942ca856312521edc1a9836306c201dc18b845705da02fc28580e1167e0d4405e825f003924a62268b3515861e8456487db158a1f645588ac70f0a252c406892913c228645a6837b0b862c3c36487ab09060d341a5846504960ab43bf83a90d5a19c43808ac0961f11a459a8ac30f422b245588a1913462c3c3e387b506c60d8403b87b109062cb419e8562965b2cd456187a11592278450c8ab1161e2d343e682b10b7e0ad42e2835102962cb45b68ac696df24744b5886696db0c3c183832b01f92cb659a8ac30f422b245878ab10f9a278450c8b4d05620d443c084690f8e1ed41b189a306c201dc3d886f9157e1cbc5628b1d165a07c2587c469166a2b0c3d08ac9156228644f08b6d0f922c3c258856106721ed25b6c46915622db45b98b6e96eb120c3d84b73867a157a5b7cb3515861e8456487d30fb22b1c5b687db158a2dbc50c89a306c601dc2348ab10abe0c5c1a98787129a200c44082eb03a62ac40a5846913c2268c2ae8781163a115c55f8b718c2600725b7c36116db11a459a8ac315621edc580855e96d309541a64b0f86fa0dec04b446985ba2cd45618ab10b0228644d1858300ee0d842be8a930f422b244f08a1716d20d241a5824b0506095412c81490296155c00e80970732124c3d987d90fb62b1c56287d70f021bfc3088abf0f0a1b2c4a5894d129e203440188051252244c49f86ad0c4a1d54234844f077e2c3a5b5c4e707c60ec41d74b69966a2b0c3d0837915912d9e30c878096cb184c3c04b638e5a1f6c3e74b6192262d7e4b3894c96bb250c4914af995f200225adc37906952d660e9864496af0b741a54b3986fa17243eb4b3786761e0259acb37166a098c132825d143227844d18b391562118422f8459003a025c03b814b05ca160c1a581990abd2d560a5855e96a7201c48b4b51877e139a5a7c50b09d22d1e5a388e4966f2cd4131825d143227844d18b37156205240a58143012e2c9458380770d7e160425b855c966f2cd412e8ab11432268c2b18b370b0601da5a6c5c50b86025a5a5c6150f012d262738b47901a23625a1c6450c7e1a3c0f64b21801207845904b378b02158a59aca1913462cd459b877f069e2d0c558836306c2158c5a2c58100ed2d0e59a8b370efe2ce41a74b4186c62c1a59bcb35143227844d18ab1166e118459c834f167f0b8c172801c96730d8c59c4b378d8a2c1c2c18562966b28644d18b3502c62ce45838b36967b1b04363828f090601da59acb351346278459e82e3003a2ac450c89a302862c1c5934b3d934627845928a190692064459e86c10d8e120c59f801d1562050c22f8077012e0a3415981d0967f11845584b3d832228644f089a3056e025c2588b371562050c5834b3b8fb21f4a59cca1913462ac41b0845900ed2cde4f089a30d8a186c30e801d166b052c5584b33904a2cc603187f510312c7619f8163067205240a58b1d06a628644f089a3166200745938ac30f421b2c564836100ee160422b83170aba1e1c2e1894d129e025c40188051102244c49f82eb0c4a077c1d88a57092212ec3aa875f0dfe1c0415d8ac1041a0ae2598ca1913c22cb40e88b3115861b0436284b1056a025a598c1f506a60c5c3c3894b129a2034401891d11020bac0ef8a5704122b04597c7010c9d2cb60da83531432268c50b89df1342186430e8ac115861c04365836100ee119c2c083170f0e252c4a6894f101a200c402891d1102244c49f864d05da18943aa839b083202fc1d88495099213fc4688a9316571fc40638b298fde0022593c61b08c21b12592c61b0c3a007258ec1631432268c147807709061234247846702960cfc1a989e1142e277c4d083170f0e25344018881163a0bac176801d03b2078405f839909fe2a4c06380cf16470024590c0630fde2c7e4ad8816963b268c50c8143160e2b0c3d08ac9036a1b2450b89df1342220448986250c4e2c740e886191602157456083530b2a16fc3808aa3062e1e1c176894b129e02fc406880509fe239449f8a930a0e1d541dc83bf018e0fd4264800911a2256c3f74b1d934628640a18b0715861e84564814913c215742e1809703be081452b4b018f422b240a1814b029228644f089a31602025c2e1855d08b6115400e807705c609645844b1b8fb21f3a580c7a11592050c50c89a306f62c04241807705062c3616e834896031e84564837b0286052c50c89e1134615742ca85bf15462c041a4877f05c61ed400e87d90f8e2b1c3c2894b129a203440188e5123a244c2838b0d07c601dc24683ae96030dec3648a1913c2268c12582550562097c03b801d08ce123437a8ac516022b1c58cc7d90fa12c06551878316022c5e2838b1591ca2c4e4068b1192961e12580c3991546285c1f183af0c2e2b0438083f507da2c044a5894f101a2014494893f0d5a1d542278b0f8992231c4ad88d0961b1b2437d8289157e0ae4313862503ea077c1d88a57075e08341f1865315812c2e48e864c96130de41a44b078dda1bac03b4b0588be2c0e2e1855c96031e145634aff8efe2bb257ec4050a310fee1fd8afb88b60eba57cc0830fe6257c4124af7904a020a57ac0bf01792bce1d383a50d7d2bc6193813295df03d428e4aed841e19b2575c14d001601da574c02b016a05840a6808500ed) (ReplayFast.packedGroup 6 0x2f1c2734c9d9776189a463c95b118d326e1d2847f07bd32663da87b30b22303264bc20f048d3256109866a99272dd42314c5b881a316a648c48b07b1323e24583de991b1cac3bd4c8b807a010429089d8991318343214c87863201140874c85955e149c54f4c838aca157429080b90b060532640c51b085e14825a2c583168931fe201866898bf317c4404c7d8a52147263dc67d0cd531e618b878898ef2d843c24c73932a31cc5f84c7589d631ce46d8c71900625343c24c6d92da318e5ff87849183250c4604c5b8e5219a2626c6c90c7d31266248520986f1e245f88c15977a25325e5c28b00ed2ee615e8985136a2ee41888bcb0f3230543cd4bef901224625e5c9b50fce26845dc8027004a0084189898917de1a3c34c8695134a26445e589b097df03844da8bb906220c4c4c487e713420af44c28c6313321e742a48c6d186e26444dc88d90f461664406898d11ca0b742838bef06152fb6195879a977326d4013802500462fb41778881110a200c4038869122e2ee431489b1134a1a3c626898897db26d415e8985004e00940118c5b05de221c40488e10f3a15045f64c6f8c2a19a2636c7d91369316e62d89b498d7194c634c1f50615305601380210a8215242a389951322268460a8bf098cf2034632c8e50a0d318e15e898518c314d43ce4c1591b6237c4018807117a245c60a8426986f150461b4b358e422cd23adc6c90eb5317e4b38868982b2ee460a4c5d97760bca62dc2bd06562612474c95111d131664b588e498ab131c46e8c210bc13136012802118630b241154bd396fe24425dcc68718a50af615e89b506460af45e989b4970b0fb432648f98c1e1e02416c95b11f12006041880110590af65dc80e5062a2e14012802300420bbc15e8881110e200c404883f11c2043c5f889950a72069c4d04b85804a008c010831505de2204401883f021e069c62a4975872a1d442f448c3898e17a2436c91d12d622ea15ec2bd034e26840cd8027004a008c010879b0f2e30c41948991131221b4115886910de200c40488db1186109c25d860b0ace161c276899490db0094011838d05920bcc4d888850d0e201c4d28917187d0af60108023021e210c40388c110da009c012879b18620ca44c88989170a108c113822b057a0fb44ba4bb981c2266418a8bb8988b052c2b24bb9988a26842968bb8988b009c0118021188a149c4ca84eb11b6200c41f8c56988b31140118021189a315e0d3810e989b210c4038c4c988b311462ac7e71341311601280230042069c6224c53987e2692611cc2309d9314646d89671209313e2ef8426989b14741f18027004223042118c311321312e1d18410989319943c04c4782960d42438c80b10e121ae4a8886a97f72fec4354c45821e2f3c41f4c4397922df2620c59d0f8930fe01380250c5130f61ea863e981b1bd46064c3b87da30e6384864c986f2fc44ca4c358e12193a619c20f0cd52d6e16e8b5a9863009c01280210f361e5c19486930d1a26244d889a5059208ac3148c2f981e21a2616c5c718571cec3e74c29880a19a2613cc17107d2f563e88bd50fa530961598096984723742f58c21900a241a60fc67b0f2d30761f1864c9837305c44c4c19908a20244aa8788982f259c4404c15898e26c2609c5ab0a35304645e8c0f92ce244a606c6f700ed302e4aa8c09921a2112603cb7f120530162da87d29807101428f4c0187a213da5ffc805129d21264ad884897fb253c5fdc95111352fe6402894f0f0d2fde2b38bf586a61ed2425c95f10952fce16e830897e3009c01184ea97df0fb410789a897db13ac4ca4beb900e21b25f4c5bd08be15925f3c6fb00ed2f9639387d097c7102c2904be1976e21fa5efc5270f392f76293879a972f2e5c1134ba7974e21b25edc5c10a412f665c482ea97af15cc2af4889901622225eac5c90e5e025a5e9c02500462f463c5894d179f259c44082ee979b20244704bcb898e109c45e8803122618a25e4c4eb178f245c4a188de978b0bbc5e1c8e1178324344434bbf917a2ef64b388da97772d4c4424bb98a3616ac4ce4bb792d625a25dac64d17672dfc4a54bb196c21e2a5d7c94f12a224fa5d6c5bf0a412eae1f5864c975323045d3c94312a525f617082df003925d64be800112ea020c1018827174b2524430488b901a222a5cbcb9710d92e8e4a5878a9743009401182ee973f10145c64b9d87aa112a5cdc6750f2d2e6640488c2972f201c4a9878c972b1b943d94b9387ea141c251864c9723101433648b7929222da5c7c3f50a0d2e36292851c97171c9c3bd4b898f162d7e5af8880970b009c0108b84970f14b433d87eb0f2d2e162118495084d2e0e20285310a392e0643f8b7f92d624725bec3bf0c512dd62408b7496f7149c28d4b798c86190424686f300ed2d3625a8b4c96ef1cf425a809696e309943634b6d8e3e1b1a5a6c2b7012d2cd63ef87ce963b186400e4b0f89060a0c03b4469966a2b0c3d08ac908d22c3c494c3790fad11a64948b1d067a11a258ecb3515862ac43d08ac913c228645a6837b161e1f4459a8ac308d20d4c558892902961e8456489e113461f643ed8ac7158a1e043c2894d1006220418b82eb03a62c7455f8b018c222dc2234cb3515862ac4494846916021eda596c25f06a124a659a8ac30f422b244d18a19156211a458789e1169a)) (q (ReplayFast.packedGroup 6 0x33a445086271222203448e8d57188602a405387df17161dec51086ff0c9a0fb4504853d0a9235926b4c0cd13f9228636588a11451359e16487569acb27f40668a0c9ac71e845124ce9944a33a44304d538b5e181a674c3b3144a33a431386cb14521a4c5048b7d1aa533a6488880d19d21a4c33d8a091a9e28826a9ca0d1aa62852674c78f00ce188403486fd0f6233a42b38917100e237c6b0c4e7077e329e6608a0898870ecc512862100d2019c621853d141a329c3c7869314521bf43658627122e201c46f84e91abf159c3d84ca79aae1f646ab8c430a7a28341d98a250c4202a405380a300d2019c65386271222245c4068807123a237c27484eb0ace0ec422283e30f621bf45c5877b1442357637f864c9ab7029c0518329192d356662c887e9aaf21845124d5587c61112621cc431411354e2788621010a01a403289830fbe15f427f87b507b60e941d380190ac61e046a8c33d029935362be84fe988728941d98c43141a188403480671a9a1bf443087d919ce1ec26a6ca2510c235341d987df0f3219ec5108d4f101a244431386c919ce34aa6a7c3ed0fbe239448e85070c9a165437f87ce9a9b0ecc51280a9014e1e4c3ca8ca70ef6189c37f8911101a24743d08a31171634fa6a4c329061522863f28ca689e30ecc51280bf114227f42788a0d1a9215245048c43877e310a6a5cc7716f935265168a25076622844fe84f1017e28343c2894d1006236c48984e90c4e159c6a444f18a8213c45168785129a200c48986271a931b243658a291a8f34ac4304d4585e6350e1a987b69a8306742f44d3f970a288269ec0a701460c4464b4d3b98ee189a69cc78d16c2189a69bc2150ce134d610a866c9a6715dc3da4d31834e230a697c4650ac934b63ed87b29a571f6c3d84d2997120bca693ccbb077e2f22691c0170032187c3c048a181fe348a405c80b1141348e044806900ca260c50a80df01b613c400c80b508ca158a690c7490ef53436389864c876728940e983b31006247c6388a2d1a4634846864d25834e321a691cc71145a077c1948a009a43029c051823f049207d434a868314522cbc5104d1f9432347626387549a37131c3af4c7198e20eca68cc3ed0ca5345e389864e843b08741c747fd80c620743fe88f50ae134563f487b09a27159c1d884fe9a231b243db46d18da2343e1e0862487670ecc686c1df1401342e33d8d098fca1e62653c0a9014e1b243658ca69a0f26f44bf80990186032c5914d058fca1ec2681c7d90f611fd63d087a514620de450243b383a6029c05187f514420ecc516868319e533d6298852714120efc50643b38fea288448981d3144a029c05183b319ea33ca67ec6cb0c4933d633f86250d9628a21d9c7f51442244c44081d3144a26f44bf80a7014602641d8862319ea28a41078243047e1a14188832714121e344fe8cbb077a0ecc4a5894f12aa07640f08a0d101a201440488e5120e24fc4228cfd1422340c0d08063102e1fc43f780090182143420d810a8343068406481089a0726f44bf809901c600243f787f1102e018c0648d0186be0bb267fc367061d33f64fe89bd12fe026403289830a46286426381a70ebe1d542f585e905821c142b384ff017e036c08480ab03062be267dc00910be1fce4af87f299f302a40518685080a111267bc1a7072d2cce5998082963f018c58f885c99eb074c3fa8a21014e028c33f8cf3841e090a667c27704e60e5a3faca25199e28a436587010fe933c6436841e8feb244c0e9862519b228b43c2894b129e2034402891d127e193c3ab81b704e61fd2677c0c30215336666c8a09077e2834293853914222864676c3ed098e336e3aa893b161725ac5854cd9814e028c34c8cda8feb086c46d8881137a25fc05380a301321e144a5894f101a201448e893f0c9e19343aa875703ea0e6c2378419047e0c4466c87f50fe62064456800900c60f0c0628ceb85da05742744cd9852e26f442f81fe999f289466787db10c31e8451847f98106209c3fc886103fd333e32481d30152029c0518089010e336436487790efa1bfc3a486950d2e28b43d88ccf047e338e0fa8ce299d3339c5064ccf945a0c443c5894b101a24743268ccf19cf15f450a4ce581920bb2667ca0907da28441f18ccf0a42285408e85770aa5337606684ea99b3244c0e9862519ba28b418b8cd899c7193c589cb131239337e0d385e899b328940e983b119b228241df8a0d19ba28b43c58955101221144a78805120e252c406891d19be1c4c51886ff0fa20de4670c7a51409337e32683e307da106420d8a110a4614a450c89fd034e17a4086859501c2148266ec0a701461a5466dc3290491336605480a701461a5c3bd8243088a092437f81f507c60c44328891d101a252c3c583291459335e2bb8a1499ab0c5c1aa82ea99a702a405186270c522df436583b1141228a434b8444971702a405387db171533463658cba999f0fb45088ccd8b7e2852665c81700c53326188878a998f077c5be4cc599762822659c5951965330e1218a00998315244fe8cbf819a13a265ec685064a280265dc3bf0c4932e61df8cb798ee189265ac31d0f1132ce2ae8a1499630334657cbc90c492ca63f88b28995b16ac50a4cab87da141a654c785019a32966528954994f1df45144ca5979a13a2651c0cd05d932861df8625193f) (ReplayFast.packedGroup 6 0x23845e082ec9a7f1f3c37f8d3f0e4e1cc45148de3944a0ecc6e74de18c661e02638ca250d9631c43134827904e020a6efcbb50f093776339863e9bb71bbc6964d3d864a34f45004dd98bd6242e486890a9baf00640a58d2e96032c0450e4dd5888628226e6c2dd0f0135be1d88624961b1eb41a08dcd161a1c843eb4b0d961a021c0338d6f04d1374e0e687809b9f1b2c3134dcd8f5a0d04043808500ce01943eb82dd06920d2c6e7814f002e37343c04dcf8296373c3c04dd188c22c9c1a385649b9f022404389c11306201c59287429b9b1aec1344dcb81c2143a6e4cd9f1431371e1bc87d0999b31644814341999a0d0404480850afa161c2e64dc592d624ea6dfccad0f0d33366668dbe9b87029405180f51b830cac0994dbf86820224042857d0b0e17426dec7010c9936ee1a986c90f6535761f18d5c9b7302fc4b44db786ce36c43ab4d6d8fb21d7c3ae86c90dfe1c046b68a249b631bfc3e84cad814a028c188832313fa03d4294813296af03d463e4969876213f2402c1df0c4d200e1d88442868301a40328341100616d42df859290070d04506859500d201945188cad1432164c2aa8557100a28a44018d56901b14d44fe48039006029c05486df0ef21bfc5ab8db1101a25a43e2836706da281416e87810d760d426d8c91112961e1451686930d2a1a1c5048a01198e2872401cb570dbe159c4e089830ec61f9435f8a2d0efe2c943c28d79129a27f440180ef11b602f405f84e896af1b7c05480a71b5e1bfc3be87ad0fca28b463687c50f460d9c5ab8a049b5f02a4053877b0f521dda6d6c67b0ef520160348065195a164c2aa8a31100a36bc6b1480594620d046568a1900d201942c985550ace16545068dad1412201451687851296203448e89690f4228945188db10c2a36d63c082dd1b671e8c5024db18e9628c42ca80a9014602240438069130628843a387090c9e36c43e2864d03ea0f7c3d1836707c6281422182dd0a260c3a402ca310e96165405480a30112021c4e08069130614c46d28a210e8e1c243d08a251b5e36c41ef844307c6145c3268921100a25b43e287a306ce281416e878106120c3c30e8329043136c604380670036186c363878105ba099a6d6cd9f120a200c46d8dad1ac536be04380670dca183c362878105ba0b7c1334dad8f46139c50283bf05ba23e450e4dab8d9218926d4cd9f1b4f30843c24da58152028c20286810a6211226d1c5310f39368606682ee9b3f131c2f04cad995a0d026bbc0cd1aed36764b68d9b92a224826c2c1df05d62eec5be4c9f877e327c3164b6b8dbe1d223f8c6150d7d17b607a81328683022404283410ba615dc2ea4341810a02242f685cd0aaa28345088d850b2a1fc41a082df145a1dfc2ca85671382260c170801d18f2252c4a6880d1006239446d8b6b0a0d0d065068a190ace202416f87d90f321dfc50885671382260c6cd8a1d19d20d043988a21169e2824219843b075e0b8400e43418efe021c03387d10d8e0d041334d9b9422159c33a868d0d0e28845048a291b330fb4263850711ca203448185e090130cac4044d9780ce260c0e181ec901328344fe854d0622330406688e11012221c6b9c2ed05ba35ca3f8c085011217b42e685571b0a16542b387f09ad3005c00c861e8fe31e045088a0d0fe228b43ec8d97169618344038a1d09e2310c05e8ce90f3204746b44d97941a284450c80891382260c5108d930c22184c20a801d1b2e28242a683ed0a0e239440688d909d202fc07680bc9b2f02a405185490d1a27f422281a70762139c6cac8db100624142f24d93944228345088a1d169e28242a48cc913f936464828cd39006236c65f4b4f87da0efc2838b4709cd2c7605480a3011227040348983082a0f7c22247f1941a284450c87830a961e143c180a90146021c4e0806700ca260c4a5894d129e2034401880511ca236c48989070a16141c27484e70bc2179407080ad07c602fc1d8839b08de069405e8445164a289440387f104d200743088a1d18e2189c66986c90d3a34b41b2837906a11fc651289bd12fe02640da8613001228743f78c710fe2189c40b86d300c5201e4e089830c2e2c722f6ca0d0ace029405185ed169e201c5168d8b0f12253440188db09d2363e05f812d1ad1363630687809b17029405183110646362609989fc9b0b28344038a2d169e16542b38a19014a028c6bc89fd026604b418880bf194b32943c44d798646069c3c485e5184330844a748078112021440385ef0fb2174a403c79b142228342ca85671af217bc6bb8311019a13a446c88db11be2034401880711ca21a448b832914021e5c6c285069b0f077c1794d859b02288434086750cf6282450e8a291b0701140ef8c309b030f8c05480a307da28243468443143a35fe1d88d7d83be18a26bdc2c9045135e62ca8567143228346648d77865627f2664c0cd09d2236c4018905034e17925a7c0e1141a28442ca8567014a028c6bb8a2d0a162d3c47280bf019a20344fe894b199135de50685670b2a03845088d7713fa03345a74d77814a028c032898301da0cac06e81349993332409a4d7598b2252a6b9c355140935c640688e50a1535b604380670fa21f3c3d987b11ada0cdc1338d6f839a073c3c04d6d811201a436186c10aaa0eb42314d6b8152029c3908d658dbe1de2450ca250766))) (q (q (ReplayFast.packedGroup 6 0xfb45b58a311aee16646f34b6b91ba2d241a08b1b1bd637bc6f84921877e245e20f8bbf09cd237660887d9142a0d043e9836705f628845a48a290ace15dc50c857d141a2dac46e891f1242259c4a888db1ada358450e48dd969228a450a8577143230443ec83410fa60d9c17d8a211b5e21145b58ca711b6237446f896712a2250c44c893d1ada245c50e8d3f141215244fe8d4f06a61ecc36486270c4a1d5c0e982c919b22802653cb491452285460887d906820bec5108daf0ace21142be8a0d0c9a0fb46534d6d927e226c3ec86e50f660d4c70387990d1a1a3c5048a01098e0b246b64db38dae189a6c9c37906c9353e0d38e0707221e6418f8699140130465188db3108a0bec50a857d0ace0d042bb8a1916922dac51885990a060b743c0860f1b252dae0438089144a1d0c58d8860969321146f287e5143a2dac6b588a116912dae50a857d141a379450e87e5108a15dc50c82fb1442159c5188b6b0b321a4c5a78a089693289450a857d141a379450e884505f628842b38c110d2628241df8b491a9d38fe3ef87969c7b0b243af4e3b8c4a38de4898967127a359a6eac0a901460f8c1f68dd49c6719146e8cd970f0136be37f87090f9e28c2624c68d089611241e4841490130b7418742fb942a15f466b8daf05f6185442285030682159c3c0897d08c215946248dd10f521e5c40487989bff14f46ff4e2792a223726d7c681141219d450e867b05f6211450a83410ace15dc2be8a19141a0efc27388db12ce24146bb87d91c4935de5148a310b32367a17dca150ace289417d86750cf61a0450e8a2914121b2c2be8ca114190bee17d8c11144933a66e68a049823327c3cb42fb944a01a40448341142a0bec4038dd719c124564a8891485f7211460882fb19832e2c6ab42fb944a0bec64fc7d910c10bee2b38341108a28542bb8a190afa28346088c9f143a1e641888a290a06021c0448ce90f661b246bb89fd0a9a033466088e1121a221c6d78643085619b4334874505f61f4a6d7c1d305dd35de0338983138202242a4832d141228041648d1b127e254446e84e70762190c0f6801b037e103c3364ce9862228542be8a0d0ace0d4c3d7863f0c820ec40e984e711c224344438d7705e5327e5148a250766310c36580cd13fa152464f8a08982319d46748a1c908b27044c180850682285450888450f023044713484594220d044228a2d142a304471d853513fa15f450685671c6e38cc3088dae9c6f0d045088c110a422c964c189c101f22c92719c5210a6a27f4506808900d2387471b8daf943a33d41d98629122e250c46f80cd09d930465088845145a38ec2988a09142a15dc50c89c101120f8c71983ab082236bc30a860d1452289450e84c719ea1b2c20f8c110c4938ce50a83411c6538ee4228a2d14220d0428d8e3b0fb21f4c17e879a9c77260c4e08a110682285428d80f90a3238e43c08b251aad21064a888409c7338bc4be83a90ac938c635e8564967f0b241ca48bf92a222fa580c7810d7e1b0423081cd167d21165088b0114520d0442285210a3638c46d7c40b12fa1e0432c86611b5d38c650a83411382022471c853308220eac7184e39960228a451083e3142a15dc2be878313fa154c65a843312a636bc4a186ff12461932422ca150aee28642be8a0d1422038407a89fd196a0c8c0d38955121a211470d430386061e0271bc983138200744be8b649c3b006405c8d2e960328545808573143238742928a09098e14a44fe85670f0a253c4a889071c2538d635e83509c531c243818a210c2a2892586c341161a1f4a624c08500ca38b2580ca150aee286470e83410ace31243c2894d12a6253c4b3894312a2244c491889b120e2c047148e339c5638c61d485651c5e1e02714c5670682285470e8577143231243c2894d12ce244c4a989431246253c4a8889b120e2c047148a250f020b746704e29810a260c4e08e289c5725f43c04b0193062704715852101f22c946388b009c571dfc51089c101120f8c28a83ab0ca6193420881f50a660c2c18789fd06220d9c0d385eb0ea20e52624ca15141a38741a0808900d238ac29980f514121484205897d18921e042b2861508c92ea65d4841e92fb260c4e0897c989303d471787811892201c306830b029628741888327140a28041aa8d849c5f021403282dd1c5b0b840a64e2b942a15dc70e8783068202144c189c10aa6101429080f9100e1e04713c2dd1c4e28143d28a249c531e04713c52101f20b7416f8c8308c20072712c7310f9d388e37f87549c430efc2764e1f9872288270ec341142a15dc50c857d141a1e144aa890d108a146c07a89fd01c2069c1918e1b819a042270cc64d1c2f1c045124e15898e384e0d385ea9c231f6c39387ce9c1f141c3268e0d96ba23aa705c0a901462704044844908960f1c20a4e099bf222725b5c0a9014e021c0448daf16d61df2703c31107220e3c0d382c913fa0cb45004e0594021a642244e0381c204b44fe4e018cea19aa6ffc68d173937f66ba878c973b02a40518b9c9bf71d746fcc943128137de3f386089beb0fb46f9c4c7083d2cfe59f82669be3019c03287d90f661f4c1b283350f0137be04380890f521b945cd87429bdb04d44fe4deb810e0224307860d0e8537a63c28c15982a139a6f3cccd0a0d379637780a9014e1f94343877c9783) (ReplayFast.packedGroup 6 0xbc1ed43e1805e0f820f8c02d03e107be01681ee83db00b40f6482588fe209264dc02f19353aa6347879c9d4f09f416b4ea585ba37c2751c1a7062a0e42750c45f0ab93a7e22f86c49d3b117c35f4e9b8eea12ac3be4e9988be185439986be9d2f013409a4e9583ea0f8c336488392a2220a749c1eb0c813a46172834a9257259c4954e8f8dce1afc23f863e9d1b064c1a546e38dc21b8c03b4e8b8d921d5a744cb070f653a1e12e83489047208c0414e85850609a2741c48b0c893a062ca84bb0bd1394e72986469cff056c176481f80c623fc40f4e7d98c624fa73dc6c90c891fce3f980089cf3159c2ae48af929222ba73bc3531ceb02fc17648ad92be22b2739c6cb15311e7e34c85490f3d39c60e081f09cdf013409541c98392071c1a44e6d84d20d22735c6ff1cd30f8c3344e67809a15240994e658ace1792731c04d0895398639887d69cbf1bfc3eb4e5d9ae21e1272dc4d10c05396634c85310f3d395e13283489cab0d4c729c1d305d539460e982409c9f165428c4e4d8b7e1f5a725c2bb03ea08fa723c3e31c8d39260cd85e89c8f12ec2214e458d1e1e626e2c755123b371448e4da38d32368a721c6990f3935c66b8894a9c830f4c31f4e3986a20d240b18b3c9c0f020c411880e9c071b243af48b392b622ca6f8c20f060d37be10a830e9bcf01cc03886fc9b5f15f43da8d818abe1574147816316ea01da6bbc19503322dea69ac6191a6935b60858109034e295c0228a809ac3103c25384b50eed353e1bb8b4c9a7f16442c7807699b3162c2c68076994f165c2f48c65892a141a608c07300ea0d925eac19907052efe3c38bb30ca5248e5df89dd1822248c3ef8bd506fe319220cc4190bc131964918c1118c9322e0f38640977f304449187df0a0616fc3e987cf166a322c3978097032206542af85650a4216045df4c658702025a612c03f18493126397837b0fa130462e38b6297df00ac01784fc977f0ea42324b1593ba025a580c6870c8d253e14383649283149c27d49238fbe140c0328067108a1ed41b287df0a0621143da83531a561b246f28a1d1ad6248c3b087990f2e0c44293853519ea0ecc50689fd0c56033448d888905d9248e3ef8dc690ab077c42a8804922727d404b48e5832a148246dc5c907021f4a440c1630ac5208e4ad882290ab2eec1754825874a119240ccabb0a7a29fa1a1c64d17a61892126c02b02da3032082c02b005e13fa080ca1d049a0d0417d8a2d142a15dc50c8a21108a15f450685030152028c2b387851bd20d0c4a6894f12960ec41df89fd0a9e259c4a8896b1412110c22588db113623941f1865d0d0a19f4274850d0a0e28045148101020a166451887d706ce2cfa1a1ca21108a28542be8a0d05f615dc50c8a2d0152029405185670f0a37a44a6894f12960ec41e083bf0772259c4a8896b1412244c46d8881120e239427480bf103216645188343088604b41f18b48903302fc5048a21137a02a405280a3013225fc283850b0bc217941f180e1092a054c222812b07f21a1418888b51402257c40c8063102f076c3fac35d05d50d0e50a82fb145a0d040438067130627047088a2918e2185439887cf0f522c02126c845142a15f4506850305f615dc50c8a2d068226f404c85670686153c07f824d0f0a25344a9894b12ce250c4b588db12462394274864d1726194c2868507054202b42cd87ef810603a441489391075093617d8a2d162a21141f18a150afa0bec28185770ace0d045168a190686152c2a78a1d141a02a405187851bd225341d883c112ce111446d84e9049a28c43f787db1ad628943fa87d28fdf159c42282fb142a15dc50c857d0a0628341a08a2d0686153c2a583e3143a37a41e080a301520ec42228785129a259c46d84e9049a28c44a789511136254c4a189231282244c1fa8649137a029c04c897f14521a743f7850b0b36209432781f5019e0c9c11f81d30c4e1b5c031881712b6208c04182c10eba17740fa89bd014e028c04c897f047e074c31386d70ea6018c40b895b1046020c14f8317072920963c2894f12a2241c44d8953128625044a68967122626f404c897f0dfe1c34041882512be206442a85eb0e9a1d443138bbf019e018a5dfc27707262dae1b387d690ab02644bf85dd034a018c36b82c70ebd1fbe05f80a501460384193812a849b02fc5168a1d0f0a253c4a88907129a259c42a83f307ea192405280a30b32142c2f085e501c202b40cf81a502560934193869c849b105c4de809912fe1d2c34b84cb14022344469895b12be1fbc41188190012020c03181f903b209340de48e189ce2f1c3144343943a28341a188e114612d26070850c91c3192428180a90146021403289c101121e146f4895312960ec41df894312d63754504892311ca110c329850d082a07d407080190752159471c814d11bb0de418743438b321e146f4894b076225ac6ea8c6485f72d2451482fb14422dac46e8845142a15f42bb8a190682159c50e8a0d014a028c0428065130601a44708a310fb21f4c6d783431baa193448f892312ce250c46d88eb09d2143405f80cd1c050d0e1ef8c9b00320e9c2b2878106860532470c0a9014616643848b4f1412383c1f18dd508920ec434c84e7140223845f78d8096d723745a48845142a15dc50c82fb1442140c05480a3138202242b38c491412)) (q (ReplayFast.packedGroup 6 0x58c0b6856309fe3d5e2578824910315f43da87b1051e04146d7888102da01dc5ba8563016a3ada440c28f0afa041427d84ff0a7a12341ed8077074a22027aac71f0cd13d4e2b5856916613d4618d83589e9f211c4934f4d9182210a7a5c53517d93d265dd82ee9e8f03345e28cbe9e8b131c78c4f438cea3222793c5691e4d3d0641c80ea926b1b6403189349e7f149c3cb4f3d943e279c5994f3b92f60cac5254db9981e305c3148db905dd3ce62948f3781ea146a79ac3e30a313cce0fd81f915f13cc61aa82ec9e5f208c4554f2d8a5213da795c1d319a93ca63c28aba9e4f13042f04f258c8618fc14681ec9e470b241c74f2181ea0c221acc35903b60baa101c22b045206dc1014f1f859225ea78ec93b1e31324e3728c931a7e1ec278dcdf91e330b243ae4f1795ba131c5434c938df6183c3d9828b0502191436086c5079e12c46494f1598a2139a789cc6712953c461d881d319113c3e30786e50f621ecc31f848b1e1b05c42c94f0b87da383a784c2c906260e3a783c6750d1a2a12782c4b5081d3c0e30686750cd13c061ea8a8c9dff190432186c90dde0f545728a8d1dfb0b2468d4efb8c1a18fa77cc77f06113bde18d87869deb2734779cb5f18f13bc62a08bec9ddf03841844eed85922b92775c83310353ba626384249dcf1a043cb4ee5814202742f44b15942a2c52771c3c5001222c2770c54917d93b7e19587989dbb1e8c55e4edb8d921ec26afc6c91abd3b662b483c109cd3b5e0ef8ab2939b0d544e64ed58f4629aa769cabd156216645504ed184ae1b0a767c4a909661122766cebb07561472765c2651c713b2626284bf16653b1e10986709d8b099437186c09d871b8c35f4ec1812a12bc75fc6c7137e099a75ec08b011e173275dc041007a147226fc4a909bd3ae625984149d6f064c0a64eb5811202142e94eb389e228724fac00f0c1e27744fa45cb8b9612dc2e88091032e1d1c32e851c9d6312dc3a385cf8122174a2e5c5cf0126172a757c08f0116174a756c7630ece1afa753c61b0f0139c60cb80fc9a0b185c3344ae98146014a4fcc14d0ac527d630783cf08c213fc35f89bf0ac61b9c574416f89fa05bc27b49dd868215ec4ee49f181f20c224f6c03d007e0c324f4c07302992796020803f0ce127863228977838225da4eec5550afe26fc03b49d988c211642aa83db09ed275629e89d18d021e724e6c31303be0baa4e4c2df05c225224e2c461075d2706346879c937f1afc14186c692f7069c18f839692ef09fc0f6496b83ba189a4b3c2fb1a0900764d9801c92c3266c4b0495f932e257a4aec9a312b9256e4db895a92b326ec4ac4951935e25424a4c9931291250e4c38942927326ac49c490d934e243247fc98b11fd23c64c788f091db267c47640979306025a467c983119d23264c088c8807700a401d403192f200c244ac01f112925960168e7092c70a9475340538052014a027c029009d014601480508093026c02440478136011a025c09b009501260198048808f00cc023404b8066012a04bc97b012d005600a80968027004c04b40118022025a00ec9f1003925864ec801c92bf275400e495d93c200724adc9f5003925664fc801c92a327b400e494993a200724a1c9c5003924e64f4801c921b279400e48ff93920072478c9cd003923b64ee801c919f270400e48c9937e0072046c08d0039022e045801c8083010400e403f807e007201dc03b003900c6018801c912b25dc00e408f811e007201ec03d0039018e44a8062801322540044865912a219240ac8951029020e47f8082903b24e440e47ff92721ffa3fdc9390ff51fde4a487f690b7252442d4839929220e2419c9491065204e4a48812914b257c45248a992be23c2451c95f119121d64af887490b3257c42c485392b6214a439c95b10e521764ad885c906b256c41a482992a220a21d0c967074122364b3888c837b25ac0de40b1914602c2423c8a3108d20864868820914f2434476447b928611ea3d3c9610f4d22964ae87a690a725643d3482f92ca1e9a415c9630f4d11ee467847a874322941d04829914e0e82410c8a9074106f642981bc816320bc05840839056020a40ec8290105018e41080629037206c03147ff903a018a004c7ff00111fee3fd80088fef1fdc0044b718c3a2dc26b0c0411ac1348e05d8d229d1f183c74741a1862a0682755c70117091e7e196879e9a9f01046a74def85be37ba733c32d1ccd2dde0208b7696db18545b642cb813e0b2a0d4c09d0351034601180d083c700940f140eb806a03aa074c03501d107fe01b81fe840300dc1004203806e080a1fbc03907ed0fe601c83f8878b009c1e243c3804e0f0a264c0a1099101260108048808f008402344cb8142132a025c021009539c613f8e709d4f029c7534dc38a6a370a625c041189535ae3ed8d6a992300bc6484d5b8d06356a647c02f191d137e05484de882b010420a440f8082103a209c04108251046020841087bb00bc1ee40538076014a270c0a909c1136605484d889bb02a426e44db8152136a06dc02b01b5037601580dc85ab029c16a42d9814e0b6216dc0a705b506be05281ae836702940d9404f8076013a028c03b00a12d360208b4c81fb00f407e43d9805e0f6206fc02b01bd0b5e05382d683e700b40f941b1814a06c210cc03f04310f7e01783de87b7) (ReplayFast.packedGroup 6 0x242c724405394c628c44bd83971e76292c0cd81351382014a823ca630fca2b94164831306aa418443f8c1718b222644bd83971e76292c0cd854113821e745748a8d0cea04cc56d80e101ea411c557506194c61f94572831306aa0bb405f90611e01410e25f84c5033e0da45995015a086107a780c2c909fe13ec2a08a4b12f6226c45f901497f31e8c5318ae71dee253460b8bf9139a2b4a77fc5e102fa17aa5fccbf91e013a0e3078e831dfd417e26284770ea93c063d18a6315ce3bdc4a68c171dda1fb43778cd503a63c043d28edd15c2160477f4f0199aa074c37783310f4a1edc5708c111dff183c32286410ec61a2457983d897f31e8c5318ae706363bb482f83551eb22b4c3c3894d12a625544ab8c171bf230244058bf90b2a3c045258f390b2a0d5418d8c1705da02fc66a81d30dde28c456489bb1da615f42ae855f09fe1edc23f816300ee0a0477f8ff18f4a2b8277fca311376183c59e87631dfd3c061aa8a6315ce0c6c17680bf19aa07544fb89b915920cc407f81a71d4625ec060832f06ce0dac111810d01c23c0428180eb061220dc7c883990fe53c062ca8ed30afa3fc427f83d50aa12fe63d18ac914c62b9c7808abd14960c6c1aa8bf90a52415405f82ed16be3bda5fcc35506362fe44838a4b09c627dc4dc8ac9155e31e44a6894b182e316466a82ed03aa02fc7e590550a7e2a347db80d110622ca4831c3e50a0d3ede0d2815b0bc93c0618d83551eb22b4c65a8d791f6e25344a98c1711820bb467280bf1e0141862be8abca0bf1fb4776505d87aa416282dc0bf09fd416629284f6a02b0ec41ea90151519415e29484fa9e03159c2718a2f13721ff423a847109fe3d7c78050558afa13ea4e0c5491381414e03b905188fe158a827c4c7149d413632086450d1a0f62825c3191945412604f875ca08f0fb4287504581423b22821cc591175410633a879ca07f143c47588c11dd13e5618a8f9498c30cac630503d87c6141a81dc0f50a6a04ca4e8c54913a1370607a85351b8140e62a48681206f0cac3ce5035898e1d72819c6bf20631ea42ae502f8a622bf2816c36d1e130d54784502b894e1372814c2f70f01409e75b8562a04b14f47dd50239fe6157a810c4ad08c9407e7fd855ca03b19144bb86c4a03715ac80cc0cf09d1405e1708780a02b131c7af50138ce618343778640a0230db4807c3551d4540362638d9f02ae17a2805c4c30d9a1d52804c2df200f18743c0500585be2d92801c3531a21400602284229fff064c05e4ffd9fe6158a7fdc1930ac53fe62f484710bc93fde10b86709feb08441834ff382c202d406d4ee9807200cc77489ce9fe315f408284f709f6157c2ae80bf02c202d40a683a508fe0bb4049808506a6119458387b69cff1b943db435b86b639fa7f7cf5315ed3fb62128a069fd707541774fe98dca1912672c35b19c93f9e42089069f6f0c6c7db4fe5834e0e427f1cf330c9d3f867788a3c9fbf1e2455d4fdd83da070c3c04fdb830205ec0864fd9830a165c57b4fd783b60d6413a8c5f04552e265c482ec9fab004c47f4fd39182107a7e8c01312b53f3e77580d09f9b20d40744fcb815a142a7e4c4bd0bd10af60118021057a042a7e3c78714553f161ea86469f8703d40984fc1884e281a7dfc8871812042a7dec6150cd53eee1ea84f69f730f3c27b4fb797123d427dac0c709d13ece25085069f4f208c7d38af69f6318543384faf87822cca7d6c7b50f661bec5a240c590462bdc7a98ca509ce0f041dc8ccb018a1fca7d5c3bf08453ea60ee80cb90462bdc7a98ca50196030c7d3cccb076a1fca7d2c5990a153bb67768fa38f462b227cfcf53197d313e4438c09179a221446080cd008a0efc5a88c4f190d3e7630786409f37071c1334f658a6a3cda776cf651dba1e8c3d28a6315c23e6c5258319019a3e744438c17179a226465f85670f6a1ec41a986df1dda25ea7cec2ed05de0d4c0ef8b9515a53e6e3d187a515c2298c7cd8ae7062626ec518835501fe28bc4fb89b906623e7420b85491dce2b6c7cf8ad303be273442a8885110e1b245a98beb179a1ec43148567168a0f041dc826f09d23e8606780c71996206c594881303f201241134f9f972a1b94307868d0f6219041458b449f3b26ec51884e3151a36145698b950dca183c60887b1168a0a041458b2707b219127cdc7a30f4a2b84531831b0f12253460b89cd19aa2b4c0e986e50c1e1ec43228f998ace3e5e1d88de89f2b0d547b84f778a923dda7c9cbc109d13e4616f82e112b13e3e07a8f8d8a66101428e4f8b842a10347b14f898136027c115429b85360a841124f858f1225345de8f849f0f208c57b8ccb1ea60f042764f859046209c57b8ccb1ea60ed43fb8f83818e32921dac3b509cd3e064828d9e9eff27f46e18a109efb14c47734f7b86ca1ed27bccacf0e062b327bbc68d0f2d3dd62a48ee69ee71d5c3aa82bf1d913dc60668ea318360bb27b7c61d04b61b027b6c355033e0e427b5c56b034a17927b4c35b1ecf033c1764f659dba0cc43d187a51462298c54f8ae10afa22043da87b115ce0d4c37283131eb22b4a7b1c015002200fa7b0c60f0dd219127afc045084d3d7636a84c50ea93d6e3728d629eb3077c5ec4daf83be18b2419c0d11066209a6c0c7b51b021ec2440c57d0f6a1ec414781051b5e220437286f900ee)))) (q (q (q (ReplayFast.packedGroup 6 0x34e287fc5b916c517ce006800b001e260c4ad83170be642bc4a145f3801a002c00791071376260c4ad831700d600ac014913f0be625842979141025643f487f81b0a283144c07991330f9d17ce89f800f001a002c4c1895b00d600ac01487891296255c62c880b0be604ac070850b0b2a0c043e945f383360e441b387d30be643f289fc00f001a002c4c1895b005600a409880e11f86266c3c4830112961f4c62c85950a1544f60cd812aa27700bc015800f001a002c89cd11909fd44de285899aa26b069c1c8889b17fe32d2899c72f0e5a025a88dc00f001a002c88d4c4f83be313c177513180da00a4016824504920a9c16b512f801e003400586951afa23fa896c355222d44ae5e084eca25314d4893c32d0f35449616482249f8700ac0148fc2a2470c544a15121826a04c40c481b09307260c8844f159e2a367a815c02f005201bc223902b08953e06007800d00162d3c1df89ab09ce19ec5de8f810039447e1df911d83be23824c1c2dd130544662be88ec9307002c006800f1306446488dc5c511d944664c187d922321f4425b898f012e1ce43d289aea233260c0cc911906fe025a88cc00f001a002c2e188ec95d70e0404b498385ba003c006800b11da2c6c3ec87d3056e260c036806b00de0e0404b8aeb0962159288bc2dd11e14456397911386fe1f42888c1910ac9443e2ca87d2a21b3ed40f081d9019e442e1e083b9164544264dd910785ba1e8c4c751059e1624e2881c4af0ac544062938beea1ff062c3e950fd831a06c287dc1b1025543e629184fa8dd3078431346e78dd21b9c03b50f78a1a3834329486d90da109287ac69308952be61f983f515f12f2e3d987b10c8205c45e550f3870e0422878c36106c634fc03b848d0f6143be440857d0f6a1ec41b08363091a01da876c1430ac543ae0668bc109d543a626b8448a1cf0e8c20a50e589ae182a871c283069d43861a5828106a1437e3aa90dd975e1e1a14ec1870c0506ee14e81bb049d42d685a86249c771c0c71d50db981e24f286cc9150c4d428e2c387b10f6a0a3c85180770912435e300860b031a06ba851c16902da428a86ac46914d9434e50c801300222572590c1d916414346281865303ea0c1c185838101f93d5630a8f54a19b00e486650cf8a4e1462866cb31218d432e2e3873b0fad432630b861912a1431e24f818515ed431610783290489430e06082eca1831a440268446a17f18e431d84909d7f1dfc75f50bd8026005401e4f5986363d6285dc71f0cd542e6015802f0a0142de28e84b3189542d61d884f69bbb0f5c6ee499f8aee28544cf4fc18142026c7e0499f933e3362859c0bf171142c63f487b4a15f033465a8b5f05d909c60dc827104a142b66fe850aa157033408550a9818e1fda23dc4c308f53efe011802117722e847df8984a14f211c47750a5817e4262789cf130f0d328e18a8ca2a1471f9c2c385010c16181425484850f2e10e426d50a182d2427e1478364a13b250427e8585213710b41d183daa13315cc27d50978aee267a84ac6bf21270ea4256840ea123366c5c24dcf83be373a847c8d1099142366fc8754a11700cc01b89e32113077c113504981424122843c0a5015221143034be78df22f9a842cf8903be286a841c3bb083d41fe30786e5005a00bc322507ba0fe41ea840c02b005e265c2c38500a0ff029405483410c1541f62c384faa0f702940548608a0f300e401a850ca0ef132483ac06311ad41ce1e086d51b5d41c61aa8f22a0df161c7dd506d939a2aca835c5370ae63eea57ec52b15f941a633d879c9feb0b7c7fa50678762139a832c5671a85412e18f903b834e0e527ebc6d70ead3cee0fc864e9e0313dc776c3a51c9311fc1ed4df58abe2fe67f984fe80a71e8c5318a2f13ee26e45648eed17f21f94572835506260b24724805315a6077c4e68885182e37e45f58899045608944bd83971e760e3c021829f1496066c0d285dd20761d7c55786d50dae2cc47ec40539592392453187e515ca0b241898355145e27dc4dc8053110a21fc4438c171bf231645e6889912f60e5c79d838f1496066c0d2817d0bb60da44e08ae9151a40ec68d8ed3155e165c7ec8827107237d454f8fb509ce03a41dd850d1662106c7eb4df58b2a0cc478085410afa157c06a80d90266063c0a6405394c60c4c1aa82eb03aa074c17680bf06b22b2472487e515ca3c0454f8f692096031c5258053113622fc6fa87a515c21b9430786410f221a3457480f50a6a04c26facac9155e1e9457086e50c1e1904322868d0cea0ec45468df515b53f4e1f6841e80a7298c1648a2f13ee26e41cb838f00a605f42ed85dd06d2152429a8a8d155e165c7ec8fa716621fcc46f83bb07ca3f4a780c59514c60b245648f010afa3b4c293851900a613f41f1889b07620f5445f8df31519392653187e515ca0b2418983551c922b4c0ef89cd110a21fc60b8beb18b22264115822512f60e5c79d838f008607d4525819b06ce40ec1868aaf01c2142a830c8131035411e2be84f69c93298c3f28ae505920c4c1aa8e49110a21fc60b8df918b222644bd83971e76292c0cd89c115d22a34263875d0dfe40ec557850707c60fb47818ada9c93298c189835505d6074c17680bf208e2a7c8258a4b0fca2b9416487a515c21b9430786410f1e1e44346805315d22a3444f8135098e) (ReplayFast.packedGroup 6 0x34005885911fe0c6c3c185f3005e00a40168649233a0074164878712a637e45ae90430d921914323860f0d4626bc380875d0c9a193c25d83e303ea110c8cb8307061e04741975043801e0034005885911fe467400e82c906361e1c4a9907f1bf2410a8cec02f005a46743778644a33b216430789af0c9243ec4dd919d0fb617cc00687d10fa644cc39791a3832e468610c830ea33b0de43d2898e843b255c405894d182e003c006800b11fe1e0c0fa919d06ce08728cec5f3060e0c3c07a832ea32f255c405894d182e0d9c3d089bb043b0de44c78355043a335287dc00f001a002c3d0907f12a1420684b87b0a08726bc380875690b30c5c007800b001a410c49c8789129a254c60b8b5d232e0d4c1ae835520fe26bc87d801d0e02193c0fa800f001600344d788f10c42467442c81b705de17cc007800d00161e848404859843621648cfc85f03fd46764d785f300da003414982690f422c244dd485983ea002c007800d11e2086c2f9885903c61e841779081937623b41bc9081060e265c19380cd1285466614f9198a33706dc1754b1f963e07fa8ccc297071d465e3c4895316ba43ec83f9197135d410e017802d2085465e007800d001600742f987a50f4223c44dd88ed06f242044cb90af130e0c9c18491311d4a03d4348893913363aac4c94fe98c1e3fa287dc6ef21f546562f584970995464e2f591918ea60e5a882c7e5183d1ace007800d00161f443e986ff0b2a1acc8aa91048d6717cc036806b001a01bc04885c50326164c1a887b10d6609a28c7c37b069146361ae82eb04e709cc1c740b1818e02c28c5c35f034a45f28c4c52909f9461e1318350a0c3418402351858a522fba8c1c49f0c99455639d9154a303098c1bd8350a2ff09a41a74f6786be3d9a8bec78917fa0e428bdc5a107d2141a8bcc7ff11ea15ba8bbc6830f3945d62b984fea2e7165c7e44bc1819a2f0465f51719db618928b7c6932259313e0668c4ea2bf0ab41345159877a11c420f51538f12453e6ba850ca25b00bc01484d70a56112a87dc02f005a1a2c3235081805e00ac6a650438cf232227bdc00f001a002c4af853921010e761ce844e9d9322dc1fc4e7b8b8a157268ec04b021534462ae88ec93070c4411f45f3801e003400585f3003a1dfc017802d1ef6268c89689531bf243ec73d898b1306269c32186450d221b2468e89929307003c006800b1306256c7bd89a3225a253460b82dd131e33541aa914f21f6255c40589531bf217cc00e8979003e078482182c11a221d5426389491d920e441b5915f208a257c6728bef0a7e261a764c98112f2007c0d2819f1d913446006800b001e260c4ad912d129a305c16e898f19aa34442b38bbd0c4644ec2738996a0870034005800f05ba263c1aa914f21f63dec4d1912d12ae202c4a98df90be600744c08979003e0e5c3ae838f034a410a73dd0fb225a254c6fc894d182e003c006800b05ba263c2f9801d0efe00bc01682c9139a1d5c73d89a6a21312b404b50fba29e44b44a68c1705ba263c1aa82ed2212003c006800b1306256c7bd89a3225a253460b82dd131e33541aa806d00d60d9437f8d110ace255c4058955121617cc00e877f12f200bc00f802d22a6261c87d87d70fa216543d48fb70bc217943229159033e269c4d781e10e0e411287dc2f521f5454e7518d7906ce441e2ca87d69a23453c8b78987225a252c62c91071376454c89b8d110dfe3dec4d1912d129a305c005800f001a0b744c78105132e3da44ab880b12a637e42f9801d12f201b4035801f06ca1edc36487550eae0b0416390451edb0dac7b64d11a25a253460b82dd131e04144cb8f6922de261c036806b06ca34447bd89a3225a255c40589531bf2253460b800b001e003416e898f0be600744c1895b12f2007c8b8832711fe0b248388f510ebe0da41b59044a2e33dec035802b005243ec09590fd0fad44de07080f5226d43ee7bd806b005600a487d5153a20e26ec7bd912d129a305c16e898f020a265c7b4916f130e01b4035802b005216541b287b70d92454c37f87d705ea43ee1c0830121f5454e006800b001e0b744c783551ef6268c89689571016254c6fc85f3003a1d543ab85dd05820b1c8a98390a2df04144cb912d129a305c007800d0016260c4ad82dd131e0c740668f30a2db0c748574f7b85ba01b403590971ef61f748844c418e1e31028b5c70f0b421f120aac39502aa0e3a8b4c7dd0f9d459e237847109cd45968b1839102ae054c274516382ba056427451618a66146a8afc00f001a002c2f9801d130225e400f82c7070a3d9c764515d92aa242c4a98df90eba0e2c2f5515b8676099a8acc77f001e01bc3d987b70f8e1afc257855508c5455e2d787d2a2ab1cf404b515386ce003c006800b0be600744c1895b12f2007c2ca81850fae411437f90dea2a32cc40c18af68feb07843fa45f38be6442288bc36d222d453e007800d0016260c8a6c31712b5452613186c08be71f6c2f9511b8016003400788ec8be717cc88d9107229226ea88dc00f001a002c88d89bb0f46445a88dc5f30e5e1cb404b911b05ea1f4a8a5c33506c9452617a87d0a28f13941775145834617aa2f9c00d001e002c2f9913992be00bc0159138a2870c6c89f512d801e003400589830f0a256a2f9c00f001a002c89685f2a28310144d5513f83be)) (q (ReplayFast.packedGroup 6 0x30d461189270ace202c3da91a986a63a8a5fbc0cd107e21045de889b1c422fdc7515171834e033442c89a70bfa003c006800b01c2042441f883d181e2ef462c8fa512c214c44c983bf1c423e062b391709e9f002c006800f12061e643cd85d710b2269c89d8997130225e40158029003e3f0c2a481171336264c0958599077e03847c08fa50ace15a42b588e711d623a46078df9120e44bc3d8801d0d92131c68d87550bd20b1c160870f033e2cca481c00b001a003c2eb8859134e44ec4cb802b00521f947a7899b1206261c8a68549022e1e3c4c9812b2262038447f8fa511ce469e6078cc6a29b01ac01580292241240e7a7899b0b3244ec4cb800f001a002c3f2801d0bfa03340d38cc90ad6240c2f4914d0212429c7d2514d801e002c00684c7129212ec2cc85fd0be600bc01480e101ca0c24185836703ea453444d88e91b36141c61a83e313561a04222514d834e25e400f8ea3072a0d74884c2c12089240e89d89971e9e266c2cc800d0016003c42c89a7199215ac0d380cd0fca00742fe85f3130225e400f89071206243c7138841176e202c08480e101ca0c241b38ea3072a31041ae82c11f0d3d3e007800d00161f9400e913b132e17f42f98fc3128603340d38f4f120e243c4208d9b10160424070830906160d9c0fa8395186a0b244d590fb13153d3e007800b001a3f0c4a181a72276265c06687e5003a21644d385fd005e00a47a791090bd212ec26389490a62112c22186990d020f8c47f893903be30e45e7891ea21317cc005800d001e44ec4cb88ed0f02159c7e18943034e03343f285fd0b2a17642af855d229a210c44e81092022038447883090a4205241ba9108a29b003c005800d1f86250c00e8859134e23045ae914d0a621e3c4c99131077e3d7c47f514d801e0034005879d0a320f8c32c8c3912713d3e2fe802f0052003c006800b0bca17ac2ca84bb098e2524298844b0886146c34083e301c224e40848f4f187144f629c87e10f35448e1b78371166542e63ed87d29a1317f43c641178be601ac08b81b103160c222fec00f001a002c684895f229a0c44007800d0016448c035802b00523bc42a08135026242e40c485fd03613426007800d0016448c89e89bb1a12247c4738317136e46a48d34fc38a6a3f0a8d4c31100d600ac0148313131646b48d451a7801a002c00783110be60c2418380e101ea07d44cd8313131643ec49c91ab186a1a544d9513d801a002c0078311062e26dc18983151316261c87d8939227a469c8d28699129144f6035802b00520e048d48305025644f409851a980da00a4016823f048a1a546b651a58be60c2418380e101ea07d48d45155801a45548d251ad860a04ac098818b227b151c0d84d09801a002c0078d09062623fa684c317136e0c4489e9131062234228d5c02f0052003c006800b1f4a14344d183e307da25242a18446a34f0c443cc87df226144f642c89a7177a303c34c8993077e2df417384eaa1f700a401690c58d06431284bc5f306114206015802906ce0c1489e8392a0ff17cc185867101c20f8c206850d133541c61078df11ada08fa815c55d1ef712dc35f4f438e6e170c3eb4d6d85520b5a5f7c7d70ec61f4a575c0f50a5e304a48ec37f15d518260d7860890b300bc0168859136e24744d986ef16012476007800b001a21644db8bef127241fc4d7802f005a1d2c380891d0c8e1b247a191311ad93d0e016802f123a191c364907f135e003c005800d10b226dc5f789390e020ca46b6c8ff059235b43ab491d90b226dc5f7907f135e003c005800d12721c04347868d11fe264c48e8791059235b43ab875d0d92131c84089a29bef202c471491d801a21644db8bef123a1a3c68b868d1326003c00588ff20fe26bc49c87010be60c2c0ca8df71346131c1648d6d0eb937de3f3879b0a5a151c07e4d6d801a002c0078859136e0c4c5f7891d06ce251c405907111e20de487d4d17856608625f7c02f005a3d0a48ec74b20fe26bc42c89b7005e003c006800b005a24e4380891d0c8e1b245f78d17065244c268bc1f5001e002c00689390e0223fc10c82c9056a1d5c49f8d9b1a2e2c644dd4bef8e960034005800f0be60c1c187831106560ca4070894311fe0b243ab893f108237dc3cb8bef0fce265c81580cd1ad937de007800d001637dc02289490a8614f44d189971c37069c70d4df78216043406681a71ef6268a48ed07f135e003c005800d12721c043a58859136e17cc037868f0d1a23fc4c982c90626247410c8307061e1e5419587911286011484b8093032e03ec0c484db1bee266c4d183ed098e21b46de5097801e002c006894301c201ac07e81af2202265c066810b108637e43ae84bb212d2476006800b001e0c4c16489930e021d2c2f9806b00de025404884db123a0c1c187879506561e44070894301fa06bc0229101132e033408588431bf21d7484bc4c71346425c305491d801a002c0078313059207d415a891d234e0cac4a180450452219c5bf8d170fa226ea8d3c5f3234e0c2248ec7010fce1f644d189bb098e345c48e875ca34f03843cd91a72353266c1f690f6a34f0034005800f06263d2c880852d1286265c4d18045019a069c1148c87181221ba87dd0fb1375469615a8218a33b1e344a98df91acd216642c89ab0c1a465e2f98780a08707d41874859801e) (ReplayFast.packedGroup 6 0x2c47f802d0bfa00bc014802b0e1226cc35989b7065644044a18997034e0334174883f120a386c64389490a62146c74090f48d6721644d3800f001a002c47f81df005a17f43c18785227e0cbc4a68953230a303c60b8beb132e17fe3148d83076b11dc7a7402b876a446c35985bd210201ac2eb90fd10b2269c007800d001623fc01685fd005600a42ff81df065603d48c2812d12b6265c2998785132625346078b7c8d670ed442c89a7001e003400588ff005a17f4359908105fa14841f184010c9a264c5ae89530f1a26dc19591011286313c4cb46b3801a192401685fd0be61acc04a8219061e03d42ff46b38c9200b42fe85ff001e03d479b85210a6610422ffc00d0016003c47f85f312860cbc8808997019a0ba441f891f1c36410c32742e990b2269c04bc1df179d01b688d83b5001e003400586490bfa17cc03683790b7e0ba43e987d722aa0c3c07a89430fba268c35985ff06a62c2415880971e8609a2359c5fd11362ffc3c687d9136d0ed688d800f001a002c1da88fe8bff003c006800b11fe069c4bd839105920d9c4d982e922661f5a1dac98f0bfa21644d389cd182e25343c689b7001e002c00683552202265c6c289490a6200b44428b5d076a1e8c4dd43b58b7e146428d83e305fa397c32642e98be6003404880fb2341045e07d830e80df12ec15d8776805b00b41748992805b003c006800b0d66256c1da8117226223fc2fe878d12a637e44ab880b129631642f9802d1376240c4cd806f07c6143486880e113560c24201891c80df003c006800b003a0b2442c89a7005e00a40378445088e12ec3af8f190d921b2c37f895116d6247426e85ff0fa12dae036800d012a12a425287d70d860de41334903801e0034005801d059200bc014806f1206111422384bb0a5614cc78c89a309ba250c37f904b09522daa481c5f3001e003400583e30802101448e8939060e07d45df402d801e003400586b312b60ed408b801d226223fc2fe878d12a637e45ae890307c600b461c914112c1240e1648859134e00bc014800f001a002c22284bb0ebe3c6436586ff0e12254463789aa805b003c006800b0d66256c08b801d0bfa1e344a98b5d129631642f983e3187214344d580e108060c24840802c822f045c4c7800d0016003c1aa86b312b621644d3913b132e17f42f982e9129235d40168d0906120c1c4a68c17139a0bb44c580cd0416240c4c3402d931e0034005800f06aa0ed4359895b10b2269c2fe8029005a0d9c3c48f5912ae262c405824905760e3a6bac3b5001e003400586b312b617f40178029099e11141f184010806266c49c87891aea434208bc3b5005e00a4007800d0016045c4b082e9129244b44d1912f2102133c2008444a25f003c006800b0d66256c89d89970bfa17cc684830912aa302470d508186ee0dd404b42e9876a003c006800b0d66256c89d89970bfa21644d38029005a0efc3c6894d12ae303c4058d8313160914107824912720aec5be8fc3019a0ba44c390812349045e006800b001e00b41da86b312b644ec4cb85fd00521e244a6894b181e316408b89931b06262c122820f12720fb48684117a276003c006800b0d66256c2fe8789129631641da85f3022e0f8c28690d101c226ac184830b042e100c1bb8096822f140c017802b0052111422384d7099e153c08b89a30256038407891371f4a025c2ca89bb0e5e43ee1ba87d6a1a317f42f9850d177e0384634509783ea09127e9c859134e12ec26b8993077e3f4a83fc5770f61386e007800d0016038407a8e1b12853e860d38108920703c404b43b58bfa003c006800b0d66256c3c6895311822fac4a68c17177a303c42c89a72276265c4bc801f120626cc7d0898b0d2e19fc4c98939077e18945be827903b23f0c06380cd019e41fc2398479076a109c594880f008d41fe4c08979003e2cc4665881120e32ca402383e708453f0e5de84ea9f4321644d3800f001a002c0ef8d83129219f449c862907823d3e1dc8859134e077c4c08979003e0bbc40b80cd1f41360e42c8cc7134d240e2fe800f001a002c359895b0f1a252c62c895317d6253460b8c0f10b2269c2f9874b120623fc34e81df0592373c4e6822512a223c40fa8615060e0ddc1ba80970e6641fa481c74b0bfa003c006800b0d66256c3c6894b18b2254c5ae913b132e21642f9890312721a6c6c19097060e002c0fa820b0c9e30d437f89bb0fae16540cb9137012e171c7384d83801e002c006874b120624e44ab880b12a62d74036802b005200b41b38d6d047e07d41828c3513760de44c78355215e0e444c3819b1cdd240e2f9806d005200b483846b390b2269c89d89970bfa17cc007800d00161acc4d187e70f361e642a385430a5a250c4c9899b019a0efc27588d911be2dfc5a98beb225e00746c1898b21f624e41f690d1187226ea359d13b0bae240c4dd8f4f130e3f0c8a685491336264c4cb8859134e01b403587d90d660d943d987b50d92159c65046b38fb20de43594f4f920626ec2eb800b2276265c2f980ff17ee0c243ec8f4f0f361f4c289854c9e9f1e6c2988e710fa52fde1b383791f2a263a481c00d0016003c89d89970be6240c3cd87991e9e250c8b8830906160d9c0fa8bf712921a643408d1697ef002c007800d10b2269c0d380cd077e2fdc643898b21f61a5449c801d098e))) (q (q (ReplayFast.packedGroup 6 0x1e144a98df916ba261c27f86370cda24e4755870112c21d5487c8bc9898e25724c3c00b2232265c377801d0f0a25544858bc50f06233c5f380d902da1ed42f8895d130e15425e2c00b2232265c37c808f0dca11946884bbf801644644cb86c9011e233c476855f0aba120c2328b0702c213fc5b5cc771add268e00586210e9644644cb803f011a00ec46787b506a60a3c5908b0703e226ac0b689a309fe3d6421d824311fd2c8614786fd1bce2bae1e889bb89ee13fc29f80da936f14fc09649a78016269a4cbd119132e23b24d9c47f08c526be140915a93570a1c16b49a389f63bcc4d7499780161ec43db89a3003a1dfc04589970b2a26ac42c87e70be225644ad909912f2445c4d78be10f8926ae005808b0f6e265c3d889a30efe00f402088cf13561f645d687c70f96256c4f28785129a305c4d784ff09f626cc0058361067a0d8c82949b38016256c3c2894d182e0d4c18b82eb03a6255c405895d007e00ec60889ed1366250c2a8832f034e10ec1cb82bb048526ce3bf853f064e0f6c3518640935f0d4c05f831705d926ae005808b011e1fb42e989a78a4e3aea4d1c00b011600f4020808f1316257488c87b10f6e34ac3f2835312b2256c88b88ed132e174c63e894313370c8c89a49978abe2dcc4c9c1630299263e13682909317161c68a4987801600f4020852118fa2e342ca89431a6225224c0c27f04cd25e600586ff0e12279449c491d8b460dc43e249038b32178242cc7dd0f611ace1e083b916411aae2be87b71cee13fa2ffcb9307e6114441045f383ba087414d85f28bfb143424f850a843b189c4b5821c8be73ccc57b822504ea2cc214dc1fb0536193a161c0e50a1605f408441dd83ba08760eb8b22805b077c177402b83b20bba00fc5431dcd003606686088017002c4dd800d0f4226ba007c6150e6a4522006c02b058626aa005c00b001e003442c89a7005a007c4c3832711fe077c195895b0bfa1e344a68c1719aa23c401589ab06f208744d987db17c90876005800f001a21644d3802d003e261c19388ff03be0cac4ad85fd0f1a253460b8cd511e20de44a58c5912a62fac607802b135617cc1648dcf044a25440fa821d0c2a1cc4338830f13361f5c1f180e10b2a143a236c7310fa10ba63ed87d0858718548cb401f8016003c006801f227100be0c780fc805319fc619401f819a21644d380ff005626ac01685fd005e00a4007800d0016007c1ae8105110a305c5a98df917d622644a682e911fe0cbc161897b0c12268c4a485430d02112c25d84d708da007200fc0cd10b2269c2fe801f03be2f1406685ff09d518261df8bc9198d17fe2fe80cd10b2269c00f81df005a03fc10d832f05de22145a98cbf0ace17fc3c987b10d92189a2ffc0cd10b2269c2fe801f03be00ac4d5802d01fe086c197800f001600341df89490d020bbc4428b53179e24f4434802f0052112c25d846d220a26ca236c859134e077c01589ab0bfa003c006800b0592373c3ae822512a21bfc0fa8fbc876b1f9c2a18796803f00ac4d585fd13160ba44a689551812007a174c00f001a002c01683291a12256a00fc98b019a21644d38981005e00a4007800d003e002c60b82ef1ece07647e183c1077e0ee4598894905d220443428961009610140878447034e14ac4d1402b8016003c006802d00560ca44ad8327128644ec4cb8859134e17f410d8785129a25546048c17019a04147b38ca51f8621644d38981003e0f041df8b310ffe204447a804b021e069c2b742e9930225e400f8ccb16622ca440880e31a3904161ae81e105e501b62e0851a80d71044290402b8056266c007800d001623fc42c89a7005e00a403589a30bfe138c1da82e912b61e144a689531296255460788c118b2242c03689430a9e069c082894908da141c72385e888db003c005800d10b2269c47f802b133617fc174895b0f0a254c46083b5129a303c0368943020a2524271806b0a9e268c324802f005216542cc89bb08da0f8c22184470d3a1dbc3b287ce85d300ac4cd85ff00d6268c007800d001623fc01685fd0656250c06681a705d220fc4738905190e2524304859913762fdc3ec910e8c1300b401780290a0e17a41f184bb08861e5422245ff8016003c006913880d7003c006800b00d623b21dac02d0bfa003c006800b10d22fac4a9878d136e0cac4a180cd05d101b642c89a7001e003400588ff005a17f4195895b0f0a44fc0ef894d0c522df460b83b480d721644d3800f001a002c47f802d0bfa01b44cb806b0656256c3c2913f03be25344a98c0f182e2fac2ff446d8056266c42c89a7001e003400588ff0f0a254c5ae894b18b22e4c4a68c0f12aa17f44c08979003e14345df864d01ca038c0fd8f3315ee0ee441088a30c4a11b4355845080d7003c005800d128600ac4cd88ff005a17f442c89a7065e033417488bd020a25242a1806a820b0fb41df900080d717f4007800d001623fc4a180cd05d224f445e802d065e00ac4cd8649020a0074164806b09761d7437f8709137616bc58d406b80d600bc014800f0896110c3c884151d72024c3044105805e00a47e990f480db15cc082402b805a17f488d806d137600ac4d185ab15d6003c005800d128623fc19791010a5a265c28d8519019a03841f182e9107e247c0858c39008a26cc8b78948805701b44dd800f001a) (ReplayFast.packedGroup 6 0x34f46f651018ff2288405480a50146141c28685950b32038450c86030ace139c5de894d0f123f8e18881331a7a27f23fcc9bd0152028c04c897f21ea1e144a6895312962ef45ae8bb718b21fe48828a0922022834285850707c60fcc1fa8dd508920ec4348868909d628045148fcb0e121f140c08fe2a20b316465547f982021fe2880c6490a06382c34483d5145237543848b0aa1eb166450c8085010e022458a80a50b2a02a42bb86028ff328743fc8a190b3228743fc87851296253460780a5014643d44fe8e5d01c204cc6338dd5076218a40ef832714011fe63fc907aa1eb1e144a58c590f76140c04280890ba643d488084faa207157c58a510181fe021c042808920462c5287ac087010a02242838dd5193643c62ae8b148ff31e143c1895316ba253460780a901461fa45148c3907c60fb46ea8a090762112431481d912962edc4a98b5d0c9218844de80a9014a026408087e90c0628a434e85950e1230d461c821b0f8a24741fa836f0ff132760ef8c9d139943be34a90d186521e62724caf31c91345e1858d17061142f613286c4a147098c1a482b70d8142363098644a103149c27b5053891e05c403b4be1a00216345f08bbf20870d843d950018f6a1ec41b18bbe9fa724543144fbd89ae14dc3004fad8cfe3e2e106866a8c5b009c012862c9ec71e1c5b08cfc9e9f440c2af4c51819e3dac62884e89de727f400980150022250a766c4c50ad2240a765caab1e1229a2762c7d31ce20c3a761c43b1921347e0fa868f143a1a0c510869914121a5451487951a3e0bec3c78ebd8f6a364e3e8806700ca364a75dc6b51d5f158c58a4d1f8d921bfc327891f1b36303c49f8625077e283489e8d1e9d13029c05182430f2a08fa3b5c7dd0ed53a0631081010646069c3c68957101639de6a183909cbf0e441cb82991c8f0b1c5994e398736141a70dc6c90e9e360e3db8353072d002e00590ee9b03002c8784d75801642f25f3c00b17cd1b9e00586e69adf002c7444bcb80162f2a6a9c00b214534fe0058d809a3b002c7d64d1180163e2a684c00b1ec5324e0058c9299e3002c7624cd980163b2a046c00b011932660058eae98fb002c76149dd80162772045c00b011500f6005803c93db002c4f6408f8016023a01fc00b007d30360058eba8083002c02049e580162792603c00b1d992f960058d3e97c3002c66c4bcf801638e2371c00b0dc52f260058c98977f002c6064b4580162d12587c00b161d2de60058b789687002c5a14077801601da59ec00b16792c1e0058b069683002c5a049a3813225fc4cbc0cd034e04140878f9f1022012a3fec5bf16291dae05480a51aa50d062b183410ac9175688684e889e7002c020803b119e265c364911909e624345e787fd177e14f44ad85d5003a1e144a68c0f1ade13fc222824d0ed61ed22eac00b09e6243402087fd179e2efc29e895b132e1b2401d89a30f0a25346078d6f088a12242ea4bbf801600fc020877f0ffa19b449c8bcf223225245f087b5177e256c4d385410a721f943ec89611286257400e895907da131c0d385991872301c2f44bbf801644645f087b5132e13cc01f87fd121a1b24046803b0f0a2534607862703a62efc038880511fe090c3b682d6977f002c01f80410efe1ff43368939179e44645f087b509e624343c289531bf225244cb86c9119e3034583801d12a22efc38085f117921d525f0c00b2232265c2798bf709fe252401f80410efe1ff43368939179e00f44678be502da007458380db12a231f42a0896112b62c865898eaa8ffb2f3c2799119132e1ff429e85410f1e2fdc63b87b48ffb002c5e784f32232265c46787fd0f6a2f8421d84ff049a05b45838b2097c344643fe87b5179e13cc4cb86c9119e2f945f0895d0a762fdc63bc4ff18df05b406d4bf7891a0f6a5f2c6f5049a0f6c27f4be1801625244ad877f007e010400e869b098e19c43c286ff211a254a3fec00b12b62f3c279890d132e1b243bf803f007a01043b38785003a254c5df8df90be225743fe8961171a252434d84c71c4619c23fec00b179e256c279890d132e1d9c5df85f112ba16543c289571016253460791190d92138c3bf88c9112a140c75787c713ca1a6c313853f087618944a184ff034e35e41918ccf08ea1ff40a880da979f002c279890d2232265c020803b119e13ec27b83b1091a0f6c5e78c0d160e007459089510f6a17542248be112b631dc67e4be18016022c01e803b0fce1e440d8813301b52f3e0058997223213dc24684f307b60ec427d890d0d92010401d80d902da250c3da85d508921d9c00e862512362d4c40589530f0a256c3ec87e70d3225644ae88ff0592445c82545d5801613cc4868997011e1dac26e87e70bea2efc4ad44f3801644644cb808f0dca1be423284f30baa34424c3c7011e1513ce0059119130e256c8128949134e25844cb86e512a21bbc00e88cf17ce1bec3bf803f0082023401d853912ba131c27984ff076218dc3368939178b0fb46788dbc89e71dfc279816d0f6a1e4c3c782d7048e3c924c3c00b011e265c37286f908ca233c5f39119007a01045e285d5130e2e341ea853709fe3af40b085628bab002c04789970dca1be423288cf17ce44640458ebb09f605840b685630f6a3af43ee85d4930f002c4a49119132e1bbc00e86e512a21b243bf803f0082)) (q (ReplayFast.packedGroup 6 0x246448d8bcd111235fc6c38a0d1aae282429885490a8628444fe8a19197e03342b584eb1886185430e861b119e2c7405586990f1e1acc50087b5063238161a982f29aaf01a417d82bf0c4235fc6c38a0d12322e643a58067077e38144fe85350a8e284450c84c7083e0fb451086151aae1bf46814e0580d20bec15f86211afe361c50683bf12322f3466e4d878a7a362427f4d7f92322e645e6891116fe188415f806700ca3acc30a861d144207c43328a091afe149c2a08539142227f450c83ed098e194c21281f5008a3a245004d7f80ca199450480bf141a31761df84ea8ccb152429e80de857f0bec05480a70146019c0348e1f141a13dc27d83a7017e3fac5148d87143a0f6c6bf86150c321a044ea8a2508920c440f88665057e090c5008dcf03be31726bfc06905f6387c50684f7074e361c1ed8a1d1fd628a41d88d7f0152028c51087d9146243d4880896d122a366c3148c3903be0f8c7024feb8fca35fa70fcd7f1c3e1f945144e1f9b0e28746bf8feb1c3e282488d8a191fc638a4887511b9afe361c50e8feb1c3e28241df862512222edc17d80a9014a180c3f091198b2a445e8808a309c3f01a42718d87221a35fc17d8e1f221f1f645184e1fa1ea387c5ae896f220144361d383de9c3f02a4051844b088619641f18e1ea20338a43d08a250f4640f450250f5810e021404480690b2a440450885190a3632cc1d58b1508ca157c30e80b9119d3fae6c38a1d09c635fc17d8087010a022403486cb144a1f6430a861d0c3628c451088cf07be38a47f58c3916ba25bc3d18a05207a16545aa8b14a07b187430d88cf0efe021c04280890f8a0d9c58a814b1c6a158a7f5c3e31baa284407c851c9b27052c2b14d879afe1f645188d638c1e358a6bfc2fb0f2e35fc31787b09aff1e6c188879705f6019c0348a1d1b261ed43d883530d921bf430d8d7f141a13dc27d90b507b602fc48d86991112361c5004d7f943a1e5c6c98a2905f61ec43648d7f146238a403380690dfa1854510861b20f6286405480a309c60f7c7f18a090d32110c50083e3100a2f4c61c4fe3898e0efc3aa90db0c49364e6bf8a3105f61ec436f8d629aff1e5c17d80691afe28a460f86870d26288450e8a091b1213dc50683bf0f62248c3648761142218943e789110b2a44126c4c3a707b535fe17d87b50f62019c3a580690f2e18bc37e86af1b2533ce29c85430ff2283450483ed19e535164918a111bca228450e4cf3877e141c3128b9d981e239a59fc3a717ed1dae3b58b148ff328442da9086857f019c30c860d03e218540808a1d06a6029c05180690f6a1edc36486fd0fca1d9c5168317227e33cc50041f7814e028c1078327048d02b63fc8a21173a282481e80e10206351433c8a011b121e344aa88a7015a43d483140ad820640f407087f91442351433c8a011b121e344a5895311822fac3398a29173a28244de80a5014602644bf82bf017e02b409689fd01ca01146c78b3f174a1fdc0fb80c9019a208c1018a0d058a35fc2808ccb0762130c7af4b3f973a28243fc8a21020635143398a29207a038433c8a011b121e344a582bf21ea363c05180a5017e04b44fe804501ca02b44a98beb137a026441381f7167d0afe081903d01c21fe45108d450cf228046c4878d129625345de867314522e745048fe3020640f407087f91442351433c8a011b121e344a68c17137a02940518087010a01944bf80890f42289415f8feb0fee02ac07182ed13fa0d4c0968b1501ba15f473f42bf973a28243fc8a21020635143398a291b1e2edc81e80e10cf228046c4878d129a305c8868feb167d07de15f81f7045144364de809901ce209c388836f0f892cfe81e80e10ff228840818d450cf228046c489bd12fe1fcc41b8b3e9b1302940518d88967f2e7450487f91442040c6a286731452363c5db8679140240f44de80990f1a254c4ab8beb10162cfc0728045104e1c4415f87c5053e08a259fc0e9030205e459f4fe3a202159c6bf84e91419363e62c917a89f302fc27c4d45943a1e140808b9d129a303c6a28a09207a2ef488680e1077e363a6a2d03d01c22e7450487f9144201a43068617143a04041ed84f70f0a28344a683bf177a363a081c7f91442040c30a8d6282072e7450487f9144240f40708fe30f12252c62c895311822fac4a68bbd181e351450e81012202040c886ca0d143a021c042808900d21e8c3d08b15140a289427b83b107b618941d286c90ac61b141f2c33f0f6d040e07089bd014a028c04c897f077e141c27384eb07c60f9405f815b1f9604b44fe8103084e11c433681f5041e28040ee82269a8b3d6c3fc8a21207a03847f18789129a305c5de863f0c820ec40e98d8f141a443405f84f51a89363e05280a31b1e13aa886d05514293f8e05280a31fc540f6043808501121e144a58c590a163e948808b150aee28626bfc567142a15cc50c85991b512e763fc8b9d221a1e144a58c59129a303c6bf4d8986220c946c44d7f944204048808a1d0152028c81e84430d0a35fc500510d8ff22e740809101144202a4051844908960f8c1d18ded1e25440605480a50b2a16643018a189bdb029c05280a3062234f44fe8133026a02cc4678215048e0c6c5004b9d8ff2288405480a5014619dc5ce8449089628341f183b12202239c4538bbd12aa13ac3c480bf0622) (ReplayFast.packedGroup 6 0x2d744a98dbe8ef702a40538d0d0c9a28c437f87db0ef5260e0568a11144a1fe408086ab09f601a42788d89074e0ec415f8a2d085a2e340598807119e07140e589830d2e28046ab8b5312a63bda6abc4f107621fe46be8a1c815b289435584f1074e0ec415f8a2d0ff2287408080ad1462355c6e4861f038a072c4c18d2b0d9232da4c1c7f9143a0afc51680a7014628a434e89831ec537266ab87f9143a0afc516806909e236241d887850cfa25345148c0f19f9355e15f8a2d0d5602b4518850300d21fe42788d89074e0ec450e8e0b171637b47b18a288d571fe427883b1057e28b450e86ab0766330e3c28b610c511aae15f8a2d00d21fe42788d890a4a284429b8a1908760ec450e81010152029c043808501121e144a6894b181e2edc31286c90d5628c42e98599220228a458a8d570eed1aae3fc8101143a0afc5168615144213c41d88785129a303c31286c90f6e0d4c31481d312ae202c4a98b5d00d2362429f89fd0a6e286421d80a7014635ac5148323034e386c1cb864f059207d466144f1810a021c0448b150ff2040427f8a1d09ee13c430e861b119e03544fe82bf145a0c743c2894d182e02d42b186b50d5520361b38ea28ff301a4044860f0c22119404380850ff2159c87887f90ace183c512860d14420afc5168deb142220343178dc914523fac5908a010d222822406c60d0c2202246f58415142216543fc8567101a25b415f8a2d144201a430784650c26233c51280a9014602140338065207a28a48808a311642282422286350f6e21642e6856302960d926f5c5950ff2159c406896d0c1a183c0438085011241d481e8deaa0eb16543fc8567101a25b40438085011218bc6e48deb945244046b1c7fd1461285688b8a288ff341d46b18a311422021c04280890ffa41d4508860d1442183c5128a15207a28a438082bf145a184c30888cf0ff2146428d83e301de19344fe8b5d12a632d23fcc80d12da18343078a15207a28a483a88450ff228646b18a311bd61f5c1b38a1114422894380890711360afc51686130c22233c05480a3011236743c289fd12a60c8c0d38b5d0bd60e4432684c706a60f8c50487b70c6a11123fcc60f144a1fe43ee88608ff3211484387f9223141d630686110112140c20a860f142a40f451482bf145a288451280a901461e144a68953177a2d747558a09088a0ec41ea84e7141940f605480a7010e022437787770efa1f6c3a44a15857e28b43068a210c1e289405480a70c5e1e144a98b5d142a28a43448a091b9221141f6864d1a1a1bfc51887db0ef137263078d471449285615f8a2d0c1a2884406878512a62d744a68bbd127e184c30888cf0156183c5128621137a25fc380864d1b92211450a85771d560fcc2be8a1914122834273869120be0f1450088ab1e762ca26e4c60d14420afc516880d0f0a254c5ae860f144a1c0432683e30c5e241c3098611119e1ec47f58a010d2228241f68a1101f2147429085950be237227f5c62f0f6e0d4c3068a21057e28b4406878512a62d743078a250e02193c0fa864d1136184c30888cf01561dfc4de809912fe3cec0fd82c906420e5c1c7817b06ce2be418780f914213aee0a5834e9d13233c714c0b92205387e23290f09bc702940518311025703b40954d9d8a6603bc0354d8781f214826bfc7851459359663691009a4316ac58a4cf589fe338606a85509983054c83a84ca963b234c265480d857e318c51646af8f0a25346078d7c857f0214044806905f60afc3578a1d0c1e18443098a2508ca233c4068a090a62150c58e85cd0ac6052c6704b1d8d5e2874307861101120bec0348465010e0214878480d80d202243578a1d0c1e184423282fb010e021440688a18b2a43c2406ccc1146222845148b1d1432131c3578a1d0c1a28843078a250e020afc17d87d90f621b243aa893f128a366c4858eab0bd228440d3880c99831abc6b18a1c963b1abc50e860d1442183c51288a114521c0403480890c22119415f82fb010e021469085f121e122863578de514391abe15f82fb0efe01a43108cf5145233043578d871d66187430d88cf01662c7445087950d2a345a58ec089010e0214357806905f60afc3108d871d66187430d88cf016a3aea450c0a9014e35fa357ccc119ea28a431082bf0152028c034910d0d5e2824298869316391abe67a8a29057e1abc4508a11144a33d4514892310c11abe67a8a290d5e0afc3c780a9014e359467a8a290d5e0afc3c782fb0ec21ec2690c2fb01520294296860714221fae2ca8f0a8d5f33045108cf514520afc05480a71a42284445083ed1b3a1bfc39086af1c1e28c43be85990fd628626cec0a9014e378a690ccf5145202a40538d211b3a378e36f87769b3b33d451480a9014e1abc6bfc7e50ef934866608cf5145202a4053808701121f944918d20998333d451486150cf6330258ecb1d075611126abc6b90ab933d631082bf05f6029c05180671aae378c30a861d1afe07c467a86250c521b240ef8a010f621e4c3c782489aff28445108d570c4201a430d8d7f141236241f68e1f05f6019c03287b10f6e1f9c3ec8a1914620d947148c390b32367481e4e1f857e0bec043808501121b2435a8625077e28342a084ff1fe63aba6bfc621057e0bec29e8b1d0d321e3c5008edb1009355e31082bf05f626f404c897f00d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44042d48a1912ae202c4aa890b181225346078233137a02644bf8f6b0d56282429989fd034e0c8c6bc856911fa189431383b909ca0ecc667810f0c3a186c40d88cf102602ac10e804a91fb0afc516810704661fe408080ad141a1e144a58bb7001244042d48a1912aa242c7b586ab141214cc4fe83230d921edc1a990ae8d5716a450c87f9143a0afc51680ad141a041c3c28955121625346078009013225fc5be8cbb1e4e0ecc13c86a7126916a63fc8a1d057e28b40568a0d020e1e144a58bb7129a303c0048233020214ac5048cbb0d921ec442c87e91429041e00482330ff20afc5168101020e16a450c907b0b6a1fa45188d65145116a611987f9143a0afc5168649015a283408080890f0a253460785a91412030c65d851d0d921edc07a8353057e28b40568a0d22da27f22d4c2bf145a02b43fc878512ae202c4a98b5d129a305c083823300d24434080877f0152028c22183e30a2e194c0fa85a90f6e1aac18589fd06a61dfc18881a719fe0e42355c353014a028c099812d062239d22d4c7f9057e28b4056878512a62d74034910d0152028c22183e30ca6193408383ab089608cc0438085011216a430e8a250e26358a2d4c7f9143a0afc51680ad141a1e144a68c0f0d92189c0db862507720a8432489bd12fe187c46786df01561a743f9821b233d041e11985190a360eac08387f90202021c042808900d2233c30e8e1e820f1fe40808087010a022471440098b2a08cc3fc8a1d057e28b432480ad141a02243c2894d181e00245048b7d020e030e1d5841080131fe450e82bf145a02b4506878512a62d744a68c0f0b2a08cc20b800903a6030c31283b90b5223f41d986ab0c3a186c0db88cf0ca60f8c6c348fd8dfe02b43fc859504660afc3248069221a040405480a70146112c87a851b146234343e787d70fb61a7417e823e8d57254c5ae84170b52128c4ab880b0b2a08cc28187f9143a04044de8099010e02144bf80890a660ecc4fe861d0c36233c05587f30fee22d41fb86530542209c6df8b150d6a15722d4c5950466140c3fc8a1d137a25fc326864f07c6127c1fb81b70a3222d41d987f30c3a186c05588ce818700243fc8a1d057e28b43c2895316ba165411980c30c9a0f8c083c5210a322c941d940c38ff2002450e8623057e28b40568a0d0f0a25345de80c301d711e427340c389461b2415f8a2d0f0a255c40589551216254c5ae85950466140c4de809911fa194c1f185190a661aac4fe88fb1b7e2bdc38d85a88013105c3fc8a1d057e28b40568a0d0f0a255c40589551216254c5ae85950466140c6618d3b07820ee400486530c9e0f8c24f83f70a321aac45a40098ff20afc5168a1d1a761b240568a0d19860ee41e0841701d61e144ab880b12aa242c604895316ba16541198503137a02644bf88fd0c9a0f8c24f83f70a3222e445b85330a5620544fe8a191b7e209c0fe81fb0012012c06181a7020d36fe3fc81010f6e0d4c15f8a2d030a05f4191839091fb1fe408082a111fa06140be8dbf146243d42cf852b143136fe3fc81010d921edc1a98d2b14521d3c1c948fd89461fe40808503137a026457b881d11fa1aac87a85a88d571fe408086c90f6e0d4c15f8a2d0a6614ac4fe8a190d5628a46958a310f860c8c7f246ab815a28343fc8a1d013225fc3a686d71ea6451459840eb8ff2287415f8a2d0f0a254c5ae894d177a303c2ca82330a0619244de80a9014e026404480e10306146c29083e307561044219864d0ca614cc29586ff09460a844fe8a19104e20e43558d3b0d921ddc0758a29015631c430e88ce8d5707d40568a0d057e28b43fc8a1d137a029c051809912fe074c0db824314020c947d442338ff2287415f8a2d015a28344de809912fe28443c2894d12a6252c6078bbd11822d7462c8b93046628245be8cbb077e0fb4655827909ce13ac32686530a1a45640ad82a122a108ce04486490d561fe450e82bf145a02b45088785129631644a68c0f00d2443408080a90146021c0428445088608cc070850b0b2a36fc5148c710c3a186c7444dbf8ff2287415f8a2d0f0a253460781011b7e1ec436486df0766189a6dfc7db0fd228c42cc8a189a1b192404381f50396193c10c86ff0d2e0c1451487d7186a28c2355c3ab082908ce15f8a2d062e284411986ab0ff2040436487b706a60afc5168d0d17b1355e13a838e9a1b1fe450e82bf145a02b45068785129631644a98b5d129a2ef44aa89bd013225fc1d9862304f2076435384e709d611e406780c70bff206c66587f7118e17fa355c7f9143a0afc516878512ae202c4a68bbd181e1dfc3128627061e1fe450e83b30c3a186c46780ab06ce02b450687f9143a26f404c897f22ca1aca278c7dd0f6908ce3fc8a1d057e28b40568a0d0f0a254c5ae8957101625345de8c0f0c9204043bf89bd0132021c4bf81f50396193c10c8697046628a41848c7106ce186c4679165015613c431386b30c4913c6364874f0f6e0d4c1c740ad857e28b43fc8a1d020213c41d883a70d5613ec05f80ad0c3a233c06a89fd063a1e1c4a68c0f182e189436487b713070d4c176477b861e08cc18440ad944a1aac03487f909e236241d88a1d0152028c0568a11130611241f1840514421dec51487010d960d0a3bdc7f9057e28b403484f11b121aac05480a30892101451083e30ef6) (ReplayFast.packedGroup 6 0x17a42f58595045a1f5c38e8367126e34f41c84201815a286465c8a090c42040415f8a31040228b46ad8a01034e0c7c022887b0dfe1c9c3988a29144a131c164875d127e2454420886b19a2043c1158a0d017e0ecc27d487b997228241008a2d1ab6280415f8a31015a28640fa80090cd619ec5148d9d0947165458d4201997228241008045057e28c419180ad143207d43108101034e1e344a6895512ae305c604880b021a0384251830f06ce0e441ca8353059228a43ed87b489470b744e68a0484030c8c4de897f040225f416e8399140a0d543c4894d12ae305c40590c32336466420eccfb03fd080615f8a31064632e450480ad143207d432489bd013225fc0d3878d129a254c4aa8957181e305c6fc88c11812242c4058dbf061e038408681a11b860a7c100885f10c621745d2887b112210740c2837301060d5466a84a3093e125c1cb8ccf083e0b2c82f8b30883b02b450c809912fe17a47fc841d103607843144dc3815a286480782329b7f02b450c836706f2403c5024cb983ea200e6df8a2d197236fc5168789129a303c6e18009057e28c463d8a290152028c3388731144a31c44018cfc9b8700241ff8e2a9b7f002415f8a3118f628a46ad8681140219ac16486ff0e6228943658757127e24546e74db78762112a63dc72718f536d618c8f7e9b5b11241d183de9b3b011418f81a70592131c2f48907121221ac45f8df904563d7c3118d1a9b1715048344d65878237a26b1c27504f60e5a6aac47908e617aa6a3c59d1f9134f60ae8b309a4f20440244d219b8602b450c806505ba0b8450280db06da3e544a08a0c9a1b1b5c6654cff8dbe1eda67cc08500ca33e400b8265029933e60438067119e052c1334cf38752104266bc6df0f6132f605b8780997332f469e4cb386ce2022658c2a115ed319e3a386c0989b02940518065026a04cc05980dc98630b047234bf3858e1d5a5d1c37917e52d8636486be964b02a405387271b5924061f68c67117523ce0e383509197200448085a68ff303942d1850a8ed7128c7d945a9808a0c7c618456d8736143223dc3b11899114e17188ce845b125c2518754815b02b43ee85a882af11842ae40ada0f61fe41168a2d0ed628c4056832313fa151429d8a09141a1e14364894d181e32ec7ad8a1c815b02a40528cd70c0e021c042808908a6055c05644538ed628c47ad87f882af08b45168a1d0152029466b86070ed61ed41a98a310ff21b242ca907b0bae2e8c0ab8a0d0a7614dc4fe8a090f1625344a98c0f182e189c8618c5920c61b244de897f076607640f086a70dbe1fdc51488cb1b1e114c17688f3141a02644bf80bf019213fc40d856d076211ea576c2670d8d055e1168a2d0f1202a40528cd70c0e165483d8c590a161ed41a987f90d9225346078cbb12aa30244a68c17177a26f404c897f141215144fe80e3019a32fc27582f300560ee435981df0fe6055c4088a158096043a403c67915d91ff66db838e8c7b0b241cb422d8ff21b2405480a519ae181c2ca907b0a5a14e42a18547142228244fe822d0f6a18f45108cab11d62d743fe8cf314391ff61f68de50dca3864514463d86a6283450486c9019a18f46938a1c8c7b283400486750f320c4431e8643076243aa31ec6750c7a356c0048f251b2e2d92116d07b0a722834296854713fa150c50487f90d9202a40528cd70c0e16541168a1d077e32c2116ca31141228440048087011237943728a290e8a289438187fd1e162884781866b081e1e641d187810c8608b46cb47fd8cea3c2c510476b99ae021c04280890ed51fe666b87b08d57006406d45a994620afe0048db48467281416e810780121e02056cd21142100260568a0d0ff228741198a09077e0afc51680091442185451281010b5228a4083878d129a303c31286c91a8d041e08380091442201c15f8a2d1b160c8c07689fc8b530afc51680ad141a1fe450e8233141200245108615144a1b2c65c4233820e002451080690ff202b488680a90146112c32c8442820f01a404480091442185430b84650ff204041198cb3020d08ce0048a210c2a1fe450e83b3057e28b469d80091442185451287f90202287436486cb1a2a28a2083c10713fa1fe40048a210c2a3acc2d486ab143a0ecc0568a0d057e28b43c4894d181e08cc7c68b7d141108ce15f8a2d0ff2002451086151d66041c4fe8233145216a43c4894b18b201a4056910d0152028c508854b0cfa355428346ab8012288440382bf145a038407790ad142116a60048a211bc6201a119c009144218543fc8a1d0766289415f8a2d043b1b2c69d41078012288430a80690ff202b48868a1d057e28b405480a301fe153c2a9840519f21114500867d064a28a43c68b6118e100263fc8101057e28b4004878512aa255c485880b0b5228643558a31043a1b243db8d2b06a628a408389fd034e0c8c47e4107820e0afc51687f9143a1e144a68c0f02021aac518821d0d9234ac5148c710c3a186c46782330c92021c04280890ffa367247ed1910bd108762d48a190ff2287415f8a2d015a2834083878512ae202c4aa890b181225346078009046626f404c897f0c4a32ec31383c1077228241d985330c3a186c4fe88cf01563dac0d383231af2087466784e51036043c409804a8d571fe40808a1d057e28b40568a0d020e1e144a58bb70012)) (q (ReplayFast.packedGroup 6 0x191462bc0290dca28725d8c317142a28445108b610f06105c3518785129a305c11c822f03a62ec45188c4319aa2812621c2dd06f20c1a5d8c0ad143216643c68b8ba20a252a50aca1514522d865928029143a1a2c0148a1d001238ca083cd97020d2cde00b80da964b00a43778a1c942b140c4228029143a2854516868f0cea42045108a0d166e24fc2818a011b6a02b450c84c71efe2c94022884317d6230421282c90eba192c1144b37942a28b40148a1d0d1e140c4229081108228342818b25940202b450c8f7f019a349250acc63142a1b24281884507671edc004806700ca0eca50ac93f015a286426387550ebe00a450e86ff0a062114004806700ca0b24500867914421c0451286e50d8239fc59b8364937b081c11f41f7815a00a450e867909ee07dc2a8497f8a8225f6196879c82030b943c0409985ba23e2014c10700520bec033806505ba0d943da8029057e443a014c2bf1462026451681010f0a253460787db145200a44fe8009014a028c0438085011225fc09a8c71162a1e044be8e2f08c20d024bfca2d062e1e144a68c17001202fc6b98780813328b43c2894d182e0264502802913fa0c9c4e68a0081330c4451682bf146204043c2894b18b2254c5ae8beb129a305c60787db145200a44fe80ad143226f404c8087010a25fc044832705ba0de450081df0592373c1128a2503ea0c3c070811301ea04745088b1520aa2834285802d0a1a16542cd80c70fae1cc4510829b03f22be24d1cc1d08850fc61f8864c92cf381c02349378a7e13ea450cbbd09cd040631081010012019c03287b5076737341b242cb840e0c1a0ebcc0f0c4d029e19382488053075c0148b5312a61e14516891b0c4204043d887b5062a0d4c44482eb03be28040eb82bf014e28c20ebc02916a6254c15f8a310fb235fa0cec391072e0a6416540cb882a110a014c029019628a415f8a310c4204046b587db0f621b2431283b1164900a63108101015a286450680cb14520afc51880291442067451683230f162554604895316ba35ac51286d10152028c49b8a091142189c31283b307620ee422584430d2e0f8c500865312d6075c10f8d0718ad228615f88a1146124de50680cb14520afc5188cbb11431b24695419d857e28c46b589671a8a1b2471f86931989032e15f8a310c4204040658a2d0fb21ec436482bf146220143138a01014f074c19480a701461e643cd8d1f047d032e19180ad14321e144ab880b0c4204040ce80cb034e386a065c0cb0c4a0ec4310810101fe002403284ff197a036a0cec0cb09c602b450c802914421e144a98b5d1bf2193c3268f5d033a201431287550eae21ec1cd84c7052e22461e1880391561c7642e81fe833b02b450c802914421e144a98df91eba2d74326864f12ae202c4aa890b1812253460b8621020226f404c897f0d921b5c3db83532186466c0d388fd23323a8c24f8185219a209c57c8f410341032e506819d0dfe032c364871c819700a451080ad14321e144a98b5d0c9e37e465d87550eae12fc14b80ca8e3b18840808d4322d906765068785129a2ef4066819d18ba28220cec0ad14321e144a68c17141a06744aa8c09177a105c38e880513451c7620b8a0d015a2864014878512aa30244a68c17177a1e0c310874b001202a405186c90d96289435f8c9b088a1a7410d89a2833b28340148a210f0a252c62c895316ba0afc518862102020024044806907c6194c32682a10e161c0451284a30e3a105c1fe80cb0d921b0435f84630b7e2242065c0ad14321e144a68c17019a00ac4aa8c09177a26f404c897f100a189c0f08f9f019620440ce8a148e3b00240448a0919e62d8465d44a387c6021c04280891422105428383a9114100a649b8a2d19720afc51888030e6200240148a09126e28b4340866907c63694508871d141a0c640ef80cd05de21fc62c84a30a0d24de15f8a3110061cc438e8a0d0052282407f86210f060c7449b86851402077c3c4894d182e368249bc0ad001202a405180690cd230a41ff854f07be112a401c71d141a03340148a09057e28c405480a3144a24dc516831d100628043428b8b14521e24365894d181e18946388db6926f188405480a300d236943408a11188636b42254803863200a45d88a088e3b00a4504871d145a24dc51288030646083c5008bb19762077c15f8a310152029c6e7862714521b24393867d0eed33e61a98b5a926f00a45048621020203fc032893700320f1c06d84fe926f25f45a5471d8052282415f8a3104031a0429e87d90f2d00a6100802914521c7451689371973356c5004b2589ee3acc27f4937815a28640d384c7013225fc18f804505923674114886f17d621ac6048b99113a24fc0878f5f084a25ec825875f0eba05641de827b0546433238ec2bf146202b450c80291452131c3108101034e0c8c3c6895512ae242c40585e90b2a1c7436486cb144a1cc43eb83671ced1c760568a19005228a426381a706461e344aa890b0bd2165415f8a3112a637e43aa86ff0fae0d9c3af82c11c7a28042f5895710162304310800900ce01a4107867107c63a048ac871d0df900a615f8a3100121c9c49b8029140124de15f8a31126e28b4191878d12a62fac1008045211124de3ef8b24912333e42af487b836e189a38ec75f14621a9c32480ad143202644bf81a7058e) (ReplayFast.packedGroup 6 0x6cc0b3804d02612c46733804d0362059c0984af986fe2be2586c5c716131cdc3e74af98e721f42518c3ed077e131c80a8caa945b0adc3a14a29888e112424283de944b06545a64a21856a019250ec0fb0a3501960048064943300fc01e830e94230c646274a0d8d9638ea504c6d30dd127c617089f08e8300240b080768e7f1cfc04a874083bb00940ee46b3804a1aca502c03915f1280636e8e8293fb00dc79949af93523cf240bc313102d26063788ddc908b12dc76044a38e563eb2229c039218d0bee30c8ec6857f187485e42338e623ec20e6c52320f9070616e8b0882070ab47cd40cb895a33ca056c635167d02a60e689ae814b07044c040a38c2a4322044c0090026004400a8938810f31fc034402f817200ba042c31521d501a60048011002a004c4f2406780123092032c0131a1100a660a878c80130afc51880ad143200a450e8069141202143468a2d0d1228a433b8a210d22280416483170f0e254c6fc810312ae202c00489fd12f636fc1a98355140a2c343db4009805228740348a09010a1a345168689145219dc510869114020b2418b878712a637e4081800900ce019450683d50196191400d81ec80cb00a450e8069141202143468a2d0d1228a433b8a210d22280416483170f0e254c6fc81030012019421d8e3280cb019450884e3015a28640148a1d00d22824042868d145a0afc518868914521a4418b867714421e1c4a58c5912a637e44a68bbd140202940518c4d010e02fc09680e105fa142c28691071baa1bfc1d88f190bb2139a043c029143a01a4504868d145a0c5c33b8787129631644a68bbd0152028c27584e90762159c251844280cb00a450e8069141202143468a2d0d1228a433b8a210d22280416483170f0e254c6fc8103129a002405280a300ce019411980f50a66283409680bf01ba3f0c00b83b103da1912042c085062e0c54516845313f902160048b11145a0bec22989fd010e28c40428a111a421e02043cb11145a1f6442240858a0602b40148a1d162228b40448087010a0bec0338065108a1f645188eb50f42289473f8b1506ca2dcc47c4845815a28640148a1d162228b46f28a2900d228246ff8a0d08a627f406682fb108a1e643da832906a6280417988cf8592305c4674b11908a002463c894d182e335467448cf913225ea422c009005228740e9864300d228241e48e2a88a701a45048029143a0ece19589c0819701a45048029143a02a4051808907aa08cc29f80ca8467140c4228069141200a482e8a1c82071b2462b8e170ead01a60348b2502060ec40148a1d1bca28b41198a311a56159c6738de9141908ce0148a1d00d21eec056800904661a2c0298ce8846700a450e80691bca28b43c2894d182e2c94004864103a633541194069805228740818069079e0ecc58880ad0012019c0328ce70f6e1ec43f684530cea19043c081c306ca0b94467445394520ecc5188a210e12022420b8103189602b40148a1d162201a467387b10fda1edc1e78a19098e0ec45d88a110a4e114c4a04bb187da107c58588ba88a7002403380650a3a1e04059845306c90d06171878080d3040c034841707b20e9400c83b316220024043808501122c545d88781010a01946a88340976302b43db87b305f61fb25d4c3ed17521e121d9cb1117620ecc5164bb185f6340a1d9cb1117620eca588c0ad143228a42638103076200a450e80090d92315c31b8a2518ba28b46388c9f0f0a32b44a98b1111821bfc380841f1cd2288264fc029143a040c1e784170112284420780ad1432131c0048b210f0a28844a986691bf2388a638ca2d18ae28940148a1d020618dc364810300d2105c1ec83a3015a2864263878512a637e43aa86ff0e0234145104c5d98ae289464f82fb0f6a040c0448c57104a0024043808500ce01941b28781067a3aba5d8cce7141a159c7cb8102962302b450c86c9164a28a426390de90c303041774107904a1572081c861144200240148a1d020e18fc5928a29020628b40568a19098e1b24321878512a637e43aa86ff0cd606fc6198f2490c300240148a1d020e18fc5928a29020628b40568a19098e315c51286c90e0207de73e8754820700240148a1d020e18fc5928c57144a040c043808903ee1d0c422800900ce019443087d90f021ed48a587d083ef041c6ad8009005228746e886428207105c0838503162228840048029143a190c08181f71ab63c920fbc0090112006c0df840f0cd9040e0568a19001200a450e81070c7e2c9451484c7162228842818417020600240148a1d19ce190c3c081c303ee3c92081c0ad164a28a451686c90a06002404380850112152c3c2810312a6252c5188df918b21d5437f866907c6103c28383a90b2a1f3c8188b149623041c0148a1d015a2864004863f0d922c9462b8a29144a285626387011b8a3aaa083cb11145a28545088029143a1a1c514868f140219d45108bb114620bec00480870112041c3228c570e861f6475e410780522874347810697630fb40568a19098e1c245b0cb0b1e392c4650a8029143a2c4433c867314522d8450080ad1432131c20b800900ce02240f68ef7003606fc4a9840f1bf219c437f8f1896c32c440148a1d0cf228043398a29001219143648e7d015a3bf450c4b11942a28440148a1d001228845b08a2917622c445bf8eab144a))) (q (q (ReplayFast.packedGroup 6 0x2b042cc8aa6a3eb2b9455585991589261e4c38aaea3e72b5c1f68a88930f2a345728ae1130e2b6a8f8cc9b23d947be3d08acca3db47542b151eb8c2637328f4caad0b322b1a8f3ca5f159e450c57151e5a3aa3d3a8f1cadf0f422b9a8f0c7ed0f61477e2cc8abea3bb18641a051db953e47663d08a98a3af2a945558cfd1551475619c87b6a3a70d8c03b51d1886e12141ec497992f21c2438180a31271473e188830aa39b257c8b68ef2a39701dc22c8c7ca393077c189822697672ecc32751c785ca0d428e2c60d0a3a146c25980c2a38707ec38b864ea38316dc2d990878026421a8dfc4850916182a8dec3bf114146ee7a788250ac546e685984fea36f15f468e87b10dca2f9c0b1816d236b3d3c2b1882509fd46ce391872518292ece5d9878aa3630c8416491a488f737e4460875508f6107a8d7c1a5034e41828d6c811008d46ae4498372998b33141ca51a5a1ba346a8d0c6710cde183435251978c1a19e43354f2386423c8a8c2cc9b088945c63388c0b17593af63068ebca2df03b4197515b85c20b7c2794d7f8c1a19dc6bf5159a02e022a8aacdcf0d9638da5d7caa314fa131c3c68baf1e3145460c982dd06a237541408268a1eb17242e39151042e43d43bf82df220e19c287ac217061e43d428b82faa2a30b8400882171a49453e01f830ea29b0b7c045514b829202228a2c35f072d45061a8913f855a0c3a89dc72f05d144e605f82ed184e042289bc20b061d44d61bf8381002944ce27e816f01b544c6105830c822b13fc08a84f68bdf17c42f7512f8d0a0ffc57f512d864e445a2f7c5ef09ed44066c385c92201446e7ca8a42a2330e0407b830ea22f0e04887c0f10619441e2058040a20703ec7e451019b0e171c00850f5822e0c3c6928fc9181642bc01e41178702045a878c32715d204b2864c40d1a9e0dd41bb903ca113420c84450c7944219b2403c60d100d36e66dc894ca17b22dc40d50af881619c2844c199096e0adc843c011002a2562841c4b703320adc009507b8e6a1ccc60a50758e521cac60a46678b9203ec3338520a0d311846df505d881610340088040a0a705a40d7504b802a00440098960a07b38bc03486590a41405610b8d110a414006411880f00953ffe1238245050a0b5a7f5c7370fad3f9603b83d709ed302e30c861700790c9619280450f1a302c0854fd7864a01145cb4fd5894e103a7e8c21706fe0c1a7e4c73b0e7a305269ec5b11a793f0e36186bf039e099a7d9d16721053eb63898f0a9f53453c3c24fa198921f443968c149f3f083c1854f9b8ee21d9c1484f8d8abe15740a1845900ed3dfe1c78c1b05d53d6e1958329009d3a1e1b08e8689e3161c2784c058fba30127a0c6990a7a3cf6194879c9e671e945354f1d86fe3482782c2c920953c0e3358f050cd9098613080129dfb161c42c4ec78e7a1f42760c85103513af633b80869d6b1edc759c3631d5f0d8403b4e8d8f6a1ec41b18be69d130d845f24e838fb639a25f0c7e917c1355e13d8d5684e709dc1394e818fa21f4c15884b7002139f63918725002139de73b861b0c3a23fa73bc6bf0d8a0ac43918dea9ceb035449b40098012414a5f0c00917c139a60049000801700240054d81801236026bac0091ae92f9e0048be68dcf00243734d6f801235ba5e5c0091795354e0048d529a7f002469f4d1d80123472440c009110134460048d10992700246494cf1801233c266cc00919b131f60048c7c8027002400940118012004200ac0090029353e0048d4e979f00245e746e380121b8a126c00904992f260048bc8977f00245df4b4580122d125bbc00916ed2c3e0048b0e96f300245bc404f8012013a028c00900a12d360048b4c80ef002403b4b3d80122cf2583c009160d2d060048b409c8f0bac177862902b211dc40d4e3b83c2189c13d82ea9c6719f439484030cdd38be00480650022005400980410cdd17b619385ec9c571b7c3614e29801215fc2bd807682d705ac27d4e23864e3c8270fc3152185386e308861312b5386600480151fa1244e00485c30b8a244a70bc8171661382e3e88a21061d2f960048be49c0f00243408445088215240274dff80122c1c3604df3801201dc5a284570ab937b6004836306c20ce403b8b4508b215826f5c009002a3f52512c009061619b4512866a9bcb12c46f1c565175a15746eec165189937560cc8e8c9ba30fac25e84249b9340542864dc589f613fc29b83da8b1300242c2858900ed370e2bd85629b7f1b1435f82b104cd36de39b8db5870236926d6c2c71fad36960048013002200544784d978d7e1b0c30e82af04cd35fe00483d51f7618fc321816f091e0a3403b4d73924a229c2cc8caa9ad738342874d5b8efe065c7ff4d518c7e191c2258613009a07b26a2c4ad0752118a69ec00908b201dc2bc813f0abd2e463428b909a4b03e41874d218e7a1f5a626c18f1899347e0b381ae9a13066467d4d07877e107a681c6770cd533ee0c8855e99e712fc3aa4ce989860ef420f4ce78e5a1f3a167c2cf0ef133160cf9044997b14c40654cb98a5a1462656c2170cd5327e0558b2898ff11842074c71877e0d0e1f6834298bb12042324c5794de077c5264c4f8aca15740b2814c989b02e40a64c4b950a30961df8df2982b00240088d7488fb129423e84dc967f082c1834b25819a0c547d041b38362) (ReplayFast.packedGroup 6 0xf6c1ee87d10fae01cc03a8dc30ee217142e1814d1c5a005c00892b784d60ae495ac65b0f014ace95987090e062b52959cad70e262b72958c48b0afa0f7a957c2af05520a428bfc37505ba45fa956d219255a2a5454d8cfd15314ab690c92771bd22b7c67e8ae2a5570dec2e1801493f3097436242f585ea27e4954c3a71b994a7e25c801493f327e42be929ea54f1a2c34b83daa54b2aa42cc8ac2a54718c43c041ef85c607ba8d9cc152366117c361525580264952950c5bf0a314a7e4fc82f524e6323a94ed22304ba1b04362845f0e8d4a6e5a2929986c24a163f68d1c868b0d142b25279832a3052903cb4506c23472828cde912bd3a862df920685eb27e42458ea10c6218ec828922305ea4a4c93c904d09ea38a491192850f023a7c7c8929785c24a563d188f0a527006c93088450332005293cc9f9252615cc93c529393f20bd42b383b125234a246f49268a51f155435f84b70e8d3b0e2778ec2a4f30bd48288ea10c6227e493c84f524464a141c1527f807608fa93cc3b119221a442b3928c85eb414475086310c7627e4245927924c20bd42be904ca4f315543e686be85eb4144750863113f2159c1d8926105ea15cc6488691244649e217ac9f920a24984750863124fe15fc27a84ef1c52488c1b3838103623a7c3c0927b05c20bd470c8da521a600ec09a835513363bca93fd0511d4218c44fc8c910d22488c2b383b124f30e043c0927b05be0b846f58e1912be0c840145261803211848f8520799223b0c90351cd95922a7c6648a4aa0a3414491545798af201da828d1cd20a249e28e6c9f90afa49e44fc8ea10c7618c4245856707623244761904d087a1a448e68577251947360cc85af0f96170c3c085831a3a43f41a982e101ba0dfc9019261239a386293cc9f924fe49e2895ca9d14c229240668319225549e6750863113f249e4915528da4d2014c945cde914cd4a2653392878f462a7a93cc37f24f249ec3c04e9f84b6004c30e8e9ea50b40240ca819101160b8405e528383a618a2940cc4d0ac93a864fc857d1d4149fe00c83a523e149f6691814ca4f70b7c170808ea4f349e4412801123e149e60498191104a1592750c9f90916326c8138c8f221a0f8400c843b1d4215948288199070615dc0cc80950ba61e04180851ca4ef2a546f48ad0a43324645a98bcd12a61e142738a9ca3e33a842b250518b8644d2750c165032205324fcc9f90f6e0d841b1833920a201da6cbc6c3068a158a4fcd1f113f218c49118d091b2e488c2af8b8d2469365e90c87b097fb31e45fe8f22971b3a8400849f9a3e227e46cb8d09171a1ec472492198f960e0a724c55d0abe3bb490e9218971b27e48f88d971a12025415b922324522bcc724877f011a10ec21684391cea13ec90e80b301ae157c5c6837f0ba649dc3f390d6a4ef13ec05980bf05661edc1a9830b24370c445c492689b2f326c90d9229246e157442284b7221a01d46cb5237993648da914c2b71da2365a8f8d1f124e648a293ac011095e364a939c6311b993eb64ac896112a225247d68938a4e32d5492d855ca4df2b845468ae515b62c84557526d8e8a01a2935c47f074a0f62928c51b24a21462934ca7724cf1e8c573526582c6405c0a652638f4629a2914d2292455497615e8984a45348a492e5261825a0bf409a525f80a629e292ed1f10c6227e43c0855f0aba02ec92d51f1a3e247548dd525b904a0e9404751f1a3e234243db91bb243a058c82a814d0876006492ccc1107b5495e1a18adaa4ab16f400a80111819494e776855ca4a303e42038040a49f10b4924524d8a4e492e194879aa4930e8c2075247817203f2922ca7314de29dc7b18a74a46710e424284d8a3e347c4919524398b249063d09205950e481456a523f8ac6052c91ecc0d193148ee008801ca47300f44ad803f12a2243400e830b06223d8a91bc56313d3005400889e907bd48d64c987b6a467326c2ae9229245548c60b18c4ca45f30443db522ba4561e8c916c7a114e548ae7f88a78a4531f2c3d8521d816a487290fc51d0ba5479621c848507c1409e21683a307b927e64fc91e51a1233ea4fcd1e51a12004c157806713f2184c31d921e8a23144420749f993f2187491149f9812227e400d80172376053490e807324320f6a4fcd1e5003627e481386130c7648849148013029206642b0882508b209941ec86c10cee1a243a3522985c60acc913c25f03a148861bd837d0025409e4fc91e51936409c0cc8cfaa04f15840a48cfb86ea004a4fcc01b002e27e431883df193601cc813855c93f347944fc863b2442209491180130332488c67d8012a44b29dc533916d1469488e15b82af0d8148862ae81990026019c157921f85be07424fcc01b07be326c03989f9243706640c8856093f3005c4fc520387020dfc00951e5a3ca480c90d843b0126005c7a784fb243b05840a6521ba00a024c8f2801b002e0f6c039814d1e9d34665578adb1a322a3290cc43b09f5485e3128a6ea42b131c5e25203a00a480a909ca7724231e9456f520f826204cc0b380dca41b29d45628f95148d482e54d8cdd148d482621d9207885a1462902ccab1551480e8f280950126006c00b83df193601cc0a683832403170c2b051ff83be29728fec7a115bd47ee4ab880b0f4211a47518a44a3f32b9c53186af15a5477e8ef8aa4a3ef)) (q (ReplayFast.packedGroup 6 0x1abc47f5349845e0ae29a3c327047d49b6046808f011649b261bcc3713294d0e9a1801c8c7b2b7431e8a5ca68b09941a85343964225429a0c1490b621582913d22700254cfe9398106a5ab0afc04792c78d7e4bec3a3410785ea041c8ab928d25621ec43db878f0f221f943f38c1121360f7c1ed9055243e1a6434092d902da4b542578077258e3ac42e98f6f229a065c68b531f80a64c7c9908a6f149a4cf638191548b9f02542e7533ba5b213ea99cc217060d4cde91b8d16a66b47cc5555333a5b246ec412929781264872946d29722af041c3ec88810f621ecc2458c8f168a0a2c318904ca2572b2c4e68a5a9d871e443e84b498ac6407c71642618fc2455a083c261020e15f46488691169215dc2be8ea18ace0ec49464b4984c2041c2be8c910d121a4433b843d0aee3b0c2b3863107623a8499989b5145629dc56c8ae314c22b1c54e8aad05920c4c1aa912b09ce23644718c591112202c17582ed072e3c247b681d5017e031c0cd8369140a2d2409653338afa159c3c2894d177a1e0416f82e109ce257a998c0f1182949962b1901f24c9456e8ad878082270c1c089830ea65f0db4532532d802600447d6532b80ca3054186532989661042993c5ab0ab94c96626855ea64749ec18753218f4629d298fc7a314e54c7605c803ca6372e644a2531980a629b298bc36d14e14c1e5398a6514e24c1c53a5313832e4c4a98ac18f0a4149be9378ae6a627063c2b053118282157a987c17300ed4c3606c84faa057117c8154107820e098494bc631252d3dee22f8f7aa61729b42cc8a68a6131c2400e530382c638b294bc7811f220b7c94b530188be16b42ae410784c218c43db9301020e4c0a983ceab14d14c162af85630b862092981c78105be0b8492d89930ac54c0613087b70f6218c458293010b8a1f1c3c092e10d8202a4170808ca6032c1413087b70c62157c2ae816308fe01dc97792b725794bfe53692fd8f4a2b0a445c333111622ea975ca570c7a2b1213ac75d04ea1d52973ca391e3e294296eca9319ba28fa968c63d14b54aee529863d15554ade8a68780820f17140498106a4fb00440a092ef00ed49663c28bb587da2ed290dce1715ed39ee54b8a8f195629ea5a3cb470a152bc60668c7493d33b9450b443998ea056c6f4429d85922962133c06905f62792130d2b11cf6098480f8eed087610e43d882670fda16c414e855e84cf4ac4130901f19363bb421d90550126209422c843d213639ec17a85c525ce157c34e8187031e2bc47f94261a56239ec17a89e904ce4aec13087b70f6239241a985f10b5a426405f92d902da11647768077087a0a1c145828124fa1a7492c8a21243608fa93ed2b104c21edc4f482671c921ec42f8909925b211642d6835325d64b7400880131c3237ac7ac890c84c327a413392b11cf60bd41ef8c9b04c201cc2ae85630d3a38b483dc5ad0b5635d2133c9e9256239ec17a907b0d361a7421d842d04ce1edc82a87b11c9248740b687ed06ca3d3c3e3828124b34b846ff877f0ef648de059803c84cf4ac41ef8c9b00e615742b18e2d04ce170c91b873925a141ee4f492b11cf60bd474c826125d61a94724843b085a41ec97385d293d34ac496289e924b248bc1ef5259a59617c43d849e9a5624b1473d89e90d3610ec96583df193601cc93e856293d327a49588e7b23c127a695892c51cf60bd42e185bf104a158c96c89e90f6e415421d925893d3493c1ef83dd13d201cc03a86850e7a38b416d82fb256d4bee35f82b10d894be66d287a3210d4b7630a873525c21b0412b92dd09f54aee95d85af257e15742af843b0872326c30181871c91099e64783df193601cc03a8563203e313475b80170a3a3ac42e986c3012a099a97bc7391da14bd610281d0a5e70b3412b820b05714b562ae845f09f6392496a92f181221d1a977c73904ae1b02976c14701154536170914ca5d71a1474c861504c23bb41ed92bf0d7e370c039873503264af2973d2e71cc14ba67b78076a5cf185474c846d0b8a1f1c11986c1055a01a283dc6151d3214645cf85c1182a41ec360867104ae040a130c6151d32323c1ef8c9b00ea1b1480f82611b7d35d66ba924784160c1c1878327248d4b5e39e820d0ce14ae63eb91a30ab94a9e2d58518a43f4b2c95c51a38962209273dd2b11cf648bc9534fc3911a0cca73dce7b25ae19f4216843b05ea4ac46958cd70f6e1d8c3f48fc307a2415496c92d502da0d9422f8f6f050237fc3bf92e30ba602448d14fc3a5620f7c64d807300ea15742b1901f1f863adc05c8095243d4b96188830ca5c714740598c0ca5c3187413086c0a5bf187412d86c4a5a704fc0a392d300ed45be187830722de00f296ec07704ce035c04652db8a3a1e0407c861d00794b662ae92c90ac54b5e77686a10e3e1fc296ac55f1c921d0405a92d39ede022a968cc9b246e1b0c2b182ad189a0c3a967ca6514d232ac53852cd8f4629da965d1bb20aa4b260c9921c9aeb00446ba8065061d4b1e2de85c10a3a27c460a8ff518194b162ae92b919354b0e5378c570c514b061b68a6e9cf739ec91552bf9dda0f6c245855ca57b00440a652bb8ae6323a95cc55d1c92024c4124e7b85ea2fbc2e285c31cf61a5c1d8913b1226004c0088deb0d5e243273dc2f525723bb41ed83dd00e6122c6e18e7b24f94ae633e87271dda) (ReplayFast.packedGroup 6 0xbd448b8b3b253d0a9e1538218922f49cc94683c907460e9400c936d059e0d042b382f50762160c2bb8565026e05340498091253e378c5f787d70dfe1d0c9478b27049637ec56c8a9d15162ab456383ed098e245a6fdd28b0f0a25344aa888d12160d541998dfb1bd20e2c54992390bd54a7e939928d00320d042c183a5059e15940a680930c624a7c963922aa53f4db41a09273251a18ec5a2922b14022c9c14087b2a5331d0c3eb528f95c637a454d4dfb8f0a37a44a98dfb24732a4c2638a7aa4672d142bb9298a0a338640099050a3ff2b7c6f48a9898cf27e412e855908be4da48708c670699455e12a929ea23b15949b490e105ca496a7bdce290d8a156491c4c998cea1a041f04b478d0e1a4c1f043d985021b12167c2cf0682155c2aa848b05ea3dec5a385ab0b7e16f42e0936d07b210ec216868d0d321a0428e910d182a4b1c9bd8b6916890f669b68b470b8216f42df82cf1ef60d042ab855509160bd41f083d90c6219d400a92c726f22d125a3cf7b059e0d042ca848b0ace0bd41d88c9904c2170c2e28b450b0615f43ec90fd0f661f441b082810dfe28848ab8b27003248cc06e8b4707c21a646b58f0709ce237c5a992c30f4a3c568ff8acc9e0f294454c9155152935ae52f8a9b223a2b3a5a3c68d0d1e35ac9478f07168e0384186879521e23c545408a7b199228da78acb85123e24945de890b1b3e4b72783cf0715823c5454b4d6b95562a8c53e8a531b3e131c1648dfb12112d1e5a38a7b1ad62a5a5a3cb4709cd35ae5c283ed1ad54a3e56b91f31c1d32667bd82cf0682155c24582f5168a15dc2be8c990b9e0e9c9ba83e10d321a04947923926f74c7c92f51ffa3fe23829bac3410aee2d1464c83a70b9e3dec1678675251e48ac1a09375168932661a0855705ea041c9b490e105ca32629b5c28105713dee1a082cf0d0e122c349857d07c10b3e7bd82cf0b7e0bd41a08557168a4dec9b552338b8617147638014859f0d049b682cf1ef6159c1d892ad059e0d042bb8b4526da3dec9b583a7074616542b382f5076218ec1e492330b86171400a937d0e7a3b1c33887ad054f0ab4153537da6fa2b1c5568ad915c63664545537d9bd22a6c54c8a7b15262a3c90a8a96a6f74d9c9bccb6924554dde0cf8af696d30d845b442cf859e48ce1a08b451ef6155c17a9376859f0d042bb8b4526d6170c2e287db2466005439782cea6ef48e491553758aae0bd491c53738aae38a491cc2dd21c13dee9b583a700360d042aa848b164e3dec97d9239002a17149b6936f1b7e0a049b892c726e60f843428ea0a6e71fb45ca53719d5a1eca9b7c25d16894db62be8340a6d70d042ab856705ea0ec408392b1168a15f4951936905ca257c6f4895aa6d30b8c12c8350a6cf16f42e08014a6cb12dc3a252398b5a16c400a5235950e297454c800d14890d061a083a5003248e42b1901f24694d8e7858aaca6c31cf47fb535f8d961c0c7f1535d83be2942757c7b707963aba9accba503fd4d5e5928a42a6932a645618b2514893e6e96b86a483df07bc7cd42a7854e0a420f7c1ef06914aa610b82b8a47b09549a48290a4734aa41a0502b895212dc3bc5027a03e40ac97d80148683041c17a90270f6e0d045aa855d24e22dcc93992bf193610ec27d8dcd26aa31ba1a0c7b7204e0d0408382f51eae364c2b1833d0f621f643c787910fce1e0491c923ca66b1b2c99a534b9ae62e1291fc7df189148e60e58306a04f48e43db8341020e0bd49a2836306c21ec403b87d90f1e1f9c23f923e94331f1c3d843418f6e0bd40838341204e28649a2c2bf0ab641ea50cd3450efe38d46c98a189c6b1dfc2ad8e34a68b478c23f8eb2a5cb1dfc1874e5785c6395a633c2e50676023463351e38ac60cfc362507b85c64d12813d239068341ec813934b25ca0d0408382f526ae16547ab8563203e4d6434b83dd0f6e360419f87630ee2081400985bd26ba478c3c2924312954d76573831726b9081610282b8a6bb1e1c4a58c59151a2b6c2ca935b99562aba9acd34b06820ec48fc91fd18f2253460787a1159a35f452e5357820e4b9417182f526a609641b08348a6ab072c089507b820e0bd4813834125ca4d2c9aa8f570ac6407c34e82e320f647829aac2e30aba157c64d81430d3610ec00b878109f6072c08980daa69734ac083930502924b941718341204e0bd434e869b087610b495092b90b8635d2972c10724e23d5c6c98951269e041c1a082f524e23d5c6c992e51a5649c47ab8d9312b6254448683b11ec600721a0c1070c620d049a553538aba157c23f814300ed4d2e08392711eae364c4a8934b1d064d3a9a5c10724e23d5c6c9895126964d3a972c03d007e4b929a5c10724e2409c98285bf0296050c4b0895b003a24e44a88b2112920f4c9a68076a67f05241a85239820e4d347c65027a04e041c913c6151b99409e99f8107204e19f4776867f1b2647741d886aea04f4cfc08382f5204e46ec0a4814b244e47749a8522787624ae42df85c3249e489c30c80130e7a099a913c4f32471409e99f810707620f7c1ee8c9b204e01d43428d930ac6407c2ae81f326964d449a982e3244d4d4e2d691e0a44f1864913821300254d464a8934f8f4225629a5c5c3269648e430c92270cbe099a9a6c3610f6d49b6171926ca6970cf43db4b2387e62c8a357c95b121a)))) (q (q (q (ReplayFast.packedGroup 6 0x33c1af82f296bf061c0af81ae922f13dc27f853f1fe51c4e0318e3911620f0a31dc0e1021908ee07c83fd008108be538871314e504ae0958ae722be4a1430786e5045e191453c81d3047331e45af8cd48257457c94286e50c1e191448b926d229e18ec0f381eb047608e46df8b4508b239fc03b835302da05a427f87a311e204ac912463ba2be4a14372860f0c8a245c372860f0c760a2c7ee529f968a1eda94dc7a314cd4a3656e8ac31e2e1d52942d14f2455245e377822f22be48ac377860f0c8a245c3d88d1d05162d1268ac6ef0aee3452920c0e3140948ce076803ca40f1484219851aa3db39747148bf8a2bf18dc0424b8197020bb218cc31902151ade35b834ea29f08bc3178dcc9cbb38a42af4cfba4ea2d5259dcb3b1605319e2e18ce6845f041c117860f0c8a0a9c48b926d13da2d1473f836300ee11646c992d493db183c145929d18ce39fa48bc60f0d161d8c2fac9770d810a9e90387b0845f0a9c1178dcd0c22184c4ac85f50d2248cc8f08b550b2a16ac4c345f59b9a184c117861112b2052c3bf82a7246647843db8b5506c216b42d8929f22bd08be8fe82a7122e17d4348822f0c2215dc3db836306c201dc4f6833923da34242af84550b2a16ac1ba932c93db1dfc4f68b550b2a16ac72e877a93db184c308928c8beb08bc15381070d4617d448bd29b23c117d630986110efe4acc2bb87b706c60d8463c8077129613445db84910bea16542ad87c506ce457a2facb550abe0ce48a7422f854e4acc0838645045e2b6448b869103ce07ac5458b450f6247843db836300ee17d44ad8b550b2a16ac9b14917820e1914153873f0d46245c8f08b4505164a1248bc9770aee1edc1b1836105b601dc0f684d1037e124422a928f066b0ddc67d422f820e191415392b3122e1a440f381eb045e08e45a287b123c21edc1b180770bea27b41b38335254616542d587c512da23a492052a396aa00f418549ed93da2d542ca85ab061a39760708e5d217f1e8455445f5a3ca115c2fa90be922f041c32282a70e7e1a8c4bb891703d206fc5a291e10f6e0d4c1b1831705b601dc3c384d112ae12444058455251e0d9c3d0929195ba3c8c52e49178c8a07b4145863b8f6e34742bb87ec854f1a2c3448be11b9a1dfc3088613054e2b245318ae115b62b9c1908a8d0f1a254c5ae91c3129631644ac814b0c76165448b819906ea421c2de935a922f43848af463b98b2052c546832115b627dc4dc8a2f16aa15942c08b450afa1194137836121c22a7c2498ebb06ce092c31d81bd155e0fb4286918b1956060c7c242a7a3fa373431986130c221dfc5f086890d16041c153891725221ec43db876f06c60d8403b84910ab64a348af83771889457e1a8915f22dd4a465a2855706c243846ea92af00224a3248bc5bd252231e2153c6130c221dfc95182a716aa1edc2af82f5007e0ce418742a7818616046eb82a7122d4a8e047814b0aca032c63c8d8725214a7e1ba9086a523252c921d2430f424a92947c2e306a20ae40a480129d770b9475d528d8f422542939c3670ef549b623083af0d7e12d4963523d87fa0eba8f2c55f0aba050c22b8076a29f184c308877f05ea453a8abce2913750fee1fd808ea293041c322443f8c0e10fc302434192ee0d040f64e198022386288ec5791f193eb639291488af315d42bc4f7b81961482035c015182a01aa750c45f0e461afa6fdcaaf17172e2c3c24c998ae613da622c375002118ee6e686110c2618ec5a3cd87054d06f60ea81f903792cee22d808e931f116c00a49178c22184c7d689610b322572153c2f50a4107260e482a68c77032c622804086830a2c1a642f58c22184c01e42cfa6363d7a083c085020e0d04245857d1931041e04282cf0682159c17a83b1020e39845f7857d255a041c16782f5010a1f4c1a087ad0afa2d1473087d723461cec5f78d210c7619dc33c8c9105b2006c4c78631802a05242b24107810a0d042be848b020e0f8434285771d420d042be8b45010a122c2b383b124e6326c88683e113f219f495643df951a2b2481a8ae483df24544834107859e0d0417a863103de38a41e7810707be156488e825d1ef50f7e1a081ef010a0f3c08386311c5219cc167856513f2052c93692a283df18c41a08567076237349484085859e0bd40428b3b010a0b3c9b683410916245c1f083df0d322d1c64d85650aee160c00c910d1bf6053404992c726f502169b6891719360d0424583df059e15945a2826f0aee160c00c83e1087a10ec886856705ea0ec40f79157189a05340c38bef0d3a4ab45798b2704fa09fc37f928f24ee486406e812d23ca2a745248a7706aa02128f2d28b0f0a25344a98957177a305c6fc8b5d10164b748248f5d23ca30fc326864f03ea08fc1888de914720d546bc8ea319ca466486651e59bd22a5a8abc36113f234b495641efa6da245c64d834109160f7c16785650b0600648868567076207bc0a6809322ae4b1c9565157a6da245c64d834109160f7c0f78b45221a48ac593828126e107be9b6891719360d0424583df059e15945a291e5221a426c17a836113f205240f7869d0e7e12e400a82cd247907be9b6891719360d0424583df059e15940a48b4506c20f848f2909b05ea1a5c0f787b29afb29846be8ad083df1d8c8ab81ee9bf70d04245936d122e44346e64917859e) (ReplayFast.packedGroup 6 0x3c9c9cd433b8d2e47dc36f8107067639ee3db835318fb0c5c8dc433b8d4e1a5c3a5833b0f4626345018a6514ce1e141df8d4b129a10e46f48c0f273a32ea19dd1f70dbe041c26a8785129a254c4a58955181e2ef45ae8bb718b2242c4f493451cf617046ae8c7d06761c9473e936712bd31f6039845918fa364c4af433b867646cc6cb846112be49d41318eb31d754d1626a90d5187e1b7c353874b1db24e6c9cc87c506ce4d149cf876319ad4e7e36f833b23663a1c0398459273e472a9ccc6ff273201cc03a845923962dc49cfcd930c3625229ccc6df067646cc6cb819908c235749cc539b96a232ec5be856b27354e660cc939912911dbe22c84910ede1ec219dc77f0d820cec3db44d58dbe1fa426a8eb30f7147de36f8567168a15f42aa85570f0a25345de91f726370d8412e89f90efe0d3a0f2d1e9068a04ac98d8697273e1a9c3a592a50f0a25344aa8c0f121630fc4f487a321aa07945328a67077e32ec6a58f272745079634b939f03c947de3d18a6516a2299a8f4d1f7274a4a948f453a5a3ee165436f83450d2e4e940ab855f0aba11640658cd70ec64b4c6ae895b017214829d2c595168a4b349c9c2d30dbe3eb41b09392a3ef04ac1a291f70b2a4c6e98d86e0a7430d5418b838ea3ef16548fb939f8dbe041c2be855f0aba1edc0ab87b109fe11643b1874125a60d8490e51f78d2e1b7c083939f27424a948fb53a18f0a254c5ae88c1129a2ef460786a70d2e1d2c61f92a527424e5c3de90d5170a2a3c1df8d4b19763b649d1c43927354e8653e859915014e7e2ca939f0afa157c27b84ff0a523fca9cfc5950f0a25345de8c0f0d4e1d2c61f81e50f4629945338a03077e352c5a88cbb08724e7623c939b84f224d247fc0a1013a17aa0f2c6df1f5a4b741b082d304ba079447f8ebb12bd0b2e16f82caa7330dd493a53978142026c50783ed08494e56105806487430f9c1d046e18f4629ba26ac4d50dc14e4e12e8ebb03ca256a9c8d19b03fd4e3e0478464a71b0584750ceed09fd357630e8ea11aba004a834c01b0c3641a26aec72525c131f630d8461075e357463e425b989a3dea0f2c1e504b60a429c5c047084d4e260b48606a70f116415f4fad8c3611847508fad0c6123fe1488ebb03a607946a58948868b0d1437b8b450ece23fc73492cc868b23fc1a291fca70b3dac9b7c5e116621254469937a868b23fc966812b0d4223fc08384d3068a0b748d9819906ea386422f87231c564dbc6cb434591fe04ac350810709a60b741a291b2a70705248708e5c868b0ddc1ba8e1908be1c8c1a286c2a7031704131801099b318741718cd89a83018c59888d71a814dfe38c83f50c99350657b84cb1a814df61bb83751c314dee57b84cb033e179a91ece291f1942a630d8461247923fe09586a1215223fc2be86df19ae041c3db84f720b213fc3f4853f1fe60cbc637855f1e9e005c05985d30b9e342410c830ca6d3450c526535b809208aa498c09d013e0e5247fd0a90d4e04ac3a588ff143e26a452d8acb152e4a945608785129a2ef460b8ed903be0c6c8a18bd904f6391a47fc8ff025642a435084170e961b7c08384d31262269450d8a95254a2afc3d18a6f26b633fe7598cfea6b71e144aa890b12a62d744a68bbd0ace37a42f0846f26b63302498d2a51262294452b8785129a2ef476c93689bd700446f553698f0a2554485894d182e303c4ff89c713121b7c353874b1ed60c5c71d881f12661b6431286270d66031c7c1906505d924c695286a70e9624c4505899526ba3bde8a183211dee25346078c1705d6205c314835f08ee24d29adc71923a712543264cc18ace2d1427485e50bc209bc66049319dee25344a98955181e2d744858c3f26c627a449844d38dbe11642698581092124c6353874b126146ce8518e8723a5428e1a5834902864db247fd0a90b2a4d6c47f90a322971e8c53850a38dbe4b7412e8361164e3aec49c861d05c63a84851914b069d23fe2ca91b311fe1e8c52648ff8dbe4b7412e8361164e3aec47f861d05c63a84851834f029237aa8d9c3210f0e4a949b48a930b322a3c4a98b5d0dbe16543d187bd14ce193416e92dd04ba0f8c1b08e87069e14841ba819123654de64aa890b129a303c0d38d550bd611bc312536992ae202c4aa890b254a1b7c9b480a1013a360e04f8a170bd6159c6c153698e96254c5ae9363129a303c61f86a7126143563d190d48dc31b840839368a6eb132c2f549c58c3627120fdc1fb0e36193a942c957101625346079284a6e311e4312536d84ba01da9b4c6e108b215d42485363807200dc329535b8b2a04ac85492a526364cb60298a6ea6371b7c96e825d06c22c9c75d890d0c3a0b8c72b8ea11f5a0d3c0c88012a5bb2d147c652a58aee1fa466b52a388b2124264cc537193102161d88dab01094a166ab896aa4db001c0fc83f70ca5453e7a981a50bd5127624e839c873f0e7c22750a982561d2c3d08a2313d626b45668ad514ba450c0ef831b0d921e1c083894d182e453c4988a989c8f0c6c36c89331fba207a498c1df06361e1c4a68c0f0c52450c23b895316ba2fac14d89571016305c723871912620dc46ab86d912663d9c40f49318636208c4988e3b0db1391e0ef831b0f0e253460786290772254c5ae8c1722863cec40b8e4721520bba8a7c57d09fe1edc05f8e049fbb)) (q (ReplayFast.packedGroup 6 0x1ed4725c5670afa2d141378c79062e252c4aa8f35176634e45db890b0a6600dc01287a11abb2b0c54c8aa90b32240c48e8f6b0f8a0dbc82245f3826a35748e586c903ca04d48388498826b04ac0f2869d0d3617cc72581350fda4b345a091f99d6646f62c087b0826b01342a291bd026a2c1a8dec577020e134c851ceb32599392e0f285f31c961fb43d98b070b061ed2725c5771aba2c1c3768e4b25993cbe4b6896f122a366c6fc8f2e9c9706b40a18f8d02e616b42d880d31c32098c1a782e30ac611840464d5d8aee1eda2f9cd5d23f217cc3648b41229604ac0f2869b0d3a46f43c28709009a254c6fc8b5d0eae30d41938e4a8be7079485187ed0be61ec2942c28b050e08fa851d1f91aba4a143648b4121454a1609581e50d3615148fc8d5d0be61a74026810709a63acc8a5928506ca04d60d6816d064e04d2942c785050e0a2c4a98b5d186a07d49a351f99aba17cc09581e50d360c5c3c3894d181e02148fc87ed250a1ec2952c4591d6547e68fc928596824c828fcc4d31d664c826aec5f303ca35748fbc7ed0f6946f60e98d3a9c8f08e45384d5d8be604ac0f2869b0d3a357437a87b70d92391c851d14b20e304ac0f2869b0a8a1a740268f350f093d6606c90989e6b1c244a68953181e37e45ae8f2f8eaa12ec4d14e47835a01c40398545009a37ee7c685ad0b620c9c6fd49a38e1202144d14dfb8266305416e83752145357618b8787129a303c5de86f50f6e1b24313862503c24c840d681511362289c2eb814302e602fc06c8a9b078245e427446f5960e1eda2f9c12b03ca1a6c34e8b450be61bd41b08287064e013411f9321229607d467fcb1318691bd60f285770fda160c6b745f383ca15dc3f68b450b060a2c6b744d389a24a8a24cc7a115b90e864df923c853323dc2b7422384ca0742110cf35187108163d18a3483cb079457382050afa4d141a982210ece041c63e42218afa33fa102c1e504421a5c546821b040a16540958ad315b62b9c4fb89b9145e2a7c1df82231592352c3c2894d12a6255460788c1121632ec7b58f2704f2332c40d881303b231d406380cd20e1088e2ca85ab1bf508860f2812b15ce081435083a11592105c531859515a62b6c4fb8a2f06421e1c4a68953129625544ab8c0f16ba3164604890b1016021426984e30afa13fc9a2905909ee02fc1a98aaf0a7e292c0d3899b12f63fe42f4810f0212060414c8223044218a43278e3909323cbc1e144d38256079457383a124be07940958ae70d420e845648a6306421e1c54f8ad315b625346078085182e26e4517874b23f2077c8a1847705ba17cc35384d31c8e0d9c94245f395ce298c1908787129a305c8de85f289a7134c8d943a194c62b4c18d878b07422532371c24d0f610e863f48c17139a47dc53c420583ca04ac56986e3040a4d9c1a98ae7062e3d643c38b8914c6253405f8c0f010a13fc18b8787129a1a5c5468bbd181e26e4517874b153e48ac35392a5159235742b4939a840b1b8c0f2812b15b60e84371836306c237cc0f28b4516aa256475986f5020e04ac2af91570aba34fc19f833902921a8422a87630ee2081484343a19d661bd41b183611be62d145aa8959270e2b9c18b83a117c22b22371c6e326ea4d169a287b4a6eb07940958ad326cf2b9c2b3857d1ab93eb66658b311046234c0cf93749abb2a7c53c83551ab91b8e93681e515922b9c56d812b0dc63eb418b83a117924d163b387b687432b4c5708ae70f0e25346078a09182e27dc4dc8a2f153e1b442f9856b199646f434b8a8d077e352c0ec8c75018e1574594844d074146f65698a6323f2077c8a345f395ce2b843c3894d181e2b4c3688a0912aa242c4a98b5d17d6305c5de89f7137228bc3a591bd1f6a17ca936c7e91a653eb60f28ae102562b4c56d8ae713ee26e4517874b0ace15f45a28577153e09bc5648785129a254c4aa8c0f182e2fac5ae890b0da20c5c7c191bd0be72a3434b8a6323f2077c8e183b90e2a3f746658b310be622cc59488d326f6166c93647158e2a193424f93848dc71b7c3718b451f5a1d8c3d94d5d862e1e1c4a68bbd182e2d441758a8d03be1a5c53146e396aa055c4ac826505c6395c1a7819102861b8c6ae531b85c60d3a7d6c25d1f5a3dbc75d8958a3ef15dc73447698ed24e245df51e9855e0d2a8dacbc710093b4612a83489cf715f45e48cff99ae1ec45df824d02c646d23b7c01521a50d1637187251da104066b4810083cb07948fe812b03ca0d143b791ef24561a5c67f857d1cd21d9c0838e7a99ff1e143a58cfea3971e8456a4cff8b2a252c19d8955121631644a68c0f0f4230fc5118a99240a352c65d85ab04f22b0c7938cfe8edf07943b7922a9cfb2bc4023476f82560d1434b81e50ede2d542af855d1a7e05243b387630ee21edc1b08eb3067e0ce48f284550f422544102801299ff1b648de89330ad6207a3b7c5670afa1e148f7894d177a0cec3d08b5115311d96408938a86771e8454341e583ca0cec96686df020e13543b786df09aa3ad219dc34503ca4b349c992dc83cb47a41a2812b03ca0cec37086df020e135467f807300ea11649518d93057e1d94486861b239513565a285550aae4c6a19dc69723ee0cec542914b1352287c36f81070d4e1d2c26a8ac10f0a25344aa8c0f177a242c73e8e7b152d49d618b90b29cfb) (ReplayFast.packedGroup 6 0x4b3a8fecb450dee47f29d4c6ff0e5e02240098011002a412c5c28948a747031485a8e7727454e9e5658a83170a2a929d2ca97151e2e1453d53a38ec2319c3e78bef0e5e4e7e2c1858127370e049ccd2bd002a34ba3b0c7cf0ec234aa9c9c5bf1932319c5f7872f00d64e262df819503224da42b24c7d86aa31f29b4d2071ef54d1e1bd8cd9011939de36f8e76a4534da45374e499c9247e62af921d09fd39de73b8697018a1c8485a91f918ce34ac8fecb450b020b4c26c8778a3f315dc66b51f78e421f3a85ac7db0189409e30d8461204d38c60a58e311d7539de0628c79129a305c73b8b451a55374e30e8dd30d813bfe1bc8bee9cef03143908f6f1dfe1f6c63387cf0fa2171473b85551a5539de91480150022369473b89cd12193bfe062872104ba1b0436183791c6a2fba64cc5bf0f9d268e0a18b5a926f00444af489181b224da14bcb5d1bf21c3432782970ead1c7617781e58c4613aa0d1c70d0e9a3bfc57b412b84ba268c5938958818b03140d18ac902562b4c56d81e515ca2b9c34d84170d3a086c3f6871d15c21b2c380831718f23d8c69c8bb321be25344a9895503a607640fa84c5177a305c6fc8b5d18121d5c6de82bb05820e6c44889b9145e105c10d8997149601349a3471d95a627dc517831718f2253460780850e3a1b2458390a31a7218940a8858314f20d545c480bf105e13fc54f482f818e1aca38ecc7912aa30244a68c17177a2b2456989b9145e105c10d871d1496265c54f857d0f611c7638e8a9f0afa41c238ecad30f6231e44a68c17177a27dc51785670be63e0c53c8f6919aa1acc27341a38bae04ac0628ad315b607945728ae70d36105c34e821b03462b843658701062e31e469c8f631766437c4a981d908de37e45ae87571b7a0b0438e41a3818a04ac56981e515ce27dc4dc8a2f0d361a9c0d186c9160e054418b8c791a7225340f08c0f010a189464c8a9f1e5e0f04063806317120d544174dfb94f20d545c441a395ca041c63c894d182e303c18b8c99153e175c56989f7137228bc0d18a7906aa33547b48e3b1712031c79786b30daa17de03188f70ade37a2269d2d909fd031609580c523de031409581e50d3a1a6c56884d30fda1e8c53790a30be64782269d1ef09a6290418e878712a6252c6fc8bb714820c742bb8acb159e1c243d18a6f03461b2458386ed1682428c3ab81431f1a16542fb87c502e60e1485944d38aee01342a287a314de068c3758b070dda2d040d68dfa834715dc08384d31d6903160d180c523f9392e70f856b0d6503160d181e5018a392c3f692cd21472c1c2c18f3596821ed2797c6270d661892725c0c503ca068c3f687b323f24b325ebc2e101f2481c2ab80bc818b068c56c81e515c61c24062812b0d36392c3648b070dda3cd48518537213232647f980d7087a0f1c5eb895b1e5e16543d187c514ee0d9c83d50a3955a2c1c0a886c90bae292451589f3136a2a740668caf07821c2485188e7123e24f43fc8c350eae0a5c1638ccb26fe208a851c315019a2ef460b8cbf020a45e279ac5ab25ba4b32725c57703460794095869b020e134c85187b68347068c8e581a303ca392c095869b018a3cd485a87a323ee29c285acb0702a2290c18e8787129a303c4d489e7143e1b242eb9389152e14dc85a5389863a4dd63c3894d177a303c69c862503c24e220d1c12b03ca1a7434d8417018a392c364821b27264acc24c937509c6068c3c2537b89f64e6c27b41a3929a254c4aa939926f61e846078b5d1812017c522862518720c740d180c90736043c1e1804b102b205445853758f0a4acc10d939926f64dd42b591d8a73b3fcc27d537b929a254c9bd8c0f1bf22d7402f86270eae1d5461c8c3503b20a5c38ec49509921c74468539b9fe646ea9c9c12b03ca1a7434d84171c961b2410d8b0702a24e4c3c293998e1225344a9937b181e37e45ae8c3f0c4e1894824875720be30d40ec81e1052e2c7a9c9d39303ca03147258f35264247de5a091f6a7270794095869b018a392c3648b0702a2105c2eb93930f0a4dee384894d12a6303c6fc8b5d187e189c31290490eaa30e40f0846f26f54e4e2eb8a27136227bc523831d0f0e25346078bbd010a189c3128c9903c22a6c9c4c3c105331acc03182991f694dee24a90769e6b159c2be8b450dda4dd2725c0c50256079434d81071e6a392c8f08c990f6e0d4c9b3916d23b14dd69b38ca923b14d9e3d08a44a68b290c2b3857d19522a5a79ac12b03ca1a6c06281071c963cd426991e09e6b478464c87b706a63acc79a4e4b818a07942bb878512ae202c4a6857d0ace1fb42f98e4b04093cd63d192249c97334c549901114cd268e12e8eba8be7160475987b2826b052c04740c5826a47f409a91cb03ca268c3f685f306a604ac34e869b026a1264959804d1c961b243d7828f1bce0d9403b8b75091a364c69d9157004a07640f08c79062e25344a9894b12ae3cd45d990df177a2d745db880b0a6600dc8cc80a118721e84554849515862a6448e80c49c9707944d187ed0be604ac34e869b026a013495984990f461ec42c08e4b1d661b2c53950718a7e13da4d1c135239604ac0f2869b0a8a17cc34e81350932013483886cb18f225344a98c0f16ba268c3d184d11d6629ca2f9c13523960794095869d0d3604d42f987ed0f661b2424c92b3009a))) (q (q (ReplayFast.packedGroup 6 0x1454185441d8afa47e20e2c5770fba34fa013c2a7030e07149dd869d04361a6c013855f0aba12c45168743083a491c98193b71c5910769629059240e03d4070878512aa30249a487a52799009e153869d0436061c2b3857d255a1e144a68c17177a10743d28027159a288c4f593ad15314f463d29348a79f2b1454d8b25148d4f363c2895316ba25346078a6f131a29c453a8a0314da299c539841d0d96282410e8b2f1ea60a5c0ec919ea79729bc10e8a74a7932a9c3808aaaa78f13a453341c5854e061c06281c50abe49f46918993029a4ede6f387b6838b03140e287a90f9d071606281c526e30dfc3eb41c58b0616040c380c5038a49f49cc5345a712393293ec3810fad07162c181c520a3024c00c845b029a15920e2c2a7030e1a7410d85670afa107406287d706ce1f3c3d68b4524f61e0430f81cf038a0a4415d878512ae202c9d0441d94de26344e58a7114ea299c539870118f21b2c10e8317129a254c14b88a103b22ecc7c183b90839374e73f855f0516058c03b4187854e061c34e80c50c1e1b9474e915f0c8a074c4bb86c10e7231e44a68c17276e33546d24187830e457c3d3d27d168a39fc1b285d582c6157a0c3c2a7018a1a6c0c387dd0aee10fc8b487370e72057c2b086b110b1061e6e981870abe055c2ae86b90d621e043db80bb229a264a0c3cb450dda160c2be8567018a374c39c8737030e35bc1408b270f0a253460b8bbd0fa60e049018011278e36920c3c57d018a374c35387bb0f0a25343d3857d0f0a254c5ae894d182e03143e485830ace1ce439b86ff054e1a6c940878105be0b8406e8cd5030e00942ea4187968a1bb4083914d08c227142b283e3086610d40c781870c9a04b49a245d58f0a25345de801520a2243446480310ba94a063bf86b925021dea904c47526e1374e3c280c525a60a9c34d87d706fe0e0490487d707020dfc1b389571016252c62c895316ba253460b86a70f761e9c6e9855f02ae2c145c68089257a004c869904b121a00744648031112a257c66a8317274205445c981d903c23db49e2c2c11f09374e3eb838106fe0d9c3e7894d182e2ef42b387a91ba649849e28011278f3354828890d119200c444a85d58baa257a9e2c94d111a117c2b286c3026e092c9e1c3550665482690490a9240e03e460a8301200e023a3d3cc17177a303c537898d140629b453387a7062e3b6471d8f670ffd4b4e2be855f1c92055c2ae813f08b22c1c96953c195ba3c6452e53bfa72e1e0432282df1c5a01c40f653bd896a12c41d7808ea777024c0488742a77329c453a8a6514d22c8453953b7964e4ada9d9c56525be4bb274ec7371d39379625a8de49c3b02e470e85650902157a9d8c611018611946f153a384fe2c9a93ec1eb1ec147de30791f69a5f4b8493e808c9a2b117c4df426d9ec2191413682908ee3062c0ca81328e27481c9508c4d07fa34ba153c713054e2b640628d1512261cbc8af877113c33bdc3e847718f961dc43b38689151616fc55683ed12261cbc2ca868b13c207d43298925114e32aa4f0c2b913c24e5e3bf86110c2645ba68ac2a7018a2d8c68a53858fb639ea68acd1517de0e0470c4d1586fe2fba153c7131a2a031437787db054d34563898689018a34542e185c50b7e16bc37787db1a5634b45a28581050e13643c2877912a644465ae93a89a2b1c4c344915f018a1bbc68a87db1dfe34ac6968b63168a16042c182870516136432287790c221cbc5f7939908ca44420afc18702be4af293cc4810ac949de1908cd51ea23db47b481d51f0948a62af84ff03224872136c61304d947f6307922323ef1b040528644a16b2d1437b90428743117c1d047138e26031485a8bef2276244a85ac713018a1f6c77b4fad855e38ac2aa8cd69dff1f6c8fb4ef787020dfc6338e189cef0dfc70c4715943e4e5c5034713818a42d493c92291cee1d2c9d18eff0b2a16bc3c2894d12a6252c4aa8c1716ba316448589e923fa105c34b8ef70e262b2c52c8abf154a470c2858b930e2a3eb290dc013002a24327d6ca951ed6278c4d292770bca17840bc846f24351c4e3a585af0b2a3bdc2e285c30e261c562b38e828e270c5c3c28955121627a44a58c5912a62d744a68c0f0e2a30dc38989e7152e2b040448a090da20a4c9c285068e270c5c61b878512aa242c4f4894b18b2254c5ae894d177a303c38986d109d22e4c23485e50bc2054c26588d314122cc2389ca9326ba17942f08a090c52069423787128e2b2a9c5478aa31332275c52986d11ed6470c36987151f593bde3c28955121627a456689ad14ba077c77b51fd818a42d477f85af0f0a254c5ae85c50b8649e491486a1275247f474153af887245e29c9ce83168a1bdc1b08d2ca4f316fc93c9392a74742d473d4eff818a3bfc914496b8dfe24a2369c6d312d54b0e9d78a82a453031485a92290b5e15dc3b05229818a42d473b93b1082e1a5c9d185950b7e1e144a68c171cf61d2c9d983170f0a255448589e9129631644a98b5d129a305c6078a6f131a272c5388a7314da29a45339229149a4b0c7b586d117261b4c8e1802d09ca3eb29d9d3b30f4a2b329d9c7a527654ed61bf913aa76729740ef8cd4a4f332649038c6717de1cbc93c53b1818a42d43c2894b18b239dc9c993a30b2a4eae9d59204a75f2b2c6558aa4a75b175466a53ab8f4a) (ReplayFast.packedGroup 6 0x814903c7a314d90816028820514ca4cbc7ca8a36840b1c241df8fe30d921ecc94281f5186a247c5de84ed019a0812634d389004e10fc34c83290ed231a4891ca7121431e8c56d4c6997622abc5468a9f15920fb41df84c7184a24846e488bb0ace48ac0708b7f02ae34647c88c6897631c246c289a1243a0efc2638bb124c526864d08a1715020d0c5514d8594f62a3c5498d73274910fe3b4874b004e1a7c20b8d8518261f9c2bb8d33087e42843d84d85a40e14c407c8b230a320ea4256804105be1e0430e932498274e24433c86711c3014c53848678e964a24029925f131a280c53489cb149a315c53687090b320b2470783f510ce23841a987b70d9209b486d880491c30b2418988e10ad615a460948e185920c4c2cc88e118a20f04609c8551efe1b5c8914867862616642b38b4511c23324628826f0782206c4098839009208ac4348867177a2edc62c8fb5123a03a47d24769804e1da434a92f08ed3009c3b48a7115ae2a5c5658a5b0d262a141aa8d848ed3009c3b49251004e3d94609932d00a6299c5268a6514da284451a4769804e1da4928c69325e11da6013869f0fca494493685770ed21ec2928c0270d3e1f94996925f24a2014c2b38a6914ca29b466b83ed0b3208bc70753ad951a447c5315251a4be014c5348a6714ca494453653978fce15dc69f538994de1e8c569532588ca01cc2c09324a6d32aa47d28ac29b6f1f4c3e78af91b6d49f693e8026a68b055c2ae8781019618742908d8700794bc69908ae4a5a72a6c5678ca115114b16567870915a54ade04992f0a55f2a6c5e08a46a543022c047808d27314a46959870115c14a2e2b9853909ed4a06009923a90db21b4326527da4321e3c3e98ddd0f9e4e2458682b700d539de1df8a8c86870efc5c28343123e1b5c36a8e768aeb11642ba855ca437004490d527394a636161898d8497db151c5f65219a432146a928c599169d39de5de8e7709cd48763d18a649cef39dc2754c138a5a304c90cc51901962c8a8dec57d1a7d37763e78ddd0fa53fbe37c91bc9cef056c8bc4ddd9bca28b2591c55d1bba15923d3c4c715b21c0451589f3136a2ab45c283ed124a366c7078b99121624fc2cd8597084a1d748058275235e0b047f785ea886b1e9453b42318d9a332a013c027242608c48af8027018a183c3728e9d0c8a1e9c4bb8b270d821ce495b8e188463009c1189212854f334c41f8b248463009c11880c515b20a9c34e869b086a1ce439b8b231c3110d65a286ed020e10d2716c15725da157a591c1570abe34240c78b22989b2dfc44b4b23a29a1dea21ac57d153a160c2b387390e6e386437f838125021e04170914d01ba11844e2856507c610cc21a8c4d02be1934096891f19a629223e4c4e90c67033c4174231804e29dc9088027018a18cc58282308e2748647974231a4fa08c2319cb450dda009c06286331a2a4bbc93e8e188c672d143768f6f0b06009c06292d3153a0a9c34d869d0c361f5c4ad836704a345a45638a7724fa4dc470c81b11f2a117c5248565064e03b490e8e6e846339dc3eb42198df607a4322418794e229d4539870104d9009e153818704624eec06282190aba12c451081c5004e34fc3e4855f04a2457c37f8c7912a637e49df86c904da37846b382d98f4a2b72136ca751ace293210cc0c5054e061c0e2802722be08c49dd841d04a21a8c2c08583168a09bc37d87130ace1bfc63c894d12a62ef460b8df916ba086432281d319aa299c7da8b228433094406282a7030e0714013915f04624eec20e86a30b02160c5a2826f0df61c4c63c89571016254c5ae8df9129a2ef42b386ff0c2218cc6318565029a02ac5918219056e0ad49cb42198c260b6410c826d272e0d4c1b387a5252137863d28a5c964726344e58a7114ea280c5268a6d14ce29cc534928b278e36f479d905f019e2c8a389d15f1bca481c38980e101ea10cc5a3864518f2074c4a68955182e302466a8638911f0b249d0463994da299c5928a3484a303141538187038a009c8af82312776107437f869104a234fc2af855d0f9212c43a18a21055618e46ba87852606254c9dc87b71bf21b243d2928c8c731a44062855d0196157c9b492a1189a154c08e811b02c608fc31c87b684a303141538187038a009c348915f046218845a285810b061bec0f586450efe18444478c6304a21592631c4b108c9094610d8137189a49cc128488f9bca4ec2317cbe70f6e191414ac28b06c908c61188de10abe03141538187038a009c2ae927d26e21f5c4c78367111e2d943c0862f0f6e264c05c8d1706221e344ab880b0529223e716927b00e6119214ac62f0f6e0d4c94887a514ea3c8c5264231818a37842af82a7030e071401382310d220a5242bcac3034e291214ac21b026e18843eb836704a31e14631894d2772223c44d8c17062e0d5466a93a104e60ccc3d281b9052a078c128887310ad37861538187018a0714013823122be49445a286fb0b06160493e93710f9e4e6416c87ad20a209b493d8de0a4a32d1437d915f0d2207ac3e787d70f5a0d9c957826d0576318c9dc889b274108c60629345046215749289368846303149a2858304621a8c9038c4d0aca4946726937101f20c044c78b65007908c63e787ad0f5216045a28e4d22be1a440f58645255e1dfc30993b1168e09b4928823d0462)) (q (ReplayFast.packedGroup 6 0x29a453c8c790b320c5c4a6894b12aa303c5de8c17176e31644858fa50a0e3dac1fa871b1396280c4c686a70baa29bc3078f9d0c7e074c1d88fa385d6419427345d58baa38ec00180e71f091c6e1b7871b0f893bde0358db51dfe1b7c3a5802724ce4a1c7d186a706aa0c5c3c4894d181e2ef460b8cd517420bb47b481d3018e3e743d189f7145e17545694db59dee29cc3d08a790fb62d8c3e790b90e5e36d277bd3d725fa38141aa83170f12253460b8cd505da3d9c06381d3004e3bdc7bdc7a515513bde3c4894d182e2e844a58c59177a303c3a590790f4a48ac51185d5159a1bbc69586470ace419a702c06b242131ae03588678fb63bdc85c45d59db238ec49a8f2e80d7009c2ea91d118d6219c0358e052432377429a92631ef636fc8a58a7114ce29b451a8a650e12131c0d380cd077e3f8c61186c90ace15742af87b7246232f28a5c7a31ef5434e5409011146d3dee03580270baa474463588671c0a377490c853524c62b94928856702ae3e449a24e0598d614c428d879d164611f49e68c9b1ef531ae3f385771a661ec46088b0702c605a43cb85610c0e150c22f84da90cf17548e8806b18d6219c0138ddd25e2452c5d8cbb10dc1377630786e50c7e4e5c320486798d6474401388670766372630786e50c7e19040e983b10f46299c5368a69146a1664066831519ba332447185671112381473f4867882e01ac2ea80271b924abc996886725e13726635806b0baa009c6df8dc914e226a44f38a1f152e2b0455393b1148537266df92630e121e8c4c68a0314ce272c5368a69146a16640d380cd062a332470785670ad60f8c1fa855d08fa326c2228043021e20fc421883d177a305c5ae8bb7020a30d448e87c5053e3e1a6dfd0d314e931ae03591d10baa009c92f91f1255e31ac30786e51b7d31ae0358ac90baa2b9401391d124be47c49578a8d098e2abc56d83ed065a2a7c5698ddd077e30942b38dc91176055c0708b7f1f2231aa944cacb152e2b0456b8ad50ed22a121efcaaf15b627dc5178ae115922b94546870107da3aac263898710da366c2cb859b127e0f7c16482c112cd32f628d8cbd0a4149b693687b702c60d92936c4830df908ee298851b047614628f8ca9f1eb629e28e8c06b2455377654f8ddd15c9434e1b690d29eb72abc4dc89f7145e292c56493b115c937de9288ae49bbb2b4c5578adb15923a7c546443f887e2b4a3b4c6cb1fc517563f287690aee34cc3d885d5177d36de3f28d1d0dde37743d88611168a0a2c1438b0123a21df23b4c06b0fca009c3cc83111dbe43bc3b485670b062efc3d9835300a6299c5e08a34945b1df474d84d88ed31f9469f406b96361f643e982b7004e3b7c1c0806b1b6e1cdc2bb8d330022264c944406b8fb21f4c58d8381169a009c3cc8f5b1dbe1e5c9ea806b06ce0714516854d095611141d8926d1a3a1da41a9856723e2299c5368a35197e37dc75151f18fb21e6418893d721d647c2936cb1b096215742c1926ca7af1e9454c53d596361f643e982b71dfe319c9e353bfa77e36929e9c3bf14c937767f786ef179501ae3e78ddd0fa62c3439c806aa79b183c17c8780a06f151c81b53c78702480c89a8da500224efe3d28950a7630d540d380cd062a3e546518f9306d60da443f8887182e31644858899194e0e5c57b82c71ea536fe31f864124d607ac0f38dbea73f38f416391aea72f49ac9c4d2fb014a1b12997c32d0f314abe2a4897c9b6f36dc3e7527f865a270284bca5b14860034542508d83a6425a7bdc5311eb6112a035c53100d606440ca8f7b0ac93d861c0904a935714d44be47af8b3233223b0c48f090e1df2013c027040a22042be878f09f6157c27b8161020e2c1c9994205804e08143b485770ec11da63ec8d3e8ec3009c3b0868d0d0e081493e87d91a3a0d4c347915f0fa60d9c58d86ff0ace2d143d7828b1ec242343228a2d0efe12c45918d1706220cac94289ab14e21da454b511b94d22a3c9578aa2935726ac88d927f14d9446e93f911aa55f3e5451d527f978247c63d28a44a23729a45268a65223628d24d5ca7b14a22a3c91c8a3907da26aa88dc3ed098e26ae022886c8ec308140e2820513561d8274fc3ed098e24824d5c0270fb234fc01383290fb21f4c1c08695163616044d58a2d223612c48f849ab968a160c15b873724c22c1c6b78e9f00ca00444d5828b24fd4a865e08a3ea5131f6458d87b10d6215823b0c205004e2c6c3ec87610d3e1f4c7708db7145a12c42ae8581223647c2942ca5f14ea0d5418992aea41b2a9452991551551446e691911aa1a7483454d4db78fa60e0415b83671b6e1cdc89a920321a600447798f9512bd49b68288c8e8ec3009c1028b1b0fb21f4c15b8eff16c64e7c3b0511b8032318c2b24205804e081488d87e70aee34cc3d885d517cd446e01382050d1e1a348af88e124321e543c78d1d1fde34fc2c18b450f5e0a2c7b0908d0c8a1dfc30892a116c303e468b48e18d0e1a3c34692f111c2497c384805314d229345328a6d07da131c5b04c69961624ec3ae4769a2362b0221fca8d14c628445254205804e4e5c013843f06521a643b48c691eca48643c78d3f0ace2d14102926394de2b4c54a8abf14820db47ca4205a4a208145388a971582290c98b8f94a4a32a3454f8ac9149648761df84c7019a069c6114205a536) (ReplayFast.packedGroup 6 0x357e3ec8d5f1556446c82583670fa21bfc39c8dd12419357e3ec8dd11abe39944f18abf134a286c9d88a409ccb4864442888716a62d743d2890b187e4d8c4f48e0527622b0c57c876e9c0b3bcc57c8a449abf2b3c52f92851abe327249bca9b250e2a3c2ca87d91c0a24dc7bb923914f60fb466d8a5105923b7c8af8c690dfe1c043e88a9906fe1b948fb4cdb865a391249bc5951c0a1f642e285c3151e2a54770923914f6104c1f68cdb153224dc3d886eb07c2271457c80111c7f004c4af49378b8a170c2c085830aaa2d141f08b0725ee4b7c4e2893699b71c043658cda9c0b1f641aa8a931472069c6e88a5125ce306c44e889f152a37e448585e50ace1ec436486e51ace1c0454c4dd186521de42a6879a98370d5452892e7183627323bcc69921a1087e06e8595043e29a453387e51b6e29bc3bc8dd1146a3b849678a6511ce0efc5a78de1981e3e026e8ca6d14ce1f94664856718d7335c91547798b8617149da8da48dbb183c36e9222843f087c73246e98fca43ba10fcdb701ba1ba471f8c6b1c0a087c5528a7d06aa49ca10fc5950dd2170c2e283550ef2278c55f92c31506269450d8a5918a2239c47588ef07da0c4c5de8c1711822d7440582eb102e3ecc3298f6d1996466410f8dd110451de63ef8de10ace16042c18b45169e13645df8a4f1a5a2734143888522221de271fc5c50b8616543ef8355254240642a68e3f0f361a541888fbf24824b0c52088e7182e328a920d21924824b2e882887ea5432a8c8258a3b22760d9c7b850198fbe1a4c3cc83111f7e105c80c9241157e290466485670f4a335c566524186aa1d2c90c887f110e31645e6890b0a0e27a41fa8de10ace4a8476c8cc09bc31ec466b86c9193a378290cc3551946273451950198fbe43ba374c6e91cc936de3f286871b6e1e5a732c7e521de014a374c6e90d0e36dc71f46e98b8a170c3f28595152a1ba46358e0514a2273464e88850d922d743d88d2d275215545a282810f4a38ac54c4e058fca1a549974c6b8d26152471f46e98fca0d545498a39062a069c8778a5110aa273436488870f62242c73246059f6a3cba24ec48909b9037606e857700d629dc24e8ad1086a2b7c372885924cd127606e857700d629dc1aa85d7155a2a7456c8a2b136a4864571843515be4b34573849d0fba1bfc39c87370686386454581751c5a06d43028a49019a328c18a8885110e305c7c98b5316ba302444c9209040a1934389917924820682302c54503561812228cccb10362ca442d80c705da0bc418981e285cf3b641028b311ea64062102c6d70dd103760358ad9155a29dc06e8a8b07da2b1c54e89f3145626d41028c6b15c6381435392ab077e309474f88bd181e2ef45be84eb018e056c1738450a55737745684c6b80d629dc6359266a4c31eec98f51cf982a473a8cec3212339354e3f38d5296c3005c5b051af8afa46ba8c5c09d231543d61bf90f4a2a306648a851198e964982692c2e1223132661708d24992746dc6494c2d8e62326430a846d185a1f3c2e480670ce201a415786c72446120c6a24997862a265a6a0cee51a814a4e010939e9ee741247b9521fa43e13da5d7c321175d3dc618a8f70a39f01948e74d538a72354a5b0c2e116c1245e2be8916a48f024492351afa596411a8c5c021235d43d639e90f4a07b305481e515181224542628c56b18a113d627a9332a1e3186c949412fa1e204ba6f1c5bf1bc53d6618b918a9e1f324c78748918a763d622bfc57f11210d160388344a5231ce49a352618c924a42928c523254d48c69308156a2d306649554d378c3234da681c60d1a05344610b8d1099e3187467842198c26086224ec5af22d111ae235849c8a2312cc28851c18b6a47021cec46b073926063068980a1130cf498147cd8f9a42224d9c3a5136500261478008a0cf2cc46658af720ce2ca290cc7a50f462b7c77f8ae6a423417c1e251f18eba47462ee83949f3b0dac0cf917c9def1e144a68c1719aa074c18b895710163db44a98b5d181e0d545c480cf018e275c50789990e260fc4552815f1ef50fc671d8f2f03b21b547c28ccb0e160fc459445d5813a027c1cb42518c8e190c5f386110c26160c988895082bf1b947ce40dd8baa01ac01389b513e628ac54e8ac7155a499c57183552762292470280dd1dee033c2b58f9281bb2a74188831314c201348e880dd05c203b4184830b06ce0e041bf8067171a1cdc2c1825081bb256c30d815708c2160c5a2856516462c1c06e905125de057c73751d18596081c1bf8ffea297166c0cf85e4a0cf1c340fe864e9def1a9c1aa8a9d1052183c37286410c7e074c1d883d305d6221c5e684e7105f159c6e9482995c60d5454e8aad15b228ac4f989b515a2114406382ed110a21fc4438c1716a62d7462c8bcd11322e4c2758f6d1052189c36b87131f0d20a60f08623052e3e1a228c35508a2221443f8887182e2d4c5ae8c59179a22647978b931db23db436b8ccb10461c4e38691990c9d11461aa82ed05d607840ec882f08a21b542b4871288a30d546658b31118e2ca41f9882911363db422889250ca619348cc88218e162bda228c8a71042141c2cb845090530fcc4748d9b10522e4c2284db595c628ac4f98ad10d963cba2ffc0c71db238ec0ec882f0bfd175603580270e9636d477f86df1dee29c453b8a6714da)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x428c2658acd15962a9455f8acf0e022854541879f14b2359c49f8d9b1312193a265c78301ba1f642f990a30d923824265498983ea0b741bc8ee11d8a35a480b44cb88d23d6c3ec84cb154e2aac5548de1279229f43bc920c901b069c0668cd30bca20fc592810f030640022f1ce271082220c4cb44cb9eb61f641988f771136241c496893f0996178c56a880d14b60c4c16491551c7a1ff43838705098a0d4c1ae835f0f6a26bc2b3914a901b1f643cf8a850ed21bfc6e3479f8fb21de22f1c7d90bc61e7c4c4880d149e2a1c380915493132f4c25f84c50142234c2ef85d90ace15ac3da83530c7a1c048aa87571c1e262416383f300c6207c4668879089e1ab40dd864f123e303c160824f00063cba31eca5d062618f2406cee110192f4e71e87550e0229723cfc7d90f3e1de44c88a8717a61c04650c2c10ead178e3ec85e31c092f4e2b5856911a6281c54387010eae1d5416384bf0bb22f4a469c039006a00dc87b479f9d3e452c406879f1322273c50388d3150d20368a58ca111b2237c5bf8b53052e4d8c61f82051ab2069c40685ea9ab327ec5228701195e1d52650cbf1197e27ec52289c311a71c043ab8755058e0b0465744cb8fb22b5c56e84cb0ace1ed41a988d30ef2297c18981df100a246c44482f31dc2033452348d38fb2356454485e38b2a31c437f8b1a899732847bd8a5f100a244448c891b16fe31645e688892036297c51389ef136235ac1e08b932386385c57b88d3033e166c26585e29ef71de49694f778fb2245471388411106366c5f88f771ef6287c56a8dcf19a2296c54289970f3e290a7bdcbf10fb2201431283bf1ef6281c5438a4f132e2cbc51b81f5065a310a7bdc3bf100a1de44ff89971dc228ca7bbce272036220c48a880514be3dec2b387b506a6201452f8a2713de189479783bf1c3e3ddc5444f7b997e4b4c7bbc79f148d3d6e3ec8a9715362a643808f5b1e0e24fc3aa8779247120360d3914b0bca41142ca835f101a1f4a2f9c5f30f613d6e6cd8a8f15323aac3808a7b0ef23c1a733c7570eaa0b1c16084bf195e166c6288bd39c1e207c03183f310f2233422786ad049e06ec001864f17a63cba657c4bf0e022bdc82288751146033c628901b195e11ac46c86ad16fe06ec5974e3f9c7e0b940a5918092fb152434c897c9ccb11843184e3f8e72098c948861b1c1b118436348038c9e200c5c2864d1eba0fcc1e14dad9c1e0fd4483893f12da3b3438d891d104636b46654e098f0603746e8c7e5216a39a26e4d18d1995336e31982ea98272d142af49e18f4e2a2a414c555168a1ea497b40dd830e037441485af24d120a60c38a7701ba499c2e185c5122620a43d28adf0e72183c37292e1202e4bbc834895a937f0c9c8984829830e2a745638a2b155a29dc4da89f301ba2b6493389e115c64ec4524859518a2244c5688a3115161e9456f88290e720c441898a6106fe013410582cb061a0c1c076877f12b611844df86c703e20a9411f49e192261cbc3ed89e097633eb489d493b8aee1f9c37287b0845f2b4c3728ae0830f03740c385af224603740c385af0b5a16c42ca8c1314d236941498a7914ce15dc3f387b10f6a0a3c1b2815102d224ec5328cab11d62d741178c3b14e908be3648a671b6e1b7c537822f18e124ee36487e714f2280c4c689cb0a862ec43058a7509761c2491586e514de1d5449f893b122a366c5db8625040a4dfc48e8fae982703740c385af0b5a16543f385770f621ed4147835318220d940b48c13250e336c26d860b0a8e3d6c3d18a8d2596270266dc7e70a861b243d1922b0dca2b4c64e8a6318d71a643cb4c138fce15dc6354bb18a8643924e0cca3149524de6518a4091c31b940af80a50d81061e06e818714e242842e285c314e21f6404487a515f22b5216cccbf1495087e00880151c7d061e06e821f05b2061c49b832b176223844e08ddd24552ec653c8a6d14ea299c534859514de2ec45188e65182524de2ca85c30b8a1f646d28ee115f24b3c7069306830f29b4533859514d229d451a8cc90ace061c7588a790e1224dc7858c1311c23724916493794f2173c19489371b4a0e0c25782cb0ac600bc1848ebf245924de0cc8197203e0c248a684612459061e5368a7514ce165451a8cc90ace170c2e287d91b4a1ec43da86c906a6374457c8a4d0592061c704897a85b3037410f89370b2a0b640298cdb1cca399c7adc7a3155d3b3e8cd84509ccf336c07f87a315922b9454683df14622b4c4708ddc9ccb152402686991d9e174c0cb818d1ccd336e3d18f5a85b3037410f89370b2a170c2e282d919b6412c3ec8af91ef53786380876899b739941d987d91dbe336c8af8f771bc20fb46558e0f11de1bfc40587d106ce0dfc7848dea9eef47cc70786ff0f4a1f4456e86e523f939963ec8ee11ab237841f68e0f0dfe1f441bf876f1c0b32ac474890711d623046fc83ed1462131c6cc8a1b0ace15a43d884250bd21b249498d1a9bc3357c57c87a5150d357e0088015002625226accacf15120efc6558b4f1bc2239a5e0cd590a0d0b6606e85c50b86087c49b85950fb2357c68e835305b22a8c51d81a7062a328c60b8dd111324aea16ccd5f0fb2374416c8e05062a328c5e08fbf10fe221c2b38c590f4a242c3d8907913d21b949d88ac29c0b1e9470242d9a50a159c3d886e505b1) (ReplayFast.packedGroup 6 0x30c440583948587166470783f307ea245471388e91b36081483982e720363e940fd8f3b10362bdc07387f68257262470484cb0256266450789d7154e2a8c5578aab0e120b0c2638fe30d921b5436b8985122a331c4064985920e24fc3ae82c110aa167c2ce8af7229e30c242ac96d127e241c5e385e8901b0efc26389151c4e220c45f8b7d184a109c0ec83e709ce159c2b58f530f6e332c40883531652387c02342c39c1204ac5558aa709962abc3848aa313121e0c06e82c3113624fc4b6880d241a294c18982c91ab21d7436482dd1d4e192c1b391d10f89192e74391b3168a11649c3864a901b2a8c5578a7d058625b442a859d043624fc483889b15562a9c38489d7141e26140d2856b06be17ac4be8a3b062a4644406498595462abc2ce859f15562a9c3848f5d13ae283c4cc8c310eba1d5c2ee86d7208a25f41b78a3b062a0e5242acaab154e2abc3848aa30f0603744be87a10f8a28ec554836719920b7419491b30596159c75384590c97364c4b042c39556283c4cc891510d6220c10282c314a60c4c0ef82c920e608ac7ee8b311022368402442c394fa086c34c92af1546283c4cc85e3147504ae4c484cb10aa04ac4d489e715822b6c2cc8c510c96296c16482c3130a241c49f8cb11d9a346c388870f1ad126161df81df1fa50b0e52d82c903be0c4c56d859918a2287c4f389a9130a226c4838ecd19621c443878d690c4e244448c891b18b22f346048871111208ac7028049019a0b0c0828f869c0b296c1898a1f13ce26a4407881110462cc40cf835d25a135a636b874d135e34660cf85e8996325b449f82c90b3224743e2875d1ace0dbc36b9044930b0b240ef8313122a21ac4419073005a08ac06680491c2e2042325cac115b6166462889e71352086c32584c7130a241c49f896d1d9a17a40cf8bc70e221c3c4d782c70dae346a5e3c7c507161d724c2c3bf122a389c45f88e919ba13ac2139063018e011c4078b2903b22df2325cac115b616643c180dd150a1e8456a897d14863b14664412b8f06037423488551312132c3c180dd11a626145e3812b0b321c246288a310c96241c4f48dac825732c420b812a978f2fc45e38c3e8c9724544358c3f0c9627fc18990848c97366c61a81f511d23e94070864b0bc628cc16e832b0615192e18982c91a3104ae4698331137228bc53183130592346444d893f1c0a1a9c32585970b3604ac38688a515ed04ae16483131ab21d7436485dd072e0e541a983670f6e395c0958b448c970c4c1648d19120e077c4698c511ad21c34385864b100a41cc102874d16624ddc2f4464b9222246c62c88710a0e192c1124d6998a20c4c1648d19127e35647ae86d71a4f214c6654d1983be2454713886b110600b4173822b019a349a4c2c98910aa234c265878301ba26146b48907196216643848c51146227a44c88dac9963234c4dc8a2f151a28c45ce85970b3622f445d8c0f177a2dfc1738d1919622e126b4c8bf11d2366c5ce8a8d1f4a30d40708d68973b0fb461249859312215446984cb0f0603741988417173a226c483893f1c0a25f479385990e1231444f48dad177238dc4c24f278436234c4dc8a2f1496033418a81a71e4e165c2cd8f5b0e1a2bdc411880f0096043c41f8f77981e2ef41734f5b8b2e069c18a88d31eba203436b8f5b0ad60d7c8c94f5b8b36165c0d38315019a332c598882310220b04025875d021e1764669883e901b0c543aa87570bb20b044064f2794964734762c5671c6e038416e83291a923a9c18482b3040e00fc733c37719f538de59290a70a15381649f88d32232412470285990f4231444d68dac9c0b24fc88c90491eba24b446989b915c21b2c7334b9d882e086c3c180dd122a23a461f897d173a3e9438480e11b3636163278d6983ea352616e8d48973b28bc2f18a4a90ab26242658e090f06037456b91f51ad2297c0ef885519562e745be485586262b148fa8c51144e26c45728ad71b0a226c483896d0f422b746e387c510aa355c49a847308f2240a42ac1df0626201442a89111232246c1ae8c59179a21c444485071db236843258b311a4e47226e3c36705ba3a1c8d98ea7168a1bac22c93871b2600726c2c313144e26c4713886b110623a476c802d1f4a03340708e17148e204419582dd00920c2c0fa91c89ad338242658989158a47d46288ad7144e26c4572821b1ad2226c483896d0f422b746c291f31512141c1df8f2711ce23ac6078bbd118218945be8cdd084609e48304d859c12132c8fa8ad715ca1c6c4f789b1158a1e0c06e84171b0a1f1438c897d148e069c7518ff906ba35026c2c69906ce0b74194879d1d0e46cc18483070a922d1422c931301fa35ae1058cfa9ad3086c51389b111d232ac54485e30d324abc52349899c12132c3c180dd151e2a5c4ca8a0b13a62a4c54a8a9f153616643848d85082e2624528935d06260b246ac86d70536226c49f896d0eba247438d9045034a451214dc7091ab21b5c36a82c9062624544358d9b0c520a6c61c937f07360f0c45588b11046018c1b8835f1efd356671b880493132a6c38485990d321e8454c898912da21046cd8c3503ea0b74194879d060e0c2c2a4837501c228e47ff831517a7069c021810c93131f141b382dd06523a1c8d98ea706120b2c5a284591b2600f2265ce090f0603743ec85f30d92)) (q (ReplayFast.packedGroup 6 0x3e41ba80bd069605b406f4c27984e2c926b1c5190a363874256856498bf115c7594bc78b062d145f38e9297731464065855c974737dc5694b8f8556091a4b8c97100b52cae16e8f6501ea0cac79085bd066a345a4b8cdcd13121dfc4fc814b12e22fa41a793811c6127e630e861b0efe303401f803d0f260c2a4f6c4c71fc61b5436b89851c4e220c38e4989a14617ca4b8c7ad1d6611646c9494580ce0c2a47ec03d007e0c2a46ec5351eca03d46e685bd01861472325c64b13f120ee1e6863e889f113c2358b8e901f4acc3e2480d8de239023fdcd67149d1d6e6c9895882571914083864080b71e0c06e812b12e2016a325c5590699016e02d812b1b6e1e0c06e8aaf217e0b7430786e51d4e1d6c325929d16891d6e16e860f0dca3a9c73f9017254a4b5202dc05b0f06037409589710f06037456d82dd11f2472a134c567071e0e541a985df0eb61eda02dc12b0f060374134805a87bf019460a82dd11b90af62ca892884d31bfc6db8971057a2b94959860f0dca09a215ec9711b6e1bfc31087010e124464117860f04d309a435f86c124d609741328b4284d31b9430789710d1a057c31f83c907a627b4759929e80b7016c4064099a1c209a202dc78301ba04ac4b8812b01321fec4b6893f0f06037402d82bd098e4d2c3ae82c914c5016e04c87fb12da2624095878301ba016c15e41c98d92241c44d85670bbe1edc1a988fc80b725b449f890711361e0c02d83df101e16645318a4b1e0a359c164897b05ba0d9c364835306960d243db802f12ee2d140e4830e901f24fc8248907113631444078315034e38dc66485e91ff200d45dc80e50ace12fc618875720060e5a407c96d127e28cc5258d670f421f1442a82dd0d9229141b384bb1d0e46cc5a283d325450f7e4c889cf149e2a3451b83131ace0b242cc891d0e36069c3ae8c511ac6411202dd0490c4203fc7028bc70626359c16485990f42247438d8ecd0eba314425f88d30106208c49986db00b6205c62f81da857b36dc57291f50f421f146e38adc813304ac04c8417057a153417ac3291d510af63c180dd065a0af41f68ec5124a229c28680e11745038e26380e2857b4d2c07f84170f06037416e88f91b6e0f7a04cc9890256086c3fd896d127e241c3c180dd013203fc4b882f511b22dfc62c8bc720f20af217ac78301ba04ac4c487fb120e24fc4b6809912e20cb45e385990f8a0d9c17a88eb16ba193c0fa83c585ba0c1a17ac78301ba25c45e385990e36247407f862120f20bd44928b99128a3e9428383f507e62074413883b115e03a40638fb509d615a41e242f5a0f203fc10d8bc7057b16647d2891d0a0e3b9438d83f5010620743278863107607fc00180e881c730c43ae4099843625c404c80cd062a069c17a88d911c62dfc62c88471112361483c82bd164a043c071804b101e2ca432788ef836e368217ac099034e0c54066821b0c420bd447588ef16ba211c6c28d688133292c3d0809914890bd65f8821b0c422cac0668315034e32fc66e85670ad236dc17a89251812043c04d804b102a204471c8f530bb209d48fa42f585ba0ca46e6864f03ea352418382f506ea399a6b4ccbf19ba043c2b48814978f0ecc5464b2b94963e9416e83291b9a038418486110c260dd41bb894319f6052c2c180df01791fee3fd880d8f0611a406e47fb9b3626246b58d6902562f1c5c286211bb2203447490791c4e2fc480d8d9b1b0a22fc4358e050ff6251418982c91e7615a470481db165613aa0edc80f199601240ed822a9c13366c44186211b0a0f14458881700c525161d987148ff7366c7028f3b05920c4c47490791c4e2fc4435862109ce3ed46c28e09128a2ca43fd8059033e203c41d804901d208a42fe89fc9bb323a483c8e2717e2366c42080cd062a069c65f8b2519ba043c2b480e31b0a37646558c870b32298a6ecc8151e763b8a406ce2711d241e45f88a4b13f628cc2cc880c978f366c5c2878301ba04ac4c48d691bb2366c47483b3178e2a326ecc21b1b36210471386211bb2033418a81a7197e337408785691b0a2e1440ac04b102a0f126eccd9b11d2292c5e3cbc71f49251659488ab1dc648442628dd912893b161f686551c2f07d46214e098c423b8c79d8e058766293a6c2c3f30c9935ae3c180dd08d235a4474812b1b0a262447490791c4e2fc46b48d6b1b36210409586211b6e291c90593cf23ea297c65f80e3195638e479d85691dc535ae6b4812b1ad623a46c2cdb723ea32ac1d98a889ad704ac3c180dd1b6e366c4208bc7279d35a6095878312e20372663c5c519630df43e9498982561e0c06e897113122a7a5e3c0e11b09262616e88f923b125c63ec85499a3a132e7f78eb282573824265878301ba26240958ad3159626944f18a1b154a2afc8ef92c5159e31442a48a590592203449f896d10aa1d5c3d0891d0e361f143648acd208a0d9c13782dd23662d147538459270e364c486480d85923144713888311d2366c2838f3b101a25bc4b88df912161d5c7668817103e24cc3d086da901b0fd448e871b140a2bdc7da88171ea515262a4896d0f421f14566836705ba0ca474391b305963a9c1848307168a116448693131ad515265528c511436278c4d28acb11d24b0c7d285070d3203841fa82dd06521e74184854906ce29043e28315034e33243fc89730ad2) (ReplayFast.packedGroup 6 0x38242c092b109ba375c4ac80411c0d382603586150c32185c5aa855d24e22564020847d1c0d084e3818a98838f19ac10981c7267e38ba702cb550aba49c4020803b08fa1112325c5811d662d142c18b0704ba192a6fbcde100d52dce3c092dd16e61bb43db4de186523a924acc6190c2e028c4ac801d12ba257c486935f129137663368a210cd1371e00d815724e136fe25884ad0cd135ae33584b50cd9358e5e38d630abe050c5f3863f23d649c26b1c6e51cfe18fc1e98eb29a9301ac0c3c60d1b9901ae02d81870b5e01ac1bc82609a7f0df41bd83de96230ca459f418780b6061c2d581af00d5061e3c18b11030d32f622b84909623016c5888c9d0a861f9c2bb87b506c63acc26890d6993b1f9c5f64c618c22184c0464c5d988e0232626c6110c26023a1fdc3fb0792023a623c2e5188d301e79283c901192c463c18b11030d2f5e9d68ad285ab3bcc6f5921b1abe003410f427d85aa09f4143834896c30a340f8425596aa097c12a91e501192c465888be100b52c463c1818700b615dc58846e78c1e097437386c496232f5c5888b6100b61f9c3da87b117da3acc2418c0698473c2c60dd0971595301e2ca898705ba016c2d885ad0ac60ce46ba91ef0f4248d25ebc05b0fce26225b0c05b0fce132e26587b49687181c31f848300ed2c460d7805a8c0f190c146863e8c0302440498e6489130cb475441af8fce15dc69985f306c63acc2448b750c0e18049a08547035d016e02d80c30b7e01ac2df87d9149f0de43e94a0d935a27ac5118b3293f326944f18a1b166500f6020803d0a41251607a832b128a3c824b8c38326550d16168820b048d030e06189712455030e02d897100d617042de80c30fca1b7c66b87b3168a155414083450d8a0e0c0328c1525c927b68f4834e8ee71df43b982ab05a925c66e880c291bb0b8c80348878892111c24284dc8ff729b45498a3f06aa328a39fc699135518ee55f8ac515023344561455994ca3d14526451396c2483a270c531087d073e0328ffe8187073c915805b039e030c298843f24be1fec02d80c30a6210fc0e7806b0b7a144c2e08dc70ab2498c6df9319110e138431d87910e7e1b2408387b12152160c5a2855501be4b7c5eb8c0c89c3073c02d80c30a6210fc03585bd0a2617046e385591b7e498c27088879836299a270c05b018614c43cb81cf00d617046e3843f0ab216f42898dbf0ff60c44931804f0b2a18ec384873f00a61b2451a81a709c2006451483e30c9a24946cd890b10aa07242f244e193f213843c047fb80b6030c298843f039e01ac2de85130b82371c2ac926316c21e6c4fc878105be303423092c70d921fec53c8c9d14c51fee6df929b0e7e18ec560473f8e12014c6ac8a4c8ab314c407a832b0a3a15645b083fd042200fa289c60f0dca1e0480b84e1a58e0b7c2308c0c887f0ca472140c3839e01ac2ca805b09c2030c34f8c610a262a7c21f8ac88a27498c6df805314da29945268d9d1469030e02d81cf00d617042de83290186144c9ca855986160c343bf82df05c20e0c15782b71c1a0232061c05b039e138403585bd0b2a371c06192630ab229e454f8ac915ca292c5468355034e131c65185e91216221a2accdbf2536156486a463ba62e290c7ca8a708ab31e8c4c689cb140629c45328a350e120c5406689ec818703d44df851d055e0adc06580c30d8d138603585bd0c1e1b946ee8781258e457c16f85550c8a2d0c1458e7e875b0ca472242fd8aca31742af42cf865239620e7c9711ac6016c08082fd0a620eb495985350e7e073c2ac8dd900b64acc94484e1059e038465e855d0ace2c422accf0715350b3e95982cf158a295c5408ac3077e2832167c2cf0ab22a245238a5f034e0c7c022810d234e20fa2accde122aa293a167cadd150e291452e8f17077e0b3c7a245158d9637843fd44e1957e2b3c52c8a41150601140d3831f098e3d14436893f07c6210431d852089732b0c42b8f170bd10eb66b58a9e839f37341948b3f075a073c2de85c10a2601946a443ad8a62145406183ab1a92081c04741cf86522cfc6e682dd0a6a14c4028852101f6305425c8455075a3acc0478207039e3ffc1a7878f0ab234fa25cc55d0972160427043c59352287c560899714850bf646e8d6312e21cfc02d82dd1b9a308c17e8dc706ea301c28b83c515b62b4c5728a6315c244648aa43c580b6371c2de804f1b9a37641e2863d0f2217cc24e8443091a4432603cc0703960c3a31ec447074e28a21e2c37505ba0f140fa82ad06920d4c3d092b315aa215c3278c4d0c7937662ca91ef0f422b0c56e8a87148a367452e42fd9b9a0b7428c83ab181a072c0e782fd08020cd49478349050e0b6a17ec51b05ba1a7c5dc87970f3a1eb417e83489847016c46e8d6312e20ca43ce8699167e371c8ed8c231ad5371e2de85c124a92cfe16e8375167d308e5dc8567165747bc588c7a115862a1c42b8a451e2e0efc0668c2291bb016c5958f6501ea237419585c1162136de3db84911d6535ae56d8ad315922b945468de115c1358e6b18dcd0c2618443bf897100b614d429893511ad616042c18b4519223acc5f38d1d1d761e3c13f86469ad7052c5aa8d930b7a144c23280bd00e6037a6b4c583168a32445f381eb0c8d358e6e686130c221dfc4b8805b181a052c6b185bd0b82004417a814b1656))) (q (q (ReplayFast.packedGroup 6 0x2e8c6064e659d0a04d65a587310c2a237471f82e5026a27947bf8e649c0b170c2e28d489b8708343374cc7834a0e424acc7d703220bf42b283a91a091f7e30b840e8f2b0694822457b8c2e1442277ce8516ce13bc30a87311696405c6e689e508c23afc3ec8af889df3a145b384ef06560ca42bd860d0cea405c3ca8ec48af713bc74289591dda331c3ef85c30b8a492470280730af6370c99d92bd0f26413a702c3db1b124d847bf47df9dda3dec95f86170fbe44d43c087d305ee1e443364cc79dda3a145b38dcd0c2e362495f857b0b8617146c9808d07bd2566194832b1d0a2d9c9458cc7208e1e4c702904f1df216542e28f7f00223bcc3b78deb1abe486c4ac90509df33a148278e0523da1f4c03a80712735331e74290470f263814663904f07bd13be7428b671fa60144277860d0cea405c7628799079e3eb479244ef9d0a3f4c7ee913d16ce3fbc77684f520aa13bc8dd855d203e2c0c017906124921e646ec87cb1df13fbe7428fd31fba40047f750618b8a170c2ca86830cf61e3c8278f7f1de61dbc6f58d5f24360044828cd9d0039413e1bf8ec6a00340043ec879896cf0b7c5b34e939d26313a80cd28d0eaa1d5c14e8dcf209e295a803c20f1ffd40063c788809fdf3a143ce84fd22660b8480b80b30cb60c2a7eec3791b9a0b7430c83091fa200bc04c4fd38fb23bc2749c98f1d264e3a7dfcf1d0e76197c88b93989d0b1f647424fb3a1ce221a7d7cabf053a29044bd8a589f5b3e2c8f681eb04920a243234f8b8b8617143e5932b04160c3418382e11ce13dfe2e185c500293dee1d192be826b170c39b845f0742159430d813482d7004400a803a82cf06c40b3816a9cbb3974714939c971f15946918c4e839f073c5108b8e84af095c16682b8999b33342f44e859d0a2be44408cc706f23d0c1ef4c6987da131c6344f659dda1b0c77680ad0d8d3d6e2a091269d0b3a142e191bc9d0b3a1473d87430f9e17141ef88809e4f44ac5384f15815a041a742d1131de23a12005c00b208d3a1615b82b11d0a31da3cac3cf1e4a1e548994ec398de0d3263bc57d0f6a002c63b4e85988e2202635c53d18d53a0698284fe9c0b170c61549598cf625626e8c7351f1535262078dd89a7f083c1948a251be134866df83a91bb1323e39a86c698cf010401f808d1d8a19bc30a87448fbf15942ae816520a1098606f82610fb2331a130c0df00d6098433d87df247e319c4acc7271c5d098606f806b06f225641308c470fb23a024acc3790c3237bc10a8fc918863b0c335426181be0de416e806b12b209842e183df1fa21e44763495981be01ac4ac85c307be1cf40468c5d842e185c3354c458036004c207873d05f5071e30c82e30026488439e81c697af08347924b2b8e7a02341ff8d0484c301ac340867501be098432b8b1a84c309845eb806b01be28dc59580150ede01a410f921b1abe007437f87310ed22542595c0df165601aa5ebc06b01be28dc0088b2b8e762c6a51bc37b1a41256613080df00d6236430b86150c1a028c00e895d008200fc01d895f011a023c90d866f0dfe1da44a48e05191e111424384dc91b33b142048ee51a420052204c73b081219a2130c0df04c201ac2d787e10c7b30ac69f40df80d62cac6e686170c32185406f81490332381a06fcdd101bd17ce10b866e8953183420285310c7a14743ce8119009d037e0358dcd0c1a2cac06f86810cb612a44ac85f30b7a311464c45f380d6373430680df0d0212a44ac8b2b0b9e33ec6e6877f00d61854340860d12b2186459585cf0ace1a0c32d8b4504de0d8475d8e850be61e4418580ed1c3a35248ed91ef11b2033451f8a3726be2912254c06b1b9a1dfc59585ad0952052c00889ed0fce15dc759866196ea364a254c6190c2e4d3c05140df80d6373430c86170efe2cac78a84a90cc212cc0208e2f0ba6052c28b89ed017a05b44a280de89533c540358dcd0c1a185430c86170efe2cac62e80950b7a12a425b808f029633ec04c8567191e2d141378bd69e2b01ac6e686150c32185c59585ab0b5a0ed42078c5d98ba019c766866e98bb3174717866f011a3c1e1568c4698bb4d941588c5c9c131f9c3cb4e078122022c172809887c3122c1f04dd7896612dc3344d5d8a0e2aaa04cc09906a12cae0d78b2a9a932a6c5678a4714be0034544421384262a6a16cc2d9153d2cae6e88b2a9747052c6eb8b5487df0fbc5944b2b9c12373403586190c2e023c0a58565095a12c423e860d16aa323c24085670c2a1dfc04a8d49168a3acc1378ebb1d0a17cc6c38bd70d02196c3c8830b01da2e8c59591da97af19bc182820f017a381c8ed80bf17ae23668ed84e911be2d4c19d88d91ef22df41df81df0c4a3c543658a5e91b32ef448288d9176e1e844d689eb1aba2b726ebd2791bad3b966ec8067169a19aa704c06b1dca1a046e6860d0c2a38244ac85811bad3b960358dcd0c1a185430c86171c12160464784dd1bae00ec020844512b13b3615b87449a9337446a44ec5807e01043364afb88122bea749c4b1095a34da704cb5500d6185c30c86150c1a38244ac86831c09399e00a8013007935260358d491b9a1dfc30b8619011e052c5aa90e1168938c604a8093131e157270eca9f151a298c525800d15a538363368669056a1d126fbd0c704cd35266a4806b1bee373430b86190c2a) (ReplayFast.packedGroup 6 0x36c0938091012a24a45108c4292b31e144a988c10e2a25544858df9129a303c4d489e7150a2b545608ad71596131c3658da9201a07dc3af85e924121c144a4c19f186104569c28114927313fc27b92d90aa2036406a8b430c22184c315cc7d11e10e861698249051a1dda12fc2e30026097c9108348822b15f41d08115040216fc2d78135235e154431583b112722a2c5568adf158e2b8c90a8ad8927308042df85af022a0e848d785510c560ec409a865da7721e9456a8aa9150e2b0c78b8ba88c632c4c329462b89fe4b6406c80d50c5e2f9c30886130f6e30449c743a1822a16bc26f85bf026a08048db87cb23d60e841d88f57079e364c4a8801d12ba25844a4921512710e8627f84f70aa2036406a8be70c6236dc50c808d0ab6026208ac57d022a171409a83a10c5646ea32bcde7213d18ae691860793264edc75b43a1822a16bc2df81350402070e1a38c7d277104562be8201026a0e840e1877f0c0e04541d3861f04be0d240e58d8900ea46ec2df85c50b8636043e3928f1aea0b6a08ac13503861dfc10083a10b5e16fc27f84f70aa2045409383088c0f17142e18f7f0026187a1a3cadf15c62b4436584088387080409a83a1068e1f1c0e184d39b021ed20e1c201026a070c1d0c5c50b8616fc8b4837b2442244c044904b00224d0c6af4347838646ec0a18f571b260ec410081350b7e16bc3c08a191d5e0d1c7bf83cb0d921bf414482b903ea0e84204ca8b155a2b7c5638ae3142a2b621d0c785129a254c6078b5d0c4a2b2c5678b2f1599070e09a85bf0b86104c2d782010f02353482381010aa2286406c8f7f075e156c22b8b6900ed04d609a81c3074216fc204857d1cc21854582855f245206447428ee48813070c09a85bf1cc231741d0c7310c2a16fc51b83a1167240f20e1c409026a16fc31584d30afa18343c0855d0abe468c0e180bb23f2441c98a44d38c1a1e042df91eb05ca00f41e784d30c0d18ae20481350c5615f4726860d0f0216fc2ae855f1a4248a40c880bb207a3a14732462b8c56134e2be84d28af716fc04a840d1b0e3a4a0a3c14705f910262be84090cae04d42df855d0abe3bb48fc818f17b6146c205852918c601d48f644098cae04d42bd85bf12b2197420492bf083919762df8959207a15f46904657826a16fc762462b8b7e28dc59c8e2f0afa3be22bdc57d026a16fc2ae855f1dda134c2bd865d262a39222bdc5bf19c1134e2df855f0aba28dc5aa8149131e195a09ac57b0afa134c09a862b1cc248c43988615160a48a42078e850cd118ae2698b4b0e62185409a85c30b8a277431589f5081e099c74280b709fd15ee26981350af6398462ed231257e39842be92288af7134c39886150b8617145fb857b0ece317470247678e62185462f8461081e08cc03382ad08da1d9c3604c5f8c2a323c75682af08d915ee2e185c509a6185439889dd17ee04d4100857b1f3637622bdc40f074615ec82344d39e2a183462f84d3026a15f42ae8e811b7e209278ac4d319ea15f478a49598126256278acc5f09a604d478a4fad8c2e18640454f158aba3bb42af82011c22353420e926d017e024c4ac807508ca1bfc30b83a90f022bfc78a86c90f6e0d4c7bd8adf15c61b2c5684f7b862e2e2278ad1e71e2a31e456f8ad122aa298278ac94d12a6303c6fc901898bf15f462f8e850c1a1e0426981350402157c05d922923f213fc27b87d7027e197c78a853b01b53c562a88127222d070e00d81c318c6120c3224e858c6e041a740c55f23f204fc3174d218aba0254048882523f1317e9c2857d09a6317c67ac7dd2379338691487d698bf0804269855d1dda157c09a90471a9a48a42a8812702c249b43eb80751f7d17ce20785f289a74e142be84d28fbf1cf4106866b0fbe19ba315c5c30b8a3114306862b079e3812269cc5f0b86171462284d30c2e103c67a85af0b8a170c3b78d5f1c5e004400e8951098e338267ac73d0be5134e62f85c50b8604d47028dd91a420e8c2694c5f8afa08042d785c30b8a311409a8c5f12263dfc3b78d5f002200744a884c719c22fdc3bf8f1509fe4b648e791b908ca0d4c24187b699c3080448985c30b8a1bfc3e381f7236e486a0fbc6cb03ed317e2e185c5188a16bc09a820118be185c3068f15243e33d40464c5f8e7a04d48d78ff70af714441d183a909a504d609a857a97ef170c2e2806895f7185c57d80148af715f4741857b1d89195e50c87810c32195c9c787d70906475250cc2e309e515ee0c3857a8c632f9c3db8c5f1b6d15ee2e1857b04021a94318924f020e3c545fb92d71efd18c62e285c307be08042e285c3188a16bc2be8631011a052c7408ce109ed18c630b8dcc8af715ec7428a190c613a1630683cf23d63a143c04631946e4afc77684090c6128662bd85c30b8a3d5c0e392491bb2185c056857d1b26023450c8e2e8af715ec7624ef98aba2d5473244098c2e1022762ca3712520de416e873b27060f7a303c60d23d6181c3c08be523ca3a161728ec49ccb36fc30c8b3a8c5717142e1860d0c0e190c7028dd903da3dfc5bb820d232d15ee2e285c307be1cf410b866b0cde15ec823430195a22a0c6d48abe84030c041008e8489df29bc62b862a86033a1427785bf16f6433c206840b1cca3afc5a583011cc13afe9928b229ccb3a142df90cf0816103429391dd1cca)) (q (ReplayFast.packedGroup 6 0x165405583d107621a9c20b84e30436223c6ba8f8b041603842b1831104ae1af435a807705721edc0a882bb06a605340b08267157e33dc52042678f0a254c5ae936312aa302492e890b13d2255c405894d111a305c6078cb70c5209e40ec82670c9e07fc42f8b310fe61b546c28aaa84cf09e492e82ed04ce012c67b8ac4809709e436a870b1996206c4398823102609c4025810d1fb605dc1994267948e034436a8eea82c329b467b8a34829b2b0467b8a42816f045430a8b4b016e4154215843b0cd100fe08a8433078e02ec4b081610afa157c219811507a20f1c05d8201029a01c40a1857f1cba149407e803e829b01dc20e814c82c308042df8115017610cc1e3816104ce39c401fd00911e2257401f895b128613cc187835506ce266a133c57d022a02ec1e382670b8a170c2df853f0afe2c1c3d881070f8e3ecc970803a84cf17142e186150e62099c5fb89e5085a181a4b0d009011510ce2be84331375223e1bf9136886717142e185bf01760454100857d208e353429f816125b21184219888f0c1e18bc0b68e7e911f258423e89012012223c3c086b90d6a1edc3d8816d18de0d943e592f30021223e05b84f288672d2c30a8731016e13cc03482670866181a0b0c161131106fe2d78cf4817708040df9213022a27641ea81bf017615f42af855d104a49b40498071029a348c4ec80bb0afa15748d18115037e13d482a843b08560f541d882010cde4ae41b3820f062e1e24922895710161e9456e888f14b927662be89d893eb12b41d482fc93b302ec4ddc115131f41c46fa486d86f63b4212ac255231d10d63808297049e1ab21f2c37d029243820dfc57d0176157c0a1855d16aa04544dd91a3125102ee10080bb15be10d40df898e817715f405d41bf86f24dca05dc0bb022a0f5427f8fbb0a7e3fcc2b185bf0b8a170c10091b70f961f1c4c781bf13b21194308878107ca27d450c8f7f10da1c046714a1998fa29ca4facc7d14e9276637c922e90db0f5427f8fbb0a7e3fcc2b1877f016e18bc4368e7100e2119400d826b061a0ae41978993847a08dc32141bf8cee322468181bf1325263e05d91b70f9604541ea84ff1f7614fc7f985c50b8647ac4c78f7f0022286404c498f822a02ec8db87cb07aa263c15684ff13b20b94059830e93b302ec08a8fbb0a7e0f5427f8ff318de2d6a4c7cc47131d264e33b860d1a062f5c75e449b89360e724c7c4f709fe14fc7f98ec2817715f405d4607882632521adc4130c0d02ee2e285c306b602ec7bf801112cf004c9df496187523ae2237c47508de178248bc685041a2cac30c866a8c0f0ffc1d740bb86b604543038e75122e46ec05d85bf005e08041bf8309248e0cba48bc0190b8613fc96c8465090648ba303c35b0b8a245c30391ba9273264c9db4917822a13fc4dd816d276d240634e804f088921b60398aea86b717142e1835b07bd20ce3c084138c2e1864046435b88260dec08a87b71d660d841b183d122ae0d6c6a6801705ca311c91b913e8cbb1a1412044139bce0dec2e285c3022a0d6c20984651d66364c12f808c88270f4424189170ac50d6e00c83c722ae245c5b4413582ae157c208818f1759045632e813506b6009c08a857d08264024716465d822a0d6c315d23d083b15f4376934c882715f420e8157257e0f5c6e9815e86b74e141ad43e598fa29c21adc2010b7e16bc09a85c30826165408a835b1516244c5638ad9155a2b8c71f873907da131c480841f076215f46a69047138a4b642a8845901aa03640468b0725d10d6e08a857d06b646dc3d887b5160e058c0b685631dda35321adc11502c215f42d785c50b8616fc2ca813504020d6c22c83e50aa2411c82a89d90c1e39fc742840982da27721f2c115040204d42ca85bf0b8617142d787c702c20d6c22c846107ca3bb430786e50f024b8417084f287cb15f46a680d501b22c1c03b8f6f0c550d6e2be933b0aa2138c2be92d91a9a0ec407f83e506b62a244e78a0714fa2a045328d5f0f0a0c5c1aa8293129625547ce8b8918b2242c7db8fcb01a220c4411870b07ea2c2a1adc4e30afa4b646a683b101fe0f943c2894d12a6255c60b88c110161c545c589d71546412c5558a690526131c6d48317083e109c1ad8f6d07d6200441388f7102615c4023847923610f964f38a1f150a2a9c5608ad714e20c5c04484c706aa31e41498da91f3a2e244a9894b02b6230462c841f1f960fa441941618f8e1f2c2be85c51c7e33ec46e8f7f09e61e048d98e350dd61b0c1f28562822b045467a8161022a04d4100857d237a1f6c2af855d019610245dc85210a52063c05c865d083a3bb4802925a8cbb15f42ae855f1252468c7f98d4c88132a2c56c8ae315be1c0456384c7145627cc556840907da3aac36786cd10da24946cd8b99121624fc20f90351e8a0ec4160918b1a9a17a48b98ff30b3603fc4b341618afa05820f4caa9170a2a1a0e1c61303d219020b0d38502c204d408a855d0196157c0e185210172063c60a8b3b131e12c493d892916ca3bb420e41c3840204542ae813512c2009c0e18939076219724eecbe700ee1edc145864083873bb40e14961822a05842af855d026a2d540a18149131e28644b08379131e0d2475984550112412c6af80132685258619f8b0f0f6d058604a81150aba2094048855f1a9a411c8fc8161016a) (ReplayFast.packedGroup 6 0x142c1f180e125ca19c20e3c5c50b8619dc0e38b2b05ca36320f7c03f0e7a040420b85bf052616543c2894d129625546078bbd182e316448589e903de2a6c4f789b1158a2b745678d5d1db2406c18b8a0907c64dbc01682cd14bd07be01f85950b7e1e144aa890b13d2252c62c894d182e1cf40808301069a07a40f78aa9159a141c1f1829d14ba0b363428dc2853b0c5c016c1df005a139466141ef807e16542df834d0ad61e144a58c59129a303c1bd873d0b8a170c0f781c7165602ac62382ad0cde0f8c14e850723ad0a76283841883df00fc2ca85bf069a15ac2b4873d082e1a140f783170f0a252c62c895317d625345de8c0f23ae33f461b850b0a0e278c52c829d09d603841f18cdd03b602fc06382cd02960b9405e42cd85f6104c3578671073207d459481d5044907be342837b0e7a0ec40f782cc83d3252c62c894d181e2a8c0f48685041a141c1f1866e869b1e144a58c59129a303c39e8417132a274c5478a99152a0c5c7b18dcf241208740ec8e3914a20f0c48b8c9f11550c0601f85950b7e1e144aa890b13d2252c62c894d177a0dec39e81010b8a170c9568301038e2cac0558c47055a19bc1f1834d06b6179421a8507155110d6274850702a610664eb8aa50d6608721adc9df15862afc3e4821c869b252c62c8507151d0c06080873d06f600fc95683b103de1a14166c8330f02005c00c865b22dd07be3bf82e505c602341ff835b0ce2156c22b82ad1d660d320f4cac3157e373c52b4101807e16fc2ca810103d203743c2894b18b24eaa0f4c03f0b7e16540f4856703de2d14166860d0e7a32b2166c60d0df61cf474286790c8a0a2c4bb82851a3a1f2c95441ef83de1e14956894d129625546078c59121613bc4f485e11e2e08f420c83010599106654484191ab90c063658300859b1e144a68c0f059a0f765448cbb159d0b363c28953118225345de83011dd21f2469d423da4722a6a0f7ca8b15be2b8c5638ad1153a367c0f78cd083d3170c2df85c50e7a04040f4823d0f960acc12f86790c1a34748d087812112103c1d4856284bf1ed432b87b083d31cf42e185bf0b8a31143ef81e90c1a19a49248f2483d316fc2e1873d020207a43c086170be507a62e185bf0b8a1cf410b81e8847b170c2df85c5188a1cf4080823d1d0a19e4306862f00e209ac16d92a8847b170c2df85c5188a1cf408086a5041a07a411e820d0f02104c30b87b7182211942b1814106ca0b349b5423d8d4a083439e823d05720a0c135423d8d4a08f47e841e98efe19c420783a90032158c49c8b4882030a4c2df8595007e0dec08086ff0f8e1cf41d383310f6a132c1a98eb3068e1e149448467129a254c4aa8c0f182e24ac4608b5d121613bc38a81e90c9e4e9c32683170c76466c61f8a091ed6332c43988c7049e4cd4083c6ad09361892080c37b007e16fc2e18595074e041c21d825f0032052c1728c471b26119498289ed08ce120c1a981010c42191c303897684bf0dec1d3825f1b990e9e5a2855716d1097e2df843b0b860dec3e884df007e17142ca877f18c20d1c3c2894d12a6252c4aa8c0f125623045ae8c59121613bc38a92052586256431d8f6b04be3acc3d583a71b6e32f42ad8b2d01190e9e1d383dc84bf30fc50486d11996231c43983310f6e097c364808d0c4a189c65d839903b229f4544844f086910ee083837b0b8616fc21d8019188e103c156866e8877041c2098cac820f17142e185bf020e31141718b650d35041e1bd84df007e16fc2e185950876041c75a8467092232f42ad840f011a471c17282ad13da0d4c3c084b90d361a8c31086078436181c5458adf15c62b1c3d38a9c8c0f1e144a689531296255460b8df911822d7462c890b0e2a481418b86070c763dac44780e10a162a9c4cc89d714fa2aac9e48b2f1b7a131c8cd83e704ea114231dca8f153629ec7558a968c0f2b045408cab154512e630691a1097228ac5458adf15c62b1c5688a9d098e334436583bf1232303c5cc890b127a109c2f492930ebd12e61728785129a252c4aa8c0f18b2302448584ef167e0c3c19380e109724f3c2bf850b14fa3344552457f947248e466f44ef8c762a4a21dc37b0fa21eac21d814b1d2110ee1bd87d10f56268c5f3869b08263732152c76d054a1b020a3c019028d10ce02689b6828f051c9cc442d93ea1592133c72f26e1095e1068201809a090a0dfc21718f500fe9c2803e82c30dfc10882df061d02ee12089650571012e84289fe807f06fc025803f002e02ec2be8e2d171a045639c9370809708042df80bb086600fc2e185c5002204541ea857d1cea38fc2ca83b105c2405c0258ac714ee2b445568a49062a0d540d3816114c235f45dd89cc82c30dfc39c888f1aea082c07085630d7a0ae415d814d872e02de44d88e90a15012e01f90170b861714008837f05c208042df80bb08661ce405b811507aa15f473a8e3f0526165400b83c707621a9c20b8785129a254c4ab8c0f182e2d74405814d062e0cbc8b7830903ea038401785630d6a1edc1a98f2726c6193c0b082570c52012c0ef8ce51465095e7d78ace80971e144aa8c09062e497448589e9129a22346078cb70c52077c519804b14bd058653a84ef0e9e05820a6c11508660f5405d803f0b8617140088739016e16fc2be8e750f0a255c405901715f20dfc1708e3f0526)))) (q (q (q (ReplayFast.packedGroup 6 0x74c7e58a0503b2075454a8a510d22057a106c94b18b22a3c2ca8506837f16fc05d87390b8a170c30a820d037e085c3b3866a881f1ce43ed8bb0841b11342df8aad15c602ec71f8a770e72170c2ca8af9042e3ec4414844f07c62b441068a6117822732106c0bb042e1ce47d883e30c2a19ac71f8a77007e2a742df8aad158e170c2ca820d0d0a22f445d88c10a962a2c2078355182e316448484c708c2328c28485e925b22924070819b025d083630a8dd1041a465c3428ad1184a2a2a226c785090602ec30a85bf0e7216544a58c59089a12e46ae444d86fe254c46080bb0c2a16fc39c8e3f0b8611b441484cb154629a410b8fb10cd6113c1f18aa5184a29f4342844c899702ec4a58c590c2a1ce42ca850709730f8c7fb449b949a315c8924483807e2a6c05d878509360f8c1bf84828937185439c8ff6890702ec30a8739195a16544a58c59007e16fc547850f01c202ec236882912aa242c54987391c7e170c10b8fb1089e106434289bf0afd113e3728d03204e103a05dd3b5017511365568ef514a510ee53b8b1714d110d65328c571a95106654e8a67152a3bd45284413a1b6346a05dc03f017601ac3ec904e87d31e144aa890b13d2252c62c895316ba37e44a68c0f09de4b0c4ac9205187e18ec2838f6b0da247cc3658701165e359c3ab887b075f0b1c58f42db898e0fa468d89490bd1040653291b1149902ee01f85bf0176040456f8ac701ba0dec1988ae315b21c0401f8a9d0b2a16fc5568c510526383c1ac8257074e38dc52482dd05b61e040768c60874f038416d435991ce247c14e425795c62b443658ad90e0228ac4da8c0f125636d450486d10006018c40f88cd10f2093c08341018b7e02ec0808417007e16541a6825715562b7463c894b18b21e942858a7501c20dec16dc2dd074d0ae67a98b3104d7459c2f042578b7e0d641358257155109ae1ac80bb007e16fc1e192ff0b2a040420b834d0f0a25344a9894b12aa2ef46fc8b5d18b2242c5f8850720f227a42ca8c590a160a4c1358ad514e60c5c1aa83f527623e745c480c70fdd09ae2ca8c590a1603841f1803f07de1c0459787a503ea0dfc186830f02c21dfc17088f107920ebc2aa862f00e209ac16d82b90f8e34743d883530d9248944df826c85b7264c16d43ef8f4a29c21e1d3d714cd0d6601f85950b7e1e144aa890b13d2255c405894b18b225345de80bb06b22a645618aa915aa406c283850b062e0fd42df8aa913d626b401f8a9906620a4c3dd835a874f1e046308f07061d0d6e60b88531056020c8a581810ad237221acc03f0b2a16fc3c28955121627a4604895316ba37e44a68c17177a2ffc080841701760d34310829306b20fbc553899913ae2a8c9e48b2f1b7a0c5c7b591eb07862c9451d835b082612fc2f083a70bd10d6e3c2894d177a0e641ad80ed0119104e1fb88b5117222b44009211033e139c2f48f5303922fca1adc39907360d6a1f7c03f0b7e02ec2ca8101082e0d343c2894b18b2165428583c381c20c5c16e878118c2052c4f680bd06a642ca1d3c75d04ea0e342b48ece86b70234275814b05ca2bd21acc03f0b2a1e144a58c5912a62d741bd85bf151e0a7454b434d852600b40f481ef8f0a255448589e9129631644a98b5d129a305c5de8c0f03de2a644d689eb15862aa45668ad514e60c0666a901b062e0d542ff8b8883df1e144aa890b13d2254c5ae8df9129a303c0e381ef0f4a29ba0f7c78512a62d744a68c17177a303c4a586cb043a33f46e78a090c5a07bc4eb8a690c660c5c79841ef83b2316483c87c925fe1e947a98a7110be07fc597402d8f0a255448589e9129631644a98b5d129a305c5de8c0f05260dec0f78a9b13de26c45628aab15ba2b3c56b8d5d20363b642858b93062e28249b78d4101c200b452389bf14bd07be198878512aa242c4f4894d177a303c3dd81ef153226b45618acd05f7406c166c2051db2349a0f7c78512aa242c4f4894b18b2254c5ae8df9129a303c0e381ef154a2b2c14ec50b165e03840fa880883df1e144aa890b12a62d744a68c0f0d9633f450486d10c5a0ee40f78aa715464f246de81f71ed612fc66588b307ed07be10e81d90f0a253460786cb0c5a1b445048cfd0662252c62c892b177a41e4283850b0c6611a480d86b31996039c43988c71f0e093c3828106838f2a4c5478a95152e0c5c3658805043a3d8c38081d9100502ee05d921301761cf4080803f0b7e071c10b8d02838f071c0f4cadd0f4a29d20e3c5950f0a255448589e90e7a071c0f4878512ae202c4a58c59129a305c5de829303de26b44f58aa9159a29cc66a901b0a0e0c5c1aa81d903c23b646658b311eda2e2457b80c707dd07be3c2894b18b20a4c0f78685041a19bc1f1850704af1e9453441ef92ae202c4a98df9129a305c18b81ef134a278c5378a5918a23db41ac9277208a1c1478c41ef843a1e9462b41c78f0a255c4058955121625346078293132a274c5498a99152a299c1a68a09062e3db42f287950bc102ee39e81010b7e16541bd83a7038e07bc56f8ae3158e2ab4568829d15c62b44365803f153a28ac4da837b0e7a105c5308685122e08340a582e5188e364c4f6824b12c6259422683530176095c1888a490bc6069c44d8907125a17a41cb87510d590a766e781df06260b24488891b18b221c411281f50a0e) (ReplayFast.packedGroup 6 0x252c62c9079129a2ef45f8895316ba37e43108031004e0a4c501930714e6105c3808b2f1b7a2e4c6c281f507c60fcc28580e106fe4dc4048803f02c20c3c3bf82e1189e301c23e91a3137e153c22041db8a0600fc06e8031004e29b43c2894d182e4bfc795815e829b00c408a802d03d20d5c01f8503017600b406e878512a6230405b814d15862b345ce85030f0a254c5ae894b18b22e4c83c894d177a2fc4607829307e20d320a6c0bb007e140c1ab802d01ba02dc97f85030f0a254c6fc870120922d74755894b18b22e4c83c894d177a2fc4149834d0b362bdc3d28f7714dd02de1f78ad4805b02ec1ab8293012202540188e3f06f600b45638ae315be03f487d8a2105620dec6238c6115b238fc56f8701145627cc198850305261eec05b859b0b2e020c4118893029a2984164831303b6226449e875d06e647420edca6106260b243808a2b136a0cc43dd8bbd20360dcc62181c1065e0d4c75980ff071e119c44d886b1b362e140ed414d95be086c20789e0816f0dec6238c611c7e2b7c3808a2b13e60cc414987bb1c1e3c2c1fa8a8b081e29841648313029a020c449837305ba0704187835301c202dc1c7414d86260b240cf82dd03820c3c1a980e1029903f656c8ae30e0228ac4f989b506622b4436580fd0b36165c57b8f77127a3d743aa8757058e30c4657901b179a24ba07ecad915c61c041988e0f06b22ef480d8256805b00b41bd803121f60ac46238c610dfe02ec71f833106ae0a4c3c2894d12a6252c4ab8bbd1bf22d7462c8bf120f203f41f48d85089a289c562859b0b2e193c5c2901b103a1934544884f0a0a103c09d80b113fa297a226c78512a637e48248b5d1b0a252c62c9079129a2ef45f8862105262e145c9846907e7166c4008af7116248446f485d904ea3d4a1f4c293143e2b545608ad70b36165c80d835b150a103c52d83a79ace3c64367904486b7402c07140fd8f0a252c62c802d06f60e9c285402d81760dec71f850306ae00fc1498091012a1e144a689531296303c5de8df916ba31645f8907907d21bfc51082b1188e00b41ad8b930c9a0f8c1f8846905ba310c187835101fa35d408e81190d3a221c8f98515274d0fc65118ac315ba2b342cd82e715ed0d6e50f8ad515961b441ad43e980624dc21adcad515822b2c2cd85971412406c599402d8a060a4c1f48417005902ee05d83f0853b11f48c240bb852600fc4e98a0b15260a742cb859b0106224c1ab8a97153a00c471f837b06b602ec1f9425584aa21b45a240bb807e38fc54c837b06b62a6c19882930f761e14590895714f6202c9b882b1188e31842078a5103820dcc05d440f8d22358a1f9ca9715322a6c3808a9d15262a543c2821d0d96254c8aa81d9196e37e45ae8802853b0a741f8c03f00624dc439c83c2853b0d5c01f8a97006238fc54c837b06b62a6c54e878512a6252c5ae8c5905390d6e39787db0fa90d5e0188f1c857324c46188b3106ae0e3a055c2c926b500c601f85c30b8a02ac7bf80650022004c020803100d6098411993be855f19d43068dd8806302ac2e185c5055e022448980131efe0044464889500621dbc2df904b007e087c2ca83df1b4a0ace6288c79062e0d544a6894b12aa255c7ce916d177a305c62c890b10160bb42858507018e0fd43f780e906d220dc8c682b8855f02ac7bf85c50b8600440098065008208cc4a883df037f1e946d240bb86a63c8a055c0bb015600fc03581bf0fb211b2106c0350fdd077630a86831ba106fe01f806b0c2a1ce42e285c30b7e0acc1578ee504661b1c3408c7e815702ec20780bb007e16fc0df820d06b6183c30e861b011a0dfc2ca8e3f01ba1e144aa890b13d2255c4058c09129631644a98b5d129a305c60780ab0526113401c81dd154e26645518a6915562a947b5831719aa3db41f841dd817600fc2df81bf041a0d6c307861d0c36023471f80dd0f0a254c5ae894b18b22554604877f06fe11342ca890b13d22fac4a68bbd0156142c0708309111e0c3c18881f5089e3dac25c803914ea29c45378a4d07e63b6416481dd0449113e2418a6c889b1dfc2df85950a0e2a9c551865303ea0c3c07080ed164a28ea1adc20d037e0d6c05d803f0b2a38fc2df80dd0f0a255448589e912ae202c4a98b5d129a305c6078293089e00e425c8aa713322a8c2268aaa89730f8c01c837f007e1e144aa890b13d2255c405894b18b238fc149850b01c2058424184b907ea132c18b83551eda45b43f744cb8f0a252c62c80ab1f96023463a83b1138912e63c2894b18b2142c070894d177a2fc401c89571016254c6fc829315ae0c5c1aa93b11eda2e245218fcb137e1fbc52d84bf09423c62241c7851296316428580e10072255448589e912ae202c4a68c1705262b041fa831706aa1fec5c4916d137e3f2c97581790fdd113e3c28955121627a44ab880b129631644a98b5d129a305c6078d5d0a0e2a9c4cc89d7154611367b5831706aa33547b68b8903a6031c1f88aa508771b948a4815e86b702ec01f85bf037e08342ca8e3f01ba1e144aa890b13d2255c405894b18b2253435382930f7629b44c689cb14e229a421d850b1ed60fd418b835a841b02ec71f85bf007e06fc06e8a93152e00fc2ca82930b7e2a3c71f8a670f0a25344a58957041a305c62c880b07da29ec5058995062e0d5466a82ed1eda)) (q (ReplayFast.packedGroup 6 0x193c0fa8c43061e03845928a3b064e046408e920d14a6132c5d741c7807e0404016874b006224a423486ff0f0a254c6fc90490e8612c416e83310f76071c54c844f0f0a25345de901b135a303c1668acc838f00fc080802d06f21d2c018892908d212e437f878512a62d743a1849309620b741988b2f03ea310c187831101c230dc0e3848307f31e144a98b5d26c637e41628d85209225345de89572036099c3669067199621241fc41c7807e1e144a9894d181e00c40e3844f8f02113c2b241c796ba37e40e38a950d960a5a265c4491d0a110a25cc74b005a00c44948743092612c437f803f152e2b0456a831709061e244a68bbd2036252c62c89531bf22ffc4f38a1f13520b14133835b07d21b34598881b186220dc457875d03923e0c65f8de901d215b490841c98bb20722241c78912aa242c8a585671605113e0a58c4c881f1d0c1188e1887f3406c09d80b0875f4e4c56b43a787ea103a162c2c70d9e1d5a134cc3120ce09a47c14267a0922fc43ab875522ce30c2118c37d0fad04060188e11074e04040f442258702480c89a923a82030e9c0809212827f2554485894b18b2166c28581790bd1040618b83af074e00c4708803f0f1225344a9894b12ae2ef460b8df918b2202c0808a99135a27ac5118ac3155229cc66a901b27623db4522813f14ba3c247a881d506d23e14822876b278104fe403820f07e644b45bb4101807e0ebc1d380311c2200b40808175070204fc3eb86ff04ce08943c48957101624c44a58c59089a05d44a98df9129a2ef422782c91d963c2478c82c5072a05545f88a6d0bba177c0d382310a163e0c7e642258f12252c62c844d12ae202c4a98df9129a305c22782c91e32359c162904908e608945d083551ed20da48b687ff072e4114760422592a637e46b386c905922fac4a68bbd0c1a29b44c6901b0ab2411433b829f0c82074c11242678f12255c40589551216254c6fc894d182e26544e98a9314ce29441fc835505923d4478c83691ef60e5c82285dd1f6d04063c489571016099c249873b0fae3af41b383f307f21e244a58c59089a255c405893112a637e44a68bbd089e0b247848f23072a05545f88a6d06ba067c08085590d9a1c1c599444f8f4a29321fcca671e1229421f9c20f232d0ebe18b803f074e00c40168789129a254c4a58c0f177a305c6fc8c5907e60ebc0ba83810fae1bfc1fc93d7089a1e945618aa9159a288c4d689cd27622974522820f2259113601c80350a1a275a1fcca6714da26344e58a0314e629bc36586d103ee1d5c25f901b18610fce01f83a70062384432484930e761f5c1b383f327ae1e244ab880b1262124c4a68c17177a4bfc3d289ad13d62b3466a916503b23db48c693c527410fce3c48957101624c44a58c59129a2ef46078a6714da26344e58a6914e629bc92293cb1db245941f98cd1077209cc031859b11720fe428342c58d9e0b143ab423184623dca133c60d0022004c03488d90dfe19dc133413f8c1a19e45e3855f027e2f9c91789dc881f165c28343f38f12255c405821d04e6253460786cb0c5a1b44498894b18b2254c6fc8bbd22ca0fa459887070ed62bda1f4c6cb03ee44243ab43e5807200d47d489d6875f004400a8966869b0d3453943a7806200b449482dd0e760f7c0a483e518250dce30c82091ad50d5e1df8c7484cf004c3068e190ede00546af8d49003a1e14263867912a63c6c6f5416195160efc568414d843e1dbc00a80131abe486c4a88769003900b601f802d06ae01aa016c14d04ce29dc018802d155a00fc54e8ac7012202549b8837f0e72288464c8c4f02c20ea45d680e101ea29241aa8c271945099e0a6803104ce2b8c0168aad007e2a745638a2b13e6024404a8e3f06f62e8c56f87d714420ac416e81c1061e0d4c07080f51b9a292470d8b2515a220fc3658c0f182e334c3128e4b0c4d058604a8ebf02c202320a6c03104ce04540a643598d6a40c212aca6714da29bc6128a64829b00c412a83570f0a254c4aa814d16ba302456a93710dfe00fc32683e3175a038407a9348829b00c40a6825526e21bfc1ab803f12a625545ae8c0907de19341f18bad01c203d43d28638869b29946688a6e84ab05340168031007e2a3c5518aab14d23c7401381db9dee2a9a0a6c37b006238fc01682930122025401f8267029a076c49482dd0dfe2884158825506a2310c1878c4706a60d8c1b0831101c237cc04681b508d21e244a6895312aa255c6078bbd1bf22d74604880b069a03d48f5925d279e0cbc3279049043607fc42f8b2505ce29021a6c293012202544cc89d715522aac6ba92bb14a606940cf83a684af0d4c5c441db829a00c451b837b005a024404a8aa715820c5c72687891442255460482dd061e038407a9356829b00fc0188a3704ce0dec71f802d0526024404a899514162a4c5478a9715322a6c726831718f21c0451082b1129a254c4aa8957182e2d74604880b0c9a193c1f18bad01c203d462181c114720cbc1a98eb3034e068410d919b08ce0ebc1cb40bb96f207ac03b402d8062099c1ab8031005a009c0a681db017607a20edc091012a1ce430786e51d1e4bbc8348d2f182502ee01f850306ae00b406e814d03b600c401380b70f0a253460b82570f4a3cac05d8095006209441d888251cf237a212bc03f0a060d5c05d80dd0f0a) (ReplayFast.packedGroup 6 0xc3c19781f504361954118c3c515950896018802d014a047409f8e4d0dfe3bfc06e80fb175a0f8c01f878512a62d740f488c1044a377c56b8c4b159508966ef8ac0843f03cc8b041ef8d6240c20f4c64d152d04fe018802d00d20472097c25514e904760528031005a037408e8195032210b45d6411d806200b405280dd1c9a42e43a191030cce2eb46f78c99220d03760088e66816f4b74376825d06c23aec59380b71cae00f205bc37d2442005401e40a5805a00c401f80b7023a029456380dd1cc21cc430a87cf03d2117c74c8d15025e1b1c57181030ce20f8c2018a8b08be1b1c125836714ee00fc54e813f0f52309490088bd06aa04dc7e141e9816e0474018803f014a03740168068827f04fc56841db977a305c66d84e6825f117c30a8b6d1a2a3ab4081866a814b02dc052812f0c1e1b9474e412f806202dc08e80a50e6e1f5c77f803f043e009c09781e9154629a40ed8aaa83d30f940188eff0d4e1eec0f48785129a2ef45f889571016252c62c895316ba305c607895500621cdc3eb836709263bfc353822503de08c45138301159d08c624987370fae0d9c3c2894d177a255c4058bf1111a305c18b901b06aa33547b693a1231a24c45c482c1018e3e1457b81b9109604e419941ef97e2287c56b81ef1595089650b8ac5157e03f40f083171ed24dd436a86230bed07a63c2894d177a2fc46078a6d140629d417d8a6e825f299c3c289571016253460b8367083206fc0f4831706aa4e840e9832705da0e4415d8241049202fc0cd8305009a152c097421f816e029439b803108be1f3c30a903283d32a4c8078a38814b029405b8031005a01a4553811d004e29a4551803f151e3bfc77b8aaa814b02dc018811d005a029401f80690c1e009c0af81d3037e1b946ee863f07a60ec44178de8837f08e453340a5816e04740df86ff006200b40348eff0f0a25344a9894b12ae2ef46fc8c59101602941f28bf103d20d9c1128381209236943b7808924360e9c0f7ced9062e3db480d8c31274107a605b80311dfe00b40348785129a2ef40528bf107ca254c4608c17023a06fc37f80270fa6087c0f781e9082a08c4128900922b108c60168031007e305400880650026486c187816b003a2e74627829d139107a63c2895316ba30740f441ef807e02dc018802d00d21e144a98b5d023a06fc37f894d177a305c05283e517e2087c6c289551812252c62c80270f7607bc55f876f1342193c0ba864d172607d41f18d2503d225748a681b5061e0c1c07080f10622142c2a78a3f0b4e28a447d804319de1fca10fc0310fa600b40348ac114e20224565821f0462094630e86b906b238b49d98b4484633bfc56b915914e2287c79382cb27620c9c521421f943e055c2b384e70f923352052c03f016e00c477f802d00d21e144ab880b12aa30244a98b5d1bf225344468c17023a06fc37f802715262a6c10f8a97152a0e043278f5d274a07d432683e3014a4534187830701c203c4188854f14722f4c51440a58fa600fc77f8a9b14ce282c4ca815708c2186c5918567168a1ea42b286c5061a09bc09b824b014a258c188841904020d5451c83330e2633948668d78837f00c40168069004e3bfc01f87d7246208949018381082a0044044878512a6230462781bf0ede004410f816b121a0a745ce8d5e80d339843988615070201a20f4c1571f3227120dfc60f11c104fe37291fd1d0a238208cc1011c3218041be81190461047605b802d00620472080c73702021f3a08cc14920f6046404586bb188d04761bc82dd1e863a1c8d983df168a11640a485608233192c5b9410188be2c0c96e87a904ba1b0a07eccd514d902de05b803f005a040406e80311252219c20784b10dfe0b7454e844f15c60de456c8adf155a2b1c51589b5068e2b4407e84170d964554160829714c21d5c46f8843110a24fc4cb8d9b14922cbc1938e16816f00b401880b7023a046455590b916c63d8208ecadd21722d8c1c09203226a00444a84119820202dc01881bf16c607a405b8031020206fc5b1813f12521bfc25a84ab18f2254c4aa8b5d18120b741bc803f170a193c54481f518860c3c07093cf064e046408e844908863a1434e41bf806200b40e3825121720e040df4251844a4a620f7cac50ede0e0485c41c792520de485c8742827f2b541d783ee816f040401f8031038e009c05b8a8f15462a9c77b8a6881cb055466240b7807e04040e380b7006200b401382cd09264bfc1e180e5027e29ca0e4cd6720063c8a09fca230f0a25345de8bf112ae202c4a98b5d182e303c1f28cd5062e0d54159901b1eda074c09f8251076247fc2b485db1cbd04fe3a5871307e1039601f849325fe1e144a98b5d165e07d43808d851bf20b14824894d177a2fc44ab880b07ca1d2c01883170f4a406c9dc81ef07f60fa41b380e504ce1b3413440e592aa242c4a58c5912a637e45ff874b0b36452c09f850b03920384072826d06160c9c51a43e98f4a1e144a98b5d165e07d4380894d177a2fc44aa890b1296316424983e9061e03841fc43fb8efe0b7c17083fa87d3166c8a5850b0ace0384718932283df37e438082c514de1b2c1f482970b3607ba1e1c03f038e0f0a166c74b0e864f1c3eb41c78e9604040168031007e24a41bc82dd0dfe1d0c25a84ab038e2a3c5518aa718f2254c4aa8b5d1812))) (q (q (ReplayFast.packedGroup 6 0x23f418682dd06ce3e54478427b85aa14d47798013002a00444d3895f019a14b43b7803b003a14c46af84c7119222541948deb034e0b240228c87108621046fc88c11136241c68d8f45084a25ec78285e91aaa09ec151835f21990b5600a80110026303207ec3e9210d00ee01d87e51cf62c5201dc7e507d20fbc19483f10076412c1f28deb1de6004c00a801112be03340208c1501fa2e0c48686091abd00ee00980150022257c1f483ef0652421c1f88ef3182a0194020803b07ca03f433d82d51bee0f7c3bf876f061e16641c18cc90ace39a21efc54307bd0fc619583e907df0054009801111fa0b744b843e9804e2c521f2c06b16290f7e34990e8851f13c42c3828f10b10f6e3778d2a87b314dc83743c580e209746ff403d807a412a1e1c3ed1ae630e21d7c52b18050e664b28963047d0d662c28e5a868f0d9c78243058a2e065c6ec4303898e36747af88c5117e202c49f8f050f863d12180c00902e2186c322848b074a0f6403b42fba04e1d6a16bca13004e28ba157c53921310a9e1308ab081fb03f439482ae80e7149c0398f3c846b29d461c8a7080e749343f387d90a4e1a643c8868300e603d479c8b57056612cc0b7904721fa17446e08d77046a0c3206dc7a1156d01ce34186990a4e02cc34c868305661a3c07c82a7219e426c039858f01b62502153c5270d1e1a6477682cd0d060acc07d924d0f221f9c3ec82a70b96174404a82d709f6163c3d483db1b122bcc6e6922a85af03e402880db00e601c41ed8d8905ae006c0f88303047d0b3682a857d1ff90ace29390b716f50a9e34a87e51e7d02ce27e9133016600645bd93290a390a7636a8d0c84db04d455e42698f6a1bb44cf425980d62af212ac5391c1109461078b908483074c17942399106328c54f423187360fda112c7b30f620d844cf421f8d061e620f7c6150d0634fa0f4d177041e3e7c341811b1ffd071e0cb81be838b0ffc1e48444837f173401385d282d7123c2c9414d804e031209fc31d10c104de46f8bbd11822414213918b0bd504d6194917700d5042608480e114f20d54525806b153e270460b88991a160c540d38ae51ee20e5c1b382c9061a083c531410994f20d545258315034e04d454f88810afa1f945728137204a2a34263813f029a13fc6fa80bf0b2a04247f385e8829b0ec41e78f910f0218343078adb178a2b8209fca9f155e3214840879d2082457a09bca7906aa04d454f857d026e2abc642908112821e7499d847f09ea0e9484d900925c504de53c835514960c540d3913914f20d5409a8a9f0afa04dc82a8d4d182214f46c48eed24c904de53c85d70a060d5409a8a9f110215f482a8d4d0fca1edc29e80ad0f023e4416f83cf074a2d2480f855d1bce21142e941359496309c4e0412f8d6613aa08ec06b14d504660138a6a822f1fa47de41078afa29aa05bd3a320d1029e54f8e7715a5029615d80a680d30054940403fa2ce437c23b8479005100c600a801100262542013c0270b5e0712016cf6726e9009e01880270fb21f4c1c08069007e009c035803116361cc437f87d918563844130802d0022004c0b582af029a1a0414e8c4e80d300fc01380310fb21f4c0358b1b07022dda013c0b7020e29dc01f8a9d158e029401881191dfe2b8c0138f430e6e117c5868be9160a0d9c6f181370f520f8c200840d0d860d5493e92ab1516092c4458c24804f046408380b7014a00b4018803f1c3203ec0348381175a146c0138e4d0fa607bc08b860f1bba10ac31f41178702393437f80fb175a0f8c56c8a77007e2a74568811d043e0ff4524914d022e0c240fa831106aa03345c08650823b03ec5d683e3158e00fc54e8eff15c62a2c09a84c70ace248208cc0b72426041e05b8ac7014a00b40188929007e2a7408c8107096212d42ae8bad0ace038407a82a71491041e16e89291c32071c333811682031bcc3bb40fd8c1a19cc33440b7816e02940188101020e37943e780fd08be183c81940fd8062029405b8101020e4014049802d01fa320c880845508b64e3a07ec031014a02dc0808107023a009c6f287cf16c6124c01f83e3080212b4203855d1ad2159c3d48c910c8e1e140e9894d12a625544ab81bf1c8e305c5ae890b10164d8c6ef865301fa0a8447f812f1b7a29d44d8927714bd04be66a8a72823b024c206857b08aa320a083c92905ba12c42274101816e02940188b63007e041c39b845f161a2fa45828f430202378c09b87a906ce0f8c20086c304961e144a68953111a23049e1812e820f00fc05b80a50062024c08e8107171e12b45d680e101ea1e144aa8c0927a218e2083c031023a02dc0528b63007e124c281837912521f4c37f84b1096a12ac2ae8bad0a32159c5a285810f5a038407a855304de07046e68785082e092c12c910d129a254c4aa861f1202303c5de8c17125637e4604839904364d249e79049027e08c46ef83f7116a22b4451846909ce48443658106827f2554604895316ba26545498a95147207a49bc83f7034242f208ec0b7014a00b4865840d0e762eb4880830522e102de01880a5005a03741c08031005a029408e80b7027e009c06e803f1c9a1f4c0f782250c1e377431f878107924532112c0a51c9a1bfc018813f005a037401f80fb175a0f8c3c2894d12a625545de8c1716ba30240f48225082e0ff410f914d0612) (ReplayFast.packedGroup 6 0x12b42708a7e895b364470a4481890607a413082a70fb21f942b3821b065a1cfc29a8ea922ee2acc55e8ab914fe2ad409bc709098e0efc7f186d70daa04dc27341e984c20a9c3ec856703d22a44222ced3091d07a613082a70fb21f942b382dd162225f40f4844504c20a9c3f28ab883d30cb40f444459da62ad45508ab11b3229fa167c4811a890a9e3748329054e0984256912909060b3c22285671c8a2acc53f83bf147a03340d38d9509d912b624184450ace12b4551877906520eb4540821f157e2d3c56044ad8ef212b4341821f0f2e0cb42a644ad84c22ad41308483088a159c53f8aa1169e0eb45528acf1b322b2a255cc0f177a1812247cab1199228f2241c2611521113e2e48012888b09845488595149e09842b38ed3059e2ac453f90ef1e960eb455c8a3d243a2aca207c539081e13ec7dc80d781ae022a220c15716aa022a20ec2652635073e7ff8091039d10661ff83c70881105630b840b0a3216cc182c51d060a1462207c5891fc9101e6eb8dd887fb185404a873315d9023e33493bd1c19019e8838671011e019a1fdc5210a3610142a9408f83322392046cab3156e087455c408b8116023c046801287f3083c33f83e887e31cac394801287df2fa422f85bd0aba05945838e9887d3185485d43af9476294c53e8a8f001a2a9216ac027157109ee0138aba84d714ec83e41b383b2000c01582eb02b23f3a0c6c04d1e6e03d42f6818d036509a63488c3c844b004c2dc8b08839308945f3858d06c61ed20d7cbeb118235ec74a84228253183c37287b10c7e03f62458bca81bb14b470440c58702004a044c7b50b1a35ba032c35505d6019490c935c80d341b452a4065926e2a52020c7c50e122ae201fc4f709f612343a0403d8c221e02018c57d01bd007654186cb150d00567398a94802703f4008c0310112004c00a80110082019416a81c9003a486c018808905aa185401d8e19035e37ac190806912962edc00a801300221e8c13d88f1007a23b43b7843b03da15dc1b08e7e803b0b5400880650026005460a8031011209a401d8e19035e37ac190806912ae202c4a58bb712a637e44a68bbd1192225406e8d5f0252257c135827b0b2a00f43b783af209645942d080c50e3e00746b38f19007e355c83b426b80260054008803101120b540328041039104a616a8031011200440328013002a010409440dd85aa00c4044801100ca004c00a804101ba257c094c12903931bfc7d8412985aa00ec70c81af1bd60c84034894b176e005400980110f4609ec47885950c5623b206ec03b1c3206bc6f582d5064201a44a58bb712a637e44a68bbd0062022400a80130022232444a83bf01ba1bfc38f827b003a2d4401e8d670daa1b5c9d740dd85aa0316018808900220194009801500823ec2034c03b0f123862018c0150026004460a806507d2421c13480150022004c01d8e19035e37ac19083e9210e1e344a58bb70c92305403287a100621e8c47688f105ba0314825830f1a2e037460685950f8a1bfc38480690dbe13546cb84590ab60cbc759834f0252049c12e930e818b00ec70c81af1bd60c841f490870f1a252c62c895316ba031465587bd1709031600980150022140c1f7895f035e37ac01d8e1907d2421c190878d12a62d749bf87a311e20b74476894b176e1e840188955121625345de88c9112a30540328d5f018a1dbc0df85990f8a1c24034830f0dbe37b43db856704d63302062c64907d200ec0088013002a421c47680c50f4623c40d787a1006215dc0e486df0fd2135c3dc83610ee50726009801500220fa484388ed0aee00ec70c81af1bd60c843c689571016254c6fc801d0e1207221f7c0150022004c1f490870f4623c4476803b1c3206bc6f583210f1a252c5db87a1006210744c492dd0b2a06fc3e287e926110f96372860f203906be0d780fc87bf2f9c37d86e506c639b2051c0a3044909a61b3836d101223c20d7c013002200541ef801d035e252c5db82690ede010403283e50f4200c47d880890e1209ec3d1859511e223b416e83ef1d0e44721f7c5770f760e0c0098015002201040328fb101121c2413d85951bda1edc3768f8c87cb004c008801507be1eec3a287470f4618546e688f087bf09a43b78015002600443d18be111e10b563d0803084d300ec70c87850f4200c40088013002a23b413487bf00761eec01e92f912ae202c4aa890b0dfe010403282dd1f620224062870900d21b7c47e8311064e3bcc0d3839500de17a2134c03d04d209ee3dd8c1500ca4be465987c4807b005400980110b2a166401e4269807631b470c41af80761e1470c40a3968209a201dc0a30ede1f9c1f4908701461dbc0098011002a00ec00e8c1500ca09ec6f583ef12f20cac77982d50f4623c416e830f06ce1f144768595035d0b561958313003a0b244b689731c4e202c81688f105ba0c3c1b3838f06a61ed46a98567197e257a13dc3e906520fba051c3e90022004c00a803b0146357c16a827b01110b563408c6684f709ec84385d7037e192400a801300221e843d188ed006223c4315806a814709ec82580130022005401d801d014602241f483c3210d028e1f490870026005400882d512be1e8405184f30f010b560098011002a138c476802701be4a54843427b982a019416a852d0ede14d47798013002a00444d3895f04f6)) (q (ReplayFast.packedGroup 6 0x378407e42f9865a087a159c14706f208da154c63d0fa503f652a80fd1566373c48d880b0fb20aa451e91550dfe0d1c3e840fd8fb219d430691eb1e4a0b74827837907be03f2154ca551eea29fc15982a915650ace16486cb0826373a154c6751dbd0a1e11b8009028e1f6405c41c19d1a2f9437d904281730b741bc8a4f0fa212dc9dd87431c160ac40e0835106c602e40a742098b8e339a103c7370e72004a06ecabf15861b2c56240c380e61a3c06e82070c22138406186e502be18fc1e683a50689030e039806500d62a4434789ab00e60024032806b040e184455b8ab50412030c51e81a7019a0c5455c8a7f09d61c0426383b10c7e1b243aa893f1082366c087841b1b790826039868f01ba01940358ab1177a2414471884711be37e434789ab00e60024032806b040e184455b8ab5157226744ed8a13147a29fc3808b25034e131c70a90350bd2402c23d856b093e060c61842078412081c04582e111f20eb43ec807300ca01ac11bc0db1579082634789ab00120ca46d18051048e3ffc1548ff51932022a061c0730d1e0374032806b156102ce1048b9080cb201c107868f081a183470089ab080a01440048329039d003630a846d0e6238940cc81bf108a12cc69b400980ca1f940618f4b001a121c00486930cf608dc54885270f360acc0594065801a121c03240c3801a121c032848714d615b424380090cf61a5411b8ab5154201a443f8c591dba051c6558595166901960618a90801b003400487e5222a01945f78b630189019600687e505f20a1c2b6892309c6121c00486930cf61a5411b859500ca0eba17cc2870ada003449184e300121a4c33d8695046e1f941d78a4f06f216543e886ff18450a1e00687e505f2138c24387e517da0a1c24387e50f66304428a456d890e00243498a7e85f3293c19582dd06f20c240cb8fa0801b121c004869314fe121c11b8ab30fca0be47a5848700121a5452a800d14790be624380090cf61a5411b87e515662a8452a8ab5077e00340ef8a3d0c522fb44888ed32209019660d84e31956239c60b856d14de290418a806485670acc17c8bc90f0230446c4456d969e159c66b8146890f002433d87e51cf601aa084cbc90b0e1b8c83e40c38fca04245e440098fca00240618e690dbe10de9158027028d0b6687f82d9222a0312217c36d14d502f605e808a85b344ec0ca90b880131f943cc832901860b6437b86df177e05945a2800916b6051a16cc0c30dbe08dc3f286f717ca2d142b386c91dbe036c5318ad3236a0b62143c6df028f3ccc55b40c3828e1f943d887b302e21e643cb843700ee0a1c3be85f9145a14f42178515004e030c814866c828f1f943d887b302e21e5c21b80771d660a1c3be87751d3617e4516853d0cca10bc28a802701863d541f8872b1f5a356c0a344378fca05c403a858b0b1e121c3b981e906c908de3f286870dde10dc3cc87b10f6605c414380770916121c58082370ee503f607e87b0886f1bbc34387e50efa1e5c3d887b30bf21d840b88a2d00ee10dc1458b008a6314c43408405205e12dc182455ba37e426a2aac6891019154e3c28c2111850c0e53a8a6f14ca29341818a6c82d71ed40b587b287cb2c3457c88db0025090e12183e48a2b1ec478687b283db184c0f644a38e9608f486f44318f661ed437d899e832b16e40ca442d896e06fa1f2c60f0dca2e543d8817100ee0a2c180904c87430d1430782611d66118c73f84b103d217d21a2c60f0d8a4e244bb8eb303d239fa17ec6831355090e37587b116ea122c1f241958b76004a0c8c2e5011503de25980ed832e004a00dc20f0cfe006c7c88191061e0fe407683110652065460580f720ea19bc1f18ae701f22abc0709152832b3e44187866d0cd60fc40c78197048506461fc820f0cfe0654336866b1ad63b943e68191048710b455e419586ce006c7c880ed06522b9c1938a4b07f2083c33f81951c66090c00982d106ea29e41aa899b1592135c3f48c8c848706440cc82fd157906561fc819506ee48aa0cac01b1f2203b41938a4b06522b9c188878b12ae202c028861906ce083c33f83f10cde065412182bb05a20e0c5f0903b1591065633f81f116c208dc03a87751ac21ddc3f4840d09b103b6107867f1be23e7c0ca8a2520ea302c30c866f01f203b41a28fd500a20e840f88244868b083c33f866f1c66004c16883450cba10c45b08776803719fc10786170cda19ac1f884a300360fe428a454f864e443a28acae10a2a1e9453c454b957a02fc6a6451585ba353c187818f0131102600d86191e0508be31086a7045e0bd4307863f07ae14342be9055081239fa286c60f0c7e19049c489770a1326cc25886c089eb2b4c194860f11ba23e479282e5079e022a279c7230e4a004a276cd3d203d137e1898096827f32d44a68c17019a1b5c63a80cd063a00ac311813f05e60574885418b8fce1ec20c4c18b03120c3a26ac70b23a61d52265c7f3076e2cc2256c6c109621b12241c199002512061ba918682133acc3f2858f1cd1021612c8aaf01be2a345728ac9098e0cb42a0879d09122b4c0848adb07da0ec420f88bd181e021455e4109a08e2af206fc4810652138c34c83b515922af403580df13a20422240cf41153d0a9e57f8f9e83d30984558848303d2098415387e50ace120425644b9a2fe0d2a256cab9147a) (ReplayFast.packedGroup 6 0x156468d81f50dfe1b2484a867080db00b40368a670ace047453580310c2a12a4376900922b60ff40ab84612676407c2c244a9823a29ac01886150f02159c813813c893b14f4773447d8952055c2308dd7203e06fa1a6c74b0a7a086c027834d08fa0b34535434d823a14f4340841908960f54930861522b501b62b3811d131a280c4e584e3093a15a42b58a6b0012009c0188a7514f215e453284c70b9229bc1a689111232303c48a890b127a173453485cb01c6351c38781a70ab201b451a45cb8b3e3462071c4c71862038c3af87110b95173662c84c70b32363c28388550bd20b6c388819f0b97208c14e45c98cea37722bcc11d006218542ba85d70d02185425483ff02ae11846828ffb085915d634082b289bb053c0f741af863e01143068beb035e3c442d4449d805a29b211ac405254d047611a811c882714d420942358aea08d20f6c3d5093a137461e864700ea07b211ac11904690a6e70a8a64846b002453c811d14de29d453580310afa0a6c53480730a4e420499d83b118ae1184314857912220f8c5bf8234853729c408e8031201222043f38a6d0afa138c537898d1406272c1e18a650a7a3d048239055149a0f1c06b82c918ae035437a829b146a0d4c44d897a8b8b15043ce457594d610ee01886e50afa409c0c5c13d11f100b621b802d044a29e2016c02d1daa15dc0c58a7708761fa423d8574887700b483f8ed4805b1b94537822514f23b540168a770fce32744408089146a299c0358353062a007c9e990ea805b089453c86df08f6299c18b8789129a2ef460b85bf181e263450185d714d6009c2bb922b087629bc2e1802d22f207848a38cc2805b1e244a680272456305c2bb843b14de29e45de85bf1406272c2748f831bd2076c35983531a761b2401687b88b8748246b2443b8c1e10ec72a8e7e8b7f033c67545b9827a1e022bac7a314ce00b676a85770f46062c53b87bb24560c5c2ba8a6f0fd229d43c3894d182e3d9c6078205177a175c4c68a03139600b436a871d22f2350c0ed45758aee183c21d8e7f03a60d4c5ec447b8f461eec9158ed50afa16e4536847b0f6e1ec42df85750c1e10ec1eb8dd3011e17c483e45758afa1edc1a987b1204e49d42be8dc520fa17c42ba45bf8afa353482385ef0a76408a23dc57d0d921b943768b0714de11ec4488a3506461e1c4a68c0f0c4a0ec46a6904723f205b42f88d328b733b543d187bb24561e0c2eb85b91a9a16ec583816d0fda10222ddc57d23c116e62be922b0f060ec43c2894d181e478436486e5242d169e107814f061d0d3653585a714ee159c1a645a794ca29bc1df84390c4a29bc36a86d70b4d0d365328a6f077e36ac1a6902709c601ac2d7c6150951169e5328a03131a45e42638b31102229bc1df878512a623042138b7d03be39f22c9c1eb133d06361938533031913b606382ee844b1f7411284ec8997189c31281d90995136e26d84a70b6614622c7c52f1e6d161629381be8aff4d8c833408580120212209c067082502e601380b88af704f48b742fb804e0bea2bcc13d25b50a9615582a48adb051470341178b0e045a240c2dd090114c639887f085c324ec018414fa25e04f616f814e811704f40454145828a022a07cc0f90115034e069808a81ab0354045414b8296022a05ac0b50115053e170808a803300640a74017802e053a28fc4010a66147a289ca4d17fa29d227ac52705e908be27a822e8703144c112caf907020892289c7e109db1f4c3e88739032912a680b900901150ff622f83fc810f374404344879ad6073a23dc57909d905060a0808a88db079c97a419185c60642120c7b70c8e0d4c120408780261ccc04342d585aa47d221fc77f0616072c68b441b8ace4782209c0f506562ba4289440d88120d845a08be50f6110263da85911add0fbe6ee803083630c2409981310ee203640d840fd81aa03f46e640ef81de302a1efc0fd0cb203bc28e4067865614d479b8aef081a0f7c0cc80670efe25121efc9f107bd019e29a8aef081a3cdc0cc8945169a0b7c170806687bf441c28b8dee875f1a0425482b280db01ac036803107de07740094347834a17a2143c1470a7a01442938683050d0d161f8866e83e31a0c19481f085cb1504196917680db14d4079806c856714c461442958d060ca46d18b6700a207c686281f1192d0a1e194820f218a325c20481f1850a07c20e1ca7d154a2a8c554935f1555051e194917681fb185c30c808a811f05b414a403181fa009c915800904c200c427181470fce11a414385270a821e3c29e808f05661e845728c8515b6261c5468595142a15745aa8df50d92496c77681c326a50ace56e8ae115522b545438f1725661664154d09110a90a1e07e8027245600c40a387e708d2098400484f720aa0ec48dd80bf02863fcc14382a900e60cb48bb80850f422b745548ad5078610fc54342a985522b3452e81df0c520c4c7a442a98f42298c5728ad306261b2c0ef8f490c490a1e1eb8be71d69023e07e802724560984018937b01fa009c915826123ba051c3f380310012149c3c782870116185c04783a324b6371c80f8406811f022c30b80271a9a023c1d48ffc850f009c0a582e516aa3d3c2e785d31a1202620a3c0270062098400587b50a823acc3308c7681fb051c11b80090fb20a1c55c82a905663b1c0ca8469156e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ac11a412b8c1e04aa125c24b05c1087e30a829883e318540f84219804e276a0a6c785129a2ef47da8de92036442a09ac02701e604d4341857d00d504d6018857d004e03cc194805b00d6098409a86151ba2083c26e821f0bf616e433683e108162bec878854f0a9900be193802e80b7009c2bb805b029a183433c85d280b7016c5a282190b0615dc013854b0a1a07ac13f828b0efe184492f814b069d0536013814d01e61a3c0a6454b80b62f9c323405b8762159c01385770afa2a7c2a5860d00b637a4573454b9d0a14360138577178e174a0fbc4bf0e0a07da13bc27714f21fb4573925f062e0d542868a9f0f0e25346078c1705da152c05f8c9315a62af46a685bb076236aa2a5cae104ee1fb492f8ae7062e143454f8a7906aa2b942e28ad31ec62e241d8854a8b8b46dc55e450d94f20d5457384e30f12253460b8cd505da074c063850d15a63fc4180c6e5172a04a47f487b106021a44648450d94f22b9c3c4894d182e3da466a8c0f145e27dc3598f81114109de3f6827715c2262455e42778fda2b9c13b8ad30a922af213bcae50d961a9c51789f7062e1e1c7b18d39129a0ec460b823704ee0bb405f8d4d0c662a7a13bc35304ee2a7c2be87b48a13139417644f99e6a1ec2055c1df063636cc40d8813015512a622c86eb0b02478a1e4d33926620c22096c68d025a00c41d0c60f02be1b944bb863f05c3142436242398d1a0ed2096c2e1095103ce531800901e604b434680310c1e1724320863f07920f4c2e284f90742143403590390471172609684fd8dca00c227cc60f0d1a1b9461e412d801203cc2e4853d15a6298c0ef8031025a246c31483b109f201b405ac4f717ca0d8405a44f98b8a014a05ac2dd04ba3a9c6e6834f0c3a02d427e412d94c62b4c2e480f300622b94164831303be171456488711112202c11589cd008601b420682dd1d4e13e45f287ad04ba3a1c6e6834f06ce0ddc30e931d1e0a04b452544f98a7a177c1a98eb305e60f4427c45df85ba3a9c37a900901ae13ea2e4c5c50bd908e65728ac914962af4130806d06aa08e444d8f1e81e7177c0798e1d157a098403585c9006103ce01885f50c1e03ca2faca630bbe292c54685c515a6077c564800915ca16a62d485798af221ba2f9cb071d5d177e2e285df0bdb2af4130925e8bbf0cac57485c50a8200c492f82dd1d4e06c60d888dd246503ce2e28dcd01e5174e6e6925e8b9f2b244618ae48b9b069c18f810c8b8b17140048ae4845f2b4c33a822f2081171601885c515a61f9c64982428b8b00c42e28a8d14c6146403681df139a22145f585a9193a292a2e3c3b10c422a341318f650dfe1cd492b45c58fce007c2a185c51579118e36086c50962118a2e2c00b00d516de1a4837706ea004a297c04f03d9048e34683d517be048c8c442ab8a5e325c15590068b0b20646988a3c8af30c7c02281a7098e30245cc890b021e3d7c70a80bf1a25156e19585c48a5f43141fe820f0652325c3bf8307050a35b20b3cab90e062ada096c54102ce0354096451fa2322b6a220c2dd1d4e1102214c4290a0111066e690090882052c24085631e9e004c6848e34887f0b7407a8f211a2e10fc13283350a3e420c25786c68a331f9c051444b8cea3bea14cc71f0d810a56032829484ef009c3658a2f13ee0d7c18b8d390d663e0c2b3802707821d2c3c18353145e26e44fb87b50fda175c3c2894d043a2ef413b91630531111e3428c9683db0f54346853d0896111c25381ec89b71a1461944a980a60984036449d8fce127465c85b70b0e12a2265c6ab166e4b8a254cc9d0a5a420487c8d1f0c1646fc26d449d8a5a3cfc64e849d07de347c2c3855b21011276296909c89371c3441044878fa21f3c1bd819487031f841c0803088e32c643e986ff0fd5113e51e80cd1521101e3d1806c87fb1a0c61943f38c2e03e21f7c5b714390a8632982a10c990d362e3844e868b05e48be43039b9a01b214dc5b30b6e004a12ac3770689055e2e085bd002503ce029806c80330c9c00c40ef8a3a146407980ef080d006607a82a71f3e102c09e40178032063c00b4019a63a063c00c411d80c211e423884cb1b5e1d9208cc52f15dd01b608e8119207228d40ab8a6700da007c5368a6b004e00c453c86150aea1ebc534401f8fce007a08cc02d023a0a6c0338255052a055c5338a6504aa29bc1df8009023229e408e829b00ce0c0c51a429b823229e4532800914ea055c533806d023a29a40168a6d0b32367c4838e2709ce1e841df8a730b9229ba006cc2d001902de37285af016e190212ac11d0cea055c1f741f18d0634fc26e903705be01440f841578012047414d867502ae0954536415794ea055c1a6804f149a047414d8675146a01b42eb83fd14ca38540d78908869b047414d860d0cea055c0048f41041e0fcc1948051090d0a6e14d81571e820ca4028829b023a087c3ec8a790f4207c48048a728537055c08e8a6b069a243c004803114ea16bc14d846105990d3662b834d14990a6e0ab8a3500da14e429e829b14d90d364388157146a04740048a750b522994340853d093a38243ec834d14f10ff633a853d07aa111c225840303d9055e08e82e50a820cac77880671b1627548208a6514ea29a4526806d023a0c4c16487e70fb229b453c84c70b3249842f08615120e24244358df90936) (ReplayFast.packedGroup 6 0x271c33a860d0566273c01980350b9a210c0d789ef18b60c1420585b8816f01ac4f38067138601944e386750c1a0acc4e7803517363cfc29689d313be2c9442181af00f700244f7407980d6279c33a8bdf13b6098430680b7006101ae01b803326c6249c43880df13c601e49b180df13c624945cc807b00d6234c4eb83291cb2273c46989d700f601ac019803917ba3eac4e940df924e249460480df13a601ec03588d313ae00cc01a8f4b075a270c4e380cd0631037e438807b00d6234c4eb803700663cfc5ee86870d1e0c444f780ad9af6271a050c033006a069c136409d8b66163a04dc78513e501ae03d88d313ae00dc019803900d6278c10c89f7001227bc61a8925124e1f9c5cc887113be47244e380730652274c6d18c25139d01ae0358085843227da035c06b138e00dc0198039001227bc38483130caa2dbc6bd406b91a6275c32484f500d6276a03ecfc503d62f9203dc9f3006e00e43184079a392271a02cc48f1521015e55c800915750156398861507f9012e16e81ee804300bc0108033166500be0258a0f005e28ac5098055006207743f38a1705320b5c0048a27045e27a2025c02f1456012c4ff807300ab01540178135145501560178a2b001202b402589ff0d06021402b8a0b22ee285c51382d7013a028402a831513f614d412c8a0e80af012c4ff802f14561a0c17289d500a20aaa02ac04b13fe00bc51580ad0d06021450b82d7013a028402a8a0f053217a448388e91f4a141c07083e3054d015602589ff005e28ac04d807d00f601e402c809d00aa015c0618da305fa27e450389fb077e03347e08f4d021d02b602589ff005e0ca4515409f8e02437a017c317009627fc04f809d015a1e244a98957101617541ca835306aa0d9c50182dd0696037c0178a2f17c208a4513402f980a00ba06fc1f101be289a0f8c3170f12255c40585d506aa280c5f080ac81bf01e403d805700fa015402c804b13fe083c4d781f5062e1e244a98b5d015a08a459781f0805f0c1c017830e807f0a0c01f40ad942e0c5c02589ff013e026c04e878901be25544ab859505323024485880b141e23fc2ea83950ace0d4c1aa836714060b741a58e231fe627ec086810f01c2033450584ff09f61edc3c08521085602b214cc59905ad09b660c810c84b3166412c42299bf2230411442598bd208be4838909117e37e4114c2292091037e04e80a101bd08a637f804b13fe026c05087030e12288c50f820f0c2a19c461983e30d0a3fb20f8ca2f044a288a0f3c0f30279037e6d385e88097079c515832100960b5c03c807b00ae01f402a805901be26bc0f38a2b144e1c2486e90488097086c04e80a103e2254c4aa895717d6242c405804b0dde08a43f48d8284530b5c3d18a030a92284a0f8cfc703cf037c09a8a1305ae00c42be81e70f46286c5018e7f0c1e12a475941e780f201ec02b807d00aa016406f89af0012289c3849049127e21ac10d86210626012a09ac06b142503ce1e384f681bf07c451580df03a604d206fc1f114560c6c02b807d00b201ec02a807901be283410d809f013602840f380f3144e08bc3068677140e1e1c4a98df917d6230411481f5084a3f041f183b10c8a1b243ac86ff2341079e0f38a2701e70c6c02b807d00b201ec02a8079202627e40ef80f283cf0c6c02b807d00b201ec02a807901be28340f3822f80fa01ec03c805900aa015c4fc9085185e373a0f3c60d03cd07c606f803083cf027c05080f30f0e074c4a986411bf2380a09ac31b01e71e1c5d38f8881bf086c06f80f3143604ae372815f074225dc593818a81e70c4c06f80f3144e188430a821b013e0284025886917d621ac60b889d127e27342ea875f2092280c1a986c90dfe0f143db86690d7e2d1416740f3801228ac19080df013e026c3c3895317d608a40fa83e881bf0c4c0798a2b0d02281c33d8a2700ae016403c807b00fa015406f89f90436027c04e804b10d221bc5f5886b182e2e64485889d127e3f041df8a0b139a280c20685190fb20e5482489e90f8600ea044c7e7011103ce06f821b0f0e254c5f5804a81bf19d433b8a070ce6037c5138a2b0c2a027c04d80a10f16254c6fc8beb11823e2421381d30762380c32240df8cea0c84515405ba32a179201dc03b01be03ca01dc03b01e61a3c02d87e7025200c2042c7e70f3100ee02d80f3007607c4018403b84b22af401d8ad309fa03cc02d8573010a04ac018408583ce07ac207403b80b64a2c2b985390c4200c477693012676407c993803b155e171c36482bf05f5016e0798085006209b402d82e5045e188406f8abd208e3bb4166405b84da00c404280f3026a2b4c34786e50c1e190431f81e703d60f3c1eb807701ae13ec02d8abc826b0a64136800900620214079862101be2af409a90471dda15742b1933b1d62050c5b885f302950a66136807301e509b6042826d01e5021607986e901e60ca404241dd881a2202042c29901e600c40ee80850a7a15043418051200d0a6607980850a82292c374803109c6321429e8a8d15b62af409a844114f210ec56982990b2a494c6fa429986aa2b9418a8ac9034e0fb44dc8a2f0b9e241c4878915110622fc4748d9b2122202c1028ce5218633a4831870b1eda15fa042c0f301be0a6429a80f3010a00c43418615157a04d423e42998a9a03cc14a8258846b)) (q (ReplayFast.packedGroup 6 0x4f417f80bc818b0dfc0624325810a423a18ccc5b07e232b400943078d123f1217dc2dd05f6004a182c6f10c8d0bee1bb809885cf2b9c5d98ada85c31c3465042db86be331a121cf0f0d1e090a10cc09b006905364ce8219156500be04280348017002c017814c815700bc055411d801600bc08e42d7801600bc24d40e3801600bc071413f801600bc09f429d805e0a72167c00b005e12aa0d9c02f036504be017800b025d0ae600582b8859b002c01788ca83b700bc00581da81cb002c07242c3805e002c16d42678016099a159c00b005e0d6a106c02f04190abe005802f08a10aae01782e6854f00bc2bf429980163b8a14ac02f00162612136c02f12690966005802f1b5908d601785e2845f00bc00593b08453002c01782c2844f002c0178c30843300bc1a141f1805e002c31941a3801600bc0d141ef805e45e20f5c02f00163cba0eec00b005e49da0d7c02f132d051e017800b0f9104d60178452822300bc502410b805e3d4a077c00b005e3e1206fc00b005e3e9a05bc00b208902b6005802f1fb1028600587f2813b002c3fb409b80162ca2045c00b005e2bda043c00b005e209a042c02f0016208a041c00b005e200203dc00b005e207203cc00b005e020a035c02f0ffd0196017881e80c700bc0314039805e206a01bc02f166100d60178cca80671a1430a80868033035c04581728017021400c800b13e600cc01a803900ca271c190807913ae00dc4ef852300f6270c03589cf064a1e3405f8953118225a4211406b80d6279c11a89da80f7006429183ef00d6279c5ab809d01ea102c6888013027a0c3c1ba87a3139500de00589f300ca271c19080370142270a01bc00b13e601e44eb8065138e0c8403589e7006e00cc01c809b1f1e18344e7878b01be02b203cc00b13e601944e3832100f6277c6fe807880f7002c4f98065138e0c8404d8019016e270c077807b139d03be03589e70c1a002c4f98321006e00cc01c878b1fae037e4a981d317d623046bd842313de0ec43398642816f006403589e70c1a002c4f98321006e00cc01c853b016e273c3c580ad12a6074c5f588c11af6108c4f783b10ce605bc5bc40b7803214ec0358d7f13cd02b600589f3006e00cc5cb409b801627cc3c3895317d6422a032c00b13e6006404d806513ae2d5c4e183230142277c92889da80cb002c4f98065139e006401980390f0a254c4a588c118b2108c03c83b113b6277c2b980ad138614ec27b40ad807201944e7800b13e61e144a58c5913b6006403c89df0ae600d401989531182108c1d8895518120c8c82d810a8137002c4f9801900d6279c04d8317015a270c1938f9f05ba04f44e583a306aa46e42be89da815b002c4f98065139e0c5c3c389551812254c4608019006600d401c842302160ec405f8d4d13b5026e00589f300ca273c01980350072026c4e1832301421e344ef895312aa2304604842302160ec405f801922ea276a04dc019001627cc0198035007203d44eb878512a6252c4608c590846109403c850f076212ec4ef859513b614ec2b9860302221402032c06b13ce083c342814f0136100c1ff8065015a270c19383c92466186451240ad801627cc00c8033006a0c8c05089df0f1214dc4aa8c09021642944ed406580ca275c03589e7029e002c4f98019006600d401c8f9f06220c9c4e180a1196a277c4a5895513b614dc62c8c090ae6143c085810d0b2a02fc0cd84290c05026e03589e70d0a083c33686150f4227aa032c06b13ce1a141078019173e101404d8b908033002c4f989d30032270c191878912aa3024032409b9a6a0fca00cc09b015a271c4e9806b13ce254c4a588c118b2113400f89cf016e278c33c8018816f00cc01c8faa8137002c04d40ad801627cc190800b13e61e1c03589e7006e00cc4a98beb044e074c8458d7b202627ba032c033006a42aa00fc685080a14cc077400b803e277c0058c5900ca01e44eb407ba0d6276a03cc03501bd002e03589e70016273c34083b513be01e44e9883d0016273c03589e7006a2c9481c89c280f320f403589e70016273c3408033006a3d042ad89c71386007c2e689de803f002c4e7806b003e279a005c06513ae08644fb807b082e00d401c800b13be166481f400b815a270c03c85410fce002c4ed40ad843227dc03c806513ae03fc05685950b32276c4ef857320460aba056c03900ca275c01a850f11d62fac03d807900d6279c01b8033016e277c29c8147062a02b205bc03900ca275c01a850f11d6230403d84171dd101e603289d7006600e44e98079016e278a03cc07b00d6279c03c89c30cea04d481b89de826b01ac4f3806513ae00cc01c84c7026a10841d8844b043227dc3d086e513d504d601a88bb18b2037e7d2808480f30c5403289d713a600cc01a80cd021601e441e40b7877e108c45d807998b241e2032c06b13ce00dc0198035007201944f180791efa273c05b89c301be271c18f813513a60efc21188c5108e21c42e68d7b13be2e1c4f74135816e270c06f89c7063e01ac4f380791efa273c03280370066149c60f89ef093a35ec2bc89de81bf02dc035829513cd02de035806713cd01e603589e700ce00244f7806b13ce00c430a85750fce277c019803513863ba446288470b9a0a544e34065816e01943f389de80cb01e405b879300d6279c03389c300ca) (ReplayFast.packedGroup 6 0x159c004800d1822293c025859500b1012e770869f1dbd011e0238ab1007600c428c8ed4808f00ec0068a55009e2acc3c185d7008e2a440188ed500ae00240ef8055156a1c246ac82dd0d92019c51e85a914fe206402580b507620f443148eb312221edc5db8be500820d9c743406785ba3a9c00485410ab60cac34f80b5087a06c202aced5244e00c2028c70f0115012e2eb85951da6373411d861d0061011e01d878300ae013c00680471566138c52a899d009629fc0288a3d089e01541d78ab480ab0b2438484df1ab220fc44c891f127a1b5c5928f1f1e0a07ec3ae818106be02da028c78300ae00ec0068a55009e2acc033832b156a1c2476a9155087e2ada025c4e3001a29540278ab3082e28442098a3c808f00ec3c18aa1008e29fc02b83c30f422ad455b861500a1011e2eb8ed3154200ec0238ab50f06015c0068a55009e2acc4ce870918a208a412c404780762a842eb8ed309c6013c559800d14aa1e0c3409039147a015418880530096113c0ef806d01c2015c16e804706ce0c3c0fa9125012e21a2023c00d14aa3c143d08897156e18540234055a07228f401d800d14aa013c55987830096038402b831f080e0b74185830903be07d41b3912517f63c12025c5d71da628f471b8aa0801b003402a803b0f422adc006804b1da9011e5db8c590f8a39ac283400d8f06015c0398a91009e2ad4023800d0bae0e0470485430a5a00ec0618a7e801b2ad4558800d14fe1e7c53f897d147a2ac40398a910436013c559899d0112246448d8bcd181222240d740898f06015c01d8ab100e62a4453f897d147a02240278ab30012086c4ce87090ad215ac11a820512da0a5401a84bf0bb2010438d8371010900363c1805700e62a4404485690ad6011c0278ab3156a159c4ce84c7001a1f6401d83c30e122a847f189ab0d921b5c14e8a3d0f6e0a541a98915110622fc6cd8b7d184a30d40db83e70235011e3c18057009e2acc55a8073152202242b3821b133a1a6453f83bf021e2ac4263856b0ad200343ec803b0e123f8c36486d7053a1edc14a803906a6245444188bf1b36204c5be8c25084e30d40db83e7008e046e70f809a821f043c3f3924a821f1e3c00640c395421c240a64073818628f47ad80730fce2ac2039c0c3147a25fc34a8ab905ca2ad4196810f023600ec1e180731541046e0618a3d0fb23d6a061c12d156a030c6358a7f025602242b3832921de2f743cd8ab91542046c01d81371b623b6c676413787da131c0278ab301fe1e0c1b380c506f2124c0368315201e226c44f8915110622fc6cd890b040a48246728425054216142cd8020825b03fc0278286818703fc02780c3050e2ad2061c0731542002455c80c3023704ac1e1811a82572ac43f3813681130224548812b025a2ac409bc539249504b60448a9102563d6c51e8c6b14fe04dc3418ab5025a2ae49268aa1078600ec55c8e15121e202c4838d9b170a1bfc0188b1908120d9c8d4413782564342096d0ef025700240448a9115721f9c03987d915622a8401d808915220ca408783c30f421e8c55a8ab7009601b208dcf4114fd043e3c18a7f1032390a02ac055006102260878ab1011228f40278ab304361e0c02b897d14fe0efc08d87d9007604ac55a82fd09ce3b4c62a412b809e04dc559411b811228f44be8a7f0f06015c0878ab1009e2acc17c9129156a3a7c550410f811228f42a387e7224d0226066804f15661e0c0878a7f1c42237c4718bbd16a62224482831500ae334470a8ab71562260c044410f81fe13843bc87d90fce1112027c00d009e030e3ec803a80a3373476a404f801a1f9c558878300ae1eec02880c314aa043c0278a7f1e8a251c405902d00da47ac08d8dcd0c2208e407c87932389013e061804f0259046e30680510186043c52a800d0fce2ac43c1805714fe3d144a3880b205a0c0a087c78300ae00c43848ab50cea0e82028c10f156a19d430687bb001204ac028832d091249fc1728c33100e083c0f484b50236073a0f4c6750c1a002469f8c33100e083c16e84b5061a377476640518cea18340048d3f1866201c194820f029e12d402881ce8257043c55a8675025600c2087c7bb001a1f9c5508ab100121e0c02b8709021e29541648c6914fe04b41d9852e821f1e0c02b870915421eec00687e71da62ac4004862104360ca417a81e9147a043c483896d0b0a010476a8a9106ce0b747778e36821f28f418a81a71c4e2104474909110322a442278cc919ba043c2b48e39102907a63c180570e122a843dd800d0fce3b4c55883b314fe131c154400d8f062aec018837f04862acc00684f9081a159c54881e914aa077c1898f47147a3b8488f8a7e801b2aec1bf8057156200c412180091daa01b401d83e5001a2a8455a822f15223bc451e81a703da16541d18c6b14fe131c1c143a386aa2954467806883db2be43e781ed0fa50e0e6668caa845f015c55d803106fe090c5598ed50076003455a83e515422be40368ab1001226741178a3d1dc229fc51884710b2a07b43e7437f80620e040518ed50075090e6498242812b025404881be86b74d6404341ed83da1cdc0624239827a03e468b41eda56e0e0a091c06512661b6a027c073001208e40f68123009d0ace0d2819f056501f6348859117ce01f21a1c7a9261a2c1a091c12303d90c161eb830485ff))) (q (q (ReplayFast.packedGroup 6 0x1bf403b80331d4e099400c40b583122d7c4f68b1480830354197401180822af400887a30171010600887e3016900460208abd032a00443ee9113157902d60ca8011222501060048abb02ee2ad405a8aa10b2a2ae4384925914fe175c0208a910f0a25344a9894b161635c45de8c171bf22d745db8c5907ea193c38d891d0106045446b811100063f2c1ad8ca509d63c6423a84c882230fd44ce820d11de0442020c0410022161c29b81e709ee0f1c3d08ab70146336474380d682ef1e8c3d08a6b244e2ada060c2dd018216da05ac0b5018b01a405ccbe114d502d60518ab90b6a2af414d804105ba02d418780c504c6036a05ac009157607d410b8cff156901060208375014501060cc8367032a2c545ea84af096601045f08ab8808300442ca81150e96002455d8abd0f0e252c5db87a100822adc55a8fb10c2a083c35f8a550d921b948a18ab2802312dc0bb8011157a06543978069015e29aa051c06914d5004676a80110146036a008c00915760c5c3e387e915722af406d8089096e0aa44a68c1705ba02e405a87470022295430a8193032e375483d8341061e0d4c3d5865f05d6190476b4177856e120a0a9ca4f14d504e69b6846282370adc0cc84b7002504560048317157503b63ed86ef1a5a39a42458eb28143361432781b70142467a056c2dd14aa113c1938e231d4a2a8455a87090c9e4dfc05640c5869203061a88363002d02e616e82b1056a12041a4811b061d02d63a582dd096e08dc05a87470562120489b811b069102d625b820f0e6a03b418740af8fba089424380b90fa61cf40ca40ad836e0d6a034c331015e10bc55e8047129a0da41b5836700122aec60b8cd503a60c5c1aa82ed12ae202c4aa890b12a62d744608df9018a267421b8225156201a41cb8ccf059229540568ab303b202d42ca80c0816b398405a8ab481833edc12240b594aa002455d899d0fae04547f586ff0026193c0fa835b03fe153c26a885d016a0a72056c74b15620d9c0af8fe90d220ec453f88c3098e165420f85eb0fae04d40ad86ff037101a6057838b00122aec18b8355008e253460b82ed02a60cc42178abd086e089455887a506d20dac1b38cd503a6255c40589551216254c4608df9018a26740608a7f015a2954034881702be3fa405b867707aa1d7455a8a910e160772056c047129a0cc4057842f157a10dc1128ab1034e28f40cd800915760c5c1aa8c1705da02fc4a58c59064e06347378aa101c202b428540c1933a346c26382790eba1bfc3eb85951b3e11e401a806b00ca021447a8933094215c468386da815f002455d8047129a305c66a81d3062e0d5417689571016254c5ae888d181e0314198918d07220e3c7848a5505821e9421b80c11566183c0af86e51fd219e43488ab514fe02bc1258332815f054c0bb80af0272213c425807b05ae2eaa060c19b02a60d544ce81d9018209c41998177015e04e4426884f10920274035829d076e1892060c0bf133a21e443b887300ca0a7431283c1076e0ef4548809d14fe030451e853f0095017602e81a8818b2ae419880c481a31d743ab827908e600da056c5030b2a29ac1aa800915760c5c5588ed318f23e742cb894d12ae031460b888d10162ae4068836706d202b43eb86ff04760e5c2ed85dd22b908ee535836900122aec18b8355156231e44a68c1705da02fc0628ab912aa242c5de8f9d05920b1c1c58a550372054480d815b016a2a442f58327098e29fc026853f224106e655c80091576267405b80370bd611e486f40d180122aec18b835505da335416d918d071e403c160807910f2034405783330f4a09c2068c07b109e0214418800915762674068813901de06e4199422f803e2ad2062ca6b0f462af43ed80c50fa21c8421b40c5818a0d9c0048abb0fb629ac18b835518f2255c405838f057608ec36f87a5156d071e1bc82e906f2175c85c837905ba1cb421681c7032608ba154c0091fbd0a564a58c5912a637e43b5822d18ca437a111c2e304450a163068285029e1e02143c5951da638a44c742858cee18341ea8d8d05be3c92130c6c50d824adc2588a2081af13dc27d83d101ae01da123c079235508e611c8bc8848b02dc2f442439f7213ec27b80d501b20f5c30989dc847740ac5b142399d123a0a11ac37d06f6004c39686df16c612bc36183370f6508be8a888f3061d08261048c4900260d3465842298e9e0b5c0bdc38f02f60e5a0fdc41501f214720f6c07910f907a67598e7f0b26057a0e7cd5704e634ea0d5c7a114b904ce0668a4481e306ac0788132836343d41a6416b84c200220a6c155026f132403188d6812302441be8098825b18441d2863e825717741cb411b82c6005a087c0c7019e0862083c7a30075030e2408012816b28f4535831d19c9025e1eb91b881133b7476a8a7880e7014c083406795a62b847b18ae480ab0c6c02a4059864e48cc18540579b721e1a02ac1df17a1013e1228285048d012e1938e96808f0024794400d85ae3c62004c03100122ae4006804707022ac43ec804f0096103403683a31fc1012e02387d900961ed41c0816b02ca1ecc36480091572003452a82c9009e2acc0ef831300aa0d545ad806c8097002455c800d14aa0b2402387d9009e2acc1a9804b0d92077c1898055a1b2226c49f87fc8097013c02387d9070214545ba85310f62) (ReplayFast.packedGroup 6 0x2aec18b8011156201a44ce86c917ce1bbc0a88ab91b7a1c040b3809f165e0b14262803510e6231c0dd839f0d5905be01b8b1c82cf1c2c679402b862e00ac0ec887b1c763edc661847704d9054e16e8dcd1696186430b856d01f24054187413f81ea0b7479b852108164324790830f1bde049c17f81451a2104e607f8b2501c20fea098c19f016a0e4208ecb5100b601241c6822a822f01d45f283d7000b1edc1a991b88007001400183171ece3e0c83282ae81ef1f6c11c40f38302091a056cf6b03d5028e39087db046a1f42049c56717ca002c5484091877e1e142638d4b196e25344a981df03c223044508427027e042c8d6408d8e16068a044cab50033006400881b1012a0224046806914d60b74187819701ee3f241198d370ce2026430b931c811b024417b820f14aa02240048abb1b1a2d2c3c08ab30cc6077c3e887db0119024610a8089002200640d8809500d229ac16e8309032e03dc7e492b51696341498e809881130de40514019814628dc16e83791252398439d801300320c3c0c791dd012100660048abb05ba24a451b873b00261c9c55c83791cc22adc37f81f5041e085432f8a55013215b40c7830906221e344a98df917d6359c00c86cb156500660088ab11e3235ec7a284bb0086071453f4011811200440498ab480230064056801115f9024e05680190a562af40048abb01260c5c3c3895316ba004411040198032002455d80f3022b0c5c3c3894d182e3d9a079c01900122aec53f809300d229ac16e85d7133a036c5598115023a0c3c08b80f2823b0d9c07940db862e1e1c4a988c1129a303c10280da822f002455d8019062e1e1c4aa8c09015a138c07080f5147a113c879916c822b002455d809300d229ac16e8abd062e1e1c4a98b5d0e9607d447c81670c9e363455a40f394fe002455d806914d60b7455e8019062e1e1c4ab880b12a623044a68c17181e175c4ce87a1231a2adc06d88f91565036e1df8af118ea37a4063811d03dd02b60568009157600645508093133a0c5c034878914d625344a58957177a2edc62c880b22ca03cc08a8ab301b607242c586f90fba1edc55e835322d645f41c782270b4605e4285411581e6002455d8317003202b40498aa10f1225345de8957101645944a58c59176e254c5f58c0f00d2138c2eb899d040a00d40f7802909d232fc0a383bf017e113c10e8a7f0156214c2a28a5522d60c9c025804d0262066c07083950a16168c11340f380122aec18b80190f122534607846701b6170c55940db80d229ac75982dd08621f7455e87a1156e39fc372860f0b1a267c09c825d0dce11742db40b58302061428540ad816a0d9c3ee8abd085e0b7405680db133d02b605a87dd157a10bc00c80091576024c08a8789129a305c5de8c0f0bae267407983530f560d84759846702a62acc0568205020a07bc08b41539542061c310846700122aec049878912ae202c4a98b5d1bf225340088ab50e1236140a982c91e763c641cb84bb0336180c5c28c17177a00644ce8a7f0a8a28f466e8e1f0531054e00c80091576024c3c4894d182e138c52a811114fe0f4c26886910482113c2a28d5082231c245da40f3816a1f743db86c9015a39fc11b40ad816a1f7455e842f06e20dbc08a8367015a2aca05ac00915760c5c05a811101e6267a088c367002204443e98abc822302d4088801900122aec3c4894d182e2ef460783670bae26741b78371085e3a347598ab308ce02b408280b90182045e0ed84e8820b10e4067862305dd02b60048abb0032024c5508789129a305c4a98b5d177a138c4ce829503ae021405640b5820a1ed2056c1df015a02d2082c3670022267c3e981048223002455d80930f12254c6fc836700220d4c1c28bf5133e04143ea87b30dfe3a2a082c367157a10bc16e80db9d0e08da062cc171ece2ef460785c301720304274814703b634ec1ae826c8183139408281ee817337a431481e103dd02d6274810509d611d47b380348127031455c4019822a006455e808980221f74034815280332a4400c8ab30f76022406d85870c1e0aa43728e7f129a0d4c7598c17012500660348a6b0f76006455a9227046d00660348a6b016a0d8c0048abb003229fc18b878712a62d745488be11572161c008870918722e141f18aa10a463ce426590f8816b002455d83170f0e25346078a910b0e1edc364862500122aec0348a6b1522161c00c8a7f17c22ae418b878712a62d7416e83b101b61bd40b78b4b0a462ad461d8aa081270bac1eb8b58803300645488093016a02e40608efd046d030629b80b9022216240f38efd01ae1edc30e806914d63acc1b18265057e0f4459e8261096214040e883350e8e2cdc0f980c1137d044603885870dea03ce1b080a2817302e437680b91566162436485370dd62c1c08880d781e6035a088c009157604445b5850082231d040b6841d014502e629b85870172300437e40b9851e08da05ac3d91521024e0088117152100665488011022e2a44142853700122aec2c381e7003229541908787129a303c52a8ab91566373c5a58ab68033028c10786850a6e161c0f3801100323acc1ac83d109a206247319052803300442c3809300321eda049c20f0d0a14dc0f38093099a0dcc301841900b2347c27d4019841e1a1429b81e7050a00442db89630506259410080b506b2)) (q (ReplayFast.packedGroup 6 0x1b943078047129a2ef45ca8e7f0ace2f945488a0109ce25dc1d8868b0c7d002e00182370dca183c023894d182e002455d831700221b1436084b113663fa431f81d305d60d4c5ca87630fd900160088ab100122aec023894d182e000c11b806914d6267404b80050fda015c0ec808900161034548400b83b2106c00540898012000c00887ed046e01a453586ed16821ed40048abb008e253460b809700222ac44ce809280af002455d800300221fb4023894d182e303c18b82eb1b76189a002c0091576011c4a68c17012e001453f8003046e2ef40088ab100d229ac18b86df0112119c76c8eb315221edc2b38be5011a015c00180111562002455d85250a7e3b4c6bc8a3c811b000c11b806914d6097436f81d303be023204bc3170fe902263a5800514fe0044558800915760c5c023894d182e255448589571016000c55e80190f4230244a58c59177a2674136803500ca018c8a1887d11ae23dc52a8089014628f404b809b06e20e1c042818d194e2a82051c1a7035e15c402d409b80222ac40048abb062e011c4a68c1712aa242c4ab880b00062af400c899d006a1d2c53f8097013605bc2e580848137000c55e8047129631645db8011156216743e2876b0e3208bc5504097800608dc55e804712962edc00883f9031a2ad4769871a8113295434b874b008e255c405894d182e002455d831700222ac4175819d03a6069c51e804d011202941c7408980222ac40d38a3d033e000c11b8abd008e254c5ae836f07f206340428ab526fe2a8200cc35f05b60bb43e08fb6800b000c55e87a1046e011c4ab880b12aa242c4a988c1129a2ef4607800915760044558806914d60c5c4ce8017152210343f6874b0dbe02241d883bd000a2f9404b826f0031025e001823700122aec0088ab100d229ac4ce8047129a303c5de895311822af43d0801715220c5c20687ed0dbe02241d8800517ca09743d68d3b2286074c046ca5505a60a42044c0030022002411b899d15762ac4023894d181e2ef44a988c1157a1e8400b8a9100d229ac20687ed0e96255c405895512160c5c314862503c2006490484c11c26240c2f0841f147a2a841f185291c9d006613686d905b60694499837106de351c03c4017a0363b6465d83bf1a962d4413c8af103be042c1368811098e4e2a001c011156201a4535800315721f6c10480a3038d000e0018ab3008e254c6fc894d1256303c0048abb062e00445588069133a081400c8f630d96189c0ec8097002e026c06f803503ee0234380808881bf011c0048abb062e00445588f6312aa242c237409b808e2554485894d182e002455d831700222ac41af8fb705d9023643988c7049e0e74356401780122aec02389531bf2000c55980190d96025c4a68c0f0c4e076418b8f63040a24ac034809b002e023437f8873118e093c23586ac8137000c55980091576011c4a98df900321b2c1168595012e2534607862703b20c5c7b18205125601a4535808b10ea228c127846b12d61ab204bc707194102360018ab300122aec18b8047129a303c10289571016254c6fc8011156226740c2801705b61bfc7ae80348033000c559800915761eec023895710162554485895316ba253460b831700222ac4034899d10a6229400c8ab5011a0a741af82db034a0bb438983970452056c3a9864d026a179a046c019156a26740048abb00222ac418b8047129a305c0018ab30f7601a442988a5156e303c10289551216254c6fc829702ce022c0ba819f040e005c7fc85e5006a056c680401780d20af4535400d83be450c02a82eb02b20a72001c7bb00d229ac00186a70146214c4528ab901121b94307800915760044558800d14aa023400b84c714fe09a43488a911f2e18fa046c6e5008e253460b800915760044558806914d60c5c4ce85670f6e0d4c75982eb05da119c0e9815b02be00d43488279058e469453f4017808e2554485895316ba004455880170bc217ac160819f01160b5c8c14017808e255448589531bf20044558875f011a1d72006c04712ae202c4aa890b12a62d746fc894d182e002455d8011156201a45358317133a205c16480170f6e159c006835f006a131471e808d1e3100361648713072e05ec0d280b70019005e1a98eb3072e119c0d280348007011c4ab880b129631644a98b5d129a305c5de800915760044558806914d60c5c4ce8ab700322ad40bb81650006295440b91c3002e2ae407b87db1bb60f6c548820906a6159c80d8aa105d63ed41d3813103aa037a00bc0091576011c4a98b5d2386253460b88170f76255c4058df900222ac40348a6b062e26743808b2f05923c640fa80e505ba0de425f8247061e05ec00b8cf880072adc00c8ab502ee011c4a68c1700122aec0348a6b062e025c0018ab8812f376c076868b06a6394a001c21b156e006455a8177008e254c5ae8df9129a305c5de800915760c5c0088ab1133a36f43808b2f058a025c548817900061b34262809e8007406c3108317000600d401c885b0136078c1cd8fa282f307d4023894d182e002455d806914d60c5c0db82ef089e0c9c621409782ee002455d806914d60c5c0bc87b706a6025c75941798e02011c4a98b5d1b7a25544858df900222ac44ce856700fa29fc26383eb056617aa0b2c06914d60d8c3db816516b505de023895316ba37e44a6892b0012) (ReplayFast.packedGroup 6 0x1bdc1b2404f8012161c27f8587216209344c5403f864e013a004c075001205dc03a80090a6e41f405f847b013637ea004c5870a6e13dc1e383d120fa0f6475987b700120cac06a80fd00e20b9c01f828d0512133410081b10c060874090811f089226f4052400989ee0f1c1e880091fe601c203ac0750396183c2c3811319260c340ed915a82231e8c17d811114d1072e21b811380ea161c089853b0485044e03a81c10b0e0bcc73f87b70606050c5f3407580ea14ec2c3826b09ee3bb4122858700ea14ec27b82dd1dda09ac1918005040e08040098375007e3acc1e580d50422044a01fc7b7007e072a03ac22300ea161c171830b18220d9458382810f620ca427f85ef05fd0c2e0b6816309fe3bb400242e38b0e10241868eed05c60c2a186c245036217c427d422380ea10342c382f3061a1bd203ac31f00ea161c12f85f106360c0a03ac58700ea0bcc3db40759bce161c17982dd044601d424684ff1fe62cdc25c422385ba01dc141834f03963fcc1118dc48657103411d83431d690ca67768d890d890c8e78081b0848713dc12183d70c6e3ad20b4c4d721ae182c0b490b080e33acc0c882e721c61eda004cff300e205b41b08b37001101c637a841d00e2002218fc58709ee41f418ecff305b10c6e0d883199fe63a82186c08902863bb4185c5ef04590c260b6816305b213fa181c22d05b217ba179c5871d660bcc5ba8d8117f2001217fcff304590bf6564836d14d90bee572836d14e9090612084fa85b300147ab822c85530aa45df87b685630b640c44241848a090427b422384460ac217cceed04890bde2798e2a85eb0c8453142f385e63fcc002822d08fe17ba179c4fb09fe17c423f81b085d319140e98d2885cf1bf4172c07717ca13ec0b687b685c700c437a8e7f27190b7e2b8806b80d623d216cc0310f76052c3da835308f60c5c26991b8858f079c0d842bf82860af46788068857b076c30d86be856f4bec0098207036108be0f3822f056501463888050855f185439982ae82e71afc0eb807681a7050c20e817301a6076c00242b5828608b2159c99f03ce0ac610081b0855f079c35f42a982961ed214dc51f15c90a663d18010852307cc3db427b83e606c213bc0690459056e0ad81ee84e318343398318843b0ea48104041827a010499b408f8f6e023c27f414f843a01a43db861110763aca080c68b04d2032c0a180690c2204b431f80bb091606c2065c68b045a053c110820d025a11946318077094a0b4c080403d85ba37348f5803d13da0bec0ab8b47029e1004065426184c23a32134c6131915099630883cf0c7d093e110824e84c31ecc1068eb284b308343db403d807a01a2127c20d00ed0796066831503ca3682125c18501c22c92123c0fb0309063e0c781a4848b06c4964800484833d5c4129297045908ee29f8c008133026404a822c84731e840a241a5828a1e84005402f834a067c017423795521b2c5524015802a2a6a11ac75708e61d72084c53b021108ce2a2804d0886430426884cd07323acc0e541b38b3206ca057c379015d08be03886e6800b158c002422d8abe0012114d2ed000905060a080048447116c00242218b06001210ec5570009050e0a1800482930524002421588ae0012106c581000908262e08004840f16c400242018b5a00120fbc5ab000907ce2bb800483cf117c00241e38b7a00120eec4550009076e230800483af116400241b38e120962000c001036507460ed8f9281a3009406841cd8a260042087c4a301d904263f4810881771a2c05d40238046043a02cc13d00b102be5f080ae83970b742db41c98c2611b208dc327023502ce30c80b2838f31cc0ac41c58fb60b620ddc31701ad06e618b8166823703d408d404f809a1a1402741b18aba00120d4c5610009055e0ab80048237083c7cf830d0efe04f420590af023614820a7c5650009013e107814f088e013c6b68df0834712d45108749056e0c3a0ccc521094e3204208419781ea0c9c18541398efe186410b861702710656308861301f101be0d383230bd201bc1cb413981f20c3a013c0270271010601380408327009c173418f804e09ea0c4c02704ed061601383fa82c3009c0b04181804e479a0bdc02726f905e6013857a82ef009c934416b804e49ba0b3c02714c105960138ac682b3009c4da414b804e1fb20a2c02715bd04d60138ae2822f009c5454107804e154207bc027155903b60138a9c81cb009c52440df804e1a8a06bc02715b102f60138ad0814b009c34e40a3804e1a8204dc317001502365258529011a2b945f082dd1e722d5c07a8dcd09660eac04d80d5017a41540a285d081370b740e58335061d024e3c3800a811b292c3a5802705ba3ce45ab8dcd075609dc0e691c101aa0dd49aa406d902e02da00ec01d151100c62be8004804f00c403681070007009c0014089a1da0012034c14b000900c60b58005006215f422040578c3a088a023c19f06e20e4201dc023004a0bca008c06d14ed002e01d8ae680132f9406b4005800608dc023894d182e002455d801100d229ac18b800515661b9400587ed23c22e541a98eb305d6122c0e98fe88017000c11b8009157601a4535800515661b943078047129a305c18b800b06a63acc1758555022e074c0af8fe9091649ac7568e8c8017000c11b806914d60014559800b04ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2960fb809983e609ec0eb81db1d6601dc13b8143083902567958fe880834c84000800900820d9c1b8836f05ba0c5c74387891296316404782dd15122a6c2eb8acf077e026404a40a3887209e40f7409995362b3c1df81f70b1e2a6c5788a46812b2a6c555917b005210e403d88f50ade119c759809500ed01060008009011e0c5c5448a9b0d4e1e14567894d12ae0efc6078bbd10160102047c60f0dca08bc0f98291056e075c759404196a210e4020408d83ee01f60f98073806208b40eb81431d661bd2020cacf151226c46a583dd241209cc1364009886e00240d2403183ee09ea004c04100020024018807d159900c60008009153201cc54389ad0bae00c2004c0410002002403ec1f703e601f43db81b1045a3acc1b1833d067e49ac0a481dd042a363400982770c26072406f8b42801300043d0809b001101ce24c8ae4808306940208073030e05aa039c073217e4acc3c2895316ba1e845438b8515a901f615a8be680e7061c020406f8ff20392020c5d7000206943c2894d182e0c5c00487a117422b345438add15323d9c06d4031822a036a004c0a700cd00060018001001202340184001800205da018c001001608e4000c0030002002404c86ef008200c41ea8307011e01f403940318082000404c8009062e1e1c4a68031182e29e492f8cd50d16074c0af84368063002405180410062000404c86ef0f6e01bc60887b1014a08240ab81e3086e13cc36e84d925c2183c36082bd054a0ab43bb868b02f1029611681b102c6096a037c3170f12252c62c806f0f464b3a020c00101321bbc051831700621edc1a98eb307ae13fc05f8d2905d2074c3088613060a1a2c02040a38002026405181870001028e33986ef04ca404c4c0860d050a00c43db89dd05160c240b182e5043e1c7c1168511020619ba04cc0090002052c64981c1086d000600180008127007c52e404f86be0a72000c001009e0264569809b14f20d54049894d182e0bb405f80a30a4a00c427d40a3813629e41aa80090126253460b82ed017e002c04b89571016255448581890e96497c10d8ac9155e3db41aa89b909c600c427d853f1496069c8078ce5014a06741b4859703d9026604c804f0531026600080990a4a0c5c0278031048213ec05f847b0dbe095c3db409980120c5c3c4895710162554485894b18b2253460b804f0002138c018843700de2e8423d90d50f461b7c5348a6f0f6e142c00c809706a603840528bd905da066c0d38c57017e10cc51a406f8f464c2a027c0010012013c04680d4809f01bc04d809312ae202c4aa890b0002002c0048ac91372138c018804f0146292c0d382dd01320d9c7ac80c91d450356292803101460352037c009011a08e4000800900620234051806f0a4a035682c831d09f501be00480010062028c046831709c6013c3c4894d12aa255c60b8c091216202c037925d05ba02641b387a123f6006442b80c986ba0292051c53f047613ec75980d905510266046803101463acc1b183d1047613fc7f98b370131028e01882a9012b050c1a5408d8062103404a814a80df002486a404f80621654116814305520d8475983d1050d00060048001011a01bc005809b14f22b4c1aa8093129a25545c48c171216025c56489b909c600c4051804f149616540d380c9014901be04680010012138c018804f0b2a028c03780e502b202f40088165062a069c1aa90111136227c441890b19ca0bac0f080a480df0024000808d01460c5c3c48957101601bc8698a6480df002418b8001011a1e244ab880b12aa242c018804f086e1654903820901461e8c0378a34814700c482b82f91e5901be8048031034e154c53a84f30dbe0af43db813d01f20d4c5a5839100de0d9c3bd80a2815f373430c8dcd02a6185c1ba837701f24174290408d8662000400484e30062013c2ca820902ae0a4c06a80af15c2002c4dc809b011a2b4c5648a8d196a069c4a6895512ae303c604890b101628242f480a5097a068407982da815f00240008031009e08240ab80d5015e08e206ac031081a098c0a582f70dbe075c75a40af80120c5c0008031009e165427184690f4226b45668785129a25544ab8c171216202c04b8019014a215c82b80d9017e0aa41a98f7a814b17947fc82de809f0c8c11681b10a520c62000c001086e00c4000804f0012335c36f87b706a630441858365129e0a04145832909fe13dc05f8245020e076c092812701aa187459e87630492014c62b8011062e34a2000c031009e000404ac6df0f6e3acc03ac1d7000a01c615f814909e500060d2807515c2002418b8789129a303c5698a8d14122abc56489b912aa242c4a58c59182e138c03882a906a63acc23382ed017e13ec27f81071dda03fc0d880010b2a418c7db8fcb043101d6004804f00e22efc1548eb300ea13ec27f81071dda0b64757848503620ce419e814900d2144404a842d1a6e029413e80a30eed029619382ca80eb002403a83170f12252c07e924280eb041c7f982d909ed01c60a182d909fe13dc06c8106809f00c402780090296097c20487b106162c1a027c009029606242068239056200262c38009038a13c4057828f10b2089460880770dfa05b427f83cf0c6a16e2004c00902120024038804f0dde262a038c7e90b0e14dc0b4404f8012013c7768be10b0e0014858898b02c6) (ReplayFast.packedGroup 6 0x13c0398043002a002420b85d70f0a25344a9894b12ae303c60b8df916ba2edc03e8999062e3d9c0168aa70c9a2ecc003808109aa127c24a829d0f8a3c643ae885d070a4e42003cbb316ba1934405808d00fe0dc43e2817f030605f4058839503d60b2414e885d116607fc00383f6811b2ecc006871b052e1694416829c80fb31645db8c17177a303c48e85c3062e00040e38009082e175c1028f670072044c0f788390bfa32a47da80e8809f01cc02180150012105c2eb8001132a2a5454783170f0e25344a9894b12ae303c6fc8b5d176e202c102891d005a2a5c5d9937f001a0dbc160875d046a0532006c787129a305c6078085001a0d6c43d804f233501ce021801500121c24039807d005a2b2a03ec70f0e12105c2eb8785129a255c6078bbd10161ef43df802d154e26a40dd9165040a3c4c2e180b900720ee47644073800200b454b406794a24d748924043802a1a9c2eb800113622a6c56783170f1203144a640158012105c2eb800100e6140c00a800b15c22a7c5728ad30d96026c8a1878700ce298c4a983c1011a37e45ae851f15b61d5432684d500f9005600480730002010c04c818f002a0c5c3c3894d12a62ef460b8b5d09321e845668ad518720f8c0f2811914890266000800900e6010c20b84990472025410d92b30a0647643d08acd15aa0c5c63c8d39176625344a981d9181e37e45ae82970c4a30e426a83b907ee07fc43288b8808714ac202808d012a063c00a8c79062e25344a98c0f182e37e45f584990f422b3452e82c903be449411581f50086026437f8f190976110c1d88628813319bc33883df02660bba04ac181012a051405e933d02cd02563d08acd22862972046c4050a5602cc34281fa80fb08c426488b711a901ce00485d7000200940398ae115ca1b2c569407b846e2aaa039c0010bae0024012818f062e005424c91ef031e1e244a68bbd17e2305c36485d70dae1b5408281f303de350c0e8405d870a466a012c1a5004a26e454f8ad30136019c3c38d39078207c44a68ca5182e3d9c0604025a17e126420b91ef00ba47643c2894d12a6252c5de8df9176e1d5c3aa891d0582459c18b802480bb071c1098785062e25346078bbd182e08142e185bf1a7618940f78146804b0a54192401191a2037a004c00900220094047817680230174012800b00121e8c046801080bb000401280ed022e03dc05e8161026a002c0ac85d700ba035c3848b8518e2247c36b86d5177a139c0ad84ea80bb0094004800b005a03f2011c02303de3e4a016c61503e6041c051820704020f1406c801306c6050c13189ed0d8e076c0c84025804a0024016805d011e183c00081f3006207dc116926b02c618ba012c025155e00045728a8d0f0a254c004802d00e62b6c30786e516ba01ec93586bf0dfe2e1203dc0250f0a2534004802d182e3fa40e98cd5011e29e2039c001153e2a343c289531bf2253460b808f1bba19e453182c900e637a421c807b0002377433c8a6314f226e42eb8f5103dd01ee26184790ebd01ce0478a790f0a253460b83b1012901760f98e7e805b00940168ae4808b0a8c54f89b9155e10e405a8085053a1892016ca8d15a6000454f80a7087226e42eb80da804b0024012802d008300c40ed818a805b002401286e5005a0dbc1b6837100821a9c2eb80010f0a254c4a589571bf22fac405808f1bba29a45328d8f00f6021c03c8851174a24cc039829106a604443108a710cf2293419082c91ace080c11a83970db6011402e40738c1e1b9437f87090d7e1b04538926b212619c47f4827f02050096016836d008200242eb800100e6299c5378a650f0a25346078bbd004901ce039836705ba3a1c052407386de0db41b8836700021e144a6895312962ef46fc8b5d00fa01cc04c8a6f14d226340618a648133252c62c895316ba37e44a68c17177a303c2eb809901aa26445418a7d03e6028c5428b93062e3d9c2e1811281ab25346078bbd12a602645ae82dd1d0e267c06a93a701471cd439980a301fd03562eb802481870efc084409999b20b7406a8e870c3602641598069040e030a08ac085044e0a743ab41099b1e10e404280f3853a099a039c00114f62a3c94d8b8500e62a5c08387350e66028e103801280fb1e144a68c0f0dfe1c24387808500e6028c06a8a6f131a01f453240a38c2a314c5658a8500fb0efc21c829d197501ce0798a66805b0024016808f01f900b600480a3005a1e144a9894b16ba2edc3d187c514de16540f9810700e64e9a016c0090082028c08481150f0a252c5db87a30f8a01f401641158bae1e144a689531296255c6078bbd1bf22edc40585c3004a264453e916b123a044c18b91648227099c11386d700d704dc3ae40258b860efc5a88cbb1a9610e42b786d7004a01aa084c10918da000494d87c500fb165403e4109800229ec547878512a6252c5ae8bb7170a4a6c3e28a970b2a041e0f9861501fe0f1404c40ff8e6a1ccc00981490352075c3588eb481bf0a7426482270ebd028e00480410e121bfc0518acb0c2a035437040a38012010400080df0e121bfc05180fd8f4600b2051c785129a2ef460780a301aa185454240a38bae0efc0e384e70b86352c0518cba81e72a5c30a80d481bf1c2454b86150dfe035494d40d9960e05ca06ac3c505ba026410382010026098c064c375179d)) (q (ReplayFast.packedGroup 6 0x140c86a894b176e00b43d08acd12a637e456a82051bbe3d744ab880b182e2ef45ff8f6701220aac45a802506e20dbc3e080b710a900964078c410b3e089c11883950bb6139a00fc0070312002424c894d181e314c4aa890b17fe00b400e87a115522b3456a85991ed606ca00ec7a11585002621b8007029600241308007029600240128e8c80130024003818900020c5c8ec801f01ba47bc3c4895710162554485895311822fac4a68c17177a303c24c86cb0daa26b40f28a450032005c00e80ab0125007e0c4809523b20c5c0c4878923de06244aa8c0912a623044a68c17177a303c10d862d21aa1e8400b81af150e007c5224009800e052c00480339d1a0984012c22117cd0026003814b001208841068eb30f6601dc759802d000e062400086c905060c5c3c482dd12960d240128bb706ce3de48ef87c4801300b4003814b0312000401987b906a647bc18b8789129606244a68c170076255c4058c59177a009406e807b008e3e9480d80090f422b7414e8f7b106a031c0744033805a001c0c480010d9247bc012c189062e1e244aa890b1812254c4608df9129a305c5de8c0f012a086c0198417004a00fc92e81af26cd00ce0e1862d09de0cec24c8ed9203630942cc82c2805b001c00a81888013033470f812f1a51001e0038009005900c65048034805b001c5f084368047000494d40098fd207cc66b40078012008c0038041086d00260038023001214ac0fb8dcd032a146a011c023005a0c5c0bb402d8046001c004802d00620c4c0dc402d834a0c5c011c02300160a64003808f034a008e00380090002008c54f8ae5005a00cc3728a790f12254c6fc894d182e2ef44dc85d705220d4c7b382eb03a6057c7f486910762298c2738f5103de01f40214033886e00b60008023153e2abc003802d001100c630786e50d2239040f4402d8f12252c62c895316ba37e44a68c17177a2b944dc84170bae023c0c38ae105362b6c6de8b2f17260b1401682c1059216fc019809f0d921b34148822706a602d40188345215900ce8b381368063298c3c489571016254c5ae894d182e26e42eb8505059a05fc0be80b1072202841a982ef1b420a4405f8a4b17ce15140d6804a805b1e244ab880b129631644a98df9129a2ef411a875d00d613248b288d1016a0a7c042402381fa001c04780fd000e005424c8621030e4acc3c3894d12a6252c5de8c171bf22d745db87a1135a2aa456a891d26fe3d9c13386c900fa0a44091835300fd005600091d8800f002400a80070a5607dc018851b03b6402407c4011880a3ec2003c0070136013c003800b00022b4c5728aaf153e1e144a58c5912a62d746fc894d182e2ef400a80090022008c14a80331e32298c0168b9315b500ce24a84971e2500b601f81e51495008e00a800715a6013c0088a79001600045728aaf153e1e144ab880b12a62d746fc894d182e2ef460789b90012105c2eb802d02ea0dac8b2804514c600cc56d81931b0a073c1aa919b0b86008a022d19d0592017a016c9b9082e175c7b481130daa099a008c00115ca00242eb8a7900162a7c3c28957101625345de8c0f137200441b59165039e0d542e181ef03a100462eb805715b61c340058aaf153e1e144a58c590ed6255c40589531bf2253460b8bbd181e26e420b82d7010a00b402283c11ed2004202bc6ff0c2a136c5318ef50015013e003809b000e00045698ae5002a0cc4353800b153e1e144a68c17177a303c4dc82050b7e170c42980348087459c71e402da2ca0a7468782b8800f03f400a8009000e04d405e80f7008601744b6896f12e624546cd8df9101600b406b864d186a0f8c0fa804f017a00041888315062603940b3804d04660e641d88c9b0c5218940e986c900ae1b1430d8058809f056407b8d9b01ae4dfc09a8c3503ea19341f18915040a23a4441800101da105c2eb80611ece013c03582bb0592059c0378327009a08cc11f83b1250501be03780f6805b00b400a406186de0b040aa875700bf1b5c035405d800203b405e813502b20054004802d01ae01741888315062603940b38545009a03c402f84930b424dfc1fa817b002624944df88a71b95017e00480150622151402680f100c20c4c01681f3123a105c2eb800100be247c3268c3507c607d41ad8233036a326c13d8005011208040348b070c364b1a02fc91d181e305c02f406183e60a4c030871a80bf08141888079010a013c43188d100be0d7c06784c905e2074c0ec81ff186a366c49f875d05760e2411f87c5041601862ca82c70025017601680d700ba16841fa8e0e80bb056401680d7082e175c0398899123e24f461a82dd00ba0dbc160919902aa0d74035405d923a105c2eb808500c21f141b38e870102246c4448f67053a359c3ab805d06b5020604288d103e6105c2eb8205009e017c0a884c9160e01dc3ae84d103ae124416483b106b606dc3144061810a1f04040801101e6018446f8b53009d02067b38bc322c901ce48e8c0f177a305c1028f67009e0b04035893f1b36361403983c10daa1892039c1ef1f6a0a9a035c23500d5013e0458085006e0a746874043800e04d400a8709005a035a003c0150d4e010c039804f000e269455283170f1225344a9894b177a305c6fc8b5d176e24740168acb0b7e4dfc133807d02460d7403fc27917b101f623b80ea800f) (ReplayFast.packedGroup 6 0xdc00a881114c6004454681af1496006c0c68aae803725346078bbd2036007c4248a090da200e44a98b5d12ae166c00d813b0e2e0a845d98d850a0a07f4058809c80372554485894b18b2166c1d38083011600bc46b810b00b5005e4a68c0f001e2b4c57080071592000454f89b900121d2c00d82f514c61b4c00ac94d177a3b644aa890b12a62fac80d805503be018c01c80cd19862f6446b881309ca0472008c953118225345de83bf16a22bc42ec938a801f1e148f78001000e003c8ec801d12aa242c7b58c0912a623044a68c17177a303c004874b0f4226b400885c3002e025c543826d100a06ac0d7818d14890046003894b176e003c008800100121d2c8ec801d0f422b5438d89ad12aa242c7b58c59129a305c5de8c0f15524da41d38ed9012e09b450680e7015900468f78785001a005400487a300221e8453982dd015e08240ab83f1042e0dd418781390a2e3fda008c00f000e25544858f6b129631644a988c1129a305c5de8c0f00121d2c5f887a1155210dc9b4850701c23b641f18017012e2a1c136867d2286297410782550b4d003e8f7800100121d2c006800f062e47643c48957101625544858953118225342cc87bd0f4226b400c8ad4801f003c00680070002004418b8a950f1225546048595004e2904016811b265900460078595000e000418b80110f12255460487a3015e008408d8f8f086900860c280e10c71007e368803080230004057929a801f00342cc90be801b001c86a4009801a05dc00480070296007a006c0070296002400680210dfe000418b878712ae202c4a68bbd0dca1ec42b38b9502e20d4c307800f0312004402387a300664a6c53a898d06ca406c1378281051612b41808747039a0a4c05b915c80431b943d88b9502e2183c36086bf05022dd403b40118f463734536400d801e002435380070312000418b8787129a254c4a58bff181e2ef46fc8bb718a6435401f8011001a0084565901b006a1f1442a871b06e200ec25f808b016e089c068835d17b100d63c3894d177a305c80d89571016254c6fc859d0b3e1f048c6803505820b8411a8122806b022c01a810b20be139a01dc569098a457201ac9f9044e09d41ae812a80430004003818900121a9c007831721aa00fc008800d0f0e25346078c5312aa242c4a58bb712a637e45ff8f5d00961e1c4a98df91eba25346078c5312ae202c4aa890b182e1674021400d862e1e1c4a68c0f18a6255c40589551812252c5db895316ba37e45ff8a95152e00d47ae8205176630e41f180210e361f141b8803b001900862ca859d0b3e148407080f51472069c0d0810d044e00841b78394802343543c3894d181e314c4ab880b12aa242c4a58bb712a6230460b8a9b159e2b5c5d980110a0600647b5871b0056170c71d806504da218c020d14303fd00666ef8c17177a303c2ce85c3002e006471d803704da22d4118862480232a6c3c3894b176e254c5ae82d515561c6c9bf8010807f001c0c48009001e052c01f87090f46007c538403f800e0624004814b0f4629d400fc4f9044208347598d6e80231e1c4aa890b129631644a68c17177a303c16a8aab19563dac76c8e3b02de00fa007c009000e052c0008615003e003c09483170cee19e43c3805312a637e400886ff0066156453a40118dca1b0435f897724d63fa2007cc6d003e002400381890002003c0228011062e1e244aa8c090f4629bc30a82dd005a055c1318735019100b609f824b14810046008801f001e0104016404b8f8a21547b5837106de12fc08a4045800e062400887a3003e003c0168041134a2a948ef8a6f123a1f1416e836706de0c5c3c490ad18a225345ff80e1182e0c3c1078a5900da2152020c00703121e145ff831700821e144a98df91eba25345de8bf112aa242c02287c51ed60dc41b78114808b1e144a98df91eba25345de8bf112ae202c4aa890b182e010e2cf80190f82089c8f840418b3a00ee25f88548023007c007802d0012001c0a58189062e185437f80110f4629bc1e282dd01b208841b1814301121adc3dc40118f0a25345de8bf112aa242c388870f0f7a004436b804080231e144a68bbd17e21ef43df878512ae202c4aa890b129a303c388870f0b8634e4139802f12e9003e016801f00121854003818900022a54008929b006a0c5c3c389531bf200ec364800f055e055c009813f048d00ee6b3803b021d00d64ca8a8f0f0a166448e894d12a625544ab8bff0f8a303c60b8df91216202c42a836f1eba12fc18b808b040a006401b401180022a54016801f0012001c0c4803500221e1201dc25114a10046388870f0dfe26544a9895512ae37e45f5890b1016004453d823d0076172c36b86d50e9e038c01783470bd61f0c0ae839280231854128801114a207d4190806680772554485895311821bfc26391b10b962944028820f023622a47d88a3907c6069c70a8ce90aa615c43e1815d133500d6388870f0dfe265430a8a8f0f0a16644a689550f46303c4858a67006a29ec26d8a5126ba081401d80418daa1d3401fc02f0bd100ee1908d38806b1bfc1e285991b3e154c2b3819b034e036451c836301a500b60048615000e06243d18dcd14e9009615e85ae803f001c86a81888013001c0c482390012001c0a58033086d00263c28317000e062400492b3129a303c6298499003e))) (q (q (ReplayFast.packedGroup 4 0x26e4004800f0dde0c5c3c4894d12a6252c4aa8957177a305c5ae8c591216202c80d83a7004232ac546800514c6470c00a808b102e042c01b846f005100568a590650261001634486ef04d200548a8814f037e10b426784af0eee0014169824e80431e244a58c59074e253460b8bbd2036254c5ae89b90b2a166c00a8a632386022c0438813102e042c01b80ef005232a41dd81f903aa01245cb401f801e061c21b401d8012003c377868b003a1dfc09e863f079a04b405d822103610076004800f0dde032c3458017003640143c08611032a2d1c0cc81410452068c3bb82d3129e096403b401ba00a0b746e68611032a01a400d827702ae0dd48a0401b80661eb401e40179b1a09c409e820901f62f8a00ac6ef0201004600087a1153d003e0d28785129a303c000800f153e001c5648ad315c226e4004874b00220c5c00b8adb1412006c21b801514c6007452582dd031a065c54681f519761aa40c9401d92aa30244a68c17177a03341ab81ae80372a7c4a68c0f137225544858f6b003e20d43688a091296316460b874b155e42b465583a7151a05bc2f4819f034e00bc00a8a4b0e2e298c074804d17661a5c193908d09d900464aa8c09129a305c5de8c0f0002003c54f800715922b4c57089b900121d2c00b8adb0da21e9418b901b1412) (ReplayFast.packedGroup 3 0x303c537898d039e0b6c2e1800e802f1b7c38f8024802b0024002802300271b7c0388013041a01d2009c48105ba3acc1a5834f06ee0974009807703ce0884044401190be0102007c26d0c4a0b3c8328508800b069421b800f0012001400b801a800b0cc400380111586000454c8ae1135a002400786ef1552061c2cc8ad5062e1e247898c51129a252c4aa895707ea0fb460b8bb718b2242c4058a870e360054002808b14ba21d440b8253037a03ba008c011001e002400387a1003e005c00d8a79062e497c00e878906aa1a2c0ab894d22da0b441058c17149633541938e50803f10dc3d08011003e2b6c55780071592)) (q (ReplayFast.packedGroup 2 0xbb406381eb1db209b2006c009000a004c353874b000e0004006836d05fa4b041b7898d14ce0c5c3c48017129a254c4aa895714e2303c5de8c171182242c405901b001e1efc2e18097176600dc136802b0021003e2cc87c300310036004800500261b7c353874b002a003418b87a30f0a255c405894d182e) (q (ReplayFast.packedGroup 1 0x1d8c5ca4001800a0024000800b00260a62000c009000a004c353874b000e000400689b9153e2b245698a790f0a25346078bbd182e0c5c04b8f6706aa) (ReplayFast.packedGroup 0 0xc0048005000223e4009860f0dbe04f415e81db0e4a1b149c480a902be))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115874 : (runProg 6 (evenMask 217) (s2115874,get4 s2115874 0) p2115874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h32 h44 h45 h52 h58 h59 h61 h64 h90 h91 h105 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2115874 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z923 u27 27),Z3982,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1777,Z2482⟩,⟨⟨(R u7 Z297 7),Z3564,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z4105,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1940 70),Z2681⟩,⟨⟨Z528,Z3757,Z528,Z528⟩,(R u91 Z1360 91),(R Z2169 u122 122),Z2807⟩,⟨⟨(R u7 Z703 7),Z3901,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u91 Z1579 91),(R u126 Z2363 126),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3380,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z4004,Z957,Z957⟩,(R Z1821 u44 44),Z2541⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3619,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),(R Z4123 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1977 7),Z2697⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,(R u32 Z1393 32),(R (R Z2222 u105 105) u123 123),Z2834⟩,⟨⟨(R u32 Z751 32),Z3923,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1661 u41 41) u49 49),Z2399,(R u61 (R u57 Z3116 57) 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3434,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z999,Z4025,Z999,Z999⟩,Z1846,(R Z2589 u122 122)⟩,⟨⟨(R u26 Z424 26),Z3656,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u32 Z1172 32),Z4141,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z2022,(R Z2748 u125 125)⟩,⟨⟨Z613,Z3829,Z613,Z613⟩,Z1465,Z2265,Z2854⟩,⟨⟨(R u65 Z824 65),Z3942,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1710,Z2421,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3501,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,Z1895,Z2632⟩,⟨⟨Z474,Z3713,Z474,Z474⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4161,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z2063,Z2782⟩,⟨⟨(R u70 Z664 70),Z3870,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1516 126),(R Z2326 u125 125),Z2886⟩,⟨⟨(R u26 Z863 26),Z3964,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1745,(R (R Z2456 u44 44) u64 64),Z3296⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3992,Z928,Z928⟩,Z1784,Z2486⟩,⟨⟨(R u71 Z303 71),Z3570,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z4109,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1947 70),Z2685⟩,⟨⟨(R Z550 u44 44),Z3761,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2192 u41 41) u44 44),Z2811⟩,⟨⟨(R u71 Z717 71),Z3905,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1592 32),Z2368,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3386,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z976 u52 52),Z4008,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1826,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3629,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4127,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1993 71),(R u61 Z2702 61)⟩,⟨⟨Z572,Z3801,Z572,Z572⟩,(R u91 Z1410 91),Z2253,Z2838⟩,⟨⟨Z761,Z3927,Z761,Z761⟩,(R u65 Z1679 65),(R Z2408 u45 45),(R u126 Z3198 126)⟩⟩,⟨⟨⟨Z163,Z3441,Z163,Z163⟩,⟨Z1003,Z4029,Z1003,Z1003⟩,Z1850,Z2594⟩,⟨⟨(R u26 Z433 26),Z3663,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u32 Z1181 32),Z4146,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z2033,Z2753⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R Z1476 u125 125),Z2269,Z2858⟩,⟨⟨(R u65 Z832 65),Z3946,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1722,Z2427,Z3246⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3509,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4080,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1909 6),(R Z2641 u123 123)⟩,⟨⟨(R Z495 u27 27),Z3719,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u26 Z1286 26),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2786⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1536 32),Z2340,Z2897⟩,⟨⟨Z878,Z3968,Z878,Z878⟩,Z1751,(R (R Z2460 u44 44) u64 64),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z935 91),Z3996,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1795,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z311 71),Z3609,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,(R Z4114 u45 45),Z1105,Z1105⟩,Z1952,Z2689⟩,⟨⟨Z554,Z3775,Z554,Z554⟩,Z1375,Z2201,Z2815⟩,⟨⟨(R u71 Z726 71),Z3915,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R u32 Z1610 32) u64 64),(R u126 Z2374 126),Z3096⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨Z984,Z4014,Z984,Z984⟩,Z1832,Z2570⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3641,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1152 71),(R Z4132 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z2000 71),Z2729⟩,⟨⟨Z577,Z3810,Z577,Z577⟩,Z1428,Z2257,Z2843⟩,⟨⟨(R Z789 u96 96),Z3931,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1693,Z2412,(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z189,Z3472,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4037,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1876 u5 5) u45 45),(R (R Z2617 u49 49) u52 52)⟩,⟨⟨Z443,Z3689,Z443,Z443⟩,⟨Z1196,Z4150,Z1196,Z1196⟩,Z2048,Z2759⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,(R Z1480 u125 125),Z2274,Z2869⟩,⟨⟨Z840,Z3956,Z840,Z840⟩,Z1730,Z2432,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3515,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1063 6),Z4084,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u6 Z1920 6),(R Z2646 u123 123)⟩,⟨⟨(R u91 Z506 91),Z3743,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2156,Z2791⟩,⟨⟨(R u70 Z679 70),Z3885,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1544 32),(R (R Z2354 u45 45) u62 62),Z2903⟩,⟨⟨(R Z896 u90 90),Z3972,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1758,Z2467,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z947,Z4000,Z947,Z947⟩,Z1800,(R u121 Z2529 121)⟩,⟨⟨Z315,Z3615,Z315,Z315⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u7 Z1968 7),Z2693⟩,⟨⟨Z561,Z3782,Z561,Z561⟩,(R u26 Z1389 26),(R (R Z2217 u105 105) u123 123),Z2823⟩,⟨⟨(R u71 Z732 71),Z3919,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1640,Z2388,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z992,Z4021,Z992,Z992⟩,Z1837,Z2580⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,(R Z4136 u45 45),Z1158,Z1158⟩,Z2005,Z2738⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3823,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1457,Z2261,Z2847⟩,⟨⟨(R u1 Z798 1),Z3937,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1701,Z2416,(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3489,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z4041,Z1035,Z1035⟩,Z1886,Z2623⟩,⟨⟨Z460,Z3707,Z460,Z460⟩,⟨(R Z1214 u96 96),Z4155,(R Z1214 u96 96),(R Z1214 u96 96)⟩,Z2059,(R Z2777 u62 62)⟩,⟨⟨(R u6 Z650 6),Z3865,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1486 26),Z2311,(R Z2882 u52 52)⟩,⟨⟨(R u26 Z854 26),Z3960,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1741,Z2437,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨(R u91 Z516 91),Z3750,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1351 91),(R Z2165 u105 105),(R u126 Z2796 126)⟩,⟨⟨(R u7 Z691 7),Z3897,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1573 91),Z2359,Z2909⟩,⟨⟨Z902,Z3978,Z902,Z902⟩,Z1769,Z2472,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z924 u27 27),Z3987,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1778,Z2483⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3566,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z4106,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨Z529,Z3758,Z529,Z529⟩,(R u91 Z1362 91),Z2170,Z2808⟩,⟨⟨(R u7 Z704 7),Z3902,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1584 u96 96),(R u126 Z2365 126),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3382,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4005,Z963,Z963⟩,(R (R Z1823 u44 44) u52 52),Z2560⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3620,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4124,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1978 7),Z2698⟩,⟨⟨Z567,Z3789,Z567,Z567⟩,(R u32 Z1394 32),Z2250,Z2835⟩,⟨⟨Z752,Z3924,Z752,Z752⟩,(R u65 Z1670 65),Z2401,(R u61 (R u57 Z3118 57) 61)⟩⟩,⟨⟨⟨Z141,Z3436,Z141,Z141⟩,⟨Z1000,Z4026,Z1000,Z1000⟩,Z1847,(R Z2591 u122 122)⟩,⟨⟨Z425,Z3658,Z425,Z425⟩,⟨(R u32 Z1174 32),Z4142,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z2023,(R Z2750 u125 125)⟩,⟨⟨Z616,Z3830,Z616,Z616⟩,Z1466,Z2266,Z2855⟩,⟨⟨(R u65 Z826 65),Z3943,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1715,Z2422,Z3231⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3505,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4047,Z1045,Z1045⟩,(R Z1900 u69 69),Z2633⟩,⟨⟨Z478,Z3715,Z478,Z478⟩,⟨(R u121 Z1260 121),Z4162,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2117,Z2783⟩,⟨⟨(R u70 Z667 70),Z3871,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u126 Z1517 126),(R (R Z2327 u105 105) u125 125),Z2890⟩,⟨⟨Z868,Z3965,Z868,Z868⟩,Z1746,(R Z2457 u44 44),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z929 91),Z3993,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1786,Z2487⟩,⟨⟨(R u71 Z308 71),Z3589,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4110,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨(R Z551 u44 44),Z3762,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u91 Z1372 91) u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2812⟩,⟨⟨(R u71 Z720 71),Z3906,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1595 32),(R u126 Z2369 126),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3388,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z977 u52 52),Z4009,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1827,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z368,Z3632,Z368,Z368⟩,⟨(R u71 Z1146 71),Z4128,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1994 71),Z2703⟩,⟨⟨Z574,Z3803,Z574,Z574⟩,(R u91 Z1411 91),Z2254,Z2839⟩,⟨⟨Z772,Z3928,Z772,Z772⟩,(R u65 Z1682 65),Z2409,(R u126 Z3199 126)⟩⟩,⟨⟨⟨Z164,Z3443,Z164,Z164⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,Z1851,Z2613⟩,⟨⟨Z434,Z3665,Z434,Z434⟩,⟨Z1186,Z4147,Z1186,Z1186⟩,Z2034,Z2754⟩,⟨⟨Z625,Z3858,Z625,Z625⟩,(R Z1477 u125 125),Z2270,Z2859⟩,⟨⟨(R u65 Z834 65),Z3951,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1724,Z2429,Z3247⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3510,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1055 u69 69),(R Z4081 u45 45),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1912 6),(R Z2642 u123 123)⟩,⟨⟨(R Z500 u27 27),Z3721,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u126 Z2787 126)⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1537 32),Z2342,Z2899⟩,⟨⟨Z884,Z3969,Z884,Z884⟩,Z1752,(R (R Z2461 u44 44) u64 64),Z3307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,(R Z3997 u45 45),Z937,Z937⟩,Z1797,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z312 71),Z3611,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1958,Z2690⟩,⟨⟨Z556,Z3776,Z556,Z556⟩,(R u32 (R u26 Z1386 26) 32),Z2203,Z2817⟩,⟨⟨(R u71 Z727 71),Z3916,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R u32 Z1611 32) u64 64),Z2377,Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1833,Z2571⟩,⟨⟨(R u65 Z396 65),Z3642,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),(R Z4133 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z2002 71),Z2730⟩,⟨⟨Z578,Z3816,Z578,Z578⟩,(R Z1449 u25 25),Z2258,Z2844⟩,⟨⟨(R Z790 u96 96),Z3932,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1696,Z2413,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z190,Z3477,Z190,Z190⟩,⟨(R Z1028 u5 5),Z4038,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R Z1878 u5 5) u45 45),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨Z448,Z3690,Z448,Z448⟩,⟨Z1202,Z4152,Z1202,Z1202⟩,Z2049,Z2760⟩,⟨⟨(R u6 Z644 6),Z3862,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2275,Z2875⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1731,Z2433,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3517,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4085,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨Z507,Z3745,Z507,Z507⟩,(R (R u26 Z1295 26) u58 58),Z2158,Z2792⟩,⟨⟨Z682,Z3886,Z682,Z682⟩,(R Z1560 u27 27),Z2356,Z2906⟩,⟨⟨(R Z897 u90 90),Z3973,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1760,Z2468,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z951,Z4001,Z951,Z951⟩,Z1803,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3616,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u7 Z1971 7),Z2694⟩,⟨⟨Z562,Z3783,Z562,Z562⟩,(R u26 Z1390 26),(R (R Z2219 u105 105) u123 123),Z2824⟩,⟨⟨Z739,Z3920,Z739,Z739⟩,(R u1 Z1644 1),Z2389,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z993,Z4022,Z993,Z993⟩,Z1839,Z2583⟩,⟨⟨(R u65 Z411 65),Z3652,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1163,(R Z4137 u45 45),Z1163,Z1163⟩,Z2011,Z2739⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3826,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,Z1459,Z2262,Z2849⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1704,Z2418,Z3211⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3491,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1037,Z4042,Z1037,Z1037⟩,Z1889,Z2624⟩,⟨⟨(R Z468 u90 90),Z3708,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R Z1215 u96 96),Z4157,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z2060,(R Z2778 u62 62)⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1487 26),Z2317,(R Z2883 u64 64)⟩,⟨⟨(R u26 Z856 26),(R Z3961 u45 45),(R u26 Z856 26),(R u26 Z856 26)⟩,Z1742,Z2439,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3545,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z4102,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1926,Z2678⟩,⟨⟨(R u91 Z519 91),Z3752,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1353 91),(R (R Z2166 u105 105) u122 122),(R u126 Z2797 126)⟩,⟨⟨(R u7 Z694 7),Z3898,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1575,Z2360,Z2910⟩,⟨⟨Z905,Z3979,Z905,Z905⟩,Z1773,Z2473,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3988,Z925,Z925⟩,Z1780,Z2484⟩,⟨⟨(R u71 Z301 71),Z3568,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),Z4107,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1944 70),Z2683⟩,⟨⟨Z530,Z3759,Z530,Z530⟩,(R u91 Z1365 91),Z2188,Z2809⟩,⟨⟨(R u7 Z706 7),Z3903,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1589 32),Z2366,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3384,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z973 u52 52),Z4006,(R Z973 u52 52),(R Z973 u52 52)⟩,(R (R Z1824 u44 44) u52 52),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3623,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4125,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1988 71),Z2699⟩,⟨⟨Z568,Z3791,Z568,Z568⟩,Z1395,Z2251,Z2836⟩,⟨⟨(R u32 Z755 32),Z3925,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u65 Z1673 65),(R Z2404 u45 45),(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨Z161,Z3437,Z161,Z161⟩,⟨Z1001,Z4027,Z1001,Z1001⟩,Z1848,(R Z2592 u122 122)⟩,⟨⟨Z428,Z3660,Z428,Z428⟩,⟨Z1176,Z4143,Z1176,Z1176⟩,Z2025,(R Z2751 u125 125)⟩,⟨⟨Z618,Z3831,Z618,Z618⟩,Z1468,Z2267,Z2856⟩,⟨⟨(R u65 Z828 65),Z3944,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1716,Z2424,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3506,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,(R Z1901 u69 69),Z2636⟩,⟨⟨Z481,Z3716,Z481,Z481⟩,⟨(R u121 Z1261 121),Z4164,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2135,(R u126 Z2784 126)⟩,⟨⟨(R u70 Z668 70),Z3872,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1528 u90 90) u96 96),(R (R Z2328 u105 105) u125 125),Z2891⟩,⟨⟨Z872,Z3966,Z872,Z872⟩,Z1748,(R (R Z2458 u44 44) u64 64),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3994,Z931,Z931⟩,Z1789,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z309 71),Z3591,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z4112,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1950 70),Z2687⟩,⟨⟨(R Z552 u44 44),Z3763,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2813⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1601 32),(R u126 Z2371 126),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3390,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4010,Z979,Z979⟩,Z1828,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4129,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1997 71),(R Z2723 u49 49)⟩,⟨⟨Z575,Z3805,Z575,Z575⟩,Z1421,Z2255,Z2840⟩,⟨⟨Z778,Z3929,Z778,Z778⟩,(R u65 Z1685 65),Z2410,(R u126 Z3200 126)⟩⟩,⟨⟨⟨Z187,Z3445,Z187,Z187⟩,⟨Z1005,Z4034,Z1005,Z1005⟩,Z1852,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u26 Z437 26),Z3670,(R u26 Z437 26),(R u26 Z437 26)⟩,⟨Z1190,Z4148,Z1190,Z1190⟩,Z2042,Z2756⟩,⟨⟨(R Z627 u69 69),Z3859,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),Z2271,Z2862⟩,⟨⟨(R u65 Z835 65),Z3952,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1725,Z2430,Z3257⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3512,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1056 u69 69),Z4082,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1915 6),(R Z2644 u123 123)⟩,⟨⟨(R u91 Z503 91),Z3722,(R u91 Z503 91),(R u91 Z503 91)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R (R Z2143 u44 44) u58 58),(R u126 Z2788 126)⟩,⟨⟨(R u70 Z676 70),Z3883,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1538 32),(R (R Z2352 u45 45) u62 62),Z2900⟩,⟨⟨(R Z892 u90 90),Z3970,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1754,Z2462,(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z939 91),(R Z3998 u45 45),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1798,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z313 71),Z3613,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u7 Z1965 7),Z2691⟩,⟨⟨Z557,Z3778,Z557,Z557⟩,(R u32 (R u26 Z1387 26) 32),Z2205,Z2818⟩,⟨⟨(R u71 Z729 71),Z3917,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R u32 Z1612 32) u64 64),Z2382,Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3422,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,Z4018,Z987,Z987⟩,Z1835,Z2573⟩,⟨⟨(R u65 Z399 65),Z3644,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),(R Z4134 u45 45),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z2003 71),Z2732⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,Z1455,Z2259,Z2845⟩,⟨⟨Z792,Z3933,Z792,Z792⟩,Z1698,Z2414,(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3479,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1032,(R Z4039 u45 45),Z1032,Z1032⟩,Z1880,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z451,Z3691,Z451,Z451⟩,⟨(R Z1210 u96 96),Z4153,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z2051,Z2765⟩,⟨⟨(R u6 Z647 6),Z3863,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 (R u26 Z1482 26) 32),Z2304,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u26 Z847 26),Z3958,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1733,Z2434,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3519,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z4086,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R u91 Z510 91),Z3746,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1349 91),Z2161,(R u126 Z2793 126)⟩,⟨⟨Z686,Z3895,Z686,Z686⟩,(R u91 Z1571 91),Z2357,Z2907⟩,⟨⟨Z898,Z3974,Z898,Z898⟩,Z1763,Z2469,Z3320⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3376,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4002,Z952,Z952⟩,Z1812,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3617,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z4120,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1973 7),Z2695⟩,⟨⟨Z563,Z3784,Z563,Z563⟩,(R u26 Z1391 26),(R (R Z2220 u105 105) u123 123),Z2832⟩,⟨⟨Z746,(R Z3921 u45 45),Z746,Z746⟩,(R u1 Z1647 1),Z2390,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3432,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z995,(R Z4023 u45 45),Z995,Z995⟩,Z1841,Z2586⟩,⟨⟨(R Z417 u105 105),Z3653,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u32 Z1168 32),(R Z4139 u45 45),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z2016,Z2745⟩,⟨⟨Z607,Z3827,Z607,Z607⟩,Z1460,Z2263,Z2850⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3940,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1705,Z2419,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3498,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z4043,Z1039,Z1039⟩,Z1890,Z2626⟩,⟨⟨(R Z472 u90 90),Z3710,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4158,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z2061,Z2780⟩,⟨⟨(R u6 Z653 6),Z3867,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2323 u105 105) u125 125),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z858,(R Z3962 u45 45),Z858,Z858⟩,Z1743,Z2444,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3550,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z4103,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1935 70),Z2679⟩,⟨⟨Z522,Z3754,Z522,Z522⟩,(R u91 Z1354 91),(R (R Z2167 u105 105) u122 122),Z2802⟩,⟨⟨(R u7 Z695 7),Z3899,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1576,(R u126 Z2361 126),Z2911⟩,⟨⟨Z911,Z3980,Z911,Z911⟩,Z1774,Z2477,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z926 91),Z3991,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1783,Z2485⟩,⟨⟨(R u71 Z302 71),Z3569,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),Z4108,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1946 70),Z2684⟩,⟨⟨(R Z549 u44 44),Z3760,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R u91 Z1370 91) u123 123),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2810⟩,⟨⟨(R u71 Z714 71),Z3904,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1590 32),(R u126 Z2367 126),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3385,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z975 u52 52),Z4007,(R Z975 u52 52),(R Z975 u52 52)⟩,(R (R Z1825 u44 44) u52 52),(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3625,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z4126,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨Z569,Z3792,Z569,Z569⟩,(R u91 Z1409 91),Z2252,Z2837⟩,⟨⟨(R u32 Z758 32),Z3926,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u65 Z1676 65),(R Z2406 u45 45),(R (R u61 (R Z3129 u45 45) 61) u62 62)⟩⟩,⟨⟨⟨Z162,Z3439,Z162,Z162⟩,⟨Z1002,Z4028,Z1002,Z1002⟩,Z1849,(R Z2593 u122 122)⟩,⟨⟨(R u26 Z431 26),Z3661,(R u26 Z431 26),(R u26 Z431 26)⟩,⟨(R u32 Z1178 32),Z4144,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z2028,(R Z2752 u125 125)⟩,⟨⟨Z619,Z3832,Z619,Z619⟩,Z1471,Z2268,Z2857⟩,⟨⟨(R u65 Z830 65),Z3945,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1721,Z2425,Z3245⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3508,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1905,Z2639⟩,⟨⟨Z487,Z3718,Z487,Z487⟩,⟨(R u26 Z1283 26),Z4166,(R u26 Z1283 26),(R u26 Z1283 26)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2785⟩,⟨⟨(R u70 Z670 70),Z3875,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,Z2329,Z2896⟩,⟨⟨Z875,Z3967,Z875,Z875⟩,Z1749,(R Z2459 u64 64),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z933 91),Z3995,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1794,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z310 71),Z3593,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z4113,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1951 70),Z2688⟩,⟨⟨(R Z553 u44 44),Z3764,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2195 u44 44) u59 59),Z2814⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R u32 Z1609 32) u64 64),(R u126 Z2372 126),Z3095⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3410,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z981,Z4013,Z981,Z981⟩,Z1830,Z2568⟩,⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4131,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1999 71),Z2727⟩,⟨⟨Z576,Z3808,Z576,Z576⟩,(R (R Z1427 u90 90) u96 96),Z2256,Z2841⟩,⟨⟨(R Z786 u96 96),Z3930,(R Z786 u96 96),(R Z786 u96 96)⟩,(R Z1687 u105 105),Z2411,(R u126 Z3204 126)⟩⟩,⟨⟨⟨Z188,Z3446,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4036,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1874 u5 5) u45 45),(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u26 Z440 26),Z3675,(R u26 Z440 26),(R u26 Z440 26)⟩,⟨Z1193,Z4149,Z1193,Z1193⟩,Z2043,Z2757⟩,⟨⟨(R Z628 u69 69),Z3860,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1479 u125 125),Z2272,Z2863⟩,⟨⟨(R u65 Z837 65),Z3955,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1727,Z2431,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3514,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4083,Z1057,Z1057⟩,(R u6 Z1918 6),(R Z2645 u123 123)⟩,⟨⟨Z504,Z3724,Z504,Z504⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2154,(R u126 Z2790 126)⟩,⟨⟨(R u70 Z677 70),Z3884,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1543 32),(R (R Z2353 u45 45) u62 62),Z2902⟩,⟨⟨(R Z895 u90 90),Z3971,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1757,Z2464,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z942 91),Z3999,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1799,(R u121 Z2528 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3614,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u7 Z1967 7),Z2692⟩,⟨⟨Z560,Z3780,Z560,Z560⟩,(R u32 (R u26 Z1388 26) 32),Z2214,Z2819⟩,⟨⟨(R u71 Z730 71),Z3918,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R u32 Z1613 32) u64 64),Z2387,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z4020,Z988,Z988⟩,Z1836,Z2579⟩,⟨⟨(R u65 Z402 65),Z3645,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1156 71),(R Z4135 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z2004 71),Z2736⟩,⟨⟨Z580,Z3820,Z580,Z580⟩,Z1456,Z2260,Z2846⟩,⟨⟨(R u1 Z795 1),Z3934,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1699,Z2415,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3488,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1034,Z4040,Z1034,Z1034⟩,Z1883,Z2621⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,⟨(R Z1213 u96 96),Z4154,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z2054,Z2766⟩,⟨⟨(R u6 Z648 6),Z3864,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1483 32),Z2306,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z849,Z3959,Z849,Z849⟩,Z1736,Z2435,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3521,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z4087,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨(R u91 Z512 91),Z3749,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1350 91),(R (R Z2164 u105 105) u122 122),(R u126 Z2794 126)⟩,⟨⟨(R u7 Z688 7),Z3896,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1572 91),(R u126 Z2358 126),Z2908⟩,⟨⟨Z899,Z3977,Z899,Z899⟩,Z1768,Z2471,Z3321⟩⟩⟩,⟨⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨Z954,Z4003,Z954,Z954⟩,(R (R Z1820 u44 44) u52 52),Z2537⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3618,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),Z4122,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1976 7),Z2696⟩,⟨⟨Z564,Z3786,Z564,Z564⟩,(R u32 Z1392 32),(R Z2221 u123 123),Z2833⟩,⟨⟨(R u32 Z749 32),(R Z3922 u45 45),(R u32 Z749 32),(R u32 Z749 32)⟩,(R u1 Z1653 1),Z2392,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3433,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z998,Z4024,Z998,Z998⟩,Z1842,(R Z2588 u122 122)⟩,⟨⟨Z421,Z3654,Z421,Z421⟩,⟨Z1170,Z4140,Z1170,Z1170⟩,Z2019,(R Z2747 u125 125)⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,Z1462,Z2264,Z2853⟩,⟨⟨(R u65 Z821 65),Z3941,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1707,Z2420,(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3500,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4044,Z1041,Z1041⟩,Z1892,Z2627⟩,⟨⟨(R Z473 u90 90),Z3712,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4159,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z2062,(R u126 Z2781 126)⟩,⟨⟨(R u70 Z661 70),Z3868,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 (R u26 Z1493 26) 32),(R (R Z2325 u105 105) u125 125),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u26 Z860 26),Z3963,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1744,Z2450,Z3295⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3563,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),(R Z4104 u45 45),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨Z527,Z3756,Z527,Z527⟩,(R u91 Z1356 91),(R (R Z2168 u105 105) u122 122),Z2806⟩,⟨⟨(R u7 Z701 7),Z3900,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1578 91),Z2362,(R u121 Z2943 121)⟩,⟨⟨(R Z919 u27 27),Z3981,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1775,Z2478,Z3327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115874 ok2115874)
