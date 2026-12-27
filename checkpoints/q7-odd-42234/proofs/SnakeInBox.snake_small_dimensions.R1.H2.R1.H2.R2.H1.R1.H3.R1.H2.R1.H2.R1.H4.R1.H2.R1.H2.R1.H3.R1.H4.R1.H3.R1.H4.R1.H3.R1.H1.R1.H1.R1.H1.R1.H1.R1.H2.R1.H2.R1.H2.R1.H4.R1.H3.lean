import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s2442683 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3358995) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 14227767313) (lf 125906229502117) (lf 125906229502117)) (lf 105015844126878) (lf 193520355377184)) (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 116561655005256) (lf 7315234859) (lf 7315234859)) (lf 963880284776317062) (lf 13355938164155175485482)) (node (node (lf 5838725143) (lf 3408231) (lf 5838725143) (lf 5838725143)) (lf 31339638579221) (lf 6375989323) (lf 8523735119)) (node (node (lf 4228128799) (lf 12482723845) (lf 4228128799) (lf 4228128799)) (lf 94902964506261946789871642) (lf 136903762026697) (lf 141304224653501))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 92370185240710) (lf 17046683665) (lf 92370185240710) (lf 92370185240710)) (lf 4765294659) (lf 1603336999258325028)) (node (node (lf 1187977) (lf 3342661) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (lf 128107668971721) (lf 59930565189709)) (node (node (lf 119309428007061) (lf 3408241) (lf 119309428007061) (lf 119309428007061)) (lf 103366241058964) (lf 62127843434573) (lf 62129856946257)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 4094124085) (lf 14698504347) (lf 141304358756543))) (node (node (node (lf 1122313) (lf 3457321) (lf 1122313) (lf 1122313)) (node (lf 101716705222821) (lf 102265856147496) (lf 101716705222821) (lf 101716705222821)) (lf 55531042021443) (lf 196819964149830)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 136354743648356) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825639465) (lf 1745091) (lf 141303419347121)) (node (node (lf 2617548835) (lf 12482723847) (lf 2617548835) (lf 2617548835)) (lf 95509714816837451367415836) (lf 8389304397) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 3473717) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994736874783114616866) (lf 125356405981236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670170696942895236) (lf 1117024664621449416)) (node (node (lf 117108525703317) (lf 3391835) (lf 117108525703317) (lf 117108525703317)) (lf 7583703081) (lf 630853) (lf 9298240007367613317292)) (node (node (lf 237595) (lf 3473791) (lf 237595) (lf 237595)) (lf 8120639529) (lf 188022797295686) (lf 25233924152)) (node (node (lf 55528357404707) (lf 16643981319) (lf 55528357404707) (lf 55528357404707)) (lf 4228341791) (lf 69825364418639) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 14630469649) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139650795946142) (lf 6778806307)) (node (node (lf 1302663) (lf 3473729) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 128656283091016) (lf 4094009381) (lf 4094009381)) (lf 40136939708425) (lf 131407411765419)) (node (node (lf 963853893275631750) (lf 3539303) (lf 963853893275631750) (lf 963853893275631750)) (lf 31339638464533) (lf 7449862223) (lf 132507192090831)) (node (node (lf 6375596059) (lf 14227767301) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 1117012018962530504) (lf 16980476092))) (node (node (node (lf 1220741) (lf 3490079) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 102264782405656) (lf 26940786663461) (lf 26940786663461)) (lf 6644359235) (lf 130307766132901)) (node (node (lf 1204243) (lf 3293511) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 131955757547606) (lf 3288719403) (lf 3288719403)) (lf 8560226109437932765320) (lf 68727060930661)) (node (node (lf 7969822190145161576596) (lf 3506545) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3825524759) (lf 5436448841) (lf 1657386792662171728)) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (lf 33539064504365) (lf 1024091) (lf 140754602934462))) (node (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042086981) (lf 196819963920422)) (node (node (lf 46732801122323) (lf 3375445) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 3187075) (lf 102814874558611) (lf 102814874558611)) (lf 466969) (lf 1761427) (lf 141303419117745)) (node (node (lf 2886000675) (lf 14227767303) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 6376087639) (lf 3260675))) (node (node (node (lf 1286277) (lf 3408183) (lf 1286277) (lf 1286277)) (node (lf 129204227498147) (lf 138550545711156) (lf 129204227498147) (lf 129204227498147)) (lf 43435608825923) (lf 1117024664621220008)) (node (node (lf 7822122132367603810436) (lf 3408225) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 13758980293) (lf 62129856929871)) (node (node (lf 237589) (lf 1089543) (lf 237589) (lf 237589)) (lf 136901614280873) (lf 1540282755446259734) (lf 141303956185273)) (node (node (lf 55528894308389) (lf 17046683655) (lf 55528894308389) (lf 55528894308389)) (lf 1040447) (lf 140202699612319) (lf 3178765)))) (node (node (node (node (lf 1335431) (lf 3211543) (lf 1335431) (lf 1335431)) (node (lf 3154452519) (lf 15704342545) (lf 3154452519) (lf 3154452519)) (lf 4094107697) (lf 7181459523)) (node (node (lf 1695903) (lf 3391811) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 139651399532616) (lf 11879686315) (lf 11879686315)) (lf 1477224663142137864) (lf 129758144315562)) (node (node (lf 13745439023113) (lf 3457387) (lf 13745439023113) (lf 13745439023113)) (lf 11363446580124630417428) (lf 16040730831) (lf 140203773485263)) (node (node (lf 86441664369572614550798358) (lf 14630469637) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399583387) (lf 1794139) (lf 210015244632158))) (node (node (node (lf 73735) (lf 3178789) (lf 73735) (lf 73735)) (node (lf 89462576903014139050622984) (lf 119856968712216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1614019) (lf 129757943210148)) (node (node (lf 1812127763) (lf 3424585) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 125358956118106) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 68726792429645)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 4228177943) (lf 101553901283135817486237712) (lf 1657386792527724592)) (node (node (lf 270367) (lf 1105937) (lf 270367) (lf 270367)) (lf 68723570860061) (lf 6107602973) (lf 141304359002353))) (node (node (node (lf 7379454313395251101828) (lf 3457325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125907840311491) (lf 132506789388457)) (node (node (lf 46732801187861) (lf 3490133) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173263995074) (lf 132507057823917)) (node (node (lf 120409073868947) (lf 3416479) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 5704818709) (lf 9445818464107209818288)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 6376054863) (lf 3350935))) (node (node (node (lf 1679517) (lf 3522871) (lf 1679517) (lf 1679517)) (node (lf 129205167055019) (lf 117660227125306) (lf 129205167055019) (lf 129205167055019)) (lf 5302198343) (lf 59930565173291)) (node (node (lf 1677910035) (lf 3514795) (lf 1677910035) (lf 1677910035)) (lf 3557187619) (lf 15906480325) (lf 7584210991)) (node (node (lf 12684861595) (lf 1089553) (lf 12684861595) (lf 12684861595)) (lf 136351858458792) (lf 14430036119) (lf 140754200363192)) (node (node (lf 99517145063587) (lf 11274616849) (lf 99517145063587) (lf 99517145063587)) (lf 4228341791) (lf 1004422578034032798) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3408153) (lf 1597603) (lf 1597603)) (node (lf 3154436131) (lf 16643981329) (lf 3154436131) (lf 3154436131)) (lf 1441185969645944864) (lf 55531981545509)) (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 68727060930667)) (node (node (lf 10330428900450345598984) (lf 3244399) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 103915996881045) (lf 14966972615) (lf 1080995317913600174)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 1558297154224209946) (lf 1720444884026638398))) (node (node (node (lf 1122439) (lf 3326245) (lf 1122439) (lf 1122439)) (node (lf 10920724719606218129416) (lf 136349643374616) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 1613893) (lf 7449894983)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 138553095848026) (lf 7449468967) (lf 7449468967)) (lf 58829979607107) (lf 110016824868412175078228012)) (node (node (lf 50029859659795) (lf 3252619) (lf 50029859659795) (lf 50029859659795)) (lf 1396149973103722518) (lf 1080978823360118928) (lf 141303419363561)) (node (node (lf 88521290514576) (lf 11274616839) (lf 88521290514576) (lf 88521290514576)) (lf 8389107757) (lf 1024085) (lf 141304291885296))) (node (node (node (lf 368645) (lf 3309873) (lf 368645) (lf 368645)) (node (lf 58827831877675) (lf 109963242962996) (lf 58827831877675) (lf 58827831877675)) (lf 125908377215173) (lf 136905372803273)) (node (node (lf 99516071190675) (lf 3424599) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703087) (lf 139654889193596) (lf 7583703087) (lf 7583703087)) (lf 630859) (lf 139104127590573)) (node (node (lf 1286173) (lf 3359103) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 14295802005) (lf 24831082546)) (node (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 1135011022027194524) (lf 8523603999) (lf 3514795))) (node (node (node (lf 385041) (lf 3473723) (lf 385041) (lf 385041)) (node (lf 1053944579064430763) (lf 131953878499386) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5839118407) (lf 13355938164705535475754)) (node (node (lf 5838675991) (lf 3457381) (lf 5838675991) (lf 5838675991)) (lf 417811) (lf 5436465223) (lf 7449960527)) (node (node (lf 846764701413228692) (lf 11274616837) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638710399027) (lf 119311441764505) (lf 1153058409375531192)) (node (node (lf 125906229436579) (lf 12482723857) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 778321) (lf 3244303))))) (node (node (node (node (node (lf 286739) (lf 3391763) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 14228267092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139650796044462) (lf 827491)) (node (node (lf 1302673) (lf 3375425) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 117661166649416) (lf 3288703013) (lf 3288703013)) (lf 963883583311200390) (lf 131407546245323)) (node (node (lf 84023517438318590189256710) (lf 3424615) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661834789) (lf 7449731147) (lf 8523735087)) (node (node (lf 6375612447) (lf 12483338298) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 119311307448473) (lf 17181941996))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 95668787273862) (lf 17046839422) (lf 95668787273862) (lf 95668787273862)) (lf 5033730115) (lf 13134568224772871192612)) (node (node (lf 1319057) (lf 3162439) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 119861129461846) (lf 15906349229) (lf 15906349229)) (lf 128107132035209) (lf 59930565189677)) (node (node (lf 119309428072601) (lf 3441009) (lf 119309428072601) (lf 119309428072601)) (lf 846777897163456660) (lf 5436465225) (lf 62129856946225)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 4094124077) (lf 122060489179290) (lf 140203773386943))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 196819964149798)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040468655) (lf 138553766936676) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 139104127639781)) (node (node (lf 10404369013426501156891) (lf 3473785) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825639449) (lf 1745043) (lf 141303419314385)) (node (node (lf 2885984291) (lf 12483354682) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 8389304349) (lf 3195139))) (node (node (node (lf 1286289) (lf 3506485) (lf 1286289) (lf 1286289)) (node (lf 10994736881380318609451) (lf 128654940913716) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 8412670172895966150788) (lf 1117024664621449384)) (node (node (lf 117110136316053) (lf 3342685) (lf 117110136316053) (lf 117110136316053)) (lf 91882494582086001678942224) (lf 7315497029) (lf 1957999)) (node (node (lf 2214830101) (lf 3506559) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 188022797295638) (lf 25233924152)) (node (node (lf 55528894275619) (lf 16644104312) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 69825364418591) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 4228358193) (lf 876643)) (node (node (lf 1433735) (lf 3506497) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 131954818023496) (lf 7315234853) (lf 7315234853)) (lf 1477224663142154308) (lf 130857723322570)) (node (node (lf 963857191810515078) (lf 3359083) (lf 963857191810515078) (lf 963857191810515078)) (lf 33538661720085) (lf 14027448523) (lf 132507192090799)) (node (node (lf 4228112407) (lf 14228168788) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 977398781112287384) (lf 140754468831420))) (node (node (node (lf 1351813) (lf 3391779) (lf 1351813) (lf 1351813)) (node (lf 22542605918217) (lf 109961363914776) (lf 22542605918217) (lf 22542605918217)) (lf 11880144576919061954627) (lf 128108474179749)) (node (node (lf 1543675923) (lf 3342663) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 136353804124246) (lf 3288719399) (lf 3288719399)) (lf 8560262138234951729288) (lf 62129722662989)) (node (node (lf 7969822186296669536392) (lf 3539313) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4228276263) (lf 62127843418185) (lf 1657386792662171696)) (node (node (lf 2214846493) (lf 17046741118) (lf 2214846493) (lf 2214846493)) (lf 33539064504349) (lf 745501) (lf 1153061708313116862))) (node (node (node (lf 110512261243017) (lf 3260715) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 97926090784102505085681668) (lf 1612349146315407398)) (node (node (lf 29139004497941) (lf 3391829) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 139104127639725)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 991289) (lf 1794243) (lf 9445818464107210014928)) (node (node (lf 3422871587) (lf 14228185172) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 6376087631) (lf 3293443))) (node (node (node (lf 1417349) (lf 3424567) (lf 1417349) (lf 1417349)) (node (lf 129205167038635) (lf 139650057355316) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 1925227)) (node (node (lf 7822230218758660702340) (lf 3440993) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1080961229026328720) (lf 15906480331) (lf 62129856929839)) (node (node (lf 499741) (lf 1106053) (lf 499741) (lf 499741)) (lf 136901614280857) (lf 14967054551) (lf 141303956054201)) (node (node (lf 55528894341157) (lf 17046757502) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 140202699579599) (lf 3195149)))) (node (node (node (node (lf 1597575) (lf 3227927) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 15704662122) (lf 3154452519) (lf 3154452519)) (lf 3825606689) (lf 7181459491)) (node (node (lf 1695919) (lf 3424579) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 117661971955796) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 130857655943338)) (node (node (lf 18143619751945) (lf 3195245) (lf 18143619751945) (lf 18143619751945)) (lf 11363464594523139899412) (lf 13893198023) (lf 140203773485231)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 6376087627) (lf 210015244632126))) (node (node (node (lf 188423) (lf 3195173) (lf 188423) (lf 188423)) (node (lf 10920724719606218145828) (lf 125354526933016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13624729795) (lf 127558718357668)) (node (node (lf 3422740499) (lf 3457353) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 68726792429613)) (node (node (lf 17044376608787) (lf 3473779) (lf 17044376608787) (lf 17044376608787)) (lf 1396149973103820838) (lf 132505178595533) (lf 132507192107241)) (node (node (lf 2214830105) (lf 1187975) (lf 2214830105) (lf 2214830105)) (lf 4094074925) (lf 8389353549) (lf 141304358969585))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 138549740404776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125908377182403) (lf 136904835899593)) (node (node (lf 83417800140907063963435012) (lf 3539285) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 139654083887216) (lf 1450033) (lf 1450033)) (lf 1053962173398212802) (lf 139104396091597)) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825639465) (lf 186922681532436) (lf 9445818464106941382832)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 8523604055) (lf 3416479))) (node (node (node (lf 1679533) (lf 3359035) (lf 1679533) (lf 1679533)) (node (lf 129205167022243) (lf 119859250413626) (lf 129205167022243) (lf 129205167022243)) (lf 5839069255) (lf 59930564976683)) (node (node (lf 47830433718291) (lf 3375461) (lf 47830433718291) (lf 47830433718291)) (lf 3557187603) (lf 1062963875027697860) (lf 69826572574799)) (node (node (lf 10805813397) (lf 1187973) (lf 10805813397) (lf 10805813397)) (lf 136351858458776) (lf 999917878962077846) (lf 140754200232120)) (node (node (lf 125905424130211) (lf 11275477032) (lf 125905424130211) (lf 125905424130211)) (lf 8523341883) (lf 1144036915530088606) (lf 3326221)))) (node (node (node (node (lf 873787397950718084) (lf 3424537) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 319523) (lf 16644186232) (lf 319523) (lf 319523)) (lf 1441185969377509408) (lf 59930162274341)) (node (node (lf 270353) (lf 3195205) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 62129722712141)) (node (node (lf 10330428900450345582600) (lf 3285391) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366442524836) (lf 16040845519) (lf 1144046262788145326)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 14967070923) (lf 1720444884026638398))) (node (node (node (lf 1237127) (lf 3375401) (lf 1237127) (lf 1237127)) (node (lf 101716168335525) (lf 138548666662936) (lf 101716168335525) (lf 101716168335525)) (lf 46734143692867) (lf 7449894951)) (node (node (lf 1220755) (lf 3195211) (lf 1220755) (lf 1220755)) (node (lf 7449600047) (lf 139652607492186) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 132507057873125)) (node (node (lf 50031738740763) (lf 3375481) (lf 50031738740763) (lf 50031738740763)) (lf 1396149972701069334) (lf 1080978823360086160) (lf 141303419363505)) (node (node (lf 88521290481808) (lf 11275395112) (lf 88521290481808) (lf 88521290481808)) (lf 8389107741) (lf 696349) (lf 141304291852528))) (node (node (node (lf 368669) (lf 3375413) (lf 368669) (lf 368669)) (node (lf 58827831894059) (lf 116560312827956) (lf 58827831894059) (lf 58827831894059)) (lf 125908377247941) (lf 136905372803241)) (node (node (lf 99516339626131) (lf 3473751) (lf 99516339626131) (lf 99516339626131)) (lf 3288703017) (lf 7315497035) (lf 8855504637150434525356)) (node (node (lf 2214830107) (lf 3383707) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 118761551593620) (lf 2039929)) (node (node (lf 29139809902627) (lf 15704580202) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 52232909938767) (lf 3547567))) (node (node (node (lf 647185) (lf 3522875) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 98530627489893313900199942) (lf 109411845445267746617638954)) (node (node (lf 2080563219) (lf 3506533) (lf 2080563219) (lf 2080563219)) (lf 3959840803) (lf 6376005711) (lf 7449960495)) (node (node (lf 1302559) (lf 11275378728) (lf 1302559) (lf 1302559)) (lf 33539064487979) (lf 136903762043081) (lf 2072701)) (node (node (lf 99517413531813) (lf 12483436602) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 778273) (lf 3260687))))) (node (node (node (node (node (lf 548883) (lf 3424531) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 14362001425) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139650796044446) (lf 7181475939)) (node (node (lf 1433745) (lf 3408193) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 119860189937736) (lf 4094042157) (lf 4094042157)) (lf 1646665) (lf 131407546245291)) (node (node (lf 118208171548823) (lf 3457383) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834773) (lf 6375989319) (lf 110621361578709332567638062)) (node (node (lf 2080595991) (lf 13422362629) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 136903762026649) (lf 140754468831420))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 95668720124038) (lf 92369177608216) (lf 95668720124038) (lf 95668720124038)) (lf 6644342851) (lf 1603340847750348836)) (node (node (lf 1450129) (lf 3211591) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769540) (lf 68726792478797)) (node (node (lf 6789122479188201341064) (lf 3457393) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825623063) (lf 62127843434569) (lf 62129856716849)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 4094124061) (lf 745557) (lf 140754603065566))) (node (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (lf 55530505183301) (lf 1612349146315407398)) (node (node (lf 46730922074131) (lf 3211601) (lf 46730922074131) (lf 46730922074131)) (node (lf 11745452199) (lf 139653278580836) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 130307900350669)) (node (node (lf 102815008792731) (lf 3506553) (lf 102815008792731) (lf 102815008792731)) (lf 8120639541) (lf 1794263) (lf 141303419314353)) (node (node (lf 3422855203) (lf 13422362631) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 12839492371139302883356) (lf 3219847))) (node (node (node (lf 1417361) (lf 3522869) (lf 1417361) (lf 1417361)) (node (lf 129204361732267) (lf 131953475846196) (lf 129204361732267) (lf 129204361732267)) (lf 8412670172896167501956) (lf 1080992018976014504)) (node (node (lf 117110136348821) (lf 3318163) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 893005) (lf 7584211051)) (node (node (lf 4093911069) (lf 3539327) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 188022327394326) (lf 25233924152)) (node (node (lf 29140078370853) (lf 16912449543) (lf 29140078370853) (lf 29140078370853)) (lf 516143) (lf 140202699612375) (lf 3260681)))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1597573) (lf 1597573)) (node (lf 2751782947) (lf 15301640209) (lf 2751782947) (lf 2751782947)) (lf 4228358177) (lf 811075)) (node (node (lf 1695879) (lf 3522881) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 1477220814650114056) (lf 130857723322538)) (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (lf 11363464596172608782372) (lf 14027448519) (lf 140203907735759)) (node (node (lf 6375596055) (lf 14362001413) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 1117012018962530456) (lf 2089087))) (node (node (node (lf 1613957) (lf 3457315) (lf 1613957) (lf 1613957)) (node (lf 26940786663433) (lf 116558433779736) (lf 26940786663433) (lf 26940786663433)) (lf 13356277955) (lf 130307497435301)) (node (node (lf 1812111379) (lf 3375433) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 138552827412566) (lf 4228259887) (lf 4228259887)) (lf 8560262142083443769480) (lf 62129722662957)) (node (node (lf 7969822190145161576584) (lf 3359091) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228276247) (lf 7583965261) (lf 13577312605488510795824)) (node (node (lf 2214846489) (lf 139271) (lf 2214846489) (lf 2214846489)) (lf 68723570860085) (lf 6107603021) (lf 140203706269886))) (node (node (node (lf 6198790635083801870468) (lf 3309867) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 128654135607336) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 97926681079912863791333380) (lf 136905372803301)) (node (node (lf 46731190542357) (lf 3424597) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040452263) (lf 139653681234026) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 139104396091621)) (node (node (lf 120407194820755) (lf 3375485) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 1794195) (lf 9445818464107210014896)) (node (node (lf 6644129827) (lf 14362001415) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 8523604059) (lf 3318163))) (node (node (node (lf 1679493) (lf 3473719) (lf 1679493) (lf 1679493)) (node (lf 102816082649251) (lf 109963645616186) (lf 102816082649251) (lf 102816082649251)) (lf 4899528771) (lf 61030211084363)) (node (node (lf 7822230220957683957892) (lf 3473761) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 434227) (lf 14027432133) (lf 8523751535)) (node (node (lf 10805813403) (lf 139269) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 14564384967) (lf 136904835801273)) (node (node (lf 88253503491431971867082756) (lf 10200743953) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 140202699579551) (lf 3244301)))) (node (node (node (node (lf 1335443) (lf 3277079) (lf 1335443) (lf 1335443)) (node (lf 335911) (lf 16107044881) (lf 335911) (lf 335911)) (lf 1441185969646010416) (lf 1876069)) (node (node (lf 927837191354318982) (lf 3457347) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 110514274869385) (lf 1941613)) (node (node (lf 10330428900450345598996) (lf 3309933) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11363464596172608667668) (lf 14966972619) (lf 1144046262788374734)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 6376087579) (lf 210015244501054))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 10920724715757726105608) (lf 128653061865496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1630403) (lf 129757741613220)) (node (node (lf 10109040946669330530323) (lf 3490121) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7449468971) (lf 131956025983066) (lf 7449468971) (lf 7449468971)) (lf 58829174300739) (lf 110016382146554406048989228)) (node (node (lf 32437539397651) (lf 3506547) (lf 32437539397651) (lf 32437539397651)) (lf 1396149973103820822) (lf 132505178579145) (lf 132507192107217)) (node (node (lf 270365) (lf 10200743943) (lf 270365) (lf 270365)) (lf 4094074909) (lf 8389353501) (lf 141304224751857))) (node (node (node (lf 368657) (lf 3211569) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 117111747322053) (lf 136904835899561)) (node (node (lf 83418980732527781374738436) (lf 3359063) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 138555109113976) (lf 3288719401) (lf 3288719401)) (lf 1679437) (lf 139104396091565)) (node (node (lf 981871590655615122) (lf 3473789) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639449) (lf 14564368581) (lf 9445818463007429755056)) (node (node (lf 11476983971) (lf 15301640199) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913244) (lf 6376054815) (lf 3449251))) (node (node (node (lf 918828892453732484) (lf 3391803) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 125356808634426) (lf 837765199746654370) (lf 837765199746654370)) (lf 5302181955) (lf 61030076801067)) (node (node (lf 2080579607) (lf 3391845) (lf 2080579607) (lf 2080579607)) (lf 483379) (lf 1695823) (lf 69826572574767)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 136351858360472) (lf 119311441764553) (lf 136904768684216)) (node (node (lf 99517413499043) (lf 12080021521) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 1144036915530023070) (lf 3162383)))) (node (node (node (node (lf 1089541) (lf 3490073) (lf 1089541) (lf 1089541)) (node (lf 385063) (lf 16912449553) (lf 385063) (lf 385063)) (lf 1441184869865881632) (lf 1603340847750594628)) (node (node (lf 401425) (lf 3227973) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 136353669906516) (lf 15906250925) (lf 15906250925)) (lf 128107668906181) (lf 62129722712109)) (node (node (lf 119309428007063) (lf 3342703) (lf 119309428007063) (lf 119309428007063)) (lf 103366442524820) (lf 8781650092566125297862) (lf 1144045712696787118)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 14967070875) (lf 141304358887647))) (node (node (node (lf 1368199) (lf 3408169) (lf 1368199) (lf 1368199)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 55530236715075) (lf 6644359207)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 128658162139236) (lf 11879702699) (lf 11879702699)) (lf 12175328519692063703115) (lf 139104396091627)) (node (node (lf 50031738707987) (lf 3408249) (lf 50031738707987) (lf 50031738707987)) (lf 1515577) (lf 1761493) (lf 141303419347177)) (node (node (lf 88521156264080) (lf 12080021511) (lf 88521156264080) (lf 88521156264080)) (lf 68723570810925) (lf 1024077) (lf 141304157634800))) (node (node (node (lf 630813) (lf 3391797) (lf 630813) (lf 630813)) (node (lf 58827831861283) (lf 117659824472116) (lf 58827831861283) (lf 58827831861283)) (lf 7822338331541218279556) (lf 132506789159081)) (node (node (lf 117110136283283) (lf 3490135) (lf 117110136283283) (lf 117110136283283)) (lf 62125695672361) (lf 5436448837) (lf 9298240007368015970476)) (node (node (lf 1946378261) (lf 3408255) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 1761367) (lf 3080313)) (node (node (lf 55528088969251) (lf 16107044871) (lf 55528088969251) (lf 55528088969251)) (lf 516155) (lf 69825364451415) (lf 3383707))) (node (node (node (lf 385055) (lf 3178813) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 118210990497987) (lf 13355938164705535279146)) (node (node (lf 47830836371475) (lf 3539301) (lf 47830836371475) (lf 47830836371475)) (lf 3959840787) (lf 7449747535) (lf 69826438324303)) (node (node (lf 2214846491) (lf 12080021509) (lf 2214846491) (lf 2214846491)) (lf 33539064422427) (lf 119311441666201) (lf 8389500989)) (node (node (lf 125905692598437) (lf 13422362641) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866543) (lf 6376005665) (lf 3293455))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 14362484822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019321196232862) (lf 6778806339)) (node (node (lf 1695889) (lf 3440961) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 44535120453701) (lf 130307900137643)) (node (node (lf 711652314142883974) (lf 3506535) (lf 711652314142883974) (lf 711652314142883974)) (lf 29140480991253) (lf 7449731143) (lf 140203907735787)) (node (node (lf 4228112411) (lf 13422862408) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 136903761928345) (lf 17181941948))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 98966247473176) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 130307766132933)) (node (node (lf 1712273) (lf 3227975) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 128657222615126) (lf 1433647) (lf 1433647)) (lf 7969930299079227113608) (lf 68726792478765)) (node (node (lf 7969714099905612644488) (lf 3482023) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228325415) (lf 7583965263) (lf 62129722499121)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107771) (lf 745549) (lf 140754603065534))) (node (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 117659019165736) (lf 101716705222793) (lf 101716705222793)) (lf 55531042054213) (lf 196819158614054)) (node (node (lf 46731190509587) (lf 3342673) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 130307900350637)) (node (node (lf 120407194837147) (lf 3539321) (lf 120407194837147) (lf 120407194837147)) (lf 466985) (lf 1761475) (lf 132506789224625)) (node (node (lf 6644080675) (lf 13422878792) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 1826911) (lf 3227907))) (node (node (node (lf 1679505) (lf 3359031) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 136351522422836) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 1117020815994978472)) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833321) (lf 14027432139) (lf 69826572574827)) (node (node (lf 270365) (lf 1105925) (lf 270365) (lf 270365)) (lf 101716973658265) (lf 1540282755446259734) (lf 141303956185305)) (node (node (lf 55528357437477) (lf 16912539772) (lf 55528357437477) (lf 55528357437477)) (lf 516127) (lf 140202699612367) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 1204359) (lf 1204359)) (node (lf 2751782947) (lf 15302008932) (lf 2751782947) (lf 2751782947)) (lf 4228259873) (lf 811043)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 90673421238059478307651620) (lf 138551887888456) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1477224663142154248) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 3441003) (lf 18143619768341) (lf 18143619768341)) (lf 11363464596172608782356) (lf 14966989007) (lf 140203907735727)) (node (node (lf 6375858207) (lf 14362386518) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 1117012018962432152) (lf 69826438225983))) (node (node (node (lf 1105927) (lf 3522851) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 117657945423896) (lf 26940786647049) (lf 26940786647049)) (lf 13624713411) (lf 129757943210180)) (node (node (lf 3422724115) (lf 3408201) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 139652339056726) (lf 7449485359) (lf 7449485359)) (lf 8560262142083443753096) (lf 68727060930605)) (node (node (lf 7969822190145161560200) (lf 3391859) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3422871575) (lf 7583965257) (lf 1657386792661942320)) (node (node (lf 2214846489) (lf 1187847) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 8389353557) (lf 141304359002361))) (node (node (node (lf 7379382255801213173892) (lf 3391789) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 131952670539816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907571876035) (lf 132506789388489)) (node (node (lf 46732801155093) (lf 3473749) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 136355548954736) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 132507057823949)) (node (node (lf 120409073901723) (lf 3391869) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 1744981) (lf 8892402629997261095088)) (node (node (lf 87650737709102135901454371) (lf 14362402902) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 6376087583) (lf 3326211))) (node (node (node (lf 1417373) (lf 3506487) (lf 1417373) (lf 1417373)) (node (lf 129204361715875) (lf 116560715481146) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 61030211084331)) (node (node (lf 1237015) (lf 3490145) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 15906513101) (lf 7584211023)) (node (node (lf 10537361557) (lf 1187845) (lf 10537361557) (lf 10537361557)) (lf 101716906541208) (lf 14967038151) (lf 140754200363224)) (node (node (lf 88255274378863047984037892) (lf 10201735192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 1144036915530088654) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 3154436131) (lf 16107315312) (lf 3154436131) (lf 3154436131)) (lf 1441185969646010400) (lf 59930162520101)) (node (node (lf 1187857) (lf 3490115) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 125358553464916) (lf 15906218155) (lf 15906218155)) (lf 119311039013061) (lf 62129722712165)) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103916265447573) (lf 16040714443) (lf 1144046262788374702)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 6107521051) (lf 1720444884026638398))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 10920724719606218145800) (lf 131951596797976) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1663171) (lf 1062977070777794724)) (node (node (lf 10134659219) (lf 3539273) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 136354072559706) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 110016824881924623630434348)) (node (node (lf 50031738724379) (lf 3539315) (lf 50031738724379) (lf 50031738724379)) (lf 1396146674166186006) (lf 941365585509941392) (lf 132507192107185)) (node (node (lf 270361) (lf 10201653272) (lf 270361) (lf 270361)) (lf 8389107765) (lf 696397) (lf 141304291885304))) (node (node (node (lf 630801) (lf 3260721) (lf 630801) (lf 630801)) (node (lf 58826892337187) (lf 102266661453876) (lf 58826892337187) (lf 58826892337187)) (lf 125907840344261) (lf 128108474212521)) (node (node (lf 83418980840616371454885892) (lf 3408215) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695688745) (lf 139654620758136) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 3539325) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639541) (lf 14564368533) (lf 811059)) (node (node (lf 93469629776035) (lf 15301927012) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429847708) (lf 8523604047) (lf 3482023))) (node (node (node (lf 253969) (lf 3440955) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 128655343566906) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5839052867) (lf 13355938164705535475786)) (node (node (lf 47830836387863) (lf 3424613) (lf 47830836387863) (lf 47830836387863)) (lf 417827) (lf 5436465227) (lf 8523735147)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 136903762043093) (lf 1153058409375531192)) (node (node (lf 125905692565667) (lf 12080783412) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705567) (lf 1144036915261587614) (lf 3211535)))) (node (node (node (node (lf 73733) (lf 3522841) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 16912621692) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 1603340847750594596)) (node (node (lf 663569) (lf 3293509) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 138552693194836) (lf 12684992677) (lf 12684992677)) (lf 128106595131529) (lf 68726792478821)) (node (node (lf 101715094446217) (lf 3375473) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 1712209) (lf 1974385)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 122610245001371) (lf 141304358887615))) (node (node (node (lf 1630343) (lf 3424553) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 98967321215016) (lf 128104447402121) (lf 128104447402121)) (lf 55530505150531) (lf 7449665575)) (node (node (lf 1237139) (lf 3293515) (lf 1237139) (lf 1237139)) (node (lf 11879702695) (lf 131956697071716) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 10404224882845128286226) (lf 3424633) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 466997) (lf 1794261) (lf 132507057856721)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 1024029) (lf 3162371))) (node (node (node (lf 630829) (lf 3424565) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412634141899923931268) (lf 136904835670185)) (node (node (lf 99516339658901) (lf 3539287) (lf 99516339658901) (lf 99516339658901)) (lf 7583703085) (lf 663629) (lf 9298226494919463764140)) (node (node (lf 4093878299) (lf 3441023) (lf 4093878299) (lf 4093878299)) (lf 3825541145) (lf 52232641372183) (lf 25233924152)) (node (node (lf 29140078338083) (lf 16107233392) (lf 29140078338083) (lf 29140078338083)) (lf 4228341807) (lf 52232909938719) (lf 3178761))) (node (node (node (lf 647215) (lf 3277117) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 927851487757353094) (lf 13355929156955920744490)) (node (node (lf 5838659603) (lf 3359079) (lf 5838659603) (lf 5838659603)) (lf 1482805) (lf 5302214727) (lf 69826438324271)) (node (node (lf 2214846487) (lf 12080685108) (lf 2214846487) (lf 2214846487)) (lf 32439015923739) (lf 136903762043033) (lf 208915598770236)) (node (node (lf 125906229469349) (lf 13422960712) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866527) (lf 663585) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2442683 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23625fbc95b11a920fe63f897506d620fc3b887730b0a161c4c4898517e6232c3e98c02907f20fc6378767192626a43d9899d18fe25d41b580ef12de259c011801f003a325c4bc82e1047220f43e988cb17e62624071812b00a208545fb4c978caa303c4ca898518ba30ac6014c93907e31bc1f4876718fe25d41b580ef12de259c00e8c4d12b21f7446488f317e632544c4899d01c6324c095855b093e0142637cc7f12ea0dac64b89a90f5e26943ba858518dd325e63f897506d60fa461d877498e31f744ac8c4c987716144c48bf31876313260ac215046920fe4c68c7f12ea0dac2bf8773107e31c25eec2e1047120fe4c68c7f12ea0dac2bf87730eea008c00f8c1507d21ed44ce8bdd12f20b8411c883b107e1f743ea8959110e1e542fd841a97bb195464989950662180c3768bdd18b9312e5b388f297ef194c6258bf6992b193463a4c938caa265462e86ed11f21e4c3eb8960982b1e3464989790f72008c00f8c150c9a08d4625cc4b1329324e3c6865b0f7132460ff8c8f8ca218c2641c3cf079a320a646c60b191711cc3204c89876e26925e1c02300420bb45e14c8783fe1944642c6bb0c612f5e5eb897899071b4c03a4bd7842a2f5a60bc3e9182d1ffe04087d10ffd32063cc841b0e4a180263fc0f918d531f61d6838498f714bc3004c7991fe256c4564c778ba6300263acc5d132930be4658552980722bc41e80250046007c6178235092225e42978c0298e717fc2484c7193521ebc4d2853d18df16e44c44c6d8a5e1242635c98d18d626242d28545132131ae29e898c98d306dc08d4c4b98963172633c6cf00e9210e3ed884298cb250441f4c63973e23ca630c7010f212ede5db8b6498bf1f7441d823498bb00940118b9498b711643174c298da630a262ccae710bd315e3768c558c061902629c6030c8d31465f98988989f180c3768642989b174c3ca4c4b985620f2624c793188f2bec4ac4c458f22310e5cf88e69883008c010801f02360c5461fcc3310312f263d38bc90f5130f6165809498772c6c4ac4c399866221261bc7d9128a1d8261ac5d70c0213f43c84bf78046007c32f8bf69867254442e4c31978a1e42617c025003e30542488c2d8a5e2672615c95111e930a636a8074984f23c440e4c2596fa1e4a611c6590edd308622c86328c971bdc3254c1f90ce30764ad888298371f5449f48219292208260cc93f1282221a60bc6ed0f25305632d821512f1304e4438c118faa24fc3af4c0f8cbe2eba606c39f0f0d302e04081410fee208e4a58822981302043fb87c5104617340a04c078d522d8a602cbfb10b5300e32d899c98031bb43c84bff8ec22e843ca4bfd8ac2141c3c84bfb8fba25643ca4bf9878e0e5a5fbc23512f12fd64ac87dd123e1caa5f9c0250042154a420c7d710812fc642d895b12592fbe36c807497db1f744ac879097d724f45f4c951129d2f9e2bb877297cb21743e9883d04692f8e2bd876e97c3008c01082ed06220ccc5efcaff10b52f7647a864317b71f4c4804bbf932a180c5df4bd98b9a1e525ebc023003e2f565c3823497a72e3c4334bd196de0c325e7c7dd179b25643c94bcb8fee1c0c04048658fb621925e4c5ed0e1e02525e3c93d0ec12f165d0876097871d8c49e895110ba0c425e0c7d911a12efe01280230c422ef64798bbb8fba2ee64968758976f154c5dac8f9124e233a5d9c8f110c52ec64a888ca975f0da43ba4bad8c422eae592886097531c043c94ba78dda2e963b28ba38f262e8649d8b9f92b625625cecb6712752e6e49f8b999282248a5cbc4710c812e563018620972722cc493894297230e0c439c7dd10e52e3e3ee8b8d92761d8a5c5c02300420c425c3c8410fae2e1a5c4c459095d2e1e4a18762970b251424688b58fb222d25c1c5810edd2e0623c85610a1219025bfc8d916fb25044af4b7b8ff2229e49c88a696f3182c3ac4b7788e612325bac5db16e711e42b04b7188ce19025b7c763166f2cdc42e4b6d904e212e48d884a96d70bbc1d6830c96d3216c5b3c95b11fd2d96223862096c7180c30f4b6185da25644af87dd0faa216c441886b061e105c087833496bf0aa412f4b5d9172252444c4b5b8c6618c427886d100e92d66319863109e211725abc2730d252d5630286970cf12d4e302869f0ced2d464a6890b92b6242a5a7c7b30f492d3630286809697082c0eb4b4984da0e725a3c233168b23fc5a1c95b10752d062758782967f0ffc1fe8094967b1c3459dc7b10f492ce647a8b3792a224f259ac10101fe2bb2599c3330c862cc64368b2f924e2412596c9230e512cae0ec863496530ffc2f687ac964f1874592c7d711f12c8e07c8334964308541994b1f8bd2179c04a4b1d8fa621741874b1b8fba232258cc6350c5e19541014af78fba2bda582c00703d62c1258bc3cb15e92c563468693054613ac03a4b1383b2075a588c7f7161f01843e287ea961b1b943214b0b8f7e001a584c4cb0d212c1e0038b0580c21efc4a487e896071d8c1998b0192762bfe4ad886695fb235457dc7dd15f324ec3ae4af791fe190257ac6cb0d9201d2579c3f30f252bc63548aef876e1dfa576c21b043a2bae00380810f86252c3fb4ae98fee0202573c7d512a52b963ac875f125a256c49d4ae3885e1a2a570c5470a92006a56fc5410a86038c00d8add83e20c7a56dc34b0ec1) (ReplayFast.packedGroup 6 0xe52682c3e90671340e30281b38d2e1872065c1b3019604523e1c94b0f8533f60da8b1196220202675c4670ac9338e07c85648fa312ec3e888c090bb0a24141841c8f8b03e419b4645942618143228a170d2e1b943e247cd98f2122a3e2c22711ea07644d7896f014a028404b861d19c6286c3ae893b127e25143ee87d50fb223fc491881d0c861904394872b0416070421084dd090e13e4141824910ba0cf44fb81ed06ce20c4419883713de1f043e287cd19d61efc3f0889f000e012422580c5022d338e21c8ce313fe111c5018577140e2bde239852f0e522bdc48f4ce3814e02940508087010a26cc2bd865f049a338c254485d90ba26bc4b780a50142025c3ae893b127e1f743ea886711fe248c32186410e521cac105842109ba121c27c8249067a33f43e287c30fd6226c003806108960bcc063816b061d33f615589af012e1fdc452808108f60f9c0808cdb85da0cd2322c1d90c8a336a676c6810cf2136c25d4645942633f43b58a1b0eba24ec3ee895911fe23d43028615014e0294050806700ca340451187b1143e1b7c34f8ced0c3a27fc21c865d095209343a7846704161b8c3224d018dee3252676c76b14361d744a287d9103a24fc3ea888712761f7447f833d0e3e089c4a788f50c0a26bc4b780970d3e1dfc30e8ccb09c20eec1dc843d1406018467687e90fd61bec37c87c10f8a1fd442a808105c633fe0d883e7083533f647a8605014a0284124825304161d9c32e8a1b13fe1d7449d87dd11fe190c37b8a230f62287c34f85a91996282c67dc53f140533e61b4825299b7284c66d86950d3e33de3c18a1e99cf032c1874ce5819e154a66dc8f503b2284c302861d087233944ff84471406339c50d834b19b533d63218afb95f623fa66dca130c0a076421c8ce513fe111c5018ce7143602940508763127624fc3ee87d511fe23ac66d82490416190c32386e30dee11cc2438a23140e15e44f787a50b8e33be0db860099b7284c30281d9087233944ff84471406339c50d8763128a1f6440e893b0fba23fc433843d0c2a029c052806700ca33b437186f70df61be43a88a230dbe336c3238473140e15e44f787a707b633ba679c3a1082d33be4d7896f012e0ccc19c81c505f203d45754cdb8df233bc37b8cdb144533be042808307b6100467789f719e30f1c3c34cef935e25bc04b82ff05da0dcc19a8579166a281a676c6410c8611cc2448471140e15e44f78ceb036e0462675c9af12de025c07880f515d933a60618aec99cf029c05280a10aee161432d8a0713de1d4c126825308e61b8c105833d06d219144fb890505da03e43eb886d066d339605380a50142021c04289b30cba1d4c12684a904a61b8c1058467067a191447f87dd12761d8c50d857b19c7089400c848299c30d5c66fc2ef07420c3266ec69516c5336e37186e50f4e1ec450b4cd98d2e332a66bc71d0ea133563f4806099a70cf43b14cd183d22d925f5cbeb0ec1333e3ae8a1a999b27fc665c4470c3933261ae8760998f0bcc585c7c1161533163ae8cc3927633063ee88d5197f11cc2b04cbd8eaa285a65dc0cf061d32e6652894e996f2eac30f479787c61e5a45cc94911710f5621784e908c50f4e1ea806f07a532d627784ed0c5d2d065a084cc9967019403380a70dbe1d52658c3590086046a657c5170a161d4a644cc8910b932b61ee841699570d5c3b04bc3868a2f0a654cca511e9329e2a988cb194b1f4c651c93d0eb9314660d875c9167249c4594adf95be0d2c1184adf84622b7c5e1897c96ef1a543174adf95be08c463f897518a21d8449e89430fa61f5c46588b317e626242c18b77130932861f98c4c96ef009400f8b7698a331fc4ba898d0af231444c44c9f855e106a628cbd7046130be3e98c2e97af1d845f98bb112792b7e628823118fe25d4077896f12ce00743b0893d0fa6232c5f9898901c604ac5eb8adf00a12f5e6288c7f12ea03bc1188761127a1f4c4658bf31312038c095804b17ad32561f4879298a308c463f897506ce2f5a616c36b0ee50c961b5877084632684118832518fe25d46288c2d067a1dca616c025003e16142c38989130a30b45f94c6f88e6174c635c7dd11aa1582628c33d0ee130563c08630864b08c419f832497c32e7c4a64bbf8afe1dd241fc6ed179d0c964d08231067a25f441f8325068e25e432a8bbe907f31fc4ba87750afe31bc4c64231934208c441f897d18fe25d4011802117c20bb4188885d10c2218c3e987d70fb220f447c88d118a21de462e89950caa30544bc4c2d9196233c3e987d7115e23e4616849098a316146284c3b8e0e2d3a5f0c02300420db44bc82ed062221743e9883d18291cb634a872c84632684635883f12fa31fc4ba8023004208c42c28587131226145f98c950b7223443e989a50fb223a43da87af10c626744d483150a5e30ec2e9840d0c0108c65f0883f12fa008c01082ed0622216c42e885f0fba1f4c3ea8959107a22144a98c9d13521ebc3d98231134a26743ba897915e219544ca4c8992a220f25f0c83f12fa31fc4ba802300420db44bc82ed062221743e9883d110a08c44d483e9042a2f82118c023003e1ecc4ce82e104620cc43d78c89082932762e98c98992b00940108c2e985b32546164c9b92b623ca64cc3e90f293056011801f1829325e2e98c4d19272dfc2b04c039282)) (q (ReplayFast.packedGroup 6 0x181434f85b9140616146b08a1a882303043228d510fae358c2088a1a8f830da43b84411942618143228a1f00ce019430a86df014e029430f88f311ea23dc3ee87d30faa23fc4ac881911d224844a98d0d02d616e42de8a030b0215dc4ff8a071ace1d9c2088a170e9e1ecc3718cb2882326bc4b780970a5e344c39482af050a1ba403087e90f821fd40db8411010204540c686009acf284c6b38a170a5e1b943944d69835e18026b3c06700ca185436f8a130c0a029c05287510dc6322a6b2c061097622e43f44d63942618146b0cca90c3d357e3b28b390c3d355e3d787868faf1f5c6ab87869abb1b9c6a587909ab706dc63d4d598dee1e426abc7d70c2a019c0328d5714361ed436d87889aaf32a46a8864514263556302861e9aa31f5c50986950d3e1e2450f4d1d87c62f6268dc7b10f091f5e509839f0fae286c68d86950d3e1a5c50f8a171a3a0f1c4fd888d127e1f544438d511aa734f45114d5186c6353e1f18d4d836e105a69ec7b10f0534763eb8a1b073e030432289f706ba2dbc18a4d1b8fae286c3228a130c0a187c47a87d3127a22361b187628faf043403189730fae281c2bb80bb01d11f5e1cf8a131a361f5c34a86971a391f6e3ed888c8faf0e7c68d8645142618143eb8d3d1a9725643ee88f30c3d351e38e87528faf191450986050fae187c47987dd11fe351c4ff84730c8e19043728a170cb6352610a89f29a8f197c32c89f3142e1b946a0c2150c851f5e3228a130c0a187c47c87d710c235043b84d4588e6350e37b86409a830e7c060833d062e0c544fb4d3d8f6a1ebc50b8a231a6f1b9c58d4d1b8c8a284c3028a1f0d3e34344a987d511ee187a659ca231637174c3c84645942618140ec86450fa620644808ca514362c6c68d89f303d227dc659831f063603041e38d37143e281c69f8d3d13dd34fe2c28d28996718140ec8d1b13e607a44fb89fb1966030469f89ef0b0a161c50189ff088e154c4648bb98fba2ee269fc9f31966030469b8a071a7b0d7c69dc0f91a5d34de2bd857f13fe27bc0db804306be046a659c1d9063d2c6e6528a1b0c8a1f4c4348a13067a2c6c4fb836913e632cc4fd83dd19d70bd45904cb3994a286c50986450fa621a458d89f706d627bc1b489f30eda1dac65e833d1242235c40c81d90c2a029469b8a0701f234bc0608321078e34ec6598439142e33ac1708d1313fd34ee5098cbd0c0a0e7c1e38a1f0c3a34e65738d0c9a6f284c32287d310d2329450d8b1b13ee0dac4f7836913e61db43b5833d115e20640ec8615014a15ec68489ff036e010c248811b0a5e030450b8321078e32ca58dc76d067a076430280a5014207a44f9836d049a27bc10582ed066e03e450385771a12280c06787590aa62c6c4964d3585ea0cd2699c2290e55346e05280a10492094c105865b161a285a573cae711ed345e29787289a2714bc3984ca5994a19123ecc4730c8d1f4637b86428c8b284c497894f0c8a27cc3e88d1b0fb20dd41cf81e913ee181468b81d91a25232e199822908291f6632289f3119607a44fb81d90fb227bc698c0e306411f6632289f303d227dc0ec87d90641334e222861c903b10f4235848c8fb3346c66987d114360cf43b189450fb2207406080f9067a34be0db81149a3719144f981e913ee076468d831a9a4f03e4692c3dd0669346e1cf81d90c8a27cc0f489f71196348c4f787d11436253c68d83c713f60d846924cad836e32b2691c0e3063d346e68b8a1291971f44669864513e607a44fb81dd03ce24bc47a88cb1426280c68f8a030aba07642c68605135e25bc04b85b90b76287c03087e90f821efc6898d1b063611041e3800713f60bf43ac4d138242344c1904cd38c8a27cc3e88a1b03d227dc47a8a130c0a281c6918d2f1a4e1a5434f8cd3143e24ec3ee8789078e27ec5dcc2f5177134be3e88645140e0dd46914d2d8d2a1e22695c2150c8d348e6918a1f0a7a34a62dc8a029a4f15f42bc89ff1996280a691c64513e607a44fb88cb03b2348c4f7857d0af227fc50184471a352c0658083349a4719144f987d1143607a44fb861506ca348c1cf83c713f634960db8765127e1f541ee8887082d348e509806700ca1e1c3c486db0eca1ec449d8a23179b1f7437b83e91799347e30286a1089218723e8c8f5142618143e88d1e9a43219c4ad88169a3f187434a869f0d2e287c68ecd0f142d346e2a980c1063d32f605380a50d2a1a5c65e4d1988e6159268bca1f1a1b1a7c3bf47d18c8a27cc0ee81e7125e284c30289af12de025c3e889ff0b02280c22484410b7601843f487c10f7e001c17c875899d7029c050876d19d612a25ccc9af12de025c06280cd160d1f466848a070c3619144f981e913ee07744a7892f121a07645098605135e25bc05380a5088e111421e8a030b0a27bc0218b99142e343419e876b0eda1d4c37180f9036e046440b87dd10ce235468a82f90cee158c00385010b921f443e74d15842a0cda686c6151426181403380651a1a1b7c689831a9a1b0c6c1cf8d0d1a1f1ed43c14b998c8a27cc2238a030b0a27bc0218d09140e186c0f489f7129e24bc0ec8a130c0a14bc5cc8d0f0636287c689c3c713f6344617a8758973306dc5cc4d0f8efe0e7c18d4d0d8efe287a685c7af0f052e6619e80f905c204643988b99103534262bd857713fe111c5014d078f02) (ReplayFast.packedGroup 6 0x33a2728c7071ca6180c387870d0dc6394454c89cb131628044e48989012a34f40bd86950da630a40ac83cb02e229bc1778b1f1cc62a5258fcb1f1cbf168c21b84ce9ca3180c29f86e30e0e1c3469e8e570e1e397c2ad85410a8639426becd111afa3542728ce670b0239944c38e51132539962c082a30d2a30a41e582791cca29cc72d82ef17b711cc3ac8bdb0c8139967348e511cc939a6499892711f224143218641041611cc4e3801b16262d8a733c69513c6268c50c89e113422b2455b8095185205ec0ac83cb14f60bbc731c759126624bc49389511222235c33b867916ea12cc12c8e669cbf1b8c383870d1a7a1ccc34a8e4f0e1e10e40168c2902b20f2c72f8e630ede278c50c89e113422b2455b8a7b012a0bbc0bd87591266249c47c89110c4619dc33c81eb096e12cc733c25b16211fd64a487f49cc710e47318b27964e24ca731ce650b02398c53d4e6594da398e17787589cc32eac1864e5f88e6396272ec42f099d396e55b8581150939663208c4b0c39395e01481771851394e72787071582265c55e8a970c1634f43998c290ede0f2c2bb858114ea2a9454382ef08e6394c72ac7591afa1582729c5c90a7e2ac2641c99719062982728c4730b923792727c7b10f662b52726cd3d0f0e393429e898f19062972726ca5b1316320a725c7bd0f4936fe4a88dbe9c931ab416f87309c8f0bbc1864e459c3e1582721cb31066539063d787a49c7f1ecc3b7495992b6256464e4e3d8d2a38ee17087309bb7180c6ed4e39842a192271bc91f1c11382e2c08e0a919b250446648f7928223da40dc9411035378e6f18960916325044584e358dc63252719c60b0dee3502718cbd3067138be4a9886b066921c644788709c5b0fa45114e2b8dca1902714c6030d52332a713c6e30d1924fe3ae893f1282257c64a4e2587b61e4a711c3db083538863728a129c3f2cbc46d4b8f971e23fa70ecba10f21386e2e68e1987d2385e1a58bfe9c2b17346c34e139c0e2222708c0a7014a1b8c3a886bd0dee284a707c6030dda2df63ac879116fa24c2706c9f3042a010c11a483f907e253246cc94111b21582705c6531711305e3ae893f1282257c60b4b89814e02845c44e0985c21cba703c927124938162398e038a5e122a700c64f18b537fe36680a7014a1ed4326875497670d843b28943124e24146a048d191a22ecc1874dfd81021fdc4a582df0fd601826fdc47318a937e634b8d549bef1bb42398c930f2137d607c83491aa20fa46c18334994b284c34b8ca51aa937ce19886489be31d5c1994def866a2cd419947f98ff202026f6c47319c537ae2e48cc399861d8a6f4c94111b232fa6f3c4731bcb158446d8de3924e24143204de18d9a346a6efc6e30ea1369e37b8da691df23c44774b5196a219e26eec1ff06e9376e354861c9bb3028c050836b0b0a370a6ebc6950c6137565fb88e69ba7284c38387509ba31c1c3058a1296871d6411a8b431259373e6c786489b9b180c6954dcb8eae190a6e4c7291b8f25646e2c95b123d370e071812e9b831bb46d34dbf91ea2d8a6dec6e50c1619026ddc3dd13f536e6176830c9b6f0f6c3d34db387b636cc395486790ce23fc19986431b6b0f6c6d9c6e30f4d36c61ba831e9b5f0dc407183749b5b07a45b14c9b9936219a6d5c3e90f3136a62bf8c2c9b4f311c3c84da58dc61e423eac9030faa368e4af87909b431c6c3454d9f8d2a18725bdc47b16f602026cec57b0ee9366e06783109b33180c6a04d97842a1d643218bdb97b624ba6cac3e91932364e1998d9192be21ae4a0886a9b1f257c6c6c9411205362e0f4830d17562d926c4c34b0b8e361e3b087dd92761f744ac8c989b0b0e841c24d8391ba23c44374d819a2235fe199892f12a221a26bec8d712a224ba6a4cd490c8d35ee23989fe9af3193450b8d77842a35d617082369ae72fdc49d4d679ace24ea6b8c763143535be176830e986f158c61b88dc9ad7018c4b980bb01d9359e07c8d5d8fba23542b14d479ad60c3a6a2c08501061f4e1e384008dbf029c05287070d7a1d422bcca130c0a19143e985790c3e23cc3ee88ff0dbe185405380a50142019c4b987b30ea61b8c320846708e627fc2c084a90862118a2bcc6970af2285a66bc2e10e551b7e5118a130fa619143028615014e029404380850ba6357450b85790c3e23cc3ee89591a8e029c052806700ca1ed43c886df0dc61d3a65ec39f06191f4e3228a130c0a1f4c51185d31aba285c32c8cd71a8a27fa3e9ccbd143e1f4c4ff85811a511f4e65e8767142618143228a1f0d3e187c47987dd11fe23d43e989211acd32f63b386451426181465e861f1adb1a543c14cbd91e61f746b68659197a27fa6b6c76700ca185403386db0f0535ae5fb885a9ac71b9c3c84d458c3e23cc3ee88ff1a89357630286971ab9354607c856299af284c05380a5010e021434a85790ece335a65ec4730f66284c30288d511fe158432085c70faf1b8c3d245798d3e32f43da8a1e882319145098605018210444f7857914061f5c2c389ff088e2eda3ebca1b1426191420889ef0af2280c30287d7140e15f44ff8cb399522d923ebca1b1426191420889ef0fae287c3028cb28af31f5c50f86050b0a15e450d8a0719671d7449d893d0fba1f4c4ac88f50c3e1a5434b8a171a7a288c474c5d31ab11fa61cf87888faf))) (q (q (ReplayFast.packedGroup 6 0x20c2776c75705ee07b430f4eeb85220baa774c1b706aa105a773c07307b12de62e68bfe925f25444978b789dcb13243454ee38e9a14443aa4ee18992147276fc3431645244649389109daf3b5c3b04edd809604ba486c30d10bf250442f47f78bba2a523f5c95112190efe2df86fd01021fdc4a587eb077e1a9c35280609db7115c31b4ed98d8a1a2c274862e9daf253c49e4ed5833e0e5a769c6bf0d8201d2768c26b07291fd63fa80809d9f1bb43974ecd852e09da1dfc77f077e0ef42de80609d970aec15c83329d930fec763c5d90f293b160b4830e8fe3018447287f09d8717742b04ec18d321dfa75fc5a915293af621c848a9d770b4c1294925924a249c4764eb985da03e41a183371b06159a75bc6ed15353ad63018a968f871f0c003489f91ca227a44ec93911393ace15682ab06653ac613883949d5f0e7c1ca489b9296226a756c65f0ee13aae34b8a989d53197c3bbc5870eed081e0e982069d4f012c0924ea583aa0e52751c27707293a86025858702593a7e07c8a2c9d3b2dfc6a84e9b97c21dfa4a7c951129e1dfa74cc5870ee93a5e10d860f0c853a5632f857b0eed3a4e2e68d589d2309cc1ca4e8f8d322a62746c61f0e56190c0ec8e889d1717943d64e8985a6082c1244e87829e069a742c4390a3e129a741c6550ee1371639488ff9b8a23fa740c65f1b3939fe32f87749cfb182c54c4e7b8e561dfc5f489209cf3115c3174e77873a0e540b88b149ceb02043fa87de9ce71a543984c678d861a32368c6d118cd228e4a488a29ce3187c31286070895240e4a089030c85307617a83f307091016038806f0db5100e202808f080523561a481b71aa2105c60e88d49cdf11cc3ae8d730acd39b61fd85e30f2939966e48af29c9f1924612cc25120539362e886011c1b13e42b04d7f80e201cc1e84bf18a5e1b9434c872896b31d7c5ce8646925b0c7c18d817701d124165ac802d0c6523d627785368dab1ecc49686d50112022c4df88f50fa61e1a47ac6d5125a26fc3d98735137608543d386e30e0e276c3058643120a249c43688f50e66346c1e389c317930d1c59fc2f511f30f7419948f58f661ea42b5c56b0edd1cd632d87c08dab35fc47a87b3179235fc3d98bf111ea1b5438782c11cca196c3d988f517e235fc4968b3f0daa1c3c1608e6511f21d4439a898314ae30a462fc3cf0f0d1cd63d988f517e235fc49686d50e1e0b04732873511f21d4417a8c5f0d2a14f47064c5f868e085430183db06662cce4348ae192a224bc3ac47358c9a23e43a88c830f0d1b5647a8d7f167e0f6c49687b317e202542f681a10f4a30ec37187350a8e11fc2b9857f1c9a39b436a864d157a29d45198a4b06be0bd410a88678c162cca36ac7b3125a39b41118d7f11ea02542f68c3b17e21dc419e836f1c9e1b3436a8997150e2af453a8a33149609e457082f5042a010c30581d710ce076462f4e6d8cb61dc41b4897f14c22b843668e6b83e618c2726c7b30a7a15144968e4d0cb61dc41b48e6994be399e2d28a5a9c9b35fc47a80950bda06843d98bf10a8e11fc2b9857f167e157447a87b317e224b46bf80950bda39343d24e4f9a361d541e682e89c9b180c3d98d3d0f0e393434a87330ee20dbc1e78c29130e260c17a8d44963f08547218640925b1ecc58f892d13ae30f63668782925b35fc47a87b3179235fc47a8b3f1259308e01e8c3c963f35fc3d98bf111ea180c61185770ede1e1c496865b073e398c1768b1f1c9d308e3d98d6d1afe1ecc5f888f5125a308c731c70f07fa1e9a611c2ed1846393a6bfc5eb1679308e30189c71a8a272a496c7b317e224b43c34bf18af6308a58fc9c71cc626ea496c7b311ea35fc1768d3d0d9a1ccc3b8876f067a15fc3ad877b125a1c1c1cf8b1f14662af4067860b0eb22fc418747358e6a1e0a6bfc8f50f661e943d385eb0bda35fc3b7857b08020b04732c74d0ea61b4c29b4c3f987e0c3a6bfc7b30f4e1e942f6864d0cb2196c47c8d7e9cc70d4c6c5853d139535fe1ed839f08020b043a886950d7a14f41768e63157a292c10a860b0eb20cfc6bf4e639ca238363018a43148a35162238b27964e1d6247cc73f0f0523d63d9806300ca37fc36f8d3d0f0e283c1cf8e6313f623d43d383d11a8a1e1a47ac695142618143d987330ee21dbc19e857f0af6342432289ef13fe188c47a88f912a2249c41e88611c8e27dc1b48e0c9cc71ecc3c3839f1a7a1a546ff8a0f0dbe284c30283c713ee398c39987710ede0cf42bb857f1a12191450189ef0c46033c17688fd10ca0c3a731cdff141e029c05287b30ea6196c4f98e5385da394619f8e609c9f025459f85ed0f512c7e3d88d3d0e661dc419e87370d2a180c1cf8b1f088e362c30e88f311f2256c4938861061e0c3406781d9136e25dc512804f049a082c4334b1f9a7a1b4c387870d0e0e261c4e38c2902e22c7c674c5a5150924b6386870f1c9e39447298ce91a7a398c399876f0aee263c61483cb14e20bbc4e7809502f616045418585145e26344e68a050ee20cf434a8603073e1b8c4964e6183d239846d64e638a7a2aaa688c9e3012933a6301839f0e1e1c343718a93153a272c4c58a011392262404a8d3d02f61a543998c290ee21dbc1e5833d0afe15ec5378a2d15020bbc496cd11126624b4493895b11f2241442d861d0c82190c187843d08e2) (ReplayFast.packedGroup 6 0x139466a4f83813e026c3004f8185da2b827bfcaa50b922ac2505ca0b0026003c00888be9efb26444e88a0914922adc0f4835b0ec23d4449e4f7b977624ec6554f7987423dde170896a9ec73d8c54b4f75889a001c4504f738b4a2a8a7b8c60317753dbe42d89be9ea70bbc3018f529edb0bbc5704f579eae257a7b5ca49180a297a7b4cf3d027d3d9e3e38824851f1a8c1474f658d46252a7b1c5a515613d863078b0a9ebf204c3fc4f5d94aa274c7adc95d1e0d3d66570895c9eaf180c4174f5585de3d4e3ac8865137d3d461778c3315c20c4472386070c12034406483a916163d3e2db8cd49e9b0bbc7a4cf490ec13d2e3ae8f4993a624f27a3ca5f0b9229727a2ca950b922a4a7a1ca6f0b4a29ca7a0caa11e7f169455d4c0587c630144df4f3d90462ba279dc93b1e732e7c7834f378ebe3cd61a78345147d26fe1d089be9e673ccc2e685d315453cce55785c915753cc617a83329e5f16a455b45198a1e14642564f2d84e639da795c52d0a4e2c42794c0f90acd3c9e0cf81549e4b16a455d4f238da201d4790c45b0c693c7e16482cd03ad3c761398ed30d193c6e769868a8a77143c29d4f198a32120a3e8c60b0fa13c5e2d48ab29e1f3c3c78acacd0d3e2b12789cacd15a63c4637286769e1f2b347848ac49e1b180c34f861c9e17249c4728f098c0a187277bcef7158e1a7c55f4f0787e61e52782c52f0086123a6e6cac51b9a2952781c51b0bea023c38d4f018a361c6c77fc08f0bed17ce0158029063d17be2f980910bdd3bf639c873d0d153bee0d1810a80a302840284ef9868e0d245124ef78d321aa455e4eed8b522ac2775c0f9146131664ad877f075a27ae2d48a5e93cf0a4434649e38b5222fa4e3c015138d277e1d686a91396276e62c877e93af01c40a949d38c062b824e7c68d0c6a264e0e98992939707a45b549c781ba270e18f831d053e08124dfc2ef06a626ee0f4830c936f0f741a38414936716044d8c6530ee9269e0db835f0839264e149820292d70bd41ee8347042a0ccc60f841492cf2b8c22d84cd0d15256e2d48a7292a30d1c10a82371aa2011a4a5c1e716c525261768eec8037267c00d4939931e24e249bc98b126d24d64d389349267268c4994931935624c2493c99b124d246e4c3891a922725fc48948f192ee23c2472c99711c923864bd88e091bb260c46e48bf932622fa04ac973012922ee4b988ba915325c44544039804e00e2017c969005d220600e8880840f00ac1034941857a3baa028c02700a10136013804c809f009c02740478132011a022c0990089012604c8048808f00c4023404580620112024c031009102564b580948027004c04a401180220252007c00f0129006e4ef801a9273273c00d49379396006a49ac9e7003524ce4f1801a926327ac00d492793b6006a48dc9c70035244e4df801a91e326dc00d48e593ae006a470c9bb003523764e1801a917f274c00d48bb9366006a454c9b10035022e045801a8113022400d403f807e006a01ec03d003500e601c801a805f00bc00d488192ce006a046c08d003500ee01d801a80c3220403040079102001a41cc88110711f9e44087e68103239404047cb91ca1f2a44bc8e5117d225647288a88fdf246c3f747cf92361f3a3e4c91b0f91215e48d88568fcb246c3f247c792721f1a41ac9391069204e49c8812901b24e440647e392721f8a449c94b122522464a588ba908f252c4234833929620ca405c94b101521164a48844905f25044174829928220a23fec9410ff920ae4a8882a900b2544402480392a2200a05ac9510169223e4a888e090eb254443a47f392b61fca400c88f10011fee44787fa90f7223c43d481f911e207a403c8f1100d0646478819090a323c446e442b924e10aa147c927051d073e49381ce8eb324dc3ac484f926a1d62417c9310eb120b6499875888572254215482b912210aa414c8930855201e44b842a851f21441474805909e0a3a0e7c82d039d200e41581ce900320bc0e741919052064205ac80301691ff640280b48ff7201c05a47f3900202d2040c7fd01011fbe3fd808080c31fcc03047ed8fda01823e7c7ef00c1001e3e780068f971f2c00347c98f92001a3e3c7c7000d2d861a18b609cb3180c72c4d79868e35e259ac03316692bb601a8aec8f7f008c3df4b598c062d62641c6cd1905032e1aa80ca9deb1b94646464b8c16192a754c36d1d513a861b68ea0820700cc08142e3813a0b8a06ac02101a9035e01080d683db008c0f641ef804607ba23dc03708f51136012844c889700942254047803e011a022c01f008914c604f85308093007c02440d38042034a779c6531b39081e14982069dd7029477548f5814e23d236fc7b10dbd14ee053853a890700fc2414481807e120223fc03f08fd1186016846080a300e40284537814e14da29cc0a70a71039e01480e681d700a407540e9805203a2076c02901d90ba605282e88377028c0dd404d807201320dec0a30379013e01c804e96bf09ec5af41078076041a084c03b0211088e01e8222821700ec085445d805a1172175c0a505d5082601582088373028c0dc4221807a0882112c03d0449118e016846288bf00b422f4465805a1192102c02b0409080e01582029cbb13a472e43d5805a0f52778c6550ee93bbe0f881fb04ed1efe301860d0c1e001c0f787bf1292)) (q (ReplayFast.packedGroup 6 0x7940ed82ef0b221e141cf830f070a0e0c0648141104e212c4b287db12be363420a82d504521f441305039a06a1e447f4c95f1fd2259281bc611105d40d61d490338ba640c62a28a46a05f033c774902d98720c3a812c2690d190ea61f18795067e25943ed895d10ea257c42f83a107c625e44f885911c8e40ac1d49024a0570e84814c1b1082d0ea61d482ef04fa0f8c1c1502781f22892812c95f10be407c4ae887505de0f8c1d08385061e02b4811c1412043209c2db87cea03f0bbc1d5901d81a20c3a79ec9650fb6257443a895f10be0bbc1f183a1070a0e0c1878415015a05041548f3ca037004c007803ca033183c57044db8cf2136c34048239046211c1308389015a050280bc6c70c6940560218490a0271aac29687289fdf07a43018dad0e063fba808c75f201f24f44a38c3310ea1f6c7e5c2ef07c60e847e5500d83d21892608c95f1e6a30427d8cfb10851402e3768ad09f5f25943ed895d10ea257c42f82ef07c60e847d74fb19f62402629f8aa09f6314fc5228fb1200f174c802c5451525302e15a8c0a9f970c3c1c284151dd2105c056815b05aa035440687f89f630bbc2c883e307420d4c7d8879488533f2c2148e68a007183c5754f878dfe1e4a7bec60b17753cee43d8964996310e42a944299f9610a47a04c058afe1dbc3268f7915a510a67e584291fee30141ad8cb10b9a17642eb8a95132227445048ab91e762ac43b0893d127630cc5cf8f8715d23df47e7c5bb0b6e2c3a7bec35b1ea30bbc7e74f3b8eb63df2658cf3b1fed30167e28c051e0e17342ec85d7152a26444e88a09156e3d445588f8715d21fd444d8fff1462033c1ac82ef0bf616ec2db8cd50752079418a885b10c62eec5e08c270aa632c4212844c9fff15fc3b7864d156a3ff63768af29f0f0fd43c986ff1ffd3d460f485cd141227444c885fb1f0e28c42bf8773067a3d441f1888519e53e1e0f482ef06b2033c7c3831097bf2f7c4df4c05980a2a747eac5a5156d30164b08e0712be30142e68a951faa2ac47fe864d0ca62ad454286ed200314bc7044ffd90361dbc2bf857b14622a1406785fb19613f564af885f137d30167ea8c0515623ff47ffcfb715653ff61778b7c9fab3f544b287db12ba21d44af885f05de0f8c1d08353070a391c20b8383082a2e2c09b81db03ca026c16a8261109a169c3f84fd592ca1f6c4af8d8d10be0f8c1d083531fa93fee2d28a2c9ff316945244ff7949216945224ff58dee1e4a7f9c6951a253fc61f1836117fd3fbe3108ae909c62c3a7f6c6b700c2245a7f5cf070ee6257c4b2833d1fd3217c43587db07c60e8420a8e4704523cc27f3c2611096203a7f2c52f0dce1ca27f1c5770edd3f863728cd69fbf24ec5cf8fdd8dee2bca7edc61115c13f66109820f15d53f5e1d0830e9fab105472382290fa13f4e65a85369fa30b8420a4fcf87523f360f2830c9f9714f42144fc985c2269a7e3cb2f12c22bca7dfcac70a5e2a227aec8b919a910a67ae84291f7e3f1654f8fc38b4a2ae27e0cc6b12753efe7df8f409ee73dcc5494fbf9cd20bbc7db8f3316fa3e645264c7196fe1e42214cf5d1e6631c42148a6914a63e6456c4fbd8fb625927dcc2151f713eee5688df7151d10a67998429155e29ac1778fbb1f6e2b343058e5508e62e0c5484fbb8ca62a442398e550c162b347dbc6c30f0510a62148a3f1f6e29727dccd911e613ede1f18c4d12be21ac10a82f5068e0cca7dac60b1bcd3ece32686309f2f0b841a9841488530bbc79984291f2e291a214c2ef0a9e10a452483e306a60e846268fb192be25744b2885f10ea1f6c7d7c30f070a3ba420b815b015a05f40a080d5101a20927c7c3f3066910a6177854f1f1e25e44dc83e3074231344af895d12ca217c601882f10ea1f6c2b08383070a3ba421481cd026e04f4585880901aa3eb619f830e96fb182c37b8b7c9f4325743c84f8f85de153c1f18353074231344af895d12ca217c601882f10ea1f6c723830f0ac2158c1c28ee90046076c0558037085204dc7c74f5b90120352638cf5d1e6631c45348ad5155a294c56c82ef06b61d8449e893b15c22e7c7d04c719eb629ac5338a5d1e6a31c27adcf3305de3d6c56b8a55155e0d6c3b0893d127630cc5708bf70ac233840ec860b159a1b0c239863508b22a427d5ca9105c2344a7d4c6f7154d3d6e7998f5b14a23e9e6238f069eb73ccc7ce8f0712be306c7ad8f6b156d3d6e4af8c1b1ed625943ed8f5b10ea30cc177854f134227841f1835307423ba418783850706391c20a8137027a070c0f282d501aa20244228b0b0c2209827d2c69d19a93e8e34e8b0e9f430d6c3c8876112762fdc31c85609f3f2b846514f9d85de3e6e5708f5a9ebb3ccc7ae8a4b14c22b147ccc2ef1f2f3c1c4af896510be21ac3ed83e306a60e844658e469f2b182c55e4f938dee2af279dcf3b1ed53e461fb83f516213dae1ad875e98e31d7c1f18c7112753d767998f5d155e291c6028a5c9ebb3d747b58aba9f1f03543e4880e9f0f3dc442d428f83ce0e8c16d8259051d3d767ae8a6b147e29a47c383e3189a3e364af8f8b85ea20ba7c3c7570c0e18243028a6307c631344af895d12c2300c43a8e071f0e15827c4c13d160d3e1e4fa89bd12fa1e1c3c1839f0d2a1af41c2838314ca04ec09e8cd70f8e141c15a87f89ebb0bbc7a98f5c9f0b) (ReplayFast.packedGroup 6 0x339c18780c302813f2e35d862e97232e446238a5106a63f2a7f3c6351fab264c3484fcb9f962e446238a9d1faa2e447e58c4714a22a742c890349f972e4485990b514a22adc85d8353143227842a789650fb6257443a895f1b1a217c1778f5107c60e848158fcb070a0e0c20a8e47061e01fc09b813d03b608a406a87d11fcd42fe4228260a17b2b243028ac0a17725943ed90b987c642de1d08ee8a16b311c5c850b39722311c2a7859114a242c61a98faea15f059c30050ad8a561a6c39450ab84aa0e0a5c8cb911e0d42a64478598a14f1bdc56550a58086123284fc4df0c012f2e258868a97232e442e68bcb213d428e17783a11dd20e14850c8751109427e29f8ab6a0e7085411b4bcb97962e421d5c2ef07552f2e2e6853f20e629225c8cb911e0e17344e88a0914922a5455b83e317952e465c88f06a01f1b0c3c443ab87563b125c8c5d32062175c2ec900f17213dae2728b0e9723175c2ec8b910b223dac8398a189ed7174c2eb85d91ed541ce1ad9072a0731d7c49d8aff19d53dae7b583f306822bcc1d090389ed70bbc7b5893b15fe0f8c5e58033006a0cea5e5c35b1ed624f46198bcaa13b076c188509b8d8618d2807c359213628044e48a9d201e3322673c2ef0756339a84dc35907c630161778c04a13308b43245095808a123a808c2550d192e4650089c9153a0d6c808415b82b62e4484a89eaa12f0ebc3bf8281070542565c8815b212716e429f8a5a9f1f0bd47c7509187c63faa847ca6b14ce28fc79a907385ea41961f98b03842a2c0a82ec347147d3ffe27385369fd70e9c6a64f3993ee003c00980111225302e0f386b316c52e460ad905d1e4a41740ad8b911815316679c894c97230d4c82e815b1722302e2d48a48972341740ad83e30b7e16a44c889d1141241cc3af8ab71816216c4328b9f12ae2e443ca4c0b8b5228244e889910b7e423417783ad06ee391c7a889cb03b62ac47f58a3118161e544af895d17d221d462c8385070613943f89065105e213403e86709fd716a47f5894d173e31347ff8aa29fd716142d48a0913a226442df8b911fd542362d490778b722a5282ed05d20ee4022845c7cf104e0cd4844c18501620502843c473091d421615b82ad046d420e291846f091d42060c785d115d141fe2fc8560a0fb2dbc1875077a0ba056c1f190770a7e291283dc01111c141e60088932a0ef14fc803507590ea0e12803c3530b7e28044c4859105de0eb4803879512be257442f886b10ea0cd41c281850b7a4192605c5d70bb20bbc1d68b9112a6253442f8873173e0c3c1c283830f26030c6054b918bae176417783ad0efe16f45c88b0f0fe22ba448a90750f26257c4ae885f10ea41941c2507585de0eb437f82b50dea0e0c35a887710be272a5c8c2ef172141ce17783ad127a24ec6198875173e16fc1c287950b7a176483250718156158a837c6f7159141b6291860098ff182c41746718ce2098208bc021003e31fc08b506b892227f2834c863184e045a833c0b10ac541961778f51061e1f3c0569063904e0502830c86120bf2104119505d8b72056a82dc82119a92e467a882811722216a33ac67504c14166177901f061e03240a04fb9965e20b25fec5e117f9324e2838560885317846498c6082b710a40ad8a6b147e0f8c1a38fb8a0ab37a44af4fb9a0aa3ee43ca50578c0a298a82ac5d320a7151452e50518dda2992827c4470919413630486070f853ec62e9856299bf063419a415b85de10a47d8815b14a62b6466f8a3b06b20f8c602502383aa09d266fca5306a6337a7f4c7c7030a20940a04cdf94a6337c56a83e30742408c4df8ac3209a2ab47f48c4ca09b15fc3b7864d1eee2b42811c85b173e3134810c5451559337e50e89e50ec224f461983e317972f2c670415b9f6210a466f8a5506a60bbc1ee815b147a30161d0902e82b70f7452a902115ae28844d482ef0b220e846028aaf02b6407c7a88e47061e07640649023209a26fc562504da09618c4361860b1599412e3268f7715a540ee2c3903aa0470e84177882f10ee221c1c2902b2045056e1d082ef10b630cc57f8873110a0cd41c2902b082e105407f815b05b6408a602c2ef180a2b144df885b15fe2c82810ca2113520bbc2c8835b0ec224f44a38c3310ea1f6c80f8f5107420c3c064902107ba40ac0a08384a093026404e8238a08f0abc15c823297971d8449d8b9f0f2a175c2ec879303ca008c7e78bcaa08b109457050439f9e2ba2820cc1b10ed40e617789e1143240e442d8aff10e60cd47af80b1070940e6177901f061e032481c48cb9276251c57f87db119540e64f08a191ebe40e44344f5f866a3b2c7af8102a07321d41c28c0b070540d64af885f1ea2407c1778b8b12ca1f6c4ae887518360f8c1d0902b082a0e141c18e47061e0b540e180c90eba05044f0884b904a209c3e3884b206e098266fd03506a6337a79ec0c90aa5337e81a8f3d19be174c3c190390d2a40f617783a11cc1337e81a903d19be257c783503f888e189281ecfe903d23c1c2e98783207340e436186cd0a8a2aa43738aa6a07315145524b6d82822db41304f3d9e7a40e4579503b8ca61dba81cc95f19bf217c66f4f3d95e640d481c85d70bb20f8c4af885f203e07a42c8903b12ca1f6c1d08417082a026c1708f3d13aa1b344ee503b92be217c80f895d10ea)))) (q (q (q (ReplayFast.packedGroup 6 0x461e10a88e0a30b34cc00d518388921104583499b9f6a266a8c0c60b1bc945fe07c833522fb21bc4288d50a2f7065c3d45179833206e26aac1eb1aa945de36386c500e945d610a860d066e03fc3e3517386d645c6071831ca2df0e7c190516d8aca45ae70f8646a2d331e42475167842a03e4239804319c6236c46f8841103e21c411b8119081e0ce28b2c4350a1a120a8b1c47708f22baa8b0c3cd079e01d283fd07f0915457e1ee915d96660cd28adc56522b32b8446b514d873a0e5414f914ca2af2a848aac5b915b1454e4a9877e91a3033c4688552a2a310b4241514f8ba23ca28a6c17107b1451623384732289452e5de8daca29330341874b1d866a2c74434514787ba29fa8a2c4ab1521450e1cb82950739398617683b71cc145061d38f76a27f1ca45cdcb9b0ebd44f615881c904bd44ee1cb839b058e3b3289cc1ff0c6144de1db835303d244b2717c3e905da38bc57751358c0a1b9c30e913399ae44c66158920a25f0cd488783e70fe944b647b885f2257187c894c75706191e5e3cb8dc719ad449e26b844aa24b07fc36386c506360c7c0bb8074a2471824178882e960b078c5825121877a447e359877ea23b18241788ae09a671bb469987930c0644744918d8d189e0cac4175117806e445a88ec6ed1a661e44354911b8bf21ca2699c6ed0c061aa44af895d12c223dc6c68be91c0e2d8c30e8c5d189e34cc3bf8c0505120704270816b0fe220dc57781eca23315145045117961e444288ac8ff0e55444e0cd8106a22314140c78ae8a21f0cd415b8336a21b030c885c2f3061d442632b9107809612aa586c60b16194416314862b09e5440e008801300754406014802d0ab543fe2ee8cbea1fb1784630506b813e02648354bc7925e2f1a87dd0f7070543e60678cc9166f2cdc18750f7838609f413050f5838e07ba5e7cbcf129943ce47b8b629baf07646eb50f181921f1a834c021003e08c45c5906912e943be40f88dea1db1aa439450eb84c20a9c38d50e990f6255a65dc3551975439e15183d0a1cb2ba48268bba9bf307a46fc50e39a0643866318d62980b027c60250df8dea1e4a5f7c6d717dd43762238d02a09341240f48a0c8887110c24550db806e00cc2b250d98dce1e4a86bc7f521ab1f7c02350d388921aac80650d189c22c1a867c63915c13ff63af893b173e3ff2849c3a11fa1232e4df8ab082b7232c849815aa1230d7c84850938b52424c52f50cda19616fc2de8cd4a1970ebc863c6af0efd34ce62786a91a662d8a847c28b0efd056e4658a6b02b629a484787b514ca431c2e685d320a6297a864c6ed0f26257c6c68e38a18f28fc1a383e30f2a25847038a3f05c2431c2978ecea18f0f8c3ca89650fb628fc170841b036210541d183a5218a2584703895f18ca27d44de897d0dda1cbc2968f2b161e1f840238213046d43161af81b70835430e356872a841f183c1078642a11f423c465c1892096232a860c5b9154142c63298c20a09716e455090218a7e3c92465c18914aa056c56c88cb0f6a2b4c1d082e1218229543da8ad305c20e848108a5506a60e8472381d90f6a2b4c85888831efa2b34361904b0c6142c652a82e1216143065629021137d42ee3f187eca16326dc52a5031836e0352810cc33110a26da803c4731ff315841d4c3a909153df61778f7c89c714b427187289197062452a8ad706b60bbc1d0875f127a30cc67083dd1195339e23585608ce302ac08141cd839a19c24d8c85f061d208e2c389b08313062467388230b722912411cce703120f8c2d48823189a14f452348238a9e208a7edcbe910d13ebe2978a4299cf062467383e30b7216a48038a949f3318c431a865308b9339e0c48ce71ea314f429f8f329bc71c042388de318c1339e2a783e30b5242c43ca42dd85ba1abc3954c05813a1cba2b4cc030ad1212e04f8f2a87532fdc45641898312212c52283a90b9a174c8188a4897230d5460243a987523fe2425c1891096173429f8a489097153c0c483e3137225e43ca895f12ba259442f87db2172212c52482ef07420f8c43a8385027a04dc1c1833f1b2a391c18782b1039209f47ed484b8a9e1644411c33f1f5d06265c8815b19ce06247cc85cd0ba6408455c418985de1ed442590b507c60e841a982e1082a221c442888310be21d45cf830f1c8e3d441c287950f262ea40ae81db0312173437a86e713a228244118ae8a16b2a6c859c5a51569212e2c890b512be25744b288750fb642cc4255059914a11ea425c85f05de2a6c4ee899d07c60e841a9902b082a0c3c723838507063d4416a80ad03b6212c82c50b58b220bbc85a8c010bb20f8c1d0835305c21e4c20a86f50dce221c442885f10ea3d441878e47070a0e0c056815d03b62db285ac3e3189a151455450a38a5e1cba673c2ef0a9e14fc67389e5134a2ae42e683e307420d4c3ca895f12ba259442f88750fb6391c1878f5107060e1485c841503b604dc09e82d51fb540d62398aac99cf153c5c8815b0f6a339c81a895f12ba259442f87db214642ce1f18f9787423e5a851c87505de27744ce83e307420d4c20b8415061e391c1c283831ea206d416a80ad03b63f6e06a8809108a2c2c7ed8260a06b0f8c3ca853d1e65339e0ad8b9121760d643da83e305de1e543c98ba90b9a17644e88a09156a0e8485c90a30dea221c3f7885f104e) (ReplayFast.packedGroup 6 0x3f34900894511de2fdc49e8c3323ce25dc176897112d201a40148027003a03bc09381a90372064c726839715d20e7c68a8fce8fcb479c4bb82ed067e01a40148027066a03bc3f281269f9b479c4bb82ed067e00a401383e51d66443c20d80ef23f920061d98fcc88d70034005800912660cfc3b0893b15fe0bb4901833f05da47bc4c7800d001600244998761127a30cc235898b12762bfc90089470fb6200419a833301fe406410d9226a4530ff41ca52278ec224ec5fb897112d2007482185d122c6158280cc3b3061a3b161418414900347bc235833f05da263c006800b001224cc3b0893d131624ec57f920117ee25c44b4801d235203fc76290190ac1098e40083b304c53b163b089470fb624f4619897112d23b128d4c33f05da47bc4c78761127a30cc49d89470fb62fdc4b889690ac63b168408971003a17ec7e783b31a2b2174186452981921fea235d1ef131e0034005800912660cfc3b0893b15fe48045fb91e712ee0bb42c18987042e0f94235852901fe3462294c761128a23bc4a188b3127a30cc4b889690a521f849148ae88a53153c4058529036a103406a830e8a53202c2a78971001a002c00e80091d8a035418783b3161e14fc29488bf0b921802235c009001a002c10b83e523de263c499833f0ec224ec57f9201128a23bc5fb91e712ee0bfc4b889690052009c113837108d64204574846f20da46a42b3446b85fe089c1b88009001a002c10b83db0a9e24cc19f8761127a30cc176880b1a2a11ac762c3b51d893456004800d001624cc19f876112762bfc1768d1488d747bc4c7833f0ec224f46198009001a002c91088dd23ce25dc17680690052009c07780ff024a03540dc8193061e0e7c1cb4217801a002c0048933067e1d844a387db12762bfc8f3897705da0bfc0348029004e0cd4077846b042e089c1b881250fcb06a40dc8197032647e2235c3b5036a47fa10bd1ef131e0bb419f876112762bfc19a80ff0666153c9008bf712e225a4006800b003a00243f283b30a7e22fc2e485a70ac22c3c3f6846f08d62ba410b87c68fcb47bc4c782ed067e1d8449d8aff066a03fc90089470fb6250c459893d1866479c4b88969061e1f9420a5221a3de263c8f3897705da0cfc4b88969001a002c00483dd0742488449b92270b0a160c49989870ec247fc49e89431276251c0da81b1186622cc57f87db1c8e0c3c7988335082a02ac11487e59d660354404880f0fea1f94914c0452105489e004800d00164884912d101126d488e7bb801aa4430bfc035806906ee0f44006800b0012488465589a30b72355c49a5221867e0e8449e8c331c8e47bc4c783dd12762bfc90082ed128e1f6c5fb897112d2007420a82831d66410c5b9c5d116e5487e38387bca35b01ac034800d001600241cb83d90f5e46b28fcc33f001a002c004841719e60e7c8fc521d95d20ecc7e7521b872e48663d783d8a42f42ec0225215906a07ba909c5050c8148463ed8cf2a41f0b3c204520d85920252905c27107fa0e72904c3b707d20bb419f895f12ca217c43587db061a0ccc1149204a40f1c0c3cd5205876e1052901c3e5043a0cca900c2ed067e0f9c0808334a03b0ed480e51ff8ec2306420b45e18bc211bc2b051fd8352049a679c33f07ba33ca8fdc55d05da0cfc006800b001203bc085819b066a06841ee91f9872e23728fbc195021547d61f48ba6a3d70f641cb51e78012002c00691eb1266332449d8bf723ea262c8f385a523da24e28fac00d0016002429f88bf0a7a263c8f9c5c91aa147ae004800b001a47ac8f8d1d7126941b62e8906ca3d70024006800b23d624e48f7c53d1316003400580090b4a47b62a288bea3d70bb419f806b00d2003400580090aba03e48f389370a7e22fc2e48df50ac626ac46f87af10e20cd41ed83dd0f521e9c46e851b1e4e17c41ce808f23d309dc3428782a3cf03e40db82ed067e25c400e80cf022a206440b8c3315fe2fdc1878335221e158c2b285b70b760ecc88b51e58ee61dbc32a836ea3c7180c223919a9d7308542398eb8a3c31bf43fa43fb87f60cd48efc18d0f29431e1de90c6a3bb0fec07a8334a3b71d846b9cd730ac9475e006800b0012475c4f1402d805a00ac328863690ff1f3c43f51d98c0639528bfc98307e60bd42e9917ea3af003400580090b7214fc49b51d58d3e3b5a281c50323a7108c25d51d190e20cda80cd01922c5473e0808562a39b183459a51cb8dca47263058d96a38f0f6c2e387aca0570f848154ec787ee3b1a87cc35d21f1059620d8165082947160b591c382ce105a379c6f30bae1e428e0c5ff083946fe16c8ecb0e5546f61d3877e997332e43bf51bb83d60ecc18651b985720a2c58851b787f23b2c3c951b584e21a328d9c1b711e146c61f48332a35f2eec30c8552a35b1d8449951ab8eba24ca5e6c75f179a24ea8bdd17922f606e28d4c0ef035204928d3c1b7082e221c60d888ca34b1c3c3868094a3473d645794ddf8c060854798886910da30ac42088b3165e187411b84910c861a54169851f1bbd468630386091615467e4209190a33b0b8410a91150c85466e6b6861ca33315fc8cbc36d0ee546561708232a327210c1709191842a08ca8c7c5b9131546367038d1293b7276c18749b785c226da8c5c473109e21446714d47819e351c6a8518983d20b8489688870829)) (q (ReplayFast.packedGroup 6 0x17ce006800b001201ac49981930ec224ec57f895900d225fc79888dd1dae17ca117c00d001600240358933032625643b089470fb6266c20b841512762bfc4a188b3127a30ac034897112d20074143816709ca1fb466a883513560ce4199817f0eae0be417b87c7087a18840f6822f05aa124424684f90fe926ae4b884e5003a064c4ac800d0016002403589330ec2251c3ed899b082a0a1c20b8167161e21544a188b30fca0aac4d182e3131608b42238c728be717cc49a49a3836a0aac0d887e512e225a400e8cd5161e1fd442a82e3045a14f4841898e933701a44bf8029005645ba4c3c0ab160d260e22385528fcb0034005800900d624cc4ac819300d225fc014802700562b6c49d894715fe1f6c3f2839f082a105c16982e1035206dc4bd897706ce049412480ef04160ce24acc009001a002c1ee88dd00d225644bf40cd8e4e1072035c06912fe0034005800900d60f744cd406b801a002c004806b003601a44bf802900560c7c1b588f106d22384190839f012a064c4d189390a7a15ec4c58987036e010c2978417110e206c458811b0aa21242035c00d0012002c034897f005200ac18f836b11e20c840c9806b1356475c49a83c7019a45fc4c740cd80d225fc014802b06420024005800d23ae24d41e3898305ea0fa418f836b11e20da4470839f012a064c4b889690a7a15ec4c58987036e010c6a78887110a220c40d886b10ea2e7c08c811b1e620fec1c28ba90f2a03c40668211181101ae04a8029005601a44bf831f0ed601ac006800b0012327c1ed83dd11ba1e9c73187a9234a1c1c13b819f0739327e00680090016268c49c86d523e1268e0068009001601a44bf802900560c7c1b488e1042a064c1b588f101f20ce4435888706420e7c6a6499b91ba25662f991f0812b0024005800d00d225fc04a82f511ba17cc49a9101231d1f96034897f005200ac19045f3805200ac235c3c70641085e47880f906710256034897f005200340058009005602541ee88dd06420f1c8f84095812a064e034897f067a17ca04ac06912fe00a4006800b001200ac04a886b10e2221c4a3875f13460c7c190836b073e35344784095801a002c00483330326221c60d8095126601a44bf8029001a002c004802b063e22344bb8367230d025604a833283270cd4077806912fe00a4013800d001600240158321073e105c0d4812723650256034897f00520034005800900560c7c1b4918680d302544d583e900d2064c4ac89650fb61f920c9d1ef131e02544d5886b00db257c64e4069a3de263c04a89ab0ba60fa48f3897705da0cfc4b889690052009c00e821708d632ac4d185850b0e262c4c3806910d221bc4358c3310a2221c4af91c50ac617842db90190f3203bc0808b0f024a2ba40d48c9e80d30bb48f38977042e02544d5806d07d20cfc0348029004e0cd40778125035206e40c9895912ca1f6c8fc4959a3de263c04a8c9d135511ae04a89ab23de11ac4c74217a3de263c04a89ab067e00340058009042e24cc3b0846b92b224ea10bd1ef131e02544d585d307d2479c4bb82ed067e003400580090b0e0db44c388e1164221bc4288cbe80db34540cb91e712ee009c01481a1024a023c8f7898f012a26ac1f485d305da0cfc035800d0016002403682e906da11aa036cd15032e479c4bb802700520684093812502f602448f7898f012a26ac1f485d305da0cfc4b88969001a002c00e80091336261c10b858506da1dac4c588e100da1b8c3cc895f10be21ac6018801203a0ccc2f085b704222c4268ad1ef012a479c4bb80690052009c00481b9021610249078127024a024c160899b042e1dac036c99b00da261a10bc987012a26ac1f491ef042d266e8f7898f012a26ac2e983e923ce25dc176833f001a002c004858708d724cc3b0893b173e2bfc5fb8799066618fc2b0406d812a26ac1f491ef23ce25dc03684850a6e11ac4bd836d042f085c2c4446b812a26ac1f491ef131e0bfc006800b0012089c1b8876d0ea6006c23990c8812b47bc4c791e712ee0bfc0148027001a002c004922111ba11ac68a809510da21bc70388511f9a0ffc0858127024a161c1b6876b130e23848bd899b0f4945ee006800b00121b8c8d2900100353f367e682ff00120034005922111ba11ac68a91e712ee00a401391a9024e45ec09251a99f9a0254438894700120034005922111ba47bc19f82ff1df6066c8d687a8a2f701ac034876b0f4e1ea48bd819f23d53f3604a886f10a20bfc004800d0016488446e846b1a2a47bc4c791e712ee00a4013810b024e04942c3876b130e1ea44cdc5c7197d025617f8009001a002c91088dd08d634548f38977067e00a40138fcd024e04943b5836d11c202544cd87a70f520e5c1ca851b033e48324cdc2ed1335025617f8009001a002c91088dd08d6345401491e712ee009c7e68125024e161c1b688e1130e1dac8f7898f05da0cfc035806907b202544cdc3db164102563d387a90dc6146c2e3917b012a1c4c4cd517b80d6002c047819f23d20e727e6c46b001247bc4c782ff00d601a40858efb034247ec90c87a89a2b01ac03481b9032e064c90d917a88d70024006800b08d64894004800d001624cc19f876112762bfc4a387db08d61f947e691a923de263c004800d0016488446e8933067e1d8449d8aff128e1f6c23587e507b6) (ReplayFast.packedGroup 6 0x2c1a7b4c599030e05847b452518f0e1e0c1e58c2898bf317c57a524f91ee217c8948620a49b1ac466951ff8bf647fa925c7931752064c1578ae8a49323e453e5247804a008c3125245993e0bdc3e3524380c2245c35a52418ebe2ce4681523f81ba03940aa523d93de0044009800f11e1476617691d8a4770bb419f8332a2cb12bc8b284aa81d702ec07552398dca298a91bca3f14ca3ddc52b523599d629c2014c20b0caa283c32f89ff0cb6285c91a865b00ca019c32a86db0dc202140438e41044a00640ea80290d2548d634a86030dc6190c6c689231a2d48ce05280a1049a1db4124523186c606dc3b289470fb61fa420b522f88421582916c0850106021c29f85610b92282a868c765128e1f6c0db885d12762fdc2a789af012e0214041896f010e108491685430a8214fc45d8a0b037e1724838816921a148b62108765128a309c0db89af12de045408d80f309121384225889911422c2c3f381dd009148ae34a872322c31e241cf841c801300248b051038012440a5f7c00917dd45de0049176a24b0024892501b8012406a791c0091e453c760048f1c9e5b0024796408b8012022a78dc0091e35022600480888077002401d408d8012023201fc009007d1b4600486d09cef002473b4ed380123b4a496c009125930a60048c2896b700245ad4b1980122c6203ac00900e92c560048b1495eb002457a4b1780122c5a913ccab244b24ec910c2ed1ee1486e04b896f2433033c0db899b241b046c7e787e1009139861a08e6095f72bec77a51fd89e2117a8fdcca91a0547e63728fb49c57182c23987cd1c5547c63ae91ef925e24f28f5c6051f3d47a649e8c2b1811479e2c18126a3af13a4266429b85360baa8d3c363234d46ce0b88152a35b173470b51ab92be306c8d551a9852609d270ec5dd1c3946961a282ed17a1463e1a58bcca2ff17345be403d801200f449988bb15ea0f3c8d28765001224ec57f89431c0e24f461586c311ca1af400d803d126622ec57a81590d2a00bc4548881231e44fc3958cd72026149c16c82df19aa1fc48bf8837129244ba8d2c33d06c60c7406f88f0974b0fa45d2518f801200f449986bd00361b0c47288bb15ea1a541a5875f128e1f6c4a28c27127a30ac1e7802f115222045b186ef03b20c8406080df01ca23c449b81b710ba1bc48c6c11501ea410a8c3c34b174d45fe004834b0ebe250c7038159007600e40178881227e1cac66b852f05be238448d884b01ea0404478893906ce037c2be812a807b002445d8af5079e355c01e517b863a0c841b48204807b002401e88bb15ea0f3c35e801b0d921b2c36186950112022c01c893108120bac1f4917b063a0c6c0b7820517f2094446e865f12361bb4732c52f1cc945ee00483cf003600fc01c808d06d60da447888e1040a0b8419080e508c61e1c3b58539094e431448d918d111144062f183ed0f31432622484411609420e5c08477097a201a7c2c6031a2a320c6d88f849f9b1594282856299072d8c4a58c829f0b3f645748233050e2c3a6d8c213208e190a0c1c0f70ac6060c08a4d1583ce320e0ee8b069357154c0f489ab08820c4418a875705e605ac30f87c7051a1fb2639c5dd180126ae0f182f10621268e07c8114933f1ec43d3499b876607ac18a499788e6263e2e4856093170b6c0f3823292ff0f6c3d4497b8e0e1e9a4bbc43d0c0e18824b9c2d3082925c62ee856292d30b6442549598c06190a3f2c3ed162117ce2ee879485ab1ec43d4422f8b92158a10bc60d0c1e1f1a0e5c7110bce1eb20c9c18103061e5204ac7ad0e721ea2035c6e500d30b841db8e7a805b1dfc015cbe9110900a62cd84cc804f1cac00ecc511245002e15b800a801b072c0e0830c80170aac20a400992e600a4006800b001200ac034897f032601ac49987e5133e009c4cb8321073e00744bd802d0d2a320c76b8934803b0034004800b00d225fc014802b06420e7c4ac806b1266064c4b88969003a1d944a1893b128e2cbc57f87db082a105c16d82d5042a0ccc3ab83390c8e190c0bf85f30a0e059c68a4027801a002c004806b12661f944cf8959032601a44bf802700561d8449d894715fe1f6c4cd8415082e0b4c117891b012a263c4bb865d1346094c1058367042d25de0c98959001a002c004806b12661d844a387db1336105c20a8c73050e25c400e81b512ee13943f64977801a002c004806b1266064c3b0893d176224ec57f8bf712b2251c3ed899b082e31cc20a8287045e246c4bb8095131e238416a89ab131606d46d88943108201a44b4801d0fc6203402380d30aa6186c2208235041a1f1a6d8c97112d2007407c81ad1aa215942828d158fea3e1204ac095001a002c004857d236525de4ac800d0016002404a819305f20cd407880ff12ee15f449c4c9f85f22b82639c00d0012002c117891b0326256403589330ec2251c3ed899b082a0b4c3f2899f0be6082c4d19186935701ac04a806912fe00a401585831b61268e013802b0cba0932117c193001a002c004806b12661d8449e8c2b045e26ac4d184451813180c30e49ab801a002c004806b1266266c117819312b21d844a387db082a24f4615828316c5268e0c98959001a002c004806b12661d844a387db1336105411785f30556105c4a188b3127a30ac3f28971003a059c587885513460b8c4c58229207d))) (q (q (ReplayFast.packedGroup 6 0x332c30e87290e564c444ff84390882149c141822903da129c418858d1146157423d443394061d744a387db0eb6104c5118603021a029c0508063086611f44fb898319b22d8c30e81d90872129c2c68ca50ade4afc1cf87810f4e0f6c6a6456f810a019404380670f121a3434583c704ea00642b74cd98d2a1e241e389fb07ba48c24c1c75d128622cc3ad86150e3e180c05280a1010a01944ff866119b2332c5b2852f088e284c34a81d9202a1a343c489f3078e408c126447d94061d7449e8bb1019e11f44c189fe88fb1d7449e8c33140610cc4a28c27090a11f46d6921a88fb1214501875d128a309c49e8c330eb6185438f80a701421a5434b8a130d160f542548663044e486a219ca030eba250c597860308ce19043728a13263e11f4219456f8a8a13320d7c75d019e251461389af012e25bc6d68b6303d63f3c82187e1035e4ada219c603010e27fc21992cf199511f62098a23010a020c043806708fa15142a4856f099a22ec3d68b5708014c7e043843509054c762a4854711754c6e1768336a6334a3c501531787721dfa98ac5f10f494c4e4d7809712de03d40788aeaa45b14f49168a06a62318240e0861ea61f1a5c395530d8c0a1a5c6b0530b8bae3182984c7030f260adc4ac511f875e447a983c1d91b7f1d746df893ca3d347a43ae53058ab6150422f4edf85da3b7a981cd8f0f314c06143828d08394bfe14282e2a5fb2c3c97dc7e1008d4be610481d6a5e71a7c3028d0d0c3e0e7c708c1d90635104e20989f31c224b9a977c6ad19a94b9e1f492e69c234bac20989f3068e4bbc4af8c1b0ebe286c3768a170f6a3842977c083010a021c23f8a0b25d61b8c20989f3068e0fa43c684090dda1bdc10a8a171426384435e87b50d161a3450d84cb0ebe4bbc49d8aff24763cc44fb8bf913f54bae50f8cfb8106021404385a9141616e467d52e78f26257c970c6032501104e05380a5014202142098a1725d61b8c9798a1b0cb61d4c3a787b50d2a287c97092e6a5eb094497a8224a5ef15342a588baa5c30fa4970895315dd4bd605280a104a6074412852f386961d7c49d8b9f193a020c042808706961d7c49d8b9f08fe282c978c545140d4bbe041806325de00541398152a5df021403288bb02a209d223fc5cd193110ce219847ea5d74bac49f8a1aa5d70fa49758792a5db1af43c152eb8826285c32d83e9014a0284042895f25c24b9e4fb836904a609440f88224a5c321ac97092e725c6280a973c0a501420cfc176923b1646082c4f7836d04a14b86435885f014a028419f82ed2476082c126825103b20db46cd89ee8827104c60b8a1a88271c7c3c680a5014602840428065010e4b84501841325ce27bc1b6857f025e02dc6168c0f0f7227fc38d86ed0c0644c434a869714261a343c48319078e408c12452e788264b8450180850106021c97385cd0a8a282a974c2d920854b9e1a481b7044e0fa404b896f1802257c4b1896511ee21ac47787db0b76180420b841b0a5a149c142872725a61fb48ee8835129132061f488df18061f6c475895f1901104e50385d3082627bc939cd510deb300c0364413a5c2280c50385d3044e0fa404b896f021a0db4939858713fe14bc2238c6f11ce247c45686f50c02124420980450d5a3f3c3f046f58a5e174c4d7809711ce247c44188ad238a18042db8491091606c4022846f0fbe4b4c3fa86f50e5d4b8697089ff0a5e14f450392e713de16141b69272a5cf174c1f492e5836e2fec4738600a5c30fa405380a1010a020c0438581181e197c79c84ad0eea0cfc176846706da27bc97092e38a7a281a970c5d31646360c79452df8d2a2caa96ec3b71add4b6e15c8ae8a5b3021c033853f0a8615042668b5711754b5e3ca818b0ac502de05180a100c604bc09680b701d94b561a58338a5a726bc04b896f1bfb0b646fe52d18d5e0b7c39552cf8d2a1a2a966c3610ec54b2e37a83f90f254b261dc86af1dad4b1e07b85e30ac54b16357877f050a1caa649c50919252ff65fb8b9f17f94b0e0fc8320a5830fac381879297bb010c1af8bdc96ef10e45bb52bf8a9203a419052bd8772105227dc4fb0a121ca295dc3e916454ae63018ccaa56f012408d52b585c236ce6d98414a5670b8420e4d6786c6359c3b152b18c1619e2957c0cf13dd4ab61e38d2c8827104c68940cd819a1802955c3631a994aa63568fcea54f07040f652a5850e1052951c6950e461e241cf8414a5431d7459c8620a53f14f4241529d814e028422c84a8a53705441cd52998d3e187a94bc3ad061d4a563548a16a5271b8c6f35291918a14c2947c5a514154a363ed8fc8a51716a450552898dda315c2e987d4a50f0e7c18a5285844a0932941c2e10a5e1cbc49192819b1a350293fcd29143d44c629784470e5244c430e527d8b72287a6e9c0a7014a1a5434f8dd2a4f71b545038dff0af2283a93cc2f51f7149de5708869164549d67ac85f2817f02fc085527381460284041926ea4e3150c45d509d85e24272937c12f025a02dc085526d8a621802935c4ad22a212ba934c48308661a2a65bc1e9196e26fa933c3c70729499634b8676a4c729fc7198a76a4c309cc3485259863e0c6c0bb9258a4bf0c6c92ec3c3078a01d292dc31f063618c4319817709e249661518074a4af0ff438987aca1bf0ab486f525586d20dac026525385e6) (ReplayFast.packedGroup 6 0x30ac30a80a5014202140418087049207648688e3d07b6374c79c82071d5e46926e9c1d914364bac3ae893d1856374a868d2eb0eae0bb430f92ad13ed3a9e1e387889c7b02840528211049207646dd89fb25d6286c1a5875d12762bfc49e8c33185603344f780a3066a03bc09280c1062227dc6e9c3c719b936ee9758a1b069608443ae893b15fe24f46198c2b019a27bc05280a301420f7417a8333066a082c0778249024a076467089f70632337666e87888423286c2098a230c8a4bac3ae893b15fe1ec450b80cd13de02140418087067a36ec4fd82f507ba0ccc10889f306ce35ec79c4211867a251c3ed89431c0e26bc04b896f136e0b84108839f07460e9467f87891e5638f26ddc377067a286c2098a230c8a4bac3ae89470fb6250c4208e070f62285c06689ef135e025c6bd89f706ce0f1c4f9878905c21a54398872b1a2613f42968cff1b761fd410a87df008e08da6ddc4131446191497587b1142e0b844a387db128621043bd809712de0f94108841502ca262c43fc87f07812dc65b884a69af7489c50d4d359cea0112684c0a30142020c6a68126994b09cc34646459436191450f8ca51a1227cc1b08765173234244f98361127a30ac06689ef16c6076476b839f0b7234c45014d0986961d9406689ef06ce2e6449e8be9019a27bc3bf839f0b7245c45014ca5943e2e640428083010e3ce41db8cb88c8b286c65289ff010e021404186451e720d5c06689ef01460284176875f127a30cc6848d351406479c6a6c5430a7a042a69ac087010a020c79c83570ebe24f461982ed203a34d43c5839f234a0c3c6a6861715c134d6176875f127a30cc80e8bb112761a5469a8d4d985603244d7809712de16dc2a886250c3a07ac0f18607160d34d68d783109a13021c04280831e720d5c06091488c8b191450b8787073e0f1c4fd8d0913e60d2c06689ef06ce27ec05280a10eca24ec57f8d35063209246a4c20b167d34d605180cd13de0d9c75380ef1a470f7469a4d0986c21d7c4a387db136d329650d8645142e14bc3c18695194a27cc1b08b9b1c7533666158c332255329630a8a1b0f0e019432280670f061b6c34a8a170a5e02140418063010e32945018cd91e720d5c3b289431c0e1ca437192d907a133666528a030f061a5406689ef06ce4c1c6914ca59952478a322c41314461b7c5098605014e02843ae893d128630ac5978ca513fe1e0c34a861d0c3e10e432284a7095e119c32e8d48994b104c51186df1949333e0d88ccd87ce105a652c75d12762fdc49e8c2b142618143c186951996280c9168c698a7a11cc50340cd819a4baa5ccc41314461aa46e98a1693071aa473040cd9306033447e87db0f0e0e7c1a481b7082e2e641e38dba9733260c2098a23019a23f43ed81b70f0e0d241cf841707b61ea42e3841d055a21940428083010e3ce46dc80cd11fa219488688f317ee26bc04b896f03c60bb41f3830f019e280c29e8a0722c63ca24c1c0cd164a250c2098a2325d61ebc667447d87ba3faa0d7c479229d03360d780cd143e0214041808708f915be20b841d055a0b8a23ec53f251503360d780cd142e180c2098a23010a020c04387b108fa27fc29e853f140e282c2f885c925261e9223ec41314461b7c2a087b10f061a5430180a70142021c5b1861d0c8a10e494f84a6835f280c0668a170826288c93f8603035e286c1b18763128a309c4a18b2f0dbe284c68f80a7014211f44ff856f16c618743228439088212bc253865d08ce27cc323894b03ba08ac5cc8c688adf104c2198a2288fb280c0668a170826288c93f8603199610ce34a8d3c835f104c51186df1a1e49ec34a8e3f0cb23332073c0a50142021432f9284819b4bac2098a23019a286c3d78783035e1a54301810d0826288c0428083010e3ce46d68b630c3a27cc0ec80290866185405280a100c6019c12692330cbe27fc2238a03260a150c07344338872180c05380a1010a021c1058225047a00643b78d09140e120c07c84a91af645b2014c0a501421dc40148248835f06dc2098a230f5e1e0c3c38349073e1a540428083078e27ec3e982f507ba1e9c20b86e3110e22244358e071646335c3948a0713e614bc1b48e9513fd03361b1875d128e1f6c4a18b2f0c0606bc06681b70866190423e86950f120e7c1e38dbb082d11f63018b6308fa1872219c1af0eba251c3ed893b17ee180c0db922b16c6187423e922c819b1d744a387db010a020c0438f39019a10cc0db922a8867021c04280831e7203340d7875d12762fdc4a18b2f0c062d8c30e84330c8e11f686892e2886718fc91640cd835e153c3ae8945184e250c5978e070c0626bc04b896f12b2190480980cd16c61874394872b262207ac210852f0a4e0aac225889911422c2c3fa806101f6032a066c75d1286381c8098b2f0c0619044ac89470fb625144778c27012e25bc34a86ad0f120e7c0db80cd00163ba488b8331019506be0428083010e280c21986e308fa3ce40d786950add06be3ae8943165e2564703860319961ca43958527055606ba2b7c75d127a30cc5d887e9019e339430d831488fb1d744a18e0708661b8c8098b2f0c0619044ac8a03128e1f6c4a288ef012e25bc17f847d0d2a1ab43c4839f036e033400592310b76445a23ec75d12862cbc301864108ce25645018e070eb6043405380a116c6)) (q (ReplayFast.packedGroup 6 0x14f438c8dc90ad6288c7f2931d124607e4066456b8f5e15ac7204dc9940e00a450781f326393716192858a93ef285c51186e71b9234da48cc2110052283c31786951ba235e450b8a130edb14bc3728dc51de908460148a0f13ee281c48c8a1b0c9a195450b89f308e61db4108863503f238e42b084730a5e0214041808711b622cc247804313de376497b93189c73021404180870b924bdc5054211942e14bc34a8d7914263bd46c682108edb246450d89f7140e00a4507864d142e19544f98e37144611cc0428065010e019c3b686351af2284c36e87190dca182c72085c71bc91db60148a0f0c9a285c32a89f308e618a44c9876d16ce3bd4509868d0dc638e23b6c029141e11cc3268a170caa27cc0438085010618a40328203002a264c29780a30142018c456848f008627bc811890710a215842b285c901de282c29f80ed024a1db4093502388e614bc456848f123e3bd4509868d0dc642643974e3788e614bc2e986ed18d638da6bdc029141e07e42a185411175330e21b84cc923327dc5038029141e246450b8cc315f22d9c77a8a130c6a35e60148a0f0d864baa661c9f7140e246450b8029141e1d6c242866903fe2bec50981d9010e02140418f39234a0e7c66183b7143d330e014900f141d24664fb8a0708e600a4507871f0ca237444f9834f198618d40ec8765042a26bc4b78943127621045978aff17ee191c32487570c16183c64990470e0a45d448c4cc38ba6330a6b5c36113e527de0148a0f1ad6285c3268651143627cc1a78d6b142e35ec6bc89f69e571d5c8d84e73878e403a6bcc029141e37446bc4d7b9ad635ec29e8a029ba300a450786cd25d535ee0148a0f142e193450d876312762bfc32889f3042a0bb419983db12862cbc8d88a231ba21e9c39e8d7a9ba31b8c6e886429af7153c50b80a7014a1d443d687b10bca423450f4d6b8052283c032852f1ce6286c32a89f31ad6248c6bd82e11c761cbc34a86e30dca2c6431a8a1303a61a325f2c04317ca366a6bdc9f30a5e35ea757c6f1208535ee0148a0f1c761a546bccd7b0c6935ae7398a1b0052283c32a89f3068e39cc50d8029141e195429e80cd1b1a21ac63288cd0a7a280c0148a0f0caa27cc6b589ef008635e26b5c029141e19544f98215014602841b5857f025e04b406080ef066e1d5c3238553091235e2066c86b13e6028c05080850106021c79c834105da0854066833713de03bc2bf8d6b024d39ce6288e730d2a00a450780850106021c97587890c6a0e7c0ec931d03f2469479c4e73924614bc67d8729143e00a450786e30dca284c361868d0c6a074c98e4e3d9286210404b896f05c238ec689823909be4bf26bdc1f92639276e1d689da9a7f0e9c4db4d098caa15e267cc029141e195405280a10dbd33de0718b9986ce0c7a36fc1ff19f119161d6877e8af316142abc36d0ee9104e1f4923a88230a24142823285af47444844211924638ea066c21505da14bc0218c6510d622c411b8235066e405424782d703b610842389312817f2fa45774029810a020c0438413144603344f78211173200a43d78a1f0aae376479c857912a602fc2bc89551c0e254c47b82110aae104c51180290f5e287c3d98a170822185403280670dc22e6406689ef014a0284042836d0eea197c4ff852f16c62fc439481d914261b8c12492d90c8915e60438085010603344f782110aae376479c8413144635ec01445578826288c10880290f5e49fa05fd13713e500a60438085010602fc79c8029143e2e6410880cd13de10442ab87731a120cf417680c1076e276a2abc02924fd104610880cd1a7e27ba05fc029143e084406689ef1bb234a2014c4131446084406689ef00521b7c05f927b185902fe1088413144600a436a8a070dbe03344f780a30142020c2088579017e049a208c2110826288c01486d50dbe1e0c0418087082235ac3b7853f0e664c52014c2110826288c3c3839f173203344f780850106021c50b80291e7233dc6b585570a7e14f43b985f1067a0db43d489f307b6462267bc087010a020c50b80291e72104c5118787073e2e6467b89f303d238f419e912d110e248c95a4e3d99ee084430a80cd13de1dcc3b88dbb8b0e199267bc211019a27bc05180a101060db43b981250afe02fa014c211173203344f7809712de0dac6ec8c2d1406161c4ff84470a5e00a418f81d9207e23ec61588b51242124471d8d130b6e16ec02282df217500a610880cd13de104c5118c2d0b0e27fc2978dd91406111c1b587830f0e2e6406083190aa600a446789f31c0e38ea5ccc6951b762e6467b4dbb8422104c51187af0f664a5450f4d7b8f5e1ecc50f8af1142d155e2ab8d6a8c8b408c346421184224bac30a80651b7619141ed83dd13f635ec4fb83c724ce0c6c6e9c1d3040919162098a230c8a4bac50d834b0eba251c3ed87b1142e36ec4f982e1082a0e7c20d89431c0e1e2434a85ff1c7536ee9758a1b069608443ae893b15fe24f46158dbb13f638f41058dd3066648ec86889f703b20f1c18d4dd39b7627ec10892eb1ce627dc1e38dd3063539ce2098a230c8a4bac1f383e51c7a082c50d834b04221d7449d8aff1286381c49e8c330f62285c06689ef135e028c050809712de0bb419b80ef024a03044cd830f073e0ed42058f2b1ce61e2271ecdbb13f6084450d875d127a) (ReplayFast.packedGroup 6 0x29405180a1067e0bb40738a1b00c61d8449e8943127625144a38bb11866381c57f8bf711de1f6c3e98a03203a15c4086857d140e480405384390aa603042db88bb0c621a546e88a17012e0c2c20685fb0bfe158c077812506e20934105923b081e1cc2206ce4d25a6107204bc087010a020c0328f39067e1d8449d8aff24020bb449e8c33203a25144778bf71286381c4d780a50142025c4b7830d076638f47e789f3049a082c91d83e5081a393457448bb810e021404180651e7200a450781d90c5a3e42053c087010a020c0328f39067e039c50d80630ec224ec57f80cd13fe1f4c50185710afa281c90082ed127a30cc80e89470fb62fdc0148a0f135e029c050809712de18cc31784a903b23744233830d142e15841d985b71f9e17442fd92d315d20f9420d47d3810e021404180651e720cfc0738a1b0ec224ec5fb80cd13fe00a4507929d08ce48b22b8c06501ce27bc043808501063ce419f8a1b0ec224f461982ed0052283c0678d9b03b218cc21c8c2e80c7039c0148a0f019a27fc5c480a7014212bc21c80b7010e021404180651e720cfc50d8761127a30cc25682ed014a028c03191510fa60dcc2b88127018203b4188801503b24a1205bc087010a020c0328f39067e286c5018761127a0dc461780b7255d039e67d8a1f00ca03344ff8029141e029c0508e0b1bfe285c45d81d90c6235e450980e713de161c05b84ad06da119c4f982e11c4223fc6de40e78052283c45d81d90c6610e404380850106019479c80cd13fe382c501833f019e06dc073857b140e03e42a98115103e234a073c029141e22ec0ec8633019a27fc04380a7014212b48a8810d0052283c45d81d90c6233ec50f8087010a020c0328f39019a27fc7058a03014a028477991e506de039c3d78781049a07545118409072a0fa45c889fa917700a45078cfb143e021c042808300ca3ce406689ff1c16280c176833f0b4a282c45d89ef019e06dc6cd8863184e045407c92f0917723544918029141e03344ff8e0b00ca22ea46ac087010a020c0328f390052283c06689ff1c16280c176833f0146028442f886b0ad60c446cd839f018227bc2c381270f0e03bc3d78e2d066922ee2c380b706da27cc0148a0f1bfe285c1708087010a020c0328f3905da0cfc10a8e210466342c41d8a2315fe46c23e9c029141e03344ff8657014a028404292f48adb1d941cf893d1866391a032c0650ada286c6b58065067a03344ff8029141e029405081ff0cae094a2b6ccf913e60d1c032406787e63cc2032c56d12be306c45d8029141e03344ff806500c6019c46a8a1b1c161f4c779857b06d61dbc98e81f90c623f9495f47d391aa286c06689ff0ada257c60d88bb014e0284503931f19f612b450f85870fa627ba46acbc50ad922ee06689ff0052283c3298d708adb00a450780cd13fe235450d8cfb143e320445d8a07019a27fc05380a11af612bc2b684a89af722ec50380cd13fe00a450784591406021404180870a8a4a3a45dc8d51af622ec5014d7b99f6287c6bd88d5143600a450780cd13fe029c050876112762fdc8038633095207e42338e390ac1401e46a8a1b0ec224ec57f893d176233ec50f8d7b0052283c042808300ca021c21c85530b4a030450592f703f218c41908d79078e27ec13c83dd03ae082c7984d7b91aa286c0148a0f019a27fc640c6570c9e1d944f98a171286251c1708e070fb638843c4839f078e26dc4fd48d58052283c06689ff1c16280c6bd8a071902208c46a89ee9903281c1b589ef0052283c06689ff1c16280c46ad27d0fa700a45078085010637fc50b8c8114461ebc3c3839f078e1f4c4fd87a907ba171c46a4c8181f206dc2e98c811f6135ee0148a0f019a27fc32980850106021c2bd876f25d615143d78a0b08fe288a45dc029141e03344ff8459143622ec6bd8634917700a450780cd13fe11646e88a170a86150445d81f90c66195c3b289f312860b847038e218d2a35e4710872a9fcb37446bc87810db936e600a81f91259354e1db856a819b0334975456b867e36e2066c56b1ba2354c0148a0f0ad637fc50d8dd1019a1214033875d12762e7c7f28789078e27ec1f18c4d200e281a7f2c029141e15ac6ff8a1b0eba24ec57f80850106021c79c8fe50ca227cc1f482152475401e218853d08b93f960148a0f0ad637fc50d8dd10c6207647154f918fd20c32715c7891bb30e7c8d2456b9f2215ac5118a170a5e033421c853d140e34a62e9900698d331ac45649f78f761e0a2b5c56b18d2286c6858a1f1a5215ac6348a1b1a1600a450789f7142603340328063010e019c229853f0a86133445d926107ae38aa634c0cd090a019c6ec801908ba285c29780cd087231a2715c0850106021c29f8a0b0f1216a450f4dd9819a1214033843124e211724fbc9f7142d33f60d88cfc93ef14bc06684391c56281c29e8f908ad7285c2b58067019a12146ec8d7900ca019c36e8fe50f5e284c34a8a170a5e14f44fb4fe58052283c06686270ede15547c8c0cd090a019c6ecc43108b927de4fb8a0698d31d744a188b318d2122a6e4c5bf1f212466297913e84230c3418a82f301a903360148a0f042218bc6e88a17019a15ae50d852f1af2284c34a86e5003b007439440cd8052283c108862f1ba2285c03280671af21b7450986950c6624645038085010e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc5884f2180ea2fbc7904b4196822b6c49d8b9f1e4d4a567a887949e4f14f4557853f1546150c2a089391e662f643c883db0dc63cb47d44b418a7a4ab4556929f0a7a4ab4556929515b6250c59785430a8224e429f8aa91e4e1a5434b8aa70d1a49843718711168225643cf820b072a499c0eb839f14ba408e0ec91a49e4f14f45549295255a2ab456d89431c0e14fc55189cd131a150c8118395073a0f2c79381550f5a05ec37187290e560b7c16c85ab1095408e29e8aa9252a4ab45568adb128e1f6c49d8aff1286381c49e888f186630ac1a585430a8224e450289cd131a0f6c1ff83fd002213d4811839f07960f1c1e48417082a01d452e82e105be1354176830f066a058c0bf8948a0470ff429e85430a8224e41ff801109ea2aa430a834b0a7e2a8c50289cd131a0e6c3c4878702620554202879f02b22d5c25885990b4e17e42e78e3b20461cc2956c53d254f14fc952c5a915454a5629e853f15464a5494ec5a915594a5629e9295155e150c2a0893904e62a9c12a8adb127a1fac94f8aa9253a2d5294fc7b124a14a7629e85430a8224e41398aa70c0a2b6c49d8bbb252a2abc3ad929d05da297429e8a470a86150449c8267252a2abc1398aa70c0a14fc55181d304aa2b6c4a387db128a309c49d8aff1286381c49e87eb18560d2c50289cd131a0f1c18d83211d4e1e1c1b380c101ca1a543d88a2f00ea19fc55481b7261a135425b885d022a16ac07a8948a53b14f42a18541127209cc55381d3044e4a741c682ed14ba36be18d8daf06414a7637187a70f624a663728aa8a52b14f42a18541127209cc5538adb12762e7c37b878d1ea21e42949c361148d4a1623985dd150949fe14692a49d8b0a24762420d868e0bdc10691b0a4ab2e8457940298052495292cc02924b1497e014925ea4a300a4928525b8052496a004c02900112fbe0148beea2ef00a48bb512580524492791c0291e453c760148f1c9e5b00a47964f1b80523c6a008c0290021003e014800e802700a400946d180521b4273bc0291ced3b4e0148ed29caf00a472b4c29805230a25adc02916b50136014804c809f00a40274075805201d258ac02916292bd60148af4962f00a458b527d83d62d8c146830ca4f715042a1831f03e200ea938c17522e13dee1778f7aa4cb181494c510d86aa443292ec2a1064141e6014801320f1344601485e70bd23442922c02903fe44e431984f124b148e61f48ad2a4672d9c57f8d2b24631d5c19b4fd986963f643af41078a92041a916cbc50be548ae014925ca4372b6c8f1c3dd1fb147460148af50d1946fe01483cb07920e3c03a84c70b4541ee014801320f546be0ff831ea35314f42a480e8a3130ff41ca82c90f593b560d28ed48a4711c4291848e88170d0410a860303d2188447988fd15fe210c43283330466102c18643a9875215928b3c6032541458e17090c514760dac20a839f02ca28744f289a50c06085418d81d9046620f441d8c2b16ce2bfc5b186210c8e0ccc35586ad084245264ef87eca26f1e6489acd8f12b144ae3769303189d449e014800f002600f2889c6910d160b2413a50c385be430a888c0290022003c00988dca2070f74868c34b1bdd432640588109c3f0b1c13a4c5f8052317c3c14c77965e258463b47fb8ba637da09ac4731dea387c2b340c7961e1f0c06381350ff542fe34c8a62a133111c245503f82960e6a81eca6514c234cc534502385be252280dcbeb2379401e10a92a6929333543f687f5106a25248df4fe5a27a211466a4fd9928e1f6c49d8aff127a21d45f483a705ea46f48658f31070a0e0c27281610d32335400581c9217d3ee6025858c9cb31c343d24e3d8d2a147c3a542478052091c0264e398a163ffa717c0f9144d38b60ad8a569c4306c44254e0b95e62f848de4e0395c225743cd4dff853e0e526e8c6f714c5316662c91bc9af72fa48de4d798dee4b9a6b8c44708e639626b5c2f514ad349619f8d249aab29e453a89831481351e53a81e91481350e52b83a7246d11f61a4847c9a5f111c7014d218052003c8814d15a472299267dc50b09ce14e267cc1a91d4132067dc8dbc985f033c1aa8d2e984706e40dd8173009604aa131c33f05da180c8ec8759105a2b845c4847908ee219459788d707ba0f941f385630ff2020407f8b350f8e21344ac81e30dca098c1864b899caa1d6423c847710e237ba511c2550d25287e2f587110f49286e23984470a5e3fe250bc2cf0e31284e19f82ed01f2033c0db8b231a420452507ca53151e3aa451d4a0780520044009800f1269280e5c88a3a93ff012c1284065805201924b7c22712dd27ee34b913483130bfc0c449f386924aea0e6c2ed039927be3518d548e2f00a40b780748e2b1c54049871693bf1d5c92249af86a646224b7c78d02b523560118d149177008c8644801868e459a3e9c03722c506263c681888ae300d47ec440d867e38ba0e6c3431a8d039e3029264819b0d4c81e40b786a62002053c60b1a85029601b91108147108c89340a18502073204bc1d32351021e05e9112810b0d4c4ef40838052308a032c0112035018e56c8fb1155900a603280cd13fe00a450780630ca6195c3278a1b13e63cd450b82e10ebe250c70388411c42085411981d90c6a10e422c849d016d018e67d8a1f010e021404180651e7203344ff8029141e) (ReplayFast.packedGroup 6 0x14fc00c85e726e208fc04983db0872118c1ea846100e649842d1936f093a197c1c9879f04461dcc0eb833d041236ec9c38ad115962b0c52986970c1618749c29162a70f3bdc9c185b9152e28b43018a450c3a4bd49c2c7db11f94e0e2dc8a9aa70316e45495371a5e212fc95d52f18b460e3c3c4423f8a7e4dc431585e7012602443de823f0cae088c0eb83930b46145c3d2423f8c56006400a83db08ba19a403884e924c2168c2a28393071e042c0eb820b047a08fc18d80ed25e14dfe176847319014df652e8a6714ca298c57d8a58a5e31624095937b26e64bc46108ac8a5e30d2c978537b94d24de62dc8a5aa6ef0d5c1768b02a6eb006422e84e909da120428e53718bce4dc41c785a30a7e0f529b8c5e701220f6c3318661093e14fc24e93710032005421c846307aa01c49308545037203b4085812726db4da49b9937526da2b529bacef7017d4dce434893d0eba28e476f8aaaa6d34da4533537183e20f542d18393063608f40eb536f8a7e118c23084ed092614729b6cad115962b0c9b5c35724814da65328a6323f629829b3c3cb00e94d9624b84ed08b94d8e0a5817707354d8667180d2a6bf2bb41995185a30a239278dc075098e3c6a9aec68d0d7e3b4c81fd22b207d4d6e0d0819b073902f60cd80bd02154d663028b26a6af11cc24588b5109d4d560978ef100a108d60f4835304692e3e5c7895887e30fc4574535384261bec321533580224cd2640c60b19010a463a8874b057a0a4432882e897d70d5c5f58af0a6a3023c0488718a69f1944922534d85fa2eea9a5c1f312092e6e1b082e117352dde70388b30e522ddc2454f89836a06dc90b4e219c42106a5cdcb9b1a2504de09b8f88a6930d847e8534787aa12a29a2c7b124694d0e34c8068a68337e434b9132a1d343a41c2533f8e1e267a99ec3ad1d814cee42c856ea67306dc1db8af10add4cde1db8416a6674ccc99b48a7914e1fb299bc1a50a360b3c99ac00f002624c2999c51b034a0b3c008429d8ea61d2c14e82e8a66320d43f6532f8996444a996c2e11cf54cae009800f002224e2994c3a510954c9e3de87a8a64b304c97a532384a2093c14c82eaa6431c443d64bd586ca010c5ea531f83f20c7a98ec20124b218d298cc0510b1204aa8f0c6ff23c1110e26f84429f6b1bdc7da4d739ae61d72925c3c71d4e0c7406f8c28a40b1d1439e82a49ed72b6c560498787d218ec306898682cf0edc443895312be481420b8aef050e492c0b38f6aa62b21ac417860d1bdd36ee1928dbb18594c4e20a8c3906193b461e48ed0a607160432c8e3e930f0edc19f82ed0f26257c4ae896510be21ac5f487db06660cd45779019061e00340b484e5130d4bf667f884aa5ef07cc31947d58dee1f543e852f585c24312953c1f1063548d63c3878323e31b4c0044ffd9a9e3ef423f4fd99eee291a6a4d235148d0dee1bd867899bb01342534b4187ba3f62089c53d02264a9c556456d84de0042089ccdd0a7a2d0453885430a8224e40898aaf0ada2974177835707424bd4981825503ad15b629e8b4114e2044c5578cdd0ada2aa48f88ffc8227337429e8113154a2d045388f4d14ba35248f8c53d25ed352629e8b4114e2044c5528cdd1e9a29743af893d127621d457f8d490a7a29c42a18541127214fc0eb91f1073e4b643c4829715ea09e4049808f1e3e0b1c2f887aca3e314f42a185411272075c12a83dd21e70bd41c14cdd8a7a2d0453881d919ba29745b7c35716de33827f8d0f312bd337629e85430a8224e40f88a4702262a942b68aa9168229c41b0875f03b224f44a38c2b0fb633741cf89b68adb14f429f8b4114e2150c2a089390ada1b4c61491f114ba002496c878703e21ec47998a471fe22aba8f8c53d02262a945a08a711e9b0d5c7a6456d8a7a14fc5518b4114e2150c2a089391a7a2abc1f18bd912be217c60d92cd148e15b48f88a5d0ec24bde19e8363063e038c51751f1983632aa2b6c1d903e2338452e41138a7a2d0453885430a8224e408981f914ba07cc523835b03b247c42b68788a3e307e452e82ef03e6291c1ad86c3178e2a9a089c53d168229c49758a5d05de044c3c486c323e22a9a089c53d168229c49758a5d02261b0c5538f218c163dea089c53d168229c49758a5d1e424bf4554835702b20e7c177853f1546150c2a08939037e28144e6898d0a9e18d421c845915064bdc0eb82550a5e1d9449e8943128a30cc43a88b311de0c3c1c183890922122c1ef813d08da2c2c3e18809014a03540898600a6070f8c3af904107054bf63668d3d0c622abc32881889e4314f49758a5d168229c42a1854112723c8414a81d725ef0d5c105876512762bfc1ee923aa5eb0d5c10583e325e31d7c49d8aff24754bae97583cd079e3c82975d2d91e4f2fbc3c44b4195b624ec5cf8b411e4d4b8e1cd819d02a94a762e38d5896832d0429e853f15464a7c94e52d981ca0c82969c7190f594ad61ca839b07fe05525a0c53f0a7a2d04952d2a515593086176892e968314f45548b41154a2b6c4a18e07127a30cc2a18541127230840ec81f303f2291c52e82e1256a1e24967c39f0ad54ad634a86c3256a1caa610cc21257f18d422d92bb8f124ade1e583c900e9308629e86950d86308495ac6e5154d4abe3c3878307962fba610c53d0e521cac29782e11506291c32b8c20a55b)) (q (ReplayFast.packedGroup 6 0x502c9db838e9c2f24cc70b8930a79f1d749e7893aa35746ac3ca438f8c560e3ca0a8408871f50541fe838f0bce4ffa1c7c3fd282a10e42a694072806168c0099079071e24dc493875d127a329c060832118423ce299eca7b15922b54567933d14cd332656b93f50ebd2e1656b8a9114aa29ac5578a3d08e633240218b84a8633fd4852ca89149a2a9c8528a34a85f2b2c7198a52a85b16e454c8ec1153550ae2dc8ad4a4c7498c520542989d210bc22e542794f6299c1778384a84b29c40c48a5ca14b11cc852542395ae2b245468aab1fea11cc6c780a6a843045c4ba541f959a1a64569541d94e23544514541b8a9650662a69417a7f224d2a0ac0911cba4f7a83ad075127936161778d84a82729fc5668a6b1e422b5aa08c357178d503e2dc8a6ea81b056c53f540b847e152ca04c54d276e022420044078a7e101a3cdc6f70f35501e72e842f0119351e6a38a56a7eb0d145354efb9df63c1a785c3670639101e20383d51e164bc43c187a127ea4f7c2045405958a2b3430293aa9e174fd411f8f0aa803003c00d53f18a9a152c8c2c935230a24c2785c3d527be10e4a018013001e281c230892711ca1a7c78588f3164a2d9c4a1875d20f2196432f801b20f6275e10a8b0c880f0f549ef823f27ea500420383d527be500c4eb93f10b4550061ea93df080e0f54a0189d72801500e2a5854d011950069d993ff80264ff600793fb940e4fe62dc893693af004c00789d708c54fde2398e54a7eb08fc9db53f3958a2b346818ad2a7e31e843c153d781724f5a9f7c2f523954fb64aa91bc9def3e549ee875d127a30ac77b53dda71e2b529dbc54b0a9a022a77bc1b31dee4eda0d9cac3159606cc56853839dee1dfa24ccd33159d119624c84ed08c94db695093e087af01c403983d6885b124c2168460a3f70edc76b423f8a7e08fa75cca4f151628dc75c8aa89df73ef48484b139dee47ec561423f847e006477d8b130c563c3c97c8011029e06942d18e5d098e09cc22e868d0c9e1c6a97cc2cb1ed709b40eb4f0f87fa0ffc0084b139df608fc00c83db0872118c1ea846100e201cc930849d093e3dac0d28011010609b41fe8b130cbe19647878ea725f13c3e2e38f951e1e4f843ca895f11ee187477b91fb95961a5c5684b13834a00441fe826d0106171c930801507b62c4c75380ed03ae076410482430cba1514085812b26d247ec9b68adb155628e41768df4a6db3e5449e893b18562e7c3108f930f3147ee8fd8ad6962749842e383db27062c4c32e8e1723f72b1456691fb15a52c4e1ed926116264db29b7cad926de4dca7b5d26107b64bc42d1814f0726004404183fd03ae07647b5865f0cb23c3c7ca93e10c424f7447993cf15954f865258abd1fea363c71953dd8c4223cc5cf8d331fea2b1a787ca5515b22b345698f0f042a23cc5b38b0ca6e74b3452a4efb847e4f84249849f093a10e477d862b0cae115c329864f27ba39749f48011034a4fa400881a10ae64dcc20153eb8f2a1e4c376939ea6e74fa4008819703420f6c11181d704d21a2403a87a50f7a1e24004839f02ee48dc0939373176230cc9f58a9d19ca28e29f5c2ed1e6a0c3c9f580cf160629129f5cb0314494fa616782c70d194f9e52a8ad714d60d6c52a8b0315ad3bee11f93e10932127c24e80190872118c1ea93df00e24f740398011059e1a2c77d84029ed73e549c192a11ed54e0e6318ad6a6db3e542e38f6b0c4223cc5928b9f12861e5452a92cd15ad3dae7b58ac49df700540a985a300220b0416783db0f42179477d875103721e0c9c180ed0412049c32f936ca70707c43318dbb1f2a4e0c53e8ac315a22b2c9f2c69727c54e0e7ca8ef727064ed430e93e311fa290451487db25e94f8e17a8b26a7c30064230845d0c5613a49eed3dd27bf06940ce85a2a7bb004404193db858e075a9e8d3d102b64f6653f8a751a6629e29ebc16f02a54f560378278a7a729745358a6518ee4f229e8c15b14f94f3e5cf8ff48fb32abc3ec8a90a79b2b0c9e68ad098fb0bbc63e53cd9a062b2a9e5caab17e33bd447f8bf0a79329745318ef514b108fe11f93c781260244200412d825604b40b980eca78b182c32153c394f229945c88a36a7832b545688acb14a64efe37293bd8c162eca9ddca9b14ca339451b53b98faa2a629dbc61d276b16e454b53b38bce168a9d7cf95275d4ec655e8aa5150e11cc05353af8c423c34531937583d2293211fc53f047d318e5648ac115aa3fd46318f0ca6df2ce47874f6b9f2a3dac7c992a120dd08fe11f936f2712193c2f3870d0a8a4dd29d5d3ab14d54dbe00c823f07aa4dbc9c44f6b8f26257c47b8c1b0c423daa9b7c5e70e1a4dba9d6d2a115894eae56b8a55158a07a495053a985d21edc3a852a786d24a9a9cdca8f27362b429d3c36906354e965618a5314d2102e176840aa7472b642e98aaca743174c552539f95a6174c554539d88e62a9a9c9d393155d4e6e56c8aad159631dc77a5399955246065698ac7272a1bdc8c0539795a61f54563539588e62a2a9c9ca9115a647e45664f958c063e529c8c22303ad4e3e2dc8a9ca71b498438a851c847f08fc9c4538b8ba62aaa9c4c093012210229c3c31b06420d9c07453858c0a4a829b8caa51552340c553423f812600642f39371047e4e14329862b0caa088c29f81d708ba0e4c27485a2a70b) (ReplayFast.packedGroup 6 0x52b46b58a6d14ae322c06483b725a21efc89454ad8e3a29e41ee83a7070152ae53893ed14b91a2634482690b46051c03a54a9951a2aac567852f08e61f363e68648a5a717a4047809125a5529e2f4823f01290c5e29f8316a0c71f3c83154a5971625f2a51c94329432cbc695549f86e20492a4ec4731a55526e53883dd1a91478e500898914de478c54d431784f208fc2a683170396523c3899493a6e64edaa47c01127f50c5e2a2854d0c56523c2f39493062e004478f87bd0f4d52664eb8a44a92f04043e954938c9e19442e38ceb292629ec5648a8d155611cc305949585ea3952a49c75d12762fdc2dc9491952632fc540548f8f5202543de548da78a2b2aa3acf1f276d510e53d8a5122822b3a90dca0113122a6c90d8a6ea7cb50a48d5947b00210c5e2f39443126909e613c853f07aa0c5c048808f27ca1a2c38d8317011e51d429f83d527ca1a4404b854d0112075412a846308c206fc24f84d50f120e7c2a28279087217a42d186631afe0a6c098822705fe092419e8367291a29ec5558a3905ea0f741c08b2310d621daa46c75d128a309ca1090410eba24f461589f914ea29bc53c86030b764a8430e86ad29174cc40f6548982d2329a9f2d475062e09e44fb808f012208fc2f492d2a4df0b8452543178a7e118c039807107aa153418b868b0d2251fc8894317a8ea14fc1ea854d08c601c40a985a30b8e118424f849d0f12151413c8439037235fc7ca93e5291203a418b926ea7cb29ec5608ac927ca2b3aa44c75d127a24ec6158bf726e2158c0778127283a3e54a43c2f515c1521610e948381fe1f4aa40c2f51be938be7178a5ca8eb09e411f94750a7e153423183d500e201cc345869128f6444ca3f80910e3617a4993547f82a615b428d85a2a8fb2a5c8b3d167153d51ee34582c90d2151e63768f0714f1376e654800f140e00444728ddb003551de38982650d1951d613c84390a7e3bdaa39c1fb0635459e6998a9a9cbb145c72e427984f251b48b350418eba0bd4820546d8a7e4bb41ea8efca2cf09e421c853f08c611841ea80730cba1a2c34891130e0e074c371916722ae519e1eb83210636030419e946714f6329c537546795e60f8c571895e9e773cec1c153ed875a0e229b9c56d0d1905360a3814d26e601d29f1c15b14f629fc79a8c30a7af174c6185373a04a02229b6d3d7064141d65568cbf151d35ae1ee838a8e3b0bb46b5427988724fb429f85450a9a118c230846507aa01c403984d50cba3e5438e8789073e09e42d185c720ea4f8c64c895f18361d74a335075944227a45628a7f15ae29545508aaf26e64eb449e893b15c216ec5fb82fd28b2235213cc13102a6023c044827920ea088c9f181d703b24db4a33c21514a14db67ca936d254251aa9f1d3e315922aac2e987d4a7c71d744a1893b165e2e7c3e893a9954e519c626471d80e601c438e85c727c51c762d181530122023c38e93a8a8b311dc2b0507594fe2b5c9b982f507ba41d29f1d3e328da2b045648a5115aa5164786546da8da4f8e7ca8ac514fe2b6478a93e2a6df4dbc56b54718f2a1e4437b9466a8db1d7449e893b18562e7ca37879507e651b28fbc12f138e47dc095546f94fa3f74565546d94ea3c3453b546b87c629d2a34c3e314f9519e1f18a76a7db10e429f84611a7a19749f68ceaa8cb07a45344ceb94fa2b54529834f07ba33aa820d04107114fb6a3193ed2769518e2dc8a98a7db1a7c7868b2512864fb43ae8a7aa8c307a49c2545f8dda1bdc563545d87fa179c009545b9af229429b6cf9526da4eb2a2ccc4b1c65515e2e98aa6a8ab116433453e794d60bb49f35431a8461d744a1893b11662e7ca185453955a29a476f8a3a9dc3179c3888ee0a8a31c1c346544fa7d209ac346869109921c6a035c06b15a951363dd8786a86b2b5c5648a51286a2b3a035cac914a22b3c533869900d55096a128aaea89714bc6945449963629c2a23cc1f25e9350e6a18a68a88b0d3c581544381164ffaa20ca991fea2a82a1fca7101f228a29e4d3c914c950e65658a8f155a3bd45685437859e1e92992c3632649505653e8aad19422b628b3c15b14ea29ec6a39166a81729f453490398742101a675ca7d15aa40e45294ae390d6306c3af8a7b19d62942203ca7d15a23ddc529438f85ea2b9211fc53f15c608fc1ed943f281615341c78653089e101a1c7d40b034a0e3c57193e9287e08fc1ed94290d16146c0099415286d502ea1f838f15c64fa4315940b047e0f6c2a5854d28724bc40468931098e50a47cc864f20f2461c00d543f871e50fc3d1859b0d1550fea0583ff071e2b8c9f4862b047e0f6c21c854b0a9a50e449b808d098e50a47cc865720f223841a58b03194e0bb40608f39287b48ac1904ae38a7e502c1c7823f07b60f549ef854d28722b8c34587a30a36004c2e38461011a385ca1dc6590e352b8e1678ae3011550e62d183930d2150de0078406a82b193438d53ff801e004c9fc52f18a9a02228d5d4292356117259bca7f14d61d7c1778b3689332b0456b849915a946ae0399112871f08fca0a940b276e0e3c3c1878907920f2c03a84e925e21e84204438f8a7e0e3a203c9310b8e46aa1c7c23f080e4edca0a838f0c9a19549ff543593ae50ce6c78ff4a7ff1534a018013140e41ec493801b222b275c17086e50d3244521c7c23f080e))) (q (q (ReplayFast.packedGroup 6 0x10e411694e523560f5c3c187890f6a0e7c1e68d7f08be197c91b815b24c729d42058a40879b14fc1eb91ab045a1e241e7800909d20f341cf87830f6a539421c84610cbe50942a2943b1f2a27eca56895f1b1a20bc17a926293f74e7c2e98aa5148e27ec5534eff81263bfaa7acac315a2294ca73c6ed25cd51fea738ad8a87751ec34591130d221534a1d809128fd46ae29f91aaa9af364491d51aba9ae08b432986550c9a539421c91ab0f120e7c2a2942529ea29e49318c7714e153d6a2f8af329e7257ca78c8b11b1a4b4c05387d129e24e5455454f19b1a537410a8473148d509653f8ad31eee295271bd40d284a056c5368a411c6e29e2a77d209192953b66a08a3ea9d72f2451f54d78a7e535aa74cf771499539e53f8ad322822952a72c3d71a1608b26aacd5514ad538e5298bc929c30f741a3886b110e458aa6fd14114953ae675c8a64a9bb2a244eb8a4287af14fc1eb4bad95fe2f221ebc22d0872535c231846107aa196432f939107ae2eb454b8a9f15360216522808514b52eb62dc8ac314a629a430181e9175a26fa1ebd39100e615341eb81d9040a074c3488f9529ba2a5c54f8621074e2b9ca1654dd9f2a2c4ca6a85b914a62b2c0d982e10dca30ac490872aa9b72a6c8a08a44a9af4e44116862b1f32193432a854d07ae535aa6cd3811559535e6a19039074e16e454d8f77148953562dc8ad087af01c41eb94d386420c6c1b580e8a99b2a3456b8aab282a415462654cb90d62f2610a8bc8a96f2ab47e3ca8f191a2b2a18bcaad15a238145474279874e0edc52b422d862e532c13c822d0f0652dca668ad715921bdc53d843929a619447e38a50a9a72a34567852f1a5253462a28aaaa99b0c5ca658279045a1e0ca5b8439299a15143ae893b173e2fdc9d48fdd14da29c4a67c5d3197d5336548907f8a8a1d7449d8bf7128622cc557847320fd532e13c8317045a1e0ca6586510f75532e3c194b70cd23bf429f9428a96f193c3dd546fa85e363ca3754b582b652dc79b4fdf9fbe1d729f2cf371fbf250c597926327ca3f7c3ae53e3869e11cc9f1422d8a8a08b2a51ca7b1592294437b8fc79f8e38ca9f2ca7720ca29329f1d4a30ec508b613c93e50c9e0c5c32893e3087208b2a59c18b15d108b611694b315ad08b6116875d12762e7c9d486f7281d08b653f8ad914aa2a4455794b508e61d741d383611286251c45987db091612342ff822d08392e7637b8b9d191553261f18a6c82a7168c2a68152a98f531c3ae8ac9151a3ed455554c792762e7c3c886f7202b518c5654b9397264052a61d4c315ad531634c872aa95b3c1ca568a76a98728844d48a7f15a62d0456c54c194f60fcca1a54bf95a62b5c56693bf14a952f653c818914c942fe85f8a64a97722d449454b994aa0854a5a54b7973a498a852c94311662cbc3e890a4a96b2b5c566875d0c16250c59787d8a7cb4f8c18b82790a7e4f920cdc1a3033550569c58ad6a7cb10e49f28657282952ce53d83f32845066e0cd85a2a82b455c2a293dd0eba0d2c49d9415173e4e7c9d486e7281d52c6a3c8790a95f4f042a293dd0eba455c9c0893b28be2e7c58d54ad9ac629e29f1c53f27c5519e148868ca81f2bcca2453e384f2503c328864f062e18ac21c942908ba1a2c371854522ae519c0ad941d27c5503e18b940f0a7e46aa832c2f5069e4192a55c56d03ad50762e98a70a35750a422e91ab0d161a44a3d8071002a51fc048871aa82b1d944a1893b11662e7c8359415193226a453f8b4115a5503e18b827908b2195c9f2c54527ba455c3ae893b173e4f949f5836107c629029f2c76512762e7c9f5939d87c64e46a078a7ca5a72a247df939d0915488e1c491f98706061c0a04d6ba0562ba2636c3dd1b0914967bb8a50862f09e418b8d3d0f1218ac11f84390a7e15142a6852518da46cc65685c71ad611743348d7f24462b245468aab23f22b3a911c75d127a24ec5fb9491194e03045cc941d05ea24bc5538d51146935ae1cf8439093a127c32b8457001235ac53d8a511eee2b3a6b5cf37127a251c5d887db021648dc38e8371025a4eec48b90f9146a472c5124cad8f5a39742d14c6d8a7e0e7c13c862b047e072c9f2865718da1a2c2cd87ac98db1534a3a80112222488c83d452584f20c5c2a2853f0a9a1e241cf8d3d0c56185411f8439011e17a4969808905361eb433586e31ad61174334942909aa35fc34885a304aa0754098852514f62a345558acf05ea14bc23983dd09160e0443988ac8a4b1d744a1893b128a251c70388b317ee309c3ed852517320d9c0608249194e01045408c6d1535149617f877b069650842928a71195a28ba292c525146e4e546714525a0d614945408ded1459149629291e30a5e17e46a88a2a8a4b329ca4487cf0a4a203c6a8907101a535ae047862b1ad5478e39782870e51245e5168fc91489149660294890b6e17e40308729122e1ae218bc2790c5608fc18b808f0bd2529c969853f0a8a15343d680890dc614946b5c65708ae1a249c8426187120e1415982608a4b09e4315843908ba19a4a14807107ae089c34885a3270e0954098871d23c626844f08a1914f62a345558acf14ce35ac23983dd067e21dc45893150a4a122a8f1c71d0eba0d2c49e887523c635ac53e51e392762fdc4a18b2f1c0e24f443a8c330e3a478c65394ab21b6) (ReplayFast.packedGroup 6 0x23c652a8a91155e200451e48d18a8a153448d89390036512c4984207807614fc3158f9909da01cc03885450ca61204a1486550c9a08b41e6823f0872081c46885450a7e455c9cd94d928be31e43058b51029e0e5c2d1839d073e171c12a88f1273131e654487fb158d2d46583839f0a7e15149cd915728be182c5a885c70b3a4e641ce825511e12d469c68f6b29e2082c4a987d51d824e7a583c3971d4a16749c68f6a91a314fc2a680ed0ca619343158545087232b412187670ed20f640dc8395072e4d5412a859d0f5a1b8c468901526f24e0432986550c9a182c1db88f11516293c4008a3691e31a645a88ec091a30c5c63c943884871ea43d385e71e3e1c62103c54d0a8a244c48d893900364dfc493403b8a9a151429f822d079a10e401d846308c211941ea842d00e201cc26a849d093e03b410387830f120e7c1218d3d28da197439c8f9504124eac46881bf19ea3cd43ae893d127625146158bf7184e23bc478814f0336168c2e391791f06049ca10936f18c652b4950861d2912329c86d85610ac60a2c0558477160d23c629f854519ea153407681b911e133d67ca93ab14a22b045338ac9282a07a41a986f7249e368a478cf950a8a4eac3ae893b173e23c452e8dd1163523c629f85450eba250c597893d176224ec478851d253a03bc093936f18c6469467281e9144923c67b5820b26de46943e8937491a324cc48988e511c251844934243845a081c3c487830a7e00ec1ea854d04861a2c34893bf0f3a23c2121c20713ee10e41e6854d007608b41038d390cc61e241cf853f08c601c40768461093a0f5411f93b3195a06e41ce859d0f5a1b8c67a81d703b2090c76e9369067e46944684cf58cc6082c11e8edd26d20cfc67a88d1953a28e417688d099eb3e5467a4d399266244c472801b26d6249a103c53f00760f542a6822d29ca00ec103853f079a118432e84391f2a53e4a7d8ddb275e23cc5dd901526f20c0c69c4ddba8ca294a103c53f0076118424f842d07aa11942a683cd045a08fc21c8663040e4efc77b42078a7e0f542a68439040e4984a3d8ee11bb624ca103c53f08c601cc0388439195a42947ca820707ae024c9f08ad51582299c56483b71a714f861ec82eb1d4a092419e875f26d24b4e7c0893c840f081c1ec8394a14b15347dac93312260bb4a08892697af2f5c4c4403b8076127429f85450b113976a6a8a9a91e30e442d1459b8fd619e222ec3b71d8100ee01d854d0a7e505c2a2853f0076166ca14822d0872498422e88f1298d2e1658d94d891e300ec29f940688bb4f743ae89431166405418b93810b722a6c57d8a80807714fc1e6854d0b36117403880ed08722e144998039126e244c01d8089194e033c0dc812711e12e162a2853f045a1e0c1e6854d0b36117403880ed09da50a4315843924c2397469e86510e72014485285c722f22e1409380ef253a24ec79b8a8d15562b5c7da8ac8a53b171c5cf8bf70ac62a9c94e8aae970b2e141f49430a14b01442a2853f0a9a03b424085a30a3a053c7b581b90416042c0938545170a50ec8528f369cbb14fca14822d24c215143c4823f087227dc9d9839d03ae167410587ad0dc652a43ae894311662cbc9e292d28b3714fc1168457257608b411f86570c9e1534a0b859b1cba4984a574e5da2ae12c42d08e5d073a3cb412a93dd28be1d7449e90150fd6182c340459ba64e166c2ce9261072e4ecc1ce52b3958e4acc5264e5d9cba16849c1c27307390f3629f83cca6df0fa49f04b9d95aa2b645568acb151e1d743058b9c97c3246c00d893915f6249a1ebc011043e3daa1e6c22d047e0f342a68ea708720f5c231846100e22f8432c865f282e49849b7839f1f2a2c4ca7c861d164a30ac4aa89212706294c5688fe115954dbe1ca81d329a532b60a785e9195946ae5f4938297c30f5c1168461047e0f349b7865d235615145f04d399a723c325f0cea70a9a118c26a94171d4e498421c8be129f146ae11f822d1d4e15349b794a7235553eea7c92a127b953e69da8ac2a6df0f5c1168ea7047e0f342a6843926de498477b536f9266022c0468ddb8112376a5f0d36f1f2a2f8463194ad0eba24f44a1893b254252246158b2f173e2fdc5fe942f00463c3430e90db14221acc73694f7a6122c42a56ca471af22a9a631ca451af22a625f0c3e918c50f5e116823f079a1534753862b07ae193432a86531f3201c4a69839f295a4efc2a2939b27024e6c8ab945f16362f84a1654ad9d4e53dca0d93b329f2075a9d9c39104da32b49d994aca9f3088c0ea8f1f073a16743d654f78a9a539693094169ed73dac00854ad8bd200421ebc22d047e0f3475383d70c9e501ca568545298f455ca6394150eba24ec5cf8d01202952b6930941aa8770fa4a115407a94e08b42a6823f2357506c04a85e70b3a2d24a474f1b8e0e3c6a1ebc22d1d4e18ac11f83cd0a9a0f5c334845d00e24e1c1cf91ab277e15149ee91572736531c3ae939f127a2fa47609014a77f4984046868b28f61c6a8d5c22d047e0f342a68ea707ae19a4315845d00e24e1c1cf84ed0872151424091ab27ba1d7449e894317d222cca168316a3573b84a3d926108bf0224a4743d78c56195c22b922b287a0e541cb871704d6099c49988e1124e4efc00d43cd89d20f54915862b072a0e5ca1e81510e2e09ac1339406845b)) (q (ReplayFast.packedGroup 6 0xe6c3a1814b00ea168427941f78ca2264c1cc829f03ee4a6ca01839526ef0f6c1fe83ff20f241ec9bb8f38a06b254c435923a9c57179c72c4533a06a2a3a25fc39b072a052c1fe8f0f00ea0ba438685330ea10e6601d8399097e18d475387831bb2152c715900f079601d4263854d277d38ae14f900e9bb3194439c89930d1912fe25f89f7073112fe1cc803b0c6a076475384bf14d638ac56b4c6f8baa32fa25fc3991d4e194425f8ac914a2299c3a2c353042a38cc1768b31236112fe328803b073218d4753899318de07dc0e887830f121d0c39c8745079601d427984bf1bb20f6c2a28f3712764ef65cf8bfb1fea515a6ecc39d05a2053c0084c6f8ca20e6401d86351d4e080c14f878887330e6463793bd229a37642a593e78a9a24c29ded26104e6328c26384c90d1a07dc03a871b02964fa49c1514d8a9638962a689329bb331bc1cc803b1bb218d40fc8e249c2f0f6c70b4e258a9615349df801b0eba131c2d086ed127648ac5cf8e25072d37663ae8c6f073200ec49d8b9f0c6a152c2a693bf099216846ec827327061a347f2d3e90e3537662a5854d277e16840ec891300361bb43c983db1bb20e5a651d26104e6075c264868d059a1c6a637c39918de2b641bb8ad7194629ac01d863503fe29543ae82dd959a2b4c372860b283e26a4510893d12862fa43f58e07165e3b04789867905ba190c0b584d91fc9328e5668ad319462fa422e4c6f98de00ec31a8399229a1534a18514d83f207fca2f854b0a9a23849de892698df31bc32b839928be45341ed879312be306c3ae85452845453663793e726b607cc8a6943ba76e09daa08cacb1b7a2b429f3cc6f007607f431a539ba8be24fa8a6c39d072a052c9f14c6f87324534637806aa29b4d6c4c9914ca6b700ec31a4c6f87b650421ccc03b0ca250ec6379461236a4cd49cd9461236a4cd40a7935b27060e629adc3db27cd0e6631a89930732080a637d43b236a51843278651007631bc71a935b273718d40fc946ca6b751848da8e350c6a053c0ec89930d22527c263820300ea4e0c9b1853f26b6065c9cd8be4a93f0a7c1cd4e35801e41e2637d43b0c9e00ec71a863503f21514637946d8a964bc2637d1b528c2004c007932b12361d74637893a9c6b38d4a1d51b58e1646d271ac651007638d2a32c2ed236137fe6ff82029c6b1d7449d8b9f1c69518626487090d1538d631a89931c6a1a32a1dc64f0ca21514a5c93cf8a8a193ca1d86510c9e15149e7545ba8b6294456a8ac914ce1bdca77545b87d25042a25c5b926d5504679a8f371276306c5cf9410a8730e5c1cd82c704ed2f9654e8a51151a299c51c834105da08545f24bd5949a08545ea54318c6a152c0fc8932a79f0fa49e78a89154e293423983610ec62c0c4a18757294150463c98dd11fea28444ec899902ce2b2aa03ca5315aa4ddc53453e3853e0f621ccc29f07314f860538ac8a7772a448518ad2881729442058ac0a7730edc53353b38ba22cd29d7c3e3228d4eae53b8d0114fd4e6e028949ea72f291c553821527894e360458718a6ff14bc5405375a456534a9b6cad515b2305e60b8ad0a6d7085452248d18e2a120428e933500224caca2f801b1236249c30588d0a6d30f7453e53558c16191a94eca55159a4fbc53f524f96622f228d9ca45042a4ee28c2ca4f042a4e5a8bcca4515322a5c9a08a5a9a171ecc68550e194da2f2452150a5a8b62b02806c1b115d13e6652a8a7f175b1d745d6893a9ed74f8c49c403b8a9600ea77bca7d151e2ab423985d329293b7666b8a529d4b2a6c55481cd146d34e669c8f0914c534e6784900d1499342e2f385e90f4e1c3c0094cf58bce11940094cada3664db25eaca89149a2f5451a47c58f8a28b25fac3dd14e92d4652d81e914892c1e5648ac1159e1a5c583497b92f62a22583cac915822b3c8708f0893f72a2457e897b997e2a9a468cc77191518ae6a08a4a88cb1ecc73144618f6625ea216c3910d210f360da856e8487517c3c8423fa8be3252116d3851e121a7c6ed420795922af45318a4d03d246920cdcd630dce2fd2076c26703ad00ee11683cd087214fc2a6803b040e11841ea865f01da498421640ed840e14fc2318073079a00ec230865f0412196424f849d00e20f542a685450872090c11f87830ed21194076819b025a18aa076c0ed037204bc315c7cd26de18ac531840b149918ae9b7945f11a2082c0eb89fb04aa1e444af895d119a1fac31548d193f61f523e6cac514aa102c53544658a9a10b648988e50816238211fc53f0076090c103846300e60f34230865f04121964038842d07aa11942a6822d047e46141ec8397029e2c1a121c03b0a7e081c230865f0cb2127c24e846300e601c411683cd047e10e46568d0b1f2a082429f854d01da2c4ca0b82430ed20f64a7c81b9072a0e5c30e812f04aa167447988fb0f5a242c5e086e3202a18ae5aa93ba840f14fc01d854d0a8a08b421c864d0caa194ca14820724c21a2c48d89390036238437184730a5e08543e64207807614fc3158f9909da01c42a28653090250a432a864d0a9a08b41e68439040e1e0c3d787670ed223445a88a89154e2b347df8d2896a34f4c076805116a2053c0cd85a3025a171c478939929e6358a5a8c1b926aa23c4a2f860b29e2257c7fa87912472171c9c68f6b04162c3459782ed1059) (ReplayFast.packedGroup 6 0x9c55e899913b2284433384850eba250c49d894710822e7c59287db0ba62a9c29e8a99265b0d842ec85d7050e1e4c3819043263b49fc4a5428786c217642eb83eb26321fe44a581e7050e0a343f18239134e011a98cc5d920854b7e22486b10c393d763c8895d0fd62fa44af88f724ca3c346868b5309c20a240b584ff1eba474a8fdc93d128624ec6158be9165e2e7c9328f0d1a1a029c9848ff5051213840b591169fdf30ac5f492f2939f03441ccc3b506290c0e1818ae085bb1c047f7406b8dee29da013c2dd15ae01ac5ce80270d860e6431a8a7f03b23e645b78a6a804f273c0358027123327dc5f783cf2899009e16e80270cae2a44566860b139e2b4c3728ad714d64fd448c8f7b14fd246616e8ad707321a5448c402785ba273c5698acd0dca2b5c52a82e123f61a5401351fb939e27dc03549cf85ba2b5c03586cd0732273a7ccd1fb201d273e3288f9885bb01ac16e86c3139e27da92ac7d30c8147ee14f86c303f200242639112a1d72bcc5374e65958e3efc3944dd99836363465593c885bb273ca2f8dd9173a0b745678a7b29822b241f986570c162bcc546895f12ba21ac6c6887527c2190c236847121d647ec34a8e64a3f707fc31a50eb94f628644d08a67030b0bd46c28d25030a02c457642dd939e37643ae893b173e0b741f193aaa12b335c5264dd980d60e645f783cb139e51325c2c91112c1273e0358b9d0d9a0e644e793cf0c6a08040fc9113201e131c0044ae3a996257a4e7c06b0d9a0e643288b9d139e1b3431a8dd90f05273ea5a8b8480d7273c571806b29853146628890ea0cb170c2e08cd496f70e9c9964ae395c6273c56786ed00d629ec56a8b9d07e62bcc4af895d1b1a2fa443a8e9720ca42540ff8b7b0c69425653d8ad5159e28644d0933d14ce432c335864518fa2cac272869502c2095434686910fe2132442690eaa0cb2b8c4e7806b28862b52805c1ff224a18d2721cad10dda51a43c94b7b8d2a46f2571c06b139e2b8c242865716f6390c3ae4fdf8c521b1492c4e4392762e7c92a94790f1e0bd43769445149d2f3e306864096f729e45208bcf0dda2ecc3af8757128624ec5978b9f15fe2dea6bdc4fb0a0a248c6c680a695c72b8c03589cf173a19a429f93911af637ce5689469230d35ee0ff86350eba1a546bd893c96f727044fc8a410dda2ecc10a92cb07f61e4430683370c92157c2828b7a97a330cc5f4864525be2daa571c9cf15c601ac6f98bd09c2f1f8c84a4df38e3a1d741f1893b173e1e4c828900b127a2fa460d83ad0c8a1a546c44be188e637cc68c4bd180d6273c53c86ed14ae0d145d24ae380d6273c9f2865715c61d74a2f925495c7517c53e8a6d14f229dc52b8699068a24624e7c06b173a2f8435d89cf15c618d410081f92226132c9f34ae395b229fc32886bb173a29ac17783ad0c6a2b5c52a8a6b06b607645e849cf97c21aec0358b9d139e18d410081f92226132c7128b9d139e2f8435d8635040201ac0fc86512226132c57190650a9a2382571c54d11b9273e0358be10d7619444e78ad514ce29ec17783ad07c63624528834115c5362643b895f07061e4c12a8e26939f01ac5f086bb0ca22e744e74b2b875a0bbc1c14b038c1e45d24e7cf3712762e7c58189cf15e52c0e38e8f351e6e24f461994a512762bfc4a18b2f138227e45208a57042a2c0c19b83f91656273e37189ce965730c4321820f0c92029430687c301562cac1884cc984b233525f0c06b0ca22f8453f8a55175a2b5a5f0c06b0ca23f7ca514bcf869e29025cec62700752e1638e8ac914a2299c53d83411c6608541f98e4280d70e6403586c522ee2e745c24ba38efe2b625cec14b24562e8c2e38be0970b0e640359177173a1a545c28acf15ae2b5453386ed15ae41e45e78aee97c315342a5839b072e09cc70b4ba38b461a1c1cd4b858d2a0d2c3af893d17d22e1456c8aef14d52e161a5875f12762e7c0a58b850d061a1c29f875f1cee0f6c5d186ed1cb92e162d185c707af1e543c886ed247101ae5ce806b0cae0f5c83c943487af14fca5f945f0a8a1d7449d8b9f170901ae0358b9d073218a4313866919921b7427584ef0a7e4f748ab87151b1215342d1814f0a961514240851d07ae2f82664c07300de4c741e18297287a0d9c94d853f01d10b76a2f879280d70e645ce806b0cae1a5416e936d0a8a2bbc9be42dd92a6253460d8b9f1992517c3c98adb20f101ae34a837705ba517c03585451e6a30c49cf85f9227d0b7656b8ad914aa4fd416e875e973b0e6435d86510c9e1b3c5ce86d0a20b037c1ba507987d22b5a5cec14b0a7e41e4915839707b61514a118b9d0eba24ec5cf85b9288141e634a945b15ae2b649fa91fb14d53dae2618a8e97cb0ffc1fe800f26ed1d1e3ae893b17ee1d1c5eac56129b11d1e29994d908e6130e2dc8a80897f0d141c8c2ed178d07de3278651073200ec31a81f703f20e441fe83ff0a9a500c5ea4391807618d40fb81f9040212fc9158399072250ec1ce439182a2053c1c894030c9e19441108bd50e1e022c16884c30e8e44125eac01320f241ec493891b0c1615147b544bfa8760e520fbc03b0c6a076432786510732264c0fb8203002a12fc9f1814b26c60e741ff853f06e21514085931917ca2f543ae94d9127a250c597860b125e4efe1768a59293a28fa25fc03b097e)))) (q (q (q (ReplayFast.packedGroup 6 0x14f455042dd85ba369a9a6c3070c41427664f8aeca0ff0d1466d4c1784e6075a16ec53f004e029424c94f922ce305c6998a15133a27743ae893d1276529c5cf8c61185631745f486030f221e543768703142a2b44a7d82dc82e705cc0ba831ca0d72aa46998aac9fff1d447ff868e88eb3354205d34d16150fc635f903e851f08140e9840a814b02940138ac50c06427456b828f14fe29ac9fa875f1eda24f2147c53f280a41ac00480a5004e2b1484e86d300761e0c3a184f309621354a7f8acd05fe29fc1cf8ad7154241fc550875d128e1f6c4a18b2f127a2ec4562860313d226a4510865d14aa0d8414793530b763f3c66a87ed101a50d49d6855315c20bf446a80d3105606dc23a83f1082d50d62208ae105fa0bec585509da80a41ac05280270a7e4adc369854b0a9a24c481f8ad7078e4fd484e5405a0d6488e3c3873d0f1142765358ac5159a2b5c3af893d185627bc61989a914422a8468f85bb0fda427432e907f9522111c83f509d94d62b144f489a914aa50140f484410aa2427418882f30f8d4816753873d24a1099e13381f5240941ae0528da78a7e455a665c00305f6070c9114bab8c422eac2b54cb3858e0e5a14ac4b10b450a1e00a80e8814b0a1c32e8295014a2a3456494b91ab2257c6018cbf29a10ade422913c814b0a54143865d004e02943ae8943165e15149d840a5856e009c143865d052a0294835853f1b4e3e543bd871f1422266454c8cb30eba24f46158ccaa0d7369c54440a5856e009c14382951f2a14fc32e871f0b2250d43ae8943116652fc37b80a51402111c83554bf927a30ac62e877b14222a646598ccb99960a2ca5f54358a8a3d7214ac2b7004e0a54a1a8ac10c0653bc53d94c712be53fca7e8a66a9ff1af401d945b18be1d0c9b654fd85de20baa63d4c729df1af401d9479098e13cc3a187828f174adc3c55435852a38629bbc307194d0a5614a854527150a5601382b726ee1514301875d127a1af43c1878915c21ce477e868d098e0a54a2d80750796174c53882ef14b93d762e98a82856f009c2c882b7286a53bc5608f5d15a953ee3598d6105121dfaa1ac53f286953ce6018d8d18a6339c59a8566a9e33c1c52b54ef856e3862843c09f0132421c50254e588e63ca2a1ad43527b9531e7838a7aa9870c1c2a94dc9a23e3722a1ac027050e1974a1a8a8f153e530c56154bf8b6e1adc48a85bb0fe150d601393b5056e180ca5f8de30eba24f44a1893b128a30ac5f493cf173e23bc3ca8b2f0f220aec7c18c5d275650d2a5fc2870cba3daa95cc53f15390ade29f82b6a3f708744ac42b7a3f64f72152c6c10549029649e8943127630ac3f58b2f173e1f440538ff5056e1414052846d108e224467683f3227a1a8c13e861ea3f714fc01394f9297e0a1c32e875d127a250c49d91fb18562cbc5cf89a5143a2b2c5478a9f25721f440538ff5088e347c35194c6a3f716e454c8a01131247eaa63c2b72912445aa5fc53f297e009ca7c54bf850e197429f94bf298d532e1778bbaa98f2a7c54794c38c0632cc3ae893d18564ae41458447143a2694335871f0b6e52247f654bfa97e1d72a60d12119a952fe2dc89c914022624a5354b5a8c252d4008532f80324cbaa5ac70b26e552a656192b9951e4ae454f503f898e4982205c2e7098e1a42173d03f00e90a961e182e704d607ec1524287a952102c35e82872969429629f93dc8817009c143840b214a2b22205c53f050e52a4013866700764cf4a2d8a6714a20d4c56081e9153a41e4205821505da48ec4348c330aa20c42a5cc54528293d7656486f7143226847ae87911b1e4f82a5aca51004e2b046bc8ac88fcb059c1f587e4a95314fca544d6980c22c3c4638d68a95f1c0423c86409ad32ba42988d68a9530a1c9ee4ae395c63c1a605c86917912b9e6058ae7262d50d61f69317286914d629a845509e5529e49e894312762fa49e78b2f173e4c5c984943aa9470bf43e9549f8136027420d42878a7e0a1c70c5479a56e1af43c4545782b629d29bec00f20f54d9e27c8640a67b1af4996c4c70a6a13ca819d0331da24d9a98ed22b20670e5c1ca814b27c90b769e787e4850f009c99e866726fa4cb481983610ebe0a1c50086bd0ef619ac242871f07d24c74a2b805d09aa1764500860312862cbc9d5893d1856317449d8b9f0f260b7452d945b80121e22a2bc5d912862cbc10986032756175c5748893113624f46158c5d128e1f6c35b8b0f18122d8c0da844b08421904323878f0452106a143c9470fb61af4143809b013a4582143c48528ae24f4615894b0c06250c59793ab18ba251c3ed8841050e49fa996d32d148a16e452953178d664c5a996c75d26fa009c9968666a8af250c59782130c064eac49e8c2b18ba4c662eb9318a65b250c5978603275624f46158c5d128e1f6c49d8b9f10821214a2b8a1d265a2a7aa2bd4570b722802a2bc93d1856302c9e78943165e084c30193ab18ba50ee2eb85d9286b2ba42df8b0e8427084c3818958a63b251c3ed893d18564c72a18ca9f0892508e272861ca7cf027404c9072a7cb09ac03a53e3928e1f6c1dd91c2a79f30ac35884e118114eae01b80350c8d4df601393778a8a4e829b6c4c709e54af616d92bca67b4cf470c4d9f8872367c01d5029961e21fc8148ae8a6c70a4c6e947e58b861f9299ed18f149a) (ReplayFast.packedGroup 6 0x2f943d34275804e0254a018be4848b009c69e83c3004d036e29f80270d0e1c1c13a873d11561d7449d8bf7127a2fa461586bf0d823b4c39f8695054a19742c489f71ed652a43bf839f01b600640f884811dc21e9c3d285e9010652aa06dc0db115653643d387a51c3e171c2f48e6f01de09140dd81790b3e1a4a122c367048a04aa06dc0db0a96505a122c245064527de32e870702964c74173920b04e60ffc45587a51c56171ca2e800f265632fc48d42a5804e1a1c38382750e7a22ac3ae893d17d21afc769873f0d2a199c152941b0032118c675877f073e27dc026858d094e3c643d249f781be0c840ec875d127a30ac6758b63276922ae2f287a4854b1afc3608ed3078a0b9c6e99259220a0c8213ac0270d0e1c1c15289f70d1a22ac32e875d128e1f6c5b8854504ea00540f894b50bd224b404a833d07b62cdc54f8a6f1fd628b259bc75d127a53644a387db12862cbc5d88c2b1b120304190839f1ed6154423994f91812314c301927f00162cda6c4c5531ed6111ca7c4b7181be09d40f88b9884eb01bc9db8274966f1d744a28c270696508449d8bf712862cbc4598f6b29b2421c9d58d19191632fc0c68509208527de0138f1b0d0e0f0e3839025078522ae15288ab14de2eb452248ab854a22aa1e1c3c30d1522ae01386870b7233aa152c0270d0e1c1c152807100de0b9c3458273078715342659416854b009c78d82a50076199c9968075004e1a1c383902504d60f0c5b88b09282d1a1e3d88c5e85bb0ffc7878013001e24da0c8cb2f1c0e1bc44ac82ab0e5504ce2208474814b420c58540278656009c5628603014a2b4c56b89e914420b7433084850cc6089c3dd8687159a1a5c372813314d64fd465592411abe44fc49e89431276251421c81eb0a3e14b42938c331c0e2cbc57f8c270e5636f416c846708420644550844b0a7a226455781aba4021fd20c8c9e91352288424282272086486451e804b094e15f49008aae82672b4c56686e5158a1a5c56b89e91352288417f853f15421d7449e8943128a4c346158e07165e4fcc68f872b0e5236f4586844105b20b7c29381c103da20c441b88a316161fd43f8847b026606ac1f385d502020642343cac50c0627a45108c5f14d64fd4655893d18561e0c34a8af5179a357c604815914fe0e8459b90090943032445d432b804e02942508abf15821a1c7ca8abd0eba24f44a1893b165e2e7c5868ff506562b82343c4a1004e029416e94ef14c22afc3768ac10f7632ac49d8b9f15e629d45e689f68943009c05286630cc212144558acf0d0e299c2508a391b122b2411392b9036e0d5434b8a191342033ca5c8d590336257c16f881b2419362645580a50d0e513416e4b078c062c1a5e6cb170f0d2c1e5b188bb0c3922ae01380a50cc2121434384a128921a542c88b0728be2f34a1a853f11551f9e3f388a091571d74a2f8943127622ac7038b9f0e5216ec2fc8d5915312f363018bcc960f009c05286630cc2121416e868728921a54113859115ea05647a68d890eba22ae3768603127a250c6158e07165e31745b18c09180a1cac39484e32756315c62781e303d60aac29380610fda108442588a111561f1c2ec844b08f603245834f4d8c06299482889f512fa1d746b0893d128630ac7038b2f0e56404c62782832622522a5e6ca6514c61a5c6b0875d03b224f44a187eb165e152c2a68b55189e244c5a5c2551695144667d85390a221a2a5b8c26b25352c1e22482ed0c0613e46158b6303d622ec3e780ff016a209c7d881431806061c4af879889f33db47d044a18d0e009c0528661094213e44f08a19159e299c564869716e2160c2be8a9d27162c1c121895f16fa23dc1798b630b7622ea5b8c0a509f22b3c2508ac90d2e517c01386610cc6012c5b890791fe913e605293e1073e009c33186610d0e1284a7d945f0096512434a94ff1b7e14fc01181eb19560d5c4a1893b128e3d345c7913f165e2e7c3ed857d006a002c04f8c57179a2a9c27c8a992202410aa7fca630d2e298c3ae893b1e9a2e7c2be8d3714b953f61f5884aa9f7299456383571799128634382dd014a1284a26cacf27c21eeca268b170f055136376860314ce29ec6cfc2ef23452dc64af896111ee36347038d9e89430b749f08d8928921a5458b8027014a198433193070eba1bb402589431e9a381c59784a10e56313c5b88e88a89302943dd878305b92dc6376804b067a1d7c49e8943127630ac5978b9f16e22bcc2be94489b134f8434382dd014a1eec3c18b171b114f8616e80a528993d36376893d128630ac7038b2f1b3f1ca428f8b718c061bb46cf8b709d1b2bd43c44d8994ca3d3453c489787c60e841778d888d0f1a1c7468a39014a2b3c17f80270cc6089c2c894fb15921a5c376860320f20d247fa895f12ba25844b288f71b1a1fac70387db0c3a187c9f08e970cee1ca426e8ec509f207b48e98897106d53ee05294ef05b93a3601380a50cc2198c02583670d0e2b3c376860305ba53bc5648697289a0f1c53d8af312be258447b8d8d1c0e3a32a77c7bb18bd507621c86248d0f0b7405285450f76317ca2f8c5f0f0e0f1c3ae893b173e51c4579941c847b152c038945b079e0c6c190823d01b605bc01e85a30d0e075aa63c3c71d4e3c2ca5fc0df15e9529e1ed9266a86b28dc56383631799501629c84a6a75b)) (q (ReplayFast.packedGroup 6 0x2ee42e388ab97120cfc4558a669773009c3d8868696e31af469e49fb85ea0eb472849cb8baa2bb22cfc0db21490c8e3d586e31916190c54682150cba2942133c3a717d221d48de83830d2a4042116c35b1395081e23b91488243421c4fe40db804e0c8c10392050a7e151406d8f950eba24f44a1893b128a30ac5f487eb165e2fdc477822d0cba099c09094f90b8e3e0c2cf8f8329b226944f28a9f14a650c42b185bb26a63d945c081011621167e2f485e70b22140ca2e8f0f0a9a4fe2090c267045a197429f80270242081c17f832301b63e5494f859f29f11d0e2dc8ac28b3f009c2a283770b3e1d744a387db12762fdc4a18b2f127a30aca6c89a513ca2874529943106c24d4c7b28d4117021b8c3d583db238a40a22cfc54d0a9638ac04a8f0f27f1099e29f80270646036c3a1422d8eba24ec4a18b2f0a8a036c7ca8dd301b6009c2a2853f0eba250c459893b17ee167c597893d17d230ac10382ff06463e5494f8e6e840f009c19180db1f2a14fc10385c704ce197411647d78022004c472422d8fae4a7c11647d79e6a1d744a288ef1f0624f46198bb118562af453189d913322a6452681e9172a16dc5b84267804e14fc10385c70a8a0c8c94f8746840f0c8c103865d0fae14fc01380db1f2a1d0c116c267045a2b0a3ebd29f004d08b679b893d18662ec46158f3504ce08b44d289e5143a2a7c5348a5328622dc23a1d29f2029081e0138323253e081a2cfcabd15322a24553897b08e617e484c42078a7e1d7449d8bf712862cbc49e8c2b004e04842a280db1f2a081c7b594d90b3e250c597853f0242009c9da87d71bf50ade1ab8d88840f1d744a387db12762bfc4a18b2f127a2fa46158abd1596298c5448aa71bf60d5c37191210f560f6c10385d117710486191837701b63e5401385910f6204842e385e50f420adc17f853f0eba24f44a1893b128a251c6158be90fd62cbc5fb88ef0fb63e0c3a1865d202a27ec4d289e515862a7c556943114a616ec2b1836126a62e047b28b0f296640a24fdd4f90a073c34686869f24ca0094270839f02d60a241ca8cd504aa22e433c85030cfd1d0e3ae893b17ee250c597893d17d230ac7ca89fb13ee1d0c2cf94d893ef27dc543474385fe3dac70f94d8856f009c09085e50b8e1ec406d8f950a7e1d7449e894518562ec461988ef1f061d1c32e8f35202a099c4d289e515862a7c534943114a62dc411642678eba24f46158f1b2769081e49d8bf712f5048601387b10646036c7ca82b7040e14fc3ae8545202a53e40138943165e210449e8c2b0cba1ec409089a513ca287454f8aad2862294c1a582150c8e262c23b8ae513be16ec3f6412197d230ac32e80270e7a00ec3a18d0d24ca0e7c0ec854d0a964bcc190809527f20dd408f812104ce3c3c06f84a700ea144c2794207804e1ec429f94f9004e036c3d882b70cba14fc1038f37127a30ac04a83db280e3c6e93285b916a13b867c08a60840f2b2c53183b7040d0ade01387b101b63e5415b82ff0a7e1d7449e8943127630ac5f48b2f17ee151480a8dd31cdf3daca6c859f1c3f3c346869265249a0094223816b051228043f68473106a401c3234dd397ee2a1c55284731a321206323832f17750ade01383230f620ddc06d8f95069614fc80a8545090212c415b94f88903009c2a687390e86152c04a84810a3a3c3c7da42b78ebe250c597893d0fd62fa46158d8914b229a44fa897d14ba4934686869f0b7e11cc1dc867f19aa0adc3234d89a5a61d7a67ecaa51a7628ca5f2caad1a7628ea5dccf95157a2b2c5318a1113b226645449337249a48ec10e8cfc96e315444d54323804e0c8c3ae893d01b63e544558b378e3a2b824fbccbf154926eea658a58915734f48f892228f1729c465f8a6c8ea31b8c3878011001e004c995891b1bf6239239fca931bf62a02343c7a50e6634f2191c0db1f2a14fc3ae893d128624ec6158be9165e2fdc13a8acb0a8a5364191859e8ccf2ee453e459f953e2e045618d1f143a27944d28a8f295241d42398c8b088e1a8c2ea86470572522458843c39792292a191c65d19d509d69c893b5237a1a7ca3140db804e036c39e82751da6052c90587070d7a14fc3d285e70bd21534009948e854b0ff4796808a84eb14fc06d86bd0d2a1d7449e8be918564e448de8ceb0cba52a2132c93d17d246f449e8be915de295a06dc53f01b505360a685e70a6d091603880731e35036e0138d3d004e1c1c06d82450cba05342f385e9296a152ca0b800f05ca1d447ff853704ca01c478d414d8e0e1e9206dc2450cba009c3d8875d12762fdc7b580db012a171c2f28cbf29b1036e06d82450cba009c3ae893d18662ec413a87b107a61d0c01d870726da152c15294b5204a05340cb8f1b02f20d2c38e80c11b122a7c52d929714dd0a9601387b1283509d60138d3d004e1c1c13a8f2d0d1a09c404a85e70bd21534191427587fe52d4a0d4245804e34f401380db04ea3cdc49e8245265e21d4383854d282e52d42f4868d012a09541ed8ceb0e3a4e441d3838284eb199c01d802704ea1ec499e878a84eb036c79b893d1866091401387071e36052c2cf82750bce0a94013859f04ea15342f485e71e6a1c1c1e1839f0d1a09c40098f3920f6239417689ba8b3f52d41ff93828787009c13a85e70bd215343d0839504e20c8e00993fa854b) (ReplayFast.packedGroup 6 0x35fc12a84b100ea05ec0ac87ed19aa20843e3844108552c2607f80c9163910ae3e38141085521e643b838488570e0423b842b10f1244e5de8b068c5304cc5608603012a2b3c56a86a914f62b541e8d1bd1f16254a1bdc2f5074e46f41ee90e88267025409989130c524d44820837b195a07e4a3a871886f70dec04a813312262e7431486e30a8a152c3ae89431276381c1e880712292168c09881710f121a5491180950cae3762314c5450a7e0dec01380950266244c5ce87a50f5a2cdc849866921562fbc31486d70f02429419085a31cbe037c67d8513161142ae2a5863503f25022849c7a50f5a07fc9e386350dae1e048528e5e966f009c3d683db012a0dec099875d128624ec4a38e070fb62cdc79a90ab0d2a48347be91751fc2424a906ca7914ee1b9490650ab8f120e7c8558f7d269245d259bc027012a0dec09985450f5a0f6c4898b9d0cae2cdc1e8813100e24f1c72f5223a41a45d466b8f7d958e3df4532520d94f2335c520520599c2298a849cac72126298a8baca4d0c16532c51f51498a2e133a852c78917de18a485251059792293a881cbc914990f465f787890c6a0a7c1e850ab94f24d2452050a582de0c8284ccaa7164628d282dc1b71469376639983dd166f1d746ec89430e6621dc5978d852791244e04a86630266009c2a6891326a22cdc8208cdd83e23372820c54d0a96500c9c64b378eba24f47ca8b36922714fc2a2875d127a3e543d683db290e1d744a387db127a30ac53a8a7914ee405c681834b1d8a244a80bca75261a29e2580c3dd16013c6e8d38a369a772a94554929901cd31b65388d3b1451244e3ae893b17ee250c59780251f2a29d44e08a7913f229bc53b8a710d2e11040c88b0d1702410c59a85d50ac50f3e4e48a011bde2a4a0a9ca611a2a4c3c532413386f6025409986630d862e7431a81d91f323cdc4a188411e6a051c49d8aff127a30cc67094ea828f29e452082e11e3504ce1bd8133173a1b0c7b68635265e07640ff81f30eba24f4619854d11ba33844894133804e04cc389871106f6152c29f85450a9a1d7449e8943165e051c6368153011207c411e8af5270e516c1cf84c70b461a4409882552081054e00891270f12516c1e784c702a531b63718a75130227e4301911114e223744ac864102f606fc10e8c9f0fa5051e013837b02661c44389853f0eba24f42a6854b0dc602542c890a50e3a0d2c63690170f12051c57a50178e3a1d744a387db127a21d4619866b0b220e7c57090170706288c894838504fa4262636c75d127a30cca5289470fb624ec57f89431c0e3ce400883dd18da22a400d88e5126e407480990191a4a416c84450a594ea180c7c08a5698db1d7c49e887518da3ce284cc30d20fa070c056815d16db105420b82a902fa2db2099c02706f614fc2a5854d0f4a1eb4099908315ea00f40f8823ca107516c83dc4c70d1504ce3ae893d10ea0f6c38e834b202241ec34a8af50f0204ca83dc7890d1a0e7c85545a189c2508a099c1590eba251c3ed893d185624eca4f85a10eae0bec1778a61137a296c4be861f0c3a16dc76281328b4321d457085a11447180c53045a18742105c83e81a9018205e409885a114460e0280bc3dd20233d2453a4f4d8d2a2c1a772c3a114c932b62a685172806168c0fc8cac99bb32b4a3a85a30a2e1c62399ca7914da29c457d8a7688771c44772437b812a1ccc21d8e4b0a7e1d7449e93c10fd62fa43718e5d27224054760860b125e1a641bd47338e66195c21d80950a8a14fc3ae8943165e3d32584c58d19b910ee399843b0cae33ac29f87330876195c72580270e261c445ce875d127a40247d08635012e2c242a6808903f23cd49c88bd126f140260098fff80224ff27dac3ef1ec13c6e8c88a4088771ccc04a86690a7e089c725854508762e7401387110e260254334853f0a963c6c7d0863503e64bc27d0d177028f1a0c0a385a29edb07f480b4f618c1a183c3e187d321021582725c0951c9510ee5478aad08e62b442978a1d13ca269454f875d1ae6250c49d810101f203fc4598b2f17ee0c5c2478cbf087601142e88aed0fbe3d843234f4d9cba3daca6c8ef520293c6e0088f11801e4fe2725ce4b004d3c363058f108e671ccc561875d1276180c3334e6f88f211dc39e4733812a14fc3ae893d17d21ccc72e80db2721394623c8e1f88ee2cd239ec2f522051cce4ca8a0d157e2d0453a40db8d5246f204ac02701b6025445590a4848b11cc0fbcbc9166234aa04ac0db0c9e009c4558e1f01b60254013864f0ca2091439e81f70e661e9239ec73d03ed091638386bb24ae152c346946104e61514978932b001e1d74454802f123623844408473042a0d3c4a1893b1ae62cbc57f8bf7197e063469586490eae183c8ba8ecb0a121fe204ac0db004e22ac04a414d8e0e1aec122814d28cd0256013809501b6193c70fc5e50b8e14fc3a3409581b6009c04a88ab8d9a34f204ac027115602526e9ca6f26d63cc25dcd2931a9122ae06d865119d6036c328853f0eba24ec57f83db27220d2c17a944b0665167e9f485038d1a025c31a40db804e036c94f859e864730ac5f487eb0a05036e06d80270b3e15145558a7b1582180c50c89e113422ee419185c707ba0bd445543238f6249e41914bb981b6009c2cf8545155629ec5608603143227844d083db05ea))) (q (q (ReplayFast.packedGroup 6 0x4106376904114e24a24536536d9ca2158a97ece8f14f22afc54586031d1e521c55488d7273e32fa974c5d314354a6e9b6945aa51331dc6fd4f558266057474785451eaa3fce7f98a7f14ea539c5204ff3a12640e47f994e723e30b844d489e9284a2f241a383a3074a21b44358e070322221c97e8e3aa25b1bb42e98796a127295452590418dda2bcc3018f8ca0732b149d08ae29fe71a543f48f769eab29e455f86031f513a3e3da92349aab47c43c3415d8a7e0572603c9230e5d130e747904082bb3fcc261813302ba1954a0584c302664a6c0ae4bdfa976123a0aec53f02b92c165988b20830b0f740c249fb83c62db24edc473251105762a2815c937740e453e415d9fe61c74261813302ba197c4dd8a7d1586294c5348341042a2f7c92449bb8266197c84981330cbe35547aa86a9180e0dee5378a5b13f629120aec4c325d24ed47f984c31cba4e4430189bb074e1aa438e89891402272452d8a8115e20cfc1bd8953164e44b44ed80ad02ba10f42228b049eab180c53c8a4f1eaa29929c5c00f11c94b7e9da865f010a39749c88c078d52180c32f91bd12a623dc603861d25be11046c68603275620bc17e82ef147e27d42dd88d4810b2a6c0428a6e9c534ed49c085b91d1126ee3548603237a254c4a688f71c5226ea744ce8914dd4de65a590c0a67b52f4569532d85960892987cad10dda2b62979cabf0dda2b12974cac31d5e2a7a7f9c53f1fe518a66c68629272d429685287a8a57300fc0469404a04b517c3728acc9fe704cc2619025257229f4568865514a6194c5478b9d05c208545e4834710da381c420823303b23fcc31a4bf195322fc454052b989864094099929b8caa4a5e2dc9278a5272cd43245279a9b629ba92bc01128012fc65f88a92a2d345a4320524f98f22a9a8c0caa9273e4602281c635040207e488984c9276e1c6c281524d9806533c549522387e6325a906c2f5234540962a29024a3ef111c54850e9a49e3502855d4f515b142963d293c7142d424e55f94df14e941065bd8a44a04b130c099902515862a7c757865f20813abe556860315a228744f289a5151e111c50d83170ba2175445788ad18562d9c5b2861d1bf60a2c7575041a04a2b0c2618ad114fa538c099502589864e4481293b48faf003c3eb50258c06397435483d09d132a6c540852f0d5211cc8de895312aa23dc4588d8d1c0e301c2478c531a2607640208e889f17180c7c54fa9949e302ea438c0a96974ed42dc9166898714fc0998b4b1876130c8ab4ef7977a2ab2261c4c30266193456186030cb2151477b44c38a7e130a7d0cc1f17913e4e2e98efa9edb038c1b5858523ed382e6c883389b17291c52e835305de362a6efc4471bbd2ede223831d063603040ec8bb6898704cc32c85452722130c1f19381192f11cc64b4b4b8a7e04cc5a5865b22ae51bc099864d169616e47054ddf80860fcc1a68dde9c172a7c5378a99152e2a84656869f1c15392e53781f7148938961f98a6e9bb33ea45574d7f95121bdc5484cdd9f262b12656ca990dee2a825a5c53f169518a64358d8d0c512ef653e8a8f048a294a5a5c1330f661e942a2865b0c9a196437194d91f2a198417a93908cc320b43ac8b2f10e218a664590e088572a041228a44818f0bd4301882d0eb22c9c5978449088219043218e9708f2087459a80c715d108f636b878282670254099823d08562b3c56486610c52195c546854527962b52344c0f9069a0cda330c133085608f45ce8095159e18a432b8a8d0a5e1a243304b2d8a5e1b943058a1913c226845558c8d08e636346f289230baa174439791e325d11a265678ac90dca15148208aab03e6323431a8d8d0d2a2cb2330c133047a18a432b8a8d004e02542158a7b15922e74567854521262aac533847305de3202314c13314a20254567842b14f64fbc56445259662275a215c23d173a04cc53d8095159e10ac36186351f32299c1d085250d8618d47b681f3265e3892215c42b0266152c2a68933047a2e7401381f30c6a392c38887131f4238d2215c13315aa0254a21423d885602543318133158229ec5678a1913c2268411e8ac926a214fc2a2854d20822a74555862919ba299a314c6970c060bbc14a94cb19020f7c1f088f308f22ba4251c9ef1f9d08f6099842b15820254330866314f62b3c01387130c52152c29f85450a9a2a7455589330d1207c411e8af5270e00eca2d839f05360bd41ee84c726da1a442d184a304aa0754098824907020cf41b38877147221ac5914689926606fc55587130e2238d40bd86e30c0629ec50c89e11342299c17783a1067e0f745a58b090fa619044808909185630cc438856b203e48ec0ec8b0704161a540eb87891afe1a225a5c2d9043a10544ac8b67110521ee1ee8b90885704cc5608095159e10ac56486970dca29ec301866307ba152c2a68933052a299c0f882f515c220b448089110c862d2c5aa429585de1d64416887b12223614786813105292cde06884a0963b20e40f649139216247a215c0950cc604cc01386290a7e152c2a689330856420c0f8823d15e910ae3d683db0a961534499854515562a74560860314f62b3c50c89e11342299c17783a1278e0cfc584842b163a244c57a4b1d9612180c3c490251afe01d4489c159122510ae0df86030b221a5435686ab0f121a34345902526e6) (ReplayFast.packedGroup 6 0x3ac53e8aad1c962b649d194691e0e325c4af8a8f10d6300c2b0847708f228744f289a505ea37d46f78a3b067a208a7f4c6950e51392e71b8a0f01d6392c7f493d515a229f42a5948f120a294c0ec834705c22f2410a905f10d94f565688aad14fa4f5436fc3dd036e03e41a48d2710de21ac613888702324bd420d804114a60b4c36f53d5a89228ea7f4cb4f0e1e1c349ea8a069c9703ac54f89e5134a29f42c88a6905de392c56c93a328d23c1c4af895d180620bc43a85bb00c618343078d8501623fa2a5ac3a105de06dc1aa8b9119760f841ef885b10c630cc5fb88ef110a393420e8ae905be3f3a725ca0f1c6e03ac54f8a691c9621ec3ba8ad114fa2ab41ee8a131476161ca5a54bda4022ba2a5acaad14fa29a454784730a5e0f741d0854b120a07642b5886110b62ddc57f86670c7648ea725ca7d14d20e845568a9f187638fc3d98acb0f521dc4305866707b60cf442d8a131c8e28ec0ec854b0b0e2412075c0eb1c9652d2a5dc92f12b952d6a5a8a7114fe29b4a5cc3e9192d52d62dc94b2a2271aec0fec62f0c6250a40fe81f3222552ce5498aa124462a02a55ce3b2955371671f87b31b8952ae16f8f88a953086c5b6546390d620bc30591029c9716e40758a0f1c96518a93cc1f91209392e71b8e4b187649e4a47c1ff2903152c482546381d6518c507547ba85251bea3d80970d21518e52d8a93150211cc5378e3707ba0cfc7258c3b15364dfc2a582ef074e24140ec8b6b2626218442f8b7712a61c8c5774e4b94de3fac5498a8108e62fc473e8a9b1c961ecca26c36d0ee103ae71b80eb0b725134a2ec58706d61dd2a26cfeb14dd03ae9c880eb1c6e056c85c944b8b0e155a85cc5b91f7b2a4c5508a5b145a0f8c85c8fbd189951261b5882281d703ac9c84e3d874e39f471e942c81d7283c07585b92887536c7f5943586da208a7f5c3dd145a0d247f540eb9c6e38fc2c387b30f52283c71b8771169e1c3c2008197033a03ac9eac7b31c6e2d3c3878c3b0e6a088c2a6854b011207e45ad93d503ad03ae1e9836f0a9a152c075808903e605e45ad4feb952628b47f59431983e349e17a83491a4d508e233851f09493e4e3018b32941f283c7c98a7d153e2b44a11887b14d20da41b58a5314760f74a12cfa125e921ee53e83a110f628ec1b68406a8473e4c5618a9f14fa283c71b877527a228ec94b854528170d241ee82f5036e2b4450e89a5155a3abc59180f9090a21bc4358c27110e16dc08c9163082e47149ecc049074642ea9e8c57f0b0e3aba94bca7d14d221ec54f4f93941e3e4c9e88369252d4f469da93d10b7238dc3ba85870afe283c5498e8924f14f462dc8a0f14de2a6c51683a70d521dfc4ab87db08f905762dc8a6f152e296c54d808515e20db44ab83dd02ba28b27c9ca0f0b7229bc54b8a5b1536180c5788e3d85de4242507cf930f661ea471b85450ee20cf41ed8c3b1f2a4f4453e8a9f15862ab417a882d0eb22cbc4388e3d16462f2450753d19f261ecc5a78e370ee21b8c61d93d106d23e5413a8953129a36345dd82f51a8229029e8cf9318763e5413a871d212320bc4a94b53952e2d4c54c4f939f26508c8488a7d153e2b64a3493d927a2502c53453d986d253d2848d3d921224f441b690411a5234cc8605091867a0da41b59090a8473e4c3dc8e370ee1502e5c8836d14753e4e2a2940b1f25505e4178166a817502ca1185b9282d508e19e836906d64e44848c5b9212126c64d88166a82f43045378a971526296c17783e30c063d646264f938a8a3e4ca05ca7d15862b649d194098c0650167c68f069f271c7c71b939129b24ed42dc85bf0b7a2a842e983a718b21acc3ba89891402018446387f110b22a84a6c85d31e0e25943ed896311de257c60183e3292212142c38f93145a089c0db8601083214c403f82e29c7b180c4168b25088e37ec9ab861d0dc638f2a00c0b902de03a29fec7d30ac1280e56c94691405424654f8aa107ba29145168dd3183e42429fcd48114753e4e54f8aa1148a2a4c7c98a2ca7c329bc54b8a930c0610aa9e5d3a320e938de29f81328d0f29c45498b91145d05763ed90b6826705740998e371c821ebc3d482cf0d0e4294341c401033a1ebc72087830d06168a5b4cb690ad54f0e0f49312a71b2a9452e8a4726822a9a927ca610d2e298a7aad3c315351a1e0ae81331c6e1ebc3434e3782ba04cc7aa85450a07193432a86530a0638da8c0cc6b123e1cba281c6530c9a19545ce850323024a74314d45f249e182c314895f281d140e3618502847b1e1c11e8008a5d30e845b05041953648e49e14f5d82b62904a73933c9eab15147aa815d02663d7432f865b06531c741948ff3957e180c9e54f5d82ba04cc82086591fe64e32694ca7514c22b1454b8a3318ef0f8c5c8473f94da2964a648b91145513e630186ed0e7e31dc27c84470a5e34a46cf8a7098ef29749748a5889f329b47ae84f88e7f2a4c63b873ea7972aa49cf93951ca94e367aa81332082196497eca79157e29947a98a4ea08304cc0ae86650f6a3d548209456a513290c0668a58a083180ca06815b14e229b497684730ba601ac6f24f5582ba04cc7aa865f0a8a22de97e832986522a1c56293a11bee2a92194c60320822abc5488aa1228e111c239852f1a5e0ea445788ad116e30ac5b387db0c3a1f6432083292545)) (q (ReplayFast.packedGroup 6 0x20bc43a8fb10c1a183ca1385bb2112419c7b341fd848e03ac0fe898113f229ec53789c114e229dc52b8cab06ae24f44a1893b185630cc5978b9f15fe2fdc4748a7f0f621c7480e92011d3a30f453a4e9d8c1616dc93e8b8119aa1fd4642c6fb043a4f120fec247190a03ac74e8a630c161c740fe4e9d9d3a0d5c3b0893b173e3e2c1f18ff527513e2e07582ef15ca504c4558f949d3b03ac5338ac905de182c570895d19963f7456b4ccb81d6299c3d8833f1592182c53382ef15562b8446b94cb10b6220c50c89e113421c7c6658c3d1581332e2db82ef07420c3c064901d1c8e26fc0f581e31f9e335442a8b0b0ade11dc2fd8560990b03ac74e4247a7223e2c3358247021a03ac2c88c851995483635d9460990b18a4335871f1c6e0bbc1d0942b06ae1d842dc893d134a279450e8c2b18663384187901d03b203248dc8c85158546e62db927d1fda2c1a665ca9d153e26245008a5b06ae0e9c65582ef1dae24f461988750b7e0c3418785bd05161f3c66a8827101e211466580d522d302b41304f8ba72203ac74e8f8b0c513fce38e882e9f170bbca1583570b722f1c5654e9d953a296c330cf211531091e0759391048e3fac54f42478a22091c314c5b914d1091e17782468a2316e451d42478b720e8487c8ad483fb3e7c53340eb8a8a091c07586290cc207f42888e371c5a22dc74e84f9a9d613e49d08df7150d3a767f98a649c5b1b0c317947b0c61144671b851128ba38dc07586290a2234d424281fd0cc2091c3ad8e2d1eba29c451486ed0ba63a746d54f5d8dda2bcc4af8f5d1f162a927aec6ed15e6258c477895f1806363443586ed0ba63ec47c18561046211e469394fa9c5b29e44ce89dd15362aa451b939f157e180c0db8f0712be258c601882f11de16dc2b082fb05fa180472684770f864a42288c1fd0cc203ac31482471c6e3d74361862f0c62115c0ec85112292512c2c3933d13261a3434886e30a2e4544256804102b629c452085d305c236ac5cf8e2d06a620ec11c51498d8618bc31881d9087234948b486ed229145a65378a2914ae033c1aa8ce511a62194943900ea2931b0c31881d915e64ebc4af868710be300ca8690a5874215aa7aec1fd0cc2091c71b90a528963d74a2b50a583fa19841238d290e3a1a0c9d78f5727d534968d18a7883fb1984314824701d638dc5578aa1135227a45108ad303fa34d456286031a4a2a442dd85b708e6286c2238d2f0ba2175445788ad18562d9c5b2861d0fb246e46fd4d259c6e07f4242945d1a4934d63618f990c6134963308a3d048e2b4c5508aaf065306dc51089a914fe451c693834901f221bc4358c27110e16dc08c91c5082e4bd49ec41fd8cc203ac31482471c6e5034a77944b06521b0c0fe43298cc2091c71b80eb281a53bca2583288c5315143144c7f955e27a45108acd15a62a44372860b08e63bd4297939322d236342e885d512464eec17082d91a6918a69068c7f06d6429441190a51c6e03ac3308247241a31fc692948103fe18a28a2c36b249a208c54050a59c6e03ac330920d18fe0dac74c88b69a4b2b4c692929d06d64912692ca7f05ea2b343058aaf158a4a7434b8b27116e320421c85870096451263fc6610e3a5404a4782470cc25404a2f8af312ba1c7463f892f154d31fe9068661048e5404a2f8af312be1c748528c7f28be2bcc4af886b220650d463c4cf990d61c7452d9149249a34946798a8101de33e2a80c71d155e29fc4d489e914422b348a38a6b0c160cfc5c494cb110617ec679520d8a8a091c330920d2a1229fa906c661241a091c9d7950127d6257c4b28c030fb6542ca878a2f0d0e541c97a839f148e54460ff93a6aa1f198412393af2a024fac4af886b05ea349c9ea4edb8f023b6c004550d944e03e47d8550b955228dc9cf8d50aa032abc51e8acd0c165402906c5450cc23e541239503241a54265388a79145229dc2e98e9d1a6d483612386611f2a540ca2f920caa0f28bc1a48d4eaa0b2a4c6938a2caa072abc53f8a3d2a030bd4a7fcb331a4d523ea478a70a9f728cc70f8958a9df2a848ae8a7ea9d713e45524ff394f20bbc7f951a387c63d528aecaaf135227a45108a3d14d652d4569514994b60cfc6e950a5a8be3e5438e91a2a07340e45254caf8d2e44c2123c0eb048e118e3da92ec853b1ed461e424781d638dc12387b50f061e1c61486d30a9605c43b885a31cbe0db48a480930a160a72123c54501d61ed471b8c3d0f6a1e0c3c38c290da6152c0b887710ede118c2d18e5f0b1632bc289850b048e12a2341ca7114fe28a42e98df48cc303ac3d78e410f520b3c34186608d0f1a1c52e50639526296c51690b7183e3b7a330c0eb0f5e42940758e8f16e21b5471b87af0ede1dc419e8e410f520b3c1ed86e30eb61644200817b187a418c19e836d0b0e3e5438e875910e219846a450638e3a30f47ca8e2f14de29c452b8a13145138be8ae82311d3e38bc1d08b91145e27b458494cb105e220c42d88770b6e471480c90631b09538e41081409d3f3a7c549487b953e21ec53454df9792294a75dcebb083103ae2a280eaa99f13ac317525b83f2496a9ead3d51469523e53b93d58ba62df2889c80114a5417e8898dee9be308541a38df11a813f560ff836924b5392e31881d90ad537be35d862f0c6250a47ea4a0f867e0d2451340eb941e) (q (ReplayFast.packedGroup 6 0x30340e64d6b87423a9419f82ef20d238bc6b58a329c5f0e840e64d6b93da26d491e83dd054e35ac6f285610dde235c46f8c2b10e21284a5e4d6b85de11e423b925510d221ac6158887094235aa67cc9a5143a2ab456889e5296a28ea0aec5c705fe2a6c0ae8aa107c63c1c7de895f12ca1f6c67c415d810a2a7c54987af02ba38bc81d842b1f370db47414e2f8b8e05743d78a971c5e1e0c34a8f9aa05f004449b4f9b95262a04239898914020bbc1ee833f2922379446b88df0dde30ac438861d087a49527bcc6e50d2e1ca4635891e9c5f3aa47bc8a449b171b9454c40cd83fa02140668a7114fa29bc14e8d8b1c5d38f6615919a9c5f29fc3da82ff25da1c74a474d8b94ea29f42f385e922224cfc1ed8a1314520dec7148a6d088e498a115c6bb27d103360fe80850b8e0bfc066815b045638a45decf9d15b108ae17795031eb23262066c1fd1c7a02142f385e90f660334326829d1c7e1dc45568f9b0b0e0db45de40cd83fa021471e82ef0b8e0bfc717837b205e38a40668aa515060e846c540cd8b8e02141778e3d205e0bbc1d080cd13aa27dc5438995141a292c2dd88d711b6237c2398353186622cc59787db061a02dc221864720563354005822b0a461fd2066c7b305fe1e0c97680cd0d2a23cc94484471a7140be55693f7151d38be3d985e90bce171c7cd87b305de0e84717858b1c7e196c81789f71466235c6198cba9c5f1964717502f937e216c066c2ff0f064bb434a80cd22e926fe1d082ef197626fc5124e2f8f661dc419e859105de0bfca65888320560f747174f9b85de28ec50383a1205e1c3c6db4e3d810a2a7c14e87b5152e05747148a451ada32da714c7b50cb651321bdc6590b0e38fa0aec2ff07ba418a042c77b27223e6c2dc85e705de0dec2e382ff152638f47f5808528864fdc540408595361dec0ae8a97010a1aa47148b2725be161c754804b08721e7425584af24d24cce2778538a123212c300437b8ef64e441bd8f9b8b720bbc2e38f9b15410dee84885e70bd20bfc2dc87b30e0e1e9c7f5840105820dec0a6d03b02990dee54b837b0cb619649f0437b8e9a1d4c34a88f51d520dea848d0910b721dec17790150b8e2df455050918f6642442dc864d0ee22a4c7f5903b06da10aa95cc4771ca94246177877b212209d2665d31b0c7a159214ac3e315ad07f607582950c162b243018a7b153a04cc17f81fd0b724ae2250cfcf06131ab40f58b62852b03ac54e85b901d62aac53d82ff03fa2a342398591153a278450c89a102662b546658acf052a19ac95c84471a5e22bc6158bb116ca154c06481690612128295ccad51c5a2b02665c59101d629ec7b38a9d16e2332a8b1c34722c50efe37f83bea5231e349f552878d76519a7c4c09b1f1114a61798528a04b1c7c8125255866a040407f935e9293491c4a4521986aa4862814d49f205126ae5f989aa9ad33e0c6b44fa781363e9a922c01f295548ce1aa93389907491c6414951997e25421e7c989079d261e01a8986a05f0d548174e71a48e39c290dc0392571481e3ab93be885311e42144f89803e3e228ebc215246525be17f896ea3a7182c9a951278022449a152c713054946e617793eca03f15740894fdd86ee4eba26bc4d723a51e8e3d193329f6b10bc8eb4219961e33545748219161521ce271844c90c70a0c145885d0bfa1cc230dc09b013a1072123c6c30c6107f60fe824701d638dc2c889a113c2286454e8aab14ce0bbc1d082951fba16ec30d86030c1a183c56086c30c6218bc0ec8439061a216c4318c3310e62fdc5e088850aa640ac06487c9104e05047da94269fbb0cfc5334fa7836217f49fe42198de20864321461b8cd60e841778a9d155628644d085910c361b0c318862f03b210e4227830d10c2218c6198841165e2f044428553205603242a68933037e07cc0e98a510d1a36c437192548c372b3c1d082ef153a2aac50c89e113422b0425080c9061e218442d886318662c945978bf7178222145c085532056186c5b186ad1f22410a30dc1eb0c36064482144a187421284430885b18662c945978bf7110a2c1c5c085b720561ab466a87f51f231bc4005864289430e84177830f1c8e07ac0f184a10b6e0e8466a8b0f11722c2c23b8f91110e40ac25e89070c8e190400588078dde2ba225ec851100e15842e884bc9f2311dc6018d8d10522e0425e429581d6299c19f80eb153a299c1778ac90c16532c42d88f3159e0e84187901f1c8e03240ec88971f221a541ee82949f2338dc3184897959e28644f08ac10d2e2c1a123d39101d64f7412386290b220bbc1d083570ec216e449e893b128e26944f28a1d155a30cc43a8bf70fb60c3c80f902b0192225a052c0c90b6e49f40f184a100c2335446080a4912f0d5c1778ae50c1a183c3e4882702823ed46c24247953e296c1ab921a83fb03ac71b871f048e07f45b886bd112e26044fc8a7b14de29c452b8a7f1956174c1ab893d127630ac6198b9f17ee3ec42b085bb08f23e2c7c882f105e631341f687d29f2327044fc89810cd61dec7d38a750c6207647c84fa7a37249f407e90429f170fac903489781d6091c0fe8b710d7a38dc2c88f67112e297453585d31f4d225e1ab8761127a306c6198ce103b23dec44b86030c622b127b3c9a113c22a745558a6715ae505417783a107c63c1c4af895d1806) (ReplayFast.packedGroup 6 0x21bc4358841165e21444438b8112a233fc73a46df955a2b4432f8c0f0b0e28ec36f940b15851a0e8a08a46848b03ac2e382450d063a3c3c5ca6b11ea53c2341c5c704ea0f440d1868315b22b8c52946839fba0bd4417895f0f2a43021e8cfdd07a21a0c55643d1a7020bd43c542758b722ab49fc8ad8848b03ac2e385e70bd20914747897d13ea26f452e8f39010a0f6c38e8d7d1712289c1a38e29147d09163d980eb0bd2171c314873504ea0f443d987351b8a19345528a4b048a2a1a1e8c0eb0f661cd42e3837b0cb21dc419e83d1155a294c51d917d17910f462f385e90f661e342e383d1010a342c007801107ba22a40178881177a4caa1e8c7a308020b041e886950e9909d613a85b91ded09d63d986590ee20cf413a87070f4e0f6c20082c10e9a1a541e88aad134a28744f28bbd85ea2e2213ac275155a269450e89e505ea418a13ac61504ea254c17a946283fb03ac2e3808314b607f45508f0712be24cc7478bbd152e21ac8a29504977b2a841f18a9b0b8e44ac30a8f0712be49345408f5d03464daa499c0eb153e2a842e38f0712be21ac7f58bc9148a068ca5941fd81d6171c0fe8a9f1d1e1ebc54d8c5f047a2a6454b86e50d2e2ef4499919d0cbe29125deca9315024dfc2398f7892670f741928771145a54141b4886b148a221c97a41fd81d617a42f380cd03fa24cc54b842b977a1c4c54d8a9307ba536c21582f50caa07fc540937f04ce18cc23988af1d792ef654d944317e124ce5498feb29b610ac1b38e8888573faca6d8587181d07f654987b30e6a3fac1bd842a8107020c5de860b1592180c5608a7b05de2a7455589e1143226840fe85c705fe16447b383a10bce17a46888713054e50ac361937328ee4cbc5b88933159e02a419f83dd1eee31e4441885b20321efc2b54c7995fe2fdc900923b0ac2086c3e94bbd81062aac53d81fd05de278450c89a10b8e0cfc8314a03958a1b0c5664987930e46c247acff312bd1e2e4278ae110a2257465f8f071521053665d8a32810707f40a6808288c73eec56c415d9b063b7a0a6c14d0c06171c0ae8a7114fe29d4231878b14f1118e14e939082bb053477f860b0c060bfc2318f0102b605749c08aa5154e2ab432a84f98d86091c04b868c82bb053417f846302b6057430586030eae171c47a8a03034613e432a8e2d18f22b3227ccac509f22afa501c2ff02b645746948d251e0e19544af8963119a300c477914917e6436c7c194b527a923d617f815b02ba23d40d18fdd0b721a0e56c8c97151d118e0a6860b0c061a0c14e84631f291a0e17f815d02b6196c34181a329f2417c43dc5b915951a0e17f90b9140505765378a931542056c7de83e30346325c540414d8bd2179c30586030b8e1a0c0a6887b0f5e2ef40ae8a7514ee33e48884bbd954a2a9c67c932a82bb05743d7860b0c062ef41d08c7f1f3633e4a748ac698ff1ebc3018abf1eee292c754919b150d2ef60078013002223947db892682bb1ebc0ae8bbd0c16180c63f8cf9146a27644cc8a11296933e6361871327d21e9a63fca3313aa265450694b4977b003c0098011247a22a40178881296921ee0a686830b8e4e4447a86030b7221ec56148f58b7233e20a6c6830bd2179c2e38c0d27221ecc3058603177a0534387808505821d0c326903b0ea71d4c47a874c829b1ecc00780130022249c0a688e4981b1ecc14e92ed1f292ef62dc8aad1c5e28ea341c5e90bce180c2e38a6f1cfa2a5c3418a9f16131ebc7db4683819a098c54d871315260bfca21937f1502524423988d711b62fa44598aef09161a5421c937328ee2c62131c22b010903360078013205d02163d9870f0f4d020e0fe85c7010a03340418a7114f21a0c1318a7f0f171bb44fc898105da0fa419f8dab12be21ac601920106660cd42b0821d0436520a131ca7d14f2171c3d78a7104c629d481d8f9b0f1629b452088db08e65282131c9f9130227041314683810a29f458482ed0d052c2653785c7145229c43d781cc82bb0bfc7728ea4810707f4066815d010a171c17f8083177a056c58481a3181a3e745574c0d961204347ce8ad3152231fc50d8ac50a0638b20d1c5870096197c28c85f7034606647504b0985fe45748d186ed1b3d020e0fe80cd02ba02142e385e70bd230345848aa9155a1ebc1d080831f363f62041caa507421ebc9958f77148e0db47548a830a5e111c5d581d9248a2a9c38987a701060b041248041092238f445752458dca32ba584d2451611167e361859ea48b0e8443d87af20763e6c922926308e6379437186e50f4e53a436193e90801498e7bb8a42a48b293c9ca81f690f70e8417782ff10f6208c19f907511ae236c61988b3061e154418b519b997e300c47588db1166381c2398a1b0a5e28342db8783091e180434a92451a253d3600780130022246a6b5cabf1516111c65f8e3d11ad2c261d082ff1ad61ebc5848f4d07423ddc4f889791372098c5254f4d9d520bbc1ee833f1e9a27544ca8a0d17113d3650d898513fa27141314b0987420bbc17f89dd142a2afc1ee92fd067e2c242dd8ea9151632fc46b8c2b1e9a1e0a6b5cad110f62b0c2038a1b27a239fc5474c0d83fa02142f485e7019a05742e382ff19f230346b587af05de0bfc8f2858b0ca61dc419e90691c5e27b44da906387ba2e226b5c2ff1ad630361ee8686839b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x33220d9cd8d10be206c47b848515862b443018a1d134a2b2c0d98df91b7a10e4529921908ce197c51d93d1220d2bc65788151241533260a7938328d930361fe8f0f07fe004c9c5432b857e16e41954bc18b0e2d2e32f855686572a5c1958a9a95e31c4c13882a509961a4a571c4c90e2224ce5ab9402916f180c32087a308f206ac44c42dd87fa0b723d1c60319161904809847708950cae3018af10656254a3bccad10c062b649d185bb1bca11dc3bc478b8c06379423c892312be16dc7c591010fea430c66a47798c061e444af88f7224620bc18485b724a50afe3ad8083057e14ee3da925086531324384854b16ae023215fd37b057e0ca486085b9152e180c4e48a01131210aa194c3291585140e19f886b1806480491d8335290a1582194c60306522b62231c7950f220f6c3718f2c88570bb41f4833f282d0f4632c8e9886570bb441742bf8eb6020c23287b31c560afc2f48cf51ffd0afe3d984650f520ffc15f8a0686532ab44d289e5143a4e8c1f4833f05da2e2218cc4cb04e6022215fc7b308ca1ea478783ff27fd0a6e8358aa484eb0404a414267a8fa2a82075c10101fe2baa063c6552271020e075808314f6031c5338aab15ae0caca0a842907c65334783895d12be21ac601856108ee0f8c50c89a117920bd46fa925514a228e419e804b04a6274c560425383fe496c09940c781d6020c53380c70c06182c5608ac927ba068e3618f9926b634d2063c0eb0106299c54e81a315aa4d140638acf155629ec4f08a1904a638dc5ce85c71a220a9c3d18a510cae2a3429d8b2d15921b0c94d425394f60bd45558d3515924fbc528825329fe28e2129c1ff06ce496c099804b049f2cb4546413384a6093c15f8224818f03ac0418a67153a068c56a934515822b3c55582670b8e04cc2ea8a7b13c228644d082f507ba213c3ac882d178221c43ed89111792349c5288a3906ce031c56482750182037c2a98af50bf6111c3c48a8d073e0c640258eba818f1b9434b8b5504b2031a133c0eb0106299c54e8a7b03462b549a28ac1159e278450c89a104ce2aaa13ac31f03e24532133c2f5109e20b495c8e5510a22c9459784790b6e158c2dd810101fe2cd410c89590d5a1bc45b181e10fa507f66aa8d3c83474e3c075c1fd01d6171c04186030c16068c5388a5714ea29dc13a8a7904ce29fc6fb8a6d0ca634d49c84267a722098e3d78c5e834707f430586030eae03ac2e3808304c6099c0d183d10652140c69a8acd28e2257c14d946286532a5c5528abf158a51ac64b8a87065240e21e8c0eb0b8e24cca6c86030e861ee47ee87570b72269450e89e515b2390c23184291bea257c329931514760cf43bb41a381d629ac52d862902b6288c53185031c5a068c8a4426784c603ac2f385e904ce0f443d78c5f047a3e521e8c0eb0bd2179c2e394d907a210ac30585b915a22b2c47a8a3b06d6512483a8a8f11b6237c239852f116621c42458bc90872402c529442b819a10ac54f43d18c0653e2133c60b14b6288c5318f390b7229a43d78cf884c703ac2e3826304ce3a3c49994d90c061d0c326860b0eae0f4489c8fdd0b72269450e89e515b2294c7838429068e4c544af43d18d2a1aec5658c591599099e52d8629053a288a131c60b01d6171c2f385e9181a0f443d987350c16099c3bc8aa704c64caa3bcc7b30c9a0c943bc826311ea28d23bcc8f52479099e30187571f2a2b0c5258bf50e0e2f24133886887a3288c53182631e7107f604181fd14ae29c44fc898101d6171c13a8a7907a229fc37683e90f32257c6018d8d1f62158423c84770dbf2cd432143d184ea29e407585c707a2290436f8a7527221ebc11e46dfa7221ebc62f8a770dca1a5c8ce43d186d20f4474187af27210f4653c8a7114de29d450d8a6d1a4a1ebc2dc8a7c84eb3a3c9c8424592be300c7d841fd810607f412286df01d6171c13a83d114ba2abc55483d712be21ac5e48a4705363d740d188b687a31e2c04180eb03fa091436f83d104ea3f742e385910ef2140c69a8ae3253a40941eb8c970852257c4ae896310d6300c3f588ef21c2440c7d890db0ac23e0c2db823108ee2d2ca248ef924a92d2e17e82fb0f8e2c2c45e85bb199233b2571cad3220a36441eb47798f16020c07581fd048a1b7c1e882751e02171c81c877921262b8c5a5869521052d2e89691f095c74a7481292e68f17020c07581fd048a1b7c1e882750f160a6e1b480eb1dfe140c0ff925b044a092c14d831a8f17020c07581fd048a1b7c1e882750b8e1de445b8329890a068c7ae832914791de65698f8d07ad0f462e3878a84eb091436f80eb0b8e1ee4314827507a20dac0d1858728fe1de43298b4b29e91b7e12280eb0b8e179c2f486df0f5e2b8c52e8aa918be08f45538aa50dca491434b8a83233a291c692c3691d592b8e5718c5f047a34946dd8e2e9c7b23d45194e2f9f5223d44f689b5144a48f415387a29a4b0da43b8865f1ad6466c4fe898515120bd46408ae1257211e4685c8d7120231fe2b18bbd966a2c32571c9f5137a299479c82a70f4628fc47a8a271d523e6c52c8a1b14c123d66a88d831a4d1b7e07585e90bce09142e385b9155a28744f28a69140e2b4415387a314a61b7c83a8a8f11b6237c60184730a5e22cc43888eb1bca123c3008d270dde01140d88e748f470b845e4834710da) (ReplayFast.packedGroup 6 0x1cbc39585b7091a49fc98080b707d60bcc7d3448d8fe2335448a8b0b0d720bcc5be42399b462a9450689951add06ce66682bf065606cc246898d140a27345578aa90c061bb411c852f22621a5435586ad081e23dc66889ce881f248c39782d92632257c49188eb081e18024e7c4470a5e180c47b885f11622d94697849103c611b42dd8fcf0f1233543f0839f161644340224239857e12341958239199926ae81f89aa847308e44af89cf124616ec55785d70bb22aa43769013139a28144c68dfd1bf1273e5548c01155d26ae2a6893884732aa455786ed139a28144c688f718ca217c6c683091356291c1a981e905c2434c1078b95047211044e78b0f19aa1f84585804705e6366a4d5ca83044e197ca258a05131a1de451747d983621802207c799081e1cba315c3e9252112362468603199a0cac0d98ccf0c56286c3ec85d30dda16ec4d588af91d63e0c3c547d98fb212144574a1b97e62ed462e49ab91ee319462e89ab13e20d4c82449ab90d6180c2e986ed18823792457c603199e26a45108a5506a60b844578887124626ac2e885d514361bc457492a90bf238ea50dc2e106a6357439786950bfa45824d5c35305c222bc47581e90c06333c2dd89ab0de21bbc50d8dad21a60c243908b0f201a180250dc8f311fa2fdc42185610c7e08ca4d5c5bb06a60b84457892303d2180c6678d5d20261cbc6f286ad0a4e11dc5878cd50fc226ac41e88d7120236c411c856315d203dc02349ab95c2447466348af83d2180c66788f7119a319442f90d31356128411c80cf25f518ae3018ccd091a333c195862b1c3e23ac3ec85d30dda16ec50d8f83130a1e2a3ecc603199e26a45108a91143637d42e885d5115e22b46158b6709421f6496d8dfa9c3f180c47b88b11806363462e8121170237d45488fb118ae387c6274df588e634ba315c603199a1234667832b0eb6121431588eb12462f046fa85d30dda16ec7c1878b046235a44ba4df5844e180c66789a9144228f40678355036e37d42e885d51c5e1bc457487f50fbe012408d88191c8730ac2504e2f8c06333c809911b0d5a16ec2ea85d119aa1fd416c8df98bf21cba6faca3d01f235a661790ef0ac518ae242822711ee300c62e8bc10c56174c7d886ed1806180c6c68b81044e19046b48f83124a30126b4cd8d0ef253ea315ca210ef228f2246cccd06560afc2468a4f15a618ac4af9239252118ae0f48603142a267447b886b1b1a1884a5784410c55123615f832b199a4e7c2dd8603142a267456982271bea221c475895f1ad24e545458561088e16dc46b88db18562ec4459861d16ca3394246828b242d35a615f832b273e2b4c7c589dd133a121491c87990e022f0451b81b71dd2427c1d98d689beb28544ce8d6f90d6300c6b5c561188311e46204ccd857e0cac5498a97199a2a826aed1331b59333654d86ed0ba6180c50089891b56257c4358d8d18ae52bc620c4770c55272e02081188c570bb41f4833f24a90cae0d982bf0eb6020c3d787830d2a2f347ca832b157a2a5c5528a61157e1b943b68a871396292c66b89231b1a18aa4e5c7af1d520734519432b83661d6c04187af0f062f347ca86950ef60afc1bb832b1a2a297452d8a651396467451f49cb9a2a35c452c8a6512fa26f44fa8a631f2a197c7548771144e0cf40db80c5110e248c0a990130e520b7c16c85270b7640a433dc3e71095031607c88f71036300c6c6861d134635447e68959088203144e5432b83661d6c04187af0f062f3434a82bf0b220cac7ca87af0cf6263450289cd15522a9c922929915064e349a0865f1d521dc4517833d036e1de444389230e561ca416f82d90b761e1c425839f19991de640d885f243119ee1958f9506ee1de444388eb121e248c33d8d6a839b284c6b781cc8cf71ebc6ae8c411896149c296809f199e17fc2fc85bb0f0e0e7c6fa86e526821cac6f2897905be11dc03087f11182213425d867b227a190c4808c2b05b2097c0018b069beb29341a992b2989738ec39486e51499310666787af0b6e16ec3c3839f188226145448c4b0dca36ce16c872a9abb1ebc6fc919a989716ec2db8ccf13fa2a24372872b0e520b7c29385f91895310611384850cbe3aa43b8833d1b660b7c16c8c40999f00dc019803522d9310630d8ccf019e06dc7748c41161e1f8484080490c02046c6aa881701ee3572667c975199e28d43728d550e5135ae7ca87af0f0e0e7c6b58df51ca6293a6b5c7af1ad62a2c6fcc5c71ae21b8c7204df59d5228dc7528a131adf171c4bf4c3f81f230ba3bccf9511ee217c60185bb0f5e187486d84470aa21e1c1cf877913fa30fa3bccdad0ef227c461fcb0705e63eb23bcc65f0ee20cf46b7432b8f5e26244e48a9b15321b941959179110e248c395872905be0b649bf8ea9145a0cfc74f82ed0f0e0e7c77483e7109605a461f80ca86573634435881b152628044c48a991dea1b946de8b0d150245e423c84771d5228b419f920115da06dc06189a283674dec15f81b326f22ab454f89a513ca28749878779158506ce15f875b01060ddc2c8832b155a2a7c4d289e5143a2b0c56886031d5e33e45658b1303661b94487892320261cac39482df05b2149c6aa85d50b76312e6f287f100c211dc42688c1097619ec12f913d0006190c6258b069aab16ec4254cf995c62bc45038cf587fe)) (q (ReplayFast.packedGroup 6 0x26a45698dfd277527b651089a908e61ff432489ed197e4ecc2b249ed91b616e456c829d15a624962978b76907316e428847e7904e050a08bc75b010606cc01682bf11d6248c4af811703962c6ca1a8a908f8b37f4397451195b24e8c6d541cb8d6a50d47b54117844e072c11280cf06aa06dc28888c911a62d9c5fb881f10ca1ff486d8117185e046c07980490fbe2c2c30782f10c8607046cd4511844a06dc1aa80cf044e185428888db11be2cbc40f87fd13d914462dc8bf3044e185411280cf06aa06dc67285b708721f142888907184e046c04c80490fce1f849178fcf0bf2478c9cf4511836e0d5406782270c2a1ff43f3844d0236228440c8839186614423e2c29d06562b644748aca8a230d541768e971976366c1d981ee844b2c6c51e41cb8d6a072c11288de83971ad40e588d3044b207c11241cb8d6a072c212c907184e08920e5c6b5062e436c30a87fd0a220d542dc81b719ca2b440e58a1d1c9a21cc40b82ed01f2226457f912e862f11943d98e2b0b721f1450342bf83660afc18b842514d61c7c6c6886b124a28fca768347042a3caa492cc030ba632fc52c86530ac2119c7d880ef124a54324f6cce5023616dc3f3492586da012c2c38ea1221212b46118457012214e2212cd8d0ffa00b418b8c03116223340d9875b01060ddc2c88bf3124a10942398cbf1a32421c9d986488ffb11dc5e744259806436c4668bf30b763634435861505da0cfc9008e970b6e10942a980c90ffa2ed410a91b114411ff61768a5513e21ff2492c02d119a2fcc6c68c03116224942398cbf1916346484386490ba24732492c1b3005a0c5c49288cd17e6363445882ed1d2e50d40908a910ffb174c1f48502884b363474b84250aa211347ba889901fe1ff44108142924b206c61f89248fcf01243f3844c924b23345f98c0310d628f44f685d31ad50c5e01681b30eb6020c18b89178d6a18a2471c4731e090c5e3ad808303661ad415f871f005a238c50e89a510d60c5c5298353176a085407f931a862f28744d28d8d180622c440d81cb286a2a3c83a831708e634642e884252525238e2dc802c884b11dc2128640857f00b40d98925005a0afc601886b119a245c0d9432b8c9a3f2a15fc75b0106238c3ad808303661ad41958d8d005a0afc2dc8ad10c9a0dec6f78fc6976b3634107886b042a4804324923b07ca1f4a15fc75b010606cc01686b5057d0cae01681b306562496532829d0c510cae19581b3124a00b24c3c2ed067e261c2154925980621ac466891797e6245c14e8a1515a64e7c6b54917919a2fcc601886b0b72287456c93a31ad5018e601806301f228ea195c02d03661d6c04186b50656238e53284650f6638ac79c87c58bd210ee1ff87a886570afc7cd87b329a90afe40d82258b72072a0e8c2ed1975072e51d80cf06aa2f92016c1b30eb6020c52d82bf005a221c475892312a6257c0e586ef0dda2a8435a81d1153e16f42df83b706560894522835305c2470471d4225a86a0892195c9c914022624540937f1a2637f40d882378baa1802112c9c9140226245168355036e3ba420e83e71bf9072e15f81cb148a335c0e88b1b1541074635a843a83972c6c55086b50876072c5168729286a4dfa0e5c1b714b60d544e489890d6a2a7c21d845d25a24cdc39587290b7e2a641ed82d910962bc40e5817b019900b63ad808303660afc52d8c6510d622c4601832b0eb6020c3768aa10d6a10ec54f86ef0de2074452282e106a60edc01682251502344c49594910fb617ec20e4225821a29141a989c9140212149b5920121ae08da016c3b7005a245a0e8c75b010619543768aa10dca2a64578871f0f8a0db4a1a8a8126fe11cc247848b008210e4991863303a208923e2c6e3145a0d543e282ed238e2c8a3e2ca2d05da3ca431f87c48b8b0fb4a7e432b83661d6c041832b154221ac52d85c50d5f29141a9936b28c917160d9875b01060afc42f832b154249345408bb514b62f0451681b706aa1dec2e9881b0b221abc4928bed11c628044c485c497db311484f4925a6022fb444146af945a206c35788e381f2032a357c77b0ba628044c48591145a06dc49286af0766171603088e30b891abe2e98a2d036e24941aa82270c2a273c16f86ae924b14b484f89250e512ed63298aa114b62a7c1db8b1b12ba2fa457786951c950cae15f832b14b5273e3958e1308391abe50089890f9e203c3f88837180621ac42f82ed067e15ac18781ef20e2086c06a810d0f890cae35a843b153e0cac0348a4488772a7c34a869908750cae35a8a9f076e1abc2df832a88772a64578843b05bb0b7466480cc8d5f0b7c3578e7a8d6b1ebc957432b876e16f41138a01131218543f888371b1a217c2b58e9703dd0afe52d8a9b04722a840368a9b04720a7454f83b70c9a217c15f8cad0d76392a15fca9b053a2a7c11c8aa1163625745f485bd0b7e2bbc3f58d8d10be174c1db8a01131218541bb8591057e0a2c2b542bf8fe20184426891511821ad430587d5014e52bc89e847719d908e623287b31c560b7406685e90f5106ce15f832b036627d44de897d14ba296c5308a2314ca29ac82885d31bca08e42dd878a847311dc23c897d13ea300c6c68fb1166a313a0d9c2bf065606cc56293a125e608e2246c2e106a616ec42f8c031b1a158410784770f2225844b28e070fb6) (ReplayFast.packedGroup 6 0x248c20b867b0e510a3e1e38d5680c707d40d9828f00c50b9e76e8ad0851f0a3c0d981f51f2a1d6c041802d078e4a9c75382e70d2a2b4c52a902523390b9e0d9828f005a1d6c04183c7254e07d422880151f2a3a9c34a840529a607640e9926707b6352c194428f83ea06cc173806384ce0a3c13387b9162616e4a6a85bb261e245c56189a515b24e8c50e89e50f163aa403143298ba60fc2173c54d0eb6020c01683c703ea06cc17383290296534c10282a11d4d11469b78ac487e3517c3cc4329a8720e6c039806f26c64dd2173c75b01060f1c1b493a7063a07ec39694391d4e13aca0084ef0eb6020c0a7854b276e16745e088d083eb1d6c041802d03ea0b9c139832926ba1c24008814f07360fc491542e78a9a1d6c041802d03ea3a3c17343298e1609c49ae42e78a960ca4045845e83eb1d6c041802d03ea2bc42a5826319f22b8c173946d1e210b9e57880111e1e3322147c5b9215507d60d9875b010600b4228801504e6133c3dc81f503ae0a3c11182cb059a39da147c26706d224b461685b927a22b0a0fac75b010600b40d98451099e09cc0ec81f103ea0a3c173869509d62d5c3718f010b46053c9078e91073e42ac3bf8953129a23dc5cf8b1b16c62b12267c273002a0f1c93392a70736052c57a94d3289e0a3a228c75b010600b49f8832b878e1144235831b06d60caa228c451040a0a84a278ed088a30f1c1b4831d298e0caea008bf90a964edc28841b38eb6020c01681b308a2193423287b31b8a38ac19587770a961b743968075099e00440a585e90b451b763678e7886571ecc3268e3f0a960cac3839365250d136e37284da88a31d6c041802d0366114409184430a9a233c0fc86dd0ca62e7431a8695107216e448bcad1151e1db456546dd8c6218cc278937500de1b72467c54d0a96006c4938935222a238241cca9b17e22a7a228c12315e2110c111941b057f07e460b41b38eb6020c016812303660afc326877708a200640fc8b5b00e20f140a582e7072e09b42048091099e4f7a228c77708a21cb23bbc06f04022d6a396d22b00ea052ca1c44518d9e18bc2289418857f06cc3ad8083005a048c22186d9057e2a6c54c8a45153e174c34c82e103351b6656c8ad3159a2954a0f902509b7275c47f8cd683671d6c041802d0366193419586bb236a18c40fc84db263a152c288d2f10811136e22b84510a9a24c4a5c891a836700b43ad8083024606cca0d431986d60c62221c6551fa90c66915925f063a080406f8074857f1ee42dc930f274614444af8c031aa24f2c51d865306d61dda0d9c1f904e6328c36386c505cd048e35a8e73078e3a9c5f786d70db2052c1738bf9227609b420481a50122397a01dc635007618c2016c75b010606cc01681230d6a5362091c02d29b200b455781b3152629744e68a05131a1d6c041837702460fa4176833f057e2a9c3058ff512be25744b2885f10d640dc3f58c9f0fb6407491d9019043a086c3e388490fda097c26d42bf8d86403c2a589ab256d072e20a841b073e17fc3968788822f0bb419f920117760c3c3fc860d0c1e43c2016c75b010606cc08b8123005a0afc2dc86e303962b4423287b3169e38ac2f48a068397279450e89a514d21b8c37886ef05da0cfc0e5886b1806480498a882f0c723d8407f856483cb0ecc42541cb910e29a418c8a3b067e0bb44f28a1d134a16dc2dd88390396294c170821519fe2ba47e780b703ca41820e5c8eb044e072c29784429073171c2ea85fb0f5a37f4711444388e632fc30088db03620dee4598e170ff10c6607c8a13238e35a215fc02d0b721d6c04181b3022e048c371930f15b2429c35d920d236a1a2c3468a07044b153418c41238dc60a7435a822515a6517c3618122844b1ad437186150dca1bb48128a030247048c345868d285209ac1398b1882471b0c221411da28609da08bc75b010606cc11286b5005a18a43ad80830366089408b82bf124600b41bd833f05da16e423986b514a6200410a90011476192456889071212193471f84650f6621444388e2b0ee232fc1998a07023a048c2e383db1d0d0dee3ad80830366089435a8117057e00b42dc89a514a62794547865310722b443d9837b06de1dc241cc33f1246221c66b82e119fe1cbc2dd85ff2602109442542258366045c01682bf12be248c41c88cf044a14bc58d872f05c2295241cc02d057e20e44af88cf96364552464c3b71f9120e608b82bf12be06cc3ad8083044a257c58d8a551522248c66b86950887194c198c62f08ae4aea08bc117005a06cc3ad8083122e0cc2212c3e505b2106a198c117057e257c58d8a6a844b0a74569939f24721e6208bc1b30caa00b415f895f124623ac443875b0106045c24284430b16089435a8e3f1de20cf421288c911a62d9c40f94210661109635a865517e610941984225963608940db906d090a16ec2dc8ad90b6e0a745698b770a5e08da221c4730caa1d6c04188390d6a3e6c3d984431192233c5b38bf718d622cc3fe86490aca174484382311669110e2398bf30b760cfc1988907121222d44288871210e110c86d8cbf240217444f694d4866311cc3fe8649124a32fc2b285d10662527c59a492591b616e44928ad093db14bc3e248398b762c6c23984850caa27b44838909116a21444388443197e48042e88b77053a20e25bbca2113d2))) (q (q (ReplayFast.packedGroup 6 0x2cbc703893d18563e547d48a5b14c626f44be8d15249e298452e81530c86404c3fe8c6b0b7611e42b182df1bfa4c4466a80fd16153ea63ae894511de3e0c49d8bf7127a30ac7d48a99133227645538abd0b7615842b1830908f216dc23b8cd516ee03f488e8b0a9f531d744a288ef1f0624ec5fb8aff12862cbc7038f9d1146265455285611ca3158c7288b0c91471d744a18b2f127a30ac34b8d0313de347c92384411f4e4a646de801d0b76149c66a88a308f53e9e98681e30eba24f46158697248e347c4f78d0306ee24ec5fb87eb21b615842b185bb1176335407e88451172410c12f86e916913e764e48a93152e0d5c92086e5116d1cce29f85e50b8e167404187330eba250c49d8b2f17ee4f24790897a9dff4dfc54d4e5f8f0e397c3c14b498cfa3bfc784459d87fa16745a493b69f1b2a4c54d8ef515013de6176907c8e831d0415e868c9eeb012c8f34f6b80960932672cce514c13d9e62a8ac286e70dcc1254f5d867e0d2c5334f2b8cae4bda794cbef1d4d2fb65f692289e23095433e4f05999a434437287fc9e0306dc1a489a296bb028c5ae84d69d0f48ac7434eff89fe135a77bd45b00124972773cacb0c0a2b0a672cbf519c93b963728abe9dbf089c6d74edd8dca2c343958283200d33d667a8e349da329b453a8dfb14e13af641a90069d7714bc8f190a30c062e3c80986410556335423887f49d5f183495c4c6988e631a2756caa91a4e28da752c1b11bf93a6e5568a8f14d23a662398fc119550996132875c9d131d74191893c9d0f00441368f0f072939d66358af89cbf10148734e55a35624f24dbc9b71485007634b801c9ca7344c52c47438e86123a726cac915821a7c56a4e4b836e28ca6fccdf915a132de3028cb69c5f45442764e2b86a62892712c5e70bd2004a711c3dd2221387e4a788689c2f3f6c6934e138b02303a6fcca37155229e46f7d43108f9372e5898f9508bd37166ea86009b63180c57b4da388e614bc8c04d9b8ede1dc42c2836e9adf0bb46b74d938b0a465a6bfcaf7146e2b1c3b68801149d35be19a8c1f266d0a3e2c0828e9707194c5c142d788e608541a680f905ae34aa6b5ca79148229dc53e934314ad06e65378a6d14ea29dc2239358829b0534530417382e606e2657c605195d357643583d89a97104c5344cf98ac22aa208ec11d073933965528edf1465336e5578a6b1dbe28f20a6ca97199a0532668c0711dcd333e7e88a54837b19dc5c28792834f32745494109821206f40d34ccd85da2982216d0330d92131c3c4842d0b451b2e36587888663331c0a58bef0661331e2d18e5f09d2533a4ffc65f06da27fa659c47323b12f365e68a3a99474ac45634c6395b229a4529930f0a220bb410a8122988b0bb47ac4c439cd6500a620c3e905da2d5e10a8b5685a309541684c3f954a2a1ca4e8a4a985f3a6c3ca4bf18d7646d25f6c54d04da152c0454be594ea29fc53c8d3314f92f3e332876e979b28dc6998a32977f2ab4547911314752ede1b68ef088bf117c5684bb5a8020c825ced03d14d51b86038806f0dc12dde4cc89d914222c425adc99513aa28345884b578dda048a5a9cd9119312c6ea6f8a7c9633056c8884a1b98c62a5a509ccb30735272e5438d7f25ce290a4d5c3b716c124b610581d9049913b625684ab09da14e2492d10514f1246e7128a9726d644aa48bc36b177d234652b8d4f144d233e32f88bd86da2efa41cc3491459206632a836904a51e2e1ec8a5a8e873e24300467ba0b63efc3004623a866029a288c33f20b913ce3c484f3256d133e9278a6487b30cfc66d432b8c02310c6ac402d8a8a00b214fc29f04110a8e15183d8862f15ec147c65f0edd08e65e68782840f0fa409141b38d864aea091cd930f25018e7779362805b1d6c041802d00c6048c14794d88247018ca6c806303662a9c3058aaf0eb6020c0168e8f078e048c5548aa50d2e52b41f493a71fea07646a541b380c600b43ad8083036653620facdcb066506ce7478e73065639cc74784ce80c71d6c04181b303ea018c2888207152e08e46318aa0840f00b40318e8f0eb6020c18b82068a2306cc01680631d1e07d47ca8329040e26245008a97154232b454c8a9f16361a7c4af895d0b7a16fc47b8d8d17d21fac6fd877f262e2d4c1cf87ed274e22740ec80a30c450ca63d98734840f00b40318e8f03ea06cc2c88f95040e16e44d28ad9274627945658c9d214e10a45be895f12ba300c3f585b70ac219dc23b84bb13be22f2103c7430b72269456c93a3143a27945658c9d16fa1a8c350895f12ba300c2b085bb040d018e0d981f51f2a1d6c041802d00c60a3c58983290a222a6c54c8a450dca4672288c32903ea06cc3ad8083005a018c14785111cb9117e22f8aca805700ac4d3451196263e5480a85b908bf1b948ce8a52865300b4288845f06524a9a288c02d06d207d40d9875b0106018c1478b13152e2a6c54c8a9f10721b9432f8c0f1fde161c40c8901124228b4586872b036e082c16982511d3e0d244e5445f805a0da40fa81b30eb6020c031828f1f2a0ca49d3831d03f61cb4a1c8071029e02f4a0081b91d421d0c5db8f6a86531d6c041802d03ea06cc7ca8063051e2c4c1cf874329aa40543728d711ed6303c2c38a1b199e0ca21f8c2f90f8d0ca62dc85bb143a28ec1a481b7139e031416c82df110e) (ReplayFast.packedGroup 6 0x4043e98c6a83c32ec45f9860b097d054e29f802d02a6179429f80950e8e0784041832329b214fc5498a71268a29741a5871d07421d841ee90f9127a24eca228a2f18662bfc8ba804b19c248ec172892c8647179429f81e10106171c191872d0ccf1d7449d887b0c1616e4333472d931228044e48a991cfa29bc54f8adb08eb24f449d8be917ee16fc8de86a70d4a3354570856105fa0bec45343238bca14fc0f0808302a60a9c2e3934506961d8449d832317ee26645088a7714c6158c1ee80ff18f10c8e29f85c702a617940f080830f624d1423a8747090a1c7c49e893b128a23bc7c18c3d17ee158423b847921b62ec45f98aff18560a9c191873d14ad0c8e2dd860b29961f6453a41e182a614fc94f93dd0a7e054c94f85e529b214fc0a9929f0e8e02542e3859111861cb43ae83fd118e3e5449e893b128a30ac5d88bf711de2fcc2b0856321b63e0c0f090151f060c8c9da41e19f2a0a9c5658ac30b76347c23c80ff02022ba43e98b0f0d460782463ca01153239f454f8e89152d1cb62f485e70dba1ddc743872c91872b6c29f85c702a64a7c4cf85b902a64a7c29f85c70e3e267c49e8bb117e624ec5fb856121b625144778f830ac62bfc3a38485054e2b2c534860b08f211dc46180ff02022cd472848c388ee11e417982f10fa62c2c0d888c30b6e49b23eccd1f13de018458788c715d214c43ec499f931228044e48a991cfa296c54f83b706ae32ac76b893b0d4e1a945fb85bf19aa2eec2b082f305e2229e23b8b0a8e8f054c3a39345114e50ac453874702a64d142f285c715b624ec5fb8bd4914f14fc2f285c7153a2a4c6628a808e8f179429f85c70e8e020c453899f0b723a6a4cfc153012a1c3c2f387b10ea60b044cf474782a617942e3853f163a4a7c3a3942a97ab16e483a47478a7e054c94f85c70bca1d1a58eca9d114f2a4c5408e9914b5167649d8bf717a9095e54e8a99152e475454f41538a7e00b42f2853f02a6167404141538bca095c29f85c7114e2c744c68a05139a2a4c5538aa925321d744a189451c0e2cbc4778b0d1b7a082c16894d9047a1e843ce8a830eba250c5978e07127a1fac553860b272e07fc32b8edb0f121a540a942d18b7614bc2db90a308e20b4258ec257114e185417f853f054e171c58e8a990eba2764508893b17ee158c2b08cbf0b7611e463f4b1d914e185412b82ff0a7e0a9c2e38b1d153628544ee875d0c16250c49d8b2f17ee2e042b18561197e16ec63fc477089b1d7449d8bf71aa2040407f8ae91016226c0698ca709c2113258ec60b163a171c3ae893b17ee25144778f8318fd21ce23b86e50eba24ec5fb90db127a2ec45f989431c0e2b8417e82fb16161f4c404889901ee034c4398ca698ff15842b1893d17622fcc4a18b2f097d2c7629f85c71cea11e423b875d140226244a1893b165e2fdc63f48a78bca14fc2e38f950eba24f44a189451856381c59788ef1f062c744c68a93154e2aa494c8aa526e249142dd8dbd003a404c34b84410a4e1cac23d82df114d2c7629f85c70eba25144778f8312762fdc4a18b2f127a2ec47ca825705fe0a9c3d18bf30ac2158c86d8b1d158e2af42dd8b810b6e342e23b810101fe08643e986ad03c307846b04b1d8eba24f47ca8b1d0b3a2ef6a438a78963b14fc3ae893b17ee171c12b82ff0f46158c2b0893d17622fcc4a288ef1f06250c5978f95097f2e0425f49f797022ef23d1c75d12862cbc703893d18562a6454d8a970d2e4c3468186e5161a1e8c66b872b2622228416f8b1c8e671d744a288ef1f0624ec5fb8943165e24f46158f9513ee25ec62e85610ac62e049ca84bf88ee2ef2168cea50c01095e29f85e50e6612fc5648a6701060ff41bb8acf0dca182c29f8a9d0b8e179455585bb143227844d08485054e16446f2847716922ec45f487eb166e117430a8ad5255e1e7412b856311b6237c7038b2f10e22c3410582d1100711dc23c833f225e086c90088990fa621cc79e42578dca182c6f2847708f228644f089a1054e0bb459a810101fe2c343e98ae9121221c412b880296931b943058de508ee11e450c89a11a152cde5678ac10d2e1b9450c89a118561fac44b89ef1a3e000c03087f11182213412f8b48897f2cdc56384bf14c93086610893c9ca3200c3e98ae904af095c7e7480388f2480407f87d315d2200c0ef8fce966f17942ce8b37154e29c47908a5c966f167429f84750b8e1d7449e8943127625145d88b2f17ee23bc5f9856121b63e0c57f8b371cde29da59bc5c70cc32fdc728447594b6198453742d185e60bc40a98b0b0d363e920a9c72b0cf20b4c16840a5854e1d7449d81ab014a3df453c40a58eba25144778f8312862cbc703893d185624ec7ca80a514b6298c4de897d1a2a493c52b8a6114ba054c32190130ffa16ec16f931108e902963ae894511de3e0c49d8bf712862cbc49e8c3318563e5459b8a99133227645538abd14ee48142dd835707420bbc052907c966f1d744a288ef1f0624ec57f8943165e381c7ca8f9d166e532c53a4b378eba24f46198c2b12764c346818fb1139a29c459b82ef06ae3f5a7d8cbf721b6158c2dd80ff117506ae3ae894511de3e0c49d8bf715fe250c597893d18563e541538fa9153627744ce8aa9158e299455f85bb0b6e2e044f781ab19a93ea63ae894511de3e0c49d8bf71286)) (q (ReplayFast.packedGroup 6 0x2cbc7ca893b17ee2e0486d893d17622fcc61582a7094202920a1c2c70a7e157408b80830eba250c5978f9512762fdc2c88b8121b624f45d88bf31c0e0a9c3728c0502860bfc12785d501021ffc41b88c1103a29d480b86971db9093e3ae89431c0e1b946028b2f1b7a2c3449e8bb117e624ec5fb936c828715743ae89431c0e1b946028b2f1dea3e5449d8bf71702436c49e8bb117e60a9c05285d50ffe2ba4460881d14ea390c52b4117858e0a9c0a9859115e2045c5678ac90356299c0a181ab15e22b242ae82a701260b242ea824f14a2149448089d68a4b299c52889e1134230cc2dd82e10dca0bb44eb80b71b1a212c603424f95920cc412742c98356299c5788ac90c161b9450c89e113420a9c0498de51bce2d2423c8a8d18660cc452882c915d20bb405b8fce859314949004143959e1b9450c89e113422b0434b81430baa17445748e4312421ca439582df1aa9050e3058acf0dca0ddc6f28143169106ae1e38bec828716ec59b411783560ff40a988a70592499c37182c715e20ddc15380930b221d7449e89431276251c5d88b2f17ee2fcc86d88c70ffa045c50a8ac714ca17542e8860b278a32342dd87ef0c822a2c413855f0662050c2948571149d045e3ae893b17ee436c49e8bb117e6250c7038c3307fa499c57882a7180a27b42ea85d114c6487408b49ed8eba250c7038c05165e24ec5fb90db127a2ec45f982a70c162e044cfc5d515d217e48f18fce925b42b44f648c7858e1d7449d8bf7127a2ec45f9894511de2bfc4a18b2f07fa054c45382c924ce1b8c57882a70ac615847c188c726da4f12463ca6324023a5ca4141ab858e0ff4578853f054e16447ca875d127a250c49d8c2b17622cbc5fb8bf321b6231c37182c924ce06ac5c08733094328445638abd14c617542508ae88e670d2c7ca875d12862cbc49e8c2b17622fcc49d8bf721b6190c3fe8c8b0c822e0461985d5125a285455f8a650ff2277c399492d8baa0d2c3ae893b17ee436c4a18e07180a020457487f9106e1d744a18e07180a157c59787fd12762fdc86d893d17622fcc57f89d71d2e277c431880314c1218e3ae89470fb6250c703893d18564c34250886303d9231e1fe87d982a61eb2399c5bb1d39045e57f811714c506ae2ae8733090a06aa163c153058e19863878b3a858f14fc3ec81531c6e19842e88a9d058e231c29f8a6f1a6a091c52d81d916dd231e29f8a9b153a29bc4e48a0113122a6437288c386961d944a1893b165e2bfc3fe873c903b1b943ae893d12861fac5978dbd0ffa33b4570825d29450b1e29f8a9d0fb229bc0a98e370cc2174450082a7139217543fc87e3131215740498a970eba21ec4a1893b0e2622cc57f950507ba0d2c5e48d270e7a374c022841f103a120c540804b116e1eb41638692916f33ec9a347d9854e14fc54e815315e20ff473e87d910f614fc5788a9907fa1f6454d86e501261d7457d894315022cbc321833126d5229e1fe87ac8663195c198487b95322a6c3728a9d1392280454b875d0f461a5c4a1893b23d2381c5978aff116d1986330853f153a157415383228cc314fc54e815315e22a6473a83fd0fb22a6c5008989153a1d744a1893b165e19823ecc70f0f621eaa3a3c9470fb616dc2f3d1c50bcd17962e885d506961d8449e893b128e2ec443a8bf70fb62fcc86d91c5293e1fbc57487f5104e05042f282f51e9e17a61d1841504f60e022f3d49f1bfa2c3c1d184148bcb1d844a387db1286381c53c8a750b6e413458788630d5a35821a2c3a3161d054e29f802d0bd2179c0a980111c4a003c29f93fb02a634442f385e90bca4cac0088e25001e22a4440802f0b8e1d1c00d93451e720d143b0893b17ee158c2b0847908ee4d1479c83450ec224ec57f82ed24aa040407f893d17ee0f947b08ae08e8f38942f485e7001e004429f80cd0eba250c59788a91102179499585c712762fdc2b180ff0ac211e423b810115da2c344938aff005e16ec39e91110e8e1f5c36192af0f124adc3ce907a8e8f03fc23c847702022bb43ae8943165e180c2db8d0b097f1bc44ac444d8eba24ec5fb856108ee250c5978b810ac6342c2264275927a24ec5708bf70c1e158413a856282a714fc2e385e502a62bc404184bf0b2219ac3a387be8b3b16743ae47bf95262a7c53783a707ba0d2c56d82f527c624f449d894717d221d457f8bf70fb6425c1c183851e6207248338b6c8e8f1d7449e893b128a16745d88aff11de00dca6c847908ee2fcc7c1873d272112fe0a98b71097e1d1c29f85c70bca0a9c0a98af101061d7449d8bf7128a23bc7c1872d128e1f6c57f893d18561c4c3ec898d0b760d2c1ee8bc91e62086c31e8f7b14ba068c55290830d2a1efa3ecc53f0b8e1794153815315e2020c3ae893b17ee25144778f830e5a2bfc49e8bb117e600dc73747478a7e171c2f282a702a62bc4041875d12762fdc4a288ef1f061cb44a387db15fe250c597893d186630ac67c8561131a27341a583dd05ea2f2479883350b76086c3a38a5d03462a94301864125461efe5b18c091d8a1384a45474785ea0f741a583a10ad60c3c81590190156410c3df86ef0c811cb64c08a710ac2158c1a580ff02021f4c30782f715c912fe0a98af10bca14fc04182a70b8e0c8e5498a6f05cb28044c483dd06960bd43b2893b15fe3cc419a821b01fe) (ReplayFast.packedGroup 6 0x2514477893b15fe250c703834b139a28144c6817b07ce33fc995907f05a603d40c68a2f05a22a0c32b8f6b03e6500a198c2df0d3a1caa0d5c3310b3a12941a5853f17ae1d944a18b2f12762fdc4a28c270356381c3058b810bcd1e8e84f841b05be40a2399c765127a251c3ed91c512762fdc0a18aff1286381c199833905f2277c07c80d3194e16dc91792a31bfa17e4398463997f2052c79441ab878e2c349b581ff0355167619884a50a7e0bfc38f87a30b3a13d43ae893d17622fcc49d8bf712862cbc70385e68b3b1d7449e8bb117e624ec5fb8943165e381c2c8871f1f2a1dec05281530e321eac3728dbd161a2e043eb8c0526da0d2c6a08e97043a18e4840883310c50f3e3d685170e66168a198c34b02a61d844a18b2f12762bfc2ce833117ee1cb449e8bb117e6185470380a5079e13d42f3c6e5180a36f4586821d0bcd21ce8e28c0517e6050c3a3869b1bfa072a40ec7fd15da2c32401cc0517e6050c1f28ae90e8e1a6c7d14747980a2fcc395872909be37f2399cc4302962fba1e7cbf30e3e1c643d58011001e004c79c88a905da2bec372860b1b7a1ff45868b81043a200a198d2af06961c7c29f8a5b0dca36f43fe89d705da3e3423c83cf148a0f6c32b833118862fbc3c0814b072d167629f834b0ec2250c59787470a7e0d2c3b0893b17ee1cb42c88bd715fe250c5978e07127a2ec4615877b014a054c2ce84f5103a1b946028733199a298457d8dbd0ffa2c341f28803966a200a399c34b0ec2250c703893d18561c7c34b90dd0e560b643998fa8903b1d844a387db12762bfc4a18b2f293e3c1431cc761128e1f6ca4f893d238a30ac1bb930d1a3e18e4762807d0baa3e9c814459d8e3e1c642ce87ab87fe1eb22cec7d71e72050c4f786e50b7616723a3c71f152e21ec37291fa8e5b00dc0198565139919863fa8b0b01fe3f32127c2f507ba3b2c649824e8c731d844a387db261a3b1449e8c2b0d2e491c68f949f12762fdc4a18e07238a167458786eb19262ba22cec697003a25a439544bd87ba29da252c037006635cc4e641ab88d60c6c06083671e0228b2052c53f005a06ac05294d0858f26245008a9f14de2a641d38adb05ea0d2c49e893b27c63b5c43a8aff0d4a1a9c8458384835714fc05281ab0a8a53620d5c545035612f4163853f0e2602945498a71154a1d7417a83dd069624f449d894718562bfc3ed83330b3a4eda1eac3d519f622dc7dc84a48b3b0f74301834b140a263404780930ada4dcc8e8869502b230246b084491d8a3dec75e87ec897b15140d580a514e22a9c0f0c4bd0eb906ae052853f07fa06ac0f0870f1d1653620f0c1ab07fa054c99341ab8a8a054c0d5834b03c202943308761128a23bc49d8aff12862cbc703893d18662bc415380930b22263450289cd154e2974554860b25320bb43209397203a11d45528331150614bc16890ad08e2478c88b8cdf125911d63b0893d1856437400e85f91145078629f9005014b14fc05293dd0a7e02942c881e108ea16e42ae82a7143a26944f28a7d05ea0d2c1ee8761127a24ec4a3887515fe2fdc3ed88f9066a050c8e2821b01fe1f4c2ce85d10bd31fd43f785b7104e335484485e88bcb1744306860f0f8603fc6b98639133d11d62ae89891402272454f8a6f07ba2b6c1d3834b23fe1efc30584748a530d2c8ff41e182a60ff429481e0851b1d7449e8bb117e605ac66a828d051235820f0c0a50a7e2bc42f2815307fa0a9c3de87ab0dc6078480a45e7933e4db20f0c75d12862cbc49d8bf70c162e0432094d50eba24ec5fb90db127a2ec45f98943165e381c602899f03c2158a2f2c0a502a60ff4578853f0b222a7c08b85298e1e1eb2292cadb12762fdc4a18b2f127a0d2c500898915c20bdc17c81430fa6476c27bc32f0c8d050e2ea91ce822f2a64500898915361d7434c86e5127a250c5f487eb1c0e2cbca168f0d0e561ca43fe85bd0b7e0a1427b8d64814b054c330855d0a7e045c04180a5058e050c53c875d158e12f6305948712790b1e04780930e261b0ca4941438a7e157416381170106029430a82a70eba24f449d8c3315fe050c25e852503b248140ff91028a4b054c9db94750f5a0b2c9ed44bd8eba24ec5fb90db127a2ec45f98943165e381c30586e515f63c846de8b81180a267c2b185bb10e5050e29f855d058e020c3ae893b17ee436c49e8bb117e6250c5978e07054e27e453b860b0dca2e043fe899f13ee158a052c2c70aba14fc08b8083054e16443ae893d12762ec457f8bf717e6436c0528a1514f20d2c17a88f909424db42b040a58a7e157408b80830eba251c3ed89431c0e029404f809d180a27e4398834b07ba4a8a052c591054e14fc2ae82c7022e020c052866b0eba24ec5fb90db127a2ec45f98aff128a050c2ea85d10ffe1fe4460844d094317441ee873d000a1792226cbb117e629d430185b70696404464f82c985ee277c3e984410979050e153853f0aba0b1c041875d12762fdc86d893d17622fcc57f8142849f2fcc2f38ae882871584737872c814b14fc2ae811701061d7449e8f95177a3e5429f855d058e045c041875d12762fdc86d8943165e22cc15385911702050c5088a77157a16dc6fa80a5049e1754574893d17622fcc1a583dd0e8d093e17f8a1112762fdc86d893d17622fcc15385bb089902962ae875d1286)))) (q (q (q (ReplayFast.packedGroup 6 0x10049ef84b102f6152c1ed8b710a7e262450089c914de0d2c17a8e3709061d9449e893b15fe23e419a8dd3043a086c07f83230fa617444618b350c7620ac21c859f0355093e0fa83dd293d07d61a5875d12762fdc5b9893d17622fcc57f894503c23cc4461821d0c7e12842b041479a8e051a0f0c3dd07ca2ba43fc8891089906ae54b83d5087a2a02066d111019a003c008801b110200bc454834b0eba24f449d894717622bfc5fb87db16e6050c0f0410980c602940848ae319e904260318ae303560ffc29f8109014a40220d5c10902a6018c08bc7ad243e1ea2084c063014a054c571810926560ffc216410982a6018c0848117255e1e7c216411780c6042438886e3022e02943ae893d128624ec5978bf703ea0ffc0d541f5814a33240d5c7fd17622fcc007801300221f5c5b981431152180c84e89588213054c03181090f5a46fc807410982a61eac031875d12761eb40848153237e0294606860317760bb479c91270f11045e052853f022e1c4416e411782a6029429f87ab019a04262648932812b1fb466a87c70cc203fc887407f82820e22031c53f00c62a7403f942a80c714fc03f859100c6199c53783dd058d018e29f807f29b214fc03f81171cba02540d580630a7e39742dc8acb0212182c1a5876112762fdc0a18b73143a1cb449e8bb117e6251c3ed8943165e1fac1bb81530b2232145748847112207d41ed824f194e3f3c26b940324fe06fc33f8b5f04fe1052127c34b0ec2251c3ed91c512762fdc5b9814312862cbc6428ae91016182c3b0893d17622fcc49d8bf715ca327c17b82ed0fa64d820fac70d0f5904260528153140e053c66340638b720d2c3b0893b17ee1cb449e8bb117e6251c3ed8943165e30ac7ca83770a7e39740a98a1d15962b0c5b981431a3e321457487f509460a3453480630e1a1eb41ed91c5082a40a414186a31ac1018e7ca80a502a6281ca36814f07fe00541cb839d078a018c0ea81090f5a1ea4371873b1a8252dc7b58a52835714fc73e853f15322b6c4a18b2f190a149208bc53f00fe536429f807f0e3e16440d58117153d06ae25282d1202903160b28e2080ff14fc03f8083018a4a7c56740c58a7e01fc04180a502a61c7c0d580c5067a0cfc1a38a6714a20f1c18d81f1280503160a980a500fe14fc041871f035613d45558ac9143227844d080c510d2235c48089210286275c52881f514ce0f1c3728dbd190a3a5c3fe824f0fa6056405482f9270e495477794a683eb2b2429f8a9d0286054c052871f035613d450c89e113420bb40fa88d310ca4074127c6e5066232144258ae90e521a6c58741f589ea16ec17681430dca200c12740c589ea14fc0418aab18562ec40fa82c911b6237c6018b2f0fb623ac1bb853f153a27844d0877b018a32142ea81b107ce16ec3d142c982860316372853f153a28644f089a1018a21b47038b2f06623214821427583fe0d9c18d40c594ce0ddc29f8a9d143227844d0877b018a2b0431c83db0b761b9412782f9103a24246c687db12460cc43a390430d360b6443f8414849f1b9492a83330ffa08748218d8d12460cc2062c3c70dca182c50c89e113421a5c8ce861f14a2076418d8367147216ec0db80c512461d1a0fac4f50dca2aac29f8a9d143227844d081f511b6237c7038b2f10e20cc46429201208507d6555853f153a2ec42dd84f50dca020c1bb8a1913c226840a98591028607d41278a5104ea0f3c1ed82c910da381c59783310e8e3214425869b0f890b261768bb10dca49543fe89091b1a1f6c4918872849f08544eb8b31049d09d65288b2d0cae2a32127c5bb0dca2c3491d8d8d1246200a0fac2ed18561c7c50c89a11582225c1848d1f01fe03243e787e7016906ae38c87ab1c6901fe03f81ab158e0d2c9a28a6305da22ac7ca8ae4835701fc0d58aa9268a0d2c3058a5d0ec224ec94f94cb14e106ae03f81ab0696182c3b0893d177a4d1438e8ae483570d2c03f81ab0ec2250c5978c85253e1d8449d8bf7028624f45d88bf312862cbc3058a15178e0be417b87d309ee15920d5c53f1cfa2a6c1a5934514b61d8449d929f299629ba03fc53f00fe2a644cc89d914222a9c1a58761127a24ec4a38bb115fe2fdc3ed814316e606ac53b81e1918616dc12741ab8a7e2a643b0893b15fe250c59781e11d2e1ff40d5821d07ca07d20d5c93b17ee050c4a18e07127a28444ec899915d21fe43e189df0356327a0f0c53f15321d8449d8bf7028624f44a28a1113b2266438f85910de22ba43fc880b1122078468a82750c720f6c399863f0c7615941978ae084eb28444ec89991f2a2af45708c9f0b6e0b220f0c7611286381c1768ae50357179413a407f8a7e06ac03f81e114e101fe03f84a505a31d744a18e070dca3014305893b17ee2cbc5c087fd161a24f45d88bf3043a2cd44cf856280ff262450089c914de1b94461807f0ba20b920d5c71f0a7e02940a981ab131a28144e68a9325320d2c3ae860b127a250c4a28bb31856381c5978c27148e36f4586820b043a0cc42ce84f505a229741e3847503fe11ac18d80c106ce28bc0db918c88eb36f438f8aa526e21a5c98690dd08823b7423d8895106d0b4638f92990a7e2a4c3ae89431c0e0cc43058bb3148e0d2c4e68a05131a02942c8847520860b44552459d8e321eac99542d18a7e2a4c3ae89470fb6) (ReplayFast.packedGroup 6 0x1ed49288b18895b03ac7a686590022004c007803f007201942ab85f5265622fc91e85871d5227fc3a484ac8beb03ac7a686590022004c007803f1a4215ec01685731c7e17d245fc0110026003c2ab893712721d4699a8063251d155e0088013001e00fc01c80eb1e9a19642c093030a7a12b499a932b0a3e0fa42e988c325ca48f2075c0130022003c49385570fae25a491e80eb1a122382075c927001e0044009853d2656155c3eb84730c9a1d4499a80eb1a56241c42890ff0bc314fc45f40eb842a0d1c23980130022003c4548881005e1d5c307860b0c1a46c4146886d10de1aec4208b2f10a218c432485650bc2076482380ea92d3249c29e89692655155e493853d2656155c4b4923c933f257c23f49698ea224e499a438185da0e0249cc5d324e5155e30a8751266a249c2c2853d265624e43da8a07193a25a432d855692d3003c0088013124e14f43a8933500724df47b692091e7124e630189270b0a14f499584730ea24cd41f48d93185a4df479c82151a562cc491d4751924e004c008800f0f6614f49958473126624d43c39235073e3ce419f82ed127223943018751247a364c9be8d2b03d22da23a8c48519c603e446d88df165e21c43a88db7066924e63d98c3c9267018c945493195c20bb479c49278026004400788f991f200b445f48f98026004400788e38b4a24da27bc215068203e46f68d83263513ce1f4833f05da13da1b2c86b110e106a101c5e5011a0224045845906ca01c403986d7094618d432b865326fa080c71a8ea7175a23721b2c08d0112022c22c853d2656006c01f88a90072220429c921b095216042c186571c6a48f4013937d06ca282c2668765128624ec5978bf7131e08bc5ba847701e603dc2b88b0d051a1b0c31a84f328dd079667f842503ca1072463c8c711a700b429448c78a7a1f9a461c58516951f9e3f38aac916f03fc59a86490c8e1bc480148a7a4920bd453e48a383fe18b402684ae912f29c43aa886b12be313244aca3d11ea29fa43dc4b70df219da439ca0900c62882431c5e711c520ae2ee8df6903b47cc5194345874a0d123f3c7e71475200e7928ad88fcf2b649d192728fb328b45508a6f1ffa2a520fec0630f6607f429447c591ce2e7c23f47bf87360e540ce920e8f570f6c1ca879e8f472a4c5508e9f152a25c45bf87928f3f0fa48a347559e6250fc19c474b9e2a2b623a3cab115721a7c559473b9dd62a8a399cfdd1e611cb632d8bae8cc30bb433046c199320fa4333cd5d12bd19861d0902d19e518e653c8c5714e9184e32d87b51fc517de35592ee8be316940168aba8bd3300c6f645e7915a2fdc4cb45e58d9a38022d1c3b306aa21742b5459f88da11c4575459d895612bc2868cb50a7111ee210847a8a6f2d8c3959311050608a4a454529a11a3f12292c5a5153d13e63098ae089ef0edc4d844c3a2e6038c00484550ab512966e38af2894701d45f78e78894317c403185f6804f018c013449785362aba226c44d216207e423ac5410a8624c2226c12f0a7a110c478412f9a120144072836b0b0a49c40974401885a18bc04982c308021d2a216c62f1dc61d54200c4971fa50fbe1a38215168e35021eac02d1e810f3e2d28aa0873b0c7492f80e5054201d21c0c35507d227cc191c86b02cd094e025865704a505fe0c0817f06690b9655091f7158904260848a9a85bb0d2451c42d18d82279c3a642c98026495a163c75f05ea2c020e8ca2903a2295a146c013001e0044493424f8dca44fa0fac64f0a6d018e29f802d00c504262618a9e80c7151403140cd87ba0332031c53f0212018c0414153a1964192052c2f51d2e1ff43308b0b043a0fbc07f833a80c714fc052810900c619ac2c8815283c31bc48fd415382a653620d5c2f51e95054e0a9939106961d8449e893b128e2ec443a8aff17ee1f6c5f9872d16e6050c17a83dd11f2527c8e28335043a17a20a9ca9f0f7e29bc1ee83a70a5102960a98063021202940d1c711278e1eb2066ca5b216e28b2052c0cd021229c40318153014a0d2c3b0893d186638dc0d1824714ba076485240a58212033453882f5014a4cac0bd853f1526018c0a98b7115522734502898d154a1d744a1893b1c0e22cc5978aff1c6e07841ed854b1772120c1a588f903562a0c1ea93de83c30334552815300c60424052932b0a7e2dc4554875d1286381c49d8aff0c0638dc59788b3127a21d453882f502f62a4c4e68a05131a0d2c1ee88f91a92082c2a5848303562a0c7bd83d514ba1eb42a6893903e2075c2d182550d0a04c43f48380835734bc223863f29123aea066c06302a62dc4084853f014a38dc0d586c30346091c716862f0e3a0d2c0ec844f0ec2033449e8c33201e0e7c2a6830d011207cc91b41ab80c62dc40d5810903ea1294371866b0b221d7449e8bb117e6078449d8bf70286251c3ed834b049d07863ae893b17ee050c57f8943165e251449e89f914ea2dcc3fe895903c22bb417c90d083eb14fc3ae8943165e1b8c4c48a01139229bc54b86030c8211e446141ab8212018c05281530fb2152c0d58e37090613e42c8853f0212018c0a98b71014a10043ae893d17622fcc4a387db12762fdc4a188b31082129471b93df02f60f6c335834b238a527c0fa8a7914ea2dcc6fa85b71bfa29b41ea88b71482010483941ab82a6018c3ec80a50212)) (q (ReplayFast.packedGroup 6 0x3641e382ff067a0da401487690ed600e419094d3018250040ac840507360e5c13983db007e151c218916511e23ccc1eb895f12c223dc40d88b11806381c67e94210242542ca48912b0b6e1bb429b4039878e0a849b1820524ce0e6c3df803900320674038840508121a4c04984cc807b33c41e3806f063a1dac01e406f9d4e1b0c1e39511005e1a5467887b50f5e0364a00839b072e09541ed806f15a62b3452a90252562244c7f0406fa8be1e4c4ae89610fd6381c9589095194500f606c83c72a22013475386c3005e00b467887b50f5e0c74235876903f218b401f8547086a3ccc255939328be090c9cc895f18063634a6e8cbf272d00be7538cf1078e00bc5f786d701ca0e74235876b0c5a156a017c06f1d4e33c43da83c703f6080c107802f00ea1b6c072827322f500be67880d909e213bc29f802f009a00f43b484ae841f33c475386950f6a1ebc06c820f0a7a14fc0178f33272611447ca945f295a35fc4e5420f95ea1b240729304840733c43da894101b20f1c3b587670b020c6c1ce804f03a64d8c3648277058a09420fdccf11d4e1ed43d783c724ce0e6c0ce81fb063a14fc91f41fb8736067401487690ed6102404993330a8214f429f926b247e47f42ad406f9d4e01bc14b853f007103661e38787078e0dac18e80df22e200b406c80390636074c14987af03f6023c13b8af5007e01d404887b5098a36820fdc155142610241cb403f811a022c04480ea80730f1c01c403d878e0c6c18e89c726c6039401cd2e324cd00be1e38369254e51cc18e839d01ba0394364913b02aa023c0ce827724cd004e28c84ec80233aac54b400f81d638d401c937d06c200f499a8765128e1f6c49d8aff173e250c59780110026003c01f88a9110200bc690821507d2083419c91b10eae0be464c80650f26191c2e3855f031a1c0c9958ae90fde15cc3e1881508da040c7a68575126e431416d8fce80cb318438085050c9100f60758e3500ca1d8c49e80130022003c03185f500260044007803d11ca180c49880eb1c6a00e49be92cd1286381c0fd8695224e0a347f09345059107ee01c937d01d638d4966893b15fe00e49be800f002600445e48ea711b900f60318a0b00260044007803d11c505ce3618fe6807b00f44998a06823b24ec57f8215069e250c59786430eae0cdc199818b0c1a19241078bf710822f8407c80ff0fa62c2c86a9084807b004c007801100724df40758e3506c21d9449d8bf704063d340318a0b132e044a01cc06501d638d43b085b312762bfc01c80eb1c6a00f491d821b043a41fc5fb86df266a004c008800f00c6282c4548881240203fc3e9898e80730044009800f00721f5c79c81ff023a24dc3a892eb12690196075834b1c6900e636f933500c6282c01c85a9140d00e60758e350022004c007803d0dbe4cd40318a0b115222043ae893b15fe2fdc01c85b30b92263c9b6923a807303ac71a8011001e004c3ae89470fb6047449b80391a423ce4032839f03f648f41b380e302e604920fdc0eb1c6a00f495540658fba3ce40fd82eb01d638d4008800f0026006c36f93350eba251c3ed893b15fe24f4615811d126e185401e8063044e22a401c888100ca1e2434a9127051a3b3420286db261a4ad426a81d911ba33dc124923d067a06dc7628f31082e4c441d2948a83f703ac71a8011001e004c36f93350eba24ec5fb811d126e018c50581fb19ee48f48f981128fbb1b7c99a87b1246a3ce417680eb1c6a0d5c976828d0c0a2b923a8c6df12664cd201ec03d0b6703ac71a80110026003c08e8113126d047636f8750807b0f6c36f933500c6004c008800f0b6624d43ee8e231e72004c008800f023a00f475347dd87ca0f9c36f93350026004400782ed01d638d41ab8063141622a4440802f0ec224f449d8ae115fe2fdc306860f16ea2ba43e180ff199516ce1f283e70b650476008800f1e7204740aa806f078a3a8a2d9c0eb1c6a1b7c99a834b0eba24ec5fb806314160044009800f115222040178b750fea1f741dc83bb0b6633523eec00f0022004c0758e350dbe4cd40318a0b0eba24f45f48c330fba3ce445488811dae16d42d9869519aa4b2435982c919221f5a3eec8a911020bb41db8aef0b6a16cc186828b19a91d261ab81668dbf03ac71a875d0026004400787dd0ba617348f6932a824708543c981230bc3257c3ab92808aaf391432444ad92e2177463840eb8aae3d3407580110026003c01f8039095a13b42f0806314160044009800f0aae3d342c088e2895b004c008800f0aae3d3432988e50cbe4df42f08063095a1284075928b126a1ebc72087a90e320f6c008800f002603ac00d87830f0e317c34a839f135e3ce22fac9e3140d1786008800f002603ac00d93350dda12b499593350ba61e444af8d8d095a4cac3fe85d30aae00440078013115222043c8842912be300c2b186df1e9a12b499580eb0022004c007803f0072180c3eb865309da161c6a8923c8aaf12b49958011001e004c075801b0aae1fec99a45578022003c00980eb003614bc25684a12656018c505899711b6381c4f189350f5e39043c186e31fd112b60088013001e14f447c40eb81d614f42fa40eb8022004c00789270bc2004c008800f124e03ac7a68659007200fc2c084ab08b24c0c99a932b095a11fc4af8c0323e616a491e89351eda) (ReplayFast.packedGroup 6 0x494435e8695053a069c1b7857f037229ac5628acd14fe32dc52a41b98e3a0a743da807313ee27fc3718f95105a2b840dc8b2f10d20f749cb8c3f21c235c46e941a783a21ed43b8833d0ede05346878787073e48d492886bd0d2a0a743c68737034e15fc39f8d2913be1e6c52d8a99196e29ba3cdc4471a7223f443287db11a23ba44df8a288e7f1cfc54041a78f6a48d40a68d0f0d7a0a740e8878d24a21a54a2b871d0f36069c5dd8a5914da3dbc521479b940618140c48a76834f2b844ae8d45034d1cde3c687b524a21e7a309c3e314e507460a687b5246a366a0a6cd0f0f6a1e1c92887370f3e1af43b8833d1c521dbc91a871d073e0a74309857b0b02168c3cd888310b607440a68d4f280a174c517479b8e3a2bfc5dd89cf19c9184e68787b50f0e494439b86bd0ee20cf47149235044e0e7c34a829d0c263e543cd414d940605343028a3519762a623cdc71d0eb221940a6871d005a1d6440f886528421f646a28a59145627f490c46139a1e1ed492887370f3e1af43b8833d1c5248d438e829d0a7e184c7998f95142620bc3ac895f10e2336c3cd90988e6f1ed43b8833d1c5248d49288d0f0f0e0e7c35e8695053a018c36a807313ee281c4ff93030dc61cdc0278f9514260f745054a1394ae29c453a8a7314da17246594a0b8e3a20bc3ac88e110ee243c40f886510e2348c1058035070a0e0ca1090990e7609340e4867704b2076425c84b3026e391c4fa4a078daa018c38e829d1f2a1d64432887103a254141ee871d0eb221c42d28a5f0e760f620e8c1d114dd280e82b8a6093ff1e9c0d287a493ef003c250870f169d27b62c3836e93cf29fc1778a6a93c706943d349df947e29045128c771489273e30290988f370fcc3cd442d94de2a4c73e8d7c853310b414c863093970b8472946dd8c9e1b724e3cb9f11d124661ef83e107464ca2276c0631231091652e8f470ba6018c5354107848a34da048c7af2075004e00984ed0ae6024408349b1803249e24d7c95f2521267e0d284a0880319543e0429988020a64174496990d6267a49bc2e107dd24d63d789278f521e9c9a8851b8a361282195ca2d005a2a5477f81b706562a843d78a2d036e2a6c52d8343131228044e489270c0216ac2d385cf0b961e0c3c38dfd0d2a0e7c4e74927953623b47038d6d0e510cae2e6832a8a57360c8f944a58d763eca23ac4a52001080e53f853d08ea2abc1018d0903e628f4123863115b21a541d68e171745080e53f853f05de0bfc52a892715b20eb44998695040618cc0ec8ba312a6217c186833d06b21dd42c28a3c840745dc0ac86bb15a61a541d68a5505de28844f489a908b215545488775067a2bbc4a9895512ae0b8442f8e070fb61cc405b841d199e14ac0c083df161e080a499c62f0c6251bc4c989319f6a145c34649278d86091c317946f13263ed428b8c6691f319ac56288f90a7e11d4498892714062b62493c53f08ea24c419e8926926309cc31785131f6a4982493c3b70d2a1aec8bb8ad315de255c3ed8ccf07b63a440b8938291f30cf45628d09147a14f423a8aaf04e607cc07c82470c62075c56c869504160edc70f931a91e31dd43b986590f71239608c811b0156035a385c7090e16003a32ec6ef26ce1ca2206ceeb081910fe3e1843f161d09de32e827691c70bb46d68c9b1641238617a8d80817f02fc4ae45138d1a145c3484087810e024c1388395059e13ae2a3854502df1a3434984eb0999021e043831b063a4d8c0b7839a810f021c13988ca810f0e541cd8409033a021c00785eb0e22287c3b585730a261a4a0b7c16f235123766228c98919715242a38088917f15842b285c91dd522a62c2836b01c604aa2f8c9232001168e32f812d154216043ba85f114d604b4550865f0b021dbc3da8ad30a7a0db451e853f036e2abc07c833f05da27a44d48abb1e6647cc46b88df180616ac61988710fb623ac88792010b4642422f8c12d1c262a82096c54f0be1005e2c3804b0cbe04b475080171846024424184ec8a6f0c24356853691033a04027440987360e540ce84088fbb214411747d790d2235ca2c92548ecf0ffc1fe800e8ea31c4c10746df94b232fc52e46d794aa2f2453f45f584e60e6a112d20d0d762fc4345868d044a003a2d9c70307ea1e4a2c7c60d15c115362a185410112152e22c8f2a840318c4317820108b601d2282cac50b9a2ac2278d247132913be2a6854b011102363738ace81172ac4559930d15690226044808d0116003a256c55b0a7a163a228c5af15410dce54e85af156d0b6e51f8f35042a2d62164cae9279e2c3a162c06315450a861768f5719310a4e55a828d8b522b4213bcf6b06e5094e17a8a7084a30d9c129420f8bda17ac0074205806600d498d420395d21bbc66b41fb8cae316a0ddc8cb1491055e6c58a9a81d32a9471e8a7480e74f1c3d3851b0f5101be0ab81bb02f100be039802f017601ba039c02f002a0f1c074900f00e503a601781491e5101ce1e3839b28720a5c753406f805e00541e3917b007f01cc77b403d97f6239a01cc53f005900be67887b50f5e03641e38ea70d2a00bc01e803906360c740749401080a0e6c1cb8273007e0f6c01681d90a8e01bc5518aaf154a3fc423f406f9e663d0449c8a33146228dc895860324ea1bb419784ac807333c401e802f005a3a9c34a87b50f5e))) (q (q (ReplayFast.packedGroup 6 0x1440cac8a906d616146e181951a9927b62a080888ad315a44af429b842a08d206cc29b1d5203643bd89cf0f71277e06084f28537036414d89cf80c625a62d48ab48537293c10a834701b228544ee899d15a648e414d832314ca0dac4d98a9b005a16bc55a4323864648ea14dd23901b21dec5698a4f042a0d1c50a899d157e4b9c3818039156a25a414d853d0b5e459a4b4c6030be649d44af82f705f221ac6c68339292e314a478c34705da23c2482cd911941036656889051552233c527896914ca36a448b80d90f5e29e456982f5068e26fc2e385cd1c6e2ad24b4c2ed15a225a43d78ad300722ad42e689051552233c5278353137f2b4c91c83d71b222c824b4cad1120a2aa446782ff20764bf42a4823915a125061a980b71912262a482cad112822994482883892831574a2480d912822afc53c87af0c062b4c9cf94049283161c61649058aba241417f89411d524bf411c854892830bb42ae8905157e180c3d78ad3247249d4486c53f156924162c38bb70122293c91c8ad3273e0854a6b879491e307a444048d185da452a450c5850ee522060b383b7121920e654d802d2165018645085ab00c11f662c088f08f8b1ee46c947b587d229aa39fca3515322e4453147379f56295238ac071080a516a36bc36915b914ae5538a350a56426236ac3ff001d1abe3008dd51aa107363d781cc8c8740ec5184549829a29945278ac70a220bb449782150e8a182c434890115a62c8432187af1b69151e51f91cb14c514ee435882f0c16440c53b451d94be13ae52484d1867e3102251c2cb0445081e3768206824728fc53590510a220fa4091449b8f8a180224acbcd1479100e2018e2b144d100e1aa835f147d0d6666b8faf18950cae2f58e5885af4a5c51d423b8f5e14a20eac8cb0ada13aa0d3c7110e26003a076c5a5153503362a380ed0caa069c3c682d7062e3a0411d80cd08060b2c99681d5182a1022066c0ed1d0208ec18b8655119607540668d070c610b5e32a853d2696232a0d3c0ed0a7a00b432a826d1e821ebc3b8823b120903b607680cd0a920222066c1a7019a1c7429e814d005a19540f98247120a1414136945f297632520d3c655117a20641b48880819b195445e853d107205340168a5b019a069c0ec878d048e09b40ab832b153109b618b87af0b4503b629e814d005a19542a4808903e6075c07682470c6624143188255128209b418b857b0946115c34a8781049a1ebc1ea84d1092a126c38a945f05ae003c28e85c7048625743f58359256214162d28ab286b34ac454c42d7828a3b541cb81a10ae50a7641c80cd94b629bc1d080cd1872391a0fec5a514dd06ee25b92ac837311cc8b58cbe829b053432c865b00a20a740fe81b90a7614f47b687370372053432d829d0cb201440fe853d1eda1b5c01c8f7f0372053432d829d0cb201440fe853d1eda1b5c2e3853b00721ed439f81bb1bf61b8c72087d90bba25a20ddc1b9029a196c14e865900a207f429e8f6d0a7600e44808c33037606e40a6865b053a196402881fd0a7a3db428241b983fa06e401c814d0cb2196c14e87b5152e2a0454a8a450c060b5c54986d51b522a8452d84890d5d0b5e2398d2b11a2241a0fece8f0a761c740fe81b9029a196432d860305ae2a045228a2d14b62d449b58359137d0b5e0a686590a7a07f4301871d0cb60b5c5218a472316289216bc14d0cb214f40fe86030e3a085416b8a8314b228ac07c834116660cda16bc53d03fa180c38e89cf144e0b5c52e49cf83fa180c38e81e90682273c7a98a28939f08544dfc04316851e6e421875883fb06e40a686590cb60a745308a4b150e2a5c519853d09ee2a920dcc53b137e06e40fe86d5029a196c14e86d70e3a171c5a78c3b0dc63e545ed879a83fb06e42a781fc937f053432c865b053a2a1c52186030a76302c53647cd87ba2382282c5c90dad06e60a68659007233a401c87b50a0a00bc2d28abb0c2606e46d48c97154506e601c802f029a196c2a78659053a1ed40dc4505853a053432d803912d21b5c28287cd0b9a29aa3e6c14d0cb6111c14e87cd0b9a29523e6c2ed0a22085424491b10f9925a65588a491576297c1768215068e12248d848e38b9a2a5239fcaa51506291c5388bc9091248d452e46d78072053432d829d0e7e1b5436b8a6114962ac4562821507d225a491d46d791c626fc0a6865b067e1cfc36a89cf0a761b5a4e7c2ed0daa0fa4590814d0cb6056c29d8a40937f053432d8a3f179214ec52b48e38e7e1b5401c886b12be238c535847f14bd238e3da829d029a196c32c873f0daa238c435895f0daa00e40a6865b0912292423f8a54891321b4597884110d230ac30182151a5607a411a84891729238e5438a5914862a4417681e9068208541f491b111c621a434a8c33197a1e1239fc14d0cb2196c14e853b0e3a1cfc5438f9321c11cfe29d8039029a196c14e873f14ea2a9455883c310de234642889968e7f14ec0a6865b0e7e053432d853b11a211cc3018d2b196628fa0ddca5f037629ca468cb2f0c061c7441647d994d62b1453f8f5314a91e6e552873f94e229747a98a468e6f2a1c52c8a6d1ea6290a0e8c79f14e228bc52e92e9193106e655d8ab1150a29245188a731bbe2a520d3ca6f07421f620a6c14d0f6a48d43b8876f13da07443da876f0ee20cf40a68d0f246a) (ReplayFast.packedGroup 6 0x198630181b88cbb14bc5684219a756086229bc101116d017e02f853686470cfc19141d18f1a074222fc60308bd04a63bd812887af1e341eb46338c061972313c14d126917b6301919c8aab24e47924543867e1982161c60524890556305887a81bb0b0c3a0408981ba02220a4c149011105460a88088817702ec04440b981720222054c0a90111005600a8154821329bc0ab8108890745dc289444d8106144a0eac5730bda17ac0ea440d95b20f4e987843b0f25020e36182eb01062a7a1d4c63f25a9020e36180831f850bae29e80e08527371c68b40e18d862ab41018ad501c228ec04182651acd0386361820315aa020c132917706961d9449d8bf720ea14a4070858308b2156a13cc5df239d099655c85c91559080e361808300de14a2085c5c90886300c475808f089a2a3a047c5c90a5e18042d4816c80df02f42a68655025e020c36391770d861aec34a853d0a861504684808903e618cc21c85550ab23bc419e8203052601bc5478a3b155a14bc23980f9075101be4f5804f02160f4c13c806f0efe023c4a982eb10d60934105931b287e0f743aa410b821609cc3888e7703ae0f6c105903515dd080e05e86550a86150404481f30c6615547788d090a7a153409780830d861aec34a861504ca103453588f9040510362068a5d15520fa4241440d8c4e17742068a5e8c4f0f5c4af858b9806110a2b6c01b146d143e5ab8a48890720fc577443b87d22b62152c7b9170502f604186c3017a14a20cbc19702f1042e00a8019054a03ac787810a8343083c21d80ea82db06dc51d4127997e2a12085c145270502f60979177017a26cc2c0845906de03842ad40bd8a7a020c36192a50d761b0c8bb8083025e120c070805102da049c05e810b07a605e2085c0bd0a861504044810b03424e0a0b6c6bb0d8645dc041812f0906161400d80e10d2a05d40b6855b08a6150c04485f51a8626ec13c877f12a625544358c031c0e43844cb852f1c762922241c695254a2efc2418bbf089a172452488011461120e75c844311ae236c5f48e0715de272c51f444d8b522a12093c0e10b0a049a221c563197e03e45154407955a1a0c538412f889a020c36286c3088604bc91584070c4e10d60fc82bf1e5a4be411144078e261c4434280eb07fe0e52097c443089a04bc7ef87690d8a020c0398cc30d86143c31387a70f4a1a4c0d2856c825f04bc221808322ee1b0c35d8695086a0cf4241862703f226c496c853d073e101c2c591528ed726dc536458b90d6300c870949b08e622fa287c0830d861c4c34282230c4e07e40eb4483888604bc22680830d8a1b0c35d850f09064f1c2c5862d8b0214a22c5c04d24d614e629e85288a333afc54f44838d761b1422684350a1e110c097804d01061b0c241858b0ed6146429c458b970614a229cc76b0f3a49ac2f681d48907110c097804d089a1ea499087ad0ed61c4c342926b1146088c0eb88ca886b110c097804d089a1b1435d92590eea496c31688cb0be6162c28784a9086a120c78c81a28a1f14e428781a2825f020c8bb86c3289204bc294482b948a16bc524444d889a1b14915858901061b0c313c5290be7150c4f6458984e607e474892f9081111362c491770d861aec22686950f3e1ee42008b83025e14f49488df912be2584376886b1c0e345c87045898d86020c29445578b9a2922132cad115b22ab455c882b151d020e01c8082825346f49c840838a8a009c2ab826500c61b0c35d8129010614fc277925b067a1d8449d8b9f21824e7494840838a7e020a2abc0630d861aec0948ad915aa51a42a4cad9261e3122132c0630d861aec09485490aae1a5413245579be62b622a4c53f0d8600b49ee437194fe29b43fd8a708407080c53541298a9245dc0a580630d861aec34a853f005a13bc9c185f504e60f6c1cf817702ea15142ab8aad15aa4e8c1a58c3701de0dc42ab87e7025204942c4804b18c5155e8ab8c2f197250521b8c33d06e207cc0eb820b0aae1d8456a89e114ce2b5c4d08a190645155e49e893b15fe253c6a58ad88a9345dc0a586c5245617d427745078b9a090a215c55d0b92280c9cf428d869e250c49d811d165e2bfc5fb91d71a5604043ab8b0319263b2c3fc401b803620e206cc5dd20aa17ca00dc90d0036161406c8a8b12ce300c4af847f15a60a343b7401b8b0a1524569801b232e0a363d7828c80371524569842b003629942c280d91516293c33286270a0e2b1c2ab886f10a2259e4cb853d1551155e10a8591067e0bb45458a1513ba267491d83e707ca14f455484730b9206e42ab8b030dc61fe427a89668a0f16a456887af0c16293c10a833f05da2a2c50a89dd133a281c957878510d221b44358a79073e21d4597888707ba40ac0fb8d8507064f14642846d0a0e04f412e8aea8a93006c1f4878d14ca0cfc176853d155217742f989bf12ba293c32a89d3157d10ae4ef8ad10856006c532858501b2281c4348c330a91281e5278215124a48ec91c87af255e2f3a2a4c58513be2b4400d8a650856293c1a082ed0a92156c06080e1061e0e7c74649df939e2b4c00d8a650b0a28544ee899d13be156a501c063156910ae1b6801b14ca0bb42c28a1513ba267429e853f0ee63bc45548ab5157e180c5018ad1139e10ac5694a038f5e2b4c91c92748037036407188a90a86150436b801a9153)) (q (ReplayFast.packedGroup 6 0x120c107806d054e092406686530cc60b2c4ee899d142a006c2b68ac7149e3be402181b70c162f240fb886f184e046407a80f10b3e06fc46542cb91861b941658da90742298a124c50d0bbe1b8c3d7848300da092400d91991b5234541d082ca84933e5428685df0dc61ebc241806d0492197c33d48c38dca2934a128a348cf73be43c3839f05961d2c52742cb8dca53a2124c5df0dc614343418e41041e0b0416587af0906171c01c804f0cca14f44b38369049207640ab866311863e545b288fb11de42cc372867a8cc7198c54549678f5e397a4adc56d156a2aa4532815d82ba47ca4aaca5f144e47cc6c18b22929f00e4282c6e50a0a055a486c65311873b9455e482ba04a018c3728f168cc71b9454445dfa8be176c2ef89cf15a5177e2ed945f0dca2b340318f168bb72b443728aca8a1b409456944af8aee0ef6016908c8617110431042eb8dce039a16dc3bd211e44a2164c0d5000645a2112c5db0bbe1fe2085c4590ca6160425784ab0a1a042a032c8c314ce089452f8065121a29aa032c22514be01945348a3f1186299c0268a270a220bac37185a514b61d8c4a1893b128e381c57f8bf7179247cc52b8a5d09061ec468a830b059215d453086630026119c16d44838f4a1e9c1fe820e85d7399c4fa897d137a2b6c08e882a85930bac7db87b10d1a264c84d9455048d08964618a670a2228fc03187b5042a289c56d893b15fe0ce407c905280cb28fc4618a67042a289c28889f512fa26f456d893d128624ec4a38b2f173e2bfc3ed8bc914ae16a452f806314d61ed4241812300ca4b046e893e3257a0ce437180f505920894530430b944e29944fa897d14b2272c27285ab06152436608847e9187230c47cc02d1cd1230e51f836f11f2230c2c08a610eea1dcc32c8a6529ce29ac03187af14be23fe2d48a68918728fc4618a2691f3289c4d988c394b22004415c53d14b9120e3c687b51891048e3c68122886b232c0fc8273086a3c7c241871a8db31b64a2f882b05c2230c2d78e7d26d62a641f487d50d32164c0de48c39566531447f8e32914710ec63148078de2201a450ca530c0643a2067ca31019e2a5244bc60b0e9708543e646d58e1a1b543d4469f8ef61a7c44b8e4c8d6307646d740f78bbe03dc2b1469f8ef61d2c3ae893b173e4b04358930b1d9216fc34f42b98c8e0ae4320474b8e96018c2d4874683431ecc232832b0341225e2d480390e8d1ac635886a5157921ee70e876489f30bdc27c469f8d3e2af43598b768d3f1a9c34f8b5a8bc7178c96b486398c21c0490945c587d21d2227bc515133d0dc60ec90b086bf0b840db8929125623bc3ed8601134e4bd41d985c486170d7c02182e1036e207c42187db02362f744d3930106161df443f406d80da2282106cb210eae35020fec65318b5042e9998c5a80db042c036820d06e207f42c089b308b2194c014859c83fb290453688a9145220040fe4371821629041068a7914ae0dc42688a7e86e3018c53988c30216290452b83410e3a083453c806d170629b429e8a7108e60dc453b860b0dca2c7c6b583db0c4d0dc60318a731f6e2432106c10b148201b4326820d0f664c0c71f8fe306e229b42c28a7114ae13dc514420d821629041068a57068e1e7c53f806d042a21ec4d9836b10c521ee0858a41041a295c1a3879f14fe085445488638a7a225a1b8c06d0c9a042c5208fe3170629c453688a9100228a2106c14d14fa042c520821514fe26044fc89c10f3e0c8a085c10b03fb14f4538410b82160da452b836d145201b40fe8a79127206dc53f806314e6172435785a90a5e29f453687af170507f6514898113f227040a68a7d070221ec53f410b80da19544d98a6d03fa0834538810b0f6629fc3cf8c96821701b432a820d021629c2106c5770ee9042e53c81fd00da26cc10680630f5e29cc684810a841b15741b88a7883fb3a0c03641479baa265a036c06d00c629cc46188a10a7a22840368147051e29b40fe8a71287e11cc2b288db165e3b4437187a50f4e01cc4cf414780da018c5398147029a24320a3ca4100da018c53988a114f2051c536866511861dbc7f1858514e2218c514414780da018c4508581041a28a44518773185a0cf452b8d47028e23e441e878718664b3a451c8a300d90836036806314e60834461c7af12190836450806d14f216043b9894f021a018c539836f18be2432036c95514ea29fc450896714da230c520806d042a29c453f85d3130227e44358d8d0426256c106810101fe1f4c62948c394e2230c49c8a2892cf25545388a7f0ba629d4301898113f211cc6f194f300db29fc4aa806d14e1256e10a8a7f0f3e32641a38e0a92ab14f4450494f94ee1b9453a86970bda2902450c02d1e8518e62c2877483fb00e4539836d129e18e43d788a103f9253e01c88f8921b16a453e463994fe00e4539814d121a257c6018639019a29c44cb8bc114d918e653f803914e60534486895f1b1a29e43768a750c72313c233820b129e14f40fe494f86da3b4402585870cbe12ac7178093264524d63ab863d066d234630188d0921b1734a5848f992b629f245bc509116d22fe2978d170e6213ec45bc2af0fe9228e3d78a7d10f7018c4ad483fa5d620e60fc85f28e834f3ca7b46c78d5a1aac3918cff02ca2c42062c2e119fe059406287f50bee38ea341c7af0f4d) (q (ReplayFast.packedGroup 6 0x2e2c3f88b6b165620dc0e1896f03dd0d3e2d4887286330c642d48a0886330c6429f8a008633153c2d78a09063200b450c431985de0eb42d78be90c8a1a543ad8a0918662ec4570831901920c4c0ec8617141a009c658863686330bbc5708be90c8a01e403b805310ea0c644128849028202848dc431985de2b844d6896d042d0bee30b90f485cb018c013803b0caa009a11ec34f14a9001e0038da71005001e3dd8ad706be001c11e86150eba24f461582fb05ca317c9f942fb95ae001c5488ad30f760d7c11e875d128a23bc4a18e07127a30ac30a853f18be2aec56693f30d2e4c34222873703b20bec67b8a3c85f72b4c5488d1305be28844d489e9036e16242d585cf117e335211ec23d1589001e1af800705f62b1441f8f4085f7001c1af87bb15ae0bec62f8ca90c2a4fcc56b8abb090a1d7449e89430fd6381c566860515a61a5c51089a9204a3c4c809833100c2028a17dc0071e7d09f630482fb1775001e1af831914fe1eec56b8ad3144226a44f4859109da317c29f8ac5159a2a843ae893d18564fcc00391ea803b149c374801c800f11043ae89431c0e24f43f586970c0a358417d82fd000e16ec460918304fa0cc433f86e909ad0d7e18c87bb15ae4fd44f3835f1f6e2b147a48ad686bf504c18cc7bb06ee2b5c5698a21135227a49578ac504721e0c3c38acd0d2a0e7c95b83c70c0a135453593f51abe1d7c92081eb03c624f449d8c330fd60c645508bbb05e60d7c2d5852a86bf18143f887ed109a1f1c21180e70cfe1bac12f43198b76154488588ba8537006428b421384261c0c1f58c248493173455a41cb805a072c29442438fee2a4a05ec1cb0ca619ec12180bd005a18c43178457089e0c6428b946f0127025c0498fb48487072c33d8653017a00b4318862f1326115c22785168397194c01d829b005a10d40e58243024609242ab86c714990926268801a84870dbc77941cb8076194c14d802d086a517c79982430ef618540e585a5141227445248aa313222ad45598a5f091a34da0e5c40315362a644c489c9148a296c5498a2d152a358c17081b7049216ac4b1896506be23bc3ed86011f92072c1d994fc848700b4799803b0ca60a6c21a945f0036090c4b089651c0e1f6c29d8a4514b60fa41a082e1039514ee00d85a51492198c52f4435848e1b0c4c9862f12621a42153c65317c50a6e01c8653005e00ec0d9945f00da32544af82f50a7506ce12386c328de18bc7da8457089e024c04b8516807700ec14d865309560b2c2f8882b0c620a9c0d9802f1f323d020d9c4ab00760a6c32982cb054e20ac31784570be206cc0168932854f0a6c01d865309560b2c41586310c5e113c22b85f1054e264c0168516854f00ec14d84ab0596194c415862f08ae17c401682a7063251fa153c03b053612ac56987b9054e15ec21a482b853612ac05e82ca8be3194c15286c318b512ae0a685f122ad0a6e01d882b14d60f542c0886f029a196456c83b7158a180c52a81e91aa62eac430843910822cbc14d8dcd0082119c255486f87aa2b143018a55105629ac165886f11fa24246d68695112a01b46a086e3194a17ca44ac82b02b521be52a8ac5105629ac569835303d2464a415ca55068e085456286030072200c01787cd00d90a9e51e8aaf1e66155444a802f15b100ee5488a55007628f409682a680770f5401d85f1829a177a01dc3d5115229ac52a8341025a2a445578ad3059614bc10a847310562b1405e85f10c6a00ec21c8f331ff117c652a82e103b2264c119868d18ca1b8c2f8482b842a180c7a881b8825b04b49d6458998f62b4a21ac71f05964794a3f88cb086a0f142c442a7955e03e4239821519c645b446f875710e20a9a39fc19d00291b662f98273162a17d228bc68d0d22145c26640699572292435480688cf71cfc2a7867b1056006c39f854f286a00b436c482b805a2ae239fc2a5005a1462363c2ed16f919ee2d79449059619ec0218a6905da10eca5d87928cf716bc565466389a20b2a246c48d12bd177e8108ad88a5714fc55d42cb825a0b2c282cad900723c92165caa1159a010c01c860b0a0a0b2c52a4505959a182c01c80430a7a2abc79985051bce2a42282cacd00862b4c30582e10a0a2b141b883ee8a0b1a5c2f642cb8b4614f45488aaf1e66379a06bc0f906921fb466a880d0fea44bc0d682f901ae268a153c689155d055e3d7876e80870a9c02186e3204a14ac2ed87af0d061dc41ed86e50a0a055c7f1848300da0b2c1b4873e82af0a9c3728aa7054e1b948128063156614ac2ed80430f5e1dbc2ef85810b4a055a2efc2a7204a1b94282905b146a1b8c29585db1c82171c7df86ae8a0b0a9c812852b0086176c3d7876f00c61614282452b90560a9a22ec45d1e2d0a9e021945f15a61b8c56382a7139e2b42153c7af0ee20cf4153802f06d201b444b8a4e854f1a0c1ed806314ca057434183db0f5e006c2418fe31ea909267368b7f258d010ea2f850d0dc6177c3d789ff1c82010c250868307b600e49e3802f1a2a05743728ab305da0cfc2958249164229346c9894e8493177c371850d0d061ebc4ff8e41008612849e3802f1a2a00e41ed815d0dca0cfc5538a111332276437884f50b8e21bc4358851110e32fc544865f121a293436388d082bb15b455a815d1551010e2ef86e30a1a1a0c1ed8e410f5e) (ReplayFast.packedGroup 6 0x3ccc2b48c7284c300d401980371f6e2754301916c846b018c4f486f500c627a42e98033006e159a0d2c2351371061e57e90da828f0bdc1f8412180a62fdc2b180ff173e2ff43ca8f8b065a439204dc6f70c46109c0de407987fe0e5c0a28e8c80ef2ad40a68ab6809303e419c818f1aa1007e029801f2176012202bc053003e00c4588405380ee014c50e85a90a7e2822029c187140a026c50c8053024221cc0a68a1500f23e0a029c077030e281404d8a1900a627c402b8a210f5e0a3c4fe81470349015e04d8a19029a015c50a41878a7a01de04d80771431027e19f8d6e813b1a5c89f409b95b6061c4398a21013e0d2c04e809b128a251c47787db08360f6c7c185a90b8e0b5450e418787d2061a04fca150696027404f81870ebe0f6c1f48943128a288470388ef0e5e1b8c3d685c71f05085e0ff831a830f0d2c0c341a58b923e0a0c3cc13293d04862e485d310e501e64768e0700f1026667b807b83e217ca03cc09d013e3b3a029c0531432027404c836120e6014c50c8361170d014e0298077940200b42d28a0880af1bb4602891f173e01562e6879080a7014c01c8a0880a7014c4fe853d140a179c0904053834a21cc10b8187143a069451082610dc61a0c1ed814d00861ebc04e807b00f201dc02b805300aa16045c1823918be1e1c3b98b5b13f227d41cf833d05de4f0a130c187143a069451087af10e601dc03c805500f6014c02b814d142a30144918d8d04c236645ad42619706085e2d28a00834b061c50e814d142a089c3c686ed180a247c5cf81a5141a072c29f85f10a0e28220d2c187143a053450a86ed180a4b844914187830e069450a877b0b5228244398063005a34cc1528a0c834b06945028187142a27f43fd834e834b16a488c4187868e061c30d949f073e0e9c1ed89f907d228840d087b30f521e9c76a851a830f221c63293e6825b091c361862f28de13a4a2d403b87aa12ac165803b025a2b14037c65500de0586318815383e617ca096c12d07aa12ac01d82270c0614142d18a910a7e2abc2398ad30a5e27a45108abb1e66054c4cb8de5036206dc46d86f10dde0dea0a9cabb1e66265c6ea858880ff11cc5fb8ce2804f0bfc116815b00fe089c1ad802680ff08b41af81a515ae30cc17f93f50755009e1778319004e2fa41d6864509ca30cc189802100fe18540b482e518663384177887517d2425c11681a5052902861aa80d480ff30cc17783ad06262fa40b4864509ca008472381a506322b8403f835d0186278456091a1298101fe1778ae117d2191434f866b18660eb4189816909ca0084013822d063221d405089d5158a490c1409097071202b4307860d0f921f2c413880f109a01fc2d780d481432fa41d681690c8a1394010831910ea0bbc890911d0f9e1fc4413880f109a0b2413085af030d009e0d2831910ea30cc5f483ad05de191476090c709ca054c2a780270b2216d40508e47062600843e787f1101e2134164835d1e5d02860138be9045a431c32284e5063216d401187f1106e0bbc17f8ae101420bea013c22d05fe009c050c22702b5009e01380a117d2191435483ad218e3b0443a8160804f2fa40d286450d2a1aa41d681530a9e13948638ec1063221d461982ef13422adc56080270c620764723831302d21f3c3f8880f109a0d0c164415397d20c640d28217134208b454e8153108a20842e18ad706e60eb4322887518660bbc4b7835b062603240c38ae100fe0e1210bc37317d208b432286a9218e0eb476088750142085c550896f02c30d6c0b091b9088a070c90a884886b7008c5f48434842f02840118be90c8a1aa41d684e5218e3b0418c887518660bbc2e181530fe220844228837088a061c187835b03de000c0e191f8830f2fa42e1864510ea0bbc0648ae10282061c20140a197d20eb4116864509ca431c760831910ea30cc1778e4706260d7401081690f9e1fc43f68827101e213416480c915c2100c03f89e9042d01fe1fa83f7014201fa201cb2b18fa100c050437397d20eb40d2822d0c8a13948638ec1063221d461982ef0b2216bc2da8373154226243e787f1101e21344b7844f1c8e0c4c1ae82c8889f2fa42da84358c8a139418c82ef086911161d682ef070a46e415990f6886b111457042e5925e490a16dc603154908b6177892f045a018c5f483ad1dda16a42df8991034a3cbc3bd85290a9e1914272831910ea30cc1778ae106ae2dac1878bd105b6111421c84590fe21fb49218a85109a20343af852f17260b22116c063034a0c6443a8c3317d20eb417785a9156e264411685bf0c8a448468684e50b722c3c3f887ed10aa21344068357061e0b243af8c192465069621a82e517d2191434f803910ea0ef434a81a512d21aa4776444585164cc417d41a58f6630ec38387a707b6069459582550d1e145429e89f6886b00e41af8f2485cb0d7c172843500c612bc557802d0b0a37bc51e44358b520b943bd85290aee161495284239bde28c2172cc3317d20b943ba833d0c8a375c5b542e586be0c6443a8c3317d20eb4177864d0caa00ec17286450d2a13944e78ec1218e3eb478b877b0a52150401080c102d2156c3f887cf08b617cc42688270a2e06fc1308255015a0e0c0c385a90281100e03e814086bf0d7c17789d286bf2fa457782ef10ea0f8c84b84e5063231f40b08c33067e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6d40d8858885270a4c7494803842a1fc23ffc0e3263e17ca369c52f0da510ae2158aa88ff728bc6ad8a828ff3207455842c985922972250c4a1001e50dc3d4415d94ca0f740ae46d3927206dc01d86af00c63dfa095c0e306ce160c025927b025514d63698534868b0d141c447f781c60d9c8d7463788b618da3fac08110b20b8a08fc11f00991fc623f8d9123611fbe71f88c682e711640fd81728d9f248c4758c7b0b26344a320d4f114d5166e20d82850949164e0d8855081fb03f41c543278b06156a155ca5f24ce29ca000c00104ff182c3768d7b0f22257c4ae8d8d0fd6190427f8f0c8003311c6b18c510556461c0c7835f11820e243768f0d256200044a98d8d18361f44193875e80031dfc0b5827f09b2164c19d800109750aae30586ed0556258486c90df0566166ca6242ab8dda381c597872b05561f42046c043011918de36786368fdb26a437b89988fcb29a421d8ad90f2a2e8465547d795ae2e3c562408d811a2b223e9c6f11b651f3e0d28bba8f971a9c35283188f932aaca0a85c900c62ada2cdc59b12411f1e0da81b129c60c623e1ce970ef3100c62a46c78902159200bc03b1e660f5c4af8c031ee6158c077882f002e52442d28126802f006c01d80170396180c363401786da005a3a4c24115051d062d383188e7b0ed48e1473796ce2bfc1064709867e059c43585568deb0e2c18c45e1888e2d9430e828b0b45081e1b9831881b31bb406c8a47042a0d1c10385e10f25036606c86ed042a0d1c72792851b56257c4358d8d0419036652480d914851b1e52584d114c119ee8038620869b180c93a433992be1d5c481414781f20d3419c40318062051a090c0310241014e02992428b8b00c402985c4844b00c4029822481af014c01880d68ceb00c4029880680c3014c03041bb80a600c40dd466380a600c445b40c580a600c4062464980a600c43a0464580a600c447843238062014c191462380a600c4440428d8062014c146405f80a6017a1a2c0530689186e01889188bef014c2fb443f80a600c421f461780a61f5a2cfc03100a6167a08ec03100a604722f8c05300621d220f2c03103c914de02980310a6d179e0188053230513ce018805309e50e0602980310701168e029948a814b00c402980a4812b00c402980948b1300c4029892c8a07014c281421980a60862207c0530062103a2b8c0531fd915a601888ae8acf014c3bc45578062014c4c345518062014c6fe440b8062102a29dc05300623722295c05300622c1a28dc05300621cf2283c0532431061602981848a0b00c402987e489db014c018943a826f00c4029813682cf014c018816689d300c402991e089af014c5a044af80a600c45c444ab80a600c44a444a580a621fa246c03100a63da222bc03100a62352227c05300623e12222c0530062320a21ac0532199100e02987d287f7014c7e743f78062014c82143f58062212a1f8c03100a63d7a1eac03100a642021dfc0310f950eb601887c2875700c43e3438b80622c2a1c4c03100a62ba21bdc03100a61fe21b9c05300621fd21afc03100a61ffa1aec03100a61fba040c03100a602021adc0530f9d0d3e02987f08683014c3f6433b80a62c3a18cc05319a90c5e029857085f7014c01883be85cb014c59a42d580a62bb2165c93900750b2649c8a268533056c03642819b1e37ea120c939145508d66c68c0329ca37ec51942018c9a1b44100420591422b0a0d2c2f514f5061e3b887730af619920afc6930a2a05ba01bc053006221d417a8af31e0e0fcc7c791b707f614247af8081016221345708c1d071609fc33a403587060e2c0af90888063061c4e68281046a00d401b80310c16180c4ec89d504060b2432486e3006627a437689dd0c9a12943a687710ede090414c40338f4e1e949f4820e806300d401893ab1212210c16489d50066069401993ab059227544848871120e22d41408235030e27341028e9505962712102c33d04090b2e0c389cd050208d40188037059500ce9d582c913aa241c45a8187139a0a0411a8031006e26f4019831706d22714165cbe7209e2722019c9bd275624244dc8235030e27341408da9136a21c44218035006200cc1a682d4859324244388843030e27341408235006a00c401982c9137a10044dc82cb05ab0cdc19c82f500da35d41f489dd034227a2165c235030e27341408da9136a10041a689b8859324244388281046a081419e83411d0626e2140c9e1050227a43ae8235006a00cc01b894312762cbc57f86470c921d5c37187a707b60cea140c34b006a00cc5e98d04846b08d44f0834b05010a565c38d74850308d44f0803500661d7c4a1893b165e0a02130c871128e2b6a11ac261046a275401a803718a627a45978961007211fc4e84235846a27a4130c0630f5e09844e84235852a08d44de89b9030e273401a803706a60b244ee864d0596192c4ec82031f9612944c9868d0d221c242a28fb4859726e44de8353121221c410242c9806a00c401b86ed0c922d146ba4295806a00dc14a89e5029a1ebc01789dd13d227043768dcf15e50a560c389cd0b5215144e8428195fe48c49d54235830e273406689e50a7a272401685af13a1061e11a89d1030e09862d489e4830f061c4f08035006600dc140826113b2182c8b64281829a277411a89d10aba00cc01b87af13d2) (ReplayFast.packedGroup 6 0x297c3c1878700da0bbc34a839f26ae302455188fd2332219465d8a30813f14a403fc07f146215e432d8ab506da07f40428ab1013e00ec4ed8134813f01fc51885790cb62ad40428ab10c060db40fe8d930f5e2ae4354809f15ee04d204fc07f146215e432d8ab5010a2ac46c987af15721aa42df85bd06da07f4297822713221bc4377809f0a7a2a8c23981af0baa0dcc2a887df1a2601145ef41af8a5e11cc3008c69091e06c402280cb8fc60dea04fc08515621aa44c888eb11da300c7038d130aa214f46378aa280ff06bc1478a8500fe0da439a8be7156a2a8c29789390076027c06586e30f4a171c0db887281972ad40428db11561027e0428ab10d2a1aa43c18ab880ff021452f8ab1035e0a3c542809f156a14f455181b70a5e0d0c301810d1dd601fc47988e71106205c18485a120da180421280cb0232175402b409f8686021455881af051e2a14086814d0cb62ae47f185bd0b7e2a8c39d81b700fe027c4a688e7102e0f941f3931720da015c08c41af826a021455881af14be0da40fe899104762ae42de85bf0aaa0ca455a81b70bd214bc35488eb124641b468982370aa108ee3d782ca835f14f45518085156208ec55a893900761ebc55c85bd0b7e0edc1aa81b7154604344c8873b013e0f941f381af110e248c20e82df0aa20fd437790ec835f23dc40d8c03061204640d78056847714f45518991029a1ecc55c8381007507f63ad8a851cb639fa0edc33b0ce9036689a8792810b02143ad80cf00761ecc06c8a5f03b62a143299449047601340fe8e5b08b2167211dc0d914be076c54280cf007602143d78ab91c2641da0edc0d914be12140fe87ff009e206406c8a5f03fa1ffc5188a49100204d206cc1db01b22a8a0fec085019e08ec01d41db83fa254c42f833714620bb404280cf00761ebc55c89910b7a14a42dc85bf1a12292405b81da83fb0cdc518833f010a033c01d87af15720edc3d98ab5132211748638aef0b7e16f429485b90d2a34240fe8a49150a0b840ed8887124634fc20a900100da0f6c371846f9e5a17ca0edc35b101e0bb419f83b710be21ac60192dd0ad6480406a81db000a025219bc085019e00ec3d78ab90f662ad44c8810d036e16e454a80d915461cec04f83e507ce0cdc8638aef0b7e16f41fa8695067607f41ea8389150a180423788eb1806453a19bc0cf007606dc176833f010a1ebc55c83b70f662ad44a989571036217c43587db023215ac19b88c9083a01040ec820b14920b4c32a824c81b3033c01d80850f5e2ae42dc853d1529033e26884eb019e292406c8ab90ffe13ca19cc6ed14920fa410a850f06721e4a275c4d109d628c2279c4f314bd13de4c98dfe89e72644191c3e9042a0c8a275c0d90f1a2ae42aa8134826707fc32a83690265033e06784d1952a03641b8c5b91571033e0678d09009e036455c83711032297a1b8ca3113220e0409ac53d1545033e06c8ab913222f04518813514be0d541f482ed09e6188c1b880ce826b0364709852881b3021406c802f0c2613445518c4d12be363409a865506d207fc2758edb042d13ae32a81ff048e2acc551875b00ee3bd4542413581b200bc30984d1154631344b287db00da1d6c03b8a4925ea28c4a24813489a30364017806d0eb601dc3c680cd1492083409aca85026a11d206cc75b00ee297c06c80cd09d50836066814d0a7a072a09ac75b0dda01da06cca5f0eb601dc275875b00ee1bb43c68f33154624e46d58a3112be50d46018126810b1d6c042803b07d203641068077026a1bb406684010f261cec3338a5e841b03645188085157208342aa8aa2841b083455a864d0e850836042803b15720364518834907d21bb43c9895f10d636341068a49080226ac52f40d9a0763e6c524808500760fa44c88215026a2ae41918a5f064a36a432680d9156904d652483470eb601dc0a6887f09a201b40178122810b04d40a6864d010a2a8c211cfe30a51021609a814d1572021423284f70845119603684650daa1e9227bc135029a193471f82cf8b0a14a209ac895026a28c40db80850f4a1ea416784f70e320f6c55a804300e61cec3218a490802297c04f92af1571190e1a492f50e6e220a09ac4f71566182c7cd903b1492215454240858b8e04d43268643054e083c2f5870f010a0b043a94643829a2ae427b8ab30c162a8c4408a8508e606e452483291f36297c39d82ed22b506e65518215037104d627b8ab30c162ad40218895124e0f6c09a8a49068e1cdc9418883150a4bd43214135912a2a8c55a84f715661d6c32a8f9b08021dbc518873b14be35a409a88979cb62a5244ac4f700862ad4559860b054e2a149418a490caa03343a1cfe320ee2ae227bcfb70a722a8c7db8ab909ee30ec3d287a9156a1c4425083ff00da0e9c6f78f7714623e6c52444f784062a8c7db8ab90b8e13dc3718707156a220454284730a5e368c63582e105be239c45685bd0e8522065c1907689ef1e9c27b868a90ff0bd41f9850e90e7371465f46c796ce2fdc363425984b609640dd486f945637bc541486188b24592230c215164246c41ed84610075215600d804325051ffe1b587fe90970f44454482b91720c62341c6e30dda1a0c01d46b9869e245435c4821960a275a261c5810985047e22c89b30ca645942ad854d023d207631387af029a128450b89fe900f)) (q (ReplayFast.packedGroup 6 0x1f6c491895122c633fc167432580c60b04556826500de197c529865915a20b843298ac30c061b8c38987111a82003c48389091b1a05ec42888430fb6248c4a89163059f1cbc3ef83e50a4e0dca165c347042a01b4a7088a6858b294c1a38ad105c208545618603134a29a46ed82ed07de46544a086ef107a20ec42093a5185630cc5b38aff111236b42b583110c8e4c6c67f86ab076a108405582188583018c01585a50a7a2a7a070c06f0cbe294c1a3865915a20b8410a865315861da407082c11b7628ec0b682c50dc61c4c321820f12fd0b163d3848307b60d9445342c194a62b44170860314d2376c4dd83ef0dc6120a070c06f0cbe294c1a38659042a194c561860315a2018c015808f06d629a46ed82ed0f364652047caad04ca294c1a38215134a28ec1b7816d23e60bfc35785a50b56137c46d88df0a4e2104597881f10e2262c0f080d680df0384556806304ca023c3d982c1058a01bc1948ac320ea14cc301877111be37941b688710dc636dca2942c5858203845df808f0f661dbc03182ce85832a3c0708aad00c60994047865b0c9a294c5618205842a1982070c08f0f660384371870d0e1e003c10787a907fe01b4160865b0c9a0812160c08f0f66018c21140e1811e1ecc5a7832b0f4e120c107806d05821d4c32d864d14a62b0c1a386030e95023e547808f0cba018c0b680e103b7018c29c40e184ca21cc556408f80c614a4031808f1596010c305853d04ca2ab42998de4811f14f45478ad10cba018c0158265155a14cc4398997036a06c446b88db1856381c4598b2f1c0a123c2d3843900820654534808f00de038431a8a531326389c800408f934a2b0c7b3830903b501be031852900c614f45568265151e19542bc907511ae300c475808f080229a4176806f125e2b2a047c06300561ecc0478ad08587018c29442b9885e18ba135c2030c6109261798bba8477032406886f4846f291c109c5d30b9200ec031802a839b07340fbc0391e65073603185a9005506e66428402831b1d7449d8bf70c06250c5978b81127a30ac62e88b30cd611cc65f8d191bf60ae40c681af06be2474382852f091610f429b41af8dda092206dc75f1672189205cc34f10b1027e55684970b520b12030c6e51e1a404c03080a281130ee49808ed6810b00ac3ae8ab6808b0f74539402b80ee00ac55c87af0f0e0e7c04f8ab5008a2924170802b1572021452f802f12d601b2042c085156200ac55c8603073e027c55a8045149207a41a982e105da0fbc98983db0d0500ae3bd8529008a29240428ab1013e2ad44c18a5f00560654071836b0b0a014431c8069893e156a015c54f008a29240428ab1013e2ad44c18a5f05c201a43548991146202e437180db1c76344c296852700560e7c1d383b9077601b40438089154623cc47d88fd15fe309c3ed90c50576035a015c02b0efd02262a0854f073e0ee41dd8341113a39c40ec832101ca022436c873f1d21036e170892112562fa43ed80db218a01b41ed846e81730b845bd8cd71cf601b4495839f0fb6150486283db072e0e5474880b904d645ea034c09f156a021455886a9008a2924559804300d2297c1708cd71cf6248c490839f11ee206c7f79265211a0dac0ec853d14620c8455180c11e0101a604f8043156a0214558877b008a01a204fc04514920214558814d1572027c52f8237008a292404f8a5f06a6021455881e9029a2ae41768d5310b62bfc230409f837201b40d78659150a02145588603029a2ae403b87b3008a292404f81f7146211cc6d48aa2837306bc32c8a85010a2ac430180770f66011452483771cc611942e3820f037106be0428ab10c06053455c80770f660114524875b064a1dbc518809f00da11940d085c7037216e444b409f9f4211f203bc045039a01b40ad81af156a027c54a804500ee28c41b5884a80ef00ec0428ab10eb606bc03b8ab9039a01b40228a4913223bec573821303fb175c2ec85bd0b7e081a0e6c03b0eb606bc03b8ab9039a07f452f42378e8e39820fec08515620114524899107d219120e6c03b013e2a543ad81af00ee07343ec836b0a7a08dc51841cd807607f40e68ab283fb011452480851af22ac20e6c03b013e2a5429e8f510be62a8c2318b7f024d06be01d804514920d1c19c409f80761d6c1b88077008a292404f802f00da0d1c43f409f80761d6c1b88077008a147203fc3b507e90116022809f00fe2a540d78a85178228c40fe878d0f5e09b43e08aa3039a297a0fec09f150a2f04518875b00ee01fc54a8227010a2ac44c8803b0dda07f447988fb11fa2e7c613886515e6141c036802f14bd07f63ad809f00ee00ec03f8a95150a2f0451880851562089c4c881fd14be0da4740823792722a8a0fec6ed0b6e16ec2b3830912be103c18c85270bf21e547c583ed06e506be3ad809f00ee01fc54a85b70b7601140428ab10c06089c4c8852f035e1ebc01d89db0dda2a8c89888bd0d2a1ab42fb8a310f12103c1cf88f710be22c46c68b651a5e313c0e0846d03f901163ad809f00ee0214558860300fe2a5411389910cbe2a14223852f0b7616dc0d787af00761bb489886950d5a17dc3c4840f06820e7c47b885f116236343f18b651a5e124462781c108da01140fec5e1221a0e2a0d7c09f0eb60214558807f152a111c03b86030a5e0b0c5598c5f0472) (ReplayFast.packedGroup 6 0x11644598e05150905de00c802b156e3a449c1839f02e245dc206845b084618d48118a5e814b07e4a2d845b213500560528e912706067c0b88014814b05dc3718a7302f22ad4781879d034e1d4455180a503322ae2052c17b00562adc4c882290ec224f44a1893b17d22cbc57f8bf7014a10d20bcc70702f1066662f844682ef00640af81d31e5a29cc0bb85150d1605e43d3819915ea1e0496c844683331a54539802b156e2ae4114901a82ef05dc0bcc53d0bdd05de7968a730032057c137800f05ea067c0cc817b03a6171c10787a7154605dc3458fb502f109a65188cf7149105e60158ab704521d8449e863513a62ac20bbca7305ea06fc0158ab713221a540bb8ab904521d8476b8eaf12760ec41d78aff17ee16f404a417784d21b2457a878102ee05e222fc1ad01ea045222ec1d92321111e04e8a5e885f4d346534423a456116c41c863482ef1c5c0bb80e50bea103e52f809d14e510369f28516872b3e3c8ee80f105a90ace159838d8cf219f430884d90a0220ac25d42a983e22922114c02b06962ada0becec702c7180c4318648828303fc201410f87ce0e22056d31105ee0cca055c02b156e180c6b081d9076e297c1dc83bb0c0600ac55b839f0eba24f44a189451856381c5978191184e18cc83b831b06420cf406080e3146206dc08d811501ea168402b409d87ba0e840158ab706ae0fbc4a387db082e0bbc49e8c33061e058c0558f97082a4064670887513220e0c6c281c302fa02b41548b6d02822094413883506b60d740f785210dd20272055cab507420bbc1bb802b156e0d5c1ca83dd07de24f449d894704ee05fc6198aff0fb633841878b3f1a46406420a800b045202ac087838c87df00ac6558ab6872b00ac55b83570ebe48444a3427794e624f44a387db12762bfc61983a100562adc1ab82ef0e3e09dc1ee817f240651142e890190fea105213bca7304ee00ac55b83570aba1d7c0158ab714e60e841ab82ef0e3e24f449d894718662bfc3ed8ce1061e40ac1ee8b3f1a46406420a90b70452002c055838d82060b8c42b881484ef00ac55b83a105fe0f741a58aa3195624f449d894718662bfc5fb87db19c22cfc20a81d9041608a41698a4904ee049a1c0c02b0ebe2ada1b8c93b17ee250c7038c9309f6383489f43659562018c562435f82020cd40c78c3681a7154ca4480d285af14642dc82d686ab16e400943438dd60e2219cc69522ee3b5c072916e866f013432985810a7a2182085c14d02150cae32d857886530ffc1fe800f0e1a1af459e85150d1e0e343c243259492018c52a417f928e1f6c49d8aff07ce05fc20b4181882a060420e42ad855a1072167c93b173e0fa45d48c9912862cbc96082cd288a0dec3ab82f9102612042af8102859b0d8410a8e3085970d2c1f48bc523fe3262162d27f1d8a36fa09fc2f3027d0a761f48708844702ac19a42218442088c25182cd1e5900a60268029235d07963d9807313c627da08fc7f915490446471849a80ef399c1bb871d1ff6283c83483a1141e16ac1bb871d00ee0a745408a9b07ba2a5c0db81eb1dd2180c2a182cf110e22142d380c3022203d44588d8d0b1e148c10c40779976216c7b88f6280df0eac4244013802601bc016852500ed01be0378013118d035e4828f8e80df01bc00985790cb61f12037c0d700de004c56c811f11521964a7a411f94a608540098ad900de2b0c53488a3082619642448a8e82334e240b740d78c720dac53482ed067a004c5298ad9100614fc55c406f8026023c56c8aad00de52e454740cf8aee234a047c53d11a501be009806f054e023c3dc40cb973e1032047c06f0ca615ec3f7853d289229a41768bc114a6004c56c806f0ca6367419e802d1006033a037c01315b201bc5e094491046294c534833d042a0bb43f88039157101be3f3801380c601bc00981db0a52021e2c0811e802701bc0318013260614a2009c06f00c618b41628ad10232032c031802b0eea0cf40098baf14d20b0c29e816d147626941328aad23e616ac35788df0e4a1f6c0f2401381961dd41628a3b15862b4406b806f00c600ac529804d011e0dbc10a80130596119c0438c53073e4a3448442c581960b140374119819601bc08c8a3b058b161c5e0877506d60b12167ccf3183e348a08ccad103b62b0c301806300562ab48f980f911ae236c46f8c2b1c0e2cbc40f90131a8216ac2948a53021a2b0c03784851c2629a4507816d0612007c08c40d780de018c3168acb1586032c037848500c600ac4d28e3f0eea2b440218b1301ae0da453482c305da153c09c42c1875a416209cc60301c32b844168b2712422444198806081af032c71f8dca819701bc329865901962c4c561865f08bd032e037865f14a6085432c8ad10ca62b0c031802b134a0d1c1608265155a032c51d816d23e603e435785a50b56137c46d88df0a4e2104597881f10e2262c0f0931b01ad032e031802b05822ab413280e100de197c52983470cb22b4417082150ca62b0c30189a5058a0b3c37786f10196191c23b8325110e220c6328c03232a25440ec81dd0fbe1f8418f83ad06e6030407d82f902721fca192c06f0cb22b443298ac30cbe294c03182c5064a0b2c070916307b63cb44e180e31f89032e1a389071212214442187db12a233fc06542cf868e0b843018d41120e24246c688511086))) (q (q (ReplayFast.packedGroup 6 0x26441a582f507ba348c20b8415070a0e0c05681b5016209ec5b68d1f0f8d034e301808500562adc54a875d127a2ec4086800d14be2aec4c885b715c20bd464f82f714e6034c2dd80c881a71a5435986ad15722ad41e38d1a81930d042f3880d01a502960158ab706960034042908d1572297c1cf802b156e185455d8761127a30ac3c487870d2a1ec40648289014a52fc04540c980562adc55c800d073e1e2434a8085152a16dc2dd876112762644252831904fa00ac55b8761127624f461589910c061874220840a814b297c785894b149102760718f0a810b02942f9401589c2112a006c085031a2ae40158ab7013a29cc1ab8abb13222acc0e981af156a1d7c49e89431276251c6198e0715fe1f6c3e9800d07b61cf417683d92476406410d801515c2183431d838b0e5214b418c40158ebe24ec07d8bbb07ea18ec89f400d80562adc0c68ab91566074c1ab875f127a30ac00680150fd21b0c55886030606187a00ac2ed00562adc1ab875f127a30ac83e81cf002a2a54064852b201e2ac20e7c1591d19003655d802b156e0274539818d15722acc0d78ab503a60d5c3af89431c0e1f4c597893d186630ac4c8839f256e135400686e3034e335c68b87290e5605ec29382df0aa20e24419889b234a0bb474b81ef203a180c30e90450895003604e8a7307964adc58b8abb035e00ac55b809d14e63cb426a839f156a0d5c3af89431c0e1f4c49d8bf7165e24f46198991162a1a2c12a82710982131400780a902f62ca455187ad0b8e00541b88561152a100c23b85bb05e2183c00681cf03be08620e9c18d03a600ac55b83570ebe2ae469682ed00562adc04e8a7315724adc26a893d18662acc1ab8991061a07e400a8a9483f30a2c49e8c33127640747b886b883af24d42b241d3873e1a543c48ab8835f1c1c3d883290f4d0636042908d002a2aca0c1c2f307550216610808482f305e42eb838882f324f449d8be9173e0bec3c84015802a17ca0bbc793035e1e5207ac34b01ea0b1a093c8cb04e6144a052c015156606fc0158ab71322044c0528ab904521d8449e893b128a2fa43f58bf7184e16fc2de81770ac61584093877f15de0e7c1dc8a5f063221140c691bd15624b0c0bc80c101c6097c51881d303060dca0e9c4ff192619f20c6cc2b1322181457080b307161084784417980562adc0528ab904521d8449e8be9024e2bbc52f877f073e250c70392c303f2156407286350da21f4c55a4127932200ac55b81bf002a2acc08980a5157208a40bb876112762fdc34a87470d322ad4700812682ef1d8449e8be90ba217540bb8761128e1f6c49e87eb0b7e16f42fd8089063221141b981790efa063420d866316be0e320c6c2bb056505e615691fe82ef16fc1d391bd23fe16f435383df06760f52052c02b156e044c00a8ab302ee2aec4e3893b014905de042893d185600ac55b8113002a2acc2a78177156a063452f883f02f106360bb8ab500562adc042893d1856044c00a8ab30a9e05e40158ab7013a29cc0428177031a1e241cf9023257d063655a802b156e250c5978e0702260054559818d0d2a3bd47f08a850a9629220c6c02b156e2ad449e8c2b02260054559854f02f32ac40458697003a340c0ec8943165e24f43f586e5278a3bd41058b5d1e22075a0bbc02b156e0214089934514be4a7c13b401580562adc00a80a58ec232ac0e98a5e802b251c3ed893b02ee05e43bd8015014a297c04e8a7304e63c3c2269221156102960bc802b156e044c0bb801507b6029462f934515622ad4301818d150a08b45189325234e29241cf81f1033e1e22116c02b156e160c04c80e31492156c9a48439073e1ac495041d380562adc1b0836314920264518419f95ea1e0496c417980562adc1148761157200ac55b819f1562180c0bc8f9f05ea29ca0cfcab902ee00540e9819f14e5074e00c802b04e63c3c388851302be1e9435d87bc833f24ec57f893d045200ac55b8177002a0f6c11682f514be511419a81f9149214f467b873a82f300ac55b89470fb624f45f4822902ee00541ed81bf132209cc78787110d1a4f8c16286950efe36fc57785bd073e07642d18edf14bd05de55d801507b6021449d8b9f252902ae2df8648802b00ac55b8177156205e455c82290ebe24f45f48015033e1eb43838ab50d5202ac3bf419f80562adc0bb8ab102f22ae4114875f12762e7c49e8be913222aec9e7930b02263d4462684630a7629ca0bcc1791ea2021449d8b9f033e05e455d81d3156a1af46d2868c83a7300455d419f82f2095413981d314e62aec0158ab7013a297c62f87bb0d7a1e241cf819f067a0d8c18f80e31461067e1f1802b156e1d7c49e887521e505e60158ab702f2297c29e8aa30eba24ec57f819f14e609240e98bc91a4e09a2124c17914be067c5398177156214f4551801500562adc3ae893b17ee250c597860313221eb437181a717023e7c3fe895902f60bf410583170552075a0cfc27324cd05e60bc87b1156a05dc558860300562adc0df8991013a0d5c6558a73128624ec4a38f2d1d222cbc3ed853d0dc6069c1cf8c55154605ec7c88249080505e611c8c5f081d05de0158ab702ee29cc04e8a5f03f214f455180a5157205e411483390ec22ad449d8c9115fe06665e48a48814b1b0c052417980562adc55c822906721d8431a89430872) (ReplayFast.packedGroup 6 0x57a075ca2523e6291a05dca0f0f5e00ec00c814d008600e464a895f10d60b2417691b112ca1f6c4ae87eb1806217c006811f017647cc4178605146902ee1768b8b154e2aa45178b5505d60fa480c873d23ba0ac40dd4085805a1694006407194b60cfc3c5873d015e3ba406a90c90205006600c807111a50066042855d003200bc0a68071005a00343c48239073e4adc3d784d500760fa40bb89650fb6257c435885f07d216ac2d2898914b61e2c176833f20322d8418781e7067620443384085805e0534038802d010a08e43d7800d0b4a296c1768016810b01c401685c71e6639043d780850f51005e01d80170b1e25741eb4019803208e2042c71104dd00663d78b1700321a143df401980322c5c57a88cb0f5e00bc0a68071005a02149c4811902920e5a042caf5162e0064038808504e203ac0a28131072e02ec0cb41318f5e00bc0a6802d1196046620f800d002e0bb473340179e6600ec00b83d7141e257c40d886b180650847b991b10ac610a4172408580e200b40b784370d250066038802d003209cc0428b1715ea3a442fa814504721ebc10c8118810b01c4016800d0f061ebc01d85cd00e200b400682730f061ebc01d92610962144c652814d08c62574447859902623f949c1407180e20674371853f010a17cc748938302e204c413b826915ea00ec7a89261192a12c4854895c84ef004c13ac53f0b520212116c06304910676038846e82bf45642b140718be608b41c9853f0a821cfc0388517033a08640b7815f271230ec1348276845b14fc11685f304e617d413a829b194a4fa42898f0f19a2053438d427d94b2400451f42758be617d458b8695073e14f41398019045a14fc1ed82a304ea3c3c388815f187609de10186e084eb004c0e68c2f007509be1ff83fd01d509a63d78238849b053400982498b520032116c53f001a08a601782238b52004a10cc1a7241d08265238a8320022aa20fecc17053e1b2c10441f9a4560e720f7c2ef027620bc43c41e783620fb420b41df8042008c18a41d380da29ea0e7c3dd19e642846c2419980762b5a0c6c4b909661bd20bcc3572375046e8578198814b0dcc7ad408b876e0d5c3b08ed70b7e16f449d8c1b0d4e2e7c0b3833b1d920fac0bc402b8d761a34700868b1c720a42006c00d0116297c1f7893b173e3264052808b14be0fbc49e911d001a00ac55b80a50c06022c52f83ef12762e7c76492c126160e241b989470fb6250c597893d186630ac1ab8991031a046c39e81998b420c620c6c60306ae49f416281eb05e61e3c95083ad08423152052c00d0116297c1f7893b173e325400680a50ba600ac55b808b14be0fbc49d8b9f1d924b04985837b10260dcc4298831128e1f6c57f893d18660d5c3c786ed05da104c1ec8b212032086c17181ef08360c440db8670814b022c52f83ef12762e7c64c800c811700ac55b808b14620d8c0528b8c826b0dcc0fe85bf213e0c62052cb9f014a046e1f4800c814b0034764808b146202943ca8793026a046c55c4135836e00ac55b8363001a26443b091ff128e0ee43ed841b055e07f208dc1b700562adc1b182ff0ef61d844a387db0836105c331828510fa05ac1e0408b814a29cc17f800d00562adc08683e901161dec1e3811b013a2924966893b173e3b24167411b80562adc1a580a5001a264454a8adb1276251c5cf87db193216ec2fd85b70b360b2a057c0af044502960158ab70696029201bcba905ea00dc00183f0814b00ac55b800d07c62ffc0158ab7014a0e8c1f189910ba617642eb85fb0ec224ec4a38b9f0fb62bcc20d82af07120fec09a8a94814b0f8c5e291ff1e0d0116609847c801b021429480451562003452f802b156e26440528a7302360e7c00484d506962b6c0c0c2f507ba24f449d894710ea2bfc3ed8d2307060e1420b841504f602c43e3411b957600ac55b811b146209d452483610eca24ec57f8abb023628c413a81988237378455a802b156e26441b181b7030229240ff8321201e030455983dd0702250c49d8945128e2cbc57f8c270fb62cfc691811b08be109420d820b01e20104169824d0cae2a1410d859f1b7906060158ab707ba4c92052cabb001a297c0228ab119e21ec455a802b078e2adc1a58adb128621040528a3104ea2924170845d078e0c8406f8f26814b00ac55b80451562003452f83c7107e2a5456d89470fb60d2c55d8cf10f622ad41bb877b132204340db8181014a0a1420d83db072e50042358ddd063906060db810d00562adc56d89470fb60d2c20b8fc907b629241cb81ff176902962dd85b709490116022808b810a14a2022c02b156e022c518888d128e1f6c0db8363001a297c052839f078e011420b40a59a5a021454a802b156e022c518888d128e1f6c4a28c27127a30ac0db8363001a297c4c880a503b2217419080c1022a034c30e844908822b840e280b30b76115c2d140d38c32329a052c02b1b7e2ada045c02b156e021454a800d14be2aec05280d30eba16e449e8943128e2ae470387db031a29cc1e381cf01160d9c5248181268a2ad20c0c02b156e26441708cd71c764d2420e818105760f6c0da82ab07ea09540f38804811700ac55b8615063a0c6c06f81d90f0e1ec4746808a839f00ac55b833d260e0c6a0c6c0a5010a2a540158ab701a61d744a387db12762bfc49e88751856)) (q (ReplayFast.packedGroup 6 0x17ca05ec36b017a05dc1e888a911a505de3dc8dba817b005c0cb803b029a02f400d802d001a3ccc0bb4197802e00ec6d4809f0f72006c05e802d001a17340bbc5a5123505c6006801700da16940a4ca9b028b2a0423a8a44826319e412c867682470d240db8425068a353a08fc0130b72146208cc6010b4a4dfa081cf07004e257205ec4c3115102ee3768474813f0534047402f802e01b417a8b211f1e409ca4d4029805200bc29e8a4700c6005c04f82030caa09ac317946f1f6a14540d1409f8a7a00a4523806305b6027c6c987af2549027e00b806d07ba018c17a8a2f036e0d2412480130f5e1e1c1cf8417105e221a017c53d00c64a9400cc017003100a6113801700da00a4017853d15523ddc203839f1aad00be00b8c3b0e0e14f40f24029802e08b4009853d0033189c9e3881c802f02ec014802d001a005c30a801913122a6405e814d005e010c54d8a5b00220bb404f8138817b00a446940bb8052021204fc485005200b400680170c2a169409840298052053413b4091829a021e11680128053021c00b8615003200a401c80430c06024405e8103013e00bc52e82ed01762a0c08f8d16817700bc0488581051e2d2c05d409f8122040c00b8615013d040e01c800d044600bc00b8615003200a401c800d017a021c021854f0c062bdc081811917822a2452c898502910466017809101760a3c51541038032180c0218af7005e185401c800d0a9e024408691f30176235c46d828f18561fac7038b2f27922a244c28c0913de018205ec09100321d6c554856d12d224e40098199005e189c1ed895a810f005c30a80190c060244589802f099e0bb40438aa90856040c2b64087802e185400c8b13005e133c17680290086180c048875b0d2e2a9c5ed80bd151206643d7828e8053006402180170c0618540148b13005e133c1768d970232293a014c0170032010c301809100522aa42158a4f0ada46146a080f900c600343ee89068053005c2f68029002634cc2d483248053006400b8603012217b45238af712f229342a78039005e00340a48a3e802f00a40a680130eb6005c116819880531d6c00b819900c60034014822300c6024400c802f0c4e1ebc1ed92af12b62af45528a61199a0cfc4108a4b051e364c54386d3146500a63ad80170332018c0488019005216e4009802f0c4e0f6c0438f95132a2a945308f7f199a0cfc25740878b721ad400940298eb6005c0cc8a970d6a0b0a00bc0910f1a00a4009814d007200bc7998087002e021c0148013005e0bb447c40878122006401483e90026053494889650fb6257c6c6886b00720034021875b024648ec1ec8231067e021c5528aa7272e086c305873d1a1228bc77480f1073e0ecc0c68d2d0379021e00c8029002602441f4814d2522257409182ed12c2381c02180bd125e2af40438e64824700bc00c814d0f1a02449e9808714c102f60178019029a1e3404880bd099e021c9e940bd807202441f4814d2522257c435878d1e661d6c176923b07b2086c1188502805305144af885f10d6300c6c680bd024600a40b882ed067e2e2c2ab417180321a7c34a83e90122297485f82c91a12380451f8511240e2c82014c14512be21ac60180bd0246006434f87ff0052384c19b4029828a257c4358c03017a048c00c869f0ffe3634048804f103200a40219397039a162a014c019017a1a7c0a2895f10d6300c09187ff01221d2429f814512be21ac60180bd0246006434f800d1b1a0064601878d0122265c6ec80288247006434f85b907d21e34048802d1312090c2ab8a5b29220064656802d012251243d140bd87d205144ae8be912be36342dc8091003205c405e802d152a262454c8a931cfa1dfc93a8e97037a16d41dc82f9031902f600c814512ba2fa4577895f1b1a024405e936f14c2384c9d840bd828a257400c8be915de05c44b08e0712be36343bd878d012202f43ff8029054a1ee473287490802323410440bd9b1a21ac1f480911be20b246848a3e8053024400c87ff017a00a440c8337272e24e41208c8d024505c62dc878d003209d4656416f8a7e00320a2c091039a3262091cabd0ffe28d205ec0e50401024629e8019012202f40a680130b72068401d8145143502f629e80190086051404880bd02de16e4009802f06de061c3d7812282df2a6c5228a97002217b205ec02d001a088c00d801900860514048802f22f2051400c802f0122006c05e80431f2a048c3d787870ee60e7c95b833d09aa05bc51f84cf0bda29820b7c2ed1b2e20b43ac8979149a292c5928b2f12222194640869706120c3c74b8f0d084e08ea091c02d001a0514048802f00323e5401d81230b9a237205ec1450af615fc05e41458a7a02140488a9700322a644c4802d001a05140218a9b002204c4242857b181e296c0a4c2ed027104c6016800d026208a452d4145829a088a098c2ed00323e540218a9b1dfe0044394811f905e248a048c0cd023e024429e802d003202f40a681a1002600ec2dc88e3236502f6016800d0032010c294802f00ca0bb405e8ac72392293a066c53d005a033208fc53d005a047c066c0cd0a51047e77980910a7a00b41b7802f0a51024629e802d0a5215fc5db853d0122053400d8019008600b405e800c8123053404840bd8b4a39f452292831501024604880bc82331a5c526410381f2) (ReplayFast.packedGroup 6 0xcfc00880170e3a21ac8d8820b10be013403683a107ba00bc0168f0703a2259401e87db12e5013601d833f002e01b41d083dd00221c743ad82131942035c4ae82311b2a21d41c181c9008732844af83dd0a0500f632a801700da0db412581d91c8d00ee01780110076283c01e8a611a1223e201dc011005a091400b806d07ba00bc0218a61009a00ec32082c912be2f0460186de809b00440168a5d005e005c38e806312aa34247cd8a5b0f5e0d5201ec011005a297400d8a65005e283c5e08a59007a276c01d403d802200bc5e08a59005a018c01e800c808700440168a5d002e01b41ee802f0e3a1d6c021819900c600344aa8bc114b200f62d2803d14b5010e008802d14ba006c532802f05922f044ed8a58805f00bc031800d0446005c036806300360044016815d0e3a1ebc00c80730f0e12841cf817b13fe48dc37185111eee291c52589790c06013c57087cd01fe240410d821d0ef100660168b09003100b6008801700da010c016815a80870334028402d80a214f4016804d0022005c38e801b00da0ef400987af1f6e1e0c0218695216a151c1ac83a129d224bc4904051809a006c0088051011e1ebc03481870cca0dbc2bf815680d3023c02880690022005c036853d005a0034026801b0eb601da034c7af2331014600b853d005a0034008871d0076173464c895f033a20ba026c53d0099013e30183dd16660f62026c04f009a018c00685a900261ebc1538063001a16a400980110f5e1e0c34a8511002e01b438e801b25fa014451f8a230e9501461d08f7712f229145258603164e05dc57087cd088221dc4918869120218cc0c2404f809a018c006878d04da088a026c53d002e0044036815b119e00b402682d7041a34a2026c01b002e0044820803b0f3e1c74016800d0b9a1bb43018e02807b004400d8a650a5e29741228063001a16a44398013036e1ebc6c98a26807304dc2cc401b829a004c00d8091007600e4195853d0022005c03681cd02060b2201cc091005f004400b829880370534469401180720dac008814d07a200f44694011807201340348039009a2f041b588231b7600bc7ca801700da00b400680110b72004c3d7803b0b9a5012008c02d001a00e41b5804d1782208c6dd802f0086006c00b806d0212004452287af007617343cb404d805e010c01c801b002e01b401e802d001a16942948a81153239f402689171b521ebc01d814505261954008404d95022a4c7a28de6807b00e40ca80e300a100e604f853d005e02140278039001a3e54021804d002e01b401e85cb0b9e16947b185ab15022a644c48a9b0d2e16244898130807b013404f8085007a00bc01c85290f5e003402185a50f063bfc5168a9b0d2a1ca40db892911de046201ec53d0079021604f8085029a033c396404f810a0da4026804f0caa496c099409f810a0134017809f0026053400c8122813f0214026804f103200bc00b806d0b72073434f809f152600a462c803a813f005c036802f010a0134027881910de07347ca84732929021e031800c810b0214009822d010a004c043809f0291021e04280130b7200bc00b81090a7a021404381490025021e0438085809a00bc77c808500321574014801700da0bd40a6804307ba02ec10a873710ce247c5449001158d02ee01c8ff6810b00bc01c800d009a0534021803b0b9a05c429e812e809b0134042865306d2384c692821703fe00b476d8528809b0214026814d066e234a026c04d010a00bc05d810b03961ebc15380188177021c15281ca810b00bc01c800d017616e4009814d00863e5400b806d05ea20bc4af80851a4a1ebc579803a810b00e400680bb005e3e5400b806d05ea1d64438884f10a220b45978bbb11e620bc49185b900260534021804d010a440c49283c3190203ac34b87290c3a119c2bd8e8481771644017801701760da47098e81145a3d1421640bb802e01b417a8591005e121405d8979149629341268043149e1a5c09c40bb802e01b41ee8ef9002e01b417a802f164221b45978223010b3e540a680431a8100be00b806d017a00bc01682f5023e053408880bb01d202145168a9b07ba3ad493b8a930af6303c52294471ba50216017808481d300bc0168111017a047c05d801700da0cf477c8e811a4a1ebc01d8f33280a180c0744111805e00b400685a5022105de435882f0c060f0a088c02f017a00b408f814d001a1d6c5168a9b26fe06dc088819904c614a201ec02d001a005c036803b0b9a16945168a9b07c606dc01e81188177005c32981b2805f02ec05e8e130a7a05dc05e80bb1c263be429e8017029a317c3d7803b0f3e00bc9484177802608b40a4c1cd025d02ee29e8277017602f40a68c5f0f5e048e00b806d0076013c40c879f0e924a444af896112c625944358e0711de1f6c75686ed024608d43fd4123802e01b410985d70bb24e844c68a2f2026048a05dc01700da09dc62f87af0076053405e812f0e9208dc05d842a825f00ec00b879f1df204ba017cd91005d04be5a9802e817b02f40ca80e300d201460bb805080d3038c2c2836b0c7201a40ca40bd817a098c16140c7836a164a05ec0bd0ffe00b429480bd025e031c01d87ff2892005c036814d0036065c3768148832f02f43ff8084817b005c036803b017a00e400685cd032e50140cec5a51d69065e07181778dae)))) (q (q (q (ReplayFast.packedGroup 6 0x15a025c04b010d03de043804114b201a453281450eca24ec5fb899714ba251447789431c0e11c407b804b9a2a074402540f78a5e25f48f1872f05b2025c2e7853d07120fec52d40978a5e18042d380c680970194043804114b201a40a2876512762fdc4cb8a5d0dc63454025863503e6232a032c087008229640348a65028a1d9449d8bf7132e29744a18e070a5e28fc0e6827d17361b8c68a869500971a2c0899428808303dc0348a6500ca012c51f8041028a085414a404b810e06f403481450096195c51381b70eca24ec4a28bf711de025c0b9c53d1ccd025e52e8245131e508c300406581ee019402581730a9a025a0b9c1cb010d03de0438069037a05140b9876500ca195c07b81cb8aea399a07bc94511de24ec5fb8a5d048a263c2d2846714b612a42c1851f19de289a032c06914ca05143b289470fb62514477893b17ee250c420897d010e28fc170806514ba09144c7822f16ea11dc7338583144e06dc99289a701ee16ac0798601213e186c18b85a908221292032c57d00c905ce0438069037a05140e581730ebe29944a18e0710822cbc0e6851f094e119c6de81cf14c507462d48082839f299451f82e1028a021c47f8a3f08ba426a0e6ca3f14ca38ec70486950dc6345434680331326426c0424173810e01a453281bd039628fc52e8f37128624ec7038bf7131e119c253851f19f638ec70485a50d2a345447f817314b5072e043854d1ccd06f622c8e6683770d2c1a380bc830f174c0c3405980b601620d9c02d19f906be0168c6c83531d5c36341a588e60a32000c6990001068e2c884cc82a31644269400d82a200320a5c14b0019053e0a7800c83431324006419d899600320cbc4c700190656277800c83171514006403b8eae00ea062c3470189061e376856880bf180c33d405980b2017a0a0c549011d00f601e808e820304040a0418595b601b20bbc34908bd0086010823a804b00942f340238046168a0b8c75d011d05765e180ba82af0d2c04a414da7ea0662074d45f012602540278d59170a2d52058c71d028a074c0348f0707421b046ca895d12ca21d43ed80e907061cf420a80b104f652a20a4c3a11e750046008906e828b00447ae413980221f5a099c0110f9104be00887ce824b004425641238022069208fc011217904660088256822f004408b411180223932085c011280d04260089078820700449dc40eb80221262074c011284d03760088cea819f00449e040cd80220dd205ec01114a102ee00889a0813f00443dd40978022163204ac0111591024e0088ace812300443db408f80222b52042c0110f7901de0088a8c80e70044555406d80222a72034c01114cd018e0088a3880a30044334404f80222b02013c01127b9006e0318b710a5200440318b71004e013c00d8b7100d21c7c036809900c600345b8806900a24a942d4806304ca359c51d406d8022018c0138063001a19ac3ae893d185631d495285a90eba24ec5fb8b75128e1f6c4a18b2f108224f46158ac314a616ac2d3898f045e180c1b084771f3e02cc2278445031649fc2b8404f96e2006c11680111eba2b0c0278a6880d32dc40ed40518022009a026c0110099013e912875e809b16a456a4043841e1e84758403d83562b0a01dc6070c120252017c845071643dc4bb402d80220d2c16e401b8e0e1aec00d8ca50be6006c0d782c280371c1c35d868b0036018c016864f0c62024c7e5402d8e0e1aec345802f1c7200b400d82910f6200ec3ae893b17ee018c00685a920e900ee031800d0b520992017c6bb0e0e00bc65288ca805f1c1c01787ad04561aec345801b012e18c431a864f0a7a50a2017c6bb0e0e00cc3d8802d0d16006c031800d041e17ac13880dd1f6a00bc3278fca805f38e43a786510eba24ec57f85a9163500b638386bb0d16018c01684e70a1638e4266864f057100b6014801b0d761c1c3d882908053004403180279e5e2b5200dc6bb28a10066179818c802f07843e140078022001a009c2f522bd0046016875b007a066400c8011021a010c00985b900522a4a008c01900360044016801700da1d6c01e819900c60574006803b07420f740178a2f0d0e3ba40db88851116073c01388ef00261ebc14785950ff5006600b806d07ba00ec19f801910d63cc4008871d009a18f4417404d8426236200cc75b007a066400b803b00da0e84031800d00360044016815d0b52004c3d78073094227fc37183dd110e42dc021833f082a0b6443b8d85027a40ac38e8019009a28cc4ba860315c224043e1404d8eb600f40cc8017007601b4031800d002200b42d4801300321ebc03984a113fe1b8c1ee8887216e010c109833f005e1c746c9819d1bca2b840af84790462185a021c02d145e00440168017005e1c743d78bc11b263e6c3c18a8315262a9416d86951a8900f600b806d07ba00b400d89af005a0134016801b00862aa401d833f0022005c38e886b236201b47c780ef007a0e8442f8e4703c607ac1ee830f015e03040ef88b1005e3c1c0e8896516c20db43ed902b0e7a33cc005867107ea06a45e08811024a2a0c21f80410921010e01d803d067e005c03683a110be391c0f180110e3a077c1098042807b00f400b806d005e00b455293a112723284519895f178237a4543403d802e01b40278f07007a257a027c02d009b1e340fb403d8076) (ReplayFast.packedGroup 6 0x38c753945b0f1214f409181d303ca0e7c03981331942035c4af895d12ca03fc4358c0310ea1f6c1998c1d0706105c20a81c9036a09ec0688b6c84034d140cc80631272064200cc01903324d1441f8003012a1c5410080e30406079401f8074840714f4039934501261db403b42018032066404380630a7a01cc09991f311be23d440f81d31e020f1c0608131863a0c8403d80cc80330064046883f012602541f490d912ba1fac4b287db00061e3408f81e3013e1e1c1f480bb073e0f1c20b81e703a606d4098816e803314f40398c9d12be23dc49c806301c6000c41f804f246a08043c080190b0634c42ad81d9283900660398019009d080629e80731272018c071883f009e516c0f2801883ef085405e41f38f0e30a404f41e588aa0c9a0f1c02d013206ea0efcf790331076e30186ef172d07462e68c30839f173c1c4410f87ca043a0e6cbd902dd072e0368a971d6a35820cec1970d2100360a5819d1e3a00320cec19d0d1503661fc8703043a03620e1c2710e261a32055d1210155070604f8786837b363c64540a18ca238cc05e4029991e013a001c0950d2a000c027860b0142024c372813f005201dc0b9c459012607ec31a80bd03b224da014c13f005205ca0c8c53d00e505ce04a860b0a7a12140aac13300ee4fdc03940a1814206640438003009e22ac0264149863a0c840ff80cc827f02840cc813b8072021a09bc13316f9044610a868881cf114c31740d180ee02ec0398ce70b4e04da050c029012a182c7ac8d00807316940364029807201b4001804f012a1a5417682f705f201a441f808f01ce1a9c3528e0100ee00a40cc853d017601cc0998c9d0b7e257c1a08c0319ce0eaa01cc5b905da01a404786951d4e048a001c0a10072000c04a815503321a8c35086050176042408882f105e63fd44af895d12ca23346c687eb0fb604ec182830101a200840f38415082e0d3c18c84e9109a2d7c34084b5084e0544005864a827716ec012855282231a5430a81110072074c753806881fb3b245d48388814305540cc8039012a1a8c302882f12be3fd40cc809500222df42eb85d90c0a2b84480882f121e45fc1f58389108e028412f81c90fa102861c488910c0a2d346768427014d00e60aa81990072025430283e31eb23fd203ec3f30292326201cc3770245000e036800302dd006603b809500220a0447440038c2a0444036809502aa1a8c3508695007203f400181990b9a0fac3cc895d111e257c0e98095017616ac753835b00d2209c2d5860500fa448c00c882e80fb01f42cc813f105d000e07e8615022201b401c81d302aa06642e680950d461a8430280bb0d2a04ec25b879112be257442f87eb0d0216ac3c48ea706b60d3c1cf8069101e213412f800305e2070c18680a1062504ee036803903a605540cc85cd0c2a044404a86a30d421a5c34a8d5912ca1f6c09d4151836a06c4103413b817616ac3c48ea7069e0cec1cf806910b20e241f681b103ce10641a982e281fb05540088198807305540cc817302aa06641f186150222025434a8875007219cc2cb8789073e0e1a01cc15503320f8c2e680bb012a1a8435181c10f32257c3f5888f10ea0ddc30a811101fa181434a868104b609742d580390b321e2419d841f02760dfc1be8389032206f427a800900ee054429a41c1911e173437e86ff0cda16ac19d8389027616620dec6a10d460cec3028383070a19cc12d825d027604dc1c4843d08d220a20c8c19903a60f8c302806905de064443a83830cde380a0c8c19903a605ce4ae8d1c82ab185407e84330221049e2d2808681fb02540498697009d03de1178a2e81cf025434c8092816b20c441a8373044a158c91780fc80bf14bc85786cf0dd2345a02cc69d0d3606d4403833b06850106034804114c2016400d8a65028a1d7c4a18b2f00be1bbc0738c5480bf02d402c801b14ca01045308069028a1d7c4a387db1286381c49e8c2b01ee1dec511897d010e017c0aa8d5f0c3a1cc426e85ff0836107442e812682ab017c02c801b14ca01045308069028a1d7c4a18e0712fa1aac3568155036a0cec0d886750bfe1cba0aac059003629940208a610d5a1aac05a8069028a1d7c4a387db01ee1dec4be808708361074093c3790b56129202fc0b500b2006c532804114c201a40a2875f12862cbc49e8c2b144625f404382df05b2049c35587230e4e031c5c78c5502aa0dec41a82f905aa108402f415580d205143af894511de021c2e78600824f0b8416f80690ebe24f46158d5f0c3a071427085ab004503ee37886ef0cea0dcc44d801518121ab4390811a81cf021c23c817314b902d60208069028a1d7c49e8a2315c1016604388ff00d201040a2875f127a298c043892f00b202d494f8a56816b0ddc38e405994c601a45308a2312fa299468a84cf0ebe2e3c6af893d128624ec0e08c2b0fd6381c0c88aff00b2039c5aa815519ae07b425c8831108a0dcc1c5825f02760f8417c80af01f602d2020c041115603de47f8086812f232c09387671d2101961dc833a80af18bc31a86571325012e29787290e5e012c23880970b9e13942d58550809714bc39782d923c63824247848b09c63e2402b404180d229940a2804114b21d944a288ef128622cc703852f010e019411380f7091e122c02591e30e5e138c7c482d900af31ec2e785cb0b56)) (q (ReplayFast.packedGroup 6 0x14bc01781db0145005600480050082021c94f853d0be6005400c80bb009e01cc0498133028a017c113860304e606fc03d85611bca235c46d88df0dc61bbc6158e0710e2474465283092402056434a85a7095501ee17680b50c0604040af40198be606fc0028087001205140898761127a24ec6158aff17ee31d400c8ccd045e263c901810080bf08840fe4017845e04041769202802b00542428005253e0024020854f00f600240a2876112762fdc0898005010e4a7c2f9822f15be263c4a288ef15fe250c597893d1856005424281bf0082153c063805f1f2a172423b8016818f263c6158abf158e16ac4f78477125e0bcc1c58740802b14f400a40a382a2028a05ac1e11662480a051c5ab0c020cec0e7407b809e180c04380930176000c04a86e505da038202fcf951dc100ee1768040802b001494f80090082021c00a80bb00ee013c0398093026614bc4cb84730c0621cc46b8de50b4e30ac37886ef0612054200bd20101fe03ec00b402f8d56334a00ac01500322a1c6628aa4803300240029227008100560048145000a1d7c49e8041010e172416d8f80800b0024002805f000a00240b7853d005e3d4401d400580321214004854f02de14f42f98f51037e00145358199135205340038aaf195624f449d8945128e2fdc47787db131e005456686bd0f1232941cf86e30e16077c09c817b20e2002c20140059ea20ddc004800500d20a84027400582de17cc0df814502261d8449e893b111e2e7c5fb8bfd1f161e543c885e31d86158c1c4800515be0eb405990ce802b06644c78c2b0e3e2b144d48605223a2b841798b7508ee27bc1d6838b118a226408d80150a621a840f24005800a109c24640198012016400c805f833205344f38f491589006629e801900ee01cc91181d2803305bc0a281130ec224ec5cf8bf700322f6202cc53d1ea2002402c8a6b03322a4474c8aae80b3016429e807300ee3d4482a816f0be60154231801080b305bc01fc009003900ee0a28d86805f01a4039804f03a60bbc1f1834c801b00340a7870a803b051470a40199d8611cca6440098032078c01f800900f6034401d901f0eca24ec1e3801d005e0f74538402f87ba016200ec1e3003200fc1cf83c7001220fc03d803b268a034400e866b203e1d944a387db12762bfc49e88751856021c26a8415082e017c4c68a83154a2aa45388253036a3cc475982df070a0e0c18c813d005d017e0f1803f073e0064004807b01a200ec9a28765078e24ec5fb8087131e4e540438765127617244a387db013233043b54059810e17246608a6c803b1d9449d8bf7010e00745fa84bd022647ac196822e803b407c3b289470fb6135420a841700b226345538aa515520074063405981a21d944a387db082e251447789431c0e306c04384d50b92016417a8f951f3d01660d8898114f229dc53a8a6d003a016402f409d9522265c557403b807e002400c901f107e13541e3839f03c61e7c0b78761127a24ec4a38875173e2bfc5fb87db17b210544d48ac514fe2abc17a817f070616ac7cf827b007501ee01f8009107e13541e3839f0032078c03d8087268a14f4051809d15b5028e78d8adb127625144a38aff17ee309c3ed9421082a105c16f81b7036206d47258a2f01ee00ec3aa832f1f3d00be0e4802e813b24ec5fb83dd014501ee01f83c70f3e0e7c00c816f00f61e7c8d6407ba34e28f201fc03f01c620fc06b809d00f64d1419081d90b0600640f187890ab61a5421c876501b6250c55f8a4b24de467a051ca2923e629c201fc03f1d1a0394098407b824a00fe06b807b268a20fc05180e301a21e2401f86da814704c429e87890d2a030441f801903c6028c0668765128a309c0d98f951c223582051c07b01ae006441f9345090a078c2a7822701822be434a8f950eca24f44a18945128e381c61387db03663584051838f035d028e04380c11f2a1a5461584f117ee07e430e8aff12160bfc0e083db0ece02b427a8ec503da20dc44f80a31a7619fc33b82b50169070634a80c105fe499c1cb82970e2e13540fc84f9038107e651a8f01154d07062d58023050621742ff81b70e6228da03dc07b01ae34c40ec80e3107e02749b185830032078c2ad816f087207043d58b7883832b349c28ac480f708040e085f300f64b620e0c1f90381080600c8adb12762e7c07281f30f3e07340fccc290f1107360e6800683e707cc753419f8b92173455740d783f2021c06b900f0f121a5462f801903c6407c3b2893b17ee067c0ec8dbf150e265c55241f981ae04963c48c5f0d7a027a06bc53d01ae1e2434a883f010e00640f1876512862cbc0fc8099024a34c20fcc76512762fdc08985c9088507c6243824e824b07647ca8d61187d035e41f80190f0e1e2434a80d7158a2b343028d6103b2049206bc83f0f121e1c04f8c2901ca035c34a801925b202640ec8f951ac24dba0f2d1e91589049604f92d91851034607181e480f70c740f880cc8033034441f81e3003201ec1cf83c703a6024c04c8f77017901ee0718093009e1e2434a807b0b0604ac698855b017a076421c8625232623f203dc53d026601dc29e8073009e027410280bc8033006403d81d30a7a018e0318073026623d206bc125086247f203dc3c71d4e3a3436481f901ca033403d943c81a3006433581e3268a1af40cc81090402) (ReplayFast.packedGroup 6 0x8c2b88dbe80af26a4335871f0ef6005c535834b05da2b6c49e8c2b186649f42dd8603193e14ac2728570805300fc38f800500c601fc3cf8029028a1c743b0893b173e24f464a805700b22b82049c5d70bb2020442c85fb00a101fe008803f00c605143b0893b173e0fa435e87930dc632940ca40638eba24f449d8b9f000a00fc38f8011002e00a43cf8057192a521c02cc63b04c2004a02bca7513020d2c56d893b128e03645cf87db013603f2014c18507d20d2c49e893b128e2e7c57f87db14de43ac7838bc9194216cc7638509006e0dcc05a40178d7a3a9a008c059000a01b42d28059007e018c36686150022257c42f801703a6048c02b8069028a056c1d0830d03b200a202bc0590022257c00b81d300c600fc43586cd1922015a00bc063007e016404a81990022257c6c680a110d601fc034841303ee1b34049401180b20664008801680b302cc56d893b173e016423f8acc816b06dc42980508167016456683e915b624ec5cf8c4d03162a9a02cc60b231e2b6c02c92d314d502c632880939cd6065202cc34b007e018c366805880ff00fc03186cd1d4d0166753805880c7018c002806d0b4a018c0cc8011023e01fc0348199188a005a03fc00500c6066409f8095023e00440cc801712be257441787eb02464ac41e382550736052c03f40638eba024c562893d176230ac0028aa1159a18140318a6b223a16ec4f78ae105e600942a983072709018e1a58093000a018c01f40a9928e1f6c49e8c2b0161027e252834f2675018e5508acd158a181449e8ae11856327c27c82f514fe02a451e809f14aa3d9403140a9928e1f6c49e8c2b0c0a06dc05480b18d4621745b140a99856018e0318ea6814724f45708943165e24ec0d48c9f09f206e204fc3672495024e0498e18813b340455e4093800a024c49f87ed19ba1e3c2ec85d70dee055c3b08703128e0e243ed809b858a0fea049ccad127d00fe04f803f1f6e026c002806d0b4a024c04d803f0cd6027c0038c5f013a074c1f180b0813b00fc04f82388127024c00385cd0315024e04d804f0c060274002806d012602ec01f809f000e01cc0998de518be11dc03485bb030e23dc18485b706820064707409d8136024c37680068137027c01f8fb7000e026c04e81451749027600386ed0136001c0028eb7007e05143af893d185631d44a387db12762e7c04f8abf013a3c1c11c8a78813b1c0c38085d90f1e0b141fb409b807e027c62f408d82ba25f201fc09d0006024c003808d013e025401f80a912c2381c4ae895f1b1a028c2ae860b0176042464f860b1a2e09fc6de809b1d2e0b02054caf3255e074a051c095026e4abc091403f813a0254003808d0006001403680930176013c657827f0146157401f895f12c223dc6c68e071e1236f4198847b07f6229201fc007013a00fa051c04f012a182c001809300e604cc47487d501d2066c871895d03920b7c0368073020e16ec57080b3004902769cd800680ff0f1c0f9407b85de0e8487d8ce080ef0bcc01294c30c41018e34a8c290c3a05640124059871e29fa02bcbc90179015617682b70b1e183c1d580ff03ad014620d92ff082d00fea2f801680130f1c235831b06ce002200bc1090f25004e1a58b3e80130a1ca00913a800b0024002801300d2005c455803f08b20144361909b00ae07ec0ec868d017a1b8c0d3835302f6024c0fd80bd05c202ec1768173042a08cc41e883b18ca30cc57f8923225202dc901807f0e5d01460498003012a153426d80bc807f14f40098005002e22ac049803f0d8601dc0398133197e236c4598e05087218bc31a815300a100fe00b8013012a000c03b80051156024c3b68190802f001400b803f0d863edc700809e807f004c0cc800900d20254008860b007e367c0e9403f800a005c95785e5013d005e0098199001201a400280170d863edc04f805903a60bbc1d083e302de34744ae887507060954348868d0a261ce4073862f08b6068a00bc013033200240348095002e074c177801129762bca00bc01303320254004803f028a005a01fc013001200fc03440178026066400292af013e004400180950c1601dc36680171d2625743f58677001201a432880e71cd602a40cc8e9312ca1f6c4af886b10be02ec084923b0e7a0bb410d90190319005e00980110316005a01fc7450179005e04a860b00e606f44744013802600240208087028a1d8449d8aff17ee17cc08981bf045e263c56f8016802b211418c401380aa00540028013001205bc01f8a7f281a279c328875d127a30cc67081d9048e24bc5664055800a004c3668e0100a9018606180f1022901560048005028a004c0b7853d033e1d8449d8b9f17ee018404e86cd0f2a01543c4846307b61b8c1e492b707963c8c76c865109ed01863b0893b17ee2e7c0cf897b1d26027200cc2f103050056004814502de38545354013801205140028007013e3edc957801307c600240a28bc50399004e53b8a790dce07440b74005803200240028041002a074c02780870a9e05147a980bd00c2024c0c881d305de02d41ee8603074202ec93b812f11c22b8400981ef1106216c10d8901020203fc39e830f18aa0354405867480c300240a2804f0c0601040e982ef0f621e1c69e8c291cae05d429e806302aa3dd40778012805f180c02586f1005d017e68b8060805f))) (q (q (ReplayFast.packedGroup 6 0x860028a7c802700140098ac3045a00140098ac314c22b144ca80210ebd004e00986031b120102009c00500261d7c49e8c2b18ea24ec5cf8943165e2e74003860310c63b241e98be90155004e002800f0ebe24f46158c750bbe00143af893b173e250c597893d17d230ac301801314d200a476480198b7e058a009c71f002600ec3af893b173e250c59793090c06218c764837310a60e24449837b128e1f6c49e8c331856016c02e83b5036a15bc0f48dad172a0c3435b80190842029a01dc75f12762e7c4a18b2f2612180c4318ec90712202c4a387db127a30cc615854f00760ecc0f5927d133633641799031260100ee3af893b173e250c59793090c06218c7648389127a30ac2d0833a80271c7c01d875f127a30cc01c81e9002500ee3af893d17d2180c615802912762e7c4a18b2f1836058c1f685f080731d7c49d8b9f12862cbc984893d279e180c6158be90052251c3ed803903260fb49f180b900a100e630188632612058c04083bb10b20f32014c6b30efe0a2430f402585f20bdc201401f87d2059a00ec68d05a21d3415e82e8802705a41cc400f800a003c009813b01d5004e002800f0026296c54b8a9f17d62a6a009c005002626545618a6106ae1d7c2d78c1b0b8a0d92009c00f0026021c02083570b5e00143af893d1856021c56883090039004e0028b9d06ae1d7c49e89431276306c6158b2f173e31d40098beb17d2448400f8ad2802700145ce83570ebe032c49d400f800a003c0134011800a2b645cf8ec9134a4e8c0908aac801f05140028011153e2a5c52d89890ec2003c49e893b1836006c5f48b9f154244842de85bf06763b242f883eb09da31841c44011800a53e400280290ec224f40088087003616a47738f8080231d8449e8c3317d200a400880050ec224ec5cf89a515b24b047648058802344840128013002100963b0893d0eae0092009c6090c0e17040094029800a18a2012cc2b17622fa488e8ae12242170c03b400d82963b4c00640219836171200fc603279e218c28240118ec624f488e875d127a2fa489085c31f3e0bcc01293772541003e0028a9f076e0462004c0f912e100160108005003e22ac00840058022021c2d2800515360024008804106ae1d8449e8c33007252944a387db128a23bc613893b17ee2bfc4a188b31c0e007c0439203125e2a64361803b20fa0c340bf81d9048e010c0e3909b0c1a003c516803f00e200a41ee81c314dd00fe2d5803e8053021c5498071041e0f6c3d686e3034e012c0828a8109261274014404380723e7a01fc5c916ea47cc83880a48077007c0028011001201041ab8761127a00e44978a99073e403a01cc00900760042007c1b700c210941d583ad06f6003c2938600805307543a88572803f007c010c011010e001401c401d8ec224f42d88c2b003a44747cf82f3004a10ba00fc009002200140a28041010e16943b0893d1d6a3e0200ec7570ec224f461985ad02f2447430380138042034c18840098022021c00280090071003e2e581ce8013004404385a5000a0044004800f0d86006c043898915360d2c3af89431276251470388b315fe23bc00e801f025a29bc1ee80131ba607fc32b909b1dfe2a0421c848b0c7e012a00fc3c7012d007600280110012003c1a5875f12762fdc57f8989010e2a4c4c78b7508ee146c7398a6e801f004404385a5001d005e30580a2801f002400888ab000a021c17f898915322a6c2d585a706961d844a189451c0e22cc5978c2711de1b944eb83310096291400f8341150220341288a2d036e2392004c011010e001400b80090022021c00285a5035629ba004c011010e001400b8009024e0042004c0090eba24ec5fb801d1d4e1a541e3800918be001400880870b4e16ac00d875d128e1f6c49d8aff12862cbc703893d18560d2c54d898900f2069c17f804323121eb400783db09ea02b40e581e1058a0314011401d9d4e1a541e38e8d000a00440438a930b92354451680df08d607640e5400980124d1400840098022021c0028009002f169454b40098022021c2d280050022021c076875d12862cbc54c8605261a0d2c0ec8009071e29ba004cea7000a2a642028009293100460148005007200a400283cf0022007401440118052001401c8029000a0f3c014803f0022005c64381bb1c29005e014800500ae005c0368199009e1734a04406d9c3606ac562405780ae066402780690b9a0a8202bc01d079d005e0148005007200a400b879f235a29fa00bc03f002e0042014c011005200fc35e805700da01fc034819903a602c40c4407f807e004435e802900ae01b403f80b102b501fe0a2871d0f3e00fc38f8a7f15b624ec5cf8aff288a480c03ecc9915b6251c3ed809280db1af462f812d1dfa065ca2d40298052013c002806d033200443358109013601a40a282ed00fe015c0e983a10f2a01f44af895d12ca217c43a87db0c0615ac80e9019183a327c4fd4057807e004435e8057002251e401f407f805201fa04dc029009e066401f8011002e074c301940500ff062c09940598c061d8449d8b9f12862cbc49e8c2b10c63d2c1bd83f7003207ac1854057832e49840ca4029802219ac01f871f000a1dec01489a915422b141a58adb1276251c57f87db0c06015c3cf8a7f058a1ccc5e4821b00c64b4c2db805880c706d41d2841680b3) (ReplayFast.packedGroup 6 0x1144008800b1c36011600680030c9e1b743bb922b00ea052c06f92c3287100460028045009e017401f8011005e1d7c4a387db00b201fc0058377019e16ec16585b7058a1292027c045002200bc3af893b173e01640678c4d203e010a025c059019e2f62022d04b1c3600440b780198b721d7449e8c2b18ea24ec5cf8943165e291454b8ec915ce0062008c04500b200441a580cf16f101162d48011808a00fc1a587611276062c0084045844e0114860803d000a1a7c3ae8cb9127a24ec6158aff07760ee49da80b106960fa4056860524ca1684011403d801600360ca8003001a00f2022c099000500f613985f524561afc0ce403786a2035a019c35100c1002e1a5800a805f0d8401d401d8d161a3400e8197034207d4148400980122b4a010c47708060c5c25f401f9caa1d7a005c00b010e007c009801f005e002c01e802100c2034402d8765128e1f6c4a288ef12762bfc4a188b31c0e01fc0438037016a038407a841700c60e8c2a6804f0096015a017c03d0016021c00f807f00b601b4017804500ae1d944a1893b128a381c4598bf711de012c4cb86e301b6010c0418032808b000c1288092805f007c01e805b00fe002c043803f0ebe24f44a189451856381c4598b2f11de011402b80d31c9200ba022c0870026000c09580928083000c22c80e3064d00f601e801f012500f600f800b007a018400d807900420bd48f7888c807b000c00f800b010e00dc3fb8012806f007c01e802080574d3c001401f845a002e01580590122007c001802b00b2002c0498c87006b029449f402b8b5200ac01a89a914fe135c569403580561e7c0058615174e29e44ce8034805700ac860800b005601dc0c580030ec224f449d8be9173e04a4a0786950dc61bdc9d48c870d1a1a2c00e82910c9e38e2015c003001600ac53f879f05ea0114a228a3d0fee2952015c79f00ee002c30a875f12762e7c3c986e3005601ac3f680348027169402e400b8016004c01080590ebe24ec5cf80a71e0d004e0098a7f158a1d7c49e8c2b0c0616841d389a90b520602009c01314ea2654a358035974e1d7c49e893b128e00d45f48b9f0fb646f47fa927f09ca014a01ac3e327c5002e80f80350f3e00dc5628a75132a002a01bc0350f3e407c01b8aa114fe180c1d382f50b5e1d7c49e893b128e4f8c6158be910ea327c57f87db005234341c1838529523cc201bc035002700dc3af893d128624ec6158be9165e2e7c63a8012806f1e7c4c080410ebe2b9c166893d128624ec9f18b2f173e477c0b140358aba00d2005ca97174e1d7c49e893b128e4f8c2e0800a8027447c009403580fe008402c803f0122180c17a80d90ebe24f449d8875173e2bfc5ec879317523fd476380671f1e02041ae8037072a21344139045006a43dc950404181ce260453f8a750e3e00e2002c2ff000701a4002814500d20104043808b00fe32ac176893d12762bfc5fb92030006010c5ba835f00aa0dea001c08b00d20104655806f07420084001807280df0514045806900820bb4655907d00e60514045806900820bb4655893b15fe480c49e858f10ea30cc03f866b00060084070808500f602bc10d806e811708b403440038006003e036800e80e7250c59780690082000c06d80c7018a18f496940698006001c039807101760a7403440738006001c0a2809501561d840468c1b00e6022a055c003019e007a04ac0030f6a2e9c532408b800648e40b34073974e37040c78761127a2fa449d8b9f259601ca004caa9001228da03ec6e327ad01ce86385bf0de60e242de833a809f021c02d807f0cea169c19d401f974e016a001c1450005004e2df817c8007000c00280030082006c009839100f1004e116800280172fa45cf87db237a49fc7fa80528007013c0018071017601a400981988007000c065871f00161854001804f003e16e406780aa809f000c013800301961c7c00580030c2a007c2dc871f044e1d8449d8b9f2582033c03e401f8ec2251c3ed893b173e24f46198be914b601744c48aef0b7e4c2c1db808b25823b242de837300a62024044828b036e0842001c00b003e01c405d80690332000c009c3230179000e0cc80710a7a01cc0098095000602fc474401f801601dc29e801f14d629749eb86e30056374200fc01f04ea016200fc53d003e029c06e404d87d24ef200fcadb02ba306c00f40138ca21aec0b04005800a021a007ca1f09061d9c3a880b88017004c038822d002601c4081819900d2013c05d800f026601cc3018c9912be25744b28d8d17d21f6ca57804d03ce0e241f58703001644da007c53d001d013689085bd0b7e0cea002c0050099039e0028be4804f001401340e1800a4da201ec0050079037600287e481b700142ed40d7800a125206ac0050281034e002865c81a300140b640cf800a10ea065c00522ad031e0029410818b0014a4640c3800a3b9a05cc005022d02de00282e6816b001458d40b3800a099a058c005202902ae002810a814f00149d140a5800a429a051c00502e10286002942e813700149e64097800a2c4a049c00501b902460029468811f00140674085800a229a03fc005134901e60028aca80ef00140484071800a023a036c005010901860028a3a80bb001454f405b800a2b4202cc00515b1015e0028a8e80870014556403f800a2b0a01dc00514a5)) (q (ReplayFast.packedGroup 6 0x507c5668ad30a1a1dfc58692b11e1a4b140b5913d09b20052002c003000e000c3af893b17ee0004008800b001a00148fa8008800b065403a82730442087c0028067081100360c580030ebe24ec5cf85cd07ad0016362819c80071d7c4a387db128a309c49e8bb100020044001800517e600340078a3d159a2abc0098016801f1d7c49d8b9f001e1d7c49e8bb117e624ec57f8b9f00362a9c1f489f301f21e4c1d481a880371d7c49d8b9f0036170c4a18b2f0c163fd443183ed003d0036001800b0b5e0032002c0050005007e1b983890f963b5c2e08064802700440d683e702ee105c1cf80c10119003e0088d01146900162d7818a80071d7c49d8b9f000a003c00f80050ebe24ec5fb8aff12862cbc00080110016000c0108013135228f452a8acd23a60854088935500920092010cdd9272d004e3af893b173e00840088945184e50844a387db11de004a010c011146a23a4517401f800a1d7c49d8b9f203e003e55083e92881000e0228651000618dc368805300dd00163af893b17ee2e7c49e888f0002002c045800500aa1aec0458011154228b454992c121fa003c03b807d009d003e005837710f648b44b885dd0dc603cc5e5848c800b0004045801104ea033403588ca80030004002805d024e003a00dc3eb1f0d003e000800f0033033c06a400f8e3e000402c800500ba0044030888d128a23bc49d8b9f01a230d476489470fb6250c597893d18560d8c01f807f26120dcc429800f007616ec2db83192602252a007c227019e0142002c001000a0064008806106c61d7c49d8bf7001e000401f80050032021c02d801100c20d8c3af89431c0e24f43f58c2b0a9e01fc03c809701b6026c198805e801f021c00880610016003c8f980428033016c008806106c60242002c0010032030c03c803f0022018400d836301a21d7400280a9128600ec5978d410df2004400080610b4e01fc00583770b560cec034810f234d0016000800b0032006c03c801100c20d8c3af89470fb6089c38f803f00fe0ddc06885a7015216ac002401b80020064043803500b10066000801100c20d8c3af893b173e006c025816e800308b40004013836e3b240448c35258204d2000c275019609d400c822d04ea089c00880130d3e3e54010871f006200dc000875f003e357c1dd83b912761704011402180263e5434f8275044e2b6c49e893b18562fa45cf8c750efe00ac010816b0b8200a46b0802f1f3d004e0168275002500b613a82270e3e00f456d893d185631d42d78021802228b45508021152d008e01181c5177500ae04e8ac480032afc56280011579003e00d800e80430d8c01c401d805a0046015808512762fdc4a188411c0e0074021809300da0d2c008805b00fe04343e98021007602dc0d280468043008403d80408057002c010853d003a00440158041802200741a5875f12862cbc02e806d0042016c020804501020134039805700c6030403c80c703e2329a036c06d010b0074051406d803a01b40218695009a00ec049834b0022016c03f810d128624ec0d2811d10822fdc37880478dde35dc02387df04f20dca036c01d0d2a01340088021001600ae047822100550136010801d008a01ec31a807300ba10e40608ca680430074008834b0ebe24f4615893b173e251c3ed804d0076021402d89431c0e38ec05b86e309fa01b40218b2f007e01fc10a8b63012a274c62981dd07ce0be4010406d803a004402d82e10696002c04c804b00da120a04ac94b1812137404a4099810e01640678c990bfa106a04ac01d0022016c170807f00160ddc9a4816500d1013604a8085044e004400e834b0ebe251c3ed8943165e381c49d893d007e016c03f901f00ba30ac301863316c630245dd8c9f08820bdc1df83ad106e043c762804c810b021404ac093003a010c008834b0ebe24ec5fb8943165e00fc02d807f0c0607845dd82f705f209e420181a8810b007401f8603002200741a5875f0126407c02e805b007e1ab4355893d176224ec03f810d193e2eec17b85b10109024e008801d0696016c043809180b2033c5d340319542000454c402f838a008a015c075119500762d4801d0022021c0038adb12762e7c315401d8b52062a009c5b901650046008801d0026010c017802b0076006c03c807f0696182c10a8765128624ec08e8b2f17ee1be437d864702860dec5e3847700610016002809e80073244001408d8292000a045cc870005021600280c881030944001407b8fee000a011c005004501d615f800280e72e64001406fa87a000a035cdb9000501a600284a480cf48ac0014063a24a000a029c0e50005013600281ec808b07fc001404186ce000a017c0110036021c00e807f00f20d2c061801300861d8449e894312762b8427c8b2f17ee0be44c781430371004e00e8011010e14f4009401d845a00460228011005600bc00e8013008214f402b8deb00850076005801100560114017876512762e7c4a18b2f00a601dc02c80cf01421e4c371801c808b01344d4804515220044015823d0ebe29540d28aaf203e032a02ac00304420afc2f9404d9c360132029c0030d761b441e2814b01be4b0c89d404d80a6002c3ae893b001a0132029c01100560d2c3af893b173e01dc80f83e90f261b8c02785b91959013e35d801c8057000c1b3802a808b00440058041008a) (q (ReplayFast.packedGroup 2 0x1740938000800b004400180610002021c29e8043111a24ec5fb91f2800708b4000c00300320044001806100661d8c49d8aff173e0164000800b019e34043c980790dc6020c0458ca5007608540a388cb0085000e00e875f12762e7c0018005047e0014001875f12862cbc703893d0fd62fa400583771352) (ReplayFast.packedGroup 0 0x30b5200040b78026800701c4000c003000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2442683 : (runProg 6 (evenMask 217) (s2442683,get4 s2442683 0) p2442683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h105 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442683 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3401,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,Z3993,Z889,Z889⟩,(R (R Z1581 u91 91) u96 96),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3613,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4102,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1796 u115 115),(R Z2726 u61 61)⟩,⟨⟨(R u27 Z493 27),Z3786,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1272,(R u7 Z1973 7),(R u51 Z2823 51)⟩,⟨⟨(R u7 Z694 7),Z3911,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1449,Z2263,Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4013,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u1 Z1644 1),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3641,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),Z4122,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1842,Z2759⟩,⟨⟨Z569,Z3827,Z569,Z569⟩,(R (R Z1320 u89 89) u122 122),Z2014,Z2862⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1482 32),(R u105 Z2320 105),Z3247⟩⟩,⟨⟨⟨Z141,Z3512,Z141,Z141⟩,⟨Z988,Z4034,Z988,Z988⟩,Z1701,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4150,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2783⟩,⟨⟨(R Z602 u5 5),Z3861,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1377 27),(R u121 (R u105 Z2098 105) 121),Z2900⟩,⟨⟨(R u1 Z795 1),Z3951,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1506,(R u46 Z2346 46),Z3318⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3568,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1027 u5 5),Z4056,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1743,(R Z2694 u115 115)⟩,⟨⟨Z460,Z3735,Z460,Z460⟩,(R u32 Z1181 32),(R u46 (R u6 Z1923 6) 46),Z2805⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3884,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R u32 Z1393 32),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z852,Z3973,Z852,Z852⟩,(R u32 Z1537 32),Z2399,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z3997,Z897,Z897⟩,(R (R Z1585 u91 91) u96 96),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z308 71),Z3617,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4108,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1803,Z2742⟩,⟨⟨(R Z524 u91 91),Z3792,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1283,(R u7 Z1978 7),Z2835⟩,⟨⟨(R u7 Z701 7),Z3917,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R Z2270 u112 112),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3465,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,Z4018,Z952,Z952⟩,(R u1 Z1656 1),Z2580⟩,⟨⟨Z368,Z3649,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4128,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1848,Z2764⟩,⟨⟨Z576,Z3831,Z576,Z576⟩,(R u27 Z1330 27),(R u48 Z2022 48),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z739,Z3937,Z739,Z739⟩,Z1486,(R u48 (R u46 Z2332 46) 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3521,Z164,Z164⟩,⟨Z998,Z4039,Z998,Z998⟩,Z1710,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z431,Z3707,Z431,Z431⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2787⟩,⟨⟨Z612,Z3866,Z612,Z612⟩,(R u32 (R u27 Z1381 27) 32),(R u121 (R u105 Z2106 105) 121),Z2905⟩,⟨⟨(R u1 Z804 1),Z3957,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,(R u48 Z2383 48),Z3323⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3574,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1037,Z4061,Z1037,Z1037⟩,Z1747,(R Z2698 u115 115)⟩,⟨⟨Z469,Z3759,Z469,Z469⟩,(R Z1210 u96 96),(R u70 Z1938 70),Z2809⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3897,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1416,(R (R Z2196 u41 41) u59 59),Z3096⟩,⟨⟨Z860,Z3977,Z860,Z860⟩,(R u32 (R u27 Z1541 27) 32),Z2424,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3424,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z903 27),Z4005,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u32 Z1598 32),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z312 71),Z3623,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4112,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1825 u44 44) u52 52),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z529,Z3806,Z529,Z529⟩,(R Z1293 u58 58),(R u71 Z1994 71),Z2846⟩,⟨⟨Z709,Z3921,Z709,Z709⟩,Z1462,Z2276,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z972,Z4023,Z972,Z972⟩,(R u105 (R u65 Z1675 65) 105),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z379 1),Z3654,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4133,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2770⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,(R u27 Z1339 27),Z2034,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3941,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1491,(R u46 Z2336 46),Z3292⟩⟩,⟨⟨⟨Z190,Z3531,Z190,Z190⟩,⟨Z1002,Z4045,Z1002,Z1002⟩,Z1725,Z2686⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,⟨Z1158,Z4163,Z1158,Z1158⟩,(R Z1903 u69 69),Z2792⟩,⟨⟨Z625,Z3875,Z625,Z625⟩,(R u27 Z1385 27),(R u46 Z2135 46),Z2909⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),(R u48 Z2387 48),Z3328⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3579,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1045,Z4080,Z1045,Z1045⟩,(R u51 Z1752 51),Z2707⟩,⟨⟨(R u27 Z477 27),Z3763,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 Z1225 57),(R u70 Z1950 70),(R u51 Z2813 51)⟩,⟨⟨(R u70 Z667 70),Z3901,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1423 u91 91) u96 96),(R u105 Z2211 105),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z873,Z3981,Z873,Z873⟩,(R u27 Z1546 27),(R Z2430 u112 112),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3433,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z911 51),Z4009,(R u51 Z911 51),(R u51 Z911 51)⟩,(R (R u32 Z1611 32) u64 64),Z2551⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2755⟩,⟨⟨(R Z552 u44 44),Z3821,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1312,(R u71 Z2002 71),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R (R Z2302 u41 41) u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3496,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u52 52),Z4029,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1693,(R u51 Z2606 51)⟩,⟨⟨(R u65 Z399 65),Z3661,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4138,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1869,Z2778⟩,⟨⟨Z593,Z3854,Z593,Z593⟩,(R (R u27 Z1347 27) u59 59),(R Z2061 u112 112),Z2890⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3945,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1496 32),(R u48 (R u46 Z2341 46) 48),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3550,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1013,Z4051,Z1013,Z1013⟩,Z1733,Z2690⟩,⟨⟨Z450,Z3719,Z450,Z450⟩,⟨(R u32 Z1172 32),Z4167,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u46 (R u6 Z1914 6) 46),Z2797⟩,⟨⟨Z633,Z3880,Z633,Z633⟩,Z1389,(R u105 Z2152 105),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z845,Z3969,Z845,Z845⟩,(R Z1533 u96 96),(R u48 Z2392 48),Z3337⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3594,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1054 u69 69),Z4086,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u51 Z1763 51),(R Z2722 u61 61)⟩,⟨⟨(R u27 Z484 27),Z3780,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1965 7),(R u51 Z2818 51)⟩,⟨⟨(R Z682 u110 110),Z3905,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1429,Z2253,(R Z3104 u122 122)⟩,⟨⟨Z880,Z3987,Z880,Z880⟩,(R u27 Z1552 27),(R u48 (R u46 Z2437 46) 48),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z3994,Z892,Z892⟩,(R (R Z1582 u91 91) u96 96),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u71 Z301 71),Z3614,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4103,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1798 u115 115),Z2729⟩,⟨⟨Z496,Z3787,Z496,Z496⟩,Z1274,(R u7 Z1974 7),(R u51 Z2824 51)⟩,⟨⟨(R u7 Z695 7),Z3912,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2264,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z4014,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u1 Z1647 1),(R Z2566 u58 58)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3642,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4123,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1844,Z2760⟩,⟨⟨Z572,Z3828,Z572,Z572⟩,(R Z1321 u122 122),(R u48 Z2016 48),Z2863⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1483 32),(R (R Z2326 u110 110) u125 125),Z3257⟩⟩,⟨⟨⟨Z161,Z3515,Z161,Z161⟩,⟨Z992,Z4036,Z992,Z992⟩,Z1704,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨(R u71 Z1146 71),Z4151,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2784⟩,⟨⟨(R Z604 u5 5),Z3862,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1378 27),(R u121 (R u105 Z2100 105) 121),Z2902⟩,⟨⟨(R u1 Z798 1),Z3952,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R u46 Z2348 46),Z3319⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3569,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1028 u5 5),Z4058,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1744,(R Z2695 u115 115)⟩,⟨⟨Z463,Z3749,Z463,Z463⟩,Z1186,(R u6 Z1924 6),Z2806⟩,⟨⟨(R u6 Z644 6),Z3885,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1394 32),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z854,Z3974,Z854,Z854⟩,(R u32 Z1538 32),Z2401,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3998,Z898,Z898⟩,(R u32 Z1589 32),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 Z309 71),Z3618,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),Z4109,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1820 u44 44) u52 52),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z526 u91 91),Z3801,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1286,(R u71 Z1988 71),Z2836⟩,⟨⟨(R u7 Z703 7),Z3918,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R Z2271 u112 112),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3479,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z954,Z4020,Z954,Z954⟩,(R Z1661 u41 41),Z2583⟩,⟨⟨(R u1 Z370 1),Z3651,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),Z4129,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1849,Z2765⟩,⟨⟨Z577,Z3832,Z577,Z577⟩,(R u27 Z1333 27),Z2023,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u48 Z743 48),Z3938,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1487,(R u48 (R u46 Z2333 46) 48),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z187,Z3522,Z187,Z187⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1715,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z433,Z3708,Z433,Z433⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2788⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,(R u32 (R u27 Z1382 27) 32),(R u121 (R u105 Z2107 105) 121),Z2906⟩,⟨⟨(R u1 Z806 1),Z3958,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,(R u48 Z2384 48),Z3325⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3575,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1039,Z4062,Z1039,Z1039⟩,Z1748,Z2700⟩,⟨⟨Z471,Z3760,Z471,Z471⟩,(R Z1213 u96 96),(R u70 Z1941 70),Z2810⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3898,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1417,(R u105 Z2197 105),Z3097⟩,⟨⟨Z863,Z3978,Z863,Z863⟩,(R u32 Z1543 32),Z2425,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3425,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 Z905 51),Z4006,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u32 Z1604 32),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z313 71),Z3625,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4113,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z538,Z3811,Z538,Z538⟩,(R Z1294 u58 58),(R u71 Z1997 71),Z2847⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R u46 Z2278 46),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3489,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z973 u52 52),Z4025,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u65 Z1679 65),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z382 1),Z3656,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2771⟩,⟨⟨Z581,Z3839,Z581,Z581⟩,(R (R u27 Z1344 27) u59 59),Z2040,Z2886⟩,⟨⟨(R u32 Z751 32),Z3942,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1492 32),(R u46 Z2337 46),Z3295⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4046,Z1003,Z1003⟩,Z1727,Z2687⟩,⟨⟨Z442,Z3715,Z442,Z442⟩,⟨Z1163,Z4164,Z1163,Z1163⟩,(R Z1904 u69 69),Z2793⟩,⟨⟨(R Z627 u69 69),Z3876,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1386 32),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2910⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),(R u48 Z2388 48),Z3331⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3589,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1048,Z4081,Z1048,Z1048⟩,(R u51 Z1754 51),Z2710⟩,⟨⟨Z478,Z3775,Z478,Z478⟩,(R u57 Z1226 57),(R Z1952 u110 110),Z2814⟩,⟨⟨(R u70 Z670 70),Z3902,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1424 u91 91) u96 96),(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z875,Z3982,Z875,Z875⟩,(R u27 Z1547 27),(R Z2431 u112 112),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3434,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4010,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R (R u32 Z1612 32) u64 64),Z2560⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3633,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,Z2756⟩,⟨⟨(R Z553 u44 44),Z3823,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2004 71),(R Z2857 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),(R u105 Z2313 105),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3508,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z979,Z4030,Z979,Z979⟩,Z1695,(R u51 Z2607 51)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3663,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1130 7),Z4139,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),Z2780⟩,⟨⟨Z596,Z3858,Z596,Z596⟩,(R (R u27 Z1348 27) u59 59),(R Z2062 u112 112),Z2894⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3946,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2342 46) 48),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3563,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1019,Z4052,Z1019,Z1019⟩,Z1736,Z2691⟩,⟨⟨Z453,Z3721,Z453,Z453⟩,(R u32 Z1174 32),(R u6 Z1915 6),Z2802⟩,⟨⟨(R u6 Z635 6),Z3881,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R (R Z2169 u110 110) u122 122),Z3052⟩,⟨⟨Z847,Z3970,Z847,Z847⟩,Z1534,Z2393,Z3339⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3596,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1768,Z2723⟩,⟨⟨(R u27 Z486 27),Z3782,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1234 57),(R u7 Z1967 7),(R u51 Z2819 51)⟩,⟨⟨Z686,Z3906,Z686,Z686⟩,Z1433,Z2257,Z3158⟩,⟨⟨Z882,Z3988,Z882,Z882⟩,(R u27 Z1553 27),(R u48 (R u46 Z2439 46) 48),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3405,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z3995,Z894,Z894⟩,(R (R Z1583 u91 91) u96 96),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z302 71),Z3615,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4104,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1799,Z2730⟩,⟨⟨Z507,Z3789,Z507,Z507⟩,Z1275,(R u7 Z1976 7),Z2830⟩,⟨⟨(R u7 Z697 7),Z3915,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),Z2265,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4015,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u1 Z1650 1),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3644,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4125,Z1105,Z1105⟩,Z1846,Z2761⟩,⟨⟨Z574,Z3829,Z574,Z574⟩,(R u27 Z1325 27),Z2017,Z2869⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1484 32),(R u48 (R u46 Z2330 46) 48),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3517,Z162,Z162⟩,⟨Z993,Z4037,Z993,Z993⟩,Z1705,(R (R u51 Z2617 51) u52 52)⟩,⟨⟨Z425,Z3690,Z425,Z425⟩,⟨(R u71 Z1148 71),Z4152,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2785⟩,⟨⟨Z609,Z3863,Z609,Z609⟩,(R u27 Z1379 27),(R u121 (R u105 Z2102 105) 121),Z2903⟩,⟨⟨(R u1 Z800 1),Z3955,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R u46 Z2354 46),Z3320⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3570,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1034,Z4059,Z1034,Z1034⟩,Z1745,(R Z2696 u115 115)⟩,⟨⟨Z466,Z3756,Z466,Z466⟩,Z1196,(R u46 (R u6 Z1925 6) 46),(R u51 Z2807 51)⟩,⟨⟨(R u6 Z647 6),Z3886,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z856,Z3975,Z856,Z856⟩,(R u32 (R u27 Z1539 27) 32),Z2420,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z900 27),Z4001,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u32 Z1590 32),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 Z310 71),Z3619,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z527,Z3803,Z527,Z527⟩,(R Z1291 u58 58),(R u71 Z1991 71),Z2840⟩,⟨⟨(R u7 Z704 7),Z3919,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,(R Z2272 u112 112),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3483,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z957,Z4021,Z957,Z957⟩,(R u65 Z1670 65),Z2586⟩,⟨⟨(R u1 Z373 1),Z3652,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4130,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1850,Z2766⟩,⟨⟨Z578,Z3833,Z578,Z578⟩,(R u27 Z1334 27),(R u48 Z2025 48),(R Z2883 u64 64)⟩,⟨⟨(R u32 Z745 32),Z3939,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1488,(R u46 Z2334 46),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z188,Z3524,Z188,Z188⟩,⟨Z1000,Z4043,Z1000,Z1000⟩,Z1716,Z2684⟩,⟨⟨Z434,Z3710,Z434,Z434⟩,⟨(R u71 Z1155 71),Z4161,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2790⟩,⟨⟨Z619,Z3873,Z619,Z619⟩,(R u27 Z1383 27),(R u121 (R u105 Z2109 105) 121),Z2907⟩,⟨⟨(R u1 Z811 1),Z3959,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,(R u48 Z2385 48),Z3326⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3577,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,(R u51 Z1749 51),Z2703⟩,⟨⟨Z472,Z3761,Z472,Z472⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1944 70),(R u51 Z2811 51)⟩,⟨⟨(R u70 Z661 70),Z3899,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R u105 Z2198 105),Z3098⟩,⟨⟨Z866,Z3979,Z866,Z866⟩,(R u32 Z1544 32),Z2427,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3427,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4007,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R (R u32 Z1609 32) u64 64),Z2541⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3627,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1829,Z2753⟩,⟨⟨(R Z550 u44 44),Z3816,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1295 u58 58),(R u71 Z1999 71),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R u46 Z2280 46),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u52 52),Z4027,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u105 (R u65 Z1681 65) 105),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z391 u41 41),Z3658,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1126 7),Z4136,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1864,Z2776⟩,⟨⟨Z586,Z3840,Z586,Z586⟩,(R (R u27 Z1345 27) u59 59),Z2049,Z2888⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3943,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1493 32),(R u46 Z2339 46),Z3301⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3546,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,Z1730,Z2688⟩,⟨⟨Z443,Z3716,Z443,Z443⟩,⟨(R u32 Z1168 32),Z4165,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1905,Z2794⟩,⟨⟨(R Z628 u69 69),Z3877,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1387 32),(R u105 Z2145 105),Z2911⟩,⟨⟨(R u65 Z830 65),Z3965,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u96 96),(R u48 Z2389 48),Z3333⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3591,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z4083,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1758 51),Z2713⟩,⟨⟨(R u27 Z480 27),Z3776,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1229 27) 57),Z1958,Z2815⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1426 u91 91) u96 96),Z2251,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z876,Z3983,Z876,Z876⟩,Z1549,(R Z2432 u112 112),Z3382⟩⟩⟩,⟨⟨⟨⟨Z35,Z3437,Z35,Z35⟩,⟨(R u51 (R u27 Z916 27) 51),Z4011,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R (R u32 Z1613 32) u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3635,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4120,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1839,Z2757⟩,⟨⟨Z563,Z3825,Z563,Z563⟩,(R (R Z1318 u89 89) u122 122),Z2005,(R Z2858 u115 115)⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),(R u105 Z2315 105),Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3509,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z986,Z4031,Z986,Z986⟩,Z1696,(R u51 Z2610 51)⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4148,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1876 u5 5),Z2781⟩,⟨⟨Z599,Z3859,Z599,Z599⟩,Z1375,(R u121 (R u105 Z2093 105) 121),Z2896⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3947,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1499,(R u48 (R u46 Z2343 46) 48),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3564,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1022,Z4053,Z1022,Z1022⟩,Z1741,Z2692⟩,⟨⟨Z457,Z3722,Z457,Z457⟩,Z1176,(R u6 Z1918 6),Z2803⟩,⟨⟨(R u6 Z638 6),Z3882,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,Z2170,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z849,Z3971,Z849,Z849⟩,(R u32 (R u27 Z1535 27) 32),Z2394,Z3341⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3598,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1774,(R Z2724 u61 61)⟩,⟨⟨Z487,Z3783,Z487,Z487⟩,(R u57 Z1235 57),(R u7 Z1968 7),Z2820⟩,⟨⟨(R u7 Z688 7),Z3907,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1436,Z2258,(R u46 Z3178 46)⟩,⟨⟨Z884,Z3991,Z884,Z884⟩,Z1575,(R u48 Z2444 48),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3410,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z3996,Z896,Z896⟩,(R Z1584 u96 96),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z303 71),Z3616,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1800,Z2736⟩,⟨⟨(R Z521 u91 91),Z3791,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1277,(R u7 Z1977 7),Z2834⟩,⟨⟨(R u7 Z700 7),Z3916,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),Z2269,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4016,Z951,Z951⟩,(R u1 Z1653 1),Z2579⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3645,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4127,Z1110,Z1110⟩,Z1847,Z2762⟩,⟨⟨Z575,Z3830,Z575,Z575⟩,(R u27 Z1327 27),(R u48 Z2019 48),Z2875⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,(R u32 Z1485 32),(R u48 (R u46 Z2331 46) 48),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3519,Z163,Z163⟩,⟨Z994,Z4038,Z994,Z994⟩,Z1707,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z428,Z3696,Z428,Z428⟩,⟨(R u71 Z1150 71),Z4158,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2786⟩,⟨⟨Z610,Z3864,Z610,Z610⟩,(R u32 (R u27 Z1380 27) 32),(R u121 (R u105 Z2104 105) 121),Z2904⟩,⟨⟨(R u1 Z802 1),Z3956,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,Z2382,Z3321⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3572,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,Z4060,Z1035,Z1035⟩,Z1746,(R Z2697 u115 115)⟩,⟨⟨Z468,Z3758,Z468,Z468⟩,Z1202,(R u70 Z1935 70),Z2808⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3896,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1415,(R (R Z2195 u44 44) u59 59),Z3095⟩,⟨⟨Z858,Z3976,Z858,Z858⟩,(R u32 (R u27 Z1540 27) 32),Z2422,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u51 Z902 51),Z4002,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u32 Z1595 32),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z311 71),Z3620,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1079,Z4111,Z1079,Z1079⟩,(R (R Z1824 u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z528,Z3805,Z528,Z528⟩,(R Z1292 u58 58),(R u71 Z1993 71),Z2841⟩,⟨⟨(R u7 Z706 7),Z3920,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,(R Z2274 u112 112),Z3231⟩⟩,⟨⟨⟨Z88,Z3486,Z88,Z88⟩,⟨Z963,Z4022,Z963,Z963⟩,(R u65 Z1673 65),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z376 1),Z3653,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4131,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1851,Z2768⟩,⟨⟨Z579,Z3835,Z579,Z579⟩,(R u27 Z1336 27),(R u48 Z2028 48),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3940,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1490,(R u46 Z2335 46),Z3291⟩⟩,⟨⟨⟨Z189,Z3528,Z189,Z189⟩,⟨Z1001,Z4044,Z1001,Z1001⟩,Z1722,Z2685⟩,⟨⟨Z437,Z3712,Z437,Z437⟩,⟨(R u71 Z1156 71),Z4162,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2791⟩,⟨⟨Z622,Z3874,Z622,Z622⟩,(R u27 Z1384 27),Z2117,Z2908⟩,⟨⟨Z814,Z3960,Z814,Z814⟩,Z1526,(R u48 Z2386 48),Z3327⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3578,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1043,Z4079,Z1043,Z1043⟩,Z1751,Z2704⟩,⟨⟨Z474,Z3762,Z474,Z474⟩,(R u57 Z1223 57),(R u70 Z1947 70),(R u51 Z2812 51)⟩,⟨⟨(R u70 Z664 70),Z3900,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1422 u91 91) u96 96),(R u105 Z2207 105),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z868,Z3980,Z868,Z868⟩,(R u27 Z1545 27),(R Z2429 u112 112),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z909 27),Z4008,(R u27 Z909 27),(R u27 Z909 27)⟩,(R (R u32 Z1610 32) u64 64),Z2548⟩,⟨⟨Z315,Z3629,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4116,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1836,Z2754⟩,⟨⟨(R Z551 u44 44),Z3817,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1307,(R u71 Z2000 71),(R Z2854 u115 115)⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),(R u46 Z2285 46),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u52 52),Z4028,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u105 (R u65 Z1684 65) 105),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z396 65),Z3660,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4137,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,Z2777⟩,⟨⟨Z590,Z3841,Z590,Z590⟩,(R (R u27 Z1346 27) u59 59),(R Z2059 u112 112),Z2889⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3944,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1494 32),(R u48 (R u46 Z2340 46) 48),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3548,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1011,Z4049,Z1011,Z1011⟩,Z1731,Z2689⟩,⟨⟨Z446,Z3718,Z446,Z446⟩,⟨Z1170,Z4166,Z1170,Z1170⟩,(R u6 Z1912 6),Z2796⟩,⟨⟨(R Z632 u69 69),Z3879,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1388 32),(R u105 Z2147 105),(R u57 Z2927 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3966,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1531 u96 96),(R u48 Z2390 48),Z3335⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3593,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z4085,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 Z1760 51),(R Z2721 u61 61)⟩,⟨⟨Z481,Z3778,Z481,Z481⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1962 7),(R u51 Z2817 51)⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2252,(R Z3103 u123 123)⟩,⟨⟨Z878,Z3984,Z878,Z878⟩,Z1550,(R Z2433 u112 112),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3439,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z4012,Z925,Z925⟩,Z1640,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3639,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4121,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1841,Z2758⟩,⟨⟨Z567,Z3826,Z567,Z567⟩,(R (R Z1319 u89 89) u122 122),Z2011,Z2859⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2317,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3510,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z987,Z4032,Z987,Z987⟩,Z1699,(R u51 Z2613 51)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3668,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1142 71),Z4149,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2782⟩,⟨⟨(R Z601 u5 5),Z3860,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u27 Z1376 27) 32),(R u121 (R u105 Z2096 105) 121),Z2897⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1500,(R u48 (R u46 Z2345 46) 48),Z3317⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3566,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1742,Z2693⟩,⟨⟨Z459,Z3724,Z459,Z459⟩,(R u32 Z1178 32),(R u46 (R u6 Z1920 6) 46),Z2804⟩,⟨⟨(R u6 Z641 6),Z3883,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1392 32),Z2188,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z850,Z3972,Z850,Z850⟩,(R u32 Z1536 32),Z2395,Z3351⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3602,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1795 u115 115),(R Z2725 u61 61)⟩,⟨⟨(R u27 Z490 27),Z3784,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1269,(R u7 Z1971 7),Z2821⟩,⟨⟨(R u7 Z691 7),Z3908,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1445,Z2259,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z886,Z3992,Z886,Z886⟩,Z1576,(R u48 (R u46 Z2450 46) 48),Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2442683 ok2442683)
