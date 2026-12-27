import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2446446 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7449862207) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 119858847760436) (lf 11476967587) (lf 11476967587)) (lf 12819243169) (lf 423388948615282762)) (node (node (lf 385031) (lf 3227943) (lf 385031) (lf 385031)) (lf 1400875) (lf 113812943986883) (lf 123710025195727)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 1369121227842879504) (lf 14027432139) (lf 129757741613220)) (node (node (lf 6241361947) (lf 15704342535) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 50583239802900) (lf 7449960527))) (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 109963645616186) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 270353) (lf 3309881) (lf 270353) (lf 270353)) (lf 837765199746654370) (lf 43985364615176) (lf 53332622934096)) (node (node (lf 100615985488019) (lf 12214255621) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 7449731147) (lf 128108474212521)) (node (node (lf 14832607389) (lf 13422362641) (lf 14832607389) (lf 14832607389)) (lf 279256166205571098) (lf 52232641470487) (lf 17248919785))) (node (node (node (lf 1122439) (lf 3260685) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 138551887888456) (lf 3154452519) (lf 3154452519)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 5570256915) (lf 3260743) (lf 5570256915) (lf 5570256915)) (lf 12684992683) (lf 1663051) (lf 123709622460577)) (node (node (lf 88520954929301) (lf 15704342533) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524872212) (lf 1712209) (lf 495455339820105770)) (node (node (lf 10671579287) (lf 16912449553) (lf 10671579287) (lf 10671579287)) (lf 12685107373) (lf 123709622509781) (lf 811059))) (node (node (node (lf 237573) (lf 3277079) (lf 237573) (lf 237573)) (node (lf 22542605918217) (lf 128657491050586) (lf 22542605918217) (lf 22542605918217)) (lf 125908377215173) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3342675) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449468971) (lf 129207314800843) (lf 1876069)) (node (node (lf 50031738707987) (lf 12214255623) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913945622) (lf 5839167571) (lf 16980484331)) (node (node (lf 10805813401) (lf 100066832859176) (lf 10805813401) (lf 10805813401)) (lf 4228341815) (lf 136904298930377) (lf 1794235)))) (node (node (node (node (lf 286739) (lf 7382745150) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 136351522422836) (lf 29139809902627) (lf 29139809902627)) (lf 17248526513) (lf 423388398255423514)) (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (lf 10994520702001000833058) (lf 927851487757353094) (lf 122610245099727)) (node (node (lf 47830836387863) (lf 1089543) (lf 47830836387863) (lf 47830836387863)) (lf 1450159) (lf 14027432133) (lf 6644359207)) (node (node (lf 4093878293) (lf 16912449543) (lf 4093878293) (lf 4093878293)) (lf 11511025036863824265240) (lf 121510599237829) (lf 909391))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 123157785346106) (lf 99517413531813) (lf 99517413531813)) (lf 5570650179) (lf 53332555767837)) (node (node (lf 1319057) (lf 3277119) (lf 1319057) (lf 1319057)) (lf 1053944579064422562) (lf 119310502125705) (lf 123710025212121)) (node (node (lf 7895918115861830975622) (lf 13422362629) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339638579237) (lf 4058707078566841499718) (lf 136904835670185)) (node (node (lf 4228128799) (lf 14362001425) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 51682885648406) (lf 17248919729))) (node (node (node (lf 1122313) (lf 3211535) (lf 1122313) (lf 1122313)) (node (lf 3691372583) (lf 125358553464916) (lf 3691372583) (lf 3691372583)) (lf 97926090784102505085681668) (lf 139103053766813)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 12175256455500821782594) (lf 9445746397716005126304)) (node (node (lf 119307817394327) (lf 16912449541) (lf 119307817394327) (lf 119307817394327)) (lf 12617949332) (lf 12396644407632502292496) (lf 1941613)) (node (node (lf 14966579351) (lf 100065759117336) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 123709622509769) (lf 141303956185305))) (node (node (node (lf 1286289) (lf 3277083) (lf 1286289) (lf 1286289)) (node (lf 252224121671548936) (lf 128657893703776) (lf 252224121671548936) (lf 252224121671548936)) (lf 8412670170696942895236) (lf 6510338135)) (node (node (lf 117108257235091) (lf 3342685) (lf 117108257235091) (lf 117108257235091)) (lf 11879702699) (lf 1679437) (lf 59930162274341)) (node (node (lf 87421711769747) (lf 13422362631) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 6107619411) (lf 130307900350669)) (node (node (lf 8264866511433774596240) (lf 117659019165736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4228309023) (lf 9150593986187843240136) (lf 8389492828)))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 116560447045686) (lf 55528357437477) (lf 55528357437477)) (lf 140750240579744) (lf 1810525)) (node (node (lf 1433735) (lf 3244337) (lf 1433735) (lf 1433735)) (lf 102816082665643) (lf 44535120453701) (lf 1008928926708908190)) (node (node (lf 84022336846697872777953286) (lf 1089553) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450153) (lf 15906480325) (lf 6577242150)) (node (node (lf 10537361557) (lf 11274616849) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 120960776315076) (lf 131407344681134))) (node (node (node (lf 1220741) (lf 3326211) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 138550948364346) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 68725718556701)) (node (node (lf 1543675923) (lf 3195205) (lf 1543675923) (lf 1543675923)) (lf 7315234859) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 13745439023113) (lf 14362001413) (lf 13745439023113) (lf 13745439023113)) (lf 29140480991253) (lf 16040730831) (lf 61030211084363)) (node (node (lf 6375596059) (lf 15033171985) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 122610110881943) (lf 15638077617))) (node (node (node (lf 79791760605864921497911300) (lf 3326223) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 119861129461846) (lf 100617059377319) (lf 100617059377319)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 46730922074131) (lf 3178833) (lf 46730922074131) (lf 46730922074131)) (lf 8707709976289488486564) (lf 113813212455107) (lf 7181475939)) (node (node (lf 7969714099905612644488) (lf 1105937) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 53328528793625) (lf 117657945423896) (lf 53328528793625) (lf 53328528793625)) (lf 16980091053) (lf 119311441666201) (lf 16712007896))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 136354743648356) (lf 128104447402149) (lf 128104447402149)) (lf 47833655337027) (lf 6376087639)) (node (node (lf 99516339658901) (lf 3342687) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 7315497035) (lf 59380406452260)) (node (node (lf 120407060603027) (lf 14362001415) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 6107586579) (lf 15906676909)) (node (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 12819325087) (lf 9150593986187843141784) (lf 17249050861)))) (node (node (node (node (lf 1335431) (lf 17249018081) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 125356540198966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1597507) (lf 53332555816989)) (node (node (lf 1695919) (lf 3178809) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 43985364631620) (lf 53332690051153)) (node (node (lf 118207768879251) (lf 11274616837) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 5436465223) (lf 15638241481)) (node (node (lf 12684894365) (lf 12214255633) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 120960574849172) (lf 16040960177))) (node (node (node (lf 73735) (lf 3227913) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 123158724870216) (lf 1368103) (lf 1368103)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 1812127763) (lf 3342661) (lf 1812127763) (lf 1812127763)) (lf 4094009381) (lf 8560226109437932765320) (lf 141302345474265)) (node (node (lf 252219172996694036) (lf 15033171973) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524986916) (lf 14966972615) (lf 59930564976683)) (node (node (lf 10805829787) (lf 15704342545) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 122060287959190) (lf 1153052362329948336))) (node (node (node (lf 7379454313395251101828) (lf 3277077) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 819750800968704134) (lf 136353804124246) (lf 819750800968704134) (lf 819750800968704134)) (lf 125907840311491) (lf 8265136760400524181660)) (node (node (lf 46731190542357) (lf 3342673) (lf 46731190542357) (lf 46731190542357)) (lf 4228259887) (lf 129206375243971) (lf 811075)) (node (node (lf 972865490711117960) (lf 11274616839) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638307680279) (lf 14027432137) (lf 13429788191944845590572)) (node (node (lf 10805829789) (lf 128653061865496) (lf 10805829789) (lf 10805829789)) (lf 9298010295745849426076) (lf 123709622493337) (lf 2072795))) (node (node (node (lf 253969) (lf 3227941) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5839069255) (lf 6376054863)) (node (node (lf 6641530511650192507012) (lf 3309933) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 6241755205) (lf 130307497435301)) (node (node (lf 1286173) (lf 15033171975) (lf 1286173) (lf 1286173)) (lf 66524279136309) (lf 51132995624981) (lf 139104127590573)) (node (node (lf 6644097059) (lf 102266661453876) (lf 6644097059) (lf 6644097059)) (lf 860289795624386718) (lf 52233044189211) (lf 16980353213))))) (node (node (node (node (node (lf 155655) (lf 901214) (lf 155655) (lf 155655)) (node (lf 11476983971) (lf 123157382692916) (lf 11476983971) (lf 11476983971)) (lf 17248542897) (lf 423388948615282714)) (node (node (lf 647175) (lf 3309863) (lf 647175) (lf 647175)) (lf 58827831877675) (lf 118210990497987) (lf 123710025195679)) (node (node (lf 30238247673875) (lf 3219847) (lf 30238247673875) (lf 30238247673875)) (lf 11879702701) (lf 13758980293) (lf 1062977070777794724)) (node (node (lf 2214830101) (lf 15704580202) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 46734747664404) (lf 7449960495))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 401425) (lf 3178813) (lf 401425) (lf 401425)) (lf 1053937981860438178) (lf 128106595147973) (lf 53332622934048)) (node (node (lf 118209782145171) (lf 12214902838) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 6375989319) (lf 16712016073)) (node (node (lf 8117414157133615939732) (lf 13422960712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 270248416591036442) (lf 47834326425623) (lf 15906709713))) (node (node (node (lf 1237127) (lf 3293453) (lf 1237127) (lf 1237127)) (node (lf 3691323431) (lf 117661971955796) (lf 3691323431) (lf 3691323431)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 3025491222364862709779) (lf 3342663) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 15906218155) (lf 58829979623499) (lf 9445746397716005191888)) (node (node (lf 84122774184073) (lf 15704563818) (lf 84122774184073) (lf 84122774184073)) (lf 103915996881045) (lf 53331750412361) (lf 495455339819909162)) (node (node (lf 12819095707) (lf 16912621692) (lf 12819095707) (lf 12819095707)) (lf 12685107357) (lf 119311441764553) (lf 679987))) (node (node (node (lf 630813) (lf 3162395) (lf 630813) (lf 630813)) (node (lf 31338833174537) (lf 136354072559706) (lf 31338833174537) (lf 31338833174537)) (lf 125908377247941) (lf 53332690034775)) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228243495) (lf 981897982156300482) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 12214919222) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 252231819058266134) (lf 6107603027) (lf 15906726093)) (node (node (lf 123705863938201) (lf 102265856147496) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 123709622395033) (lf 138554170359994)))) (node (node (node (node (lf 548883) (lf 7382745150) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 138550545711156) (lf 55528088969251) (lf 55528088969251)) (lf 17248526497) (lf 14967087323)) (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 963880284776317062) (lf 122610245099679)) (node (node (lf 47832447000599) (lf 1106053) (lf 47832447000599) (lf 47832447000599)) (lf 11879686313) (lf 14832771277) (lf 7449665575)) (node (node (lf 6241361941) (lf 16912539772) (lf 6241361941) (lf 6241361941)) (lf 11511308765289750265880) (lf 121510599237781) (lf 909359))) (node (node (node (lf 303109) (lf 3252619) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 125356808634426) (lf 125905692598437) (lf 125905692598437)) (lf 6644392003) (lf 68725987057741)) (node (node (lf 1450129) (lf 3309887) (lf 1450129) (lf 1450129)) (lf 1417261) (lf 128106595147913) (lf 123710025212113)) (node (node (lf 7896026205551422750854) (lf 13422862408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339638579221) (lf 14027448523) (lf 1117020815994978472)) (node (node (lf 6375612447) (lf 14362484822) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 47834259308566) (lf 15906513073))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 128657088397396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681079912863791333380) (lf 123709890928845)) (node (node (lf 84672462880915) (lf 3260747) (lf 84672462880915) (lf 84672462880915)) (lf 12684992677) (lf 12175328513094859710530) (lf 9445746397715736690848)) (node (node (lf 88520954912905) (lf 16912523388) (lf 88520954912905) (lf 88520954912905)) (lf 12148048020) (lf 12396644407632502259728) (lf 68726792478821)) (node (node (lf 14966841503) (lf 102264782405656) (lf 14966841503) (lf 14966841503)) (lf 12685058221) (lf 136904298930391) (lf 140754200363224))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (node (lf 252227970163589128) (lf 136354475212896) (lf 252227970163589128) (lf 252227970163589128)) (lf 8412670172895966150788) (lf 53332690001951)) (node (node (lf 99516339626131) (lf 3162463) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 5436448843) (lf 59380406698052)) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (lf 12752183462) (lf 5839151171) (lf 130307900350637)) (node (node (lf 1335331) (lf 119858042454056) (lf 1335331) (lf 1335331)) (lf 11732412989545260630046) (lf 8265118743802991411352) (lf 8389492796)))) (node (node (node (node (lf 1335429) (lf 17249050849) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 117659958689846) (lf 55528894308389) (lf 55528894308389)) (lf 1153025970829394080) (lf 53332555817045)) (node (node (lf 1695879) (lf 3309873) (lf 1695879) (lf 1695879)) (lf 102815948431523) (lf 40136939708425) (lf 1008928926440472734)) (node (node (lf 84023517438318590189256710) (lf 1187973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691421747) (lf 15906611405) (lf 7382548518)) (node (node (lf 12684861595) (lf 11275477032) (lf 12684861595) (lf 12684861595)) (lf 34638710399003) (lf 990910679573102740) (lf 16040960233))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 116561655005256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 1812111379) (lf 3227973) (lf 1812111379) (lf 1812111379)) (lf 3288703013) (lf 128107132035209) (lf 123710025113761)) (node (node (lf 31337759301641) (lf 14362386518) (lf 31337759301641) (lf 31337759301641)) (lf 33538930286629) (lf 13893198023) (lf 61030211084331)) (node (node (lf 4228112407) (lf 15033573472) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 119311441649815) (lf 1153052362330144976))) (node (node (node (lf 110512261243017) (lf 3178773) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 123159664394326) (lf 100617059360931) (lf 100617059360931)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 46731190509587) (lf 3211601) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 120410416455883) (lf 6778806339)) (node (node (lf 972865490711134356) (lf 1187975) (lf 972865490711134356) (lf 972865490711134356)) (lf 34638441930791) (lf 14027448521) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 119856968712216) (lf 53328528777241) (lf 53328528777241)) (lf 16980091037) (lf 136903762043033) (lf 140754200363224))) (node (node (node (lf 1679517) (lf 3293473) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 138553766936676) (lf 128104984289447) (lf 128104984289447)) (lf 4899528771) (lf 52232909938719)) (node (node (lf 117108525703317) (lf 3178861) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 5436448837) (lf 130307766132933)) (node (node (lf 120407194820755) (lf 14362402902) (lf 120407194820755) (lf 120407194820755)) (lf 104465886920854) (lf 102157552558725185994768402) (lf 16980484301)) (node (node (lf 6644080675) (lf 136350717116456) (lf 6644080675) (lf 6644080675)) (lf 12819292335) (lf 9150593986187708924056) (lf 17249050845)))) (node (node (node (node (lf 1597575) (lf 2105593) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 128655075131446) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4765294659) (lf 51133398294605)) (node (node (lf 927837191354318982) (lf 3211577) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361715875) (lf 360328107062231048) (lf 53332690051105)) (node (node (lf 100615985504407) (lf 11275378728) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 6376005711) (lf 15638241449)) (node (node (lf 14832378013) (lf 12215001142) (lf 14832378013) (lf 14832378013)) (lf 34638576050203) (lf 990910679573102740) (lf 17248936169))) (node (node (node (lf 188423) (lf 3178765) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 125357748158536) (lf 30239321546787) (lf 30239321546787)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 3422740499) (lf 3162439) (lf 3422740499) (lf 3422740499)) (lf 7315234853) (lf 8560262138234951729288) (lf 123709890961569)) (node (node (lf 252215324504653832) (lf 15033475168) (lf 252215324504653832) (lf 252215324504653832)) (lf 270246767524986900) (lf 16040714439) (lf 61030076801099)) (node (node (lf 10805829783) (lf 15704662122) (lf 10805829783) (lf 10805829783)) (lf 11658617006051033448476) (lf 118761685827734) (lf 1153052362061512880))) (node (node (node (lf 237585) (lf 3162391) (lf 237585) (lf 237585)) (node (lf 819750800901554310) (lf 138552827412566) (lf 819750800901554310) (lf 819750800901554310)) (lf 125908377182403) (lf 9298167940976811278492)) (node (node (lf 46732801155093) (lf 3162451) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 129207314784459) (lf 811043)) (node (node (lf 1269787) (lf 11275395112) (lf 1269787) (lf 1269787)) (lf 30239992635415) (lf 15101206733) (lf 13429720636300764741676)) (node (node (lf 10805829785) (lf 136349643374616) (lf 10805829785) (lf 10805829785)) (lf 1564735) (lf 136903762026697) (lf 2072763))) (node (node (node (lf 385041) (lf 3309861) (lf 385041) (lf 385041)) (lf 1044928033423917192) (lf 5839052867) (lf 6376054815)) (node (node (lf 7822122132367603810436) (lf 3342701) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 7315497029) (lf 129757943210180)) (node (node (lf 2214830107) (lf 15033491552) (lf 2214830107) (lf 2214830107)) (lf 31339772715033) (lf 46734814781461) (lf 9298226494919463764140)) (node (node (lf 6644129827) (lf 109963242962996) (lf 6644129827) (lf 6644129827)) (lf 12819341489) (lf 51133398278171) (lf 141304224522429))))) (node (node (node (node (node (lf 286727) (lf 901182) (lf 286727) (lf 286727)) (node (lf 93469629776035) (lf 125356405981236) (lf 93469629776035) (lf 93469629776035)) (lf 17248542881) (lf 423388948615217178)) (node (node (lf 385055) (lf 3162411) (lf 385055) (lf 385055)) (lf 58827831894059) (lf 118211393167559) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 57349) (lf 47830433718291) (lf 47830433718291)) (lf 11879702697) (lf 14832738507) (lf 7449894983)) (node (node (lf 4093911069) (lf 16643981319) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 414377900465750036) (lf 7449960527))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 117660227125306) (lf 125905692565667) (lf 125905692565667)) (lf 5570617411) (lf 53332555767885)) (node (node (lf 663569) (lf 3277117) (lf 663569) (lf 663569)) (lf 1053944579064430763) (lf 119311039013063) (lf 53332622835744)) (node (node (lf 118209782210711) (lf 12482723845) (lf 118209782210711) (lf 118209782210711)) (lf 92484965266054652776169490) (lf 7449731143) (lf 16712016041)) (node (node (lf 1302559) (lf 14227767313) (lf 1302559) (lf 1302559)) (lf 279255615845777434) (lf 52232641372183) (lf 15906709681))) (node (node (node (lf 1368199) (lf 3326221) (lf 1368199) (lf 1368199)) (node (lf 3154436131) (lf 119860995244116) (lf 3154436131) (lf 3154436131)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 10134659219) (lf 3162443) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 58829979639883) (lf 8302034753247350751392)) (node (node (lf 119307280507029) (lf 16643981317) (lf 119307280507029) (lf 119307280507029)) (lf 103366241058964) (lf 53331750395977) (lf 495454789460115498)) (node (node (lf 14966579355) (lf 92369177608216) (lf 14966579355) (lf 14966579355)) (lf 16980091067) (lf 136903762043093) (lf 6577340466))) (node (node (node (lf 630829) (lf 3195163) (lf 630829) (lf 630829)) (node (lf 2066251531580122365960) (lf 138553095848026) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 7822338331541218279556) (lf 6510338139)) (node (node (lf 86321931657363) (lf 3195229) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 1053955576194228418) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 12482723847) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 279253966913847318) (lf 5704933443) (lf 15906726061)) (node (node (lf 15100813469) (lf 109962437656616) (lf 15100813469) (lf 15100813469)) (lf 4228341791) (lf 136904298930329) (lf 2072701)))) (node (node (node (node (lf 548899) (lf 17249050873) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 102266795671606) (lf 55528894275619) (lf 55528894275619)) (lf 104466222547104) (lf 14967070875)) (node (node (lf 1695889) (lf 3178801) (lf 1695889) (lf 1695889)) (lf 10994736881380318609451) (lf 963883583311200390) (lf 1008928926708973774)) (node (node (lf 47832446984211) (lf 139269) (lf 47832446984211) (lf 47832446984211)) (lf 11879686313) (lf 15906513101) (lf 7382777926)) (node (node (lf 6241624093) (lf 10200743953) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 119311307415701) (lf 16040943823))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 128655343566906) (lf 125906229469349) (lf 125906229469349)) (lf 3615931174303144902723) (lf 68725987057693)) (node (node (lf 1712273) (lf 3350935) (lf 1712273) (lf 1712273)) (lf 3020251173) (lf 128107132035269) (lf 141302345490653)) (node (node (lf 1253401) (lf 14227767301) (lf 1253401) (lf 1253401)) (lf 33538661834789) (lf 14027448519) (lf 1925227)) (node (node (lf 2080595991) (lf 14630469649) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 51682885550102) (lf 17248886993))) (node (node (node (lf 79790579942186610048679940) (lf 3260687) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 96218610196643) (lf 136353669906516) (lf 96218610196643) (lf 96218610196643)) (lf 97926681115941660810297348) (lf 139103322218709)) (node (node (lf 1220629) (lf 3293515) (lf 1220629) (lf 1220629)) (lf 15906218149) (lf 12175328519692063703115) (lf 9445746396616225063072)) (node (node (lf 119307817394325) (lf 139271) (lf 119307817394325) (lf 119307817394325)) (lf 103366241058964) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 8191210140627843104918) (lf 109961363914776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12685058205) (lf 123709622509721) (lf 17181909224))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (node (lf 252227970163572744) (lf 138553498501216) (lf 252227970163572744) (lf 252227970163572744)) (lf 8412670172896167501956) (lf 6510338127)) (node (node (lf 117108525670547) (lf 3277151) (lf 117108525670547) (lf 117108525670547)) (lf 12819243183) (lf 5167996997) (lf 59380406698020)) (node (node (lf 120407194837147) (lf 14227767303) (lf 120407194837147) (lf 120407194837147)) (lf 12752183446) (lf 5839151123) (lf 16980484325)) (node (node (lf 2617548835) (lf 123156577386536) (lf 2617548835) (lf 2617548835)) (lf 12819325111) (lf 9150593986187843240088) (lf 8389361724)))) (node (node (node (node (lf 1597573) (lf 2105597) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 119858981978166) (lf 55528894341157) (lf 55528894341157)) (lf 140750240481440) (lf 53332555817037)) (node (node (lf 1433759) (lf 3195187) (lf 1433759) (lf 1433759)) (lf 129204227498147) (lf 44535120453641) (lf 1004422578034032798)) (node (node (lf 84023517546408279781031942) (lf 10200743941) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959857203) (lf 8707854109071898132676) (lf 60479716769830)) (node (node (lf 14832345243) (lf 12080021521) (lf 14832345243) (lf 14832345243)) (lf 33539064487979) (lf 120960776315028) (lf 17248936173))) (node (node (node (lf 1613957) (lf 3178761) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 117661166649416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 111063963566275) (lf 105181121531399715726983196)) (node (node (lf 3422724115) (lf 3260741) (lf 3422724115) (lf 3422724115)) (lf 4094042157) (lf 8560262142083443769540) (lf 141302345490593)) (node (node (lf 18143619751945) (lf 14630469637) (lf 18143619751945) (lf 18143619751945)) (lf 33538930286613) (lf 14966972619) (lf 59930565173323)) (node (node (lf 6375596055) (lf 15301640209) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 122609976533143) (lf 1153052362330144944))) (node (node (node (lf 6198790635083801870468) (lf 3195157) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 783718705347707014) (lf 125358687682646) (lf 783718705347707014) (lf 783718705347707014)) (lf 125907571876035) (lf 139103053717709)) (node (node (lf 46732801122323) (lf 3244369) (lf 46732801122323) (lf 46732801122323)) (lf 3288719403) (lf 129206509478091) (lf 6778806307)) (node (node (lf 972861642219094152) (lf 10200743943) (lf 972861642219094152) (lf 972861642219094152)) (lf 34638441930775) (lf 15101206735) (lf 68726792429645)) (node (node (lf 10625473221738958618640) (lf 123155503644696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100905971885) (lf 123709622493385) (lf 140754200363224))) (node (node (node (lf 1679533) (lf 3178789) (lf 1679533) (lf 1679533)) (node (lf 792726454291169416) (lf 136355146301546) (lf 792726454291169416) (lf 792726454291169416)) (lf 47834058006599) (lf 6376087631)) (node (node (lf 117110136316053) (lf 3195245) (lf 117110136316053) (lf 117110136316053)) (lf 16040452267) (lf 6241787981) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 14630469639) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 1744981) (lf 16980484269)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 12819292319) (lf 1794139) (lf 16980484317)))) (node (node (node (node (lf 1335443) (lf 17249018081) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 136351656640566) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 1187857) (lf 3227961) (lf 1187857) (lf 1187857)) (lf 129205167055019) (lf 40136872591368) (lf 53332689952801)) (node (node (lf 118208171548823) (lf 12080021509) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 7449747535) (lf 136904835899593)) (node (node (lf 12684861589) (lf 12482723857) (lf 12684861589) (lf 12684861589)) (lf 279256166205636650) (lf 1761367) (lf 16040927441))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 128656283091016) (lf 2751782947) (lf 2751782947)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 5570224147) (lf 3211591) (lf 5570224147) (lf 5570224147)) (lf 7315365933) (lf 8560262142083443769480) (lf 123709890896033)) (node (node (lf 252219172996694024) (lf 15301640197) (lf 252219172996694024) (lf 252219172996694024)) (lf 252230719546621972) (lf 16040845519) (lf 61030076801067)) (node (node (lf 12819112095) (lf 16643981329) (lf 12819112095) (lf 12819112095)) (lf 11658900734477227884572) (lf 999917878962077846) (lf 1153051262549885104))) (node (node (node (lf 368657) (lf 3211543) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3227987) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 120410416439491) (lf 7181459523)) (node (node (lf 50031738724379) (lf 12080021511) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 15101206729) (lf 13429788191944845393964)) (node (node (lf 123705863954585) (lf 138548666662936) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148527) (lf 119311307448473) (lf 1925339))) (node (node (node (lf 647185) (lf 3162407) (lf 647185) (lf 647185)) (lf 1044931881915957384) (lf 5839118407) (lf 105784551419033653416149022)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8781505959783715651750) (lf 7315628109) (lf 129757943210148)) (node (node (lf 1946378261) (lf 15301640199) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 51132995510293) (lf 1957999)) (node (node (lf 3615787041520735256611) (lf 116560312827956) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12819341473) (lf 52232909905947) (lf 139104127525053))))) (node (node (node (node (node (lf 548871) (lf 770110) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (lf 12685025441) (lf 414381199000682522)) (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 58827831861283) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 30238650343447) (lf 1105925) (lf 30238650343447) (lf 30238650343447)) (lf 11879702697) (lf 15906480331) (lf 7449894951)) (node (node (lf 6241394717) (lf 16644104312) (lf 6241394717) (lf 6241394717)) (lf 66524279021593) (lf 50583239688212) (lf 7449960495))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 119859250413626) (lf 125906229436579) (lf 125906229436579)) (lf 6644359235) (lf 68725987057749)) (node (node (lf 1187977) (lf 3162431) (lf 1187977) (lf 1187977)) (lf 1053944578930204834) (lf 128107668906183) (lf 53332488618016)) (node (node (lf 6715326495144419672198) (lf 12483338298) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1482805) (lf 7449862223) (lf 15638012073)) (node (node (lf 2214846487) (lf 14228267092) (lf 2214846487) (lf 2214846487)) (lf 12819341499) (lf 51682885648454) (lf 17248919761))) (node (node (node (lf 1630343) (lf 3162383) (lf 1630343) (lf 1630343)) (node (lf 3691307043) (lf 123159530176596) (lf 3691307043) (lf 3691307043)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 10403094675) (lf 3195211) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 58829979607107) (lf 9445746397716005191840)) (node (node (lf 88520954929289) (lf 16644087928) (lf 88520954929289) (lf 88520954929289)) (lf 12617949348) (lf 12396576851988690042896) (lf 1071986469458493610)) (node (node (lf 12819095703) (lf 98966247473176) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 119311441764505) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3244315) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589156) (lf 125359358771296) (lf 252227970163589156) (lf 252227970163589156)) (lf 8412634141899923931268) (lf 53332690001999)) (node (node (lf 99516071190675) (lf 3277149) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 1053962173398212802) (lf 55531981545509)) (node (node (lf 10404369013426501156891) (lf 12483354682) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 279253416822489110) (lf 5704933395) (lf 139104127639781)) (node (node (lf 15100813465) (lf 116559507521576) (lf 15100813465) (lf 15100813465)) (lf 4228309039) (lf 136903761928345) (lf 68726792364093)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304224751841) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 109963377180726) (lf 29140078370853) (lf 29140078370853)) (lf 140750240579760) (lf 999920078253801626)) (node (node (lf 1302663) (lf 3211569) (lf 1302663) (lf 1302663)) (lf 96218878664867) (lf 1646665) (lf 1008928926708973726)) (node (node (lf 47832447049751) (lf 1187845) (lf 47832447049751) (lf 47832447049751)) (lf 1450157) (lf 14832738501) (lf 7382777894)) (node (node (lf 10805813403) (lf 10201735192) (lf 10805813403) (lf 10805813403)) (lf 34638710399027) (lf 121510330671253) (lf 16040943791))) (node (node (node (lf 1122437) (lf 3293443) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 136351925076026) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 68725718556749)) (node (node (lf 1204243) (lf 3178821) (lf 1204243) (lf 1204243)) (lf 4094009387) (lf 128107668906181) (lf 123710025212065)) (node (node (lf 18143619768341) (lf 14228168788) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 14966989007) (lf 61030211084387)) (node (node (lf 4228112411) (lf 14630920282) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 423386199232135190) (lf 17248886961))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100616656707747) (lf 138552693194836) (lf 100616656707747) (lf 100616656707747)) (lf 97926681115943859833552900) (lf 123709890928797)) (node (node (lf 29138736029715) (lf 3342667) (lf 29138736029715) (lf 29138736029715)) (lf 15906349229) (lf 12175328519692063694914) (lf 827491)) (node (node (lf 720660063086346376) (lf 1187847) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241058964) (lf 14027448525) (lf 59930565189677)) (node (node (lf 1318945) (lf 116558433779736) (lf 1318945) (lf 1318945)) (lf 16980091061) (lf 136903762043081) (lf 17181909208))) (node (node (node (lf 1286277) (lf 3244321) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 128658162139236) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 6510338079)) (node (node (lf 117110136283283) (lf 3318163) (lf 117110136283283) (lf 117110136283283)) (lf 16040468655) (lf 6241755211) (lf 55531914428452)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 12282282134) (lf 6107586627) (lf 15906676941)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (lf 12819325103) (lf 9150562459341049888920) (lf 68726725247036)))) (node (node (node (node (lf 1204359) (lf 17249050849) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 123157516910646) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140750106263712) (lf 68725987057755)) (node (node (lf 1695903) (lf 3309875) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 44535120437257) (lf 1843297)) (node (node (lf 100615582834835) (lf 10201636888) (lf 100615582834835) (lf 100615582834835)) (lf 3557187619) (lf 1695823) (lf 16712016101)) (node (node (lf 10805813397) (lf 12080783412) (lf 10805813397) (lf 10805813397)) (lf 34638576115755) (lf 118761551593620) (lf 16040960209))) (node (node (node (lf 1105927) (lf 3211529) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 119860189937736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1613893) (lf 105181121517887267174711324)) (node (node (lf 5570207763) (lf 3293509) (lf 5570207763) (lf 5570207763)) (lf 7315267629) (lf 7969930299079227113608) (lf 123709890961617)) (node (node (lf 2066179465188917542920) (lf 14630821978) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 33538661720085) (lf 16040714443) (lf 59930565173291)) (node (node (lf 6375858207) (lf 15302008932) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 122060287959238) (lf 1071986469257216176))) (node (node (node (lf 7379382255801213173892) (lf 3227925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819747502366670982) (lf 128657222615126) (lf 819747502366670982) (lf 819747502366670982)) (lf 117111747289283) (lf 139103053717661)) (node (node (lf 29139004497941) (lf 3293521) (lf 29139004497941) (lf 29139004497941)) (lf 3288719399) (lf 120410282221763) (lf 876643)) (node (node (lf 972865490711134344) (lf 10201653272) (lf 972865490711134344) (lf 972865490711134344)) (lf 34638307680295) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 10625756950164884652048) (lf 125354526933016) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100905971869) (lf 136904298930389) (lf 2072811))) (node (node (node (lf 918828892453732484) (lf 3195173) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1044931881915957412) (lf 138554169589866) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5302198343) (lf 6376087583)) (node (node (lf 117110136348821) (lf 3244397) (lf 117110136348821) (lf 117110136348821)) (lf 12819226791) (lf 7315529805) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 14630838362) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 51132995625029) (lf 139104127590605)) (node (node (lf 3422871587) (lf 100067638165556) (lf 3422871587) (lf 3422871587)) (lf 105015911309487) (lf 52233044189259) (lf 16980484285)))) (node (node (node (node (lf 1597587) (lf 2105569) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 138550679928886) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 51133398294557)) (node (node (lf 139273) (lf 3277113) (lf 139273) (lf 139273)) (lf 129205167022243) (lf 43985364631560) (lf 53332555735073)) (node (node (lf 118209782161559) (lf 12080685108) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 6375989323) (lf 136904835899561)) (node (node (lf 14832345237) (lf 12483436602) (lf 14832345237) (lf 14832345237)) (lf 279256166205636634) (lf 52232641470535) (lf 16040927409))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 136352864600136) (lf 30239724216359) (lf 30239724216359)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 3422773267) (lf 3227975) (lf 3422773267) (lf 3422773267)) (lf 11611234469) (lf 8560262142083443753096) (lf 141302345474209)) (node (node (lf 252219172996677640) (lf 15301910628) (lf 252219172996677640) (lf 252219172996677640)) (lf 270245118056103956) (lf 8781650092566125297862) (lf 495455339820105802)) (node (node (lf 14966595743) (lf 16644186232) (lf 14966595743) (lf 14966595743)) (lf 12685107381) (lf 122060220711062) (lf 811091))) (node (node (node (lf 630801) (lf 3227927) (lf 630801) (lf 630801)) (node (lf 31338833174565) (lf 125358956118106) (lf 31338833174565) (lf 31338833174565)) (lf 125907840344261) (lf 9298167940976408625308)) (node (node (lf 83417800140907063963435012) (lf 3277139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228243499) (lf 129206509461699) (lf 7181459491)) (node (node (lf 50031738740763) (lf 12080701492) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913945638) (lf 8265082710607389065360) (lf 15906726117)) (node (node (lf 15100813471) (lf 98967321215016) (lf 15100813471) (lf 15100813471)) (lf 34638576148511) (lf 136903762026649) (lf 1925307))) (node (node (node (lf 253959) (lf 3211559) (lf 253959) (lf 253959)) (lf 1044931881915941000) (lf 98530627489893313900199942) (lf 123710025195735)) (node (node (lf 7822230220957683957892) (lf 3252619) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1450033) (lf 3984911095072614334532) (lf 127558718357668)) (node (node (lf 4093878299) (lf 15301927012) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 50583239802948) (lf 909419)) (node (node (lf 11208532131) (lf 117659824472116) (lf 11208532131) (lf 11208532131)) (lf 17248542909) (lf 50033349713947) (lf 1153060608667254972))))))
set_option maxRecDepth 524288 in
private def p2446446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x302a609c5610b0130460e886a4981f15843e24c0d8cca302e3bf880298131b443764c078cd2200a602c31b152d2f1e05680ab011a022c5e34c03878a267a600c6110b312ffe2b48bba97fb110c3754bfb8ad620825fcc7db13852fde3a587ee97eb1f6434a4bf38c4e1fa25f8c8130ffd2fbe1e7834c97d7090c3884bcd979a264c1098997040e26ec5f589c30e962dba5f6c5650ace2a3a5f5cbcd1326084c4cb8be9840e2f9e1e7834697cb1b443a684470dd52f8e066834a97c31d243de4bdf88f216aa5eec74b0fd52f6e18d87c496df2dbc3f5482592062092548ca91010d2f6608585aa97af08e413a4bd586260d825e9c7450e8213c42644bd181ae0cea5e7c0db16212f3610389bb0da202ac053827504721c3c5e5c77f13752f263bf870e978f1e443dc4bc59076019a5e1c6610d912f0605580a906f210341f6899a977f0eac3f648238ac22eda410c82310412ef61ed83ab08252eee23c85a697731d2c3f44bb781b616025dac0db06752ece3688bb18e962ebe22286ea975b0a0c14386030c0205740b084c709862a3a54ac11f15292eae06d821307020cf2462c90111892ea6218850308d52e9e0ff834a969b156c5a64aeb87a62baa5d2c50d0a121bea5d1c1e50ca61b1a5d0c51300ee194c3bd4b9f8a1e11925ceca670b9629525cdcb9b1472172c51a4b9b8b9e17845294b998a1e11aa5cbc381172b012c09f4b938fb2199453144a58b7212942df4b918376071c20946478c92191a5c7c1e702ad2e362f186ca97170f3c1a44b898b8e16ea5c3c6850d852e16325859097070c44207482b86f220aa5c0c21f16ff093413d4b7d849e0dba5bdc685090a16f25bcc6630d452dde230859a96eb0f845914b7392821d2c49e4b0184720dba57cc5d30f9d126e2e98b6080c3040458089450936042c4908061070e0e1448c891d06da0f6c57c4b71810e0fac42688fd11512dae1168a938e361bf2030c49b02162484084810100c123ae54988e480c300a4013813f00c224341b683db1646075c4358823108e23aa599c6d715fb11e4386449b82022c044a2849b15fa24841c28b6a95fb2c044a28385105700ac0148b5c89372c044a2849b1242040448e836d07b620ac1c3891915f3201456e877f127a2504116871b0ebe1bf2415c49b1242040401480270002241409f81a7022a217c415884b11d52bbe28d8b3291d72d9c577449b923a2bf40138029160225141bf89310202041c09f81cf00c224345b88805100e149c24d893903ae21ac41188eb0cfa2c0c57c4b7187b60f8449283bf08212bf657e8930961b00b40148b0c96df0eac1a34b69877e0d1a57ec91d15fa207c49c4afd804e00a4580894506fe04fc0e781010936201c1ed835d07c224941df8afd0d3b0c44206449b805a00a401386610d3a1a6c2c3892d0b7216fc2e1846f093521464788833810e20cc4284b0182022c04085892110361f3c5b489390bae2d025b6c3b1073d2dae59f8ad312492da6592836c96cf0f6c1b64b6595ba24f2580c93116022d825b1c7c30b052c062e589390b8a24b4016802916012d8640d87ce96bf1c743e84b5d86260cf25adc42f09112d663b7807696af1e244014b558e921faa5a9c4610df52d463b98775032e01da5a7c7730f792d363b787bc96970794596c77316592d2639287cc968f1b3c3864b4588f22d0e367871096832c544964b3f87da0db259ec78b1009126e24d8928967700a4013813e96730bdc04d4b378cea1e144054b358cda1a94599c51d10052cc63308802965f19fc2dc4b2d8eea01da595c7230f951c563bf8714965311742c848639202218a593c08702ca2124432c90310c92c961ed8b238cd2201a590c4d108692c7e3388b1d87b6201a58dc3cf08212c661888414962f19c44034b15805a00a45884b1388c601da588c5610b052c3e22b85908ef31de403b4b0d8c4e161a585c7890cda200a584c20105452c1e2e58abe960b17143e74b03805a00a45624b018b0e184c31389350fb2252257fc665100d2bf648c802b004e09a257dc68b0b7d2bbe4868905100e20142938aee95f324b42e085b915ef19844034af58622105a579c80515e32124577c78b010d2bb6188827c95d70f4403b4ae990221f3a573c78910092b9636b877f0e192b8e116827695c30efc56f4add8d9e2b7256fc22d068d2b76016802b0ddd2b6e30b87ec95b311dc3864ad78d9e1bba440c8ff11012b5640887cc95a70c54568c02b00520cf2567c71908c212fa566c81b0f9922fe47f88be95971b5c3e24ac988f21272563c47d0b4d2b162b185829587170c2dd4ac1879e105a55fc8190f952af618a83b106712aee189837506792ae622286ee956f1b3c3764ab58bca1f3a559c4630b1a0d341e683cb00ed2ac62b187c4955f17142dc4aad8dfe1bf4288877100ed2aae37f86fd0a221192553c53b154d2aa6368874b0e7d2a9e17d809a954b1b443a24aa393aa036c5014aa1819a160254fc2070e012a76066833c953710fc3754a9982160d8254bc24306bd2a3600782151519191e3238076952b17442dd4a93920621b2548c849104f019c413883c904320840074a8f801e2a360338821120220ea545c84712022342544c3e110092a1e2228a38950b091c1248a83801e021c412890310912a06424808694ff11bc3884a7d823e16ea53dc0f50b2d) (q (ReplayFast.packedGroup 6 0x105a69ac53d0a5e1eea699c7b50a621ef2698c053097934be1bb8a989a5b014c0ac4d25845609fa424c18f082120f66948785010e2124481883d1a4a1d4c3a880669a57115421a4d1b88be1c0a675c5691485335e2ad86c897c3033c09c48b18ec61d9403b483b9076335c5088cdf149a2f844b789a7125e22c45238311081e10541d583bf078a0f0c1e081e713fa293c03b805706260de42ad87eb067233ac3a482070e361ee413a8a490efa08e4372870e9a0f062c3f648b199be293441d8cd714222f8451989a5125a25b44d3892f0622103c20a83ab077e0f141e183c1039e27f4527807706260de445883390fd613a415d8d211a52201459a8d1a993f327c04342c385860a8a667c479199d331e15c8ab69077207c523883b0ff6331a423c2bb067120ee66b8a1119be293440f8a47102a293c5f08a331a420c444d2892d12da341c4fe831306f2348c69488b1039e10341d587eb0fda0cec19c862b0d3e0aec033883b1082240447e884710e2021c0ea8525026a127a458cd2906260de4691877d1a4209744d2892d12da2cd40438849108e240c480883d116220d469287491a56292438d87b70a821a9435388010c561f9c2278361067604c4026444f893e128420d844e9a571d543ab80669a5318b4693c3b90fd934963f587e907720edc31580669a470b9c172835e9a430fa468fc66f100d341e5708a491a0e1d2c6654d079a0e291a68ec0d707720cea68dc3e7152134660c5833a9087019c47788429a2f19c468ac5690b4d344e30b8a449a231b043de4d0f8f6a14343dd4d0d8626042c1bb83629a1704041b14d098c561fa2683c7e90c2e331a682c4250e19340e0f284129a031b3c5244825904a003a45bc8ef116d33fe080846f0b7922ce47f88b299fb0b6416b835e99f70eac67cc0cd067533ae2078ceb04fd33de48188b099eb014c0a74cf38c2e1fa2678c10b139d33be12386db0e1d2f864d3892f19de0c44393840f07560f141e183c1149e01dc2ac8be10fd533be40f8a470fc21f7c5228ced981a292a545c5471516021a675c3ab040e0ce2674c3ab081d339e21b86ee99cb06e40c781e899c7073c3524ce180a6079c2f18156999f333c3864cdf90362d2238fc71f0f9933761d587ea99b71c943e847d384e61052394c7290fa5336624385b699af0dac11c8ccd0e1e1b5c6654cd589be10d2669c6d7149533462b48a44999f1efc2d54ccd8efe332e3ef8a4a9993207c2ae87ba998f1f845224cc588be1bea661c10106e12d663b88b589177240445d4cc18fae292a65fc31b07c20e7a65ec4790b5932363168c8d0fd932ee1f4867b100d32e629d87b6996f195c32a8076996b1944329807699670d2c1a3819d01f532c61fa811b06d92aae5558caf806a1bfa656c6cf175d32ae11086fc9673011459c4ca9806200d42cb4ca78ac63072652c5cf1655328e18a8313141932862e28594993f24044234c9d8862139264dc031006a166264cc0870222213447e8860992f0c5419c4c9584721c42615c0ad014e11bc6154c938efe2a22648c5c516c131fe62689c30c221fb41d58069015602a420683db18fd323e3ee879098cb0f6c6324c8d830a1a8a645c6d70efe30ba644c7e1133d31fe402877f18fd2ef65de8804990f036c2c34c7f8fba26ea639c3db100931363ec8068978f02b40538953011a12f425f8453091901b62db846f0e1901a603680690fae1fd45e347f3815602a463946ad815a02ac3be87b90ec22f2a036c7f300d31ab435480ad015201a40368c7f0cb530ce6268c33133532161ff834699071df44024c8187b60daa63fc81f0d9531f621b857e98d302b40558c6898e31c645a947fb8cca200a356c9af00d201b43fd86b90d5a26ac2e085cd134e31c432e4c7b8fae1e42638c98f0ac618445db8c7098f311e45a346ad935e19c43564c778e321ef263ac35d0e25212e425808698e70f6c20a4c719582265a356c7fb0d721ab2637c101029d1fee4d7806900da196c3fd89b298db1c6c4c94c6b810e213447e887103a91fee33287fa8ffb1df43dc47fb8ffa1fec05580a9100e0f6c20647fd815a02ac0548803100e1df41ed87fd0f7131a63b687b898cf0f844034c6582020d82631c6110fd9318608085ac98bf15a460f4c5d8e921bf262dc3b10fd931663a487e898af1c6436789b698ab1fa43be8c538e921ee2628c3db189f0eac2064c4d8152029c1bc837f132e263c2e38c4981ea0562356c0ab01522c7420a46a98d52270c3308611015a02ac046808910061fa43be87490f721ab46244c4b87da267a624c60b0d211aa6354808d0112190c3268690988b03346224c47823e2e22622c4370b2d310e1098ab68d5301b403486a90c161962620c445187a1ee261fc77d100530f63a486ea9877173c3e84c39840e30d606d833c985f090c3874c2984260ce2354cc290cfe26bc4d385630d5230bc61a89971872266c18987c50dae1f5c4dd4c398c2230dc5db898e986f02a40538c30986702a40538385186530d63568ac1185d30ce4c78c31823e055a560c0ab01522b02617cc2900da01a432f867f0cb930b62b08bba985712dc23c89a298530234044860b0d291ff63fe8412984f03346094c25877e0fe2611c213068130861098ad6983f042c2d44c1d888a15fa60dc77d0f6d30661d58338982f15842bf4c158cd2) (ReplayFast.packedGroup 6 0x1a7c413813d041e366a6f8c6a10c2a113a6f7cb051b5d37b626588c5178937ae2c880cd0de60cec6f4c3ab0ffd379e5d6839c9bcb302c5254de381b6378630985809bbf1c5c3e64ddd8fae376e6058a689bb30f841b04dd78fae302c4f84dd58a821df43d94dd38fae28f26d7cd691b5e29945058a5b0e0b15a418a87050f8936be6d78dd19406373e50087d7181a281a6e4c20f178936be6b48dc91b5d37363bf8a569b9335a43828dc89b97116c21a470590061efc38285a69b930c543e285691b55371e3eb8dc58efe29826d9cdb31005370e36b8a6e9b831dfc5374dbf8dda2a043a688269b7b201c40187850e9a1d3c1d78dbb87ca36e61f18a909b6f0c546dac5690f8936ce3bf8db18fae29d26d7c7d71b5b302c52b4dab8fae302c5304da981c220b442c4da78e921bb26d2cc0b140d368e080836c9b4305845474d9f8bbe1f3a6cec7d713b1366e18a86190c2a2f141d6833f192e02c41c080e09b3313f45e24d978702325a6cac0a501421a926c9c6d10f8936465338a550cc6297a4d7c9af0036005c00c88e09b0324d44ba89ad13d6298c10983831b01003e225800f1171363e18a87c49ae735cc0b14d8d8e9e255a6c5c85f109536262b18d7a9b0f075441888709197075426588cb10e1361618a8d7a9b071f5c5304d81862a1f1419e8c970da61b5406e80d5075a20845e28d7f8c4a35f6223857e9af71b3c3e24d7992aa26344ea817b13a535de43581d482f7158c30986a10d462bbc420887103aa05ec3014d758756325a6b9c865150135c62b485a89adf1a8c59a8625152135b66b6837d070627da6b6c9df06f227826b4cd6914ba35ae3388a529ad319943348a5097272e4c5354d6786360d7a6b2ca6b0c2e298a6b1c52f0a7212f26b0c0f7079a0d226afc10b0b5935766ae89e1070e27226aec37f06fa27126adca1b0e9628626acc387009609b26abc1bf03d135565ac80771aa7118c3804d5185ea0be41024d4f943a319c5174d4d808e010c2dd44e78a6a139a6a5c53909192f2636b8bc89a9329a430b8a609a8f1b3c3a586ea9a8b240c47a8d438da21baa657c033195d1a3e019803106951a3634780970d192d7e0e481289317117425b498788a612da4c1c0a700b125ce4e9810b1429256e4ad89730fd125fe4bd865b0b2125ee2cb819f0b2125de091836c92e71fac1d88a030c2e28024b3c01d12cd25be03981748b471b3c12187c50e22168c1b1496b84262af24b3c0ef12c70d2c1a482cb0465256e4ad87e892bf176c5af495b9452185c513495784222ada011c9330045254e497895a92a3248c4ab49139296254a485c93b12a1241e4a389069207250c48149019256240247fc91f11fd23f648b88fc91eb24fc47a48ef923623ba472c92711c9238649b88e08137244c04d48df9226237a46ec91111b901060178040806f242401b48ad804a22b202cc02f00b10156017805480af00bc02b404f813e013a026c09f0099014604f8050809f00e4027404d80720132028c03900a1026e485809a8037006c04d40198032026a00bc0170135008e4b9802292b725bc011495792c6008a4a9c98b004525464bd8022920f261c01149039306008a480c96b004523fe4af802291fb255c01148f592fe008a477c95b004523964b3802291c325dc01148df92a6008a46ec951004502460488022811f023c0114047808e008a022c045004501060208022806f00dc01148ad920e008a049c0930045010e021802280cf22b4033400f915a003a043c8ef010d20be477882e91af23bc46b48cd91de2332439c8ef10e5210647e8840906323f4418482d91fa20b2465c8fd1195230647e88c0916b23f445a484d91fe2132414c8ff1051227647f889c90f323fc43c485f91fe217a42bc8ff10ad20e647f8838864b240c19248db920623d2463c90311c9229e48188c6910f240c4434877920621da42ac90310a922564808894912f240445348859202221243ec90110f9216e480885a8ae7237c2b9489591b615ca427c8e10ae5213646e8572864b22541924845912e0c92043c84f010d2106426808680cf2114033483f907e019a418c84100cd003e418800e905f20bc007482d905a003a414c829001d35063688ab0956700d45594a85807a2a1238ac6d70e292e8e40b8ba2822700ec089430181460c020eac0a103a9075e05081d681c300a407040e38052038a10dc02b0435085e0158216843300ac10c411580760452088c03b0221092e01e824a88ff00fc23f444b805a112a224c02d08911136016844c809f009c027404d804e01322a4c0a50a91151e05285468a9702942a54051804e014206fc02901bd30ee38e8c3a9a7f20445604b5b808e2d6a5cfc035173d2e6601a8b98891b011c246448b808e122a244c047091111a601a846880b3010402c455f815a157a07cc03101f103f601880fc81f700c407d40ff806203fa02ac04100a9015e020805683d302a40f44aa7808e2a9a093c043024d04a6021812884b3011412c412b808604aa232c03508c908de019823684af011412b425b808a096a12ac04504a911ae01a846a88cf00d4233446d806a11b211ac033046908ce0198232846300cc1184ce58152339264ec50319392ea601a8ba89a7b19c44054d3b80a6055a69cc6c90d86079c2f74ccd83ca105a41dc83b07b633344024d3783c2))) (q (ReplayFast.packedGroup 6 0x395e64f8a81178a371c22385869cab386c40188050cde19b41f18e53993e212c5408bc51b8e10f44148e518ace03542c0443d8aca10f42bf4d8b86c2348c6c581129c9f10dc3804e4d90d621b464f8dc71c972bbc350449189221a92724ca5715f22762723c6d114ad391622285869c8724cc57c89169c831b4471fc2130dd938f62b085a89c370c541d780dd067536e60038db90fb2386a0dfc1bf082538b600d80170089386e71c8d058cd219b433786611c36341270cc04b04d5341652d89f514f2293c1c18d810bea25244e08989062a201454483e3143e2a0470989dd1c320ce419d8209019e035c71688250dba34143e24135826a09aa70cc9c1131220141f18a8113ea29e46c08949075e0e444138e190dae38ee3a084f10e8938e670d88029c6f2d5c5404e2d90ca221c14583a30166059270dc77f1c331f7453b4e15809612826f9c6d10e9a1d026eec2130d9e310c3c58e2c9b7f1b443c38dbe9ba3084c64b4dbd84261bc26dcc0070fb2293c6dc8669160a296a6dccdb91bbe29ca6dcca4f13ea36e41c08d9f13b936e64fa8a4f1b72296c6cf89dd0f9e176c520804b16460f6c1098d75081e0bfc13646379292270435186a509ea019c47486369b731f1c70d8e18964f0b845934daf9812292a003c0071ba2282a6bcc44513f5001e0038a6d13da29744d8893912f238546ee48cb8db21b6c54148958ac615fc3018601100e200c0af84ed0a4236e2275c4370b05001e44a8daf1b7a35e400386650cde19b4522893512ea26b453288cb14be38dc540884b193e21ac44684eb1b02371c5db857f0b02037441384f31c15371e3148625104d36061c18cc1862a37ca275c839148a26b44ba893507060c543df85650ace20a4104833d192e037406d8579075a075441386a70a8215142758a37009e0c0438c82650fae37fc0fa8a610efa1d12003ccc11006001c6e38a6491970e0c3e38315042636042bdc33d02f71efc2bd86ee800f201c1f183e51b2a200c18a85630c2638a40bd87c50c0215fc2c086a3000e020c39d84ed01ba232a660ccc1149d35e66bc8a4f14ca29e47148dab95f227726bccd790cca19bc3368a45126a25d44d68a631c6e2a0464f8af913a636ac5db80db070218a43128bc5075a083c1a04dab8cca15942b38975126a20941048daa9c6f0f8c40287871b0538d6104820f17d938ce2dc8e31820204e26d5c315070230d26bccdab100e0f6c1c68d79149a353c7148df513b535e640383e307ca330471487cf0ba635e2714c6131c4b158c5db4cc190061dfc6604e1f8aca159c4104dbd93ea27ac3328dd69b67047c0a948959b5e36cc44a897914da24e44d889ed14ba299c5018213062a2c145358383192e0ebc1d687d714d21b446de8c450dda19d433b85c70b861d344ea8a39107e2f146ac8e1f05ae327a6e7c77f1009225644a8dcf1415388670787c51c0b15c44144d9b87c2301244acdb31b5e22547028e191c4a38841098383062a0ce44038c6707b60f941f183931c5229946cd8e2a9c5f084c3678c4316ae38b63778a8109f6209a6cdc9c113120e0c18a833907562b4c2ba85c70b862774520804b1ab20bfc20981cf166a1a943518a81193e15146cd4e2b867a03342ca8c450c221efc3014e2984260e0c19c83ab067a167471485c70b8636546e98d9d00963564067826905fe00f420981cf166a04f4425885f022938a619e80cd0b2a311430887bf0c06360a713c75d00ce23ea712ca731c471f5c5374e218cca360c5324e199c322c146d84e05912a38144fa4895912a30344f54e1f8da20c543e28e0f0ae220a41068e1d850e07f244acdb3112a36ba70dc949138226246de8e19960a29e26dec2130da20e0c3768dbd192d225644a8c0b0cca2c145314e178b8a1f2a44ac3150aea16741c18c0b0cca297c49a89ad0da2084c3e286ed0dde0ce419e80b70e9a1d3c20f83af112a2f12622c6ef188a0cf26f7c0cd0b2d36ce6d98def12f229b449c89b113da29745018e158fae19d433b8e0914d1384e2e38e11823e16e26f7cdb30cc237bc6d786650cde19b44f58a0114ca298c3eb8a611c22170c036c77f0dae01b2708c7d714c20e0c51b8315135a25d449a877f0dae2f2438687c5048208f42378473109620a405e80b70b6e0cf42e382610276274a707c6dd1c1b15bc3e24e0b83aa1a9a704c3150dae1f142b8856f1bf61c3c3c1884b10520a1c10481fc9bf7090411e8a829be30c3c2a087b89b93171c2c84db39b6637745364db39bde36bc6d98a0b131227044fa8a7918ce287c403880316ae0f6c1f283e30efa1dfc64f8a8114ee1d7c638875f1292270453286e10aea29046e48df513b937264578383009637c42a085450f72366c17f86a31b9235626d9cdcf1b6637ea703c6151bd537ee401877d0eda31a43d987b5061e32bc6fd4deb8a8a1a826d9c80710062d5c1ed83e507c61df43bf87191b66374c6f58e058fae27c26f5c38315a631a418a8e05195237ac3088cb70ff21a8c18781cf082538166ca876d0dc215d42e387d71b3a29844c0804b1096327c54088b31be215042a287b91b360bfc351826d1b93074c6e44e03840e1bf2700c6ff0df60b341184dff8eda1eca6fecba50abd37ee65b8ba515d61ffa6f5cdeb0b2937e62c887ff1bef118c5754df5823e0db26f9c3ad041e0ce26cdc8550c32) (q (ReplayFast.packedGroup 6 0x241a67cc6691d6e328650e8ebd13b52cee76585f51d52201c62d8611062a0ec43348b3b15a23b244d48cf919413b2669483151d9200ec1b089609677316c34d86690cc22cec766809f1352384c5578ed3931a3b46080813c9d9b316c33783b1198218ac69483151d9220c4001886902ca0e7a754cecd0bea316c3088ea91d6a2514767c82b12413b362fa8c5b0c223aa44038c5b0cc219a434d8eb516772cec4988e1312293b2e7608ecb0702273c57c8b2314853b2e4b689a5125a34a44038ec98cda19bc62d862b1982209c5408805062a0ec4170839c9d83269449685f5149a0e0c75ac3150762316c694839f100e18ac3378e909c6f39f400383e507c638dc4f38eb513e61f343e785c513d234a44ac89911d923b045404deb8c5637aa760c91913220ec462d87eb0c563b044134ec98cd22d5a760c7570e2e27ba75ac5f517c20e141f083e307ca279c758c9e1138a3a2440189591232264441e87dd13e13abe29281118b5a169c05e81109d1319843348e1313d12f864ac891913220f8c1f2831507623a2462d8d290fd6325c19d862b0576033c5f08831178a210c4018869110a23e441e81650eb60e8c106828a9d13256448c89910762316c69487eb192e18ac15d8d869c6f39f40038eaf1d8238dc1c08eb10f9e1f342ef8eb50cd224544c683e307ca0ec462d8d290fd618ac76488271d113b263ab871713ad38de7578381139e2be471b8a429d8f02c42b685a89b0f209c6c38a809c6f19a44d2892d1d620f8c1f283b118b634a43f5862b1c6e1d5c6ef8a489d8b03342ca4ec38efe29d2760c0071cfa3abc751c38307023a8c5264ebf8a861a92751c3e1143a276c75e89bd130a25141f183e51d453af633086691c262962757ce8b1d5e26943e785c51d7726a475cc6691b293ade3e78eb58b8a177c4e84d878cda10f4577862b1b0e1a92759c73705153abe2fa8eae9cdf00a4013806102752f861f183e107ca0c5433686690d3621045408b3b10d2218441382b1074605947378be09d6325b46cf89549d5f316c315861107621fac69483e307ca0c545688c9719820cec74b8e9104122f14066896d07462214650828b12e21ccc6034ead88c21c0a755c11f02a93a2e62d86111d163aa618a83b1134a37444da8ea7813e029419d80cd0b3210dc2308ea589422682745c31515a23a2c62d862b07621fac69483e307ca17d418a8ea50076001401c8cc11d2204f442183a30d36222c401873305153a962fa8e969d47200c41e8e929c6f209c71b4e9798b618ac69483e307ca0c541d88c9719823a44104882710860e8c540888b0cda0a2c41e88029d17316c3158d291d2e3a2c4aa89151d370f8c1f28e9a9d2f0c543348ea315a23a5a751c03f007616b274bcc5b0c5634a474b4ea188c2164274fcc9719823a761048a8e9d2f19a41f183e51d2d3a2e62d862b1a520f8c1f28e8b126225c474dccc1104e2a043368e889d170f841ed8e9b1d1637d44b04e9b9bea248274cc45b0b213a4618a8cc1067620c4059886902c93a2e62d861107c20c541d88e9107ca0f8c6948c5b0c563a2c74bce891d2b33044134e938fba29d2748ca110b8e3a3e67c85949d1b002400685729d1321b47448a809d170f8c1f286610cda384c5408a4d1b02209a744caef03aa1a92743c1a90d4539f60038e7d1c963a1618a83b10fd60e7440287330fba29a239ec73d051539f600383e507c639f472589ed1d0a0e044ea8af90762377c5338c5b0c5e18c452989b1127225e43f58757178a3a0464f4e8593da377c4b58a66958f19e45634e838a4a169a740c67916ad39fe3ab8755151d39f673e8e4b13d939f61f183e50bea392c4bc8939136229ac73dc383062a0ec462d87eb1b02325c70d833b09fa082406a8579178a20fc41487c510c6221436e816505160e8a73bc11f06e216fc11c846f0e25392e3138c5a887b19b47254265993e10f45404007800e099473b4e798da2281a069cc9f1502371c73885810afe111c21f8bc501a6209273bc7d9141539d664f8a811b8e39d473885809ceb0364068843d978a10f44124e73914e2a02733c6d50da6209272cc6691c79099600382650fb229b26dcc77f14d109960038db91cce27d41328e5913b939c62b28567104939be05c81149cdb036c18a833c9cb3036c1c089491382262418a85f51c36330419e82091cb139ae10182a084cb27d4132838314f20c5457c87cd14b6158438b8d7b14e539a6222858284cb17d44fa812d129227044c48e55192e25244e08cc1131204b472a8e6507c60f9470d8d6f0cda2a046e38c9f178a20d472983db062a0eac73487c5081e07e417f82650afe11040274e559982386c1048af11caa0f941f188011add39a62b08a5b0f7e330470d812d129227044c483151cca0f6c1f283e107c60e446b78a1f0cda047c7298371047207f2733c7d9000d39363678ab89adf39340ea8d6e9ccb0c5419e80db01aa330470d8ad1100a201c337866d1cbe394c64f8a81106a21ac4468bc510ca371c0ea81650d4e0e942a281f5009e0c041324e63813e028c1364e61888a15fc3df8ab89cbf0b6c17282669cbb0b845484e599caa2bc440083e507c62d5c7294af1900e19b433788051c36082401583151cb2083c0158dc715e139667288e590aca15fc72dc4210f893966416882910d2212c0b282e10749) (ReplayFast.packedGroup 6 0x39725f0c08117c20e0c67c8e4b13cd33e65f0838301023b941c18e89070a0de440383e307ca3ac25f0c0811a0a3b944ac8919132217d45f0880715ce19bc6948cf89a0b02047258d051aee2bfc7608a449aef3b7c7258e8a9a0b020468286651c723a5c6bb4e398aea3a2c7544d058aea201c7458ee08e0b18643824b3b94ea1b445384081810236fc536497f80962e5c09e80cf02291c160ae86028307180c27786088103001c59d8d0518ce02042ba8dbf131227044a489f5143e1c144ee897f1c26296c74d818292ff27746338a1f13ea201c1ed8f0d13ba319c50f880707b615d42fa81831bea296a31bc77f14ed060e1c189c11312201c1f183e51006319c6c081830c6e0754435885b1d5e327a382cdbf13ea34140408e3914ca1c1452d8a6507062f446c089491382262440383e307ca2d5c7178efb14e6209c2748e071482170c230897e9e1f012c24e4ad38f0a2b4a786cdf50d193a6e1c1880707c60f940c18e9b0c2a1a8c21e8c6a9e171a9427a86a29e0b012c7764427820a20942b587c5084e169a781c25306d539960c880c701f1060e40383e307ca0c541d78b2703060cea72ac5c30b7134160408dbf0cca29942ba8d049b8f090c1354dbf902a001a6b7c0e106792c9e18a8d6e95a7084c6df4081800e020440a8a6c87430c5419d839f073a03540d88b268103001c04083a11e1e3c2c7868e291b8e298a1d0c665102a2992040c007074202047878ad31e0a2cec6e3c80707c60f946ca8b571e212b4e5698f0c9adf0ebc68c4ad38c522cec40383e307ca0e0c6c08ad31b2a35ba040c0810fb227d2578c3a5073e0abc1708dc7150102065788f0d07021a6c06d8081013e04fa040c5f501023c1a578cf050bea2bc472a89bd1e32266272acb3b0cda0c541c18d8115a6371c72a83e112c23bea578c6990cd219847838af1013e26344d4811f0b7216fc2e8846f093e26826a7c4330a661222578c66d0bea0e0c6c08ad31b8e3c0c77d87d913110e86003838d07422bc46338d4f13c228444cc8f151cc92bc618a866f0cda19a45788991123225644f989e713c235b41f08a891ca2362c6b38d2301b62edc540833d03da39c2578caf11e250206336866f1e220f8c0404f139e2629345088f198706366a789cf090bea2cec18a8f131cab395401d803d06ce258272ac38315a63952789c3e1102a287a1d0c00707423c4c7878f159e1a201c1f183e51e2a2cea78bc20906793c56784843d1e213c4e7878af195e23c125e8c315075e2f42578c5f51e123c4c59d808181b60e04336866f062a3c440408af106793c4e1f1866d0cde3c1c788c0db07020c546c08ad3067a082473a803b007204ea1d0c00707423c3e40a89f48743001c1d08f0b9e163c3640a8a4e9e17365459d8e65900e0f8c1f283831b023c045698d6f9cca35ba1d0c3a11e0b1f6452743a1800e0e847828f09814a02843534f078fb229e2782c5f516763c0e1c18ad31caa399640a89889cab0e0c72a8e649e030e0c70d4eff87b637d259dc81514f10e8633483a1102a296a1d0c3db1bea20544ee4007800e2cec1d08a031402199430b899512ba24743f683b51dd53bf61d987eb05620e7277dc3e507c62a02776caef0a4a127a6ecc31b1bb10e8659d8007132a257448e8a030742201c64683e507c63bac3158b571dd93bae40383e307ca1fb43f486a1087a0ecc27b8a90874317d44ca895d123a19bc3368eeb0c5618b477c88050f162a04432882707661fac158839d07420c8c0b24ef9932a257448e83e31ddb3be45404eeb8cda19bc4ca895d123a1fb43f483b3076a3bac77688049dd719b4337899512ba24741f18eea9df3209c773c3b30fd61d4c7734ef787c22a5a77ac3b30fd93bce280855e9de31fb43f483b3076a382a777c997002e006c00c88fe9ddb1e2c775ca81104e1d44773c7dd140d2bce4138af29dbb1c8c3e64eb584221d5c55b41358c4e2a0464f8e75104e2234004800d09ee13ec18086a70b0e37ec09a4e0b887a327c6c3886b09ee382a59dcb3b000e3b9c75a838107062cec0038edd14ba29ac4ea8d9f1cfa291a76eceb507022cec0038edf1dd63b746cf89d29dd73ad41c1800716763ba2689c6271a253ba66b28c5a9d6b2cec0038eb51dcf27b4772cedd13d53ad659d80071d6a256e4ad8a5d1dc70ec418a8c5b0bf30e7c2fc88069cfb187462d495b8762325c1048315067633046e88a5d136224e44bc838d12b6316c27e86231086222c47c8e7d1d3e383c3ad4eb59676001c7708aff1aef24d44d68eb48307365421e86a3193e060c6bb4ee19dba3a5e4d68975126a3a5a76fce4b148a3b7630b8c5a835b06b405c81649db711e424f4ed985c60b641354ed78a8611d424f4ed5836606a409e4667836e199c5404ecb835e3a4273ec0b3016e0e8c3e282df1d652cee73e85f5000e2cec4f68a471d960e0c1c08a6b1d9b367c4ea4ecb948e26c449c8e5d14d6367c4ea8ebd862a0ec462d87eb09fa330468e88e78c6620c44734e5d876226c449c831518b61fac68c8e3789fa18cc4748d8100cd2cee73e80071c6e2cec4f38e5d1d7a201a764c01911dd3af633489e91d122c144f94e899ada0e1474489c49cbb201c336866f1a52256448c899119f30ec462d87eb0c560c5464b839d100a0aec72e4b3b9d962cec1ba8383070233e44034eb78032)))) (q (q (ReplayFast.packedGroup 6 0x374418a833b100603343be8f351296270c5398055103e1cec2ca85971482193c3258437009612845ac8df100ed1d6618787b88e77157456744278ad216a42d384270a4a3bea226c3db062a0eac27f863508991cbe4098f410d521ffc3b68b2d0b2a03cc4eb463587062b4227fc909129e26244b688130c9a1ffc5968595099f065c20987ab0d991136226880307260eb41d78383062a133c3c48efb1b7621540c185710ade038478b8824899f0f6c1d5844d0a96200c5ab84cf0efe0f8c1f283ad075e0eac71784fe8a97293c4e788131e89133e1d683e307ca0ebc1f08c0b108221847a18e2f099e11e408844ff87c213fc2478f431306287c52d8f3d13b913fe7628f7b09fd11361c88393075a0ebc1f28315089a2d5c77d8dbb03061efc2b8856f104a08246fd81fc8a3b15a42d386090c0614942778dba889b200c1d683af07c60f9434b851d1d8a1e2477d8dbb1066210467b88a7118e236c46c886110e218d40eb8f7f10060eb41c183e107ca0c5434b844c89ff133c40987ff0fb21db452f44cf94ca29cc7788a40889b0cf41098b970272152c08a800b017a11343e284cf0e5e1cec27f44cf8eb2133c27f4f2b8602099a471c85d10da04540eb81388a3b0eb41d7838307c60f9418a86970a3a3bec420887103ae238c0668f7d1d89238e19e81390412109a28ec8030f0a147429085251e0a16b42d381050ad6238c762cf2b149d238e1c1869711c63b1419e8f7f819a3df62ca8f7b8c9a18e45324ec58412084c414882111ee20fc4578759089a13fa471c6110c6a238c41082091d893de633889e89eef07bc156828a9eeb07cc10c4f7381b604ea744ce8914a13dc647386751b751cce1ce873310093dbe62d83b10fd613f41c18b2707ca0f8c6dd86751cf638da6d9c1e71b6522561f183e51b023c0473d861d11293db6318862f1b753dae31086231b753da63ee8a629ecf0ec418a833b019a3d962ca8f638c22316a7b0c1e70d8d3d7e2b089e69ebb128c21784669eaf3d5c5404f5b8c7216527acc18703ad2146428867c9eaf399c3e24f55903a1f3a7a9ca6f13b22eac5254f5181b611145884f4f90da075a7a6c6870d0a38b27a5c437019a160a790c039007a25f410982689bf319846fc831515a21a5c3eb8f43147a26044dc8a4b0cea19dc70d8f209bf319346fc80a9015a1b226fcc7d714ae250c2e08df917461de63bb87789e93398c10989b49e8f273c7a2c1e708213d0e3eb87d914c137e63268df89e77110424c46a98d523cea7a0c031006a24bc326859a8d5302a405686a90d993cfe0eb897e9e7b079c2e68c309e7702a405686ca9e731f6449b4f378baa3cd632685949e6700fc01d85aa9e631f644d64f2f906a013a796c4f31b753b16762833c9e571f645224f2984da09a416b83009e4f158c5654f2580ce2362791c6cf14e13c864208a8111da19f42b188271e3f110478ec61b0afd3c6e2e68e109e332bbc291849e9df31754778c6391d41001e003881b02693b9e38687bf0b4d39de3168e75876a1fb234ccc8d1bd62f1209acdbf0102280c4ef8a091cea39dc330866f0cda19a44ff813513f62014773866913fe19b43378661132a257448e877f0f162a0464f88db111a3be434c89c71c2627f43138ef08d330e1c0258d5904d61c2c24e849f09e61a643f687e907661ba43ad4f1185b60b9413541359412280c4ef8805026a3b9e4fb8d6d180904d63be899512ba24744ef877f0f16281c77389fd0c4e1fb43f483b3076a382c1c381349dcf170c2db85b909061214091812511fe3bbc129830907e60a6c17e4e77900e39d6504899512ba247450189df07ca0f8c77386610cda19a44008efb193e27fc43b888d1cee271c1c38e7513f6012c77c8d5904d63b9478886cf04360ecc78ac2bb0fd53c46025870d08de11cc2df8dfb02020c8c09d80b70f893be618082b71deb0ecc3f54e7593be26544ae891d1dca3be44fe86271dea39d277cc5c30b6e11bc38686cf0dae281450387190ebe2d4a773c3e307ca26544ae891d1406277c7888c8d1dd637ac30b8a011df23b9c6c34ef9923a26544ae8c8d1dd6185c5008deb10060f947828ef89e23200c4fd8f1114053c4e135826905660c02788c99512ba24746468eeb0c56189c4fe87891b760ecc3f587490eae31c45024f0d8ea61faa578c31b06c2362c2b380b101722bc42c04e778cc20f6c1f088011cee27da774c5d11c2136fe0408dbf14153b9636d823d0e1d3b86218850308cd3b7e41c883e9d970cf42c382071c9d3b1e2b1857e9d2b11c474a485b90b6208423881109b533b1c6d44ec188c23ac2759c0cd0b313ac62e185909d5f171c2ca4ea98db21f12751c8b3089107ee0fd8eb29c73210c44583b1062a38e274dc381176938e655e8ecb1c713a5e23085969d2b15ac2d34e8b96b6165a744c7dd14ad3a16014802b067d397670989a89c730e8c104828a9aef0ec462d8d290fd618ac3ab8bc49a0b15842d34ca188f2296a4adc38117a23a52040c0811036001a272c53309c90206040895b194229347258a6a9943256c0408ca11dd133e63af86fa9943256c04089f319f20dd41c08a6b1942201c2ba8ea299f329ac67c8e4b149933e653589f31c723ba25f0c8251df5256e0408be112f224e44d889ed0706256c2fa8cf9148e3a141f283e31cf533e62ba83830bea) (q (ReplayFast.packedGroup 6 0x1042267c717195d11367aa85d70b96290c3ec87d7148a18d452543ad862a001c1d6844d0756133c4c489c1129229e41c1833906760824066885b149e2ed406a89dd0bc617340f389831482296c0a78561020238f42d5867908e22f8242dcd81070617644ee8bd1126d133e1d58315099e216c52687d90fae298c53a8e9b13b6173431a8a5890b717046d887d914b2298c31ac6711815133e40983ab07c20f9418a83831b02374456883390676082431a8f0101b60354267897d127e26d44db89d707a22bac2f185cd03ce32d4274855b147629543648bc50cc2216a267c63507060c541d58f010672204c103876d07561f5c37e8701099e1c6421b803515d613a4567897f007e00e424e8968959f029404f8ea492ff0c5419d80d515a238d47548e9e8c6b0eac1c18315067208245688dd112fe29244be89b50b8217643ec8a5513ae297c31a8427100525fe1d58383062a0ce41038ad110260f943b687d90fae1c0426780351bee26944b68a4514961dfc70486751005133e046808b0f2231a2226c3e107ca0f6c18a8697089a26244e0894914f2236c1c18d8117a224dc52780db067a08247178ec5129227044c48b570f1219e42918a5b0e26172413084cf148124de4a489c1131217542e08a4114b6012c23c84cf893e12745778f2c889b0f6c18a844d099e3b2c52644cf902617043268db10fb229643ff8a630ad21db46c98a70889b11341ed84cf0d7618f403486111026104c1878cb5126e3d142b18bb7122d133e6c08df91e020e0c18a8ad110260f6c3ff87d90fae1db452f8a6f12fa26d44db8c7d0ac6036c5da87c50b02133c36f86751d89152e35d854a8e5f1d243b08dae889b204c1ed844d0c9a1aec31e8069125e152e209851d861e32d2226c44d10260f6c3ff87d90fae1d2428e854b18fa17647208d9c8a3b0e0c18a8ad10a3a374419c8a4912fa26d452f863504121704401842714a914761c18bd11b020c541c983910a3a18d410986f10e5e0cf421b8eb28c6b292452f85c10ce2295228ec38317a20c545688d8107ca200c28e82130de20cf47318f21086e0334569859914951476524897d136a297c2e0851d14a9113640983db0eda1ffc326863d00d224bc31a897e875b0f6c18a8007089a0eb44a389bf14f2204c7658aeb0ca2156c3b98ace9d97204c7a289db01b60e047658a711de3084c19e4ecb937e251c409876d0ffe32d46f9c30f081d0eb61ed8315071a0e0c1d683ab176a37cc4e189dd103e01660f38415058e0f640d0819d0d9a05642ae80589be70c541c183ab176a37446f988130d5224fc4eb83d11d96079c65a8eed8ab61b326f9c7f91be53b2e575802f0062245c715c1e702b137ce18a838310261db435483ab0672081c380803515d6156c567c6c30d9a1984203894a875b0e0c1ed8315075a37445da88db10262b3c63ecf4513ad2b3e40986a9062a0e0c5da83db0eda1ffc6f9856310261db43ff86110672081c63e8700875b0e0c1f083e507b60c5434b83af075a2b3c4c489c11292236c40f80db067a082471786111d8a38ac5ab4ec59b763bec27c8e710b0538be06d8e511046160473888e29c57198436186c70aba073c711cb9714812b3e5678df987060c54109833d02f635ea567c8130d520e4c1d683af099e1984567893d12fa24fc4da8e230fb22e8c5968a5f0ffe158c33a86111b76130c3034acf8706204c3b687ff0c220f6c18a8acf1be6158c3e2867110260eb41f183db195e1c6436b8df8995f204c3b687ff195e32d418784130d7a1ef26f9c63d102624dc4e98cb503ce37c61878412959f036c76544cf8706204c1c983ad075e0f6c18a8ad11006133c308863d16a2297c3b68ace96a3158c3014acf926e25fa267c7ff0fb21f5c3b68a5f14de25f44da85630f0a060c6dd444d87c20f6c003844d128e26fc53c8a4d143a204c3268595099e2bac1e9855b0d9a079c1b684ff818a03e2267c8130ffe133c596444d800e113427f8635149d1cbe496896d134a20043ec87d7148a292c33a8df31b7518d6496896d134a0f943eb87d91496291433a8e0889ff0e0c18a84ff1ba218d453983e1143e27044c4866107060f8c1f283150d2e0cec0668f5b14ca19d4338884114b621844388e130b2e27742308bd11e7e290231ac383118d13fe1c183e307ca0f6c18a83ab075e0eb427f86350e5e084c19e8e63019a3cd446d80cf062a0cf40668f5b14ca19d477d8e6718891cbe1d584ff0cc20e0c34b872f1382270c53988db025a015439d8a4100963c64420808710e2224c0eb8301027e0cdc6ac472f902619347a08f350d521b1c5a887fe889b0e0c18a8007089a27044d288130c9a1f644d688c707060c541d583930ffe1db44da82131c5511361c183e107b6001c2268dd10e5e293c4d3892f14222924409876d0fae25fc1e88aeb196a156c36686c3080e0dac3dc82f90a7a1e424bfc8130ffe32d418784130d7a252e61f87b88e5f0e0c1f083db062a001c1c6872f118e287c40f894b13ba079c20a82c707b2193c07986cd0d8e37d47ad81530aaa046c34a494b8706374453989c3129226241f183e107ca0c5434b812d00aa1cec520804b17a20cec19c88031dda033410488411eb621844388a6503ae109c4bf48c78c9a3a3a397c3831ba20f6c46388db0c9a1cba46dc9dd103e3d12463c12d0706) (ReplayFast.packedGroup 6 0xfa45404f8f87621faa7c6c25107e60dc27c5c8271f132a047c3c3e71a4620127c2c43d1006201c7b7c9111212009440082e7191a3dbc3514f83922200943be880510060f9c5698b469f03190c2cc4f7f9ee21fa27bec57d06793dc63e286e30afd3dbe0d48a909ed7079c20a4f67805e00cc7a94f65838e053a7a9c31104fd3d463af87009e8f172c7aa4f459c3e21d410b4f3f8da61b544104f378ace15945464f2d802a004c0088725184223ba755c031005e3aaa790c6c90f921b1278cc5d719513c0623c8bd89d97090c4774ec585ce2a4275ec711021237ea759c447087e2a3a754c6270fd93a9e2b08c1e9d4b184c0e786a29d231f644704e8f8b821652604c21518113a1612186d906c604344144e7b81ea0d2271cc07300e21dea71bc47b08fa2a0a71ac0db0b0538be2ae84bc9c4710bc24642dd85ba07d41444e09845a1bf26fbc7c106711dae27684488ed308b43b58769068e0d2c0ce80769bdb26cc00c8017121510ae3e286030c0e10ac39a867509e237b2546c20d151932064028239190136761db8cc18eae1faa5a5c6d5062e1f12569c03f15a52c4e2e285b695a7209c45b48f98f8a0d841af86d90206041c54248c787620cea45bc523036e2a0244ac36105c60d8a3f9c56b08e216aa397c0cf06320cea37ac81b1bbd14762ca859703422c4a226c6f50dee1452213c381062a1574213844d01b63bc440f86a914e624fc40388050cc21df43618ba3196a2cb43ac444d8aba207c354844d149e24bc52482130e5e201c40286610efa1b0c28e87b88e771174758444d8aba207c1c0831519822f4439d87f30426113419e8989019a3cda3f9c81f0d5229cc49f864d0ffe2d2c366473b862a0eac64b8213118e29ca226c2130aba2b4419e80cd1e6a2704403880515ce19843618f7b0cee3772213c55d103e1aa438c873b097e10dc01a845f084e293c06d8587100e184433086c2884f207c3b68aeb0ffe14743de4059889a0ec43f283db000e0e34213881f00b21fcc44a88b715a6382245bc3b1062a3a6c6ce489587621a5c6fc8d81127a25f44da8f6f112a367445b47f3871a1f9440f83db0fe623e44ed8ad38bc617342ec81e71306105416383d9033a053c0808ad29b63006400d804295a7293452c856117be28fa47cc3b1062a3a6c52685c111f11fce1f183e50fe6388c45bc38318b62c9c18a83b11d0a1fac6c08697116e2b4c2e685d9148626944b68a331c6e3dbc5ff4ad3916e316c1d887eb09fa0e0c59383151d0a360434b89cf12aa26344e685c11ee238dc5ff89d0916f178c2ea89ce8fe70ec43f58749062a3a146c083830d2e2ed445b855d0baa1c643d989a512da1df47b7880280b31fcc003838d089a1f94213881f0d520ec41ed8ad300b23822569c7f3089a37dc6d847f3800e0e3422687e5084e207c35483db0fe62b4c02c89da95a7113471783830fe6001c1c6844d0fca109c40f83db15a6260c7b389cf03ce10540ac82c7033a0f623f9c44d07620c5474d87f2995f19d45ab4c7d8ad224da46dc68516b522de45b8d81125a236a213c44d07620c54003842718fa3a6c1ed8caf07c60f94711ce230bc638d2711cc5b0c3a0c541d88e8512aa263473d4c7d884e11341d883db000e388c6fb8c7d1bf232ba63ec81f18f9388e21383db000e388c71c8caf903e32ba71cc44d1c5f38bc71ac38307620f8c1f283151b023c0462d87eb1d0a0cec30e862f0af215f43e28acf1d2238e439b83a29c5f1134569c007103e1aa42ae83b118b61fac30887490d9a079c02a8ad29c47109c2268df7876236be18a8e9a884f11341d880071b5e109c6ce8e090bb229341c18df69c13276c4eb8df9870637426cec3b1062a1a5c1c08df70baa17044b58e85198229c44be89b5147629547b78bff1d79109e1d883db0d2e207c2138f471b3a32bc2ec85d50b8236044aa8915131a27344e88f6f18b61fac5938bff1c6d109e1d883150d2e0e046fc8a4d134a25b44968d811ede236c2e48c5b0fd62f4455e8803148638dc10484269bf31a5c2ea85c1116e23e652c838117a2316c1d887eb198226f44c2894509fa3a046dd48b787021b841d883151b02316c3f58e8517a213f46fc804b116e200c78c831507620cec0668c5b0fd613f43088e851b02166475384371b7600fc24e48b780963c143bf875b11f222dc46b8549089d37e64d089691b763dc45ab4daf800e207c22683b107b636bc6d88c7d1b3a37426d8c44d1ec60ec41c08db11bef37445244db1862a3a3a6d7c007103e11341ed87f31e8e3d9c6cec383195f10440f389da98d300c401a859a970f15545c34be18b7614e45ad4ad3903e1aa42ae8719097a1b343de87b30dfa14ec0ef8309061e006411847f3800e0e0422683b1062a1a5c55e8e8519820cec10380cd0fe63d9446d497f8a762d6a49bc6711775236e1c08a4d134a25b45198f6f1006316c75e8f051ed51fce38c8b550df9113618a8007075a206422684cf149e1fcc1d58f550bca3a6c4ee47f3889a20642678a4f07b6236c20881cf01b61f3c2f08e22899f175c3e7444d862a133c2268f550bc217941d587d70fe615d474d8f5313ae2734368821315711fce40c8dde8a9710dc2c844cf889a3d542f085cb0bca20641ed87f3099e152c49f891712663d44495454b903224dc2a587fe926f2064596885b83ca))) (q (q (ReplayFast.packedGroup 6 0x6a60d481ab100d3f7e08f8b3e9fbb047c2e68b2e9fb7095404a81289fb30bdc12a4fd785f209527eac1e708193f3e0808b3e9ea308e41b94e21802a004c0088fcf11de1a3c47f8fd51dca00d401987010dfe3d443a4876d0e32250c489892b0dae1fa43f583b10e1a1c3c39f83b7077211cc23b84ef1c413f567a88fd38efe250a7e8c6110fd131be497892b006200bc49985ef0bd2158423c81e718de16aa7e7c71b1ecd3f3617188049c4324444848025107e2f1444288c505ba1d142648829063238827e5c31f0ace1f127e4c6cf0dd53f1e28c85488a371a9c28d85469f8b10e45474fc3888a2ebc3df85829ea300d40198f509787073c5e14fc18c3a1fb27dfcb2f11c13ef62b1861d0b013eee3f088e49f7315847dbc66117753dbe2e385969e3321e410c4e9d8a461c3273fc20f1d3911d633c84750b4d2c1e23c8bbb093219842a086c295d3201c57388509577198c60f49238272073c36345e78fb62392215c015002600445748ecb0026004400a8ae90856251c2f389531936004c008801500662da447f8f19195224ec2e289330cd2176c49586111bd610f43f68b23180e0edc7b745e78026004400a803315d210ac4a38b6911fe248c55d893f0bce23f473f893b103a005400980110e3e23bc38b8b0712663eb61218d0c9cff004c0088015006610ac4a385e711fa248c55d893f006a00bc73f80231f5a240438e85cf0e0612fc3d387ca9f5b123c2ba801500661c5c5554e7f8cd23a9a2f3c42b128e3ec449d8e7f0bce174c4958fb3126539fe215894710363eb255dc013002200540198ae90856251c5b488ff12462aec48b8f41125639fc79c4fb18bca38aa73fc44506262444484802506ea084c55c8ef11b7a1b5436980dd01aa39fa7a0c5e71657206c5954abb9246004c008801500662ba4215894716d223fc55d8f39923635163928f669577036c1098aba88572ba401880330856247c1df834c916724fc00a80130022250c3a58d448857248c57480150026004479c88ef085622cc49f4cfd8f0a327a459c035002a004c008803304862f247a889028857005400980111d96084c1bc8313071a24440128d9d067a0ce41dc8f91104e2f1441f888f10c622cc7d0842b01b6033c0b18f410f7e1bbc20f84491ab233f41804fa187d20d840da88069f231d546de8f7189f21fa2215c37904260c4c19c83b9067a0e344318f910856164e059816288570de46ce802506260ce41dc89110fd21d5441f8857067a2424215893b0b26038405888951c1510ae215859382f63dc2215c917122200d4018801500260094008895301c2176405b842b11c218e42c94f9186f2084c1898339002a004c00887e71c7e1b443ef89029e830c4c48480250f8a2d2c36988210206033c0614f399e82184464d8f391e822ba400a8013002224bc30e8f8b8fc223827c0c3e9020e0d827a0cf3915d20e34491802f002a004c008803306223d0449d881f1f022404393827919923e0e17c825a9e830de41898911121200943f687e91a52348421e83b70e923d0449f87551f153e067c0893f18b23d027c0c3790626244401287ed0fd236741dc87490eaa1d2c5e288271f061ee42a086cf0f8a3e0419e820d0dd212644888909004a11dc2398821017a0d8444a8f909f031b3c44283131212009405b83370dde10ec410824703fa0d7c16f828c9e8300d4019871b0e053ce6574801500260044765c7db12253a1e4978011002a004c47085631c8718445db48a5806a00c47c043bd877a20c44524d998dce1f12578c81517052ba649189271f422ba46cc8917002a004c008890712262fbc47f83791c862bc449d81e70026004400a8bef11fe0de41f0831b006200bc1b0810102a2173449980150026004463386711d212bc61f08911121200945918d1f100a2b9c5784e438026004400a8bef11fe0de41f0831b006200bc4a98e4312760d8408081550b8e2c8c4994e438022005400989530bb23d026ccc015002600444898d9912a6390c49d864d193536660088013002a244c483837f17de23fc1f0831b006a00cc06d835f1b3224fc3b687030e363b2a6ccc33d04722444484802f004a00cc0f682150426246c18882790e4e24ac22286cf0b06161c3758e1b1c3e3662721c03500620054009801118ce19947434ae98022004c00a8fa11226248c5f788ff15d224ec79c8e4306ee3ec40118e2912a63ed62e28ca89c87248c0088013002a3e844898ae912763ce43328811122e390c7d685e70bbe24ac616892e9e73004400980151f423ce44894fb38cd230b27d8c9271f5f0f8418d8a989f5b00c4017801115f205647d5c15503b604aa574c013002200545f788ff1f562ba449383e10636005400980111f593e8649389231f423e6c34b8fab07620f8418d8911121200943f58c5b1dfa20146338ae70bf22c9c27e83a18742239a7d6c5cb0bca24cc54c88fc9c5700c40178e2a9f5700c4017837706f2245c4a38fa98bca38aa7d0c927002a004c008893b0d1e3e8447f4fa7883a13227d2c031005e0ff40a74e879f022382335c66b1d0d3e8e49d8fa1802a004c0088e4b18b6254c7cfc61119353e7641888a507752fbe018803317dd3e6e347891e9a3f0f9468f4f99870a2ed27cbc01500260044308863d11c23e562b1858089eb13cc27a8c169f2706340c48c129f23) (ReplayFast.packedGroup 6 0x11e4019c4451e1d00c67a8870e805f012c7f540258c461fb200ac677100d004e1dc80d70681004601980110e4e3d9a008c01500260044477802f0066247c710893f08561b3c34788ff12d638fc472874907da0dac11c8255004a0be4175893b103e15743dc40259c4224fc488802504263e446ce8d2904ce210c449830105b60b64402402f8066247c710893f005e0054009801112262fbc47f803115aa0d1447e87db124e0c547b388ef000e084c1d68427067a175406d892e80632fbc019891f08560d14018893b006a01bc1f689270e4e001a037c06f03d20054008801311fa2fbc47f842b06da0dac09487db124e026c4a985c31951026e18a8007176a09cc62740358026004400a8bef11fe10ac1fa836d020204944998c9b1cb224ba018c817123e0d14710893f0026004400a8bef11fe10ac01883f503be0dac208841507560f1413989271ba223ba018c0150022004c47e8e21127e2fbc47f8033123e10ac01885d50b9224bc49981290ac2036c59f8583124e0c546cc833c8063205c00a8011002623f45f788ff0066247c2158031006a026c1b681011e6a24bc06d8f971245026e40b8013002200545f788ff08560fcc04d85510d86193431e8e86806b198458e842b006a00bc008836d06d604a42da8685096e026c359849385d610521a2c0331fc624ec0098011002a10ac7d2836d0202047c4998c211cb223844528952806700c4017892b1286124c4978033126622cc49d85e9068a245c7f981549167124c4a18c6f092624bc710893f125611144a180331266305c30885610bde207c58340339256124c4978015002600442158031006622cc75588fd068a3f9449d859d1c4224fc22280150026004406d88e30b0604042b18fbe868b388449f84451222242400a8013004a00441a2891317de23fc06d8fc30b0e160c27e86290f7e3cdc55c43459c4224fc01880150026004401986271fd239141a280db11fd22ce4958493125e00540098011128610ac459836d0202047c47e85f30d2e167401880331fca238e710893f088a247c21583511222009406d8fc30b0e160c09c84fd0f7e159c0d481871572238c10a88269167388449f892b125e111400a801300220f6c40388b312262fbc47f8e910ac619942c1893b01b6173448b48b39c420054009801111661f7447085630fa718742bf449389260054009801108561a3c47f89471952170449d87d307b60fb449388070cca23844528fa312251f4e65485c1002a00440098c690d1e10ac037836d06d604940f48e2b12261f6c4938dbf102a1f4a715cd6f07563e7c3f64d6f88221ebc2064c699ff210aa4a3c42b128e38ac63481011f4a0db2634c947002a004c00889330d1e23fc49587f3025a15d448f8e21127e24444848015002600940088c2111c222944898d9d1e5a31a42ec893b0cd234a42d486991bd620c43e1856d104221641068d6e9e5b00440098015114a244c710893f0c2218e43f4893b0eaa19a47c24d4598021fb264dc0110026005461088e119363eea4a3c0150026004449988fd128e04046a28c211f1535160098011002a1a3c47f8927193700540098011184223844528c9b1ec6244a610c5691fe1251e00a801300221a3c47f8575123e388449f842b1222009459f836d124e0f6c5e88b1711c22c8c45289131b3a0ec43f68fd31f1d250e249892b0856005400980110d1e23fc4a3894312a63ed47d88d4518423cb459f8081124d3cb600980111fb53086215801106d60dbc1fa81289287004c00880150d1e250c47f49479256005400880130d1e23fc40e84cf125e250e710893f088a3cb248dc2131de21f0455c449389262b344a3449389263d9c48d44939f36247c710893f0426308455b8e21127e084c193892b0e923fbc4a18e21127e10ac249823906d63fee1ed8dce9fdf388449f892b04ba10ac7f7836b0472124e5a1849304d13fbe3e3842b07da0fcc1fa8927013604d43c6881f1fdd3fe62e38eaa98433884610893e9fef10ec36986ee9feb053c7f9c1011cb12c060808b009fe319c42d44fef8aaa1eca7f6c83500993fae239849c9fa71d544734f398d9e1c3a48fc0150026004448f89531e72241c34788ff070a245c1c1891b1c4224fc01780330d9e3f4c2ee85c7125624cc1888fe788f2325413a4fd380220054009891f12a63ce4483868f11fe0e1448b8e2b127610ac018802f02b23aac63481cf1266184433486a29c5717647154f39802a004c008868f11fe3ce47d8c5df19513ce647e83811e713e967e9893a9d97189c60b4e618fba238248fc0130022005448f89470d1e23fc710893f1f4a23bc1c08213122e3ec404088e51d963ec449d8e21127e3d043138e6112553e9648f8d45128d247e7f3893b123e245c7d28013002200540198031068a23fc1c1891b1fa63fb43e1832b0b02189c57889129fa70054009801107b6201c402866511c21f747e94fa5923e245c00a801300223fac47f838312363fa448983c5124e0c547f6842b005e00cc1fd8fa506d209d27f6ce21127e10ac1b6811f0d9e303c4994feb87560054009801117de3aa4489491f80620054009801100660e1448f8bef068a244c7f4c3ab1d513f9e3e38575006200540098011006631bc47e83851fcb0d2c48f4c6f885600bc79e8e2b0bc631ba7f1c5e31c553f8636c86db1051)) (q (ReplayFast.packedGroup 6 0x1052806c6cf015a02ac3be881b0f721eec3a48723175e268a805c4fd09ee1a9a75fc66d1d7d402603489b30116022404687e10ff626ba803c74b0da22f7437683ab200b081c1a3500383fe08ca7f5c27f04fa07fc11a4a9f8e922a7a7b6c0cd067603d44cb4bcb8fbe2f2a034c81f00d131fe4a7809d16e12fd600e817480d301a45fa89c3015a02ac05486c90cc2200c403877d07b61ee420986a98e923372034c6a9134e18e403446a99eda1aa405680a90116022404685610ac626ac63f89af0b9a19fc3624f6d9fd618447b65001900e3ede0d985a89edb1aa47b685e50bc6268c2e689ab0aea02b440f8fb71a713fae5fa89c3103e02b405580a90fd21fb43a483ab0f7240042094f6d8d522fd44e180a9014e022c044808d18fe3fac4d7861d0b0203340ac4ec58c621fb262bc62f088215fa422cf7f08951aa640f86a91d8a15844c7859d17ea270c2ba894f015a02ac054809d121e31fc3648661100e200c3be82e70f721eec3a490030bde315c3938719132626dc3e28ac70dda3ad462187e91212307c2d4820b1eda021c0828844a0073b144c785e10e2e1c944d189b7006a264a800c3db19053ffe1f388049d07149c7414ffd844e0d327fcc4370df53b164c7881f18fe26ac5fa89c3129e02b4054809d01160224487808d0d521b242e486610cfe268c4d7861d0ac6160406c857f1f821fa45a886011006201c22082bd035e14847624ff38fc226ba7f7c7dd135d2fd640b8ff30e921aa47f789b717ea26ac2e085c9134e268c22286f10fae2f327f7c76d1fe52fd605680a91fde1b2404680890b3a2fd27f9cfef015a02a436486610156252a7f8c6d70e813fae05680a91fd61b127f7c63d00d13fae33f81f113552ed61a580c518d12d8e1c28bb501b62d8a7f1c1d10d453f4e073814e9f9b1d2c3764fbb8eaa1fa27dac90f013a20fc4a78fb5047a20a2683c3b91a0e0d027dac94f013a243c41f8bc51052221418b828d03f93c9679285469e2f234c2a34c6d8c3a1fa2625c0cd027d30ae18983151896266a5e3c3171e2d152e0ac8157018a04aa0f8c0ad014e152c0f88c2b13462f1c4d385610b4e11bc38c84bc9857253c05680ab013a243c23c8bbb0b5a3b9c3df856d0ad61df43bf8789100e1c444dd81b30ebe37ec63687b683e326dc0f88fe30c2231344d98fbb13852f1e2ce8719178d152e33489b30112022c0468671135e02a433080ad0d8a18e44d385610c7a270c30886790cf6253c04e890f0afe10dc61585810fd21fb40c484fb057a209c540878b1f9a1c4a0f8cfe3136619a44db8fe3136607c44c78fd30d9e152c3778fb513661b3c2ce820d0426264c7f5847913461c9c5e34feb929e027448785a70b5a1c44773856d0ad60b943c48b2310523f960d9884a9fc7207c35441f1936e26cc7e9854b0d9e253c04e808b0112243c04686eb0dde0aec0f889af0fb2270c6038c8d0eaa3a04591878b00ce209c46c8a81036606a465e8fdb8a8e1a920f8c6cf129e02744878569162e30843fd87c50b4e0b9c084810503e238da7e9c08b011202344d385610b4e30ac21b857f0c4e184c4e18fbf8fb226ba7ddc669129e02744878c8d0fd2301c7408b230eae1d543c5866b15213ed64cb8fb181ea16527d2c6ef0f820cf2711c4bd1c4612fa7d1cb4308f21c9c4d14b0987da01c41a48191032e0ea420687df05d22c241a34f9f86221ed27cdca0d191628b2267c4cf06dd3e5e00f80fa9ecf0d2c1a3819d1ecd3e2e1e383c900ed3e161a583470dfa1bfc0ce85111ecf0b3c03b4ebd9dce169c2d687890f7e15ac2b68ebc9ea3144c0d080769c0b15bc702418f8c1e1f840dc818f02e92a2e33287fb0afe111c2228b51100e10f435081af05ce2a2a6b9c6090c0206bc0c08d729e9b15742ea86c29e6f11bc23c8a131e5b17042db4bfd8eaa2ff2755c81b1bd610440ec80769bd7206c6f9489787620edc1f588971789150e6f586a10d46150c0c28a909d23266c00c801700362542743c81506221ef2716c6391d1d38ae2ae881f0d993886016802b0de1374603388fb0eb536fe3728df69b63071c09348fd931e006400d801711f936660ce80f89aab30145124d4d895e2e7a008c0111e9932de0088db08ef300443bc476980221da228ec0110a3932d60088e2c996700446aa409180220242047c011011d010e008804281270044049404580220112654c0111a99011e00880469937004465b4b5980222d62637c011196922c600888b098d300446594ba180222e82596c01116592bae0088aea8c8f00443234aad80222ab203bc01100ed2fbe2888466978710dc7e44b078a06138a546c19302e9251e15482d092870afc1504923879e248a49fc671100524ee0cb841292671f6c1fc492f833607a2495c66518cd247e00888df0fb2238440a83cf011e01140218091123e0c44187892b0ffe32d43eb890b181a240a495c76d124f08cc1a3491f902a0f3c3ed891f081d248e0cb8348923f0dbc1fc491b86f20c4c19c49178cd21a82488c447087e2a32484c1090cf616a247fc2411cbe1c3a477c78b0e1d238e2d48bc3027122ce108820b151d2296106831706791a3e085813880df1c8c03744cf9fb20db2215c0db1235109e2f08b2a875b04941b64345903a133a16dc04b1c2a3f1c24e4273838204a204dc7970d9101be2f087ca806b) (ReplayFast.packedGroup 6 0x4d64a78135138601a44d98b6f0e921c744d38627011a022c04481f11dde0e0c03589b70dfa1bec1038437157a267c2bf85631fe51c7604e89a300d62d4c4db413584ba1f6c4cf81f10f8e01a409a40ad815a02ac63f88150f7907c603589b703e2089c4a789aa83e307c404e89a300d626dc46f8455129e36a20f8c71d137e07c44878993070e263c1be899b0152029c08b8fd2935701ac4db8c7f0df9243e04e89a300d626dc05580a7045a1c8413f471d80d626dc04e871d134507c603589b7013a268c0f8871d987626ac69f89c30e3a243a0f8c1f1129f01ac4db809d0e32268a0f8c09d134601ac4db89bb135636a42308455134e07c42b088df044e253a6d4c06b1b5226da0f8c9a7135601a44d980a9014e07c42f680e71fe926ee03589b718fe1bf4113809d13461bec22a88df1c12264c560899b04862f244dd87df133e2f2e1f08d669583048c2674997819a0d22487cb6f0e9202744d1806b136e1bec4878461134d253e03589b70dfe3d2c1a5490f80d626dc03489b316de189c3a48ff9182d1fc600e822718d102765e589970fe201a44d9894f013a022c044890f011a270c5b78ac113761d443a9877f100a200c3368665135e1f844cf8ddd9cee36ea560c06913662dbc4a7809d01160224487808d1582200c3c587dd135e185c3f686a3057a06a42a14ac180d226cc0458089011a2b0263dc6650c2e1a825e5cbcb18fe270c05680ab0116023440a8c7b0f71323e067833c9797323c19380690102267c5e59008991f01a44d98b6f0e9201ac4db80ad0156022c044808d0e361edc3be87fb191e26ba6d4cc7f0df535de08f836e99f70f6c57b4cc1803a03e263fc06b136e1d243b68c7e991331a45da801d099d31fe5b789c298cb036c1bb833a96df01a44d9808b011202345b78eef19e626bc7c78c8898a303d41a54b6f80d626dc628822d16dd31464c98069136602740458089121e02343f587e90c5618b430b89af0fc21f744cf89bb17920ecc36b877f04821c344018ad31009313e1008232986f161c619c0cd069d300e127836a97f3177407a8d2c979b00740ff8c68964b008423546ad86260d8a24bc1070279074636a81ed0dd901ae046808b01122f347778069092e02044cf8bf90d5a02340458089179a3bbc24b89931886084c56b84fb0d9e01ac4c780691366253c04e890f1a5236745a587c5178a019c18c882111b2106c7fb870d0f1237742a381d10cde1a92356c08d011602245e68eef092e264c6218213164a26fc56b84fb00d6263c1c286cf11fe01a404087c3083e0ce419e83ab057a035c0678fb520261d2c4e14497811a022c0448bcd1dde01a44d9894f013a243c24b8d1f0d5a300c4e18d771856327a601c0ab0152300c40383db102a1052601c0691366022c044808d0cca3efa356c069161626ca24bc0691366267c5858b25137e02340458089179a3bbc03489b300d6263c1c287db13863674694825d129e02744878c030eaa019c421882711b2220c356899b0d320eac6df8c2b1502074433786a5100e151c76a8497092a1bbc388820d049530ae3c5880505c63ce2356c385129e02743564c0380d226cc6948385129e027448787eb0fd20eac3158699104e266c356c3131f023e2234cc0ab01520fb4206406b80d61ab44cd8b25137e02340458089179a3bbc1bc806b0d3226ac60180ab0152029c62882070426264c13a823906be0d8c1ed8101081a33ec0a746ad8d3226ac4d38069136602a40538c37023e053c2e880cd134611141b6858707b6189c40289c3102a1ab2601cc2b062637d44cd4699934e02340458089179a3bbc03489b30cd2158471e8b2310062b1c34c835903660b9c18a8c7e8d3315846bd406b811a022c0448bcd1dde2c944df806913661b8405580a700d630cc2e385dd1356268c3348c4f0706264c601869903d61b5411a8fe6980715b45dd4699964a26fc046808b01122f347778c4f070601a44d98c330b8e26ac33485dd13463a54096894f121e20844128835009a3b5c34c89c31646253c05580a9013a0f6c77d8c0308191a66046808b01122f347778069136602744878d9d0d31313e03489b3011a022c0448bcd1dde30cc2e389ab0cd217744d18e95198215d40968c65189e266a660c069136619a44a7809d121e1f0c18c83171646200c56385a910520b9c7f24c4f80d226cc334808d011602245e68eef0dc202ac0548da91982264c0408213133e0ce41f68c4e9b53023404580891dde253c035890f040e08d419c833d03d606246d44cc18156029c13f827504723e8a632c08d011602245e68eef164a26fc05580a9014e0c4c62882070426264c13a823906be0d8c1ed8101081a053c1d58f6c98a30c4c05580a9014e246c19e83ab019a1034632814e986702340458089179a3bbc59289bf0152029c0f889ab186230cc4cd8313015602a4053815702b204047b68c5106c131361d98cc0979b0224045808d0fe2270c03489b3189a185c4d787dd0fe2270c4dd874b0da22f343764bc397861642626c7f113861fb45dc83ab137601a44d980ab0152022c044808d081a0f6c4038ac18cca3fba3f8c7f1079e313480647f18fe22b02809cc4d0e92403640a87fe964b40344d3881b160a26ac03489b3015602a459284149a5f0c4c6975011803e03e2806d00d103602ac054900f98e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2641fc83db043923e68678594843b026404b859521a223e43448681043a432247cc59521a223e210ec01d049e0dbc82d821d206204a247cc72711f24322868d0bf01ee088c03b50cf832205d2857c7e1216a0f6c85786f708c642fc86786810fba1c6c86450cf8fba00741ed871b2192155440f86c9031e1004866c5370f71432e0038a30a0b7081482d8274a193001c6e78a2ca15f025c3f08021003a0f6c23380730a0605d485750b7862a2db285ac021216a42dc269871908c9431e36184050d89431618a8acaa18705540ab819701fd430636b870e9fe73fcc4f650bfa06a0d1a85eca250ac2288a85dc021003a183c0ba807308ca42e625784a30b6d42de3f090b500421c642328097003a42ca846d08d149142d63f0809717520074010846b216701cc0ba90b187b642be57b860ea15b370c85350ab94de295451d90a988f22b92853c6ef1a8e281c10989f0a14b373c53b50a39b9e29d2850cdc11009427e6e188050dde370284eca751a8e29c284dc77f1011426652d866914d9423e8478a54a12f1c4c51e847914ad42566058a6e9b871b3c6e15093981629da848ca590cd229aa847c66914cd42363138a66a1171b4437750898c7223e640f8f4c919723e43e283e71195421e542835ea10b1d54841c2bd15214206039807507b1342e40f8d0aa0ff0f741ef8a80a0fb09043c1870e9ddb207c776507b8a12143c3665079860a41de1f98414a0eb1e343c789a2a0e7305c2bf856314a141c603b90351fcd41be2879034971b15745c6506d86461f12835c5c71f6141a6114834e9edf03d47b74da182ba3682833c11f06e141962e18dfa81f3165c4bd80f8a0c70c1413a5061824a0fd41b9505f85da1ee282ec19703d1416e18582a4a0b30fd404583f320af268c1b7505590f220fa829c01b002e0064011505189a214fc2848434a09f067c07d4fc7893a3f1c250504d80ee118c2c8504b98d203ec0388232a0930e1c025813aa08f0e1c822c04b04d1410e2ec8f890b294106113834aa07f0d2c1a48963089a40d281ec98302ad3d9e1178f670e0133f63c38cfc9e7713d479d503b8ac216aa81cc5e31aee047c6fa8cb116f6022a81bc61d0c0d1ebe3d787a105a140d61e683cb00ed40ce2b18de0a06303cc03b4ca590363292817c64f116140b610f83469aab284c6aa89e8a057089c38047078e0e1f12814c80515120f6c1b58a12a04f188c548429b85360062812c7ad0d8d408e3308c0aa0430f0c1e08076a03f130c548501d87da0daa80dc4790ce228da755c34b1ad901a60348eaa9ea301a47a84f6780d23d9a7c2c0691f0900460348010996f01a465b477980d21de23b4c0690ed11476034851c996701a4659401980d2006200bc069002d006e034801a993701a464d4b5980d22d62637c06918dd22c603488b0974301a45d04b2d80d22cb2575c06915d5191e0348646956701a45594aad80d22ab202ac06900a9015e0348056954f01a4553407780d201da80cc2bd1f39405e2b285671509405610a8ab7057a0ce2809c0690c8a190403b500d833239ea7e6c6d11f99402616582349d6f01a400d8eb69c1301a41168e090dfe14447b34ff597d61f041b14ff38486285a7c5c0691f153fbe16782cd069d3f9e07883489fcb19a42b08627180e34a43518bb7087a201c0d482e703f53f4e3138bb881371e5404d4ec980d2006c7644fbf8b723ed606281269f4716542cc85d508cd3e26034864b0c9e01da7b6c01d06de03144b14f4b80d2006400b801b11c93bce42a885c9daf19a460386271a423a043c586a1191a1fb43f48a8109ea0af44134ed580d2118475086fb0dfe25ec28982cd00ed39ae299843309c538de00f81289517184c2b18a8a934f07044d347a78d8e1e9c3624dfb890a16da487c727121d36a61bf89f69a7f207c7cf4d138486091c10b4d0b83ce1b2a2c9c6070c0206c42c94cb58e4e1ef263fc30f082d31ae03487b50f660c3c2ad8c6f15d61ffa61dc52b1de50d9e1f0831b06cd30260ef86c69783001c4fc4b6f80d21acc0f288b10f712d4e05f8162967311bc57249c387c2202a4dfc539011516be33d8807036616ba4ddc4790efe2d1a4dbc77f140d26ce4fc831b13ed26ae515821313c5269e0648174934701a400b8cb6933f344c523861d14b9266e08e85b8932709441b5498f80d2006400d80171225253e2468943897612f4284846a9223014c13f490f80a609f246fc2f90111231e09285b8811301a40444059864e0162040c327010122de3a78c08912f0ee444b405984ba0162459c02b11651dae01589108e3b00fc71b4699862a231a139c03d1bf507ee0508c6a83e300fc45b41358b823cd2056c41d0ed502ae15881fa81530bc473540a78402250a04ec4bb0a5a12fa046c0c904e5022e0348b388113006465a406b84621c02034c06b136e01a437a89be80d302744d1806b136e04d44c9872100d2269c63f871c80d304d44c9806b136e02744d1872100d202b44e1406980d226cc03589b7013a268c390808d011602240f88eef015602a40538b6f0c4e1d2446f869913360c4c487898f04fe09f41038239067a03346858cf4921f0234045808903e23bbc03589b701b630d42c38207086e1c0a34cc08d011602240f88eef18b6267c5df869891bf01a44d98627011a022c04481f11dde316c4cf8bbf1781) (q (ReplayFast.packedGroup 6 0x35528a1d139175210dc77084670c1e1cac8a19147227645142e390ab1a8e28b452b8b7514d145160ad8ce52289451e5188a771926287a8a2c311226242042065141a1ce4502898d13b0d3a0eac8988cbf1455450e3078073134e056c30685b9037242ac6b783ab210244c45188cbf143d44c689d90072261450689d913f227b44f4515513ba276286289fc31b07c232fc5448dd91f423bf457383b51a4600ec548513d9a8e28b289dca1b1ab6350a89ccba9225a12bc3938ed788ba1654858836d21a203bc0214ba9886e11ac2348ba900e61c9c85c860f134e0db487d8ed7005624f484589409daf44e46a389b512fa28645248a551dae299a89cc9b91302286c52b8a4b1dae29a289bc60f0d8a06e430651358b822cba896cee108ce183c039912ca267373c5345131997e28b2897ca2f143a0f84851512d934e0db2895c213141544a631c8b98a24f00741195125949229548468c16a247292c7548a6882eb1f840ba51218d0214fa88fc7170e46119a179c2f305da0b4288eca49182e295288dca1906f2281288cc71b0e4e119a88bca570cd229a2723ce4714a944560e389a2a2271dfc50d41758fba05d2888c007141a278c4fc8a251f5a272a6a6c5891a99442e6038a24a20f28bc62d8a088a570df454b417582ea182c29551038c7e01da87bca4f0ac2296a878d1010cbd36c66e78a4a928f43c42df452ba20e05d400f87d90a56116c21786f70a1e18441ed84370e361c5c8858947217e43dc2db85bf0b9a36c287bd0a31ada440c87b8c5b221f27dc4db8a88928f0f6c885863f00ee18444a386b70d7244361ed8c830eb1251e01085b721a61fb41d5830f07e6251a885c65f219244060cf9100a1df025c877510782ea441c2c7852b0c721bdc1ed871b06964322884ca250216272a883c52b02ea1c645cf5105800e440e51190bd0afd44060d0834c8a571f7429550ff800e28ac47c8ad6a1ef28c450f8c0513e9417e17d905ea0b716245b0452ba0b614ac0ba850f0c8618e42c78727213f42c482bd035069114ae0ba850f20b610dc3219057202618441ed846700420aa429587b1213e081c16883ab1b9e1fb453b452b85520f6c1878c830a55415e0ba905b202618e421b809905f60bcc17690570a570f6c84f8759040e14aa877c09907f1416e3ec905aa1af204457c50b3861e436a82dc3db15ee10dc0ba850f175242cc86a8b9908da12bc82d85b70c22434c1ed8c830a7e006c6e183db0fd20fd48508d5b0e9628b45258a570636303a869ca4f182e296a82dc1750a1e0bec176846d21aa0f6c3dc881f21a6435a0bac7dd02e93e2e7c5834c843b28641bf89d682eb1f840ba402392a6008c616890082eb1f640ba90f70dee0f6c38d821d15ee416c1fc8099193a0f6c306860f0b1a056c1a590f8843b0f6c57b821c8a570ffc168421d82ea1c6c87b846120b61bdc1ed8437043a43bc864852b0bb243f66e78f0f947a27c452b8f0f13b143ee53b8a1f191627d287bc17521ee33ec82d83f90132327437b83db0c1e433c1a58c9d0c1e056c38d90f9900a26dc6518f9b16da42927cdcf9b13c543de0ba871719f60fcc82d81750dee0f6c877821d0e321c6c864881f1a7214242aa801b08c943d6281843108c943c608f8123008617cc21785b6843b05d437b905b043a43bc1f983db0e321c6c87890c90aaa207c364840103ca42bc267853721e7269c30750f193462d6c2df50efa17e140c876c34b219e183a875d035069943a65178a09062a0e7a787c4791e1d439e7378914a0b7025c64e905aa18f1b5c60741758fc21f640ba48f9935627e2295c8f90c1a327429590c6a1cb170486f4f5b818a133a306cf5b0c1d05d647c860d02ea0fe2870d09b14ed3d6e86785948c1b0f6c57b860d21c20d141f9881f11f20f6c21b8f4d1dc2183c8678f5b0bb2015c3958311100a427c3be82070f7209d42aa8088a1c3183410e83db15ee4382871c01b002e32a2870c8f907b610dc8708595095e427c77082070c1e056c402834b0efe28b453b90b7140d4386867860f193a10c4770809301de435a53fca7f0b7d437e2dc85b721b3268c0918487008d05d667d817491f3025c47c417581323274307860d012a433c2ca84af05da0bdc17d809921b2175c857881f0a121b04233801f02ea064c57a872aa1b312bc1ed843720ae1ee41ff83492162201484f820704ea012402b85c70efe28f45648a56a163001c5168a2b1462278c4fc8e418e96390282bc4ad0a12157a306c7e121b243548598ba9043a42c40e1896f095e18340e190cf07f20f6c3938fd920ae14fc3cd86c3207e435a858cba92161437618a8c0ea1b720543dc50cf818e433a86cc2fb05da025486a83db21a642bc57b8ba90c1e25bc86bc727219125be234846d003e25ba86ac4ad0a1211b2869c43707b6434c6e183472142081c37750d385da0bec81a83ff0a121ee2859c4a3085e11a210ec7e1043912c611182d0843b087447c801905e6022c25886f7040923e60e581c321a6183a258c7dd012a12c410e801d193a42cc2578cfb11f2183a859c21d193a0254010801d2166119a85ac299040912c610e90b50dee12c4869c7dd193942d610e8437175212c43ee83db040e427a857c81f0f7112c6258905b8396070c30744b18032022c1798204843b1f8485a90af095e12c422e87dd012e) (ReplayFast.packedGroup 6 0x207c1848e2b0f72079c46f812906e6427a8c6c4690fc21f748b181750d021a0c00d87dd0cc210dc395918b9326427a8b1c6610dee115422d84590e36462c85f9162a31719fc330918990061dfc8c0518793fa084c4f35181a30228f28c2c25105f9460e52189bb146546065258c2d14ad14be297853d0f7145fe3bf89f08c1b370c56790ab10061bac3778d4705ce1d5c3f3802b1302295c51e860d14d145ee4008712a2f3010c022837906e22542895d12b13e944fe40f8d3888d31f84234512f877e39ea892ca5b223f29dc8548a40a233189c52551138dde449453950f398562a42864d119149142d685a801888d31f6423447c9a2de04a2234d0c9004611a447681750e46447c77080730a1e444c8408b610f92177c8798410a227447c03a8725086e206c3e7858d0696081c801836b0fba370c37790f59b824522879cd5719ca183a864c469068a008a234c8ed00461c8c2344f37943235361f090a0965f277c61789f691db1c5c011466ba1e616e2251c5e51ea901b68aa8a5a80471f640118d4d0a1e128c37b84370e321c6c5cf858f0c22404c31c866b21d6001c3ee860b00da28b2335c2ab159e43ac003892512ca28845188a29144a1fb46038b230cd21e2c306c66b0a8505ce5df840e80471f6425186f70fba05cc38c871b11da008c8978b2f0c1a3cdc814c0071f353cde5978ecb0efe118c83588030cc22b9455990eb08de3ed42de4b2f965e3c3e8978f9b20523b2a597d12f1f363b2c5728dcf0efe0f844018a0f0cc23cda011c8ed09461c6c38c81730fba1bdc011843721ea119403984e9165e444c3308f9b1e1e001a765ca2d13e23aae8b58a1a965f19fc307815b219e269c59785bf0b9a11bc7558ae514e93aae7558acf1f3643ec873913f15ca286a011c4a311da1c6c3ee843700463b2c7cd9029979208e481450bb94ea27cc6458a1c91db128c38d871902e61f7437b817506a223b485d860d22f2001c8648965133a28b44f18a290efe1b5c40181b70cda41f45b8517989461f740b988ed02ea1bdc38c871b2176118c85f50bba176198433f90fd22c7001c6058a2ca1fb37d464450bb88ca01cc87a90bb0c1e269c2df83730912026412a48ed89461c6c38c87dd0dee45ec23188ed217e001c5168a211452289423c86690efe3b9a476c6f70e36118c85f9179086e1c6438d85f50dee118c85f8351103e1a5c2ba8acf22c622a487e88070bb2079c33086c691531dfc36b8ae51792200c01f82e30a4606dc42088ed115219f41f58afd13ca01644fd5163959e25045168a7714ae27c451e8a071b020e0c23c8f8f18b6126427b9162a2fb17647d8517b89461c643ee8175086e43d42328073004645ec330860f134e00c4765517b90061dfc765ca7714ae29a47658a4a8047128c38c84650a1205cc40f8d390cc21a040115179945e428e4f990a300b22822011c023061230fc85740238032005c01140318efe1b5c01851778b7243b629c84888c1b19fc2e0860d193a14cc2db4f0fa1ea43b212ccbc914590326064804282e71f7425186f702ea10dc04b8095193a45bc38c871b09122bec0b9846322ee09648bc8f9b000e40d473d8f0f20532f243bf8ff3100619a48145179903e077c0dc87b1082945de04b8c9d22de05d41b65175945a28a460a8a2482e7025c64e809508ca01d4152917504b2081404781730c1e1984889cf9b18ce444c4015175a2de0db28b9ca311452189c51141b9903e06e28b7c1c922dd45c63348a12a2df070430741b98d0606e4307510ba21628a20dcc1b90d9145b60799042a2d70c6c1be8ef6a2d3010c0228370a2cf28a43348a24a2cb0b1c1ec5163964e239a8b0c3a3073e0b7c145484995a224720c9c1931091457e23c8beaa2bb2eec507515b8dae2f6a8acca43177628ca49dc19d1275455e6ca89b0a2ab294c3138a42a2a7415410b51518b06062c2bf514f863628728a6c0c50085452e1bc8385139145265158a891431451652d8a4f14162f3c4ee514384520d1a8a0c661213d128e3ee84a2a273077c715513787620e8a89ac5bb018a32a2896d0cf06992e9e52d8bbb148126ce65189b297330db41b5804304a6268a251c7d90945252e1f08a10894705d421b8b990cc2128c5d384ad213e1a0c3408661103e252c1848cb793460db25d3cb99094619840ba8437213e1a04341872b06da264c4d144a3973219840ba8437196e12bc2518727174e427a894c3e114353b5e1be89f0974f182c33084371dae2a548588fb106da0dac08b80451bca2e9c06691198b06158452a8a5b1a8e295a76bc60b1dae198421b90b11b86200c6e086ef040e322265bc661086e119c274872b196e427e8a38ba9100d32de1b68661213a16c465b509d9b862b3c40388031b821bbc375802b057618dc6a38981145a295c5348e81191a36ea65bc6890d1612242dd8123132632da7d5ca3107c2287a5d4d13b07c244f24b3c15912ce3eaa5cccba90a1e2e642c791292232427a5d4c175086e2ea440f8d551dc2119c234912d0c1e01cc274850902b6269c89b91350bb2427418890af190642ac8a38d4722760f84516509da13a28c453c8a1f14b6277418d83e11aba2a6284ed09d1aba2b3c8a04d55895e12b43614ba9886e2ea489c9143095e1c9c85c8dc3225e42c47d88d5d1f3643ec89d831b07c2319c6ec87c50b42))) (q (q (ReplayFast.packedGroup 6 0x1664888822701ea133c4d3914d09ae183c2d887c89c17427438d87191c1605d288bc81f0ab61ec42aa903520b2103a705c7dd0fc23b2c7b3825922261dfc3c4878b137226044a089f1147a292c7058a69222e46044038fdd07b632244ec836b040e08e48234e0b8c4e2fcc73b8d1f0fda1d2404383b30e02224c70582070602356288bc6610fba292c51e881f16da445c52b8d39175215540809119a0b20db288bcfdd222e0e1c4ec51178d2e26044dc85f50b3a3f7442889d9009643527b3c0751ecd18362ad807684b31f743f08ecb1006201433083db036e0db41b5823904b20f8c1d08d6116b2269c380822f044e404c03b82552222183c26b809087430dac11c86610fba17d45e487130c1a26e44c08a3d08de11dc52b85b710a237d434b85f282eb1f643f087dd0bea0e844e08174a2271dfc516511181de16623b4c22d0ed21c02882c1170085333e36c870c953f3e3c54f8abc98eb11e463a8ccea20727ec1bc8a0ea20327f41bc8a10a1ff0c6c2954eb781ee3ada869c83311b2434a86ac1b521a943e61d8831507393a1636d8e84a1e30e0c1c389c6a1ab06ac09e50d3893a127c2798548a16328fc53a877f1666296284fc63922f938ee1d983b5072238ec6dd505b93c60df45064ecb9f36416c7658c8b0efe2b945e48dcf124226645078b3308ee11cc1f28a1304e60c8c5658567016e02f44b790491ede272284ec6f30045416e4f88c9313c105d653b90cb228e1a5c1a88174874317d48148351074226544fc8a07000e1a5c0ba43a1a0520d442fa905b000e316c7c7869709fa0e844c8817513e10e861d8831500b236041c18dcf100a201c5738ad1164e26e44c083a0a0b724944ce8a2113c628b412c877f1b9e2b944018b3308de148c2398661036e289413983190b7e2b2c080811f016e41244e550299f3640a481fca0713ee322c4ef50299d961dfc6e78a8900b22782787c30905f932866508a409e1b153c3dc4eb7a02616626f8c6c308161b126dec0171d6d2ea62b08bde96db18ec88149478b9a342a476c3ed06e122a61f789468cbf18e42c844af876e3c32256c3b70fd911b62c8859901ea17c2235cc9f111a0c020fec20903730c5c11e81fc832727b45348c8b142d05d64548dce82db1d6403b40238fb2008c0b6850f02ea11b439387dd1b86064c85c87e1086e06e432f90b12226081c88041b9886e05d401187dd02da1844287846b032611b485c87270042007c25790d50c7e342c07d896321a642b488e417582ea05b42878023095905d63ec87dd00461f8447684550dee064c0b681750e3610dc3088ba90042143c0dc863f00ee36f41d58b6c9b7b0c3c40f841305a21af415482f50eb12ea6287842f0b6e18440dc863f0d721adc5d480770eb20eac81a877d100a1fb45058a3100b227d20dcc50f21e206e25d4c63f0d761ae46f8807696db1fb48694afb8d7a104a4b7c9e704862842321cc1714951836860871308f228f2234c5552241008e011905b02d9008e0b685890326143c01184691eba16da305c047008616f2011c16d0c72190c308843708d21f743f0802308a644943f490ab0eaa1d2c88b909c88d3116c23444ad8e2e1c8c23641938c1605b60ba846902da1f743ec84ad086200843f0860f003e063c21784370e2e1c8c392819312de11b404a916f00ea095457d823306e61c5c391881b16da0d2c066860d228d2db68408410832710c4307801f031e115c40d81930822105416380769623285c3138a10952b44645344a8d951a350c5034a8d9a8636f44f844ad8fb212b24a3c309082512b60b6817508d2007c01084310fba12b43f087250e461c5c21b881b151a435423687cf128e0db41b5916f0b62095404c8692928f01d41199147128e40fc63480cd0ba6183689e8f370c1a351c5888a56928f19844a34a8d8f9e177c2e2858d16be258c1b69110928f370c40190a71b8112b63ec84690fba05d40b687e11032008400f84ad0d621f3a256c67f10321c943918717086e0d1486a846d0d9a01d42f2823316be31a41b69147136612b2306d183149512b66e190a71492303c52a416d88d212b43ec87dd0fc205d421b816d0c1a1c64228845321721c9c84f90fe8c1b10c43ee87e1003e10bc30684370fb2183c0ad818f0e56251c8b78afb06da44945d491311b9e26cc5168b6d140d251e546869c8c1b10c43ec80210fba1f84307842f003e1bdc22d871b0372183404a916f04aa2bec1b98f0e8c1b2a3489641b9885e008421b800722e640a44a3910482db11a400f8431095a063c81284af095a11a400f8431031e18340ba8a95037214240b65025a04a1b120b6c72b0c1e05b403b830d103e105254ac60f0fc2063c54a460d886e05d4234801f004210c421784ad0fba1f8422a845b08b21c6c8a087d90c1e056c0c785f5152a02548b7825506e61a5c306903521f220045678f9b151222a450d51418c1e063c8c485bf22de2a56546860d903e104c3d886c8895b1f643f08469095a183421b87dd22c61c9c87f845308a210bc0108175206a427c6b79141152a258c0cb8d56a13f370c8898207217d183625684690fc21f748b18175086e1f74330872b0c1a1a24345918b0035183621b866115ee4274892860d0fda13f43f544ad88d21f843ee9163003e05d421b86810d06006c8c684af095a1a0c33f86810cc2) (ReplayFast.packedGroup 6 0xfae6e1825d22822d8c6e1914121760c9c1f5912522c619b43378e771fa62fcc58689b913021d5c87943eb864e45046e1825d0d2e30dc7e68bdd17720ae41f54c378d2e45046e18a3d15722ebc10382bb186d2d8e89891470c4e28f45038baf1b3a2d8a8b1ca69127226c46a351478e9638845d789a11a8d44f617181ed0a462b4c89e8efa986f0c9c6e1825d186e0fac8a0ca4b134a24b46a343eb87d638845d789a11a8e28f21f5c63121761d2c3f389b9128228f45168bc5107e0fac6158ab9110a21e47bb821706420e7261bcbb9177e28f45258445186d44f6738915096c71d2c3aa87e71372250451e8a4b088a18c45b18827106e234c0268fc6a2632ee43f68a3d1496281c55c8445066e161a896cd9d178944965108a2322e632b43f687551442288c492899d088a161c0c49018a243207c57a511d83ce105a85cca41195a293a844c19f00ed242e4a9862712153f6e0cf834e815b1f6405687dd02ea29c453c8a750e9627cc7ed8c4314113f6e8038a748a8f019c41388d90a8d30463c4847d0e19151e5408547182112c612a8370852b0a542584fd19a522a42764c0171d913eee2ac851484db082c1364f718d4a3d8e46885469e5718c473a42d98f1e0c241f78b6f082502ee05d813884cf397c40282d905c6099a26dc7630046136a762c5470d4d372e242848320b225dc5cc4cff84821e2c79c4c4f89fa1baa26dc76309b618ec28a49078eaa3dc47e4465f807e00f438843eb8d9e42ec6158add100206dc79c870d007a148c7b18850815b1f74056432589f61fa2069c3b91d8902b60ba872b1b8602b41928a6f13e2034c1f587d914ee200c3c58b57128226044dc848f1d6a22ac32f8a69191a241c547c62b1f75241e033882711b22a042a381a90d49197e2ea865e915710dc61e802287d727c45378dc30fb20faa321c2bf189d0fae5258a77128226044dc83272176241c53489b9130225045ab880710061e2c3218a571c7a303c2b081b30176169c1ac80870e3a22ac19083ea920f2fcc3138c8d1dd640643f646438cfe241a069c32502ea29bc0568dc30e561f6453b866113e2034c8448a690cd2295c321837d070e286c70989d88c8719848448a690cd2295c32189f10b862a3c50d8dcb217216e424185910b2e048c021864121a12a3e121871119fe0d92321c801151e3f6c52b40d398563ad43308941130226e452590bb01a60df41c38a1b13b2190c5738f631dd2295a321c941130226e41ed88011bea1c3452b85231ec5034e52590bb18563ad43308941130226e42fa864315ce3d8c52b890714d219bc0698087041608f44498f2a9ec719ec54090c9104d241e40f855d1d6a3d8c2e487491fa21b0a069c66f01a5190e5258eb5128226044dc88010c86241c864c6311f261fb285dc4470eaa1baa321ca4b128226044dc88010e1a241c56984470c5e190a858c51f1f4d0c9605681750e561dfc19290b110061f644c8891913ea351e7e68d4717722f745728c2b1b9e0ae427c818d15a542c63ec8c0b2162401c4e050b19b86123c56e8bc915ca373c3bf81b70a46090c120803d010e212c45588bf07d6167c85887c48b3f148c2cf842508fd42c6191839704e6108c55243258fb205d44f7877f015a370c39585f5064a200c3308a8f2112423a192c327091e0c92853c81f2147079c5c64325949229cc4be89b5127a1dfc6e1880315ca41f46458ee51b9e148c0f881b719ee39c442587c5117e428c192871d071e3aa442850a3949229cc00580b508fe167460990c90c5e112a814c3c50ffd0e562ae85c90d8502b63ec80ac83730b743a240ad82ea02b44c489c114e629dc4fa86371416200c79c824104860e5457240ad82ea1cac0dc80ad14de281c4f8838312d61f845164fdb8cc219a48448a689ecf18e47a64ecb91b23f6a547c8031ece1c32056cecb06a215d46e1848f0bea1dfc54790a71f9a2b745dc8bdd155213e415c818d015a22bc45c88c500ce01f47d34f6788de19846e54a8f8efe26d44be89ef140a200c572907d072b373c29181b700b22dc20dccdc3072a26e44c0894114de281c4f88a4b070638fc10987490eae1d54853896b11fe10fc0dc8a691ec6295c60783170632341c5474f638bea16747b1877d120d06e63138d291ca2210c41f888b10520a340dc4f63903e15742e4867f0eb22db4361490790061c3477288050a4606dc0698850872b3b2c1a88dc30efe1f8448383951ecd241e3bf8dc3120e0e563a590a71f9a2ee45ee8741230e23e41ca85771595241e50289071456207c2ae85c90cfe3d8c3614f678efe24f44da89ef140a292452a8c0f0ac2200c18c8ac70cf62f24572847b04e5241e3bf893d13de299c84688030cde41f44838dce9d971f848144e0b93de30bc50c4dcb8b8616da483c7e90fda2ee43a889b5112e28123e4c13b02020dba1d0cc8121810966241804682eb1f840ba8a2f0fba427438d90bb21463d9c12c8d61202644442cc8077196603d411384cf120e269c26b8dcb0c1e16d43e442598fba05d43f08a2f0e361c6485d8a7504b229ac3bf8803100a347c1ed83e3074109660ba909d0fba1f84517871b0e3242ec8518f67103e445c8588b6d1fba19fc3f886c9099e07940918077120e135c0c741758e321c6c3ec87e10fba42740ba8ecb1ece096431b8e0b1ac2404c03b8cb30b22)) (q (ReplayFast.packedGroup 6 0x287c4fa8c0513b9447e289850b0f79442e3ec818ea15b0bdc12d4fd3812a0fd412a836a9f6745344b14f5f884e290275bc017234d39261038be2831f1f740c74dab88f23af24b3c0f50bbe259a614c3811851365e4f389fd230e273c1d88d96976342b41a34b9d944a288c5108fb314512e667af89e8838741645cc418f815a206c0e180ad0e46063c53b8a410c6e2c145998a5a96cf2d9c405418f815a1c8c38b818f038636ac6488b9d176228b44a089811372295c53486691d6d2ec63bf80ad0e2e1c940c781c31b5632445d8910a9b5729bc3e785c5211e302a0e1c18f015a1c5c6e187250e46070c5188a4f148236ac84c8deb985a296a6d5c9f51bd6287c6028daa9bd729cc5208a4f15f2447c00341c3815a1c5c0c787251bd6392449e897d136a29bc5158a6717e61d445f987530386302a724c0ad0e2e1c940c787231bd6392451e8fd31471392605687170e4a063c3918b9b1bd6370c2ce8bb3145a27c400387cf0ba639246028a1b223f3224856c207157130161f0837b180937ae5118a4b14922ec68038006973711a45cd8b9da37606e60dc880297372e6c52a908f18592e6e5cd8a571f6629a25cdc74b0efe31e403687e888d3291c52191b9180d063e0c780ad0e2e0d1434b87cf0b962e6c5ce8a5b14ae2ecc521418f815a0d142ce80ad0e4a1c5c3918deb1762447c1ed88050aaa167405687230efa42b431d84d31e42063c234801f091537ae8988dc3237e28cc51085610f8a0c541b6836b13f6128c5da9003079637aa8dfcdc315fa11e48dc8561237b368c2d551319b8644c457e91bc9297252c5114bb19b8646fc51a8a5b14ae290c5d88a54a37f0f6c82c8dc3226220128dec9e5147a322c5075131a3761dfc23c89f117d6286a856c0ad21de0d142aa87170e4a1c8c8dc85611b8246ec2228c1d0c221b0c36485e503ca0ff403b9131215946ee3bf8a3ca3731dfc52551b7858a0b2c20951b58ab640d28d9c375141146c6085837b06c546be1178700a35b08b41a54c4f89f2313a8d5c6cf1409199e36c86db104a1c7433385a69acf0c2c20643c7944625bc6b38a1085270f1c149496b870625aa8d4ce211341469e00c801b11e946968cf8a3aa34716644b1834b0446404a1adc71106b61f128d0ca9514ed467e5248c2d14a946765128a21217a2eea8cdc1e50d91168e3e185a2a333046402151978d9e2adc3b586eaa32b27e41c289caa3270bc4101825aa3231f0c2c04fef9fde404a8c7d08f100546367b7914720df41bc73d5063849a418a5eac37917a9462e0cb81990691462631d85570d85460e05b80e0a2df0fcc4c95163902a1ffc20b81e11659451e2ee8fb0986f30dc03b51439c3e41b441047af88de2d0a149c29304461eba8a0c2391e7144f61ed880a837f072c0df4b6f86121e3c5b7513180ea0d2485f80fb018a088c26751258ac2284288bc77507a21ffa6f6c01b1bd9444681083ef082515ee2bd87c4a173007407d509f845209d2056c7d90159351e44388a705ba2f4a4bbcc0312ee45a2629ca29062a280a0dcca350cd228e20bac6ef09f61d72056c7dd037205d484a81b90fba424c0ba80ad03721f743f08dc316ae241c56e8edb0cbe200c40383110efa1dfc88983e11372351c5b18dbb1436281c53483b5103e1fac88b8c529fa3302c51e4edb8eae1bb415c87ea9d6f1b3c5ab880717fa2d8a710c0a5013e3b6c4d44ddd88f2357a6a3c3150762241c62d8c4d100e3bec6dd88870316060419f820d22c12fb65fe87bf18ad2f5e198858296c731346ee4af38622207c81a840e89b7156c26d41b982ea06e45388a790fba29d43a58af314121f847c78a2e95e7401c53c48ab8b0e15fc06e8bec838719b43378e771bba2bca0dcc175015a1c9c12e85f50fba370c0dc89b512fa370451d8a6f14e62f245728dcf05c6148c0f88473036e212c44388a711022f4c0fa824b07c20b743a982af0fd506e63ee81751b8602b4393825d0bea06e44c489c114ee290431b8bc915ca373c171852303e211cc0db884b110e229c4408bd303ea092c1f082dd0e9e0ab437641b983721f740ba81c301590fae1e391428387370c33088ab07d61d243d087a50fd61fa41d5861116c61dec283860f0fc2166486781c3081d2d8e3a487eb1fa22d8c3f08bd696c71f843d6ca07076228b21f5c8ab0bea1f845b187ad07d62f5e3a58e2117ba1dfc6a38dcf0e820e444ce43eb8e4e28b4626831107d51eb68098eb700ee401c5168c4d0622166488886610e4e2f5c10f83431206135c28a818f0f5a105a5b1c7270fc217d4155830d1fa20fac3a58fcd17ba081c1d582d105021d044008dce87d726e44c08941147a28b4503890718560fac62d8611062a0ec44838941137215d434b8b6311ce1eb45938181070a0e7c4ec83db1ed53f4603a8c37845242fa5ebc9b913022504516890718562f5c8b1866d0cde39dc5484bd7947a427c31c80570b22170452b847917ae2d0a5b1c661103e42bc361877d0b822bf452b43eba2c619b43378fd083731f740ba8dc3015a1c9c2fa83eb127a26d44be8dc1147629bc5398a4917922b945998dcf05c6148c23981b703e2214444388a70c4e2fcc3f687530ea238ec26481b887d705d43ee8dc3015a1c9c2fa87e107d625244c489c114ee29045278a3121722f245728dcf157211145f2874f2279) (ReplayFast.packedGroup 6 0x1204923448d84b6026404a848ca48f010c0959245843e093c13d448d891a007c09552438ae21f12647c3850632323a920cfcd041a22dc3688bb917ba313c19683b90f8a20fc70288e68a6314c429e86caa01b03dc2ef900d02b148fe2dc811d237948f62ba85e4a477289c7c78a00a47328347c789f6957715a455d523790263d3290ed21d149947ee4d191faa46b05948b052338ea21d4c41f49038036005c00c8902a463229c5e951bd802e46f2917c16503de0e8a916c31b1af548ae48881ff04b548a6509837913fd489e0b283a2a44b0afc15152238626303a910c2071b2d487e01f803b207625c290eca3f088a29c2543ca47150e299a90dcaad243308ac03b4c998076326228cc6270ac232346098d051c7a3ccc35086a30a3248620ccc40f082a408481a82cf03320f6290cc1a7025e07ea90bca47147230b452952158e923f22909c30f0f6948464978412a41f154c3db518580a647aa7a4c9951e922642183c30723092d1e5a38a729b53452c6d489c6a41b08ac13b44f389f213cc350520b94ee1b44539520980aa12e2174c2e9014d2d165208a5b168a29ca903ca21145631e451252058c2211b2901ca5318f2299a7b0c5d91ec13d5623784951ea934961858d24a4030c34114827e9837150460d4225844a1bf28ffca57147a457c4f851658822459420a51fd94e6282c71f89f49fdf076c2064e0194ea29c43a58a7897b303a42cb4a7b8bbe3ec407a8fef0fa3177c53d80230fa12aae8af84790f7e2f62232caab1c0208c403a8464a097412c4b151bd8036469e00c91f2a26328141898a18a217292452a908f1a0941d681084108bcb2e6c249867f0fc2442a2a5d07511621d1a249cb9b084e2e6c3e387e10bca442c2a5866109264672688cd0316b11f5640c87251a221f5402b51258606444287ac197082d3f4602b827e98cb44945094bb3862631925cdcb9b194a1f745cd87e12216198440d87d919be2be437a91fd2262379487a91bd234e3f445d98a2d180a27c28fecb9b10362be43f0910b0d161a243e78f4b0b6247ee044836ea26344c451851f981b60cfa7a5c30907e63d2a8fbc941130226e454851f5927a25f44da8a90a3e7011c02185bea3e30ddc61a51eb860e094413e4e4d9c9a29ca8f2c74b140d478e09289a2a3ab1fb43f591a10e9642328deca19141e356c65651a7939a27645d989d69ebf08e410382789eab3b442df499387ee264a5bec11f16f92e6e3e387e117353d2e20a840f033207a276ec81b1db933163b78cc49d2701c41178aac9b2f1c0401186fc999f11ec6674cb7886e127226dc1d30d45124e88586830d02124c26d8d96892720747aa905906d61ac42498cb689b7442c340881d0d06198474990531b5a0c243c786b5082e40d426d8d0e9d27442c21386611d253c1e81a84169d27319c6168a0e9bd722c48574d97903a47ac1848d971eaa416435884149b2f19846338a108a97442c34086830cc227f44ff854b185a27ea5cdcb9b14b229ac60a8e929853295450c8b7514cd2e6e40d87d92216198461486f50f9a1c8c3ee8b9b1bd62902614c7dd08d12e768ea87c49277478c2f28a4d145e24ec34186811b7a02b48f286cf0dae29c453a881f06121d7c3c787b492773c1c2f2d1e3173a179449d86d7234d24ee34086830cc21f6419386cf1b2e24ec37a8a55185a28ea2f2d1e3173a1a0434185e514463d2c85e8a25064e24ec5108479181e26cc1f991bc92770c9c2a545e58fb2478c5ce86810d0619841938d971276296c6168f5e8a97152c39185e492771a0c34083271b2e0c542a58c29181e1bd452a45e58bc2157466d80551c45152e40e91cf03ce17947a087251306152c0ac8157022e268c07f830907e624ea614c3b1062a47c439290dd185227428f8c6e107620c5419390dd13a2109c02b8d111851365e8f58a4f1b2e47be37a8a489b2f0c2440e84271b2e473c0f385e50e4a10544c183f30a95365e37080571b2e1c94688cd1119b52e763ec91ef217a288c8b98bb713963d045ce51ef864e47b640d8b49000d47ae00b801b23d5240600b801b003224028f5c01912a5479e7289196a3c7442c8f191e6a3d30c2c1158910a3cf442c5268a2f23cb0c546078a589a63178c2ae8d30a3c71b5c7494f07949a3c1c5174b4f8ab22d3a89bc0dd0c52160288bc0dd0b013c1e5358e4b1e0d199e3df8666907b1e1c41e4ac1803a2b02843c697010140de1e68fe69613158c81b43c987922c227fac361021e04348434eeb9b2a3baa2a3cd950a8d150e6ca85429a23207c688446b814611aa7a2c02b1e892dbe1218ff48d6b1ad45b7507d8dae41f2635c81f18d5427e185909e83fb1b6c0fe50b38eea42ca858c315226d36ce2e68db2978f0e0c5e34fa7902a445a276c4ed21612c1e2768fa6886310c45834f51859e3d423b3c7670df947860599160a3bf370c3e251dd8f7a34cc2af4cf199e2290a8edcf85045a476613f827b060a096a8ebca89144947565df91c297f715b45fd4f85844e3e128e9c47b0e294746103834ea39f20743eac5e50fa910ae1c0842a985330a44f44d11862209f413f81ff201208d420b82cd1a21473640c87cca397426440151c9859601da885d10b1599471e3de82ef85de1e420c8c0c7032203ea8e2cdd913c1470e3e191c195420d228dfc0210469469e3ee8a2ca263)))) (q (q (ReplayFast.packedGroup 6 0x237445680370fb21f843ee898f11ca240c41e8a888e0f3bbc2e78ded184a3a4418980170032006c30588e10fc23e8438383e111c930962e78ded0036006400b916907b63982383c35f06c2006c00c801711ba00dc4028b2315ce362c05e87068c17173c6f6801b0032005c01b85f50cca2bfc348880307b60b9c8b48e9106263e8463388e50c16309448983c515e1309633286171a522aee21e81fb0d45182e00c801b002e2aec66345cf8036173c3059053002e469a4d7c7ed0c223bb22e7c3110036006400b80410112173c75b871b04f9173e30590530cfe26bc40f8ca91202006c00c80170b9e17342e086b111fa254c22285631c6a3bbc8fd9121184a2c622e7c60b0b9e414a654c0190036005c02380410b922bb62ae872709792b3618887271991182e30580190036005c044804106221c9c13e460b9202182c63e89ae8c17078c00d8019002e010404485e1815a2bb22e7c01921c5078e044801b0032005c02084651d92206c8fd8e9103c63bbc56687230e2e240447a8e2f20a62be42f0904a88cb1c9457641e3995217944d781e308ca414c33890531202006400d8017185a254a232c1e31202006400d80171952254c76483270082268c23288f5085623f42e990c288cb006400d846483c732a42f289af0032006c00b8953008e01040f18f411bda1a4447e86131046414c2e7860a9c5f1b3c8af4ca99036367c47e80170032006c2f090531d9247ec7d68e909657176c59545e18b8a32a2232c71708c9078e2f087231c5d054607981e302a1496e2ab898aa3e7157425b50858ad61b743e24e618036006400b880716461984663d1f320a5150e00c801b002e30ac3c488dd115a00dc69085430c5618b45408827171f1d5c66387ea8a87348400c801b002e22b401b8bb90fd21fb448182bd1856150c3328e6092171a5c00b80190036254c48584450fda15fc2c383ab019a05ec1038337069e3bba5bcc697002e006400d88dd115a00dc4a9890b100e34841f38c8d17e61fb421e908494f70eac7e04811902229ea584c7c3070a0cea422c53b09791ca640e85e10e511cd62b18fc10fd215fc15e818909f62f14418806710b222e447d8735108a037c1978b79171e1f12422c00b016a211239ac5630afe13ec22284390eb62de406f80b501661f1439a8b0896f315fc27d8e5116f2208253dc5df201a29ec7b78fb10a1e196a92cca5314b6185c528525792c6031482552559622287a929c80d0ffe494659680f70691493e5238a870afd2abe5298561148d1236557848d148549366ad8a1ea493297c532874b14c1491e4b98a50a4573ef42c18cd1948211145394be181f6067c3ff4b138da22eba557c48d19a1119e3f487ed09e205fc80c41278b7616dc0e4812681f3171407c846717c22aba233c5c5024e025c0e48b5b1625049e7da81270b2a007c32a846681f3165c07c80c5003e2abc87685ba97b3177c5ec5201845e01da8ecc76d18e1442e23984771505136e30c84da9fdf106c23f4e499492297c3098a669c47267c5328a6d0c26293a67ac31315612e3e79f86dd0eb52de65a583170eb6243e36f87c48d272c741b543059c92160a137c3f5154d09665278a5b14ca184c5bc41198622243a022c2590ba217742f1804508de09bc8d68311121e08e408c426f84b20114253805301ce05343498305043e0d0c023848100362bb41378b8f04b50c16188891082332d0c88540458232039c7f780530e4e0c4413e891103fe011208ccfef1c460c1404c811919ea1c9c18884bb20c70db41fe83489fdf046407881e119e9388e08c805303b6053c04a87270622244425d8343171f0fd47f744bb80a648ac13e430580a612ec073801720d20c14393827d11be15643db851109711a4e08c8053029e0c149258343122112ee393805320c60116029920100ee014c1888559121e12e4228804484b304640298155248e34ec07381db04b21a4c8318b8f23b21c9c71184bb0a12480403b51d98e4e046469d805302aa039c92382590d26076c8318b8f008e006c7c68e2323b208a42ac8076971f16f4241860a8d270464029815501ce1c9c02983110aa609f448884bd03fe1204022425980a609643938d6284b3046469d81db00a605540738b8f0d26418c12c8053023234ec0ed8b8f2491418e10f9063003149262dd8692a48f03c47c1c1e11a592fe684f807682331c9c08c4b81890212da5bfc0f50b2e451c2879056929f12349278580891b158c2b08a5082332e040298119012e047408d81db23b62fe42468021129d123608c8b8103b634b4029811b23b2071c1a1869c82332e040298b7f249204644d184850902491c00e811704b62bb208ccb812492014c182891104fa087c128848d0232120c2da91f296ff2e0402980f501ce03c40a08b7f229a3e0c25d84810906268c8f5812a96ff008410f8f8516fe0064923848512853e0e8a68451206a01dc185924c9703052402983110e4e243c48881ff249a40d410f8f830086114402987270ab22e0425c4f8380a6045c39385591702087c25c851106221edc7c1827ca49f267c3098a64a49b492c13e840d06d2096a925c099012a0c1413e808b081949260298d2d097a12ec0f0850920d340d483480769703014c9248119090a120c08e80431702268a924c053062209f448881ff091a32c408b82511346) (q (ReplayFast.packedGroup 6 0x1c8c466832701f246f45098569142946f63ec8ad50e461c948de89e91916295a8dec569146e27ac55589d2a34f27945dd89e8a33727ac4e98a27180a28528bcca010ac627f28bbc097012a1e42886c9e3062a277a81ec9f113ca42a44f440cb8196023a73cce79140935065348a5d1a82291a7a5c315144610ac4e541218242010a662c3e12135233638b8ad489db0be417587b48513147c144888b119a021c33b84ec963f079c44bc81f082d1dee04a8f4a89bf1c64662429f8a260b344588b590ef5045e44b8117000e278a08bd03d13d6225c4f689df070a27146b683ed1bea27a43318569022e1f6c4fa86170fda180c1d5815b0751045e6b689df070a27141f681171bea27a481e89eb221a137c14f8b1e89bf35b41f6903d112e277c1c289c509be45e2886c29d163f18d44f844df93da27ac6fa89e90cc609541b8810102361a3465e801713ca154c240893f0efa1dfc29f84df13e1045e00e8117163e0dc281ec897000e1f844f144098f6e10243d94dd793e21d2c4f7489793be35b41c28379103e225a58fc2f104a9225e4e281e720ee225c58f85d91f120c3c20b84151ea20fd400b85550a5e1b2a58fc9c503ce225c8b4907713ce40f400b85551bae047c4f48b1f061e105c20a8f5122192c7e8b489f516da27ac58f8a7b082145a663f8c6e9baf27140f39077207a005c2aa88971bae104420b83db061e2db44f58b17100e27a433089469baf27140f39077207a005c2aa88971ea2375c1ed83fb21c7320c8574dd7834227140f38dd7082940f665889c49baf0b1c59f83d8912f079c83b89df1bae225c00b83f5023610441b8903d0bc617644c1814f01ff067407f90c3803a095281ec1e71c5640f244bc9f503ce24644c885550d9a1b242e685d90cc21a044f48b9913ce27ac30e86030c021fb43f48b1705ce13c40d788969baf079c83b8cb1002e155436486611bad31fe1e88c7ea13b1ffc1fd852ea0ef0c2483b506f83ce20541e78417206e0c3c5968c6f2095414e0f385e30d99413e36d87c503ee1c420f1c1e3139d41363268bf0a0970f3c5f850278cd227fa5f0c34317c1404e1e78b2d0f4a43d41a440c5a09e007c0629177226903ae075808e9f8b06441a44fad8f4a105a218ca45181a291a071c13d027e02c407142e98f661ed42aa843105d21d1a3c7c78d0f1e005a407c80f15693cbe0de81bb06e53bbe0e580169d9303cc0d085949d6f177c07a81549d2306140fd4e6b8bca35a2730c9fb185a27fa076c0ed011d383618991f09bdb462c0f44d539aa642fa6dec5631f7a15fc62b80d901a23f12664c9070fd61fb46158757204d32a63c583e3100931d650b8c671451309640f919a96f31f74735874695db1b647064ac388a612d24d1cf892099254e37e86fb045e118c03b495181ee193c2ca491f859a08ca489c665148d242e533866514bd240e1f880168123296449f8a62811f023c04840939ac230da048c0930122005a480c7630ab61eca47ed02107e2104a478ca4d0c3a298a477c6c90d8e15742f748e584862d0a46eca250636284a456c0f700ed1c1e2ea8ea08b43319c2d08dd88cfb178c0298aec8c17404c8a345e79f6241bc7b745cf904a39c420d858285cf200c17388068a8719c461644f3927e284a1dec5110b21078e22289cc8387190c1a340898c5e011e3a887e8806f0cf419c8189057a0ef200dc4f30afd006602590d2802f006400d8017006e244c2f381e300823b2400b801b003200dc489891f1dde1f5c48180591b9d00de0208ec903c636f400d8019002e00dc472916b038500de38380371816173a01bc5430032006c00b804712a6078c6de80411d9223744568037100206dc77288fd01120df4121860b185e178447a87c10db220cc1b1882911e202c47de85810c4e19f2044c01b0032005c4d1808911dd23f600c801b002e268c04483e711df23b44a845438032006c00b88dd006e23bc402880715ce1e2c330884b0cf6150a477c0411d92006c00c801711ba00dc1ed91691d22090c1f383e911ea212a383cdcf0b9d011e0f18dbd00823b2400d8019002e237445680370e0e0df412188f511de1f04189831b063e0c746178eef11ca1e2c89788fd008e20a442583e9020e0d92023c01b002e006438388ef00823b2412187c10e22011c4d1847308f62404561905291df23bc38348f596ae1e24291871291df010476481e31b7a322c481801b002e006429583e10fbe2392470c7c1062e0c64414827311de212a383c01b002e00640e1c1c312a1182e3e187bf185e200429545e184860df438787c106c60d7c0d986d90e263b9463a810b021a1c744108f2f1db1173e3ef89028a8746f482940418082006c00c80170c161c1c4728ae111ea0efc2a185cf1bda247c4c78c251d22201c5bc83db1ac207a434e40418036006400b85cf1bda078c02080890cca1782383c1e30b9e37b400b801b00323094748804101120f8457f85e18bc223822a1c5cf1bda005c00d80190c16247c4c78c251d22010402289010e0e239454483e11926150c57f89031d6e23843b4909d23b51c1e30580451202005c00d8019123e263c2e78ded15c244bc48588f48c17078c6de801b0032005c777860b06f230944a8460b9dde173c6f6801b0032005c30588e1184a3a4418987071f0232a2663c77d0e8d32a600d8019002e) (ReplayFast.packedGroup 6 0x109c5118a210a863d1c51246638cc630b279ac20d1c922d2a5d0cc4f1af900466bb8f1b04a200420dfc3110aba1c9c56687bd0ec21db43ba8b2d174230940f2853d037e104c17d80409e5f18c406c8580864b18bc1928c169e3f241c8794ed58cde06a43514eb78cde3f8a39ac7351f793a1618c80d5067939263df87c30af538be0d881b721d1382e2e18ed49b0b077c3644d419e6a19340798e990ef2268c11280e898d3048409180ca97d717642ca8e9901d1253e2ba894e82ef1f04742416f8f8e0162077c64d246d023e077808e82d305bc047412382d2023a07ec123011d0396072808e81d303a404740e781ce023a063c0c7011d02be057808e803f007c0bb401d803a03f25ecc01d02ed04a600e812896ef273c4e98fc113b92dbe4f5861d13cd2b5624285d10b792b06110827504ee1c8402b4aa18ac63c7a548c0f30c9e2dda4b3ca6514da198c52d492f8ff6280a485c7df144d23360668fbc90232eec51b480fa2ba16a45dd810b139920367bc91a682e305c404740eb9f0a03ac1a447a58b7216fc2e484888f27158456346c583ce178c36246bf8b922dea0c1c6090306132a164c7bf0fd215dc375419b8a261044207819b059201da346c0f11715146617385188b130df42f08b6f17d6043c3df87c11d0a3a0c691884a825703d44c1900d025616244b384631cf647241a545898b122be2095ceb70bbe31240dd8bd91ede04aa32cc665163917ae0af8a908ba703cc2cd45b1820230821ebc3d7069116262e98fb110221afc624448ba2e2285a102c417081e06f449741e393ba293c5208a0b13ea10ac53940f9898a407a021c7d9101a1f3c02185c50bae35a456a87db0fae23346e180f90b121c8c0f189fb1b1e28820f1cdc3028a363c5dd8a24828b2eec4ff404380861f6c51180f9119a29244fe85891b0903e607c880d0f9e1f6456a8725119a2e2c10283cf20261ffc1a38f5d17c2400c1b78f6d028a1e4a07cc0f900862b543918725119a435c0f18a491466279c5088e2f1485078e4068d9e81f303e40f18205901a47ea0f1c7db008616244668a49142248b451140f98fb603e436789b30b121f1207cc04315aa1c8c39288cd13de28ec5248a1913ae03e45558a548293370470540438292010c2c488cd0fb61f5c4d991de82932b542c4880d079e404c3ff83490c222a82021c5750fb22b5439288cd101a1f3c3d28be1008605241e78b8b068e462c0a680fba24e03ea0a4c7d70fb6162446681e30b6205220f1c0430f4a2b5446687d71b861f6c40685750b121f64391872515f2196411c836b1e5e0f6c1fe892f12161ffc724868d0e921bac0f18d408293010c3d28ad5101a1f3c2ba87d90e4635a42f5814916cd010e3d28ad5119a1f5c6e187db101a1f3c2c487d920ee203c2458aeb079e010c86b8bab1ad2153c10282390e1e16c66e182a5936e363c889420586d60dbc1fd87fd18d1010e3ec85750f4a2f8456a8725119a122c1e7823715d61f6c3eb880d20ee0a943e785890e4617ac560865904720dac1b7820520c20f6c2d885b30086005c64190508cb315d46e186591c921f14346c575221a314c3098f4a8cb3370c7d6870e8917203456a880f20ee1e943e785750fb21c8c39287ff0822105c1fa87b10f3e005c7da819f0cb2141424585eb158203ea245c7a5101a1f3c3ec8ad50e461c9486b81450d1a133c29f802109153ed6406841107b62b5440787ff0c221e943eb85890fb21c8c4668b8b1216435c6b48fad1015242e2ba890b1f5b46ec60e8dc0901f1fdc7d647a595aa20344078b2d0fee1e94666480f901a1f3c7ae85cb101e1f6456a87250ffe2bac2ad8fb520ee3c845af83f5213a1a525afc36d06d6430c5af4fb5880e0ff40ef90af06da0dac09482f921853d7635d9168950f1944575490b9016242c2bf81e3150d3d2e51b8f4b1401078e2ba844503c628dc71489fa9eb70c2486d4c6982921e8a5d5ccb1002d25be5288b2314b916263ec8589091a435c4b7856317562b543ec87250fb6466a4b7cad50fb216244668d990e4a25bc1038be7230d25be2c48ad50e4a1f645d5896f14221c8c7ad8c7f091a203457c8c6906f6411270ecdcf14c12eae3ec8589101a123457c8c6915aa1c9463f88cd1b321f0c560879322f20e045688bab0fb21624522896d134a2b543928c7f119a366410983810e463d6c3e187bf0fca310c3778339067a110c15e80d70fb6288c3e187bf1c4e20fc702823d1c392eae3e18baa9227244c5224f5b946e158c5194d9994be158c5244c7f93d6158c4f34c69939e158c4e94be180ea01c432c8fa68f272e2c8098be118d1162640687cf23e21f648de8345101a1f3c2e28d690fae367c56a87230e4a1e4c52b8dcd0b120fd41b58239218116268de8345101a367c56a87250b1236645758c7f1f4e16643ff80770f4a43d263fcc9b125e31fa6ccc7730caa1ffc2cc8d99003a3d6a3c9c569146e27ac49a89d312ea26b46d54589a37a0d144068d9f0ef6005c3ec87cf0b8a1a346b48ad50e4623342c48ee10f261ffc1e98aeb03d2115c284848b0a7e1df43cf87a3a27a10523c9c7a30ee61e4c7ae853e824f16dc2dd812703923ed42cb51bd8fb22b543918725101a46f48ed8c9113fe47ee3e791f1879e0d242c59252a3b71efc2b48a3713d6457c50a51bd901a367c3eb87d915aa))) (q (q (ReplayFast.packedGroup 6 0x3324693801489db0c443a484ed04f9349e3f28b7319920fa41f2924d1326435a5b6c74b18161dfc6e78ae5136a2bf40db8ad310a2164e3118d2682e70c443f2881f0f8e1d2485787bd0efa02b439392490c6a24fc12f85930d8618440b941518622207c20a83db0fca207c3e38b730e92201c402877d1b823e7c3a580ad130226e4924867720c20eac57a40b5903e02d44c781511ce63d841878611177e44720a8c749103e079c33080b5131e17643e38b6d10061df40a886cd21d31d647c441518bb2207c2ad855d0aaa1cac4c187b5061e0c2403b8017039205425b6c81f03ce198458e8b18816b02d433087e516da4924214c5630c3a4294401880705ce2d4430081af0a4210a456a4b6d8cc2207c3e38749015a1a0c3408017061230fc3da40b583ce04b440f87c70e92428c05a80ad16da0c3c80087b505f63daa5b6c12d016a2dcc5b686c90d8e156c2e6807704be487c85581790ac21e4c6ad8d90816b18d43f28dc316e649247e0861d0ac63ef43e2857f031202d4197844501be29bc4da8857246539ce7c48f608853016c31187ed02fe181430184290a421cc426589811ce51f4e2b184450fa5435e516874b1455035e1dc80d70fda061c5cb50cd830e04fa852c7550ea229ba847c74b0eaa26044dc894116c628b22c9c7e524921fec64285c10b9a263c879861d0ac615fc22285929643024c8b7836d1806049407e8017090e115c59050018f6a34cc3c84937926e421a70bc697000d24de49b825f0e4a206c70b8e4b131d24de34b89370e4a1d24401877d10363e7a6ccc345131e1f942f29249084e18d42a18f4714a9164e4c78dc31b321f949248a6f0ea21d4c4da893d12fa1f146de8fbd03ee0c8406c870f10621cc443485928e6b187439a4f659036367a786c30f1f1138ee81a80f11eca1042487c31d121d339e285855e990b38ec5334ad595aa29bc3ab91f695ab1d4c3a591f4926f16743348e3b211d04ae81a83fb1e1900c649b80311bae04ac700837d249a01a43a48ce71bea35dc7ec81ff190a35dc6fa8fd903fe198c08f8ad507f60d1a56acd330a5e2b543954e3b8e9629a2673c03104be370c49b832700d2339c4c78b41243e15843c98d5b20021f9c7c98c171b2213ec53789b51b82406471d8dcea003263c90f825f16821fb48ea86110c62079c8004ce7806201a449b8c511cf6081c1d580f51b861fb430891470b32339c85550019b2242ac7fdc5e31c5536463a5875713723c7a6adc67b2001097e52b874b14a904ae49b803100d23d0440d8af90c6a356c095898f0bca492430e8ab50bca12342bf844504bd356e40d8ab51b3e2e6c10187e2926f00c40348dd7224e0e0c700881b1b3e263c7a0863515f21794924848d0c3a307449b8a54931f292c3a58a488c6b28f43a58a3a84bf36448d2403180d2482c53989f50062282c89583831c023d0440d8a411b3e2ae4527403193ea01a4018924d06fa38047a0812b1036293c57c825e806329dc0348031103e18d41ed90a48c6b29b46fa8c1514b500c60348a770c6a198c018811b131e41dc31b81e7239500c682c803092cf08e45e44663a0b237d231ac96700d2198c31a8ad50cc2424a331c96700d2047c31aca5b0cc618d43be853d2146472a31ac55314ee1d243d980ad0c6a49224b3c06914ee259c7fd8df492cf01a45398a4113ea296c23c825f149e314407a820715ae10dc8d18d172491097e5208b4504be3932331cf410927206c5208af91b3e124c5278af9156a296c4b38c2c831f2be455a8a570cc629a2034d0e9249a43348798dd70702449c1c38e010e92206c3e68b610e46162c1b5836d020201a486b8d5b2006063c3bd83bf19121d2c2e28a5721ea28f2034c075079601a48ae418fa19a375c87983871c020e04874924d10361f343918a3b224e1d242c5836d02020dac5b090d71ab6400c3bd83bf191217145af818f14a9449e8f28a048b170fcc1fa801707da206c2c58b60a19b43a4926874913ea27741c083871416380440d87cf224e41641fa83ed0b1745748b88347069642fc64483fb0a9e162c2c690cd0a2945c6119900306de04a42e285e50fc5457640d807507960c3c85f8417044637b4267834524ad449e4ee89f5070e380440d83811416449c1e58df2a24f43a492689f513ba0e1c700838114160db4080836b10361f343918a410f9e435c6ad90030ef60efc5da85c514b643d65af818f88f2063c2d58569249143a687489f506f62772874cdd706f643ca86bc34506d6400c6444d5ba1d2375c879837b21ae356a879c9d90e96275a874c9f513ba0dec92690d786d6400c1a350c3903e40d4208840f03ca4276187807685e30c6c6c94203877e0f241f68b3f06d607041d482f1040648945b441c1a13a07045ec509d8192070400f4e9d96ae1e2474e5061995e3322822c4450f7e1bbc5d78213042a083470f8835178a13f427b85870942036c0264847876e211c3f5501f8352075a809c37906263e82806c78915b13f8e3a487fe9f6b079c40f8b189f5b0d447a58a2f06f20dfc82d89f9008a272a7bec6e71ef93de60d988069edb071c0944f4b8dea3d2a55fc717157d3d2e7b68a251e9624944ce8965068a206c66f8d9f165628a44f189cb144236ae3348daa9edb32447a5c5e5144e3d2c5148a230c26158c5158edd183a28827a5c5e5144e) (ReplayFast.packedGroup 6 0x37de3088c589baf015c692432f865e46426dec5d1015a12fa6d5c23d06c5366682091989b231b546a4c3210f89351e21b92149a6306140c4813e9a4f41647ea4cb58ea232d2689c2cb033a01da686c55719d3117c25f4cc996b2254a642c7dd1ad130c607a851c97671f7c7a544b383be23f2163d1cf03ce10542089081058e01dc0d0819d0d9a3ea42598982973b04240828a82973706f449181e8860b0c1437745cb87622eca2e2c5c50b962e6c4cf4b73887e1bba5b6c3b71e2a37da580cc471c2614e4331451d869608bc28e834895ab038400491e08eef0eac63143d599360f543bb4ac3a0922c048234777993608bc3bb834c9557116c3804777993608bc32b87790b1e1c02256c617095901ae03a877700d526ee8088cc1226900465be8010931f188c41f498b80ee3e2436185090b2124de17d9114918f077c00b48458c3a36f23eac9d301b629123e7cd21107906e61a28b6119be17143e781b913da1f464f88c1513d11f3e6e0918e83733d941a28b610b8a2cac0dc89811372250451e8a6913b236ac52b41b996c217141a28b2b037226ec8038e4113fd06e63bf81b88e5321143c846738ad219cc08485a88c6b18b43f6415580a649142ae85e31a6212fc21780e7220a05522c5c48315851196342906485cb1a1c463425f8a761e420e9c71105ca1c320c7c7e5016a38040a8818f0b16449c0e986350e5217142eb825f190a11e449b8f4b08ca49341f687ad98c20db2232c1d30c6a1f9405a8e01031e1ca42e2825f0bbe015c879858b224e2aac6868dd704721192394c7e5016a2d84700458b831e1f9405a8e010b162cac31a458b8fca02d4700818f1922097c0a887491776162c2b490f30fa249222c5c7e5016a38040c78c9104be11e40a8812d0b16357c926458b8fca02d4700818f02a2206c3a48b490f9e162c1b685c5020232f412f418f8fca02d4700818f131e179492485630c3a370c5ce41d38fca02d476e8e00831f263c3f280b51c02179492485630c3a05440c78c8503a61c8c31a8c1d2129074e3f280b51c021794924815110361d24401877d0f66150463d418fa24e1f9405a8e01031e074c39487d4831f1f9405a8e011b321d2c4c785e52492206c7a0818f0c69074e6eb87e5016a38046cc898f21e610ac213863482a31f9405a8e0102a2179492486650ce232147a3825e82a31f9405a8e0102a20d1464241518fca02d470086691922097a05ac98b0f5a149c0e990f302a202d46428635214a3704615866f15aa18b46948e770fda449c86b8189225e39144c747ad9316074c8798dc302a202d464286350cbe4294387870d08ee1eb4615866f100a1d2c3ab8ad5211e26e46948e7703e22dc489388771a2644bc55c898e9317054431a8dc3201a054405a8c850c6a32343d68dc30cbe2dcc6c881d321e605443f280b5190a18d44038d2107b606cc9268cbd1bea097a0e9cdc302a202d464286350cbe2dcc4c5874b16da074c64688071b22423c75b87e11a91074e0a887e5016a321431a898b18561d2c5b689b91b86197c3e38b730e92199433792491b2202b431681d31cee1fb435381890a8230c43be87b70622375c0188b949863197c3868805092a2dc41bf813e96db370c806498b82a202d464286350f5b29bc3a989b51b862dcc852900d1b822f245728c0b1b9e1fec171847315a607c473b8d4689db03a40aa44298ba2014c8c28c3103b638446b1801682a3123c05a8c851b862dcc852865f1616054453789b50ea6302c5e48dcf15ca19bc1718ad3106639dc4618b710b3e0d5e1ab87c482a302d46428b0b091e2dcc852874b0eae26e406b81a91e3e18b40c287ec81af30ac58580d70cde3c7c64f862d11a23b1206bcc8d1e4a1a9205ac749103e035c2ae87e502e602d402a81510cc21f1c401877d215e1ecc3ac8309015a4924214898f1f121754366913903ca005c03b85391315035e31a80d706220544330880707b6200c3be881f0e9242bc359841482e7207c18887ac82a3207c3e38dc30e921f940a88dd70cbe3a7406b86350aba05cc18787590f7a1df40568803100a1c3c617924919d209045b6805b0c4639d45b8417382a2035c31a855d0fca370c74e8dd7016a43cc40f87c70e9205cc4c784ed16da33a44018429199133a63e38749036e19dc4028cc9a4921df405687b2996b1d4c6058dcf15a62b925b6cdc30cbe2dcc8528ad51b2241f453744ed82e6263c3f2817900ee036479785611f7a097c92485c9231105ce7c48f4c81af1f940188dc31d3a197c6eb80b521e6207c34b87c716e642943a4848f00961cac06b82ff061e0c246ac826b03da090c12081730f661df4401880515fa1c340db8ad500b6442c4288b710646490a0b9c2bb0a82156c2aa8e1500ee005c3748179034a47d206bc0b521e6370c74e881f214a1d243de87b52002156c3be82d305f6200c40281b715aa035c861912682a3207c3a4831102a2077c0f281730f5a13b431a47ad8aba32d2276c3db06221f9405a881f0f8e370c5b98749091e015c32f8805100e373c3be8dc113723e7c85780ad0ab615549248077002e022c33b83ef213e1eb4830417382a207940ef8311016a207c34b8dc316e642940b9855b0aba155403b8af30c6a015c00b82ab224e0b4c32f8e9d16da26e45378ce91b861f9474e865f0f8e2dcc27680ad2492)) (q (ReplayFast.packedGroup 6 0x34d43dd80570f1a11947b38abf14e92b263b88b591f12309244ec14f02a6178c4c1433f83ce026c58f42218bf6239a067c31120b2105479181df02e6005c055c05723d5026e2aa8d330f7634d47a8809a81230c5405584eb07621fb47c784fd067e00a404886e10316033c564415b9f1e0b1c18a87c500b21cdc87c40cf862a0ec419f87ed03163e3c64b82c705623bf41d181af0166033c30e91f902ca219c44e815b07c22b520adc31507620cfc3f6818b1f1e0ac41d180b31dfa06bc067861d02ca21948fc86270aea0f6c3a98c9709d61f941938383022e03840ad89d90fba2dda0adc3db1f6a189c2ba83db12f23bec6fa8e8122a903861938383022e0de47a940cf862a0ec419f8f8f05620e8c059815b1dfa06bc1ed875301221fb40c58749019a325c3f28327019e0e0c1bc8385022e0384429886302ca17d456d82211ea7285c7da914a844308844e78fb51c450ba640f8f6a84431c6c1c686fd0df6088422d80cb220a04844ea89d90f1e207c17440cf862a0ec419f8f8f05620e8c0598efd0fda062c64b82c7149a0f8406780e110aa226c56ac0590715033e7c7874901220b1c63883151dfa0f8450e83e307620cfc15883a30166056c0d780ab019a325c275812d0702015c4f98e030e36088437d91eb08b61f1436d86d91506032c28b8121002d02ae048831507620cfc3f6818b1f1e325c16384eb0af202dc055875305623bf41d181af0bf60594433885701c20e147b48a74815702dc2bc86e10316184427e8749019a00a44188dd110b21cb4070812d070a0ddc1c08a4d143a27cc188871b0b32165422d846308c2015c8f5827f200208ac110881f00ee35942f8817101fa032a048c31507620cfc3f6818b0c223e3c27e80cd0052325c16384eb031e02ac2bc80b7019e03841c2898514e229346ce871f073e36ec3c48ad50bea3594747809095ab2c2c473471f8bf63da2067c3b10fda3e3c27e84eb062a214c42c886310620ac477e83a307ca17ec0b240ab862a0ec419f87ed03163e3c27e8029192e0b1c27587c501560e14067898514e23cfc89640ab862a1f147c7818f0e5a0ec419f87ed031613f401484eb0e3e25f46e882b11dfa0e8c05986db0db220b4417886910b2222c0558fc101c11c7e1d887ed03163e3c27e802909d60c546ce8b4b1062210c434885911162b548b0861d0e3d336e34b88e68e3f034c1d887ed1f1e0c542bc80d50f8a05940d7871e81570f8c1f280ab244d1c7e87c90b70e3e02aa568c3b10fda188c7c784fd09d60c5466d8ad09c2f3ddc87c4ad18bbe1f1236fc4eb07623e3c3f686230dbe48ca55ecf8f0aea1d4c1d88bdd0fda184427e869709d60c545688abd06762c9c47380cd2466383c2ca88790bb21b7c002803912aa385c10c46df89fa13ac1d883150dbe336c3e24ac99596374236fc6df0ea62b22791c40f2102066278acabf14ea1f143af8f229d9b17344cd4a83930a25145414abf957e298a73ec71b1f3d17ae1638945130a13ac87c90b7050a05742f54abf957e2962701c71b1ea52b2670787371591336e2fd8e0503de42c2564cda107452afe2b48aca8bbf0aec82a8f14858f177c1a282c692bf175c55f45df858e0ec44af881b0dea299c2ef8c9715922d244f64ac987023b322efc2070426177c4f6495f9f1e1d2456487171c062b241d887ed0c223e3c3a482c7062a0cfc066895f0b32118c38b881b23ba0c440404ac987621fb43088f8f09fa1d246948adb058e13ac18a818f0e5a2b2452f893d1036374415d833f019a166401187cc95933e3c0c7872d07621fb427e8d2915b60b1c2758d9d153e24d442188311036222c42c8ac9040e084c2ef89ea959315d41d88315192e0cfc56a8381169227aa54fcf8f0e4b1f740c7471f810a0592163c5e507620c541638725148a297c54f881d0946274c74d871f13d52a7e3f28e2318b51c961638e7d23dd0b1e1d883150d9e1f1424682c7148a1c9463f8cdb0b8a316a392c21302f60cfa163cc5b1036158c24683b10fca0c54193838d1c4617ec2e2839f19b60f6c8c38b6f058e325c1c089ce89d713ac4d28a9f159226f22efccdb0e4a0c442ef85db1fa13dd64d68f258fba26e2564c81b068a2d240404a9f87620c5456480cd00be016c03d807d00ba01e454f91f5067e08344a6890d1f1e1fb45ee818f0dca1f143ee89ad0bf638144449160959313ac4d283b10fda18442ca8599086e2b244d885d5159d2b265678d950b8619a44d44a9f89d626941d88315153e26b47c787ed0e9218447928ac90b313d0633486a49e4b0334910833e953f3e3c3a48c5b0c22185c54f89b0959310dc2308ace953f2a7c1c18379070a26444cc898d0e360c4440f8f6b1a66416254fc4eb134a31c44d0809f07620c5419d8a9f019a10dc7478ac9135113ae62d85750c3a26b427585e5137913ae30e89ad0c4e26c41d883151f32263427585610af226a419d8fdd06f22662275c315076218747c787490f8e26b43e28f2501aa0cfc10386e5136a02b427587029e4b0c543e28f8f00f601e402d8f2510ce22240b280ab21613c9618a87c5129a24347f04f158dca3dd274fc4610baa165a70bc38107621cbc5e8825d064e256c74f886d1c2e01fc01d838103ae04f272dc41f1cb53b16184881f03ce2c7c20a8f5120bd3ade03a80710cb939d66bb8fd91be9) (ReplayFast.packedGroup 6 0x4fa163c9b11e12185c3ee89ac855b042c09e4221813e029424f42098c6e2d1a0f7c7eb156e0b241da83b31b22454a0b2cee5047a2d0c292847e82b7146c35140cf83be1af43c790ae812301dc7c48b28810b2d643b8916c8107193c556407f8baa38aa02cc5551a150016343801680070b1c00189850106024401584eb07623e3c3f682bb09fa01fc02c90f903de001412e82131ba21cdc048802b1f1e0ec43f684fd057613ac5e28315064e1b7c3e280071c3e336a002cf8f07621fb427e8091057600ac275883f058e261418a85df15a200143e24059812200ac7c783b10fda13f415d84eb0106000c03f8831113e2164163812d062a0f8402c85df07160cec3e28579230501fe16383b10fca0c54193838d02f218b40c08a6b073e207c0f383db22c9000e0418091040e0b1c1d88315064e3e3c3f68749057613f4001862d0c460604593815b073e42c408b83db03de0c4407082e912f229740568df504fe244452980491472033c53382190e0621ec21b88d71f8d000e7c783b10fda13f404882bb005613ac18a8831107e210c434887911160824040825d0bbe1f1400182d5000a00240f7839d07460f940b2400581223e3c15d83b10fda13f4275802b1086222c41f8879106221a418a821917ba45840608165010a06bc70b4003800601fc002897904322b6c5ee9234841302440158f8f07621fb427e82bb09d620c44348bc501060c541938697103e079c0ad85df04121f1408b8b1907b643e485b81ef018217ec473816500fe387a067c2bb00562f7437291610f8a222c2b6856b105d020e1d88083019e020412e846504422b6c4bc82d484430ec43f287ed1c4615d4040825d1f1e13f404882bb005613ac18a89d314ba0e1468e872f106220fc110886910f22f741564465858e3e3c3a48091040e02b437e8a9e855b086468f922e84433e3c1d887ed09fa024415d802b09d60c541c28d1d1062210c4738dd110d2222c10691611a3e0592067c2c70fca020c7c783b10fda13f404882bb0e9200ac10384eb062a359453580ad1c9634a452688431116033c4f985df06221f1413f80571d5a29c4700820d17ba1c7c8b040cf864e0974003408381220b1c27583b1062a020c11080cf13b6081c1098a711d3629341c0833b019a3a7c51f872f1a3a0ab462e87ef0c2218847478a6314b211948548a7488cb1d7c6cb42ad949a084c10789850d2e00ac73f8aed14c6239c71687ef14b242146e840cf858e08844ed808308ca1f94193838d13e6033c50e83770559033e40f80ce855b088416389db07620c5419d80db0e5e34744c2808308ca1a5c048802b09d6287465f83e121f207bc15685290fde172c41f88e710f220a42fd82190da61f122e5c3b1062a13ac163809108ca020c11089db1a3a1cbc19d80db149a287465f83e121f207bc15685290fde18440668327071a13a431085cb10ce22240b280851c5e33147bb45cb930a00ac43c8829043210643708fa28a5327cc1888985103e081c3a48f9f02e6015c13c88df034a14a43aa86fd14e114a60158831107e177c43488290f8a15bc0b242218106119434b83b10fca0e343f6815b04422c9c1044221903e0c9c8a580cf022d082618a84eb012200ac1d887ed1f1e13f42ef87c50576210c4458697067615e447382d50bf600144b68abd22c1056e0488f8f05760ec43f684fd005613ac18a896b02de0e0c85b833b164e37440ad85790441020e34b8091005613ac1d8831504123e3c3f684fd0576020c4b5816f07062c9c3998dd081070b1c041895505aa02b44e942d581223e3c15d83b10fda13f401584eb15a2263a041c0911f1e0aec1d887ed09fa00ac2758315070a3e6468e85f911ce20fc0418ad08413024401582c709d60ec418a898513b602b4531820913e61c6c3938a71147e08541068aed0d9e1f145fe8e051b42222441f91610c462fda104c2c7012202b453184eb07620c54109838114e2347439787190b9628fc31087ef09ee13c410484770cea1e242944209858e024405683150762084c5388a6309d60e0468e872f0b9618843f78751041e00ac4c2820915da20a4444916102be209438c8a3f00963bec1398a8321f20b5413545cb930a00ac5768e7e88cb207c2aa84650d2e172c16389850a2e025c048802b09d60ec47c787ed0e9213f415d80ad14c6188c6dd85eb14ea37443c782130f720c444f945cb8a2e024401582c709d60ec47c787ed09fa0aec05685cb0aea17e44aa89d30dbe188c6e8883f04262b422fcc0911f1e0aec1d887ed09fa00ac16384eb062a0e1468e88e70bf201646dd85df0cbd172e0488f8f05760ec43f684fd005613ac3f2831516ee0e147cc8d1d12da29146dd85f888cb155404b881f0d2e024410382c707620e342328f8f0fda1d243088d330f660c44187878d0a7a14dc29d818f184a2afc381807708b2117c69c85cb0c1e2fd406485be8b9702447c782bb07621fb427e802b09d61f9418a8b7716de0e147cc816f1a3a3b8c47344658aaa207c0488207058e0ec43f28315064e0e344ed8465149a3a6c2e589f3143a0c4413f82770f7a015c3a48f230fde0da447886bf127511961638091062a155440f820708ca27cc1098a71157e1a0429e868514c61ecc52c85691e292afe2aa881f159234cc381830f08c63e24612807688cb155440f831104fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264405080a5055a2704393841b103e26c435283e10cca373c7ba441b80b2264418880a3133201f403d807900be016c02e8003132a2b8c13b91f5040e2adc3a48f9f067f1df454442ad8146266403e807b00f2017c02d805d0fae324c8fb41bf82e606fc0aac77315d5045605189990082027c05082ac814705544d480a31d7226c2051c0a3022a2654020809f01420cfc4c6841b027e033406d8e9f1349106e0aa91a88443268423c8220842f079c2f1872119c2014c69691e90236343403b819d033e492c00b85511ac61b120aac115132a010404f80a102aa2704275899d167e3f7c76941558b960554020809f01420db46fa8ed282ab028c02c899107b641646e7871b0622207c699875f1371028e02e805f00f201ec03e805b23ea028c4d88155022a26541f6899d0006270440b805913220c4410b8773165a2bac6664217a0b2155402c899106220fd40b990af0a5e26848d48aa70abe16dc2e089a482ab010402c8991013e02847da898d1b4604f2051c465022a2654020809f0142028c4c684eb133a3f3c09e40a3814202943528f090146189c4d2411580b2264404f807d00f601e402f805b014a017408a80451342128421b815523ea157c4d28e7b01ea16641d583cf0c221fb44e0415580b2264408a8155136208b41a38c5117ce0eac4d28ea913810456020898d0142027c02c8991022a14a44da4115931a0c9c1a88041013e01e4050805b042e26848d4855f0b3a04fc09e80e301623bcc08a4217931a0d44020809f0142123c20d8449135204fc09e80b1042d1126193804100b2027c03d805f0142016c367813f01c603344298859069621f445a82070dde1124006847b04962d0a20dc51b13622634020809f014204fc09e80d11d76085e03c805d00fa0164080832706a22534486859d022a0dbc42e8861047221dc73388c1168611fc006841b042e1bba2afc09f014a153e22284a08a53312c8d640418a5226c40208465938236543328f30808301044ca837913320e144c685291362119433480a3135226947ef862718b62672232c52922ad028e33086691cb9010602c89910a5201044c6837f1332028c4e089b10f8e01f403d807900be016c02e84650c2e26b40568e0923ea401c79244658a521192051c31117160f3c40a8af1082e0fd482e40418a5226c402c8991062201044cc80a313822f9c1e7868d102a2bc41148b2d20b241c42a785ea814701644c880450bf20f6c6fa91a8808314a44d880a3133a01644c8804506a20f8433a9035008217e44e0404186222054578841721de07840ed855f00822cb482f46758a5226c4051899d07c20d4402c8991008a0c442fc89c1079e20543b9840f082e458c87781db0a16417c02045f9814202945678b230d4e10dc4d486271ede2692051c059132201144d0807d00f601e402f805b00ba2b8489791f5014626922f5c7c70f721ef43be80ad0ff626b2294c059132214a44cc837906fe26544c681e70622207c7da8b1f0bbf0f6c81a855b0b4a2bdc36445a58a261ff44024529867e26341c289950a3714a402c89910a3627042d28151903e0c44402880307b62c64861840f03be0eac3c787eb02a2171638d8b4c8b4b207c02c89910a3627041888529100a0f6c861840f0ab60eac5aa87b88a5301644c8877d159a268403e807b00f2017c02d805d159e10dc8d4877f13721da48fa8445134a17045c280928a37207c1888be7079e08a420b837598de0794596904a867f05544ca87c700b2264403e807b00f2017c02d805d0622207c7da8b1f07b60fb482c83ab133a0cfc18a871b015a47d44d686cf1b1e0e7c2fe880682ab01644c88011235201644c8872700b205544c840a3888a2b3a02cc0591352028405280a31e8226c209bd1691c55028e03c807b00ba01f402d805f00b226a409b91f72152268428d89bd01460e1c4c68c0b05ab198485341378a3626f40518387131a01643eb89c12352178c0f38e2b0c22207c09b83db177e104209bc0590a3626f40518387131a207c8d488070cc2428a02cc51b137a028c1c3898d06fa26641c1899504ba35dc6fa86631cea08e41ed81ff17ce27045e488071372198416385cd00b1028e16a898d0146027c1ba89c104d6090c4cc82391cc6081c050901d133a000c4ca836f02022f8c09b42d58146027c1358243133208e416a8d7713510b5616a88070cc2167433485a513610b56051809f04d60b543858243133208e41ed880120ce26a4630837085ab200c33085290b3a301c4d882d5131a169640f90a323510b5602e805f0a3626f41ba89c10a52333c40180a3013e09ac11e8e63129a028448682d5027a02c42d288210e1a2b9443a88f30d9e1d6c10d83370fd514a640283db0146027c1358243133208e44d49067131a028c04f826b0486266411c80a1198604f21bac375132a0f3c8028e6286eb0974051809f064e09ac7318f4906ea081c4cc85c51026020429445c58b8a172e4d887d9135a19948ab45c58a3626f43ec87db135a26742e589a90b8a263416a80cd01b604d44d245c58eda173408f85c51c9e2b3a2e5c5691a2e1c246c745c58eda157438c8b7b1bfe1d9c8e3451b8a36010c4e045298fb62672292c0db172d0dd6051809f06ea371a28dc81b0f9a2d8439189a11c423d1c2e284659e1226c21c5c4530b210b5604f80a1070e) (q (ReplayFast.packedGroup 6 0x3a945144259807212346b48e23100e0b9c1f485ad14ca296c5278a6d16a22b1c819825902fa07ea2d6c041007215445238a5d12721cd22a8c03905ce323455d40d7903e035a245c041162a17e206bc1370aa2155c82985050a26192c30885e303ce1b2c06b80450b5a122c1d587e309be19d42f587470c860d2c06687ed0cbd19d63308c3f0811197e52d8c13149d17ae3c7879f039610522d6c1370aa2155c0f385e30d961984829864b0c220efc1a480cd0fbe36b46098de48aa3178c81a8e7b01ae079c7158eb720e1119e6ec8c21144d035e06b90a682ff0e741d2817f0359035e3408683002e178c0f3855d1d8a38aa051c0410072112402289e10aa2287c06b85ad0fda0eac73d80a30bd6198433f8803100e0b9c5098c6508ce3a0c6ad8b708bf33e4c80c4467808200e43f683b514221fa415e83ab1242284c6328c130f260c946ad80cd1b76209c1a788051502081c72f40a3942a17ac0208551143e16b43f683ab1cf628442b18921064e198430086030146119a2f5d0a701ad16b606b85e303ce184471540d78aa2035c308914724a9035e2a88a1f0fda0eac2a88a1f008a278473d9255142e00e40208a11124204b439a8a15087a1fb45f987490f8e02b406b4551879e1f6450a8b8b1cf603345089033142e04de2f18136889311241be85510b5a39ec2f58a150fb21f1c1be8a17015a28440968a1f24aa2fcc3f6843d0e92035e1a480cd0b0e10dc27d86fb008200e415e8921091e286467f80d703523a422f5c44906fa154450b8e7b1422184c2b185810b96287c0668b8a8b97265c7de45ad88920df42a88a1707560f3c1e58a1f0b5a182c56d8a148b5b11241be83cf143e15441d592550fd9154640f844906fa178c09b8a1f03ce428c3308e2b0eee2c7420844eb81ea39ec1e590428917178c0f3881f1c56342c208846521de072c34a44658aba342c76280058d0a001209bc1e7102e04da224c045007e11942a8844913ea2e2c1a39037019a088c03b87d9008a16b4275850d0a2627b440b90528893122c01f804513ce04b42e584490e4a1fa22e5c0410072279c48c873513d515462328349019a01142458465007e0d1c1038233058a15422d6cc7f13d6279c2758fbd0b0227b44fa8611209515464f786cf0dda2c7c4f684eb0fb21f7401844eb93ce27ac63f8de0891711941a3822f09be41c2232c03f008a0f3c4fa83ab13ce1fb4224c6110c4e27b4091c1e71ff500fe2ee8b7e807b03b409181a280770c3c63740398072122c32f86cf1bbe25f201cc9850892258401e803f00720de41be895d08ca256201cc03b0072256201dc03f007a2d0c4be844912c200ec356852912b911262a8844912e213ac2e589791dfe16b22e5c6851e3516b66e7898115fe1f744ba458b8ba229f424286628aa313ac224866312e113ae4aa84eb12b20e1c01cc48b007a00e401f826b0e2a2d0c38982ff130225f43be875f0f6a1ee438c89690a82127a275c95509d625741c2803d007200ec01f8b4312fa1c5409d898101b61c6c3af896d18e225a465b8cf889d700f401f84658a521192245c03d007e1194245895d0b1615444b484eb045e16b42e5845508be03ac03b45cb807e33e457289808b5b122c4ae855112d2157e26f903489d715444b4848b12ba13ac2af458b80821b8440d88151312207c4bc89050e3202b44b489750cca185c6058c8d0fd21fb470382bd1ba1157e245834712b9154601e8039007e127438a843719f22602294cadf0a371c6c11683cd155913ae81a876f1a35122e01e803f102a262400189650e2a1f7c4c04449889200ec01f848b12f219a42d6448b807600fc2758969091640ec4b644eb807a00ec01f87110f7e2f7a245c03d007e3be4232cb4312f911264ba85691e65043630180a38726201a04fc0411c7a04343c9880705ce0d647ab407da4ae133a03dca2314623f045134079a04e280a02fc7271f3d01760218a6280b72a24245880280b318bc6be40278082009c76f8050808301644c8804119be26f2020c09f0472017402f807900f601f402d8041179247da020c041013e08e405189990fbe2f2c4ce441b977a1faa156c76d15d64132110c2f9097504562aa8d350d8502d62aa8016814b192c776409f813e088415689b100b2264403e807b00f2017c02d805d103e02941ed8dcf13722bdc402877d1f3e1d7c08a91f4814b02d415689b100b226447da83110143015c13e409f80f201ec02e807d00b6017c05a89a1014a027c020849f08de08844d482ad136201644c880a10e3647d42af8115134a19842e085bb0202201c09e83db1f6a2632110c0b504410b1e2ec8d40855b3ae405a89a1013e0294156846f093d0ab605a8d950cc2029405086a70c222b3c21b82ad134a184c31389ad0fb22702156c9a90082027c05085b70b8e1664625898c822b26a405a89a10082027c05080a50abe127c4d2846f0b6e171c76985be816b0ab44ce80b50fb6270205ac059132204644c68041013e028405a89951da201644c88119131a028405282c713621a9435381150cc2189c4d48e5513490b1e02c89910e4e2b342ae877d131a010404f80a1022a04fc4d480db0b922dec4d2858b100619843d240b580b226441888727055a267403e807b00f2017c02d805d15c247d413b8207156e1d2405a8173058d0ab6051899900b2) (ReplayFast.packedGroup 6 0x21122f0c0390082178243ec0410072238243cc03900823aca43ac0410072490201bc041006d006601c80410031219e020915290a70104919485180823fd2425c0411931210e01c8bfa801f00e400748418082389a41fc039228520f6020803916c520ce0208039232d20c60208f9c8ccf010401c866688d700e4235482f80723d122a3c0390a8d20b6020803910a120a6020803921a5209e020803911552096020803920fd208601c80411b411ff601c8f3e8f4b00e40208cfc8f4300e402088ca8f3f010480c479b8082405a3b5c0391fc91da6020803915151d9e01c80411ae51cf601c8e048e6f010401c8ebc8e6700e402088b28e4b00e4020876a82ef00e40bb41f1808207c238ec0410e391c8e0208ad28e3f00e4738470b8072387a384c04112b51b9601c80411ca51b7e02080391cad1b1601c80411df51a3602080391b7519d602088e68cd700e40208d8683f700e40fd426580720104132465f80723baa321c0390082362a305c039105917e601c88248bd7010401c8de68ba300e441445b5807220822d6c03900822a02288c0390082212a280c0410072327a27ac039008220ca255c03900822102043c0390082021a232c04110611126020884280cf01040334421808220fa204c041104d0d660208bc484e70104139433f808200e441e4303807201045d642f380822a1215fc53d0d290a4e7e68a73149e482c66886ee83831d1c2828b788297178c904414786de3db41b541439f1222b47d140e786de0dac55a8f6c81af453c51740a38e4e12d2036d0b91f2e453201fc03f00da01ee0f385d108ca38aa036c03f231a028c2248045091e035c0a3806d075640d41df84e900f61b8401c8e230fda29944a48a4f14da28c4819856306362bb43e2857f01ce1b6c058800e80f70eac71187ed00f629945278a7306363622073c7ed06c6090c4fa406d868e039c03a803f0ba201140a1823308be01b424184350a0212dc19f8348828700fc8c681470b3a028c2248045025a0084113820103820d240a1846f090a052c34883f1038a0ea20a1c6610ba216ec0a081430812250a12bc1db023a054a0e0c201044e039c0398147007e17442ce80a30892011409685b9133616dc0e0846f090a052c00b83ef0751039e073803f0ba216ec149803f028e095c2e8811d0d22358c0a183488527039c01f85d10b6d039e01f814704ae17440518449008a11bc24184850526039c0f080770b7205048cc8223069d039e2ce812d01ce3e140a585b9023a005c1f7830908190a4e34885b503b6072c0a9840d01e24272148cb250465095e17981e100ee076c0a3803f0b3a028c2248045025a1c641878257081e0a44348801706b20fbc237814a85231744242835905260b342974257861e112401f814703b607842e880a3008a04b43d084050f36095c1ac86610d2214d414982bf0e8e319c1488f9a852710841a74291875207042dd42578f361c642ce846f090a052c00b82930522095c17e42f3807e174427a8483090a12ac073815702b20474078801700ee0c0c111840d082e1e8417944f5807e17442db866108132c746b74147828e102481a803f0ba213d42d685eb002e1f842ce80a3089201140968309081a0f6c3ee85bb0a22040418e83608bd7174434485b68b5b047434585bc8a2302e47cd44f5807e17442ce80a30892011409687c708de120c05680e71f0a1f840a54409828e1022073c0e7081746640a944098fc215643e380ad007e17442ce80a308920114096840b02a6102425a846f090636640a544098ab21f1c05684370a22117c3ee8dc306920d2c20482070efa1bbc8a4440b8ab21f1c05685d10b3a04b426f814b08de12f419fc1430b75052e020803902960c6c5448c6707c202e47d085270012362a0a5ca2b11ca278a05cc04100720c6c5448c6707c237647c38fa10a4e362c04380bd0172222c3e28cbf074a0abc39e41478f8e00fc051804503c2076c05687e109ea120c24280170612051c0a580e7081615646de85110fba1edc19f8f9a881740d403b8223068d051e82b81db007e121400b83090f8e02b43f081e10ba2156420586610b72051c6de85030a1e19aa205c349081630fc68744f5815a174427a8559097a051c2dd44f5a06a0d242e88421828216ea1acc5d10b7a05041a440d78fb20f3c01f85d1231a20545f0834920e21dcc2ac87ff0a1e035c58d905f126609660e5899a81af17440ed814b028212dc2dc84850d2101b60738348807f00fc036860b079639ea036c041007200fc06b80a308920114096848f04b21f74210806d234232ec1ac8f87218e291c5278669180e18b4315878519fa07ec7b8435980da1f0c5638359148e13d453643598f8619a459183590b5113d60208039063e0c743e18cbb025a0c9c58a86270c6244cc1f38359193e2a042d5885301be173a210c5ad08420c6c27a83ab077e1fb451844f5a386108601c80411f423e1c2108a5314da24e43c983250fda1fa486490828843010401c8f871f4210f464f884b150222bc42f8421126227a452d8bf309ea159c73881131b5513d62bf8f7f1cb613ec2254421808200e47c38fa1087a327c4578c0f122e158458a8c170cd2108427a809f089516b65218a47149e32ec334855084b31f6401fc0d7014600fc6b4812d04b22054633880707b61f6c58d8a271446))) (q (ReplayFast.packedGroup 6 0x412c86d86c907560f1405689b706221984889848d22fe0c541c18d8f192e0cec6c081f319a6460436e80d4964f205457589a10e921db46e08dc320de26dc5928e3f22fd2c96188911c95ab079c32685d9014a3e9c81885948f5310343d484108c931db4596854d1b8219243298db90efe292c3b48a608c8f205405692130c8d2ad640f871b062234447cf40478c56011a493ca0701b62762464c5d111911f3633886cf0e6e33fc60889090c0211ec4bc44278fbe2762086c6f50aea109c56a85e5006a18742b18819156a2d243e68b6118da1d240c78fc107562c941a4810d124d2c9603a830f21862c941ed90e2821b0eac40c87df21723d2c0f2819f021a105c33087b11e412c96360855b1e0d2b8e0cf86cc83bb077408d815690b3005c2aa8685128d109e213923d10b200d430e8b251299109e91e80350c3a158c42c842715c52c9662d8bb295df13ec2bf4ae3940a30744fd48598e2e473456a4427884e2b520aec15d01be182c42c4585805a00a42c24997932e112a56acae306a22b542ba862719be179401a85630cca2c940038aee964b2b542ba8ae30bca00d43328cdf1036189c35181cf20ee2c945458692964b15d42f2803514f60d1a58dc7df136d2bbe4038aef10052be6332880705ce2c2c30181af115d2bbe17386010c0606bc29088ae95d327ec06d89cc95c71bd45714163816605f40b14ae39dba2b54313923d006a2b8c56a866518ce3d2c40186270fbe46ec6538dc095c7283c6538a1895bf036c39a4adb8fbe253256acedd0aea1bd42f28035133e158c9274ad3907e2342568c3b50d19176e3ed81e28927010c0f143058e7e1d0426284c7050a0a1c3e28323072e17e440586770b590a0e3e2873f0e820c8426384c3050623c20f1cedd0926176c37a830519be078a182cad1006a176c52786f514e633442b186cf06091eb63d68a4e95a3176c2f247ad9c46329a2edcb2b148232442ed8a1f0dea29cc3678a5b19be457c4fa45db8bb60d1453645db8bb6324452d45db8b3a19a45b085db19422c8c1ed87ac95932bbc5644acf8ffa1bba564c5011ec52afe03388d8957b14e41b781cb01152aee33b880a954f2d646384a9f8fbe28c2545c1ff04a92a1603b9035033e0d2206ece6b190a1bd40dc40d581aa03744784a8398761d1a540c7e11ad127063ef8a68937f480c51c49bd836622ba32bc48719a916a60798f828a9b195c59644ed87063bc2259c3010892224a233c85f0a210b56210873d0f8909ee02982d5002e094413d807708ba12fc2858590871f046c69d42d580a60b5403b809d08a609ec127910509d909ee13d82c504f90b5622e854d097d017608f848d14a2040416a85a88073079c53289eb006a298c522805d142a00fc51b8983088a2fb401c85cd02b203342c385830c621efc2b285670e662ae201cca45006a298c51b844513d60df40f3893514a212348398cbb0b06184401c80cd0cc2227469c81010aaa156c2339035218622a4481405d806a079c522835120ee017451b8983088a3cf48398a51091a18442c180cd113a040408d85a9002e19842aa8d3880bb079c522807b171a178c7158a51091a198430887931ab63dfc40382e70fda0e3c45740358dea297c02e8a5d068a29142138a371e8e294440e8ab513a6337c01a89ea885742bc2aa855b0966005a02ec05d148a10ac7b289d28f8f18b4472442b99be27ac02e8a450d2e24d45958c91146e29446b484790e6d017602e87c70856299466f86f514be329440d8a3715f2466c656849b8fbe063a215c5750f8e126c4e986f514be337c4f58ca5146e11142158a011912081c56b47c78d2e29446b48edd185a28da02ec7c700b926e660589b58fbe29821ebc19f07ad26c6288888104950d6e3e1835a935b430484b49a986f62a5a4d2c0a91fae1d1a035c07308c601ac66085988317062c86649a195d62fc24cec285050603e24cdce37011d26660dd840c853322fc288425b8a723efa0cec097012a1224010825a81db005c1fb8e65133203b40ce82990751266624489ba932f019c45c4995839626fa4c8c0fd099d263e0478fd31c6d25e64bc84ca931b23141ac4989811e16524c2c3430b31260632a877308ba3eea4becb2d0ffe326c187820492f3229c2d6470388c61c0a28ec0f50b8e14724bad201217d25c607b91af00ed25b638c8eac92d7118c28a4969859a0084119496594b61704536491b859a0b3c1a347038ede1c0a107c20f076e246a4b0c77f1281257610f8b6892b70ae44acc18d0ce9255653a8a0706f2286a4a6c18f0fd1250e06b87c492771c1407c46198c12181439e86190841245e6b689f3236628720bbc7c106fa17840bb8d230a210d6e1ad85aa921b17442884905868609fa470c60b10d10d8e4ff85691401027e121810b06f6027c1b183e907ce0c7418f88e0856709a413582b308d523c62da835891cf111455c86eb0576219a472c50106b1238638e85aa83df4084207409f82160dec1b240398072027a020c04103dd235e0208dd0919700e402090448e6b00e40208734918300e40208b9c916b010465a48b38072010457447cf807201043e740f9808200e407c48af807201045b848ad808200e478f4589807201042c442898072010414445cf8072173a455c0390082479a44fc041007239fa444c0390082442a422c0390082) (q (ReplayFast.packedGroup 6 0x42401c804b027e073c05241098d2e15d401c85c10baa294451b804b027e04ec08487ed030e18cc47581d68317274c2748f890d2e15d401c803514c624d41a582070b2a175451b804b1ab21fac3f682b7031619d2371c3cb1f1240d40f380f50bb231242cd845d130500e619a86e30072291401a8a63103e13ac4e9837f070e28544f58647062214a40498a5f02a2401c3dc876314c10106049864b0c8e207c77686c300820ff4601851b961e262202ec3430b2901060498311081e41641de852e80731b8c19a803514c600e450a837f06fa274c4f581e72242146c81a8a5f0ab6010201cc335006a298c01c8a5f00ba0e1c10bc52913d5017637189d300ba085c00889831e79085e4e98575091a294402e8a370dc6079c19a8847144e24d43c98c572192356c40f8647195214041ac83b30fda18447dc86c880bb1b8c01c8a5f042e40e452881e70aea048c02e8611184e227201cc6e3066a00d45318039070e191c020c9eb06221b8c40f8847144e0cd4193893502a22b343dc8a370e922fb402041518efa054201cc7e50aea1b8c19a89d310c2207c01c486193a60d444238a270aea1b8c19a832704ba0044022838914a2123451b889b088a305c8a88c4d16e1211e19a86e3108e00d4531886113a60dfc50a83bf07da207c5c14861866a1b8c42381e7077e4482423c03514c627ac1c3837d13a6260450a46e3866a00d45318a5d108e27ac1c3837d13a628544a789bd148a1b8c7ef8d690a322942371c94f14be0cd4423803514c627ac1c3837d142a26f452287e51c4629747f488610fd21b8c21f87550eae274c49a8a271cee0d6441f81eb1b2239d424649bd94be274c52e8935225e03d473d8c5112c6289c81a81ff09d235dc6b48c8d189a347c173866a929f00d4531884713d60e1c4e98a5d066a253c1d590351d52291407a84631a89253e19a803514c6211c4f5837d142a0e1c4e98a5d0fca0d241a38e7b019a089c5228e75129d23d65df834690c315fc2c380cd23a205ea423c3350a52297c8038a611216297449a8e77189a16a668f838f8d9e3a744564335806a298c500838306f20e144f589d3066a211c50a8a0110c209ee2ee85a9071e1774393827a871f076c1c7486194ba28dc50a8003144e3f7c5288d6916462c2c65e82e713790cce37683330fd50cd601a8a63070a274c1bc8a15066a3f7c3724335866a211e01a8a63070627ac1bc8a15070a274c7da83ed0dcb000c51346ad86222c7a19aca450fca388c52887ed066a304a305d039007d09960c4883083f3182c43841f38626211c01a8a6306263e1c80980d30aea24d4356824703e616b45b88e5104c907ce3568935006a298c37289eb06263e1c80980d31d3a2c2c57387bf03f229741ed81f31f6a274a356c935006a298c1898f872026034c35688f50aea14042d684ab06b22dc443083250fd2394427d8c8702251b961898f872026034c0018575041e090c64588f50b5a221c5b8828d1ca207f413240df8b06454406f435d958e0c9447241f986ba07e44038ae70a021b941ac8325105907ce18980db1c1a160409d826103e52eb61f98412973b3b5421e88ae972f3b542a84133826620a2141c7c506460a0a5c2c6d11b692dee3678b4303a626c25bccb7b068a2de25bdcb7916f62cac5074b7b942e2de466f89e116f627244908b851922284a5c2c4790cd21cda5bfc43b0dd52dee40d8d9f16f328440868043143d197e64686a10fd21fb432f84f70f3d2dde2439050850b0a1447249979e4e2932000c00b0002265a5b8cb710c421874496840896e324d4522862f081107ce318862f0b060cf419d8f7d03e60edc78c842096df0e1406d8c35191e0d0418b85b5076e0d62589c5550ab6207c579903515ea06f40f2808b17f12a4e18889d3070a1f54522855d146e15542ad881f15d62c4c4d086110d7a104c82c8a15062628dc5228e45186a297c1038a9296271d243b0876d14c22c4c52f44a791621e3c3d98759094e01dc26a853e96c737d45214b61870e38624c0c1e7077e0fb440f8410912b274c513837f1f5e0f8418d8f811165139e189889481df15742ea88130c9a1b3407787d71f4e16540f2901100ee139c4c047798e3211842ea855d0c9212fc11580548d6f1de407985968c9317547c48ea08c8f156c2aa9059218502b640a80ad0c8e079c8b44647815a1adc3248611102a1df46dc864706221ee420b8541164f073c3534647808602b435b877d0c92191c5b08b27150a39ec5f04b61808602b435b877d0c92191c308865523722c9c1a480cd0b02158c6e24b27800e1f6c88946b78c921df41e78aeb078a26dc28586512226436c6dc8311210d02b602188150efa1dfc59387ff15d61adc1888f9f0f7202b42a0855b14c236e45b0866519c52c9e3bf8b2d03c22d8456a8b2723711ade40a87730ffe0f3c1e289b72226421c6dc81e70d6e3bb25b0c0431b7220543be8b6122fe0c4458c916307b62bac68780ad15fe29825b0c81504ba2d843b987ff079e0f144db808122252d867d3881515d601dc3ff87490eda37046e18e3f206e281a593c77d03ce1adc59391bb16aa3bb44d087490eda37046e18bae96ab079c5a4c81522d12c9e2ae8e2b12c342cc63746b78efa258463786b7216525862e685e315aa079c0218ec3102a25843be8b2709d21dcc2ad87ff18d6) (ReplayFast.packedGroup 6 0x2a4a0b3c3ef120504c609882ed00fa28042aa87b10f56005c63583f10dca29920a8c9610eda1ffa098ccfb061e1004201807d14021b2c3648f5d1f1229945228003144e0fb40f98a14813f297c5fe893514c2063c4a68bdd0a463f3203ec81f00fa027c50a864702620c440a890af04222e0c89083db03ca373c4588a60826301f401c809f142a191c34b89eb0212062c52289d300aa059c52f81bb14a212344848793219209a451b871903f204c42c18437097233e459c8a60826303340988349207640d42378d0d08be052a0fcc1f90a0221ac0eb813f019a157c1a44269809611e400c81f98f163b6440241bb80fa027c50a81090316059c52f87f1148a274c4f5803514c600e434b8935056e264451b8c89099e106402581bb040e04041348f2f158604f411e80d1035207e40eb416780fa027c50a81090316274c4f586971d6a33fc15a82b702ce28da15aca45126a2944246890904df43241ae4167821229140c589d313d624d422281bb17da160c8a882db01a2234446987fd08122ebc15d86ee813f027c3be8a89144e0efc03e880507b6207c0a889eb02ce06d60ef841082cf1e3c17f409f836a0d4440f807d007200d453183270d2e24d404f8211163e274c137838d02ce15042ae8a3700ae2c4c4f5804b1c2a127c23782b50e9210ac45481cf0d821acc09e81010b7a491a15ac7e90fd613e40c6883105720ad20b3c07d00721a5c1088b1f04de0e344e990af0e921fa43f5816714be2b843af89eb05ff322c5304167831a0c9c49a8ab7040e0ae441883bb189e228c3df87c10daa1b4c43185b502ce040c61980c2856b0ad46ac4211875640d43f5855b0e9242ba04fc03514c601f401c8697126a0bfc18889eb013e28dc108836514a212cc4e984eb091a204480d8588896700d4531812d1ab2042c137820720920efc61942118622027c4c18a3713d60c2418782ff006a298c40f85550ab6005c03b81df1c7608421b2c309000a027c51b831113d60bfc01a8a63128e08464e9824316c1027e18889eb06120c3c40f855d013e00142e486cb03ca077c6458077002e298426a84850a7d027e01a8a6300fa00e434b8351007e09bc1c689d30aba0c444f5881f126a294410887b30e32297c2d1809e842300d45318351007e274c528831113d60c3c03e8327126a1d243f487eb0c2206341b2807711622d642748a6114be20c41088fcc86cb15740f28c2500fe19842468c1e836b01f41f48807036a20143be81a5007237641b28a2704723874259801707de0a747874523975e256a259c07d07d2201c04c81b50072376451383bf06ca20143be881f048627ac188912106eb10ac0f288b080fb29945f38a6508a6205c1e783750ffe3dec6378229044641bc259807d14290dd616684530fea205c837837509662cb448f9003142a07943239077028e001461244b38fae29841a78375879e4484114837488a72f9c1178c6f0eda412a1a7cc8b13d50ade15b85c907e64164162c0051bf50ade323836b06da080c8618239024a289c03a80a9056e29842ce86971952373c605871507ca148c41642b780e61e3c3b1854b215e1354175801684df289c01a8a63112a0c6c7c342338fca24d452e8e230cbd080e3ef8202837700d4531823307b6012c01c81bb21aa201a119c36b06da08e408090472092081c0668579177e0d3a0ddc04b006a298c2b385650f8600e449a83db07da2b9c4028a271e223bf4288846b0ba235640f68b60831704240c587bf091a35dc08f8df504720f6c403866114fd062e0848a45037647040dd818b130600d408487e50c22388c0f38f3d103e191c89f8cfb082106ee01a8109148a062c51b898307563fa43f68a5d0c223cf452886471f7244fa0c5c1090466062c5df81ba8467162c24641bb821229148e0818b82121f9430881231c45042601a8d610212062c4e989bd1cf630c428e89750756177423192050fd9062e0848a5d13d6062c51b81bb040e08cc81a8349019a1b8a119c03514c600e40848a5d13d6062c51b804b0376081c13482331ab20b5c096893509d209bc15b87ed0c22118c2cc80cd15850ade17f832707560ad40c388310812145c68f85ac84df13a416b8207126a297c55b82b7096508ce69886348377012c01c8935068e2da41a590bf0756289c06684e90fd61fb409f87490d3e1a6c70a8437100e200c782883d0e02297a0c5c10903160d1c1a590bf075611743f587ed0e92184475881bb011e1c043a4818f09b23eea0ddca5114ba2da45138e77217e13a4096814703d61d2449a82390e02297c3ab8b430d9e0d64210847b108641b42e8418b83160d241d590350fda1174600418b821229740c581ff06d60f6c82c8b23100e2944330906483170d0c6b0808f0316137c4ba418b88a6081c084812d14be08cc7e682c514c2061c2408cd4830f41642068ded037602545458370821335844f581871cf60d241a389d300aa0334103810921a225d403b808f123e0b140c586e3146e114c32390af23e609bc86146e3806a2b0c531418b806a298c01c85d5146e012c82382390f91042610389d30d2e00e401a8a63126a13a40c585d5021228dc0258d59027634c409f82b5034e075c23288708317192c10389d3006a298c5618b29146d061e4f583ab079640d47c484e90dc6274c0c580cd0212164422e8a3709d2)))) (q (q (ReplayFast.packedGroup 6 0x37e210887910ae037a175c28b02fd0a6618c85d0842f0cfc4014035842e29943ed803480731b3c55c8213088a00e402683851c6a2f4446540398d9e2ae41068215175e1114250849d09ee11cc41380d50c52232c2c14035842e299401a8a01144e0c5401c8a5d05d61f5c530877f0dae1f143868c0b1952347c58582990b3d0bae01a8a27042e29943eb8a610072297436b8007201a1dfc5e48ae51b9e32a468f825d0d8a2a244d881f508e648c210bc03514021b9401c8a5d16160e344dc866f042e1f7c5308dcf179208ce17188ae842f00e452e89b90cde2c2c01a8a011a5224d409885ad0fbe298402384af0811080e0fd86a683170b9c5ce415b82061e82098c3e71679042615e88a311a223cc1dd806303120614098875a806b042450a834f14c200e452e87df144e3484585849f14ca00d45318109142a00e452e89351cee45ac1b282168263161c222815a82130d4424f8a65064e00e452e8935026229446b483ef1d0208cc32f82e707b60424315852914be20f451388af077e12340d28ded0d3904c61a88131093e299410183db07da0fcc513838b14be14a4084818b15163222101c49f14ca00e452e8b0b06a204c449a8df50406289c73b8d1f06ca297c294810919122a2c522809905d63fa40c340b1816217e224fcd83069f0d3c01c8a5d182a2942246c3bf0fca00e48978349148a388c61344038ea63bd21a7c32708061234532849f0a520d3a24fc03914ba3484023872d126a297c4a68bdd1f9a18b415c835910621e94544448d88061cb41a78039102a0f3c5788af507b62e6c05688048807259c0984217842e297a098ca1506d60f6c70e8a15007229741b583db203a35dc4038661144e347c82c836f02621f5c532838b14be085c01c803504ba04242db87f10be603f422a86568263145c4e98a1508de121c24280fd146e07ac0988a450fe2297c0198b7a87df00e44b7438b8072297449a88070cde19b473b8364826300e452e89350fae1f7c5328a27026239dc68f8b0b06ca297c113875f1aa50d9662688ac866b06cc0db8e3c85ff11e4176c5011fda20a20a8c38b131103be2ae87190f7501f62b687c4807300e403e8a010d2e24d407787490f2e0afc53281510c220bb461288b116b2298452f8dc30fd61bb448388b71f92256419685770f890bb63308c3f00710afe3cb8799103e1dcc5968aeb0ca6079420986c905f6072c29e801682a33164077c2bf0c2203bc5328151146e05cc2ae881f00fa28040018a2705fe0bb47c4830f0fd21ef438c849a85ff054451b80390efa2cc485342ed948a00d453189eb070615744e980550faa2edc2c387c3091a10dc61a85c9097e084c38c8a5e857f054451b855d103e414c0778a6502e627ac01c82ff05da01fc7a681df057d0bb64e9807d14021f5417642ff82a228dc2ae881f00721df42e48b310d850bb601a8a63148a01f4500838300721df449a8a51091a333c60988e30c5e18c4082889f16dd03be03e8a0102a228dc0b989eb0aba207c17687ff20a60eac1e289d301de289c6d78a4485db054451b817313d6157440f86110c9a31bc52283d1061e1ef438c8a5f00fa2804109803514c60e0c7248bb7163e274a15bc445190d0ad640f8cd7134109a618885c4842337647c0810305e505460a88a610dae00e43be8697166643043868477100620140db82e31059054603e813194021f5c134403980fa28040a88a6500720844530409f8aba1c643d94039826200e404f8ab513d60544532807d1402000c0f9d07d0dae3a746458dcf181606dc457409f82a2299434b8a5f03e628dc15a8a610da2027a15ac07d14020544134ca650423000c48541f382a2299403e8a01159a27ac0018e41136a289a064c0c906e500e60a88a6500fa280401c855b20421b9201cc3ab00721d240a887eb14c900e61d5815114ca00e440f807d14021a5c49a87b30f720c44203830913d61fb40018611144e1b2481087eb0cc200142748a5103e6297c1098d9d1b7e0d0468386ef0afa19d20f9c807126a1c6451b8811197a3a545ab84790f7e15b40d982730e21054640f813103f2084452f8f430eda31ac73e8719146e054457587f90ab61ee420383090d9a001452889eb0cc2322c50a8b5f0bb212345dd41518eda207c0f98150842304c40fc881f042209a40f986b30f56104a134c211103e04c44b087ff10b62cb2108c81f006a298c03e8a0107560f145758a270ab61dcc3dc83111bf227aa0fcc81f03f22bac328855b0ee61b2420387b883f3207c0dd81f3165a1eac68141f38ab6207c63589a10f622bea0ddc81f12c21ffc6128b2c82ab1d043a186dd09de147c4c684c8826300d4531807d140204c419a837907060e145328a1513d6274c82c8817062215548578155164904c603e8a0103762994098855502ce1b92098c81f006a298c0dd8a6502620f6c03e8a010d2e42bc3a487e90c2248ec402880707da198450a86c906263e845ea8d2303ce25cc45941bb82620f6c0dd90af12c21d845968a61184a198484d41bb87b6155482c8a1502ce289c0dd855b15d506ee03e8a010626205c01a8a63126a07cc2ae81bb146e15d43eb82ad15aa41345308a5f13a61d2459686d102f2363c6a188b717aa2a64221843b00ce040c42741f38ca214343ff41bb80fa28041898817006a298c54b89eb164a) (q (ReplayFast.packedGroup 6 0x373c58586c48d131b743448522848b090c8d841f58dae2f246778c11048a07d2481c45b0df523c62bb86e5181a1b72477c52309dd23ae27788e39816234e3328522918319b46054779862a1de2451c7db0c85227e332865e905f31f431a47458ab233a239cc463130a32ca2d9c4df08b23e5c26b8e9908da10d42d984ce87ab2f9c116822717160f541eb8f97229a128207cc6e10e8603e43bc470599161a6a344cc0d0dc917fe3d288048bf7205481440f98dc21d0c37a80f88b8b19942bb42878d12169400b40f98dba1d3c370874301f21b943718023050e15da1cdccef105d0a1e2b1861310160f8c1f2893b0c0103e637087430c2a1f6c27785770dea1b743a786d10dca1b8c3a48023113e0eac1e78607062a202c1f183e5050e1c1407c874507361822143c74f0e9a1b4437182870bfe17ec2e2428787461ce4143859e913f008c40a87ff19360c3c37a913d081d208660a86dc8f031cf421047798fb613ba2e2c7450c020a1c2b785c4896712cc26386008c9311ec68244b38f8a2d441908820861b034442742a98dae1e0456c42258e360c3411287b5055208ac25942a985ea0aa22eec6490bba2a9a324c7790c921dc44b6489d862245bc4638414913736a47da87ae912b0c9c1c287f50006277243cc11f14fa2af4708486b862a0cea433c5c9000a37ec00b42f79aee0bdc6fa48638cf63de465e47e3800a3c6a149c72d0525128e3e184a286b71f041ad45198cd214622c4c4790b111a562b1922a8beb17d434a465b8bea196a348c5f50fc51a2e2fa86908cbb17d432e44e38bea2f6200fc5f5003d05c62fa84e2806b05c401a44dd89ba00d2320c64100691916322803489af135c01a46898d1600d2341c68300691a0634080348cff19fc01a463f8c7e00d231ec63d006918ee31d80348c7318e401a44e189c200d22d2c6890069134e269803482cb142c2d2400d801a0592149c6e105251eb62fa87ac87ff0ecc568412b87fe04aa2f3c5c70bcd02462ea809090c31c6c90d44b5870e2e5206ac02901a9052e0a584b480c3018446044298e4e10a235cc6b91eb9216e015889e909f00b443c48478056219a007c02d001d210e00290e483373d440cd45dd8bba2a420dfc817037d20f639091e89057175492d481d80ea449240dcecf0dc5206632a873a90231a1c766429f965a0a7a3fed2290c311fd68ca84ee8fc3440c31a47dda236176a3ecd1010c291f5682d84ee8c1f20ac3714117822e1b9a233c60f0069044623c8ee702221e243c584668f9f31c423085dd12f62d62252c5bf0a5a129424447cd943e2c443f440e5a3320392011c0231d851f2e01189968f93008c4aa47af8046245a3d0c0232121035e01180d68f33008c59d4797804623ba3b0c02324391d0e0118e0088db008c236472b804644fa38bc023220d1bd60118b928bd3008c2f446e7804627ca372c02314d51b8e01189448bdb008c2f646dd804629d234dc0231439190e0118a788c6b008c51f45f1804617c230cc02314b117be01185ee8be7008c2f9461580462932303c0231411179601189da8bb7008c53845d780461caa2bcc3f306d9155e33285a28a271f7c27744a7805a24b460b89308947180430381b116a5124e505861714050fde2ca85990b862fba1a2ca1f245a29ca14ec0231285078e2aa86c3184a129a0dccdc30e8227c45378e3f140d04362ab84b881cb039406540e794b642642d340dd853a0fdc183406f8afe160406c887880870f6c59040238046010c0f186f500de1f740dc402380de008c64883450086078c06e832701ce24c452992590cbd039e01a8c7d0af101be2ed806f00460c9c4968a470086078c2f2899f1226197a037c06f1e96124c7a384a3021a273c66f89e701ce2de44a5831b19e20dec1b040e781ce008c66f84a3239a128438b925681cf008c251881d1e8e2f3407343638756051610287fe804701bc7a581450bca337c011895f000d008e40d802306c61f2a011c1450bca337c0378f4b06c6008c31c800686c705142f28cdf00de3d2c2eb8006804705142f2881b1b3e1f642bc848f0b2a16440118bef0fba38e48084145828a1a5c03791ed1e9505162ed814506c6324452343638a26176c0378f4b0926000c4fe4145806a15e430a89ff06c619c40a2461580de3d2c00184928af315e476e8a330bb704342494579965615e46488a348af315e45958345147115e659586690af2302c6e945799eca337c4f2859d03c624a42ed869700de3d2c4e686f5147606e439680070af21f740a381ff006a42fc2b4861709d21f322edcb7900de2dd47a545c59042167a2d1c7dd0069167e30c86150c09162e3a0899d0e7d15e64b1898f099d15de3ec80348abf1f3c603454b8c2e148a100c201244905360a68dec8a471f8401a451f99da291a289c81d1609143662f8a528a072c5c52143bd8a260ef227cc5130a0a1d1a218c5030b3101be2ed86f500de1f7c0dc406f8fbe1f6c0f1806f021a292c2f28f47086101be2f287db09f2078c0868a43103201bc5198a4b23722cca27cc1e3021a10c452544ef9e9628ba26ac4c7098623c2259c30d05a112861b78bcd099d127e2048f1680fb1c7418c807c893b2f240fac24b03ea00345e9448da01634221f7c11f1aee16fc11c87ae87772b9c18d80b90012190a1c5c5c31d2d0d3e3df86e70b05) (ReplayFast.packedGroup 6 0x15d440f80c501b60e0435984ef07da104c0e7813e818b181c20b8347044e0d2435d80c48e531b7436b86190e521ec440f875918fa259e31d863f00ed1ca640f855b0aaa1af482c8413061e1ca403b47b18efa2bf2394cc7d0c7d0eb63a182a301f2207c3a4855d0e32027c3de8309075a18643c8874902e61574308853b029610dc60b43ad8e32207c2ae87bd061205cc8538055013e172439441a1854603e440f894f0e921ec41d68a870e8606842ae87190b921ef420386ca83432a1c32181a107820f2c4b341a183422a1c30880770c76158c4dc89db07da1a424edc9831e7a17942ba8bb7137926e678d871b02e6031c4dac0571a4a01da1d6c9b50f620a8c07c881f129e1d244dc83ad1e360c444e9c17300ae47ac80049b987e60fec80043ad936a253c3d880f9103e1d244dc87b30f6a155418483ad002d26e63a480f9129e15d43d889bd0dce0eac8bb89b906120be4174901d0bca36bc27749b98f620a8c4a780f90e92005c6fa801d137126d64da87b1075615d415180f9129e1d2438d87190dce260c79e85e5003a13bc4dc90591b5e26f640f86070c8e43f41b581eb151526e627785e50dce0eac40f8555184a1b241fe840706da42bc4d3853708ce36bc30383cf0d2126d63d882a301f2207c3a487430bb60f3c57582b50c0e156c0f386c30bca172406d86351cd2267e2b185768f6315d415180f9103e1d243d88555133e258c39586c90e860ff42038aeb169e07e46aa85370a29267e3a480f90f62267c30c81a1004626e44da8a870e8526e62aa881f1a661ecc188830f0a7601dc31d850f0ce2052c6168634936b1c6457e8634933f1b5c36e47b18dba1ce636b82ef8c321ce42b082ee8e7303e430a87b1079e40d41e683cb0e86192c39c47b18c2a267c27780f90c0e1ec432686b28f63181c30a899f09de1d2407c894f05461ec44d086b28f631ec4840499f854603e440f90210782192c739801c8f63416440f81f915d61ec43c846b38006190a177c5750c320a8c4a780f90e921acc30383cf0c8e40d43a182ef12c7207c364872b080e31da177c81f0c7619c40e28b4d05de1eca359c619054603e46c784ef20421acc2f2801d0c22208a359c55b103e079c5c686c90c6a150c31d42a381f2253c3a482a30e861e643594955a0b2104a359c81f0d6615dc30c856912aa41642fa81c906d925563ed84ef0aaa14f44b0904b1b1e181a2c6c1011ae10a8e07c894f0e920a8c2c68853903e1ace00283f306121acc4d087b18ab607ac1b546b38d5e1fe4209403b903e157438c84df0f7a00ec4d0458d903e15dc30c85690cc20714635837309c745dc2fa42a381f2190c151871909c6253c1f9830905d2207c3a486b303d6191c355858c8d67253c151871909c60fcc1b5458d8c0e007449d44e38c6a03e4002861909c6005c63e868089c731f434142a3929e1d2407c881f06e60a8c00b83090f7a1acc83b43738aaa14f43d942a3903e1a0c34391770c32027c4174269903e1ffc32184ef04d241642aa8c2512ea258a134c81f04d2207c0da4269802e15546128df300ed007600e8522818f207c134401d8e9217ec4a7874301f2031c00e4231905e1862063c81f018e1c6c1888201a2de4002063d0210ab617ec00f86070c86207c2f280c7203a07ac00286c30b82185406d8fbc83d70c2417c87b8818f408440f86190ad219c40638309169a071638c80c8818f007c30385e50dce0e04810855b103e071436481cf03be101c0638129167d07161f68b5e82d70c2417a87b8803b03e44a783ed103e007420740c78dce0fb440f80171a66095438c83730c6a0404025813c803b03e44a787490bf61d0c00f864307da1b743718311061e0c24063817910a6007411882a30dfa0ea43d88255184a0dcc002808c803b031c0f28309003e0fb437181eb0e7a071400b816b0752068c100801d0dfa1c042c68954838b207c2aa8c250cc2001429e8619013e03265dd8634818f007c303831106120c3c1f6881f00ee156c06380c90752138c0e28d84819317941008cb30e02185421b80db1589031e11882a30e020ea412a84590191007e1f6881f077e0f245b48411081e0d24117822703be0c2415183a90a46007c063426b80960dec135499d8aaa1a0436449858c0e207c34d87af06ee1c6c18885e51a66059c7da494f930a253c451498d87ce14024a7c98d129d265e2ae8c76931f1c6c40f831103be2d3447e498d831e1c6c4c280f90e92207c1888173169a400481088a912a6079490c4989a06a156c4a344e586ee1792219c43309c92616011891309dd25ee6e786dc92e717044b7cc7d0c3125b6321896789de258e001860692bf15a4780495b87b6103a4aac81f061e1ec47c48cb303ca1b324a9c81f164a1c6c1888e7d00ae400417c8278929f1a6c36e8c8b0dcd25163038943a04224ee00184ee926b137c7499070925334cc6fe49179b6a1862485cc4721da384a478cf851ce923ae38d8caa81f31b7437280f911d51a262b1852281f31b7407c86f5181503e607c86150dca1b7432187510dc62c2c31387ed07fe373a07cc0f90bb61b9436e874911e2190c3a987510d1213bc011890b0e36301c003861915121a6c28e86911ac216ce4ba84630c8240ac2cc85b31321244e544869a92171b9437d84631216001c6b0895292171b8c43081790812))) (q (q (ReplayFast.packedGroup 6 0xe7477e880515ce06c417088e481c3103402487af0e920c4416680e106f2282c1858a0319ba2c7a185c0e10f5e01241bc840d059a282c48e830b0fba0c4413f87e10e9204b412e850b0fd21fac5478bf30c2218b43ec84e5086e10ec29b88b10f923f3415c884710621084004890f16ea213229bc0f30b31139637586f10daa0ae442343d189de24ac2d142cf8c3a2672070c30b0fba48543d7840d06160c4413f84370ec2038440f81e7163e176416780a51ea2174c03b40e18f5e10341858049062209fc3b0843707a214dc07088b109c9038603981e101c2201a29bc30b0f5e1034188827f0ec20f4437284370cca168c27243d18c321ebc20680490c0e1b9416686430dc60f440f088b10abe1f221e8c7a107a22c743d443d18f5e103416686a90c850b361888b2d102a0f4213fc0530e4e3fac166827e89cb1034272864306161e6430387dd0e920cca272c54d1b9110360248da909ca181a202c8c9160d0c2e3af840500920c2c1bc89b6880b2014185804906f236a41ed83e113f20dde5ac81e107861ea2185c0490f5e181c1bb85e506222d643b7875f03c203844bd42cf86160b3c88e43d187a634da1e0cb2316ea0f6c4fc9021081903861ed83e1081a408427740498092038434d83c1143e27dc1c2877f0a16168c3e440e180920f0450f89f70ff60f42024c69b0782287c3d78049062227dc6d48a1701c2207c58f80c707b64084402877d1cfa1d2491c43c18f5e012438d83110d3627dc6d488150eda1ed42bb877d0ff6285c07081e709fe2c7a0ffc3c10786268a024c69b13ee0e146d480490f5e0c4458f8a1703fe458c50f84050a17199430b8b96880b1a6c6d480490f5e0c444fb81ff22c6287c1e8c0030a4628320ffc7dd0d3607fc3f08da900921ebc1888b1f142e27dc49086110a16073c75f86a30d4e19bc2a0840515e20f4450f44058d3636a40f086110f5e0c441ed84050a6e2cb464190da8a6f287c62a88048a171f7434d8da900921ebc1888b1f142e27dc490840d082e0f6c40a8a1f15ce3b541e8cd9d1a5222b2024c69b0fba27dc6d483ab00921b3c1e88a1701c2079c27f8a1f18c6207c0f38b1d0cc240943648f610b9a1554632816713661f1227fc81f15d60f4c1e28b2d150e156c877905f1dde0ad21e8c5370fae1f24606857680931f7436781ff0fc21a6c6d487af0622152c40a84ff15d60f442a085090a16343c7f5877d00921c3423c87fd1b92153c3ec454b8f5e0c4434d89f71b52287c29b8a1701c2079c40f809b02ce1b0229bca1f075627dc00187ed0a9628320ffc69b1b521acc3d785370f9e27dc0ff876d0e921f320ffc7cf107a0884393811900a60c4413f81ff1cfa1edc40a8559143e495403b90ad03c210341e18c5b141914de3d7869b1b521c9c08c8053062209fc0ff89f70fba402429b422182321c9c18882208a6f14dc02983110e4e09fc1038a1f156e063c3ef86c18006283229bc11900a60c44393853704fd1ace34d8da90f5e226c853867d132a046229bc1ff215a2bc227fc81506223a1c3b98b2d15d634da1d6c6390e0d0bbe1938383022d0b2e30c838513a10a8e3908e0a84d3164423189a084a7174446a41c58c223e5431e40ed8cfe1a1400286870bba170474785911d322d6c485913504a61a4485a822701d9068669e861881f3352441f409980ea01c432e401f89122d6c5558597045e404200ec0f90546007c30a801d0c9a3e243a1830f01320ba40d081c50bba193c32589750b8216e479684ff1d15071607c801f0c2a00747c4830f129e19343a1864f0c721d2430c85690ce2071406282cb1559068607c801f0c2a00747c4864d0e86177431a86390546207c3a485550eb214ec796896e8133007c30a80f9003a19343a1894f0c9e192c4ba86070c860fb449d401d803e185415180f9103e253c3a48f61003a068404c83f320b20ff42008555209a42bc3a1853712d609a204cc0f90342079440f801f0c2a0a8c7a6863501323e9c2bb89731315026607c881f003e18541518f4d0e8602642e085b70d863a642aa848881330bbc07c81a103be207c04c801706df0c24207409985de03e43a181a103be007c30a82a3103e3d8400e84ef129e02643598607068e2e0c1a48a8b044e266c1b842ef8dba1d2407c81a10dae007c30a82a3103e3d3431a840705de1b0c85785c10efa2bf430c42ef8dba03e43a181a10dae207c00f861505463d342aa86c105de3a6424485b68343007c30a82a301f2207c7b0801d129e1b743a486c90d8e0ad42aa85c10e861ce440f86c90aaa41642ad8413061209a200fc2a301f2207c4a781a1003e0dbc364855520b210421b7c1a10e9203e440f801f0ffe1d0c151894f03ca079c00e84ef06de0fcc82c84012002155485785370d66181c1a3844d12e90dbe0f28575103e0dbc3038647170625d44de84df0e550dbe40f87ff0d65007e0d080f9103e253c308801f0c7a31bc3288653061e0eb420781e70bca15d41f98e250c0e2e2c5f3822912ea42e4545925706dd0eb607c801f18de0c3c0d08896818b207c3de8d330d7a255200fc743034203e440f894f0e920eb431a8729018a007c3de90010d7a2eb200fc61106220c3c4c189671e7a007c2f240c58c221c6c4c18f3d0bca03141878967003f3894303801f0d21031638d86e70c6a260c79e85e50096) (ReplayFast.packedGroup 6 0x1f1418c884f0b060cc484541638b02058c5a8412f85ce15846ad8e591a0a1f146bf85ad115e0c8c19080b11096173c564812f0d490d5e3cd8356908f2f94423402b805a00a40158fa51239239640d891c91ab2c5449848c996e621f2451c319109e2f5c377489b8e922cb43758179109d225e10985630da2364c18b8319116e1bbc41f884e910b1dfc5658321064641f4572888907ca2aea42fcc170c2235d43ff458d8efe19c42c68b66872f1f146c8880b07c60f941cb484d8efe158c3e28f35116e20fc42683191792135444282dd1549213641f8447108f22dc1ac483f8ac6187c88b483d93fe26dc49f481394ae19c48c047fd8e922cb437686eb02f21c923f0ca4318fa28ca3eec6810f211f664ff89b715fa27ea3e6c0d9157d1f263678cf48f8f1df404f91ba8f6319fc78d4233836e08ca0c1c67f0b6d02fe38e85ad017e229c0c147af8ac220146ad9223046507de0fb824a8f5310fc486479d8da603523bcc7c517ae2ae2058c5611d2a38f47348d9101611d0e3418016888f158c2238f1c821f19ec0878e3c863b1f04189831d189e239a3a0c1b7105911c621c84c708e210b239cca5717fe28f214cc31705311ca663e8a528e4311bc5bd4707893e1a92379c9fb18fa27fa378c9e9221a36d235bc6f30d6d131619185f8872f0c8c1cb8aa5098e131448646c1927e200c3328a528d772bfc58b8a528d671cf428846a98a3601da353d251209917c62f8851b0d47093c0a346a189ae023a32ac02318f119460f385d9014918f60918f0d1ed5174e0db8fb68aa3249c2c1425b812e096a25bc7c30732180a181c6150ac61cb400e86e310160f943a0858b0c3e0c0a17ac9c309dd04de3bf872d003a1b5c37182f5026e18f432686150ac61f6c18284ee826f204c7d38137096e2cb43b983d303ca1de430387db01ae105c3238309184a358400284fe896f412c2fd8607062a13ba09bc1370bca204c36b84b70fb61db42bb84ef1342412c3ff855b018e181c1d586e7070236d477b86190d36214c6f885c11b5e185225bcacb096e267c30a44b78c6a176c396801d0aee25cc2e9859085eb1cb400e855d05ea12dc5969023184912de0df86e7209600ec3038c430bb50bd609b81bf00aa1574409877f0e5a007431e8c6f150e2584187877522ee00ec2ed85510d7612dc3c882f505a2081c55b44b78bb61cb400e853b096e174e21b8d428aa3157420983db20be005c29885c9034104de2a881370c69154640986d70ba62bac59286e715aa18540f38b550ffe15443d585551a4e1c122a8c6c90aa21b322e9cad50c2a079c3b986511dda412c2fd85cd0c0e13bc86e86188aa319842e68c2d0c3113f627e86e50fae15dc05687fa89fb195440b81e709f9153e0c78bf30dc915368198a6c89ff01dc83883490bde2b8a206c1e5080237aa205c63b12ce40d4187876507a3033c20b41b184ea09dc393805681c340b40474049836203841e887a10092302c2d186dc87a306c43d7840d0d5a079c0248fb509fe190c3038943074f207c31d9081133a059a0cec1e70ba61ab2024c1b101c2067432187d70f921b5c02486070626245a0cec0e1009206c4206812d033a13bc1e8840d0f5e1ab41d38fb487a3186433886e50c2e34842a8419d8362038430c80490ce2319a070c54d0f5e0c440d880e1081a102c3eb864307a21ab40ce90af0ab6251212bc2f30a220d9c42f8112833b17347da86ad06221e3c3c689370d0e0fc412b85bd128e4204689819d0f3a09da1e8c1b108160f4402443798e360de21e8c3d10dc9102e0d880490046153c20545d389fe3ed22e2c81507fa43bc1fc87ff19ce417a2a7c1b1114606c4011801d0f92181c070854f0bb6157c4c286e48abf1fec291454f8dae0cca2a6c1b1081a012403d86e507a2008c3fd8a8911dd0f463ef83d08a6f18742d145138006144a27ec5d920f61642205ca8909dd0926677870f0e1a092444443c18b9a14da1bcc903195603a420542c18fbe27e20d8c04906f206c43e489b7058243021a9c4f511f614043138bf3057a04243ad8e7703f6402a0d8c7af00920de40d883ab081a0c4458f8a03025a1f5c505850b0b450b061a98804836301241bc891d09fa0f043ee81b1140626dc3c587890fae282c48387eb0fda34843ab87c6836306c427e877d0f5e038469f41b187821f7427e81b100920de448e840d136e1e243eb8a0b0a96280c0f385d91136207c16083db100e2c5c33086390d8d152e3f587ed1a421d5c31688ac858306c420687fd0b8e13f43d7804906f226dc393831107821df407081e7215e2c7c0528ec900ee0b043a38ee11a9e372435585b68a6f001491f43c18f5e1c6c20681b101c2240c3d78cab01d213f43be804906f20c443da87b7103e20542a08a0314161fb430885991d5e118c4ff807919c60f0227ec4fd100a0f6c44d44fd80920de454489f909fa1f6c50544fd80920de454489f90fca1fb4249852289cb1fec2bb430b8442017a134c64d0bb209a20d8c7d90f5e01241bc840d062206c458f8a0306163aa4505430b86222c7c50187db09c906c602483790362280c1858a0b078a13964fc83e10b8a201a185c7d900920de40d88ea914050b864018c1b0d4106c63ec804906f22474206889b103e079c1ed84ff14161fac7e087ed0c2213f4318899d02ce26cc4fc8807197e)) (q (ReplayFast.packedGroup 6 0x1f0c0d7860882771f6c2bb87d706a204ec5338a6914a6314c5c2413b801e19940038a2d144a15a436088070f0e1e14093c5d3115d017e30385db0fae00740078c430dcd003e007813b033a003c3b6871b1d0e1f5c1888141024e017a0cec00f0eda1c6c7438815062234cc82c840f174a2baa0a2c56923bd049e40a82cd0615003e3ed8127028a06fc0ce805703b6012400787d7136606f44988a1314ae289472389d107c21f145e58dd91f0202f42bb8e0f166e0bca0edc815079e2bd45c189231626077c596905f126506f62bb86710ad205140df8127033a203a0cbca1b183e27620a6ca1b18ce28b20a2c127029a20541e78af51706248c3ed81bd165a05142e2414d8aee1f5c00781270fb605342b48196829b26cc6bd8a08828b0c4440a8727169e0c2c5758144824f049c3eb800f029a06fc2bb87e10d6e370c0f481db14aa289451a8d8f13fe0f3c5d841db824e1f5c007814d037e15dc3f085430b1a28f20a6c1270fae15dc0a68db91b821da48dc414d801e15dc0a681db0ff61ca20a6c7d703d20c4440a800f029a0f3c20b918b165a080201cc0390e3e20da0f4c3c507da2bc20edc7270ff628e2093c311001e1f5c3ed8577024e06fc3268ad51f4e076c1e786a683b71a8c6e186f3046a06c411c89ad1b9a36dc88941278fae15dc3ed800f024e05360a6819794a637343fd414d9b8615a4152893e824f0c4440a83cf1cf6024c3b98144801f20541888127001e1db438d87d71d0e04ec0a0862500bd050640a876d125104ee40a871b0fae1db42c58e7c824f20541e78b8315ea1f6c49181bd165a0d243ff8347045231bc6f6814d008a065a007c127001e04ec1888815059a171c312814110f2171c0a082590aee1f6c40a90ef0d1617142db841716b61fe46e44141902a103c20a8aeb0ff23724757850902821ee44bf8b88827704ec2bb87db0fae049c0ed916f062220540f486650ff6201c3be83db081e10541b68aeb07a6355c4a141e9862220545338a0314d227546298385179208e40d88207156e0ce43a4836283b715dc3ed87d7024e076c33287fb15fe302c894911283b701244d98db913aa285c7c082848277003c3ed8815024e0c4409d82cd0b8e13f43128aeb082e2bc40ed819790f2171209dc127001e20543eb802302761bd41888b67024a07a40a2841715e208143ba8b2d032e0da41fb91bf036107a61e981e90f45003e00787d7024e02b413a84e5148d09d6093800f0fae02b413a8fdf0aee1fec2fe4275815a15dc3fd82748c4b10a418545fd94ce314c6c4427594ce280c3e48a16801f003c2bb405f86221c9c40a8b4f15d6017c80087ff22ee0bec908400f801e1f5c1888727102a2d3c57581270a3e370c09385630fb62bc41ed8aff18a61f12007c5770fae049c007851e826b370c2ed86350c2a00745d7400f801e280c3b48a04801f158c007876914722a8c7344127902a06fc2fe82750c9a170409a8fa70b22049c4a78ba31315049e093825b16b517f60f382cd0b9a2d2477689a084eb15dc2fe894f037e1f5c09b8dc300ae0c4440a862513fa20ec5248a4b12f2288c18a8ae5179211bc11c85b704ea1ae4103874f8dde217455b4625916e1f6c0df81370c4a180c3fa831506460c84502891d13f632b43a6874f0ac62b9423985b506b2187c60e46258ac6370c5b2862514de28145e48d8f0472407451546258ac606fc188892f0c4a21362b18d8f109924be4f98a3c916f158c8ef462593f62ae45e48207047206c2301c97b140d17f60df87d71b8615dc5b286250ac617f43e287492262180c4aa4625809220ec525894b1422273c51189b31c1e0d7c59b82108bfb158c3e29131136617ec30881c50afe1114574458b8622205415f90011d0e0bec2ad8aeb15f6268209bc1370db90bd60ef83f508290a1602489b31412265417a892f050a1fec50b42858ff624e451489d507c21f1445b8bd1166e202c2c585fd0e9a0a141d242f58da2265209dc7db0d361bd417a410381b62edc31286290b06383410a8725004e040c09d4a0994ce28644958a2a9403059c20949f3888a15424f5ca1100de2722007ca671492378c4eb40018002003a4edc1e101e205624e1cf97132126f622d803493730e147b9499b8a221cf441649958ff629a24c2c2f7151635da4bdc38513b125e64e7838513f9095e18d86cf19521f147e5856504ad25be1dd8a8892d719cc457450d942e14344ea49619456288c5d78a2092ab284450c89f71392283c06d8fc2929f45bc0024945a1e2045a163c6d110d60b1c375494392ee04945bb80168e132b2c5164161834e1c247a740c38636158c0b0810301a2030a019c9c713be00cc4fd4937836e0f8c4164917879e1f148e183470c22081c6d3904a91c327f42b089fe90bb1d24374878398321ffa35bc56319d5180e3e083130dd635e44fe42c78e9237a2134c2690bb21adc16344e79e4e291a0b1c1631ca22382259cacb1435044e42e85ad0226139a20ec83f16060cc21a7c0d5069e0cf20beccad0c69057e36887c51b22111c2c0860306463454259817d02be1d3c14187830e39006e30986650ac63b5400d857f0c020b9c657841d12f1239e3678b0b1e6a1f1438f85ac908f00341058ab88b9f3e84459401b8c4a006a0b1c56302c50cc642388b70da23cd419843ef87de0bdc14343318e16) (ReplayFast.packedGroup 6 0x292451589d7018628640a6810a818727bc1c38563127a0c6c1f0890f0186383c2e88b3717963e0411f85108217412c15f8fa720de003c5f38145123e400c0a34107879e003c326904d1f4e2cb43b980f7028625a41a640b380be00dc3eb87db20de15dc007810b020e357405989f113ce278c4f086d10ac62f6a083c14d028a0afc82540b380be00dc3eb87db0aee02cc5168a230da2158c48b40b380be00dc3eb906f0aee02cc3088c6f029a0aac08385631496057e6458a10820f364487381071496276450d80c300dd041e8738d9305e20c8c4f540b380be00dc085906f0aee1f5c8258749057e051408387bf0ac61bb44968a4b139e284405982611795041e01b8749020d05161e782010c8e0fcc00281ba821700dc02f906f0aee1f5c0078145021635741c389d90b1a27420a2c5770d6e1f5c3ed800f13e2278c4f486d117b616344f0410b80be00dc83787db0aee1f5c0a28611029a057c50689cb144a042c610415fa1ce1adc0af8d9314ae19c40cb415f8d6e0c6c46e8a11143619c40af414d8ca641bc0078b8b21723e5c7d984ce828b017c01b904b0e9215dc35b81078fae477c3e08be90dd900de01b87d7020e181c2ed879900be19343ed84ef062a003c373821315aa15dc2f283811b1e15a430c8a9d1d1d041e02f80370fae003c0ce89ef14de05140a68106828b067450287db14560c543eb8577028a29520cec00f006e017c56a89450fae205c32687db033a06d474785c1029a03342c889b3086e3bc44f882c713c506d60ce800f006e15dc3eb87db036a27a44f8910d170906d6007805f15aa25143268817042606d43df87c30e9d06d6007805f15aa25140da414d8c9a205c2e0814d165a1fdc0f28ba30d9a00143d58bac836b084c02f88170c9a1f6c3eb81b5145a1b4437786ed086e1d242cc87ff019a0eac61141b5842615dc02f8ad50fae193418a81b5165a079403f8d9313b228f46ac90471b020b5c52b867308ea11aa0dac2130c9a205c3c1419d801e00dc3eb8e79207e017c3eb8a070aee06742c689fe833b19342e08591086e30f40a6c64d0b8216447478fa715aa205c3ff89a107a620644c588db137500de3eb8037026e017a01bc0370aed041e6458a18806f003c01b810713de27c44ef89e70da233d2083c037020e322c537413b82ce06d400b41078fb600dc1a880491366322c5258a07145a084c2b18f351b1e111c6c0879d067900de02f800f006e079c08389ef13e227844ef89e70da22d2409189831e7a2ac437883190ffa17ea083c05f006e079c007810714322d24091898314763cf452a8671233d041e3ed805f006e079c40b800f020e292c5038a1b145a0bbc10983151692048c4c18a3d1e7a11145588e4710be1d24546410780be00dc0f3800f020e01241778b490246260c79e86f2820f017c36881e7102e041c10988970dde1bb4511831516922172083c6d103ce003c4fb89fd13f2158c5f28b491b26048c191898313f63cf42228ab913fe15fc238861f0e6500de0078945006e27bc4f8891913be279c368884c806f003c4a287db006e29bc5258a07145a27641098e6c806f00dc4e789c7112e275a01bc7db006e28145248a2b0ac60c548ef4037801e251402f8697006e017c24786d1001e3634015810713fa27e42b18be51b263644191889b00de184430f8fa708420d6442784d5046e174420c842d08de05344fb813b13fd053636886710ce61e941cb413b8aba205c2e483950b76001407e8d511eb5041e6c686d10426225c37786ed14461d3418a8bd11c1e3a8c2104037801e25146c6802b006e27f44fd856317ca11140258fc70f9a160a01bcd8d0da2084c44b80370dde28cc5e88443033900de6c686d10fca225c10986ef14661bb48238d59088610ec16b8301006e0a6444840b387c2363459b80b280bf017c0ed813a816715bc2b8831b01660d7c1b0823f0476041c35940b387be0f74412846b04da17e202fc05f0fb61f5c2bb8235040a1994633814d124a02ca102c7d7040908d63eb8577142e303450d413b801e017c3eb87db032615dc09d8bc0816702cc5114205801e064a0f4d137066105266e1814881671994401878505ce2bfc309856320662e745a886011daa243c05984c7121906fe5298c7d1471017e02f857703b606fc5c580cd0fae07a2100cbe7079e2054007836b081e0c3c80141e983d21fec81991b883d3294c2c68a68837f017c0ed8be7079e205400781bf0eda1ffc4c283d483b70f3c40a8e7b1ac225f20dfc05f102a2f9c2bb800f130a06fc3bd8a8b0cb20daa0dfc81500be15dc523856314ce1f5c53486d1001e1f6c514893917ce2e2c1e789851b72128492b90b902f20f5c7f18282837b1b7401186d70605017e3ed800f1782017c3eb87db0aee003c09dd08722261fea02fc7d700be1f6c6298a29001e27b449c857714d204ec6dc91d91472050636b8acb0ae215bc772870d20fa0aa42fc88890d8a2aea09dc7db18a6139c2bb405f8fb6003c5e0805f001e0bbc2bb87d706a2050453389ed14d2314c10986d1027615ec523413b94ce1f5c534805f001e27b46298a2905de04ec3688213127231143768d8d192e170c2e3874d075e28e44ea819d8892012c4498f288283003c17787e5210e1994515892513c628b447c86d1100638fc3c387850e621d3457f8037115e))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc0018a2b01b61a5429140bb94762954855872d001e24f453985611d0211e4827805113ae150c0018a2b103e079c05d8fb5164a0e9c81040bb801e24f453985611d0211e4827805113ae079c40f8d5b0176315c0018a2b01a60bbc5b688d700be1fa43f582d3015a0eac09d40bb83a6041a028c56118ae2ea423c80d3070a38d408284390b6a01841ac8b6d03a500060268033000229540078a73127a014409687350cfe429a028c00f14e6000c515805113ad0006007848f14e624f42b080d301761b6436d800113ae042c1928b6d00ce035445c844b0b0500060698561070a38d41928b6d000102ee007856114e6356c0018e81127a02ec083878b0f5e1c3a083c5610f8a0c6418b922300fa212c81d40bb801e29cc0018a2b00a3036c7de8522809b00cc028804d0d9e01ac5b280c301a63cd45a5804905de0e1446580111399013600786971292290466886cf1572084c10682150ef21f0c465870b00c620d446888271f8e06347cc804c80d701ac36780d316ca030c5a58561119628d2035c00f21ee290466886cf0ef101460198051017601ac08341138efa42ba035c10b1e6a2d946ce80d300d61b3c4838c2b1d3a11241ac88ad11061c2c809824b0f8a2d0c237867d221a3f7c4f04107801e1b3c4a4859d021604b479a8e9d020e1f142b185670e3e19fc7748a1f2026044a083c00f062a0c4c5188fdf143d02ee01980510216041c05d41479e6a030a05dc051006602ec085c2ef0d5a048c7a881728177003c3678a5b21ee01440198f350f8a30446ad831301760974390867c8177003c367894913ea44ac4644051891e00cc34b80bb021601242478107001e25244ee8a1f01b61b3c18987c50af63cd47e5856516121c2c10982150ba220d40288d3108421c94627858682171724085855d020e251440f817306222b343be880510060f6c330840f033637c2083cb65020d042e007810b13b904de2e4855d072a1b3435a800482170e1436783510b9216742478e9d026e1cb4085813f801e0e1479a86cf01b625243e28ba10b060c6421f82990bf223dc43f88bd1fde2d0c0e981f71c7e308c15e875c826f003c1048a7708de10740c140bb8176034c5b28d9d020e0b2c2b08e811ab622b2083cf350d9e030e6ce80d321760d6438588a30f8902ee007894913ba43dc52d838501b61b3c3e28c13062e0c648a28c11121210fc43e82990bf221bc41b80511eb204fa019c00f1416247450280c30176041c019812d0e6a168a06cc81f03ce2c943bb86c68067003c4fd91ab1416403450284451f921d2455c82bb020e24744e38033009227dc09b825d028a1f0c7c088ad0c6203647224145983a1f14797831c826f271c4fd91ab13be2cbc2eb881f1baa3852019c9fb088a3f243a48207006602d44a24033801e282c4fd8c2b088a3f243aa87490576081c01980b5903e0c4417a81b10f1e094405a90ae8067003c4e38a0b13f6111448e869713be00cc1058e1505b62114468867f0a0206a47aa40bb940a030c05d800f1416041c09b8143903e05cc1888acd0e9222c43be878f03b2106a09bc9f713be45ac16040bb80f6041c05d810b8ac6168a05dc1070176207c1888acd05ea1e3a083c00f140a282c6158907235624740c789b7129a2adc3f5880510061c3431882b90e4502ee00789c72356282c3e28e9d140a241c247859d123a25144ef8f2f1d6a0d6445688bb0352211c083810b061a02ec427410b8a6e15fa083c00f2356282c74e8a05031e26dc3758fef0e19030e0078a0b123a27fc4708e812192356c5c788ac815b1844167406b84263cd46ce80d31f223a141ac884f159d017e6ad835c807719fc2dc403787862802007c03700be114c02f803700760ab402f8037007609a4326800f00d500ee02f87d7026e15dc3ed87d7007626cc08380c30fb600ec4d985770fae003c085903f015a27c479389e6815b00dc02f876d102e1f6c0f38a8718de0c3c20990ef07b615dc3eb80ad0b9a0f0482f86ab0b7204045ea8a110ac612ca085c05f0186079c01b87db007626cc3b685770fae003c4d08eed0b9a1adc25980ad22b627c2056c5770d6e1f5c259810b1282295c05685e082171adc56540c38fb600ec4d985770fae030c083ca230ac61c22061c05f102e00dc3b6803b001e041c3ff83ab0092030c4ef89e7138a036c4354107806e1db402f88170fb62a1c6378b49061e077c35e840f20be0fe2061c05f102e00dc3ed803b136601243b685770fae003c3ff83ab207e030c52589270675030e793815e8077003c01b805f0eda00ec4c185770fb61f5c06181e71e7a2d2435b82b50cc2041c8c090c52339030e01b805f0eda00ec2bb88170fb6003c4a280c313f2288c4f189cb1442158c06d8bb70c22187c30d87ff0b060eac21c83410e5e216a061c03700be1db400789450aee205c06189df13ce27142b180db10d60eac72187fe818700dc02f876d00761f5c061810b1496249c0e2410b801e251487385770fae042c3e18563146646e40a0410b801e25148738577218a22144fd41078de615da061c03700be1db401d800f0aee1f5c40b87ff134202cc42982b507fa0dac0fc823905f22a2c3be8701086e1c3c8608cd3133e1542059c55b0bde258c77681df080e14bc2fa403780be1f5c09b805f006e15dc3eb800f0fb641bc08380b314de) (q (ReplayFast.packedGroup 6 0x5ec4c189fb08f231f44318639009f006402789c682f7207c4ef891d0baa05ec4e3805523e611bc68b87370c72065e3308f4c82933a746158eb50d2e082c0a489fb08f22d0c43182611051052640f8c2b120e24740a487c502f6271c4848147115a1ba41da87ea82f7207c8538cfb0c7905262b4856b0ada18e42fc8f4d0d8a2bda0a3c7c30646356c38e84f50b5a345c46785f9099a10b2093c0c30d2e00042ba8127031e370c71f891910ea27c2093c18f140e277c4db8f39100606e4120823d1f92255c3f58aa9100a0e441444119826e3e243258765061e040c06788fd0f1d042e09b902f02071574874813681ab429c091863d1f1241643b2830f0a5d030e00786cf13ea282c8fe80d5001e1cb44fa912b15ae13ec5058a9f001e25240618d811081035600786cf1d3a30ac31b8803100a30bc0db816f115d030e1d78df8817700142db408199e6185c3a482e080d7207c16c800480a70f6c681403783ca00da009c04b0025013e40f81e70bb241dc4ce81dd002d00e60c686ed189e0ae433a402b8612005a009c409084221b442b901f01c50006007802b00920d4400986430c2a000437286270c0e176c01c8635009e014c2f28fdf0e2d014e00786430c4e0ada01cc013000200ac02483510dca1854303804f00a610a401c40538c0e179471485a3001e190c313894c809f003c32186e50f4218642b08e811c96201c17381268057003c00080130dca185401586350c86189c30385db195a30742b280d5009d00ae0098615000200aa01ccfdf010213ba015c00f091e190c37286270c0e176c01c86e70e4e0c44015869b00d61794110819700a6046425d89110f6e3fac12690ad201215045938d6680d7176c37280db0206013e00786430dca189c3f683b701a6176c452819c8057181c00786430bb61b9401c86e7029210a42f28e290b4600aa01cc6cf0c4e3ad4109857b0f860c5c18c80d3109e15fa015c00f0a9e190a009c00f005627f45278003144602ec0158a490002291c0098a33001e293c4fe8d9d1a5224b45478409111e10840018a231076279c8c38f2904ce3fdc025866b05323b5419c87e7188500ae00780010056012401c8a73140a0e144eb800301863f7c5154039800200ac0248013009e00e41c2806b01a6000c5b280590c4e074c7bf88cb14423f7c4e6405993aa3f7c5144039805600040098049009e003c3678a41070a2774536894900d639347ef820d065228c401c87c48057003c000802b14e642345338147140900ae00780010026013c08584450056016453686cf18561de43e188cb11ce18a476a404f801e282c48e8a0313f6189c5f984451daa1d5c3f68587087a06244564013801e013c00989fd149e0bbc41d813f8006288a009c04f009200040098a0505de0e144eb84290187003c52a8a670ed629ca009c001009e01240e282ef070a04fc02780010092071417783850026189c0e981d9085224543678ed501a6030c3e2820d02f636746158b0b0dbd07660278001038a012417783850026189c25380d31daa22ac3ab8b0b1159074e313832b2321004e49c89d508521b3c557801314a504fe007835113ba1b3c214909921ee296c3c988071b1e30ac093404f827e00045238a49091e003c52789fd1a522a3c4968d9d0812223c21088390006288c41d89e7230e099c794804f161622b43378546827f003c00081c5027e29cc8468a67028f392c56d8a2a827f00040e2848f021704fc02ccd9d0216212402c814682171f043e1810a827f003c4a48a6d0d9e3cd4615813f11ce1f1480a866f03523b543858f0b0c520d6209fc00f14da2c2c3e18315062607640e98a31143e1cb42ce8fdf027e277202cc7bf0daa1b4c02c834e83b3003c3e187c10056042c53681e914ed074e00788d506261f0c3e0810b213229b452d88070f2604ba0e2c00f1416280c5f9800f1416189c21e87ed140a1d5c3a58ed5123a30ac45685011cee04220ddc81f03ce41dc3f141b5862a0c4c2778fdf0d3505361888acd103e0bd40d88251058a237a09ac81f07da05cc566831106d6066c17a811511bd000600085db0d9e1854303814d0c6a1d840da87c50ac6168c09a40d58eae1d5479a80d4836b1b3c30a87c30ef1053600086150c0e176c0a68049036a35ec2b085630c3200ee2e482e5030600ec241848501fa005c1f98f02836b003c1948319062e1b3c30a86430dde06d44278757106506d600780d30c85065e188827e829b000430a85db029a065a0cec567109e161a0cbc00f0c0e190c6ce800f0c86181c069800f0d9e190c3718d7b0ace159485d84211e6a17420a6c00f0c0e176c3218d9d0bb6181c0a4800f06320c5c3e1864300f6179406d858301a6213a0a4c00f0c321584367810b0c8504ee5728bc91b9e0b8c38e410b9e6a1f146ce80d3114502ee41d82ee8003000452480bb13f9041e38e8b7a81b32d2c6158d9d120e000c3388593162e0d6445687670b6a108c2d740bb801e293c4968697000621d46658a22809b0ee468c87ec802730ac74e8d9d0f8a2d2c6ad831306321c7445685ab16f6212c1098383002500ce30e84a70e69000600786970066013449e8a730002000c51580bb0b3a041c4eb87350b9a19fc7088a190262404c459881f03ce251c06c83db0d8e156c0a4863f12ce40844588297061e46dc1684107801e) (ReplayFast.packedGroup 6 0x2632156cb3f22de478a076c0110279003e00780ec8133003c04c42a9801e1532152c00f0d210a5e007865a8527003c32e428d801e2252144c00f09250a1600783448507003c3d6427f801e259213ac00f194109c600782928063003c0184069801e01a2136c00f0d2909a60078cd084c3003c87b4259801e49520ccc00f0331093600790928497003c726423f801e426211dc00f219508de0078636846b003c5d34221801e43ea10ac00f22e5084e0078faa841b003c8704209801e4512102c00f1c710806007894883fb003c53b41f9801e287a0fbc00f0c8507d60078a0a83e3003c4ee41d1801e293a0e2c00f14d906be0078a40833b003c52d4197801e0f620c4c00f14e5061600789f482eb003c518413d801e1b9430386430272008c3fd800311dd04e63ef8127801e25b2040c00f14e633cc533401382e640bc0ce4011801e004c0088a73010237046e18a6f031e039e40187e90bee1cfa040c00f002229cc0408a0481bb065c40140c38c72207c2e080630cfe1b1c3618f611e9a07942aa8b5b091240442cd408180061f7c51540278cca0202009c00f002229cc50280030a4628aa008c013004e000c3678edb16ca00440008575120e3a7461580dd1a520e3c210844900ce11941ac866f0352348442b8881117e222c467880718160a341ed81b3035e039c2ce8127018604e409e8e8d0fbe092c0c78b431f921094248847e827b15bc30b84cb0c0904e65168a0d0272278a061c7c309da030c8c1413992ee106426585a30c2e1812093c00100222d943678edb0006241c74e8c2b01ba34a41c7866f0352348440381b301ce108444087c5053204e4093825d03ee2d0c2398706824f201c1ed8b650a46049a09cc61715f1049e2108299136626ac6fa8ff70a8e272a073cc0b100e2e743528617093e32f474440dd800615d443a89c11451030e10981fd15ae323c20f85b4817b199464640798d9e3a744838a031db601e44ff8c8d071e01ae03381a910c63b2a013c01114062d9400980271cee18b456d89f8804f280c3678edb071e19bc68f8803163627e2009c00f0022000450580c3002601ac05e8523001e1f0c80a825d18561b3c74e8a6d181a199457f80dd035234840d98a1f1fbe40744ee8239027a136c78586a51686125401340bd801e01ac3e1901518561b3c74e8a6d1462347c255808710d2222c05e8a1f1f562f2c6ec8dcf15fe030612382ea817b003c3678e9d185629b468f8087111612ac03587c3202a167412e857506a2036439680dd1d1a2dec145846f084a311c2b989dd016e030405e872f02720e941d581cf07b61a7206ec56f024d03660078e9d0a22220427a88cf14ee18dc606849c80d7003c3678d8f0f8a28c41898a1f203a08e479c87df0c6d004e0078c2b14da296c60a8a77002615a42d140138d9e1f145a58319001e252452d80e71ab61c72008c1c5002600440008b650b461b3c76d8e9d03d201ac2c980d9115a06940d4867720261e3c40383db036603743ef85c11f6a207c4e58a0d027205d40668977085e165a06ec311103e289450980dd06ea1052035c1e90d9e3a740a189fb13f231f40e889ff138e076403581f1115901ae2e086230fda0eac0c4818500d638ca0f8c311103e069433b878f100e10ac1f480dd13ed07a60ed8025876a00920edcc4d0d9e3a7448388ad0d1a00520ecc5c11162193c0f283c300d61e9a0e8c81f03a1074e5658d1d0f0102ee2e0916f01750746592865120410716008818f000207142e087e90c222f0a0e2c011031e370c34b80010aea1fa45b28ab7189e1fac15c89591d3a20f406c887514ad05d62e085b7000a1ad483c4127801e1b3c4a484f50a2223ec14c87c5202a1cf41068175156d01f62ae81731a8e028a031c5c1030500460078a0b0026000434b825d0d9e30ac03e8127001e071452085a3001e1cb43678e9d1856018c55b86ef1fee1d2427d81d1034a404c33b80110372287c403827107ca407451841d1801e252427a851111f60a640e94063801e1cb43678949040e083400884ab0a220744434873d00c6110c62787c51b1e128c27886ea8023003c188881f202619dc50f8807002202d41ed8763033107460078215041a1b3c4a484f50a2223ec39e875d0f8a2dfc14c41c5903e04dc8178172824f1a5c12e86cf185601f40078a5b0e5a1b3c74e8c2b04ba1a5c0938639033a2d146508a41168e218c27a851105da23ec44081c5136207dc10681d10dde13ec0e9d0150eb907166af88011a5d06762ea8acd22721e3a093c00f14b619c449f85690efa2b345d3407d801e252431b8a770412200c402846f0cc206dc0f888a700fa296c4b285b680fb3a742888881127e07d403e410b8bae06e2009c0c3024e004c0008d9d16ca1a5c2ba881f033a1b3c74e8907038a1e3c08585d703721d2445887e9156e1fac0bc8675041a0cb416a41c58b8236740d281df0d0e22b436385930c7106e640f878f0f661ed42aa802a833b1b3c74e8003033a1f7c512419d96ca168c06cc6cf0ad21f1418c80d88027049c00982c0829325ac58b40138186277c75a8907024e45ac4fb814900021704172878f13be247434b8575103e042c2eb898313f6240479e89c7002605e4458817ba42601da085c81f0215052606191ab024e1cb400089ff13be45ac4fb8e9d18561a5c0a48ad7086e))) (q (q (ReplayFast.packedGroup 6 0x189c3f682bd161a1b8469480d30c4e1fb41978d29057a10f476a86e10596080c79382b4859734a431387ed057a10f428c8b0d06a20b2c2bf8587058e3f7c5cc81f314ad0b2e37084fb0466235a163c0db124e0b0e0f989c4848b189c3f68bf3057a10f476a8b0d000e278c4fc81f31a52235c27d900b0afe161c3df80db066e23fc0fd4217944604fe4f381f31995034e39688d709f61a242bf4089827e074202cc009042e0e3441d805911aa022450181c514a62abc06983250f261f7c6dc8a690dae12bc56587af0842474c14c41b79ab6034c098922316da0d720bbc61d10461cd2044c00900b2085c41d838d0622004438d86e1011205dc05b8519004e080c4ff41778e5a006c29140898012085c41d8059071a0d443ef80b70c4e146421e823314ad016610b8009107605dc3ef8a691b7224e40e28a031bb620140db80d3011212bc232835910e2075c02c8a17062604c456587230e16091c38a4059871a3f7c59f8059154638c20bbc0110e3609143ef8176848b0c44166420397e6189c3f682bd087a3b5458680d3065e0ad436b877f1b9e2b2c1018245115e159446282df17a50ad6586862711ae286c27d900b0262161c06d81fa842f085c15a42bf944605d428c8a24856b280c0e280031451085e00482b5042e24744fe81f513f2281c3138bf30cbe100c3a8866d1cee0ade3468dce842f097410b800303fa08dc36b8d1f19522a2406c4217842a05d44928a2d1daa080c10b866d04650ad618880110e36002415a82c703e90ad639682b5000607840e842b58e5a288c0f0c01b0b45002600480110c0e078400384ef057e1b920f0c6e503c20ad430c87df10410ad60f086e50dc607dc161869b0fbe080c36e42459a52011c16b42039a52080a0f0c93b03ed05de47181fc82d3168c516400982d200240038011051605dc3ef80b682ef0044004800702d20a2c0f0817714721ca4291417780220a2c3ef817713fe26dc603417796161f4412281f30c1e34848ff817714ad09163e881f3128228f452b847910c619a439b811083c30044004800702d20a2c230871919f2099c0f0824513ee23944ff89df136e1782122c01108c21c6467c8009000e05a414581e10a461b04285917f041e0c4c1228dcc8517459c4928a2513c6200c40382e716ae444c3af8c711442218c2c488ae82d30024003816903ea280c4fc87df140e26dc0f086d7165d05a6004800702d208ec0e28249830a2c2c3ef81fd191608ca0b4c01102d21f7c124826794d207cc4f64249802205a40f087df0dc22c2c1078d2102621404479852319e612b463d8c0d09ee1d6a107ca1b03e62782101c4af008e0ad41ac41e186a2148c0c5c6650c2e062c57f4169924a28a44f18d2903e62c2c516875f18e228840608a0d04863484098820f0b5a102423585450c5609ac10140c183e628b43af8c7114420d440b48aab1216272c2d1804b15fe3b64060416986a2081c13385a30183185c5ce8afe816f08fc126400980221c6c188800903ea280c05b89ff180e009c2d189b6816f002450181f50622004438d80b713ee05a44fd8027161604c4690808709ea12ac44588cf10d203041c685a3140e26dc36b8bc915ca011c23984c917a61cfc3a982dc818327dc0fa89f91366443c1f08bcb1bb21cb477e80c083a7091c14541698546004205bca0303ea247418880110e360b0c4fc80271cee2c2c68f8ca90b5a002c026c5a3140d002e20180470811002618880110e360024005823f1816200c0fe877d0ebe33e43db8c71086e15040d782750931002e00481c50402004402681f9062605a41f0821307d20f9c15181af0fbe07f411b86d711821fec38787c50492021c27a800b016e222c4678bd306760abc16e4169838a2bfc6e780af8b4607f2026c1c506221c6c1618175009a116c23089771216015c1ed90591c0609f457f85a50df20da42df84a5197101361a8871b04ba33e40fe86d71a3e32a406c40098622004438d82cb009a0b3c0b48011059601343ef82b708c6078440d845b009a0c4438d80af0e921fa43f583b70a46009c16c862113aa29a450b8009063e074a057c3110e3632ac057852305b3009c6dc8ddb14d228e450b86770dae09220f0c5c710c203cc0f08eaf1bee0de215bc0110e360b2c0268311056d0b56322864100ed0ade00886fb0dfe1d2410387e90c2216640668b5d059a285a0b4c01105960134151871b08c233e41888168809b000c16a8ca3124a28a45068a2d2226200c585804d008e19bc15b82d7895e0d6216ac71b00060c441638a2885970c44008871b05960b0c167c7df02d32a0416740cb87da1c6c1bb8cab1206441407480cb0df605a4231886085870fb438d8fdf12ee264c60187df12060b0c5ac83c30d3a33941d442cf9bb60b36013852285970d44188871b000628a45858233145a0b1e01385a28467373c605823317910b0646f82c0826b175409a42ad87da079c3289074817702ec1f682ad090e25da076c5d50aba01fc89c81231e9a079402a85f50a7222c44c380ec858b030c00042c1862241647b581b106e2103c17a8129201103b640f85d51e9a157403f91390246352c0f2878f00aa20ac0b640118582000400880ed0bb615d430386e30d2e07dc43a86dc8583004409c42bf8fbe008c2af42b78f4a3ffc28042b59a420cfc40188050cda) (ReplayFast.packedGroup 6 0x7e1c6883b04cd003e093800f009e001c00886e1003e24740fa89f9018a27f430e80e713fe020c4fd8aa10fd205843f6817187660ed446b408383be207c2ae808281cf18741928b171d020ffc3f640c583be207c00885dd13f631f44ff86870b820b9405286c713ee193c8b5886113bd007e0078007034a013c34b80110dc2007c18a80c5000608040e8856301ce06bc63e8ab1033a1b6c41f816f102207c20b7c0db1c6a30d419d844105721024224886d10f6075c292821881cf0314001881f03be1574041819d03a2039c3088c13104603340f885e3214e07240a940e7903e077c2ae8083033a1c640e88123056207c43af8ff9179d03160ef881f0d2e177400181af18fa067413f8687014a0b9436381f90c9e21848b58184803f05d400f82b481071a1c2e486ca803f05d40ef881f012e00442ee80850d0e170436386110c9e3e243f68b59061e0eac58f8b91003e16f2007c127009e001c008800f01ce05c404181f481133e24187864f16b2240c3de8d330d5612247964083835e31f40ce8175062a184404180890ac62ac45db85810db607c406680b91b6607e2041c81f02ea17043278f8916b2020c1d580c50e36260c0c2916b02de07e440288071e7a1df433087591e5a155400f40c5861e207c06980c5044a0882041c64f16b20c5464b820701061c6c0c2816f100a201c1ce877d046e198414081c11e5905c6073800f0c22013c00380110dc205c448e89f913f61fa43f681610e920ecc1da8a0711ae207c3c78aa109f613dc63e8e7d13fa27fc4ef8f8922d638543ac89f7138e1aac7094171801e013c003861118b6207c3088011056a193c7c487ed16b20c3c1d583d1044a08ea073c0070022013c07381f502ea17740e88563062a1c640698acb03f9039e003800f0c22039c00889f9123a1c6430880d3140e05863f487ed076a32a445a40e780221c64069823b18b205ca007c04f04f2003c37980e70283067463e81ae81cf000c042ca2518fa2882007c279009e001c00886e1103e021448e81f513f227ec654800f13fa2a846368fc107660ed445a88d6801f170474785911d322e1c5ad846302e20a6c887800f0b6d021613c804f000e1a5c00880e7040205d40d78315010a07442b18ab10dae07f441f80d30e36260c0c2916b03f23cf40f880db1c6a012c25a844102c226e2042c1af062a080440f85c11d1e164474c8b87019a2d6c2318171002e0a6c184823703fa021402b8141030a0cf45e4871b1ebd02162e08e99121602140fc8c8b0309039e0038279009e039c00182b5924a016451140e7903e00442e08e8f0b223a645c380cd16b6118c00b817105a60a6c34c859301cd0a6e3af878f0e8e0a6c89a40e7924a444c51686d7116a039a13cc279000e00442ee8719009e034c41e82b185620c54001819d03a2431c0fe42b1944a444c49f4279800e0044107c5c90aba207c71586c303ca00145ac8309132d03fe40f80c720422c92027c523009d01464c1838d04ce235481e81f3147a295c2c4856108f22ea43c9820f209e040407f805113b103fe1f6881f03ce23b483b814f01fe104213ac81f214e079c09186810d06259c40e801684cf279c0f98a4a849328f482489d8809f013c09341b7903e1c6c18882f501a502865448fa11a4622ca027c04f000e02840db8011049207d40e881af033a09840ba82751e76386c0618c2d08ea19ec0ba82011952099c2d681851b021022124c697049224744fe89f913fe23844fd90c919520c9423c8e811ab62f7c25585ad09ea017c827886911b20ecc0d685490fd612641588439098a0e8a0dbc0a1009e001c00881b703ea09840ba8273218a07f2139c81f0e3215743af80d3132e077c341830f04e506de40f80110e3215740db891d13fa27e44ff88e12192356c654835d0556100c4b38a0701a6077c34186c8836f000c40f90bd124a289451181b7141a09e4889823b100a031c188817307b6066213cc81f0e3215743af80d30dfa077c34183f5236e09ce4b386c88143167400386970022168c10b80a113f227ec4db8a0703571b5c3868477056902860088007042e168c02780a1040207440d78175046e07f436b83151b1e15942b3870f201a08e413c8983030a08841398f3d07ca07c440581ab0a4909e610b881f0cfe1c6c188827903ce1734363920d12cd09e602b81f1187209e215ac803126e2012050c011000e085c2d180a10477000c4f181f314590286003881f00220c44050874916b2079411d40a18622004438d8007103e3e7c80082fb05f23ed40504217903e19fc1ca82170c7e2d62133c75f103e1c6c1888f9f01a61df40ef900e842f207c33f8395132e0c3c4b340c3835e067411b8b3303f9021604288eb17d5013e29181270022001c06185dd009e09d457280ae809f001c06186390022177434b82171306148c133891d13f227fc4fd89df19523a0423c858910c6013c4fb42678bba09262d18244842f001c06180110bba085c2d18523048a443c4fc4245800628845129113166628b211dcf8f2226106a10bc3110e36031c31c85dd0406079c0f289b48407207c4ce90590829034e3af81b880b318742b18adf0b010026525851914ad001e02c8007001228a43ef8266801301640038009049208ea004c00900b2001c10b80110dc2189c5f98b0d048a034c469865e81a7)) (q (ReplayFast.packedGroup 6 0x7140e8872d03c1032e1c282ef01761f7c065405991aa0162065c003057e28a205dc35101961f3c05d8245015502ee3e780cb0e360c443af8cf912061bf44758463220a03a411588611f1a0a84634878f1506039203dc00705de0e140138049000201ec13d81f113ae1b3c199849b051901ee1c2835100f602ae11f819d009a06ba03dc00306a20144291818b037d01465129167144201364318110804f009c0268607000e012440f81bb0bca0e04373831105ea02ec38d80c7032a02ac03d80570c2a47ac69280db000a005c03b80510aaa259c61240bb800e01240dd86070bca0e0437381f7000e01240dd80010176049e00187f4809b009c0038049103e06ec4a28311009a07d4093871b036e031c05589b700ae47ac692900100ee1d240f2841a824f07d448e8007009206ec4a28001058a281405d81e90fe901360038027103e01240dd894506220bd41c281f1122a013438d80c7032a01ec4bc80ab00ae47ac6928005002e01dc39a85550c7e3092055c55d0b9205cc044814d0df2028a03dc71b0bba02ac421404d800e009c02481bb128a000405d828c804f009c09e40358112170c2db916f050d009e0038127006a251438d8311009a01ec0fa8027140501ee0268007006a058a026c0070092049c01a89450622065438d817b009a01ec02b85f323d60a1c2db85b9024a436203dc007009225142918311032a1c6c044807b024a168c07e8455003e137482c80170ef6094490686fb054e1e541834195849e2b0203dc07b050e16fa026c007128a0c4438d82a300ae09f411c8bc9009905ee01a8523051a001a072c75f0f1e1eda044c483090a41644bb4035824e001c024811f1fbe01ec04481f514062f0438d8311004e00d2044c0070092047c03d8089025a049c177803501ca071449c8735148d039607281d100371fec3bf801a81cb001c02483510006062a01acb7d06221c6c08f82870b7e37d482c853b090e14b43db8b59006a0392093c12702f624740fa8a030512227a0bdc127000e00040448163870a2754332828d1816109a093c00700920d44093891d140a07d48d58a031db62c2c09f8233009904fe73b85a8824f00040448007070a275c0f886cf066603162d1818e8113001c580804880f715e4024404f8c2e291a01bc7190b860e2c2308ec1033e12fc2ac82968053250452b8a1b147a16244f8401f890634aa008cb5902f5003e279893f23ad001e00f800f009e001c00880290c3200dc41780538c2a181c02987190aba207c091807b07e21f7c8bb819b0f6501ee85381230e321864338881f01a617d4011837310160f6c0cd4037809e007c0148007002217741184029803e181c007804f0052185401b80538bca036c028cfbd03ed00de0da87cb0fbe1b72014c011000e013c0078037103e007c30386e303ee17040ff87df0dba007401180290c22193c7c4808916b20c3c15586d70fde3fc439f83b90502130c26382d108420a6410386f71bde0cf2014c5c103fe03fc06240198032012c1208f110e25007e007804f000e004400f81f5005227fc63e805313f500a60fa891d071a001c008803713f601441f880ff024e00a2028c1f50022001c01b89fb123a0e340b181c1005327f44e385631f8231b45508f2f0f3d007e007804f000e01ec00f80290022263c0ca4029809e01ec00f800f000e04fc0a080290fbe014209fc04f00f6007c0078007002204fc0cac38d0fbe05be81e81f314ae19c439c413f903e031c3ef8311204205bc32781e5222204fa0b7c0c716b201dc1158952827f0c4438d80c7103e005c43085551a6a309200fc07b001e013c003869700221b8400f81a5131e0fc407f8127027e07c410081af030a074406d8563176e38d430f8439178e05bc292413f8022263c1c690e700b204fa093c68703be207c2e6811d128e1b1c0e6855b032a0a4a07fc68703be207c2e080a50d8e3c3447e401f80f6003c02780070d2e0044370801f040206bc09381d10ac620fc07f805703e2036c71a843904120614292804b178e26e40d3816f83ae05bc14c886e84131c6c18880d303fa2f2411c827c81ff3f7c07f81c98fbe0882093c59d103e1a5c13f81ff024e1f7c7c481fd061e105c3578ae508de3cb200fc00f009e001c0b181c100521f7c1c6801f058e3ef20e0c81f0b9a079c42c8309115244441d589ae805320ec30e85630b0200a456f4163800e207c00885c103fe049c3278f8916b20c3c20b86bd215e052e3be895b1009049e2e081ff018b207c5c3801702ce0dba03dc007103e003c1c6804f0022157438c85dd00f608040e88037033a19c4062875f01a605cc04f81a5030a1df47738ee5199e11bc0b1814b0c2210dc0918208818b004401b819d0ce217740e88563040208dc0fe80c5030a2b2c68b847d08f621f419a880a818b207c0638173062240845ac81e508260f6c1064037810600da03dc0070022003c027805380a6001c0418011131e207c1c6807b18da1d2404f87df22ed01ee2ee881f1486099c338875f187e027a029c0370e32034c2ee848f103e0e3400f805318da1d243e3893f14ae07cc4f44053903e031c0b98311159a40845ac877d00a6201201bc0c5006e01ec02a4037841e17242ee87190aba207c25e8d0d090a0a4c00b8309006d031610785c90bba207c0638311159a0a4c0f28531006d) (ReplayFast.packedGroup 6 0x14fa067c079144628a410a8a2b18562fcc58587ed1772042476a85008007000c067810302ea061409c81f9042643fa09cc81f000217044a882e5027241641f98685170e437c4c5864b044642fa09cc0010c8e17044a8836b218601d41de898b03d60012081c14d019e2d94001859d02720564000813913c628ac0818a0d09d630ac65782431d6a069404189cb08d609ac51041398b8218e42c884370272168c7cd414d800604d42e082e5019e040c000801516ca03942e0895103d232a465789ef13ae140440f8647111a05341ed9059100a1a143be8dc1081a1b2a0a6c00106d6430c11c80751e2602440258a3a820700042e0895113c6207c0f98a2d11621e3c0dc81030bad04d62e086390b2a04d42c840cf8006033c0c486cf02ea080434b859d19523a740a681f90636319c5e58fa10f8a091c4cd4117800208a410f8f890d510176000831109d617045798b831632156c32583bd00ba077c5c390af11be06c2067cb6502a6000c2e080cf022e16740acc01503d232bc50c914906360f845e583bb15da08420a9c003029b170409ec0410001033e0008a2b09d60c44020813d0b2218447c487e9129a0f2c3a480cf224104f618886cf086e3f243778749031e081c0b981b11dc208e48c98cc71e7104e62d1818f1b8644ec3758d4c826b19fc1728183219e119c2d18c9d09a610ca08bc00300c7170431c85910cfe207c5c380631e9a2d6a001c59d0006045c0434133989a04fc4f6916b142d021e1008175031207140fc82130d9e0c6c0988aff100a2b9c6e78d1f1796376404384ab0776084444588691cb605fc7bb86ee822f000c0068117024e299c4958a18824f2d940f4411b8c821cea08bc003018f168c5b28dc3018e3cda05ec181197d020600080f520d619143209068801b24945068a2914561b3c76d8e9d1a4222b4316894d017a168a001c59d000605d40c481c50d9e30ac04080e503e206140c48c2b038a347c3678e9d010e224c28888bf0402044411b85a30cca2bfc1ed836b04723c4c5a1804b1fde003423f8fc90dde2bb421182bb0732167a088cc811e7102060ba8d1f06a2097406c80010087168c0218afe800702045b2835101d2000c082c1e900f2299c079c617113d03a606d80d481cb00044c28c5081b72d942d1818f1b86253406387eb14ce29bc1da83b31d3a18ac15b40d593c6026e0f98168810300045b283510196000c04d83ab0692038406a818f1b86031c04040d58002024c22b865720b22c82065c0bb00022d9404984e90b46063c6e180c70fd629bc1da83b31d3a0ada063c001200e29a476d813e81770004515900702d1026e3f686170c4624e40ed8a6680f30c9c000401587ca005202cd0c900bd014e0d48496809333cc3f4861d148d009e586892c800f19ec1f288068007062c5144001800e012402c80bb0c0e000c2f283810dce0c4440f8001036e031c38d89d3103e2d640cc81e520b2026c20b400180b202ec00180270c32176c000863502721952000c0010c0e001c2f2881f07021b9c18886190dc607dc0248013159a05cc2ea8727026a1b743fa83150762014c08a86110c72066c2b4867107b617aa029c007103e012418882f50581000e01380bb0c32001c0248059019601e4029898301aa185430386e303ee000c0bb88ee81ab207c0f390770bb219440ee8159002e03cc2aa853116b205b2029c0070092016406580270176186430385dd0c2a158402984ef01aa431436e40d58e32178c09185dd03ce034c139811b0132054c26f908880a7016406585dd0176009c02982748197016440f80bb0c0e07dc003804900020ab449d40bb80b2001c02480d5128a0c4440f80bb036e031c38d86030196373c1ed8415081e06640f2819702e6375a05dc00700b2035440f8945004e02ec4ff89c7000228148d58c2b1822036c33086710c723d342d187d881b71a5c0038c0b140e004c4fd847910c604cc65e40d5825a02ec0fa802713fe247402c8697000e01241a88079022e035406d88e113fa1cd474090c90a46356c4fc8ca90b5a21940728661214e27ec23c8c57175220a4204884b035a098c1d9832322f60e7a072c0bb00b2009c4018e6104e626da06dc007103e04b402483510bba27ec06d804c81ab016440f8027017627fc00080d501b7198433886391ec1035605d8001000e0164096802713fe01241a8804d13f6369440f80d48177016400382ef00f2207c18880490176031c14680cb87da07ba05dc007070a0bbc03c800113ae15d41c2891503e21a5c1468875084d01e640f8311000e01247da8b2503ce416404d85550e3600042ec85310d9a3d448574059804e016430387a103ee302c28986dc80b3009c0038059123a280c81389ff00f2281405d8945138e0c4438d80cb00ae27ec13e847910c632f411c8807020a1c4417386668197001c0138059017601e450289450e3627fc50180db08c233e406540db93fe280c0fa851912f102ee4ff8a03204e001c0248351025a02ec02689fa817701e45028a030f9e27fc0fa851913f901e60fa891d00f101660138007070a01644e889d5000e02ec065cc150c0502ee003838503e21f7c093407b94a628e45348db9166501660038049004e01ec06580b7000e0bbc024807b004e032c1c280bb01b620ec02c852281b7009c001917481970bbc1c280bb0196)))) (q (q (ReplayFast.packedGroup 6 0x2fe8e289e1035a0c6c1f08bcb074a3bf40e940b793ca45ac5074053800214a403e8d6116b216ca00cc0790006014c512801914460c9405b8c6d09163f0205bca250032288c192806b8002288c51290c9057e28a4492852900d6278c15581f312ce28b41398a21233a16243308a0d0c8e1caa00cca251d0202dc00c85dd010900660008697144a0eb431c8a2122fa11e443189cb000214a400c89e2816f0004294828a80a724940298a23016e02f630e8fc118da158c15e8aef026d02de00180010a520352029c00300a6021c51440b5811e43aa043c0010b8225444d1807512e9014e03c892501e6003451080531b9e05a2029c07d00a6272a03ec51d0001014e0008b0b0a52278c060804b141a014c76c8243056501ae03c8001124a20c43f586e10a52235c0f989e2801b00042308ec10716046c6fb89708007000c006817503120674367806b03f20c6c2d087c480d700340c486cf000606740ba820100d6074413087c51b221b3c60883231ab62e84654813b0f52051a035c001001a06243678003033a05d474e805f00d605042b48671162e24fc2ea87c5046e010425b881f0c2203b2035c003001a06243678e9d00be18e440f85a3046e0374061405f833a05d40038ca903121b3c10081c5047e02dc60a85a30ad2345c3e28d9108f602fa006c0010006017c0068a2b14aa24f450c8c2906360f8429589ef0622207c7d789d709d600fc88e8a49206a039c633863b0ab60166330872a801b0164006805f00061b3c5b28edb185607a40354059801a017c00186cf16ca3b6c6158e9d00b21a5c035807f000e22b41da8f2b0fda02f4508406b944a283485e8a23021e09ba02ccc2b0d9e3b6c5b28003019e04fc02c400d8002000c02f800d00d62d940f48a25141a13ac3388c5f139501ae03c86c10d76200463a8add00f9003600686390d2e017c367890716ca3a740b1806a80ff0284509406b800245f40018a25141a272c884806b0baa01fc2ca81cf019a1a3a035ca251442481c6ee84790fe620041ad885080cf00042ea8150801b017c006800300b6313456e877f0b4604fc534405f8006019c5158a55127a01ac52480e70ac23cac654805f080602d2035c00300ce01ac0008a5518fa28ec04385d50ce23584401813d0efa3704458881f0c8e1d647c480ec810f01e452a8671127a299c03ec6170cbd01ae001806714aa28ac0358ca91d02001c27a88e9010e01f2068c5d5008102d62d18a6e810f0f6c068407d80021a5c2ba80c521861fa43f584e9076a18ca035c00314aa299c60385a31b81019e5b280670d9e3b6c09f890702d901665298a47155e0162033c00106a2000c4928a250d9e241c8038edb145a30ac608806700d642f402c8a2280d700041a884eb139605242d14067944a249451491671646323403588ae805f000433f839502e6246c4b34003805e019c001859d02ea062404381d103f21b3c34b831b0f8a158c050402f80ce167403e8697005e28ac49e8a1902b202861f0831b014100be03e869700ce000c2ce890716ca30ac08981e902861a5c5b2890703d203e40c787490cfe30ac2ce80b50222015c05c81450bae06e40d2802f07c222ca017c6cf141e111455c89e1041600bc56982da828b000440f818f06222c4c2058d8502ed02e64e480b9048e2f2a0a1ca1112960c6c2e7411380f21b3c76d8b6500fa019c0018a23141a3f2c09b81130fd21fac3188830826f01e47e082651f79044e0008079031e1d243678697016a28842228ab90222272c02b813713c605141888b1302260e6a09bc20b005e094c16d4111800219fc40f81e70b9a102c36340b58002063c40f840b026d01f603c8067000601f45338a2b127a28648a48a49211a32a46908b0b06362f2c6ec877f0fda0d4c3cd815a80fb019c001859d0d9e2b746158edb1d3a033c0f4813f142e31d418d8fa11059019e033800303a205d408881890d9e3a746548201037602d42e480830076372c2b18015088e01f42d6805523e610dc3778fc922a20aec20440b583e206243678e9d04021a5c0d7826904962ebc1038749016a061470a802f041613dc5698548816b0c4405a81b1046e4502033c1110006050c5158a49000205fc4f78ca9127a1a5c0dd881f0c8e275c0c087e918da1fac308862f0c6219fc01d83b30d92019c51d81cf11b212d42be82da830303147e08caf0ac6005430e83b5076615fc27d91f482ff45bc49e881f06220bd40bd80170fd231b43f585170c5e0ffc068c5a3214101be2b1861d1f7a3644068806e82f70004323881f05ea05de3a4818f0f1e1ee20a1cb6502221a5c0018907028605b400086cf144606ec2508c8900aa04941038ab915ae288421b85c91b9647ca0a1c90716ca044434b8003028605b60f48163818a03e63678edb0fd21fac7e483b512b210fc1ac82c901f1050e00086cf1d3a0d445118233103e191c1888a2d05ea050c3c78c41144104460018163031207140e887690222168c11b414d83120fbc36781d10b3a45bc188828702da05342db87490be61bb47e48baf0e4e081c7f78c9504ed05b612e81890d9e0d4423780890e222dec0d781ed0495058e03c8b650006058c533908d0cbe155c4a6416396ca000c0678c4d022204fc0f485a31b71054e82c836a829b0fbc14385b70b7e17cc09287270f1e483c00b410389c2) (q (ReplayFast.packedGroup 6 0x26742088017038e1a0c0a7872b01e21832069ca2114461f4c515404f8c3a013a05fc5a51dd102e640f81df0d061e5a059c087033901fe03f809c815b1cd44e7409796061cd204ac0011456401c51640738bce0002038c3b50fdd014e76d883080372dac000400b8ff60712001c001001605d40018529030a014c0058071000601cc00d80a1007a050200dc1d100360712039c0010016000c0388073010e1774275802b033a06bc0f8895f03f101ce005807102ea0714332807318ce07e2039c00b00e2071433280030096067403f8569046901c6001800b02ea0004294818522d607e42d18237074207f2029cd9b03f100a60f385cd02ad0066073801180a60122007c0970d022fd4233400b8002002c00c80030dc214a401480ad00221adc03880b5002a003c06a861d1e5631b47e0857f076613ec46b8785001901c600080ad103e191c01e8095000201cc03881e5079a13fa04ac001015a00f43238351103e2d644ba80950a1e1cac3308803100e1df41ed87b30dee0d2c1a380cd01663ef40968b63009a28ca04ac00112ea2d6405a80ad007a191c29486e12056025440980dd0d6e1cac28a86610982200c300861d23710256274872d012a18443f681710fd102d646a892c812b0004323872b0a2a136429a90590bea025409084b0807b000432385290e32038c02a803d00e60f3407590c308aa416424084b8807b000429480e300aa1c64323881f16b225d404f899708be0c2425c8cf904bd004600080030056003c3be801103ca0f3407b864f1ffa166422d80b5007a034c15240118002207c5ac80b908c640d40088077016a0c3c14a82a4817300045ac902b0e0208bc7c480770b32156c047851509b20a92015c001103e191c6b08b5912ea118c325902b0b32145404784d10e0241641a18411081e077c01540ad8d761b041f08801017202b40008529013a1adc90b9159161a019205cca1712420192056c0010d821aec4008d6112ea13a4231807f08da18443f683ab072639ec30290e70a420ffa03fc0011ac22a9a02dc0f301d900a600080030a52002c00c80b900b61a5c03f80ad01f203545a08f2b0f26168c2b08325000e00a405f84030f0e0d7207cc001103e18e42d180f916b20434815822708c632cc5599035061e0b44147810f0aaa005c3418c08821f207c3ac87dd0d85043607c80ef16b2043405ac00108c6116c37b80b4821b000431c87010b3225c4047855b09ae113207cc0010c7207941e680f7034616647fe89bc81df332400040ad8002002c05c801900b61a5c03f881f000614a424785dd04e6157406a8b411e560c943c980bf0efa1f1c077874916b20c243f481e50c7e30940568742817f2014544868d0806286a02dc001001602e400185290032016c3bf80bf0b4600a205fc0010172000c2948019007e02fa05cc0010016000c05c881f0c8e039c0798b5912ea03b431d872b0cc21a04341880320b2005c3be830903d605ac17e40f38002207c03981e50c7e430c4ce905881db000429480e300aa168c38c8647103e2d644ba8997013e18ec22f8309021a1454299879081cf00043238d610c722d644ba846320561454350859881730004001852900160064024809d0b4611a446a807b0c4e0584004409d8e32038c2f680550e8a000407180550e3240d44ba90bf01d6115425f809d01721bea071c0010e3224d2024c0011ac22d644ba84630c8231c4236400d87660d6446b83ff0bfd002e000800b001a006400186e10a52012405080d51e5618747e08c6d0ac60ecc2c2857f09f6058446b40d592960f1a05bc7190106034a050c0010a52191c0dd87f1094232244c88125054a1d7c069878f0dee42bc32b802a80930004294859d0092028473780b68143005428580d5142d012600080490a3e3f041d585ca8093000402487490a5202843f8899101c6439c1e680650692233452340e38002439c0328f97148e29ec1a440a1800237d433189850f1a04ac1a3400b8032167400586970142003400182170182283c07185a31435038e3bf81aa81bb18440b040c1800214a433f87b10c8e128464487f1132208bc4b38c2512ea269c26b846680170004006800300320304294800b017f439c2d18ca9032639dc05f400b800200340018019018214a42ce812d0b4632a40c98e771a3e2c2c2d680d51242002c50d40d587c225ba067c347000102fe68f8b0b0b5a2194443800b1d5602fa060c001003e14a406080730ede030c3f8899108b2135c7cb85a3086a0d2423783ab15ca448a061c07305ee198c4c28e7519620a1c269870100422fd45cf846681830004654903512ea0d240bc8fe7019a128487381010b4603040b0877f1816373c20188b502aa0e443f540c1849227c200fc0010a521c644788f8500aa32244c884550906007c26f86fb0972137481a80b98f56061a006c003001a021c000800300fa006429490e7009602de0328a171fe62f2a032c07901e5012e00085291ac225d45ac807508c640ac4c882a509b2195c4d28152801b000c03e800d0096170433f81350c723a642ca85b704b61222025c0030032000403e800d21ce15d42ce86e10a52014c05c80b70096028450b404b80f232a473b8d1f161616b4280886510aa21dc4438cf70016223405f804b1e26038c11e80c100ca0ecc227869f0fd9030603c821b1e51) (ReplayFast.packedGroup 6 0x1245c190590d02007a024c3110406003c40f83fd1006198400f889c805b1fac1d5802c80771a0482c402f800214a4188817b0d2e15d404984e916ca1fa43f5895907660ae455b8a2a801f000418881e70d5a080c31d903480130004003881f000600240078d5d007e17340f3898302ae047442c8309082e105481a83db02ca3bb2007c0010012001c40f80030c8e04e400780a1000a175c0068749006205ec3d983090f1a03e2002c0010376015409c85c90106372c8f980050132143c81a829305223f6a002c0010b92020c6e581bb00aa47cc40f8395170e001482c8f03218611444c8400f800204e406080c50076175c33f80f30c8e207c3f487eb0c220eac364802d06120c3c20080f900ee0dac269800f04a900b60a587ba804b2d9468080388013000400380030a5200240178035008e01242b1861d009e034c2bf802d015a0dfc01281db1431013e40f8acd02e61df440188050cc20f6c0cd8394809328441bf89ce808f000401a8311103e17044a8811700ba06c4877808b03be02940494035800217340f38fb50d5a00d40e583f9206a156c7628eec805f00040048529000e19fc01a8063005e015c0a28001000e015c58985290622207c3f487eb0c220eac3648b8303be0f6c87783f9100a022c17d81b1081a081c6e191b91b822ae48dd402f903e00ba01ac00113121ab200fc00101e60c44101801f09a6119c0c889a720c5007e61b8000801300040038139062214a40bd8009001b2d943f48c6d0c46288c0ed8a488013000409c8529062205ec40f803b0fd60eac2d18b831b860f6c4028db11b822ebc8dd40078002000c00f8007008e357401f8049003e001c02380090dc2000c6ae8035025a1f5468f8e7719522c2c0fd848d009e168c006404f800203d41a5822f05aa000406e8349079a03ba004c0031aba1f540048b6506fa04cc50c40478002001c00f825d0a52011c004c001007e04b40048a67142e31d45298a39137e30ac65d852705fd011e00180c713960dfc5064009800201e45858003025a00fc5b280091cee32a468f850103f6226424683890cd60c6c1f08efc8013000c8b38a2500a2288440383551979001e00f8003000e0024023807f009306fc2858065070e2462023cb6500ca299c0f48a288013000400f8351000e14a412e800914ce28a449c8a530d9e15a433887c5100e3a046c8832307ca0f8c08340098002001c2948b6500c9001e003801f0006013c370804900d602fc15f85a30012011c00683870fa101ae000801f000e013c024809d0bd2260c370812d13b6168c4ba84e900d601ec006c0b51cee347c03786690cda4554006406f972e200c31391b8809f001c0744027a0b22eac88c8f032209001e000801f0a52013c5338a291272294c6268007071e3cac523802700dd013e0008529003e013c03782bf0b462c2c073406f8002024c32085f10002024c32083110e4e11742cc859100de0d0c48281b10952093c04784d7086901be00080930c8211742cc80e109ae45bc21a8481223241644cc8016809f01e412e8351000604b41c48899114221cc01382bf1a3e39dc0ea8b3519521402013c0011cf60eac06287ea803f000c00f804f1aba04b401a850b004d00d64f6837d142d009e027801f000635740398027013639dc01a86e1025a347c037866d0b4602ec3f4800d0ea23b5c50d40bb952a189c0af89e6801b1fa400687ec809f000400f809b000614a4063812d009e2d9439a80bb1296030a063c0c7142e0dfc4ea40c79cee347c065837f1242031c50c40cb9a3e39dc48a89d7018f2c2c1b2406f972e319c12c404f800214a401ac01f018e026a00fc001000600d400f806f0096013c06580bf0fda0eac1a480cd206624b403240cb8002261447a406f96ca01bc09680e51bea1cd41ed80c395fe291a037cb6500ca02fa00fc001006a026c03780db0032168c3f88c89003e26442f980c320b203e41b583090472061c1d587ed17922a52061c5a519b102fe4f6838713a901be000803501ca0bdc6bb811f0cc6261405f8287047216fc23785a300de42fc3b780c2806b000404d852916ca041401a40bb8002171c0498fb10a1e3dba01ac0010a52000c04d803522de03e41888287019602ec2f985b70b72121c4bb80fd06d2087c0d840bba2de0a1c6bb811f047216fc23785a300df370c3884035800245bc07c85170a520c4412e83510e4e022421480350146013c05d80ed148e299c49c8c4d00dd03b64a680ed01e103e68f1911881e3154c3c687b681db1d2467940a38002170c049855908ba028a01ac00108520224393852922de00d414385bf024a005c28b855301da03c43be80f882073f1423340f98b3a039c5338ddb18561d0440240f1800203b418887b70a7e081428384dd20d242e48a640e7831e39dc4a687eb0c4e2a5431583b31a3e24b407340ed8f1a040a05dc07913ae27541c489cf1132189c76a8c2b0a01026e000807900062494514809b0faa2834294837f1f5a28ac4e586cf161604c4285854b010202546908a23042a258439685010211026e0008a2906a202ec29489e30316026a05dc3511452062c05d40eb800213ac0f381d1029e033413640b1838a0624100819d047e2c8c05887930d89039e1ac868d0bfd037600085990b2a1bdc55940718c4601c206ac001103e2c7c0f38309061e))) (q (q (ReplayFast.packedGroup 6 0x15e861800080a704ac000405181260002027c3eb0001013603c88308093401c00040459f160002021d071000101063f88000807f3224000403b976a000201cc3c9000100d66b0800080672b84000403181ee0002017c3490001007e1df8000801308b400040078002001c001912f03a200241df8349019a038c00682a903ce207c20888a907e221640a040078002002400183bf06920334897812d01c6003400381e7103e22a420883f110b200c2003c0071f7a24b200ac003071a27940f98a3c80271f7c00140098002000c89783bf002a007c0c4802f130600cc0f3881f163e22a420883f110b206740048012806706bc141800c805f0004001912f03a20e3401f83511fbe26040ce823f1d0238f4401880703661e2c457401f8002000c00a912f077e04b400f8983005e079c40f8b1f115210441ed83f110b202d400987350a0500be0068007160624b200fc001000644bc01f89810fbe01e45b28003071a063c4a68dc30fd64234627818d00a500560008003225e0efc09680450d5a00540c481af0506148a00ac0031076025c006c523000500262d880ea800f1cd40328a468007000c003800903e20e1c1bf818503f2003400a80010a5206bc00f81d10622207c17a8647031200bc0fe8bc9047206c4103824a805f207c3c787b90e9232b200fc139033a31f400080930c96010409c8311103e0bd410186b1003e3e3400b84d308ce433c831401f8252023471b914d0862119a00ac001000e00340d78003001207c41c381850a520624367837f03f205d40e28b0b1856347c27a80d9118600540e88283029a02c200ac001000e000c00481f106fe07e41c38185038a14a40c486cf185605d468f80d91616010c02f400d8002001c001800903e20e1c0c2852903121b3c1bf81f9062205d4100800d103e0bd40b98acd0e921df43c781fd001e074400a819d04c20c14367802f0cf22a6c00f402f8d9e169c23e847b003f1f14375873f06460c842024015a2de219a007c0d1000100360008007000600240f88387030a14a40c486cf06fe07e40ba8201038a30ac5858d1f09ea0364461800f03a21da40a6800c801f000400381c5000600240f8837f03f20e1c0c285291616017c04480a2801300040038175000600240fc821306fa06142948189001e13ac01a82610509003e0968201038a2c2c57f8807047e19a4337808104ae0742004c00702ea00240d7800f0376005463e819c801f0d440038175001204b40e280ab1aee37d411c83db17922bfc0574009800204b4100803f01c60624367800909d6182c8538123002a07440ce82610cc2184432480790f8a304c5a8832306420572004c00103121b3c01f83510402071400481d10ed20fbc585800d833a08fc0978b2280130004022803f01ca39ec628823f0796400c34940078002000c0038009001e007c0068d5d025a00fc2758030801b007c0078009000600cc00686b700620e1c406400d801a003c01980090006007c003802b005e0122019c003001e003402a801f0012001c01e802516ca02b41c389ef03d2278a012c0010c8e17540128f890c960f2c86190bf06924164111858f1702023a012c001103e3d3403380211a9620ac81a90d106910036000800706a2007c004812d09d600340124031816a1cd43f040258066290c51986710099003600f8007001e0004275812301c6079c40f8b8d0cc2000c012800d000213ac04c881f03ce1d24018802d0a0a00e420883f50f1e070c3a3403987f6200c3be874701520daa016c00109d602645424025963a0ba200fc001001e0024003881f0006007c6ae803f03ce260c0098b1f0bbe1052009c00109d60c24187801312ce03548da872a803f00040078009000e191c079801f004a00ec0168b5912ea42bc31d877d16621caa016c0010c8e207c2eb817b005900960018015005601240158b650aea005434b85a300d2370c4a680390fd5007e001800f000e0054004803d003e00ec012804993de0e1c4eb403b80020054079881f06120c3c009896700ee1e5c05c8407002e134c081402580f2007c5b2881f0d2e000c0bd82f50fd21fac308818d0756009420782c90c5e0f6c1f99059100a004c0f18dc3012a45fc76d87c51b220e1c19180de803f000431c85d500ce16442ca845d21a100560008647103e079c83b80130d9218ec4b39035061e2c7a009c6810e85003e0008009000e000c294800f002a007c10e802f02e6004c3a4800c805f049c04240138622207c2ae8acd0e4e1754009803b223e045427186c2803f000400a8009000e04b42758fb507b6201c01986711485005600085290622001c40f8015003e00bc2ae8727005900ee000903515e6448487782fb118d00be00080070a52005400f800f0622002440f805716261fac1d591211706077c87783f901160bec0d8840d040e370c37690aa803f0004188881f0e9205cc02b8b13028a1a0c0bb40158002003c0048007007e13ac7da86ad07b640d431d855b15ee1caa007c009000e003c0008529062205ec00680010a520c440bd8647103e010404985d509d202145b287eb00e200541d583b306b244845c183db100a2c5c3be87a5081a295a007c00700120004294831102f6191c40f802f001e1fa43f5861107561cac01d8b82801f207c56681730efa003c639819a801f2b343be800f103e) (ReplayFast.packedGroup 5 0x9430c8671185a18d4013802b00420a72015c0010c3219c430a85630bca192401585a708fa00b46108ee500c100b61f188088057000430c86710bb619242b186cf0f121e2c3e2832100c23082010c55d103e414c04c8020804f00040de4021804232c43c7402180421d8c0334021903e079c83b802d09f20a8405380a90042009c067805306d5009600080110012003c30a8563001a176c367829d0002000c2ed86150ac61874002802a80230004004800f0c2a13bc006881f0622004430c8671185a009431a82f5159a1e3c0de40118002185400880248057000430a8c1d0c69009600085db0d9e035c5584011800600041888615103e176c0bd82f522de219c0be400f8002003400485db0d9e004430c85690ce2003c14e8015800201ac02a8619004a0322007c0010012004430c8569001a176c367829d000204f4007801392e618d2008c001001a01ac2f284ef02721a6c06b83e1002226a437340118272011a006c0090002000c003800b80ca1b92004c0010006176c2d180490db9001e00086e2800707dc000c001000e00d400180330391001e01a8009000e000c00f8039005e01047cb914d167d00260008035001a004c11b824d001619c405940018012005401a80070082000c00f8033005e357401c8f97229a0002004c015006a001c001838d001235741a8802b017e062c008401b805e01044e1400980121c6c00d870316b200c4022401580060054291800721ce000c1c680bc802b00d40018033000e439c0098081002a148c01b806500f61774001838d02dd00de00180350066004c04080150a4600ac03f8037037d005601a80030066004c040800721ce021c00a800d032600de00390e700c900560438003006600fc0038055003e0064067802f00f200dc10380cd1586005201fc00700060e3416189d8806b000c00f804d006a001c00981fd046e017440f806907da00e402b8b83005e01d407d803e80d3013400981fd046e017401a8189000e3ce41108239062206c41038271156e1d240b9405d809a0624367803503a20804001838d038a3a7479c8c0b1b9e08cc337835680a301a4028864b00e500d6006804d002608dc04180350442001c01a8055027200940a040358d2e000c027805d006a024408b81af18fa09fa041c00b009b00340098dc3031e000c1c687eb16ca2534310862300990206001838d04cd01de0ec807680f7001c6b5850c80f301944f6407781fe042c40f8118809b013476d82af14de37047f8400189420002039c51b000101c6323800080df2604000406b89d60002034c95d0001019e542800080c725d4000405f8a52000202ecb690001)) (q (ReplayFast.packedGroup 4 0x35c4c1800104860f8400389a90bc9001e014810106cd000e00380030002002c00440118002000c30a861d0e3233e421b8ec6801b00040088009000a003430c87fb0dca177441740118002008c002875f18e20024006800f800208c2006c00109de0024002804b00fa1a6c00685e48013148c00080110b461b7400e84ef001e1b940048c930d35002600080090c3218542b0800501e6016c03880630c6a18ec02c8bba802300042d18023000a13bc00c89128013148c0008009000a13bc2d1801d0046003c37280c11225003e000800317e61852004c001000a01f400485e4801b0004002805f180a1b9a004c0050032148c000800500be1b9c34d837b04862f2c27740058002176c004800d103e003c00886e70026001430c86710fbe1b7401180150e0a007c01c802f00da2cfa00ac01f03ce44f420840058002002400985db001a003c00880050fbe0074010400580021b9c3ef86dd000a1c12009c0010bb60024006800f00221b9c00986190ad219c400a869b0fbe322c36e401380021b9c03b81390e0a1b72008c001003e207c3ef9121164a2e0c00e802303ca0f6c0b380110042004c0d04021800205f430a40138d0a207c0b986bf072a0a7c01d40118002013c02880910025003e000800d0012176c36784ef001e18542b180110dce) (ReplayFast.packedGroup 3 0x80090006186441780010012000c30c8671000e008c3fd86e5000a002c30a803d0d36003c3b7877100860032007c0010012001c01187fb0dca001401e869b00061864338881f0016185404f899722ee0c2400b853d214e003675385e480070004004800700461fec37286dd000a017c373800b00061c1400f803900de006a005c001000a002400380230ff61b942ee80870461001e3ef80038002003427780090006186433881bd0012000c002800d0022003a001c0010012003430a8563000a000c36e80230dae1fec37280a10539000e000800500be1b9c004800d09de000c05080b70d36)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446446 : (runProg 6 (evenMask 217) (s2446446,get4 s2446446 0) p2446446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h51 h52 h58 h59 h61 h63 h64 h92 h96 h115 h120 h122 h125 h188 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446446 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3231 63),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z824 65),Z4054,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1621 96),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 Z293 7),Z3501,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1004,Z1773,Z2410⟩,⟨⟨Z474,Z3866,Z474,Z474⟩,(R (R Z1187 u32 32) u56 56),(R u70 Z1935 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z642 6),Z3969,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4078,Z875,Z875⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3586,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1051 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z512,Z3909,Z512,Z512⟩,(R u57 Z1234 57),(R u7 Z1974 7),Z2689⟩,⟨⟨(R u70 Z679 70),Z3991,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1452 u61 61) u157 157),Z2183,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3376,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z905 51),Z4111,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1704,Z2360⟩,⟨⟨(R u1 Z386 1),Z3647,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1091 70),Z1852,Z2479⟩,⟨⟨Z554,Z3929,Z554,Z554⟩,(R (R Z1295 u58 58) u154 154),Z2011,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u71 Z723 71),Z4011,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1509 96),Z2250,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3427,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z954,Z4135,Z954,Z954⟩,Z1733,Z2382⟩,⟨⟨Z443,Z3706,Z443,Z443⟩,(R u7 Z1126 7),Z1892,Z2541⟩,⟨⟨Z599,Z3949,Z599,Z599⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2067 57),(R u120 Z2781 120)⟩,⟨⟨(R u96 Z777 96),Z4033,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u63 Z1547 63),Z2266,(R u125 (R u121 Z3150 121) 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z4060,Z847,Z847⟩,(R u96 Z1628 96),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1025 u5 5),(R Z1795 u115 115),Z2419⟩,⟨⟨Z481,Z3897,Z481,Z481⟩,(R u120 (R u96 Z1198 96) 120),(R u70 Z1944 70),(R u51 Z2610 51)⟩,⟨⟨(R u6 Z650 6),Z3975,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1396 u32 32),Z2154,(R u63 (R u51 Z2823 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z4082,Z882,Z882⟩,(R u1 Z1658 1),Z2342⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3610,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1056 u69 69),Z1834,Z2462⟩,⟨⟨Z522,Z3915,Z522,Z522⟩,Z1271,(R Z1979 u167 167),Z2693⟩,⟨⟨(R u7 Z694 7),Z3995,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1475 u89 89),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2900 120)⟩⟩,⟨⟨⟨Z141,Z3384,Z141,Z141⟩,⟨(R u51 Z916 51),Z4116,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1715,Z2365⟩,⟨⟨(R u65 Z405 65),Z3665,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),(R Z1874 u5 5),Z2485⟩,⟨⟨Z560,Z3935,Z560,Z560⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),(R Z2035 u56 56),Z2753⟩,⟨⟨(R u71 Z730 71),Z4017,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2254,Z3095⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3446,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4142,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1743,(R u63 Z2388 63)⟩,⟨⟨Z451,Z3749,Z451,Z451⟩,(R u71 Z1139 71),Z1905,Z2560⟩,⟨⟨Z607,Z3955,Z607,Z607⟩,Z1365,(R u57 Z2076 57),Z2785⟩,⟨⟨Z787,Z4038,Z787,Z787⟩,(R u63 Z1553 63),Z2270,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z3303 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z4066,Z858,Z858⟩,(R u96 (R Z1636 u92 92) 96),Z2329⟩,⟨⟨(R u71 Z309 71),Z3547,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1032,Z1800,(R Z2432 u127 127)⟩,⟨⟨Z495,Z3901,Z495,Z495⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1950 70),(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z664 70),Z3981,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,(R (R Z2164 u105 105) u122 122),(R (R Z2858 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4088,Z892,Z892⟩,(R u65 Z1673 65),Z2348⟩,⟨⟨(R u1 Z370 1),Z3633,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1067 6),Z1841,Z2468⟩,⟨⟨Z529,Z3919,Z529,Z529⟩,Z1277,(R u71 Z1994 71),Z2703⟩,⟨⟨(R u7 Z701 7),Z3999,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2203,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z164,Z3390,Z164,Z164⟩,⟨Z929,Z4123,Z929,Z929⟩,Z1720,Z2369⟩,⟨⟨Z425,Z3689,Z425,Z425⟩,Z1105,Z1879,(R u57 Z2493 57)⟩,⟨⟨Z575,Z3941,Z575,Z575⟩,Z1322,Z2042,Z2761⟩,⟨⟨Z746,Z4022,Z746,Z746⟩,(R u96 Z1522 96),Z2258,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z4150,Z981,Z981⟩,Z1748,(R u63 Z2394 63)⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,(R u71 Z1148 71),(R u6 Z1915 6),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z613,Z3959,Z613,Z613⟩,(R (R Z1373 u92 92) u123 123),(R u57 Z2083 57),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1563 96),Z2274,(R u125 Z3186 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z3307 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z4070,Z868,Z868⟩,Z1640,Z2333⟩,⟨⟨(R u71 Z313 71),Z3581,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1041,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2437⟩,⟨⟨Z504,Z3905,Z504,Z504⟩,(R u57 Z1226 57),(R u7 Z1965 7),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z673 70),Z3985,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,(R (R Z2168 u105 105) u122 122),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3353,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z4105,Z898,Z898⟩,Z1695,Z2356⟩,⟨⟨(R u1 Z379 1),Z3641,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1074 6),Z1848,Z2473⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3923,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z2002 71),Z2710⟩,⟨⟨(R u71 Z714 71),Z4005,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,(R (R Z2219 u105 105) u123 123),(R u120 Z2909 120)⟩⟩,⟨⟨⟨Z190,Z3417,Z190,Z190⟩,⟨(R Z949 u115 115),Z4129,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1725,Z2377⟩,⟨⟨Z434,Z3696,Z434,Z434⟩,(R u7 Z1118 7),Z1884,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z579 u92 92),Z3945,(R Z579 u92 92),(R Z579 u92 92)⟩,Z1334,(R u120 Z2049 120),(R Z2775 u56 56)⟩,⟨⟨(R u96 Z768 96),Z4027,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1532,Z2262,(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3491,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4165,Z1000,Z1000⟩,(R u51 Z1754 51),(R u63 Z2399 63)⟩,⟨⟨Z468,Z3816,Z468,Z468⟩,(R u71 Z1155 71),(R u6 Z1923 6),Z2586⟩,⟨⟨Z633,Z3963,Z633,Z633⟩,Z1379,Z2124,Z2797⟩,⟨⟨(R u1 Z808 1),Z4049,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1586 u127 127),Z2280,(R u125 Z3194 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z830 65),Z4055,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1622 96),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 Z294 7),Z3505,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1013,Z1774,Z2412⟩,⟨⟨Z477,Z3868,Z477,Z477⟩,(R u96 Z1191 96),(R u70 Z1938 70),(R Z2593 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3970,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z4079,Z876,Z876⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3598,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1053 u69 69),Z1828,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z516,Z3910,Z516,Z516⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u120 Z2690 120)⟩,⟨⟨Z682,Z3992,Z682,Z682⟩,(R (R Z1453 u61 61) u157 157),Z2185,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3378,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z907 51),Z4113,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1705,Z2361⟩,⟨⟨(R Z391 u137 137),Z3651,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1093 70),Z1860,Z2482⟩,⟨⟨Z555,Z3930,Z555,Z555⟩,Z1312,Z2016,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u71 Z726 71),Z4012,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1510 96),Z2251,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3441,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z959,Z4137,Z959,Z959⟩,Z1736,Z2383⟩,⟨⟨Z446,Z3742,Z446,Z446⟩,(R u7 Z1127 7),(R Z1900 u69 69),Z2547⟩,⟨⟨(R Z601 u5 5),Z3950,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2070 57),(R u120 Z2782 120)⟩,⟨⟨Z778,Z4034,Z778,Z778⟩,(R u63 Z1549 63),Z2267,(R (R u125 Z3155 125) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z4061,Z849,Z849⟩,(R u96 Z1629 96),(R u125 Z2305 125)⟩,⟨⟨(R u71 Z302 71),Z3524,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1027 u5 5),(R Z1796 u115 115),Z2421⟩,⟨⟨Z484,Z3898,Z484,Z484⟩,(R u96 Z1200 96),(R u70 Z1946 70),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z651 6),Z3976,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1400 u32 32),Z2156,(R u63 (R u51 Z2824 51) 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3322,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z4083,Z884,Z884⟩,(R u1 Z1659 1),Z2343⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3611,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1057,Z1835,Z2463⟩,⟨⟨Z526,Z3916,Z526,Z526⟩,Z1272,(R u71 Z1988 71),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z695 7),Z3996,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z161,Z3385,Z161,Z161⟩,⟨Z919,Z4118,Z919,Z919⟩,Z1716,Z2366⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3666,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u70 Z1100 70),(R Z1875 u5 5),Z2486⟩,⟨⟨Z564,Z3936,Z564,Z564⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R Z2036 u56 56),Z2758⟩,⟨⟨(R u71 Z732 71),Z4018,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1518 96),Z2255,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4144,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1744,Z2389⟩,⟨⟨Z453,Z3750,Z453,Z453⟩,(R u71 Z1142 71),(R u6 Z1909 6),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R u57 Z2078 57),Z2786⟩,⟨⟨Z792,Z4039,Z792,Z792⟩,(R Z1555 u32 32),Z2271,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z3304 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z4067,Z860,Z860⟩,(R u96 Z1637 96),Z2330⟩,⟨⟨(R u71 Z310 71),Z3550,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1035,Z1803,(R Z2433 u127 127)⟩,⟨⟨Z496,Z3902,Z496,Z496⟩,(R u57 Z1220 57),(R u70 Z1951 70),(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3982,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1431,(R Z2165 u105 105),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z4102,Z894,Z894⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨(R u1 Z373 1),Z3635,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1069 6),Z1844,Z2470⟩,⟨⟨Z535,Z3920,Z535,Z535⟩,Z1280,(R u71 Z1997 71),Z2704⟩,⟨⟨(R u7 Z703 7),Z4000,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2205,(R u120 Z2906 120)⟩⟩,⟨⟨⟨Z187,Z3412,Z187,Z187⟩,⟨Z935,Z4124,Z935,Z935⟩,Z1721,Z2371⟩,⟨⟨Z428,Z3690,Z428,Z428⟩,Z1110,Z1880,(R u57 Z2496 57)⟩,⟨⟨(R Z576 u92 92),Z3942,(R Z576 u92 92),(R Z576 u92 92)⟩,Z1327,(R u120 Z2043 120),Z2762⟩,⟨⟨Z752,Z4023,Z752,Z752⟩,(R u96 Z1523 96),Z2259,(R (R Z3103 u92 92) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3473,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z4151,Z984,Z984⟩,(R u51 Z1749 51),Z2395⟩,⟨⟨Z460,Z3810,Z460,Z460⟩,(R u71 Z1150 71),(R u6 Z1918 6),Z2579⟩,⟨⟨Z619,Z3960,Z619,Z619⟩,(R (R Z1374 u89 89) u123 123),Z2086,(R u120 Z2793 120)⟩,⟨⟨(R u1 Z802 1),Z4045,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1565 96),Z2275,(R u125 Z3187 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 (R u96 Z3308 96) 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z870,Z4072,Z870,Z870⟩,(R u1 Z1644 1),Z2334⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3582,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1043,(R (R Z1821 u44 44) u164 164),Z2439⟩,⟨⟨Z506,Z3906,Z506,Z506⟩,(R u57 Z1229 57),(R u7 Z1967 7),(R u120 Z2686 120)⟩,⟨⟨(R u70 Z674 70),Z3986,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1442,(R Z2169 u122 122),(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3372,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z4106,Z900,Z900⟩,Z1696,Z2357⟩,⟨⟨(R u1 Z382 1),Z3642,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u6 Z1076 6),Z1849,Z2474⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3924,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z2003 71),Z2712⟩,⟨⟨(R u71 Z717 71),Z4006,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1502 u32 32),(R (R Z2220 u105 105) u123 123),(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3422,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z950 u115 115),Z4130,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1727,Z2379⟩,⟨⟨Z437,Z3697,Z437,Z437⟩,(R u7 Z1120 7),Z1886,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z580,Z3946,Z580,Z580⟩,Z1336,(R u120 Z2051 120),(R Z2776 u56 56)⟩,⟨⟨(R u96 Z771 96),Z4029,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1534,Z2263,(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3495,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1001 u92 92),(R u51 Z1760 51),(R u63 Z2401 63)⟩,⟨⟨Z469,Z3817,Z469,Z469⟩,(R u71 Z1156 71),(R u6 Z1924 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3964,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1383,Z2126,Z2804⟩,⟨⟨(R u1 Z811 1),Z4051,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1615 96),Z2283,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z4056,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u96 Z1623 96),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u7 Z295 7),Z3517,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1019,Z1777,Z2413⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,(R u96 Z1194 96),(R u70 Z1940 70),(R u51 Z2606 51)⟩,⟨⟨(R u6 Z647 6),Z3973,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,(R (R Z2142 u58 58) u170 170),(R u63 Z2820 63)⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨Z878,Z4080,Z878,Z878⟩,(R u1 Z1655 1),Z2340⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3602,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1054 u69 69),Z1830,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z519,Z3911,Z519,Z519⟩,Z1237,(R u7 Z1977 7),(R u120 Z2691 120)⟩,⟨⟨Z686,Z3993,Z686,Z686⟩,(R (R Z1454 u61 61) u157 157),Z2188,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3380,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z911 51),Z4114,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1707,Z2362⟩,⟨⟨(R u65 Z396 65),Z3661,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1095 70),Z1866,Z2483⟩,⟨⟨Z557,Z3933,Z557,Z557⟩,(R (R Z1316 u89 89) u92 92),Z2022,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u71 Z727 71),Z4015,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1511 96),Z2252,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3443,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z972 u148 148),Z4138,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1741,(R u63 Z2385 63)⟩,⟨⟨Z448,Z3743,Z448,Z448⟩,(R u7 Z1129 7),(R Z1901 u69 69),Z2548⟩,⟨⟨(R Z602 u5 5),Z3951,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1347 u59 59) u155 155),(R u57 Z2072 57),(R u120 Z2783 120)⟩,⟨⟨(R u96 Z781 96),Z4036,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u63 Z1550 63),Z2268,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z3301 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z4063,Z854,Z854⟩,(R u96 (R Z1634 u92 92) 96),(R u125 Z2318 125)⟩,⟨⟨(R u71 Z303 71),Z3545,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1028 u5 5),(R Z1798 u115 115),(R Z2429 u127 127)⟩,⟨⟨Z490,Z3899,Z490,Z490⟩,(R u120 Z1202 120),(R u70 Z1947 70),(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z653 6),Z3979,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2158,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z4085,Z886,Z886⟩,(R Z1661 u161 161),Z2345⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3613,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1063 6),Z1837,Z2464⟩,⟨⟨Z527,Z3917,Z527,Z527⟩,Z1274,(R u71 Z1991 71),Z2700⟩,⟨⟨(R u7 Z697 7),Z3997,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2902 120)⟩⟩,⟨⟨⟨Z162,Z3386,Z162,Z162⟩,⟨Z925,Z4120,Z925,Z925⟩,Z1717,Z2367⟩,⟨⟨Z421,Z3668,Z421,Z421⟩,(R u70 Z1102 70),(R Z1876 u5 5),Z2487⟩,⟨⟨Z566,Z3939,Z566,Z566⟩,(R (R Z1320 u89 89) u122 122),Z2038,Z2759⟩,⟨⟨Z735,Z4020,Z735,Z735⟩,(R u96 Z1519 96),Z2256,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4145,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1745,(R u63 Z2390 63)⟩,⟨⟨Z454,Z3754,Z454,Z454⟩,(R u71 Z1144 71),(R u6 Z1912 6),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z610,Z3957,Z610,Z610⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R u57 Z2080 57),(R u120 Z2790 120)⟩,⟨⟨(R u1 Z795 1),Z4040,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1561 96),Z2272,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 (R u96 Z3305 96) 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z4068,Z863,Z863⟩,(R u96 (R Z1638 u92 92) 96),Z2331⟩,⟨⟨(R u71 Z311 71),Z3555,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1037,Z1806,(R Z2434 u127 127)⟩,⟨⟨Z500,Z3903,Z500,Z500⟩,(R u57 Z1223 57),Z1952,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3983,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1433,(R (R Z2166 u105 105) u122 122),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3351,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z4103,Z896,Z896⟩,(R (R Z1687 u105 105) u113 113),Z2352⟩,⟨⟨(R u1 Z376 1),Z3637,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u6 Z1071 6),Z1846,Z2471⟩,⟨⟨Z538,Z3921,Z538,Z538⟩,Z1281,(R u71 Z1999 71),Z2706⟩,⟨⟨(R u7 Z704 7),Z4001,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2214,(R u120 Z2907 120)⟩⟩,⟨⟨⟨Z188,Z3413,Z188,Z188⟩,⟨(R Z947 u115 115),Z4125,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1722,Z2372⟩,⟨⟨Z431,Z3691,Z431,Z431⟩,(R u7 Z1113 7),Z1881,(R u57 Z2497 57)⟩,⟨⟨(R Z577 u92 92),Z3943,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1328,(R u120 Z2045 120),Z2770⟩,⟨⟨(R Z760 u32 32),Z4024,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1525,Z2260,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3488,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z998 u92 92),Z4159,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1751,(R u63 Z2396 63)⟩,⟨⟨Z463,Z3811,Z463,Z463⟩,(R u71 Z1152 71),(R u6 Z1920 6),Z2580⟩,⟨⟨(R Z627 u69 69),Z3961,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,Z2117,(R u120 Z2794 120)⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1566 96),Z2276,(R u125 Z3192 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u96 Z3309 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z4074,Z872,Z872⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨Z315,Z3583,Z315,Z315⟩,Z1045,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2444⟩,⟨⟨Z507,Z3907,Z507,Z507⟩,(R u57 Z1231 57),(R u7 Z1968 7),Z2687⟩,⟨⟨(R u70 Z676 70),Z3987,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1450 u61 61) u157 157),Z2170,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z902 51),Z4108,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1698,Z2358⟩,⟨⟨(R u1 Z383 1),Z3644,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1077 6),Z1850,Z2476⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3925,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2004 71),Z2713⟩,⟨⟨(R u71 Z720 71),Z4009,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1505 u32 32),(R Z2221 u123 123),(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3424,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4132,Z951,Z951⟩,Z1730,Z2380⟩,⟨⟨Z440,Z3701,Z440,Z440⟩,(R u7 Z1122 7),Z1889,(R u57 Z2505 57)⟩,⟨⟨Z590,Z3947,Z590,Z590⟩,Z1339,(R u120 Z2054 120),(R Z2777 u56 56)⟩,⟨⟨Z772,Z4030,Z772,Z772⟩,Z1545,Z2264,(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3498,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1002 u92 92),(R u51 Z1763 51),Z2404⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,Z1158,(R u6 Z1925 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3965,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,Z2135,Z2806⟩,⟨⟨(R Z814 u145 145),Z4052,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1616 96),Z2289,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z4058,Z845,Z845⟩,(R u96 Z1627 96),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1022,Z1783,Z2415⟩,⟨⟨Z480,Z3896,Z480,Z480⟩,(R u120 Z1196 120),(R u70 Z1941 70),(R u51 Z2607 51)⟩,⟨⟨(R u6 Z648 6),Z3974,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1395,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 Z2821 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z4081,Z880,Z880⟩,(R u1 Z1656 1),Z2341⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3606,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1055 u69 69),Z1833,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z521,Z3912,Z521,Z521⟩,Z1269,(R u7 Z1978 7),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z691 7),Z3994,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u125 Z1458 125),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3382,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z913 51),Z4115,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1710,Z2363⟩,⟨⟨(R u65 Z399 65),Z3663,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1097 70),Z1869,Z2484⟩,⟨⟨Z558,Z3934,Z558,Z558⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),(R Z2034 u56 56),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z729 71),Z4016,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2253,Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3445,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4140,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1742,Z2387⟩,⟨⟨Z450,Z3746,Z450,Z450⟩,(R u7 Z1130 7),(R Z1904 u69 69),Z2551⟩,⟨⟨(R Z604 u5 5),Z3952,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2074 57),Z2784⟩,⟨⟨(R u96 Z784 96),Z4037,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u63 Z1552 63),Z2269,Z3178⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3302,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z4065,Z856,Z856⟩,(R u96 (R Z1635 u92 92) 96),(R Z2324 u105 105)⟩,⟨⟨(R u71 Z308 71),Z3546,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1031,Z1799,(R Z2431 u127 127)⟩,⟨⟨Z493,Z3900,Z493,Z493⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1949 70),(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z661 70),Z3980,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1429,Z2161,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3325,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4087,Z889,Z889⟩,(R u65 Z1670 65),Z2346⟩,⟨⟨Z368,Z3632,Z368,Z368⟩,(R u6 Z1065 6),Z1839,Z2465⟩,⟨⟨Z528,Z3918,Z528,Z528⟩,Z1275,(R u71 Z1993 71),Z2701⟩,⟨⟨(R u7 Z700 7),Z3998,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,(R (R Z2196 u59 59) u171 171),(R u120 Z2903 120)⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,⟨Z926,Z4121,Z926,Z926⟩,Z1718,Z2368⟩,⟨⟨Z424,Z3670,Z424,Z424⟩,(R u70 Z1103 70),(R Z1878 u5 5),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R Z574 u92 92),Z3940,(R Z574 u92 92),(R Z574 u92 92)⟩,(R (R Z1321 u92 92) u122 122),(R u120 Z2040 120),Z2760⟩,⟨⟨Z739,Z4021,Z739,Z739⟩,(R u96 Z1520 96),Z2257,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3471,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z4148,Z978,Z978⟩,Z1746,(R u63 Z2392 63)⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,(R u71 Z1146 71),(R u6 Z1914 6),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z612,Z3958,Z612,Z612⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R u57 Z2081 57),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z798 1),Z4041,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1562 96),Z2273,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z3306 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z4069,Z866,Z866⟩,(R u96 (R Z1639 u92 92) 96),Z2332⟩,⟨⟨(R u71 Z312 71),Z3560,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1039,Z1812,Z2435⟩,⟨⟨Z503,Z3904,Z503,Z503⟩,(R u57 Z1225 57),Z1958,(R u120 Z2684 120)⟩,⟨⟨(R u70 Z670 70),Z3984,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1439,(R (R Z2167 u105 105) u122 122),(R u120 Z2888 120)⟩⟩,⟨⟨⟨Z88,Z3352,Z88,Z88⟩,⟨Z897,Z4104,Z897,Z897⟩,Z1693,Z2354⟩,⟨⟨(R u1 Z377 1),Z3639,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1073 6),Z1847,Z2472⟩,⟨⟨(R Z548 u140 140),Z3922,(R Z548 u140 140),(R Z548 u140 140)⟩,Z1286,(R u71 Z2000 71),Z2707⟩,⟨⟨(R u7 Z706 7),Z4002,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,(R (R Z2217 u105 105) u123 123),(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z189,Z3415,Z189,Z189⟩,⟨(R Z948 u115 115),Z4127,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1724,Z2374⟩,⟨⟨Z433,Z3694,Z433,Z433⟩,(R u7 Z1116 7),Z1883,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z578 u92 92),Z3944,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1333,Z2048,Z2771⟩,⟨⟨(R Z763 u32 32),Z4025,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1526,Z2261,(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3489,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z999 u92 92),Z4160,(R Z999 u92 92),(R Z999 u92 92)⟩,(R u51 Z1752 51),(R u63 Z2398 63)⟩,⟨⟨Z466,Z3813,Z466,Z466⟩,(R u71 Z1153 71),(R u6 Z1921 6),Z2583⟩,⟨⟨(R Z628 u69 69),Z3962,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,Z2122,Z2796⟩,⟨⟨(R u1 Z806 1),Z4048,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1571,Z2278,(R u125 Z3193 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 (R u96 Z3310 96) 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z4075,Z873,Z873⟩,(R u1 Z1649 1),Z2336⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3585,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1048,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2450⟩,⟨⟨Z510,Z3908,Z510,Z510⟩,(R u57 Z1232 57),(R u7 Z1973 7),Z2688⟩,⟨⟨(R u70 Z677 70),Z3988,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1451 u61 61) u157 157),Z2181,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z4110,Z903,Z903⟩,Z1701,Z2359⟩,⟨⟨(R u1 Z385 1),Z3645,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1089 70),Z1851,Z2477⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3926,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),Z2005,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u71 Z721 71),Z4010,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1508 96),(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3425,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z953,Z4133,Z953,Z953⟩,Z1731,Z2381⟩,⟨⟨Z442,Z3703,Z442,Z442⟩,(R u7 Z1124 7),Z1890,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3948,Z596,Z596⟩,(R (R Z1344 u59 59) u155 155),Z2059,(R u120 Z2780 120)⟩,⟨⟨(R u96 Z775 96),Z4032,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1546,Z2265,(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3500,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1003 u92 92),Z1768,Z2409⟩,⟨⟨Z472,Z3854,Z472,Z472⟩,Z1163,(R Z1926 u166 166),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3966,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 (R u51 Z2817 51) 63)⟩,⟨⟨(R u65 Z821 65),Z4053,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1617 96),Z2294,(R Z3210 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446446 ok2446446)
