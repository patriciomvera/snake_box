import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2466075 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 25636356158) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 12080021511) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 52232641372183)) (node (node (lf 385041) (lf 3178785) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 138548666662936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197695665) (lf 2105567)) (node (node (lf 7822230220957885309060) (lf 3424585) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416622121) (lf 125358956118106) (lf 35737416622121) (lf 35737416622121)) (lf 113812943986883) (lf 1117020815994978472)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 170428463464470) (lf 6375989323) (lf 1657386792662171696))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 1916935) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 1558297154224275482)) (node (node (lf 1187857) (lf 3162411) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 5570650179) (lf 15772459235)) (node (node (lf 963857191810515078) (lf 3490133) (lf 963857191810515078) (lf 963857191810515078)) (lf 106114751766697) (lf 1477224663142154248) (lf 62129722662989)) (node (node (lf 2080595991) (lf 3383707) (lf 2080595991) (lf 2080595991)) (lf 1116998273120764056) (lf 1712209) (lf 132506789224625))) (node (node (node (lf 1368199) (lf 3227913) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 12885426193) (lf 2751782947) (lf 2751782947)) (lf 4228341791) (lf 1794205)) (node (node (lf 3422773267) (lf 3408183) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 136351925076026) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 125909316706469)) (node (node (lf 101715631349897) (lf 3342687) (lf 101715631349897) (lf 101715631349897)) (lf 417811) (lf 129206509478091) (lf 139104127639757)) (node (node (lf 1318945) (lf 11274616837) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 6107603027) (lf 1728691))) (node (node (node (lf 630789) (lf 3227925) (lf 630789) (lf 630789)) (node (lf 1333088032240467976) (lf 16643981329) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 11806208975238779502624) (lf 6376087639)) (node (node (lf 46732801155093) (lf 3440961) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 131954818023496) (lf 7449468971) (lf 7449468971)) (lf 125908377215173) (lf 196819158614054)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 11363464594523139899412) (lf 14027432139) (lf 925807)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 14698569875) (lf 140754200477880)))) (node (node (node (node (lf 548899) (lf 141304224751857) (lf 548899) (lf 548899)) (node (lf 24741763391523) (lf 12885426183) (lf 24741763391523) (lf 24741763391523)) (lf 103916399665309) (lf 1540282755446259734)) (node (node (lf 647215) (lf 3359011) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 109962437656616) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933595545760) (lf 17248805025)) (node (node (lf 2080579607) (lf 3162443) (lf 2080579607) (lf 2080579607)) (node (lf 62125695672361) (lf 138553095848026) (lf 62125695672361) (lf 62125695672361)) (lf 927851487757353094) (lf 131407546245291)) (node (node (lf 1286299) (lf 3506553) (lf 1286299) (lf 1286299)) (lf 106115288703145) (lf 7449862223) (lf 132507192107217))) (node (node (node (lf 565253) (lf 3260675) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 16643981319) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808193998979228) (lf 14967070931)) (node (node (lf 663569) (lf 3309867) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 15704948788) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 15772442787)) (node (node (lf 18143619751945) (lf 3424599) (lf 18143619751945) (lf 18143619751945)) (lf 7084346957107568115856) (lf 128107132035269) (lf 68726792429645)) (node (node (lf 6375596055) (lf 3506559) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 12396716465226540220432) (lf 9445818464107209818288))) (node (node (node (lf 79790579942186610048679940) (lf 3260685) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3154436131) (lf 14227767313) (lf 3154436131) (lf 3154436131)) (lf 106115691405471) (lf 16980336845)) (node (node (lf 12013707411) (lf 3522871) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 117660629778496) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 130307497435301)) (node (node (lf 828746454143238280) (lf 3424613) (lf 828746454143238280) (lf 828746454143238280)) (lf 12148170915) (lf 129206509461699) (lf 132507057823917)) (node (node (lf 10625612834976808796176) (lf 12482723845) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105015911211163) (lf 5839151171) (lf 2039929))) (node (node (node (lf 9887797121271134814212) (lf 3227927) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 92369177608216) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744829) (lf 6376054863)) (node (node (lf 86321931657363) (lf 3391811) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 119860995244116) (lf 11879702699) (lf 11879702699)) (lf 8412670170696942895236) (lf 132506789388489)) (node (node (lf 120407194820755) (lf 3408241) (lf 120407194820755) (lf 120407194820755)) (lf 101716973625493) (lf 14027432133) (lf 7584210991)) (node (node (lf 2886000675) (lf 16107044869) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 186922681647172) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 14227767303) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138605) (lf 999917328870719638)) (node (node (lf 1695889) (lf 3227941) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 125355600674856) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 17248690337)) (node (node (lf 5838725143) (lf 3178833) (lf 5838725143) (lf 5838725143)) (node (lf 91882494582086001678942224) (lf 138553766936676) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1646665) (lf 129207851638955)) (node (node (lf 12684861589) (lf 3375485) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 16040730831) (lf 132507192074417))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 10200743953) (lf 125906229502117) (lf 125906229502117)) (lf 4362592303) (lf 14698569883)) (node (node (lf 1712273) (lf 3309873) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 105565599039546) (lf 3288703013) (lf 3288703013)) (lf 15235342531) (lf 59930162520101)) (node (node (lf 1261025489527668744) (lf 3359067) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 8855301943827363070096) (lf 936859236700815496) (lf 13429788191944442740780)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 11584834534455804051498) (lf 16174948559) (lf 811059))) (node (node (node (lf 6198790635083801870468) (lf 3211535) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 92370185240710) (lf 14630469649) (lf 92370185240710) (lf 92370185240710)) (lf 105015844126878) (lf 1745053)) (node (node (lf 12013756563) (lf 3522875) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 131954281152576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 112713432342723) (lf 1062975421309026468)) (node (node (lf 50029859676187) (lf 3359079) (lf 50029859676187) (lf 50029859676187)) (lf 837768498751226002) (lf 1053955576194228418) (lf 139104127590573)) (node (node (lf 10805829785) (lf 13422362629) (lf 10805829785) (lf 10805829785)) (lf 855787295844155546) (lf 14430150867) (lf 3080313))) (node (node (node (lf 1286277) (lf 3424537) (lf 1286277) (lf 1286277)) (node (lf 128104447385737) (lf 109961363914776) (lf 128104447385737) (lf 128104447385737)) (lf 106115691323553) (lf 14967070927)) (node (node (lf 117110136283283) (lf 3227973) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 3359091) (lf 981871590655615122) (lf 981871590655615122)) (lf 828761849185206420) (lf 15906480325) (lf 132507192090799)) (node (node (lf 87650737709102135901454371) (lf 16912449541) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311917) (lf 186922681532436) (lf 208915598770236)))) (node (node (node (node (lf 1335443) (lf 17249018049) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 14630469639) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472861) (lf 9076798001593970114710)) (node (node (lf 1433759) (lf 3424553) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 6778806339)) (node (node (lf 118208171532435) (lf 3375445) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849709) (lf 136355548954736) (lf 132503030849709) (lf 132503030849709)) (lf 1477224663142154308) (lf 1062978719843958954)) (node (node (lf 2214846491) (lf 3473789) (lf 2214846491) (lf 2214846491)) (lf 136902151184537) (lf 14966972615) (lf 132507057856689))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 12080021521) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592287) (lf 999919527894007962)) (node (node (lf 3422724115) (lf 3473717) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 119859250413626) (lf 7315234853) (lf 7315234853)) (lf 1613893) (lf 1603340847750594596)) (node (node (lf 101715631349911) (lf 3162463) (lf 101715631349911) (lf 101715631349911)) (lf 3557187619) (lf 1663051) (lf 132507057873069)) (node (node (lf 12819095703) (lf 1089553) (lf 12819095703) (lf 12819095703)) (lf 11584834533905444192282) (lf 16174948553) (lf 2023635))) (node (node (node (lf 368657) (lf 3326223) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 1916945) (lf 26940786663461) (lf 26940786663461)) (lf 35738356162593) (lf 16980287645)) (node (node (lf 46730922074131) (lf 3309885) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 117661166649416) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 6644359207)) (node (node (lf 10404224882845128286226) (lf 3506535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538661720085) (lf 7315497035) (lf 9298240007368015970476)) (node (node (lf 12953329821) (lf 14362001413) (lf 12953329821) (lf 12953329821)) (lf 35738222026805) (lf 14698602707) (lf 136905775456441))) (node (node (node (lf 1679517) (lf 3162395) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 125354526933016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 122610245099727)) (node (node (lf 117110136348821) (lf 3227975) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 15705227350) (lf 16040452263) (lf 16040452263)) (lf 5839069255) (lf 136904835670185)) (node (node (lf 1946378261) (lf 3506547) (lf 1946378261) (lf 1946378261)) (lf 4228276247) (lf 5436465223) (lf 131407344681134)) (node (node (lf 15235063971) (lf 1187975) (lf 15235063971) (lf 15235063971)) (lf 95507501207548606221221916) (lf 1761367) (lf 140754468831420))))) (node (node (node (node (node (lf 286725) (lf 210014103650366) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 12080701492) (lf 15235113123) (lf 15235113123)) (lf 106115557187741) (lf 1540282755446358086)) (node (node (lf 647185) (lf 3211553) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 98967321215016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197630113) (lf 1826977)) (node (node (lf 1237015) (lf 3457353) (lf 1237015) (lf 1237015)) (node (lf 62125695688745) (lf 15705260122) (lf 62125695688745) (lf 62125695688745)) (lf 118210990497987) (lf 1117024664621220008)) (node (node (lf 10805813403) (lf 3424633) (lf 10805813403) (lf 10805813403)) (lf 170427658059798) (lf 7449731147) (lf 1657386792661942320))) (node (node (node (lf 73733) (lf 3195139) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 1917063) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 1558297154224209946)) (node (node (lf 139273) (lf 3195179) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6644392003) (lf 15369789635)) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (lf 132503030833321) (lf 1477224663142137864) (lf 62129722662957)) (node (node (lf 4228112411) (lf 3408255) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 62127843434569) (lf 9445818464107210014928))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 3154452519) (lf 12886089792) (lf 3154452519) (lf 3154452519)) (lf 516143) (lf 14698586317)) (node (node (lf 82814444134824463330082835) (lf 3424567) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 138550948364346) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 129206375243971) (lf 139104127639725)) (node (node (lf 35736342749209) (lf 11275378728) (lf 35736342749209) (lf 35736342749209)) (lf 103916399648923) (lf 5704933443) (lf 135255098540210))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 1333091880732508168) (lf 16644186232) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1441187619047604256) (lf 52232909938719)) (node (node (lf 46732801187861) (lf 3473729) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (lf 125908377247941) (lf 196819963920422)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 1387141674136010772) (lf 13758980293) (lf 7584211023)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 8043744303020015894674) (lf 136905708339384)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249050873) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 12886007872) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021045) (lf 12617996332616565440534)) (node (node (lf 9961593105864873607174) (lf 3391779) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1342104577880981547) (lf 116559507521576) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9445602264933595480224) (lf 2105553)) (node (node (lf 47830836387863) (lf 3195211) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446957) (lf 15705342052) (lf 62126769446957) (lf 62126769446957)) (lf 963880284776317062) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3539321) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 14027448523) (lf 132507192107185))) (node (node (node (lf 1122437) (lf 3285391) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 16644104312) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 14967070923)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 131953475846196) (lf 3020251173) (lf 3020251173)) (lf 14161584323) (lf 1053967672365564066)) (node (node (lf 1261025489527685140) (lf 3473751) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 8855234388183685070992) (lf 128106595131529) (lf 68726792429613)) (node (node (lf 6375858207) (lf 3539327) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 114912858317001) (lf 9445818464106941382832))) (node (node (node (lf 79791760533807327459983364) (lf 3293453) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 319523) (lf 14228267092) (lf 319523) (lf 319523)) (lf 105565935583406) (lf 16980336797)) (node (node (lf 14161191059) (lf 3359035) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 119859653066816) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 828750302635278472) (lf 3457381) (lf 828750302635278472) (lf 828750302635278472)) (lf 12148170899) (lf 129207314800843) (lf 139104396091597)) (node (node (lf 106113677910173) (lf 12483338298) (lf 106113677910173) (lf 106113677910173)) (lf 102816351084699) (lf 5839151123) (lf 3080313))) (node (node (node (lf 1286289) (lf 3277079) (lf 1286289) (lf 1286289)) (node (lf 97318121808009) (lf 98966247473176) (lf 97318121808009) (lf 97318121808009)) (lf 106115691389105) (lf 6376054815)) (node (node (lf 99516071190675) (lf 3457347) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 3441009) (lf 120409073901723) (lf 120409073901723)) (lf 103915996881045) (lf 1712333) (lf 909391)) (node (node (lf 3422871587) (lf 16107217008) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 186922681647124) (lf 25502392428)))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 14228185172) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138589) (lf 1108007568553951382)) (node (node (lf 1302663) (lf 3309861) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 15704850472) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 140752388227232)) (node (node (lf 84023517438318590189256710) (lf 3211601) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645491191824) (lf 16108044400) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453701) (lf 1071986469458690250)) (node (node (lf 1286293) (lf 3391869) (lf 1286293) (lf 1286293)) (lf 136901614280857) (lf 13893198023) (lf 132507191877809))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 10201735192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592287) (lf 14698504347)) (node (node (lf 1204243) (lf 3375413) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 109963645616186) (lf 4094042157) (lf 4094042157)) (lf 14161633475) (lf 55531981545509)) (node (node (lf 88520954929301) (lf 3391835) (lf 88520954929301) (lf 88520954929301)) (lf 1466419) (lf 1044945627757707400) (lf 132507057873125)) (node (node (lf 10671579287) (lf 1106053) (lf 10671579287) (lf 10671579287)) (lf 11584834534455804051482) (lf 14027432137) (lf 679987))) (node (node (node (lf 7379382255801213173892) (lf 3244303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 95668787273862) (lf 14630920282) (lf 95668787273862) (lf 95668787273862)) (lf 1581121) (lf 2072781)) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (lf 117111478853827) (lf 1062977070777794724)) (node (node (lf 50031738724379) (lf 3408231) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 1053962173398221003) (lf 9298240007368016167116)) (node (node (lf 12953329823) (lf 13422862408) (lf 12953329823) (lf 12953329823)) (lf 846779546229620890) (lf 14698586323) (lf 3080313))) (node (node (node (lf 1417349) (lf 3473689) (lf 1417349) (lf 1417349)) (node (lf 101716705222793) (lf 116558433779736) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744817) (lf 14967070879)) (node (node (lf 99516339658901) (lf 3293509) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 138552693194836) (lf 12819226795) (lf 12819226795)) (lf 4899528771) (lf 136905372803273)) (node (node (lf 981886983818403986) (lf 3391859) (lf 981886983818403986) (lf 981886983818403986)) (lf 846776247694688404) (lf 1941709) (lf 131957436268750)) (node (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 117112149942421) (lf 17249050861)))) (node (node (node (node (lf 1597587) (lf 17248952513) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 14630838362) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 1794139)) (node (node (lf 1695903) (lf 3457321) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 102266661453876) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 6778806307)) (node (node (lf 711652314142883974) (lf 3391829) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 138554572243056) (lf 106114751783081) (lf 106114751783081)) (lf 12101424440460528091144) (lf 1071985919098699946)) (node (node (lf 2214846487) (lf 3506557) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 16040714439) (lf 132507057660081))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 12080783412) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341807) (lf 1794261)) (node (node (lf 5570207763) (lf 3506485) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 125356808634426) (lf 7315365933) (lf 7315365933)) (lf 46734143692867) (lf 1603336999258325028)) (node (node (lf 88520954912905) (lf 3211615) (lf 88520954912905) (lf 88520954912905)) (lf 3557187603) (lf 1486230763086635074) (lf 139104127639781)) (node (node (lf 14966579351) (lf 1187973) (lf 14966579351) (lf 14966579351)) (lf 105016045559987) (lf 8855378520966094717072) (lf 2023603))) (node (node (node (lf 630801) (lf 3358995) (lf 630801) (lf 630801)) (node (lf 10920688686960707141640) (lf 1917073) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 35738221944865) (lf 1135026967093543068)) (node (node (lf 46732801122323) (lf 3350935) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 119860189937736) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 7449665575)) (node (node (lf 10404368998033204142098) (lf 3539303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1387141674136125476) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 12953329817) (lf 14362386518) (lf 12953329817) (lf 12953329817)) (lf 35738222026797) (lf 14430134467) (lf 141303956185273))) (node (node (node (lf 1679533) (lf 3195163) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 15704719384) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 122610245099679)) (node (node (lf 6641530511650192507012) (lf 3342663) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 5839052867) (lf 1117024664621449416)) (node (node (lf 4093878299) (lf 3539315) (lf 4093878299) (lf 4093878299)) (lf 3422871575) (lf 6376005711) (lf 1974385)) (node (node (lf 11476983971) (lf 10201653272) (lf 11476983971) (lf 11476983971)) (lf 95509714830349899919622172) (lf 52232641470535) (lf 7449862207))))) (node (node (node (node (node (lf 286739) (lf 210014103650366) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 12482723847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472891) (lf 1540282755446358038)) (node (node (lf 385055) (lf 3244321) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 17248805073)) (node (node (lf 1677910035) (lf 3490121) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (lf 118211393167559) (lf 131407546245347)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 170428463366166) (lf 6375989319) (lf 1657386792527724592))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 1558295504352788506)) (node (node (lf 270353) (lf 3244331) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 119858847760436) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97322144410151951708749891) (lf 15369789603)) (node (node (lf 18143619768341) (lf 3359063) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 128106595147973) (lf 68727060930637)) (node (node (lf 6375596059) (lf 3441023) (lf 6375596059) (lf 6375596059)) (lf 1116998273120665752) (lf 62127843418185) (lf 9445818464107210014896))) (node (node (node (lf 1122313) (lf 3195149) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 13422362641) (lf 3154452519) (lf 3154452519)) (lf 516127) (lf 16980336853)) (node (node (lf 10134659219) (lf 3473719) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 109964048269376) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 130307766132901)) (node (node (lf 720660063086346376) (lf 3375461) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959840787) (lf 129207314784459) (lf 139104396091621)) (node (node (lf 35736342732825) (lf 12080021509) (lf 35736342732825) (lf 35736342732825)) (lf 105015911276715) (lf 5704933395) (lf 16712130775))) (node (node (node (lf 630813) (lf 3162391) (lf 630813) (lf 630813)) (node (lf 1333091880732491784) (lf 16912449553) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1441187618913386528) (lf 6376087631)) (node (node (lf 83417800140907063963435012) (lf 3522881) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 138551887888456) (lf 7449468967) (lf 7449468967)) (lf 7822338331541218279556) (lf 1612349146315407398)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (lf 99517816152213) (lf 1679563) (lf 7584210991)) (node (node (lf 3422855203) (lf 1916933) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 1744981) (lf 1153058410315186360)))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 13422362631) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021037) (lf 122609976533143)) (node (node (lf 1302673) (lf 3178789) (lf 1302673) (lf 1302673)) (node (lf 96218878664867) (lf 117659019165736) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 1712289)) (node (node (lf 5838675991) (lf 3244363) (lf 5838675991) (lf 5838675991)) (node (lf 62126769446953) (lf 131956697071716) (lf 62126769446953) (lf 62126769446953)) (lf 963883583378350214) (lf 131407411962059)) (node (node (lf 12684894365) (lf 3187075) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 14027448519) (lf 141303419363561))) (node (node (node (lf 1220741) (lf 3326211) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 4362592315) (lf 14967070875)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 136351522422836) (lf 4094009387) (lf 4094009387)) (lf 15235326147) (lf 1876069)) (node (node (lf 1261021641035644936) (lf 3490135) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8855301943827497320592) (lf 128107132035209) (lf 13429734148748914294828)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 33539064422427) (lf 14027448521) (lf 9445818463007429755056))) (node (node (node (lf 79791760605864921497911300) (lf 3326221) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 385063) (lf 14362001425) (lf 385063) (lf 385063)) (lf 105565935583390) (lf 1745101)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 125357211287616) (lf 15906218149) (lf 15906218149)) (lf 97926090784102505085681668) (lf 1062977070778040484)) (node (node (lf 828750302635262088) (lf 3506533) (lf 828750302635262088) (lf 828750302635262088)) (lf 12550824099) (lf 129207314768067) (lf 139104396091565)) (node (node (lf 10805829789) (lf 12885426181) (lf 10805829789) (lf 10805829789)) (lf 855787295844221098) (lf 6107586627) (lf 3080313))) (node (node (node (lf 1417361) (lf 3375385) (lf 1417361) (lf 1417361)) (node (lf 128104984289445) (lf 102264782405656) (lf 128104984289445) (lf 128104984289445)) (lf 106115691389089) (lf 12913148743045081579550)) (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 15705210964) (lf 12819243183) (lf 12819243183)) (lf 8412670172896167501956) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 3457393) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571364) (lf 15906513101) (lf 909359)) (node (node (lf 6644097059) (lf 16643981317) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 1531270608053633044) (lf 208915598770236)))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 14362001415) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472885) (lf 1108003719927611542)) (node (node (lf 1433735) (lf 3375401) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 1859683)) (node (node (lf 118207768879251) (lf 3244369) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494649641645356941328) (lf 16644915320) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 40136939708425) (lf 1071986469458690218)) (node (node (lf 1548445) (lf 3416479) (lf 1548445) (lf 1548445)) (lf 106115288604825) (lf 14966972619) (lf 141303419347177))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 11274616849) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 532543) (lf 122610245001371)) (node (node (lf 1543675923) (lf 3391797) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 116560715481146) (lf 7315267629) (lf 7315267629)) (lf 15235375299) (lf 59930162274341)) (node (node (lf 84122774184073) (lf 3440987) (lf 84122774184073) (lf 84122774184073)) (lf 434227) (lf 1044949476249747592) (lf 139104396091627)) (node (node (lf 12819095707) (lf 139269) (lf 12819095707) (lf 12819095707)) (lf 11584834534455803985946) (lf 132505178579145) (lf 203416228479026))) (node (node (node (lf 7379454313395251101828) (lf 3260687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 95668720124038) (lf 15301640209) (lf 95668720124038) (lf 95668720124038)) (lf 35738356260913) (lf 2072733)) (node (node (lf 1220629) (lf 3195197) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 138551351017536) (lf 3288719403) (lf 3288719403)) (lf 125907571876035) (lf 7449894983)) (node (node (lf 50031738740763) (lf 3424615) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834773) (lf 1679437) (lf 9298240007368016167084)) (node (node (lf 106113677893785) (lf 14227767301) (lf 106113677893785) (lf 106113677893785)) (lf 855786745484361882) (lf 14295916739) (lf 141303956300009))) (node (node (node (lf 1679493) (lf 3490073) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 117657945423896) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171377) (lf 14967038159)) (node (node (lf 117108525703317) (lf 3342661) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 119861129461846) (lf 16040452267) (lf 16040452267)) (lf 47834058006599) (lf 136905372803241)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 846777897163456660) (lf 1695823) (lf 131957436268718)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 14295802005) (lf 17249050813)))) (node (node (node (node (lf 1597603) (lf 1157563659344281792) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 15301640199) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971869) (lf 52232909905947)) (node (node (lf 1695919) (lf 3506473) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 105565196386356) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 811075)) (node (node (lf 963853893275631750) (lf 3424597) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132503030849705) (lf 138555109113976) (lf 132503030849705) (lf 132503030849705)) (lf 12101424440460528091144) (lf 1941613)) (node (node (lf 4228128799) (lf 3539325) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 16040845519) (lf 141303419314385))) (node (node (node (lf 1122439) (lf 3178761) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 12482723857) (lf 1368103) (lf 1368103)) (lf 516155) (lf 1794253)) (node (node (lf 1812127763) (lf 3522869) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 15704997946) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 1603340847750348836)) (node (node (lf 101715631349909) (lf 3277151) (lf 101715631349909) (lf 101715631349909)) (lf 483379) (lf 1486237360290627659) (lf 130307900350669)) (node (node (lf 14966841503) (lf 10200743941) (lf 14966841503) (lf 14966841503)) (lf 105016045559979) (lf 1728595) (lf 1859795))) (node (node (node (lf 237573) (lf 3522835) (lf 237573) (lf 237573)) (node (lf 1333091880732508196) (lf 16107044881) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1441187619047702576) (lf 1826911)) (node (node (lf 29139004497941) (lf 3375425) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (lf 117111747322053) (lf 196819964149830)) (node (node (lf 10404369013426501156891) (lf 3178861) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1387141674136125460) (lf 7315529805) (lf 9298240007367613317292)) (node (node (lf 7084274890716363292816) (lf 14630469637) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026781) (lf 14430134419) (lf 140754200477928))) (node (node (node (lf 918828892453732484) (lf 3244315) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 131951596797976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 1004422578034032798)) (node (node (lf 7822122132367603810436) (lf 3375433) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5839118407) (lf 1117024664621449384)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 4228177943) (lf 7449747535) (lf 62129856946225)) (node (node (lf 12013854883) (lf 11274616839) (lf 12013854883) (lf 12013854883)) (lf 95509714816837451367415836) (lf 52232641470487) (lf 25636487262))))) (node (node (node (node (node (lf 548883) (lf 210014103650366) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 1540278906820018198)) (node (node (lf 647199) (lf 3277089) (lf 647199) (lf 647199)) (node (lf 10994520702001000833058) (lf 105564391079976) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 14966988961)) (node (node (lf 47830433718291) (lf 3539273) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416605737) (lf 136354072559706) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 131407546245323)) (node (node (lf 12684861595) (lf 3473785) (lf 12684861595) (lf 12684861595)) (lf 1396149972701069334) (lf 7449731143) (lf 132507192107241))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 12765570287405265141786)) (node (node (lf 401425) (lf 3260715) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 15772442819)) (node (node (lf 13745439023113) (lf 3408215) (lf 13745439023113) (lf 13745439023113)) (lf 132504104607913) (lf 110514274869385) (lf 68727060930605)) (node (node (lf 4228112407) (lf 3473791) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 12396576851988690042896) (lf 8892402629997261095088))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 335911) (lf 13422960712) (lf 335911) (lf 335911)) (lf 106115691405487) (lf 14698586269)) (node (node (lf 10403094675) (lf 3506487) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 116561118134336) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 128108474179749)) (node (node (lf 828750302635278484) (lf 3391845) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550840499) (lf 120410416439491) (lf 132507057823949)) (node (node (lf 10625473221738958618640) (lf 12080685108) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276699) (lf 6107619411) (lf 16645021910))) (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 128104984289447) (lf 16912621692) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421881) (lf 6376087583)) (node (node (lf 83418980732527781374738436) (lf 3547567) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 117661971955796) (lf 7449600047) (lf 7449600047)) (lf 8412634141899923931268) (lf 136905372803301)) (node (node (lf 102815008776339) (lf 3375473) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 15906480331) (lf 7584211023)) (node (node (lf 6644080675) (lf 1917061) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 46734814781461) (lf 140754200363192)))) (node (node (node (node (lf 1335429) (lf 17249050865) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 13422878792) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 1108007568553951430)) (node (node (lf 1433745) (lf 3195173) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 119858042454056) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 2105505)) (node (node (lf 5838659603) (lf 3342667) (lf 5838659603) (lf 5838659603)) (node (lf 91880723694654925561987088) (lf 136354743648356) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 963883583311200390) (lf 131407411962027)) (node (node (lf 1319069) (lf 3219847) (lf 1319069) (lf 1319069)) (lf 101716973658265) (lf 14966989007) (lf 132507192074449))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (lf 4362592315) (lf 14698569931)) (node (node (lf 1450129) (lf 3244337) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 138550545711156) (lf 7315234859) (lf 7315234859)) (lf 13624729795) (lf 59930162520133)) (node (node (lf 1261025489527685128) (lf 3539287) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8855301943827497287824) (lf 1044949476249747652) (lf 13429788193594314162220)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 34638576115739) (lf 132505178595529) (lf 811091))) (node (node (node (lf 110512261243017) (lf 3162383) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 14362484822) (lf 96218610196643) (lf 96218610196643)) (lf 105565935485086) (lf 2072789)) (node (node (lf 12013723795) (lf 3440955) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 15705047104) (lf 15906349229) (lf 15906349229)) (lf 97926681079912863791333380) (lf 1044961022799544484)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 12550824083) (lf 981897982156300482) (lf 139104127590605)) (node (node (lf 106113677910169) (lf 12885991488) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844221082) (lf 6107586579) (lf 3080313))) (node (node (node (lf 1679505) (lf 3408153) (lf 1679505) (lf 1679505)) (node (lf 128105521160357) (lf 105563317338136) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744825) (lf 14967070935)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 131955623329876) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163571348) (lf 1679557) (lf 132507192090831)) (node (node (lf 6644129827) (lf 16644087928) (lf 6644129827) (lf 6644129827)) (lf 68723839311925) (lf 1531270608053633044) (lf 25502392380)))) (node (node (node (node (lf 1597575) (lf 141303956250817) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 14362402902) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472877) (lf 1108007568553853078)) (node (node (lf 1695879) (lf 3408169) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 827491)) (node (node (lf 118208171548823) (lf 3342673) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751783085) (lf 16913350780) (lf 106114751783085) (lf 106114751783085)) (lf 44535120437257) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 3441021) (lf 1302559) (lf 1302559)) (lf 136902151184553) (lf 16040714443) (lf 132507057856721))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 11275477032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4362592303) (lf 120410684874907)) (node (node (lf 1812111379) (lf 3424565) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 117660227125306) (lf 4094009381) (lf 4094009381)) (lf 8338874188302428700867) (lf 1603340847750594628)) (node (node (lf 101715094462613) (lf 3490139) (lf 101715094462613) (lf 101715094462613)) (lf 3959857203) (lf 1044949476249731208) (lf 132507057873101)) (node (node (lf 14966579355) (lf 1187845) (lf 14966579355) (lf 14966579355)) (lf 11584825526706189451290) (lf 16174948557) (lf 2023651))) (node (node (node (lf 237585) (lf 3293455) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 15302008932) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 16980287693)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 116561655005256) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 7449894951)) (node (node (lf 50031738707987) (lf 3457383) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 5167996997) (lf 8855504637150434525356)) (node (node (lf 10805813401) (lf 14228168788) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 14295916691) (lf 141303956299961))) (node (node (node (lf 1417373) (lf 3522841) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 119856968712216) (lf 128104984289417) (lf 128104984289417)) (lf 106115557171361) (lf 14967038111)) (node (node (lf 117110136316053) (lf 3211591) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (lf 5302198343) (lf 132506789159081)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 4228276263) (lf 5436465227) (lf 131957436039342)) (node (node (lf 12013838499) (lf 1105937) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 117112082825364) (lf 16980484285)))) (node (node (node (node (lf 873787397950718084) (lf 3162371) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 15301927012) (lf 95119098552483) (lf 95119098552483)) (lf 7084401006900703232156) (lf 1558297154224275530)) (node (node (lf 927837191354318982) (lf 3522857) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 109963242962996) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 811043)) (node (node (lf 963857191877664902) (lf 3473749) (lf 963857191877664902) (lf 963857191877664902)) (lf 132504104607919) (lf 1477220814650114056) (lf 68727060930661)) (node (node (lf 6375612447) (lf 3359103) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764072) (lf 8781650092566125297862) (lf 141303419314353))) (node (node (node (lf 1237127) (lf 3211529) (lf 1237127) (lf 1237127)) (node (lf 2751782947) (lf 12483436602) (lf 2751782947) (lf 2751782947)) (lf 4228341807) (lf 2072795)) (node (node (lf 5570224147) (lf 3359031) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 131953878499386) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 128108474425541)) (node (node (lf 101715094446217) (lf 3318163) (lf 101715094446217) (lf 101715094446217)) (lf 417827) (lf 113813212455107) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 10201636888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559963) (lf 5839167571) (lf 1859763))) (node (node (node (lf 368645) (lf 3195157) (lf 368645) (lf 368645)) (node (lf 10920688686960707141640) (lf 16107315312) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1441187619047702560) (lf 52232909938767)) (node (node (lf 46731190542357) (lf 3408193) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 15705112648) (lf 4228243499) (lf 4228243499)) (lf 125907840344261) (lf 196819964149798)) (node (node (lf 102815008792731) (lf 3244397) (lf 102815008792731) (lf 102815008792731)) (lf 1387137825643986964) (lf 7315497029) (lf 1957999)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 14698569923) (lf 1153058410315186360))) (node (node (node (lf 253969) (lf 3277083) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 136349643374616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115288670369) (lf 1827025)) (node (node (lf 7822230220957683957892) (lf 3408201) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 98530627489893313900199942) (lf 1080992018976014504)) (node (node (lf 4093911069) (lf 3375481) (lf 4093911069) (lf 4093911069)) (lf 170428463464486) (lf 5302214727) (lf 1657386792662171728)) (node (node (lf 15235080355) (lf 11275395112) (lf 15235080355) (lf 15235080355)) (lf 106115557187765) (lf 47834326425623) (lf 25636487230))))))
set_option maxRecDepth 524288 in
private def p2466075 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x20e4491428798ea0a1a63fc65d0ff931d60d0843518e931f63e88c7b8fde260463cc995132531de41889930fdd31d602e89b500020724440882110f210f40ac4c738f8a316e40c87dc98172fec459428793b2316c4f682870206302a638cb97133d31be0148025178d31b640a8c298ffe1d844f44c0b9852302c4e04c5d917e20ec62e4c6b871a1f7a605c7c50052009c012802304c2225444b883b106222fc4a8891b06fe1ec43d986e10bda302a634c027004a0cd41af837f18cf2d144594c298f8a00a40138c290f620cd44e28c170dde1bd44f089e90d7631963b089470dbe318e418895298531f14013802506fe22fc41d88b306be271460b86f90dde27444f086971851316e14381a118b5318632e861298bf009c0118bdd97ba098262ec89504c1316e02e800118a20cf40ac887b104a214462cc9b5135a1f3c4bf883b133e20043ff85891889315e014802512fe260441d8831133e246c2f689d518ab17443098c538cba2002628c37f189f2fbc45f4c4d864e123a143c10d050d312e5c9835a98930f641d84c4790a231163b6808a917b20e445e4c43872e0c9c1404c418f8a2f0261fc5ed187b30e448d4c3b9076267c3ff4c39906230de4c087ce986b105c03e4c2d981e1f3a1d6c7d11302265445a835e850f276412389c10342040c1bd837d050e27b41d686f90dde27444f08697185930ce2f68c31906e2482617c80d0fc130b63e28c289857202c3f04c298052009c01186bb128a251c41d883112e223fc3da851f0b7a309e2778614984b17b4611c94b12de247a610c921183f250c45d43ad875a27341cb8c18983b23fc60dc995123530663e287e2982f0e443f14bbf8ffe2cc61f78ba291971aec398cb8311710eb63e287e30fba0e444058815138a27c44f483ef05bb1d845d187fe850f048c16e89b5135a093414389d10fa2261c41a8903075a2efc59843ad80ba000443d81590052008c3e8897f130e20ec41a899f1206147c36d8b3c850f30144f0806100ba26d400089ad0a221f444bf8983107620cc465899f12d60a1c5fa808b109e214441088251222257443d85a702b20ec41eb845b07be27c41d6806100be1cc43c24bf58ed61ffa1d6c9e9101e1d143fc4287850e0eb43e889831066238402f89b517ea20844558c150622117260ac76118271f4c608c7ff181f25fc5fdc9a1133d0b764e689c100ba26d40138025000226b416e89c902b221ec412885117f61f441268c051302261c04589e1106220d445a890306be2efc4e289d107120ffc6084bfb936a26b45fd824d01150b764e689c1047a26dc4d78027004a008416e8c0f0fa225fc4c0883b1062232c45a83b106be0f5c4e28389180a27841178c1100a609fa602c697180930464d78021045e0db43df834b06921b3c26a801e981f270402e89b5135a2fec126808b17872f0c4274c0d8e3e2782605c9d509de2f12604c6dd180f2ecc4bf4c058052009c601c6bb172b2e543e84c018f062ffe4c1898512d50b7616e805d136a2f0c5fa482b9056056a5fec4f70db92fee01480270fa226044c38831106a251c4818bbf13a21bc44f08bf98d2e1aea5fac05f00062fd25fbc90312de261a5fac8a105112fce41d88ca97e3022c2ba809e97df20ec5f6c97f0fa12fae19b8be9804e00941af4bdd97ba226a5f3c4e10a6d227628f890511392f961c68be386be27125f0c51f120b20dc4824bdf92062f7641a89870fa12f6e39d87f897b313f430185890db92f5e4948bd5930a26925e9c38d102e1f7a5e8c6770d252f3e42988f992fa23e25e6c08b1792214232fc5c70cbe13f43014bcb8fa227b25e4c82511460a225e3c5c10bd92f162e8861497271f445c988b49787208444081c8977f00a40118bbe914f17044ea482b90fe20ac4538288978320543ee4bbf8a3e15e4291428780be0174001800102b20a1c43f8bbd92ca229a5ddc33707ca0d6a5dcc69d0b921ed25dbc335048e0d7c5dac6e111662ece4d0895097631eec3dc85f706de06545d7c56f00f92eb626486ba97571a5c35c4ba98e4a1c9c0344ba7882201f25d2c5d10c252e8e19a899f134a20ec41988b311ba230c1ae845f024a0e025d0c6cf0d9a15c43a4807c973f1b3c366857109c92e6e2cd8b9a973b0a7c38d4b9b85f6027a5ccc567058601f25cbc9a111292e564a38b93932a26025c8c111021e2cd25c7c8c5171b25bc4ab4b8b81aa17aa5c4c2070da12e1e06a835e970b11241e74b83906a252a5c0c10d07012dfe26485e896fb091c1bf4b7b821a2de60708b778c0a17ac5bacb6912492dce2b9871296e320c445a835c96df208c0054b6d9062246c2f54b6b81b617aa5b4c83b12312d9e36886cb0dde08ca5a5c00b042e2d2a5b2c64900f92d8e2078b4096c30d341a7801e96bf1c5438d82cf0ace01f25aec2f704092d6e4288b5980d22d5e412884496ab208406d8b53903e002a5a8c6a70a9a1c625a7c0e3169b002c5a5c069103e26344214b49931a207a5a3c97f168b268445f4b43909e26344884b418e861d0403e4b3f868e0ffc1e74b3d887a1ffa59dc71f16730fbc3f64b378a02151c25b4b3584960934599c00b0116208c4c7885096632094597c85101152cb63f58b2b9066265a594c7b50f9a25c44d0897e964f12b42548712964b176c2ee801e964703c42fb4b2184420dc258fc0f70bed) (ReplayFast.packedGroup 6 0x9c0118c5713822f8c4f4830d04ca225462cc83b133e31b25f1c02700462f8c37382611a16278262bc6ef13c233dc6818c6c800304340004c55845e1bac36648d5931e2352626c4f90db9017635087c28003017400089ed1787009c0128335075926d611786eb135b1a8439986cc84b715ec67040618bea0dca02ec103000227b44e28109135a0184012802319ce04c40e0800113da2734084805d136a1f3c4c388351136096c5e18c58980b0e24650451b8712313212dc027004610ac1be843d13920ffc245848905fe0e2412d4061980a1ee421a89d900c226d4014802500461f3c62c897f130e2624427883b106a20dc410899f120621d448887ff100204c43b0876b0cba07044f485a90c221a4c27785b90a3524e64c68938980b1f3c4c08831123625fc41d899f117e276421a8c5718aa1ecc4ea8c6f197526b64ec8ca313592f2e1a383ff06d926b600089ed139a27144d687bb17960df421e8c5f139227041ff838906da08bc60289e097971f3c4bf883b133e27343ff8761103627a24d6c023004a00044f687cf131220dc43a813112fe20ec4cf89cd0212040c02e89b5135a072440d888113d220844278bcb0ffe1ff42218cfb01152f2e4da89ad179533561c483270909328e00089ed0212328c4f887cf12fe20ec4cf880f13d2334e21a8cbe997726d44d684350ffe20041bf85890cda0b9442cc941105f022c4178858994727b43e789811062264c3f4845300c2017c40e84350ef63164427882112ba301439687ea800304340004c998f7e1c525f2c16d0c712f862ec8cd2913b33dc4f04001993227643e28103004e009400089cd19b2271419a8be506fa22744ea8be106bd22763e28029004e008c2e88cd70c2a1f844e884ef072e270444e826097cb1f1466c89c5066a328c5f289d517c322ec41b892119a90006081800113b2326421a8be113aa32ec4e887c519aa00a40118919123620ec418893111fe147c27786170c2a197433785bd19fd32ee3e28cba97c31f142e88ba50c2a197421a84ef17c13446253850897c300a40118be119771f7437c89c1048e32ea64ccd0f086a3264687c8191399343619a835e993327643e28001020634344ea880b102a27c44f48cd5123220ec4cf8931135e008464c88010ffe0f7c32e875f1392184c4f285bd0f7a176459289dd173a14e43124cd58052009466a4d0d93b21f1408186811749342e6648cf69a1305b41ea4d078e8e01f244fc839113d34163b587fc9133261444c4d0397f6251267dc65d0cca33ec3094d0199e21fba67fc62113b933f66128bac99f717644ee4001821a000267cc71d0fd933de014802717f133d627086ca99e71d1c3d64ccd8e963332678cb2b116d33be595891c99db1d84675c6970db933a634b86e099bf1a5c3b086de9993333c44b451b8a362742663c2f7013d2f2e3b3876901152da65b4899e850f332c46f400193b20a1c0128023000227345e5837d1992337c6634ce790ea339641b8ce393121f3a670c57d0ff9337e4e68027004a008c3e2813110e620d444d8261138233761cb87e099b7234c1fd4cd9871a1f8266bc7c5004e00945e287dd0fc213bc37c86ed071a27044f089c50d2e2eda665c995116932ce32e8cb1985a1ff25e5c287020600940118ccb196604c4436887310ea20ec41a8837133e240c4c48cb1179533562f68c6f0b7a2774669c66f0c2532c66588cd313a12f963e28027004a2f943f04cd38f8a00a401188010cba185c277851e99631f146584ca38f8a009c0128ba50cba1f841c68ca3138932ce1438103196533463e287e0999f26544a34ccd8e9a01f2665c28719930094011813110ea20dc4c488191795331e4f687cf026233164c48cc3928621d25f0c80113a22f844d44cb380520094011813110da21bc43a883b106220dc45f899f123626246594cc18f8a2e92000c00113b132ee3f087dd0de632ec6144cbf8ec21ffa65ec6f30fb932ee0138023133e269441d8833112a230c130837f13820cd41c889c4997322fc4d088dc996332c43ee4cb79066260a43cc98d10f132d64c1898511c12f8e37a8be299631be45f1c247138121ee37c8c1680030a1c0818029004a008c098886d10de21d441d8831106e22fc4cf891b131232c42158cb310e220cc470886d1076267c0d0837b17c627c4215805d136a00044d6845f08c60f7c16b815910f620944288bf5011532c643a8837131221bc418891b10da20ec4cf88bf020600a40128cb1086a32ce400837f0f9e19743d989ed0bda1f145d289d499630dec1be8be313e221c441988e1029e117c1eb83ef07be27144e48cab868e0f3a5f1c875106e262465587cf13da1f145f14caf8116056c4288cad931e21ea5f1c86f106222d401380250fc2091c4e0839117c532ae4058bca850f04341434ca386be328c4594ca98f9e303c4004ca78c06161c3fe4ca58ece1ff2651c83b133e2002650c3270919096e12d89c0993f102c1e7477d804e00941f78363116622d43be88b6993b2e343704c9b805200946474c999232246c48e877d907620c4419899f11be265c3ff845d0efa1fb264bc22f0de21b3264ac98719272e3436f4c9189c601f2647c5bf0bd932361ef87ee991720d444d4c898f6a22cc4d08970990f1d4403e4c85872e1f7a641c8b31076267c3fe4c81916a20c444b826098eb)) (q (ReplayFast.packedGroup 6 0x28dc34b8b77848e1b7a401cdcf16ee292c32e86810cde294c2e08dcb14c61f143f087dd100628ec6ef8a571bc628dc1cd83970df228cc5218a4701c213242f88b691945378e52b8697042a378c52f86f3148e2eb44a2883b12e20cd43da4de394ae1a5c3b083351bc3091c3da86df18c7318c4b94ddf8dde1b9c51b8a5f0ec2170419a82471b8e290c1cc8a3301c217ac48c883b126225444cf861f0dbe14e46ef4dc7886a328c6bfc37f18e3269448dc9851185200e6858cd9072228cc5218a37086a200c52b86ed0dce291c52f80470ec2371c63888069007091c21a85c10d2e200c52f86f3148e132402385e91232246c4d08831117e24c44a888970c3e1b7c37082610b061db42798d7e90071d8440186df1bb726946eac98512a9374610a835b0e622eb26e5cdd11476375452183350f9e25fc41d899f16ee19bc52986811b9e292c32e80af015a376c3fb8dcb0915377e34a869714ae296c39d87f90e2610143af8a3f087a201a6eec7350ef135a66b487d09bb7170432e8bef1bb324c44b8899f0c3e1ed43fe85390d2a375e3af871314b5375632e8dc09ba31a046e88dce9ba71cd452d4dd18cba02bc0568bed1076267c6518801148610ac20a848a9b9f2ddc037806b0cde196a6e0c7cf12fe20ec4cf8ca29b7f24b44a188c69b6f006400d86aa96f3249c4ca897296eb16fc27c84c90c062dd42f44b779496293c5bc8a6316ee16fc32e8dbf146636dc3e74dbf815a02ac0a280d51b812de63408a4b01562ddc0568b79029628cc6df87e09b9710ac4004dbf949e16fc32e8091011a1eec33e8dbd0c7e2494533883b123226446d48dbf18eb0f5c3f74b7996ee293c525865d015a02ac6e58a3b16f228cc0a2839b0732035451b8a43066a091c21a837f119231d46d44837906e24846d44cd799ae36a25bccdcb16f228ea6e6c21517f1372e2df839307220e345198a3714860434302892d106e231c12384350709371e3738a5f048e2dee186826296f316fc5bd4b778206292c52785bf0cba2ddc6e38a6296ef292c32e8b771476040c52785bf1b962de45194dcb9476040c5258a4f0b7e02b4055808d13f2048419a80c5029a0e645218dcb118e20dc49686049b9710d41c04b77815a02ac04689f916ee372c531811f072605326e5c103149e37262df8dc799ca18125bbc103149e03542df8b769b8b31644bf4db79b6e25fa6e1c5bf1b79370661e8da89b7f0354070836f147536f608686049b770cd41ae4ce599ca24b26dcc9191b6f043441d89250c0936b66d6835c9b6b1cd43d44db3861a1e026d8c3d706b536be2df85e89b5b31644594dab87221f7a6d4c5bf0bd5369e5ca86b89b4b154431c48e58d561f0a41cc83911c9368e0868da1867a0e02595cb2b1291367e215843d0916101451f4d9d898e1ada6cdc5c9104136660868d97885a0e026cac2470dc1364e2e185c51699364626586b69b1f04bc6c6c8bf134221b26c5c6070a2a04b25b7c1c501ba04aa411c98f1045209641284c316dd2d6e5ad808a9b1304343034d87821a0e0a6c2c3350701360e06e835c991f03846474d8187b2117a6bfc9f5136e02841bf838503ca0d040848b329afb0cdc1ec835a9af7210c0344d79965a260a6bbc5bf1aeb03842f54d7389921ada5a9c42b079920864108b529ae310ac1eb848a9adf13e43014d6d8f9603846b4cd69131135ae4cd8d69986217aa6b3c3ef0fdd3596070835c9ac7132435b8c230bd135864c68908884712a42b184ea8843108c03b84209abf20446ae8657186935763fc86591999356e3f78d599322355e41d899f167933ce2db8cf29aab033c08d4d538ada15a43654d518bb2174432d4d4f8ca6321c6a6c7f9186b195461a4d4b8aca153a6a4c57300fa19543ad4d478ade13926a2c56f09d5350e69e8d418ea22d9269fcd3d0e9a2d9269ec7f9082e2d9269dc047026134e60d781b909152d963258b649a6f0e5469ac1db029534ce20a836e9a6303dc0a44d2f8f7a17da673cce7116934b6114801e9a57076c0a34d298cba328a693c18f1999349626a86ce9a471eb4690c2ef0f45346668c89d49a3f093c13f4d1d996e1f2a481c96f1205346e38e86ca9a3330f464d4d178d12052a68ac83113c2251c67b4d13859601f2687c4350ffd342e1c987e09a070e4c3ef4cff983617c267dc2f104a931a63f58c2997f626425d8c761187520d6376889c8efb27b43be8834929720ec4a886e0906b2ec44e28001137a009c0128c69066a0d7c45a88b9106220d444b894b0fce33dc4f086ef18522702634c399073627344e08247086a31a23bec9ed1762271440c880b102a27344f889e9086a1df2673c995112d33864d08944994710d44004c29804e008c6704be397ae180a494c98512512ec66518001137a0e4c013802317c6273461487e719b22ec44ea8c9b1236247c4188835112e252c67b89e10dde2704670c24704c1335e5ba860298b326844924c299a1e2f8e6518be3000226f41c987e7086a1f845d889d51936246448f883b106a267c4a58c5f18512f8e6518be3000226f41c984350fc62ec44ea8c9b18b224625d8c7bb136e008407b8bb106de0b2c1b84ca393b21f1400089bd07261f846518d0e99770c341324ca393b21f1400089bd07261f845f187e298db2ecc4a24c5f8dce227262bc94b0ffe20d44d34be3886a) (ReplayFast.packedGroup 6 0x26044c18995130a264c4d287eb0fde1ffc59e8a5b0e3a0f5c2158a3f0e2618cc1e74e898c7e01aa741c48508561ffa73dc08d13f20ebe08d8d5500df03341e7406b900602c4056806b00de0ebc32d8693101e39cc4098a5f1cf6298a1d7c64f075d399e27c86030dba38ee5c6892a9bbb02c405589f9012214d429b84d30a1d2fbe5f789509ba70d443e14d9f816202bc04780911bce37743d64d2d816202bc6e94c45815e02b46cf4bd58d2e1d843da87fd17aa25d244dcced1bb62002418cddb0ff90ebe40180b1015a1a4c5298a671062226c5278c4514c61f344c0899513261fac3f7871d07ae0eba622ca6714ae205452f871f0cc21fac4c889a1133e388244dc5d1100602c4056869314ce20c452b889b14c620543e28a5f0c1e1c7c2778be78fd6265c4c2895519d9226e401883114ae299c05880ad0d26294c4fa80a1136e1f3470f89811306297c4ca89851036264c4d28a430fd61fbc395872907e601a4421898d086a213c3ff88010b12199c62248319cce01ac037865b14ce20c42e88803016202b434980af011e26ec0488e8314c6226c51d87cd1302260c4ca8985132626946b387eb0fde290c38e83d71036297c3bb87610ffe296c21586a10e2612142a7801b095212bc2fb8611026e03ea44dca631006299c2e880b1015626ec4fc8e3b0f6e1eec3e68981130e26544b7899311361fac3f7871d07ae2f9c52384e10a6217dc368850301e234b25f3c5d110062f9c74485f501ee1b445198207045e28dc123804704c13a262fb86c706e52f9e2e889bb13f22f9c36586cd0c22136c103822f045228dc00f8247022a09840238a329baf10d44c08983132a26144c989a50fd61ffc38e8dd69c77174430786130ba23a242538e3a9d1327e4048850909c238ee71d85f69d07174405880ad0d26205440c87c51d06290a743c75f0ffd2f9e4fc809117ce34443654e8394be3a0451f8e831ace28ec52d8e85868e0172741ca5f132226844cf8cd29d0310bc6468bb197622642705cc39191920c65298803016202b4733869310620f5c52786610b8e299c3f78997132226144d08983126218840a787cf14c620647054831949e200c05880ad1cce1a4c5338a531d02290c40c8a630f96260441883ae9d03293c52986610b8e399c5338ca3134626544998621029e114c7054e67900602c40568e671cca297a73fc5c71add0ebe33085c71302260c4bf8995130a268449989a5075d39f667286029ccf399c5318e79102639ee5218dd98f96260c4c289a519a50ebe6ec862110020ccc0a7842b075e379273cc803016202b43494be7816202ac5f34e7189de180a733ce671ce2296a73bc9a70f0639d64b7896c9ce7202c3494e71811e01b44dd809100de1cec35087150e26153c00e84a909660a843658b67068e102c3e187d50ff139be40587dc9cdb2d841504e679cce023c04887769cd70d2c3e14e698a9e1c62733c803016202b47324cf58dd233d2732c80f0d25307e2e8860e9243248460f835c9cc710bc3ff4e618992397e61e85e89cbb24644d089250cc236f272dc4f919d539663b084f91caf2f8c3fe4e55821a36f421a8e539b7e0e022f1c019003a178a728cb451231393e37487ac9c9b0df43714e4b8f620dfa724cbb91c8f0e045c8837e90a7214c0454e4589f2181a604cc090f9524260348843131a242429d4dd38ebe374a721c75f1961374e6e987a89c831bac51b4e3f8ebe1ea271ecc71070138ee04689f901ee03c408d4e3991be117a71bc01b02da369271ac531148d38ce2778d949c6330e46b34b978f8215345a883cb0c7120c6418871d172d38be2e38dbc9c5b34041ad4e2b8e3a1b32714c3e50fdd389e3e58d798e3a35e2712c6f7146d388e12383829bff20c45cbc9930fd52d26374869714ad20ee0058b49110120ce3da8261172e25c2401c83310060244046863b0cf920ce340883310763344531483b8d0237fc533865d107520ce3408dff14ce200c32e88331076298a710c7610ff9387e3e6871f1af120ee05780ad17da20ec4cf8801194610ac5218e1b8916372e1eb8c7c987330e44c948338ba21f143ee8dcb0c2a13bc4198a570dce1bbc52f8a370ec2091c3fe8e199bb61b8a419c83319463864521838d147520ce4cf89a5107620cc4c889550fd61c7c52f86f5146e37ee34b8d949b971f143ee85d10206386c52b8dcb1bf60e646858a431476328c70ec3ef1c0d372e3798a5f0e3e1d843f58dcb1766264270dc6e70dde297c51b8761048e1ff44d28833118625541c187b10dbd386619a80af015a2004651842b1486122c1cb83d7146e1fbc10a8e17933a22f41ad4e158efe384e4cf8e119342259a707ca5f0122023c38e871f14ae296c3508e0d8eee1c4a705c08f011a290c2278ca3133e20ec4c887ef07ae0fbc1ef8a3b195628fa704c0f70299381e61487ee9c0b1fac61487fc9c0735e43e64e018ec232c26ffc64f100537f62458a42973b1aa45ce4dfb811a27e403789bb0236006c06284e70bed309e0818c269bf30cd41ad4df7829e18826fac71d0ff137c606a8df09be70e7c07b83a49be312e42fb4def842a2eaa6f6c7c309621422670cce1117d37ae38783d49bd310d44024de7816202bc3d587f30f4d37961e78a3e9bc71d7c3fe4ddf8e3a1ada5e7c4ff179e022a6e7c0e106bd372e37686f914ae))) (q (q (ReplayFast.packedGroup 6 0x121402281c1025d3c6650989d70ec211f4037848502360bfc0d98781079e1c743df8f149e2f3c2c55086f1009e30645c3caf10f9a0cd44c0897f132a268445a88bf070608f4140827f0906081c5c3814c9e2b2d84789c4d50d953c1e1eb847b1e0d3c2e1178bca9dff284c5758ef515e23c2c77f87cd1302261c4ca896f132625b47878af31e222bbc19386f7090e0f5c3f6871d0b721eb2788c7611e193c3e202848900de06bc08d4f0d8e3e1e043f682ff07ae121a77fcf0b15d63bd45788ae713ae045c0278f0d15e63bfc57783270dee121c141828107fe10040f982389e1b013c5098a4b13ae1014243848906360c840ea809f00fa14142d5853109a2351277fc71f1dfd3c2e5758ef51e0a3c2640d8aee9e0f0d6c103827a88fb06bc23e83ae9e0b2bc4781c8131c3e2bca037c34f00dd3c063da87fd0b7a19743074eff8ec23bea77ec5030c1d3bee3e58ef98d2e26044c3899512de251c4b689570d721e0436f820705fe3bde11e82789deb2b9c779c7c51dc93bb62778eec9de3137c03e4eef809e34d276ecedd0db93bb62d085309dd71bd43ef4ee98dde1f7a773c71f0fd9384670889509dcb1be43f14ee387fe100c07f4ee18a9212da76fc5c715d13b763d786069db7206c2dc87aa9db3260c4c289a50ff93b5e26a85329dab1e043f68c7912d13b4e26f86ca9da30f541e6818716bd3b3e38e87149a0f254445f86df0dc61ec430083828eab1d2468347538ea601ec3aa4ecd930a255436f4ba5867a10f41d9444d837206f45d2444b889a02642254ecb89f21f2c6e286089d931114763c66b1001385670a8b3c9d8b1ec46cf87fe9d871b8c6f3cde712a93b0632c865700f93afe329865500f93af62bc86029d7701e403d841e980f1f3460386e09d730dc41b6819101f93ade55e83df159d2e7e5cf8eb580621b3a6b1c6971ac53ace19e842d06fd3ac637a8daa9d5f25cc3da4ead84461b32755c6e70fb9331e0208cc69d5300b401885f69d4f17045bf4ea58f8a32f2751c6e70da53a7610a8e9d1bdd3a860dc8618999333241304c6389f21ed463186dc9d3f26344274e9d8e620d6a74dc4a90aa131b636e8c6d0d6d2de63da8b790c053a6619b835a9d2f17a461186ba9c6b38ec3014e0f848e1b8c5c7837e900701ac31f880294870c343c24a3f816202ac27784f91c69267e12386e2900701ac31d8a67100602c40568a4b133e1a4a41bc0e1106e266a4cfc06d0bf202c405589f90122206440a8a4314be267c5238a3f14ae1a5c38f8b490fd613bc4cb8531130a12e44a486b6947f1bb429b853509aa143a4cfca5f0ec201b42df806b09f22d2452b899f134224644c885e90fd6359c64684b914b61c7451d8a3f0d421b2c70783470faa18bc3e1499f924a25444cf86070dc60df43ff4e8b932239ee4d0899f1a1d2cb638f8b2c923b261448e4b2d899217a4596891c9cdb1dfc6fecdff12d137b661186b69baf26144a44871930a21c2036c06b0c7e01b26cfce97134d34b610a8bb697cf10d45f34c9f902e3362527c7110c7101b64018a4f00da298c3e2806b0bb2184c0818a67016202b434988151032297c521843517ce28ec64f87ff134626544c987eb191a296c38f8a3f1d0a295a64fc76114bd2f9e19a8c451acd2d2638f8be692032614480406d949e01b45338e8b14be2d243e780b1015e02b44c08983132a26144c989a50fd61fbc38e83d70f521d7c3ff842b086a37f25a4ce8b14be2d2421a881b14852d265a4810314ce3a2c52f808f011a327c40d8a43089e30e43dd87b700d61fbc64683d7147e0f3c3198dd70f99327e03585d91006184a5a4ca671d16297c03585d91006023c0468b491a5a290c22786130c1e30e464f8a3f0fde359c1eb8a3b1cf60d1c6cf8de5989e0e126cfc0af015627e4048823d048e28dc1c782810dee37b2696ce8b1036297a64fcc8d067a31164cb891b07012d263dd87b714ce3a2c52f806b011e023440d8a43089e1f3c4c08dd7132a18cc4c987ef191a0f5c6f2406d949e3a2c52f806b011e02343228a4b00da1edc3dd87cf1302260c4bf8995130a26844668973134a22fc6228a43089e10d452d873516921fd469683810ffe0cd419e875f147628fc3898633193d34b603589f5014226dc3ff875f0ed61c4c38a8633050a0f3c51f833d077220041bf81a5017a1b5c59a85c30f692d266228a43086a2d22622c811188a2d22036ca4f00d61764401806d0c1d2d266968c129193239c464406d80d63a2c52f85d900d6200c047809100da1d7c3bc87351692367c4088a431c4b10d46094de7930a26943ff4b4989de27e404887cb130e260c4b7898512ae269436e869516922cf43e18509172e28fa036c4ef00d6379c3e5898712de255c03687f30e8a34b46758a5680db13bc047806d137627e40488a5b1cda1a5435386e10a12091c7124e6d8f861c4c38a854d040239b274bcb8d0db9369600d80cd1b493a566b887fe9d2708bc13c40d181a205ba748c6970e3e35ca747c75f0e293a3626485f09d173a347448a6700d617644018e8b0c1e13bc05780ad0ec21f2c4c08987130626544b789851326255c4d287ef0dc61ffc59e83d7048e10ac21a8a3f146e39ec521839509093a2e7448a670ef6023c0488e8a9d1b3a24533877b00d61764401808f0122184c745c7b70f761ddc3b087cd00d6) (ReplayFast.packedGroup 6 0x3c541e74eef861e2d5e0348b5711593b8e7718f08993332641e648f192fa23c2771cb87072e3c1276bc2d905ae0dfa5f8c4ef1e012e1e52589d7170e3bbc3788f0b15420cd478c832117e21edc3f38af10fa226044ca88b51dae0f5c201835b00fa081c26f86ce9daf3b5c7718a73021a3bbc7858aa1066a2e1c3788f1906422fc43f38af10fa225fc4d088bf070608f43dd87b70636292c4eb8489079e0f340e081831df201f413f84df04461b2c39e82a297e33bbc7858aa1066a1bc45c38ed71dd22bc43e88981132a264c45a8bf11df20704795848897e3144412b8a49142227547718a731dae3bbc5c38ee915e23c2c55087d11312250c43a810d066a26044ca88b50de225fc4d088bf070608f413f820706b60f5c24481c1025e013441e898d109e0e041718f190636284c525844503a62fc278cceef1e162a847718a731dae04343788b87090e12341eb81c11e6e3be43f38af09df31f446628ef89deb121c78c82829ddf3bbc76b8f431de923be4c788ee9e872e1c77b4f418e3a1c7c5798f3f880a1fe277bc6f90fcd3bbe5758b871dde0c9c5778ef71bea2bc277bcb870fc93bbe76b8ee314e604345c38487091a0f5c1ff81c115420cd43f28af10fa226044bf8989132a26844a188b5117e21d41ad83831df2081c77b4ee39dde2e1c02789d703b6053477184889e7b38ac3c04f3b818e061407f4f3383ea08e25c3ced710322e1c77ac5f90f8d2e1e5c38257149227545088ef505fe0c9c5778f3315d63c2c550881915e23bbc53988131e3e2bca79cc1fd03f60f32799cef5064e2bbc40c8f049e0f013c0a54ef59dae3bd43788f0b15420cd479983d710323c1a79bc33505060a04103823d06b6319c1c14f339dea3c2c55083350de22e1c76b84850382206457887cb12fe26244d08943117e21d477c8281047a0e0c0868eef14e53bd676b8aeb1dea3ccc1eb83ff15420cd43f18f0795e21f2c4c0897f132a268445a88bf06b63c1c103823d05060e0c0278f35821a29ca799caeb1dea3b5c24281c110322bc43e58989128621d477c82811e1208f43e5898712de255c66f4f2997ae36f277ac6f90dee2bc457787cb130226544c98ef507ae10147738af29deb3b5c37c8af10f9626244a188750dee2bbc24281c11dea3be6022804f14e63bc6086812e970f3b5c2fc8a131de22e1c3dd8f2908f601bc77c4f298f6e1bc45098a4b13ae3ca4201840100fa137c365873d15d93cc60278536970f3bc47858aa10de2040c76b85f914263cc423d806f023a013c5c34f319de23c2c55083350de2040c76b85f914261f8c57887cd130225fc4ca89a1116a22fc1c1823d05023c1c0278485035e047a77dcc290fd93bc676b85f914263bec23d806f024206cc77887bb079d3bc677d847b14263b5c2fc806f024206cc59f8aa1023a013c5758ef102062e1e3f18b869e5f26544c987ec9dc703147714f29890a01bc0d781209e4f0afc1e64f03866a0e0a77dcf0915d61a5c7788ed70bf2284c3b0881915e2204c579871f1df6047408f801901321f2c12a898717063c9a77dc04f1df53be609081b3079d3bd657887610f96204c77c871f15e53bc637c8af10dee3c0c5774ed795ce095c52489d51422292c4eb8ed71dea1ab43788f0b18322a8457883351e521f344c08987132a25bc4c988b512da3cac243848905fe0c9c1908aef0ec21e043c1871d0b423bc45398f1f0ff22bca78fc7cd130e25bc4ab87611e5a260c4c289a512da26044ca88b5066a1ffc22284431e3d3cb6125869f0dbd3bc6378804f03aa3bc429b4f2b9496275c1eb8405080610041ad8af300fa081c26f87ed0e3a1b4a794c6f118322bc428887cd130e260c4b7898512da269479482ff064e2bbc3b087810f0615745248a110ffa1ffc12d85a70356110c5a14f298de2306457887cd130226544c18985134a264c78488130ec22bcc3fe865d18ea12140e981d916c3275c5098b6114960f341e78f1b0f721844282809f053a2bb278dcbe10c2617740b84ef595ce292c4eb8aeb1dea3c6c5788df50f9a2bbc4c083270dee265424389931e1b0f5c202840308022bcc03e85b50fda1c743d64df58ec21f344c08987132a25bc4c9896d1e1a2bcc202848705fe37d43c04f1b8f8a1f9637c87e49deb3b5c5738ef515e23c6c7928f0896872d0c0454f258f9a261c4b7895712da26044ca894715d61a5c3b08cdf047a3c9c17f8f250f013c9e575827b040e1ae4792c71f1e413c6e57887cd130e25bc4ab8aeb0d2e1bdc577876119be33b42778f1a964b1f045928f23853e0f3278dcaf10f9a260c4c289a5130226544b98f1a9e43204c5794b618f762d8278dc7ff0ffa0ddc32e8f011e2f1ee43084b618f822d84787c5030c293bfe1a383cc9daf2b9c12b8a13149227545088a4b13ae040c77f86ad0de23c2c550833518322bc478b87cd1302261c4c1897f132a25bc4c289a1116a25b44d288bf07020e0c2228443047a092c76b8a731e1e2bcc78d82ff1e3e0c9c5774f1f8ec21e043c1872704b6022c428898f1e3b21144478ba9043603741af4f1b890e09ec78cc3d7040e0d6a76bc6f1022e013c08a828104fe0c6c111809f003e141476b4f178de230645788f0b15420cd40818f1714e61f344c0898712fe26244ca896f1342250c45a896d117e21d41c1823d1e0e3c6457783270502)) (q (ReplayFast.packedGroup 6 0x2bb2592ca1314962bb43b8876f013d25ce3d487a50b6e16c4137807d013e0a3c168496795e6101424589579a4e1fe2240c7370e7201f21d7c47915e20ebc56b85a3072a29cc1c48aa100de114c12b8a4913aa284452589d70ec21204579840515da195445acb410ff1211614b83cc89031f3c4c18985134a261c4b7896d1302265445a8993066a12022d1c06f08f22bc41d78a131496275c2d18aef064e121c24683d707fe1014201840103b62a84579807d00a60cd43e685b71302261c4ca896f132622d44ab87ed06b63bd438e82070dd61ea413c8aeb0ebe08f435886de8b4711e457883af15ae29244ea8a111496275c4b98aa10f9a26044c38983132a25bc4c2899312da26943b08b2505fe0c843c187810b4621143ff8443088a259a592c47915e21f344c08995132601bc24383d7080a1fbc579497388f22bc40378f0b1bea2baa4a8ce9f0115214616182a2909f13e476e48459d7e2bca421c56f0da101be0378f0889070b9c172837e80df11e457883af15ae01bc1ca8a7307122a843e78983130a26944c3896f12da26044ca88b513260cd4229825714922754508881315e61d84240c7ff08861114240872708fa2ea44218845131a263c42788ad01160c3c2d1878288fb03741fb835c80df11e4578845304ae29244ea8a1100de2b9c3e58981130e260c4ca896f130a264c4b689a50ec2204c5798ec90ffe1ff4221866901162144427898f131a21144558f150e3e2ea45758f0b124a2a82037cf2100de11e457882571492275450889d70ec211f43db87bb12a20bfc241847b079e2d843c0871d0e3e2bac78586cd15423cec1358f1f029a29ca4a8c47915e2372c23e87bb08f201bc57883af1426292c4eb8485079a076c029828305023c941118cfa88fb11e43b08af1075e2b5c5098a4913aa28444eb847d0e3e2bb45758f0b15421f344c08987130626544b78985132625b44d287ff0886111463a895105fe1e0c2d18967811621444c78845175224961fb87ee88fb11e43b08af108fa0bfc5c3447d94263c144b3406f9e4211e449287c7124a1eec3dc87b70ef611e457883af15ae114c12b8a131492275452586fb0ec23c2c55087cd1302261c4c1899512de26144c9896d134a1ffc3fe84430cba120438e8aed0fde0f5c23e82ff090601ba23ec485079a076c0e9829d08fa027c308859b0b261c4a240c7ed0efe12041fb83f50b4a2d5a425c069127e212a492c47915e20ebc56b845304ae29244ea8a11164a2b9c3e58981130e260c4bf899512de26144d0899312e625b44ab89a5124a3b243b087ff0ffa110c334808b109e26344558f150e3e2bac7858aa1066a13e45dc8d0717223b7278ac7ed0f020acc1874f118cc2171c3014f0d8f5e1ada782c3d71df330e43f64b25964a0bfc241847b00df09dc0374b878f022d8668e896a80df11e4578877b075e095c52489d51422275c37d86ad1e162a8478f8a731a6e0534037819301fd2c9623c8af11426372c4b3c4850d1207640ed81d308fa184c78d87c1079d254659284850d12076c23e861290eb0e5c3f3456d8f4a15b43d54479872e206423c87e689031e043f683f5061d11e64eb8a4b072e206423c8af309022b9c1d78ad70dde1bd45758aef09f233b44a98951132a26844c989671e21208e19a810d070636fc304448190320e5c6684479880a1fe42438489059215cc0c7807c875f2e1c1cb8af1072a29cc1c48aa1066a095c2298511075e04343e8897f134222fc1c08a1113aa29244c4894310ea110c22284791dc632c223cc669011621544278965131a221c41e804d025a04bc06e81c8875f2b9c5c3839715e211e441187bb075e2bbc19386f70f9a26044ca89931e1a0f342dc8edb0f5a1c2457643af9dc6095c2888b87072e2bc41ca8389154211e419a87cd1302261c4c1899512de26144a38993116a25b44ab89a51e0a120457586f116c20ebc2454b618f6e0bfc1348f3c875f284c0e981d90ffa19741d78b6089031a5c6768cdf1e82093435b84930901208e5738ee3170e0e5c5788389154211e44118aef064e1bdc19a85b91df21eb2786ca4b13ae3c32780c1d909153be638e87cd1df226044c38983132a25bc4c2899312e6255c4d28f0107ae10143f68af29e03292c4eb848b1e02076436e875517e31a5c575482395ce3b8c12b8511170e0e5c578839514e60e245508479066a284c52489d51422275c3e68981130e260c4c4899512de26144a18993116a25cc4ab89a510ea3cb47828ef91e022fc436e8aeb0d3a1bc43ff8aed06fa2c9478a882315e6070478f82ff09153c161eb840515e61fb438f8aeb0de23caa780c4ef0db23c025f8c69717e233b277cc983130a269463f8f049dc71d7c3b08aef11e70c9c37b8eda904704bc095804d01ae20fc2dac823001512062298a4913aa3d045d586b7042e1e043bf830f0ab622c4266893f11e511e65c38397072a29cc1c48aa1090211e47718aeb0de216d412b8f0908a6204c77c4f158d421cec78a805c9df32bc43e6898712de255c7968983130a26944c08995116a264c19a8a4913aa28445798f1f0ffe0b6478c87271df20c3c4c788ac9e331fac5794f0592fe268445f898712de255c1c186e3020613bc30b4ef98e4e3c722dac76115de1d7c5098a4b13ae2bb435087330e2a0a5c3d3829d0b6a16bc03e809f02be) (q (ReplayFast.packedGroup 6 0x3cee21e88009e6f1aa4799c3490f853cae3c687950e253c962ea86a70f853c860dd81209e3f0d243e181f906d93c761b78375069208d202ac0ab00a93c2638f8b0a9d5f043453b4d4f8d4e1aa400f4cb9832617da636c34b0bae1f0a517c32b05920af438a4a2b8952135c50f4a0f80320d2c5074a2799e21fb2511c02f005a0dd22ffc697048e24c437085ff0705287e38989f70eb9286e38a8a178da227ce0fa89f2942708545dd4a0f81e2282e1b8836f059608d2503c337140708541ad49ff885a11724fdc54d096d27e637687e293ef1c4c161871a93e70afc11949b3867a10b4123837f197211724d7c213175526864098d4e803f27ac00f498f93b6263a4c6c9d7131926164e7898492fb27cc4be497b93de25ea4bcc9e712f125de4e9897692eb271c4ba4971937e25c24b7c9e312dd25964e189649287272c4a1493f93be24fa04fc9bb013d24de4dd8936926726e4499403d805600f2019c9b10065236e01088da932b00bc78448c385d2230a02ac02b00a90146015805080a700ac029404b8146012a024c0a300910136051804c809700d40254049806a0122026c0350099027e4d9809e802f005c04f4015802a027a009c013013d007e513801e931f285c00f498d9426007a4c2ca0b003d25f6517801e92f728ac00f49799446007a4bbca0f003d25d6501801e92e327ec00f496f943e007a4b2c9ff003d250e503801e927f286c00f493793f2007a499c9f7003d025604a801e8127024c00f40438086007a020c041003d00f601e801e806700cc00f48db935e007a04bc097003d00fe01f801e80d3236c034400b91b6002a045c93f011521264b28848905b2594416482992ca20a2413c97d104d22464be889090d325f4434486192fa2182420c97d1081242e4c7890a9147263c451488f931e223a42fc98f10bd22864c688a090cb26344324889930a2222498c9951d5d215e4ca885683e326540f8492d932a24ca466c995119921764d0885c90ab268442a484d93422132473c9a11261030e47380c291a3239c468487791ce21da475c943126d23a64a1892c894b25bc25247b592f61ed2445c9790f6922264ba87b490bb25c43da485b92ee1ed2252c8eb0949215e47484a483e3222c0f84855911207c2061c85d0185213642d80c28117215c045484990aa022a034c84d00d1211e4238068905b2124034400b905a002a414c8290015209e413800a97231a5c6364b35806e2e424abc039166902b605689569b4b17846d24e378bc238da69fc8111a7d207e013881e980f1a5c60345a38d42168a78cc39b1ded32163778c849e2b0e6c7834113806e044a189c0a706250c460538310862b029c18a41c9814a07220e3c0a5038d039e01280e6861f029c187421d804e087210cc0270431086e013821a89ff00ec27f44cf8052133a266c0290999169e05485a68097008c0254049804601222d4c0a90b510136011804c81cb00940724f0b8dda3062784c2bf1e6511363e2844c9e0b203479f4ee3871a2f2a461c0af11853a6e1c48f0a9a23010c6884d478062351a6a2c0311a89355601f8d548a1f010c287450b8086142a286c0430a191426021850889d300c42744055807a01522ddc0b10b7503ee01680fa81fb00b407e40ff805a03fa195c0af06550ca60578328865f02bc1974331815e0cc20eec0ad03b9014601e805080a700f40294b9b80862e6a08dc03f0235047e01f811e823b00fc08e42538082094a090c03f0241139601884e4820300b4080432d815e0cb211dc02f04750946020825084ab010412a44eb806213aa273c03109cd13b601884ec847300bc11c4235805e08d211bc02f046d08ce01782329a4f00b479d4b578ac63a6a211c031084525b637787e2903f1a5c34e869f0016086c40f898d1119230e15e832c917f01ec214406f80de230c5788b5707122a841ca8a7308de25b45098a4b088e112404f8575085616c445f4b5791862bc44b68d2716ad25b6461896c9c93152c38c49498b5614c2461c3971186251e40b86f50fcd230e40c894700de2bbc3b087c515ce284c52584470892027c2ba842b1492275450887ff134a26144a488c312ea3b8c55083351c913b8e1cb8f0b17962bac10386971e821ae24c1ce130ffd255639a8aec928f2554693806f1426292c2238449013e15d421585b11e0a2bc45ab8395071229cc55088bf98260cd41938a4913aa28443af8ee30f561ea43e68ad70dd61c744c0898312fe2bac4ca898513421a5c4a389a5117e1adc400837f070212f40d4810516692d5e5098a4b00de111c224809f0b620c9c2158f091826292c4eb875f16ae1ea2784c40303b2123a782c3971dd53bd639a87f89d3f16742c787aa9beb1e942c887ac92ab2bbc4aa896d92da2bc2683c42b182525b6037842b1a0d2556693839712aa1f9456b49559a4e0e5c7748aeb1e821a5c037876108561ffc4d289a7130a25bc4a4895512da1adc67685130efd349e037842b10322bc440d8d07982a2bba67dc04f0a692ee62a5859e9753110c3ff4b87809e0532592c35b116f261445b49938cc22ba24b9c28f05f9259e26a84b68b471cf438985630d9511e60db83ce875f171c573406f80de292c4eb83af15de0c9c4b3847915e21f3c4c08995132631d42d183af15de0c9c0378a131496275c24581d903a62c944b98b578902) (ReplayFast.packedGroup 6 0x3f348778ad321e71f34806897ea1df10bc7d08fad10013f3658c8fcd15a143ae12d85850a41406e877843d0ec21ffc4d289ab196e20e48754caf90a6406c6574fb79f6e0f64878c8e111be237445b88cd17f60f8474c8bcd87662f341d850ef866e2c645128a5d15a210bc1ec90ef0f9a26044bf898b199623345fd883906ba0ecc1d88bf50ffe117c0be81a505c2422a877cb1915a20f6419b87cd1302332c6b2864f15dd43b64098b1b212625fc83bcbfb1fad32be59788a3195a0f8419b85bf1fe632bc42e8da9066e0d6406d826102b607b483b50eb8f9e3ede56983d91f6d43a627c90e78dba1ebc30150e58ed20c0c73b50e387d21fba870c43d219d437e39390dd86121e1286dc3e721b31c9c3f650d785b60b9413150d585721fb2869c3e70fd94346131826105620c4a73bce770ffd433e3ff89a51baa267a866c43d1829432e1238f66a1931a7c12086dea18f12a42b184e69a5f1bb42708d2f0d9d43164208846a187429428c50c18d42210c35086d10d9a1e343748b2709c942fe2e085e8a15f13c485750bd816a044a85dc2d904c5422e84581c6979b2fd43ff820b034a0b845e650b998f2230285bc6cd0da21bb427250b599e238a2859ccf106b9367e3b584f71b3e3412858c4e10bed42be2e48602a15b332c81150ab98f2408a854c3090e4e1e02853c9610e59429662c88fca14716fc3014d839b060f845ac50a1885e3e861ec8fa0a13f1a5c444509d885e200284dc7330d954266368909793e61c6284ac19b0701424e3e78b1ca1231aa43e1508f808e147a846c1b701a5422e4248886a11314e43895087830a031c07d5085887a420e12387cd168e3d9a657c33706ba0ecc1d880db034a32ba840c20b06bd41fe39d86d09b070cdc1f18d82a0fb41e41d8507b971a1b8a83cc2850e2941de14483b8855f0f9c3f682af076141d6220843f165d41ce21e8da2a0e31cac4d74f9b867a3e6a837c3b1076a0d140ad4c51848e314251dca3b0026005c00a8974a0db166c3bb506b8ba217da834cc291001419e3b08aeea0cb068405e815aa0c713e44cf506185be0a2282fc8b7119d2e4e5c9835ca0bb00544b2505b802a25ea82cc7cf14513e267c480e6a0af078c1558288a0ab1a843685053804a008c000812ca0a31384369504f8a462912826ce9907c2412e1058b4ca09321fc0ad504797ea41164d1904398f238a2820c0e306c12dae2e28b6aa07f337c81ecb8d10b540ee34b8dd0994f19a465350398b0e180a81bc66917c6341281ac289076d12fe4a884bf165d40ce3b08aaaa063037c0984d419a821fe2817c697175940b605a8380897f35ec25f85b4a057242c5974825a052217435d8343104940a634d86990b69404e2c485bf0cd6217434d86992025409e2e185c50b69409635086cc9f4f091c7d387fea04723044d18381100240860818c60a03f21744a286b8a03b13242f6501b9082012a80cc0a3014e099280bc4c90bd21ebc5d6501585b60b9412e4499893224c2809c829104e21fc429815b05c20ee225fc5c3097e17a27bbc38109063ddc08950118bd21a5425c86d0a01f16f442e500d97f63cf2805c0e11d19402637687dca00f1b44802c6a113cd400e4ed8ffd137d400608983809fff29e457b8ffd873233427fdc9e30e76279a143c28706b93fe62df86049fef04345344ff58b7e22227f9c33707c63fc6071835c9fdf005c00980409fdb011c1314d579aae25fa7f5c6a10e7e1b427f4c0470a453f2e10a86971bde1db47e54fe7842a2e4c74c4fe5842a1af27f1c761163532be1708cae9a9b19243258d4c9fc3091c6e34fdf8d3a3f7634f8b329fb70bfc3c143e1866e0f827ecc35f0bcf1ebc2f386ba9faf1d8459e4c6798ce281a7eac73106bd3f4e2e185c510413f4632e810319813f3e2e788269f9b10bc6544fcb8d762cbc2af8b589f931cbc03489629f8f1f143ee4fc5842a37c66678ccb0d7637c41af4fc38b9a24c27e0c24504822cca7dfc2071af93ef66168f3a9f771b3c36582cd04653ee63a287a29f6f2a5c7d08b1887c30f847dac21106b53ece76087510d421fe416582c10da21c5438c84db0b2e352a7d8c8e913523cea7d7cbd70ff93eb641c89aa9f573cec7d4c43d048e3e9e6388f669f4b1b9c3664fa3887a2df27d0c30d08b93e7e1cc87e69f3b218443e4f9b887a0e027ccc9a30ff93e5e3e78b069f2b110421f8b5a9f2727bc5318f8716293e467c38b029f1f26947c6c33d11113e2e0ab8b4c9f1321844234f878cb2195c6a6cb411a993e1619a89309f07294c00b8013002a24fa7c0c8b3140d23b618689b2893f127c2f585e901b6144c2ad88ec9eff23241bf4f7d867a24c27bdc33712613de61cc87e091db133c476869f10413dde43488529eeb24c44d14f7393463cea7b8c4cb0bd13dbe34b8de09edb14ec413890c9ed71a5c4984c93930e091c6494f69921614ea503c3d9140d3d9e19e837e9ecb0a4438b4f638b1e166429a4f619e8e12c430a4f5f853e3b427aec0f908260dba7adc10d0c113d660db81709eaf011c1324f558eaa01f427186d09ea70bd417c82049ea33cec5604f4f853e120438a4f4d89021c4a7a5c09d0b2a3d2638d89f705413d1e021803f0c293d160dd811e9e873cec55e4f418b32143a79fc09b0b32046c30a4f3d9e76328c5584f099e122c4a75ac02f1d69))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c6fe514d96b244d28a5c7610d2e1c7c3bf851322931adc8a3cb8313321faa8a2c7610e3e0b8c16c8cdf1c221e028a1cb4510ba0e041bf869d020a45060848956a27f0f9489ec35d227730842f5513987162f2a89bc1b3023544d62c2913383562cba898c38105c60e0a278c5c909e2181a897c0d706760d72648c5f7032a32425d3cf5d174d3d263df8f48a25b005400b803ea257076c0a651298cca3412893c615224b1664688504f8152028c82751238cc22bda890c3250915447e2e08620a23b031407d511b864a1ea20f7c1ef13062a547d5c43d1f55446682b83b0a08f03845c94faba086395e4d18cbe979b1d9c27a8e5683cf079c10d498383de3eac5e6843d1306411a715c2071c55260e3b089832219411e1f28337208e38a44cb8991116e246c5f98bfb17760f841d883b3195e082c0d282891152022c01b8380a14f0384096504d90323de25e6cfab087a2f32822c0db20992f3652e8a2507ca0cdc7148997132222dc5f98bfb17760f845e6500190ee24ba7e6c71f0efd3ea63e7904313012f2642590a6936710f48228800904b2644473861e855723444ce41ef904a26cc54c8a9503de0aaa51bc5ed10cb30c444541ef93fa28d419b8a37150e18fc21783d9151e199433386610c9e2a2c2e088651166332c5f98bfb10ba237c1d88caf03de1174597830b179121961ec842f13fa28d419b835d1fe6038406d886512363ddc1c087ff022626ac435883910920c1422e4865885e23844d2845f195e422a155ca37150e0f6421783371002268c46683b3135620e44d2891b116e0d7422f82ab02f202dc0cc864f151603840e3888110ca4002155ca37150e0f6421783371002268c46683b30762269445b89fd06ba3a6405b82ab0c9e2a2c2df881f111128de40589c3146e3edc54949df8b7e2a2a4d9c825066e3eac7e689b3145a299458d8ad5085e0f644ef49b39f5226ca83bd077116526ce56883d9085e297451283370c7e2c143328667136622cc6658bf317f6237c1d883b30ffe117430e82e1060e217459781ef179126ce1ec8a5d13d2289419b8e9906ba082c3278aef0b82036c4d9824706023d9c59788c10b6a1a744984fcd9f9a3ea458d51178bee444e32691118a4a442e25384e69f9b3ea47e6501d81c24072884c1a910b321643364fa99f523f5a7e6c8191f9943ee7ba87fea1d3375449490e8a1e3193427350ed984217b2872c8191006106273cc8191cf21bb43ee87b71d6a19544d04fcd94be27ac7db8b12904b209454b8a951f9a2a1c2178c149f9b209454c8a931026270c51b8fb78caa44227d0c0d50bd9209641283371f6d277e8788fa0904b20948768fcd13be424c81ac97f20272d147c8c43d2195277e88589df0c9e2bc487d8b0f162a2b8c264833714c228a453189ef13da19746a68b070cce17043b086651f2222e44598b8317e62fec42e90f71fca32bc3ff869b0e462cbc7ca88a307c6054c81a4f91842a298451489ed066e0d7c7c880e1165e41d453f90e503b616843494f91842a0cdc1f08ff306be2d6406d90f720522d565c1885a93bf277c3e689871916404c80c897f17f626043278b55167a1f344c08ccb0c9e261c6459117203225fc5fd8caf07c20cdc5f48c1b199e162488886671f22444a88bc0350072287488ac21504c1444e3e68987191640644c08ccb07c20cdc5f48ccf15d628447f38b2f07c62d6439084c71fc9444632791110c7e445c58051118c7e2ba25aac33719962fa46678a0d15ba2b5c10a90f706be179c5aa8930a02701b43e6897f17f632bc4c08ccb07c2306c809510d8152029c3c150138c9e0cdc5f48419221a2b7c5108a5915da19943338f919fe624f2657c43f190f1da43ff4a538e9e321a4efd11114a61f344c38c8b203219844c08ccb066e2fa44bf8bfb119a26c44f189df042a3f9c322835f07c6275c21e80db20261ffa529d1110cc2294c6578f91222618fc5815019a032085452a51138cc2294c3e689811836333c8899115222f085480b51159a9a2c02889cd4d15d13e463228f90995f19843e6898119960cdc5068a4515b62b74322821515ae0d7c0708caea2231984887d10d14a718fc529510d88322c0c4f38d42a2173ef457190fb161e08545308a2913da3e4c5788f3b134a375c45b90f716aa2eb287ec4c50a31106620c86a10e7600bc01886d0a037193c4eb4fcd96322c6c57087cd1302333c60d90fd161a0854327901715dd2d5634c869b16a920964128fcd16362b54849842f196a3e827e6d01b1f9920968768825219a27bc5318b1d0caa442458a50fb94c627bc87d5109916a105c75f51078c7e277a882c03b006e181a657c6610cd219ac3e68981199625fc5fd89871916233460d843d0ffe1da4657510392a2440641e804a904b2c6458d8c3713d228942298511066e333c66583e10c9e2bbc87e8b0d042a0d7c3e680e10bce036c4c3897f104a322c41f88ad009643fe132826105ae0c4a87ec9eb14be106458950fb88322c5287cc5a700d2245a820c33707c641025aac33707c23fcc1af8b551af543de26587211fc910665ed8419134143be0e9848aa1db0cdc8768fb79f9a43bc8668a2914c22b4c2178fb6927b2124597893d0cda17045ac90f5898a17a2877c3371632289452e8ad1085e0f643e6898112fe332c4668bfb07c22f346be4fcd874e) (ReplayFast.packedGroup 6 0x3c0088a0312fa463c3df8075005e400c8d551bfa3221fe2876c4c9175a0d7c3d790eca3471fe48cdc73513cd400e80189d3231e275c264800d001e0044501897d0666466c34b91a312e203848d2d1a50d6e1c743fc83d7236724842f851a5929a30c42f851a38f7646861cd87e0a337400c4e9918f13ae1324006800f0022280c4be896523362534618863f217e24fa8cdc21509920ccc7f28bad0e3a1ebc3fc83d72349400e006800f0022280c4be83330dda1be437989e312ca007c10a9003129e37bc38e87f907ae0d6c8c888b9048e273c645830d04b9400e6dc918f13ae17e4199889f117a0d7c0709003139e0c34696c24704b9280e008800f001a280c69689770dda1bcc5da89e29a5b466c4f18d2d0022003c0068815176934b66dc918f13ae466c4f18a030bf21eec1998011001e00343f091a107de261480180e11a5946868c789d72336278c501833323460044007800d003e463c4eb919b13c613242888a030dfe3a441cd894d12e230c407091a0a3371444501918f0f7e00440078075001a00bc85b86ef0dce1c744b2801f2366466c6dc87bb0f8200447fe8f3f9e7e184c3078d550136142279fc7bb0f8200440068f3f0cee14246aa8614a3370044007800d233625928d9c8192337273c1f79001861a3b563b08ed49a5b0044007800d099217c448f8923170622f41af821513861bd4748801e976b2d2400f4a038f7e3ad44f1918f13ae1eec199803100560044007800d140614cc3f184ef0d2e34b407089bf07360e644b289cf042a0fbc1238bb506b534b634b8011001e00348008d2d12c940061998397139e0fbc1ae88b7132e466a501c7bf1d6a278c8c789d713a6132450188bb186240048d0d18f0be2275a800ca03116e265c8c789d70f7603844df87e307323c868cd89ce94071efc75a89e3231e275c3dd83330022003c0068f2101c226fc3f183990736273c4b283ef14053c866dc83330022003c006835d07de31cc4c24db98f760ccc008800f001a276c8c789d7234225d479089712002278c6dc89eb102a1f740708011001e003437a8965042a44ec1af5001801e003400891a112ea463c4eb8f2112e203844ed85bf0f7e00c401786cf0dda1bbc4e98965008e13e40868d89200204b289dc0e10b7e44ea513ca2706b946b64cb87ec9b730034008800f1b722d244be4f21801e003400891a112ea463c4eb8db912fa1eec199802d005601d48e28399139e0fbc8d687dd238e007c8df81c1028a3c840908693013616ec80491b2a38f1b9c8d189e2a37f4714007800d002246844ba8db912fa0e644e783ef073625948c783330f7e01d4017830d08ca238446f88b718f20d6c10a91bea35b003c0068011234225d46dc897d238a0e644e783ef073625943df88150fb6007c75a843513c61c7c8d651c5801a00b401591c3829a47060a481d1024146e68dc81eea34336e4016802b238226fc8d08393225547064ed83471396463c4eb800d001e00446dc897d066601cc038810d2382206440a89cf084a007c21e83df14460e041c8891b12ca23844ffc30d13fd470619989db021a0d1c4e591b1071a273c216838111920044007800d072225943dd85bf0f6a1f7434b89e30dda11644e951bf93c633e485b51bd89f246ee44588e91b1146e637791b39692278a6d6c5bf01c236b46de51ad842a0c348ab88e108b940fe3308ca29b73202c4ed87bb0022003c006864f13ae46b44f18db912ee1f7437986f9003e25942df86970666091c81f4db9a366276c32789d70b7e0034008800f0c7e24fc8d689e3099217a448c8bfb0cc236e44df8399236f328c4e751b58cc22dd28d6c7bf235946ce40591b18f761f828d5d1ab13c536e62df84c91b7217a28d7c931124e36f28d6c01100ea00bc8d5c6ad1ff642da8d4c24712c9469e370810b1f8146961ad8c210bd1468e008800f001a1bd437989652076274a8d0c07300e20d1c1c984251445467e265919d89862d328cdc011001e00346468943068e359c4ba51998e3a1c7c8cbc6d113c5465642e8990a327271c1a38942a323003c0068415080a0d428c7c7c11d51463639f873d00f9462e123869d0706043c413518981ee0dba8c3c07900ee1d6a8c2c607230738ec3704459848e043427c80471b1224ac4978c8b10ee2324131812f08b20e128c0c6f30a6d429627c80471b124294290517f89f613f4599517d8836107403e4baf8ff2106c20e8bae9a271fe436681951a2545ee48c8923168a21dc1c08457025545e6216916f070145ae165916aa2ef16fc07089210bd945d62dc8534a2e7129c2875171932e375c35b516f92622302465c33511960d6a8b6c75f0f4945ae0c38428a2d306241e9516787022dc65b888c0a2cb1eec1e783d5058210a28b1c3cf05820f52632c6971bde091c632516187be23b2622c10d1889457e65583d305e621428aec22f0d99456e21a8335188a2ce28accdb3199e25a28abcdd7116e455635c91538f620d6a8a8c4c90b822d565aa86b6a29f08bc39f873d06da0dc40c8807c921324b449886210c4a128c33285591211453634d833911112d2e1078b4aa28b0fd439587ec9bfb1a6c19c893096932d2438f8dfd2289452e01d914ca28b1d848a787fd0b0a452c01d87ff228a06ac34b871f221a1dfc4a88911229216142ad85a6a29f1c7c634514ba296)) (q (ReplayFast.packedGroup 6 0x3c00691cf131620e40f4801f0616464c22e47f38022003c0068443086a10f4222898512860d1c4ba87f3231e26323f9c011001e00348e789811996333c4bf919903d2007c3df89b9136200c401787f30ece2cbc4a8919123bb278c7fd86d0a3230044007800d236e07a400f8333137226c401091dd20521c8c390885d1af6409c071820f06bd1fce8cc91910fe6204c3fc47f38022003c00691cf12fe2fec3fe91992322261c73a8981199e07a400f89b913621c743f9877f0af62cbc8ee89e793c62f6c4f351df8b8235b28eed1b7066626c401091dea3b70044007800d239e25fc5fd91990f7e19744bc91dd0fe6476c6f18712a3bf40a442e86b9041e409a8eec65d239e25fc5fd88010022003c006919903d2007c8e7897f12f2477439d89e30e3a260466791b7066626e44d88021088610f42228943068e25d48ef8767165e214c814885d0d721adc24b820f104d477e32e8ed9239d4776008800f001a19748e7897f17f625e48cc87bf0ff246448ed89cf0e2610d43af8804a3b7004403a85950c56153a8c9c011001e00341ed83eb232546660068011001e46628ebc445165d2f363348bcca36f475c08289bf001a0044007810f131e040c3dd87c1005a00ac8e7897f17f6051430981db0cba46da8ebd1cf06660044007800d12fe2d141c089811836463c4eb843d12860d1c5b58974a33346644be51d38c26263a8ccd1cf130231e43f58011001e00340f4801f0f7e3ad6018802f233107a6008800f001a07a475a880f12f93c8610b83eb06b53ad68e7898118f207a440d8f209cf7110c24187fe944726e4010875f0ffe1ff4221914b19d5280e14e871487430044007800d0b8e16fc49f8645131907a63df8031005e475c0f48eb5139e0044007800d239e25fc5a28bfb130e240c4c08c79199e0ccc4dc89b1074210d41c0837f14060d1c4e58f3d167a2fd40d48483165e288c4c6864f191a25f2511cb4506fe0044007800d235226e44d88011001e0084006838f12e2092c8139142940739ec75a89cf03d20044007800d140625d41cf8a2304ea1bdc4eb89d309921a5c35b871d0f52168428c86db23a50e860f48eb5139e473c4bf8b4523b6262c41c8bfb066600ac017843507020dfc12389c304fa0bfc23181c102060044007800d14061eec3e0802d005605144b883a1021a0d1c4c786130cba3cf28edc333047a476621a837e9cf7473c75a89cf0ebe39ec4bf51d389de2d145fd8011001e00343dd83330f8210d41c08805020619743008619131d466e63c91bf0fd53ad6008800f001a07a419989b9136201c40108075239e26046678c1b18f2332c8c789d72336278c75a897d0cb61fac3f782bb0e5246fc2df898f0cde474c35a85f103020d646bd89c71fa60e241068964a3a70034008800f0b7e263c3d781e90f760ccc3e08bad0bce25dc1af85b9138e1a4c309838b03a635528dfcc1b12621abc2f4519b8f7e00c4008800f001a00bc368871d0e8a1fac4be4eb5a33646fa0f4c011001e00343e081e91d522632511c011001e0034501897b0f9e260463c8d670c9e25f20f4c00f001a004451191cf130e2e344c08ccf0f7e00ac0178eb503d21bac19386f713c609e44e9823d09921a5c36f86b712f21d7c38e871505e209520f4c00f001a00440f48975239e260466583330f7e00c4017896523a60f5c1ad821523af278c36891d58e66279a8e9c00f001a00440f489751446473c4c0898719163ad44b291d31312330c6658333091e07048ea897101c234ec1af8977042a1ba44f151d59446003c006801103d225d48e78981130e322c75a896523a2474e6658c1b199e0ccc3df89b10062008401782ff0f321b444f1821506be099407080db0bce24c4814883f202e012a75ac00f001a00440f489751446473c4c08ccb06661efc016802b1d6a278c8e68965042a0d7c070912b137d47460ed848ea39b00ac01791cca39f0044007800d1406468e3e5897a94470044007800d03d225d44e78a2307ae0fbc8d1897ca1e708546d34c2b8372050a511c00f001a00440f48975139e0044007800d140625ec1999047137e0044007800d140625ec199802d005610d43e7897f13162d1441c838108be040c0e0814283d301cc03883471446272c1eb8c2b239e273c21290f30c9e275c008800f001a280c4bd8333137226c401087cf130225fc4c58c1b119a2fec5a28839174a0ec43ff8bf51ece0e0422f845d034a0b840f480bd02ee0aa425f51cf8022003c0068a0312f6288c1eb841518fa25f28e6c327050543ce008800f001a280c879897a98570d1c21e89ca9407280c4e387bb0022003c0068c2b130a36e640c8cd89857280c4e38db914460d1c3dd807300e2114c6158424a3973f4c44682189e7f1a5c1238f67118223146678c8b12062e3435b82630a461b7c38e82ff0b4238fa6dcd1cb0fb6280c4e38011001e00341c98db9003e280c4e3838d139e0044007800d0722259418691cb068e272c216839312e20ccc123837f118a322c5c68263008e25dc3768cdf13c536e66dc87bb0f8200447528f3ea397280c4e3834713960e344e7842d1b721eec19987c10f7e0044007800d1d6a1f744f1880b102a25f400f83df0e3e400e797902294070044007800d140625f44059002a3931a6434d8820a0071eec80187dca1db08548765003801a) (ReplayFast.packedGroup 6 0x1b3c4ed86ef09f225941238822a00f00c401786ed1ff71b3c7f2c7b70fb9179e16f918f13dd145e007800d002200bc1d682df13de3b8c4ba83350a2e253c45e85e712ca08541af80e11fc9179e008800f001a0e5c2f38bb48a2f0b7c4f785171fcb463c4df48d9902e1bcc3f34517801e0034008802f075a0b7c4f78ee30a2e25d2450c8190fcd145e5a489eb0a2e270c1cb85e78dea473228bcb4913d61a5c070803100560044007800d042a2edc5d684ef12ee1bcc29942df875a07a4016802f05be271c1ff837285bf0eb4008800f001a0b7c4b2851713c6179c4be87cd130231e40188011001e003401788a091a71c743f545e78022003c00689650a2e278c7fd8031005e401a28bc3a70022003c00685e712fa101446c891111a60034007801112fa085419a84530f9a26044c3897f199e332c73a8c8b17f60d7c1ad818107f6019c15982bb04ca3f944bc8011001e00344098ef5003e1e1412d85170b4d2366006800f002225f410a8335136200843e6898119960d7c1ad88d921e61a6c34c882101b6406a46cc181001a003c008897d08a626e4010871d05760fec46c884b0e4227ac40887f88bcf085419a83a708a626e401087cd1302261c4bf898b199e31e46658c8b17f62d148a2835f06b60fdc8df8b591af6211c456887911e247b42f380e101ae056488387af21e61aec38f8497099a3d5c76b8312a3db11141c091eb835220028dfc7290fd5179e10a83350f9a2604665835b07ee0d7c1d388790bce242605b81588bcf1f344c08c79228a008419a8ccb06b60fdc4dc87eb0e52211c430835f199e24242f391be921326e4008800f004200344c680e7017624248eac63b127d441e19a89b1004224c46fe86991042041406b80c2a1b30fd486c500f888a04241c04a238f9e371430342dfa01e0eb41d3802b0022003c006802f14460c9c40d82df12ee1bdc13e8edb05f20952511c0310022003c006802f003e387c4f187cd130231e4450c7eb12f21c7482a42df85be278c8ea910685bf0cd44dc80210f9a26044c3897f199e31e46658903171a2fec5a287ef0fd645141fb871d0e5235ec5ac8a230f52168434b893105be0d7c10786b50a3226e44d8802109ee13cc41080bf070244c48eb42df8d2e22845a283351362008405d83590d7612f4410824b10aa0dfc16f828aa20f00c401786eb0da5403e008800f001a403c4b8800d001e0044883897ca3d30fec8e7c82d11ad441e008800f001a18fc49f864f23be275a807c395239d0eb64e5900f220e0eb44df8011001e00344bd8c4f03b610f419e802d00560e040818144875b0044007800d12fa0eb480d51918cc2231c4748dbc875b0034007801112fa25ec8c88975087a0cf4018802f01c2313c1bf91e9075a278c3a286d30dd646a28f4c011001e00344bd843d182a007a1d6c3ad047a00ac017821513860c9c13e86f70fa2274c4c084c919fd441e006800f0022403c883897ca3b7174475451d38d2e2de2883c9cb067a441c007800d002246444ba901b231e25c407090e5111630c461d50e5801e0034008897921ca1a5c4f1518f8732473a883d01b0b82441a807c9cb201e271c8e9918f13dd474e80789c7087a0cf44dc89b10f9e26044bf8c79119a2fec5a287ff1e762fd41c0837f090606a404588a9067a10f415781e9005a0044007800d005e0dc41b9838907ae25941d8823f0511403e008800f001a403c7d4897aa37304340709166a01f206421e833d0022003c00691b9072e25944c18011001e00341cb8965073225c419e900f0022003c006896510320d4c19e803118e61f744ed87b7021a3eec1c089e3238f23046658a12a01f0f94018802d0022003c00686e7238e278c4c68a130bee1a5c80788b2a3730f94018802d0022003c00687e72372471c4c685f70f721f828dcc011001e00348dc801ea39f00b4015912aa36f0dc42338372a33323241c14e53821a394c6de51938b82464a8cbc82d11ae0fe28c9c0e1227d463e0f4802d005e463a64ac247192a1f328c8c1e9005a00bc20a8372a31f0e341b84ebd87fe0f326c8c2ef065530ee008800f001a18fc49f87f38b8217aa0f4d1db06660044007800d239e25fc5a287f30702040c3dd87c123a6003c008800d03d2261419991cf12fe2d143f98381021a26fc081802d0056076c0a241e986660044007800d239e25fc5a287f30702040c8ed898b1072260460d918f13ae07a461d91e523c2263a1d0c46302fe11720f4c3330022003c00681e9003e473c4c38e7512fe2d141d08ebd23b61fcc1c09193231e275c4c08ccf23321efc4dc89b1006200bc8c8877f23d22cbc8ee9191236e26c401090291b214646008800f001a07a400f87bf006200bc38e8721232d30ee1998011001e00340f4801f239e261c73a897f168a0e8475e91db0fe60e048c99191137226c40108d7b12a247a48e7897f0fe630ea8f4c011001e00340f48767003d3af618284830f050e868e7897f168a0ccc3f9837f049a476c1998011001e00348e7897f168a1fcc1c081030f761f048e991db0666473c4bf8b450fe60e048c9918f13ae46444c5883918b2260460d9199137226c401083a123ca479c6bd89510af63af28f3c55b1b5d47968f1845f02fa36a28f1c1811b5147863dd87c10c25464e08187bb0f820044007800d0222474a8c8c7f30022))) (q (q (ReplayFast.packedGroup 6 0x44007800d0056238465b91a31a020dfa015c37f005634044f7402b87020dfc6da810300e2271c16f89cf03d200b40158011001e0034017837307ae117c22e81c103363b5c0a287d312e2260408681251836263c8ed89d70fe643926dac011001e00344d28cb72346340603889c703d200b4008800f001a00bc1b883912351272e1f58fb4937f0fac1ad89bb85621172061c0db01850eb62c286dc813f01d446f407185be273c006800f002201c44be83ef075a26fc6808335137226c4016802b086a47bc1c08103028a070422f88e111ba22dc5fd835d0ffe2fd48f680b51eed01d663c8d6680e71ed41238f7e80e301c432e82df139e10d41d689bf066a00b40158ca3134a246c1c081030d060512038c2df139e10d41d689bf001a00440078335005a00ac038880b12f61f344bf8b450702040c347814480e30b7c4e78435075a26fc0068011001e34044c78335005a00ac03887b90f8a25ec3e6898712fe262c5c68b4510720e044bc8103028a18440e084ef08be0f5c3fc8bdb0e6a278c676801e80e30b7c4e78435075a26fc0068011001e34044c7833500e2040c1c088c511922e344c580730c1e13bc8d181e90022003c00687e107361f0c4b286951b2901ce19a82df139e10d40388103070223043de85bd12621a5c018802f23b901c603883ad137e406c0068011001e34044c7802d005605140a48be10c26185c0e887bd0b7a13bc03a809f0b1a14144e982df139e10d41d689bf00e60044007800d1376259419482471d861d844f58db512f126ee008800f001a0e6c4bd8e5f182a13244f589e30dd63ee203ac00d0022003c16f89cf086a0eb44df8d01131e0cd403a809d0a9e26ec4bd87cd130225fc4988bfb168a1ffc36b837e93770274008800f001a0e6c4b289bb1306250c4bc829d0e3526ee752850880e30b7c4e78435075a26fc0068011001e34044c781e900e200b4015875f1d0e05145f08617137607040e881710b36027c17a87ff07aa26ac4e588391b013a1e16f8335139e10d40818381123626947434b9b85f6113a4ddc9bb005a00ac0a2861703a22e6a680c011001e0034800833505be273c21a8d0112fa47bc8e2837ea3df0fbc8e6cc7711814716008800f001a0eb44df85f9238a0e6c8d451ab87de10d419a89a51356469645b891b10720d6c1bf825922ed45ee33090691acd340616f89cf086a0044007800d075a26fc80085f9238a0e6c4b28d0113ae16fc19a8075005e091c1bf88c112621a5434b91aaa2ef0fbc22e504b8422412a7f8c3ed1fe113d633484f50c054006008800f001a25ec68089d70b7e17e41d689bf066a26e44d8802d0056008400687cf130225fc4c58ccb168a316441c917b22ee05140818121200244c41c18607032e0f5c1ae835b01b607848bf517785be273c008800f001a07046c09177128536062168d80a2ef070416f89cf234a0f5c8bb51a5875a26fc0e881e900e200348d2918f079d469616f81e900e2003422782f307a6463e31f8170a2f70b7c4e787cf131620e44bf8b45075a26fc1a9807300e200b40158011001e00344be842907de40040a281c122ef10d422f50018bf20cd416f89cf03d20044007800d020604840d98381037210b41e789429a030044007800d0bca406c4be8ea9075a26fc2fc91c505be273c1f7833500620044007800d005e1ef471889ef1a020d6c1cd8965042a278c36886cf0dce1c74800801ea20f130c41350e5937226c461dc80117ea21621d6c011001e00341d6897b1876275c07090e5127e17046b450e5801a003c00882df139e0cd41d6897b1876275c872863f12f943961f7904698770044007800d23aa30ec008800f001a0eb44bd82df1b82273a61dc011001e003433091db131d0eb619a83ad13b6439480d8921075a276c872901b01c2043419a82df139e45ec61d4d8b81c216fc8bb835d116622ec62c8cc31b15439616f89cf001a003c008897d075a276c803c10d17cd401637a839c924303844908d76875b476c1d689d69cbb10d48114d718fc21f74377839c875b0b7c4e7800d001e00441d6897d13cf0fbc19a887181c20d7441dc8b70a2f265c6b343ad8f8a048c19a82df06a6202c80d87e10fba03841ce86ef0df2278c4e984c90d2e469216fc011001e003401783ad05be27bc7718975066a145c4be8405101a406c31f918f127e25c42e080e10bce263c3e287e121ca0e5c42e896511660d7c10a89e68bcf170472e8d768a2f003c0068011005e0eb416f89ef1dc625d428b898d066a114c4d88031005a00440078021001a463c40c85f70c7625c42de87b90ba224fc3f087dd13b619841cb810d12ca179c4e980471b7a249c4978ccb125a24c443b88c908fa188430f812d025e403c1c184a3016e072411f883a8bcf00b40178d2f13c60044007800d0de62ed228bc00f001a004401783ad05be27bc77189750fd20cd428b89e30bce25c40708819200e274c438865d1ae21bbc4b28047048e3634081810d131e1f1403880751aa2184a6c6c12d1b1a0e0a6b8c819200e1794008802f200a2e7a438c819200e274c008800f001a441c642896510e231cc4ed8823848e13e441148718022003c0069107190a259402383350dce007c3b082470ffa26944388899116e246c69d826306ba0dfc0e082ff1ae1441e0188011001e003401787b70f8a) (ReplayFast.packedGroup 6 0x33bc3f9525187be1fb28f8c7c10bba439e07e8372a1030fc422e4e418af616243bf4e21886a2e026eec04d0261346e2648c0294cf12c42844a5f8962143a52dc2b508b9295e0b683d29497095413c4a478e3e4522038c07108bd28fe25684ea93eb13248a449b7895a139a301cccf124d02c649880af91822e02055c5c71eea26e2050c3392101024625c86ca811f12e468d87ea811b052c0a680c5024101ae05880ab011a1f2c4c3897f171a2fec62c806b0122291c0478a4b0b7e180c27785350dd2388452f409198b22fec4fa80b1015e02844db84f91ade182487387af0b9617243af87610ed620043708a5f14b6069c3998fc11c821e9a047c5f91bba1ba42708a5f147e1d84873408d8f9625fc5d98bfb011a023c04886611f0618ec52585bf0c7e299c334866b13ea02844db87cb1cbe260425c8c1b18f228fc2f587eb0fde06042af82bb16b22cbc3b686e305c61ffa035c06b14ad3a2635d87b106bd01ae3e58e8914ce2d244c08c79183617e405880ab014226dc048806b0fd618ec38e8a4b14b616fc2f585e923e212e4264875f148e494429852538a6a45cc29b52518a1e12c42578712a49f1cf426c87130b3612da926c3270f49492e2058efea493064c6a39247803603f2922c29f0e3148f61b8836d032248f2921c34706da4906203840900f948fe1a486a506e20db436686cf032215c491ec2cf00f92d763548707059a2d74768523b853a0f3417d8714990f0b6464352398fd61fbc39283e91af548de3dd83cf07aa0654160807ca34f2ecc62c90e70c0618243b587af0b92172c8d350e797663164873523587220e4c02849a991d626a2919c6a50da148c62b9819500f93f3e2e68fcea45f0d1c8c4522d830605c2915c6750b3d48a6496861f223e20042c181a3016e05e4173884910a62cbc43f8827205205641a18930a44f195475f8ccd244b10343fc52238b822ca2910d1530d7536763948d9ca43f1f146dc521d8376046a90dc811064e1eb290cc7ff17ea0b5c16d8b2ea42f00a401386bca42b00ac19f8826946703c407c817092e328cc00a8017002625c28e9c33523a5484e19a837ea423432c55b520f86e2032c75c4baf86162d6a006c00d175d2e9e0068ba6a2fb00348be512d801a44b2529c00d14a54636006918c916b003445a4f87801a3e1a8a7c00d229d344e0068d12992300346484d41801a35026a6c00d1a9934f60068d3c9fdf00347f74f55801a3d527d9c00d1f653d3e0068f4e9ebf00347af4095801a02527a6c00d1e99024e0068092807f003401f4097801a025a020c00d00813d1e0068f46808700340214f61801a3d82056c00d01593b060068ec08eab00343aa4ed1801a3b42240c00d09013ae60068eb89abb00346ae4d49801a3522666c00d1999357e0068d5e9a8700346a149a1801a268261ac00d186934fe0068d3e96cb00345b24b99801a2e625d0c00d17412d9e0068b6680fb003403e4b5f801a2d7a5a0c00d16812d8e0068b62a41b06540c483d0a41715c427352098cc21ff2903c6970d6d481600687bb0f823d1a901c5630a9d4806163832ca3ff0afc15051fd831205c28fdc33518953a4e1c48e92a26715ec89951f98ec2007a8fbc36f06e60e4411a51f58b7e395249bc743126e3afe0068ebe9f6f00347db51f38cd610e44024b4b8996130c5a551f19302261c4bf8c1b18f22e345fd87eb0fde1ffc0c082bb0bd2157c42589610e5a466c3d883770dbd476e34b91a9234647148ed51dd8c0e161430251a3975626bc8d151db9f822cbc12e82b516b1471612290150dbd3ede4098fb6a353084c8d1c20d169943b6107833906bd4396086812a984b038461250b58dea2f0283fd0b51775008602380211fd1406e0d98170984b13246128d00a0030fac10b83629ff7042c3318ff89f730c1c109825c9f6b1adc7bfc5590a793b5e27c84c9211d271e02389c69d6b0fcc3f74ea98cce2002743c3f701ba0d8a6dac6691a09274e2e389d29a03085487687b1175927be17f87a693d712f434c86ba93a7198430249cf907a01224e3c4f30a3d270e21c8b5a9373198440049b18b7e181a16fc59d0e250b5e0ce819f100107a622e87ed00e331e446f4031867624c2017c2e305ae1172016c6a120fd00ae1a085c51261008628f85790b51004625d8b4c801f16fc22c400d801a003c0088071138e00ac19e894313d625f40f4802d005e0dc41b983d70042007c16f80310fd90b7e16f89cf086a01c44e38997133a32dc41c87cf08ba27bc18683911385008603889c703d200b4017837307ae0b7c4e78435001a003c008802b067a250c4f5897d067e0d043d889b9136200843f78997132226746ea8cb717f620e43e78bf50ffe200422f845d13de0b6c32e819f038220546808b2f0d2616d42dc86e109e6274a4f5c1e9005a00bc4f1c40b06e5276e086838493af130c2f4402b85be273c21a802a80631c7c75a89790d42278a015c071138e0b7c4e781e9005a0044007800d005e00ac46088c5123623246678c1b171a23844c587cf13de0dc41b9839107260f5c4b2897108be1174180830d060e070c0e289eb1a02205401889e30d2e1b844ed89d71319276e4dc89b100421b8436f8587165e2d642658bf9041a409c2f44031806200bc3738ffa93af0044006800f23b63aa44ed87b909f21f7437989768057)) (q (ReplayFast.packedGroup 6 0x1ac8be4a5380d6294a8c6c06b231922d603588b49f0f01ac7c3441980d610628a7c06b229d344e0358d12992301ac6484d4180d6350269ec06b1a793d560358f549f6701ac7d94f4f80d63d3a7afc06b1ebd3d360358f4c802b01ac00a401380d6004a00bc06b002d3b060358ec08eab01ac3aa4ebf80d63afa768c06b1da1120603584809abb01ac6ae4d4980d63522666c06b1999357e0358d5e9a8701ac6a149a180d6268261ac06b186934fe0358d3e96cb01ac5b24b9980d62e625d0c06b17410146035805080a701ac029407d80d601f25afc06b16bd2d060358b4096c701ac5b153918576465a8fec3d3079a06d48fe538f8b7e2ca29c6c5c30b8a255a9c5c21717564e2615d835aa70f01ac323864300f94e163e085d50bae4e0e1b88221007d2e9e07b8ba6a703061c0b8537f8d461a944bd537d80d645f43fc937b859a0dca82dc06b002e416a9bcc06b045e4574367857124794dde21a8ad08c1b18347a2537597662d146ca87b107054dce3db87b926a54dc6349856b0b754dbe40a8ea4a6db30b44dc524180d649025d3c06b23120dc45d382cb032a10929b5c2cf059a0dd29b4c0f307163c7242fc85f11054d9e0358b410e294176035801720b94d960c492f2a6c74d8430985d10bba03f29b0c0c5023511e60de847899b733245fc4455848e1a5c10a86bb128a253c5d98b45113e22f494186e106fe0e0c8e2825d06b60d7c2c381a7056611540c0895119b5430e8618606a6bf01ac326865100f94d76402935b9bb64a0a9acc7190e260bd4150535780d60054009801712854d5638987170d520bcc1504d4d80d620346a6535380d6138436586cf197215cc166807ca6a301ac1cb8947155620643f386ef154e2d245578fb71551251e1cb8946a11b1efc3de81bb21194d3e2c984af0a9d4d3600e854905454d2e03585450c8201f29a4c34f069a25d2979c1b325e54d1e34b8d72a68b132428c534382ca0f4a9a0c2970e294cfe37b92e2a67b0c9c76d530b837a4c2a99dc3f10616117299cc89104394cde0ed86929213189430f81a512114cd637b87aca6670c9424753318cea19dc51d532f80d61e941928ebea65b0464049532b923a36ba994c1b901a54c9e38e85a10f454a36946827380d609cc028532587362e1a991c93120454c8621e833d070d4c7e0e98a3aa63b1fac6148ca2a6372d2455553198f4a4c5e15e8328a62b01ac34381d909021ea2989c0c102b14c467318c2924a12e462648b90a61f24c44d18806a61b19ac40081a70c152d76035854d0a8a05940b6807d16ba0252985c67114754c2692893079852427269ac3991a694c1603586f30b7223641cc839700a2460429a84a71a894c0e27c8b90a60316fc6b152ff8de614ba97ec33d15354bee2b28550a5f346543f54c65957e2aec6328a84a5ef2aec10a8a84a5eb2afc38f8abaa5e703340b74e9195562a847488a9ea25b01ac009912ca5e3045407f814ca5df170c1078b4ea5db064421452eb866a16fc0708b8116da2302974c06b002a005c009897ca5cf143c972c5330a6a15a427552e3809e0a02927c2f91fdf01ac7f7449f8f5e127a4c1c257130544fe2e0913e8a7f1a9c29f51f18ba247c26d6c3351b593d863db8f608eeb01ac0c2807c8ee71dcc04e8774a42b1ec490a49f58d2e27d28d4c02723512d2e0138b4aa2ff00ec8bf513f866e44fa860c73321813f0601c8fc08a7f14fc9275193866e464a515c4ad14553d2e2ce8f4a9ec31ef47b05133815244ca89ac03b226949163549244a4f7164c93d51ff83ea47fa89bc0cd226d4b8603580150026005c4c24cc780d6331a7f7c0151fdd4b7e00e8232a5bb08cc36852db90ee248a96cc20709721b4a96bc43d1ecd4b5600c82291d714b4e1f78df8a5a30d343e152cf983636ba966c9f307994b2e00c80fa9903011c6408dcea5931ebc2f552c787ae47ea962c6e717a54b0e10386cea5830f7c4ff52bf81ee4af61c78370a5770f943f652b9845e0e241b652b7886a484a95ad19912b54ace40b8f9ea56331e459c52af8b7e2cb20fec1fd04a94ab60fa8234a39f473c1fe52ab840e4aa62f892a781aa0dd2952c29f0e293c3660d8ccf1e1936862168da0a5470e3c07b8b8698cb1c7c63242d988be119416c8310a5430424097529f87e21fb294ec69b03c21ae294dc34d07994a663b687ff05c64a0a94bc9810d2e333c35b4c5d98ba0e0a94ac33517014a4e00d80faa5233ff408d4f0d9e1a17a2947ce070ffd4a368c091730a694a2e2658e5ea5130ad415d8464a50f0acc1885285846a0db2941c6970dbd4a063918d7aa4ff10d434b82471bce1b7a70bc3ef1c2e2ce293ec2471d9949ee2578508a4f31c745c450e98ffa43a44d25277868e1f0a93ac3ef1b7549ce2e386611add28ae26d8a2aa4e31ddc38a4a639002200e0d3860480db0fc43e78ef913160ad441c846480d7200c531806b00d949be0a6814b018a03fa936c1c708c52ebe1828baea4d71c9c1858780987b30f46d752698d961b441378702a4cf187c3f585390e3a1c4a932d19b099d498e5b88a3aa4c310bc794880096e303841f7833516e2388292fc769175149761f887271df1496e0708362a4b3042c3358604a073162481c4ca798b22fec653525784520dca92ac4370eda1ffa65dc0471975023e4d289a3123a31e404785e899df) (q (ReplayFast.packedGroup 6 0x2bc46d78afca85315bc276842b097252bca1486f3295552c675b87eea95f35142ef8423003652b6a508638a9572c5ca2e94a4a9531a4c23687e0a94b50bca5254a795e62bfc61e8b1ca94b1fac8a18996a94731e43f58b16a94306240da816ea93f49041b9549d952a2b448d58aaaa8db2c3ca368b1ca6ab0bec7b29354a93719744008c2d12f552663b08b12a0a72b7c5498af920a629ea2b1c56309521392a4bc335155148469088a8ca92b4efc1b9549395822ab419b83b2a9232b0c0f78aaea11f2adc0f78aa2a0a713e484749bda0a626f2a47d44115622adc5598a8508b229b2a46c5df0bc225e2a45c33707b20ecaa44caa903de2af25f5cbeb1391521e5ab84a9012d4bde97b8a9aa90b0e3c1b75483846e0b42a40c671002d51fe009801ea8fb2ed44be547b92363612a3cc7d50f8551de2ef85e1012d51d60098978a8e720443d4544d818e5132a38c6b716aa2e0ca20899924a151be2ef85e1012951b65a48b188ad314a42b484eca8d701e403d842489d3149425384e8a8d32b341f78aa6a8cf08941684823952a2b8453e882315f551961868acca8c70d3417b946185320812a2fc65d285e2c2c40089a51bae1adca2ecf09162d516e19a8e54a8b32d24589545798a229a2a2ac2fb05e61c52a29c801134a32dc3e79451952e2b044c18aaca89f206c3d4544d830a05baa25c09d08a151260a4814b031603faa23caef0b7e2beaa22caed0bda510e2df8af8a8832adc2df8ab4a87f149430754298cba50a2a1ecdd7161650eea1786bb15520854549543987164622a1bc391274d50d61c8836ca8672c445168a6515322abc22ac33508a950c627c8ae0a85f1a5c58551439bae450aa16c3210e0550ae32e842b28532004a13c9a5196e1f2c58a54258f8e1f0aa11c36d06e60e3c07e5421866a31428a1c6b716153f7e8a1885d08863f7aa0fc2471b0d50764ab837ea8371edc5b9c54516e52ed65da896ea83301f42a28f4ca82f0d1c38a873709024d0e9209342a82b06e40d983d4a8270bdc227541183660334090540f89f216fc28c89051115109e03c807b084d50360a6896d00a9502e40d9336a8132fbc9415407869e0f52a02c22f07120dd24d0c6551341500e3de86150c26166453352ef975a2dac2f892ef0bd1500620d874d0ff1278e1a389e2a7ff1dbc3b8912ca7fb36bc2f485c115e94fee03e93bf0f3d35462ec85dd031235440b985730aca49129fcc56f277d4fde2dc8692a7eb1bac9bc53f38f7e0dc29f8c223173d4fbe1158374a7db03dc8354f8b82a63e2a9f5c2ab076503ee2fb8cb901f54fa618d8278a7cf153438953e581c2289a89fc0e1156244fc56a53e3802e25e29f0c3ef08bd4b0e25c92c2a7bf0bb43d453dd8b3a06f417d8014a063071481853db8f561e8c1648328a7b3224442353d78a9a4d629eac017002600544c753d38ae601f29e8c0510a694f3e140827f058a0cb275cceb901fa01dc11a4cc5808e1f4c662812ca79b011c5ee53cb858a0caa9e4c22906e14f1e118923d0da14f162828616a7871dc418e87a6a78316fc5bc518f8ae620349e0848b031e01f416183d1079a06b41a7918ea78315cc164807d031248341e782e9069a0cac39a82a285431c5c3898203054143f68f390fc9e2f16fc511479f81e60dba30bcf170c2d1e563cf879505a14efe209841100f94ef621a86d716994eee48d88890d3a391a9dcc8171d494ede3e28c1ea76b1034422474b9aba1d2c9d9c7f90cae45f25a6ce1d0ffd0ed61dc83b506860d141f483e716994ec620a87bb06da1fe416685730ead4ebe11186ce91a310f446853ab901a3e1a468c5d1275623449d78cbf15f54ebe2e88af9238f194424048d18ba24eac3de864f15fe471c56483df067a23429d6c76115f523463ff875f11a241f457c53ab8ba2471c564864f15fe268c9d4cc7919194e9e110836c8e971d2c8be53a5940e1a5c64451c78ba23d5457e87b910324e943ee8cd9072e2a8c8e3864f15fd471e54683a703de1b9c57b91c724214e963dc939b90321f829ccc2290da13d563e6897f168a2fec4c085d11eaa2adc2de8b3d067a10f41bf86d712614e5e4c0897f18f22fec6579399272e1d9c33287fca72f110486d9396a73325fc5fd8caf130231e486d880117ea199c9cbc95124712346468899d0fdd0a6e14d80149eab1f3c4c085d127322bdc9cd8f5507ae31e491387ef15fd3d562e885d70baa263c2e987c10f7a4e849cb83cd03ea0a4c7aa5397a72e4e8e1e981b502e14e8603b935ea73f100c200807ca73b103c206807ca737174457c85d10ba62bec9cc8af70f9e25fc5fd85d70baa1f043de939d131e0a7c1e683d507ae061c0b8918d0136491490186d1040e08a48fd8aa2a7331f3c4bf8bfb130231e42e885d70baa263c356939927362bec9cf83d715f22d8c3af87ff086a2b242028ee715fd2d8e3de8b9d0e2a2d8c16785670eb94e7e2e88afb0f820f349cec42b197d4e6e2e885d327321f3c4c08c790bae1f049138aff0fde0f5c8fe53998ba2175c2ea9397131d37ce1b68df306e5489e4079226a72f0a7c57c539589f2198456d4a5b8576296a4ddc2b713754e4e19f823f23b148c63b78771002501ae0359230a46b01ac91a523780d648da91ec06b2479490e0359242a44f01ac913523f80d648fa7dbc06b1f6d0036035800ca2fb) (ReplayFast.packedGroup 6 0x2a6aab1d4b1162d55861a5897aaabf0d241a594db131d3eb67d68e62aabb4274aa087fcaab73f0437055578dd6555c58a55599bb62cf2aabcabd210a2a4aaaac7a10919554e2cc8508aaa303541b9554f97f650a43ff554d957e07bc555554b819a00faaa4d4990f9625fc5fd950eaa8f54743fe547ba8f62692aa2c2912a870c5c16842df8a960b7aaa0c76115a154fe970909d26ad41863c182b50efd0ede1db9061076554f61f78ab0aa772fa44e25539971a3652a9bc4f91b2954d655b8ac9085a4842a99c0e1187d54c65608a9716324584569552fa7b20862a96c42d15a15196a328a90aa57043c8bf5529818a00faa93c42d158d54961d28a0aaa471c4c17a8718aa432cf455d551f92fe3b645fd951d8ec23cec55f4bb580264ba400a8bb4aa370a4404a824f040954661ae8aaaaa2f2cf4561551581321ddaa89cabf1c522aaaa88c2910e29543ea5587feaa1b08ac1b6550b96922b42a84c4351561541ea6289a4aa0b18540628f46aa071aa414d8714aa031aa414a8718a9e7376c73154e795fe35bc57252fd866a4bf2a13d4270ff953265fd8de2a38310f45614a0f829a283c8e054ab887a2af2237c46f1575517e561842f15a950a655e842f159d41a610a8aae91cb2b0c56a842d299111be2168acc877710ac2b7846f077623942ef84a9094e50a45ab945f0d8e1b9c3b994df20d2005c22784010ce218e42cf83c90b420b4417f94aaa14b2b8454a8afb288e429453e54aba9321ffc4d38e750f062c4a834c42b29fa0f5c1df840d0c72197458b90690fdd517e31d945ea94b0e341b7545f88de2394a1485df16ae12b425483bb0ade12e427686f30df2177ca2f94a52955538e338859ea94b3c14206844f0ff253f472b9478a8bf10ac5b2807d02ca517c31c48e5877611bc2b7852b11ca520435f86c7216e4d549c354818ade18ec27548e58ade0eec47286bf0d8e539aa16c34f069a25e2472c56f077614ac23784b909d6139c2e985f50c8a4e1c37c942d068e4904937836f044a1f64472542da8ba0e9ca5294329caf0d1ca79452b8dce1bcc27343bb8a56395c26a86c708de177ca148b57095a12a42b794e30c8201f4a1687c70f860f1c1dd8639290253f617982ed05a150b6337863907920efc16882ed285a113aa71ce570d8e11bc29585df28522d5c25384a90ade190403e94e30bbe18e41e483bf05a21e84a7e4e5788de14ac72b9429895a12a42ef871928aa2c9c1e48639037a50a272bc63f1cad50ae5768af9187a2c5272bd42b085612e4a2e94a52946395c58d54ff8d6e333c4b48781162552cea2e94b315f21adca5a542b8c7650aaa4fc2970e3150ae2b7846f0a5612a42538569095a177c25c942b0c7219041e4807d16a2527aa7ec79505a24f7c3c894f58b3e005aa4fc3c7077e0f243e1949f281653d43e3549f8f862c543e3942f293e2c2c17682d1040e300aa15c52b095a06f4a159455164e1dbc00b452b8c7614aaa7dc44f16af06f45ab54f9962a2aa4a108a92a9ef2604667943aa9eb44dc30b54f3869a08daa65c7bf0d52532a9ffd12d27fe152c38b549f889e06e40de8616a8af2bfc5579295150149be1a3949e8a5711bc2b784b91a8a351c35f86c70a5614a437886e90c8201f49aa926ea84b0a4c4bc5355a8aa0a5c38a87190a961dda937c63f0c8210ac9aa8b15162e1f3ca77898112fe306c63c8bfb15521fbc57688010cba11b4a1281db24dd50962f8835501c2515a9aac63f068e4904921942506e611b440e9355074953c60dc912ca9df2c543e794ed930253ae63c94ad955251466b38acea6ab04f4349446f8ade4d5435f86c708de5154a5694e728a152b600e94531e9606f400b545188de4d5435f945528a2174c3178d470e261ba4a258776a8a318ec23793550d7e515425c8d470a4a1bc437494e908a206e430b87c7295a5142a74c62b0e2616743bb54e78c7642daa72cac11c522ab2a70cc8d158d514e2ef9452a9b730f44c654ad8f863cdc1a58092a8a7006c2a694ac88df4d54363856f097211bc0de945309b6538437386ef0cde19c4320863f002e01f417982ed05a2536c9df844a9a8720346a154e38ce21a0433f93df002d5386a15846ea9bf190403e54538c7611bc9aa86c70d7e15bc6a390b70de21ba432e842b28a65096314866f284a0d241a58978a9bb2bcc2df8afea97b1eec1a4834b1e8d11be237801b0bbe52f2a6dd491299e423c6d7891d132e534aa28d45129b346dc84781ef187a2a82a6bcaf3187a2bfaa6ac193032a0dca237c63b08dd512e04d944aa9a72aa47148abca9a32adc0868a6ca95f4efca02446fa6aa1b1c6a385290de21ba423751b7956a510472f446f8ade112c8db846d29124efc1b680c929a111b6236846f0d2546de2259489236e52bca68c34912f1533e55a81ef154152be1a591b6a853167400b5355a85252bc3159355037a1142a57c63b295d392614a80150d523922a66c3e507be2a72a65c0d3012553265618b1d21062a62a63cabb191a2b32a62c91b196e1f3456090cba1962a5aa14c63b2851530e9df836ea7bf0bec9ef54c1902e446aa5fc61725e618e2a3ac017002a51d2a5ec4a9295952ee61b94a3a8ba528a5abc09b036a2d5c31c54298c7e50a2a5cc80d1ff951ce1929472a96f45f46e954b595d630f458754b3929a2e0c61889870f96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52648db8c292ad20c846e582d09ba70f0440e84a90bbe18d431c801b031205bc0d6863b094e007436386bf1ba64304593878f0d2542965608c2915a5374e31c818902de02642b7807d09720a944809053064a0b449df8dd2a0a7529c58a91b71c1655a2480c18925e6185a318c7c10c62458a3cac2bd090d0f063ca86c70d7e18ec31a856f077612e41e086ef0dda42dc2b1801b0bbe129c31c818902d601f4a4f94db0c7e062400d80ff0ee601542929411290e4e7caa180170b3e168434681452ac6429417f890129321e0a480c96b1202414aa6dd241068e544aa43cb171e4f52b4294d5ab132114963e2860e878318fc31d86350ade0eec25c83c100fa05940ca920d246e0f3c3e0834d069e18e4a43854d0a960a747a3809329b50f063ca86bf0c6a0eecad785250a5213541e087731e4e167c31786332bd53c9e1dd86bf0f2a56bc26a83c11e4e01dc31d86c70c6a15bc25c8e372ba6529ca77954329b605acaf18092a9b7416c00a94db27a9574e26a85d9287e57b43dd8b17052652641e683d7273e57dc3f755af877618d431d856f0ac613943ca87030d7e527c3b985df2bd605acad784a700ee15bc9cf95d30642005c2cf868b0f3b1a3424547958dce1b1c31d86350ade1ba42b184e50036177c2538639031205ac03e95fd2bf610346a0879d0f1a57bc3ca55fd8d8e49bc1a3924301fa56d409b86170f8d57ee31d856f0dd2158c31a84e50bbe18e40c486bf00fa527c37583bb2bea57e6a778b16abef265c4c88cb717f61f34ae187fea9eb091c54549738bbe18e40b594f52be225cc00b55f590360c949cf848b090e076c1d155f3962a30f457655f18b62538aa7ac7a1063253d2ae3d26f068e0afcae343c1a93e0a5c319854b2bc6458c1e083d0abdf0a3ca7a55ed808600fc30b55eb8c72578c8b1834f290d57a6192939f05a1579e37386f309d9579616087188c6b19bc31a55a5848e2a4aac8d39f07a118d631f86349a7b203469e556389161f6c24246358c6a5694315865d290212b4aef95232b62528c4d146358c6a1bb437786bf2b4a18ac32e856f077618ec32086710ce61a0434184e500fa563400b801d0ee656c44d18c792b22558c18b848b04a20b0417e55918dde574cac855a58c6a15bc37386f30c7613b2ac0cab31512559c562542b897250aa31ac63b0c6a12e4337942a9ba71f1c6e946358c6a12b431595232bbd18d61dd95810c6a15bc31692370c521974af284eb09ca56d4374834f069a5692af2c62d270e578c8b1834f12f1578e1a6829307a918d62b783bb0c5a560491b862b0c5212e431a95e30f7e0d3c38c897b1e8e0a5c4c7938729b5578e2b7862d246e18a41ea95b5052e4e1c6a25143a85e450aaf0c38d06d9577e3388673002d57765a48b0aabb72bbc57d8dad14f957661a383ff071a5762ac8c4d529322a4c1239590abb30f341748486abaf2c2c56f8a9315f22aa45768a7b2bab16fc61255d38d8e1364aa1d39f2a8601f2ae8c31f0915395e1e18e5705a1573e3dd83ccab9b332c1ad55bbab62269449495ba9b0f361c53955cb9542085454555bbab762b7aae4c3ef1ba1571e92083ccab2f565c4c855c58802550e1479542ab8710d456955c199462b32adfcac9158e56f66e18a6eab772bb457c95b98b7e35baadbcb77152156d635f87c2a4e32be46d68a7a8c6b491431a94249bc7378ca0c4f23869a3c8a1e0c34f078202549385425869a5092ad9c3290f5156c6a4c87fcab5f2c54ad6c7cd12fe56ae5fd94992b5356643ff54278cba5264a1355a7869e1f0aad2c97b1c02007aad1c047021a3172ad0c293040941a68348a98a84b0a7c1ea4f27ab020eec1a394250ade17d49c392411e4e49baacfc34707fe50e2aced5991951566e271926eab3310d4567559797f656566518acea84b56041dd856f1a8a351c9208cab02da5092ac9d29916b556465678adf15f255e627c9578a8c3518400a50e7868e0ffc89c90e6ab1f491404b958d8e26548c3bb54258d8e0d1c26f924124de0f346558775052e5092ac5ca05147a2aec22a8a84ab130cf455e558796222c6c54c8ad52b0b1d8493f55758f761f64aba82cb06dd560e5a48abaab032074a404c65a5fa5244abf8c64903b18ec40e557f83de2aac54182470ec255f621e8d7f167955ee3b086e2aaf310d47615577967a269448d8f9aaaeb1eec3ec8370aae72ddc5415571959e23b4549481d903a1bb46a3513ba2760f946b24c6598ca2a6aab7d1611599208e4118aaaaadb22cc5a29566aa270dcc1b6839301f9207631f9481103a1ba4a89556b991a265ca83c91b2acd4c1e9838c8c903b520440e951316321d8456086f1087a541c59e555f8f8252f2614cc8d1852398a40ed481103a544e31d8d46a9b3142430b54d78ec2398a40ec56f0d8e12e429284e10de2535c2ec881d2a2619bc9df94d9287e185c0c987bb018a0db409b80fcaa275244337861702064bf43e7898112fe31e45fd8b452a263f5c7118a84a9b317642b7866f292a1eeca1f481d8a52149440e955f0cde536430b8193018a03f40998692aabf1f344c08c792aca5242a6cc5d90a521494337943f0c2e1eec1b883a502721a4aa6bd4d729b246dc70595692abe03543e5898112fe306c5fd85f11fae2bbaaafd55f292955a65638c3d1591559e1238eb2aacb1fbca9ed4cd2a7a) (ReplayFast.packedGroup 6 0x54ec4bf8b45130e2e343508a05147a2a1454d824718a20e0c2218b8914371d7c50d4b8999621b7c86486e3226a1a742da80b517120d7ab05c19f025d582628f85210ab616a2b03c1c516b5555e16f95568d871b0c15255f5957a0f9455442df85be57d4b02c73f29bd580e21a8ad4ac0320043fe876126ed57fe3e9897f17f657f6a4c87feabf71004afcc2c3079957de2b98758abeb2c5458b8e2705bd57be4d18c79162e2aa459c8aceabc7059421455d3866a2a7ca9b8a82ab5f0c7c17e54279236484a82acae509f22bfa608c9f30e290b7e31f82de94af0d341ea82fd02d6005251fc34f14ad18a61188b6485bf0a943148a3f0d42304482a82dea15f177c68342df85be42ba963d241079d3046350834d248a0a7c60885450a961c54113807d0eee0594a2a9424a15f42bc2ef85e112f542be68390af12f5415651f86a1054a574c51f86a10c52415416fc2df0c56563282ac7cb147e1a8431482a512fe2fec82a94270bbe1784ac7854b0c6e4b1c14f94250e2a51543bb52c78bbe1784ac786370f82081c4ba801f0ec21ffc21592c7079d509e1528629147e41543508d07215e563ca1385450a960a7c113871500fa1ddca2a920ca15f0d3c0b6949b0c724d54a2a85450a9601f48578012a84f0a946838097012a1ddc38a829729bd341e2a684b70e26166cac64c11a48a0a7c102854b0e2a0be43bb4a3f8c5228fc6838c1116294dfe63487fe98230d1c6084d078c52509c51f82a50da218a458a94991a0e4dfaa77c34702da53ba9bfc229291a08bc1148231068e526ca7786330f960d1c3e18703130231e43e38b170fde0f5c1e682a3012a378e28184b6947f18a451f8b150f7e3046a4c94f71a0e526a51fd4df147e0a9411686d0947f18a4a4c8c11147e1efca4d8de326fd526e0b693fba2c6537a6f1c6a50d461a5464a8964947f18a460882a5147e05ac36889f31ba60d341ea4c11a932341c58a4a3f947e0a94314870329be27cca4c8773058a0b2c1138b151a0e0f343e0834f04a20bf49f18b37966e025a51fc2a50da1285e2008f392b4118a651f86a1140655a437582a51822285c82d816b037a19eca128de3068e18a26f1c1bd0da2374e4f98dd30465285e6088a3f0d421bac1528a17068e1b4411882291bc619ec314c7c70c521f0a6f1c65d0d42280cab480170026526c21587cb12fe2fec6f18165081232aa9a5c38b27f5285e3508a170e2a1d7c6594c11947e1a8450195690dd60a94608905b02d6578c1a386d1046208a4ad785d9269618e2857c1b9215d578e35095691406416c368816b0d4227cc5a887190a8a27ccaf1823300fa0d340ca83d2abc70b2c11383d3069e25ea82dc01320b5304651f86a1054a3044ae9c6d12ba308c4a6f55afab5e177c2f08092ab5f1f1c02e50af8326034a722c5bf1c89304651f86a1140655a437486eb054a42bc35087cb18221b429ffcb8d133d30464c38b8d13e62d4438a87190ebe304421589f327fe005400993d512ca418c4bb4a038ee2280aa6fc63d29bd42be37486eb054a42baad5c42b07a142be3e5897f17f642baab4c54b0ede1c4a857c6a10da227cc38a87190ebe1dc493d87ff085642bc9ffc16b1ba64d2a857c9f327fe185a51fca3f0dd21bacab490af1629553e22395d0a15f19743e5898712fe2e345fd8c591002341452c89e515be2be454990af09f23b2caa78d6eaad319bc51f554f834e1ebc2e5955aaa8708c4937431392a222ac1894a3f8c7628faa7fc76d0db92156105833904822152a7cc547002d53de35186a512f153be31c8565248252fe65583d305e60a8aa59c335048e3202a51cacf155250ae28b8b16a8432a6458e9421155d439e1658428947f18f4320807d0dd628fca1583470462490c873816d1c6e458ca1fc5b108d950aeafa842b29f128fe58b863d0c8201f451f94ef24820d1c118837301aa2c548dbc7cd1302306c5768be59b522be251fc2a50dd218f4320807d147e1764a779241068e08c43e183730d461a94a94861924f62f9402150c1932e52b2829c5d90c7205b4149828f0086141c31a4dd385960f426e6c6a30d4a00fa51fc7b70da208c4afc478d871a282a31ac5df002e05ac31c42a58c7e0a921ddca97161e373455642a5877618ec2b782a50f1a579c27585df003615a451f84230c6a18e4320816f013606b4ac686931032374a4b9c7c5287d0eee31d856f054a1e34af384eb0bbe15a451f8423222218d41dd84b90c7219040b5807d293e1dcc2cf8017051e1dcca2e942f294652644a989690dbe08f417e82ff29fe1e04586478d8ade18ec15284eb0bbe18d432084230c72006c2b48a3f222212e43c6816f297e026c0d6869312e63cacac64973a85e52cc40d90528f1b18ec2b782a50f1a28fc211864100fa527ca15481d95a60fbc556478d8ade18ec1528a3f084613ac31a864100fa527c2769111077612e430b878d297651b23c6c5df0c7244dc00e86f704a22c5458589730f1a4fdc09995c729ee1f3a152c63f05490f0604d81af26e10a962b786350c760f0440e85df0952135415295e700361afc31c818902de026c0d6958d1ba620649b84dd3962e52c4a4c954f132124063ea9370854b18fc1e0881d0952177c31a8639003606240b78099013615bc03e863b09aa129c00e86c70d7e12e46e987032b1a0a944808b15294e)) (q (ReplayFast.packedGroup 6 0x57cc4c08ccf19ee322c3bd899f02ba2abc579961f12ba1d7cace8ad482bb1a5c4c38b8d2be652d40ae55f3807600e437054b592fe2fec30d8981199e41c480c8bf50d2e261c5c69299168a4422018c6971302333cb11907119ee261c5c68c79042a249435d8b591af6211c26188f72c4e3f4c0188826a0331a5c4c08ccf2c4625fc5fd8987171a4a6467b8c7918361fec0d592830dba00e42c284cc933f406451c44cdac3a21620aec97f17f6261c5c692991302333c6458c79196e16e434b85111542572c52490f3237e1aec38e84cd0ebe145c563944f05fe53d412e406d85be1c04548863f0f9625fc5fd8b111302261c4bf8b8d168a05745d4869f0d3a1ebc30d94b5133e01b25d4c76d1751267e2c4899ea96b1ec40d581a90ffe1b5c1c3406d8b722bac50e8a5513c21974288885910a62124a5a88f1104e221c0318067099e30fc06c8a79038e502c0368acc82bb186c4f08a55143a2bac0ae87ff0eda2fd44c095f3296a0a9ca6f5081860e4202af9c65d2c622bdaa5acc7918362bac50e8a5513c25874a5a88798abe1faa0aec987171a260460d87fb0356432436f86dd048a161489a8859204e45fc49880b91b51030e43c882102ba030a4cfc585133d5676b0d93c78e72537a69fc2df0e024f1c31d8d3e9bbf12e46ef82a49a7f2a4c585942f2be634fcace52ad857e4ab2af9c7cb12fe2fec5768b17130225fc62c8a591442279468288010ffa1db463c8ccf20e2588c4e18acf2be62be4b19cff906f24e3a4e1ceb513854f1e16f8b0b285e1c0431f93c6935f296c4d753c78f9626044bf8bfb162e2a4c31d93c6ac6325fc5a28987171a091c37083852c5f13bcb16c1030c2d58a63fd8b76a78f333c5769623130e2e3494c907118f2306c4f28a2114b2186cb148acf278e2fd4b0e95f315f158763358b2f2c562d62af9cc7911a658729e3caed199e41c463c8c1b144229643fd95f3278e58ae8f187eeac53333c4c38b8d253225fc5a2907118f2288452c861b1d6a57cc5fa9108ac4f0024120962589fe1b82b11c4cb0e521ada884c2470dc20e143009108abe72bb44f28a2114b21fec36e93c72296132caf95621903647160ed93f692bb08543e68981199e1aec26190f30abe261c5c68c8b238a262c41c897f17f6332cb0f876b12ba10e4b10495d92a22574397806327160cec8ed562194b61cbc4ae896112a2212c16b83ed08bd587e10a87cd1302333c35d84c3130e2e3464591c50f9a261c5c690c90dba1b7c4bf8bfb130232c43ff8585035644d47e090270061060e0d6818303b913363e6897f17f6261c5c68cb10dba1ffc89a849311de1332b0ec61b0bf2586c3af93c6ac37206c2dc9619a236537a9e3c7cd12fe2fec4c38b8d19621b743ff92698b0a432e0d588589f971dac7e54e15820604ba683c07b278d2f3e19e948b1b2e068405e895694972b3c5898db315250b7e31f82de8c231764337861094371a842a68d070b4b18e40c4918c85bf2f3c50d8b190ec20b7c5608b1d14c227b43618b3d1346269c63c8e752196095c3788ae324d208bc58a86a10da21c748c68e150f0205d42d282ff21b649443f6884b15a60f5c4588389280a0c3c8a780f305a60d240298a4aa4d3539458e50cb979e286c58c876105be2b0459e89a5123610f4865514f845e1a848a786d09aaf293450a8858979f0b7c50d92690a221bc45e78d570f95585e362873d2479584e07983749aaf25fc5fd8d572a3a1fec19e876118a22a52aa4c69d0db92f3e55f8a850ec232543e687b1130e25fc5c68bfb168a2f3aa62d4c50f992c7e2e98b1ea4d349a416f8a1b0d861c0caa496132c2b2c6c8e08c14ac2708bc3508e270da149a616f8a1b24d21444378954d25fa1f3c4c3897f171a2fec5a28bcf03de555e8198b3c979f281451e8a850ec23254123925f23da1ff434e83830dc618042c28bcea57732e48c652699436555c16f926925fa1a843e5843d12fe2fec3ff90331fc6260463c8cb707ca4aecb08c71d2c1949a616f92fd14362acc55f87610f9a261c4bf8b8d17f631643ff8e4d24d22ada726c4f91c9a213a934ca1b05be1c0caab86c324d22ad4b088feb270d58461169386a4d317e416f8a1b157e1d8454d87cd12fe2fec5a291ed24be261c73a8cb1147a2814aab861b24d21c747208858a4d3286c3e6898119961c0c35082df0d8642bc93486d1040e088c138835f1b9e250c06a8a6d022a0522aabc2df14365522a62d4991aad286eaab87330d421ba437582df0d86286c3688207046208a49ac85450a9a01f4a628a9715c62b044bd85e10696058c07787c301a6040c3e3833d048e045453f960f808e3172a62c6c31436555c39986a10da208c416f82290dd21bac9ac854500fa153410394c52c1e1f1c84289650bc239aab07c20726b215342a2807d298a1764b078965067a10f41a5816301de1f2c069897f02062d141c0560fa6b2151403e854d040e4214a62cab3150a250c2f0834b02c603bc12387cd0f86034c4c387c719160454130804714d9286e16f95570e661bac50d94c51639582641789172c1153165568ac1066e0f94350843d298a583646789a507621ffc1428e8e94370b7caab87330dd61b0c50d560b8352582a8c5c3e5066e0ec285dc69f23152e2612290ba94371f3c4bf8bfb17121a8450d8b3c97134bf43e789811996) (ReplayFast.packedGroup 6 0xd666678c1b18f21fbc56f8aed15522eb426483590be1514e1a98c1b18f21fac3f78a591442279456f8aed0e5213242f88181033e4e4213ad3c704e941263d985c5239607840f192830ff61db41dc83b1109205ec824427584ea537a953c207254d4f5e00e86a727ad4d1e2648ac69aaf206c28d427584ea0b7c0188d5716222aec3e5898118f24d1c7148aa6a68f18ec1918077045631d4a6392318712206c28d91d106ea48c407e4d578c76355a786c21f052a0b426abc2a704ea00c437b82570ef64d1c4af8c391aad257e4f88a2d15ca2bcc55786970992346c3e58e5f041e26044c385c50b86209c7e98c1b1e1a240c4af883d0be21cbc07095589aaf0c8c32e861b2aca1fbc40d83d70f9626044c3897f171a2fec6ab86a70a9a514cab495230916074c00b4d57aaca0c8c6ab81d30d1a48c4a2794e10ede1dc400a4d578646559440d87ef07ae197437b848b091e10ac1378bf52a8a4bf4228944b032e34e428486170d2e4a6449894411aae38a42df8aa0a463074c3469231289d47461ca91d0a9c3250c7148974a68f30e49a353e781d64af29a3c61b0062095c37b8275054e0d4c9f3822b064631d49a382d10d4e0a44ab494e1002d4f9e4f88a2d14ca2b945798ac30d2e132468d87cb187a397c4c089870f6623345c691cb03c2078c94187fb0b121db41dc81a510b14d1e1158323054e197430d8c7505a20a5414893470bc24f9c31c854b002653860cb95e929c21f2aaf4c81b03a6146aa70d5e929c22ad2af4d5e9130e2e3434b95f312fe2fec94c8981199e33dc4818c1b0fd61ca4264904f099a40645fa55e99566323456253e7869658d29a3c9430126025c01e8041191a09e41c492e084eb0b7c01886f704ea1c7439c93870f9626046678c7911a62c44572934715e509d616f93e7006219743e582752bd22a9ab24c545248957a64c08c79162218f4a6f959d052e359c3f78acd07ae57a451f821f12dd590e0c9807ca7cf18ec9f3563988560f52994c34f29364ca4009559d8d4e1534ab48a030c69519e0b28638a6870d1c9a1807ca7cf00c437b827529be1a5c31e829706462d449f3829716a2519a9f3d39f27ce01baa33d4672b39586e3de862f293d5676153825713e228b45328ae515e62b545578d1b09924f9c3e5820f1cbe0f5c4c089870f663f4c6658f0d12063fc4823883d1af65566024855d0a45519ea338ac71c622a82a33cdcb27cf0b4451f8207043e346c4bb42758c7a4f9c136827524850eee203832307754f9e92094df07770a5c11582d0806300c458a93c70c7e00c458a863b0775467619a8888a29b3d7c4bd86a727cd3d7e354834d1ebd0eeea3382df0e0200c4ace964315e22c745878697152e556457e85bf2c7226946eb90712c462ab4587869714c228a44f689a51346375c8a6888918f20eec19d89252339556640d85b90cde586caac86930ee2074c82d564385be00c454b9643161d2d3e19d8b4eac8f49147918545273d59161a7949aab3b197454b8b0f2c86206cace876f0ee2416c0e993f6ac872ab410a8b1d103a590a4e1c4371385590e569883b1bf158ee3b584fd0db9519e01882df161e1a5c54b870128ce58eab20d27d134955663b785af0a0a2ee2a33d467158256743af955916ed58ee54b963b15a5519e31e9466ac7718f458e94672c7558fea8389a4ac7b2304ab34b2ba0e22cac4cf563baad62b02a33d241068e537c14b8b51147e0f4c4bd863324894a7e14a94669bc71a9c2a68de2806318ec018505d814a029c23140318c7e00c269fc01320b901b62bc86dc806301b416f8d3f0e0200c494f8bed159a2fecb1cd63b0ff94a7e22987cd12fe2fecae0403180da0b7c69f870100622a64b1c929f150d58ee3af959cac7328d44fe89c10f9a32c44c0897f0ed61db463c8bfb133e057440056379a0a3e544005635818e0dcab18d0e31f29475e5ac91d6ac531dc418f8447262a122a018c2df0f9a261c6458d3f0e0201b4b138dc100622b1c94fce432b3900c63e6869712fe31645fd8cb110021d7cace8ad5006258cc564403192fe2fec400842b1a0a1a5c4c38b8d2be618f428885f900623cf454e89fba4820d1c4d7c3cf079a05948df415d98f225744e1406d8c7e01b416f8d3f0e02057454c8a8b146a27f44e0877b0c361f344bf8bfb033e2a1cace94df0ebe0a9c80c87fe833f1f344bf8bfb130e2e3494c898b107226044ae8c791d6a267c80c884b16b22fd44588b2f0622067c231499f8e564a7a3bac6a713f505763e582df0e0201b434b8d3f130e322c5c6815d0c7a589c4cf91092c522b543ba89aeac535674a53c75f16ed4426122876d25051dd6215945f068e49041e68f23079e0a5c11a877506e526be34b8987171a57cc4c08ccf19ee262c41c8c1b0cba26bcb188aff0cd22bcc57f91090cd647945ad49af931620e44c08ccf135d442657984cb294d267e884899eac4f029c051961f848e098a884c98112fe2fec4c38b8d2532333c838861b20322fd434b8987171a57cc4bf8b450c364422b0cc739223546fe14b807c933f26044ae897f17f6261c5c69299199e41c467b8697133e25fc5fd87ff0ebe2fd45248987171a57cc2dc91bf15ce19ac5978b5902ea1204a5a8ac710365862a5ac98118f23ad28dfc65d2c61267e34b8987171a58a24aecc79237d057634b8987171a))) (q (q (ReplayFast.packedGroup 6 0x36da6efc389167a2b0cb268bca899b18ec01882df28da1bec26687cb0d2e26044bf8ccf17f631646ef87fd2b6220042158f732c961a5cb1996369ee71d7c2ec8de32a3a3d7cb22947c899b00c416f946d0f9600c4b258b49144a27a452e8697033e0b7ca3686fb0dfa186c4c0898712fe26246678c1b18f225745c68bfb168a330c5898ddf25323dcc3b587fb2c3a2aac8a284cd035236127b9c97f17f6260463c86970ffe3dcc80c561d969228944f48a5d0d2e1dac3fd96512c6e3dccb0e56518cba289452e861b0bf21764a8b8de310b20b5c0d489e914ba144412b965114fa582c0958f73009a037c86256518712076c0278d37029a0454a948f9b070a353c1108abf047a526e14f8204a4d3376458d419f8c76067a5a7c7cb12fe2fecb00419f833e00c416f946d169e2c445668e31154d2d3e0cf803105be592c34b946d29be0a9c93496370b7e1f2c61e8981130e00a426584c318362e346d495f318f21a5ca4d893114ca2abc19c8b4ea4d351b43e585f90d2e186c4c0898712fe31e45c68bfb2be6526c58d8a650ec233b466f87ff24d21ff2a4dcb490fde2b441f78aaa833f00c416f949b033e2c345888acd1d022aeab1acb1b15aa535c561418d831606341b7419f80620b7ca3687cb0c3600c416f86fd28da526c0cf964aaa2f1eec77e94bc833f25fc5fd82571e7a067c58d87612a2d067e34b8987171a57cc4c08ccf19ee2d2452e819f15a1526e16f803128da1bf43e5897f17f60d1cb1a964d0c7a57f4920924324de10ac1c7949b1956593e0b280fcac9b08aca6f564b95de2d24579563795f62d2457f5635868e190431e94df248208ac14b8a3f284558c69b582a4abd31cdcb2455a1869a5682ad3c34d07a5556617983cea9c30cdc42e5345863e1dc498a531f91920e12977c28f079901ce19e8072a46312043b88f64a29b4e7c223848a9fb3333c6658fd91261412600c80fc99ff1f3c0708cff130136de1c4822b04f1234e6db95a683c30d5c61f40318c7e00c20aec3d908b900c64698b1511a6078401886f705be18ec0ae4f738e56369c1acc2b70fd905765858b17185a50bc3fe88011a0a1db42158a591442279456f8aed13ea1f2c395898102ba0d649778ace8c132cd430448d38c76234a7a8c0a90146293427c85209e1b13e47ad495fa73e26ba469c1e105be00c437b861b11a627b45148a61161e2b8c58e8af10d2e367c4af8aad12f6268c3fe88010ebe3d442159645278e45324bdc4c90d2e333c63c8bad2c464514492820f1af6211c6b08fd30a7a24c419d882709e6215a4afcb1d1e1a2b047b98af10d2e1bdc57184c9199e31e435b871d2462537a469c1e105be00c437b82570ef625ec469895f1f7a2aea4afc69712be412498f8ab51f522a8298fc6971b3e132468d87cb004e26044c3897f199e306c63c895d12062e345fd8d73209e57cc400872b29c258c454d504993a228345228ab3153e1f2c4c0897f18f225745fd90d3124a58da2bec5870afa4d12469d04916221f2c4c0897f18f22fec3fe88010ebe10ac7af964512de1a9c2a688d30e25412637b82570ef61a5c824895f95ca2bcc5578d1b042e257a824c6970dee18f43e58981130e25fc63c8903171a2fec94c8d050ffa200482495f30ebe4c7c0378aa11ace2b1a98fc42b199e33dc4ae8c7918361a5c2648d1b1ae6413c15c871d02ba538454e8327273e206ca278c99091616c414e931ea9c324941078d7b1fa621748ebc3570bd9412654f8a45141a274463c895d228a24948eb497b83c200c44bd90490f9625fc5fd880108564bbca2f504992f6078416f803120921f2c4bf8bfb100210ac23792ef8c7a45c2824d2ef12f6078401886f70c7a412403e8175185a1a5c6cf87fd10021db4215917129c22ad484e8ac6a9c31a5c2648d1b0f96009c4c08987199e25744818b8d1ae6413caf9872b1f2a5382824cc2d054e1a5c6cf87fd10021db4215904929c242745048a41139a1f2c4c08c7912ba58c2a70c9c9140a28f455887cb02ba2602824c32320914bbe4bd81e100621bdc559863d185a42744008ac5085645c6193838910364efc24350498712104440d848692f707843e5897f17f6200421582758c7a27ea0f0c275162a18ec13a8b1d05be2c3c34b80310dee2b8c57884c912f607845569049228a1cac8b8504993da28a45308ac1066e1a5c1da89971bae24744448d9d175a17142e1820f104e211c0718e8c876b38a456041e1a78e537c13a897b163a0a9c1a98ac100621bdc57182df161e2bc4264869714c228a44f682570c3648c44cb89911bae24746ea8bf31b3a2eb42f491cb0b8607840f192830ff616241da81a5209148c6115832300ee48c4560497b84ea2bc458e865d29c24f1ca6f959d155a00c437b8ae305be2c3c264869714c228a44f682a7064625ec2008ad31ace265c6eb891d1b3a4bba6c9c5f10bd2038c6c954e180623c36a6f83bb8e720eea4bdc297147e3c344bd523198ea32349188ad284eb18ec13a5453880e08ac1a3836ca1a71cac86952a9989a2be213ac27505be2c2c16f827500621bdca2987cb162e50bc4c0835915da50bc56f8d1b040e4aa2a29c27505be50bc01886f704ae1dec3e58b1713020d644c083a70c36514a954d2a9130152c66b98adea55331e460d8c7529622b7c576838909924aa2934c2e324d1) (ReplayFast.packedGroup 6 0x25ec7c08ab528822acc97b92a789923a5a7c0c6970dea1bcc9538a89158a53847c08a9ea54f1bd47d094cd0d2e46ec2df92fd1112265cab251bb951a2a8c19b8dd09f432a2c5508ac719fb20ec503497b806223fc34b86f32d421bd402a897b156e2a1455a944115662ac4123845909f213248c286e114da040c4a983930292306c7d0497b80621bd4b4d86f32d4223fc34b897b15ae2b64ac085bf1efa23024bdc69712f62a345268a1515ce2b24264833d2cca559ca3884f311821ca46678c7900562eb475a91a892f710f434b881509f25a64b55969f0ebe25ec67e8a69067a46ea67ec4c909f21a5c79f966514dd25ee1c992a71a161edc320967691ff1a5c01886f32d4218f437a861b11fe272451e8ab7150a2ad4a208a05156613e481b8cfd153625ec4a98d9499fb0e349df8cfc91ff1a5c01886f32d4218f437a96af11fe538454f95a3932238a247fc8150dea4bf476b96ad0d2e1bd4aaa84c90b7e5acc42e88ff1232323c5415555951653d4ae595a314e53b5e40a86f30dea01541cc81db02961a4c04681b92aa923fe2648ed7259e23fab59ca6b14d20cdc10a96b190ba25145d656af8d2e205402a838d277e5a54b578a7115122b5c56c810d0b7e0cf4123916f26415abe95396ad951a2b9c53a969d89923cfab4ac1db029602340dc8488a54f1a5c27c92a713be16fcb518d9512b62e3446489a72d3a3cea953c69719fa5a545454cfd899207cc199885d128a24645d692a70bd907ce264836f06da03541038cfc808307cc02056ab8b7e5a624efc9df15195aa612393209e7f011c21e8f3ead4f1324a1d56a58036046ab4dc0310dea1b9c37996a10c765a6ab51c43d15695a6eb4d8af8ad431f142ec8be10c1e49ec9b2569ba85e5a6ab4fcde718995a7655a94f5067a0e1c2fe885aad372bb456f8abd0b7e13e4b4a8a92accf2b0c5728a992cce2b52b4ccac715ae599c5455697858a0b2c2455695867a5a4e81e8d94a6cb4d9431c5691845a0b42b47cdd50dc552f607194bca2cf043c06d9166ad1b233c1d94b738f7a18bc5b98a1ea7d70cf41ef9251085a4faa7facff515f95a2e11886d0ad132b1c54e8dcf14dd5a1e4bf8b452d062af2b42cad12ace2a52b41cacf2d03559c5494de395f22e0453d45478136006c2a3816f0c7120ae165818700f904663098de3023244b216ac45d08be0b540cc882a9bc7378c01f8612acff1a5c553557195a20f645554eb79d6e55c2b3ecc7929a559ee2cd8597096e025a6d2c69d099d03360668da50aca18e22d2c54d0b4a4f5ab30c6a12cc1453e1c4914eacf3152c50f567796be0b042125675836206e40a55673a98e1fac3f792f50e3e0f7c5685671871208841ba54c38712530ab37c38906dd59b6a238f7cacd70c84242565d95862bccb2e8afeacd32bcc57f8d77155d599e27c9665aace2e3c6ca55698d4255a2b31cab529ea3d9a6c3d4f51b0d598638a91ff0da1597e2409568acbb16fc19e885ca0f30f7c63c88cd24a20ec438e9078acb73d445225659822245fab2bc015002e25bab29d65315b95956370837b10b9594e57595b915ed538656b8ad9153e16fca70565195222b34ab38abaac9f53343f64a4f8f7a05b45278a3eac671c543df83d4ac631eec1b747758bbe1dd22ffc7b30bfd587608a803ea97b036c5a5544d934a246c71053f98c962d029f4c6551681432e60d8d769c8f10cc7234f73852e28fa776c649273a1fe2178c2f103f6095276cc9a5100939067bd8f989bbf2cf455b4da78d2e369a5c9c6970ec22eac4a28ccf176625a436e8eed0efd213621783d9066e5832018c63f006113361c780f303ae2e1a1abd36b270d0b7e07b8b1f2c624e1a133c3570d75067e9f6819f09a652f20cfd3ed27f250e2018c03105be51b42668b0d0ec232c426682df00621bf437d946d033e2e4c57b8267154e213453c863b0f9a260460d8d7715d521361ca804f03b605340a580c50c76190407f4267899a0b7c01886fd0df651b40cf8b9315ee2c343b082670c762c34a368af714f21f2c4bf8987171a19ac57585bf0ec22fec3ff842b14aa2784a90810d1e5a497c1ff8cab1e2e45fc0a7834101b22132133c3890c76076c0278aeb029a052c3e585bf01aa040c4c3897f187e3c5c73a8bfb097213bc3ff85311ee610ac2d98267277e12125c9cb0d0ec232c42fc8b11161a1d8450e8a5513c2095c30d8ddf154e2e4c53c87cd1302261c4bf8c79199639d45c68bfb21b20cd423e8e410c762baa720c7610ffe06ac19a8f2d24be373c42c821b1c82224c392884a97272a9c2fc8a1d14aa186c1ca81db009e05340a580d5022e0cd43e68b9312fe0f5c5fd8b450ffe497c8f6842b10b212142ba831b2259377e31d8c2d161a1d843ff842b1bbe54841c483ff2c9a32acb22964f06e9377e3ff81ab08560e242fc8a1d14aa186c0ed804f0296548408b925f07fe32ac42c8ddf0aea44b26efc31b03b6013c0a68485088e5132266c03105be51b42668ddf0f962c6c3b08ed89bbf18ec01882df28da377c3e55019849e4fa26efc0312c96133458d8a6513e21a5c0cf82df0dfa26044c3897f171a2fec5a28ced19be13bc2c28ddf155e40645328a2d0c3617e430881031b0a09348654ddf96361d846ef5019ac6e19ac27d802b12ad3dce1c481db009e053429880f30b4216cc3c1807d05fe)) (q (ReplayFast.packedGroup 6 0xe6497e8ad72aaa5a845734fa1902a04647e38ab52a4e2bac55a839307363e82b5cc81502321f9ab5bc10d048e4612b5acdd115195ace19e96aead631a5c46088c5123624c45c689a50b92172cb1d8ce91d92255ab57c69714e229d42df903da07a4c9aa93cac714e6549c573833d17024ea446056ad867a45bcab356ab96ee2a12b54d64b15d55a664448516acd3145c6cbc91b1b2d598619e893111823882b0bc5bf213a58467bd89a2905755bc1b7837128d620aaabcc2cb00f94c9e2df869710b62e0c2648e5b281e1adc3af9326aadf031c0c280fcaa370e6c3f14b8b86661ecc5c5836eaa2b2b148058a6ea9431a5c26488fea8ff2ad45758ae70d2e5a62a2cc5730ad61eb29b5c3e51ba14d9620981932c614c064818522a0832a845538aa326022a7a633ca95157e2c345558ad118ce5a127f9c0e114f535065418db3153934f66a0864922f92d961ec8ba291ff21942f441198c7e0462064c8ff1a7a20341c6864b082a4ec45b28d0b059a4dac064836c94372aec5429585156123fe404940116c9032606480fc82d31bbc0f74119823200c40b486ed2d41046631d803102d21bbc08c88ff2922046401881690dde1bb402a88ff143643dcaa6908f0ec241040f78a8515662ac4123957894373fcc96a81ef15661d8450d52d5a5fa55fc54d50f79032076c1cc9371013602327f9cff31555410654d903318522a727f9cabf15f62bbc7f98a7c979f10b45e74f95841e0b520b4c63b02d13ade0868d8a82d300c475b86f90c7a05a23cad6371692592c5709431172105a627681688c5f2b0c4f88a2d14ca2c6c5888af315322bfc8348fe3066e1a5c2df8f7b0f6a21744a989a3117a2514884963b208243dc7ca8d7b100e19ac4a84169823223fc018816928ba4bf431786f92d424b54a1787eb25f22644a238bfb29322d24a90462f823223fca44454796222b9457f8fe32d5505a608c88ff00623adc37c96a10f2a0e5c75b88ff023200c437c96a10f2a2064320862f0a8e05a43db87e0997f0bdc12a47958f2a39ac34b8fe316924ddc65f530d8d2e2d249864e6b8ec22c323cad47f29c23564ab2421f813654520b4c64100621be4b5094df11fe2064190939b0f7605a42a586331202074c0ed8bb5023e0404069947d043e546a0b4c6410c7a537c31c81690f2a0b3c735462fa9be1ef42de87c10bc2177c5b9862f28fa1d7c10f95012a361c7416482cf0eee512c9b2945928ff2c445798ae52d562bfaa2cd2fd2aca4be44c8869717f654829b2c819090d4b5658d8b1115e62b9457f87612d5532fea709565132e26446eb8bfb1d220cdc4448cbf288d3a467488aa6a15f59a45404f338ae61d7275bc8ff02323192735d4a121de05ba5c9cb1120d22e4a0b4c639143e05a43ca82c9059e121c17d84508f2b563438c944b05821e5271dc6a51e65151e3ba85470a19046631d8118968713e42df82471f011e36b088ab482c70054a3f411982c62c5c0b1803102321bbc36188ff16861e3455e4b438f6e1eec3ec8d0729bd1e365898db91d6d058e01881190dda5a8447f811902c61b0cb02878c94372adca208a8514da13e41238d891c761b8a4b9c34925a90cc61c980f303ae50320b1c0310d421bbc37680550d861ee43dd87d91436341cb0b86d104524d642a58545066201f404c8095031a03bc0b1808d023e034a3c6c6a10da242bc118822926b2152c198946f1cd60252198c7772cc104665a181190f1a00c208cc119162223fc58d8b430ec22b0c2ec80310f8a2a64309860f020613bc675895b11925aa208ccb43066200c408c878d8df25a8208cc8ff02322c2a386d52914150cc601883310df25a845a1433191fe2d0ca2c81198dfe176401887c50c1e140c28295170c2625cc79b87c326ca046412895290e1a1c443c6844b05fa0cc416282c706e52d0e5a18af315fe2c4447f8b1b00621d84b558ae50df255bc58b56ab89925a6e72d92cf12a555be47f80312d36561a5a1cb4316162d0c47f945896872d0c5758af70b7e2aec52a88ff161a28744f080310ec255bc37c8add179a548421e833d27762692ab7c8ff161a2aec0188a912d3655ba986cabf15f6511ca188a7d1b1259b44934b4380625aac37c869711fe53845a48afb144a2974577944715c250c426490372cda0cf4493895313462d54a078e5b261a1ca42d4876d168538466d98e1116ed5aae01888ff2d365384b4fc6972c7b2d24b1e569b90320e346dc863d0f6e1eeca6f93bf06da089415f82cd058a2d4438a8719090e123ca3e82fb0a96074c0095641ac821ff2b41c91b2d05595e0099656ac7b2a54b36963d15a158465778a8b22c22b1aac1c17500f95386ac18abea8e35164585531f96aa2224b0848ff8c7623fc57980310dce2c4434b86f315ca2b0c37a863d2d422bfc2df931f2d5e599a98fcaaf20d20cdcb5848ff8c7623fa507c0f70726283a89dcc71070937c66f88952a08b3de407b9575270d3fce19b913a91ff00c4379969b2d421b9c37a88ff13c2287456e8a5515d62aec5488af70b7e4c7c553833707ca248453c8ed7159a145c48e88b7111243d41ae8ff30d3a411298fc6e715d62bdc2df86f315ba13e437a8a91102a10f419e82471f0229e476b8d0b159a1edcab38ec311821d7c83c4f819b1204344bdd31f125d23fe01886f32d421b9c37a869711fe) (q (ReplayFast.packedGroup 6 0x41dc5618af315fe2abc540810d1b163e6a83bc11918ca4bf48b390cb15ce2adc57d8aa314ea0f94070907706b9432e8b3811918ca2064b62965d153629b408687e7072e2a141238f031b17432c46040c3821a1d842df8e5909f2362c631866b1b120fd41fb869d0d3e249c49780c3183643d46bd565dacba4d4496a565d82323194b6292fd07ca3eacb2e56c595422bbcb518a730ec24a5463887feacbb597453e51678232319497e93d122ce2b9c55b8aa314ea10f41f280e106ba22cc5a2894724214f4663286a10e661694ab486cb0b7245cc4a393d0a2cf459c55e565d887a46e28b3caed25fa2aa41f2811918ca10f48dc8a7aa0f30f946ad416f8c5e04640b78ac315e62bfc56a85bf20f2459c7f18e63134a246ca79cd992ace2a0454c8393291f597460b516795aa2bfc40a969f2cfa2b940298a812d86116454c507982de2bfc83c8ad515862abc1ec833715e616fc516842d22ce58d44c189a5135622dc44488391d3226fc40f507982de18bc08c969f162e1696a7996ae82df18bc0b7948f023241e45588abf0ec210d43ff89a51236375455e85a5150a392e1238e4b16ed41e608c862f02de523c83c8ac7159255042df833d167a26944448695011d41e608c862f02de523cb6285a50d420cf421e8c290ebe1d8483c88c12d09169635083910b4a4de43dd887aacbb1edcb2e56c595da510ca4c8e632622269438e833d11125a0c34a915ca91f046440a969f2c7a59f402996c3291e5aee02996c3087a5aec5a1cac7159229bc5628b43150d5aee02996bb2d8708bc1c8923f050609fc18e8254ad775a0c8b6c42f07be23844cb89a508ba49443ff82ff0e3a45b2b3ec3930fcd5336070891d116e323c961836282df05bc31792fd2cfa5334a208ab1153610d4b5f54cda99a5aecaa08d5aad77533435081192d762bec55187612622145c38e88b70d9a5b061038df8ad775aec7408aaaad775aec2df92fd085e5afe28b891b11124ef490956bba99a2bbc3b08d5aacfb2af4567816f2932398cb3e89a282df05bc31756af8d421ccc84bc6cb0d9a158c84b416f82325a7c40a816f10e34bf45738ab715922a8ca66842d10e2145c53a891b24223ade1cd87e682df4bf45e087b72d5e5ae469394111d6e20543f3839b00aa05140eb81d10eaa05bc365801b1a8d5ae63dc87b70c72537c2b187490d955abe3db873329e618f436586cd09ca27cc5a84eb7ad5e2ac45638a6f158a2a74a668eb6ad5f4bf4b578ab515362dc453656afa99a5abc53d8d991182332c6b28aa8ad5f2a84539810d1f3d5a7e40a85b90fba1f9c34987b7251a075ca6f966997421d5416287ac8b4b1a842d2565d8f764de2b1ec6a10e661b2c3668563046208a49ac552d81d60dbaa79c6a10e661b2c3668563045a088c9ac53f78ac61b2a2d2c22f26f245745cf87c10e7e16929b5c563263f548c8ff8718a61b40344c8503d872627e2415c39b13f118be08c882b0c5e31cc2ec87c50c1e13bc5888ac302322f046fdcad516363f8ca798cec8c5f20ac5888af31586046457f903d103218bc5728dfb0a8d18be40c8b110d2e2b0c98287e7071a0e5cb2e8aaf0c5e2a6445983e0a07b20ac5798aff0b7e2c4434b8ac3023240f47c79634a07b2bfc588881517b22b946fdc33d1b0716fc34b903c97b320543f393f7251920ae08c882b18e62f64a708dfb1b062b326fdc82b2d4220ac2ec87c50c1e184c08184ef17b20464b258b4915a237ec53e8f9f15560e4c3f14f9f867a59a26fdd07515563e6c43d88c5152a2e346fd4c6590323e7a415c82b10322f6408c87e7071a0e5c632482b90562aec5668bd91b0739ac614482b97b2538434b882b1b062f6408c8b49261a3e84b4f8ad12a5a2b841cd83df067a13243f18b130f6e4c7a415c82b17b204649b5969f009e572634596bf0a6d4dae4158bd902321f9c1cd839318c94c9e38f83df0fda265c48d8d98a0eb0f7c19b88709b330cf46cc4fa19692511a415cbd92c6e1a5c41586971b062f647d083912c7920ae6c18bd902321f9c7d087e302321ee43dd882b0c721a2c211852f095e164c2874fa18b7e4bf444489972c9e1c7c5688a7d16e22aaa6c1d6a917b3046440a96b91f425724982838d072e0e6463992fd17b22aec57b8aa714f22b7408683e51b152f6697e8bd928822a6c5428a6d184a2aca5ecc69717b22b64551936b15192f6634b85bf10ba24c4b578945116623f449389532d76588c67b965b220a2f6499390751512360c54f55c9902a04647e395c8ad671a4c0c781af03b95726b5c8fa102325acc55d944115621a5cb60839307364fdc54d92fd150a572455956c195622adc08c8a6d2d824a3455956c1899213e422c8d89150a249c1c88c1b191e2a6ab59d6b91f420464b598acd085a0cf4b60839307362a9c54891ef2acd5b0657b85bf14f204345c088c711d2181c27c928d15b95aceb5c8fa102321a5cb598ac907be5b041c9839b27ee46ec56c56c1867a2b241ef8815023229d49468ad9099221c479f8aa307222a32b59c6971f42205408c85bf2d660e4c1cd92fd126223044a993f7264e56029fbc8150b724fdc0a091812d7f14d42539480ad67205408c96b3251b20542dc8693031e537c0ee809b01324a34b5ec7ad0f561ce43bc56b3ad6610f419e96bb8b7e1a5c0584fa195d63e84982838d072e) (ReplayFast.packedGroup 6 0x21c65868e5915b911be32e956d0f5e1a5433883530d2e21c4a66955d03de11bc4d286ef12525b1457f95b915c95b16aae89a318f20d4cb27871d0d96158cac68b1315f2396456f54cd88de1b9c2d2942915f245b456f446f88de2bdc56e916d90023eae5eb95b890e31a5c32e956d0f621ebc34a86710ce645b4aae81ef134a1a0445b86f906a63c6421e96c51f5621c457f4fab9f560f94a6696bf14dd5b1658883e52c1945b634a8353102a1bcc8b696b50e3a1ccc58b9309159d5ad640a86f30fce16e469187ad0d9a00541628269046545b634b87b116222b348b6891b2d434ef48ec55a38e66348a7d0c6f51d6d21d61b086710ce6197443a8ab728824d5c7d08ab5156e0d4cad18ab309f24bf49e055a3a882302c55f87610ffa46ee8ce89a49f432ad430d863f15620b4c51e89c9140a3e8455984f92b724f0481b892712520ce419d8c1b134a43d44008439105e2cbc48785b50a7a12ec42b4fa186a646ec55f87610ffa3e844d251bb95622b0c1a98d230e3a2ce44cb8fa1a5fa222243ac63f10e935ae1ce87e690eb0cdc1b086710ce619741a98d6b219621d457f85bf111624c447489a32b722b946058fe31c8347044034c0baa7e1bccb0b487586a619cc338865d1ad6432c60588751f4207bc37786f91c822bda43ac81910ea07ba720c3370b7e2de472094309f430cdc7d091ba98170f941a98d6b21960cdca9f95a3181616fc44588e92b725a8437386f315b95a86b0b96a098170cdc53a8c0b1e755a862df888b16f223a427c965327a22b7ab0bc5b9128e58460289252aa7f31940ed8399262254faad1c3e5066e568c9ea961115b2251cb5a56119a46251c38e8e9d1519568e19b85bf23772174ad150cb9dce2b9c86596a9299e1bbc63296c4a19746ec8658c6503b60e64a9fc6f500aa0232865c947219546ee18f86f31db61dc45764d6baada35ac564930715fd35ae2df833706a635ac445885d126223a44c889a32b72593ca9f871d2c2246ec691c8150de616e46915611a13a2b12b06cd6514f112fe18e84beaadb2b1c9838af2a4e32c5c1f29270a7af350c6a6942e9f572b547d58a80a6230e6446c4ee78026005c77352d9aada281a8ddd6112ab9443e0098017002a25da7d5c3d91b593ba61cd8ee89dcf00544c64d6b95aa585c57f4cfb95b20f648dd44bf8dea1e921dac5c909f62de21b0c16f023212fc67d836116322b0430d8697161e443c7d58b1c86c31a5434b8b0f162a1ccc560861b221e2c741f2833706c222dc21e960c86c31a5c5878b150e66206c560861b221e2c741f2833715fa2bc41a983b506c229fc8e285a4876b24744cb83b499f712fc0b78cfb161e26840b78ac1066e2bf457885bf163a21744c883b486c3038464792d906c133ee25f816f1582046431f833715fa2bc42df8b1d07ca21744c88cfb1dce2c6267dcaf115fa16fc42e88b31036360c57191c51aca29fa25fc63f097d21364d18e62897f05bcb508b1d15a605bc58a869f0d2e1a545608afd15e216fc51489ed0c3612fc58c884d01c635ac75a484d8d3e1a7442687270ec24c42426c3d9066e16fc6b38997132224744948bf316d6209c43e88a5076e41940ad81a50c0912fe0b78b0f15822bf457885bf145229844f68733206e213448e8cfb2d0630a45b593070eda19ac25f4cfb8e6605bc5608119109a22dc578907514fe48fc19b8353054e272c9eb8a970a1e16942dc8cfaad4305bc569816f163a05bc5608af115fa16fc19b885d13223232720c7611c815a0e07185eaa4731c8c10b8baaa453170491451b9a1b648e2782c33523711fde3fb8f04a6d3104c9b454cb8d4e532ab2ec5c10c493ece3228fb2a803203ca008ebeabb3194c61a541d87020444087941ca453009491451a3a42e468aa5bd39d296d4ca60b69328a433029c90c449f8076127aae9c7b12ba550ee356943aa06f13f481b4ed79dae3192189c0a70625472e01391caa97f165c3bb540d868e52fa50bc34d142d2ed600b8bb496c70a7c5b1518f93f250323fbc7f7231d2d763858b5ca62b1a2498a537d80f64df29bac24726e94da603b9368a2bf0d1c8af42498d3e09229a2c6892689571e22395d8966f51dc59b557780f6571aa65c7bd299551861a69460a65f206c99755178f82545a918c0772461067e2e8819e9b6f0c846db48558d3e2152a39c74d28e550de1a49436aad31edca0152ff8b724bfa887c813221d3d3e3548f4ea7930d249e4534d813a4d32924c5f5249110664098418a6930d1c9a4522d835a48b2901c4a9240501ae167806aaa7302940538464a04b1cec81242498eca092436f402f8eca00bc36f536b8ec62cba91fc7332ad105be31f816e9817302c6b251678d421cec36590cfa6d61b3279ac7bd0bbe2e7a6e8cae7158e36645394d97ad062692317cb0b15be374454943519e6a2b9a0b7c1190c5e05bc3e285d90c1e31cc27787dd0fc6184c40a810306a20e446cb86a12d42545c3e14d97a93255dc5588a85086a433a1a8c16f0bb21f1430981030c5e04643ee881518e6365c35087c3019e0d440fb96050d99365e97e8abd29322b3c59e8d971349362e83b822f050609fc18d825482df04640b78d8b11430e3445050cb956a2b9c53996a315ae2a2ca7a810d09f24c847c088c50f5e54e26cdc5cb1b3541de114923e9b1705bc317811918ca))))) (q (q (q (ReplayFast.packedGroup 6 0x537c8c6829726aa58cab87cee726ae443c69f89712d3a595ab86caaf2e174c6c553570993ca288452c8b5aae0f278450e8a5516b55696ad286e0ae0b1f142ec860f0c26141428190910bb257b4a949645088e4ca2b81caaf066a2abc6e78a809dd70e5c40b8eeaae0309541404f959d3226fca458f9507615bfe1238a86adfb2b0c56a9567153140be8178b10adf71bd4b72460d8bb20d1c3e19091008605b4b64867b0c1a004c06983672ab14b4635292d0aab355641e94dcd8c26183c08a85031b9a4b447a356f98f5a1e8c1778328adeb12c4b7a56c3ad861c5ab7bcaf316222b9426494329e1f3d1c08d8f0eadeb176429254eba9d6268aa8ad515159942461a69090ade7038409856d794e62bcc5988aa0a5f7176430786132dae141497d56d58bb2183c309927b2da95bc63aa86caaddf5a1455f56ed959a559c54856eb87263062b74c1032a3b0e047cd9508900b547479d950910095b9e37c96e587363062b71c6ef07223902b70cfef279d5b7e19a8d7ea5f744dc97d8638adbb2b3c58594992db749fc54956d983220402af4d5992bd15b5e2ec860f0c2612bcb6ad1370c715b4e7039600ada30b3c21456cf8f8a46829fcc6f90fb93bb69fc8eec9aff35fc3ff50b3a1661fba432c8651ae9592695683cc83e71a5c0f954e9848e10ac9ae5477ac921a8439e854529d251dcac656cd873227e2b24c73d2c91441e48e88890bd20d0419f9106ad970d0441355e9a9322012a0bc3470d520a7cb6394170ede00540b583d32bd24902b64c16d0f7a293cb61863899af16fc66b56c78ee20a74a0b56c587221be49e756c38a8a4902b5dc7471da553be03c94eead571b34367857129b653be03b8758a9371a841a3822929353d161a394ef02da3d14a06836701a55a8603b82311741599e920807d02ca5032b2fc3472482490c1b782312ade5032b1ec3932bb553a6350873d0a8a548cac694e90a7e18e40b6958ea6f31bbc1c89378abb70d1c920924306de08c4079807ca9f753ec36955a38f624762aa4c4fb2a9155863738d42aabb10c48bf552b82ca0f52a79c3352d424d12a66d4f5256d180e3018baca2b345646f7541d866a10d4a0e548f8df2546a31ac54d0c6951fe2a6871aa8cf13bc297541f8d2e4d129fbc8010ffa10ac3af8f5ea68b359c8ce8996a613152ca33965ea5ab0cd497c51af8a9a0a7c04950cb8dda1f9a6a6c38d10321b9c3f3460982de19cc33880c90cba18245da82d30192353484dd63715ed3536b5485bf1a9a21c443a4d4d8b7e206477b8d4c9f631a5c9874d4d90ea3cec34b869f134a29544f08a911cd6246c4948dd5048e4fdc3718689822254aa304c16f0ce218240b78671071a2064339868927aa2be469ec31f268a123c31e93be8d1305bc338878d0cba1a22605c111021e2cca344d09b0d2e2b747d895b88c131e345758ad715ce197427c869713aa292479d88751b3e26942e489291baa182467445a588de20640b7865d15462a842d2868920661ff44d289292b722a7c77b92d48d1311bc6058aa88b4b05bc23786730cba2a9c2d28aab16922abc6a68aa88b4b59fc5508aa30b7e54fc2d28a6a88df05bc339846f1536510455a8d3d2196197455b8ab1157e1d843fe89a5125256e455986ed12362af43508dbd14da0e4cb3e8689011a46bc02787b1150a091c8ec51af9baa222419993792d55432e0b78d3d0ce21b9c3c6963d157934f60b78ab50ce2197431f8abb156e2b0ca70878d16ea2aca3c6c6f327a111be86591af08de202c69e446f88de4c240b7865d2aba268c63c89a512361e34a0f8ac9191a2bfaa0fc65d2aba2694494891b2b7251fca0f94f315a9507e32e955d134631e44d2892912364ea4a0f547f8dda1bbcac0541f8d3e1a744e68a0914822b449fb810f104246e29fbc7af0c161b64990530982de19c440a86e72cfa4f44b1e96bb162d11be237816f0cba55744d2891b0f1a426c5648aff2612559c38e8af9151a1a849ebc6ef22b91e365798dd10f1a0e4c377948e88df05bc33888150dce59f49e8963d2d76014cb61846ea7a320542dc87e7246a494a8d7c63f02de19c4339865d235e2b2457f8af727aa4c2484e96370e3a269440a8af912361dc425f9567151946be0b7865d235e1a5c5669307162149c6a858acca35f46bc0b7865d213546be31f816f0ce619c47738ac70cba2bcc57696a9261220543b8871d097e348ca3f50cb82de197454e863f260e2aba84dc5bf10e93e3e11786f10d9e41dc9bc84d52ac13906117907704ff0a0c13f82eb04a9350e350909a8193350c6a680c88fcb0e443f24b8b983631e44988c75171538765649161151921d67c78f3a8b4b0cf48d7446facce2bfa1b0c3610cba0d4c339867110ea1ec42378ab7156a4d5c34b8abb157a169440c8c0b157e1d843fe89a5123624a4adc8ab30dda3bdc6328a85283e29b2605c6e727a1169655d8abd0c7e2b0c55a83531562169455f87611c3a1ff22d2d5a3299911be33886730cba11bc9eb87b10d2a0d4c34b90cb18161694438927115fe3f8c57295b912522694720527187ca07bc3778c652bb649c43b087fd134631e43f6871d27ee5632438c6970f5e21c457b45a586a654fcb6286e70b4a49c2b62cb1115ee2b7453c83e52b72249c6658d649817206460581ef1def0e5c77b556d83b60232237c63f08dd) (ReplayFast.packedGroup 6 0x13e426490c29a432bfc5798aaf1e0a2a02517c16b102a1bd475b92272c8a04740df81cd22ca1f722d2c0c3102a1b9c2d286710ce628bc931800f2b7634845cd82ed05e633cc3d2874926853486a3881652ade1d54abb807d0b6e34846795471868e32ac1ea924105d233ca966c2ed0f55498e51785a50ce619c406186e7102a59f43ee96af28ea498c5cd82ed0cfe1eaa931c7bb0f6e489c93181651742439c96652638c824592517c5a50ce619c406186e7244e205475b80532dc643dc18e8cf324c6059451783d72ab24f963dd87dc945f030c91385a50ce619c440a86e71d6e014cb7190f712ee19745178b9b27ca12fa517c0c3244e169432e88150dce3adc02996e30ce619c487b8977063a33cc9318165145e4f9638e9497162e4f9456384352dae328a9f2d47115464f9453a5471a8e229bc6d68a9ca8e347d453d4a2f902a1b9c75b84bf05ea35c43dd83d492ef1ccc3508a028b4b030c37388150b4a28bc04e844f2c8a51c4ace863d0c82537c3aa89771bea0e7415e82c72b9e1f7aa38c6e7102a1904a6f8755064637d2517c0c30b4a28bc91394712cbe18f432094df1c6e25da007d2e127aa443c7738971001e34fab2fd59d2b771b9c40a8d6aab3b01543739227102a59f43ee87b70f765ae40b294111a4e2e840a290e713e60f345cd844f05da1a343d554718dce205475b80532dc643dc18e8cf30c82498e18e86e70eaa01f425f822d249e09f287bd2e125d24f54773926312e128beab087332b3a351a2d2c6e7102a05acb5c87dc85df12b427240c38f92030c1b0846f0a8e0bbc30480c90aa32aec55f8b4915850bbe3e4836108de151c1c6881902de19cc338865d1d22014c4b996e32b761a842a885a505de0bb4a2a848f03b24632177c6a10912121c0ec82ef05d2463438a45a588a21ddc51784868aa31a849df84110a8a1cf49ac45478b4a2a6a061c61b074e154433886730a8e2064341863d0c7e1904a6f8317176a004c97486371d2225dc0614317862e4532748cc650732076c04686ef00a926161cc956c90e3062c247462b90320e64b4a45478aa219cc338865d0c5a18fc3158bb52d52151cb69887107ae0d1caac462b8c7e537c2a886410c7a18ac31686730ce22d8ca438985068e4904aac801296c71a8414b918d0e31263e8d086ff0fb921c6b549601213626942df8dd71d220cd443888888f2b202c77645518c7e263c2a896a928ba151ca4c8795161515464c785510c7e186c31e94df2cbe015487b9471074e2d8ab2fc3970dde0c841168c6500a60a0a695c3991a5551c61c689732cbd2d8e58b80c395522bb4589833515f227945108a5915be030c53d498f8aa218fc4c796a90a8e18f4a6f939f1ee62d8c2248447176a51c43de86a92cf551c621593552cf2450e38e875f26fd2d8ea6f8f731e4618c4b3d4b5d866a35925a1ca7d169229e24c7c5510c6f51dc350864129be463414b9355293e18ccac845518c7e2d0c31b85512d52151ca3887bb0f6e18f4a6f829712ea2e6c22793552e362d7450f49758f761edc4d7923700d618cc38c45518c6e1eec3dc87b7168618fc4ba898f003605b4b228639089e18f404e8550931f18fc5a186370f6e1eec4ba89858c7a1904a6f948712ef08c4a6d497592ea113cb02945492eb51dcb2289af13f6293c4ba942502ca463487390b692eb25d44c6897d12ee007c4c789850ec213e42df8435268a4ef47614a4f8a9a537c035949e8c6f2d0c31f971f2d52151c31b945d2e2a57f44d28adf161613248a14637ad52151c52787bd0f82177c2f0947d053e5c8c5cd844f0e362d8c31b9558ae4717842ef87bd284a3d7c79186370ebe0f5cac7871d0fda26445fd87ff2e2b4ddc21a9722949f5aa42a390912cf60d3c0b696450f8610ac52796c907ae5c5406a80d302061fbc4cb8dd712363614748567ba8fa1a9c2a6863d09da287c3ba967b0a195c963ff89a51346375c63c8e91167249c2b91cb4915995c7e5a194df2e4a113cb8f87bd28de089ca31571f8c7a5c7c5a19725089e027471b863f2e455c96a6f971f0c7e59143189723a5a225e435187c3068e521ab90cb3915515c7e350864129be4634b0d949f052e4d54968854b0c661534b199645012a1ddab8ec2d708bd2d0e31f809b02d62d0c3db87b90f7618e431e94df246e158c0d8890116e65aa42a3971b0a535174294571ba6aa0a5c03583d296e71b3c16686ca968718fc5a196a90a8e2dccb8ccf090a5314a43f55717a932343a5b9cb43013602643bb863f0c6a5c5c5b9863d0c82537c848829728fa28fc994924102015c5e31f863516865aa42a3809b01321ddc5b994df21220a5ca3e8a3f265203ac1eb80d52e2b1fbc4cb8dd71d225c4619a90b29e6b0d3c02e4b578c6a05acb229425012518d604c809b0c692d0e31f971501365c445ab94991e6a10ac5a187ff134631e458b863d0c82537c6b387ef1c6e03f455483d7068e08c41b94f3582d65914a7b811d037e5c5c3e1868f068e35c25abc16b01361bbc3ee868f0c7a537c71b822d023a3cd40df863916ae154435186ceae2b026c0e897112e260154b8a967503720e4c0a2819301fe18f471b5715813607449b8816b2c8a53dcb8a97178f824feab8ad71300aa18e43e192d10c82158c1a380ff1f761f6c0a65713873625b2b88c09b01321ddc0b586a10c82)) (q (ReplayFast.packedGroup 6 0x4e7c77dcf010ea925e6061800f05de251c02a897916aa575a71bcae715ae55545754b998b625304a6f4b559dae19cc4c24979928e015431e939f12be18ac3df87c1063a4c245ab9412863b19c4339941285df20543738947063a16dc9cf894d0f4a0bbc19289f3253608ca4a6c74929bd0bbe3738ea305de1b3218ec7ab03fb0c94a6f400f801e0c741a381fd05ea0bec1e685a58c7a49020fec0c3102a16940fe831d001e0b4c913897908560bb41798b55173238dc2db879724824d0c15394fd040e2c5ca178b0b15be2bb45d68945129a2e0c5fd8c59186224144cc880115f22b3c5fa85bf0cd63ad48828c9b2cb643d45ad4e378186489c007831d0b4a07f440a897905e62e649ef918705e60d1c0358a3f2cbe544a5ccd6c7282e18f43539241147e02525aac56d0f4a49049a18a3f00ee4c624bcc9df248216dc4bc49df868e32ac1e6816502da4ab4a89431d801e07f406185a5063a1d7c3b88adf15da43044d295a88f0f2b1ca668aa08c6b3bec40044ed853a18f427695e72c6605b43c344ed8e6e12042768165280e1e1a18ec00f03fa030c91385a5074e205418e932b05e65bdc71b85690f2e277c2d0809d0a1a0264a8187750e2a51bc04a86950f7e05b451f83d70c6a2b1c55091ef299918d65aa850b1732132406a80d302064f8c564863515394f8e3f78be7132e2a8c6ea95d3281d38de9ef871d278e2b7c57690c11c6d4cae18e800f013a14340fe80c3244e16941d3964512f215a43c389df2ded43066eb96a7161525e640a94df051e0c643d482fd00d625e218ec00f03fa015406192270b4a0e9c40a96f7063a0bb43d2871d278e2b7c576942f0a161324a1e8e37959e265cb90431d863a026440a96450242190434680ff028a35aa4bccf3904a11e1e7af877501290c7640a87ab0632537a07ec1652da1003e0fe85a5018603f4007831d068e25e43c3844f2c8a18f432092412c92536a3c3c787054a026c2868779282e18f43ba924101263dcca6f4979818616940fe831d01fa43042db85b11c6e113c0098017002a27ec4bc4e37a4820d1c0b583d30c82537c95682971c6e544a860c347102a4304227964522da1ea431e864129be4c6616694daa1832054861816b068e4fea18ec0c30b4a03f40078815063a43043c7844f218706c434950c1863a030c2d280fd102a113c0d8869303fa1694061922701fa003c18e844f037205ac3cb94df21822b7c5768b0b099250f4a5150c1874e5bdc14b87150d2a1efca6583d301aa0f5c5cc971115412e665aa850b09921fbcb88899726562a8a285caf7159a142c5534b5595b22b1454f850b8b7e4d1218ec0c30b4a07f407e831d0ebe12fc861876f15be2bb458584c92d4e25346188daf15f10c7606192270b4a07f41d396f7063a142c19482c9058e0af464c89df95be2bb458584c9287a4302285c50b0b4216c4b2b93d5221e3b9c51d8697099218d619a940e8a17591440a87a90e3a4f1c56f8aed230e5b4428583cd07a20ccc1a6942f0c664f8caf884ef16165a9c264894516aa2ecc6ca89de8a1721445cc801d002a142caf8431d83fa1694061922701fa591440a816b16ae2b7c576831d073a04740df81cd22ca1f8218ecb5702d607440df94df0206458c199959907022c2c4608ccf2d4d03f632e86710ce6595c9ea910f16ea3b9a007c1fd0186205418e800f089e026c0b580fd0ef218d4a0b80930c7a537c9208f7281fb0d1c9ed85b724820f4c98c82c329bd003e0618815063a59f41a381fd0b4a489cb22916d2b3a12fc0078df50ede461ca6f80fd2aed56761a3856d0f4a49044fd875b230e0b34a89431d83fa030c40a831d1ad5504e4b88d3f2cae4f548878ee72baa28ea18ec1fd00aa030c91385a5074e20543ee96f7063a10ac227809b03a206e40a2863d0c82537c07f8e371ee612041eb82c70f4a498e3af928e863b1eec18e916d86520af416383cc863b59143dd831d0ebe12fc8618df529be01acafc50c39a7e4b8493f9656897f026c5ab8778863b4f6c2b687a50b6248dc0b58165002e0054240897883fb030c40a86f5145e030c91388150dea3adc0fe865d0ce219cc8b6831d00a61694861842b1736504c17984bf0f5615b413e871d0b420b343ee807d0f7605941e983d724c62b1c5798aa128e30d448ad52639a4251c42df92632b3a2b146c18accab3b16fc8fa96bf14d5430e37a9227102a1f7418e86f50f76430c25f856d2b3a1eec8b283d5053a461a8b6d2e127aa443c773843522d907f606188150dea3adc02981fd063a56ec1c8964d050556ee06181fd063a026440a86f51d6e014cadd8b9b282612fc13e965f859a537aaddc0c303fa205437a8eb700a6489c3ee831d0dea1eec86184bf0ada48dcacec16500fa5b4497750c38132027417a924f07aa0f3413e816521cd07f606188150dea07f4517c3910fcd07f606188150dea3adc0299227145e113c87b864129be0c8c6fa82c3059a5b4413e81fd079928be061809b145e1de40b586f5244e20543ee864129be1eec19187a505865b441e94a2f81864f1c0618a2f085605ac04d88150dea3adc02985a5244e56743dd94df06460a5cb5e87a507a616843af83d7059609f411e8d2121862b1c550835117cd430ea3885bf2dbe430aaced0b5018551c65648aa313ce29d2931c335218729ac54f8aa7021a) (q (ReplayFast.packedGroup 6 0x1be443d83910f6e1f9c9bc880b2d520474215811f162e50bc84d95fd0b7e2e2c4d1411f868e13b408f82fb05da0bdc179827b0e3608ac2a2875c823f113c0b5971b29bd0476061800f023a09d437c83910fce202c1a3887b0f6e4de4294411d8df20e443f3880b04ea2c5a061c00f018610ac286811f039a047431f80fc823b003c061811f039a143421587952d521dd484d85bf065e142c08e90332a822ce419a89971236222434b82368a171c74a2a86950a16542c38f934515550cbe2df842b089e026c0b581b90eee537c14b832f023a1fac8199541132e267419a8be707de247445b891b1072289c1ad80371b5e08dc82e94bc865f1c7438a86950f7e532c28583d301aa1c7c1eb97111555047e28680c3085618fc197811f28d2542c1f7931a8a1b030c215863f0a1a1dd428095fd134a246c3c38aa9288653cc56745018d4214023bacaaf15323f8c348c3350c63091c6bf450d8c7e003c061842b039a0cbc286856da9d657f2286c6a101861406b0284eda6aa537a197caff155e2a0494a88c1183642ba0e6c04f073659d4227809d039903f6a2e949901fa04763ff89a3134e31e473a87ed28d2542c1f78d41155503f65888b1b15aa2abc8ac8a988187030c08e863f2d5203f4169909b0b7e0cbca1784ed16865c5408695fd134a268c48e891b125222240158c9b252a49648ee8607220a0cfc51c8b2f09f616d2276cad5155e46ecb8b432f8186047431f96a9023e0f5c84d85bf01fa0a74197865d1e4628fcb00947d134a268c5a8892918f21c746de8b3715010cbe08e863f2c8a03f414e80c32136047c1eb8f23079a51f41998b970e3a13b456a8a81215e3944710411fa1365aa42808b432e2a3c14b85411d81fa026404e80c3001e0474b5481cd2b0e5c5484d85bf0a1a197408f832e8a1b561cb0089a5293a246c5a48237959a53cc553411f853a591408f8f23079a51f43df854d172e450c38d411fac8a0a7431e94df00d625d43188b51023d073637c804f1d6e0e6c929869101190476061800f10163bb478c96dc81fb030c00781cd0c7e5aa407e86f904a6561c5a19715213608dcafe945d2932269ca4e8acf1cea2dc46a040fd801e073431f80c301fa1dcc08e8bb52c8a12fca3e834d0a1a0f3414994de8a1b0f5ca4c85012e2a4a3a280cad5086a348225fc5ad0a0253e4a71411d8c7e047207ec1cd0c7e030c0fe8bb50a96591425f947d1e46509407e9244897f152c007863f018614043538775149e18f4a6f84b9135e527c199871d097e13b684d8b432e2a31143f544bf962242bc34b8dec839b030c007863f2d52073412995872e2a426c2df8237065f50bca2e94992bfa26944d3949d111239d419a8d40846f0cbc0fe8bb52c8a08dc1a68f23053e1aa42768204846f16b4338947d046e14043538bb9149e537c3af829705a21ffc38e8c68839b1be402795c91d6d047e84880948187003c37680c3023e01446b581cd013a1a2c92941cd823e030c31f800f0dda12fc12981cd21ee591428644bf818618fc25f411f8186003c376856d0132047c5aa85e1069e05b406996d92ab12d565aa86a30d4a02525aac099013a2d5404a824f044651825aac4d516e6537a59bcb3716722a8c6e18a6a966f56f4564456d801e030c31f86ed097e073487b964516aa15b459b822329de18ac3678f3909be568403e4b558d461a9404b4b379d5a15b2315d4ef2da115b659b84d5012d073631f86ed023b19cc0b59645023a06fc0e691650d1e1f7225fc1fd0ada43da0fec67316ad030e31f800f0dda030c0fe84bf0c565914a7b8b99069a0a641e683d509da0594b6886cc8c570274350829d0c560be45aa8b991a130d3c6844b5596aa3c8a5cccfbb09aa0252315c29d0d423b441a7862a96ab0d3427694608c570a743508f5f0e363eec2548094897f1bb431f81fd04a618ac25f90090f6e1eecb22850d28ee12fc4d7854b149e01acb22958e8c57094c376880b03fa12fcb22850d0adb152c3208b6329bd1436a7b856d0c5625e426a84df0d92143404b49798d9e3eec4f9929a8c571b2c36684d513e650b41e6456d8ada1b3c36594ef21cd15b626a84df285a025c27686cd0a1b56843ac44ed93e654ac87344bf802e005451d80131a7e4b8400f831d886a0cd4177c2470ec235fa0fec67302d62d5cb2294f729be18c4af58b7281871bb4027839b01860264b2281212891030e9e7825504463ce49008282801f1f240618815001e0d840b7846f0a8e19c4339838d1a9a18249ab8d3d1579003e061800f03fa0d1c77183ff071a0dbc177831d2ade0f4c4a392ac863b319431586f500a90bbeae88ee283fb003c06182ef0856112422381fd128e01545aa941312f20c743b793c717310c765548af925d629ea0fec8150dce3a444a3831d03fa25346fa431d9dce25c49ea910f147634fc08680e1008e0cd41238d8c85df030c007831d013254fc177894712f213b43af8771285e2b7c25f96a7128a2ecc95444ed8186003c18e82ef128e027404c953f0a1a15b427695d6897f2bdc2df8af7097e2a9a2b6c31f102a15b43d5868d22990bbe18f88150dce0bbc67982f5273e4f941e6497995420cd471b44bf866a318a18ec0c312f2003c860894700aa2d5418e84bf28261dbcaeb530995ee2b74a9b8a90a183205437389472d5e1de40fe8cf31bea) (ReplayFast.packedGroup 6 0x6640bb908a9d2329b45ae8a9a86f71f3c4bf8c59168a261c5c6898118f20dec723c7250fd50dee63c8eb50b7e211c72392150f6213ec1bd4e478b7e4e3c34e869f1d22021c7234ee7a9aa544a715c8e90c0d366e7ce80e488770cf479695491b3638ac410824d0876043c1c34eb9ab1224c2748c8471af6209c715810f2261395e117838f06d939468868c9b0f021dfc8f38bae9c6f0cd49c749b1807600dc4d88a149c572544410810f23b9278e06a89e29c0f2b8c2648b0e9be32e84116807c86f7288c1bd86e087b741745d78b5907b611726f6c3db16b136f69578ac48d1316fc4c0897f1262316434f90a30d123fe267dccfb154536b69308a6896f30cf45bc4d4d864a1e926a0c2e90e2934f64608f029a5701ac9bd4d2199d62c42684c6f1275d31161ca8f0697ef08a49194bd9a3f62aba5dccab31576396c55b4b9984623faa5abcc7919962d5a1dac69d07692e5e9038b1089e313e40868d8909e2213c3d787b30b961d8c3708b810866255a5c9c32304560a0a5c8c05304f92d5eb278e2b1775089e35282270d992d5694b87ca966f481c5854a5795f22b7ca9b8a92949f2fdc2914a4b96222abc8798a98947f2c6c54c8db315a9285e561948b15a927ee1a3926f080e0afc1e949df87de5c424cac69712f30cd46ca82151be125d634b883692bf1a849a942d583c602dc16a494d81da17da1abc0f707260d5c1c98b1f054a1f8a469cf2f1181018603582cd00c122fe1c89452906f18b43d984588f1b29bc5648ac50c5a2a1a3c3c0d502591d7631684f90f5e362231bc96f0d2e18b627c8247021a4ad46ca4609973e3eec119807b09c9169675c8a0a8adb3d9c55f44b189622a9a2a3ce070ff914a64c294128a1b1fac3f7871f28d1142e0a0805089db132456c8d7714e112fe63288190a6a3bdc02844b195d607fcb06446f852e1ce438a436180f222fa179cff3155109d604e82378136113a101c29307a507fe19a8aa682df10d46bf411f8df20e6c97140fd89f2474a066c8151f410326a8594688187003c3e2866f02de030c40c8ffd2daa5c1497d40c3801e19bc0b787c50bb2184c292863f0192030c1a387c3096203f4282887b019a561c17983470f863cdcb64947c819b1f0c02e80cd29ed03f6337816f068e1764292927b0c7a1904a6f8639248205b4a898225008503263e2866f0bb2184c292881526de1f743f0927b0dce1bd4a6f863920a65b5409c86930b621e5c3d08a671cae1f0a061c00f0cde05bc31f87c50bb2184c29280c32d525c3406485050a06047c3b988d300860d343e1820303fe505411b842b02365b9c07e4237869a295c1e683d5058e578a08fc1030bb24244a3e95292c8a0d3c0b6811526520cd4215955907020f5c4608ccb023b2d7428040c9801e19bc0b7863f0186032458b97150ad90326007866f02de1764292927b0c7205b43e294df20a618fc06196a909de4244a3e96f516a21c6c38e875f01925c54b9240c995ca2e4458840c38bb219bc29287c525a2030c6e6850325f63cd402140c38bb219bc31f852524f61904a6f8b63290d003e3e4800f01860d840b7846f0a8e19c440c838d01921e3486586090aa1030e00780c3023e236498886f30b720e34b0b8671260a11b408e411f818620640078ef7023e0d1c77183ff071a571c9e590cb091e0dbc95681db2ade0f4a08fc0c3103218fc0078ef7074e047c224844704ea2ed433885ad0d2611b4a6f81db0fc21edc11b871d26aa517211bc2372e1909d622384490856206477b90cb04ea19c498595df002a004c69f8335065f0bbc00f4275888e112423685ad0c6e51d20fec8191dee3194b08411f818620640078ef70fee047c0fe87530ee6591431e939f04ea1edc3dd9237079a05ac0b2899500fa285cae2947d097e2ed213ac0c3001e206477b87f7023e07f4a2e84ec83fb030c40c800f1dee1fdc08f970d2d5207f413a865d0ce22ed414e8d09065e04843dd83cd07aa0f5c6938d2b213636b4280cb4315010cbe0618819001e3bdc3fb811f03fa09d43388bb5053a0cbc38e84edae1a0e9c3f08399046d0cbe684964716a251f213ac00f0186206477b87f7023e5c341d396450c7a4e7c4af8f230f7651f43f08b9707321c7411bd6a900a208dc84d8b43106e1faa11bcb1b286612e45c9411f8186003c08ec8190dda1f743dd87b71dee18f49cf923712f20f340b284d513e601f4afd90b68187003c06188150de616e43f3811f023a4f44b3e86712519047e08f86732185047600780c30de620543ee87b7023a1bccb4f86710ce62534b5a411f97364b34227411d97b218f431692368187030c08e811f046e09d431f8b1705e72c2ca4c96db2a1509d600780c3023a047c11b82750e3a10ac17942758dda0d1c13a87b70f7a1a94a7b903d13f205b47a2840704625564a7d42f3abfa269c73a9499149508de3ca8501046e18f4920875d00ee3dcc98c42378a020d1c27686a90d4e51f40b696c90ce219cc5da8b9b05e65b0caac411f823a030c08f85a513bd0736b8b950a823f0474061800f0dda18fc08f81cd0f6e09d419785b309be14dc11b8050865f0d1c92095f90eb109d636686cb045208c426f9666846f18f4b1e41cd8dda0d1c81e89f9039a00642f0816d22c63d120e6c63f068e53dc3e1948d04525aaa08fd47713f504760618347001e)))) (q (q (ReplayFast.packedGroup 6 0x2fe2a2ac81709f21d744b883990fce265437396568ebb091c19a810d0eba514e6df8f028c6f34fc19a8817002e0054009943d1ef24f544b88d33221e1f743738636a8871f14a1ec5d11e8d50b68b289f8a8471bcc8ba541b8856484a342c7db0d0a14d2a0bc0f503ae0512a09c5b90a61503e03b829726cd3bd64088ef4a6831cfc9a0540792fa4fee7db9474a7cb489c4a149af87fe0f343db801700261d7c3b0816328ea4f94a0d89aea7cb2cfc1ff8171245a01e40c28cd50a9e49bc95687330e254f8e2cc85052da93f762b785f6966b043c59a86e30dc21d947ee53d1832a196a68fc04f071e045c08a8d1f00854f1e97d90bf16114f162619229a4521ff27f0c7c51a153b5e3d9835c92031f1463281db1dae261404d89009b5b0cf46d68fe1151936b619e8fe11b594b1e3dd92c6a767494c04d8f6303bb1a4c0c781dca75f1f1437685b9102a4f44865809d071a48d49ed93858b3614d28a0c335168a21746c2837f0b9e17348a0538390323bda396c06b032a1a9c396526580d6065435386d10e5b15bc25495e500f9158626d806b0da10d5663c8c1b0b821fbc3f585e9057606042af8d7b105a01a443188f512c61cb493280e506aa15844985265800e02e4932472d983617042f4855f09921cb29bdc007016e597488f85818b0214ea71dc5d118da38ec93b8f4709b63d12967c1bb029546b68ab91ac9bdb07ec1a3844f1e720f54204817087bb0f746f64a0ba59e249a062ca0b018a16929abc6612145378e48d8de2a6ab0f4c1e681b517354d0e21583cd26553b7e76f929b15cd4cae21e9508a637246c4d2925ca6333d9ca688384a6173abc57a52fb95ca132458852ed886a2b2a76fd29b1dbd4b9e33b8612a5c74b6c09852cd8dea305a95ad1271a22026c9b04287866a0a1a954c24709ee1d8c371529da2c64bb41e74f598cde3d6294bd24109ba4fb2940c7eb0fde15640bd9390a457328c21a947a9b03202c91548dd91ba2fec470891b1e7a3f44a8e428787b20a1c6c0525d967a54243ff51c9a3924062101c34d040547268e49126a467543403e51278ba21f14893522b8ba21f149fc8fc70fc24684377839120324724893d127198147268e4809b037634449db51c98236006c32b84e6a03317443e285f701f6031400d8cc12aa618524a6c5d712993b4e390928089e33754494891b09e1362e1238f029a6f085438f9156929f13cc27b8b32824f0cd44a2894f168a227c45e8f0304c2049c1af4d33902e32f212ccbab0f024a7415882592a5d25263e085db00820db22d5c6752789163e19a92228b17202c2b4c7f9081a3afa2b0d1c90e59154e8c4806b27650c0622e845f0602581a274c07d14a63b4a256c81b091d0c6e3df87c1096d00fe01f804f1a6d073e580813396922c1201fc395009e362c37886f90062073c0cf81150ac213a420a9233007e140c2ed831b2a2e183c699836d0f6e04cc115826d00fa121426884ad0aa614c218dc1cf033e15842748115246600fc2818415022e013c2b4912d0636204c8e84569813a163c12a85311b6e134403e44e9a4ba13a4256c1cf022e04546c586f9006215840b88395009e15a42c5831b05ee09e46db822100fa00fc26885430a0612b425b458ba25a114428283ff068e0f4c14b829f00fa00fc26889488ad3045c08a83950bb600fc110901922721142274d25d1b16073c378819f022e045437b8395009e1d4c2c5803f0b5608842b484e90846406489687732455162e2b081cf033e362c37c80310de2013c00e85030bb612b42a9853109a24efc03e822b1b6e53f412a4561872a03cc0ea8b868aa715a425b85610b16154a256c1cf0bb6140c08b804f0f6e1efc2568efd0a62163c6638db70b664d2a92ec1cf022e04541ca804f24ba16ac28185310b660e5494b8b8703aa480294bc39501e604cc94645abaabe00fc1109019225a141429885ab277e0db292ec1cf022e04541ca804f24ba04cc0ea9297225a4804268803f0442406294bc09d252e00742688255254736dc03e5297aabe4e0a92ec1cf033e362c37884e9072a013c5c380f3251a134494b41cf872a4aa495180f7270a073c2fb81210ade4972954c395009e55b46c586f90de21bdc0818395009e06e40e78b8701e64a3403d92a909de3afcb54946d1e2e426a954c1b9251a4aa4a9484d10b6614c2954c1b9251a1bc400e9296a53717042df8af4a52f16cc6a28530a46708841a484152845362e1ca804f2466026c08b81cf1b164a8c94b801d25cd4a5e1ca9233039e2e1c0798117009e026c929827f045616cc03e5233872a48cc0ed8b86a4670e5402780f701d603cc0998d1f2a5248cc29985030241347e00e822120ee347c00a81210a0a4b92919d52909a24efc03e832124654a369df966b00f949761a594c2a4675c0404e809906360a046638484a4034efc9f7807ca3bb006c09051a58b22167434951658dda4dca87bc0f90726063c0a650c386520ba417683cca18324bc4649566a12b105440687f8a0a7202c3fc8ff98ca645f27f9c6a10e763fcc2cd877724f6548a7f9c6a124f61c4a04fc3ef061a027c22e4f9d87de10d46b38517234a26727b9d1ef1c413d16350918d0da208c411493591e6b159403e419d833a4252798c63f162d3cbe7038af09e0f08c43664eed8b5a3cc20b1c01702c50dee92e837a82ef) (ReplayFast.packedGroup 6 0x10d45c78163280228ec19a92131b0a2ed43b586d70db618fc7c19141137247b4b2a85cf1eed2ed69708017002a004c73193e4971f4b8421a832f182a416a4bec32f1826416a156c3b9174a0ab41444239802a005c009823927aa57b4197905b12fa058c40d83270cba1f2c4bf8bfb0ffa20043af947508564c547db848b1b964ba24bec23927aa0cbc82d8017002a004c700865d2bd9180e2dc86f70a6914a619a8b288473005c00a8013280e180c00a801700263fbc3f48529007a51f4193881b0b721bdc140827d2d7a0e2411c4529865e416c3e5897f17f651d46da86030de20cbc82d87cb12fe2fec2948f830cc21ff4700875f267a058a294c6f1065e416c3e589871cea26046658c790a22005c00a80131266236c31d898d0a520bfc1938321003e1ddc3b08e470f06168c3c085a700fa1c9c489817516b125d619787cb20b5180e887832f20b6180c7c1893799ca49ca301d10f09f20cbc82d8017002a004c01e8fef00621f2c4c3897f171a2fec5a28c590c06058c193828107120e5451d89711eb6043494a87fb109d180e6da84f91266236c01987611c02213caa4866b166914a600b8015002600f47f7828104fa0e241ca8207147625c427ac3351b9d0cbe00a8013002e0cbc51d84f512fa51d449b905289eb180c9708435002a004c00b84f5003e1fa42948d3f0ec225be12387ff1afe1e564d287b124f914a61978a3b0c0613d400b8015002600f41c896e10dde51f2197c52927aa180c9708017002a004c01e912d0f2a202c974832f066a277c7b980d512e20e6c0a447958f2a0cbe19a860325c210d469f80150026005c27a832e8f2b0d4c29493d5002a004c00b84f5003e00f489687610f2a25c478c839b1d6e443ca2486ef0b4a2ed4322893e8f2b0cd430192e1086a14a49ea8017002a004c08692951ee6231c48d897d11d226944e98b3d127e51d43ca894292cb1bbc39d858b22cd20de19b93a48d0b38d4371463787060e141a0833f2ab9180e40c852927aa00540098017008600f43018c650fce25c41cb838d1a7e28ec086875d048e443c78185331182231c25c8c1b11d2323c4e991d5131918264e986611f5d180e27a8603221e1bb49fd8bb48c0714a49ea80150026005c27a801f0c0647542d2c5c70b49180e29493d5002a004c00b84f5003e263406185bf1f0616963308e588a53005c3e28013002a3d1c021912d0c2e19742de9443131a13d400f87610a524b8440c8ffd243e25c451d80e10ffa269448e85ea8a530054009801709ea007c3e28f470ec2010c89686170cba16f4a21898d1bd210d44d2891d1baa14a488785a50c062dfc4b746038dde34fc1238b770f6235fa2d2c0170f8a004c00a8f47225a16f47b09443131a13d473792e9011e51f2294c0150026005c27a801f0f8a1d84021912d0c2e510c01e852912de4b9493f86f912c914a64fc86ed0d0a1f7227ac4f528aa443a27ac017002a004c304897109ea03344b244f58b4a18244b88013002a005ca2193d50c06595c27c86e70a524b8421a824709ea59946ca894312b2256c47488c924e6484c49f8a3b163e138cb1e44f5848e13e400b8015002624cc46d80330d2a1ebc3d8869f0d3a4764a3a88c5118e1ccc6458b8d11d21b34371860709ea081c80a8c0a8c13005400b80130b4a510c9ea852925c2182469f8459906e1ebc22c46038026005400b85a528864f5429492e10c0625c430489751a7d18262d2852925c2005c00a80130c1225f43228f830b8e198493093e48c131bd429492e1102a1f9c1c890071475180e40a8013002a005c2d2944327aa1ab401e869709f2180c3dc8fa11a7e283c4ca8a3a8c07004c00a80170b4a510c9ea84f90a524b8421a91a11a1634fc51d82471b2a2e3c90945a5802a005c009898d0c06030c7c185a512de1bd469f85290c1225f42e08017002a004ca50833d27c918262e092e10d2e132400b8015002624cc46d803324fe358c2f494a10ed61ca448c891f123a0d045fd8bb31706322c4cb8ca31b2a3ad433384f323b5180e40a8017002a004c2d2896f131a18240618f830d2e00f431b8a3b1d620e443e2827f27aa081c30192728c6f005c00a80130b4a25bc4c683351b0631049ea4609802e00540098609018624fa304c015002e004c69f860912fa489c4a18637280228ea31bc33d0a524b8400b8015002616944b7898d07b240ea304c015002e004c4c685c10b4a25bc69f852925c213242f4891f12462e0c45e8609147608541f792208c13247c48189191766005c00a80130b4a25bc69f898d099214a4b3e8971048e4a0c7f4875f0b424f6a2d2c511002e51d46a395608a533fbc00b8015002600f43048d3f102e14a451d838d0c6e1bcc373910f12de310c9ea87c51fc250f4b8793490b49310e34b8247002e005400984f919d225644749273127e030c82289710c5a1ecc6c446379fde005c00a8013007a18242948a3b071a205c3f346098dea310a294c353002a005c31b945528c214a4b2b86e728ea1a843044529802a005c0098353007a1ab42945461a8aa443c00a8017002618dc4c680c31f06170469f8353007a44b4a30896f184a25c41cc9448a8c31b9c6395455802a005c0098043007a508a31bcd3f002a005c0098043007a18dc3dc87c527aa091ca2a910f0de64c44299916512e212e44b78215024e)) (q (ReplayFast.packedGroup 6 0xcd46b288b302460d4c7db844b02e61cd437985b91d7e35ac19187ac82e7202c0f786f90fba1a5c0b9444b8bca030c19a8ab908371a5c2e0885c8307195445a417390162e3c7db87b70f8a4cac32780c31dbe05cc19a86551d7e22d45a082c10e2a1d7c87d417381863edc4058b8f26561f1432a8ebf116a106c97e8aa501562a8a080c80b171e500439a86530caa3afc31f87f9058e0b0425a875f0ee21dbc009844b02e604042dc8943153e1f1497e8c6315450406a00880b171e2a6c7db8a9d0c7e2a943278aa10e6a194c32a87f91d7e0b1c16084b50ede1dc4b5e86e70de61bd45538a9f020246d467d410180263edc9988e7303a2060c0d78101299621a4734444b8c7e193c2de8edf0f8a19dc9738943035e39ca0b9c80b28022e3c97e880b0e6a194c32a863f0ff23afc16382c1096a1dbc3b88013171e3edc25987b70fb21c6422587ad0a9e19fc3468931003623040b996e9037d12ce40587350ca6195431f87f91d7e0b1c16084b50ede25c438c854f0036007425994b692e3202c39a86530caa18fc3fc8ebf058e0b0425a876f0ee2250c00983d712e20354644835c92e31a9c35482391f6e423473981d1030606bca65494390161e3c3ee44b58e2e2d7c3d484b50b62153a4a0c91b11121a5cb28493f871a30ba499c4c914e10afe40582be91b72ba457783510ec21822434c7c50bb6184a344c09d0a9d0afe34482bf10ab1914061468988161fe42b9803d068e00641bc88b500fa457c063937c86f301dc0c991f6857f102c3fc8573007a0d1c8fe82c31d8201f4773819303ea47da021c34708160e4c917836d06de030c07980eb00860afc03e880b0ae61fe2197c34702e255642278caa8473025c04a8093065d08261a385db0f863d84353811702e25032021c3470816010a05fd675089d010e9d1924a807b0d1c20587f917b6294c3a8818929aa08a4a0640339c8e2d6200bc35f06b6060415d91e8802b011cb044013865e416c11c8d3f00664b843e9897f168a2fec4c38b8d002a005c0098043225a091c21a838523b21ec465186e10cba18045da4033817e005400b8013007a2634197905b047234fc3e5897f168a2fec4c38b8d1302306c46d8033041220041238c51070a058c3d892152caa124c2f44209865e416c3e5897f17f621543fe876d002a005c009803d131a24cc46d82091b920de43444209865e416c11c8d3f0f9625fc5fd88551a0a1ff43b68017002a004c4998033088a2cbc1238e01017e23e4434803d131a2d144c38b8d1916260422988db27aa2504370802b127e1ecc81385c3070613fc0898047279a098c1048312927f0cbc82d82391a7e1f2c4c08015002e004c4c68247130e2e34370892d0086236c019912d1262485424d861f0c2224fa4a0c98d11b600cc3d787b10d3e1a741c18827016a35a242ac0bf002a005c009803d131a0cbc82d82391a7e1f2c4bf8b4517f6261c5c68981183624cc46d80330ff606ac8648443048e2ddc5c485c90f621a744178383104e250405a87f30cd9127612385c8817f0cbc82d87cb12fe2fec4c38b8d002a005c0098043126600cc89680bf12fa20045fa876d0cba214c3358bb4817f08e469f8017002a004c4998033048e110c22285c910a500f6197905b047234fc3e5897f168a2fec4c38b8d002e0054009893311b600cc12385c9007a1ec419a833d06820cfc5bb8a3b12861db4acf8971017e209c429844502120e1205fc0170026005401e833d12860cd451d832f20b608e469f82470f96261c5c687b10dc22ddc199897f17f6010c89684fb27aa2f144d795ed0856314a01ec32f20b608e469f87cb130e2e344bf8bfb048e172401e8b451302005c00a80131266236c019893118a247b41c1869f0d3a110c21e8943017e214c4138105093a25c4acf8a3a8b9334143b585850dc512769ea82391a7e0cbc82d87cb002e004c00a8c51087a250c215897f168a091c1c189811996010c89680b506ba2f141eb87bb2bda0f3c0c48f58817f47b485d8db510a500f6197905b047234fc3e5897f168a261c5c687af017e00f424e8d94817f1ecc11c8d3f017e388a01ec03d0f761edc197905b047234fc3e5897f17f651d43d98b45002e0054009893311b600cc2e487fd1a0a20043af876d085647b479d88531286209c76889af050a215451d45c9865e416c11c8d3f0f96261c5c681638f661ebc5bb87fb18a100f63d7832f20b608e469f87cb12fe2fec4c38b8d002e0054009893311b6310c9ea8db50b96172401e866b0bf6556a01ec32f0026005400b8c4327aa171c49f80310b92172c82d82391a7e1f2c4bf8bfb1b6a261c5c687af008624cc01e88db1c0220040b18c8f22ea443a647c4f91d961b840d38fc09887005400b80132879310639d86a121312e264bf8b45048e261c5c686df0f620e0c1bf81a70d3a1b8c8648c5919163934086810f22fe20848808b889817306c8088930865b0b241964b8fa7d215a24bac6250ab21faa11cc23925c210d400a8017002625f48fc823925c22e3c9748975130231e400b80150026302c6468942981708e49708975196e005c00a8013171e4ba428b8a3b12fe2feca3a83bb181626e4a6f893e981725d44bf8bfb1002197400a80170026010c8968bb58c2e4f525c7c97512fe2d145fd8987171a08e49708017002a004c49988db0066) (q (ReplayFast.packedGroup 6 0x51be2e08aeca8d32c0456d8a8f154a29dc3988ae8a2fb2a942e08aa0a247026c04c87789fcb2b2c2178ab881a7034c0494ea39d222ad2175c2eb0e9a1cd41348d489cd3062490683cf04020a8a5c8d4971111112e1c8836e85d7194c22587c51fca20243fc819504d201f48be8c35273a0b0416582c726564bf43d687a51bea1d7c327863f0b723b7c1758b91128226944038d530d2e1ed449888c912a6560472d95349aa7448c5804941a5fa25025c8c0cd17210bae17582550ef20074734444b90121f72134c8090dce1d146a9844b0f6e1f7c3fc8195058e11d403e856f0ad63a8c13496f888971d1437388090895354e3a286e710121eb4a348d52a4c329ac54e8aa515362a8c3309260a8d31b9c7f2c8091fc9354e6a98d1285d70be417587a4a8c3063c9b844ad83b612b2a2ac6e92d751d6e2b982cd09021d543ad447b8f4e11ec3d150458ae601ac822544d8cc23802999cebf082e4ccaa24c69f126207ac3704933926629ca9a4c349269143e61c796128aef15dc87c54438f76183a3f2c80d082a425445a87430fc950f67db8b0aa833060c03590529d6f202c75b4c4198824c52a06c9a90c3d13a636584d900f91076376903d0f6e1eec9ea84e9083a4cf278ec80b20a64f8c20e8a5290e31bbc6d54799882a33343a6879910e23c72a03c6a504654fee19487a6a7d30d241a58092a7cb0114298403d8ec25004577400d807a1cec5ed800d032a3d129f1c9430ff103be0778092a7ab1d4478353a5a9ea47629d1c7b70f764de29bed44d0ffd4d963e291db24ed4d261a3834b26b212a4049533d87261e7a7d2c6a10e663e92994c489091e0bb419547e583260e349b287e51e394c56350873b17b6065403e82cb24ca42da620c5650ade3102274c6ed09d10d3e1a780929c5738ac44552e98d421b2c366931f13e6480c2cb8714a5cb0a7c35086cb1eca480c92252e1830e5092958c6a1212201747dd834f09b6024a93ec76f0ee2004a925c5391881209641287ea80db1d8c036877e806723844cb933b1d6a00ca91fca7d15f648e60868ce4a4672a9454e8aa3245f198498e52219d5e456c56544c18b6a13045ac4ce1866a37bc6708b7ca41f0d1c1e951fd867a45bc7b351f9a562268a7b2c7bd0c1b1c542cb8718846f08dc8fc87c5068e027414e9559079a0bec89b91fd06e60dbc30685678f7a176c2ec87150e36159c2a7460d813a0d1c84887c30c2a08d47e086a70c1a01ec2a78f64a3fb0d1caac91370132031c0c2956f065e19bc6604237a3f21f141a39099255a0a7c1b991db0f861a9c0499529018e0f3c11b8013037a184a8fcc7c5068e3b8c1ff838d255a0dbc1e68f7307a6111c00980c7030a55bc89b81710ba24f8c30a51e9a376328a8edc5dd0bb6024a8ebc3ef24b50d9e3de924106ce3f728eac657273934c61c98d30a35f0e646175175866a2aaa7b6c6970986132c0148dd50b82337c3b08ced111257cc3fe81eb134624b488f861f018215fc7b6512da40e1c8429d4259a4721c8c12c4ff99ff2060a887c5c10ef620644058ad515021d8434b8d0f134a222419984c90d5a42e4b868dd7123a1aec2f7820701aa4af2880cae115ca2d2456e50fb9de6014a85ccdd7123a2224852d1d717593a9e5708ea7161942661e983cd036a113a846c7612411411682283cea0b71eec91b9045abf6062403e503b969250c467440c987de032280dc07906c2406c1e7502199de1faa008c5c10fe617a487a80df01b200424bbc29f2b4d1786350923f0e6625dc23787130e2a004ca0c91af0bc2064c994443f8eda10fc3ff4fc38d3a3f0a80ac5d70baa024c3de8d0989c23422808d0a516392c8e2738b230125402e36686cb0462138c03e4fef8e3e1faa7e0c2cd04693ebe3e0920e98d720646354f89a42e27827c1c7bb06d93dce22483cc9ebb11240094ea19612198457f45df8bc2177c0494be3837a3a8204ac5c717c5024e0498094812f0e247ae93bf2465025604b809500253d8650a8a4d13b22bfc55b8afb272e2bd27acc6610b8e3ca67948f3a9e8f4b5c85c92509dcf0f5c23c4ecb8e6e16dc3d14d01a73e1124245473181c2085419a8dcf0e623402739ca831c9b091c6034e35965e25745ac4e2394ea2a3456c8ae7184a2bda6dac5471639360e15e832a9a7f1ebc01d80370c15347e19e8ab699f72fec5a28f3b0bfa3e6a678d0211f35180e027860299cb26e45eb89d297c719845f189b8994303cc2124c8f8a06347a621c33d168a4c8436b824b1f9e21725abc20f000a43b41ad81811f11124e2da9027092617b211cc38f009e1bc472040fb8f761bbc4b68391153a5c4c19987c10f7e39bc6218ad5191e2b2407d8ab126562d5c81140fb8f7639bc56a8a9d14de0ccc3df834f069a08e407d84a7158e1b2c367871d040e1fac6788dce991f1eecb898a6f021a55046474c438f765c4c5378c432a822b240868c8f976a18245654c438f761f0429286150cee355207dc7c109b603ea5dac63b018528ee01b80391e050b9e3fe82e7100126be1ca8ca0931b171c631497d8cee046a4b8c5691287195452948bbacfa03dcaba935e8d171bb4a1684e122ca402491a868b0a6d12ce350873b08971b2c2b78d1288372b8453e8f19152905ce0b9880b03060f5c5ae88bb186222cc2f283350186402c20d8ada82e7202c0c183d7171e) (ReplayFast.packedGroup 6 0x5b4c58b43c18ba217642ee85db23b61f042de87bd0f8a3d141e0839d0fc2205440586ff1e1e401430b927b0a12026c04e859b04ea094c5ce8e69040a399484c4e6993e60a4c4aa83cf1cd205c24aac36112a9401608d9137037250541e79425203627cc4aac62b216d0f067a285dd0bb61bbc37a87991016255430b83c102351e66280970d0ba25aa42ec87989e8b17442ec85db23b61f145e08e6f0fc60e7417596a92e1a14043ccc7991fe610d47a285669fe749c456a4567a3b61f043de95fd0ffe0a7c3af856704ea3b423ccd6a90a025c34070932b0f323d14b1a80c92e213d1607089a51746247406487f316112db68188b6d10dd3b5639383f11da93c3ea4894cf0f323574ab28997132224745fd8d75153640cc7314e65a2d60f526aeca6b03de29b24cacaaf1532309458849558a12163404d81dc928729dc538915114f120263ee90050fc11e665638a6f153a44fc565429ba3b60a6c2b3465394ee2ba456d8aa529662a3a100c9430f7a17442ed880b0ff2194c75f82cb216d033e08080cf0402202c6204201819e1e343e2803d001a1f6c7f9897323b60174307861506964872067c73b0f8a00f42e8805d019e406465c82bf1e89033e35084db224e033c902820102361c6438a8099297d1e363e28e6e8e97176c00e801b0f8a140c307861503763c3a175c6a527e109a637796e52dc60e4487d41018f8a1bbc73740fd866e222a06ec4f9230635ba01ec03d05d61bcc37a805504d21d2c3cc81011aba1e3450794770f32040417586f504d21bcc02a874b0f1a283c07e8d5d10aa20249a3866101b920de3308a8e82031e643a5810105d61bcc37a826910122bac56b8a8b158e1a5c41b8ae71fc22a84a4694cc906f13e4b32922715691e664aa874a8f1b1d2c2e894a28e971e34404874b0f3120ce21e91fc8f331e3415f8101007a0bac37a826915d62ad4a7a86972d4647f23c6c101007a0bac37986f50f321e346ae8ad7151629cc55095cb29ea1a5c023833510651e3697e8799020200f417586f30dea1a5c3c68ad7151629ccae594f513291e3617586f304d247243cc869725fa00f437a878d15122a348de8a688f1b0bac379826923921e6434b92fd007a091c3c68ad914e204348b783828f1b0bac379826923921e6434b92fd0f1a29ac3168aa28f1b0bac379826923921e6434b92fd007a1bd410a8e6514da20dc6af878c9ccb091c4cac04710651e6608082eb0de61bd41348aa715222b745758a7923921d7457b4101807a0bac37986f504d204043cc92271f6e4bf4a1784b5111623046188abd132a2c2c21e8b7d15122a0c6f7d01d14d1265608089559012076c1cc93328f330bac08086f504d220243cc462f885a47f2080c2eb0de6040401e86f504d2489ca0094768203500401e885505d61bd413480fd01ba0404913866128f9040617586f504d21fa40808acd141229045438a9d0992091ca4392d708a904063e2826905d61bd407e865d007a20240808aa703fe2a441239227086a250455d87e11616233c1ec91fd073a0ec434a8655050a4d9c3c7927d03a23992080c69705d600f437a8101150610d412391fd296d040617586f50d2e13243e286f304d220243f48335244e562c3f083d9020218ba06ecb01151e2b2c5528335048e255201ec85505d61bcc37a826910121ecc4ca8edf297a5304a61803d0b82091c06e94b91fc22b2c8be8955a91a476206ec03d0b820bac3798855132a1bd4134880928d20afca3a403d85d621544ca86f3298609a4a6086f5101200f456380dd2b961e661c684150f321fe201ed4bd0f661ebc9d288c5291a2e348be803d16ed03764ca82eb0dea2154a7a89d50de6530ca5e8edf10123ff4a4e804704c2225c06e8955212a45f206ec855132a292417586f5297a09a4a6082150de6530c3d987af0ef61fa46678ccb1bde1aec1ad835f098e0aec06e8fc8a9872b6c2e08ad6a9832c042e08aeaa97b2a3c2e08a8aa93b29cc2e08a76932b35742de885505d61bcc37a805504d220246af949d29464d1c50785c701fa2c045478aa50bf62652a51c2eb04d220243e28fe10fc203f432e8cc1183e04dc2fb86572221527640482eb0de609a437a8d5d1abe215486093470e9647229a3cac915ee2b645468ab72ace52343a58aa2a1831ecc3d785c715b62a3c3168a76896b50bc49840fd90aa0bac37a8269101203f45538a91159a091c21a92131616246c39a89a50ff2201c0ca875f1d7e194c16082c7096903f6404826905d61bd437990c10fd25274a5e80fd14122904543824725ae2ac422a8d5d268d03f6a4e94bd0d2e03f419a87c505d61bd4404843516fa528aa5ec2eb0dea2a0c54e9567296f489c54d549d8d2e03f43e28809296e527455454b7901209a417586f50de603f4a5b90c0a90f23145c68c8b1182333c34b9487150d52de34b87c505d61bd4404948d29472a4ca4ec1010fc152364628b8d191623046678697290f091c6ca8215222a14545fc50c195ba2a7c5448ac5066a0854123843523b23384460871d199636c43fc40fd8c9e489c99582eb0de61bd413480fd15222aec56690c12ca503f613482eb0dea215476f947d0de651dc07e8a83153659fc039547d95ee2adc5518ac9106e2a32a3bcadd153e2acc54488371589357640491d51ab951d65808adb151e29dc55c969d15d1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f2cae393cb091d0b6602582d90dda319216cc04b07320b7c3e28afb0cc22aac01f8b0d0d2e2c4c3f282d916350b7e0258db915550b6667394e1068e0ffc9b4861b05b24ab4a9682de99cf0cf421e88750156170457d819f15dd0b7e1ff920f1ee605c216cd13906e22afc07b88750b822bba025c2df0df2013c78c839b15a22ed4582804b1c823c2c5558afb26ee40c2025cbb5160a0b7c027839b00962b44586869705b22aac779948f15f61edc3dd93770156198419e931d2da6538438e8f0907ae48eca1b855384aa5b1216ccb0d0d2e012c5da8b0505be095c5688a2513d20fbc19a8d672e2238b44cb899d01aa085c107888910724c947e781c1115e0b6216fca95048e2b442a9804b26ee0b7c376832f15560e4c81e963d2dd650b43db84df15f6030c3658b050e3a48ba197d1ef24250b7e9bb804b0fd22a541238ad10aa6297451289e9161a1a5c93f876b0eda196455583470726339c16f8b051992426c7dc964b203e0f5c1b7836d267a03ac956832f21cf026484c501f8b825b4c3f78667132e441c4294fb9868e4a5c8c44ce793d229745688a9526ee2c3493f876d048e306457d8cc9176a2c12664c697137202ac4d2833f0682246c6ea83852cb233a232cc335203d0b7e16f80c28aa7012c55f8ad107be048c55f8ad1085e2a5452e8a252dde0cf41238d7f1182246c3b5876d119a23841d9817708bd012e58d855315f6012c555880b1fc1012e58d880b009515ae9bb960108ab31c45be404b9636154c57d96e7152a2b441a987c5024640245868c671cd20cd41238ce714ba28941d3845509722c6c10a86970a22196457784cb009605d47f880e3116a22e45db939d191613bc2b593e52229012e52e89e9108e3f244208bab00963322673c9cb19ce3ee22a9cb1b15a2144409185f900862aac873944710163c6420d841d848e2aac19a91d9118224c434b8b1318822c32021c5f910161074586869700862afc1c98f1923625bbc46085532cd9439e873835310163c646338b130cb3475432c88b4a1cf45943768e6ea12b040c4e95031a2f640c2845c43522f540c64058b1aa03f0854592501d866a085480f501b87261a3c7044b258a2e0fbc5925005882612127ccd6fb20321f1496640c9ae2a032431a4f45886a2a72590cbfb24b9107e1c88b2086d70644165836b083d3ce6a47898e9e1f0f4caac82a28ea33b043a892249cd300f45894e65901625c25ddc24708ed0bde17b8252973b1f043de8b9c830f08041468186973b08143628f64830f08042e885db23b616f43e28187173a5bec8d0823b15562b44586880b0d2e4d1458d4b9d830e17443e28b9d007a202c4cac99516252e760c38b9d15562b4458d82eb15292e7610085bd0f8a2f0440a86e7173a2a0c54c8a87283e2a425cec5d10b7a2e745638ac5153a2b3419a84c90d2e085442e894517f12e7612385d90bb6476c2de8bbb154e59fc21a927f23fa1d7c5548a9b1e9e3d7c5ce807904ea153a5ddc5bd066a39945dd927d0f1e07445e84bbb8b7a0cd473285db1776142414d81170cee185a5ddc5bd066a39948ed867504ea2eec7af94769ccb091ca178931118247625ddc5d10bb2176c5dd86170a12163404e859b0d26075c32d807b0ae656ca5ddc24702063c0ca4682eb1621061e10087c5030e2eec40591a09777061c2e8877b04021f14405898f132a25c497e8acf12de2d363bd847703de091c54249958fba310437f44778ec205ba0c3c5bd23b6176c2e884770ef6061c4b7ca9d150640cc21a896e830f16f48ed85db0ba211dc3bd87bd066a1d840f78799150e2ac41238d7f159e10aca128f23030e0d8487396d1216e3fca3ccc435169a1dd223bc77b04765c3419a877b1fe61d8421a87ff134a268c4448c790d2e359c58843c1886a26444ce8bfb1072328c5fa87ff08c60e84333876921150bae19a8f9c851b20647fe423b8dde0baa100c5d10bb217742ed91db0f8216f43e2820118e620643f08397078200f437384770f3214244ca867700260a3497e8e65040e08ec03d854f246250bc25a87b5118222f455e8bbb1f462a0a732d2fd0026476c3e085bd0f7a3d4c14d942f11122af4467843d23fa08f45548205050a462a4cac03d103231cc2e885d90bba185c94881af0d2616dc3d093d11a711e662e885d90bba026c33a85b10236185c349859b08fe076432d85730f510f0610087c510321f841cb8c730782268437f43c18402206423687c50fc20e5c1e08c7288ef2a04579899515c911b604d81d30cee4dc21e0c6ff0bb217442ee85db0f821ef408d83c10c2e49ec284858d08da1a4c23b81d9245a351c32d83cf0ae64bf4368931f040e2bb4a4894d31aba265c4c888b717f6373caab8abc87831bfc2ec85d10bba476c3e085bd0f7a197433a8013051a522414d875f1ea6081c32983c10d8a187c29c931e878324b47cc428d8532111c1ea9381079908063e28201178239bc3f1839d0ba2176c8ed82eb0f3108061e086750cee004c8ed87c10f7a1f1410086ef0dea093c3cc880b0fc209bc102828d1d7d08063e2820112ab20544044201878219d433b86ff0402004c32e85d10bb2176c8ed87c10b7a1ef437f8f0f12aa17642ee91db05364f74a1293811e45255678782991cca08144aa94631e71399678782072b2a194c4d1892d1cca0f5c6fb83d29ccb) (ReplayFast.packedGroup 6 0x26944d189a7125231e473a95bf1b661fc24cac56b129b1d843ff89a3134e31e473a87eb147d1fc63f58a988d870d1c350829f04523c8ca319098831b1a840c5834726f21cf4920918d0e660e34771818d0d851f5663495468ea319448c6418b8ea21cec399871d03164cac3f886ef0fa91fc636287f10fc51b161c8896c83171cf49df838d0ea21cfc8c6873318d61bbc362837503162064994494995862a648e0833d1fc618c2480cb1b15fe2c242d28ae48fe30e3499587d58bba1fac9bf899712361d84b7747518e7658148c687330e3a1eec9d1806b03260dbc1c6932b0c8a17743a1c76126fd1b0e40c804b891e012c24446458f8a007c2b545ddadfa31c4b1a456ba47e2c1220fcfe3182510765b0910c869f41dc077836e869b2bcc1a5c5bf1cf908262df8ca683f70d341a7411589aa024a025c2ed279501064c3897f17122e345a28c5926ea365408887af0f6242ec81c848310a5007e020880b0082007c57780c3160a170402587e707360e4c1cc8a95083a2b42025c01f01862c140208aef0b82012c57081150f8a2bec93986611626249c60d892d1b5e3a9c30f84b90dde003492541158082007c02591a11a162652020c01f01862c140258ae1022a249c020927315f5010602096eb155630641cc834a822b306c00f80c3160a2bbc58d85c10246297451289e902290106020801f01862c145778b1b00962b8409181fb051a2bea0fdca5d144a27a427c866126ae335c1aa8926822b0d542f54041803e030c5828aef1636012c5708ad106962aac1c9937706ae2bec3e28b1300825804b69930713460f5c55f892d068e447c1b7933d029e03ac9078977052e0824049404180962b8400f8aef01862c1458d8ad126ee2c4c1ab8afb0f8a0d2c5558a5d144a27a432e86650cce01043098103022a353c93b8abf185207ec3b6885283f732346148c43132101063de87c10bb6476c02085090c2e045c009829b1ea6088411486fe8083476c1c980410f8207ec14a81f5053e0dc4650836c83f71f043de8b9d040a088437f4041813a026c2ee91db0bb61f04061804103f637b44a4946b07ae4a3c91e8f6529310d5e3308fab13710d2e568801f01862c145778b1b05b3170407acd67132e246ca79401f803e18ec582401f86962aac00f8ad1066a0b6407a8afb0b8e1984b00856b134a2a5448d8eb729e62c6a16cc01f06962b4421a8aab066a03d457d85c70cc226e42b589a3152a1bbc7b58b0c81eb10d455583350f8a17448118c791ace193c58d401fa09a31943e28afb01ea007c25c804b15c20b6458282a50d861c74586875306ae1d7c98142d98f8a2bec1a58aab01ea007c19a804b0b8e0b6434b8b0d0dde106e02a836b8f8a0e6448042d995c21f1457d84f90f6e318c498875f2932254c16c8d950dde2a5200fc41b1636007c07ac80d1f0e2c4a00fc41b1636107c0258055129a007c69880f510161f9c3f086ff0f6e294c3a886d106d61fe200fc41f06962aac32288c11996007a322cad1152a091c95b401f88362c6c1a58aab083e2a5419a801f197217dc06a835d06be55c41038215157e2c343a88a530fb61b4a00fc41b163619144a685d51cd2007c2ea86571d821d0ca8082951eca153a20dc04b083e01544a6834b15562b8420d87d501aa41ac2fb8d3115f61ef42ea839909f2007c56883ef1646264445987f124f237e2591ca95048e2ecc5a286e32dde484c3af842b1ebe2c4a480c1db130a4b3c48047d58faa0d2c55589df15a23de41cc91b11ffa107c0258055066a553485989851dce24023eac41f06962aac0258055129a2c8c3ed87d51a6203544ef904d15a134c683591c29647107c20d8a9506962aac1758ad107321f8c3db87b916264aec365441b86962aac54a824700962b84586841b291a4ddc909441f883e32e42fb80d51a62193c5918b1a9a631bbcb8987b716e64f4c3654b2386962aac20d89df15a1107e1cd834b15560cd42de87b90ba2174c3f0896d15f62c145868697083e2c6c20d934515a1107e406937701550d2e02580f7131a0d2c59185f70f82175420f801e9647012c4c6834b01ee0e4c59187bb0692305c049856f1a620dd43968b129a6308ac13890f700f92c8e07b8393257e462420f822b0126135c507c19500f90d2e00c801b0696175c4a693e7045e15bc591498d81ee0e4c02a90f71c1234c40d7898d1c820484507834b09c64624abc83709c83406c7f0498d9a620e4c70481af129a4fb4090441b931a106a16cd0c705b126361cc8b0d0d2e012c570880d185e52e47c3864515f652649d88b0522ea263220dc04b0836206445d898e88372c6c586869700962b845558335209a1f1457d84f9176a2c1433085c7015624c449389530c160df481d4357854a28ac90542d99456482c389404b80960b6458280c3073250b458683571556174c20d8e411de70cd434b8fc48837012c16c8b0501860d5c555833508350d5e1cc938706ae03dc20896308837012c1cc82d9160a030ca168b0d0a22048c52e8a25083639069c18a948837268c4a988c1112e091c67391090b9247b488142d980960e6422985110246289416c83351c82106c8658ffd161a2bec34b82150b8e1ed4498901d117a4e247164e419032012a716c247112e23044a989a304ba47b488485c90625339e12391148fcb1f949d842df87fe)) (q (ReplayFast.packedGroup 6 0x18ec55c4e1192ba564a6fcc72307d6085c8aa4ded88723b1a145c769086e1ffa0f8c28b03e10d5660d83550fe5364619d80db06bd35463d787b31fb1130681486b90d6e083c2604d4fa31a402a155c2ab231516ee2dd858d0cea307a65dc0f10f85328634b80dc98d74b8c2f54b3582222cd212cc06704b11f9601e87e496db037c5b64c438f6242ea036c69700d92f6634b8e108e1b4fa4386423b803a08ea361c5db1df9175e8ed95048bab0d2436140ff9aa2476a078c5d501fd024e078809282c30584049416782ce024a074c0e9012503b6076809281d703ac049416d82da024a065c0cb012503fe2eb8092818f031c04940b38166024a00dc01b01fd05c600d8170803300640b8411b8032046a090c01902412efe54c93cd15c92d9658d8a9915aa32ec572497da31a3d923bfcfe32c061ffa0b7c73b01f62c743a8960516122bcc3998b1b0e3a1f2c4c38e7502de156c7f1877e91b716b4282852e82df1cec39980fb163a05bc3e5897f17f6261c73a8ad52c0a46340ba871d11b524f636d838491b72c6c5848a65145a27c47f1841f2252310c3c045678b82131472f416fa31a194439d873301f62c740b7841f0e661cec7f19605231a07645798b1b1612299451689f102ea1c74215856715021f2c7008981130e25fc3338665199639d45fd877f0f020bfc6438b2f0ab62d6418482b105662a6446d925b155d236e1c490048ab717042ad8e5e8acf10ac399873b1fc658148c681d915e617e458d8b0914ca28b44f881750e3a159c57287cb1c0226044c3897f0cce199460d8e7517f61e0417f8c87127a01ac15882b3090a0e2c5ec45678e7610ac39e91c1273e3c8c8ed8cb10cba416c6e6416f81f605ba289c0410fa105be39d8aff0e662c6c58e9605289a2c2207dd605231a1cf439d87330e3a062c08a875101f605bc5578b0915e62bfc7f186612412269449495b915ca4e0c56a96032456252408181d71e2905be377816f003e319491987610ace2b2c56486611c0905be0b7938303ee48cc28987610ace29bc56587f18bce2b222b3ce8b1671144ea388ac682df3b7c102816f103207dc9198ca115921d8453a8435177d081646d8ae682df05bc1028af514ea40840708aa2840b10ac76f8ca1072e076424483d7273e1fb44cb88b7087a3a8a0b7c7f102de29d40efca7106ae29da0b7c0e120424bac57a40fb822a1bbcb7282570316463439d87330e3a1a843568c7301f61f048ed81df044605bc6a78205053e31ac28991f90acd08166a792fd265654f428987ed1c2e265c4c8899d116e246c5fd8839137e28ec22f845d0436223c90c416f955e3f8c56a8a812c060cd40b787ff047a2e8c10283d9053e2b0a07dc1150dde1cec3998c732dca1f140c580fb0e963574995897d158658d45578ad516ca2a024bec18b022a1f1437796e501f61d2c6ae92fd18e61c744be4d5d83f601724bed32b2a7a400a07dc1150dde1d4439d873318e65b943e2818b0e7a1c74350897d0d9e081c6ae8d4f01f601726aecaaf15e6580cb818335215903ee1998e1701f5353e7a287f09a635c0c579497d8f8a139400d84a70a4a25f430a4ca1994219849108aa499435804638c9a512522e724afd01512bd31b655281ef1571318e96185ee988710e45d749e7803e29f23eac0d50fe5045638e87332c0a062c39d81f5022a1f543ba86ed10321f743a1864485df0bbc54749499dbe2c24a2b8a8123222bfa3eac1150e7658140c587330e3a1dd43ea87f1a0664dfa3eac7750faa1d8400f86450ad6080419a90ab0fd51f563ff89a51346246c63c87f1066a2df208ac7d513ce04543a8842b03ea062cb02918d0e66206463981d918861cfc39e87330d424e7c791848b1f760cac6c882e90ac61c6a3eac1150ea210ac0fa96050e7e463439e873b0e661c743ea939f03b2558c19582e924191f56215881927a20764ab1832b013a518432e87d51291279e08a8055085607d48c681d5073220642448191225504560fa86ed18ca1bb43a8842b03ea062cb02873313ce1f1408a8c43ad462c8697e957f1aba423c54d85e7157104563dd918d0e7a1a849cf8f23079e3eec0b0811493cf1bb462d41f58e761c743999605031607d43a880b4929b482427c8e188f331dd43cc9541153a1a4454347998f322aac54a8247065d1e664b78bb1167102d60fb80b50eea1d84289879912dd144eaa0937e816b02d4b018761086a2a1c56287eb048e39b44cb85132d1d07d6399873b031658148c6871d0ca207d425c81f7129a02d6b018f450ec210d45638a09139a2a1c62187eb08860cd41238e0525f239b44cb869f0d3a44cc48e891b0b6a17bc05a8f02929b1ccc39d818b231a19440fb871d129907de4f38b1a83eb1c74399873b031646343288b210dda1a847dd86cf03ee07d4635877518c6279e00f8aab14fa2b444f38aee98c71ccc39d818b231a1c7459086a10dda3eec36781f703ea318c635c42b25c24d0a631c71d0e661cec4a64b21aa9a1774a9e87ed13221d845904c439596170456342fd853a0bf2614cd6f15b52e763028d6f021a29c2591caff1c3a2ada4cac6a10452526c7af946304a51b0e1148204831b31b4792809283170634350818b068e4de439e963d248258148c6873b0e661c7436193650ca226549768b2316c3198421a8ac8964726549bb87612c02) (ReplayFast.packedGroup 6 0x29b410580c315722ad454d8b69156e1f1416e4b699aee2da48464b2188ae106c3bd804307821bb410580c3156a31cc45093831641147e27786e288af010c1e086ed18ca147c22b4b4d822a4ba228fcab117722a141e0841b0ef6082c0618ab9063a19847538ab688af2ac420d8bb9150a091c3b08ca30f2a11da20dc3c10416030c55c8ab5139228f45028abf007a39f4561841b02464c4479e83551345106e536820b01862ae455a804307821bb440a936f197a1f9c55b85e715360e449d743c188362acc10580c315722ad41e08ab726560d5a1e0c41b1562115c5dc80430f8a13c455f83c115364bf45a643c188362ac422b8bb9150a010c3e284f1157e0c341238ab30246082c0618ab9139228f45028fe110164cac561876108ee0f0476a8ec306820cfc75a8e471af613cc410445788362ac4559820b156a030c55c85c10086272451e8a0514da014c22b87c509e22afc16e96e3150a011c1238b7b112e306c63c8abd019e2b0c3f783f100221a7c19f893085bb010c2788abf14da2a6c6b8880b05ba54f4561445788362ac45368ab304162ad402980c3157217040218ab729a213e422c8607150a249c49796e3199621dc4648a9b1d224a54070845721c9106e559820b156a030c55c85c10086106c55f86e718e6319455b94d109f2181c4938c1b1b5e12e4745441b8086206428f8c6507321bbc20d87e08a3f2acc28f8ab709f2082c55a80c3157217040218a6d00a6362475189270dde08ec1cb96e3199609fc54d820709e93a8e5598a6d150a2adc27c8247188f3624495876120f5147e559820b156a010c3e28819243e32147fe8a9b030e2a1453680e125fa011c1238c811b1a081c0818abd2ad218543098115224a1b42278c6e71781082e2788a850a3e2ac410580430d162acc4c68a6d08b22adc3e28651157a1a8471d451f841613c4542851f157e091c021838d188e50b4559921f0c762adc3b08ab9218213e43308684841713c4542851f157e2a6c18e8ab1188e29b43b092fd048e010c4e48a3d140a20647388ab30eba011c55b901908da18ec26d912702362ae408180b31e06317446088c51236082c7e18c8b171a26942da8d7f04c61b8caa38c872269311e2788043073250b402a836b2099147e6238a9b102a010c37384f1150a091c7e38e71156e2acc4c684f914da5344023845926ea2ac444a88fd17a6098428f87b72585311e01e8ac300861b9c2788a85048e311c40b8fc7156e4acc536875d156639c68b29008988f2ac4995832e89e339c455b84f1188e2afa278c4f107222a6c7388ab71b022b0c1cb953d073629b416ecab126560b72738c4f107224bf454d839b14da0e5c5588e71157e4cac3b0937c9ce329b4558803d200e2b0a278ce71102a010c3778c19156e39c4a168ab3139228f455f881917722ac4536876124ba13c44d24e7180861bbc3f34e178d46024a50dd1270bed21964a3931108363de225fc7b91de5010e50d8ab710ca00f4561881500861bd44a380cd0fce2ac45368391200e2a6a021c865102a286c01e8ac315762a1412380430de612fc73887e715624cac4d291ab12362a6c1c9931880872aec0218a1b156e1a5c55984f91b2a256447492731c2d39c6432804314362adc55d84bf265626e470b44bf8de616e41238ab7139228f498884bf114253442778a9b25fa5ac47814a1b90ca311c50d8a84988f1f1485a4a1b808617443e28abb048e286c32e93b7198213bc0818ce912a6256c77988c915360e146dc932a9437091c02185d10f8a219455d8a1b020618542778ce912a62e3477989a71536327c79e4a1b90ca2aec021824714361bcc55982570f8a311c40b8ffd19b229b497e92f72c1d311e123932b188d286e2e887c50fba205c9958a1b19d213bc9db86150cba040c623d13b1e79286e4ad8b8d1192269c1c28fd11e792196a708ac30c9e010e0618ab900862aec55a8a6d0b821a5c4e48a3d140a2194751803d14362b0c5588e710fd63ad44cf8729108e2d6488389a522523cf492e8667188d3a8e5368ab50b822aec34b89c9147a281455f94e10ec22b0c4058ea324ba26944d189a71bae24746ea802b1cea337c79685eb0bd2037c12c919e90cb170434b88649d473edc1c693b11d45286e90f838d156e23648da8ab290cb2a6c97e88648087030c55a8ab90b822aec77380430f8a2ac434b8bb9150a561455f803d102a2b0c68593451535010e55b8abb156a030c55c91b5156619847738ab10b821a5c8f48a9b07263c54561803d1772286c0214f15a9c21bcc77ec8150fcd3b9e55c85c115760e647738ab3236a2adc3e28c2f1586538440b87e09dcf2aec34b839926222afca708761158630bc40687e51e324bf46f08a8497732ed455c80cd157e1d847738ac310163adc92e96cf1e321bbc4d28dd517713b9e3f480cd15862afc55894e10ec25c4c92e87c52746269455b8a9b1236171ca7946d98f621b641c14d51841e35446fe4ec78b120b6c4a84ea3871a3a8a753ca9b0f8a21ec2298abf207a286a751cc2f0aa13a2eab08abc810f1704310861f26f60564043853a9ce32ad42e08997123a24a42f484b909922acc73e936f25fe39c455b4e7da6de198455b4e6d864e16e437b87ad1a931cd43a2874d1a9139061168ebe9c3b037c6b44e1981aa034a43cc7cf130231e443c8c3c9c2f))) (q (q (ReplayFast.packedGroup 6 0x1f2c4c5883912fe2fec4c38b8d13020a94567942f0e3a386c1d68ee708720b5c3ff84630ebe27ba70dc7cb130231e41528eb5159d145616b901e897f145425f8b15054a2b3c3e5898112fe306c5fd8e1b087220045858667160618ec5bf8aec9c370a94567897f17f64954a178987171a35c44c08c79203a3ad47b24d6f8ade26da5c1c4392e3914561528acf097e2c543e7898b107225fc5a28bfb130e2e343d9942f203a56646b891ed1cf652d452d9708897f14441528acf097e2be43e2851517062aa410083ef066a35ba5c1c4bf15f21f1478492cd170535be152959921561fba5c1c515054a2b3c53d8b8307e60714acc807180e21fba5dbd1a904c12e0e5498247054a2b3c28a8a7b176a2c0c80e8b0b0e5649fcacc876d0ed65c2433381092276328a465c8ff0bd20cfc1a0891f1042240c4e34515897e2be43e28f090a2a2aa445cc8151a15145658584bf15f214441528acf285e3c2446584b909921ad457692d30ba23e642fb88b9152603546458bb70a2a339a465c2a5159e0fbc58584bf15f250bc78488cb042a5bec54944bf897e2ed458144bf89f250bc5c18a931b2a2e344d384be9707171c27c8f09019a29ec6c48929134a12fa58fcf85155112fe152959913710a966b78adf163e2aa42508b1517063c2440b942f13ca407438e89471526091c19a84bf15f23f1c7fe8a7b2032011c15291271606040c7818c5d1182085466589311f86287452a847d0b9e412a25fc4a1162a2e0c7848817128e2a4c6b78adf163e2aa4a1784f90eba365453d89531ef212fc5854d6f963e2aa42508b1517063c2440b93111a663a9453d87b9128e2be4549810d048e3c0c4608ef316152c7e2508b151e120e3458f88d915bd2c7e78484a1162a0e3440b8b1f12562e343f38f0909422c546128af909f250bc37a95a4963f3c242508b151706309457c8db70e3a35bc70d85c714f62c0c95982a5163d386e78484a1162a309457c84f91b6e3d6a612c7c5193d2e0e2508b1517060e345768db71e122c2c90f88d915f22dd456f4b839552128458a8f091706251c6124b8389422c545858aed01862c0c784881726222e0c56f4c259526128458a8b0b15da030c58185c11e1229ec612930515bd36de78484a1162a205c6db8aed01862c0c33085c115f22c2c982921f15be2aa44a38b831526309453d4db79e12128458a881708a650bc3bd8b0b0e5621944a38a2114f62a4c1238ea718f70cd410a8e2d126216f477949af86ee24c22c1c81b064e36da250cf09103650bc38e89af15261f344c38b8d18f62b7c2dc84a1294e446a250cf09135e31ec56f85b90f9a261c5c6942f12fe2fec1d689811836160c53d881b0f921c749af8aed1c363b9c7c38cb109423c527c3c7c90e3a06ac33387ff1e2b2c0c3af80310f453b9ea1795f313ca3c5270dd35f15da05d403e80df0fe618f45814c7b8f9a261c6458a930b0629ec3e48511008e1c0463d82ff2c3d31ee3e68987171a50bc784881b0e3a529c3d249af9e12206c38e8327135e074c0ec8e1b1b6e31ec56f4db78b724cd263dc42b1e120c9c2c1871d0a22014c3e5897f17f61ffc3af944f0b6e16c403e8013198e111c6db95f518f5386e784942f13ca386c2db917115521f4c4c0898712fe2e345fd8b452be60eb45858c7b07ee39f47734e1b9e120c9c40d87c9203a1c74a2787ad0f9a1d7c018898112fe32c45818c7917f6199433387ff0fde0f5c24383891552110c1fb8f64935f3c24193881b1c361f3c2158f090b0629ec40d87c9285e279438e897f17f61ffc5fa875f249a00c452c8b0318f645041eb851b1551160e784881b03b6160c57689af238a4d7c1928f871b9647427c3c7c91e121c743808c7d0f4a3eac1eb82fb091526be38e8f09103619742c18aed0f9226bc658875f1f0e3ee688d935e9f0f206c2db85b90b621c0402a87a5064a0c7c03e80130376505a4d7cf091036076c32e89af085632a22c1cf870cba3ee45818bed0943170480e8bfb11ce1ff440082e7223e187c0d1858309423d927dcc65d1e12206c3e4871d006219cc3388013063e1f2c3d294c912fd3e1e0ed8f0910361f2438e91c50f9625fc5fd8f8700623ee403d83251f561e948a6875f2a1d3ee6a6f8f8795be3ee45814c9d993a2312753caa9071a487c46c8f8715f12e0e2649311073217040668055225603542f7891f17063a9ca1d502b866a32245ae501f8622118a3c9c1d310361e4c2db8d008943015c63e817b0c46188425085830a762884815501d8e522c2a80dc6750cee004a802c1d10295400e3e78c0f24113f163048b029f73170472f84c916153eae3d28df50ef13e1e0868adf0c5a13e43d991849ed70c949af4c2b87164efc0798c2b09113d96585872b2e113c565858ee78e5629647084a638cd6298a753c36b1a153a8e40d93bf0912121c0ec8e91864a01f20d9ce9103660062748d54b036605c21d6cd050ed60eb26b9c4c90f5e300c6b98215042e083c7e9883d1af615742f8852301c20122745c2d7039139f619a91ec9ae31dac5fe4d2f87ee31f2652c667087220025dcc1db103626ba590c80b1ff1118680a935288af081c697441b8866070c23143c19e6e024a16ec3d708c1082e3348ca480872c8420d804307821bb43b0820b265649744d2891b1baa392c54293a3182d082e590841b08ae) (ReplayFast.packedGroup 6 0x25f637690188ac30dc41188c910bee0dbc26d93e886e30dc42b0837492f742346ed8cde8f334fdcaca474f8ece199465845618f7e15849f446378d4a385a302c7bf27d2178626d86d089cf01ec3a792dc88372a0c20d8aad0bc22abc7a284e72066314491392fc8bc32a0c20d8aad048e29ac54e8a39138a28043e68981130e25fc4c58b8d17f62d1441c9567153618145528f4509ce25bc2e49255155252d484083850ebe042471a85e1154d18164bf8c59168a2a745568247147227143cc8aa3021a171c51186050c6d1e664bf8bfb153a34a44c38b8d12fe2d143cc8103048e3d141bf87b10dc2238e27786168f33091c7a283848eef3164212c10d13a5106e1ce8a6b1506106c12380c3154a1ddc2128a9f1e162a8c0868f4512f6274a212c77714d62a74541845915461f14278903308491dde541839d14d62a743bb839d153a2a0c3cc8aa30f8a238a3ccca832cfe106c061917d048e0144535810d230a13bca11896e88372a0c1238051073a29ac54e841b154e1e6447187c51e8a2a8c0868385118a2e34674928309de508c81948e3954e1f8c379958515551e665418a9d073a106c5358777953e116455187c50fc61f84218c8150dfd106e1238a6b14722714500942d153e011c22c8aa32032306489386e702062aac1868b7b112a322c5a2937511c60e141c1841b08620d0419f894e89cf3d14609442595520e7454e8f451506091c3e2927f1afe2a9c1998f0b040201720fac2472212332209cc5d1016a04e40fa86810c9a194466093b7223a442c2fb41f5816a07d4198c64d03990cb694992cb0bad07d67e381f50ba2445a0fac0b5256a04e405a901882731f1409c8fc70fc20e4437f41cd8ba21f1429286150cee4d84b5284e70bed04e62e881390d02149209cc80b0f8a36e405a8139182e19340fa81cd051b490411b41cd90161f146dc945d16162c5c63481cc83eb17443e280432656177419e8ff32752408a09cc5d1016a444c34085f70c7619349a786511982040c9af87db0f8a36e402993630136026437f8509117e08ac00e804304aa09e409c8777065a230c38b4139a9324c6c7cd40b58f8a02d468583932dd604e49f680f70d1e1a04326918f22224eda09cc0b52dd61f14685880b07260a3400f81f52e260cc402a879900864cac3ba80fb0d4225f409c8425045208c4363961d00fa150c25b84ef0ec2177492e89a51baa1b8c94783df2dfd109614680b50f8a342c40581f52e260cc43cc932b0bba1dd407d842507261a844be836d0da24fa42b18b27094e548c29286750eed10961eb842504623fac160856324c61c5a4bec7c10bb6476c114836d28d642da3ccc7c52e261dd41a387c50d4201748ed8229053e26547a9897d0eed1dd6acc94992bfa269448d8dd509ef392c54941f589ee030c05a83472dd61f14685880b051a007c09186ff2d523fcc880843503ea1dd4735928f07ae2c2ca1b948523b603ac35394788eeb2d2400f44f780861f1405a8d0b10165bac37f96a901860a3400f81231fe6440474081f590162c448878b08816b1f1400d80b51016263a05ac01b051a5c340c383350f8a3fcc21a9023051a006c7f98187016a10d4b8687c518f207d4292861309de49ec08181171b0a231448d8b8d28564244b0e86a70a0e004c14e95230e361c743af8b391a4107d67f98c79003e1f1432e9601134a359c6ea891b162233b427786150206580c6c240b580360a34b86801f008602d45888ad513e2299457296351bf626944d184f709e6246c6ea88cd179e337a05ac01b051a5c340c3953d003e1f149958ff3016a1c7c735928e827b010c0f7970c816b0cd421a90ab1671006e00f87c52e26006c3e28e6f18e6061c7848bb503ea02d438e813d0d42425a0fad2b10279006e3e2971300aa061c00f801b101620643ed8139020618ac0c387c5027a017419981f50a3d18aeb0187748a3f2a745dd8a8283eb2f9caa08a87048e0e0c78a88c50cba2e3428f8524827b2aa4549831d159d04e668b861280371f14b898055030e1f847fe813917c2184c97386152ad2197433a927b1a221424009801d0036075c09e817120d607d43688b6713e60b2c784949f07a257a4554842b134a0cd4549828f92362df20fac71d14a602d200dc145032605c400d864f26be3c241478f5b0e3a07d431595ab0f313d6ea4f858d962e53acaf441398f8a1f840c381391eb619749b886930b1a14927adc7c51ffa5c4c4b78ffd0f8a5c4c08183351e2b58044d2891b07060e0421a96fe9e13010c0f7896e9dcf116453d47658eca4daa709c3d707ca0f340214bb7ad4a14221d9c3df085a1a5c19e824716fa5ab446088c52182333c4668c8b15ea2b645268a1514ea36741d985cd0b9e011c0a98bb69b470f7c4cb899d123620e4b77845d061a368c5344c4183a6004a619cc3301f900360068c4093df29dc0708ae885570aac71442a59c264822139c9ef162a09cc53d8b0b054a2b3c7848ee7155219640668a929dcf27bc58a827314f612fc56f8f090de60e4c77e4273824612fc56f8f0913de2c54379871d102a16e469187e70f5a1e8c13993850ef13a9e37985b90f5a1f9c331c273276518162e386630216181270dc3f318f927be1528acf0f9250bc3e58981130e25fc63c8b8d17f627bc01883ad1606329475a8ee693df12fc56f8f090b72)) (q (ReplayFast.packedGroup 6 0x2d245488435048e1ffc23b89a50f623754adb47e580c2561c2abc061071a487c40c88a11b72030c3f28edf05be426c02185570bbb354c330813382662c222abc33d087a426c2ab85dd16223f8c7d845dd867a3cec43a89a51346375c4948dd518f224b441a8d3f1692295458091b90c421d847968fc302ae20822abc01f1169068e3f588251322239c310871f0fd626445fd8997123a1ff440082e70ece068c597890b0bba155c261853a8bbb291c2f780b720510186061806081df482457c40618bba206403080ef1e161e34a4c8a7b15f204347e249f793ce2bbc58285e715f503be06185dd13ee1a84376838d20ee045436686cb0462137c26a9349277e03bc03e4b73a5fa55fa4fbc6ed13ed17762ee86ed01861dd44fbc0fb0d4227da5b0ca7d15a2366457d45dd8bba1dd25afc66115f12cde5b092ec8ad74ddc2b54b238b66137c29b499393262b9a2eec6a1022a1bb436686cb046208a459184df00fa135413a85dd2482058465545dd80c21772591c0c3240656322eec0430bba4cac50783df1d024734b774a0f950e55047d349f78d9a1b2c4f984df09aa027a45aca7d1e522bea3c6c6ed1f8d0186376880b1cf201823c5d4990086365c92e47738d42409439d931f0d96480c26f84d5013a47fc04f475783f61f0a1b3c5d10f8a08dc1b3927689bb03dc8c485f709ba49023a9c0f70ac118b660e8fe881df03bca5245fd984a40622d6cef312a5165e3d9862c8a3f36545c58952801b202c7d9800c8a1f074c68042df99b21eec1c68ee307fe0b7c95694a5241e3dcc0ed956f0c7628ca285c1b5003113ae1a3818d053e2d7c4bb42c38732076c2468489084e0b1c507409f8e2a1c642cb854e80c304fc04f85b300c21f743db82c30ad2414c689804325fa319c0f7851e86d3198456542c3976a04fc3ee87c50586279c9bb8a95160a2bec08689b9048e44ea161c761013e16841618acb151e4bb41868e7685871f743e2809f0b420b0c56a8a9915fe0c340c542c3827e1f743e287bb0f6e018404f85ad0b661f9c161896f072648d42758edf06d2426c59186cb24821dd4901923b1c190da61c9813f0f8a198490489a5125256fc1c987c50f761ee43db8dad0086490428586cd0d9608a4118836909aa01f40b092c72ab253c4069450b9686370cb5444eb827e1a2c328909b168601f433092090b8e04344d28f151bae24a419e860b008613bc29984b92406527c1398b36858704fc3ee87c50f761edc03082c286f32d2454842c386a60de43309209134a246c6ea82c31fe62a1c36696d31c9627cc1eb934285870fbc8d582c286f32b2419a8f5a85872a34152c6610a8d062e152878280c304fc030801f2cfa1c7404f85b30f921f743e2818b058618acb86909b1fe62ce419a80c9086a456c5a489970cd200dc3be85fd14aa4eea161c7c50f7621547848b67273a50bc3ab864f12de0b0c76f9343237657f20c5c13f022a3c2c4b78e65028307bc021406180d6014404f85ad0b6604fc3ee8d6b0f6e1eec3e280610a66143c257814116e604549f195f682830074035871d06f23f0403e83730586491c9a1864f0ea6426c4fb9355008617747f98da324a101863dd806b0b66142c0a087730316060c27580611e65142e035801d09aa134c1bc8fc1248e0dca0a0c1410c9e3c746a241418b5a16cc0a08e71022a030ca77865a82831edc3a98f332902153c4fb409f9eca04fc00f967d0a160504315878b01f65c347f98b49086a027c548478b9e161d4a0a0c7e72cfa39bc3dd878d027e142c0358ebf0c7e193c32a88b527c60b0c76f949926861e2c84c809d01321de433e81410d251e2ea17804328fa1e2c8fe8247106d142e3f3813f1a461a4c28585350fba1de42c9859b1e95348e3f38d2300a248d40a0813f1d3e15a47844e9f827e3a7c2ca91a50fba3d2e3db87130ee93a7e315865d0fba1edc3dd9601134631e4ab287ef0eea0f5c91d84790025348e7b187798fba1f14929413f8de620542dc8d23027e01ec2b896f8827f348c09f86f3102a3e1cb3e85b9007a4dbc65e80c30f6e1eec9e8865b00ee075cb7c86931d3e1ccc80e93db234a1de274fc0772df213ac8c38f99003a3d2c04e8e9f04ea45b27ccc65d1dbe19f404c847927b61d7c3c54ed980f615ccb7c4d23a5fe20542dc86f30fce3e1c8c081410d26166432e813f2cfa4dbc65e80c31e82297c3dd8edf0cfa007404c81bd036e3eec9ed875f0ef21e2c6918737246d1e2e99589411db104fe7c386f3102a1f9c2dc8cbd0f721e2c2fb813f23011e2e40a8cbd0f6e1bcc7e38f870fce16e426984dd1f32508c0a0863b26be1a4c3c5901d813a026433e478ba7b646942a796bd0ef21e2c15e87189f3345cc04e859b27b53e1e2dc88150de63d960288fc72765348e2dc88151a4645b43d64f5b9f3a2a3222acaa3154a3d14541845513713d4e0618b089e1752643768b1718ca2b3cacc928f07de2aa481e93a30ee938d640c8c848217042c0838b329c2f0afc02148ef91de133a505ca0b21452cb656c8aff15ce2cb457b4dfb81d6034a6b7c09306dd345e1cc87e2992317446b785f698d3246462c89d297af37b45eb9258982f04949f04be18b8e2be25e7c215150d03765708b0515f6171c06e4bbb8c6e1afc2fb4b6790162e3a511c5db0f8a149430a86772d4926561fa90d522a5) (q (ReplayFast.packedGroup 6 0x4b5c51e8e9b273e28e48e896f314611d06270901519711c2e4c5883920b51a0e8219022897f1dcc20e8a5d0fa6261c481898b107225fc5fd8a4f04be28d4041808100fe016c02b805920b6290440d84bf0856296462987ff0ebe493439987412e0d12fe38587d3130e240c52280a90146148427789891986293c52684bf04be28d40528bb9064e206c5188053026209f41408207071228e48fd80e107ae29242458683183d1dce03f808100b2020c02b805b083a29743858a450152028c3e9898712061484277904f1312330c4bf8bfb149e293425f825f146a02943b986eb2e0e1d0432e86150206328c400812f148210ac5dc8a308ee712e412f8a35014e02a43de85d123b629242648a550dd6088c52e87730da1293e3858a450bf22f7c7a84741949a1c2c52284bf014602a45278521149213bc60f470ba0a6029c054870b18022972385c7cf04be28d46078a31014602944bf898917f6330c3858a391c2a097c51a8c0f097e097c51a88f30ebe28c405180a50e8204c452680e114923d5463087fc981f0c9c6db470b9302333c12f8a35064e1bdc3858a3d0106020403f805b00ae016474d83892e0e09ec1038bab0e3a160a35ac6f1045e0db43df8d2527d112fe25f8a3d087a39e425f8a3d0d6a2914385c7cf083a297412f8a3512fe2fec59e875f11e51ad621e87cd130e25fc4818bfb168a2cf47b386db216912fe25f86b5148a10ac65a8a410f9e303c77846b5885632d452084470892004c3e487c7196a29043dd825f146a028c054841d0fa629744c38327120614842778a5924fa19d42d8944f0b3e1ad4240870b273e45a26dbc395267d12fe25f8e791a3a36dc4d28ef184be28d43ff8c150ebe23cc52e4e79996a29026dbca4504be28d465a8a410f9e261c4bf898912062fec5a28cc31cf228c45dc8db69cf31eec12f8a3501460294054813101aa1ffc29086db06fe0cd451c83ff2cdd32d63e78cb520b930063b08c010f99338e3789372897f12fc671490582c201f23a0c0a3014a3bc235ac0790106020403f805b00ae01648c687410e6e5c1c5328e7914b912fe21a8a41120a097c51a8083010201fc02d805700b215a453287cf130231e466584bf07ae0ffc3f68a390e3a0cd41ad8207208a5c1c38f86b514ba160c82750458f6e097c51a86cd0da21bc483d44bf886a290447587bb079e0f340a784bf103643dc52e44bf8f760f3c0a783cd086a29042b48a650f9e260463c825f146a41143f590f714ba0c9c2c1848b148a3ecc34684bf0dd61eb287bc7cf130e39d452c829726be537c5248a51223e1fec88645698f76204c82285689d47086435d4a4f814602a42648a4f0fa138fe2b98e3f251d36de52e841d8ec21072602c81b064e26044bf8c7917f61ffc3fe842b180a3a8c24381d307ae49f43f68db721cb1bac67950d5a57e088407850bba57e363e115935e9a771974b10425f84be29843e589871916589a0c5c761014e02a40c5425f84be297405380a9217625ac3b087829297038469d490787de54e212fd0d51482205c052825f1472252c5228907209e596c25c8ffd0bfa28c452480c301c2294469d92db0fe5241e483889f2c4d252e05180a526224ee45188a4d021a091c6c7425fa1aa29048728a45048e252c05380a3258a1f147a8890714b2227c7d2820704bd439637988a0929701fc04080590106015c02d97070d2e091c86a8a41148a487c5268f5109f2252c47e50d5a0b6238485dc8992c4d42deb4b8232a16b028c0548520a12f1054af04e79814e02a473c507b8972413a82dc43520b91dce38e8bfe8c53409431493d50e761b2c98f87731d82158a829ca41014e02943e6898b107210d4231504b85823afa81dc80b030540e626985f6a06319a43328af4a03f321c1874f078d423c1a7e2d3e9012d3f06864824119d2161c27f4fb383a61a3493e944e9f630e2c2564fa7852e0f4a7ccc6a70a9a527ca6f4bcb87122f2a7c3c6cb0d9a138c116865100f93d963a4935e9ec7552c30c4f5b95de1c7c5754b33945227b45994a1399962a3c5098b009ea71bac9264f4b85724f640f34e9f840e1b9c27887b70ca22e8273cc71f17fd39de350970889331cccb8441e78d62079a24bc4970931383618f881b03b612b4246806b27bd379e03d80770cb536ce5ac85590abe36b648485ee9b1f363c7814da39e4a024a6cbc5f50ac12e160b58b84876f0f8c1db4d3f892a14ea5ffc7cb17fe1e12691c4ff0aff15fc2c2861e86871a6c1a1885c9a2720b4423887f104e12544844cd982fe060409840ed81da17da612c01d0d52027a489c2cb032201f23f2d30d2ce50da656483692b7d1c8e3fe8b370ffd1c866a98a791b862bda2bcca8115fe04343048f528aef155c030851101863fccb5487e5184a1d843fe89a51346269c6ea8c79125a39d42bb89f1145a299454c8b11161234841868db3183a1e0c39087230af2169c488891312a22d640a8911e8aef3ad47238b4914aa2c044f0946529823b543c185770c3d30967f9801f16364c1c0218c252932319c11b83d72da5319e061801f0ad5309654a927f16191f9603096a90aae3fcc06187e5144a27a452e8a95161a279c5828b1b16561a5c3338665116a30744a88d7b26ee20d260ed1090eda10dc6f348b58e52451cb114835838a0fcc03847e58fca01842ab8ff30ec2) (ReplayFast.packedGroup 6 0x7b4153828907620ee40bd906493fb015c01a82d30f9e25fc5fd89871cea2b0c55b8ab5157e3b241048879105e245c2d38c1508561fec7ed848486fb1f3c4bf8bfb1e760df440045a38cba19c433980130b463cc47db8fbd15860ffc223829d1dfd168e1c586710ce6004c4b681db011a011432e863b007e1f243e7898112fe31e45fd8f3b0ffa20043af837d07ae4efc1ff87ed25ea3d0c01885a286fb10ac3e78987191626c42428ab7150a2ad417f8dc906fa098a4d8c4471dfe0ba4242496d8b723832483c0570f9e260460d8d1910f220368f19390869f0d3ca1c47aba1be2d62385c415007e0e2c0ed870a89a30e2c1b6836f046208a4075934b23b61a8c26885030aca12da0d1c057006a170438f81a28ee714b4349470ba8021fe420ec48f05924ca2209c1db1036502c2448039289606f433e434fa7d21f0407b903884d3379c994403b8f6e1ef41b68dcd1e3e08d201cc5b92816383480d4037a7d20d3a01ac41d142a104c3e28039007600d434b8a1d101a1b8c3b08772806b00d438595f2806b107450a841304d2280401a839119a100d650095f312b627f420988c9113e00e401a80370f5520364ad88c9113e107450a84130f8a09a401c8035006e1c2c500887113fa1eae130820707060e1419e80431dc610d4504470b92b6232451d44139452104c3858a248827104c3d589fc882700ec01c8c07143a00dc62783851e0610d42098a008f5709a401c803500761f444c38c8b12062e3413187ab19d21b8c17f8a25144228743af87330f4a1ea43748a0d0b421482209ca09027708bc1c483270dd641dc141827b0826501435a8cbf00a604ec66a441387121bac1178327050641dc9df84130e8e2e8436986a327e6137c075805284d300e401b803b04d2261c4bf8b8d168a0e0c3d886e08f5700e401d957a84d3416401c8269143a1eac4838a251692337c516895b101a232495b8a08920f1eac1348a1d102e282401c803b19d2256c46492b68f5728043d5881514491eae1348a1d00722d243b08cdf145a2e3440682bf134e28247318a048ee713c4512426984d227f401c80350076205440c8a2514121d84371895b113e2dea134c41d142a1dcc1348a008ee7107450a8101145a1f1401b8e3517ce2822331d051045a3b0228ec7e70cc61eaa25fc8150d4203ecab087a30b62480c389441d8ee628642e384bf007200d401b803b083a28a4330860b1256240c5c68ce90dc21b8c50e86950ebe288407d86cb09721d8451288150f4616842dc851d1419107620e8773976a28a401b803b0c763c5c508470b807200ec3b08bef0dc512fe01c803b097e2874674895911d21c2c50887730c7628623b9c03b007212fc50e8ce912b223a401b8772897f12fc51486e7144a00e401b803b0ec21b8c4ac88e90e16284431d8a190ee7171c330860a8e1717e44d844bf8f9200c420eca190b8e107224cc7bd0d4a1a8c076441d8fa237148824405867e5b2a143c4951ed1097e02b86650cce1f344c08c790fd61fbc15d85c1125a306c597890b04be01940c0817b0bde34fc312425f80ae32b42e0892d183636ca0c5c29f052e059c0af854300f902a65b5810f18d1029e582803d160d029621a96031b7a2b32051d34f143d020e04089a318f21432040c0c30e4501feb86887b2201008e02b8023218a013202dc057004600d45ad405780ae29440518bb514c1015e0518a6100b6097c51a805714ba251c77e8a41072201fa02dc0a314c2097c51a86f500b501fe51c807f080a299203fc0a314c201fc42a8a5080ff028c530803d00b7297402bc0570316293202cc43506ad015e03f808100b2020c02b805b0146298412f8a35014a029c52080a907220e6c51c8a31083a29946c08a4901c20a1c51e8b672e11107612f8a350146298405483911472029c520840587de241c63b88de815302a40518a610f8a01fc04080590106015c02d825f146a202c40a8a6514ba25b45a497068153028c6688a60814f028c53087c500fe020402c808300ae016c12f8a35014e299471a89472e0e2d2452e40a784be28d40518a61072e1f1461740a380b2016c03f80810106015cb8487cd12fe2d1425f823d014e02a4520805900b601fc040808300ae028cb8384bf047a50243af82f1083a29743e6897f168a097c51a8405085632fc1bf8f4f066a100c51c920f030a59c2202c0a91482107452e840509322992202c4051de912666e5805900b601fc040808300ae028cb8384bf047a50243af82f1083a297464c920d090102a602c805b00fe0204041805701465c1c25f823d28121d7c178841d14ba1f344c5883912fe2d147599539196a28f41eb842b079a32641a387351472241c53240a7a5ae28f2051c4bf014629740538a590d421f344c38e75221a1d7c1788714814f1c740518a5d014e02a45ff40a38106020403f805b00ae016424c80a31482097c51a86eb0106020403f805b00ae01643858a391cee4572051c0a31492097c51a86eb10360c9c3278a65097e08f43b9871d0eaa07643e78ef912fe0f5c5a28d570916506c51c4a45930225fc63c8bfb1d2a1fb23b9c81b04be28d419384bf047a49346fa87ad0ebe493c3c98a3d067a55f2051c0a30f9d1c2e25f823d20b610d4a1388e08147097c51a86eb097e08f405180a512fe26245a28cc30e162904193881b19e6))))) (q (q (q (ReplayFast.packedGroup 6 0xd402b8fde948300d402b93ba947b015c01a93969477015c9c84a3980ae4e3251ac057239d28c601a8fce945b00d490a4a2980ae00d48d34a25806a4862510c03500ae46a250ec03500ae2d2a50cc0352265285602b80352345284601a8c42941b015c89a4a0980ae45fa502c0572295280601a902693fb00d47e949d3806a40a24d8c057006a3f2a4cdc03500ae3dda005c035001520a601a88288b6b00d42da4827806a209a410c035104125b601a8057165d214e01a805710a5254602b803512a120be01a8057105d212601a80571091022e01a8057011520b602b882c9097015c425406980ae01a2423c057108d255e02b8b58920f015c6bd481f806a207a475c05712ad236e3e2800e909b2dcc02146c98f76138c364923c901b376c72d47ab9baa24a47868e5b14f11e263db86cb09c6136c3c486cd102a4d7c3cfc7bb05960b149aa83cd088e3eaa3c4c7c50f6e003c04f41bb837649f2385c7b70dfb11bc9af46b58dce1d54805467d819a4c4409f42e780ae00d481b866110020b9c652882f121e19f466b90a314164f14493467d80ae00d434b866109f622d429d88250c3e1cac475899b1385134697e932b008618c45418a872086213217ac59d0cf9063e40a86e71ad606ec3e2818f234a19f417a418f8f6e1a340c78ed92cd201f217ac8150dce35ac0dd803d0f6e469434980130f120bd436586cd09a2379c96f8d4689a3081c3e2875f0f764d7c165935526864bf402183b909432a6482a8e0e877341fc22a41bb80aa0dac40a87c5007a1d7c3db809b2246074425083b90fb206ec3498789001e13447d286cb13e6480c38c400f8c76003a268c03d0a261f1430885a30ebe1342308caa3151a2b241758afe8b472a7c5728a8905d62b12289caa703fe2b345488f9d1621134672d8b8d134e1c8a0ddc7c700aa0dac0e887bb0cba19cc0de81bb036e051494e932b0086201c4d2891b1baa54d4ac08b4d1cb65bb21dcc1d1102a052c1dc87e68943074440a83932cfa052c1dcc78f03761a4a14cd2450aca3092134c057006a13e4289425f93ce3d64582419f867a2b02025cac1161e1a5c43a403b87121ad2018c38b04be00e40ed803f0f9200ec33780310c7a545c9df84d1053218441b7836d026a5724025403b8716097c01c84a103b6067c01f87c907720ffc1a382691bce1a04268803b0dfa3ccc3e6897f17f652ec91d832b090a10ac22487ff00261d7c46d84230e2509a625081db033e00fc1c5826889a3545c26843b984be067c25083b9277e0e2c3e6951f0cba545c6f3852e8773097c25081db0b66585403d87c90bf200fc1c581230ade31f41eb93290d02545c26886fd28ce0ee21bed3e906f916260d986148a5f1e7c03e429984be17e401f838b02461f24277850300624fa423d907707722e1414c447b81d658740a343b980ae00d43e6898112fe2fec5a283b9067a2cf479d843d055a47b42c480051eed0ee655d8e4d15090ab602b8035119a0cf459e8f3b087a3e6c73d91ed0b123ddc04580bd11520ab214cc34707fe140c2828013088e556477f829902d907e60fc80eb0d4608d21bec0eb06dd0a861748d828513015c3f78e47232d097e150881b09420ee42aa828903b60e2c1a9864d0f9e097c1be441380ae326c406425f874e1f3c4bf8bfb130224b463c845304be3a847f187fc84bf015c76f8c7d0fd6097c4ea899315d24e440bd862084bf015c01a8c7d120e276457a8afb2722497c0bd825f223d0a8625083b900f60a240ed803f0716193415093290f9e0ffc1be42a187160a2425083b90b66168c20985650ae6076c2b7869300f60a8423d852f234a19f48918a5f1e82178e00e93588543168c1c5896d09420ee42d9864d03b61a4c2b2857300f600fc37482a1236e03540a381bb23ba048438642a1854249f43c881bd0919168e1c5896d09420ee42d981db0d2615cc326807b051200fc3e483ff09121124009859d0f461f1c37483ff071644e411a85e31e3d1286409870a87734efc1a7828903b600fc1c58511077216e42098de7068e4d2a1dcc38b0f9e260463c837d2bb60ee457d8aff1fde2bda1dcc03500ae1f3c4bf8bfb130e39d44c08c7918363b24b548c9b04120ee45478b09160a2c0443c962b24be1c7c4a889111af6169c86e43b998b2274c08187d5028d0df64bf8bfb130231e460d8f6106fa040c0a380d507725a8c4dc8ae887732d145fd8c9b04120ee43f98ab8877300d402b8ec9067a3cec73d86611d4225448dc8b0486fb31645a28f9b13a62ae2144c1db0b4618f431f96210c7600fc28887cf12fe2fec5a2837d05123b2468f91ec86fb076c2d1837d0a2200fc31d863d2c424efc31f83b90f9e260463c8c1b0716576c3d580d509422bfc6d48af28f570d1c1ba8147255a50441e944a1a9be004c3f5871d0942152c7248f992c3605b431c43b9a77e065c144834717090a2601a80570f9e25fc5fd89871cea260463c8c1b05122b0c55b89c9150a2ad455f925f041221e44178b2f122e169cb1587aa8513015c01a8b4517f6233430d838b067a3e6c73d843d05124b5a1bec1db0b4618fc1c58099011a01140ed863d2c4218ec01f851100ae00d41c593bf13620b4c3e7897f168a2fec4c088cd0c360df44fe833d1f364b5c21e91ed0513040c5fa8c3b028e21240458cfb01e621fc454885d00fa) (ReplayFast.packedGroup 6 0x401c53c40b1a6be01b446d87c50f760b042028a9d14de19842e3833501622224215932b126a37dc8b142c1807a10d41608aa5247229aa160c435066a0b04055930a858310d45f382c08bab00f43e28af715fe2a8c53a85d5159210d417a8be707de049403845d58d2e1f143bd8453128e310c54644dd94124612202c06d102a236c3e287b916022b2c5528865128e4c2c547824708090bd657f89df15450b065888b09155e1a5c2e3833522de361206ecb1116122abc34b85c7233901b646d87c501ba0b04327909b04ee3fccb0089a318f20bd42ea806d01ba193c3e288db058209dcb0089a318f2269448d8ff321364d7c2fa84dd0a02366402186c9117e561a26ec64d0f761ee485d8393131a13745d346c991b61edcb39931d2aee09cc13a9203293d175603680dd0c9e1f1446d82c104ee58044d18c79134a246c7f9909b0f761ee43db85f726be0bd407b85011b32010c45f84072b0e4c741398297092f48ec84c42f5886a5c3419a8d6716222c24064c697015501b606e864f0f8a236c16082772c02269c73a89a51baa246c4d18ff3086a426c3dd871d26be0b3416785d52e1a0bd419a9295019200a424b89e7162201b453045d59fe650d498e958685eb58044d28dd72e1a03245cb42c18c9e037446d87c50f761edc16086ef26f23e1c38e80fb293257bc39142c181ba236c3e282c115f62b245468761086a091c3918d7f05bf26943d88ecc8583459406e88db0f8a0bd4160896f0c560b7c8b288db0f8a0ddc3b987868583037446d87bb0f721edc2b0935f00f6341c11884db0d92490c1b6809300864cac16085d5067a027c11e94991afd0bd68b280dd11b61f143db87d70fb20bd4328967d1a9e0ddca4c85dd0ee7091c3d542f58fb21f5c46d87c512de35ac31582df866a007c3b08723134a22dc48d8dd517d2552416f8435166e2b145438f1509f24aa459a42df8ec20cd41778b7d1afe02ac9de8a8681bb193c06e87d9071a0e5c1cc82df0f8a236c8b2837705ea1d848198afb13ce1d74570475995fe2b94540875d155d0bd63e288db22ca0ddc12387bb120217743d58ad914ea423c5518047066a35fc21582f5040e27cc1308e132b9a225a17ac7bb0f6e1b3c36684e301f657ec3ac42df81ba0e5c32782df15222a545a48a9885bf0374327838d2e1a1f1484d83990a02043419a88db0f72091c1c188c112363bcc4d28b01211a2c3206ec7c511b6193c17a827705be50bca4c95b1134a375406e9383162e2c4c5bb837881bb0bd432788190fce236c3e282770dfe095c06e42f590321f9c46d87c522ca1bbc17a837795122a5454685a5151d0bd63e288db10321f9c8b286ef05be01541b582470f0e1eac57c42df86ee20643f3864f11b61f143db895b0c9a0bd450f82df039e2c2216fc5390f8a236c327827704ae426c40c84530b8e1dcc7f187611cd61a5c51488750e56010c62182df2e191dce32787c52136171c46d8277281a1ff217ac24704ee095c37f909b10321d7c10f87fd05ea269448d8dd525061b7c3718b1116662d0c0ed877313092cce08686d8945314e4412495b86ee095c40c916501f601541b5916504ae236c3e287b7048e1e1c3d589d915ea2bec56c8a750cce1d840238b3312b61b7c79687b11afe10ac221843d129e010c08286d918ba23141038c8b0da2098c27182ff273e121a4adc7b712b62e3444f88c9134e098413192d70ffe081c17f8043085628a2599c2470f6e1b8c761895b085610f444f804304c2098c10382ff14531b4424384e3273d1eae8608661272a2c146238a768f0f459412b87c50f7217743b089e915f6279c5708823286204340238a290ac221b43c345dd848e1ff44d2891b1252375436f8f2d0dc61ebc3d88b9d13b22b6453a8d7f201e1b642218105129d0dde32788db0f8a0ddc54a8a99151a2a3c41b8b49211a2a444d29165125201545448f0d06d629a21bbc8190fce236c32787c50dde037413bc5dd2135037640c8ef70c9e1f9c37791010f8a426c27c88db04ee1d847358b0513ce1a5c2e3810d19ca03741bb8e2a84ef206477b864f0fce1bbc88087c5213613e446d88310f761ff44d289a3116e24a46ea87ab18f2313485d801f03b60dac3d7967f04ee182c86c848f021e0f5c40f915290633a847f1905510623482202cef31a7900d601a840480af015c5994c6180ae3d2a5e4c0571791314e01a80571a25313e01a80571ae50d5601a805706a9042e01a8057021530ee01a8057187507d602b81f4988700d463d48cb806a232a3b2c03500ae1d92260c057006a1302617c057006a3b1a607c0351c592fbe02b80351c21010601a805700812f7e02b8cc884b3015c12c4493806a124a1eec05707b92ebe02b8ed296af015c5ab403380ae00ca4a7c03500ae253a008c03500ae00425c4c03500ae2e225c2c03500ae48a259ac057006a2cd25bdc03500ae467a180c03500ae0c025b9c0572501005e02b8016802b00d402b801482ef00d402b817696b7015ca97443b806a015c21d43db806a0f6a5acc0351ca12d3602b91b886f7015c01a837a9697015cb584b2f80ae3bba532c0571f91298602b941c94bf00d48834a5d806a015c5d74a5980ae465a189c0350625295601a91ca90b3015c01a8858938700d402b89c294a3015c01a9608949f015c01a8d92949b00d402b8f8a9493)) (q (ReplayFast.packedGroup 6 0x2b640908af726f22a8c07082f512ca2be2090cac915ce276476f84c90d2e048401e8aff268a27d42f488b529423a5c395891d067e265c75a8b5a82432b2421a8ae715f61d843ff89a5123a4ff2058c7c511b601b476f80b1019a007c3b0818f159210d43ff89a50242426c57b880b0d2e2be44448b8f1a3d04863e2818f159210d405880cd003e1d8446d87ff134a246c0368edf0f761edc37793791d6e2a8ca798120831f02c4066801f0ec21f1446d806d1dbe1eec3db82c5158e2ba456b8435241213e44d28ec512362bb40c7896526f20484a798aa0858b02c4066801f0ec21f1446d806d1dbe1eec3db82c5158a2b6c21a86612412268c25086ef26f23adc54f917b024112868808add0d2e47a47be8e17153d0b1605880cd003e236c3e284a109f2033400f87610f8a236c0368edf206e1ffc1ab8ec5134a277452040b180da236c3e280b10726134440a82c50fcd147e1aa89a2858b1b9c46d87c5058a10d459b8ac9158a2b1c5ba8acc858b1f1446d803d02420b145648acb158a0d5c56342c58f8a236c1d982470dce3b7c162876d0ed6147c4ec8af515ce2b6457b8697165622d43ac8ce909e61e5465289a51346375c63c802b175a3ad4510479590a625b401a89571112265c75a475992a62e3463c89a71d6a32943ad451f8f8a236c1d986e71dbe1d645808adb15d21a5c27c851e8eb7254448347598dce26e44d28dd71236375462f8b7d03ea1ec498442c58ffe269448d8dd50eb2392c1624759951a49fc57b44d1803e1d842688723886a0ee2268cedf15922b2c5438ac50cc2091c27c868487731d841dc8a8d048e11dc3ca87fe87730b143b082471d864e546f489a51236375472540b180da236c3e280b1003e25bc19a876109420ee45648a87158a13e470744a1886a4bb422ccac90b4a2b121dcc31d07672a34162ca8f15120d5c54541bb959a2a4418e8aa681631f1446d806d1dbe00f405881210376144c34b81d7158a4d1454f41d783ae2a8c55283571541075e19a8edf0d2e24c442e89a3128a20044c99345179e2eb20ddc4351e8a2b245668a87158a0cd4391418f81560d5c5f8412195fe580c5848ae506ae2bca058c03d00aa01b446d87c50f6e1b9c0588b9f17423e9436684910e3a063c9958121162d063e0eb818f032605120c7c01d0f8a1eec8ee809910a25052090d233066a010ca9e90431182268c5fa8a272a6a2b3c0128a608163236c01e806d0f8a1eec4f980b10e3a03ec3a381211226035469383d325fa2c5ca9e8a27246502c6373881500da1edc36580b1058a5be411985b7003a1392090c9f3040e00f402a88db0f8a1eec07d87550e92075c11981450242505402192fd07722c5a058c8150dce33cc4f9803d00da1f143dd87b70d961e94272875f0376007411982cb0f3e4d0c97e84d1094101b646d87b700da205405891650dce0ecc22c8759019a3d949af86cd058a063c3d2475988b20ecc03680b10dce20543db8d6b1eca3e1a22cc3b301624594036881511b61f1443289470eb61f641238459154629ac54f90c109f23e0222cc7c511b602c48b283b300da20544328947007a1d643ad87d9066a2df44609043008611643eb47d9951a20dc5418a6915124a546df8f0c8eb31d6454c475b8f8a236c0589165076601b440a8865128e10f402184590eb624bc3c487d795be1ee635a8af88f132a8c5529273153d1d6e0368947087a010c22c83b31552232444f806d128e205443280b122ca1f143ad8ad914e22a243b9c10d1b151d6e0368947087a010c22c881510ca02c43e286b514ea2a3402382471d3e098235aca930eba29ea22cc3b300da02c437388db097e04547d289f30f110ece058806d0f6e194435a40b180da02c422c88151176236c3e287bb076622841c686f30ee6091c3dc94a506da081c956875b15b22b7453890c10d2e1f5c12e82ff090e123c21581b123fa28cc1e980428faf1f1456c87bb112e22547be8b4500862d4c4ed475b80da02c422c87bb07660e343dc836d255a081c3b9824711421bcc40a88bb0ca200f43e287b70f0e2bdc53a8697008e098444a8bb30dbe1d6c7478af88f7319349df4787848e236c860877914ee29e43308ca08ef313e4123810d1b12461449787b123311dce03680b108b20ecc45086f3102a22ec46d87c5151a20dc5488a8921821a5c27c8e6716f21d7c021870b1525116637a83911df90ece0368815016222ec46d87c507662a1c5468a8f14d2101621a9238876701b409f8815016222ec3e283b315ee2b3453c845915b90ece123806d027e205405888bb11b60ecc2ea8ac515b6274420243b380da04fc40a80b1117600f446d87c515fe2b2493f8af90ebe1c2c1d980428bab1a5c12390c109f236544a98959199e23a467b8d8914de29dc202c435183a2f7a058c8db00da00f440a87c501620334432867d0a2618442d18405154a27147a28a9d150630741238bde880b13e434b88db080a2a1c54788370b8e47a2202c6970f7225e2058d35f054e01b42ea80b108a6251c192840500a219842e382c10d922a7cb3f8a6b150613e4b5b46c9866a1b245388a7914d21c8e27c86972d251b2619a810d0d921a5c3da89311192249c1c18f0d048e2a22364ca910eba2b72160c8150de616e4a118edb0b361de2058c06d26be0a9c2ea803d01621a5cb3f8b11159a) (ReplayFast.packedGroup 6 0x16406e8055044602c446d87c51dbe2b6453a8a8d008e091c57c844b040e098444b8ccf183617a480b84b9094107ce162806d001a016406e8055044602c446d87c51dbe3a840f984fd8cc220dc56d877914ed07ce3e288db206201541118af5151a199c0f944b597662d14725444b801a1f1446d806d1dbe3e947718af71a3e52820f9c2470f8a2b6453a804711b62bd44ec877b001a0e34229806d08961d7c3b68af903e6265c44c84b184c2098c158c2b1062507ce3e288db15b23b7c3dd87b70fd61fbc38e83d70e2607cc2b184a1aac22bda225c00d00da1eec1848997134a1fbc3ff8b3d07ae10ac02194a52ade2cfa184c247008e247444c8dd504c2098c79682b100210b16036800d00b2037402a822301620d4c46d84530f8a3b7c1bb82c51d42091c3d589d915ea2b6457d8a750ec2011c144891d1132246c6ea87f321ea098c72586e301be0c241818a04851325ac4cb89a521521fbc59e8289080b05fc06f8c6a858b1f1446d80dd00da003402c805504460ddc162839b95f60dae3b085dc858b1f1446d80dd00da003402c80550446206476f8b9d125226941c688012a8e10ac77183ff2b8e4f2c243422386d60032090c935132e2694310861f1e762dca06ec7b70f764de4058806d001a01641c688db0f8a3b7c4a3909b220209dc27c95b9124e24a460d89a50242010c1ff80dc824310f45bc88070d2e39aa06ec7b70f764de446d844b03e603543f98b00816301b4006805911b61f1476f87bb0f6e2b9c4c98ad709f2027c9bc806f15d6010c34b8b78813f01b400687c511b63b7c02a836b03bd01661c6938311b215da006c7c511b601b476f87bb0f6e01640068ac7013e2bcc07a8aa1023e15dc9bc96a8813f01b446d800d15d22b1c21a87c51326016401e880b01622bbc550831d24562a2c78c8350801b016403688db0f8a1f240068acb15ea027c40580a70ec203745528335063a2a3c78c8a771c42246c4d2808081bb236c3e4809f014e1d8440587c500da3b7c78e82bf2832010c92e833d096a268a04fc8db159601643e2806d1dbe1eec3db8b0901ea2a9408f8b050aee2d249bc8b00801b016403688db0f8a1eec3db800d085610d459b932b1592027cb0180dd153a179c537867d2a823fccb698e050dda018478583d71c261c74027839b24760bc49e7409f886a2d9c567400d80b21f1446d806d1dbe027c5648661024200f440580b12a822a744038335134a4c3c49486972b7e2b3c5668f19001904863e2809f159219844e6805911b601b476f87b715aa037454e83350bce29bc33e81f72a823fccb698e05261e1bb403083f707ea1c74392869f0d3a1b2c36689071042135411180b281bb016403687bb0f6e047c7f993790aed027e02c806d11b61f143dd87b70242027c08f857726f2037484d82770c8a42345a489a50fca4c74b6989290e3a51741eb8721286e48ec027855281bb0374588411f902a1bcc517813e81bb1a5c4f88ea115fe3b7c58d877f1fc615dc44d80ab134a268c2bc86f9009e13bc27d84fd1bae24b42998a2d0c3e12e4486912c813f048402c806d11b61f1404f811f15fe252406e867d134a1dfa08fc09f0242016446d87c5023e1d7c3b08645102a1bcc2dc867d0a39047e9bf928f0e3a0fbcb8688150cfa3a9a04fc12100b201b43e2809f102a19f475380fb0589027e37687c50f761edc0fb80610ec21ffc4d289a3125231e404f833525fa2a8c55787eb0cc21fbc38e8aa91b860f5c3668a6b2476088c1cd804f04aa4f3a04fc1f70ec21ffc4d58839134631e44d2891b116e018437687c511b63b7c3db88891f861a7c16280fb0d961b3426f84d5045a088c059809f00fa0bc44618175023e515c99d953b1c8e0ece4108906858b2c5c57c917b1551048602c87c511b601b476f803d101602c4162876102421ffc37680611cca26942598f1925fa378a162cafb13ce2aac330945a824302c440580590f8a236c0368edf0ec21ffc4d288b702422e3c81d92fd12820f5c4448f190d2e12c2090c7610ffe269476f942f172102c6405803d0f8a236c0368edf1e3a0afca0c8043293250bc19e8b5f261d016605887c511b601b476f8121058a091c02c8ad9158a2b6c53884350cc2276c6df8b9c858b1f1446d8a87086a0eca02cc7c500da236c76f80b10242077c02c89d914ea2b24023843516da0ee457d803d15fe0b1457b869709922cac46588b5120d0b163e288db007a2bfc564843500da3b7c3db86e7011e1ffc3af84bf15f101663bc8a6f00b229da0efca8b14e62b9c3bc8ad6824302c43e288db00da0484162879f086a077c574835119c9077e21a88db03be10d43e288db00da3b7c2028353066a2dc478289491caa0f5c330903b1605101608682570f8a236c76f87bb080a27745808adb154a1a5c27c839103e659846c491850086249c12582bf2482333c60d8c7916121554b1584c9175a128435b479f95962b1456391b51599128615c8b5a858b048405888db00da1eec3db9379058a2b2c5378ac70bce2a72162c7b70f764de409080b100da236c3e28435058a2524250879514d645ec53b4795886a04345b88ce515491286539900715410b163db87bb26f2048405887c511b601b476f880b1cca4f8c4b283d715da063e21a92611e0a077a090c25701621f1446d806d0f761edc5738a751592))) (q (q (ReplayFast.packedGroup 6 0x2c0a3cfcacb02022c040998659151d04ce3cf803d02662ba40808b010016202c79c87e114ee0e44552817316051e7e0998b0915d20404580800b16922c1437a8815019a36ac53b8aa501c2251c4ef8aca82670404580800b0f3e29dc8d087870dea04ca3cfc10116021e7c40a8133901604ca3cfc1011602002c4ee93f90fc21f7456d839707221bd45658aa502720cd457a8e2109f22d2a3c3c00b2a351d769ad87fe8ea73edc5814747920e497c4a84741895e1d1a080c101022a206456543b980161b1208ac10108a6045440a82ef960a1d8454792ed048e0bbc16fc2df0ffd04561dc800b2e26014c08a8b090e825b8c552474194ee114c976800b06a60cd48038af50402115e8558d6687730454584800b291e0ee4552833513be2c9406a845713dd0ee6005839113f10456405810180161f2408a8acb086a0ee43a980a70e821d8408088710ffe4c2ca3d8aa48ea7002c3a98eab16091d4e08a8acb16120ee453b843500161d843ff89a5123637547258a8f10e22cc455243b9801640247748a8f022a2b2c21a82470e822c241978aa51a063f844c686e707722c123a0cacb151e1f24053803d0f0e0c7402182bf12dd04560058115160a32f40058115160a1b9c3ef839914ee2f4c5528c85151e2b6c3ae8fc715e904560058db9001632143bd87411ef204543d547419ce2018208acaa5001632145478a770f922b6c08a875d15ea406410084db0e81045656d8b07001632143298115071a4b144b98b050ea6476c3cf87ab8f0e010a3cfcb0700160d1c02e8b028f0f0cf421e82ee8ea729dc5478edf0ef22bd2329c00b1ef104565528adb160e002c6428a8f14ee04543ae8af4822b2c1c0058c85022a31cc3738c6c822b2c1c1008adb14ee002c6428a8f008e2a944f78653048e0cd41038d8d0206185493d8b0300161a8408a8fa51aba1d1e283958c8e83357458146c98016316a18dc31b03f51ad61a38ebc813f1ecc5d98c59013d1a168a784e3012d198e48d90728c8b040c78a865d2d65177621e80428ad32d9454045538ade44440e6453380160d1c14f8cba8a5b0e4c26e451d8de21d04529866289fb1a846a744ed871e4fba26ec0f70ea64f2407844bfa9fa4bba250c7c121a9112e07b838f045e0dc2195c4e30655109e00584f0883b002c5e0441781f218dcb45807c876b1ef49cc80f086d71ba482843518d461a94075432b8e8e1b4a162c21107ea47ea161c22117950b06acb827e854304dc2fb427f84e61faa111c19f10b907f6b0e861283e708a489c40a98f6225fc5a28b891422120c429409facaa181a036c82710a50166414887e801b2a8c2e38aa48017236c3e2806d1dbe0034005803d1f6e2684a4c942f00b24e0c04f885b171a2be4054930f16ee20da054c00b001a10ac21e85690085027e005803d00da003402c93830aae3edca4c89a111b61f1419a81ff25fa2a8c5528a830ad21984a744059801a002c4d08fb7285e00f440c87c511b601b476f87bb1d7e105c3fc871d059a0b2484b9041066a222c61888e915da0164390894309da03842f7405990320e640ed91d10839002e3e288db00da3b7c02c800b04ae02a402a822303e60cd404f41f395462a7c3bc8a6a813f1f1446d8059001602a412b8055044601b404f80dd0162091c76f81f314ea29c436484f90d6a1b9c342875f097d07ce12382570f8a236c76f81f315b2388c64082071f4a1ee20f9c5e70ef22b6a06ec24704ae3b7c81884fd13b22bd456c8aa314ea199c19a80e1008e36342f5810514922462058c25706d6208a054c00b048e095c02c88db001a20643e2806d0f6e02a4091839918ca076c98890cb13ce09dc3b080b10a5a1a4c6f3901d26520cac79993d1091a109c2b2842b077a4d7438c8b0a81630034054931103b60e64005825700b2206403687c50f76261489596751a4e0b0c24682a107a902a604f800b048e095c02c800d00da236c3e280510152018413b970d2136140408694531b8502a640c86f30b722364a1182c103fa166423f8692813f002c12b805911b6003440c87c500da3b7c57389931542027c19a80a906a201446c388c1118e24c447486970c162bac277942300c102a61cc931121965aa2005c059001a1f1446d806d0016264c5798aa1151601bc4d980428017016400687c511b601b476f800b15ea2c245478aa5072e4e0c56d84f9015208ec3778c6500a629dc13f8d89040e249c66584f481532a945808947169227da005c059001a206403688db0f8a002c9c18a83151a2a642f38a6907324c44865837913ed002e02c800d00164d44541400b801a01b43e2800b151a0e5c054823b0dde31940298a7504fe038410387f3184213d2054c9472135002e006800b1512179c5388c65019a1bbc880400b8cc20cd402c88db001a1f140368edf0f6e13e4adc91d327820ed4493869f1996002c5888b17153203ec37786cd18ca081c698400b9836326c496866120861fcc87a80a901c6002c414890f10fe021a02cc06d001a016406e8055044602c422587c511b63b7c0f98b9d124e306c16284dd15122a4c5ba85e909422a4226ec06d001a016406e8055044602c422587c511b63b7c0f98b9d124e306c64d892f11920b141c18a7114f61e1c2f484a1897255821c1c247021a276c1c1844508861ec419f834109b9112e162806d001a) (ReplayFast.packedGroup 6 0x45457992fb1502165c557824100162a6496685ac8c57003c08a8af315ca030c05385c129422c422cbc11515e6038419a85968b5b045457980c3001e1dfc4d2891d278d090e3b482431afd090620e82408b2f0454579800f1622030c34b80a70b8228da20ec39706cf002c9cd424195ca003c588811515e6002c54c87311b722aba08ac115048208ee379841c822b090420e86f5001e2b942cb8115048217f400588150fc2107454c85ad04760cf45618367162d17f600588170bfa154c3ee45ad848e04545728597001e2c4434b8ad523b2193446281cd171a38ca2cbc00f16221a5c08a8a8115fe16b454c85970ef116b612085698dea1072236c849110d090658d81151502003c58889f11fc61a5c31d80a70ad22a642368aff211a25ec4d2824504823754315446d801e16b42b48a9916223f8c00585d11b7211b2315d63b2a92042c30445ad801e15a4ac345798b4e01a448b45698c76029c0078b110d2e3f8c00585690af2144403f96030efe0cd405589a5134624c457f891b1baa16f46c28c2719d515e631d800f0af115a631d800f072e15a42bcc139120115a60058ee488db2abc34b85ad16ed045600781150f0e1bd4005948f016a18ec41841158016413408a800f04762634379958684772b5454c8247001e2c44557862b256e1bcca468ae4822b002c3f183930fba345c08a8815163504563bd862a801f08ec0078115084e240411dc00b09e2045405a8a8100a611b4579800b0186029c2e0856904ae08ec71a96e32c061dfc8ed8ad5155e0cd48118ba3134a222466583eb1236373c6c28105103d15a62368af30186029c2e0811515ca3f8c05a8a810d5a002c54c80470af20d4c6dc8ad516da1dfc54c8b1b15aa0c344f889a5134e22646ea8e750ad2432451f87830572157499c88468af3045405a8a8115ca2a640238fe308da2bcc557820101c21afc081812d10da2fec2bc84ef18fe14922bcc46d15e6045405a8a81155e038454c8ae5008e1afc081812d0af221ca35fc00b022a02d41008fe30c26185432e84ef0d9215e654c8fe327fd11b608a800b0af2487c62d80b5103225f423686bf224e355408d8cba8d93269c3fe45798ba2002c2bc86ef0c562c5c3288bbb1c7515e6b0186c919824edc08184ef0af11b263408fc68af33f8c7628e3d0ffd045637685790f1a04542e884e126a617dc34086a30d4a54a4660411581861bb42bc8c190d9201841c88aaf066a2bcc005882b1502038441b960315aa04542e08865123222cc2f797030972081c36786950f7a4c8a432cbfb0efd1b2600586ed178115e60058579291e40f4b66867d0c5515e637686c90af120de37686c88af32bfc540810d00162b542788fe30af21a2c31d8aaf1d4248aa414c54f0e2d1f9e00592d08fbf1a8c25486ca86930d2492b47d9914625b23ebc82111190ece06d80e30765187692893eb132e187444447c997121f422cdd34f0a12166c38945078a0e3b823e2c4e1093233d2178c25505e21dc438a4331909622c2177c7611c95073e0e780a7160e1f3c4bf8b4517f610e440081a9048e0e120e7c0a7160e1f3c4bf8bfb039e495442c41cf814e3704583411f9f2e029e0e7804302662a3c0808b010f920bbc0538b090f8a2b2c08f8cfd1549047e09982ef160a1f1409f8acb102a073c0218a8f02022c040058d0b0d2e1f5c574811f2cca13bc19847d785de2c1440a800b1a1604cc3e2813f039e04042f294748f8b0bbc22987c9014e2c240e7804302662a3c0808b01001636e455283e504b90bbe3bd800b0f8a36e417747c5839e04cc63642ef85de073c0218133151e04045808acb1fca2c0c81d8b090f3f0f7c0f442ef85de002c6dc879f1612073c021813302022a9450983371182073c02181331f462a3a3d5c00b20991e7e3a982ef87ae073c0218133151e040458087c915960bbc05389ff11c22c0c45b8b21140e2a92177c133151e2b2c0e78043067a3f941eb81011602002c584842103d22c1440a8d0b023e1a5c5be96ad2cca246c2de84ef134a34a429241cf8f562c241778aa50f3e073c1eb8133151e040458082ef154a08543d58b090f8a2c1438f91ac8f8b073c22983d705de2a943d58b0902662a3c0808b010ef6097610a833506b63a74665872b181d073e1778aa502662a3c0808b010f8a1c740e7842b19c1073e3d58b0905de2a943cf81cf102a2c0c3e2848103b21ce412e47c58f562c241778aa50f3e073c5818133020217543eb87c5088e0a7464c47d78f562c241778aa50f3e073c40a8b0324fa11240e9825d84ba122a3e2c10102662c0c17781cf0f562c24552879f0baa2054287825d85fe0bbc5528133151e0cd40808b01042a1a5c123825d112e3f649af8ae88a1f513c2d885b70a1e004a2eac07b064a0a5c6129482839f1eac5848101039d0bbe581810116021eac58481330f721f141c982ef15d2175411b8af5023e2c142bb92af15b51756080813316061ee497687ab16122b2c5808a8f07ae101c204924103d22c1440a84810b6e49fc71f85650ebe0ca414e871683d31c7c18681e885df1f141c9810102662c0c3dc836705de047e57a8133151e0404580811f0baa2b6a177c1330f720bba3e2c1010f562c24580800b16922c1440a87e0830b0d1c1b7836d255a483c873956f030a00640b880ea8f73002c6dc47ab96ce)) (q (ReplayFast.packedGroup 6 0x13c40bb80a705f208ec06e42f9801638d4b89811c847705dc11d40dd822a1fa40058a8d0c2220647bc85e501ba0e6a11dc0a7022a198411d801f104508ee08a8055014e1fa417c876116d21694304823b0b46040c69a42f98b4a2a7a11dca750b4a29c20bbc5e5018504562f28115027b030c05341158fd2045441b800b09e217942bb8061291e1bb430d811d0e9604f4ab287eb0e3a52b42c58d5c827b002c3f485e5022a1bb42788061106e15dc30d948f023a1d2c09e85c103ee265c4c8891d116e2ec419a843510ba29bcb44869501c2318a09ecf45027a26445fd90330ffd04f6ab287eb1552357438e858a8067246448e8bfb00662fd41458ca512d9047630d811d153a2a8c3ca8a6a823b047453a908b14dd047607089df0fe1045600581150fd217942bb970d0fd217942bb811d027a54f4021800b0282523c11d90431346237c17c8a7914de1c7c2178caf27d62fd40bb93e085f308ec19b80e120ea2b3438f8a268477007c53e907515a104f63f485e50aee04749c1813c823b17943f480c3023a08ec2bb82f927061afcb8681a3814e17944fb81a3132e1fac38f8af70bce29e20d1c5c1123a22dc49485ad0e42068c3308a75151a085427a46bf8f560be63f485e5023a08ec2bb80c300160be435f850d132e264445b892917f61bcca4780a70bca1b241b446f38d7e2a9c38f92328d930fbc81f8b5d14e91afe57d8aab003e29f45b88ad085f31fa42f2811d047615dc06180a70d921afc55582f915a11b263f485e5023a08ec2bb80c3014e007c35fc5c10a1a265c48e85ad0fd218442898661034515de005887b0aed0be66b383ef132e247445b82f91aee475c57b821515190be64f38a691a6e29e208ed36f0fd2179434886bf27065c347f98d6707de265c45b811c85ef0cd472e411dadce0472128c25104a60bdc17c8f5e8d7f1fa42f286910186029c2e086bf04e65c34a1792d48d7f1fa42f286912e1a030c05385c10d7e0de419a87e90bca1a442fc80c3014e17040058b490ec2091c2898d7f103210ac7ff8ffd01c242cc1eb8f2323b6378434a874b0ead1afe19a801f14fa2c3454a82150d2e322427a4691801621ec9b785768c571a849b2829f29361c5417c82528b5b00a401285ee8b2f002429d89088b174b948ed4091812217a21ccca9f01c229c2100c0b702f205620adc15b195a25b20ddc9a318f21fbc4d283a70756427ca63418f81c20d520b9c69707de0fd45438335042a24c460741698b82306c63c90f50fd61fbc15d8bc8826729ec56f83091525033e00781bb0b16165c099864f08a60e640b48aa1019e05cc55185bf10aa49820b9c1730c7e029a0b9c00b07320804021842f0b8259fc97e9322819f0e640b4885522fa05cc0678aa882e7114c93041699016002c3f08043007a202ca0c9499167a269448d83912d0104ce2cb800f0266010c01e800b02d239ba099c58b0b2e003c0dd85ad0c9e010c1ec8337073205cc53c8aeb2c1a038466588df21422a440c788550265063e2e0913c82e7010c01e817329322154053942f066e398c4d2946f111105ce021862b0d22010c1ec835308a60e640b98a750b7e21540c746918c560f6419b842f08a60e645398ae71ba22304463891b021a332c4668cc311c233945b7912f1f2918ae1cc862b14e60f642178ba329ad18ae0058353073208041ec8337085e18ac6b288552046527434b8f7a8c57002c1a9839904020cdc21790ac8bbb37bc54445ad801e00f458689e71cd2193c0b98aee8b2f162c00781bb073200f415f8b6710aa39943279499014e2aa421a87ff134a24745858adf14f62bb426480e1178d162e00781bb0b2e2d9c15f94971cca193c5b385dd10aa029c2c5871d0b5a18ac56f45ad901639940058acd19ba16b2315d42f22a117762ee8ac68b5b00f4732800b0dfe39ba2cbc00f0376165c2d689a1287a003a2d6c00b1b72193c7db80430b5a2bb22eecfb715d916b67db839914f63edc56f8855014e17043568fb7099250bc55480e11865165e405859728322b3a2cbc399159e2a74537880b03063aec3279315158e05cc5664399807a0e64405800b131d0e66405800b0fc20e6401e91a11a1625c478441bb801e202c01e800b1cde1f8437686f90b2e342c1cc801f037600f44b785ad101608542ee8247066a337c4a98acf199636c40c145dd807a07bc0218b670b16526438e91588b5b21545438a91086a0cd434b87610ffe269432794bd1111165e0078241801639bc37c82410b2e10ac3fb85dc8b2f00f40058e6f0df2090449f8fb729322a4c3488aa88483202c00587e11cde1be401e839d057e50643c5400f848208ec0074115902a32f2007c2410016165c43d8aaf2706045457980c3014e17040078b11066a1a5c7ba877e8b2f045457982410186029c2e0800f16222a642bb8aaf066a3f8c7b7446d924e24a460d89a51b5e17ac2618b848863059c1e7441d88da071a120c00b04822a642188aaf259a10742d64431822a2bcc06180a70b82003c5888ae5066a5282120c11515e6030c05385c1001e2c4434b824125f6095c1238431106650ca218c00f00160e4c68584310fc50906007811515e64bec5728b111502090456a80c30d2e029c2e0862b0682165c023824719b61afc5b68a210bd2358c48f855d26011afe4e384f311fa2ecc6ca4597801e) (q (ReplayFast.packedGroup 6 0x17940538edf014a2b2457b8ad913b210d438f84c90fd64dfc98e8a47132e1da43b386670f621a6c34c80331236214c413902d0bdd0296053800b01060e4c3f1805b022a1fa433087e5017e268c05289b8817f0d1c2f28c79125a1fbc88f83d7029e06141b69559195609c405f417382d2047408a87e90bca05dc0538edf165a1984052880119ca2694086891d14f224cc9fe416980b61794633411d810604542f2805b0772030c08e80b509a104762f280c3014e1704041811500b60ee41a9811d150e29bc56289cd2a822b4402383090511047608a805b010617941dc80c3014e02042e086ad023a2a5453e8ae113d2011c5b6816911825bbc08d8b12823b020c02d83b90eea046c7408042823703ec31540818bca15ac391845880b7002c278800b01062054685811501021ef402d9403023a046c04d867714ce149208ec083102a016c08e80810f7e1ef42f2800b1a1604543f49137034605cc04e809914ce4d84b52860f06e61aac32e83d70fde26445fd900d10020a74b1c4173902a06bc2d88172834720540058eb10186379c11a417394ce004c511932c80b704540058083102a342c08e85e50186029c75887e903461c743ee805b042616840eb87a91bce0ca208ec0830016327a040c0830016327c0dd8115010620540058eb11a161f7408e85a10b6e16c4009819700b602046eb817303ba0a34a1794b1161507762f280c3014e205408e85b7037616c4009819700161f742d0805b010205cc3f58c79123619dc3cb85c1022a010c995833d03ba50bc97c41dd867a0e0481181030bb6166c30b41738106002c40a8d0b1d6209cc14680810016020c40a8eb11236179406180a70b82010cb7686971f190206041800b102a342c7588997134a1fac3f7827f07ae0aec11b80432656531c92e83df07d22fd4394876d139a1d6a02dc0830bca030c053800b102a342c7588115034607dc02d89a50eda020208ec1bb03ae020c40a800b0bca030c05385c11a163ac408a81af02e6068c38e811c83af020c40a800b0fba179406180a71a163ac408a875f0f1e06bc04081a303ee26920d7c1d7013619dc34981af10d253620ebc0130cea07720ddc083102a002c2f280c3014e342c04c81bb0ebe49f413f899117f61ff4904865d15f22f0490f878f03b906ee041800b193e026404e808300162054685811503ae0a6c8ed81bb0cba14945db86128377020c00581bb24ee3cf20ddc5e50186029c2e080830016268c496862124ee06ec021429b8132027400e811b0a12185430b829b0cba0b020ebc1d7042704540058083102a342c2f280c3203a0b4c04c80a71d62068c02d85a103b9016e0418115102a002c2f280c3014e342c0fb8997134a1fbc04082bb05ce1ca410984c927fa246448f8c5912060da428c85231d6a32942c3805a85cf354cae042138b82274456282e715b107de05385c1022a17946eb891d1252317c2f585e90e4224cc357872b01b2037c444833f16f5075e2f280830186029c2e0800b102a342c758811502e6068c38e8d410f49068e2e085e50fd640844cb8dd7123a24a42f487211266130c26584c901b2037c50a8a8882e709cc56f8d631615047638a93170f51037600985b10cea502a041c00b010620647bc80831032002c66e811d0106037408a85e52e16030c0d186ff18e504760bb80a70b82045406e8083128e04744cb8dd7123a075c0b986971aea29e20b9c5c10b5a2a9c54f8a6b15061a6c0b9901683af170448e85ad1bae22240ff8335067e2a7c5358a83175a05ce1098010823b03740418453022a251c0bb811d074e029c2e0877b0fd61fbc15d817303ae27145538a9f14d62a0c3948047080a29620ebc92503ae0cd4444885d10b61ed44d2894512322e3446491ed0bba33dc4d88b7683af27840ff8bc90abe23fa0b9c177014e1fac3f782bb01ba020c08a89470ef659fc49286970d3e278456e8a7915222f24008855f0aba18b208ec0a70b8204543bd804325fa047471487ef0fd627145538a9f14d62a0c1f483e70e521324023884b11fe466c45886b1112e43fa08ed2fd0086265c6ac891b11121b5c96b40838016047440a8809023a20543bd808301ba04543f485e51f42030c28980a70d2e17040b987ef0b46265c26490b8823b020c06e81150fd217940fb811d016a030c286899117f609dcb00411d8fd217940fb80c3022a002c053850d023a265c63c8187123a0bdca8a408381ba1fa4b868f45153a045454f80dd154e271404185e50016205417c875f02663e84061967f1506029c8be8b2b183a1dac0eb96ad030e22d402187591b2a424427785250c2a1974998961d263a0a743538ece85f320547a280dd00161ffc4d28dd5101220547d0967f2ae5020e55482f901ba04543f485e50aee02d40fb9499010515de17c80dd04e604543f485e5102a3e84061942f15be144c053833522a10be606e97190267002c4aa40dd801613c40998e351e4e045406e800b09e202d40998e35030e08ecab292fd265642aa099c11501ba002c27880b5030e05dc053884d0476526417c86670cca04cc4cb89a50fde1fac55495fd05760fdc2218b131c8e5c22099c11501ba061c0058177014e13c405a884d047652642e0813287371c9458942f98b8256c44d28133923a16b4099423b801613c435080fb0eae1d0451140dd8016) (ReplayFast.packedGroup 6 0xe0c2bb442d888e3d721c1c3830b420bb40538b07025e2a9421685b10f421e6c009932f08920ad4584442d85fe029c5838c0116090e0e1c1865d0856029c6548b06870711c42398692856b3ea455c412f814e2c1c61680a7160e11640978e0283df0c9c1c48486825f04bc3af8b3d15720ffc0538b0708b2143458287ff0856206c3e68383151e0ad40f781d314ee0e2c2444383871210b20f7c0a7160e1f344c38903191625fc2868b05025e1d7c3ff84430ffa1974289881b03de2b6c2dc82b503a61a4a15ad27d160507be02390eb08a621642c382b5062504be2868b05103611640538b070f9a26044c3897f131231e44818cc3070615ac7d88a7703de162c2d085b915b6014c0d88a8f008e14842778e030e3a143caa781c10d0e04bc08186172615162e0538b0708b2143458285779c4e513a2b5c3d7277e1fb42db871d289d0e0e0538b070f9a25fc62c89871916143458289dd05fe0c9c547838315b615dc2b58af50b0e29dc1c5834f1dbe30a49ca80408b0f029c58381231eae04340f78207198a0d1c1ff95508aef143458283270706015418f8325014e2c1c3e6897f103616c42db8013277e01f40e98c2b03de057c2248caa8ad71434582831f20360e0c56d8327151e0bfc0538b070f9a261c645940b14ee091c7f645238e52255a1c1c50d160a0c7c192881b0b720e0c80d869303b2074c03e801316061504282859e8707029c58387cd12fe1434582803114ee16e41938a8f168a261c5c689811036277457a85230f461ba458085ff0705148e0538b071c4e1162289c0a7160e14345828445100206a43ff875f032e1f344bf8b451f360e1455c823d1606144c0098447053a56ba289c50d160a1114400809d03523e6c55c83ff070a1ffc3af881b048e2a3c1938d570a1e0764240450d814e2c1c22c8c150ec232c40d587cd12fe2fec4c38b8d16922c044ee925f1fae2ae474d8a8f0f92134612384bd8b9221620cec19d039111663a98b0883df2ae45a28bfb03de0cf473d434f83b6193470493bf1aae0d3c02a4457995e25445a6442d8ebe3012202c697075a2fba1fdc32709590fbe0538b0706a638c41198acb064e206caa78d011bea004a1dcc10f14110e460c08a5885ab1bc44af4179885a0f6408f898b1072117c19b898119960d740be89bf1afa23341d882d52915056e1ec833711c2237c45b88cd06ba0ec4a4582e1034a02dc0bc815a86d31a7c4134361814e2c1c61c80a7160e0d847188aa486c3029c58384530f9e260460d83610fd6391c580871d0abe2c0c58285e90d4231543d98a8f25da31421b0c729065f029c7018b06861320b45e488d71c060fea17cc7cf12fe329c43c875a85ef2bcc57882e79c622b1a169c6a51a110b069f4818c853712f435b428998f224b493342718abe2f2211fc935132e25d211bc8a7146106c62d885b7103645c49df851b0362076466392a2845b262c41c897f17f6260463c89c3120e255c3ff8c2f110649b2109c2471bc907de4c09043147a2a920f7ca77157241cc21e833d201e30ea0eec35127e502fe05f80ce83af0cd489841bb811622c20d1c6e909c216e49af8537045a01420c2ce41204905dea398ebe82e743cc5494169864e474209ec97f168a2fec4c092d7047e0ab208eca5b1376369a08ac81b0dd60c9c77d924c819b08b482840c9817e016c0648a87019a1dec2138acd0d2e09741fa8c42819b02fc0648a87048e0cd402d835300161fa47f9954103de35fc021842b0c762b3c3a886a1019a03c46ae84db0ca24d7c36882971ba61c5410f8170819b0a7c79183611849032605f805b0fd215a47f98101159d02fe02d811500b60d4c31d80a7019a02fc3f48335086a144c0648610822b002c2e88335086a115a066c0bf07de002c3f48569019a523c5a18335086a2e8c3ff8e6b0d2e4d1480385bd08ae426a066c05b0ad202fc09c863b0fd2426c84580a6817f0fbc02d800b084e02fcb8980cd02031bbc3a886a11f0d0336acc8a7b174657f205fc05b0c76016c21383ef06a6002c3f481011ace5b4c63c86610c22174417b4083886a0cba040cca52252254202dc01f01862b1c3f4805b0d5a5aa46b3899d1072265c48d801f299a53cc5f389df086a033460b949c80b7359c4c88bfb003e002c57584f119a62bba019c2f30fe5007e08a85e50016020c02d80811b72007c05a80330016020c6dc811c8103179406180a702d2016c0418115017e1fbc13f817707ae0e341c89673046e020205fc05b02d21fa42f280c3014e170408a9101168602fc34a89971322247444488e70b5a1fcc0b990f50bd20cf41a0833f01be2c3409e8c53159a0c2c76a417780b605a408a87e90bca030c05385c1010602fc34a8b8b13461efc00587ef04fe0f5c35486a706de0354ab795290fe6246442e833d008632ac21589b92806426a0b4c169017e1a84041811d243e2be20b4c5e5017e030c05385c100b61a84a4c81150cc231c490440bf817e04f63dc8082817f179409e811500b602fc05a811d0b8205a44cb89991322247473a8bfb02ee2b745668b0d14f21fcc87a80df1cd644a4652828b24d65c1a0bbc11500b617040b9c7e916fe44020b4c083022a016c05f80b5023a002c3f7827f2ce60f5c93b8237286e476a05fc11d0bca05a40b98033818600ca052cac915ee1e7c5464033822a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174484880a301961c14384870719761d5c9068481231a06cc18d8503027106ce269813882c30bd456440a38372032c7af800b014605843df947f03f50586792816d07a9028e0b080cb0016483414c807d059a0b3c5a08481231a0f341e8800f0f7e0d1c0d990870e36028c8268bc501923d141e042cd9ebe326438a9241273a4e7c3df86a7018e4a720b0c161053315cc2b2871682c3032c9068f5f01e205849d5939f079a32640fd8481053105860658f5f01e2002c03e81610eae4d9c2378299945617da0b0c0cb00fa55dc7af87bf0d4e1a849da80ec8197002c06583c7079206d4792829902da05841848b9b059a2d0432b827510510b3618482750612032c1e4800b078e3c9414c80f102da031c0b081b5173601741df8d4b0e2e15cc03e82cd06e603b2184c00b01960f1c14c8cbb0d2a3c940b680a701e201740b0954b018e0f241df842b275610b4a528309065a0ef477584810baa3cd438b43bdae1a15ac84d432d8b563242184d3ab014e10ac3af83090ede330413b909b2e1a201c2e391ba8533002c84885d30196062428540cb8c76032c4bb8133853e01ac14c40cb8196002c07883bd02663c9435383c5081211345cd871b095212bc65c85f7276e18541968681026e46c2204c64f001604cc79283c50d4e10ac00784090e36450c38c4409801e0ef4065863b08560f0629c80a701922a8c0068661281a26e2099c64f077a002c0788d5d019603b600780f101925c34099867d21e203b21dec00b07820ef423484670fc10f06216800b1e4a1a9c2a483c50e360c242c8881929510ef60fd83d303730a5c9af40cb80160d1c79281b907fe52944bb80cb078106e631d82bf001610ac0dc87bd01e214cc4bb83d7081213ac3af87ff134631e414c8cf9001d06e600583471e4a424493b8e850782034c0dc859f1736168414b83bd23ed168690787170ae649022cfc711241e15949204429832a10a22cdc9030029162e0648aa08b0f003c00f8aec8aef0cdc0aa88892d1915ae19a80aa8aab010c56043ed87da0d7222dc6a9254904be504833b025d0ab62af8a64817302e481642a9885e289422d8cad12ae0aa4837400597ea0cf415680051335145631b86c12b35144e477896c8a1b1ebc3598c3e890b1a8c2f0447396521b6430344198676209a1b0c6df0dc61a7427f432f8d865872172c7b10db209be0828a48846b0f9c138422d87fe0d1c1b9836f071208d20e7c6a90d4e1c442ca85931ec6483a0d6c1ad091505e63e6898119963fc407187b31ad1045614b8ebe814f045419780a6823f070c084812a814f2c140bc8aa5014e500458440a7822a2b2c21a80a7160e047c3e7897f168a2fec4c08c7913ba3ad43ff8ca317ea1fbc1f881cf0bf23b2443c826f045a0b944ed41cf822a2b2c0538b07023e1f3c4c08c7912fe2fec4c58839086a3ad43f783f117ea328c4ee81cf06c2241c4ab8939115a19b4042851482f304545658b0502f22ae420c92271611106608a8acb014e38c458343ef92a2273c5284383929e1b8208fcae9022a2b2c1c18b050c9e2c24976811f130225fc65b8c7917f6145c3ff8aa516061d7c326935f0fde323439c83d715720d1c14b846f21321c5c353868887070454197c0a7160e4bb460a40cd8de20332137c0a7160e2bd44ee929b1d6a0be20bbc29d0d423b42097c5cb126104560bb875316122c1419787270e4a05dc58280a7160e04543af812f154a114c4ee8c150f9a32c463e81ab130e25fc1fb8e75171a2fec4ab8907115a110c50c89510f061724123901e82ef05dc6a4826f16110c2617d81bd0b3a004a137c26f02ef0c24584817715b6160c2dc881b025e2a9408f8981183631e4665904315720fbc1c1935f064a10043f587ad0dd2175413943ef814e2c1c0bb8adb022a1d7c659962087072ba40538b07151e16e453b805113de35b42f887b30972373c29b82150dd22c02184c0a7160e05dc56d8583151e16e440d8ebf064a1eb43748b010fa21a5c08a875f192505de0bb80a7160e2c0408a875f0f9a32c44c3897f171a2fec3ff81ab0d2e396c94c83ad10b105de0bb8b02856b0c9c872426d9f36403c08288ea83ef0cd473d41778d5a206c3bd8115014e2c1c0978aa508a6277420c86a124fa2c240e987cd130231e48218ab908921fbc1eb83f707ea0c242458f230aaa1e4419283ef0d9904560978aa5056a07dc5828177161209b41c1811516061ccc350811f1302410c55c8f2319321c4c4f9818b079e07ec59386d088e316e437487a287072c0c0978aa502ee2c2415a81f7160a2c0408f898120862ae44c38c8b04da206c1c18c99053a143c17f8327151e0854696438382ee2c24137cd79023d09b61eb81771612029c63e8b0682ef0ad40fb8b052bb2206c0bb826d199a1e6c780426d90364cbc3d0879c83ef2c0c0fb8fb7161107de58182b5025e277408f898103ee31e455c8f5f1bfe1c7438f8b010d421c4c38a829d0fde0f5c0c583cf03f61f7c2a48b2700261b440e98dd304de09b4242418b853a0a5c0c580130a824d3448242b5825e2a940538b070ea62c241c18471160a16c421682b488e3029c5838459885630521c1c47107062c1422c811e88e3029c583842b103630545824459885604bc552897f17f62d143ff88010ed2197419a91ed1b0a30ec99b8eae8707029c58387531612) (ReplayFast.packedGroup 6 0x10c03f92fd2656002c4689713024a408c8218101155101fe03080b101f601fa092c0cf003654f43f4804315922a8c53a816120863e7c0928e3881f7033c3f4800b10f61b1409c909a816318ec00d8043019e1fa4005806101621b147f9887b014e10bc4dc89a512521fa49399100816301fc03080cf0036010c005971326564bf431d80a7137226944d1891b20862e04535406181f602c4030813f024e006c021863b04bd04fe2fc863b06ed049e00d804322c2033a07dc01b008602c42178061067a03ec54a8afb00b6526431840fb80c203ec546805b152503ee00d8043019e4584058c01b00864cac50740a58c76029a030c0b100c2006c02180cf0fd2002c05287e31fe610bc07d87ff2bfa20043af865d023209dc2e885251982545c281870d0d524d7c3268225052a48f438a40fb819e1fa40308ff30036010c07d89a512365a1207dc3df085e0de40f4830d08ba39ac7d640a58036010c067932b01f602941ef8a0e81f7006c02180b1067a4cac1c98061019e002c09385d101f6408a093c01b0086033c5b088c101f731e4b3940a5803602c4995839300c2010c067812701f60292093c01b00860cf403080cf0fd223747f992c106f103ee09380fb14d24c9c548412794de2b34839871f11a503ee0f492c114f2198c47040b180c2033c00d80432a7a55340a08a83153a2a9c21781e880ff033c3f480c92e190186067868b019225ba02dc03d0ba2006c021800b027202d4350805b0ca24d7c03d85bb1a9e2e64893833d0c8a1f6c6cb405b80363c2201ec00b0ad2109c9b785d10036010c067833d087a408c63c864d2aca26340e684ef0036010c19e8c8d298e2a1c34b8247193a2df200dc03d0016033c064881919ba018431d80a70036016c5f0800b019e00f406483350036016c03f942f1112216c4d28b8d016234cc52b40b18fd209dcad8407f814e002c067803d0192018462d807f10320d4c00d805b0dce39c41bb8b5f016101fe01e80cf0f56032201ec05b007a1ee4554403d81f6018403f803d001e114c00d805b0016032440a8569027e2b7c57c8aa91526342c773407f824e1ab4229801b00b6002ca4c8187019e193c06497172136203403f418780b6526409386970d5a006c0c3945d10aa0afc0538af91552171c0ca418780b65264589805b024e2f645494127819e10d40c389a318f2049c6b381ae824f10d40c389a5024e016c13981b3293206b20d9c12700b6109c139412780b62c2c21a81871346016c63c8b39024e269455481ad9baa246c21a805b00161b1427b412780b6049ca4c418780b657f4093c4271615006e093805b030e2a4c0d681b3003600f40078273048e56646ff88c113460e147e89594835b06cc0c38817035906ce02d8187007a161a0d6c1871d4a006c7fe85fc832b0cd46f08a92830f061c3f480ce830f006c02d800f2bba016c589412780c2006c6c0800f001615a409c85112706032403f401b8036018208dd61d2ad1006e005811b003a1a8c26d81270a5a5c4c7dd86ed0dce006a093c11b0ba2136c2fb8cb90d46002c93b92928237174400592d1023607ec02d812700ee065478741278ba2049ca948fdd00fa550c2e881272a5217dcb0e81fb0016061cada81ac835f016c55441ad80161f8c62d839c830f016c0058d811c6a003c0648aa8824f17440058cc10c2a166428486811ce1046e2e8811b018e552c8588a1a823717443f340fb80b62b3a030c0610147007c067406195da016e09380cf003e028c061800b01f62a2c02d8e85023616f44c98061158e10d465189a51236375417784f115dd0186067801f00161eac962855703bd016e07d80a3019e007c09380c31542016c21380610f5608140c3823a81f7049c07d86a1019e007c051806f27ae162a093c0cf003e2d9c051800b024e01bcb54805b102a3ac45504133885a43ba093c0cf003e028c5458aeb13aa030c5b380a7001653d4b548815024e016c563813f154210d493f8c1d1a162f7c3af8ae7051a1cdc2db87a9035e0ba414c4127819e007c5b380a32d5220545758b49151653d44ea84530f724c1455086532b962b5c19a825d14e60fdc1fa8047024e339c62e889502122ecc4d8928281db0cd4651922b23d2371c4d289a30efa07b445b892d0c42187c05e81a10946209c43e820107da0562065c10f13a5028e06580a301e2174c0998f228147028c065800b21220a840d681fb1aba1d5c063870f079a193c9af84012aee03b20d6c2a10196002c79283cb241a0a840058f2507961a9c0d6871909520d1c16785f6835b0a840058f2507860f2c0d980a30ebe032c38e920d0ae62d0403e82c9059a18ec40c81ad02e10b36007863b1c0a2cdc9bf42a18146032c150870900d60f42150c00b0196028c1668f250ca20bd42fb84d7054201f217ac00b0196028c16686511e4a0d1c167c0d52526002c79283470366028c3af864f1f3241340b080a70cc2320c167800b209a193c0678347066649d422a85692e265c32167c00b209a033c1a380c9153906ce9d081b2859b07ec6f58756836706cc9af42a18f7e07ec254949e8367002c06585d1036606e416691630f7e07eca4f872d095e18543078a2305421a043f042cd8016032c2e881b303721004206840721220f0c792805d01d906e614b83cd07a21efc0fd949f16a212bc2c441b38016)) (q (ReplayFast.packedGroup 6 0x7f22c6c71308de0fb403e451d97f60824764896c85670acc3f6431b83262e1a169c40126bd03364108bae818f147458980a5018e006c066944d15fd033600d935f1c4e0332063c51d0de20c6c3df83010c6e0b4c35180c719c6175c28290152a52184c32e858d29321ff44d18c79162e151ca6983d70b3f10b41e7458da02a338c16983010de20c6c35195290c26197428e86370b19166641389148b231fcc218458b8cc256e22c4c07b00ee13aa2c3c5091a2212142fb8231252515ee213844d00f90ad640d82b48ad7109c2268e910633206c6fa87ad085a1e7215ec2bd063242622b4c011020115962dc8e4e8ab71bac40d832703a633cc6804557a77e16dca0544ab8dd612aa2a9c36f06e608bc0d7454f8d4a3ab228ac6a309b61b2a255c22f18aa145436944a38956128a197d1db065e184a2a6c4850125152e82483488a8b1a8c3e144a3894601f2236c46d081a004a299c7f9094630d2296cf2d14a914ae6dd8118877b13ec2618a0a86d70ef4540434d95fe0d3409f424989fe23dc47d85b5049220ba0d1c1a30ca21d543e241a383464d7c3a4836a8513170414445258d961b4437889f2832317048ca87ee828f0e542478191028d142e3e58981183615ec8f3855b10b1141e3c0855d0f0513de564938f158d09663308258862b407c18a405f80c6017a001c339000502d63d980b4813f1ec404f404189f20102030c45b00c113c603b8b6289d7186c32d40198c3600620b8c61b02e105b630d854e814f05b405344c18c86029a257c647014d12ae32580a6895318cc053416582ca029a0b5c16b014d128e32480a688db19ec05344698ce6029a233c671014d115633780a6889b190405344318c7e029a213c63d014d107e2a580a6881b19e405344098a9a029a1f6c545014d0f462ef80a68797176405343c98ba6029a1e3c02518a509662e3846c80bf017c12c400980123f021e2c41f027d000e0018b5687872eccb2a42438886090a1e0c6a70e810efe90b84c0877304441dc43bd977e04fa1d9ce7302310e96525813e8087476c02140bf817e06521d1c6eb1be10e7e01283b2850f157c143439d9ee6439a085c00102150e5e409933287270e24946438d80522dea1bcc02716b50dde03d89fa869f0e2c1a743678d4e141a1b2c6a10c510cb60138c60863717449a94317902639b2186c38924010c2603d83168603174485841e78572079a17bc73f1e0d0bd668c819485df2f0c0ca42e98c72029a167cb1b1c0204fa166d61d0c29010eb0e80428017002c17b42238016088a164c00b2a49067e005819e80af002c02b404b8016012a15fc00b20210a860058db48533002c79742958016381a146c00b1f1d09de0058ff484bf002ca10425d8016570a120c00b103908ee005946c840b002ca4941ed801623920f4c00b29c9077e0059530839b002c6f941b380163e4a0d7c00b074906b60058a96832b002c4f6418b80162b4a0c3c00b073d058600583a28283002c58c413f80162c7209cc00b15c5049e0058afc824b002c578411980162ab2080c00b14fd03ee00587c681d3002c38140cf80161bea064c00b161d030e0058700817f00a44ea8c3d13b102d630f8625034a4c4a058c53b0c4902be37b804f24a5028eb0e8618812b1a8c25586d080ff07ec21840618e2a062c389404381d2034a01ec00b2125007e2f485eb01be2dea00dc00b1629003e005954118262b4a006c33d22f1002e01e87b9176a0034051801f0086033c3f4803d1032006c005877b001e3214a6740438146006c02180cf15420f9401e845300162bbc278894715d60974545401f807a206400f85110036010c0058cd11ef23f1c1cb901925fa19342a984db0a5655fa006c095014e00f400d804300c22a8c00687ab0cc23ca45354061819e029c00f8511007a006c021800b2086249c03085c70cc23de45ce40618036010c0679043118200f400587e1087a0e5c908401f80c2007c0518ad6803f00f441b8061007a002c00f93050079007e00791af0481003e007801f2d510186030807e812b206401e407f80fe2b642e8803d0036010c00580cf243e4bf454f843d0d0501fe01e801b0086002c03080cf209a36e453892fd153e10f482180ae80c300f40058d3300c2006c1c692fd072e55fc021406186ce00f202dc3651b4500f6067801f007a016c0308aa1019e007c3f4800b0ad21b14b5440618192033a02dc0cf003e00f4563805b017e2a8202dc03d019e007c545801b00862b1c1ef842f00b62bbc186845d2752237a02dc03d019e007c5458ac700b61fa4348806114e6006c02183df085e275400584f101862bac053966324fe091c595891b0ed63d1c47089a50e5232941804061801622e405a405b819e007c01e8a8b007a033c00f801b00862b1c1ef800b2a4e342c40a88ed15dd00f600d8043019e002c0308427102a15a43ee87e1197a016c1c9932b007a01fc460891b199e31e447089a51e762fd432e8119014e354c330866721a61a5c5468ac913b22b6453a8d9d07be0c0203fc01b00860cf45be8f9b1fee54d202dc00b00c2205465e87dd019e03242b4801b008654f454e842f00fe494431a899715521974494805b02321e2203fc01b0086033c03080c9153a10bc0058815197a2a7c213856904e618ec02d80a7154613e404a406180c202c407d80cf0036) (ReplayFast.packedGroup 6 0x32e51c8930805f032c01781eb024e193c09285bf0192062c2aa8e63134a067c84f41eb8c86032e01783791cd600bc32781eb158e2b445648ab10b7e1f2c4bf8bfb18b2298c3b287cb12fe2d1456489cd067a3e6c06584f683d700bc01693ad0f9625fc5fd864f20ce1f2c4c0897f05ea14446f688050cc219a414a8765111e19a43b489510ff61f2c4c58839130e39d44c08c1b199e47945d7820303d50a562df8abf06861db434b896d1262242c1a28a090b6a130c42b8f7f16a907ae4a88911175e120c265850b0c621adc34d830a805f18ac0ca818b0192049c322802f023207ac4d2891b1baa1a5c31e41eb8232193c09280c90282062c0ca81ea83eb141c2bc41eb8d2e47cc90485bf0516082c4a8885303d6254c4b495490832217448c88b31fe2195a0f5c96d1216214c34b85bf199e37f4498812f0832130c7da8856805f1914327862b024a03240a0818b074e0a5401684311a1e2e3c4d289a3134e26ac6eb89291baa24b473a883919be017c66f81270cc216fc5ea81eb0d2e33ac1a981950fd200bc32d819708723fec0808127032a07d40d6838f009e1a3c046402f886e0c1401783a10a0e28d232dca0901821882322c62b0c871d840a0462b8c562b243e5897f17f6550490484308c5718ac712463dac76552453045fb8bf618f2315c76115f610c49bb936c86172ffc521830b043118a6261806c87b71a641cf42959626006c6ec8ace84071f2c4c08ccf199637e44bf8bfb183637b43b28da901c6036c1df417988160d1c75f84311a56080c31580eb0c8500b6327817907b6062c0a082950e761a843b086450aaa10bc73189a5134622dc466802d02320cdc1ec83b1050a1c642b18628805b0f6c0a08761031619142aa8e63134a247414a864f02f2459c0748125086208bc2e0802d0c8f12e42f4464587b605e414a8645024e25c4350873b1d7e1fd4340829709e2125c93d87c1288504561a3840b022a125a322c14102721694218429587b609741ed80c90c9e049414a81410272191408c84310d2e1d842e087ff21722692322c3db01921a5c0a087610c8a193c092829502f2191c3ff89a5086217040cf88888c8f0d1c205865b0862191c75f8297241e125c3db86a72a96500a32dc7610e3a315c9034649999e306c85289308c8b193c1ed81250272049c064829502821d84b4d4629ad8200b21edc3db0cb64cac0bc83db158a18a4218864f158e1f2c4bf8bfb0c921ff4332865b035617044c38b8d1302332c4e6844310a613cc32284b91cbd1916350873b0c9e2b1c01686cb040e03a41178d91153918a6566865b0c9e2b1c56884c90f9625fc5fd8987171a110c22295410ffa396c322862910b1198e19e91ed1875196e3e5897f17f655043ff43db886a0f6a32bcbaf16b1194e234801287b70f6c60945798af21e0a2bec5c11ee1120e2d38a5d0f090f6e3b083da87bb19ac0888dc887b705e4327857d157e0f6c39d91670d421f2c4c0897f19962fec731875f0e26158c01682071afa2aac11780e887b715f431a8abf0c9e1fa45708aef0f9625fc5fd8bf51cc62d146548b0d1f360f6c24181a90bf20f722bed37702f2193c3e7897f17f615f43ff86498ebe1856350940f1d7d15f657787cf12fe2fec1ed87ff0bf22c3457087cf12fe2d145fd898712061fa424186010afa0f72300cca50861120e5868ae109061ecc73043dd89921f3c4c5883912fe2fec4c08ccf01162584903811d0e5e159c61d43db95c22bbc58684c9187a2bea0bcc64f02f22b7c5898abd15da50a400d87cb12fe2fec5fa8acf05161ffc4c58839168a261c4818981183632a44f28f9b067a47b44b683db0c92001426283dd0c290f6e8f2860121fa0f6a324c28b187619162e08e5e82f3006c3278b1313ca2b3c56f8aed0f9626044bf898b18362fec41c8649161610c42e08567194a0a2c3228aa902f21d3c424885314ba5c2444383eb08ca071ca9990470c9712ec20c46498c9e2bb456f84310b823982323cebf0caa080a322cebf0b2208c44f14643a09255bc8af464191821d7c466907c81af035c082812a8c7f2be473f8ade88330ce420c43b7866e28c452688a5076e211a31ecdfd025d178635385430e2505ae2f0816b24f918ce60a86328c77431c4db87188c731d7c1bccc2d24b907960f283788c6b10bc55f461588ba117c0e186148c6726e457d4631972a1af2316d32b2bfd080e1498203073a0062315c01d22be05c404c8851073918a634b876317f9186e0d588028c2b071452e46118172039a307c01d03f63d3c14f840322d1182635086a92509064e03e819306dd09ee213857b277e0c9439c8fb3091d09e613c827b0dee014a303d3e9274e024a302c7bf0d521a9c6b745ff87da1c622fec22f0c0a1a122f3c061167d17860b285df1e9e029a2efc4090d4e1c4a16ac4430eda09343ae41fd879607f2063c2d5018d17761f6958c8bb724744448da50bdd17663df86a7014e0f4a2ebc04f25e23112254c297293e10b425495908bab107c21644f39e5a055434e882682ab3cb436f86dd049a253a0a9c15502a6055c4ab88470eca3cb4413869d09e61b722e9d25f0ffa28643ff45bd8642100414b96908b77076c187842d0af61004b35430f883e13c42bd4085915a24ec1878085011219b22d1d62f0dc516869cf807e83fb3d3c2c687b70d4e))) (q (q (ReplayFast.packedGroup 6 0x5a209ec123130e2e342fc8a83076655cc09e84ef0ebe2a6c30b845b0bbe58720fec00d153e59fc55787cb130e2e346b8897f168a2fec4c08c1b154e13245aa8d1b057227145358e610f66403c5f780df1d19008e0068aa706b22abc4e287cd05aa26044bf8cb718f225745fd8b4500462aa40fe85c10fde1fac15d83991d6a02044834399801a27145578a9d1a7604820fec5f908aa58842268f4509021ffc61d875f23da07f497e4023801a59fc55787cd130e2e344bf8bfb075a26246618aa71302257463c8511138a29ac554839904ae072c54e8ca3133e3ad4011960b17dd072e40d8583064e23cc38e84810ebe49f40e58a4487331f344c38b8d1302333c2dc967f154e01441d9957309de1d7c29884b9240e1c745938d4482e705cc3e541e59806481c15c81e486b3003455789c515460a543e590371302261c4bf8c1b18f22e345fd8c592c56298c5f7872b06b2369a1cbc00d027e19640c54379986e0da68218abc86cb1f3c4bf8c5917f6298c17c431d8a2e2b32124c2490a2e2b22124cc59168a2fec2df88790412298c4ab81f712d906ce3e7811502e70d544c040ad88060c7200ccb17001b09240068813015a3fe400d8019280202b60068813015a06cc056800d1abe0062056c00d1f6e05cc0068fb7015909367d9848a815b006c1b280ad152609345854317885a004c0e98488849b489c97e8aed15522af410a85c10f9a260460d8ccb1aa23dec2be83e107b60d7a0eac6cb280e1b4a056c1d5015a093400688110dd612cc3a283691ea502b60068811082a02b428d424d801a075418b8d5f04990c5e00681db072a0e5a126c1d5001a0c5c126801b285e10c43e8898115da306c2e0893103fe16442f484c907310da60068327102235247d5921b05f616dc61a879c86cb003440885330e9a128a18ec42d091507560068fb702e7006400d414da85e05ca079c38b03aa03cc0a640d181a20ba2185c6a10952107c278430590a628c442c42ef800a2cf2166c7612b6d0b2e20482e88157214c5b58826803300344d0800d1f6e2c2c327801915da170421840198c9e1f2c4c080ab15da4a2c4c38b8d183652645548f2d003102ae32787cb12fe2fec05594ab2bf90a5655085bf154509367db800c82f317041d740ab8caa00347db881302f202aa124c9a10019016660d818316d6016211bc5b503af219c4b6811303ad087e35384ef059907c612581f0840b3f0c1b4893084030e7c286835e8163170460d85e9098617ac637857d125a24c419e818510fa243410080b083d721ac08941858f66275c01a41838b82306c49685eb0402447a0a8ca39135d009e0148025004e3a244e2411585de271207ecc9b13b103b61b380128157102c3fc405f866e0f6488c8d7c805f1704b4140199d7e16442f482a709860e7a006c019005e0974055800d00be10c2006d40102320cd439a864f024a062c40780c90d2e489c2aa83d925b206b421885c101fa22243da862f001a40ac2bb88e9119e269445e824d040a0ec40768e9902ae044c82b8bbd10d503b6330858b100e04e43af85b90dee1e8a055c01b005f0064017843101da017ea008735101e489c3508bdb00be3aec0558ebe81db006421894010c9e03b45638acd153a1a5c2c740ed803210c4a00864f244e4cac97e8bed17f62d1492e8bf5194a4954a8e837f10a6092c36d86d7046e0f0a02fc80f2096060a017cacf003204543a2843100be193c01780ed0f9d04763af847115bd03b64c080ed2d0e332c34a86eb0d9a2af47df8aa8822b10c402f864f285e1f3c4c08aed0b823ae2076c98115da170458f40ab8596183438c926502d9017e9138018805f500400c402d8cc23ef200cc0190282062c017802d00be046418e81ad0de2061400d405f803205043b0825d031600bc016805f0e761a843ff8115134a15541b2891b2ace1bc40d6405f8036006600c932b01da017c60a954c80bf00b401780ab00bd03b6016802f0032017c99583650de21f344bf8b45182a5bba02fc62d0033017c017802d2b5a1cec35081150c2a087c5cd80ab08621cec00c8f231d7e19548ed93b50f7606e200cc6a1273a103c26f84e700325092055c6f10309017e017802d0c9e18ac0c58125024e097402f8555033e10c44dc8661015626944d591f5116e246c41c81011b42043c076811907b2260c4df881f1d3103b62aa8239019b559c0d6405f8c9e04942df818b005e0e9c00d873b0d4210c408a866101da0462017c11d04ba032432781250282062c0ca802d005e17e428884310b821d843ff89a51346269c6eb8dd5125a39d434b958505aa33b466f8f2d111200ac02f83350afe07ac333861f223e3db424d8151019a1ada0f5c69712a2092444684c31d4504760f58acd0c9e2b1c3e6897f17f6261c5c68981023a0a5421885c10ffe1a5c4d78cde852b55040f5cdd9023b2c3456887cd023a25fc31a8bfb17ea193c57787cd130225fc5fd8b450d2e032e55f89e90ada0cf48f680ca823b10c43e6811d12fe19945fd93771001047608e87cd12fe2fec9bb87fe823b4ddc586864f15de00bc3f487cd130e25fc5c68bfb0c0207ac08e8a948407118c943845e83d7084c123810319d25804277865d0c2d04763e6898b107225fc5a2898126ee0e9c4f482570eda1a5c08e896d01162354458831108ba0e841fe9213066a) (ReplayFast.packedGroup 6 0x26044c3897f199e25745c68bfb20e24a641328a9b04ce2a8c1548a9d014a0b6e3e6897f17f6020470d8906855300244c38b8d2cfe206c0f080c3076655cc277875f1d964e7c098870b183d099e3e68987171a25fc5fd929912fe2fec4c089c5014a171c49883b31d920d0419f8a0884cb1f344bf9013150508166a6807c8253206c09442018f660d145318a09105e25b4788890f0b6a14f4252414d802e2aa4139814c83c34d7c3268739064a039c7d98d0124f904a68e380e78b723ee200bc00d0d2e2a6400487cd074a26044c3897f1316333c6658c8b171a2fec41c80171fc6325200bc00d153241a45fc855f0d2e0eb494c8aaf0bca1dec00b8ad501ce329405240e7905e258c39783eb060e4a2480080e70252099200bc00d155e2a648348bf90abe1dec0f089f108a6005a0f0c00d13e207841f08a6483cb0cdc62441e187c63f9a02fc00d15aa2b0ca2f805e83af174c3c1415d8e4a380a0adcb4517f610f4678880080cf28c44984017866a005a031c00d15aa27c4561945f066e0f646168e63213a2fd40ad815d1706117c16d8c2f11560c440318067137e417c154413d8a2e2b42073c06304220c1c4e5836308ca0cec0e3885f01cd04c640d9629203502b60ec80ac81c70c7c009402385162e0c09840098046032409280090282038c46089691346003409f871f0232065419a91ed24be0134098813d132e375c48e81d712ae0efc2e28f7083af0fd410b9156827b45147238956826325b43b2825b1f99038e0068023019204fc004814118f23fba044c5c10409021692f97068093063c4c0402383ae01240118aa7001a2b347188b1080930034229800901c6021401189e116222b7458687cb1cd638046978981130e25fc4c48c1b18f239d44818b8d17f6330c86c8e470ffe211c4168957035621044438e8b0112283450c970709e6148495480d7009102263ff8c8705c61e0c36f849f0dc5008e071800900450216006800901c6114c28887cd004626044c3897f13c22c445868c791cea2e345fd892521b2391c7358c1512ae1ff40d58089141a2864b83851d0dc61e0c8948247010902260448c8703e9008e011800d0f9a2604667889d12fe2fec4c38b8d1fc650243ff8d210ffa1a5c0d5858502a1038e00680092e19009e107805680471f3c4c08c1b199631e48a28023199e009c09e40238f621ebc34d86991ee20802004c0230192049408c800902720a6419a800d0d2e04fc0ca94a101c6078410781e5042e04c20f2c3f7236507867ea8bac81c700340ca813f294216fc2e185c513ea0384071872b0e52255c1cf88671aa2092c4608f0306fe069c08940098046049408c80c903c2079400441318b8a27f41c689070be2308cb114009801a046409f8267001a04fc34b88b5023201340ca80090316090409885c50b86211c413820f10760d6a098c6972d3101361fb80e321650026006881b0bf216e42888697027e065418e85c10b8a170c22a96210d2604040e088b501c2255c423883f11ee209c6a8886f12a604c4004804c863b003434b813f032a24c442e88c112a6268c4a283ad2532588c4ab91ed12d9099e39581fd87ea085c8d641e5866a04620f0c00d024e16fc34b813f032a40dc0f0892712a6268c531929912a20cd413b885d132e25148a289252c46241a0f0cccf183631e46a88931228a249419d838d04ce17b2011c02303af2a845f88aeb001a2bcc4ea87cb1302261c4bf8c79171a2fec5a29145075a34bc10a4107817e05ca011c00d0ef6008c0eb89e1162207843e5898112fe32dc8218bfb168a2aec08385f903ca29e40b984550a2e2ea473e8acd1876206c0ed940b085616dc585844d0af64e7c2408297064a5a5c16841e5801a2c4456e87cb1302332c697877b021607946b6416b82ca12040b541e5801a038458889e11dae0fd45e48e028217131467f4107801a2c4456e87cb196e2bdc18e800d13c22c442df90370f9626044c38b8d09f251240838a7912fe31642c590431576206c0858169084e4e7a085c9e10f96010454841078f96260460d85bf21ea25fc62c8e4509f2261c5c68ccb18f234bca998107097620840858907132a53fa0f0c02303ae078457b800d162227843bd87cb196e0794091817308aa588418e41e5801a2c443e58981183634bc4f0877b14f203843f9857b1c0617c4153827083c300342888b1113c216fc3e58d2f1302306c63c8ccb1c6e1a7434f8879132a01a41cf88f5099e17b20ebc02303ae078400689f115ca4bec34b87cb1a3626044c3820f042e333c60d86491206313c0328a4e83af008c0f281fd03c2075a1ccc75f289d0d6634b83ad042b39f45f741d7801a1a5c4f885f902461f344c0898712fe35445c68bfb168a0eb419a89310b8a280473e81d683fb008c0f081fc827b1f444c08d51027907f6006869729ba14a401141e5804614440f0800d13e22a0407086970f9e0cd44c0898916523f6460d8ccb1aa200ac6618ed713fa085441e804d19b228742f841e18f9a2604667889d0f9626046a88697027b1f2c4c08c79228a333c6979623120e27f4594833b071a07846014023801a1dec55789c5154e59fc1ac85f900462a7c26487cb15522d544c0898712fe1c743948ccf18f22e345fd8b45253207f4091835508aa04f412b8399153a3d1475a8c3b03ca47b21ccc81b1b96)) (q (ReplayFast.packedGroup 6 0x83e00180a5041e02f43e5897f17f62d1410b873310361bac926875f07b21ffa107c0030e660bf440d86ad0ef60c6437587cd1302306c63c8ccb041e410c4928beb15662a142bd87ef0fd60a9c19283d717923ecc24590f508561ecc62843198e661a848678d4285fb206c178c56505370c942bd40759302410c03a8ab0842f3e440f3417d8e66038a024c5c10f9e01246b44067879605ac0be8403273e16341f6877100cd05f61e5821702fa0c7c236425f8946097a126c5c11ada0d5210bc3cb02d605f44bb840d08da0bc4216877105f9083e1b19043156907f63e7897f18b22fec531898118f224946658ba91c6e265417c41f1983635dc1aa417d82d60ba4204841f03f6167a08dc4af00f9034e24180d281771bac39980bb0a2a07ea05dc6eb0e6601742a780f081731bac3aa83a30a9e046a011c5d1093232e4b78400986d22602001c0170232032409f80030316090400481410e3e2cec0fe8997133226444ce8dd7116e246c73a8bfb1072008c12e852b01724f840be83be81071a9c0b64009802e04fc0648119000609043bd8009031604fc0ca825d072e0cd416a808313be03d4592824b0176085c05285cd14622084457831122ee237c63c87ed124a1ca448341e9813a1dbc287402790364d7c19284010499000e00b801b0006002400b8119014a032409f8697066a0b543f592f9132e26442e785cd1bae246c6ea8bfb0d7247b41d680268007002400b813f01921c7c0a080a50e521cac38e8119032a179434b81e9066a0b540f88997132222dc48d8dd511122fec1d685cf0b9a47b44a88057120e083c743800283e3206c0f083a7019204fc0ca89250fde0f5c0f8810105364d7c0618325063107c648382d5066a1a5c27381f11182254c26741e9823204fc0ca855503d20cdc83f89971322083c4448bf30b9a0eda273c7b510b624c44648b8d099f268c80783ad12a10036006858886d700341b544cb801a13aa1a6c00d06990b3e00682ce898f00342a84429801a10a2005c00d0015130e0069054896700347f144a9801a14021e2c00d078912960068d3089470034b0142bf801a0afa150c00d0541127e00691008907003494e4463801a4bea218c00d29b91086006909a882b0034817440f801a285a205c00d215d0ff600696a887c70034b1b43e1801a59da12fc00d04bd00f6006803c8477003411d43db801a51720f6c00d03d90f6600691c0879f0034a2f40ff801a03fa1d9c00d13e104fe006813e875f003456a43a5801a2aba1d0c00d15010d8e0068af286b7003458d4359801a2b92198c00d15fd0996006842083ff003458841e7801a2a6205ec00d158502163958522802f005c55380bd001200345868e6b182a2c443e6897f17f61ff40d5898118f24364052815d124a1d3c04240bd986e003400b80bd159a2a9c03a8b10817b005c585800d04ca206c00b8b11154e278400487cd1302261c4bf8cb718f2332c8218b8d17f62d144928abb2252078456e83310cce07fc5d48fc312da214c447833b0b9e24c44ca9707047e1fac05b80bd06be1b649ba81e6867723ac27987fb06fd0cc68e387cd12fe2fec65888010ebe10ac7b581cb9036072a132c0a5001107c619a8697108e212c51888a9041e07c2095c16b079e5564216846d083e0ba2033c46d05d1005e0068067002e0994b86401780ce002400b87cd1302333c44e812b0149099e3e6897f17f6261c5c692991302257434b8ccf18f20ce44c58839042a0b5c21c94b50662080a10ace1b080904ae3e6897f17f6261c5c68697075a4a644c0895d199e31e419c8b4505b6085454e401784ce005c03380090f9a2604667889d014a1a5c3e68981199e31e419c897f17f6261c5c683ad168a04ac10ac9250429072ea27850f0b6e0a749cf8c9882570ab43e6897f17f61a5c4c38b8d075a26246618c590396260454f8a9b24e60a6c5518f5514d604ac18e8bee86731cac3f682b70d7104ae8e38c7d07ae06040bf81310256040c30986170f6e49eca4f935e863b199c2228800855b1f344bf8bfb130e2e344c082ad05c70fa463e42ad98f2434c34b83ad17de0aa621e8ea88537206c169816884cf019c05ac2731c05019e0068aaf002e00240338ad524d2003456a87cd12fe2fec4c38b8d1302332c6678aaf0ef602d4052800d15aa1a5c1d69299155e27c4652885314623e1205ac00d0d2e27c419c820f21da3c841ad8bab0d7606041564067801a1a5c3e6897f17f6261c5c6929900320eb44c089f104ce17e405a8b1b1fc6305465881ab10a6019c42c40b5801a0b8c57280a50ef61a5c3e6897f17f6261c5c683ad25322d144c08ccb199e02d45d586bb13d6157c73e800d13e220bc429896308320aa205ac00d0ef624b4667869713e2083c73e884910a60a6c43f8a3100ca131c4988f7b016a156435b429b801a085c1078ccf0d2e27c4417885312c628c4397893105361062171d1c70b05099e00686970f9a25fc5fd8987171a4a644c089f115fe099c58d8fe319da305465881ab0bf5099e3e6897f17f6316413380a485534e2c3974267801a2bfc33092090b8e1d7c47994e680cf0cd47968066829b030c0714017802e0534132c7cd1302333c44e897f168a2fec4c38b8d18f24514697835881c7206c93e87a30f4a16c4071414d801a053400b80092e1a2714b3f8a830f9a) (q (ReplayFast.packedGroup 6 0x72a019c7cf1302306c0198aec81df206c0ed80dd1b96553a012c77b00de17043e78d69130200940c740679036000c16980ef0ca24d7c3aa83250f9a25fc5fd814706f21a34a27875f0ffe10ac03341479036076c256954f0916004c80d943e81df206c375816080ff206c00483a700c6000c37481a300fe0ecc1b180390662198400c873302fa160c238819703ce1d7c3e88981130e2e34864954900b100e6155803880ff000c00480630093012422480030ab6074c374881b0f9e260463c87ef0fd60f5c38e848b08e20c948918f2300fe08cc26a86d280db068c40d8ae715da19843998e4308e1012601c86e902fa144440d87cf130225fc63c8bfb0fd61c7408e80ee80731ba440d804900da014401c805f273e11d4a2c406d83461ba42dc881b0a6a2c8c28284cb00260c7c056405f903658840ed954f203501260d1881b056a0c9c47984cb03b24694056400980c61dec004813f0232155419b904307ca230446f89a30092062c731842f164a1db422e89bb010222acab38310809300242aa813f0232410c493805f00c6000c024813904fa074c40d813f2086230419b867700da0da4a058117072e16dc1938147099501b640d80990c9a19449af8fa3064a0a140d640498aaa04fc08c904311820f9419b809b0006068c1558125024e248408080af072d0026024805f032e018c10b800907660e941d783cf066e1f344c0897f199623347e18bfb1afa0794207843f2252078c0ab806c8013085c02480090491085e02480bd153638c4558404980be018c00186ad0ef601244e283a515360994550802d15460aac54f85671c06085c63e42ab83a6206c2dc8bd084cb000c3e6897f168a193455486510d423e441d18a828093017c22981970136018c00186ad00920cdc1328fa907660d8c2e082ab06b224dc3e892230662260434a869f0cee306c00c802f0e660b441d081170c2e003493d85e30a110b463e889891986260466580e12a66373c1ae84c5056e255c4258883112607244a5821a85573ea440d81d30b722f4419883b300321ccc2c1847103ce1d7c3e44265903602647d4864d0ca24d7c1928265050b1d5437583a30d423eaa132d08503cd01263bd80bd009202f440d809b0006068c14a87cd0cee17444c08c790ca24d7c3f78755064a0f5c1878d390b0e185a02fc00300be04fc08c8555066e410c1f288df076e09940c58319085e0494592845d0036081c17f873326be0b4414282aa876f000c08c813f2086230419b83970dd607ea1cbcfa303590da6092813f2326040213ed273024d089e328875526be206c350927d223616c4a88801283f705f400d405f80c6000c1b4805f074905869af83250ca21d540be87ad0f4a37d47d582270d1a493c17d8053091a5a5c13e816080bf02f43e6898112fe332c4668bfb087e44a40fd83af00be32943ec43698006002454d8e030f9a382c38e897f153a2aa45a2881b24fa3d4c1b44227a6be008c11385150f5a37d4b0e867f1a22185a004c063001230e4ab240099f52206c001877b00921934328935f0f9a31f43aa832507ae0c3c00486a11f660e8c1bcc161091d0c3e40d81db23a2122c542842b25fa3142185d03709f6144a184c17d00310bce37489ac858f2a7c49b8aa2857b0cc449b8358852b2adc49b8ab28493382c54e421787ce0fa45e441fb817a1f444bf8b45003205f43758216809327240248ab482d30b1c15e40f590360ad49cf816880cf05842434063814a019c09f8119024a09240c58063024e16fc07a406380ce0924031800303f6006a124c06700c6000c178801a80cf018c052800300ce271455083a505e62a8c14a87cf130225fc4c58c1b18f22fec62c88392c56298c1248a9d24aa0be41f88ef91e8a296a179c06700c6000c17981fb15510bce001824985e22aa2033c24900321f3c03394ed0493000c3998063061e1a845018013032e019c0fd80a50ef609241d983af06c60cc421887cf206e26044c3897f1836240c5fd8b4524aa20bc48b82f306b2130c87e85a90a3212ec53042f380060c3c12f80af0815092617387cf130231e44928c1b01fa32dc4bf857b054e0922057c5b9015d07ee399816b0d4211541e582e9084e11342bd84090b1a0a5c0fd875f092e0f541eb842b251e0e8c12f40678006018c1788397014a019c1798aed0f9e260460d80fd15262b7c0208af885e7000c03182f1061202940338aed186e306c1798be48613206cb1081db08ce11a42bd830900250bc63998427061615ea033c45300c6029400182fd05e2019c1bc839700321f3c4c0897f131231e46658bfb198624944de82f3066a0d741fa8a9315be29ec085894b12ae220c7454397856a1bac9cf844d0eaa15aa1bcc4551036076ca0585b70b6215ec9cf842d22410bc657680678d421ccc0334063814a018c08c81250aaa0c6400d80030e661a8408c82f1103604fc82189a3087a1ffc3af8f530e2a1c4c4f985630da10c6609f90431346237c1f283370316013483a842f1cc62e0c22f8bf50eda1072178c01b041f206c39982f080eb0be4153857a80c71dec107806300ea2a747058a9a80eb1dec107807500c70e94031825704bd01d610780750f99083e1078aa9041e0064107837885fb0bf42268754841f0294001873305fa083c54d87cd12fe2d1418c83699f222a0a18cc6eb0631) (ReplayFast.packedGroup 6 0x2464399817d11ce160c0e9911f029e009a012c81b2c42076c07a8025036e006c013c4490dd21ccca1290b70da6137c26a85a0804b1ba40fd401580160464004806300061dec01c813900460494012810101c21fcc48c891f12462ecc4738c8b120621dc00d86a10e66280c013901b032e074c2ad8449035a0034023812d020606fc0a7815f01fe447cb2e807d0cca14e42b78015248a13bc25b8166804f239c2e081950d421ccc0be80ad24fa1bac2ba860f0e2606b429c8549129659740598199066a2922012c1250b820cd4012893100361a543998a0301ba11240ab402591820cd407a81ad16fa10ac00d81570d421ccc50180dc8047000c004800b028e058400d400b80c600940058023057a0b1c7188ac9126e2b12011c00b004a018c00186ad0a22068c0bc8023074a2a745508aa30cc221e49b68c3d069610dc21c830a8047068c0bc802307660ebc19883630cc24db481b834d196210dc21c84fb0daa214c20c938e80471dec0d1807e8017009403180270046002c4e283a5153a2a7c55087cf0ace31f44bf83f117f602ea005c023004e002c0cb802500c6000c04e83b3075e0d641b185c10ace1f3c4c0897f1316306c6658bfb107200bc89492550102214c44088ab120e0fac05c83a100ce097a05cd5330c96359204ec77b00ff1f344c08c791ace27340c48ac680470094004800300463d143e6897f17f61ffc554875f00671a8437e40238016009c01280630ef6008c12f81870f9a25fc65b8bfb2252145c3e6897f168a2fec4c38c8b00aa065c5628a87058a091c5d483131e063fb4081900514dd008e0058027032e009400480630006008c03f83af06b2128c1d087cf1302261c4bf8ca9171a2fec5a2866524aa027442940278006068c374800b004a018c01383a504be0d8c2e080b91ada0e82013c00303461ba400580250012018c3bd8033153a034c013841a81a72a842e089c50d5a02e453587cf1c3a260460d8c790bd21fbc3f580998abe0fc45e440338006068c374800b004a018c7188032804f068c37486770132074408b91e10c2e00342148027073a149c4f98d430d9e1a9415140b983a2045c027800d004d00ce33b8ac70b8235b453781d1022e185c0068027009e149c71381d4804f2c8cb218144801700940048063004e002c4e283a5153a2a7c3e6898112fe31e45fd925500662a843f7856707e20b6a019c00302c22aa2005c00b004e00940048063000600cc3e683b3075e0d640f38981130e25fc4c58c1b19162fec41c9255194a020444080b906c6159c017890707d60c1c10884651eae071a05cc161003100ce3bd80b90f9a26044c48cc3006626f412682e681731dec091803305ce38c44e6817280674d7c05c80328177495416d40b98d4249f4237400b804e009400480630006002c1d783590f9a26044c3897f1316332c5c68bfb168a20e48949255194a020442988811156019c1d0809d875e329489483b3094636144008335020a3f0c19d4067875e095c3bd81230046128c1b18203066a3fc40e3400b8ef6019c04e87cf1302262466189bd0312002a04ec06700ff174471880030dd627345378ac50f9e0cd44c0898712fe26246978fc3171a2fec5a28cc322522ea473e88531092221c0ce80d709e623ac19d875f1e060dfcaca8799020610ac35087330176018428a87bb01a5019e001877b0246008c0d982e680471bac011864d0ca2136c05c4027804a00241d380630006068c01389c5074a2a7455080498b821f3463e8e03130225fc1f883f3183624b45fd925522523294020c2db12da157c2ac8cad1b59009e001802500c6009c024825f0082000a024c04900ce17046b68a7a80cf01240d18aec80931ba42dc86a10e660bcc93e93c30e261e9c009859304d614d2013c003004a009c12f8003004a009c020c7cd130231e43f5871d295a1a84179927d1821009e37485b90c0614140098027003200ce3e7898118f25142013c7332785005600a8047048a435c37140258012018c0018025074a009c551893700922a7a013c3a5138a114c1d3800300722a7c3e6898118f200cc224814702ae009a019c3a5000600e454f87cd130231e44e28453074e019c0778027954229ac2e087ef0fd6159c70e8a3a804b0024031877b00fe027415e80250f9e26044bf8c59004e00cc93989d103e22b5a019c9d903122b9a013c0030f9e25fc62c818f08921ccc013402580c601fc04e82bd0012066c0198123057a1f3c012877b036604545738ad700822a2a0cdc06300fe027400480030f9e25fc62c8161031f2be4330863e82c31a8493e86fc813b01fc0048063013a11240a3815702c20e848ef836282c3000c2ad86ad0ef61f3c4c08987131231e44818cc3124a26f40b081899836063c3f9416195ae2a2c5398c7d1c060fd45e4855f0aba3fa20abc67703a6045ca0581bf0b6e0624265414783a6206c3268f6b1a01027603f84530012018c00186ad028e0ecc1ac815706c617043e889811312306c6658cc3005e02741d080e12a6612ec0b081e71296011c05090a7033607241688419110905863758308813b037400c809d0159055e1138018828f01fc004806300ce03bc019c7cf1312330c4de898719162604001802510361dec01980ad0e6607a412682ff15ae2a2ca7a8fed14e502b693e881b002610b418f80ad0eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x31e45fd8b450b5a028492f8e7d12d900be3a7815d0eb5005e017801703ce000c1d280ab07421f344bf8bfb130e2e341d984b319621ffc0d58b4517f60cd412381630b9209bc7814017805e02ac1d080170662000c1d287cd12fe31645a28bfb130e2e344c083b309660f1465881ab021a07dc7968edd0db204ba00bc257000600bc1d280ab07421f344c48cc312fe2d145fd8987171a39d44c08ccb0766114c2fc84b319621ffc0d5833503ee3cb400b80a522523f0c4b689510b6a220406b912f02fe3a2a00bc7ff074a0e8465881ab002e1ab4001835b06c612945ae91df056e216410d825b112222bc03140ab800600bc1d280ab0f9a25fc5a28987171a079c1d984b31962197407f8b89066103fe12385a31e0502ae01780030966005c0a2835b074a0ecc3e68c1519620cd44c08987085606ac2218c1b171a3cb407f836302ae3f0c3a780aa82af02e400c40ff85a603fa0a2c02f0006034e1ad83d91829018e83083150f0500be03184530006034c4e287cd206630544c0898712fe32c463c892d1cea2e345fd81ab005e05743a78ba91e5a25b44298a3112160454003895716ee1a7463e853b02f61892003c7cd12fe2fec5d48951122222ac4b6890b10a6261c5c68f2d1462057473a8981125a01fc18a878318fa169c0bd84f30c4a001c29d41158e4e0acc3c0402f81a6018c60a8003206632c40d587cd12fe31645a28bfb130e2e344e2802f022a19a4aa48ba91e5a25b442985b5006a172c0878472822b305465881ab0f9a25fc5fd8987171a04545418ba909a104563e6898118f230545548cb1014a2a8472381ab12fe2fec4c38b8d1cea271400b845304ae02e45358ba910b2096c1d690610f5e387403340f5852e15ea069c0f500c60454069412d92da0c0c0fa41158f9a260463c892502ba43644bf8bfb0ec23054846874f0ffa06ac4ec874681a7034c03187cd130e2e344c08ccb18f203d400b86ad08a61d8419a8be9014a04545c480ee822b436454589c1151a249472395491096211c4498419271e1a7c1cf821b06bd03d607a806302171f344c08c79124a43644bf8bfb199605743b0874f0ffa199c19a8ba917d21d6a054c7cd130231e486c897f17f6261c73a8ccb015103fe0ed83952cd64d7a07ac0630bf2114c077cc150ec232c40d587cd130231e486c897f17f6261c5c68e751996391c492833508862fa442c849d00fd034e03182570f9a260463c90d912fe2fec4c38e751996114c723892501530cd45f4807e81434364723892512ad00be0178063015202843e689811996410c5f58a85156e1d845c440a980c602843e6898112fe31e4665904317f62d1486c8beb150a02a4492815d12ae4bf41238c511e06069c894824312d902a63e6898120862a144bf8bfb130e2e342fc8761182a32c40d592fd048e090c25e40a180c6095c22987cd02ba34bc4c0898712fe31e46658e7517f643645f5807f8ec2497c033406380062aac03187cd152a25fc5a2807f14fa02843b98afa8143000c03f8a7d1556018c3e6897f168a2fec4c38b8d1302332c54a89e901522bbc07080a1066a091c8078ba91e0617244b6810514022922054c5f9000601fc53e8aab00c61f344bf8b4517f6261c5c68c8b152a26044f48453014a0cd412382c51f863c0c084810522522ea4524885306261ebc47c8fed2c4901fe0018aab00c627a403f8afb01522bbca2381fc8153000c57d8aab0f9a25fc62c8981152a27a4052865f0b8e0cd462889310c3602a203fc12300062aac03187cd12fe2d145fd8987171a260454a801700fe27a42fc8335048e3144781842b0206069c0698aef0312115430b8ba90b9213bc42486e110d61ebc85e8d6881a717449af82d3162602b603b82970e7e573c0dc406384ae000c55584530f9e26048218abf00c6034c0378003155627a43e7898118f2249453e897f168a2fec4c38b8d002e1ab419a8ba91cfa02b4077810b01ea1d6a077c7cf1302332c27a897f17f62d1473e8ba9066a31e449280e11312330c4c38b8d01de34143b585851ada1ebc2e285c30dca092c3eb821a81eb0eb43d78d6c81df21244298887108206746ee40d38006018c53e8aab0f9e26048218989198625fc5a28bfb130e2e344968ccb18f2005c4f48453018e0cd45d48e7d15c211f405680a522523f0c424885312da21fc4438957033a035c701833b02b21564311406380062aac3e7898120862afc00b89e900c601bc0c48b1301730e542dd408b872a076c05c406380062aac3e7898120862afc4bf8b4517f6332c6978003155639f45d485e5072a076c0918257014a44a49af82d301162124b35889310c610ac03140bb8cd6110440040b98636175a056c3f50fda0ae4625409d91f20d8203fcfa9157d019e4ab8b2f03ad018e0018335002e1ab4308837f2a32343412583f50435016660a835a805f000c55590cd1535009e4f28af915be09a454940258a06259a011c33109464db200ac3cf13720cc2005c755040900269048dde8007018c001800b023200240c5801b0d4204fc00a82d90249005609f82eb035a193432883a28013002c08c819500120e9c0318003002a049c33085c700460494012813909f256e45058927125612ec4968b8d0c3e14e4a24801b00b21a84399819724fa1c4a012c125024e198440d81190dd200940808d770036) (ReplayFast.packedGroup 6 0xce444e898b1072001402682ad015202ec171840481532b241ef842f170630ea026c04d005b001401680bd03fe0cc434b833d0f9a26044bf8cfb1261018e1a18697171a58ec1a28a63251610fc3148200805b000c002806315762bdc19e843d18a230545488b0d064e206c0548a7923a24efc016842680c7018c06d80050d2e1f344c0898712fe333c60d8c79171a2fec44e833925320ab406b406381b6001434b87cd1302261c4bf8ccf183631e45c68bfb113a0ce494c83ad00c6035e55b944101ae2ad206dc003000a02943e6898112fe333c62c889d055a131c55b834f0cc238bc53640a98f9e2d1c8394063818e02ec8718bee800b02a4031800501972b347058aba800b02a4031804d0bf21f344c0897f199e2fec5a2889d0009013699589c9156201343e68b2b042626044c3897f296a2e345fd91eb0809018e2fc8063157627843e7898112fe2fec5a28005800a031e21e833d17f62d1479d8e7b17ea031a031c0630bf21a5c5a487cd1302261c4bf8ccf12ba240c5c68bfb168a227494c83ad01ce0ab408580db087a032a06dc7cd1302333c44e82ad1c0609cc38e897f17f6261c5c692990bf2036c08c80c301c6065c21e8c3a8233000c40d8273071209ea085d6a30cc5039e667869718f20ce444e8c1b08a6018c2638ab5005603bc0738e0281df005c3f783910fe5039e001801704e61c7434b80db1566132468d80e114da014c0108a851cc20c9c0d883990a59008610689c70b320082070c00310360e2c13d40db80061154139881b0b720aac34980b908fe09ea063d1ed10b102e638e827324fa1ea2031c063017202f40f383d9210502e603187cd1302333c44e897f168a2fec2fc80b9014a001406340b980c61f344c08ccf113a25fc5a28bfb0bf202940028003014a114c4bf8bfb130e2e346458981199e131c5428abb01721dec1a792992252091c8388197055629b41898fed1565031e4c08ccf113a25fc5fd8987171a2a1455d8ab112ba4a6483882da81731944263881b157a120493e80e301ce030a031c063015307fc34b80bd076617e43e68981130e25fc5c68bfb168a10fc1d6833d1e764b5c8f6893104960c12050cd8f0005019e001864d22e1018e3e68981199e22744bf8b4517f6018c05285f9000b0aa415691292a420cf421e92d7000a3f0c13640638006095c26389c915761dec1338ab10f9a0c9c4c08c7926be380c13f84110e3a3ecc6ab404d898e272455d877b04cd005e1a980038006005c026813f048205043b0825d251d013600b8003014202e4063806701b62734aa08ac700c61f3419a8b8910f2013405440db9bb2019a031c017158e018c07740c780ce376406340678172028468e8066818f005c05c80a100062b4408580a48173005c00180ad89460162050c01700063d1460a8aaa80cf005c001813c80af100442240178006005c0a08119032a04fc11d8761018e049403381270b7e015c84686611346006c70282a1125a1a8438e87250e4e0fdc30f89070a723584ac683350aea3f0c29d4057802e04640018141018e049403380570aaa08ec05c801b024e04e40a081250b7e39643358bcd09f21d840ca813f015a06b419a824704861b8c4b6895318f2028205cc0170036144400b811900060504063812500ce015c2aa81270b7e1d8411d8195027e02b40d68335048e090c0268de11afe1a7c22280b912d6265c4d290a90142082c09640b99236375478183b90dc502b60b0857a80af049c0ca813f066e410c1f289a3017632bc1058457132e22dc13b835d0d3a1a7c06d805680cf005c06381250006050411d811902ae019c0d680b9027202b409f85c10ec2065419a8247048601346f08d7f0d3a1a7c22280e10cca25b402b80a101b633ba070c13f0ec206543fe82a11c0a26941fa87251baa241c95489508173000c00b814100ce06b40ab85f9018e049411d86ad0232144405685c10ec2065409f8335048e090c0268de11afe1a7434f844501721994417896d11f6051405040b9827e17043b081950ffa0a8470289a507ea1c941cf884711e2176a056c0170036022e2bd808b0baa13c2045c3cb0af61004056406782ae005c0638003028208ec08c808b0036049408080e104ae1d840ca813f08a605842bd85c10bd6408448c891f123a1c945fd8e75132e2494033408b84ae055c2fc8017018e0494001814104760464091808b066a04e409780b9003504be09f804d0ec206542e0812f0cca199c0b389a5134622dc48d8dd5111231e47e18f2d1c8e1fac11b832d1b21059e3b0925f10a625b40508997123a37545b584f2825f04fc2e0804d0ec206543fe82a11c0a26944d183f50e4a22dc4448847065a364404440c7802e000c11d8167025e031c0018017028206b409380a5211a171c33089a3125a061c09c817f0035061e84689a51baa1d84831417f8d421944270918d0a4a1c6430686d10a7210b4313814f284a374a063c017024e000c11d8141018e04e42d280a482cf000c00b814102ce06b42e8823b02ae0b4c3b08119066a4d7c1238d7f085602b400d416782ae005c001823b00364d7c0b0c73f0b79055e00b812f800605043b08119025e04fa0a2c9971baa0d82097d0790aa903fe57d842514f9035eb15836481570b5c9504067a4be045403340878b02021a031c5c10f9a1d3c4c0897f1836)) (q (ReplayFast.packedGroup 6 0x31e460d8ccf00de095c2298123019e127c44e8077084216fc653962b14c643d427c8ba907de013403f407780060e2c1ff834708aa15ec03b8057052e08ac19084ed08920f4c7c18283026a3c6a085cc7d1c060aec00083a70e521324085403d800600041c583ff02b6058401e80550fa6076c40d8fb12a9e122422480dd0662047414d4161800600043bd959f07160ffc09187d1130225fc60d8bfb03b6206c7d8954f091210ac22480dd00160a6c0b989b915cd056e001800107160ffc1fd412b80060f2c1ff83470255055e2a6800281e7000c0ed82f720ee1a84079847b231a13a2051c003045e07740ed80a30e7a210a051c003277e028c3e092b88147000c11793bf257243e47c193e9231a01f41c983c12a8a2f8c2284015800608bc22a83cb084e4efc95c8f831e3e028c00a40f18006107c226842701e20ba208ec98112fe306c62c90950239052e9398ad6828b119c32941079952041c3308ae680cf000c9df91711aae512c17d8c40803b000c0a283270142019c13c8cbf003a19347e2414580062ee41fd8145037a11449df85b71c190516001855707f5028e1e5840924f6028a0a1c6e91e2504f62d7876f0f4d0476001834f03b60d8c3ea81428233000c5cc935e81231c74048410b802e1f344c08c1b18fa0e442f840fd981a3e22078d56f0619039e2a5800281b7000c1e882211f5d034e64b800281a3170413885e880d7000c27080f7216203c41da806b069102462e08090817b27a40b98aee80b30cf47b38381021223aa024d3f5000500f60188002801f05cc5394005869e000a000c001001e0f3c02c8003001e000400281ed136a0062007c00f00024cac002803d1c1602f201ec00500024cac01e8049017b02f4001403d81a2382c55e800313920344000932b007a00143508733136a33d43e68a85156625fc6288213096a2fec3d887b3067e0d041e1876d194a253a068c00300024cac00280bd95620cf46288a87136a2b3a024c03d1392012455a403d807a003e000932b001e30547058abe807b00f405e80fb014a00040028639018f000c39986a10bbe1c4c9f487c307a208a45fb86cd0dd2158a05ec03d00024cac00286a10e6630b42fc925d1e7a2fd43af876d0e2a1c4c42c841f032e004c148857a807b000455e8e0b159d000600080d3000202f400280030276079c81a803c8113000c32884fd012a00b4074401588aa0f2c174844d25e64782004c00303b60e2c0a54001802a000400480890f9e25fc5fd843d0c65025603d935e8113109c04a844d0111025600a800929890226001800500fa08c49df8001001203ec05286a1231a0bdc7f587cd12fe2fecaa3865d011203a42b184e52572563404a809b01a10226001807d04623fac350803109aa4fa4a4a87c320920f42004c0030002005400286ad0ef604ec044800902f21f3c4c0897f183631e45a2800b027a438c3f587ef046a17a2005c0fd13a9002600287cf12fe2fec07d80090ebe1944001881b018e138c26d800b27d21b1ca4a85f32b69031e0018755076a031c31b85f6818f000c3aa86d104624d7a044c003000a04ec00080150f9a26044bf8b4501f6031c04480a5027a16fc01386a101b61ccc03c807701ce2fdc1e893590f8610249f440db80061d5406d801d1a8e2fda06dc0030d420f4408587c300fa0ccc1188c0a8153000c27184db0d8e02a2044c0150f9a25fc40d8bfb000a14441078b3d1c4e0472031c0eb029100062fc80150f9a26044bf8bfb168a018c08c82a9028a551c332833d167a39ec7cd80db20ce214c000810501110516001811900c61f344bf8b45130231e460d8015000a1ab43bd813b027a438c3f787eb0b820f9c2d682711cbd04f6b519662825f000c096873310364efc03e8231064a2e64aa2929f23e2158c27284a72036491ca4a87bb1e92186469c927c825b1ba4155817c82331f344bf85f9018e0052085c07b0d4246341f6935881cf158c2f184e481b725fc5a28bfb130210f417740638006005400280a50ca24d7c03d82310822035c01680030f9a25fc03189891986036c07484fd162626f451e402d80061384016830081b7000c2e883891f06056a06bc0030ca24d7c03d82310eaa12149f494950bea105a022c003071208bc1b880f9231a17f200ac01708a600143e6801513022adc60d8c79008a2ad443c8e0308261fba065d25f05f1011655b897f17f60294846829503462afa00ac9c908a61f344c08c1b18f2005455a80450fde1fac05dc5c1057603bc2af8e5e808b000c00287cd12fe2fec4c38b8d120639d42fc80bb157e1d8460a87fd0356032c5598ba910b2096c2e492a921d61e0c11e8a85008a0bfc74940cb800617e421393bf175200ec42c849d150902ee00187cd1312330c4bf8bfb130e2e3464584530ef604ec17e8a8515662af40708a6d008e2ea4055c247015643442e481ba802b000c3e6897f17f6272422980050ca24d7c15380a52252005405d8abf2a8e1d843338007157a095c07484fc8177000c03d841104621d541928abd090a4a7c054d3e90126525200ac0150005018e001838b09b901363b08114805b389c20b401589c22e6455e4005800a00b402683b3017a07fc19886970f9a261c4bf8bfb18b2005405283630862018c9c7404d805a032c01687cd12fe2fec34b8987171a4a644c08ccf18f2) (q (ReplayFast.packedGroup 6 0xa0d9c4cd0005005e00b8a5883630eec00141a9aaee000a0d3d2bd0005068ea428002833b52bc001419ba92a000a0ccd26f0005063e0e68002831b4efc0014189a696000a0c3c973000505fe00b8a3a82fb49040014179a486000a0bbcf37000505c674d800282d332ac00141678a36000a07cc0f9000503de07b800282c32cfc001415f802e08720adc017043104d61b9800282430dbc0014113868e000a072c01701c9042e2038002820f0ffc00140f58462000a05fc22f000501961c4800280c70e3c00140498716000a011c0bf00ca008c15e800300ca02fc000834700c601240f38031075e048c2fc87cd12fe2fec65292552252212443584a3042631441a08112804700040318065017e00c42dc802300321ccc02140bf80ca000400c80758006109c0b580f50af5019600180bf00ea00041a3806300921ab43bd8065019e03ec01380fd80060d1c350825129360632032c0310f9a25fc5a28bfb130e2e340328ac713aa2a2c56b80b7194a2ea4123939316fa1ec41a08382819f000c07b93ed26be138caa140bf800601d4000834700c6012405f80fb004e00f6001803d07a23a1205fc00300020d1c0318049006217e43e6897f17f602fc3ff875f019e2a4c40087ff17ea1db442c81a90425033e350846f0af502fe000842b2b32000c1a3816b22c615ea05bc435158d0126001838f045e0774024404380061ba411c83470d420bdc128807728aa050ca4d927d00fa057c021407780061ccc3508a0305ee4fea03ac07500c600c4035877b02461f344c0897f18362fec03b800b06aa2b1c81f8ae680ef000c018806304721f344bf8b4517f601d403586ad0ef6048c2fc8065158e04d45454065802e1f344c0892d18f2306c65b8031024600041d385c10b5a1fac3f782bb00ca3ad45e4823f0abe15642f78909016e366a020c7cd130231e475a897f17f632943f587ef0576170460d85ad125a00041d3843722520102032c017130231e43f587ef0576170460d85ad12fe2fec4968cb700020e9c0838121175244a4032866712da23541fc40758006000403185b9047200c437483470f9a25fc4c58bfb107202fc001803100c608e400087cd12fe2fec2dc86e9068e01d43ff875f089a1d543d3816906520bb40bb8ace80eb000c031823900d61ba400085b900621f340678981183631e403b8ac92c560f742df800b088601d2067c003131620e44bf8bfb000200c40318347158e02fe21a87ff0ebe11343aa87a705fe05a422e83d7218501de00186e908aa0f2c2268dcd0f6e5154b50807c80c702fc03b8363006207fc03181e70f9a25fc5fd8981075e048c2518bf51002033c652866124aa1a5c1098849005607aa067c7cd12fe2fec3ff875f089a000c0f38001068e0064109803d090205ac2ef810307a237ea03bc003006202fc3e6897f17f6000403b80a5094626e43ff83310ebe4fb49af864d136e11bc00c4077806202fc3e6897f17f6000403b84a313721ffc40083310ebe19749af8651003211bc7a787b7065d02fe03180cf01fa1dec01881230f9a02fc4c0898712fe32dc70185f9199e2e345fd8b45113a042c5668a91026b091c6528ba9225210d48ec838510920d040f5410b806231f415d892d18361ca4083807f994a01fa083c017057600041d38ac714b217045d49129024206040bd86670bde1894143896c81fb00c4067800300020d1c3e6898118f24d7c328864d04fe101c14b83cd21320e741e98275246205c40b640bf8062048c05f81730f9631f40838ac715d626044c3897f07e210e41f98b8d17f6101207ad241052e483a067c0030f9e260463c800118fa09fc1eb816b01ea483a03fc3f3080901de00180f7079217dc25784c109a601f49378225014e0dda031c00300020d1c03b807f03fe42ec1b185c100c639841ac4063800600041a390bb00fe01dc1c78031009e1bdc2dc84cd0c062e4c29b807d094e006401184230ae24914647806280ff01dc0018001068e42ec3bd803102461f2c4c0898712fe333c63c8b8d17f622741aa8ac715d632944cf821480ef000403b803f003101de00080b5007f000c1dd857a807b000c0b5829f12ee1aa492087370bfd00c6001838b00020d1c1ff803106de395caed807b06da07e40f980eb007e00f40ed87cd12fe2fec03b8018807f000c1c58001068e0ffc018836f01aa395caed807b06da07e40f980eb2b3e058401f81db0f9626044bf8c1b17f61fcc5768077800601e400083ff068e0db48c6923b0bc24f2c3af8e82807f000c1c580010062109caed403180060004acf803f06c607fc1c583ff00621f2c1ac84631302333c60d92ab202d00fe00b8003007e000401e959f08a60e9c03b87cb1302261c6678c1b18f22e34067807f161a391c63e87eb1476060496482cc80ff000c01e80010062567c03b87cb1302333c067807f093d033e07e89e880ff114c085407795d6387c577403f80060004acf806f007e01fc1ac803d07160ffc3e58981130e333c60d8b8d003201dc3f980d506ea081c20a4077800600fc1ac81ff019e12cc03b8e5b07c5047660d8c7901dd01fe001803d007e0004acf806f08a6048c03f80bd0b8200041d387cb1c3e397c4c089e115ba131460d8c7901de1c9c3f5407f8f96260463c827f000600fc01e80012b3e1f2c4bf8c5917f6261c4818e751302) (ReplayFast.packedGroup 6 0x170470e400f801e00640078027003e128c1e2401f801e007c1b18027075e1f3c0ff800100ea17044bf8bfb194a261c5c6869725320eb44298b290f9e260460d83b30309009e007803f004e006201fc00f03fe1a5c00f836307660d6c16784b3078a1f2c60481ab1302261c2c28b8d02a2337a013c7d1130225fc5fd80268063206c05e810700ca032a013c00f003e00041b18107004e07fc34b9129063a02c2013c11302d63e9c2bd401f801e007c056800f03fe1a5c00f80010966028464a81e6803f003c00c801f001e008c1d080270f9a25fc5fd8c590062079c01f8425066100fe1d781ff0946328c12382130cba58bc603403180a60002013c02700520002013c001036200fc02d401f80de0002007c0b5001e00c400f802707f9007e04380310046003c25487cd12fe316400f84250841007e007803108a6007c01187cd1302333c44e85f912fe2fec4c38b8d191639d44968c7909520c748948ba912a220bc44688fb00fe2a445868e6b048e0134864836102be4f3203fc82f11f625b434b8b491c060ce454a8313010a091c6038fed18fa13fc0bd85cd09361892018c00f000206d43e5898118f2000408981070fd61c742bd8057052e10b40c9860c801f00c4007809700461f2c013897f14e61ddc573400f8062003c3e68981130e25fc6678b8d17f6227404b8e0318fa0aec0138ac700fe2baa04bc0750001003e3e589811a2a0004083801f006204ac098881b017a008c0898981130e25fc4c48c79171a2fec66187eb0fde1c7415d800f055616e493e801301721a4c30785ab08fe0312007c01f00621dec01180c3004e003c0718aeb15162b5c0cb9129008e33645f740318062021e00f8023035e00040898e0318fa1c741eb822524764264956818e80df13040b5817d03920a5c08d4029a38e00a2018c01f0002380c38e8029828e053440d81e0804f170400083a70f96025c63e8e5f13020fcc1f88029183631e449687f30fd6157c034882d121e21fc4848495010d007e05a8031004600041d3801f09520ff43e6898112fe333c60d8c79125a2fec44e80270b821fcc04b87ef0fd642fc70e80d907e2157c034882d00820f1c487887f17ea165a013c06f003e1f344c08c790fd60604000401f80de00c412b877b004e1f344c08ccf183631e444e80db0b821fbc3f582bb06aa025c3f990bf1d6a03642af8bc9003e0cfc8cd40db958e099c575406f816a000405e8023006201bc03284530226025c06d81450af603c42168056812f1f2c4c08c79012e1faa065c167064e0c5c0ec848103d102f6223829d03f9025e2e08001074e1f2c63e8e5f13020aec014855f023900c60188e02807f000408980970e6e00fa018c0bd0e3e2784393877b04ae00047358c15086a111456680310e9e001a05ec0bd161a27a412b800104ce2b44050c0a103d9016e10681ed042a03ec02d40bd800209cc029c1b126bd00fe2e880010362008c089810700ca0c9c1068097042a08941108a0309ae150c25b825506ce140c216805303de3cac14040318226130404b4027807e0002011c0310046009c056406b81ee4d7c03d80f50331009e70180bd004e00c409b87cf1302306c005806b0e4e08cc05e89811836002c4bf8bfb18f200c4011960101ca069cb15866b0b7e032a0d3cdd9159103964c08c1b00162b9c8338b8880d702f401180310f9e260460d800b131620e44bf8bfb18f22b445778a9526ee2beca238eb51bda495484082f8804f04dc07280bd004601ac074802702db07ac9af413781ca1c7405e80010226018c10580bf042e07dc0ee81a70da2035425c84d90ac61f2c0758981248a306ca2240e581ca008c05e8031084219845a740e5817a00c401180a508420ff417a87cb0b7e49c44c0898712fe31e45c68bfb04123ad46f680e50e4e0a2c17c40e5961a1cac5f740bd9c06048c0008031004605b438e8137019e02f439287cd12fe2fec4c0892d183631f415d81bd0b8216b407241bd99a62b1a09bc11308aa109c2bd817d03ee03d425f8199213204dc10182930c2e1b4425380ea82db380c0b681bd00463d6c2e08123017a1c7c392872713c21f3c63e8981125a03920dec0010062008c0dace030303044c38e83db0af60a5c0858193092d05b601180310002044c07b81f1014a41ac2e8935f0c9a042c0df8199255a380c1ed81bd035218ec0da8b9b09a61c5438b87b7039e05b2072c1231ad206040348847121e21849bd80e484672a1c545837b151908c692280ea83271aa42ec40038326000a117c609000508b65fb8002845712ac001422984f6000a113c5e70005089630280028443181c001421d8aa6000a10dc2c10005016e02d8002843326d400141dd83ba000a0e7c1cf000507be0f78002842f08e40014215845a000a108ce850005083616180028417112c00141f383e6000a102cb990005080e1a88002840313b400141fd8d6a000a0fdc2c9000500ee01d800283f314bc00141f7abb6000a01bc037000504ee09d800283eb0df400141f1a176000a0f6cbcb000507ae17b800283cb128400141e38c6e000a0ebc371000507562b0800283a313f400140938126000a075c0eb000507369f480028397402c00141c9a41e000a04bc097000503160628002838f323c00141bf9a56000a0dec377000506ee5c5800283730a3400141b7a936)))) (q (q (ReplayFast.packedGroup 6 0x370a006c0bd020e044c40d80492c420c5c006859d0b2a08bc7a6807903f1004e0008039005200140188013003600040118027053204e409285c1019206b434b877b007e040400e803d254e42fc39483410042247a01fc107026202f440d8049281616c418b40138002041c02f805100360aac2dc8107103602f409880130d26003428281d900fa15bca094029800a00c40008029003500c6000803100350076000801d02490016000803f035a00e400281250b8215540648697087a01ca010c903004100fe01c8005000204942e080c9033e00f447985830ae6019a01ec001024a528409c401d9ac604e2002c001000a04042aa881b01921a5c0cf8651087a00740d6824716fa23146458b8d16ee006c3af8481025204e40618fed05fe1e9200ec065003900e60008035000202942aa819f007206b4000801b0002032421e881b0d2e03840808b7d118a2e345bb875f007a04e414c8f3e807b206c2dc96190af500e6000801b00ca206c114403580ea006a016c0010035009e00081948047000409f401f81221faa00cc17d00fa06bc01b400f8d46050a003c09502f90006011800707420ecc00780010fa2261c4bf8b8d17f62d1400c84b3059e0f14251844502e2079c1238163192a172417286e28033008c00383a1003e0d8c3e8898b10722624661897f168a2fec4c38b8d1302306c1d9800f0002044c01383af0946495465180a10ffe2fd4429896d00321d7c350816f0432018422d81e7048e4e4c628821302c6276c3d88341006a040c1e18331092612448ed8e18804f008c00383a10fa225fc62c89871916003c000810702e2079c00c824702de02f4178842510360cc401c83591fda0bfc28781e9026649f200fc007003e02b400f8007001e008c000806f035e0064000806f03ce091c01186a102de094467a81b706d6081c0ab81d6803f001c0078019000205c4128811926be06dc05481ea800f1f344bf8bfb001e008c0008113007a001cafe95b1003e10acacc80fb15f2041c330816102ca029407383d10a8a029a00fc007007a1f344bf8bfb130231e460d8001074e57f4215959908a600fc013802d15da17043f787eb003e16b41cd817e805b003c000803d000e1f344bf8bfb2bfa56640b8811326be194403d80f5005a066c07481e31c4e072a01fc00100460584052956f035215ea005c6a10226022c2bd810b052e4d549a04007807a1f344bf8c5917f6003c01180010226001c07d805d005e03fc00596010cc2069a005c001001e044c00380fb00ba00bc01e87cd12fe316401180ff02ba260463c8c1b074e114c0b8805b009a002c3f787eb057603ba017c11307a206dc14f8251049e021c0b8817d2131001e01e87cd1302003c356803f00da001c044802f182a010405b402f8f9a25fc5fd96010cce261c73a898118f2008c563954114de273408a925f003e00ba044cc79183627a45688aef1d6a1fbc3f58099217d001e01f803d0f9a25fc5fd806d001e025c6ec87cd12fe2fecb0086650cce261c73a898118f2003caa089cd022a001c12b8088812f1a8400093770ffe4d7c3af934080db00fc01e87cd130231e460d800f00020e9c229817100da01342e087ef0fd616b405d404d8f9a25fc5fd8aef13aa419c3a78c1524be1114026885280db003c0008171007a022201fc5f9007a1f344c588391312330c4bf8bfb001e00041e5806d2c02197404b809f08b200fa04fc6a107da1cf42ee924505d214fc0534097804629f4568937724aa028461d40878d421cf42ff406d8002022c007404d9516008c53987cd12fe2d144c38b8d29ea325479686e30d3a209c08286d8807f05f40898169079a05948df403d809a01b401e8acf004e1f344bf8b4517f62be4acc8e21021a1ffc49e809e807b00fc011806d009a1f344c08c791836003c000811301f6021c01e406d807e01343e6800f012e01b2050c0230002044c0e18433023e028422f406d8bf21dec3e6898b10722624661897f17f6003c0368acf0046009c00081132b32495461d8b83023e02861eb80d5043901b63e6898118f2306c00786ad0b821fbc3f585ad057601b475a80d0812f260463c8c1b004600040898075010f1fbc1eb87d5043900fe01f804d001e008c0008aed00de06bc9af807b01ea05e2037c0bf0dd608ac195875501f2066201fc7cd130224b40078001043201bc01f86a10e66000457380752006171c330875f2112187a037c00f043201343e6897f168a2fec4c38b8d00de021c54594f5016e328c8ec82130cba058c3d8810311c60f0a043c00f0e6608640268023000201fe0d78251036e17440ea815701ea4d7a037c00f0d421ccc10c804d0ef61f344bf8bfb130e322c0118001150e29bc5638cf500de2b148948047063a2ea4123826305622f72026c0010ef6114c026800f02e201fc013806d05fa2b7c3e68989198625fc5fd8987171a322c5d48a93008e02aa03fc04d0002114c3bd800f05e201b601187cd1312330c4de898118f2306c00083a70b821fbc0b98e03217e38742af817e809b003c02680d715d901363e6800f000225fc62c804d00fe021c57382f100da052a043c00f000205c454584530ef61f344bf8bfb130e322c095912900722b5c02394f517520c74258407f81ae003a02dc00102e200fa026c02301ae29ca01fc0fb01f9009e0118a7a803f) (ReplayFast.packedGroup 6 0x8c01382190d4219840c585c10d5a1dec37485b928aa07ac03b807d0ebe05d415292091c0a0fc44d18bc9125a156430f400f8002006c00080270006003400881250b82002400286a10e66086450181ad04a609740db8247001e04e400987130ebe49f46bf87ff032e1ec41a089a51baa0552009c001004606b409c82470d42062c092927b0ac61b441038013020206bc0238261112e22540dd8b452b45004e8ed901b0c2e045c076961c801f0014004873304321a8400186e90b72515400781eb00860062001c001003600240838113000a206c001927d03a61e4c23c86928007206c05e87330d42041c089871308de089c287842d08d6150400140118002006c0008009000a0034350873319ea04e400881270cc200cc3af90e880230024002806f0e66004c067807e8013000401180050aaa00240c5802d191a08644cb950703590026000801b0002003400481270cc2001400e81250b821a8439980110272162c27c8927141624b425c861f040a08b429c935880230004002800d003a002439986a1024e198409285c10aaa1ba4a2a800f03d6067c0e6843d0312394c08040098002006c0008005027606b4006801d024a1554096819f0272015400080270046091c21e85c1001204045be91fd11821a7c60d8c79119a0abc00840098046206c02481db0012040c08b932101ba230418f8c7918ea123a00ec0010aaa0074009818b1cc6269448d802d0002062c002821901990076000801b0026001410c87330d421d7c9af865101ea12140e683e1031d004e06b8004801b000401a8001000a1554006818b005a08640d680130ebe58fc7314013814a0074016400d8002006c00080130ebe001409d81ad0aaa0034093820f027213e4870401380260076002800d01f6031a009c0050e661a8400683c901f605dc10d84db081208149ac400d800200d4000801b00460004006818b0aaa10bc1ef80050d421ccc10c81ad033e559c12386411afd0036000800d0256006a006c001003600042aa8005027606b40cf8247087a35fc00287330d4202943af871307da0384226812e800b0004011802701921a5c002818b003a049c00985c70cc20084092800d035a2cac60e88b5007200a44d289a3125231e449687eb1d6a447c30f808500d225b448781a10a7613ec3054029800240fc093400d8046009c000800503160084064801d024e004c3308125005a2dd409c85b9001a0e9c34b86f700520a949048e0507ae0fc41f989a513461c74394882d04ee24b49e1887f223e053c060816902b2065c22740298002008c0648005003a049c0098661004204942e3800d074e062c34b875f0ed61db4014810117ae0ef4424882f10fe243c0c188b5134614ec4dc88250e5600c2014c001003a049c0098661019200840928b7502721bdc002818b005a00340898063015e180c02781b304ba026c77684a709023d3c651808d027a03ac4d581c105fe068c41c82dc8043000400e8013001a001400d80010316032402981ad24fe000409386610b8e1d7c9af810b0e720a5c0e48c99029e10ac31089a9137100760008023004e00140c580c90d2e00740808013004206b45958c1d005604942e088b5007210d4123802912ae241c4b68081021244ea01cd1290ed626944d18dd5125a15fc36e4031804e008c21c85c1138625b44cb8991010a247447380df0bde0a1c30f402b80020324002818b004206b400e800d0226194493f875f00363d3c9af81fb01261a9c23740218002004c00e800d000a0084029801a8043000401180270202062c0648697024a170412e80210cce1994014802b0eda4dfc3ff872b0e52269452f88468057008c01380290b82214c4b6808500621faa014c8350045008601185c119464c744d289a30e5624744448c7900560cfc75a838d217d00760008023001a00140c580c9003a06b45958c1d00420494009824724fe1d7c00d876b0046009c2e08697116a00a4333885312da255c75a803194be265a014c02319464c744d289a30e3a3754144845b0dc21edc3de821e8027004c0064021800206b4089818b0192029407b935f0c9a042c0df819924fe4ab43af801b1932125c38b827501050076000800d022600140c5825703e2004c00e86670cca00a4010801a80530004011812501921a5c09c829905aa214c4b688912292009c011872b010a3ad41f989970322375c19f815b17590086031811303e216e437b8603009e06cc29b81c70a061204211823102910076013802300020494091877b0a3e328a009c001006900360008023001a06b4002818b2ad61552006c0010046009c0068125000a062c2aa842f07be032434b8013024e16fc0cf8223009609dc4c8866b0cd2233c4d292511d6a0ec492e808505c225b2009c001004600340928005031615541ef80c90d2e17e40cf819105aa004c15f8c8d0ed6264442c8bf3034a2e92009c0010046062c9838554801b00040138023014a00140c58555005a0034080842f07be032434b86510902067c009813905aa007430e86670cca25b404281c500e1007600080270192062c2aa842f0d2e3cf40258d9f134a173c2e6891b00b1004e00085b90dee4d7c19187a70ebe0afa006c0f703ca07c49af81cd0bee1cb41004005800200e400280310052004c00d8001024e198409280c916ea04e4006810104b2)) (q (ReplayFast.packedGroup 5 0x492492881990aa9002e3788460800f00040118003001a002438e801103be002c035800701d206bc0e88515006d004638e800d0d4202fc10580d30da2008c0008027000a0034271871d090a073409c87250e4e002412e87610ffe26944d18dd5119a02942fa821d03320f5c2aa81531749003600180010475002e00084e10232006a004c0010036000c0028001001a002c09c8761047600440d682470012253409340098006001400080230476002c09c800d002203a40f581ad048e0154350876126be049400485c10226041c00981610856023c3ff40138d42004c09080f32add004e0008023024a04e402481012ade011c09a820704c2225c60d8c79003d004600280030046009c000876102e201940228555024a3f5c21e89a506ae356c48e8dd5024e0f9c79680a30ad10036000801b00060004005823b001a03a40f5857a801300141238761001100360018023000a009c000800b02721d8411d8171008a1554092819f1fae26944d189291baa31e47968e47169a438c86d89fd108e24c434e8827001a049c087884e801b008c01380050002000c11d817100160114092819f0aaa3f5c4d18761134a37547968c79169a27f4213819d21b6391c871884712621a7441380650796005422a81872ade0b2c059400b8002006c00180010046001400587610476114c350800f024a00440d68013024e19849048e052c82151c4d187270e4a1a7c496800c802700140018001004608ec3508011035a091c00585110ec217e400987eb1c0a4dfc4cb86650cce110c6ea809d10a5004e01180050002000c2fc823b0d4200440d6800b001e04942e085110ec21c743938725002602f480d801700a200744d287ff003210ac26f85b3044e41b4298401d800206b4123891b1baa2ddc37184ef2c5a1b6200cc005004e044c3b0925f22521ffc18e842b12da015cac18956802f041c350804903e607dc0fa91db0a860092009c001000a008c01387250e4e091c3b08555033e3f5c6ad8de1134a268c1f4869d1baa24b44ab86e311ee348a008c00100ca06e2007c4e10231002e000801b0006000411d800b024e109c0c6803b035a03ec123800f005e0842007c001000a008c01387610aaa067c7eb843d134a268c48d89291baa31e41c38b4d022210ea005c00100360014000800b084e15540cf818d1fae10f401d89a5051e06b2006c005004e1d842e0911f02f6005c1d48a4d07561a749874009800215540cf957c800b000c000814080070004002800d001200440928003001e049c00d80010046009c0c585c10ef608640d680130272162c27c8357206e249c4958439086e166c1aa40138002) (q (ReplayFast.packedGroup 2 0x62c4d18c791d6a241c4fe891d001a1c7400d86a1017e191c368400b800200140d682470012062c12e876105be11da003c00500460004004825d0e85000e000801b00060034003800b01d205b2005c00f0019001e00280230002001c006820b0d42002c05f8009031609743b087ff134631e49af864d040a) (ReplayFast.packedGroup 1 0xe002c0008005004e008c00181250ec2002412e87ff134a375479687270e4a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466075 : (runProg 6 (evenMask 217) (s2466075,get4 s2466075 0) p2466075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h44 h51 h52 h53 h58 h59 h61 h63 h64 h91 h108 h110 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466075 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z835 65),Z3947,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,Z2188⟩,⟨⟨(R u7 Z286 7),Z3469,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4030,Z1002,Z1002⟩,Z1631,(R u112 (R u110 Z2464 110) 112)⟩,⟨⟨Z473,Z3654,Z473,Z473⟩,⟨Z1168,Z4133,Z1168,Z1168⟩,Z1773,(R Z2697 u115 115)⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u7 Z1973 7),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z873,(R Z3969 u53 53),Z873,Z873⟩,Z1529,(R (R Z2299 u46 46) u61 61)⟩,⟨⟨Z315,Z3517,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1658 1),(R u121 Z2519 121)⟩,⟨⟨(R Z526 u91 91),Z3713,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1200,(R (R Z1824 u44 44) u52 52),Z2765⟩,⟨⟨(R u7 Z697 7),Z3881,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1424 u91 91),Z2011,Z2904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u51 Z902 51),Z3989,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u63 Z1550 63),(R u112 (R u110 Z2359 110) 112)⟩,⟨⟨(R u1 Z385 1),Z3574,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z4087,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,Z2577⟩,⟨⟨Z570,Z3757,Z570,Z570⟩,(R u57 (R u27 Z1232 27) 57),Z1881,Z2787⟩,⟨⟨Z739,Z3905,Z739,Z739⟩,Z1459,(R u57 Z2070 57),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3415,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4009,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1611 u64 64),(R u63 Z2394 63)⟩,⟨⟨Z437,Z3616,Z437,Z437⟩,⟨(R u7 Z1126 7),Z4109,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1733,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,(R Z1294 u58 58),(R u70 Z1935 70),(R u63 (R u51 Z2811 51) 63)⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R u121 Z2109 121),(R (R Z3101 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3301,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z846,Z3953,Z846,Z846⟩,Z1513,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 Z297 7),Z3477,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4036,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1636,(R u112 Z2471 112)⟩,⟨⟨(R u27 Z480 27),Z3661,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1176,Z4138,Z1176,Z1176⟩,(R Z1795 u115 115),Z2730⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3863,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1412,(R u7 Z1978 7),Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3323,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3973,Z880,Z880⟩,Z1533,(R u110 Z2303 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3524,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),(R Z4058 u53 53),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),(R u121 Z2532 121)⟩,⟨⟨Z538,Z3719,Z538,Z538⟩,Z1210,Z1837,Z2770⟩,⟨⟨(R u7 Z704 7),Z3885,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R Z2035 u48 48),Z2909⟩⟩,⟨⟨⟨Z162,Z3376,Z162,Z162⟩,⟨(R u51 Z911 51),Z3993,(R u51 Z911 51),(R u51 Z911 51)⟩,Z1563,(R u110 Z2363 110)⟩,⟨⟨(R u65 Z402 65),Z3579,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z4092,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,Z2586⟩,⟨⟨(R Z577 u108 108),Z3778,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1251 121),Z1890,Z2792⟩,⟨⟨(R Z763 u48 48),Z3911,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1468,(R u57 Z2078 57),Z3052⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3425,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z4015,Z988,Z988⟩,Z1617,(R u63 Z2399 63)⟩,⟨⟨Z448,Z3623,Z448,Z448⟩,⟨(R u71 Z1139 71),Z4114,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1743,Z2685⟩,⟨⟨Z619,Z3827,Z619,Z619⟩,Z1309,(R u70 Z1944 70),(R u63 Z2815 63)⟩,⟨⟨(R u1 Z804 1),Z3931,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3957,Z856,Z856⟩,Z1518,(R Z2218 u108 108)⟩,⟨⟨(R u71 Z303 71),Z3491,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4041,Z1034,Z1034⟩,Z1640,(R u112 Z2481 112)⟩,⟨⟨(R u27 Z493 27),Z3689,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1186,Z4151,Z1186,Z1186⟩,Z1799,Z2745⟩,⟨⟨(R u70 Z676 70),Z3873,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R u71 Z1994 71),Z2892⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3331,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3979,Z889,Z889⟩,(R u27 Z1539 27),(R u110 Z2309 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3550,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z4077,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1682 65),Z2548⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3733,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1215,(R Z1847 u108 108),(R Z2778 u53 53)⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1450 u61 61),(R u112 Z2045 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z188,Z3384,Z188,Z188⟩,⟨(R (R Z948 u91 91) u115 115),Z3997,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R (R Z1586 u91 91) u127 127),(R u112 (R u110 Z2368 110) 112)⟩,⟨⟨(R u65 Z411 65),Z3596,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1105,Z4098,Z1105,Z1105⟩,Z1720,(R Z2592 u122 122)⟩,⟨⟨Z584,Z3784,Z584,Z584⟩,(R Z1263 u91 91),(R Z1901 u69 69),Z2797⟩,⟨⟨(R u112 Z772 112),Z3915,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1478 u125 125),(R u121 Z2093 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3434,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z993,Z4020,Z993,Z993⟩,Z1621,(R u112 Z2410 112)⟩,⟨⟨Z457,Z3635,Z457,Z457⟩,⟨(R u71 Z1148 71),Z4120,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,Z2689⟩,⟨⟨(R Z628 u69 69),Z3833,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1319 u122 122),(R u70 Z1950 70),Z2836⟩,⟨⟨Z814,Z3935,Z814,Z814⟩,Z1496,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3309 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3961,Z866,Z866⟩,Z1523,Z2222⟩,⟨⟨(R u71 Z311 71),Z3510,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,(R u1 Z1650 1),(R u57 Z2496 57)⟩,⟨⟨Z513,Z3707,Z513,Z513⟩,⟨Z1193,Z4162,Z1193,Z1193⟩,(R (R Z1820 u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3877,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1420,(R u71 Z2002 71),Z2898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3339,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3983,Z896,Z896⟩,(R u63 Z1544 63),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3568,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4081,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1693,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z559,Z3750,Z559,Z559⟩,(R u57 Z1225 57),Z1852,Z2783⟩,⟨⟨(R u71 Z729 71),Z3901,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u61 61),(R u112 Z2054 112),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3390,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,(R Z4005 u53 53),Z952,Z952⟩,Z1595,(R u110 Z2374 110)⟩,⟨⟨Z425,Z3603,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4103,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R u51 Z2610 51)⟩,⟨⟨(R Z601 u5 5),Z3791,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1286,(R u6 Z1915 6),Z2803⟩,⟨⟨(R u112 Z781 112),Z3919,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1482,(R u121 Z2102 121),Z3087⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3441,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4025,Z998,Z998⟩,Z1626,Z2419⟩,⟨⟨Z466,Z3645,Z466,Z466⟩,⟨(R u71 Z1155 71),(R Z4127 u53 53),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u51 Z1754 51),Z2693⟩,⟨⟨(R u6 Z638 6),Z3840,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1334 27),(R u7 Z1965 7),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u65 Z828 65),Z3942,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1502,Z2170,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z837 65),Z3948,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1510,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u7 Z287 7),Z3470,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4032,Z1003,Z1003⟩,Z1633,(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨Z474,Z3656,Z474,Z474⟩,⟨Z1170,(R Z4135 u53 53),Z1170,Z1170⟩,Z1774,(R Z2698 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3860,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u7 Z1974 7),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3319,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,(R Z3970 u53 53),Z875,Z875⟩,Z1530,(R (R Z2300 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3519,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1659 1),(R u121 Z2522 121)⟩,⟨⟨Z527,Z3715,Z527,Z527⟩,Z1202,(R (R Z1825 u44 44) u52 52),Z2766⟩,⟨⟨(R u7 Z700 7),Z3882,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1425 u91 91),Z2017,Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z903 27),Z3990,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 (R u27 Z1552 27) 63),(R u110 Z2360 110)⟩,⟨⟨Z391,Z3575,Z391,Z391⟩,⟨(R u70 Z1093 70),Z4088,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2579⟩,⟨⟨Z574,Z3763,Z574,Z574⟩,(R u57 Z1234 57),Z1884,Z2788⟩,⟨⟨Z745,Z3906,Z745,Z745⟩,Z1460,(R u57 Z2072 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4010,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R (R Z1612 u28 28) u64 64),Z2395⟩,⟨⟨Z440,Z3617,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4110,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1736,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,(R (R Z1295 u28 28) u58 58),(R u70 Z1938 70),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2112,(R (R Z3102 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3302 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3954,Z847,Z847⟩,Z1514,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3479,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4037,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1637,(R u112 (R u110 Z2475 110) 112)⟩,⟨⟨Z481,Z3663,Z481,Z481⟩,⟨Z1178,(R Z4148 u53 53),Z1178,Z1178⟩,(R Z1796 u115 115),Z2736⟩,⟨⟨(R u70 Z670 70),Z3864,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R u71 Z1988 71),Z2889⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3324,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3974,Z882,Z882⟩,Z1534,(R u110 Z2304 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4059,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1675 65),(R Z2537 u115 115)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3721,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1212,Z1841,Z2771⟩,⟨⟨(R u7 Z706 7),Z3886,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,Z2038,Z2910⟩⟩,⟨⟨⟨Z163,Z3378,Z163,Z163⟩,⟨(R u51 (R u27 Z913 27) 51),Z3994,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R (R Z1582 u91 91) u127 127),(R u110 Z2365 110)⟩,⟨⟨(R u65 Z403 65),Z3589,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z4093,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,(R Z2588 u122 122)⟩,⟨⟨(R Z578 u108 108),Z3780,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 Z1252 121),Z1892,Z2793⟩,⟨⟨Z768,Z3912,Z768,Z768⟩,Z1471,(R u57 Z2080 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3427,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z989,Z4016,Z989,Z989⟩,Z1618,(R u63 Z2401 63)⟩,⟨⟨Z450,Z3627,Z450,Z450⟩,⟨(R u71 Z1142 71),Z4116,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,Z2686⟩,⟨⟨Z622,Z3828,Z622,Z622⟩,Z1312,(R u110 (R u70 Z1946 70) 110),(R u63 (R u51 Z2823 51) 63)⟩,⟨⟨(R u1 Z806 1),Z3932,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u112 Z3306 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3958,Z858,Z858⟩,Z1519,(R Z2219 u108 108)⟩,⟨⟨(R u71 Z308 71),Z3495,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z4043 u53 53),Z1035,Z1035⟩,(R u1 Z1644 1),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨Z496,Z3690,Z496,Z496⟩,⟨Z1187,(R Z4158 u53 53),Z1187,Z1187⟩,Z1800,(R Z2747 u125 125)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3874,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1417,(R u71 Z1997 71),Z2895⟩⟩,⟨⟨⟨Z88,Z3333,Z88,Z88⟩,⟨Z892,Z3980,Z892,Z892⟩,(R u27 Z1540 27),(R u110 Z2311 110)⟩,⟨⟨Z368,Z3563,Z368,Z368⟩,⟨(R u6 Z1071 6),Z4078,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1684 65),Z2551⟩,⟨⟨Z554,Z3735,Z554,Z554⟩,Z1216,(R Z1849 u108 108),Z2780⟩,⟨⟨(R u71 Z723 71),Z3898,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1451 u61 61),(R u112 Z2048 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z189,Z3385,Z189,Z189⟩,⟨(R (R Z949 u91 91) u115 115),Z3998,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1587,(R u112 (R u110 Z2369 110) 112)⟩,⟨⟨Z417,Z3598,Z417,Z417⟩,⟨Z1110,Z4099,Z1110,Z1110⟩,Z1721,(R Z2593 u122 122)⟩,⟨⟨Z590,Z3786,Z590,Z590⟩,Z1269,(R Z1902 u69 69),Z2800⟩,⟨⟨(R u112 Z775 112),Z3916,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1479 u125 125),(R u121 Z2096 121),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3436,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z994,Z4021,Z994,Z994⟩,Z1622,(R u112 Z2412 112)⟩,⟨⟨Z459,Z3639,Z459,Z459⟩,⟨(R u71 Z1150 71),Z4121,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u51 Z1749 51),Z2690⟩,⟨⟨(R Z631 u69 69),Z3835,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1320 u122 122),(R u110 (R u70 Z1951 70) 110),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u65 Z821 65),Z3936,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,Z2152,(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u112 Z3310 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3962,Z868,Z868⟩,Z1525,Z2276⟩,⟨⟨(R u71 Z312 71),Z3512,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4049,Z1043,Z1043⟩,(R u1 Z1653 1),(R u57 Z2497 57)⟩,⟨⟨(R Z521 u91 91),Z3708,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1194,Z4163,Z1194,Z1194⟩,(R Z1821 u44 44),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3878,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R u71 Z2003 71),Z2901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3341,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3984,Z897,Z897⟩,(R u27 Z1545 27),(R u112 (R u110 Z2356 110) 112)⟩,⟨⟨(R u1 Z377 1),Z3569,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4083,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1695,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z564,Z3752,Z564,Z564⟩,(R u57 Z1226 57),(R (R Z1875 u5 5) u53 53),Z2784⟩,⟨⟨(R u71 Z730 71),Z3902,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1455,Z2060,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3401,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u28 28),(R Z4006 u53 53),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1601,(R u110 Z2380 110)⟩,⟨⟨Z431,Z3613,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4104,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R u51 Z2613 51)⟩,⟨⟨(R Z602 u5 5),Z3792,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1291 u28 28) u58 58),(R u6 Z1918 6),Z2804⟩,⟨⟨(R u112 Z784 112),Z3920,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1483,(R u121 Z2104 121),Z3096⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3443,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,(R Z4027 u53 53),Z999,Z999⟩,Z1628,Z2421⟩,⟨⟨Z468,Z3651,Z468,Z468⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u51 Z1760 51),(R Z2694 u115 115)⟩,⟨⟨(R u6 Z641 6),Z3841,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u27 Z1336 27),(R u7 Z1967 7),Z2859⟩,⟨⟨(R u65 Z830 65),Z3944,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1505,Z2181,(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3951,Z840,Z840⟩,Z1511,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u7 Z295 7),Z3471,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,Z1634,(R u112 Z2469 112)⟩,⟨⟨(R u27 Z477 27),Z3658,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1172,Z4136,Z1172,Z1172⟩,Z1777,Z2727⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u7 Z1976 7),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3320,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3971,Z876,Z876⟩,Z1531,(R (R Z2301 u46 46) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3521,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z4054,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1661,(R u121 Z2523 121)⟩,⟨⟨Z528,Z3716,Z528,Z528⟩,Z1204,Z1828,Z2767⟩,⟨⟨(R u7 Z701 7),Z3883,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1426 u91 91),Z2023,Z2907⟩⟩,⟨⟨⟨Z141,Z3373,Z141,Z141⟩,⟨(R u51 Z905 51),Z3991,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u63 (R u27 Z1553 27) 63),(R u110 Z2361 110)⟩,⟨⟨(R u65 Z396 65),Z3577,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z4090,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,Z2580⟩,⟨⟨(R Z575 u108 108),Z3775,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u57 Z1235 57),Z1886,Z2790⟩,⟨⟨Z751,Z3907,Z751,Z751⟩,Z1465,(R u57 Z2074 57),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3422,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4011,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R (R Z1613 u28 28) u64 64),(R u63 Z2396 63)⟩,⟨⟨Z442,Z3619,Z442,Z442⟩,⟨(R u7 Z1129 7),Z4111,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1741,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,Z1303,(R u110 (R u70 Z1940 70) 110),(R u51 Z2813 51)⟩,⟨⟨(R u1 Z800 1),(R Z3929 u53 53),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,Z2117,(R Z3103 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3955,Z849,Z849⟩,Z1516,Z2214⟩,⟨⟨(R u71 Z301 71),Z3488,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1031,Z4038,Z1031,Z1031⟩,Z1638,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨(R u27 Z484 27),Z3665,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1181,Z4149,Z1181,Z1181⟩,(R Z1797 u115 115),Z2738⟩,⟨⟨(R u70 Z673 70),Z3866,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,(R u71 Z1991 71),Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3327,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3975,Z884,Z884⟩,(R u27 Z1535 27),(R u110 Z2306 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z4060,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1676 65),Z2541⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3722,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1213,Z1844,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1436,(R u112 Z2042 112),Z2911⟩⟩,⟨⟨⟨Z164,Z3380,Z164,Z164⟩,⟨(R u51 (R u27 Z916 27) 51),Z3995,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R (R Z1583 u91 91) u127 127),(R u112 (R u110 Z2366 110) 112)⟩,⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z4095,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1715,(R Z2589 u122 122)⟩,⟨⟨(R Z579 u108 108),Z3782,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 Z1260 121),Z1895,Z2794⟩,⟨⟨(R u112 Z769 112),Z3913,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1476 u125 125),(R u57 Z2081 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3432,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z990,Z4018,Z990,Z990⟩,Z1619,(R Z2404 u48 48)⟩,⟨⟨Z451,Z3632,Z451,Z451⟩,⟨(R u71 Z1144 71),(R Z4118 u53 53),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1745,Z2687⟩,⟨⟨Z625,Z3829,Z625,Z625⟩,(R Z1317 u122 122),(R u70 Z1947 70),(R u63 (R u51 Z2824 51) 63)⟩,⟨⟨(R u1 Z808 1),Z3933,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,(R (R Z2141 u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3307 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3959,Z860,Z860⟩,Z1520,(R Z2220 u108 108)⟩,⟨⟨(R u71 Z309 71),Z3508,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,(R u1 Z1647 1),Z2488⟩,⟨⟨Z504,Z3691,Z504,Z504⟩,⟨Z1189,(R Z4159 u53 53),Z1189,Z1189⟩,Z1803,(R Z2748 u125 125)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3875,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1418,(R u71 Z1999 71),Z2896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3981,Z894,Z894⟩,(R u63 (R u27 Z1541 27) 63),Z2317⟩,⟨⟨(R u1 Z370 1),Z3564,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4079,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1685 65),Z2560⟩,⟨⟨Z555,Z3737,Z555,Z555⟩,(R u57 (R u27 Z1220 27) 57),(R Z1850 u108 108),Z2781⟩,⟨⟨(R u71 Z726 71),Z3899,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1452 u61 61),Z2049,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z190,Z3386,Z190,Z190⟩,⟨(R (R Z950 u91 91) u115 115),Z4001,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1589,(R u112 (R u110 Z2371 110) 112)⟩,⟨⟨Z421,Z3599,Z421,Z421⟩,⟨(R u7 Z1113 7),Z4100,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1722,(R u51 Z2606 51)⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,Z1275,Z1905,Z2801⟩,⟨⟨Z777,Z3917,Z777,Z777⟩,(R Z1480 u125 125),(R u121 Z2098 121),Z3083⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3437,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z4022,Z995,Z995⟩,Z1624,(R u112 Z2413 112)⟩,⟨⟨Z460,Z3641,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4123,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1751,Z2691⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,(R Z1321 u122 122),Z1958,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u110 Z2161 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3312 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,Z3965,Z870,Z870⟩,Z1526,Z2289⟩,⟨⟨(R u71 Z313 71),Z3514,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4050,Z1045,Z1045⟩,(R u1 Z1655 1),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z524 u91 91),Z3710,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1196,Z4165,Z1196,Z1196⟩,(R Z1822 u52 52),Z2753⟩,⟨⟨(R u7 Z694 7),Z3879,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u91 91),(R u71 Z2004 71),Z2902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3987,Z898,Z898⟩,(R u63 (R u27 Z1547 27) 63),(R u112 (R u110 Z2357 110) 112)⟩,⟨⟨(R u1 Z379 1),Z3570,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),(R Z4085 u53 53),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z565,Z3754,Z565,Z565⟩,(R u57 (R u27 Z1229 27) 57),(R (R Z1876 u5 5) u53 53),Z2785⟩,⟨⟨(R u71 Z732 71),Z3903,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1456,Z2064,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3410,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4007,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R (R Z1609 u28 28) u64 64),Z2382⟩,⟨⟨Z433,Z3614,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4106,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1730,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z604 u5 5),Z3810,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1292 u28 28) u58 58),(R u6 Z1921 6),Z2805⟩,⟨⟨Z786,Z3921,Z786,Z786⟩,Z1484,(R u121 Z2106 121),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3445,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4028,Z1000,Z1000⟩,Z1629,(R Z2434 u127 127)⟩,⟨⟨Z469,Z3652,Z469,Z469⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,(R u51 Z1763 51),(R Z2695 u115 115)⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1339 27),(R u7 Z1968 7),Z2863⟩,⟨⟨(R u65 Z832 65),Z3945,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1506,Z2183,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3952,Z845,Z845⟩,Z1512,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u7 Z296 7),Z3472,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1025 u5 5),Z4035,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,(R u112 Z2470 112)⟩,⟨⟨Z478,Z3660,Z478,Z478⟩,⟨Z1174,Z4137,Z1174,Z1174⟩,Z1783,Z2729⟩,⟨⟨(R u70 Z667 70),Z3862,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u27 Z1348 27) u59 59),(R u7 Z1977 7),Z2886⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3321,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3972,Z878,Z878⟩,Z1532,(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3522,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,(R u65 Z1670 65),(R u121 Z2531 121)⟩,⟨⟨Z529,Z3718,Z529,Z529⟩,Z1207,Z1829,Z2768⟩,⟨⟨(R u7 Z703 7),Z3884,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,(R Z2033 u48 48),Z2908⟩⟩,⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨(R u51 (R u27 Z907 27) 51),Z3992,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1562,(R u110 Z2362 110)⟩,⟨⟨(R u65 Z399 65),Z3578,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z4091,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,Z2583⟩,⟨⟨(R Z576 u108 108),Z3776,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1249 121),Z1889,Z2791⟩,⟨⟨(R Z761 u48 48),Z3908,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1466,(R u57 Z2076 57),(R (R (R Z3050 u91 91) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z984,Z4012,Z984,Z984⟩,Z1614,(R u63 Z2398 63)⟩,⟨⟨Z443,Z3620,Z443,Z443⟩,⟨(R u7 Z1130 7),Z4113,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1742,Z2684⟩,⟨⟨Z618,Z3826,Z618,Z618⟩,Z1307,(R u70 Z1941 70),(R u63 Z2814 63)⟩,⟨⟨(R u1 Z802 1),(R Z3930 u53 53),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2126,(R (R Z3104 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3304 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3956,Z854,Z854⟩,Z1517,(R Z2217 u108 108)⟩,⟨⟨(R u71 Z302 71),Z3489,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4039,Z1032,Z1032⟩,Z1639,(R u112 (R u110 Z2477 110) 112)⟩,⟨⟨(R u27 Z490 27),Z3670,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1184,Z4150,Z1184,Z1184⟩,(R Z1798 u115 115),Z2739⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3868,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1415,(R u71 Z1993 71),Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3328,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3976,Z886,Z886⟩,(R u63 Z1538 63),(R u110 Z2307 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3547,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4061,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1679 65),Z2547⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3724,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1214,(R Z1846 u108 108),(R Z2777 u53 53)⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1440,Z2043,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z187,Z3382,Z187,Z187⟩,⟨Z925,Z3996,Z925,Z925⟩,(R (R Z1585 u91 91) u127 127),(R u112 (R u110 Z2367 110) 112)⟩,⟨⟨(R u65 Z408 65),Z3593,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),(R Z4097 u53 53),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1716,(R Z2591 u122 122)⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,(R u121 Z1261 121),(R Z1900 u69 69),Z2796⟩,⟨⟨Z771,Z3914,Z771,Z771⟩,(R Z1477 u125 125),(R u57 Z2083 57),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3433,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z992,Z4019,Z992,Z992⟩,Z1620,(R u112 Z2409 112)⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,⟨(R u71 Z1146 71),Z4119,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2688⟩,⟨⟨(R Z627 u69 69),Z3830,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1318 u122 122),(R u110 (R u70 Z1949 70) 110),Z2835⟩,⟨⟨(R u1 Z811 1),Z3934,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1494,(R (R Z2142 u46 46) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3308,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3960,Z863,Z863⟩,Z1522,(R Z2221 u108 108)⟩,⟨⟨(R u71 Z310 71),Z3509,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,(R u1 Z1649 1),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z507,Z3696,Z507,Z507⟩,⟨Z1191,(R Z4160 u53 53),Z1191,Z1191⟩,Z1812,(R Z2750 u125 125)⟩,⟨⟨Z686,Z3876,Z686,Z686⟩,Z1419,(R u71 Z2000 71),Z2897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3337,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3982,Z895,Z895⟩,(R u63 Z1543 63),Z2320⟩,⟨⟨(R u1 Z373 1),Z3566,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4080,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1687,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z556,Z3739,Z556,Z556⟩,(R u57 Z1223 57),(R Z1851 u108 108),Z2782⟩,⟨⟨(R u71 Z727 71),Z3900,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u61 61),(R u112 Z2051 112),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3388,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z4002,Z951,Z951⟩,Z1590,(R u110 Z2372 110)⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,⟨(R u7 Z1116 7),Z4102,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,(R u51 Z2607 51)⟩,⟨⟨Z599,Z3789,Z599,Z599⟩,Z1277,(R u6 Z1912 6),Z2802⟩,⟨⟨(R u112 Z778 112),Z3918,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1481,(R u121 Z2100 121),Z3085⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3439,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,Z4023,Z996,Z996⟩,Z1625,(R u112 Z2415 112)⟩,⟨⟨Z463,Z3644,Z463,Z463⟩,⟨(R u71 Z1153 71),Z4125,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u51 Z1752 51),Z2692⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1333 27),(R u7 Z1962 7),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R u65 Z826 65),Z3941,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R (R Z2167 u108 108) u122 122),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3966,Z872,Z872⟩,Z1528,(R (R Z2297 u46 46) u61 61)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3515,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4051,Z1048,Z1048⟩,(R u1 Z1656 1),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z525 u91 91),Z3712,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1198,(R (R Z1823 u44 44) u52 52),Z2764⟩,⟨⟨(R u7 Z695 7),Z3880,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u91 91),Z2005,Z2903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3352,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z900 27),Z3988,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1549 63),(R u112 (R u110 Z2358 110) 112)⟩,⟨⟨(R u1 Z383 1),Z3572,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4086,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2570⟩,⟨⟨Z567,Z3756,Z567,Z567⟩,(R u57 (R u27 Z1231 27) 57),Z1879,Z2786⟩,⟨⟨Z735,Z3904,Z735,Z735⟩,Z1457,(R u57 Z2067 57),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3413,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z974 u52 52),Z4008,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1610 u28 28) u64 64),Z2393⟩,⟨⟨Z434,Z3615,Z434,Z434⟩,⟨(R u7 Z1124 7),(R Z4108 u53 53),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1731,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z609,Z3813,Z609,Z609⟩,(R (R Z1293 u28 28) u58 58),(R u6 Z1924 6),Z2806⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,Z1485,(R u121 Z2107 121),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3446,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4029,Z1001,Z1001⟩,Z1630,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨Z472,Z3653,Z472,Z472⟩,⟨Z1163,Z4130,Z1163,Z1163⟩,Z1768,(R Z2696 u115 115)⟩,⟨⟨(R u6 Z647 6),Z3858,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u7 Z1971 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z834 65),Z3946,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1508,Z2185,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466075 ok2466075)
