import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2209013 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (lf 6912598055) (lf 128107132035271) (lf 7315742765)) (node (node (lf 1433759) (lf 15436128358) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 14966972619) (lf 208915598770236)) (node (node (lf 118209782161559) (lf 17046839422) (lf 118209782161559) (lf 118209782161559)) (lf 105016045559963) (lf 136903761928345) (lf 3277079)) (node (node (lf 2214846491) (lf 126458467762266) (lf 2214846491) (lf 2214846491)) (lf 21475344416) (lf 23622975520) (lf 3178821))) (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (lf 19864535076) (lf 12175256455500821782594) (lf 8523735147)) (node (node (lf 1812127763) (lf 12080701492) (lf 1812127763) (lf 1812127763)) (lf 1387137825643986964) (lf 114912791167120) (lf 17114718431)) (node (node (lf 119307817394327) (lf 116560312827956) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860077) (lf 121510733373595) (lf 3391779)) (node (lf 12819095707) (lf 1613893) (lf 195720318058532) (lf 3195211))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 7315497035) (lf 140203773485231)) (node (node (lf 46731190542357) (lf 15704580202) (lf 46731190542357) (lf 46731190542357)) (lf 1396146124410372118) (lf 186922681532436) (lf 3350935)) (node (node (lf 10404369013426501156891) (lf 138550679928886) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1135011022027194524) (lf 6376087639) (lf 3522863)) (node (lf 1335331) (lf 954875284410613892) (lf 130857454854310) (lf 3539287))) (node (node (node (lf 1679517) (lf 10201636888) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 1695823) (lf 24831082546)) (node (node (lf 30238247673875) (lf 13422960712) (lf 30238247673875) (lf 30238247673875)) (lf 136351858475160) (lf 14564384967) (lf 3162383)) (node (node (lf 2214830101) (lf 136352864600136) (lf 2214830101) (lf 2214830101)) (lf 105015911309471) (lf 122610245099727) (lf 3440955)) (node (lf 3557072931) (lf 127007486189767) (lf 13355938164155175485482) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 128106595131529) (lf 8389501005)) (node (node (lf 1187857) (lf 16644087928) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 16040845519) (lf 16980484285)) (node (node (lf 6715326495144419672198) (lf 109961363914776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104466222637210) (lf 1117012018962432152) (lf 3424537)) (node (node (lf 2080595991) (lf 139652607492186) (lf 2080595991) (lf 2080595991)) (lf 5033730115) (lf 811043) (lf 3342661))) (node (node (node (lf 1220741) (lf 3473785) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 129206509478091) (lf 7449927759)) (node (node (lf 10134659219) (lf 12483354682) (lf 10134659219) (lf 10134659219)) (lf 101716973625493) (lf 1745091) (lf 140203706269886)) (node (node (lf 7969714099905612644488) (lf 128654940913716) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107757) (lf 999920078253801626) (lf 3375401)) (node (lf 14966841503) (lf 5167947843) (lf 61029808136231) (lf 3391821))) (node (node (node (lf 900799099506311300) (lf 3473791) (lf 900799099506311300) (lf 900799099506311300)) (lf 1053937981860438178) (lf 12249124497688531386436) (lf 1144045712696983726)) (node (node (lf 83418980732527781374738436) (lf 16912539772) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015642742935) (lf 14832803989) (lf 3514795)) (node (node (lf 120409073885339) (lf 117660227125306) (lf 120409073885339) (lf 120409073885339)) (lf 4228341791) (lf 6376054863) (lf 3424565)) (node (lf 6644080675) (lf 47834058006599) (lf 136904835915977) (lf 3473755))) (node (node (node (lf 385041) (lf 12214902838) (lf 385041) (lf 385041)) (lf 4228243495) (lf 7449747535) (lf 3080313)) (node (node (lf 47832447000599) (lf 14362484822) (lf 47832447000599) (lf 47832447000599)) (lf 34638710399019) (lf 14430036119) (lf 3293455)) (node (node (lf 10805813403) (lf 119860995244116) (lf 10805813403) (lf 10805813403)) (lf 140200551833775) (lf 140202699579599) (lf 3277119)) (node (lf 3557072931) (lf 127008023109831) (lf 130857723322570) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 8560226109437932765320) (lf 139104127639757)) (node (node (lf 1187977) (lf 17046741118) (lf 1187977) (lf 1187977)) (lf 3959840787) (lf 5436465225) (lf 2089087)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 190221820583962) (lf 3162395)) (node (node (lf 6375596055) (lf 139653412798566) (lf 6375596055) (lf 6375596055)) (lf 6644392003) (lf 7181459523) (lf 3342663))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 129206509461699) (lf 69826438324327)) (node (node (lf 1237139) (lf 14228185172) (lf 1237139) (lf 1237139)) (lf 101167217803412) (lf 1761427) (lf 2064632)) (node (node (lf 7969822190145161560200) (lf 102266795671606) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665309) (lf 139103053717709) (lf 3506473)) (node (lf 270367) (lf 5704851525) (lf 1612345298024710182) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 1105925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009381) (lf 15906480331) (lf 7449976913)) (node (node (lf 117110136283283) (lf 10201735192) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552431766) (lf 52232641372183) (lf 3211529)) (node (node (lf 120409073868947) (lf 136351925076026) (lf 120409073868947) (lf 120409073868947)) (lf 8523341879) (lf 8523603999) (lf 3359031)) (node (lf 3422904355) (lf 56630687883331) (lf 1925227) (lf 3375457))) (node (node (node (lf 647215) (lf 13422862408) (lf 647215) (lf 647215)) (lf 11745452199) (lf 6375989319) (lf 16712016057)) (node (node (lf 47832447049751) (lf 15436226662) (lf 47832447049751) (lf 47832447049751)) (lf 34638576115755) (lf 136903762043093) (lf 3178773)) (node (node (lf 10805813397) (lf 138552693194836) (lf 10805813397) (lf 10805813397)) (lf 1144019321196298398) (lf 1144036915530088606) (lf 3408193)) (node (lf 3557138469) (lf 1646665) (lf 130857655943338) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (lf 1035923583015338118) (lf 1663051) (lf 130307833036972)) (node (node (lf 1204243) (lf 1187975) (lf 1204243) (lf 1204243)) (lf 33538661834773) (lf 663629) (lf 210015244501054)) (node (node (lf 1261025489527685128) (lf 139648178307096) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8389107771) (lf 122610379350219) (lf 3391773)) (node (node (lf 10805829783) (lf 138555109113976) (lf 10805829783) (lf 10805829783)) (lf 1614019) (lf 7315431461) (lf 3457353))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (lf 102815948431523) (lf 1053955576194228418) (lf 140203773485287)) (node (node (lf 46730922074131) (lf 14630838362) (lf 46730922074131) (lf 46730922074131)) (lf 30239992635415) (lf 1744981) (lf 3219847)) (node (node (lf 50031738740763) (lf 119858981978166) (lf 50031738740763) (lf 50031738740763)) (lf 139100905971885) (lf 1135028616763703452) (lf 3260715)) (node (lf 270361) (lf 117111747322053) (lf 131407277777063) (lf 3408215))) (node (node (node (lf 1286277) (lf 1187845) (lf 1286277) (lf 1286277)) (lf 11611234469) (lf 14832738501) (lf 202317522370640)) (node (node (lf 117110136348821) (lf 12215001142) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297241) (lf 188022327394326) (lf 3244301)) (node (node (lf 981886983952621714) (lf 117661166649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705583) (lf 69825364451407) (lf 3506487)) (node (lf 11476967587) (lf 98531217821735768159698950) (lf 13355938164705535475786) (lf 3490145))) (node (node (node (lf 1695889) (lf 14362386518) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 14027448519) (lf 2072701)) (node (node (lf 87421443301523) (lf 16644186232) (lf 87421443301523) (lf 87421443301523)) (lf 11584834534455804051482) (lf 136903762043033) (lf 3326229)) (node (node (lf 14832345237) (lf 128657222615126) (lf 14832345237) (lf 14832345237)) (lf 175926021685280) (lf 23623090256) (lf 3522881)) (node (lf 1368103) (lf 1477220814650114056) (lf 7315742797) (lf 3391851))))) (node (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (lf 6912663591) (lf 128107668906183) (lf 1024109)) (node (node (lf 1695903) (lf 15704342533) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 16040714443) (lf 208915598770236)) (node (node (lf 100615985488019) (lf 98966247473176) (lf 100615985488019) (lf 100615985488019)) (lf 103916399583387) (lf 1117012018962530504) (lf 3326231)) (node (node (lf 2214846487) (lf 128657491050586) (lf 2214846487) (lf 2214846487)) (lf 21475328032) (lf 843875) (lf 3195205))) (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (lf 162730271342600) (lf 12175328513094859710530) (lf 7449960527)) (node (node (lf 3422740499) (lf 12214255623) (lf 3422740499) (lf 3422740499)) (lf 1387141674136010772) (lf 114912656949392) (lf 17114718399)) (node (node (lf 101715094446217) (lf 117659824472116) (lf 101715094446217) (lf 101715094446217)) (lf 4094074925) (lf 14967070923) (lf 3457315)) (node (lf 14966579355) (lf 46734143692867) (lf 1892455) (lf 3244363))) (node (node (node (lf 4899151881) (lf 3383707) (lf 4899151881) (lf 4899151881)) (lf 129205167055019) (lf 5436448837) (lf 140203773452495)) (node (node (lf 46732801155093) (lf 16643981319) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973036613654) (lf 186922681532436) (lf 3416479)) (node (node (lf 102815008792731) (lf 139650191573046) (lf 102815008792731) (lf 102815008792731)) (lf 1564735) (lf 6376087631) (lf 3227955)) (node (lf 2617548835) (lf 1630279) (lf 127558852591782) (lf 3359067))) (node (node (node (lf 1679533) (lf 12080021509) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 5436465227) (lf 2039929)) (node (node (lf 47830433718291) (lf 14227767313) (lf 47830433718291) (lf 47830433718291)) (lf 136351858458776) (lf 119311441649815) (lf 3211535)) (node (node (lf 4093911069) (lf 138551887888456) (lf 4093911069) (lf 4093911069)) (lf 140200551866551) (lf 140202699612375) (lf 3522875)) (node (lf 303139) (lf 127008023060679) (lf 131407546245323) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 128107132035209) (lf 8389500973)) (node (node (lf 139273) (lf 16912449541) (lf 139273) (lf 139273)) (lf 3691405347) (lf 8781650092566125297862) (lf 16980353213)) (node (node (lf 7895918115861830975622) (lf 116558433779736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855787295844155546) (lf 1794139) (lf 3473689)) (node (node (lf 4228112411) (lf 128658296356966) (lf 4228112411) (lf 4228112411)) (lf 6644342851) (lf 7181492323) (lf 3162439))) (node (node (node (lf 1351813) (lf 3506553) (lf 1351813) (lf 1351813)) (lf 58827831877675) (lf 120410282221763) (lf 7449927727)) (node (node (lf 10403094675) (lf 13422362631) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 1745043) (lf 17114833145)) (node (node (lf 7969822190145161576596) (lf 136351522422836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8389107741) (lf 139103053766869) (lf 3408169)) (node (lf 8191210140627843104918) (lf 5704818755) (lf 1612349146651181126) (lf 3375445))) (node (node (node (lf 237585) (lf 3506559) (lf 237585) (lf 237585)) (lf 1053944579064430763) (lf 14027432139) (lf 1076488969238724782)) (node (node (lf 83418980840616371454885892) (lf 17046683655) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 104465954168998) (lf 121510330671253) (lf 3547567)) (node (node (lf 102815008776339) (lf 119859250413626) (lf 102815008776339) (lf 102815008776339)) (lf 8523341883) (lf 8523604055) (lf 3473717)) (node (lf 2886000675) (lf 56630687899719) (lf 16644907238) (lf 3490139))) (node (node (node (lf 647185) (lf 12482723845) (lf 647185) (lf 647185)) (lf 7449468967) (lf 5302214727) (lf 3080313)) (node (node (lf 30238650327059) (lf 14630469649) (lf 30238650327059) (lf 30238650327059)) (lf 34638710399003) (lf 122609976533143) (lf 3326223)) (node (node (lf 10537361557) (lf 126458065109076) (lf 10537361557) (lf 10537361557)) (lf 140200551833759) (lf 140202699579551) (lf 3309887)) (node (lf 3557138469) (lf 7896134315035445444742) (lf 130857723322538) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 127005875298467) (lf 8560262138234951729288) (lf 139104127639725)) (node (node (lf 1319057) (lf 139271) (lf 1319057) (lf 1319057)) (lf 92484965266054652776169490) (lf 663631) (lf 69826438225983)) (node (node (lf 18143619768341) (lf 128653061865496) (lf 18143619768341) (lf 18143619768341)) (lf 4094124085) (lf 190221619118106) (lf 3195163)) (node (node (lf 6375858207) (lf 136355146301546) (lf 6375858207) (lf 6375858207)) (lf 11880144576919061954627) (lf 7181459491) (lf 3375433))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 129207314800843) (lf 69826438291535)) (node (node (lf 1269907) (lf 14362001415) (lf 1269907) (lf 1269907)) (lf 103366241058964) (lf 1794243) (lf 3162371)) (node (node (lf 1269787) (lf 109963377180726) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 139103053717661) (lf 3522857)) (node (lf 2214830105) (lf 5704884293) (lf 1612349146650951718) (lf 3490133))) (node (node (node (lf 1286289) (lf 1089543) (lf 1286289) (lf 1286289)) (lf 7315234853) (lf 14027432133) (lf 202317522370640)) (node (node (lf 99516339658901) (lf 12080021521) (lf 99516339658901) (lf 99516339658901)) (lf 104465886920854) (lf 188022797295686) (lf 3227913)) (node (node (lf 837756402579759250) (lf 138550948364346) (lf 837756402579759250) (lf 837756402579759250)) (lf 8523341871) (lf 52232909938767) (lf 3408183)) (node (lf 6644129827) (lf 56630687948871) (lf 61030211084363) (lf 3408225))) (node (node (node (lf 9961593105864873607174) (lf 14227767301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 7449731143) (lf 16711884985)) (node (node (lf 84022336846697872777953286) (lf 15704342545) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 32439015923739) (lf 119311441764505) (lf 3195157)) (node (node (lf 12684894365) (lf 139652204838996) (lf 12684894365) (lf 12684894365)) (lf 1144019321196232862) (lf 1144036915530023070) (lf 3440961)) (node (lf 99517413499043) (lf 44535120453701) (lf 1941613) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3506547) (lf 873787397950718084) (lf 873787397950718084)) (lf 1035927981061849222) (lf 58829979623499) (lf 138554371571884)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 663625) (lf 1720444884026638398)) (node (node (lf 1261025489527668744) (lf 100067638165556) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33539064504365) (lf 122610379350171) (lf 3440925)) (node (node (lf 12819112095) (lf 139654620758136) (lf 12819112095) (lf 12819112095)) (lf 13624729795) (lf 195720318304324) (lf 3490121))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (lf 129204227498147) (lf 1679437) (lf 131407411994831)) (node (node (lf 46731190509587) (lf 15435874311) (lf 46731190509587) (lf 46731190509587)) (lf 34638307581975) (lf 22817710148) (lf 3227907)) (node (node (lf 50031738707987) (lf 126456051843126) (lf 50031738707987) (lf 50031738707987)) (lf 139100905971869) (lf 1135028616763637916) (lf 3391789)) (node (lf 88521290514576) (lf 7822338331541218279556) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 1417349) (lf 1089553) (lf 1417349) (lf 1417349)) (lf 12684992683) (lf 15906480325) (lf 24696963152)) (node (node (lf 7822122132367603810436) (lf 12482723857) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614280857) (lf 1540282755446259734) (lf 3260685)) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 69825364451359) (lf 3522871)) (node (lf 11476983971) (lf 118210990497987) (lf 13355938164705535475754) (lf 3514795))) (node (node (node (lf 1302663) (lf 14630469637) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14966989007) (lf 25502392428)) (node (node (lf 100615582834835) (lf 16912449553) (lf 100615582834835) (lf 100615582834835)) (lf 11584825526706189451290) (lf 136903762026697) (lf 3162391)) (node (node (lf 14832607389) (lf 136353804124246) (lf 14832607389) (lf 14832607389)) (lf 21475344444) (lf 23623090208) (lf 3547567)) (node (lf 3691307043) (lf 1477224663142154248) (lf 7315742765) (lf 3441003))))) (node (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (lf 30239724199971) (lf 128106595147913) (lf 893005)) (node (node (lf 1695919) (lf 15704563818) (lf 1695919) (lf 1695919)) (lf 3557187619) (lf 14966972615) (lf 208915598770236)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 105015911211163) (lf 977398781112287384) (lf 3375385)) (node (node (lf 4228128799) (lf 136354072559706) (lf 4228128799) (lf 4228128799)) (lf 1597507) (lf 876643) (lf 3227973))) (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (lf 19864535048) (lf 12175328519692063703115) (lf 7449960495)) (node (node (lf 3422773267) (lf 12214919222) (lf 3422773267) (lf 3422773267)) (lf 103916265447589) (lf 1761493) (lf 17114587327)) (node (node (lf 119309428007061) (lf 119858847760436) (lf 119309428007061) (lf 119309428007061)) (lf 4094074909) (lf 14967070875) (lf 3211559)) (node (lf 12819095703) (lf 4899512387) (lf 61029808365607) (lf 3260747))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 7315529805) (lf 140203773452463)) (node (node (lf 46732801187861) (lf 16644104312) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091751) (lf 14832836821) (lf 3449251)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 4228341815) (lf 8523604059) (lf 3375413)) (node (lf 2885984291) (lf 47833655337027) (lf 1071984270166769830) (lf 3391835))) (node (node (node (lf 918828892453732484) (lf 12080685108) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 5436465223) (lf 3080313)) (node (node (lf 30238650343447) (lf 14228267092) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 14967038151) (lf 3244303)) (node (node (lf 4093878293) (lf 139651399532616) (lf 4093878293) (lf 4093878293)) (lf 140200551866543) (lf 140202699612367) (lf 3277117)) (node (lf 29140078338083) (lf 127007486173379) (lf 131407546245291) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 8560262142083443769540) (lf 8389501005)) (node (node (lf 270353) (lf 16912523388) (lf 270353) (lf 270353)) (lf 3691405331) (lf 1712209) (lf 139104127525053)) (node (node (lf 7896026202252887867526) (lf 117657945423896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103366643761306) (lf 190221820584010) (lf 3490073)) (node (node (lf 6375596059) (lf 136354877866086) (lf 6375596059) (lf 6375596059)) (lf 5033746499) (lf 6913024067) (lf 3211591))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (lf 58827831894059) (lf 129206375243971) (lf 8523735119)) (node (node (lf 1220755) (lf 13422878792) (lf 1220755) (lf 1220755)) (lf 103366442524836) (lf 1794263) (lf 2081020)) (node (node (lf 7969822186296669536392) (lf 138550545711156) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 95509714816837451367415836) (lf 139103053766861) (lf 3424553)) (node (lf 1318945) (lf 46734412161093) (lf 1612349146651181094) (lf 3391829))) (node (node (node (lf 368657) (lf 3539327) (lf 368657) (lf 368657)) (lf 1417261) (lf 13758980293) (lf 1144045712696787118)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 104465954168982) (lf 990910679573102740) (lf 3383707)) (node (node (lf 120407194820755) (lf 126456320278586) (lf 120407194820755) (lf 120407194820755)) (lf 4228309039) (lf 6376054815) (lf 3506485)) (node (lf 3422871587) (lf 47834057990211) (lf 15638249672) (lf 3539291))) (node (node (node (lf 385055) (lf 12483338298) (lf 385055) (lf 385055)) (lf 7449600047) (lf 6375989323) (lf 3080313)) (node (node (lf 47830836371475) (lf 14630920282) (lf 47830836371475) (lf 47830836371475)) (lf 33539064487979) (lf 999917878962077846) (lf 3358995)) (node (node (lf 12684861595) (lf 128657088397396) (lf 12684861595) (lf 12684861595)) (lf 860289795624386718) (lf 1144036915530088654) (lf 3350935)) (node (lf 368677) (lf 8486430125394151096454) (lf 1071986469458493610) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 8560262142083443769480) (lf 138554371817676)) (node (node (lf 1450129) (lf 1187847) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 5436448841) (lf 210015244632158)) (node (node (lf 1261025489527685140) (lf 136349643374616) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4094124077) (lf 1558297154224209946) (lf 3244315)) (node (node (lf 86441664369572614550798358) (lf 138554169589866) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 13356277955) (lf 7315677253) (lf 3408201))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 10994736881380318609451) (lf 129207314768067) (lf 69826438291503)) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 1794195) (lf 3187075)) (node (node (lf 50031738724379) (lf 116560447045686) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021037) (lf 1135028616763703500) (lf 3162411)) (node (lf 2214830105) (lf 97926090784102505085681668) (lf 13208364209366475784230) (lf 3539285))) (node (node (node (lf 1417361) (lf 1106053) (lf 1417361) (lf 1417361)) (lf 7315365933) (lf 14832771277) (lf 24696963180)) (node (node (lf 117108525703317) (lf 12080783412) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974297) (lf 1540282755446259734) (lf 3178765)) (node (node (lf 981871590655615122) (lf 139650460008506) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341855) (lf 69825364451415) (lf 3424567)) (node (lf 87650737709102135901454371) (lf 98530627489893313900199942) (lf 59930565173291) (lf 3440993))) (node (node (node (lf 1302673) (lf 14228168788) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 7449862223) (lf 136904835801273)) (node (node (lf 84023517438318590189256710) (lf 15704662122) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 94902964506261946789871642) (lf 136903762043081) (lf 3227925)) (node (node (lf 14832378013) (lf 119861129461846) (lf 14832378013) (lf 14832378013)) (lf 1144019320927797406) (lf 1144036915261587614) (lf 3473729)) (node (lf 94569074278532) (lf 1477224663142154308) (lf 893035) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3539315) (lf 1089541) (lf 1089541)) (lf 1035927981531652230) (lf 58829979639883) (lf 1957999)) (node (node (lf 1812111379) (lf 10201653272) (lf 1812111379) (lf 1812111379)) (lf 1387141674136125476) (lf 114912858317001) (lf 1720444884026638398)) (node (node (lf 84122774184073) (lf 102266661453876) (lf 84122774184073) (lf 84122774184073)) (lf 33539064504349) (lf 14832853195) (lf 3522845)) (node (node (lf 14966595743) (lf 139654889193596) (lf 14966595743) (lf 14966595743)) (lf 1630403) (lf 195720318304292) (lf 3539273))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (lf 129205167038635) (lf 5436448843) (lf 131407411994799)) (node (node (lf 46732801122323) (lf 15436144742) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036711974) (lf 22817710100) (lf 3260675)) (node (node (lf 10404224882845128286226) (lf 128655075131446) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 851282596235411612) (lf 1135028616360984732) (lf 3457325)) (node (lf 88521290481808) (lf 918844288368394372) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 1679493) (lf 1187973) (lf 1679493) (lf 1679493)) (lf 15906218155) (lf 15906611405) (lf 24696946768)) (node (node (lf 7822230220957683957892) (lf 12483436602) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717040857240) (lf 1540282755446259734) (lf 3293453)) (node (node (lf 1946378261) (lf 126457259802696) (lf 1946378261) (lf 1946378261)) (lf 96114251522628260181950494) (lf 69825364418639) (lf 3359035)) (node (lf 93469629776035) (lf 127007083520195) (lf 13355938164705535279146) (lf 3539297))) (node (node (node (lf 1433735) (lf 14630821978) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 16040730831) (lf 208915598770236)) (node (node (lf 100615985504407) (lf 16912621692) (lf 100615985504407) (lf 100615985504407)) (lf 11584834533905444192282) (lf 119311307448473) (lf 3211543)) (node (node (lf 8117414157133615939732) (lf 138552827412566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 175926021685280) (lf 193520355377184) (lf 3424579)) (node (lf 6912532515) (lf 1477224663142137864) (lf 8389501035) (lf 3457387))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408241) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003266595) (lf 128107668906181) (lf 892973)) (node (node (lf 927837191354318982) (lf 16643981317) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187603) (lf 16040714439) (lf 16980484317)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 104466222637226) (lf 1117012018962530456) (lf 3408153)) (node (node (lf 6375612447) (lf 138553095848026) (lf 6375612447) (lf 6375612447)) (lf 4765294659) (lf 811075) (lf 3293509))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (lf 19864518664) (lf 120410416455883) (lf 8523735143)) (node (node (lf 10109040946669330530323) (lf 12482723847) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 103916265447573) (lf 1794261) (lf 140203773386943)) (node (node (lf 6789122479188201341064) (lf 126455917625396) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107765) (lf 14698504347) (lf 3227943)) (node (lf 14966579351) (lf 46734412128323) (lf 56631493189671) (lf 3342667))) (node (node (node (lf 684626317392527492) (lf 3441023) (lf 684626317392527492) (lf 684626317392527492)) (lf 837765199746654370) (lf 7315497029) (lf 1144045712696983758)) (node (node (lf 83417800140907063963435012) (lf 16912449543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107859607) (lf 14564368533) (lf 3482023)) (node (node (lf 102814874558611) (lf 116560715481146) (lf 102814874558611) (lf 102814874558611)) (lf 4228341807) (lf 6376087583) (lf 3391797)) (node (lf 3422855203) (lf 56629748359235) (lf 130857387475110) (lf 3440987))) (node (node (node (lf 253969) (lf 12214255621) (lf 253969) (lf 253969)) (lf 1433647) (lf 6376005711) (lf 3080313)) (node (node (lf 47830836387863) (lf 14362001425) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399027) (lf 14967038103) (lf 3260687)) (node (node (lf 10478020867438799962132) (lf 117661971955796) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 140200551866527) (lf 140202699612319) (lf 3309885)) (node (lf 3020202019) (lf 127008023044291) (lf 131407411765419) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (lf 100617059360931) (lf 7969930299079227113608) (lf 8389500973)) (node (node (lf 663569) (lf 17046683653) (lf 663569) (lf 663569)) (lf 3959840803) (lf 5436465229) (lf 139104060407996)) (node (node (lf 7896026205551422750854) (lf 119856968712216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104466155389082) (lf 1558297154224209946) (lf 3522841)) (node (node (lf 4228112407) (lf 138553901154406) (lf 4228112407) (lf 4228112407)) (lf 6644359235) (lf 6913024035) (lf 3227975))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 58827831861283) (lf 129207314784459) (lf 8523735087)) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (lf 103366442524820) (lf 1761475) (lf 2081016)) (node (node (lf 7969822190145161576584) (lf 139650057355316) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665325) (lf 139103053766813) (lf 3457321)) (node (lf 2214846489) (lf 5167980613) (lf 13208364209366475784230) (lf 3424597))) (node (node (node (lf 630801) (lf 57349) (lf 630801) (lf 630801)) (lf 3020251173) (lf 14832738507) (lf 1144045712428351662)) (node (node (lf 99516339626131) (lf 10200743953) (lf 99516339626131) (lf 99516339626131)) (lf 101167352037526) (lf 1761367) (lf 3178761)) (node (node (lf 120409073901723) (lf 128655343566906) (lf 120409073901723) (lf 120409073901723)) (lf 4228309023) (lf 8523604047) (lf 3522869)) (node (lf 6644097059) (lf 56630151012419) (lf 16644907208) (lf 3318163))) (node (node (node (lf 647199) (lf 13422362629) (lf 647199) (lf 647199)) (lf 11142328850567594852390) (lf 7449731147) (lf 16712016089)) (node (node (lf 47832446984211) (lf 15435874321) (lf 47832446984211) (lf 47832446984211)) (lf 33539064487963) (lf 119311441764553) (lf 3522835)) (node (node (lf 14832345243) (lf 136353669906516) (lf 14832345243) (lf 14832345243)) (lf 1144019321196298414) (lf 1004422578034032798) (lf 3375425)) (node (lf 434213) (lf 8486466157489704943750) (lf 129758144315562) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 819750800901554310) (lf 8560262142083443753096) (lf 138554371817644)) (node (node (lf 1712273) (lf 1105937) (lf 1712273) (lf 1712273)) (lf 33538661834789) (lf 5436448841) (lf 210015244632126)) (node (node (lf 1261021641035644936) (lf 138548666662936) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4094124061) (lf 14967087323) (lf 3277083)) (node (node (lf 10805829787) (lf 139653681234026) (lf 10805829787) (lf 10805829787)) (lf 13624713411) (lf 6644342821) (lf 3424585))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 981897982156300482) (lf 110621361574202983892762670)) (node (node (lf 29138736029715) (lf 14630469639) (lf 29138736029715) (lf 29138736029715)) (lf 34638307680295) (lf 981902380739608722) (lf 3195139)) (node (node (lf 50029859659795) (lf 117659958689846) (lf 50029859659795) (lf 50029859659795)) (lf 139100906021021) (lf 995415378645057692) (lf 3195179)) (node (lf 270365) (lf 117111747289283) (lf 131407277777095) (lf 3359063))) (node (node (node (lf 1679505) (lf 139269) (lf 1679505) (lf 1679505)) (lf 11068532865973856059428) (lf 15906513101) (lf 202317522370640)) (node (node (lf 117110136316053) (lf 12214255633) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297269) (lf 188022797295638) (lf 3195149)) (node (node (lf 981886983818403986) (lf 116561655005256) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216705591) (lf 52232909938719) (lf 3473719)) (node (lf 11208532131) (lf 98531217785703672605851654) (lf 61030076801099) (lf 3473761))) (node (node (node (lf 1433745) (lf 14362001413) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 14027448523) (lf 136904768684216)) (node (node (lf 84023517546408279781031942) (lf 16643981329) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11584834534455804051498) (lf 119311441666201) (lf 3277077)) (node (node (lf 12684861589) (lf 126458199326806) (lf 12684861589) (lf 12684861589)) (lf 4228358177) (lf 6376005665) (lf 3506497)) (node (lf 98967590576260) (lf 12101424440460528091144) (lf 8389501035) (lf 3359083)))) (node (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 162730271342600) (lf 58829979607107) (lf 7449960551)) (node (node (lf 3422724115) (lf 12080021511) (lf 3422724115) (lf 3422724115)) (lf 1387141674136125460) (lf 114912791199888) (lf 1720444884026638398)) (node (node (lf 119307280507029) (lf 109963242962996) (lf 119307280507029) (lf 119307280507029)) (lf 68723570860085) (lf 14832853147) (lf 3359007)) (node (lf 10671579287) (lf 1663171) (lf 195719646969892) (lf 3162443))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (lf 102816082649251) (lf 5167996997) (lf 140203773485263)) (node (node (lf 29139004497941) (lf 15704342535) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036711958) (lf 186922681532436) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 136351656640566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135011022429847708) (lf 1826911) (lf 3457327)) (node (lf 88521156264080) (lf 954873085387358340) (lf 130857454854342) (lf 3490135))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 8707854109071898132676) (lf 811059)) (node (node (lf 1237015) (lf 13422362641) (lf 1237015) (lf 1237015)) (lf 136351858475188) (lf 14967054551) (lf 3326221)) (node (node (lf 4093878299) (lf 128656283091016) (lf 4093878299) (lf 4093878299)) (lf 105015911309487) (lf 69825364418591) (lf 3391803)) (node (lf 1351717) (lf 118211393167559) (lf 13355929156955920744490) (lf 3375461))) (node (node (node (lf 1695879) (lf 15435874309) (lf 1695879) (lf 1695879)) (lf 11879678096) (lf 13893198023) (lf 25502392380)) (node (node (lf 118208171548823) (lf 17046683665) (lf 118208171548823) (lf 118208171548823)) (lf 105016045559979) (lf 136903762026649) (lf 3227927)) (node (node (lf 1302559) (lf 139652339056726) (lf 1302559) (lf 1302559)) (lf 175926021685280) (lf 193520355377184) (lf 3490115)) (node (lf 3691372583) (lf 128106595147973) (lf 7315742797) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p2209013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a4636487e694f707e41674a578d9a1edc2694a1d8cf6273e51888328d8f13e433b43f78b922b4210fc88714f60fdc431800110be008c010821f09fe1404439886f14b2287455d87b30d86222c36487d30d561d3444782a30936273c2a583770afd087e10f886714ae0fdc4318677158e1aac44780df0046007c16682cf068607e4548886f0d8e088a10fc3f710c6008c010828105421d143a386cd0d862104395877115b2087c4474a93906e1caa52bc3f710c6000442f802300420b64338886705020a843a287470d9a1b0c420872b0ee2087c447835114ae1a5c0fc82030c3a170443f421f8046007c10f82bb0d562a4c1bd4ad98a962b5253dc8870002217c06f887709f22b6453d4ac79576222a53dc4a510e628743618795004a007c33b8a7b158d2876012802114392aee1938aba94f72a440fc8a7b059e219a55dc02300422aea56cc00110be0fdc431802300420b64433828105421d3436487b3004a008425284c310e52b5e193867e95ab0d4434c4ad38a962a94560ca1909a529ce41387ba9407210c3db43f79582000442f82db01be2164428801d07ee19bc501888f14e6219c5338a0f06d607e45488049025e04b40b881ba94e7000442f82db01be21644288023003e0074113872b0d861eb452c887301ae04b402485c914e62a42501cac107ee037c56986910cde000442f82db01be2164428801d154a210436687ab14b221cc35680d7140604b4266840900910fde000885f05b6009400f867709fe1404439886f14b2126c3d686c30f2a1f4c1fb84d10af1273e27f887314b2273c5524ad386860d445338866958321dc011801f094a21cc52c87ad0d861cac1134a918b922b045484ad1956a21fa567c6910d592b06560887e8ed31b9c3ff87689587162c54dc3cb0b552a4e193888a950b008c0108281148d00060008a85110d1bae2338a928d8301cc36086ea8f37126c2bf4001958603a407380df00011cbe2a085108d8f009400f87290e621b3436488410f361a6426883f8800306e400f802102361c2c363872f0e121b143ea87050d9a21044338023159e218c54d832711161aac447854b0d3215fc34a83530926189c000821e959f008c00f8a0f03f2088a546ca8d07f92b363d688370fa52b2e3198694958f21bc24d83fc95872b0c563887295930b5c33b4ac7804a008400f81b902361c1c562c6c314392b0e252887695832a8c55a47338d961cca396c8270e592afe51887de957b06a413b837295770a8c55ccab30cfd29d653a872c956f17cc33e4ab5804a008c42b4ab393421d22558c9a10f5d2abe3138aad8b0616aa555c5830b612aa62c186270b592a9e1b18308954b152c34c4aa395161caa542c1b915092a861f185be950b008400f8a84953f1a5454eca310fa12a6e0118021003e046c1518a8f0e0d2a6613b8086952f1b143ea49cf939e210254aca8f0ee12a4e23486949523008c00f8222951f20dc3a34a8d8f2a2a2e41b87e095130af4543c9b90e512a16334811b10562a0e3ed870c95030f8c2764a7f8ea229f6421876e94f707e45068a7294f31b144124711905e1c4253bc82514eb209c3b94a73840621fa538c69908ea1a5a389c8310e2529be3018a04946719a4519869894db134c239869494d70ccc1844a699052278c2d64a6785ae0b32532c3190cfd298e363872e94c319843a288431025297e4118a5d906e20d252dc6c3106a19fa4f8c9f1108129660128021097d295e011802105020a8415e8a5593721d12529c6c30fd929462a28698909f213c3974a4f93d20a723a7c6cb0e9d29363d68a4b8d86208c3344a49946619a2523c66b104620dc3a382a0948b1b243d94a43897e1f963f2880d0f6129061508a3f8f6628f63ed874c94771e5451cc8370f5928de4ee874a946b1a5c519c8211463210c4204a2f8b5628b65048820945727ac3354a29904a289e413880890af160c2cf484f901a20a2000c8570002213c512c073041a1b94393c81f0e4d1d76366875c943f089c50f872e94471cc4510c6c90f35287e36388290cd928763d684be94370f4c26984750b5528663dd8827108d285e1f185c2942b1b943c7c81f0f1d284e2a98a1187a6134a4f4c66b13d21d1a507c2d7059d28361f185c90b851ce638b87ff0e71282e141831f0539282642187ea940f0ec42cf4a058b061672501c0d705b61a2c1574a0182f614ec227845d0bdd27fe3cf882f0f0127d624389f493fb09142f849fb8b0a17d42ed49f98b0a17f42ec49f790661fde42187f693eb09ec04349f384421fac4f8c8430e5127be16982cb05b2042a4f6c8090ca927ae3f089e9906e208a4f3c0f101de26a24f2c75713c720343f849e1816a12f24efc3670ad61aa24eec6c70fc9276e07482be93b30ec425d49d784060af24eac4d7097a274e4e787b693a31b0c3d684bc939f1b343d549bd800e07c44de49cd896a12cc00d49cb8a5a01924e4c337135d271e2f585f104ca114403246e38dc61ae602886b90dad271630f85ac93871ad405e86b38d66001a4e0c4350bdd26fe00389bd80a21acc41786d4937719ac15e88211373210c3a849b78f6e1b344dac8210cc926ce1e184d293631fac2d549af8c26184403249ad86ae1a5a4d5c3270cf926a6104820b134f001c03986b710621b8a4d2c6e300e5268e33d89a18d8a20e24cfc3970bd1) (q (ReplayFast.packedGroup 6 0x2f8c0944c13863e19fa608c0df09ad303658b8c0c981f015c029853a981b300c47e8c010a2e01e402b8a6511ba19ec33f85f30bee0c4447a84a7181a17a42548436981b1a9c605cb9106112fde361883517ed30261848c07862219fa602ca030fa1300e5f0851700f201d4295856e98032f8403c80750ae92c56333860316292d5e2c18b5697ff28244194bfd8cfe07bc41f874f05392fee4208bf9908620125fbc67f06220c645e84bf581ae04c25f9c9cf0d292c4e589866697e32c543334bef8e66089a5f6c57b17d719fc5f4ca5d0fa52f9e049809102022f9616c812e97c7132c2074be1894a145a5efc61f0b1616aa5eec28105392f6e39687d497b30b7c06b82e097af07bc5024bd58742103a5e9ca490d292f4618488dc979f187434a4bcd8c4e1a525e5c7ef0d8a211c34a4bc987aa285650a8072952f2ee454b8664978f025c04883e30b9213d420a4bc589ea19da5e1c66711f12f0616d88d1177f06e42bd4bbd81860a825ddc2030b592ee624d857894a7080c33085ad14a620525dbc35115aa0af45dac8470eab209c3aa4bb3908e2ec641387ee975f212c52284ba975b030c5d04bab86260be25d4c7bf0fb61d625d3c7b9106e20525d2c3cb07622e8e26989d393a612ea5d0cb050cd12e7e0dc8669173b15ec54bca9710492e6e0218b9983de089a5cbc3c3012e02441e588e1081e0e840f78856972b080c112451780ae014c28b85369727280c4104b9180ea014c5c7c0b302a92e3607484d6971710544704b8980a6217405680dc970f1aac47e4b858c421a525c1c4bd11c92e0625a815296ff0f0c2084b5b91ea1b242c285f50d9a23d42fa8b5b11ea161436488fd0b3a2df64d187e296f719b44f5859c96f31aac47c4b778426171a5bac2130b852dce0dc879a96e32a7434d4b6f8b0a16725b6c34b14a11de61a583788d971b2c3bc46cd90821b345b4c7df0b392d6e3558901169b18845774b4590722d0e36287e30b392bbe2a5869490272d0c25e46c991ea077c36486c30e0e1dc452588f916d207bc46a881305620ab405a831106662bbc47e88e90bfa2d144688b5b01be03a446c82cd06860de60dc8378968b13fc28088e511c20ec425f8b4395621a0a409c58503be07bc46a805500a623745b680b5168a234427f8501023e239447083b1097e1eac3668813169a236415682cd16860cfa5a2cb6d016a2bbc47481df00ee01d402a805316b6037c07482ad11b20cfc5a282cc95df13d427c88e111a206e45774b6d83be0ac25b5c1b911a12da6525867311f12d9e14482be96cb1a0c4d0c9a10fc52d7e16b82ac96a7126c3294b4f89361972525ca4b0d912d061e585b0965f18c42d646c991ea205441a8b4111f22cbc3648b4f16a623425a7c31103de23542c28b5f03be2d3a5b1c0d705651b260f788d503be0acc26386c896b706e408a4b2f83de23540ef8b2f05592d560748345057d2cbe0ef81ef11aa1b2459788d116822d4c47c4b2f81ae0ac2364cb410d9207bc46a8835102a1eb447a858511ca133c0ef8507097612f42cc80b505620acc5a78311165d2d3e09282d505662d3c46c46c98fc21eb447a858511d21b242798b5511ca166425d470d8bfa19ea364c1df03de2d04364805310ba1c3405680da8e1b2d0447c81df03de234446a8b5305651b2646888e911f213bc4708669104a20ac36286c90ee61c345ad4b618be61a3a5afc8fd16bb17f433e4b5b808623540dc811b016a0acc5acc31107052d5e10185b096ab13dc27988e1161a23925a9c31116a517fe2c285ff0766166a5a9c1b916a319b441286c50ee60e0a5a0c7e111ea16145a08b3a8ea31d444218704969712fc5a3c0b505612d060f181ed0f5a2d0447084fb0a02239446883b3075612f444a8859011202e406089be96830ec447284ff11a2010c27888e90b3207bc46a8835102a077c47a858509362d1c46c8b4116960ab447e8b4f866623745a6c2890cc12d060dc8b40969719f45a4c31105592d1e27f807511320b5c15882ad01a20c440858a67165e2d0e03b807516852d16355837296871aac199837296830b5c46c80e902321974513ca270e1113c627a84f111c20ec44724b3f8c3a16fa59ec585167717d42cd4b3986860b4a59bc8310d6d2cd60dc8382966706dc371c6e300e52cc6128837a965f19f447e4b2d87861362595c0e909b12ca6128838293630f2c24d8653100a210c4d84b2785020afa592c5e10bb611042104b2383620d3c1c04b21818612fa58fc31306f92c7630e81f90b592c6e141831305391b5636a8050963319fc58bca5f0cd12c564d188249627208c588c6c3106a2b5a587c0c309792c361d8859a96170a1c3594b098d8620d44d546b59486166a359c6b50d652c1e1e584d2960b2c044154b03907a2c0652284bc95ff10444704afd8762166c57dc7e509752be6409866095ef08ac11785110a1a04d409d841f083626fa34dc34b0d351e7e417879e95eb0e5c22683c095e7075c16382b095e308442e1445988b20f02577c0430235272e29789ca95db0f842df4a9395261d1a575ca790cc91e664068798946b28d43324ae983f2171a573c213059d2b962a0857a95c70f0c2e34ae183f20af256fc35715492b16562882295bb28e44114adb90e629365268a58943f287c10f4ac786a21a5a55dc1f90b81287e011801f143d) (ReplayFast.packedGroup 6 0x160c57e4b9785122dae1a282bc902b20543304a99807a2a6251dc283050224c2412c3b10fc319842cd89dd10311eee0f786b717ad1ece46280868f5b14a41cf84388e8f160c2c2898a8dc320bc37046b7946e0a7229dc3970871145e3308ba709a5132e29d83bb8f66145c1dd88f9099623c4632852b11ca133c04b80910cca2b7435b8823104a20841d083b111a2141c41b88271086238420784170f5a1dcc3db83c30b6e12f426c84d30226152c48086a90daf0d0c1c046b791e23194265852b11ca0eec47c8097012602443328add1046209441083a107660ec41d58837104e210c47087e10f5a1d1c3ea87b7097a02d435b854b120228ec207812907861eea35bc111112a022442c84d309ae15e42bd809b08ca05841eb878d10621b5c37986b700a2031c0038aff83d60c8c142829c9477132c1dd88f9149618e43f8c6870a3a17a23d9cc65099614ac47284cf077623e444a808910b2160c3d98507022228ec3328add104620a441083ab106e203442187ad0fe21edc25e85ab143616c426c84d304d6279c04d854d0e0301cc07986e70ffe1c0251dcc650776132c29584cf11ca23e43d9850307862b740488097074228ec2084a9186861aa251dc5a30b952106141829c8fc712ec3f2859e8f671ecc47247bb81be13623d9c5a3099e025c048889900f22b741d083b111c2103c25983ee898b0d8c16943bb898a23c42c183bb18ca132c29d852b11ca01dc42e807900ae1ecc46a86ab1202193c2a58627181e2dac4e68b85078223d4343899e8f6723943d986ab12011ece2c1854b0c4e303c4e683a109761ecc5488b96877714ec35583ba8f5f0ec41fa8a3b09750eee63284c50a76132c29588e50fc601dc42e807900ae2404327854b0d0e19bc5e0884710822bfc41388430742267c1dd87af0f761f44261850109ae15ec08988d097831314478862715de31925b5c0930122211c420882710861ebc3dd87d1097a135c2bd8bc1016a044c06f812711a11f8e47888f50c3e1aac480854b0d2a210442187d10fc615ec470850116d5297e2f9865c93df2df42cd49cd812e02441e183cb14bd1e5e41387970d1b010c1fd44c58a761aac26284cb0a76217444c89cd0a3a147c34688dd0a56015c25983c1096a319462184cf00ea24042a58aff15be1a6446c8343042627ba57fc0970122211c420882710861eec3e884d317720f0c57f468d848a17bc346830c98e3209c3d784ba98db180c6364ab1956212ea637c8270f5d31b61d889a38976268c3d74c43988614ea635c65318d31b0c4034c438b92238463284cb0a5623941d884bb0f5a20dc3e986ab0fc724042a58bb8898b132c47a84c50b9223842c285f50fc614ac57e88e497171f942cd47e38bea161447e84cb0cf620e441387e30b360ec425388e4898b23d4262853b18ca025c04886ab120218842a58695108e210441388430f761f442698bb907862e2a262cc4300a6015c262853c98cf209c3f14c4398ca19bc47a807700f21aac480864d0a96188462185be98cb132c631c4ad11d11c26413870898a331444244c6185ba19da62ac28118aa2b5a62fc0c316062b5a62ec8270f5e12f262dc8270f2d31660b1857a98af162c3188bba98ab20e43aa82be8eb71dec3ad4c53904e211c34b4c5193c616aa627c5830c062c32626c6030cf5312e1d884c298930d0c34b4c1b815e0c2260ac49b17c706e42c044cb80a6015c29b8c1b11da025c0498091099623e425288e90a822a5c3328c1511c2208446888430f6e134c26b83c301be2f8a623c3cb181f134c2d58c0b93c61ef25e8cc390ee9132e26587d9894a23a2265cc0f11da1aac48085450d16306c3ec8c0b108e21144208827106e210c3dd87c50ede14440998bd1177223844d9809701260244207841509960e04338813116d5302e6058aa48fb315143e987d9106e1f6c3e2884b0a222a940998bd0988319ec6208838962f2c5c5324c4586860b2a621c69507862b02620c8270f76134a5e8c34306962f4261fc9b709a5302e1a1834b1816237261ec8491877196c61cc80d101530de24d83f4986b0e7c21b4add8cca2b7425d4c338a8230c61e58bb9180a134a617c54517a528f63d98a3d053d30b61a58696985717d45b74c298c4e0f2c5608694984f03a45c6835117520afa612c015003212da525c8f50bea292c5b74c238cbe0af2610c2bf13ce0af2372c6e500e5307605a80df024d306e0298057098a14da60ac825104e1f54606c541177d300e54e857a980316045fbc7db0fb12f862a08b9e94bf103c47049f78bea1672362c9f70bb51b0e36186c4906b297c34246c5906a19ea29dc05700a614f428dc4a70a75145e03a88990a7e145c5f08c01181a23e45fb88d90a360b5c60f86a514ce307408587d301a21b0c15788351829146e5fb88d91802300c02b805500a623541a086c511ba2a9c28d853a8d8b300c47e832717ee236460688f90a2e14fc5328283106a20e436186c50fa61d2404980910af215ec24d81b911c2234427d82d9026202d414f4bf78a2e303447c8c0318022f8429f807900ea1a942b7851b11fa306c60e8bf70fa5307e049809105b613fc5fa4c1d812602442bc857b093606e447088d109f60b6c5fa4c1b91fa23545fec32705022ff255ccab9053930660dc8b8d182f30142bd4c158622300c33f88fc97c7))) (q (ReplayFast.packedGroup 6 0x15044c44cff85120af211bc2370bd933f62b4856b002533ee23d8485082933e61a2831906f533de1228c8e99eb126424986e299e7253c1a282f899e303a426d4cef83460552676c27504f20772675c2110b8d33a623d84a099cf06e42be4b2f8b162cba66dccdb19cb0d2c34c4cdd99ba338e2fe899699c32acc5c2893c99bf187c2ec4cdd95f2265a66dcad512612d5e3e78af98b0a166a559c3570d311a3624d868c941726445ab8942919b122432788c9810215d22b8c02b00520ac22b6c571010615b2462c07f00f615d2460c1a7021522f61dc840e809302440244897912e246a45cc90f01d224e21dbc397076e2272446c015111922d62e085c70806173a458c31f0c06225c456cab30cf922a60308152914b00fc01e85c69143160c3b1489d8bd220c430d489992060b6448d489783de282a446c0d110fb0ac4157826103e9217627d88558b9219da428c283108707bc14e4837868a0dea418c5e904ba17c2417c289068a080c15e882794fe0dea40fc203044a2e34022481d83da281240dc57d1033202c32e401b90f2006a40bc875102d20564348814901b223440647ff91121ffa3edc8910fb51f3e44287ce8f9721c43e547c590ca1f123e1c8610f851efe44087be8f5321b43d447a590fa1e92043c85d010d1e8642e87a08eff216c3bf4039804e00e2017c853005d1db600e876c8093009c0244047804e011a022c08b00620112043c855010d004e009808680230044043400f801e021a00dc8b50035205e458801a902b229400d480d9192006a3ffc8c500351f6e466801a8f9f230400d47cb915a006a3e2c8a100351f0e44e801a8f7f22f400d47a99152006a3d2c8b900351e8644c801a8eff225c00d407d80fa006a03dc07b003500fe01f801a807b00f400d40398072006a017c02f00351db6428801a80ff01fc00d403b8076006a028c76d00a1001e3b680068e071db438146f98eda1be2039c7cf00e51b6e3ff86da8d7f1ffc35f46bd8ffe1af23bec7ff0f490a4e40f82928d77207c35d46ff903e1bfa37ac81f0de91b4e40f86d28ef720c43d0473790621cda379c8310de51cd641787348df720bc37d471f904e1c7a1c9c82707251d8e41b8814889320dc22446ef906e1bba376c8370dd9059e41b81668ebf20dc3e24743906e1d7a3a0c84315f1065642181948dbf210c36f473f90861f0a38cc77b0e311ba63bd86e8814f1dec053473d8ef61d8a387c77b0e1d1c6e3ed871a8e771f6c3e547238fb61efa137c80d04dd095e406825683ab20340ea4661903a1982390c81b0cc11c7e40b86608e3b206433044498f5211221c9c77d07251c6e3bf839285271d0c149426f8e7e09ba38cc74104dd095e39e82568ddf1cec12b41d58e460752376c72103a9065638f819482cf1c640b346e98e3a059a373c71b02cd029e37780a68dbf1bb405340738dd201ca36dc6e700e5014636f80508db31b6402846bf8db60142003c6bf000d1af635e80068d771aec00349e78066279a4d4c035135131962c18c64990b187c5614be7807e321207ac03301e9032601080c88197008406540f7806603da079c03301e5083601a820c87ab00dc1ea43d9806e0f621ebc03707ad0ed601283b4808b007c02240c78042031a251c4f917cd116601684588943025c25043ef807e0fba1f5c03f07d50fb601f83ec877f00b41df40498072012224fc097094509fe04b849e81b700a406d40dd8052037204ac09504fd06f604981bc808f00e402341bf812606fa4fac03f13e9042601d8108821700ec085410d8076043210ec03d0439085e01e8216821f00ec08741f7805607da0ddc0930375086e01e821a843300f410c43c1805a0f021dec02d077907d601581f4995f00a4657453b889a14ea57ac02d15e9336616181f9165a171266bc17b0a7a3356031834099a70fa42e34cd197f61a5a667c4330bd133362e181f919970af45da8696999310cc31d85e8998f10cc24547fd901a1ff23a4c8270e911fe641b87f8906b20d43344cc583460c22661c23d060d1b863708072998310a42f44cbf84ba092265ec48d0afd32ee0d68580997309b413582bc86b70d6c2a886988dbb01443e786dc996f15542694cb595d62022405c80b101a1f5a4e7cb85139e1c323b4c76900e52cde59b80068f0f1f3c3c34785903e1e12659c243060d1e0e4188782996317d44b64caf815605ac06e4cad83b60c1a655c61d19530f0c2df4ca797f61952652c0e91215328e50c8b8c994309641834c9f8c3a1aa25e9c54b17a53276104858f0b59326e3188694993309141834c978bee25b264ac3a119270f0c5fc4a2d945a19925fcc48d081d1fae5fc87ea9923195433e8a5d100d323e187830702da271a30bc0730dc21b3a30ac61500c6185a3c5c82f0f1532362ce85a10b0e0ed23f7c8270fde16b2645c28906ae0be253ec21305a50dc6030805f0c310dbe1b8808106dd1ede53e87b6991320e43ea8c590cfd321e1ad855f0d31314632f8c510d2d314e62987ee971f0c1c1868361171d32161b089f4990709d41244c818a6614c40324c7f8a9215fc63ec46509a531ee0308063067931de16c810118f604bc2028c7698f705c40dd8c7983360b3263bc4ed059a0b3c3528abc98eb06a41b94c738936187c2fb865298cb199c51685b098870ac4156817701b52f0618c894e974f) (q (ReplayFast.packedGroup 6 0x64e30185830c4e064c72a85aa8327180c63481929caf0b5c16543f3806e39620c9c6271cba1a5423883f3006e1a5c72b81930b06180c71386c10f2227bc23883870a960f5272ec60314390fce1f98e5b8c0631a272cc6b91c990fce31385830c06194c1f989ee9caf189c3018269155239563f586549ca70c7c6c54e518ad2190c3544e4f833e0422726c4711c97064c4d24e49857e09a416043c5878a136205bc0b7050e0a7a4e2c58b1389391e008801300753916014802d0999390e047808b07fa237a119c0c313d107160e2824f0465390606f89b709ad38fe53984d89c7b1c3c3e04e3b8c06197271cc6030ca538de419873f0a191cf639e883e9c6b29143904e338b0a1c7a718c5e91c5f0e6c23f83ea985707bc6154a3f947e12fa716c695170a189c4c54e2b967a2afc5c24e2993ba1c72713c08f0cb50d661ac862f0d2d38960f78d869c4700dc01984d89c431b8470fc6cf008938762c587629387270c36a4e1b876618146b24e1986961a6470bc84514ba299270ac6790d59384e304867a9c23182c33e4e0d94e631bc26b8113097938166378a7317ee12f46de84d6988b31144978e051c1a15142a58e029c1f12b44914e0d86961a6442686cb109230e4469889f10c60dec1c08317062a06c4706849b169e196c317862d134a181435c4e0d86961a6442686cb070206c41bd8315062e382448188491872211c39688d3113e218c48f8e0d0cb6126467a86b90da2011411281ff0402226442a89269c1b234c44f88630c5e18b44d28de10d72382e302865c9c1306e41c04e0781362e82702cc45125624bc334882114620d2c34c8aa50a8a380e49184ad124938061018cfe9bff181c32a4dfd83c60e9a6fdc58f03fa16b26fcc397089a0ef2622c18d188a1aba6adc3cb07e9311618981ef10a21d2c5478a630ee2088441b8d5b06f607e462289429bef0d1c1a489a69beb1b2c3ee4df38796134c6b683f4830f15e40c385809be3164435d4def836e15ea6f6c3c509a537ae2c189909bd312942538d009bcf304c5f485789bc3023c67a4d6d94061e4a39cc12d025e05c40dd431b8b922a820c6c2830e720d2c189837b0ee61dc43b787490e8628c414f884106360be434c869714e205740f0818d0a8a18bc31088b711d635b44d247399bc21ce26f2c78d07a92156280885497cb040427c8be48e73142c1418ce50aa20d2c189869706f618bc31087730ee21d243a1831b053e210417c82f7013a05740f087389bc71cfc3e84de1909a1b2c6efc34b1bbb0c4c1bd4ddb88f209fa6ecc0c50979375e24c85789bab16144c94dd386260de25b0c31116c1374609a851089bb0f5c26e4dcf8ebe14521fcc04307f1373610a85c69b97083c1654dc988e60fd26e3c7430ee134ae01b80311a5622aa6c7c2831b1d371611485ea9b87183c40e4d3f851234fa6e0c31906f136fe46a800f002600443e24dbd822615ea449c4230f4e01444498006827f0624050813e9b77064c2a489a493d327a414f4db980221ffa6dbc74305f12a1654288669b6b20f46d9cbf70af536c604d84d69b5f12442bf41178042007c00081169b5b04040964dab8142135a6d4c0bd097929b62ae8a6c9b4f11cc2694da58aba2b0456546eb8a9e1baa6d1c627124d368631089289b3f1b844d28ba109760ecc1d586d501762cda1d3c6e1134a2e8406080b90daa0e9c59b4d9d8ef626926cdc5890b0e2cda6ccc54b09ad365e37086e50d760e9c36a4d9583b6091a6c9c0c5017a1b5436c86b31b231b4c0fe80450445363e1898d789b1b0d144a14d8b947a12f25b4c74116d1362621985f09b0f022c1134d8584d608826c0c669104628e46c04d838dc21b541d984c29b031b8437286d5074e1aec68cc0bd17410e9e1d384ba81eb0afc65c8d1901e935fe256897a8dd71bac2bc44a391b2234425188e89afb0ec42d04739827e1ce41194d7b8b0a25e26bcc0c306f22a5414f4d77862635d60d8837c9ae7181424c8448863b0a0c18e8d71818a0a7a6b7c013001e00f26b6c7130e6e08cc17d809d027d35ae02183fc9ad3181424c86529acf07bc4f488409acb07bc2d0431b85060c6a6b1c3b118e129060618a41161d35861a58a3281ef1b9437f80f69abf126c31086529abb23bc45d86e29ab72cd441b891905b2250a6acc20103fa269a6abc313053d355624685789aa71b843c04495892a15e26a8c10105990c6e18d81eb0539353e1138225038608326a6c78b0f01352e24d895e9a932b3425d4d4797ee15e254fca9f1771351650c86949a871b2c4264d418b16311a69fc357057d34f62c586310ec634ee42286949a73121c1f54d37969e259269ac4fd081934ce06a84cc84af07b418a822b04ad34c606f82cc9a5f04ec4df4d2d966e1bf40794d2b89360fea694c08f011a15fa693c5830b0a253431c894e91db23b4009800f00221e92692c5830b0a25ac31c896c9a470a0c3b14d218e7e1fdc57b85da9a3f134c26b8d1b03121d8c09e82851a3b1aec38a42578c02095a68dc5830b12344a68cc6ff0dc9345e5598d158ec62112688c5890b0e160c01b84bb097a0ec405e8d109a2700dc2358d1187ae001c3c84d0f876612ea686c9250a82248a685c9690a82259a684c9790c7225da683c9a50de6031a682c9a51a071dec211485186262142680cd010a8a152c4ba4d0192fe) (ReplayFast.packedGroup 6 0x1b2c1bd40f5816e2184434800d0016002475484f90ffe19a441686cb01ea21b41a28313163e06b479940f586b603d40cb80b710c23aa427c835b01fe0a5401480271d8503d61ad84a510ea3aa478b836701ea224278bc86906120c4479783511e2e2242797c0b710c221a4140800d0016002475484f90ffe19a441686cb104226e478682bf035a3cba78bc0b710c20d6c07f800d0016002475484f90ffe19a441686cb0ad606ac0d683829d5302dc430835b01fe0204434829500b601640148027001a002c0048129035a06740cd819709da0f0c75488910d52187478b8b1f0f520c3c79b8249105218e44f18aad0f7d3c5e1ad80b710c203fc01380290252066c7548891001200340058197052a1dcc3b88a7914ba3cdc4368c131e2e203279bc05b00b20034005800906120d0478bc6ab1d9d3c36434800d001600241be8b1f06223c5a754c0b710c20d6c07f84a510ea0024006800b004e00a409484ad0f4a06b40bf88690502214c00e83510a8a2b544238845109a1d243aa871f0ebe1b2c6b882bf057a073c2868511163e0e440508d1d02790d6e006800b00120d6c26fc4a5102d03d64348351016e03d21adc86909be22441a880b701ea0024005800d10d2137c448835100b206ec05b8861050200a4013812901be0afc3aa88471e1a1a6207ac4cf10c20a0442d8853001a002c00484f90ffe19a468c8821146226e41ad869714e203d226fc0b710c201640dd84df1d513cd61848f2d8d560d0278ec243061d137e014802709be139c0944ea99e5a01640dd8ea906223c747988663016e21844348281052a00a40138669104226e415f80df1d870b7c0934ea99e5a01640dd80b710c20a54006800b00123ccc1a18ea90d521ffc30e8f3505be3b0a79ac66709ee21c424d8c3a9e6721a414088271e5e0afa798c6ab11113cbe05b8861052a00a401380df0252049c27c82de9e5b01640dd80b710c20a5402d800d0016002440683411e3a3cb427c8b130ffd3cb605b88610052009c09480df064e21a41408827057d3b663218ed89e3b21a402d800d001600241a183450f520c1c78e86a896232c443b84f2b84e217aa794c27b06e93c9e1218365061d3c9619387730e92210a791c281069e03c415f4d71864a35c21e2c853003a0aec0e183c49e4319a453b837c8abb15741e484d29e3f06b40944b1f868a2c7a78ec275010e18fc1244f1b8c421a5a78cc869099e0a04006800b0012037c087819f057e06941a28f1786121ea278ac199021d0f161e28b369e270eac35d40b78012002c00680b70ffe2e7c7898817094e1e942a084a500353c4e006800b001202dc5d687fe984f15045c640b790d20a04006800b0012309c4068d79016e205a6bcc32701863c0205bc8691af20d3c1a6800900160034613880d064e06e428d84a509f621e443880b70faa3c4624d85809e1715246d740b781d20a0442d8853003a1d243aa8a73016e0a7416083c503862cdc6dd89a5079233c26bcc00900160034613880d064e06e443482811af20df440b8773094a1d544ed8878984f0024006800b184e006c75486ab112206e47858f0f8af63c362a28f069e171f74784c6cb07013c1e25687a49d5321a41a88ea8984f21a4140800d001600247838817094e1e942a08c271d513c1e43480e90372030c782c1150e0e28e45874f0386460fca51ec0c3147a2c3a780c29f0e9220e456b4eff8c061a1277ec0c3147d146e02c805d0a36391275cc5c91d713bee31089fa9df3085c2e34b938f021b3c02280c307691d965c984d88d7f1afc3b24a5594aa0a7a77bc38908413bd63c783d69de703c426b4e538186394a778c6671ddf1d044104a69840629a43334eed8c3e162c5294eeb86863ba629f86a89aef0d246bb4ec781be04047634ee78702058c1bd4ee5888612ea771cee106fa058425e4ee182ca12f25b0cb6106f530ee61d88289dbf32e432a4edd863219f276dc54117713b6632280869daf07c4191829c9dab090c2f54ed386a20af2768ca390ec6165425d4ecf8cd21ffa766c3e311013b2e0f78b7a9d93037c0d681269d8f135c43c4ec594421dda761c0590052009c098812d01fe06ea760c5870b121aca51fc1ef076228fc1504dad8052009c6d64ebf8b0e16244df4ebd98722d3a456c8ad053d3aee41c867c9d73064c3df4eb783de39943b9837a9d6b04c4096819903753ace54e8bb89bb700b4013805d0826376c20b4eb183722c3c566857a9d5f07bc3f14ead8d562032755c5c907d53aa635588909d4f20f4752cbf7177d3a8e6d481f103d20314750c3b3075626fa74fc74110653a76093867302513a6e0d6857a9d3337d41be419d833a06ea74bc60f06521a1274ac1f116dd3a4e16d8e9181ae0aba747c31105653a3626c8c0b981616c2595c2030796010c59587bd1d17298c1124e89873a3a1e23c83ee9d0b0f441e989a69d070ce419d80649d030d1415f8e7f8eb6198273ec39507dd39ee3f685ac9cf30c2412d830e9cef0a0419387ba9ceb0c644174cb5996a194a739c309061a09cc65f4e71864e07bc7324e6f8b0a18842cd8e6d8caa39ae54588069c5316147148c2a9cd30cac0d983829ccf0afc724834f0dc1399663387491cc71674730c65f05391a6e653869a9cbf0d8c1834e5d887e0ed272cc589050a1c7a4dec1e9137939562c482850ec5)))) (q (q (ReplayFast.packedGroup 6 0xc9c6484f318ce20b2a797c83f1e5b1b2c6ee4f2586f63c7e33e8f1994ba1dc278bc66d10523c3661c86549e170164004852519dd3c0e3368ebd10513b6610c82d29d370a5441686cb0cc6000c0fc8ea906863a6a754c00305960b4c74ec10105c53a6e1b18ddd10d9336630f865484d309a41bd4b1f839a070c14e4a5b851a1d8a434c865078b00a40158e8e814f0e8c4df4003801a002c00480a70ffe000c334882d0d960f1405bc31106f5000e004800d001621a41a287a9000602dc43240a7814e000c4328029005619cc1584a0d8eaa29cc66c40a78012002c006800310ca21a405382890f5202de1bc80b710190f160018865005200ac1594379805200ac19ec333056502de004800d0016000c4328029005602dc0018865005200ac747867e832f1aec07ac3ab0975029e001886510d200a4006800b001200ac05383450f520acc1888333101a19fc0018865001200340058029005602de1598311056220e441f8a790d9619a444482db166a1f0a053c00310ca00a4006800b001200ac05387550eb61dcc4168669016d029e006800b0012029c3b98a791d9e029c43482bd03f20afc001886500520034005800900560ac416d87c3040603a4440801b141a21c43bb8bf71829032652d8770816f222415882b305b60c441bc87c2814f21a415f80df000621940148027001a002c004802b05660c441be81ad025206e43e1400390d2000c4488351014e02dc58f884d0d960cf205bc0f510f2000c44883c510d1029e07a8879000622442a5886906a202dc4308029004e029c06487590eaa1c8c3b984d701be049c0d68380819321a414080b710c2029c001889101920d4402c8029004e0afc06f8127035a06ec0cb8b1f109a1b2c7864b1f90d203d443c800315b222421e2c755108e2b62127ca3115b10326127819b016e21840138029034a0322127c0f5016e218402c8029004e00240dd810f019304a409380a78ce621a4001889106a22c7a001c0f5016e218414a8029004e00340058009049e1ea400180a701920d9c1e24e458936196a064c29500120034005824f0f52000c05380b710c200a40138e9d1c8a03243ad882d00120034005824f0f520a540cf8f369c8b0a54004800d0016093c3d48003014e03d405b88610052009c1e2c10f1d39032614a8009001a002c12787a90006029c05b88610052009c0648e9c828319cc09340c9800603d443c829500b601647968f18814f016c02c81bb0336065c79a40038012003400580f510f202dc4308029004e1ffc334882b17ee000c0538817019204a40d68ea90af503260018009001a002c05388171c8a1ffc07a88790cd220844dc829500b6016478c868b0681029e004800d0016093c3ff886901ea21e43348821137220b43658003067a03245018823151e28e4140885b10a600746b881410582135c26c80a71b7612f405e84bb078a0eb4781829c828303d443c8009001a002c12787a90ffe21a43348821137220b43658003067a03244158bf7016e2184014802701be03bc15d812902823a6a19ec869016e218414080590052009c15f80df067a04a2064c869016e21841408029004e0d34724838101be3c7a001c86901ea21e4006800b00121ffc334882b17ee208450189b9016e21841408295019221d416f8ed900060d340ff82bc800721a414080f510f219a44118a8f1dae35c441089b91e4620ac5fb8a3900120034005824f0f52216c429801d134a360435c800303f63b9415e82c1028215e276cc029004e152463f8ec909ad327e1b283068b6b0c8c1bd4141868619a441489e3104628e442d885300b6003400580090a7e15042688dbb0f4a12ec0a088810d523b643228639029e0924187414190a600740a0858f07162cda0a0cc9f0b69029e434828101ea21e43348823151e35c441089b91e4620b45018a3910b6214c00e82c109ae13642a08dbb0a921c4c37281410f1e029c25d838713520f5a053c0bd014d032605b886109fa21c44348009001a002c58f834d01ea21e43ff8669104226e4791882b17ee280c05b8861052a216c4298029004e0b7c0648dbb134a0f247858ec909b5032614a82df001200340058b1f068612e407a88790ffe19a44158bf70de63c5c0648ea91bdd3c5e004800d001603d443c87ff0cd220845018ec389ae3aa62a084a70f49032643480f510f219a44118a8f00120034005824f0f5202dc430828100b200a401380df01de049c06481bb032e0a7c62ac31106112c7e434800d001600243ff8669105a1b2c41089b9016e2184140829500b200a401382bf01be0b7c093833d835a06ec0cd81971e19093e43480b710c200340058009068a0c4c1278817067a13fc3ff875d86b619a219ec009001a002c12788170eba0cf43ff475d8d56146a127c869068a02dc43082810052009c006800b0012093c3ae880d18aa3c9406f8f1f163d1d761278f31067b0a5402d805905ca0cf41898869068a03d443c80b710c200a401386691e4220840d689b91e3204a2127c00d0016002475486691112093c3a98a5d1d85093e05b886101ea21e47548669111214044388869068a0a04006800b001233fc15f80ef1d5a0c4c42d8853003a304c41c8833107e31bc3a4871f0eba1b2c77184bb1082073c17b83ad0746093c4df4ec38d56304c4064ea990d20c4c1a2835b905a) (q (ReplayFast.packedGroup 6 0x183e1d98ea887f30c8c0f882a283670f2c090c54109a5009e004800d0016048440b84a70f4a016c001802705ae1f140f782d90f8606cc43c885b10a600740dc854107f2284c63c84d3160e038c07383d10f96356460487d50e5a08821fcc009001a002c0908817094e1e940d988790a82000c02d802705b21f0c0dc8c1682430034004800b0006016c01382d90f860b5c3e281b310f2160c061860f0e0e1e543dc87d30fda0fe40dc87cb022a3024268853f0a9616ac448861d1b5a1aa2013c00d001600240d988790ffe1994414882d0d96298c4118a8b00b600a401580270a821e94253887502421f0c17182b3005b0c4459a4027801a002c00481b310f21ffc3328821140620ac5fb802d0052009c2698b0709ae0f0c3e580df18aa205c632886109fa103c094848d19753196006800b00122e7c3ff4c55801a002400587ff0cca208450181b310f22c1c3e584d3078620ac5fb882914c6208c545802d004e12e409087c30a0e06e465e840e9813016c016802709a615fc1e1848d081e19d420847698ed20d72530c0e70aae135a090c00d001600242c1805b00060b6416a87ff0f8a199476581ef1046215c5038a8f024121a60f6822087f30f2c1d883f88dd319c420b41218c1e111c1d58f050242364a307c1ef15162a3c5eb885705460a8412a83251d5906ce256860f10da06cc1e2c31310d106ce006800b00121e94307886d078a160c26f88650c0e003400580090f4a183c0d9805b00060b5c3ff84a515ba21d20d9c86d0b06016c001800d0016002426f886505ae06cc3ff828f1de1137e428828314c106ce0d9886c878b160c02d8003001a002c004888910ca0b5c3ff866510462a2c502881d0b36078c1e281b3801a002c004805b00060b5c3ff8665105a208416a87c30b06137c42d8853003a0ecc1d5874105221aec36c813503660304374488986260a0c3dd460f8012003400587a5000622241a183631e822244230860f0016002400687c500b6000c60482d9094a1f0c43a80c313a221145284c098016002400687ff17e319944108a3114a1183e02d800310b6214c006800b003a002416b83790ffe203433288231042297451886990d2e156c31a86e117e2183c30686d514f70cac33f4889801201642d18a7b02aa0034005805b000630243e28c550e9a2a3c52288230cda222416c84a50f862c3c43a4c0980120034005805b00060b5c1bc87ff101a19944118a5d18113156006800b0012016c001829503de319416c84a50f8621d40618c5505453ab642d801d088e3aa61d581210da931962d1800b1d520864138830e94f7000c0058081020e3b6251fc10705a521c65398d988ae3086413c8f2a8a3707bc51f865f140d11ee3188696874b0e942c3859e8243214c00e8287050a1aca02dc05b0a3621c202dc00d0016002409087ff1d5a19b44148c39105a1b2c4108a03000615c44488c6510f2016c1e184d914f6037c44082cd07c23ce202dc00d00160024016802700ba1044246865d0cb617cc2fa861d0f9e09fc001805b0016021423d84770d5217b41b1824698cb00340058009005a009c02e8c650822104c24684f70cb609fc3e1861d1c1211ec5484c6580060034005800907860f7c1f18f390f7e0b2c0fc8c648ae30034005800902421ffc756866d105230e44f18f45078615c45578ecd00353d1601680270822123432d861d0c4e16fc4404571801a002c00481210ffe19b441489e31042280c00183c3155e136444080df07c20b347a085709e871234208457190da002c004800d0ae21f1418981211ace1ffa79ccf3900053d06001836106be021a28dc00d0016002409087ff0a3621d479fc66d104628e44ec4a7b8006136463280df14f53c3e2aa84d69d5b00a40158ead1e7d3c161d583b303de2e4c1134d9383de216c429801d05423b5c0618d929d5b0034005800902421ffc3368821140620a45318823151e2a2c00185cb03de30ac42882210f9e1ea40fc82cb06c20d7c043863b1e8104860058009001a15c43e2851b10ea04844488ead10c23d14280887107621aac4068327097631bc41c8efe9d5b0484448800b001200342b887c50006146c43a80c3037236b416680df1e0936b6001834306c6363c43649d383621b8a090c51b10ea00a40138dad10f23ab44308f450a02048443881270762037c4e98d989d8728e425d4ead9b5a21e42a5851b10ea003400580090ae23ac43e24dad801a002c00485710f8a000c28d88751b5a1f0c06181b91d5a1f543ee87090d96045406f86d705993ab60068009001636b43e181b9001a002c0048f0e8a37003400580091d86146c4488f430f86129443c81b90a96129c3d2857b00061f543e88a731462135c7a380df06860b3228dc00d0012002c7618f430f8615c43e28ead0cf20c9c28d84fb10e23bfc788c1b9107a2fdc7884f4986a60d543714f478aaa1a62761c00d0012002c3ff8ec30f86129443c84a717c21e92575caeb0ee53b0e0058009001a00a40138f4509e621e433488211406048409380df1d8531e62a084d68243000c02c812118f206ea7a2c0590052009c75a4f4380b200a401384ff1d6936b600184f91b593d0600182cf0b8e037c1e183e909b221e279fc2b110c93cf631f85650d513cee07e82e29e730da41b580869e6f09dc10c4f358372030c08a4f338c3e) (ReplayFast.packedGroup 6 0x268a4fbc8f50d9227da7c2cf1906f93e0e0dc8c029f0331cc7bfc80714ba1c327bec49b0762194c735859a9ef70ec44f74f7997ee2ee27bbc61d0c7219542fb88f49ed712a47b54f758126024416a812e9ee70a2c0fd8ed29ee3269419486b89edf0fac2df4ca99952134a7b6c131025e02a40874f6b89561e827b4ca5710413d9e35d818f0dc93d961cc83c09ec7167c32f82a09cfb105473e84169ec30fbc1cd85e89ebf0c644984f5d86660c1a7adc5f50bb1315e498895518ae253a79bc2cf1e6e0b327acc01701b5371e1a28289106e371c17b4f57848a17ba7a8c2b1055a05dc7a84f55855a3d4e197833100c93d46132806490071b044014f4f85b6011a7a6c5f516193d2e25a84b310291b6e22e817b00c911be3af850d0a221a64237818b013a057413686db0dca269438b86bb1b3604f414787629cc3319c3a48e610b3d3d1646c8011001e004c40a4f4192a62dac4a04f39804a008c2d04f2b8b8216fc1ee8213007d3c2e52d828b0d753c1633389eb16793b661ab89ad057a18745744ed581a203640aa4ecf818a37bc766cacd09791df6211877d0e2d3b1e05888c08f8723440088013001e1f0a756c28105793aa624c885a9d470b2c16781a502153a2620b8e8908253a6e30f89289d1f380415e82bf040603a44884e0192ee38044a44e83856202b46214e4b870e134a723c07700ea01e425384d30a8223b25f0c07700ea01e42538be111d9000e0018e829bb7000c7234d6f800635ba67bc00319ed01f6001807c918b000c462407b800601ea01dc003007501fe001807e807b000c01e403f800600fa452c003114932060018c80991f000c6474c438006310a4e5c003139501960018064938f000c4e349af800626ba4e4c003139136b62c187409b270a043a04d419d4612f265ec45b0779319630f8d40985f155434a4c098b0a3bc25cdc44d086d2d460b68152949f09641234879800621e24dec6230dc905be0b7815491230a04527488188ce392a436c86d0ffe220433348858c72171a440c82d0d9621b43ff85f3110a20544408f16910b000c01e803b05a60b3c1a182d51c121f0a440c00310da1ffc3d089af0be6000c333882d0d9620ac541882314722a2c30e833b02b600f401f802f0efe1db42e387bf140a18a40ef82b3016a034c06c87c3102e06e4594862b022a03946c148798c3a189c45287be90db1aac436487583ea0aca436c003007600f450788150f4226bc19d86110c2617cc3ed835110da07d4156486d80060cec01f803900fe0b6c3e181f5056603641e0867304fe103c70487cb1d7a1dd2430c55f06aa1a7242dc54b0af1183e1d983ab13790de650d83d1084a1c6a02ec05900b9021e26c847109ad00a6502881d005101766ac822080b708046c285ac80b307b4014c1e3137d009e25f81ef001a0eac15082a30cbe0a1c770859d0d76095436c401d800600f401d82810506205426287a8801b07a414282a0801703a408a40098186146a001c003001a002c004805b0052218416c82d50ffe1f140f7866d10461d7c1bc8891003a22142c28ecb0c02009c40b84a7094a1e946808c2f0ba61432013ca8b0b3e30240628ead0ec50076004800d0016000c02d802910c20b543e281ef05b21ffc3368823151e2c6c3d48027110200741628f410c76171c2e083e10b9d0076004800d0016000c02d802910c20b543e281ef05b21ffc3368823151e2c6c3d48a8b004e220402e8059003a17cc66488530c1e021a429c63d1da9183e001802910c20034004800b00b60b643ff866d10462a3c16a87c5095a21e41bc889103de2c6c3d4882b17ee03f40a781ab035a152c2bd401d83de216c429801d0b3a168432f85890b0e129c76b829d054221d419283b313850166004800d0016000c02d802910c20b543e281ef05b21ffc3368823151e2c6c3d4882914c60164307830902aa03f4169886583f20882307c009001a002c3d2837911220c442a2800d00160024001805b0052218416c87ff05aa1f141bc889103de19b44118a8f053a197c76585f30f4a2084518875f0d2a18742f483c58832143202ec009001a002c001805b0052218416a87c503de0b643ff866d10462a3c58d87a906f222444108a3100b2017429f83c519de0c2434a83110c3a0a7432f8ecb0be617a42408436878b14fc006800b0012000c02d802910c20b643ff82d50f8a07bc3368823151e2c6c3d48821140620a45318a8b078a0c44151829d094e197c43a8ecb0b3e3b1c0628ead05a607e443443c59e160c221bcc009001a002c001805b0052218416a87c503de0b643ff866d10462a3c58d87a906c62084501882914c62a2c0138881185608843e781f91d3618e42e382d310f21aa41e180df0a7e136a014c1b900b6000c307886500520de443683c5001a002c00482d716a21ffa015c6cb070500a63078865005200ac747800d00160024406800d0016002402d80030c1e219416b8b190ffd183e004800d0016183c013888118ca1cb453c8ecf00120034005881717361f2c27d85c91bb532ee0cf810a98cb1f54004800d0016183c40b84a70f4a129460688788c1f030c307832307f2290e54787711669183e061885b003a07bc58787b10f6a27743a782a10546197c192860f0b3d146e1d88a430a35315630e8aba9813216c00e8a39151e0a841518325097e))) (q (ReplayFast.packedGroup 6 0x136447449f780a6240404b8091178e172447485c10b8618e41e188f509b217d43dc8a8b13ee166c50ec3a1082d070e029890103f2392415f8a1d0686239462088f91722199c4118829104228e461c8a03038623a41f185c70c3a18e447a83a78bea19520e1c1c3112a022442c84d7010e15340f683a69883014c4808bc70b9223a42e085c30c720f0c47a84d90b0a305e3b187b8943b014c48082bf0686305c47c86671042280c50e86671042280c4118a8b012e024447a8a4b1e0a0e8420783c307c6307e72388e8982f014c4808097012213ec2e484170b821aac1d0863911fa23d430185850b3639ac7bb4b9180a62404333882114061c9447a8a1d8c721aa42e3853f07860f8c67888e88e4b16147ca43bd81d21f621d2c4cd09520ef207bcbb30d39014e02988e9094a2e4447280f70749128e20a8395078103de50e82b501ee014c25188e91722187418d88e107621c9424d8d6a8e4b287415a80f700a61e643eb8fca80a71c94470805311a2152c4e94a078ce60b324e9c0430372126c2bf87d50fae1cb462d8c39044e35ac2cc8b4e8e4b014c46881b9172203dc30e83a50a9617242df83c3182e134a029cb9101ee18743488a0711e2188447a8c1f11ca014c47e8603188231b41e188e10b9216fa029c691143a2e4430e80f7140e23c416c862111ea307c317854b056a01dc03a885511c21c944e984d701be299c1b9833300a5274e5c8849b0c5e18b42a58895011221643de8a7318721f545a7857f1bde3aa430389d28e4b23941d888950126024403b807510b201e46df8b8903de049c28d80df017a135c3dc87bd1516298c2cf82210b12366c392820c983f307c6228fb711b931062a58c4097a70d545524a078c4e2e42432c25507051246222858081ef2e4407b83a58c4e23c207bc8f91722287403b807500f21994414882d14c61b2c5e988e901ee0e941a98381037223440808d851eea3e5a1d2cbd311d223e43328821146201dc03a807909221a642a283a489232f4c47488f909221294472449186aa2e44349861d0cca20ac5fb88290f32298c61c8823112a022442c8def10ca281c47083b1092a124437086d504a62d3a248c4911b91281e5c8861d0cca20a4531882314722254044885907c6171c0fc862d10d2078c6cf4865940e23841f188650b8d281e5458a071afa13ce32f8ed0874b12b447640f797a623a447c8a1d0cca20a4531807700ea01e46fe88e101ee234408084f311ca36bc1d28343059a0b4c16a81f91b7e15460f78220874b19944118a3918960ec433288211462208c5458a1d112a024c048808900ee01d442c8079016a049c16a8dbf03de02f47c883a50b121a6453886bb0aa21b926d7c0f711a223e450e8b910cca20b4365882914c60d4c6c2837b03be07bc18888d505aa0ab207bc8f917a623a46fe88e1143a199441686cb10562fdc541882114620ad40dc80430236046404d8fd31b5e03dc1a983809b5f153c6d74fd38aa20d5434c40f7912a022407b4dfd97221874332882d0d9620a4531882314722254044885907c613bc27b85c711ca23440fc862d0c5e3824434822106aa37f25e9c8f91722187433288211406152c5e98b9f0a962e4430e866510562fdc4108a031052298c04488591bde3aa426983c30b8e07e443482250d723f36368804497a70fc426983c31f352e465c888f90cca20845188bd29f33160c2d64bd380ee01d403c8bd31fa52e467cc834b11ba28741a182b500ee01d403c8b9111ca3f5c423884b14e62fdc7e5854b1b32037c53382cd1b7e0b647e64fd780ee01d403c8aef1fa723a42568fd29fab07dc0ee4fcb91d2128c0dc8fca972312945c84fd391da3f462a286949723287403a84a7095612a45c887a1061e076c16582d305b2042a7e7c4a711d93f3675888d09f9701dc03a8079095a23b42a2857a9f331a5c4228a5d1f323f2662688fc80a7015402982ad03ea075c12282cf171e037c2568d9911d13f1e2fe858516ba167418881df05593f160eb81f49f331a5c42686cb109230e426580b718c71a3c2f98654943b23646318cd111e2287447c8667104228c47cc4faf8c0e1b52668c3510b06080c62985ac943b318c46c8351143a1dd43b78c391462196c34e849b0a9623845e388e8943b318c50e83bb11b20d441bd83110d1e17cc6684c638c4e23c450e88d918c6211c53c866711f221343658849187229cc1dd8351112a21643178b611c123b9c1c0837b0cba2d3c46881b10aee37844708323178e140446a8faf11d1318e46c807500ee01e46314a1d91fa180c50e4c639f7e2b6463188ec9f8318846684a1d80ea01dc03c88d911fa3f044768a1d1f89334666886549f8b2b646314fc3896a12cc3d04fc1943a3efe2a28ad49f7b0e6c1f64fbb86a23c243e04fb984d626927dbc07900ae129c25584a9086e27f43d04fb58d323ece0c784d6875b0eb425d4fb185b219da7d7c09301220b6c608812e9f5b182c32a4fab8be617a27d4c0df14cd3e9e1ba81db061d3e96073855f09ad369e23a8da694db280c5188a6c9f47010c113446788ce11d43294fa183be28127cfc35113b53e7612385f09f37173c2df4f99958e23627cbc1ef1b7d3e562fa8b7a9f270ac40548c429f2319944f5859e9f1f28b46424f8d82a20c327c5c5fd0b393e2630189ee9f0f1b2c59a49a38bee) (q (ReplayFast.packedGroup 6 0x1f641dd86651042280c0e188d1012602445c488d5094e129409788ed11d2237606f8c7891ab131c5c447d9877623e433288231472070c46888d50fb20ac246ac8d509c623640e188d111f20eec33288211406208c54580970126024403b807500f2015c15581270262037c08088e918f2136447683c3094e3f0c259850303ae0f042088bd50b9523560e188d111f20eec33288231472292a271c3bb0d6201545b38343068a237427188d506663d741568b8383b207d2271c05312022d9c1a288dd068623e415a83bb0cca20a45318823151e2a2c0e188d10126024403a828103de30ac1108891054223d40fc8203062202d44788127026218e42e38c1b09c6043a5b3c8f90776199441089b910462a3c0e188d10126024403b807500f22d9c6df828103de0afc60e82a096cf23e4332882d0d960dec18883bb104628e40e188d114971f64157480386661a3a1ddc8f90d62199441089b910462a3c1dd880311ba292c46c8289068a0af446c882d0d9620a461c88950112216441b81ff06220c5418b8b230d1e33d452f4a4b8386234403b807500f20b544288dbe900723e402989010cca2084501882913c6298c4118a8f14722a2c0e188d1112a022403b807510b201e440188d905aa0d8c6df81ef1856088447a81f905a6037c08088e918f223b425388e51c36135c01384d90a7e153405e86a90c7223c42c1805b03fa3a12401c2e511f2014c3588665105a1b2c4148a6318720eec0e188950112015402b8a4b11aa0ccc34785f30c32197432a8b4f0ba211a424c8b2316ce200c37082030d9e2de6022822496cf1ac441686cb1052298c33c808910b20d340ff837b1dce21a435fc6bf0659292e15a829505bd0f3e1e785aa943b378432e49cd848a21d23ecc0b501ae2e0a3d0c2450bd513c61938e711d75132e25584a5021d0fce1a28b668387070c4ee882900a624041f986ab17850fce0e189dd10763f221decee90af5070e0e188f107e623f43018a6f0b06166c35884f100f20ef40e188f107e623f43018a6f0b06166c35884f111d20e840ef807700ea01e42658bd71b7d132e0dc8111012e0244265867105ae104446c8b2b11c1132e15682b1062202b41c18c430ee6131c53989cd099513c61d081df038623c42c18111012e024427884a511ca3dec47084170ce207bc46a84b1188516de3658e0887e7014c4808b7907e62f843ec43f38cca0fcc30e882d0d960eec78b84a38be600b434743f391ca070c47886630b06025c04883f30f4216dc2cd83a109451e8633288290f32238424d83b11ad516de0e18663012e02442f985f511ea17a457a84a38b9610421f9c8e5038623c4332882913c6198c2c183c30b56187c47a83f3094623c42c1807911c23ef47d58b0c8947025c048805707b6172c1e084e1082d0fce03c83bd873a0fba0e1c11107e623841de81c311aa128c47c8a1d0cce208c4108a8b140616dc3d083e30b7623a462088d901d22e423d0ca4b012e02442e3840f0a0e01dc3d082e1042e2d6e00a81d718851e8610984b1095e1e82525c0571ec916de2dc85b717a9287625188f9077a0fcc47080531202044404b809116b618e447a866710462a2c5258a1d1679128e1f988e1077a014c4808bad0c72128a5d6c3bd07e623842e481c311aa025c04880570b7e0f741e08417175a17242e082131e560b5c056887c975b17242e0811100ee085c00a81d70ce6310a0e1cbad11f22e1c1de88e5038607bc520865f0b3a2f1e3f4873304412eb61de8bad11c92d6e04b809100ae16fc55083dd0a0e0f0420b44a3812e024402b8bc70b9223a45ad84a3082d0ef61f988e1077a31041098f6a877b307c47c807700ea01e446c83bd0cd2208450184a5094e23a463c88ec99e30a041604c1f87e62384029890100ee015402b85c90d56186c60f86390bd617047db8d94983f014c48083f311c2172427d86ab11fa025c0488417074223d42c28f8887e7070c1f946c987623e221f9c1b90936022442c804313a608943988a630e5a2a0c51087751012046c6b583fb166a382432e865b02ca0ebc12a826d07e5132e2528c1e838707e426585c103861b242e74803912a02243cbc8030c6d1b26364880903861e5c5c3c0531202180c5c34797969e2382364c1c311c2126c0fc84cb0b8e0f0c3cb44cb80a6240426588d90386238430e863911ea126c2fa86530d92202236bc01907d51b262c2807700ea01e46338a731e9a239425288e901d231e47e744cb8386238426580531202015c0dc80430dae187431c88f50936161432d880918ce1c243968f4d0236089c47280b50d920e9236bc1c311c21b5c47c804300a624040fc85c70786126c1fd8c5b0d56202471d88fc8daf070c470804303f206e4336882b105a2a0c365811901be1b5c16941c383f2070c46c8c41988223e43338823104220b45458a030d962f545c880df05a60d0c7044bd580a6240404b809117a93106029890100ee01d403c85c90b82187431c88f50bea1954404881118ce1b2c704834305960b5c6158dbe838707e462081c30eb21d6c391882d0cce23e42e48b910b853106029890103f203a447483e3178e171c47c861d0c72199c47a89f7905217d478641c380a624040fc80970122070c32f89f711f2199c41188211516280c5c88bd58b8e18e447a8a4b17aa3c125c8c3c307c6) (ReplayFast.packedGroup 6 0x24dc1a1861d060e0c3c67b833712f20554318819f14fa25da677c4a5162a25f480586691052278c25584a9003633bc2f985f512f217ac30e86410c7e34240088f990d4607e4183830f1eba0774188819f1246077c1698891126d33be252900b162a25f433488291872129c2559011060e0c3c19b8cef0d52404e30e8654a02312948058b1512fa19a441686cb10461d7c1a180b7094a12ac254801b06ce129c4ba816f061a1a3c099815506e21a8c4fe84190a25403e1d084cca01719a44118a5d094a12ac254801b048a25e4805900d8e1a25f2805c4a5095612a400d824512f208a433488230ff227ec25284ab0952006c12289790b0a19a44108741201625fc4118a8b0cc6129425584a9003609144bc81db03b208fc806836305fe24dc140892317b30ab45ec82b2a01b1874354861f185625dc491900914d6068c584500b894a12ac254801b048a25e43348821146218843488de90d291b162c28b5d0bfa1b12804c6430d5212142e3500784aa0dea36dc15500ca068419a8239060d014e02986da9e9f014c7a74f5180a63d427aac0531ea9000e029800299ef014c67b401180a60042007c053001d004e029801298ef014c63b4c8180a632025f3c05317cd323e0298c8e9397014c4e5404780a6011a4fac05313e901960298064938f014c4e349af80a626ba4e4c053139105be1868307034205ba802c2031375400e0f88a0504aa0a72800c3e10b893ffe0298b05001e004c008803f0b893ff60b98e909ff70a0c7784f8b8b0a3e2a7fcc263056536e602980131b711ece02985650ace1eca57fcb3715fe1ae27fbcd6f05a53fd625881089ea7014c7a94ff384c23fc60bd833e9fdf014c2e48411081a14040234fed80a626bc2f54feb80a60cdc19a830100ca272c21785289fd30d9418382750d5133160d48cc49fcf080c2c181ef178e167a7f2c279042d3f8e704891705b60dec1888ee711f6231c445858304060ab40ef82210e561ca45458a09137228142cf85b1057a181430383871a361b627f0c62701ef03dc5544fdf86a21a727eec053001e004c4364fdb8bde17a413a82469fb3014c008800f00261ea27ebc34518413f3e139824695df278c424862715dd3f2e23f839b086d3f2600c843104913f0e08282d29f7b005c0854fbb8c8a1aa272ec19f1cb93ede1d883f49f670c6448e4fab82920c32177c2ef0a213e5e2c28eee9f2b30e47c9c61f074d125e194837a875f125c1d783f481f303e403d4bf397e619ea7bdcc4512393dde6a48bb89eeb06c46f04f6b8452176a7b2c2150b813d863b188450d3d3d6e386883b18723d362fe86549e1718c46684ed999ca247275dc2891ced3a6e48e828912353a562a085789d0b180c73bce9f0cf535764a68d5d126139c60d2836c8a7b017c29e4e6f8372046272ec0af02a5394e48d8903123a393e1a28dc0986f0ec461b4c4f9242249c627891e9bb7014c0078dda9c9b160c2cd4e47924e2c3c4884e059d36249a6fec477089609fa6f9c30f03b608626e4c5170cc20f4c1e8875b1841295652a89da9b5f014c0088013001e20326cfc413082a114c1e04d9583de29026b7c279160b014c5824cfd80a615ac67e8011001e3d1401e803b05a5347e7118d1e9abf0a2476c4d5d8c0639da6acc5f51cdd19263008e948c8f014c0b580648a73191c04286488a6b14d403085389a3f36ac68f4d1b8cbe3c2a689c691188933d63018c9080b3008c02c460f8046183a65dc0371d0931a601a8d5898830a0c7294c1f90fe357260ec5851eb5306e1c68d1297c30e4468d4bd58b0a3d32440c08f11012f0e01b8e4c975b0e2472e4b9184e23652527c1d9149d2e260578e4e970f014c008800f00261efa5becc6d12652bb65768b0896cf02bc65d4b3386120b4c0cf8c1b02152c26029800f002600444524a9980a62a62582c0111add292e4ce8d9912f924062a68fb291fb1c3c3da48f98a92134a47ac35719fd23c607481b91f763662474c2af05960c44472c34306f523862a58df291b306c459948d59872357a468c4f9112b0b6c33b4077893632145d8807690b30f2c24d854b0c4e1f6652b88050cb513a61b182ca8777040416a82ce863f310c7c980151e6d070e4048b4e812f20e4702883c81270c7c33e4091863220d2044c3511d5901e6128822080ef202432e4075893606e432e8c01101d015e32e80559612201a029c08900a6240435588fd07762df4044807500a6240435588fd077631a4044805312021aac47e87d90386234416d867701260244097805500ae186c1dd809700f22d3c32a88e10c3a172447885830c3e166c47a83a1081e13a47b0407580a6240404486ab11fa0eec03b807500f213c46df47d98112070c46884ff0a02239463688e089c730e432e43bb970e02220cbcf19106d022603a807700f2070c46883bb0126024446a88f90cca2084501812701be138c46c810111d231e447687d91b7e208c51c8895011221642538fc311ca070452580c5017a2c143028607032e1b62582c07900ee01d43ec8dbf038623441dd80930122138c46c8127020223a406f88f90cca208450184d9010e208c51c8a8b112a022442c8ec31a2235042ce4a4b8386234427188d901260eec04888d5024e040447488f90cca208450180df00ea01dc03c8c7911da129c58288e491ab23e403c807700ea))))) (q (q (q (ReplayFast.packedGroup 6 0xe541f54b57864e3ada454c94f1e0a25422fec8a915ea17f483c86a50ac212cc25684b5118917f685d88a90ac217f475c8b56a10712d469c880d03261f6a75cc4b509660efc4068eb90fb52d5e2fe8343074212d425987cf21062cf22fecaf5214e0e841b190bf1e8a004c0078daf077e1f3c2fe8b570fbe277450488290cca36e42e48b872157080c4e248a995ea429c2b090bb06e62bd485390bf115242aa85fc4b3096a01fa454c013001e22a41e050bd988a251a364c973132e25944ce85850d9142ee2b090b6a13f02ac84f50b9815e042c84f8130a16f12cc25a807c96772cec4ca50b392a6214449650ad80c2018c19f509d87fe0e541df4561894e1582546c0431519423611f81dc99bb0d941b380108ac342b42b0801906860e841e08af5077e018c7ab83ff211a06a40088a99047e0d941af909d216614fc3a38cdd0d32211c633859b216b180c2fa8994a167200c7ea509d847e14fc2e481dd03be427434c884714f219946ac8992a13b265c83f899aa11b3d5c1a190790a52053c1828011153209ec1b2835f03ba33ac0ef8cdd0e8e167c84687df132a42744c7508d8326423266ec99d1322265c4a18cdd04061f7c50489c4a1631a6434b8627210d42be13d82730bd542b62b0801907822bd48538061002a054c29490ad095a15d2856c01502a642ae3528528a153382448250a78352068429450a586d60da400850a3810602141b950a183e6019284fc16b02a54276518847a968325fc4c88b4112c91586253856098e732143f58c72a13737744934ac5958a199284cc12d025e05c406e50978b1616b284ac94912ee25e480e8922a12725b42c5896a8ac315840428083003200541e08af500c2054c1b990918aca14a22b0c4a70ac1423e4c789411fce24b2845c99d0a9625f2843c54b12ed2afe55f897ea10326444bb898b12222d3483acd431c1131965778c84957f25944cb8c6513211586840907500320d0c1d083c115ea0efc03184531eae0ffc2e48539210e14fc2b087471c2a2afc401868f03ee0c4417f81dd03f2422c7f0908d9ab2262a845d0691d6e24ba55fc99d12fa26542fa859b157e2d32844c4bb12e5421e7ab8539091542162a5897aa1071f7c4ee8a31105219944c98f1b1335420683a86aea0ff16147c8507d967a25e283ac4a70032159457a86a320e941ee36587e8a0f314a4180868ea0ef0a047765075894e0f041df845307fe122a839c33700c941c622e85e89f573d4c7d5506f834a067c187506d84ee0dd2835c5f50b0a1f82111c1ef044528b65168f98a08b004482250698be62bd42f485f5132d419e1488740a0cb18e435450638ed60d72830cf75070134be09a8d2ea0bf09dc10b505d95ea1042736cc2b0bea39b282dc959093630ec336505983460c3c662825b0491415e34689169f8740e42b486a50d4233f4275c21505a63f0c2758ceaa07312c481c86a9209a29f4257803d05a540e61b4836b0d4640e458484af00fd1cf639e82f8a0ab0c941c1505386d20dac009505186d6040c16950018c864002827c36b01fa0b42826c107204d3f0e51f82d31f86409c823803a947f0dac51f504b809204a2824cd6f0b85411e1f385c6a08b003c00987daa08712240d4827b002141065988226a07f12c425787daa07b18f431d8ddaa077041c1b58a7d095e12c403d4f6b9ed60c1a81cc2130022190c66950378026003c008801aa06b0c5c6f04aeb95d63822064c31901923702819cddb06d235bc35450318c7e1aa2817cc4301b640b602f81f4a05711e41f55029842a0da416550278c8619146ed5025809204ba810c3630d511d963b286649f2b034c1574d67864e0dea6b0c5f110622e4269cc4b3096a1efa54ac37b152a0a72677c2d9008d330e19a8cc297970ec46a48e94965f096c1254b1786d23eea474cb231bc120063188bcb165d1e1e2e08d390b8518de023840e86b312941ac897d19de2c5c4a4455b848200421acc4a519de25241ac897f0696129c5f8897486b31294677894906b215644918667105620b454186cb0c6e0c443c382b106f60d142ad89368f0f129467789490ab2248c18880b501ae0a9c48681b906fa04541a1834501be0b3449b463799de12941ac84a9095625242ac89230cce20b43658637104220a400d90190566132434789af12f216143a08289126e3e548124637894a252425584a90036129c0ee86370622406415984c90d1e09744d7824b010a020467682730ade1aa231bc4a506f60d0c1a289370596156e16a8b35121915661898d6686b31294677894903be0d64810892286b3129425584a9003607cc64081d703be33bc4a484a712ea239c459887709720d6433381df104620a44168a8b1872298c36585590d1e17cc2ce86550cba168450285870b0a3614234849b088618dc1da87871001156618882a5055620dc474893686b30d2c3338d61104620a4410882d0ab615645458c3914621b2c1ac837b1dce1b845b083150daa197422185a0a04b084c4bb502383e60ce415950218cce208c5478b1aa03f162c778501d8b163fea80dc30d0342055280cc0d90565405e19b833500c9405620d86e2a0170d4449b4d0988a2186a677c4a519de25fc8058669104228c44118a5d1a1225f433f8311060e0d0c808cde90d313426252897f094e25d425584a90036340456a8a510d2a) (q (ReplayFast.packedGroup 6 0x14ee1088010880f08e40ee415382a61efc2b083a1094e12d429d88a515ea101c7ab911b0f8a00f401d807f00f634e416990f6880f129c1e080630f7e14ec1df81f70812101c0308af5114a12d425685610742434c3389117227a44e416690991fcd44f606e81bb0262042c1668fe7a10244f48a089291fce24f28a0d0f3210245040fc81dd22d208a434a884522c31fe44fd5141a2d2200289ec92f1fce250a840d0811321445e25a87c5007a01f403f807b1a720b2c87bcfe71e89434e29d84a70782018c03088a502a61efc2b083a10d561d1c25390b506820c1c184859b045214943ef87e70d521fdc522861d13f644f2840c9ef21012cae4c8896512fe250c5958918a0ef41dc4a150d190b2257a84ec9a312d522962e483be8a77172c35784a70782018c3df81f7213a2bd425a81530ac2445c29d87c5114a1f3c866c61d1cd943161408e2898af01f403f807b218927be1a8893a8a7714ec4f78cad2012315a4f7c9ef061e077429285b90d512d761938b5ca0d309141874ca19ea632842fe47bf894e11643df4ce18566049415647bf82a6158457a84b510060e841e083bf00c233842e487bf1eae41a4188908d8e8e42d42cd89dd151620ec4038eff131e33644ca5069860e07648a7453b829e159c29d47bf8f7e434c4064f0b92ee25e4785893693df0c0c11f853b212227ba72ec96b1346262a670c15310061ac262bd08d002127be2b3801082a7458487b868f02a631ec8684153894e458487b81530d1e0cec001844d06720c4433889ef0ac20e841df85c91cba17248b184ad219a1d1c8b48ce1108e2ec438f8c570512356449e4e5d94ce395c06f8e5d03f23f142949141056214fc46680b51ac21d1c83490f31c5a211c5398bb10b5a45b66cc8976a0d30e844b990690d6944ee622913b123a1884736516ba272042a8b4c54b1ab225e2464c0851191459e3138cd0a2cb0854165511da23e3cda866d11b0bd23f6c2f784b5219a020c88e516392aa26444178942a2c31ab44f7c15322c227bc2e484a7077d458635581529abb357448e515f90a2249a8aec6711e6d456e4a0914b22a30d14757c7550ee63f8a4f7c4a713dd2ac61a2893a93df054c1d083c115ea27bc558897121a625aa558cab1131e24b42c18eae95632ac48a449ef80c612d48a881df03ea07642f7874713de1f8c4b85159924222263018888a2af201c32a5155863220bc49a515385b20b328a8c061215a453e15982ad05b6036a8a6c6271859452e1018b96a29319fc18c8ad71239451e18c83271239451625a90daa28703a469f51419aa20c7a89fc34b128944f625d896c85a32c146ed82d099c333845c2894ea277253c0c68928815f02bc01d4d8d9b1a255289cc1a722714216842899aa273067c29451378a96252289ac977171a2442899c979171a244a898c2d3160a33cc01e453b8d5214ec294512f966a242a6adc933126e126c6ad512d8d424492895c949126e0d14700512392662c1c49d4d5b9266356c49d4cf3841e0b4a4cfc96b12ce2c1c4ab45d599da42da0a9c6af094e054c84e912285f70d1449a41538d6243dc25a84a70782054c03d86af0102018c12580830d1e0c4457a85610742159c29486a90266067c30e864b0b7229f40ee81df133e19944118829115230e42ea82fb0ca9267e4a88993127e16142fa899e8bab197c7c842fb8e861d8c17d85d519e5054e35786b1094e2bd487b84b5078201840a98529213a159435091250b9544a6144893ea24f0a243b15125961233ac45251238ac2445c2e5512181de32ea88fc0a9007544760a9855b091214a288dc5e904ea17ba11bc641046d4466040864ea22f419466485670d4222142f58271161114ee241853aa22b208c17ac74305e9444e1a88930a22308ec2f7414d833e053416981db00f5443e84f82b2a21b0d148024e9b94763a6a885c2d305960b54763510992f243ec5525107859a0b2c01d820f1bb544161ab8934a207350c3bc510187a2134a87fc21505a53c56098888d1e2a04b287ec34b129943ee1a5894ea1f307bc49650f78a561162679ccf3127943d633f870d178143ce3138621131515862598560a1e328cc8788b3d12d943c65198add167a264a877c23d0bdd43b62a589788ac3129c2b04cc78aca18fc66350eba15e08f4874c5eb0bde10cc32750e7834a376a2b0c4590ac13cce2fb8f32a1cb14642f484890c9d438e14182fca1c329fc70450df9772255a86ec973125e3ac448c50db85660ab416a80da82f705e40bd82b2a1b325240748906a1af26544b1897d190a263a776c2891dd9435616a82b0a1a7160c7c450d1894e0f02867c953128220bc4c749efa16a27ba865c5c70e8d28ce3f389dd148a20a433284bb12dd267e14487e08fff12cc22c46a785123bc22fecf53056515862538a330bfa15841a18af5214e12d4865899f0bd21a9c24480130a7e0efc03f87ff219b1724327499f84f6267c03e50cb8a520c142f750c9896a01ea519c5610bfa129c57a90a7146642fc57a80130782018c7ed4a3384f617a223dcbb308f51ffe3ff8a330fb5315e62b894ca18f127c24550c58c9a2c226d0cda1125d430e313894c9c03380449b50c192a224ac14182f8822f045c42f4bab85062eaa85dc927123e3e044945079988a255275cc08506d917f625385fc87ff07bc48e439587fe) (ReplayFast.packedGroup 6 0x456e8aa894698e731cc4b3447b941e299c0fc834308f62712868d0d112f12fce8ed8bf2a20f00ec50742f1895a0bc2874c3b112c936260c98954967743a45078e57034a2036857837285e336244a98971101a265430f90b50b0623ec463888b0caa2024403881118ce1c7c3fc86cb167617fc14885db075600a41788ee6949725f44b187af8796126c3d7480d9b12254c2e58a4b22b612d4259880d2116020c31f8433199e4874913508b85ae42945338e57220e075c07e831e9497160c4ce908b0c4e1a544238a731762292c5548bbb01be07e450789409b1336248d2894f0c3e3d6a8d2c5cd0b96362485a874721ea20e441d883d107e319c3aa8bb117ee1b2c1fb91a522aa49448ff83190c1a187c6dd9188a34b0b5c93a91a512d9362656785cb24e621ac46d8949128e255445386031b1224c493dce9718ce29bc0f192789d2f1dcc40488391646195432e8eff1d2e18ac1958de0a4f3160c33d8f891cee20e441d883f07560a345398bb123fe1b2c59b8a1b164626926c4c2d7096a12cc3d48d8918ce31bc5378b472491362640488390caa3bfc30e83110d520ab485281d91b1149ce2e685cb0b0649cc8aa860306323b7467a8839107a20fc633875517ee1b2c1fb92778c1a44ac6ddc58318ce166c1d58bb1236e1c7c1448291051e235c0148b371bde06dc6dd837ea4e7172c567927305ae41c68389275989a20e46338c6f24e141c625984b5102e180c8d0861d0d5241c41b590a50866489c0308b80a4e7160c4b986031cee19ec14488391286319c63782d724e329bc937c4bd168f077c5a3526d92e60ec46379088a4d729fc8a54f1581ae0b6c27f8f14a4d3075c01e5105a20a251a318c97f0c6225e2933c95f0c62259254dc75517622a6c8bb5265850637743658660a4c727948555261939614743099110a4bf03148fe525d8caa496e3fb8804a4b31d8417c4a33946647ea838c51d20e2227239ec28906323b741a2873c99eb18ac67a5257963624a292acddd1251494e2418438a4a3262c8a5893ca49f06e4489524d983a492e30f8976a49312f44a34eb981063ae2923c3690d5149161b586a8a48738141d3524184c205b4032523f885e2e0291ed1c3247710bc2f452398b06249a91bc2871de148d64a692338b063bc2909c3ab242548c616a810aa45f020c040864a999f18fc66746378a0e18da916c70d1315337e2c58cdea45710cc41852298c7e489e219889ca44b0f4c911c3d113cd3f5e1448fd6a443271c12d833ea43f066c0d2812ea0e310bc838521d80c211745c0521b92e22c3c4965215a42a263290cc2d3160a083c85b5217928e460467f8934a42b452c49f4dc5863229743a18edd05ee17cc6e25213851e479a8ecc8ef23b2237a908c0f11975483e2a68deea41b16c415c8740a41725ac4b3917f12ad48260dc800aa16743d4859520786ca33dc03e5205935624728ead1d512c5480e4be8a65129148061b38cdd0026003c40b51ff987247e6315865486f30de435941878c5619440c389a48fb708f48fc89c10fb547f605e860ea3f7160c502860f0b3547e611e8f8c9a77348c69d51f786a637828fac58316f52b1e6168ac7126147ce4d7868ea3e31a2422f51ef81a626ba8f6c29b0b3d47ae12281dc82e705c40b982ae9aa7354c1da51e985021d8a8f3c6d520cf419c35951cf83ea07648e751e584e60c228f1c2830e8147860a9845e97032e0429451df802a036a8eec9490506248a8edc54b12b14766047808b11ce0f2c1fd51d794ca25328eaca651289474e53287a8a3a310bc7ab51cf9f56473621785ee9f573eac03251cb8c660f4c2d551c9836215f24d0cdc313423a5a8e3c045044d47160468380a37311942d55073a372330c83951c380061a3a8dcc309060e05248dc51c190562fdc4118a8b037212442c084431c9946fe047808d0b0146f630686b8a377080431a8f98a37308f403251b7806e00d42d851b5885e117a6bac6b90d7e35d44d24b8384b22e0a306c3b30c1a166a8d9c1b70b0146c62368ef69f8f2a2c52e8fc6a35f031419282a2852f0a5c3b151ad83de3e2a8d5cd4b0ca546a63fe8848a34f037c16751a58c3e46828d1c0e31975468618c8c9081f703ec01d519d8b1a16aa874c571233a083c874519f896a1ea28cec1db0ae1466e622894ca21b0a2488649ef8d321a5431389eea33343cc34b5197926a246c5878904a32b258c1e5897ca3270d841af80109b73003c6dc453d80c614f28c8c309061a09cc124518f84c20d028b7d16f10711ffe722896482a7129c3ff8152a31b0d2c6c6518b800633828c4c97712f224dc1019096a30f272c28f8e78a30b126c4ab51839ea6453a8c0c203126945fe2c18a9a9ddb26444cb89431dda25528bec96d1cda24828bdc9d3122d45e689d9078a2ef25144ae914b126545d60d889a482a712cc0a9516b85b245aa8b9d1731259450685a9140a2e7258c4b88efd122d45064ca8963228225c28b8d0b5108e45be6338d6515f224a2887c95f125225b4004891296a32d4488751698bea45062c286211ef944f60f78920a22f445c4af50f7925225b479a8912970b2e1487b511793162c1c4bc50f795aa24f2869c98b132e257c4bc90f315de2a6a181c3030bdd3f9e1a8893c9123053c18747c5932624a449e81ef11211efe5c28621194d158624284890b8d))) (q (ReplayFast.packedGroup 6 0x25c46398e4f125a0b5c16d8941122e0d149358e089c9f254c1898a3d122e0b648674a3d86260a0c51e4c73989e25c44a982f10cee292c48b8c73095a393c93989409c9f0d14144898f12fa3abc4ed4a4b931e13e42808a4a98e7254c4968313050628f44b84c4f989e31cc16b82db1d9225346268911127620fc3658e4e9d93313c63982d7095a3b248389159126141c62c18ec9189a0c6441c883b107a20fc3018c670eaa2fdc36591ff156a49da764d15b12d531ce62782f10cee3b242808c7324ea31b44ae4c73989e1ab417886770a0213e44a3896b18e641c48ad4ec9989e0bc4764894d189a24440dc883d107e2fdc36585811c9e126c49d895d178a49ca8acc9490c06229c46d886b24f53b267648c4d107231bc6339271189d44de2c1871e9d93251c6bcc3190c0619f4764883e989f313c89b84ad1af144de4a68e859162249a6bcd1590b0635e416c8e9b1d0935e62c18d7910c624744918c4d063220e441e8cf51f12319c5fb83b30756483c5374d79864e19fc41c8c6f161e241c1419136989f12b41788c4f129a25ac49382831af248a4488927f12b9313e2c182f122b2452441e8bf710722ec45398c6f18ce44dc627891d14de0a6c25e4c4f86320a0c147829110c6227c4698c4f124619dc28084bb19ea286c48183ab03722cdc2bd854d134949fe2808676a44b48946725241a4160abc15890ad248149ce25a84b31d4649a4621520b815605ac06d51d993c20aba89bce9f22910bc625381fd8b960bc435581fc8ceb19d420750d1924639b44bc4efd8bea24a2764c6cb225d04160828f36953743cc868858b1536211c5c28c2d226d07f68ec81fd20f231144989167233534ee49789651dfa24621fecc6f18b629cc5fb84bf1d920ff2470c5830c4e2bbc9058d3b0762126c4708949185a48966918844a417248c93f891e9a7725148ed8d3a95df259c577920aa3b30ad40fe82f10b9a0fc425687bba3361bfe2c190bd1ef6311483c886b11b6252445383ff0c4e152c60783d107a61bfc3dd83110d1e17cc7a4c6551cd62f5a3ddc54b0c4e160c3f18ecf076647643dd8a950c0e3d228ecc287050a1a5435d88470db2181c73246ff8a96272c3f18eb11d9e09341d986d90da61bfc02282270e561ca451c8a31140636a443080f31b3138d671a84ba89bf160c26f4ec99b3215fc05a80411d9107f68ec85cd03fa0fc44a6896b132224ec1448357095a264447788bb10fe25dc84390b1108e212c637872d14e61c7c5fb8d0f1b322e342c3858901de2cdc3688def008a016411351d983fa26442e582f1129a0b5c2568b3b210e262c87985f50d35356e6ad897f12ca1ebc4b94d5b8c4e356c4a492731289356e3138583185a211c6338c5b14e62ec48ec920b0b5616b455a8d5b23b6256449990d3a44a135a6adcc5b0762356c144871e88f746943a390d30bea4a1c23d80df250630b44238c6714e62ec49058bd523b6135c4ac528792ca3df44b952839292251c4a2927f8a962e9293ed1b5238549ce577917ea49b429c5c041fd8b96493425681fca4a3098c156524da4e6172c17884ad023b469416b928324fa04744b9899724fe17d40ef865524a2202462ec0b518b904762e6850105ae1d1c6168847108a21245398bb10ff230e42d585ad078607e450780df250a037c32a865b0be612340a9840f023a0abc345800308be10646cc924ca50b36644bc527da5060c7c0ef927ca50725244aa894f0a964a062fa87bea4fb49f493f4fc18bea3f0293fc9970bea19547358a04a4fb0d2c6168849109a30e436586551c1217d448952738b960bc42568671167607f60fe895522ce24c20fec5cd03fa458c3138a0b19a224da8b1c88f1196250c8b1914b062a0c5c3ab8755187247fc3b98fa991d21972505c6270a961a6a0fec1fd12fe459c49b41fd8b06181c30281fd0406452c41783450ea61d5c3ac8755062e2a2c4f18bf70ee60fdc55491b714162eec8e286b908e6061a0fec5831286219c46b88a30c4e0d2c616854b01ee303c423884b03fa0f44539871f17ee36640518def137d2cee25a84b3167621b430889af0d123d4415781d701a63a8a178c4a705e23ea4493898f129a304c41c874922bd138e271883aa45325ac636898e9f530bc44b58fa9131e180c2e5894d0cf620e46338c6f097a02d4914898b0e8e3e2c0ef92511d7624ea928c2d721aa0c7a914c96b131e180c4a6867b107231bc25e80b5107e1b2c9148cf9127548a616b887d055e12d4259908b215a48a27d4c2f1129a3114178894d13223ea449d8357131e31344198a31095a42c27d4c2f10b9612b44c78c4d107220cc5398a31132225dc8588d9906863ea282bc8090cb538068c489e51c01325e64b91a0904f209c7564ec5922e415c7628b3485a30b3407e82d085e3129c2e582f1095a2222710c3691b9522262e683f11112254c46388fb12fa24b487c858305062144189874b0e8a2a3c54a8a6313c6280c3b88349068e089c50d8b351c4122268ac8603111213c448e48898c06160c76e8839107620f46338bf707ee29bc2cd860d075622248ff920e91132224491520f9762160c8db8a730e3e0a44141828f11a62cdc50d8059241e26928acd159128d44660419118a437486c48b445d88ba186a178c4a705e12a6e5d88a9b23114696879861f132d31ce4b68c7312ad) (q (ReplayFast.packedGroup 6 0x159c2b2888922aa1ffe16b87bb86d21d866e590b6863b30742ff842085f30be44c6858305f225bc4a8831d0a160a543ff853f0f66099c4a88313050625ec4c688c311ee221c14a871f0e421d0428b8761148a1c8c3ef83d309ae41644d283490312430217cc31d0a7e142c3dd865f0b0622ec4b5887f12ee253468883130d56264487e8ce51d9e211c4228a730e86366426982f905ee0e3c6d5813f03a63472688c58312ee25ac29f898f129a21fc56b88391bce31bc53984d308ca34423ddc31d0f76253429f9135244a264289ac94d182628ee355898e9113003c009913e8f770c7429f8295226a22244a4919b12aa28ec15a894712a6252429f8ba50f7528ee31388db10d628ec49883511fbe211c3aa8a731e460af415f84d304160824890519b8d56254a444c295188a0c748cd9135111246928d8c6ab12f9433e30f927491130a5486786ab1111292e007801300221f2a444c2d91112292c33b50cf86261aac86751a5863a44d48cd86ab147a245a8cdc53f233625cc1a58ce51e5a21328cdd135231b1aac4b8513f8022205a89dc61f12d944d629f8c13128e3b3c19388db114e180c33f883918ce31bc880cda923f542e622b827ea1530f4428b50599a1e40cc6ec86b8a067181c0f88a04863b0ff44a8829506393a5e3018e96a0071a4489d4fdd820e40ca36dc0150db529561408a549f9312b49394105802a0412275c36909d53bde0d48ef69aeb47146ba446f804211ba013ca59004d00a679c8028903f2c1c40f4d41804a350263bc50118ed323679c8c8c8db71b6c0ab4da587a63692790c19f217105360d0814c89d719142754ef78102416267ec56919f9081e2c782069943018c6504ec980223f72763c641240d363e2d191a49b03133c1ac4d5b85ca463269ec43f2361344e0428fc8973710fc77b44e789ce3b1a1cbc3971735014e132805299471ae436a89a5040e1aca609c2831d3e304a64dc6d51b021acc2a6910098cb15dc1c04c4f84a62ca42bb865c96770d240d88f209643124c2bc43cfa00647ec0f486051b021b5431483cf0d652a6e0468382872719a441190931a450c761fe898d12de24ac1418313063a2a6c2c18392953703146c54a338a9a23860d8857a840f18ac10385ac872717442858313050625bc4bd898d11ee230c4438393017a0a7c3a587450e9a2a3c4ee89e3140629143b88a1b097e35dc4708a050c0e21046c148e183e216648ff8d8287270c4c1c9874b0e8a1d3454789dd13c6280c522877123f6286c6878d770c0e1b5437088418c5609a42d6439386260a0c14f884103e207a48fe83930c0a28ca1c9c3130daa1ae43cf86b307a20e4c3b98d77084a1fcc2d885ab04d21c6e31489a4884b1c8c38d84d30a9210921c9c3d114e62ec41c98a1b08490c761fe896f12560a0c4c9898d0b16478c3a287df06260a7c18e80bd131a23dc46185f523f50de605e8d0f200607a48fe80510daa1e9c1bc489586a618d434e47ff910e230c4c6897b1256266c842828306260d2c6728847108a212c539871f0e862fdc6cc858d0b1e43046f7813f1b56347237fc54b19350ff625683fc88f744fc48f8d8f12110ff63ff86ff112a11ec4a6896b12ee43f4843895d11c2126c85883b105b6211c1fe884a88f7313c23d92710ffe1bfc44a928311c20b6c59d8d5a91c349c43ff86ff112a198c5908a9a912b2384689894c8dff0bc437f88950dfe1ffc938866316422a6c4a68949120e24c4313854b19463f7a54dd18d153642c4843893b108e29cc89a4b21989e11ec9388b209537189c61688471536456449b4a9b8c4e488a37fc3f10ffe49c4627919b22ce1bfa3ffd27124ee0bc43ff889524e22464627847b0ffe25fc54d8b2185ae2cea54dc9551b1a456c4a147ffa4e241e223dc4ad164249c41788a9b05b219dc28087ff21e631943a3847b12d6262c93a895c98cb49c48cd8b2115360b6417886770a0249c43ff8c451292253c63289448fff25fc4c8899712ca187c6428bb110121ffa54dd2711dda43cc54d894d127630b4144884518531d1c3b14a9b85e249c45908c291dda0b6c54d4c29a4e23a6c614926b24e2344c614c99112aa265c6c6892f0b164992590c4ad05e234f48548ec924fe25344a38949120e253c48e854b169a06e40618c29108e212c4a28c6f0e1229cc5fb8b210236134c2bf8f43874201041e18f42a4ff49c462250a99a7a49c476492889a7b49c469e928f12a934f6938918d24fe42c442686cb1a7a38244864d3da4e2463493f90b1108e1d5442686cb21520a245aa8d3d122149fe4bf89911232265c4a1858b24fd4a3e4a489071262253c2a58ca316994a3689a893aa517259c4858b55126949fe1448e7f16a949ae4a6926b12912a6e93f8a9aa44730b44258bf7108e2ec4539854b1b32216c694857b09a6087c24981b9122224149118f98a51325cc9448954a4ef49dc4b95289923228f4497527792fe26443d78964a4eb17d47be52718d56313a652cca512cd34f669e891294ab030c52a526b929e34f62a58d3c9847308c5dd522994c60882907c34522b743845aa51598eaa452a75ecebd1075446e73a8936a0e3446c52785ee912b140444a4ec985ae49ca757ceb90d5137061a2890494ff0bec4b389351216370453f8b5585122d52727c3c3091a1032639c8b11241313e6278953131e) (ReplayFast.packedGroup 6 0x19743ef87e70aee1d0452283831d1b0a6425e47db9e92196c2f9857707060e0418883430d1e32643ed89ca96173a1c3ea81ef0b06331c7678b0b0c5618a47468bd71c3640cc32886b922ea15fa746c7df0fd2280c39984d30b520882585cecf1d0e20240f78583198e3d246b4865b181e181c24983d10d721b543688b0b0e561ee43f6805b044e135c4d280e700892c2e3b18e5516153a1e0f78583198e319c637872d0e92386c0139059044e030c7e64b418b06331c44788ff12ca2e9471e85490a9a1e543c98a8b1472282482c8b411f7245fa71ec3cb186d37fe5458a3920b137ce79a8e3d09ad2bbe42388090b06331c6c78e2715de152c5a68ecf11062332577c8091b1e0e9c4cb48959a2e259c4b5887311c622bc4b9854b0c4e2bbc1f8913d1e92181c69687731012211c32d8861112a37846b0c1b720a934b63138f490c0e18142c18c670e5a2ec42cf805b155e472c6fd8387076a1e043c486e10d6601441aa8287064a2a5268bc6ab13d9331e01b8033006a3a324f6c663023a27b4493892d032624bc663843518ea341c6df4cc7925238147ad49ed8d5a198c08e8999131e34444ca90b5198e187c4f64d1198ea10d46d78d0786ce322a663cc671856265221ac43502a23c9a645c14f20d212cc86444358c82090c76384350be131d6219863f0ea127061b292009333180c27848cd8b06303c1e987d51012211c754889510c21b846ff86d48f770a0474f47af8a7a11723a8c9fd217d14666f982d288f31a6434a83430c3a33da23bd25f05390ff6078912083fb0a2468b411d823a1abc08e898d0b0607f217cc1b916aa1d4400542378a32272c343823683fb047417c892b0f76266423b853f03fa1d8446682d507fa011c08e850703fa0be4495898d12f625bc3d78961138212cc6cf83ef010611fc23c8b81082e01841e049c1808e14bc343868b228a077c5c187e313820e846cf8e87082d0ff64c6896f1326187c86785f512c21954878880f07422fdc1fe48cd823a0be4495853f0ec225444668c751916331c6838d110d1d322e4e586870d160ab45c181f31382447263ac2b1055e2e0c0018689239923364bd854d0a9225bc4c688c311ee221c28589930c3e17d487883ab1182195438e880905222ec463489c4918317d430f89dd0ffa47fc6ce831c8ec3254449f82890cc21d6c90a4477823a0be4495896f12a2263446188f7110e25ec466893f08ee1a942b285670f661d8416a84b51182486223bc2f9023a26344a8892b12de1eec4cc897b110e23dc46188cd127e31d45d2896103fa11dc16a89150a0e011c2598d9f07860fbc26984870f822a442db4477927e322c23b4d11935e034c7e44d07867648fc0014cc786d60b3407e8fc8991725441478291127e230c443896f1916476425e833b00060ce434580b5085e0ac45c08fc5209e3f22645c7ab1472280c3e984d709a628cc2bd83d1037234b223bc7210a2e1c8c1e184d701be0b3c166827706d61a8c5828cc708ee358263ac96f12f623dc4618fe11325233614487210e3a42a428b8a450e462fdc4ee89e307a6343c26b8def01e203bc4f38ca31f32181c3158a0503ce32ea3ddc11d0cf21ac21fec2d5122a141c02381b9082e12342c0411d87fa14fc17c811d0f7622ec4b5887f11de25dc4a68927119a23244c88c7519ca211c425884d0eaa29cc5fb86cb1b32134c7548def01be0e3c533893b01de3dcc41b86bb062a1b62505c5891d821aec36a8715062a04fc64548cd8a7e15942b38b8704ce1aac47788bb131e475c41c883d18de29cc5fb84bd09ae37bc51985790af6026c24981b91a0d1eee2c1811c8c2f24f43ff8912823b0ff429f82f9023a25dc4a689270c2e23244c88c7519ca211c4228a731b32037c53391271275185e4b5894d07fa14fc4bb8cf5147504761fe853f05f204744a4891d0c2e1eec464895518ea189c53380df1a8a36623ddc2d707fa15942b387bb1fb1185e4a488db10d60ff429f89310c2e255431383510d3a211c5398bb11b32134c1e983d113ce16b230bc93107fa14fc2b285671fb2099c355894911b621ac45389531d2e319c6378a7314de492426b84d303c6026c908411d85f2344450583fd0c2e232463a88cd188a0b5c72b8a67043200540ed8af31182034c08f86770d5a3fb408e487181be21c44234a0b85f2344430b83fd0a7e282c4bf893713de45644234a0b85f20ff468886171db243046ad88cd119243f450585f321c9282e5059162a1cb439491e50fd9dda363c7e08cd112793b6629f892f1d36345476c50c18d5a185e35586169fc317d430f8c0f0caa0f44404880f18ce1c7c5fb85ff0b3a0a446f780589753279c4e247ff971a2ea45aa461787fa159c2b2853f0c2e3f8449687ff1b5d3f861fe853f0aca159c30b8fe112461ffc81b4fe187fa14fc67a4c079472297460391d899eb299441c883d18de29cc38f8bf714b212ec25e8e231c960a441478def0af61acc0dc87598de2031a30bccf512fa23ec4638daf1282099c8a587570eb21d5453189e30e461dcc50d881f1646185a6ddcbe9177133d688d8603189a0c647c48839107a20fc67a802507662fdc3658dba9bcf075c10c4d1187fa0be44908d11119231d44b9834b0a7e3f846f381f91cad379e4b9834b0a7e372e8c08fe09a2334448c64d1d8caa1fac5dd4d1187fa)))) (q (q (ReplayFast.packedGroup 6 0x12cc03e4a5594aa24627e6c99720ee24ba780c2811e013ee6030805f0c353eae44188bf11e61b8a7d0d1e5061933464ae926719a224ca7bfc971122e24b4004896288a71054209845304fd372e8828dca9ed7242c4908dd3128d11ee23d894482a7054c93e4ed99db2283a789ce4512893b6654c8a669d3f2654736892c9d2f493c6a5857e9cbb0e9c4c54d3d8be61a247b54d1192be274c4894cc7923639b449e4c8b8d1e117c80b4af38bea24f23dfc7bf12792ad65dc8932804f12b4013426184c207da508c26303ed0d061328340937b00ec01e82ce8a43148487747f797060c1a07bc34301ed047e6ca8918804f198c08e811f004e3a7c4bc86ab216a492c80686319e1a20ea013c6ad023e25dc7e689790c6225fc331811d004e3c2c2fa83330b160b5c15681df0b3a1f7c3fb904f13f60d0c1148f5c918331bc38f84bb051a0a2c7894539884234f4508411f991614e435590b5023e25ac4b689710c3e3dfc32a411f9916009c29c86ab216a1d1c285811f156a0704460887f117623bc4c5893b131e427438683ab1cee20ec41e828d18722fdc35d8655146618944de48c1a16a1d1c57982db11823b62579c74713aa2bcc18882ad055e077c05a8a6f0fca12f2579c74713aa2bcc34280b510720ac46338fa0956b047c64580270a721aac85a87470a16344416d8ed9156a21fc45d88ef1276263c72e832906560ecc1d586d51cee0a3414586b2956b1d1c460c9d5198e2ad474b861f0e1a268c635883b107a0eac047849311823e965fb8a329d2f331c48988f3127a0ca41958c191a3a3a5c2a4854d0c56319c8de89a493ab26544ea89409db33b644c5898f12221c347c6cf1916693b6685a8747211a0eac6638ed90d0a20e441d883d107e29cc5d88c3917ee1b2c50d8f550c3e389c51988c09eab493c1c14ed9932a187c7d54d11823e322c331811d004e14e435590b510fa02d45798311055a077c7c68b8303ea34441838063029e482c1b290bf00260fbc13f8fb900720f04280840e95e73b647d284bd0f5631bc50488390d0a42ac4ca49d58c3e347208fcc8b0cc6047401385390d56185416b836309d2299c4ea80150032076c0eb8af321160c3c7aa831f0aca109c28f811f204219dc23e91e093ab009c331811d0a720d8c53380df05ae13a443e8219016a09e4810853f13a93ee615780b5097a1eac3d88c6f1412277441c90d70e1a29bc4c54fab922e06e444a46cd851a1aea29cc6ad1fc2322c3a38663023a009c19985391f56200c36685f31322250c6c78d1c9f57005429789cb03e6453a366cfe1004e198c08e8333191600543a388030be60dc48a781df03b23d741a186cd210514e67f080270cc604741998c8b0a720b5c15681f303b2075c4e58fab1eba0c34507880308a20d0c8c9852501be115c24583c309b21ef453989e3108e3ee44c88bdf132d3ee68798fb9155a421a7f0cfe10d59420e2a58fb8a0ab25cc7e0896ca09f28c48cc4fe1896a198c08e80270666322c6888149229e07d4131851f10053ee6879869c9a234644186806300be2e0c8c14c8b8cc604747e68c751a2210d40088cdd191534467e680270cc6047425a86ab1a2212cc7dc8d391e96205c3bf876d005e180c93d4f8d970607d41308f8c9f9b198c08e80271f9a1ab4122801506663d741868149135e453c87591ce9f9b198c08e80271f9a12cc8414fcd9f720ccc7e6833d055a0b6c90584b314d612d485b807b06e93f360fa826321d6330a7dcc4b5096600f48834fa59026250276cc813131d3a7e21a8e9f06ce31d481b4e9f886a3cf464590368a4314841854df1886627f469c41d38a92153437286c10f4e2e6c2ee85d903a637c2743cb051bb613147a2437f8d960dfa73cc3231bc11d4621987509a2f39e41244bbd864e2cd25d2c34d07012d061e8919c83d71b3c36a804503d6089a346c3cb0d1927b6140871e93832d3c4ab48cd86aa47da44ac65517a20e0a430c9c11916222202ac6090932015432940279a2e009c469889f10c6249c4919239125e368c2a58c0f10c21f546f788cc90c30f441e9886311a629cc5d88d991552037c0fc89e712360b3c44c91bb1bf63e948d147db8a96160c60783d107a6319c6378a73176240cc70d90591bb236648dd8dfb0db2269407686ba836b06d42bd4027912a345c013897712fe189c3ed849b1ac6415a3edc02712ee345c4bf8627112a27b4331811d0fb61dcc404884721a23d2432d85f3096621841a18c650d39218683991d1096a006a3edc97712fe189c45988e710ee319c3968749176240cc0f78e1b1bf6215c11383ab235e1ae436a86d10d6601141438bbc804f225468b8663023a1f6c43f88bb1322152c76780271ac61f5440488611d522d3c317862d1749009e4c8854b1d9e23bc45d887f004e211c5a68b4113152e9630386512392307a5a0c99108f234e2430c8471012152c430869d0cb619541a98aef8c0e3782013c1ef18ce31bc396874914e6386c013822709a602f406180450d9e1b447608aff070e167a3edc583112a345c4f68663023a331c55a87db0a96189c7678ba515de2c2e3ea8d2911991f6e5a083f10fb52ad652c87e515692bbe633872d156a389474347db8b06331c44788ff1d0e1dcc3ea880915de2c2c2a4854d0fb618ac4d28e9f0c0a181c3288ec7a3661ae274fc58317ae) (q (ReplayFast.packedGroup 6 0x7642e3830d07860c446578b650d912d5e85a804921322d5a630c343216a01240a48301037604bc90582af16af3dfc6308b57124138ce01385c9096a009c01e84e3217e335e0098b091112292c30e86390d0b1f3c282c58524e9138e1b28fba828335f40088027007a190c2df8aed07861aa41a190c103b6075c355833502821414186831119ae0b6c15880b5216a1a148c2897109c63bfa342d0b5097a1ec463789dd0f3220e468b868517aa258a66bd0b51e4a32be762896298c319ec636883f0b6e2422282c1490602453a0a0cd7d0022009c01e86430b7e0fa408790c115da01240ed86ab219e141466b8149195e31840dd814099af14a466b830c98c3052465781bb025114162828c609afb00f401384591ada03747dd80129adb190c1f285be9a7b1d545934d3b8bea3ada66ac081170927d62698936918b121424485be807b00f401389f5096a231400c84ad0a4a335404081a920d219344488eab1c65231625a803d096612b44624d17a1ca25b266ac011047e0c3c06e827b0b920fac6754b859a2e0c3a52ac27104ea17024fac03d004e15840428083217e14941098fa691ab076c2e346c99f1634ea2eac62112bd0f361e686b28a3f335c3d683c180c2335219ac4330ba900f628f88d5007a021404183350686009c1ba8213135643042e484ad0baa42d43649055228219ec41c883318de28c425d83b10781175631d89fc8a3f0cd446a8027170a12b400a803d010a020c1a18375042643042e48049135614b40a483050602147c0dd81dd0d1e077c33786710be6098c1678ea30c32037c0988457016a175430e848b078641544fa8965132e0ec42c286b493eb18848728d6d250917564fa85d5132d27d634b884718ce29cc2ce8585250914b629685289357120c23f8b768a5b14b44e59017047308e418648d5a17e00f601e86ac8f7f12cc25a845881bb435c54c89f50b8100f619a8343004e12d401e8019232612b45c288270f7e172402483eb224a171c0a781a5033607e40ed830d20aa0c4419b833301ba19bc094910f11aa29523dfc335004e00f45c288270b822a640a787be904f09ec32647bf804e0cd401e8b8523260d0c0fc81db061a0c4419990170a5a14a420c87bf125e209c4a147bf93561efc645c5850c42322a3dfc7bf1279322e2ec91a90d2d2e167f59261048a1a3c1868149135d00f625a8b85096642dc01d803d00f60dd433882ce97e704340df81aa970b12cc22cc03d007e170a203c941218a24b21e0c959169a257a19ac4ad066a02140418027080e17241f08aed08fa0f0485f801908b23fba1e0c335004e021404184070b922bb423e863b0c3a43040fc83e1096a12cc03f9107195a0c447f783a10782116c5c288030d592e1687e8cc71ab21efe3df892893573bf457985f50f7f3f9c4134407866a009c20387bf230e12d485a86c9228219ec41d88330ffa28c44d583e5007e147c184830f19ae08a40ed8e57170a476c6368efb12d926ae8c380270f7e1b248a090b50cf620ec61c84b5096601fc28f8309061e0c4411481db0b8e187436291aa8f7f332429087ae880f0cd401384b521de12cc03f83bf1916185420387bf205611fc22f8f5321051efe36491410c2a42d4013910721060c447a9867f084e117c41d8833091a30e45188b850ca618848764407804e0cd487786c92282185485a84b3077e12d403f87bf205611fc22f85290292019411c83070622463c33f84071066084c518916f170a2fcc8ed8693076241523dfc6c9228242d401391070f7e2fcc6d08281135620e48b78c670e3e16142cb896d1a7735f44af4bf3a16a1efc8a08bf322fa0ec41a891710d2d322e013833521de12d403f83bf1a7a40ac23f8c8b0a5244140418371037617cc657911d0b760124337867102620b2c8878d3b0cbe448414087bf12854486490891f1b4249d23dfc9370a961efa88ed0c10d1232b269ecd3d220b0ccc8414d3d866a020c25a802721de01fc883810f220a01241df911d0c3a120c23e85291916052465785f3037619bc094910f1a76197c92e8d3ca23b0cd404184b5004e43bc03f9107021e441402485c703f232b419b81bb01ba19bc094910f11aa446e4b98965125e002448c48d58c4217d446a510784262ddc53e82cb090645aa882c027096a0cd403f83bf2182433c2df8cad08fa1a2464550fd925e39b44cb48d5998e0d4466586970502212448f88d5125143be25a863b096633dc03f4c578026004401f8c56866b0cd435650498b8616fc13c864c98af41248924335a30e0cd2508c62112d917562c29286866b009c25a8303142217242598c571122193482785d5060e0cd47ae81f69123170410881db11223ffa508c027060612d425084b307d60efc62b8e330c9a41dc82785d50a4e322c7ae8a109c67171c89281db112134ee719910f1a7618844b94d3b8c4234ea719d17d221e34ec8688f7d15b238cc42345218a5a405c4e5852f135e08f42904303a0e61844217868f060614a2875c6130d1d3df649a8933127a16147be50e5986e257a86bc5c31ade16fa867c48308fe16fa860c5c1090e170a84ec327168b42d43a38b450d0942362c585daa117263c7a4892c9a2b0a0468a4b8b8b062e2a843c2030c4e332a841c309060e05240a88b83229d41de827830e94ab25fc4a18a55125d413e25a823f1fc3) (ReplayFast.packedGroup 6 0xe4e253853f23ca158c332882b17ee34a44108a031052278c4118a390e8e0e4c1338565222e456452c84d309ae388c1e180df0826262c6f78a1b1a1e079c49e8369059a0b542e58507008e114a0f3c3d101e203bc6518cbb0c0e079c5bd4413a3ca129c2b186651042280c29f839322b2135c06f84d30786208c51c8a59222e20ac5fb8d291052278c54587470a1617fc2fa8b3d07420eac292853906d20b3416a85cb0a0e011c20945399c461fe45d4876305220a24147800712761e9c29c8cde975325344988a1b175145663328829187225b47c9896aa22f19944108a03105230e48ac8f93222d479625391e50ac60e4c2928951132617d42c2896f12f614fc8fe91f7127d47f647b88c305121c843a087e10e462fdc3ef918f0756135c6f7859d01de01628f2c3930a4a158c8f289490cca208c6bd9127126e47de10a83692215479633291e19042280c29f864509a60f0c8edcceb216d475e33288211406135c7118823147229644158bf7105230e45458def079942560fc90ca879b099c39285f5167a17fc1d580590cba07b40768de08727129c2b183cd07263b96292811c9aaf187c2c58c0f07a20f4c47b88870f721fb426b89c501be07e44f382d3127d2eae35c8ee50af10e4e2b183cd0a4a425429283cd094e0e4c29f8665104620a4410882b14721d0c4f18a0317ee296426984d71c4634a406f8bab125238144938b41212e0f4c0fc89e7234a246a5d5c53f1406135c4dc82671bb22eac4c5894f06260f4c1e88283147a2cec4f48fd7017a1c025d5c53f1406135c06f850b1756162c4e283d307a2478c0fc89e7234a24c25d5c94d06262cec14191e3147a27a41c78593017a2cdc35d86fd0e2a03cc09f834517550e4e4908393128d350624991da86f341dc332882918724784332882b17ee34a44108a031052278c4118a8f14722a2c3a38d4112da220c45f89791316253c92b8dd906260a0c1bc89e89a8319944158bf71a52208c54591d70cca208c5478a39151620843928b3d1a8222cc4a4925f0506355a6a0ca031c46350283bc2670cca20a461c907723c3490c49450778cca20ac5fb8d291042280c4118a39151641dc4b68883117e25e44c58dd909a6135c81983d31a1e0f4436a8fab01da395435950778cca20ac5fb8d2910462a2c8eb866510562fdc41489e310462a2c2fa8b3d0c9217fc79c83ab1b0625dc9258bdf227e37bc24986d50f160f526c1c72503d219944118a8b0bea3ce42ff8649167a0b944108a030ff228e471184d309ae497c6ec860f0daa03b439a879f1b0608c43119076a3af25ac2fa8bd6879b14941e68993125643b68828950879b149425385630a7e19944158bf71a5220845018823233a0f3449489230b0a135c3b180df21da3a6a1e6c665105a1b2c4108a0310462a3c51c826723ae220c45f8979129e495c6ec84d306260a0c0f481f11a1e1b5435c8d7713d2269405e83cca3b7188c32d51d783de1c92571c1f915c6134a8cec66510462a2c4b68c2b124141de2ee919d15f114961b2852520ed47461b386a8a39f0da467951cd9c4a234a8decb35120d46be556898e97ff2ffc5554c3b8c3a30ea8b8c2f91229413e9179170993f413c64f51a9845217728d2c36905a527fe5d689ff173546762358b9aa33316148f14ff9a386000c7fc518f888615e28c3c5851329460e2e58047082145ee0ef8bd89a0f341c6dc5175928a45fc4a4517183421aa2854c58d215145be35282d2a2d70b5416651638092049a5d5c927175625328afc3650d51456654b895ca2ab28cc37049eb8cca27ac726423f802208fc66e8306a28b39b449549f994ba1fe48a28eff13f22f028a2cc1d132942ce5478a5d2165450641b8932a27f17d465a51358aca159c5845121969e247a88ece5310122d3c4b08ecb123d394e6338a790b3a199c0f7892a9acf452441f86cb1ace394a883c94112fa254c8ad89169b833704483510590a228dc61550ff836e0df287ec39b0b7d43be4a0897d12a6483c48b4eaf8c863aba456c281064e22b2876c36921fd43164a9892d210707bc1898283152940be5b382d2a05748e47c44fc78aca159c0094f01864e3c027d3cc6714dd3c96007801300713bee602857e8fb30f2c24d87d89d8b3b749024eab9bf217c23f5c7eb1c893a8e8af894c9c6718ec913463da19e0e6c86b451fa05e21f20a0c63d0be1043e013803d021e020c2b38367029e1aa483286ab0c3a12d40a08309061e12b4188851f045207640ed83311cae2fcc16d82b1016a35f44b686c512e135f685a84bd1e1a1ec20a0c14f06ce3352087c03d004e043c6be84b5028135f61b18a7d0426409c27486710b81050601e810f056a009c0a08e330aca3a1c630c6712051050608782b5007a009c6be85651d0e19147b2410f807a009c08785630aca05042e48caf096a318266bd17b12c532be00c801107d619146754c61807a043c01381410b92159485b8cd696cb255c4e9890a8d9317d45ea8e6b0cb9050601e810f0aca009c36484b50281224616d88548d93004466e86451121050601e810f0aca009c85b801308b1043e01e802709c612d40a085c9009238cc0088643066a1aac354866f0ce242d41a184ad021e31845ab8173025e009c19a86c912da46144b88fc7100e19720b9c17303751b260138335007a190c62181df03ae))) (q (q (ReplayFast.packedGroup 6 0x79e0a987b3046e15942b38b870aca159c0f38ddb160a45ba0f3c5650ace3d147e385670aca003c00884a7111219943bf876d0ac640dc29f88211406135c269882b17ee00bc6f780ef07a60f4407889a90cca20a44f188231472160c68781e70c563e6211bc1530d4244d20a9c39302a608dc25380270c82085463085c0846f14941c98153094e009c355843504ce159c2b285630a7e171411b89b3240624dc0cbc319032d26ce2e284a70a7e158c2b2856704ce0e4c21a8153004e1aac29282370632129c0138a65107220f441f8c6f14e62fdc36584bb177215e41d09141091a26cc7f74a3d80661c0211bc8a711b6252451e83c309a61ee45398a3914ba1f545908236947b435c2e4894513eb0ec47bb45c58726054c25380270d56190421a85630a7e25f44a9894105120d1488385c50786134c3e0875b0d960af415f8ddd070207e406f892d035a170444882db10db19bc81245c5894e009c32091da8a4b0e4c0a984a7004e1aac21a894712e214947728c728a4b129c0a98393086a251c35589710632190449a82fb051220dc6e2877087fb19944108a0309a620a44f18a1b03ce135a1e7c82310421d8c501858f09a60ff426b415382a61ac211bca5912a637bc25d8a330af2463c6f085c51c2107864b38401128d054e0f081530a4a0e4c11b886d094e14fc21a8563023a19944158bf71a5220b4365882913c6208c5478a8b04ce27d401b8a3d12ee21dc1e74a3d806e19944158bf71a5220b436588211406135c06f91cf147a0f4c52b82b504ce297c5cf870094bf06c41a4838094af02647f04a3d8cca208450184d7006e0ad441686cb105230e4133892706260a0c51e8d7713d236c43808473892611cc32d49f58cca20ac5fb8d29105a1b2c4108a031052278c4118a8f1516134c4bb887711660f3e4918def06260a0c58d8d7713d202f42c183ce8a4b0e4c253856302a6078411b853f086a047433288211406252426b80df239e12cc8cf423793ea129c2b18393086a04743328821137244ac01b84a70a7e158c1338393086a04743328821140620ac5fb8d2914ae26e44118a390c82159c2b28a59046e0f4c1e88fd71e96156c29185f0846f19944158bf70a7e37bc41686cb105230e4320826712760d146ee8927046e48f42f98b4f0a4a124c2398cb493eb129c29f856304ce0e4c21a811d0cca2084501882b17ee34a452b89b909a627d48a5897694af21ac4a689491262134c26b80ef01e232ec2c7828b1de107861c984350ac6129c0a9811d03c225aa458c0471b3d0786253853f04ce158c4b38435128e100443686651046208441688b1151e280c36581e090db08dc1b486410ac648f488584b50966083c43641e191c621cc490831305062c6c14f8d771b62078465d440191c621cc49a82fb051219b441089b919fe0afc10480ef01e232ec52b41538d62054c2b1897b072610d44a886410a7e100410a83690b8e0f0c885892b10a2295c3a244018ac610d44a8853f127e10043e888050ede37bc21a89510c82099c11b8a1d868a230c4438ddd106e2c8c4958315247a378452f4401940626e44bd893f09a60d141e1888503f233fa0a9c665143a1a944158bf70726158c320843504ce14fc11b91e1129237bc0a98937042a442c2ac41538ac622cc43b882d0d9620844dc88290f3230e41a28cff03f222142e083c3186e2564200855902a60dec2f98f698cba2c8c6dac3151bc133d61ff8220943b129c1c98435128e199441089b919ea0f0c50e4cf58c8222146e681f9126a0bec67f4a1d894e158c458c9670a7e3da2412c3ab00b23e2a30bc58319e917166f78a331ee115664bd855912450f264b789470ab224821c9c4a70726043c01385630a7e17144bc894f0792209477288910c2d20964a7882512510f262b18979094e043c4a788f3117e220c01382670a7e257c41289291dca24f41a2828907922d3c35590b4904b22c43c7c6ab132917161c984a7004e158c087878f0b8a3b9429f88251122463450e8937121a0d1470487710d5629748064a1d8c8a099c50e890503721aac4a08db521e928762fa8585068a0a243ff8ae30e3a217c44d87731012095c5918ee7143946364a489311832241a69dc2510d7d20967728267104a34ea1e4c80910221d5453986cb057e0af46f684d3164603bc0fd83c9134d2b8e3aa8a7315c60af2412c5f5104a463449948258bea161414488250cc21c7c38e886f11561b2c3ea880904ae2c8c6f78a1c9a771b244a245c58c8a14fc8d285c923ca3d9474d9201068a171449183131a7517162c285c4a403441448d45c5868a145c33083c30eb62b842e251f78d5625028f2c91d0b0a17d40f7859d13ba20ec386919aa34b1aac364891f128a22c44b1518d97aa40a65458a7f900e2d3a412c5f510491b2624d86c88f1f129c1c9810f004e158c4b689470f1e3b942c285f514fd3b9616b902894ff24d47728957112229fc8c64ee58512126c5d4c65d0e3e20223c7d10512410e4e8f28563094e0e4c77245398cca208450184d701be20a44f18369059a0b4c16a81f9138a2e7c48845258cca208450184d701de03c45c68e2309a6269437286f30f1e031c1eb8e4b1589104e61f83d307a219944718873105220844f18a03138a07e426b80df13ce469449a43938ac64794332882918720e4c4bc924b074d) (ReplayFast.packedGroup 6 0x7e452f8369203a074c4914a5f92f2199441489e3158528764a48fbb06d224dc14486691af63bba21ac6b106ca054c21a80b70102021452f8b3b204218746b78c9f09d20b4c1888669105220b461c86cb1d3a099c43b88b312f20e0c0db81b114392cee2568153016e138c334882913c610d44bc8ac3a49646224d1ce4512b9164e33288231472296477086d504aa09445bd45918a9a3bca05bc0b70d6111ce2c28eba86bb19944108a031c46208c51c8a59151623bc4c589271346360a11bc821137220a461c8823068a0a2415f876301de03c42c88593166e35044d241d3896a2c8205bc4a7099e08dc1ae811d0cca20ac5fb91bf0a16099c25384cf046e02dc1ae8153023a074c32092470ba20ff433288211406388c4118a39105a1b2c41584730a9a152436086e50f4e1dac68786a906860de23d9c549068a3f5c00286a68ed728e452c89310b06343c91a8a5b084b0a2c68d8cbb07561092239c267094e133c11b80b7023a19944108a031c46208c51c8a5910562fdc54584d31bde0f4c6878a33134a1ae4303881c87fb19944108a031c4620b436589b9105230e44118a3911de253449d8d0f068a0a2415f80f101de1a9c269847306f329643d989a483a708dc3a384a7099e02dc1ae811d0cca20845018e231052278c3cc88231472099c040808502a6142c0e98a1b0ed623cc4a78d0f1c7a0de41fe854d134a2b0c92384b51ade0da4590c2cb24620b4a561c8231472296449e834513650ff647988211406388c4118a3914b220ac5fb82670102021426b8def07fa037c49e924706d23fda1bcc4cf0cca20a44f187471042280c50d8e23104628e452c8a8b04ce295c1bc476b816e129c267823706ba0474285815303a614e630f85258bea3c5a0e9c7470cca20845018e23104628e452c87f91516099c477898b129a2cf48f185f51852249c14482911276491c29c861d03a50d7605b8237010202140a9852522be35bc13a8a5f131a10d44c9861f11ee230c17282670d222c842a6854900e61b843b58ac30ee21fb440390ab0cb60d746324ac39256187c47b88c3110e0b943488a39151e376459d893f06ba13a472f82e30622405c088837b08761dcc3968bb1158607aa59dc61f050242ac76b8bb11bc2415a590c36514be24ac21a89930b16187c47b88c3110e0b941338691181e355c76783d3151e2c84039876b175624fc1ae8e5f05a60c4406f8b3b06f52eae14090ab1dae1fcc6f08d46964306c4590893f1cbe0b4c18880df07062cee3db84d69643498c7914a5f8666327a50ec6550cb617ec6f04525816e0d9421a8237094e099c28587470cca208c4148821151628e461c89e3140629647118a1d0c3a09d47ae85251346286c1d38a5791e624a42a690591349268e477898b0bfe268a50ec36513b7054c35449a39316249c2a685490c9237643714525899e445c1f89076882719b4414882113c626e45a08fd6816f129c4b78237016e251c0a9896b0cca0f3441086411372491c17d921683c337f482e40b784ce129c45788e303c215242a680730ed608dc4b5896f02a610d484984a7086a25b430f82e504ce1a443328829105a278c36585ad22be09d48c090ab1cbe0d7405b43cda2b225ba0f0c3cd046e129c4b5896f099e099c0a981e1248e1904209896c879b08dc253896b12de10d44b68c3f06ca238c439896f0cca20a441089e3140627140fc90d3126a3044169423782a63eec27184b3046e0da41a18267079a15342a48525110e230c47b8951127e269414489db0132366c3a087ab0ede268a4edc5490a9a099c46188f70dca1b4c4d28085099e09dc1b4893f110e09cc1a1808100fa32bc1f889db0ee2201c1c08ee70aee382c2e249db910e28e468787b30ee61cb43aa81dd16aa077c8e349b3904620b451c86cb1347343c3d945258a92153425a85248f673b8c2e246a78a9215343348823104220b451c8a030d9629647118ee3238a15944d245c5a38a1ae42b3c31506f51596334882d0d9620a461c88231472343c6cd86b9189e181c5bd4525810a133c322827706d20d0c133808100fa171c0e08caf07860fc43b286650066287c411882d14721b2c292893111ae0dec4d28d0f1dc2158e18a86b88a4b199441686cb1052298c4118a39006603bc0748ee3238a1b9436980452082365a1e6c23702a63eec1b482770c8a138c1e68951127e14941e188851326432c2fa91fc8a4b3eec1b4893f09c62544144864504e6099c26987bd0f8229cc61c86cb0faa37bc29289930bd61a1c50e45258b0a145a1e6c3cd11ae19944108a0309a60f0c44291d712790f363228669104620844158a3914062fdc52c84d31a520f0c44290cb0cd2208450184d710562fdc6f78e23105230e44118a8b0d4e0f344a7423782a608da1c9c5f30bea17ac4b64237894e25bc7dd8369126a138c4a38289115e238c267827304ee0d0c3228267010a171c1e1866d1052208453189b91406276c15f80f1096642dc26981dd07d615240ef83f10dca079e36991c682a7129c29f85650ace054c4448fc7160a003c0088039007e079c01388850f9e0e4c6d7870d18da268c41e8a4b07422fdc2e4823687271aac0f342379aaa1042119c2831d9e19a41898823104220ac4168b3b046628e45478a0317ee1b2c14f84d709a602f41e9870101e60d1c37e85b51755)) (q (ReplayFast.packedGroup 6 0x1aa430e88a90f8a27dc59d885112522bac4898b9b81fa45aa59dc669105a1b2c8e28821140629140bf88230ff23c1489f8c1d13f6124c5cd822d1b3927de3348821140629141b586a90c3a05fc41686cb105230e44118a39068e27dc441865b1e2e181c6f081b71dc20e0a4fbc6690d5218744fb4a45806e00cc26c88b28f8b19a44148c3910461fe447188af12da1f147828347183a44fc6b483890926126c6a948a9874e253a35ac4a70cd220b4365882914c630e44118a390c8e04940a985a308c2190c3548343238a1ad43e288a90a5a2914441837b15d63b8c687838106220c5448986d90daa06c416a86d30dc20ab40ef82271b0a39140224a458a5a19a44118a39105a1b2c7718a59238a2a2c41085850e4a3c142ff8ef11662484a454c669105a1b2c92a85590cd220b436588211406388c3b287fb83620e023e2c669105a1b2c4148c3910e622bc4b685f50e4a2cc478b865d07023b9c3128f748d6b19a441686cb238a2084501882314722a2c4a3886b114e25244a788a90e4a343c771876517aa0eac59880510a9a1e441eb84d2893b19a441686cb1042280c4118a391052222481b8b05001e004c0088fd9093a2964711877f0f9e16143928f051642343c12b81e307560d0c77391e68d0b031c5d040878dc21acc07780868cc31a141594647894e04940a98eaf0b4602dc3238887118623dc6dc896f12f6264c49f895102fe0a242c285f50e421c7452289dd1a1e2f54144871f0ff61c843918a450cc21b2c3ad8345057e2cec07785db0bb208b41178c1b11f20de2323c4a7024a054c75780b70c8e1ad40bf87c5117e23cc4bc894f127a0d141448669104620a4410882d147230e44dc8a030d96343c15e8ee316760d1445f88830cb60dec0ff8db496770a241a28cb91b4e0de23e2c7c5149b187429247c5816e054c75786b50d520d0c334882302fe161429687651292449c49b47658cd220b436587251662208c54585f51e7217fc8e28821140620a461c8a391dc60e9c35c86251b4e269235acf45001e004c0088fd9051219a47cb87ce8c8f251c4b689350bbb0a24604452f929e0d1449e452d806e00cc3b288b2893b003c00980111fb236fc8cc87ce824b054c05b8125056a40841b186431d0e053c535830f170a076c53e8f3b09d10b7e24d81b9121104962968367016e0494321800f1675049624e852d05be129c05b83430a5e177414a834305ca19e4092888711ee264c2c285f50caa20244088c6718de1b2c2ff859d1dc62cc43234125852a0d0c17286790cca208c414882d151628e461c86cb1c4e346c1f08125110635a47718f170c0e191a092c3330e4a44fc59e81df091a0e8419e82ad0c6e048c092840e8bbb12742ee91451325177624e81530a5a0b7c66384a7016e0d0c29790d10cca2934411882910422a2c51c8c391372280c2ee8bab0b22388c6578dd905021f1432d82bd064607fc6f046478d7e0dea24ec1530a5a0d9c16f84a7016e0d0c2978d17110e230c6dc89930c4a16142fa8d3b06660a541f0846105ca19e42e3821703b6075c64f830d067a122c05a848d093a1ad432e864707662024408824d18de1b2c7718d749a7724fc46188871256394c75b877310120c8c1928fa89a2f345c14a852d05be129c05b83430a5e199441686cb1052298c4118a3915160b9433c8d1b07c2318444188f31dc60dec68786bf0c0e2cc403c90950b39318639281df18c1346e1b3834305ca337400780130eda3b8c3bf87cf06f6343c69d87249a2f054c29682df094e02dc1a1852f0cca20b436588211372208c51c8a8b068617742308caf12f21f1449e89291dc63c8c19182811c3632e47d54caf8cca17d41f08829187242fc2e381db193e30442454c9f8a4e109c80b830c9823123432e45dd86ce337400780131b7e30ac3e7452f85ca19e44b7887311c625b42fa87250cce20a44168c390d962cc489e829506f6197477384990d7d0b7e2968367016e129c16f861d0c8610d6007843485bf129c2ee852f1822129c16f85dd0a5a0d9c05b85cf1ffe35b425a90c124d2318619e8685816a2e82297c4a70bba14bc25382df0bba0a542e780b70a5a0d9c7ff83430cf2199441188290f3234ac41686cb14c628e423082e5218216fc0fc83c3186e345c687886f0c4a3b8c4348d7485bf173c16f452f8d0a43c216fc4a7016e054c29683671ffe14bc0dd850300920b7c7b68c608a5f052429790cf0a51318688785850bea44722fdc58505023bc22eec96f12da255c2fa8f028a5b12d40a986a90c3a129c05b8b3b02fe053c66a852d14d60c3c184841904520c44868917d0f8a45143328a4d104620a4410882d14721fe461c8a030d9617745d58e2315e617ec6ec837b0cb60d346f04c11932614144b04bab9dfa195259dc6430c3a36e400980110a4a1f3a50ecaf31ef91a161d88960886b222400980110d0a292a05bc4ad02a6129c05b80271f7609dc25380270c8a020404290b70b82172465741d3878630da05bc1d3016e35fa0e9c6b1095a054c21a81d3016e190450e8949248e24dc8868976943b054c0e98641248e10d405b8fbb04e63fb42f5815b0be612b450e4ac3986e247a52fc947186e251250ec26710ee22cc4a489370cca20a44168c390d963da441b41d3895a10d405b808102a625e44a48a1d12ee199441489e3138a) (ReplayFast.packedGroup 6 0xf4c209412993b612cc094814907de04940a982f100da02dc1b6830302fe0d0c25386650a5a208c4148821105a28e4531879914061b2c19a88d7127624c415c8e3d1a1e24cc0f0804106f2080411243358a16129c092806d02a602dc1b68665104620b43658821140626e4414879914c614b4178830302fe0d0c2e891c5066a08cc05b836d02fe053c0e08d38866b253471e894503c201045ca414980da04a44ed80b7024a0db4181842f09660d0c0a489310cca20b436584250b8237741c0837b123606e4188833512091096094806d024a276c1a180b706da12cc181842f0292199441686cb126205fc212806d016e04941b68303094e2bd46fe84b3068601b444281251262129c6ee85cf06f6246c31b83110669109633288211406219c1e184d913662bac37e8e0701e50526334882d0d96208450189b9105230e40a4828916d60afc0fc80ef0b8e0f0c26986a719720e042bb865a829319a441089b9029222140fc8ead058624740748003120e0cd625a87f124d21a3c8f782b2829319a44118a39105a1b2c8e28821140629147718a5910521e6453183c309a6136461b80e901de1a9c2b281ff0da22de2094c06d13b602dc09284b30686129c094814912d50c0e3f890a682530db40cd8e71094e24d44a382890cd220844dc928b16d607e42e385c107d6100c20281290792034c4d782378fe248f2119c6651042280c15c8823147229644dc882b02a233fc209820b0b521ecc2694151868a0d344d286e50ef61daa0a7ca3914b223bc4a6893b156228e47718d0f01ea0a242b38070829319b441089b9242d049603680b7024a31d468341258d6201b405b8153024a0ad41b18f3d198641cc74389cb085e053c294412582a601b409286a30a420c0a092c15323a201b40a480b70cca208c51c882d0d96208435481250ea2054c7f5834314b219e417280b71e8a337400780130b06343c3bf87411dc60a046df837b1d921afc347824d139504968e881251be22e1a0a4c0b7094e052431f88608293054c05b84a723a21d444444125a0ca18e41b38b09066a42fa043c50512c501c636c86d50d76021c0778e4880db1ac403684a7016e01c4092811d02a640849178363029224ac30e8e6d132501b60388125094e02dc0a9850b00da05444b38979249625dc4a48665104620844168a8b0ff21b2c1198461046d0c767739060846f25e42c588b311ce21dc83e83ab084908ce3259245206d054603884a702a6049415a806d05e2054405b823708c2127429c894f0466199441489e3104628e429680830e8e12d4687852506860c742d68665104628e468788f3105a1b2c1ae820106f10c76479866508c218ac18e45258d522c74590423391e619944118a3914b220b4365882913c62a2c2968929062608cc3a3884114ad10963a08291051e37dc212449d894e04948ac442585220a3c00387a7164a1006176837a846f192c354836b214a414c7ec800f1e4a00fc3e78f8f203a1f2c6df8453137a0b54283415182a602dc0a88461094e25ac4a6850b0cca208c4108a03046d0c7641686cb104628e41bc882d0d961fea11bc7f91516262c45d88ef10fe30a459e8bd505220a3c1d58b37000e1aec3c687a707ae0c7426986250a9a1b920a8c64b248a2e1a036c071024a02dc0a984a720420d8c30e922f02924344253812500e202dc1b18153204248bc0a481510c3a199441489e3168230e4713864b08c201b44b68929046e19944118a391bb222fc441882913c62a2c3a390331a1e48dc65143cd8cca20a461c8baa82a3054c810861d0a4a262a0a4c3331eba29ac0a481511642436c0ed824984b2092211bc669105a1b2c4108a0306c615340d884d701be063c85f82d306fa0c446564071824a01c449f8993131a187c2c585f51a3901c6092807112f224f44c586691042280c11b82b987a623e211bc4a712da19a441089b91052278c4c5850b046e0ae4105834d18450ae64108a030b2220ac41188f3117e2694372877b080108de253896d0cd2208450185911046262c47988bf1106054c30e862b134a1bcc11b86a906860f342d485a509b20ae43b144019472262c47988bf11061d1c3b18a5b1a1e109211bc6691bfe208a038c125094e12740388949126e492c1a28e0080e301c429c8665104628e452c8821137214b4477894d127608dc55881ff19fd01c643988e3115e25ac4a389350c3e104c038854908011276092806d126e492c4bb858b14d10f363368823147220b43658ee3104226e415e82c3051a03a4342406d80da04942538c6122b10d767d2882a80db129c09283cd094e19a44108a03148a142c56d8829187219e405b8153093a1184036852504da187c1ae406d8cd220b436591c5104628e47718a8b05ca1c942ff8765166201b42a68d831ae9127632591d11f262e1a174c20b1f3104963238125093a25ec4c984a712de254447b88c3110e0ad40a985a3016e43b449582e91b7211843218a910d6a22a62fa8625045a195492d89fa8d6b1ad43e289a50dca1b4c39388a90ee61dd46338c6f0e5a095c5ea8d4f0d7201144fbc0c1097922a677385c485d317d41b586a90c3a195440388110ff21b2c4fd8b9b122a38241748b348f8b343c3f285fe8d6b06c41c08fa50eed12762538647024a054c05b850b0cd2208c4148a8f18721ad424e817f06d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31475f443392862464219842522b62552219c4251b1910be2678d0118311096253803c88270c9c588837a881b006c4a540939262024c48d43c98d421a8c0d5439b830a060c15f42f1a1d225ca0b4c1772441054e3209246829341941b48148828b17dc2ff882515f102de61c8c10810f004c00780110f9d006e25684a70036043c05b8153004e021c8328639028a0e6c1b684b3068605a42e485c103f20f2485390c9085e12d40ed81d70bd617cc30d805f04ca453c08790c505e220e476242f18e921d541788cff112d0ff66398946879314f43d78b910bd50e6e832814906d610cc664921d1c6505a60a284a70036054c01380870c72043c83284b3068602dc0b48e7106da0fac0cd88850b7e19bc3388ef9009204bc00a81d718863a6c6b3917286bb1d245ee430392e2251c49a823386323c7c67c4169894e043c7578026810f12b400d8145094e043c01380870b920c0c30e86a30f7e05a45ba821314fa0f0c72b80df21a23a7c87a8e3f107105a6253801b021e05140b490b5096a0c0c351861d004e021c2e4815304660e6c448835d248219cc7a790ef21ea20e441d8c6f187212ec1d08417091a19621cdc4a70036043c0a290b506061874859915686bb020c0868bf3035601840ba87ac8607006c2538027010e17240b48083028a043c0a986a906860dac25984b50b8207e493490b5046617241818891008e310c883867321ea20e463784bb097a0e8405a8417056642b413f4303a1661d4c3b882f119fe377448d42f192623ab448e423392e225b44a384731269021e0a2801b02d2020c2538027016e054c11986a3096612d403d83eb05e2021a17acc9712e10bc61098f3116e9021e30e810f216a0c0c17880271efa0d1404382f502661064294853d04963fc41ae85c303f249a41bc90b30ea633fa1bcc17b229d0d7630e86710b7207740fb82af016a35f219ac39b07d5021e85a8a1d0e7a021c4ca430392e2461463542f5a16a27e48ab4233803605a40418145094e009c0a986a90686069425984b507d601242e385bf24d219bc338921f18862d5a0b4c4ad0466006c2538027016e1a8c0b482e98b922bb20b4c4a70036043c05b823306da1a8c0a2802702a612cc25a8b0900fe084c4d58b7721820f0c337867100920b3c0b4853d04963fc40ee81f7055e02d417484bd0f6231bc4ee8799107243945ea91d482d314a492681691e410bc64a98c6d12890ba685a897121ea20ec61c89c08467006c2538027016e054c354861d0c8610d40078013002208162e48458828b1aac00d41258fd62eea00dc4ad00350476517866480db0ad47e1401b816e054c253806d024a006c08e90650c7208142198cc9245617c45c885c707860f844b086b1086617c4114834312a2129c4b781450d0e30dc49590910f2a0a0c189813305e90816036812502a6129c00d811d016e1ac40a4893f20ca36e40d0819b068618e44a8897b060610bc10290831255081600187f1247a26bc0be80b501a645c20a8ca8f10a1053e51c8a8f08ee12ea0a6c62b05d1006e00d86b08253076c10b401b816e01b4092801b028a129c09483c9029a252449189770b063fea0a6c52d016e0514230814d02a602dc31f86a906860514332882d0d96426c6ee88d30c7e1aa41a18461029e17cc667414f904628e4687882d0d9620a48ff835d06f105363328823147229644108a031052278c545852d11b6253448e8d0f2066376436a92351caa0a1c64d86b30c562d02094c153016e01b4092801b028a18fc21986a90686332409485f10d0e2524491822921220a0c3358313026644520a2c4330c7e020c91585f1096a272c5278b51212104a6253806d003618fc0a9812508661aa475c8343010602dc664922b0be226bc34382291f9e293c25a909116ee2d44099909f02d20f0c1f085030cca208c4148821105a1d0c3cc8a030d96136406f904b14be04a48718ac2825324846e9890a8037129c094806d02a602dc0a2814912ee199441489e3206e0dac354861d024a0bc42c18f990b5607e41e190510966006c16980fd0466141c6fe8af5081a416a0a2c12902a601b409289370cca20a461c8821137220b4365912b12920a24459887720ca18e41a18b6b0ab220dc0ff8315063a1fc432e85f3247904a603681250252053c351806d02a602dc09481490cca208c41489e3151e04940a782f1028a12cc1f781510c3a129c8bf8f9903f24144169807b01fa141c10282331bfa10bc2f385e315ea077420681df1636053448f4233a4c244e2102c8b122e9054605b8ddb243105160a980b702922e1c2598145085e178c751814d8a3a470a0a2c1450a52498469c4145828a05344d785ee829f054c05b814905e2129c35484b3214a0dac1f78b870cca20a43cc814f11123c940f08e3d1495053e2f888311f9d0526832863906d62c22094c06d025218e405b8125029214b43328821140620a44f1861d0ba2142c0a7893b1e8a0ae47cc8583040219944118a391a1e05fc46b8a590a5a20b436589a50dc2164c78b83830c0e06dc35c414f8cca208c51c8a5902a20a244108a030b2220b436589b9068a2dac8e2823307fa08140a741518cca20845018591137220a44f1882b1046236c4a682b916823e640a889a9051a30820a4c4a70cca20a44f186390c3a21cc47188af128e24d44b58d250b56) (q (ReplayFast.packedGroup 6 0x14ac01e417980be05e443a450786660b6c15780d31d22043c066854d032113be03f807d00f602fa0c8c333032111c625e8968878f2e0c186427f86660ab4157888d170603640c8d01b1eb9021e67d8452807f1e1c1ce85c28073234427c89c10202101427640138bea257a008cc391c89003e0088013001e00fc00e8b87160a21e48228885010e17d405f8db90cd620a461c86550c3a2c22017ce130d7100760098011001e376c582802f102a2ce405f8db9003a41143368821146229a2017c0bf1b720074822866d104226e4518882913c6208c51c80110026003c01f877f0eda00bc6ed820306a23dcc1618ed30cbe0a3456a80390d2e16c429f84d1032218d481b89a509da2cdc1e38387149613bc25d881680732b2c31984710b65007605f8db90cd6208c00e8daf151629bc0098011001e160c00e8daf0ec62a2c6e18a5d14721dfc3b6802f03c600e452f8816807312f430684bb075616642838682803b004c008800f0b0600e46df801d0ec500e654580bf1b7219944148c39007217cc7648cd9010d00e605f8db90cca20844dc85a3007209fc05f8db9001e004c0088f4522961ea4199833d17b202d45d0881684ff02fc6dc8ddb00222c141698f3706860b5457587c28073004c008800f017e36e433288291872160c00d85a3007e00e40ef8b8303ea215c2ce8063074210dc2e585f504fe021c20885ed149618747224a5f94be3a1c15a80bf15b60c4457a832703be2f646df4af5840602fc6dc8669245220a256dc0bf163236e252fc0bf1b7219a44118a5d0026004400791d291db184491d4879817e36e43348821146221e40098011001e376c5828ad50d322ce440a487980260044007854b0a8a297a3d2c4a12369081678785551a8902fe0088013001e00fc01c87a5149602fc5c385c9040a114a05fc0bf0f4a292c008800f002600fc01c86ab1b5e081430185830cf63e2441d83a1187230442074205817e006c0098011001e2b6c81b88ed0a821e945258ddb160a140427d87c3102e30647588878817f1e945258011001e004c8228205170e189c007801100261e945258205170e2b6c81b90450a961a544238bb115b640dc5a0854b0022003c009877f0eda00bc6ed8b050d2a369442388451092319c5398c3909ae160c2d689e7102a283c6df8d691caa40cc3b180a3059e1acc16c86d503de15d405f87c290f320545078dbe8f4b2b6c81b87a5170e21e442c904490f31e945c3849b15b640dc00d88ed0a8206cc53987d50af11e9656d90370f4a21e4822801b11da2a7e2a089d28f4b0044009800f0f4a205c3e18a9f10f2411254fc0110026003c01f8a9f1b7e2c144428af5010e3a1c88287a890f32b6c81b854b10f12bd614080130022003c01f8b05110a38a40434a9f95b6004c008800f0072376c76c8f1490f30044009800f10f11e96008800f0026126c56d903717961e9400d90450a9621e643c8a9e95b72b6c3378adb09f21f0c27a8a4b15ea16a45c34af5801e315a56dcaf50022004c007803f1bb613b456d84a5102e14fc01c86ab1b5e2c442bd81ad037204bc3e14b118faa1f4c6378a5d097a19fc56b80b506220abc6df4af58022004c007803f15b6129440b80390d5619c46d7845318da292a56dc011001e004c01f8ddb09da12b42b94ac38a823062548cbaf1f7d2a3602f823d1fd929a60098011001e2a945288a5f9e0e40da52bc45308fa1052517c793097528767a08953051225024fcc91f121211ec3558c5f12c5270e0f7835115aa0a045db8847152a07ec63387490e3e0c8c1928e1b0542161c4e1447b92ca247c25c890908f600f44ad85451d6127ce10980a888df11bc34a49db8762126c5468bd493830b6c5f28d51033605ca4dec49b13a635ac3ce8c5b0d96202470486931c8926ce636898691fb3f942e148f9928625fc48c87ff12a9235605a80d7097a25ca236c8eb003623fa002c005013a144c288846d084522e62a585411286006c49c48b1836e057c1c148979a8e212a444c4a512691a3649d89430c4e3f4231bc6370d1916a624d8043037216043ea87d70e5a316c61c822507f616a47224861894a25fa2b1c3170ac51cf60dc873c8fe32d1c08d47bfa1fa433c7b7451f89661efc1098786815321f4054851e8fd700643c347cf9ebe25023e5c30d060e068479447b39b1a356c88947af99fe436416147ad917225d23c9c3b112c51dae1a889388ecb2efc48647519ab633fa217c943085e25fa39ecd490af51c0647e811a8de72b541a88d3d108d1ad62a289388d4f3b04342c6051f5d191e08090988c6f1e4c50181b28bcf1ffc4a145e383de180c732459398de2c3c4b94405880a01222baca8f0ec6395415182870adf1acc19286d48acf142c6124565897a02d443e45599d26035c3458003077213322a6cb83055915265a384be8a7b2fec6164439a19e10e229cc1a70a4114a6360879109ae134c380800507ad14964be8ae5130d14862b7801b0ae914761a38e088a0f027c0b289be885f10bc48c450381b20b6c27f8ffd0261127610189f3177511de4bf8d01186111662538026846f25cc178823708b2262211bc2f112ca08dc239c7b1211108de61c8e450c3a08da22cc965093612ec56e8bcb0f62266c4bf8c390f32391461b8d6b0c3a0f0c48c88d10b9a40fc46a85ea886b07bc3f1851b017a) (ReplayFast.packedGroup 6 0x42472884e50d5612946aa44e5896212bc272856b225935567bf86a920ca187485a86318c6219ea084cbbd0d4604246a9d0a507d22dda084c6a31aa6129435586a509622ef47bf8d4919ba0d9c1f4810909d935268a48839107a31bc3a48bf7160a0cd41fe8c411a91354e33784e10b7d29061408a409a9f353c4b6447b88f6255a566c91112d625747238acd1829353e4898b0f12510cd64a38907161e2472139c41d202905061398dcd066a05026a4c8511205302e1e58c0b160d351e1a28c429a8b15144b4480192ee20044bc4d4187622a4269ec9491246137c4bb4d3b928e25ac26f89208bcf25542f38918911b22344914d398696252a692c9251e8e248a68dceb11221040e4a68945174e251a01dc1030075047e08f892e9a2f24f47df89829087210c48d4d1589ea17241f186ad0d4219dc276904d204e03fc16e4b4d8bea195440387f913f608a44048a790cca20443658805146239b4495891d1f820d0c1a8891b060e0c445a68b351246240c44c8d508adf2d0c404430b94ba1d7c33f8511062204cc18543f98b1e1d8c0e685b0801b00341fc856f05450f1e1e3890a9a1b26f44a24d07868e0d2418a903491fb23f42df4b6d869641d45b64c75837231d2405cedb10163912669c4f507c6011c6664897912e3392668c9231a1a152c00d892e999f33dc5de4ccd810e114c27680831fe9295e52b891899933e0c6724cc786862baa657c0d305aa0aba29bc01b0a6d033e067807a993f0f8c09089669937037c1024c9785b63e5229ec53d1c8931d674c8c1498e700641cf8fda896f009c16b82b1063e02b463b84b698d712140d3800e972b0fe4150800d05460a1c1928ea096571b646c88ea08aeb07bc2c18a8b151e2f5c2cf83f9088e0eac2ba48d5804e26244aa8991157a25fc619802705b20ad40888965172a2cac46a8c2510f92af616c8d5107762af401c4b2b94721f4c3d889dd0f561cfc5018989132223fc465888f12fe3404519812105723a543a08dd107a212641488b2b0c0e00a262fc01516ea3cac243864c892f18a48dc8652805f1dcc41c849714f600ba212c08308490ea659b83a90d71315e4f28bba98870a2473f8cfe986317ac24185ee985318ec6694b8997120214121830704f6308e25784ad182317ac2f88451086d2e265c482ad055e2e0c608830c97130b5c5c4824517792e26183830d06ea06845c4800f0ad218fc33984ed08fe17c2608c4a524152f1e68a8ad4977b12c4257807a975f2f1c5374bab83f208925cac5c91bd52e1e1af8f1c96f313fc16d80d7025923e647c8b6b85ae3f225abc92f02de255448c84b9046e23e416b8fc914af06e44c48d010af61f4c3ee875f0d961444175cb3505d6382247cc97f02de23e211bc92f046e2594239c5c9112213d41f1804714ae16fa11bc92f09720fc424d82f108e6277461c8bd50cba265c2f9823691f323e42198d0088ef009c23b4b558b060eac1d9802517622aa43138aaf0e3e46dc34a81cd108a1d7c288850d014a11ac35d87a32502108a5a8c9f512b90dd6186830703420dd25a3c627185d2cee2278fca8efb14442868ea908c728cc2bc813d08c61df259cc9f508f52cae35c8ca30dfa1fcc079872318f12c965458a3922012c864928eb1121d2c761b38365001d2c6e2b5800e9633255c4b4896716233b6c6028b069613202c2bc4b059206305448f4b0394e631bc25e899e95eb2c0c33d4adb85ae3cdc04081a50432395a053c4bd09760eb406080b9014d2b2e122830c958338dc33d4abf923218844894a6984c607d252fc919121e081448646338c7218cc4424a4b810a18ec7ce461b84c6186a32cc80b0cb128662a2896493df12d403fc4b300f501f6392898280f701ec03f807d001d142626684a50a11273622585e89363253449d8b551221223648689590012259a43cc97d121a248c40bcad71e322ef240ac67719de33ea3e1c949051224da3d4c2d51aa11dfe30e8ccc8edb075c10b46e99e8e286478746838aaa2b047a34633972217c2072c0e5069e0afa2f2c69504da1a622a6c49b18d5141e4a18c2f126d13be1b5800e837b32042649022832306f40be416f82de12ac0c84425810a0dd20c8c16f015a06421e3c3b1121106460c8816f002a0ccc43a806300be14dc7fc427f9f8225e212cc2d7055d0646355842482f3244c60c893c82df141c199817902de0ab4157920b078d05be0bc810f02de200c2f986ab0a0e0ccc16b8f4f0ce219cc0c882b3229e482c1b8830d1f42179412282170b8213bc25783991d122cac12c891112ee23c449d42599a0227bc4248c390c4e19520c8c33304c62e0c0fa8f5d061a1f2c0c88019034201841b883750be2021421b417982f205bc401833304b21534319868304fe019430c80d9139909fe283845b08ae129c02386e904fd1a0e40185f30d56141c34184a5094e3404254827f0ce22b243c38abf0e8e42048798f0b13623342341c9af0c2203641d24633866609c40ed8cbf10ea03644d7454d866619cc2a6425982de200c35583331eba0c340d08259055e129c76a460d92222dcc4ae4259861a068416b8f4f0ce219cc3e5837520da021485c84a9094a129c2e08e7d1daa32f4266417982de200c02f825d094e06420b7c6ab0a0e0ccc306816f02f2320412c84c9056505e61bc81d904b205e406d88748c1b))) (q (ReplayFast.packedGroup 6 0x282a651d1b71945232601088c8968b19e45a24105896a04124eac58313a92ce62678b38892f160c24b4d1d8b0634723a8c2b50ea1356e0d1904e8c6718e4319451f895a147a66ac14b19a9132e06884ca82af129c7e441558c7217a2068d26113dd01ee068807a828f051c03d414b829601ea066c0cd00f502ce059807a815b02b403d40ab815601ea058c0b100f5026604c807a802f005c0aa410d802e043200ac01502ad355e00a815482b300540ac410b802a042a6aac9111f46257217ac96b128e44ec17a4d4f87be13dc2764d499e5a20b2243d0a306e609ec243456b89da15ac2b48486915b030c4564153810a020429081529a8315044874d15930e15044be4ce995262462645c6bb18f70d343724c75924a06344a54c718d2a33948614a9392122a4c5dc4c43a10e260260ec36f1235301604280810c82121a5f9cb4f12652fae03d80b10ce63cda5c0cebd0cf52de60dc891696d30d8c67b402b805620fa5b0c95b12122b0c4994b39a51a448c26b8b0701d22422064c34501912bd649b897d12ee39d44a44ae792fa2bd44b345a98b522432569c9591212306449949bd92e2251c064890a895712ac4de4ac78aaa402a549c545121d29066228930943318ec22949db801e18ec5764633906218ca4dfc78b07ad041608082d9009204144e09098899712a42988c810c26444411d8c31086d06660248b7905b613fc5fa8199099526f6254807a91f3035c86a43b79bf20edc65e85e891931444286815d071226fa45cc7a906c61ab2452ced7152621a2413c33b055d1dfe166812f025a487c06a81ba8c9b0a040f78b688c7b172455086ab1a29149e2e483e30efe2a8225ac2d902022b9c5de41a98352037221cc5c908570f8c5ba8bbc86f306dc2bf436f86a224ba03fc8b9126d00f6253803d139618f419c807e842325648b4897880ff12cc25a837903e601ea01ec4a700fe10ac10884ad05b2009c00d803d096612d403d8213059e0b2c07e90a307d6209c8924211895a006c03f842b094e00f421c87b306de0844424884d18721b2c291cb61169d10e600d807f0856129c01e899712aa250c14482f120d510ae2538027003600f44489178884f241c49888f112910dbe78d910884cb0ec44de42119f82257a06dc97301b6265a03fc4b500fd036e48c89db12c901fe00d84a7007a45e403f809580c20dc48e1407f80fe129c06d8047004e12b48118065012a1a3c15782b308b6115c338867303ae105c3f54095894e036c04a84a7004e006400d803d2046019410888a50b9247c42508ce901062e02108c4a7004e006c01e84ad16d61ecc47c82650422020c4628b808423412432683c30b822b4c0fc821084cb006c04088c91701084649b8d7b1886252204ac01b094e009c50c8439084e10ac03d82650d1e00f463d84ad0a4e148c030831108322dac1b78bf3001e2954108809511f218745638845109a1fe43658c1d1ea9286600d84a7007a45e450c82650ce2129c01385c90d1e0c4400d803d23860cec215842701b601ec15884ad03ae3f241f585c70c3a23e4563884d0d9617d47aa4a1984ca19c425380270b921a3c00d8419007a18f48e1833b0856109c06d807b056212b40eb8fc907d6171c3d9861d11f22b1c4248c39191646aa132c4a7004e006c22884390c32099433892510c7b129c00d803d22f110e631e90fd08710f9e1f385be8c7b120c3269253010218f2503c57f180a2e32475c5f5205230aa1c9c4b1094a12b45de86ab0725191e13b821c8727191c353895712d2248449a8fbf050207bc1a88849152a42f482a8c39062209145a787cb07251a9e32386a712661ad44fa46a78d4e24946a0891e8d4f1a9c455886f11be256c50c89c28d4f07bc4fc8325076231c428d8a910fc6202401080bd116e23ac3538b4e8c8f24bc4b98965111e232c47f82f124da07bc404851b0fc62d3c06280bd0d4d12c623d804909f2129425882d90c8d27e61408351152911ee05384a5095a11ec492892113f224ba23dc0a7094a12b423d911b140e242c6a289d2940f27e4004890e93f3151459c455b8fa63052272c5110af606c409e425f92e62464520894282133f0449440a7977a1294084825f0d5627e456686ab0686070463780a706c613941639149107e1b2c7b584bd0976030c1e344e5960a24b47d98bea814f31bc8cb84e511a6227c43189031242247c4968c750652029a272c7550502275a163c55b122d097e08484a5058e097c2b490310d5627e463784e5232d27e63ea8839160a2b5c4f6c917182a258a272cacd18de353c2c584e52435156e587897089cb27b485d425f858e04242528bbd04be1aa435584e50c9608745668f7f13f2156c0ef81dd048a35224fcc9030b52247a2adc32715ae20e4637874917ba465a272c6ab0c8233b40ef8f7f213a42ea13ec90b0b52255a12fc4a502122b342b5853f0d561a84243827d2176097c4ab896d227617dc2a6427d922e24b4758897084bf27e47588f811225025613e81dd04be0252243cbbd0ab6308a163c4b1095e0b1c2b5856909ce44c2163c109094a1aa435582c705a628fc06f8f7f09ca0fb631f8641001d0b1e2528109159a1aac35483ed0c7e121c16382cd01be139448b85a912c5139656690bb15ae20e43848f3321ed0b1e33982c709d90fb625783ed1ade041c50384ec8213) (q (ReplayFast.packedGroup 6 0x6e429444478b9212d427a83e30636011c50c440d849e24c4264894702060ec424d84bb0f6228e43cc87d31ad6216c48384b51291093e26489470206168c43588db114e093c2e4894507621da4206865f0b0a12ec3d587b10f6a28e463789b918721b2c3e98e4516462ee423a8cb9088e1e5a206c103049e17244a284c9128e10344aa854f95fa180c8cd440d8206093c2e489450992251c3b4886b11b6229c2a7840d088f0d443b988091c8a18bc6b6440d8206093c2e484c9128e358c4a2424f881a111c4a9824f120e13244a381030c0631b445689451b222472206c24f081a241a223c24f120e111c206c40d1291111e12782b50206334c12786ab120e251460a87dd0d960ad43d98e08849f040c2aa891d11a222444a489450936111c355895510b6093c3e844478992251c4a986ad0036252c2a084468aab15544cc895305020ad408186ab12aa1ecc293899912a61aac4aa84c9128e25141d88a91095a252a2aac4c9129226644a9894710d6236c45386ab12aa152c4e144c996ea2fd42aa84c907fe23346b38102919b233441f87dd109a32a45ba8907020630544a285c9094a170435589490c3a30bc4aa4ca98992247456b8952919b132448e8bfd0d961ccc5ba8907099224747d189450d5646f44aa832511992dd6264810316ea0b6425a885d123a25144a4810317fa1aac4aa849b0a96400c2bc87d50fae1cb461c8cf51e262d3c0fc861d0be638c42e34bfd9332254a5bac4c9123a24c45fe86ab12aa1ecc5ba8ca897fb2ff44a94ca992620d44264891d1d3621ac46d88a707fe27e419184a712963efc2a28849109a2edc61c86cb03fe35b2264c103099232a46c1c891033135761a781af070132a62648bf59262241c6c1840d91e22b0c20644c982060b5c42e8bef120e13244a2849b074235ac3cc87d718292fbe16b885d09fe035c024812d0a062fd407e81ba89930b5c5f784ff01ae13242664c3d89562f9616b821317c92fbe5f78102899312ac26482af05621a2c0f98ff097df0b5c25284ab1ace2f961658a0f1793069408548cd920e06e408185c910ba21ac4538047094a25242a588f112620b5c48e88cd179212342bf865b0faa18745e7ca7319512f2608184a51292152c27d85c9082a0f0c25584d3042629cc2e08847179d23360dc880f10222fdc365857f166a382419188cc96eb124c3168c3d14e1153e316854f07e2040c78989d3100a241c5188fdf126212d4536894896d7126c722865d0c5e1b843424b2b8206006c4aa886b11b6229c25689490a96109c4488855123a0b644e189308f6f2fbc3f444278036255408184ad1292152c2e484b9120e109c5b5891d1be6037c4f78b7514fa0f0c1a184d30f6e3822577c54518062caa082c4f90209111e5dc87d50fa631bc52e875f088d05a60d68be482c73c44626410395de241c4a6816902061aac0b18953126231346ae820310721cb4252822500823c52577c94d02d20444355816312a624c4626860304062ebc41d81ed23fe365a0b4c10302d21556253894a82d325344aa85450c4e1a544238bb1109230e44258bf7129a2554313886b114e05a2081c0271296040c4aa8555120e15140dc857b0fa228c46384a7f8a8a2d1c4238c6f16aa12ea2aac10312aa25348b38555020625344988a7f1b12254a53fc4f9020a2af453f891c8aab040c4aa894d004e252c43588a7129215546388627108e21244258bb118722fdc0b4d1bb0caa196c4708def15dd025e2a080971899040e4a386ab12a6040c1f8894d0b0621ac46d88a70c0631347c48839107620fc1d58c67176230e43658a050caa05a40f1862b0c5224c41018b2324f22f245554c0d8a0213d44838c0d1291040e8cd86030205343627f86768b4f197c2d382c094ff009c4a586ab12aa2cac53f8846965715146384a7f928e04441f8894d0b0621ac46d88a718ce1cb43a4903303de386c6be859f165603145ca440d881a25523b4c3b10c0e3b0c53f43bd9a1a241a0b1c163077a24743b489530c06195464888090622319c53c8a6f0cca077c5af89508ed3247434882b510d6236c45386790d5625443328a2d105220ac41681f9040230e454186cb0caa196c6b4860709260c743b4834306ee1afc16582d302ca0b5406f8115120d0ef62c185a303de3d2430189530d5625442e58665104620a45458c3914c6278c2cf865b1e26089c7a185aa82c7006c4a58691056a160c43588db114e18a4315816912a21994415882d17ee1b2c3b48163064a3b2c34286510dc2151c8e441638c5218ac0b48583123a229c46d82b50d222544332882d0d961da44158bf71046297430e886b189a0ef45bd86050c0e194435f81631dce3bac2be43bd914e236c15a86910cca20b43658769062220ac5fb81df055a0b544838aeb03720d0c1de476986f60e0c0c2876882d3187c4a7861d0d56254c62688391332319c48e8a6f05ae077c5af81690561365e498886b114e241c626883b107e23a661c86cb0cba39a44744d9189ea011c2e483e315923332223c86b097a19fc0b284bb0cf6111c46d82550daa1e7c388850d07121c34037c5110a1a001409e806f08453636303832303e2398a6c1c4a5129135fe0ed85ea9afb0a1c05e82a09aeb366c2ce859b03d20ea26b6cb231dce0c7437086850cb9359e10984aa8e031c0425e4a0b8066) (ReplayFast.packedGroup 6 0x15ec75887dd1b421b2c0b790fb1c11169e43f862110fe18b431790f30d4e169c01e89ed0b921a440248a15015e13fc6d084a512f227e416c8d670efe0b2c06f83430dd127e60f788f3110622fc68b893d1fce212442689f918721b2c1918d6c93db18844c14549951628e42a4859e8d4f21fc34886a713da368250ac9830a8a34424f6c5a702de00ec43f90f30b9200f431089830a8a352c44b46a790fe43cc2e48a110c421a444af800912260a542d3803d13da12d435349ed90fe284487985c90b4e00f4310898312f2257c4dbcd4b179523be89d896a90ff21fc35585a691b3187c4c18c3312f122e61898a9490ff265c40985850bea17244b280490b4e00f44c48afd12e621fc48c8a9f10c121fe05788eb125d0f66021849b0e1a20e441e8c5b17ee0fec6b58d2b1db62ee48df838710fe0f622d3d0b50b4e22e44ca8b8112bd22e685a85a711722364474c96311d624b246cc503119b3af438648b98b4e189403ad0b5009201d48c3896315fa126c32e8971101e02bc5fb89ec90ff151c50a407590fe22e403a88ab10de313441c883b107e319c61c86cb1f1619747048b351cd2077c0f683111bc22d7c1a78bf291732e04484487f80920b6c057867b107220ec6338c6f187219748c2926f1f1502be16d80ae9027363c4c8475b92ba187c4af45a7a16a17242ab87470b4e262c6268839107e319c365859d17ae077c494875b05ae0ac405a8b5f06222cd448988f9102625b23adc5c91316313441c883b18722ec439687471f120e8449e82030b620f0c32e8225091a0104337840e8b4f42d42e485570e8e43cc30f86230c4a26446268f89107220ec41f8c6718721b2c8d68f8b1c0a077c0f685a7127622ec43f865d164637840db832b0705169e2e48c4d107e1b2c41e8bf705ae2d7c15883110b4e25dc59a89110b6722e463b45a785ae0ac405a8b5f0622006c4c088bb11de0fc42a0881315822eb48aa87808aaf263c30f89948aa704046a88f37048a464c6a79043090217c2248c1330a25123e2a985570dc90b0e5a38bb315510aee2e382d30c8613ba135c5411b7a31e2128c6070b3903862a1848f0af101e648d82bb12560944492875b057624ac03c89271206038430e892b173e14fc46640e19236080c48188d310c6227c33588291042278c4dc8bbb0b66327432f858d0b4e0af4070834d166e2f0c5cf425180f2249c15d892b0036307448d82031206199c41089b9058603a47074079857624ac48d826b0cce208451880791f7e24ba03cc903057624ac03c892d0cce09444148c39120612444948cc720c9124624888cd998e1aa2248c61d1e99094629f8b9e80f309ac15d892b1206246c03c892301d226dc63c40798cf20aec49589031236234c431889f119a06e45758669069e0d341a28829105620b461c8a6317ee1b2c59a8b0500f209440b284a517422482128c6bf1bc2124432e407987c601e412881f9110a1c9449448cd857624ac135891b0eb724bc5248fbe84d70aec49589251c0609ac3ad882d0cd509ae48d890301d224ac00d892f119a30744698863113e3e7c7b982c30cbe0a341358667104620844168a8b1462280c53686cb190e13644d286e1166e0e1c2cd8ee70d090aee16e88d91236240c474891f008606e458287d50fba1c2439686cb0232089415d8e0892ab126c50348e98b9219dc27a892319a2306246cc91b124e240c1018863113e459c49786ab125a31345d78603107620fc0f691ff11d123363488c1d146922b64cc899c913305ac00b471b8c561c6a435c941131e160c62b914a90b709ec87347e18e3e1f8440483a117f2195a429cf2f16b91bae43e8e83015a40b47ac45d792da244c62089288ad3243c06189688acb214c2558f57048a26ac8c9800f20de29f22afcbfb185d155656085d71ced13c608882db09e22262281c4f1123d132605880ad025911162d8826b0b55109e16a8e90881b3e1433f43ff8ad22c6a1e2c3c509150ef65da8ade866b311401d424f8abe3ed2057c0d709fe140c75a4017802e067c6ab4017815e067c00b41878af215ec22288d8820718a43288ec7030d00ee08183bd0b92093c4a986030cf620f45fb8335129600ec6068676866b006c356824f8206093c49883bd0a9e13244a38335084e252a19ac40d007713244a38103049e24c41de854f120e00ec43588db114e0b5c48e83ff066a030c3da874f172a1f8a206c50b0206093c49883bd0a9e241c2e4867709ea1aac680840c8a9f0b6442a440d82060ef412789310992251c08881b91d6215ec48e87d505ae36445f28c6f0ac90ef62648947128a0ec42068955049e040c498854f096a0ef22a7c40d12aa251426489471292152c4fa440d928a00ec264854f128d00ee2648947081a255401d894513b231bc41c8c4d233500ee127840d12aa040c2c2894f1a4e24c42e48f650b8216fc4ed821307ba1aac1b5803b17fa299c48e440d8b0a253c2c38589049e24c426489470206168c43588db114e10344a284471292152c2aa84bd0dd61f543e88a73146229b46cc8db1154a17947b346eb8992251c081824f126216144a7840d128a111c45388db0b4625242aa84bd0dd60e842a5858710b612347f783c309a61ee4539884708de2cac4a545558a961552375c54b097615563d58a391462280c3e986eb1b322a940c785e50af6)))) (q (q (ReplayFast.packedGroup 6 0x2cc25c8d7b0e1a08cc7c4883300762eb439f8cdd09220c3a059c01b184900be0598679216a058c00d802f00de015c059867b1072319c1f885a313323ce442a889109e224940d78928805f02dc0b180b300ae0fc403a806f0baa169c00d85a30c3a104c292853f08ea1504354846d10f622dc4c1890f0f5a0d0c3128a0d005d14960bc8c190bee217c0d7890e89c30214040852109c5104e49e807f120a3a9c38641639c2a02ca05bc0b30cf21ab4059867900ae01bc2d3861d0a9e011c0b1836306d20dac00783e1200242d4162885d21ea0784352883b016e122a0b1c06f00ae18742d380b30d5214fc2a782b50c3a16fc2e08f6515da0f0c1ee8c6b042605fc04c8a671dee00ec8a384ab2292175c41c883d107e18943118a7317ee1b2c26a8d29166a28f2059c05700ea01bc2ea85a70c3a051405981630d562654355854f16f20f6442e84fb05ae24b461581ef220a1fa401d873320420d8c110881503f2101e29c82d287b3153c48b8d1512e2149475887d50fba24b463786cb097a02d411fc02d04b1058e2ea81450166015c03a806f133a34042a7891902c625cc7588b5682c7175403780570a9e24644cb807510ba0b5c6d08c2b03de44143f4803b0e661b2c1108b351c1207e418883431665051600d803d133904663558986816702cc355805700ea01bc2ea8997128634042c285f50c9a24bc448816f0bcd02ce4ca806f00ae261c4a080b3125a2244561891681670a5420340a792b225f4636896680af01d405386ab02c6169c03a80a702321aac00d80b300ae265420382db1a1a051202bc06f014e046400d85a300ae257c437893312b617dc0d7c5410cf615545608839051a0a2c5398c1b09a5015e30e806f014e006c08c85a700ea1aac05981af00ae05120d7c5411db62f3c3ea40b3814e006c08c80750d5602cc4b189411a2a245c5bc89548167029c08c801b16c202cc053811900362d8411f85410e1a05e2065c0e90db21b5437a86e11cce06bc14680cb001508fe00d883d17ee3b6c52e855b121d02ce059890e80af260c2fb895b0936066402b892482c725e44ac816312f9046605386ab00ea0464053801b028b051411f896d18da265211fc49b02c625f44c38d151db61f4c3eb875f187214342e9865c82c717dc466414592be22ac46f895712b2256c4b185410e1a20e4419883d18ce31bc39f8bf7097a14446f7809d02890466053801b00ea169c06d86ab0232257c455886f11be24244ac895b12c618940dc85410bee15ec3e987dd14ba1d7c36586810a2214347048e690652062c13941198b4e029c35580db003601d424d80b31226243448789171db617dc40c40b3893601bc2d3861d008616fc08c85c0814f01d42ea85a712ca25fc05380b301b62464356803d153e262208cc3c303f2058a06dc2d91a1902ce2ea89650092029c4cb89430166246405788eb1b4102ce03a85d512fe126c0dc804301d202cc08c803d0e16267461c8ce3169d02ce4bf8d01140d029e2ea896500ea25fc24d89730d5a00f45e589888127257c60a891280eb01bc2d3861d00ea16fc270867680eb01bc30e80b30c4a024c06d823f063601d4053423f8d5a036e049806f0baa169c30e8aa10d56129406d416387f6288c112409380de187418d82db07261ab430e806f06360b6c05988e9016617dc16d861d00de0c6c25a81630076451c04985f710a60dec5e8912082c7187429d806e812700ec1a280931d7a24ca059c06f0baa265c05984b505b624a4355899510fe14bc20940b38baa265c059878f0d4e244a059c9130baa265c03786ab132a36440b1895e80df1754409806f0d56155a037c0b300de2664702406f8baa204c30f801b0b4e01bc48982db11a219dc46c850112bd01be2ea8813022201bc0dc861d0b0215ec328853f0cf61aa441f83431e1101be30f87dd0d96244c0378bc1166901be2ea88130036187c31587d514e61f4c52e898315ae381433d860b0c121d7c63788f3110618a4172823f12f212944778a7b097a12ec7d586d50a8e1c443cf850d071201ba11fc01b130615040bc8c7905ae0d8c69840b38baa204c00d898b130217dc11f8911016606e44bb8541158615ec49d87d314ba1d7c76e86810a2225341888133154d08fe4cc898b0bee1754409801b1302169c70282db11a219dc4bb867b0a02150441e8f790eb502ce30f8911008e205c70283d905ae48b449d85d5102624440dc85a70c3a20f441f8bf70d96305467c838307021d6c4a68311068613d466689df06120f6c1ef823f01650f6630f85d51026006c4c086230c4a169c33b84f507b21d6a43fc61d0a77277c2d38bbd0b7e17041f4853a8d4f205c494402f8ee600bc6ae89a48bab2b3c2d38621007a175487986910d4e2afc43f82b5249e27b42a288f3110622fc316862f0b4626dc25284fb12f22b246d089f90ee61f544238b350afe06d45e98e7893f307bc3968a731cb208845308a24936f1884688487f9a2e3f9c83a46a7807a1a442d385d50c5a18bc3108d0d05b20b6c4fc8da08bab00f44f6862d0c5e18848798a110d4e21fc4bc8a150a9e26dc2ea4a158a8a23cc45f8d17127a3f9c423884510962a443748a730ebe2fdc8c78e4b01e23414286487f807a27b487986a70a8a188430e84b50636345c75985d48d4f00f44f68a110c421a4455f924f0a8a) (q (ReplayFast.packedGroup 6 0x46a261c0b5011602343ca879d14721c3c08d88cf01ae312c471437f811602340478b5f1cae0b5c50783110686069426883c307f60dfc3ce44338cce20a453191cd1b0e077c2618433056513c615984c38622199c53b8a9a8867130c0478432898702d4045808d0b3219ac411882b14722a0c08d88cf01ae130c47144d18b8e40f41674487977a0e741f5847f1062292a23bc5870ec511d636b821688e719944118a391b522b746ec8ea0888f124c2a1857881c706d40718ca2886b0e2421144338cca28a432e442f87ae35341da43538a8e2382178c589051e1d02168c4930c4644fa128c1ef03ce094476081ea83cf079c36c425fa2ca0b4211bc019047d016e34a805b0d2d068e8dd863506a6314a0c3cb5b090e395a0b1c9cf12d9016e563876a807312ec1d085791c9e134a006c00d034626442c1842f125e00e445684a700b61fa43fa8bd70be6061c01d811f12862eec30e87a10955047e08f868f04c20cdc2558245138e30c40b14187885e311202dc42f125e068c4c8800d046e00e445684a703de1ccc3a7822110a207e4101803b1286016c08fc53319021a2c11e8b8e80b713ec02d8311202e0a8c1dc80b50999016e347861303ee47ac255400d846e10bc49781a312e6264402d8287050a003439589730b0607bc1f888ff111e232c11387e307660eac08f86b30e9a2e4c580411f87562e543598b92801b07bc47f888f11962a2c54788571c3640cc1d58ea1018a003202dc42f125e068c4b98027046e097c01c811f05b225cc08f892f04be26442c181ef11fe223c46590790e821d8c2a987df0fa21ca43dc87ed12fe34045eb903300b6286c0c3425f9322160c0f7894308ea080c394822083530bc462641a383461ab401c82370b9210bc49784ab0352153c10989192182097c01d83778626290c428425f848a15944e480568353068c2558237007210bc35685c9188a00ec12280b70d12405c1308f570bd60ee40ee8dfd0b7a3fba0d1c039085e24bc11b85c903de0ddc1f184f5088e2a842e188fd0c76097c0fc8d6f044203fc39584ed151e06a40d1885120d200ea1bbc973085e24bc0f7823707e223fc44788cb12fe10cc088854f12860a0483c810f13123404767837718de1cb43a48da90976088476b81fb1d410dde767828103de223c46587730faa2c8c2bd8e950932124c21a832306ee0c740ff8a89044110d614088ff111e232c6c5837b029e0d3439586e103d510ce49789190866043c01d83130b261dcc59a44339a024372217c237086a11cc11b8435112210bc16b885d082510be21a8237112210bc219897e886b10d44a189910406160c356816f1a8e00ea21ac6ad086a08dc0b7803b08ee13ec280802714ad11de0b7803b12fe0b5c4c8823711fe223c33b84770ab2129c6f484ab123226240e081b90af612463ea87dd14e61b2c0908a6118f214748d1447782de00ec01388d514ad10d616b86ad02de00e455e84a5177a2d6c5078e57020e121a178cfa7107108de21a892f05e224644b2823712fe274c680849108ee104c219449186ba259221ac96505e22464021843512e6030c0dc8700886b2594178891906bb37a44e942f1807210d41788199125e13fc11b897f12ca07bc4568c450076129c4c48491095609141ae8eab1a663fb21aec9430c3a1f2c722831106ba2022248cc811016187454642f192e608dc21a894312ca25fc24d82f117962624087803b09761eac3d88a3913721e643e983f3186e13445dc4435886a08dc4b2849108ef11dc4c84491886a259411b897f05b2126c4b982f1179612ec4c487b10f6a043c61c87990e9e00ec7228c3710a218741e1892f16ee21f425980cc886b036c2e68039009213fc16c8237095612a46b3877f059603f481e8b7707d626ac4fe90a2846f08dc2528972846f1ab425c82f1097625943b484b905e223fc44788cb0f6228e461c87d31c8a34dc3028103132210d411b44759b26250a0d7c4a90956091411f8c31035d104e16b8be50dd50dd60d08d5685db12ac12289c7159508fe2f585ef090610da0d7c3c100ad058e676864e828b157c32d40b7860e1f2c1ba82770b81015e183836106be003a01cc039107630e44cb802f074d00e601c86ad12e6015c05b89971322162c01e802f094a25fc6808145188e25920a2c997005e13fc2fa8f490ab224ba05bc057132225cc430803d1232011c4c486370a82259427d80b7125e05bc01d802f1232265c2c58c0f078606e42fa8655112a1f8440382ed22c102de4cb802f0bea3d2202bc05712e501be07380e3134d015e02b85c912ca00f44c4802f1c8a203c5fb84a51db625fa02bc03d132e00bc02b80db094a12ac5f2814480af12944bf8d01028a05bc6c185e68073265c02b806f097202dc4cb85f5132200bc01c89911dda05bc7e640b7932e00bc2828965016e0516736892e816f0a544488b5680df1c344ce4057932e1c340a240399e9224bc0b7803b05ae26242c285f511fe223c4658655101220146338d210b3a14fc68081df00720c7a017c0750baa00bc4bf91b1005e01d44bc805700de19e42fb80b7126e153c43c890d05ae217433d8ae7107e02d4365823e816f01d401785d512fe25e42fb86230c4a015c03785a70c3a08cc01d84e10b8216fc1f082b5003625d44bc85f71166239c1f88217001e076c0bf89a50f06) (ReplayFast.packedGroup 6 0x11be018804b08dd1dfe02580310f2d14a6018804b0a511d86018804b1d411d6e025803113850f3e02583ce8e17012c86940718062012c038414f809600c40a7431d80620c72382c04b00622092380c04b14151bae0258ca28dcb00c458541eb809607aa371c04b006234b2370c03100961f6a36ec03111811b6601890668daf012c01891fa8dab00c40258d2e8d9b00c476046c1809600c46e446bf80961afa35ec04b00622bfa35dc0310096348202cc03100960162307c0310096183a02ec04b0062017235cc031110100a6025803100511ace0258cba8d4f00c46cd469380623782003c031000d195e01886bc8c6f00c459b463580621aea2f3c0310d65175e018804b13491756018804b0dc9174e02580310dc1169e018804b0d8101ce018804b00e5164e02586dc80a3012c028456f80961b622afc04b0d71156e02586d48aaf012c63445558062012c57b453b809626a229cc8f1121114967ab844f046d136e4c685830ec113560d0815888570b3c5e482ca844744a44a8413f8be2120460840378d4233ac1ff40358a8225a2019c2f705fa057c09f40318a7200c4501842b148900c63828833006e22ac21588b3044622ec01a803309aa228c018889b1122227c14082c10eaa211c26d8ad91195136e3558ad7118d00c601880331cdd13563828223117600dc45580310066136c44f889109a9136e26d88af0e0a00dc4558223117600cc79a854f1135136e3828223117600dc45585c9006200cc06d84d59cde226a01bc4d5119610ac459854b006e10ac459803309b61ef43cc83f11a5513561f8842b116600cc01b801b116e150426a853b0f7910ae29285570d56232c11188bb006615142ad88ab0b9215546c8889f0de610ac45145558ab622ac2ab86ab1196151411188bb006612d444885551145156e2ab86ab1196088c45d80350062156c44d84b511463efc4f882248ab7155c35588cb0a8a274a2abc8c70c06088c45d867b107630e432a8b4f0c3a0c6c45545558de6227a29dc7991a55088e1118539918600d401886671d1620a2111c539006a00c401b8aab0fea1ccc1114539913e14e446580350326189c55488c713c605bc4248c2d114d14e601a80370d56231c5ff8c4c8a5b271c12292208a4b12b445b451d85161b32287c2d7082602a479b427b964225a20a0d0a306e609ec0a044f186ce0c1c11e83090286019421d8c9902960e14282819f02663314832801b02fe17444d785e90c3a14742928c81177a1994411882110561d7c5018bf709e226044bb8edb088e150409083d70a1e340c3c644f199322ef433288230ebe0c2409984f112d21cbc4b344f199322ef4332882314720c1c11e8309026612f405a84f103ea0cf2278c665104628e425d802510562fdc4108a03137220a44f1875f09e2012c29685390e5e248c49b8da90502327422389a919160af229cc04b127224944ba8c9d1b520a0415c86bb18f63082292c14323e514761b38309060e141464c814b028626bc2f48cc50d56187411e819f0266419400d817f130a26344d783850ba22ef44bd851d09e224fa28ec04b0a82221c46180650876160c60783d30a3a05347cc89a513ce1dec26b84231b9e1ee228ec04b0a821fb43f98bb10ebe2fdc404850f1bde1954211879f0d091416122823d0296050c216806489e315c416944c39f962272046c08d014d0dfe3d38422811f2df44a0408d89a60dfc3dc408b930e250448b8ac312f901ae0318b9080d3012c00f80310dc5019e30f8cb4809f051c032404b811a023c0258c011055012e025866711ed013602480ae8097130c47d84f100ce01a4026806b0096013c0458c1f0c4e389c4028a3110122ec4396858315522eec0fc88d7239a312472b446d8fa60dfe52e8c4c8117022c23688f681170134035804f00d2012c033837f1f56161404581df011e00bc2fa856f0cad11b604581df08d9022e04588d3009a01ac02780690096019c1bf8fab1c4a2a8c61544f18d5623fa045c37f09e223dc04582b306222a6c3ba8c390a09022e27888f706fe022c282c02f1c4d022e28e88cf016a022c04685048a3b0dfc27888f7009a01ac02780690096019c7d5808f05b6215406b88df11c600bc32d880918ce2f52278c4f1016a0134035804f00d2012c033837f1f56022c04685850cca20a4415882d14c62a0c36582250236233c28e82ad05aa235c8e282b71de114761888a9a86ff0dfc47d84c3811e180c72d865c88db199c4278d8686ff147447b808d0a4a05bc46d837f07020d2c29c846c86ff0dfc04587730eea1cb461c84c28a7305bc46d808d011e1aac0068545069615f46fa91c48a4b0dfc04788d3239a1cac531872d151e1dd440488511536197471388db062217cc30e8a8d0d1e16fc2f489cb167514761bf808b0cce20a461c8a630987389c62a82248867180c5c0437f886623dc046837f239a1cc4531872d17ee1dd440484c30a3a23ea1bfc43311ee022c047837f03f208943988a630e5a2fdc3ba88090a4a38ec47d4525811a147635583811c4e34a4349800c86ff10cc47b85c911be022c047837f0e621cb4510880907f60f0c2e3861d1c4d0dfe21988f706fe361a261c08f1c750dfe2e481df06fe19c4158437f91be077c1bf808b011a023c05a84c31c860fec1d885990786238c2e381990c3a233c32b8505944e))) (q (q (ReplayFast.packedGroup 6 0xfaa2b4c8090e5a29cc11081f90b8e0f0c2528d1509a625f21fac96312e2006c24d80090ad23b6c2bc897d0a7e12d451787930f62277461c879917aa197472283f5132a17cc30e83c3110a41946bf905e8ad31f546378a2e8acb0214354454b9072313228dc51b1a0214fc301867b107620fc61c86cb0caa197430e86a906863192295c02f1eb5149e0b680168a470a1c3a0425986220c6412c803b06c62a9c44c8a668a4302f406287ee8a37006c70a447392ee0f2e2a58541001a006c00440358cca208450185831052278c4118a8b105a1b2c3cc8c3907962c1c8bf853f1a02187435483430d6211cc01a84ab0996148a239cfb70ca22c32076c66510562fdc41489eb23fe463c1da80ed0f0111c605a900e882714c4640852b202e1b6c11c43a58a623204295823b046d09ee07d82ce823331344be40ab83de291a004c0090232180c43d867b107620f441f8c3917ee1b2c32a865d0932032c055890e81972efc1d28e691c120ca42af826d0d7102ae30180ab0cf620e46338999124a0b6c4b48c6d12b621544c08a6f03be31bc15880b508e102ae4cc8925032619e405580af01ae0b6c27f80491a1a102474982b1099a2e0c50040ab8972266449280090326180c43d890f0156187413d865d169e126424983a506220c64194832b00762e2403d89750fbe1f9c3f489b915061b2c704834304da1aa406584e714ce24e21d2cf8d0cf901ee25484b906220ca4195856f0f0a32340ef82b301b201ec1768375193109ee403881114ba1b2c5328e0900760d0c45640aba3421954648803b10220c4436584a91c120d0c1848307193202ac137c23d10e9064e301811f805e18c2004c6ad001a00244b48193127209bc172816f04f6047c1aec16f0aca12ac309821306af09147ea427b930600bc5a6411f82de2494172800d1302189c7a48b4d0be6047c4c1426f801a34e401d8193127221ec13789810c4e068c6168849109a30e436586550cb6181c18e426f801a34e401d826f21062492137c00912d22fbc16b890f10ba0d744ad4193801a0ad423983511f82260c0048969032632041378e0906f6243c1888d8318ea2a3411e87ca84df1dbc5188ad90a41064e00682b508e60d44004896903261dbc0e9ca312021064e0068fc1130600244b48e0906f6243c18884ff0d1e47cc30880d5074a12ac44885c9016e31d20bacfd31a862c8a004c00912720034356817502de00ec1ab828904de064c4ad88910a4e243c4ba8d010ffd064e1d884bb0f561ec451889b90f32074c6af4175801a1ab4004893910f62494140876b08e61d6c6808527072503de18e865c80131ab407b800d001205bc55e816f0076243c1a58e090ede28c4132895b1b2245344c04009801a03dc25c887b124a00244ad8175121e15a40c984391301064e31385751e921c1c3b887ed100e181c79a8b351c1246ec32d818f064a1a4a0bac00d096a0b644c08627188a31d45a685531305002625c83f10012041448740f78972003443d8d0101ee256c02483b11366126c71589830326249463a81ef0012243c6128ecf0a3602d405e827b0be61a140ba86cd0c3a167c633905684f719747358d6482eb0b642f585e9073e03ec09382cd03360bfc0dd81750d1d064e4ba8859130205bc16b8413184a00ec43e853d01a602b430e89af073e17a201ccc6f14e600e207bcd0112ea003413d898101ee064c4c340f79302189c43d86e1124a05bc16b8c7110e203da370c6271d9e1b84372427b9a0212e42a788c105ae09ea460c54f121e003468088c101be1ab4463816f124a0b3c16681ef03f20d0c1108a751c11231e01d8d39118741d467248c19a02243c4ba84b91be6104c49248bf9956134a45dc6d30ba922de2af871a91671aac68048af8c3a3ba2456ccf7095511ce4c0862712721dac1018c4308e61a5a290c4a512e909be14483571885074677d8b06810b02140408520839b07340e8826e82bf2824501815e836b37446f181b4915708b41158272914f3f7472b489b913618fc27748a380f62b6c7de489f8406302a44ec4ef0d46122e352848a913744641b9488f809a156627d8558837b06f4255488194d20aca43fc363205e2a9a43cc49b16122d4a430c90d16e6256242bc90500fe274c49947afa2861ebc42f890f03f207fc41b85c1062a187418e8144816f02dc122825d0c31196632c857e90a712ac2528213007d213e4888981158624ea277c36909dd20c606a817c81db174c07685e6904b13f42664621924a3d744a5460b805e18844c940f7859e0b340fc80f68c1325ec8428541003626121bfcc9d0d662ab20afd20d09b100e65fb803880a31d7c52e870d0cf619fc288850d0c1618240af838d08d601441bf48198c6a175240bc9b112ed14e629c8958902b0e4438bc6570e2d204e19290fe901f160c4b5480b8b0625da3f7c5e70ab514762e9855a88e7211c32f87ee806300c428e404b8062012c23940e38096038a128c04b006209420f3c04b03cd123e018804b091d1246025849080df00c4025806e8207012c01881028197012c01880ca8e3700c4025871a84e7012c01882728fc300c40258b6a8fb7012c0188d748f5b012c0188d6c8f3b00c402588c88ac7012c2b147978062341a342c04b0d091e56018804b16490ea60258031075115d6018804b0ae91e3e02580311729) (ReplayFast.packedGroup 6 0x41470a82d90d8e13e408081930aa631dc09684050ad61a8427643ad907220cc41e8c6f0e7e2fdc25e8511177e37bc04e80c682bb02740ae813c8747276449942c783b63042127c695195632da002ca3914ba1d7c1d684bb0cfe1c341d181650ade156c31a879f000907ce2a28c03156505c60b881be83a3107c20d822b0fdd00e61f881af007230bc2f2824f15aa369c29441af8f7229cc51c8847097612f41d5846e8073211c01c884a828f21143af884718de12f40ae8510811718bc0ff8cca810f0ef469f4011884a3042005c6ad03a2002c4c781af00220fc400d81f30c3a18a4315808b056a0b1c5e284f519de0b5c1fd895306c62da48108cfd19f6021c1218f2707b6397c0a383c1068210dc2f642c7802206bc005808b0aea263c0f9862b0c5218741f882c709f62b2402383fb12a640842548cfb07de021a163c011035e002c0458575122e006c0e881531a2a25c4758892d05ae05da045c01112820b1c48b808b09ea12744be408b801606bc33b82c7122e263c4a081d10022006c023808b05ba080c666849507862e2455583111f0e1fd2163c00b035e0edc00841f3801606bc00882c703e6245c1dbc5010cee0b6c1db41f3858e12dc08881d1001607ca25bc9410016263c2c1801b001225f461387bd13c62eea163c00b131e07442c181af0022006c00484b70c0e18141638d1512fa15d448b85af09f6303c56480470786114c043903106860d8c86245af92fa34544458971181e0f4c1e88bbf0faa31bc5398bb1097a298406080b90dd515d62808fb0858f06bc005898f0b0600444458bc505b20b5c48b892d21f212944b882c70187030c3f187b50e9e1e3a25bc0110aea13d425b4575835e002c564908a896f006c68a80110a02245c5df8f0d0fad0746008801b03a2245c25b84f509f634544be8971093a25045bc8bbf1d621f544968c6f05ae4764188802f216a22522b4c7ed100e2ab464e8497098718dc6f244b7801606bc85a802f131e3a7c56489d483a306bc00885010cee00bc16d8e9e801700440058891035e153c0e883d9803618e42e085bf07c20f74608812984e204a2005c1af0022006c004891716f212dc6c88d1512fa0f6427d8047159225048778c27140e1f04246870f0d96105c0058e09166a0ee405a834306221fdc2fe43d9802212dc6c88b7900360f6404544b7802218f400d8d1516f206bc2bd87d50e5a074487c86391576088224ec01b158600220d7c011093a42d42e4898f035e275224ec1af00361274045801b001212744be8d150ce200440d789410b92263c101858311160edc25b86290c5615a42d883d109861dcc3b7872d14e6088440f81df03c61b3c36882b10c6e174c05a80eb051a04dc36f44c3802217244c781af1282006c24e8d1512fa0edc25b862b0c52130c24a81110ce2080c1f88fe316460d0c2e98cf70d9e21f402280b501ae08944b889d10e5515a63f987f50e461ccc365881f164622ea25bc58317761fcc3fa8bb10e461ccc3658809103e3f8c59184b68987006c24e897d1a2a00440d789410b92263c2c1861d0c8218fc5dd800f0fe61fd45d8817f0e461ccc3658809103e3f8c25bc65b0d9e0d3424985d2893b19c400881af128217244c78583076e1254252840112e218745dd8d1d093a1fb42cc81df14722d2a24ac941040600ec8a88a1c8803006c5de8019048a33dc4fe8c110bd6191c2148fb9214207721dbc941131e080c2c1888b125a43e4140849d04422294314872b0e52298c8478a8b151e28244dc877517ae2f7415085b119e22c8c3028325070e026c37541f3922e25044c78583177621ac24e87f512a643e4365802d171106be00885c9131e160c33881af132a00bc85a81d119b22024403880510222ec43fc86cb138a42340fc8e5709d21d041a18401007506be00885c9131e07cc338815302ee24b40d784df007506be0a9801b06c613a410c8c25195a41a40d7816d068105de00d83b716be0ac412d817706c613a45338219002e41a21dbcb831bce395c35185f10bd6114430d425b80362d7c1588177215a488419f8f510c7e096c61a85ee83e707cc33880110b92263c2c18995216a074466c88091022319c365859d03be2d7c1588311166a16cc48b41f38ce200441db8bbd095e12940f986a10d4618fc45382cc83e717245b484b7170607cc2f88d090bd50ede00885c9131e0fc41db861d0c5218ac1fd895306c6333a1fdc92d21f20b941898851218a1d2c547834914c61dc42e98227166a387a1dbc011125a43e4338866f0b92263c445908b0c0e0edc01d90c5062621441a483470e962a3c61c87710cb60e0c0db8692876f160c2a984e9008e07e4110872b0e521cb45458a091012167c2d78c950cb507460178e9e80230744008801b19ae129468a41d192c6004448b849b12e228bc3c987b10f3235aa008c96311160edc4c781d112e200445178ba707eb1da451c86050fa6040a008c1d112e2258c51780110f6107462528963076e263c24d801b001234544be919503a206cc0db81b10f721ef45398a8b0f32278c3ea83fb092a0104057892d131e222c8d79033116d0ede4b1849b00360fd427f8049015e24b487c88eb132a18e41db85690cba17cc0aa85eb098612942ba44c38c72006c22784c30b8e076c2554575899a12ac25480d503b608ec03285c70852)) (q (ReplayFast.packedGroup 6 0x14046268af5107220f46378a7317ee0462046c6790196023c053851b000a00ec14a8af50c2e257418c810480a3014473a80971221014604b8904800b03e40538e150a36023c065801b097200144bb895d109e2ee408282db0faa0c4415780b51605001607c808f0972385428d801b001202340828bb918660ca43ea87d310ee2ec4581805107f20012046c0f912b20b9428d808d0c06049a07cc0f9005e032c047851b014e385400d8009189a20e441e8c6f14e62ec45fb810d0a020b6c8c4811998f212f42bd80df016a06b4095410d989a20f45fb87651eb605e207cc0f9014e385428d801b001212e42e88c25023204bc08684bd097602d41d082af10ea0acc7a78063047a098c2f68dfd1f9619d40f0410d98de152a07cce1501f2190431f800f06ce12e400d80a7184a1744065851b001204640978cc5060e0434137412f85ca0c447a9867f087620e4419883d18de29cc39f8bf7097a12ec28685110eca37bc6d8838908c504360b8920b0356043488f41198972385400d80a7184a174416d887d016a03341c286791c2a0b9428d801b001212f43d58a3918de280c39f87d31072322428685110232384c6d5846281f319e40538e150196023c28d801b001212e429a922f01f2140416d8615189a180c33b817310722b047b68c6f08321024205845f1ea6476207cce150036002425c80a701f212f405a84bb0742187428d80470d4632840978c2519060c2c3dc87d302bf15e43b2848d16fe134a097c0a70ce2180c603915681f3146c51c8c6f0fa620e42bd870d249d02ce02f832f06ea08e2053c999014e133c04780cb1c2a006c004891b124e218c91c8c4d18da180c0d488391076297473b8f89038e2ec461c91ff051a0eac1d980070c6e125c2b487a70bae187c2a384231581029e04780cb1c2a006c00486790a36029c059891b124e218c91c8c4d0c0620e441d8833158229cc36e91ff02be11ac2c885d481672b5c41c8833107a31bc539873f17ee296425e84bb1b5231e42868511177215ec72580b303061c7c609815d050a1c5a059c4d31b522f82053c9371246046440587ba811f029c047851b019602cc2e48c6d15a502ce05384b9011e146c0658e15003600240598c4d107220cc41e8c6718de1cfc5fb84bd097614443b28def013a463c38281788167006c31c81cd025d023e0c98e150196029c02380b30b46006c00486910ba219e425c808f189a20e441d883d107e31bc61c8bf70d9612ec174844706a61dfc5d281b9078d02ce2e484f507c63332053ce15014e224431e80a70a3638542e480cb07b222440dd801b001212e409786430c8a003c05988fd07ba335407c9147229220cc39f8bed0a2206b40ce40b39c2a12e4059419d82660f22097c01b0aca17046128216814f06ec0658e150036002433c80a70ce219bc0c980490c724194626853f107220cc637873f0746143420c81550c0608cc7dc803b033a333c67b84e1025e31ac77c40a79c2a06ec065801b014e18e483285bf0b8223141b583e707fe295409f436b8aca11d2053c02f06d612e428d802f0cf2180c04680a72342049a0ddc0cb1c2a006c25c86a30376172418d81cd8b82309482f408d897219e404641bb8376385435185c11c2a12e406586a303760734017801b20be30941b5c8d10c06153428141cd803616fc2e0905f184a076c1f48c228377385435286a3019619e4338866f0092487c0c98c4d107220fc63786cb074604c467c803a8263006c271800f02623ee40dd8f6d025e2ef400b852d159504c60aa85eb0862091426441279c2a006c004867b158220e441d8833107a0e346378c390e7e2fdc25e84bb0caa14446f7809d087e00bc2e884628197385409386a50196073425a854f1c2a049c350851b05b2012412f84850b7e180c337867b107220f46378bf7097a15ec05a81ad0261049e06581cd05b23854093864309de097a093ce1507b6032c0e68b17096a146c00d8009189a20e4419883d18de1cfc5fb850d0832049a174c6030ca9049e0e68e15019612d428d836b09de0b6400d84b905d2012425e857b0af202d40d6848d024e227461283e501610f6e3548e14839b032c70a81cd07b60fee27583fe87b73854065903903990ef61de831f89de190c18f43bd85ae299c4f98e56876f18e4832831f9aa62ef20e6cc4d107a2fdc28d87650af212342bd88390196126c63784bb074229cc70684d312120f0c7f741059b7619fa065c0cb1c2a041428d801b00120c440c09147154e04cc288873f106631320c0c01b04b1032e0828e150cf2032c0c092390e8e0b5c0a981768303385400d8009020a146c33f88330e82032c33f88330e7e1444052850d107a2fdc41c8c6f10762fb452c84bd0976111c8c7818107120eb437887110f3e174c2f3815d084618941a381cc8197385400d8009020a146c33f88330e7e1444286883d17ee20e45398c6f052a2ee41db8c1300760d8c065831e876f202c2698a591b562f8218fc2cd01be19fc5f68839106620f46338c6f14e62ec439f8bf714b212ec6d48dd918f214342888447231e0e244058977030240cc37540cb85b2032a082ce15020a006c25c867901960b5c18f81df04b22d140bb8e211779032e6268839107620f441f8c6f18722fdc36580cb064e178a065c90310c606e43018d0f0b02032c32a41058972) (ReplayFast.packedGroup 6 0x1b2c11986a90686382448783bb05aa25d416780df01f62cb45bb4233905a1b2c4148c39001226140c6892510f61874321864509de003c5cd890f0cb62bac3cb8b34843700244c2902106c641945268982841b05ac19e420b831a24920f3d1ed158907862c38700839b090c64741bb85aa29ac905833c80af015c0d1c527061d013e121823d0a0a003c2148d13009d067622b89cc81cb3b7c072877e83330c1c1878337002d064e13a8279170e0c1c29382d2831b0c4c172818d1a7226241a18183105a1b2c1c181930a7e15dc61d86a88327060c411818d068e0d24547828306260a7c41686cb10562fdc43d838302c23b5c3498578831b35240c1c0090cd226120bcc3ab0b2e00c43a0414580122c544c241419042280c4148c391b4e119c63e8cb481d3129c1ac86691042280c26984d901d23502061c5ef0bd644642418d6e80e701cc83140b7807224fc482807b80fe2e7a01cc03900f6250a01cc1411276030c4a08691028a24e43468847176246ec42686cb10962fdc35a80b7007224144338183190209340bc8e09166a339c0b783550d260c9448d41838282030c4a08691028a24e4346884d0d96212461c893b0c4e00e448284a30ca9051625380b6818702dc0a0893b0072241443389a1034606e4252893700fe160c2bd8bed0faa1f4c3e8832b1762297451891cb1c262f4c28e40b7828224d400289410072241401389390372030c0b78aef016d030e01c81411276160c49a890510ce246c8cb81ef018505060a28889007224140c18933000a05044a04183807217246698145828a01ee03d91f6828b01ec4a0814500fe24d401c890502f205bc758891a82f3250c01c890512621ecc461414580f625044a1807f007224140a2816f0f6641d466d41458072215c16e885c8283099405bc6ab128501ee33c803902f201ec35640398072050448d4039816e19c401c80d71b06066449d8559056225040ef81a8828302dc0a081cc816f00e427f80b70ced05060c182950d5607bc0f0894300720504499849b094e129449c8937028a187425484ab048a004467b41418ce207bc3558943007213fc42a893b031a1a340a0418d8b06189c423884918ce1cb45d88c390b3e089c557865b074201046494183927a00bc7364039926a00144a088670d56250c01c893b004e189c49c86b50d1a211c4228849109a319c6378bb116aa1d7c61c86cb1bf6356472684c1155e14442868d690cb6181c04e8465071a22c44494039926a00144a086ab128600e442a89330936060c35a819d0af1060e01c8935000a215449989410d56043c49884ad1286126c03f8896807324d400289410d5624d40c6893905b6246c088886712861ad40dd89330a0207bc0f0818305ca35f401c8323064a064c1d9855b03ce1c4439587310ebe2fdc272419385b6064c2c4891b03de082c2cf419385b6246c4a18935031a1ad40dd893303de060c4338939022214040f0803906460c940c982a11afa1d841058e1b0b3e161c290420b95f624d20c9cd7d050a0a643b084c10fca3d8a01cc91b126a07bc6be86631286064c42182a3050a082c34684790b46172447e803907c624da105c1ef108e21146338e611cca1d7c70d86070f39060e0c686b50e8a28c40c141e1923624c43d98e9b1171063616d818d123502de16d891b016e07364cc8940816f129c33182db12361aac4a181930d6a02dc0e6861d0c4e24ec2e081290bd5073627f866305b6246c355894303261ad405b893903de0734188868b094a141c42387491cc211c415141cd8d56250c33182db1236064c34783a50955064e49e860b1cd902de34482db09fe1aac30884a50956064c05b8a4083770fc45dc819d8faa31bc1d1418d8036043c4a1818d1261064e33b86ab05b6246c0c984590011064e49b893b1286189c3ec88670d1a211c0f786e10dc5060e49c86910d1a1d2c531874d17ee060c2d18111032624d45dc89330a02088401c81f9142e24da0c9c9390d221a3411081f9094a170430e805a8307172455a4179886624ca03dc9050036001449a8c4d107e1b2c41d8c391072319c30183f10cf2219c4cc8655166a197448d861d005e1f3c24c807a82e7082c1a682bc82e30dec0c28382804724843d48966803f007c01182268283129c004412f841a1c9c2b7412784422a1c756411992d6001451d4105a00e2cc48fa40f9848a32641e082368197108c053c6350f45025e0a089ef0426395a047c09b057d01d64cc892280a3086c10e864704f233da015c0c70cae1bda002c051000a19fc41d8c391c7615dc015867e80a3001470a801b0012151c2a1832b065231343018839107620fc6338c6f18721b2c79c86031a1e156c2e9865d0caa15dc1368380800b029c0288005011e032c70a8679189a180c41d8c390caa18742008074811b0fdc43740518076001405382951c2a006c004846d0af2111c24c8051107220cc637873f097614341c48603012e01d42e88423011a1e9a04bc8330e7e144409d850d107231bc25d83891ba2296404b87610ab616243cf86bb0845025e419873f0a1a20e463784bb07122964190808d0f4e108c2aa86c4811b1be41d6405194ca00ea002c51b000a00ec04680510eca2fa45324051811a385400d80090196023c00280510075023604686791c2a006c00480cb011e029c28d800505b6))))) (q (q (q (ReplayFast.packedGroup 6 0x160c49c80fb130103564b480091742261205ec07d12d200244c28669104628e4545801d028a261c4c4831504aa2784492894b049a0cf45c18fc503ea188440e8cdd1302190c1f085c680fb01f425540a783722bac59a87970b01019e8c783b4803b2624004898510f600744c080fb12720a04025866712d220843a0858504dd012e3348823151e2a2c6c68e55009500761198987001226144c4801d0b16019c333861f0bf2208c41487f913c62f7c4e281f9203e06344a5887b050a0a1c140893906c60b4c0cc82290bc211ac1c680a70841019e004898510f602f41438066817b002480f898480cf162c333861f00ce208c414849909261fe44f18cdf0bb62f7c4e2838d0842072c053401d801226140c6894b131221ec0cd8667104620a4410882d187226e436591f9003a0d0c1b1881312720a045938ead0b6a082405e87630b1a16942f386530932156a05ec667104203ac3a086930b4a32d200ec9890012261411989871306066c3338823151605fc00e8583052e167200ec299001226140c6894b0cce20a461c91f9105a1b2c4108a0310f600741428287050224e481080d50a7e0a8200ec009130a199c4118a8f151627a40ea801d12d202f436b41d5831a252c0ad8d71135e25a43478307047a32020bfc009130a08cc4c389830336199c4148c39202606344a58337202e27244c48009130a06344a58cf708760c443338829187247e44108a0313c6208c5478a3910f6271c2f48229048610a4216800f013205fc4ef89750d5214fc00e814109a625a435983d11bb20a142c78b1f03aa0794375419b8466262400489850cce20b4365827911ca09e400489850cce20b4365882913c6260c43d81e90c3a0fb40bf819b0cbe0a141438281108216b42d5893903f21acc51f897483d3261c4c1827904f60a8c3548279001226143338823151e0a7412989e9031a252c4c39017087620ac5fb88211406260c43d853f057a25d48548db11bde15bc0f48634857b06344a5833707fe090c7f642a3801226140c6894b0cce20b43658821140620a44f1865f050a0a1c14088411272408429f82a3039a0ffa151c87b054325d4269838303621aca13dc009130a199c41686cb10562fdc41489e30be606344a5887b0d1e0a64183823d190225a468c827b0cbe0a1414088411272408406a853f12ea30fc51986b284f706344a5827b060d0a660c682a1129509e62f98983130e06344a5831104f20a64150c4f107d90a661888009130a06344a5868f0cce208c51c8307047a32044b48e8d04f717a40048985031a252c1218c990cce20844dc887b009e2a9c35489390a7e0ffc0b983cf12e909e60048985031a252c1a1836312720a04802426f803a260a120c2870c6908ce004823283a730a40fc89ba803b00742554183977a091461840d59cbe408412183fe80fb00244c2807d162a261a03ec009130a0d6400e898300fa26246f489b51462280c37f869909ae26041a1876b01be29f203ec18310562a0c4118a8b001226141ac801d130612e40e9892500fa17d41688b3d03be03544c080fb1272090419e80b501ae48244874241930600244c285dd1295074e0c1882315160074615898281ab20a44f188230ff2187c84b8c8503f227fc8d481dc806b14cc209401d80122614334882d0d9620840e9801d01aa260401a8925031a252c1b18939050236b201ac20b099600244c28359094a00741a180d51302160c01a895b04822bac48742418012261427e80d7099a0dec1d083111f22109c8bd4239935e1a2480c41d3931200741a181d30305007600e820b828a261a00ec01d1bd2060c4108a31003a03544c48bcd1301007610589250472252c06a8981094a25d400e8009130a19944108a031052278c2c1887b0d5218741f68a1b1de22d047cc817f0522155a11cc2451eb9082e06a89810b0600244c281c110f60634334894b105220844168cf71932278c36584a50c3a0fb41888aad12ea05fc42085230d65007600e80d50d42024624491190ae5007600c813f03b233dc4a5801d090217a404889af0d12406410540918be6252c00489850122261a00eccf71296006409f81db048203544c0801d034e0b4c49c828901aa260400492331309066e450882281ab0064132863901aa419409f81db048208ec44285c10ac20ffc13783eb072a05542018239099a1a1c22e40d580121ac41328639094a0d0c06a826f0be209044fe84d502aa0f0c07d89390012261426589af0d120db4074819b106109be1328639003211fc7e58c1107d60e5c22781db0b8208e420184cc81ab099407d89390c7200244c2888503f2075c0ed85eb0be21144336882113720af467f82811296249406a85fc83a7074c410426580121aba11cc0d5129603ec49c80b5001226140c6892501ae243c17c835881ab18e4004898519ee09141a185eb0d622bac4d780d5121d08ce589898481f703ec1fd8085046608e416981a718d6409c2e342398472099416a890f037203ec29f8b9d030509960fc8009130a2494334882914c6154211cc2330012261407d83fb12ea14fc72082cc84671a9407d421b847209ea07dc0fb03f2086c4a5818d124a060c414882d0466298c36586a904420d0c16281df16920dea07dc21b1296060c11986a901f608e682983e50b8d03ee10d894b031a2494410882d1406) (q (ReplayFast.packedGroup 6 0x3854005800d1c5a21244268c390d96030c188813711ca0c3a09bc023094a05c2061c023006a05fa056ce1500160024006802303f2084c0ed8de9094a024423c80c3108a27243af8acb02661442048c00d005e38b44008849058630e472e402381221ab4048800b000a043c1b1813f107e1b2c05684cf133224840118259225d02b608780910016001409f80ad06c630940a981370432395c4cc8920827f001456b867f04b2248209bc0910016146c0028967021e0024419883d107e1cfc5fb86cb0a223b6c0998957154e153c188912e815b024400580ad06c604fc28d810f000a25b400485f70e1a20ec4198c390e7e3364288896b0266138409b8b84827f00144b6802f0bee1c3441d8c391c8a33644ab843912d502b6048810f001a002c0028d45001a00140b14091815a00bc0b7917d012202b4017816f021e002409f86ab001a075453f90d0827f02b408786ab03ca003209bc10f184902b6087809102de002409b80ad184a052c0c985750d560034680804707e20664439896b12ce04fc4238b46833306646d186271a35066634a8a9d02bf057c3b2419382de043c004819306860d8c0cc800d1a02037437480df03563cda0c9c16f021e1aac0068d010326073416581ab85b206aa0e6c1cd043106ae3138acc8327002406e820501be0b3416982d903f20b0c566414b821e024461280ad0c3a064c10c814b03320b4c16582d90d5602c488c8fbc8333043c004834306c60034680869d01ba211c4248a731872267c53f89a28297043c0488c25015a064c10c81370aea011c0a5836117ce003c23e841508220e645f5419386be064a0a5c2d3026e15d402380ad01222d9c834819901620e643398e88815b04dc087809102de002461280ad0d560034680856d03d2153c0a5861d0356037c1028a5f0416259a0d5c137021e024461280ad0d5615b400681e90a9e052c31d8047059a0b4c2de867308a5052e7b285bf15da0f740a580b1061206ac19b81be83d3043c0b780090d22340406e817d21be1a4400485790936247c0d78eb11e1e33a406f915282fb1f543e88a731462093a06ec96713ea2562056c10f0122309409b800906860d841af836301ba276c0068d010c76433c2df85e90be20f0c1ce85f3135e27243438305015a05f40d6868312b2126c40d4137812204dc2e48049021e30940b780090d5619c4337800d1a0215b40f482cf059a16e42dd834306c22a645468739111a3d1c422875f046626bc66080648467018424f83c483d302c41ce839f03d203f4268903d059217a412f8611218d07a606f888d16ce3ef410281a50c3a0c244e485e8826f043c0488c2522ba043c0488c25026e19c40ccc10f03320b2c1218218826f043c00486ab001a02446808c2501620e1406f85cd06860d841af90b1001e211c4228849109a319c539875f18720fdc8b685110c4e11841a185d1026607a411481370a1907a661889c9061904de5d88dfb0caa110421187a70ef6001c09b85d704021c6209fc92112ce07bc3714091899e05bc087800903d20fc421c8091005e1d1c355800d0a8a2ef40e0917d03aa1a54423884518de2ec438f875f14b2144428680a5155a11ac1c684c2812307a427a843902de043c0488183177a1e848c981930d56193a048c613139207dc5de84af048a47ac64c91931cbe0b241ef84ed012204fa0f4c16f09610796002800b02de00240f2854f0b9210e468081e884173ac449141e9805e011c868815f985e211c4258c6f14e62fdc25d83a102bd0796002800b02de079425a847a83cb0014005802f02de0b9433180091a0208441028c2f043e211c422814718de29cc3af84bb13b2144428683ab1a3e247a0eac02f124e39b44c541cb8e3e49620b8c03d0d56340433180fb1c5a21143fc8849187205c4255817f06222134365802f0452076c17f82cb05b2066e4fd8f5482ff00bc6314171806a12aa0a2c03b12a103ee006899a81cb107c20d87ee81ab0a2477740bd8c4a1952047c325053d00b61678b5b1e6d0026004869104c9007604f808e8013082c0048985017a243c335882d0d9600b433c807d0012261405e890f0cd620b4365882b17ee208c51c81b9003a21ec072860510ca16041c183810f2e035435f40e580fa25a40048985003a249407281df0cc103960048985017a243c3358821137220a461c898923ea2dec39289810cbe03ec49c86550cba11a407240bd8012261400e80bd028a199441a8823105220b44c38c390d9605fc43d86550cba0dec1c1817104da0d0c0db86210d2608a40f686ee831b0b541b18caf154e005c166417f8012261403e8969017a05143328823105a1b2c41b8939003a24944c480fb130247d40ef90d5016a27420a2c009130a01f44b48665104613cc03e8009130a25a4332882d0d9620ac5fb88211406208c05e801d124a262443d8763028a24e452d828b031a0d34303817f036e37bc56e8581075618dc35c418d86fa401c0db817f8ec22b720a2c2d5028a25d447287a8828b03ec4c08009130a0dec1a182cd0596037c0fc84d7115e28b2075c54905e20eac36c40bd80fa25a400489850cd2208c51c80eb1a1e02f2075c823147203567708968817b01f44b48009130a19a441089b9104600740a28111131221ec76183b10756256c05e86bf0ade156c37a80d5018e0bc404d86d907e6) (ReplayFast.packedGroup 6 0x43e43e88a31e6d04360088334821311cc4ae89d3122103e659a80b39b661dda040c0491382010c008803b0cc6005c48480b301f61aac2528080817f0c6402940b38c4e14f200bc0110076198c7048b3506960c6400b40438092257424d80b3017e03e449389c1008624443ea8be281f3004401d8313166a0e0c0b48910817f00443b987491d46010e39687090166257402489c105ae24446aa81b900861fc2059c0110076198c55880b301f6173405f877114ba299402940bf802200ec6ee8e09124e234448840b38072004401d8ab10166377c70489271222173446840b38ede129451880271f7e002204ec011007600e41448e8e80fb014c0088e750075008e0ec8248802f016c0054011802200bc04e807d0e8e005c01c8023216a05bc77e828114a5027603e8011131600bc2fa83a71cda201c49386c3013902860028052813b05bc00540818016001413e896a80fb008c03e8011002e00e417286630c06002c01e8efd00121aac00685450101023e25380088047023c35580230022023c01e8d01005e00346538694811f002c008811e80471294011407d802e008c6c1816f00161294008802f002e146c08640578af20b7c2bd40238046001400586ab00460014005801700720034008816f021e0024172866306a21514040810880470044011800b02de00bc8be40538d56002a011c0110a5625b2008c01100160014029810f00ae008c03e808f12d618e46678bbd0f4227f40598d08811f023c188807d0022002c01181a903be0ab416d8b88811f0044005800500a6005c04e896b007219fc41d8c3910722ec4301849718ce39340d4814d10e6023c145828d01420d3c15b85d515560e1c01840a18cfe20fc365840d166206c40db83a90bad027602980110016001433f883f0d9601f402b8023002e18e418d912f13be333c02484f905b61a94098408f8022002c33f9137107101f602980110016001400b803912420a04193913d1571008e008800b000a014c439810f0012005c01c82e50a36259c011892105022b5c1938f01107220cc55c87550e3e1cfc79181c90a22143404e881502b9008e029801100160014087851b002e00e44b38c191216309416d8023019a21f2011c053021e0024008800b0a36008c188867f10661cfc2868419107a2fdc41d8c3910721cb47a980170a6a0e741cc80050a3600e44b38c19121601f42f4845f0c3a123471c407d88ae3b6c4ab88910a0225ac207918100820892011c0530022002c002810f0a36005c01c89671832242c16d8c2500ae002464b82af019a0e741cf807d10661cfc2888133061a0c2411e80bf004601940ce848a80fb0044626800a80af1ab4008c011177a1aac03e805700a6043c004801700720b94331800d01030a0456a86f3178e2edc4238845043e073c3a4875f0a2214340508189072218d438a815d011e04f203ec05700a6043c0b780090ba2005c01c82e51242248c355800d06de349434186e915222114425814701de0e1c3af8bf70ef9016e35580fa80af014c08788b2804718fc05f401180a6043c00b8019048a015c4e489af19322b2c0a186ab0046004202bc053021e0024355800d0a8a014c0878009048a1aac0068f57083230c43d08c2502de11e4422875f0a2a04cc83490af2086216c327805708f613d4540405789f213b41f1839280a7005c02b81370c3a1294253807d09563264834816d0266014c35589af001a37a47ab805b0832373c422405380ae12ac25380f900ae12ac64c84a50016146c253807d20d204cc18880530be619f4419873f0a21014e02b84ab19320cbc252800b0a36129c03e906902da355c04181330952005c7ab84190a2a1f1c3af8a730fa6014c27d84ff098e19cc33783eb05623f142e18b390ec9014e02b84ab20d2129c7ab8c9902da355c041839700a6020409b8017099a0a9c155867723d616e410e40f9a0d232640b680f8827f0f241f6413780ae22b2044cc1709ad015e2558057060a129c254837500c208fc0d080170046304421286ab1f71015e1a180170072129c02b84ab048a2b2c2528053026e08dc7ab87a1215e30c4226844b0c3a33741e0800d1a02193c34f884710921d5461c80c303f216f47f780891c8a247a09bc4ab1596272402b8fb90681014e12280530a4902fe1b38365017d015e253800902de002c1a1801709561294565831106620bb430e802306ce003434b884514ba1d7c02b8f570832146c2864057956e002a011c3ed1e51005e01184a7002e0d8c3558057026e2da464c9069048a0fb40b6906f14ce03e61a080f8826f12ac0114057804612ac00b86ab06c6015c09b82d3239e32b428c816d1ab6355a09bc01706c6008c09b84e905b204fc252810a827f48bc0d39020826f076c0d18cac80af005c017800b06c6008c53e8213094a13a480482d900ae21fc11483110c063bfc361883b0ee21ff40cd40178046005c25540ad9c8a256200bc0ad00463854005816f0012005c1ae802f094a04dc0118e150016005c1ae80ad0b92317c860835f14aa015c6794137a1a20034429867119360b3a00bc00d0012151400b40c3a3d6098487581f6802f02b470a800b001a04fc0618017026d030e4248c39004600d40b7868f0186184c1ab4017866e0c0400b82d2827f11e47164137815a3854005816f026e2b2c13091ea826f))) (q (ReplayFast.packedGroup 6 0x21c16b802d015207045ad8e5708560d0c0d286ab178a0dcc00682670a8a31c47b08847108a0a446288c670ebe0fdc288850d02720e342358818815f00cc22c409d806601243a380110076021c16b809d015e1aac00590b503021a0441c883318ce1cfc79c859d0b36077c1588b5f01b20cfc252824d0956146c288850d03820e2421f86d4815f012401782d700661d1c008800d0a8a31c44238bb10b5a07e45078e57034a1294085810e813b01244b6890b002f00bc2fa865517a2005a043c039002200ec1a28011007600e414480490066275c3ab89e30e8e00bc5dd40498066004401d8049010e0274057896b12160bec8709216815f00cc04380270012012404e80c9002200ec01c82890d5600343d9854503fa07cc34c8847109631bc3aa8bf7097a296425d87511a7e0e6c223801d02260e2c29d8910813b00cc0438049013a009c612850e813b0124043803305ae027400886ab005a041c0c380a8813b004401d800b000a35e2043c04900660044252808705ae043c21581d703b6083c1588b5f01b2271c44d8a67021644643558176810f00cc02484a5013a0124252803300221aac00687b3010e42c204ec00b0a9600e4008803b0eaa452c40b40578a362c4448480571bea005a043cbb50139012604380d3015e1aac02480dd81ae13fc16d8d0d015e00442048e9105623fcc26640d3810e0b6c01980110d56046400580050c0606a418181df04b502b64b58d0b1631025e004800d0a8a004463880dd108e29cc4cf8a7f16a1021e00682db0066004404b808708b23404056888f01a630944d7857115b6203472b40ad802200ec70c800a810f025c008803b001a021c005851b1c2e336a043c0110f6600e401980970076003416d888f2162009c423884b00123404637875517ee07f4043880b17721ba425e857b22ee037c05a81ad0a0204aa04bc0110076003416d8033157a1ab401c87b3111e0a2401380090a8a336c42287430ebe034c4d7850d0832047c2f740879b9625aa019c011012e00cc043861d005e02b416d84b50d5612b43d9800d0012151466d88450e8604b47f680d381a6209a096c011007600e4144811f84522e0c5a482f6815b025c3558033010e02b430e802f0636129433884ad001200342a28b6500ae1f543e98c6f0ebe12f428680b508320ac45c185f0815b1874017831b00222cfc1f385c107d212b41638486811700242a2801100761a544258bf719922a4a043c033012e004401d80870116224425a86ab007200344d68847108a2124637875f187219542568009015a14f44ab40ad8a8a14440fe8a591ba204ec3668684811700cc04b8d91002200ec25680090d5600342a28b7100ad021e2528033812e198c019805a8107176c45585d88067020c008803b0d220d2c01982d7010e24340ab8e091a023a943bb40878106025c019808b1012316c4488011023e259c4ac803b042230dc1e1808716ee187429e408b9122256408f80ad169e187401785f30bd62e0c0438b5f184a23b40014033802200ec041834b10ee00e43e1808b00662434448811f12b2259c29e862d1ac61dcc4048837062a1eb2019c011007600e41a587c3011605d43488e0916da1dcc3b8876f0e5a1d543a18a310ea234fc4d68f1b14e207e430e85d70b821c4c39b85c9006625640e28fa2812f020c008803b0016001404b812d12ce146c08f8319121a21847c387dc825b025c024814313821ab425283bc81a300e40088137007503260058005002200ec17d89bc812f22446c888910016001404180110076259c486885d05ae032401c4083802200ec09880830012025c00580050632299441e883f17ee1b2c76d8957112244ba04bc131012e020c00480110076034448586ab16da0032068c0d1012e011c0418009012e198c02d85c90796133c0d7817d117e057a068c131012e004401d808300120f2c5b280570faa1f4c3ee8c6f0ebe1b2c25d851105d60f1a04bc89105b6020c00483cb002200ec355800d012e00e43d98ce50d061ba4423884b0786037c3aa8bf70af606b443685c303f223d204bc6ab001a04c4267889105b600440418009184a0124043802f185e081442380df14e6283c5338cb7042a428c1b983c3243e19bc824408785b6004443e80d3019a26bc1cf8c7320e20ce45af40838262133c008801b010e051c44880830d5a00f428f8097009219bc90f8b9a8107006c35683cb00360034008803b19ca212461c884714e604c426781471122021c01e80d10966134c26b83bf0786037c024814b0cde1ce4096808301a612844d7927c829727bc01e80d1112219dc01f8af1167e16fc3b686550c76462c2f987a4828f04c400d8087001a0f2c008803b02ae33944258bf7108a1d0c4238a730eaa31bc26781310036003428583cb002200ec01c928b14b2135c7548def03fa03bc0f04087801a0f2c26780110076198c16d82d700721ecc6728289010e211c425884d043e32940788c6f0eaa29cc5fb86cb09a63b8c0fe8ea91ee620dc1c7831500e104c6253813100720024008811f0796133c01d81470d5600343d98adf108e21144248a730ebe30e46138dd110be052c29c855d0b221f820a5c1310072004401d8adf108e21343658755023e133c2e487ae828f04c40a1c039002200ec0058137832e3132098c11f099e30f208fcbef1b05) (q (ReplayFast.packedGroup 6 0x18e42f58155090240c421489ab1f9e470c255805f0a6d010e09685a300ea218c0168043014a199c4118829104220ac61c8a6314062fdc0988079124604841e18c09125222140fc88690442078c23b811f8242047c1bc865d0cb61a146d389be823f048463c849309320f5c3c686370abe026c6d581b718b2059a03cc12d014a247c03a8667104226e402183e300da246c03c84f7023e13b401bc037177904c609680a5123e01d433388211372010c29f8cd107c601b448d807909ee13b408fc0df01fe0b048138ae8818f11941eb87910e0603cc6d58510814b01d43368823147204c466884a513b22482021c027029e01d409685a3005a047c4118821105628e43af80a514062fdc09b814312422e8425d83ab013e031c31c802d01ca2ef474d87a1048a272402140c780ea2e844918cd1187e09ac6f783d7018e1be43c84143826e04b403a811f1046029431c882114061d7c2d18863005a12941ac84ab19a231e409081c101460f0c60d8b770a2a3a6c09987a113922b2a09bc075023e208c41686cb10562fdc4108a03105230e451c814f10c600b44ec849b124212941ac84ab19a231e40e08ded0286028c2f3813704da196a052c14f014a00b2098ca9700e902964948efd00ea199c4148c39017a20b4365882b17ee2a2c32f859d038e3c143fc875f10c605640af85d50bae1e1439b80a50262058c28685df189e08c2052c75f1472029404f84bd0a26058e7818bac82bf01d4333882d0d9620ac5fb88630362151c594857d0a22062c18e41598cce20ac5fb8f05052204c40a5841f0836001c3c48f030769052e3fc875f0cbe177c179851282630eac1a98818825b053c0a5812d00ea199c41686cb105230e4411875f14722a2c09886790ba2249c91c8863005a05645bd91ff0b3619741d0848d0886057c1c0838316520d0c1738311123a1afc66183070612056c0b28065009e26bc25e845f0a6224820afc443036215dc2eb850d0ef610d20acc14b00ea199c41686cb1052278c61c88230ebe04c433c89272472218c01686050c0e05640db855f0b261d9c0d881b70bae1c6c420865b065a15dc1774159825a181c30285f3029601d4333882d0d96208c51c81310cf2218c1c0838306860b9c188891d0d7e330c0b2868f097a320449041379dce04da0a1c49b0f360de40d8814280cf1c6c3c180671c9a19442bc41578cce20ac5fb882913c62e8456e83ab06a60f540a387910f1602ec2d3868523fd053e03a866710562fdc223802c829701d4333882324721d8a0a3c3d50f1a1e4431b82070b4d050e2e981378d0a2d3a098c92d162a01d2096c0751c0a0f32095cbbd03062c7464c411f8cd201d208cc3bb04ee1ea2089c0631ff100be3d0802e802b142c00a410f8a16355a086c50b02b1042e28584368077197c01d401f803e07aa084c14f1b1503e679c87da8037006c0c640e587f60eda010c0210a4101be1c3842e8003000403740dd804a0ea206dc0250ec1013e122804e81a72a1404840d1899612aa002c0050c1103260028508817f001411140b3800a3752057c005230502b600292148153001487840a1800a3e6a04ec0051169025e00282e0812700141714091800a221a046c0051325022e002893e810f00144b04081800a25ea03ec00512dd01d6002892a80e3001448a405b800a263202bc0050b9d015600285ca80a7108c289404d89ae028c6d587210e761442024c00509b5010e18681330a2610642f8403d87fe1a94659403b8b0e16240384009803631e40044033829a0dfa017c5eb009e17a2013c0050d61005e002888712a2264c09d813501c900460028bd8801b0014357400b85123a02002c01700a60344006801100763114050800b094a0012005c00d002242f4355800d00220ff40054005801a0044019802f1a7600cc017800d002200ec0028119188900160028011005e003469e4005800a002c019802f004e00243318a7f00b500ce0068011007600bc01980db002e006c00486ab00163a14005851b001a01d4008803b14ca20cc39f883b187220e46338b111ba21444286808d027204ec01e82830e3e16342c786350c6e1c6c02a8fad0add00f6006902b035210fc1c4805880731b5428a4033801a004401c8f7b0066003401c890303720f2c0598011007602fc59a4039806600bc008803b0072137c4884039802200ec18983cb037203e2019c00d002200ec4918377121900be00b802f0a9e1aac0058011001a313441f86cb228e00cc59a8902806700340089147189a178c41c402f8036002400686ab0016313403a883d17ee3b6c4cc891e802f0434006c017007a00342ac80dc801b005c01980490e8e004401d8027001200bc002800b0d5600342a281fd00722af40488e2d03f2211c5078e5714e6037c1a18d9904fd00be019802700120124017801100760bd465886ab001a151434d403d806600f4013801700862344056800500161aac04b40438066173201ec04d002d00b600d8008802f00b43568017006600f40218108807b006c004803d005a002c00b8033009200bc02b807d01021dd43bb8c3917ee19542fb809280fb16a44ac4057805a002c00b84cf00ad00f603e8038805b1aac024803d002e00bc045800c802f00cc01689110066012400b898a805b00cc0248747002200ec0578009013a12e4002800b005e) (ReplayFast.packedGroup 6 0x1294006868f0be600fc02f8011015a01e43a3866d10462a2c02380550b360e842638e8880f312ac00c821300f20aa40ee825d0496021458b4011808e017c01f801104c6131c07486190786115c45e40e981d202da01fc1bd007d04562a0854512fd03ee3d98a510306250c613897e807f03ec34785f300be3604255823903ae077c02b803f23ea3c0c4ae40fb801a1a3c07d842700be19b44158bf7105230e42f9802d06b204542a08e9719b2183207dc4a5001a1a3c2f9802d00be03ec06b84ab20462d8c02b8fc503be1fac03b40fb8be619b44158bf71042280c53c84b901a20d640a0854102422ce48c785a3038601ba068c66d10562fdc4118a8b15f241f42a08e9680ef1d1c5bd405f80be01dc06883110666000c3458689028a04bc25283b90102050c07d802d000a01ac25581c100b601c40dc8091166a12443b9857f14e6123426983c3015d03ee001868b028601c425280810666051418880fb0696440c552414381ae0602097c087025e00b40a1808100d60556619805a82870394083412f828a03ec1a584a5010200145528847109a29cc365877900e223e416a84ab09ae075c8d340e78be226ac08540d181ce017c03b800d01a204ba083cc05020d04be254802d084e01c40dc80910d1e47cc2f986130c22036415984a503be00147e28b83103621fc2468145028638243b9877518ce30e42d086550742187426685f1013a042c23f80ae81cf017c03b84270952034434791f3197a03640644077837a04b4046805f01ce035c21384a5000602040c0808700ee016c08ac05710a5039e096808d012201c40dc811506220ccc0a28163094a03ec0408005005a06d44548b3510361dd43b7815504ae1a4c09c80e70329045603881b9025a023402f8091001a00b434784a5010200140568145036a22a409780b51036055470487730eea1c2412b811501ce1a4a0aac3490f2e1a4c59a82570ee904be454868f094a06e415a8113056618640fa81df1f8a10ec0e081431c121dcc3ba872d1872095c1108cd9025d050e1a1910b0d52187444a87970cb102b643f8e5f06c632b41388cbe80cb47cc06c816680bf0194006818701a2035c04584a500be0c4419980030d1205140c08057105e016c04ac1550c721efa02fc0d70d221744045868f0be6017c27e8b63099a077c1d085a10fd22a2c39986cb100e0884591865d0caa07fc10184930efd017e34791f300be1294002808b010e126c04a81450be612945b180571f8a19744048755007e02b204ac087094a02040a1805b0b06227a032c1bd02c603ec059812d011a02540c380d7031206040898064831300b42528081000a022c0488087093601dc02d88790c4a188c0c483110666000c05f814508760d140e58139026a175c2e28bd10cb9062625284ab16c600640eb80570f0d050e25280d70286044c7e280570fd607d20c3c16301f600b40458071094a02040028c270f821ffc387814524120ccc05a816683072fc448c4181877220920bfcfc5059d05f62a385d682ef441404641758ba204b404885d903a2176a0b8d18f00dd05be2f3868482db19944148c3919b105a690591df232104060808bbd1a9e473c32584ef0d51059e04b82ae82cb0abc156920b0045058e348800c80470c347d0802282bf0ccc7ae8a6b24162e0c159414f9d9a2efa0a4c1b7036214720a1c33316c504de17b82fd0ac604e42eb413187a20eac5d140e38ebe1d8c288828f0da9028e16a8823104228e450184bd09ae02d406f90d51bce0b3a01cc02f0e8e004c021802d025a04c42a08039014620a4410882b13c6280c5418bf718f2048408b85f50c0e181409b81491316244c0c78c7f07a2038a051c66d025900e609682d50cca1d1c01688231042280c63c80df143e0b34277836308c2280c0908c790ebe15042fa86070c0a1d8c4c5894f01460f441788dd1112600e2009c04300260da408c8027180a050c30e82751eba053a0acc0b901b5053e09681490bea04dc3338883129e20a44168c390d960e0c3cb865a828704641b486a90286139c1694143841e2ef2009c02f0086009c26785f3005a041c0a1861d0c9611842528cb1025a1d1c3328823151628e4568801307e217d44c581570239004e65889d90025050e2f98107025a0ffc35484ef028604042528d4f19623cfc009414387fe17cc0838142829317d492741438d520d0c09681378bea2bac4894107894a00b409b863f07da1a8c51f8b9b020e0b346f38219037600640ed85ef021601840df8015027d04de1ff86a9204213bc6188bbd0bd2293c11d842900ca05ec8e140698a8e01a203ac8dd059900be03a8043005e17d41b1894f09de190c441812d063e0d0c01686070c0a04c43328541104620a4410875f14c6280c6e881210abe0f0c3688b7715d62a5c489804505aa2eac10d4075805e01d4096c5f5011901d60218075004e00bc2f9812d026e084c165910b037a3eec3478803054a2cbc0ee4137805e12ac096c0750b4600b4658866510562fdc4108a0310461d7c51c82b5015212f409681318bea25e2096c54104d6135c0908edb15ca3a5472581b1018d02c65ed8224814b31e44864079885602c4167407587f639447dd903b001d00be02185f30c7201ac1b1802f14d6009a035c6390bd60554016802701ca0e7c03a84ef0292042c035910a80eb)))) (q (q (ReplayFast.packedGroup 6 0x2de0db831706f900c607a8030815f2a2c3248a390b0a39543b1828701b612fc14d907e815b161430081ed0b3902762ff809c814f034c43140a59bde375c2ad40a1875618d436a848f0a210276324855a812b0f8c2e340938bae174c2af868507663932047c3ab1de9021689e822080f71bec2e9834d01e501de2e9805f8d0a1952028c667105a1b2c4118a391a1e158c2e2837d02c22e8201ad1df241639ca00ac313106d004614282408007004401a8003001a010c00a8145005a1294023c05b0b060c4c1418091010200143b187210e3a1dc43f6873b13ba35dc0288dd120661a4c02386050d0a157c2e9871b07a62ab2023c583175100d60088003001a010c00a8145006a1dc43958047094a05dc0f78ddd04420d0c0fc90650ac2101a028c34706f5011e0088003001a010c00a8145006a1dc41898837011500fe07c85d6806b000c0068043002200540a88144802f051409a813b02721fe4048812d011a005c11681750d26188c2eb80dd0892157a008c03500060054006866710462a3c008803f0b063a8a008c003001a010c00a80350cce208c5458ad110562fdc4108a03129a48d401684b9050a0a1c25289490a82048463c80090366004201fcd23008500d600680350006005425280430cd2208c4148821151e298c5018851005a252409083c3110a07e467a4035894a000c00a80350cd2208c8ee8d7b0ec500d60018015001a010c3348821140600b4090854110462a3c4158bf70b4612e454b807b10a2253a00ac003001a12942558015007e011c028805f00690146021863916d233dc4fe808b06862c7423f888503f207bc0934047807e005425584a5001a0d6433488230ebe011c028805f848a0064001836316d2397c83483ed0c7e405c4e4819f07de0ee47ab82cd1bfa024c02a8d3480a3000c255803f001a0d6433488230ebe011c01ac03500a2030a023c245005a18e47f689fd066e106456581330a82145201fc00d0006010c01f8077094a0034270803f011a02cc0968005002a12ac0018043008e0f0c1f08b1d001e017c1098a7d09d203f4049405f8102022c1408516808f011c8668b76808f1934045403f894a000c334882114060d64006802d095631e450f80df024220ac5fb89b91052278c4118a8b002a0fc402184b9008e021401f805e810b00b41b182d303b632b418783371ab6043a01fc541050230244c583d1007d011e3348821140600b409083c318f2037c2708047005a010c2d186691042280c0908c79143e15044158bf71052298c61c882307e2070425c8085022201ec49e80ef0242306c2a08a8f151600246c6811f04a20e1c6b94085940602dc1408c092265011e10982ba802b12ac252800d005a00540428081010e30cc02d8639008e38bc4fe4085802a003401683590cce208450181210786011c3338821140600b463c8a1f01be04842a084b9152e25740338a2d03f21c2c2628932808f18e40504015894a00340168047002a02040aa8086802b011c3a3800d0006010c01683590cce208c5458ad10a820052023c00d0006010c0428047010d0216006866710562fdc4108a0306b2168c01684b90a82048454b895f00f73c14168817080f305344f28172800347e40004077811a016c30f8e6c80eb15ec2bc844709320522033c6691042280c26983d1105a1b2c4158bf710462a2c03389010ff5017e49e8af302da24ea023c8eb011900fe79180ef00ce00ca00ac66710562fdc4108a03104600b425c812118f2002472a8763050e2a5c4ae801194260f440b780ec801306dc572400380be004419c8015007e000c47c82d502fe037c1ac866d1042280c004400380be00440018531002a050c01f8d81066601d40238937068a2522023c02d0a82011c1a28a97126501d602f801106221d72023c02d0a822a5c4a2403f8022000c298805f002a36040a180d706660c4401f82d50cd220844168a3114061b2c047804714a20df44bf81ad18f2037c8b140478686045403a897f19ca252201fc01100be0ccc18887b30eb900562528011007e003419d81bf005a000c199805f008e0ee43368821140601dc308806b09560d6400a812118f20f0c06f80af027e067203bc05f007e0034023866d1042280c4148c3910461d7c545807707e200b415a8295007201e40c2924f0372197432a8b3d121a02942bb861f0242392c063407980be0044336882d0d962d6203bc01106220d6a023c011007e003401680030a620ccc188805f0cda2084415882d14062a0c5fb86cb022e015c1bd8343008e184404a835900f206cc59a8908808f19b44108a03005a0a5401c80d107420324153807506b100fe00883330622017c01f802d094a1d746e086671042280c03d834500ed00fe02f80110666129433488211462280c07d808e802306f400880d7007e0acc0ef84fd00be1a3c26685f30742011a008c1bd002101de4838c271291019627883ed15190046008805f0d1e47cc2f9861101b2003403282b30952077c5c18a690cda397c411882b105a2a2c5fb86cb1e7201dc8fa8079929a029c4884077805a18e4073406580ca0042023ca2b0b41004601f8011037a035c0a1868f02261862008c1bd001a011c00882b303be0a5401c805f0d1e044c53486191f8a116c266835900ee19b44108a03005a027435188dd14f9011e0b38011837a) (q (ReplayFast.packedGroup 6 0xb42c180910c3e303c35d83d30fa220141a98def017a01da011c0070016006c0a2800d00060014015808d01660a54017802d00fa024445487c5004601c416a856710fa02d425e87b11472095c3e9807480471cf41d5814f036a2efc05c805916861f52005c00701020034016800300fa022c0028c1901220094005805b0b06080c0988033004602fa019c05b0406024403c80330c0e01d43ea8c6f0e5a12ec2cc82208067016c68e86290102016c098858301221c7c3608763011238d43ea834f0e5603bc1d98def00b9008e146828b0066179c30386cf014a0114058400b800e0034005802d0102001404580910c72008c0a280bf068a2b8c3b987c70faa20dc05b8b230e5e143474a83150d2604ec21e855b03fe1b346a34023801a001c0128087005a000c0458081000a306403880230ace0cf402883dd0199002e003800d005a000c03e80810116024404680b300a6051405f8d4700161c8438e8e3503f607fc077873b04ae0ecc0504053801a00b4003808d016604b40408025000601f404580051832024405483ab00661d8c3a0872101121f4c40387df0e7603c46f780bd015a09cc2864033851a0a2c31b85e70da2011401881df03da0cf405280b51d9900c63db859c804b001c006802d000601f4040849b1795001e012801b001a001c01680310cca208c51c84bd016a00cc07281070d121a1c30989af056632bc7e28a69147e04340c84033806200340168007004a1994411882b17ee208441489e31872006c15a81530056014c1788447147212ec1d584bd14b2280c3af8f3f06a600cc2c186d90ec60a4431b85d70e36111402f8009028d014e4118a39097a20ac5fb8821140625242a0826b0146241a019c9770a82048463c8e9504d6031a018c0250036003400385d1052a00b400189470cca208c4148821105620b43af8c3915062fdc365844700620394009810712d647d48fc8689135e077c0ad8caf0566242c89780b503722e7c8e0831500d2046a018c447140621cc4b382f10a82048439785790a1a04ec24c838d019500ae0068153003600b4001863900d6159c3448613135e091c2f8839f019e2202012c025001a001c14a8003006600340168f3f0cca208c4148821105628e43af8a6313c6280c5fb8d0f14b212ec25e8353075600c44998931088e0bc401584cf00a624ec2c18763052218dc0a3871b1559014e016893107c618cc442841903f2144c43486d4805701fc49b8b9f1bde36c40154031801a00b43328823147212ec4158bf706a612f441686cb104226e44148c390ba2014c22380630b0600c2031c9b9129a0fcc1a280b705e220dc04d831501b5014e006802d06a628e425e84bb14b22a2c2e886910b46111c018865f0b2a165c76f80650ba61dfc05d805e806328e425d83ab097a2964687875f0ec60a2401887150f4605740294033805a21cc49a89470cca0d1414488231052208441592330e8630e43cc89b914062fdc4b58b97088e18e40fc8885078604844b381d3012a308c4ab82291c8a0ebc65c8136804b00cc0068007005a3cfc19984f107da018c267803d00723fa4354800f0686199456e8461104620a4410882b105a00941d98a8b147230e44dc8bf70d9612f405a833d03be0d4c033893b02ae160c8fa810502060472033c01d08c201942f9812a80cb167432f86a70185018e01980070cca208c51c84bd016a0cf4011c333001a00b40018065004500ce0068007000624d40198003001a001c332882b17ee00b4223882d0d9620a44f18c3910e60ccc27883ed007a1aa41a1803912d6053408287ac80730ccc278803d1fd2003c01c89af025500ce332882b17ee2084501882913c624d4439802d12ce15042c88bb9024231e41e180ef00a225ac033803280a300b427088850ace085a01cc33318522ef40eb820d1595008e2b381f4800f0034001802300360a5401c802d0d22001c3328829105620b461c8a6317ee1b2c02883531742111c32a80b500c6077c8fa8d850efd018e86a82b306223d52028c295000e199401688230b0a1d8c51c8a5910562fdc4148c390ff22a2c410829500720ad402882f105220d4c0a5841f083a18dc2eb822d0c4a176a028cb6f05a22e8403781c7013e0a4a003c03912da251c3328829187202f44118a8b167a20ac5fb882105a221cc0168c0905e20a440a5841b083e18dc00385d70f12151c0d8879b0769006e006800306660d8c00d815e806b27dc0ac4023801a00b4332882b17ee20844dc88291872208c51c803514b2008c17282f1088e018c49e852f06a60a240288ed101873b7c2eb406395ba0eac22385f518120a4431a806e804700340168665104628e401a8a591a1e20ac5fb8821137220a461c875f00c624f44a78ba106a60ccc05a8add088e0cf41d580230266144c21187a70f46169c0188ed11dbd018e006802d0cca208c51c803514b220ac5fb882918722a2c41087250bea2cf4031893105a205e4037c0bd06a61752031cc61006b000c3328821140620a44f18c3910462a2c4b689350b0a1c9459e82d103be00d406a8946806b0e840018cb1001a00b4199833d055a00d4401817b0a6e018c22a8f0312ae05a46708123081e105c1e18c9f00a900d619982ad067a0e840018cb112da00340168371006a338409190ab0cba3c0c4b5848d093246140378c9f081d) (ReplayFast.packedGroup 5 0x400680030016010c0538009009619a44118935101e47a2004c0430012029c025401399721dfa007c65f0cd2004c4114009814e24d402182810cd220b436588230ec6002400a8946801300b40218669104226e4501882b17ee208c54782811dae00244b386391052298c00c91852366003a00cc095002f07e4042400f8cd220844dc8a0310562fdc4118a8f05023b5c004896712ae003c3028f02801f0a0476b855b0d9a003c00e809b068633c467b81f9208e0262007c281015500262a08f230012375c01d400b801a002c00080430cd2208c51c8dd9001e19a4411876300272a3c51c85890b0e343c76b80211741003e3348823050202bc49e400b80020034021800312da17ec49a400783e20c8c5ee4001800200340168003000e01f40488295001601b4009801b00b605140078107135e1a240ad8caf00e2005c3ea87d318ce31bc761881d140a12f40f18034802f06e41a98581002e195444a88110f2e16da00bc4990c561c6c3498563103a41ec59a400f805a016c5d380870b060244046861f001e06dc18b801700e204641ff8100801f003c3e987d10ff21aec2a38082801f0d4c0074017826a27dc0608c6f0dcd003e92e80828017001c00580490016003400b800700b6160c045800300fa0004048833309e20fb401e8fe90d52003c1a180550c8e006404384af07be008c27b8bbd1b3e04ac8f5804103be17cc018402380e2025c70482af18ba1dca00cc58313b22e9c1fa8124802f001c005805b025a0234045861f1a39002e003808b001a00b40008091001600e431c8145068a005c02b83e3012a18cc0fc812908323fb42f580610be60064832853f07fe143413387c70f921f343968c390d9621a407b40199d72417c00c810a802f16fc2e083e90252308a005c00701660234096808b001a00b4001807d0002024436480870016051405f834511521f1400b83150ac6008c03a87d70fa21f7461c86bb0d96188c3d640238a8605f200bc145068a023441b8dc70ee208bc11580171b6d002e1f1800d00060ccc005803709ee0ccc1f1802d1fd22ef427680ff204e171c094876d061a0cf40b5810e8017025c0b24001801a00b4001800700fa001400580810122006c0a2802300b604c42c180250ba2000403882d500560d4c74a8def088e126401486070ca201d407182011cf500a62c1802f18ce29cc0268028805f1f1c404850d0caa108c3bd871a804b001c011805b0016006c0a28005001a0094040402b852a1f543e987d118de29cc3af80eb097a01346e887588003160c098873d177e0ecc3ea87d30fae1f4453980e318720bc463c82b90c0e0002012c08d025a))) (q (q (ReplayFast.packedGroup 4 0x3c03680051d9e111c1a980910102001476d8eb11d2a12640f78227003e088402285d304d21b44191855e801f01f40458281001e004e06283251b15003e045802d00fa111c1a9800f0502168c0488691002a174431c80131c8a017c04385d3012a0d34570401585020244096808d01663b7c2e987410fbe0272007c08b050200b422383530b4602443488081000a2e3463c84d301de0f0c00785d1110a004c0fc805f00f63ab2007c07d01023b6c223812d011a02a4047806e8017168c016809114722a3c6ec8d0f161e27646d484bb0c1e0eac00582b50d7a1b4437e878d00da01140408005044e1ca43988a0317ee0d4c22380f309b9002e547808b000e395406d4009801e000c005896b101e0004334882d0d9620ac5fb882913c6002415a800d008600b43488015036e204c192857b088e21042a38ffb00e50056001800d0002010c0058669104620ac5fb802d151621cc4b58a8f1b1a203c3b18ffb050e0d4c4118e5510562fdc4148c391516005430280e123f200fa00ac82913c6208c3af855b0abe1c442f3871b027a2ab41c685128017002c007c00d0002010c3348823151e2a2c6c68669104628e46ec8a8b001e3954778828701b6079a005c0090006000400686691042280c4148a63005a467400b88850786048407289668013) (ReplayFast.packedGroup 3 0x2443488283028a0044810853f07fe099c03985b500e9004630e8f9903f228fc32a83ed0259003e0168081008e31e40a280df06c60b4c0fc855080170034001802d0002010c0048005000e016c03e8091151628e454790331bb2343c6d484bb0ade1e5430783ab002217cc096829d06220c4c0a28aa71cbe13c402783ed0bd1001e02d807d0122022c14080790026002c3e98353088e174c003855b01261f946874007a06628dc003400b80fa0a0400980790b0602445458a391c3a04243ca90331b5212ec189868501b6183c39a8209046a1bb2002c00d0012000c0008043005a01f4005872b0ea61dc43dc87d3100e)) (q (ReplayFast.packedGroup 1 0x201c0078d61005a0d4c02d8015012200440098d950ade157c369871b1c8a01145cc40158c0a0ecc5c58d0e802740cc0f883230d6d00460168447056a) (ReplayFast.packedGroup 0 0x9c001800d005a00040218009000a001c03e800b0e561dc43dc87d30fda)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h20 h28 h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h84 h105 h122 h123 h125 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u24 := (R u56 (R u32 (R u20 Z1181 20) 32) 56)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2209013 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z905 20),Z1831,(R u50 Z2760 50)⟩,⟨⟨(R u71 Z311 71),Z3928,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),(R u71 Z1999 71),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z510,Z4014,Z510,Z510⟩,Z1457,Z2269,Z3427⟩,⟨⟨(R u7 Z688 7),Z4134,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u32 (R (R Z1612 u24 24) u28 28) 32) u64 64),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3632⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3858,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R (R (R u20 Z973 20) u24 24) u28 28) u52 52),(R Z1874 u5 5),(R u56 Z2808 56)⟩,⟨⟨(R u1 Z379 1),Z3948,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2062 u112 112) u120 120),(R u128 Z3245 128)⟩,⟨⟨Z560,Z4052,Z560,Z560⟩,Z1490,Z2311,Z3479⟩,⟨(R u71 Z726 71),Z1693,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,Z1043,(R u6 Z1915 6),Z2847⟩,⟨⟨Z434,Z3970,Z434,Z434⟩,(R (R Z1346 u28 28) u59 59),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3328⟩,⟨⟨(R Z604 u5 5),Z4075,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1533 u96 96),(R u48 Z2383 48),Z3543⟩,⟨Z792,(R Z1744 u114 114),(R (R Z2642 u113 113) u123 123),Z3724⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3904,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),Z1958,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z477,Z3992,Z477,Z477⟩,(R (R Z1426 u84 84) u96 96),(R u105 Z2198 105),Z3382⟩,⟨⟨(R u6 Z644 6),Z4110,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1572,Z2419,Z3593⟩,⟨(R u20 Z847 20),Z1778,(R Z2726 u61 61),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,Z913,Z1841,(R u56 Z2767 56)⟩,⟨⟨Z315,Z3934,Z315,Z315⟩,(R u57 Z1229 57),(R u71 Z2004 71),(R u128 Z3199 128)⟩,⟨⟨Z521,Z4020,Z521,Z521⟩,(R (R Z1477 u89 89) u125 125),(R Z2274 u112 112),Z3434⟩,⟨⟨(R u7 Z697 7),Z4139,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57),Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3862,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,Z1881,(R u56 Z2812 56)⟩,⟨⟨(R u65 Z396 65),Z3952,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1309,(R u121 (R u105 Z2098 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z575,Z4058,Z575,Z575⟩,(R u32 Z1496 32),(R Z2326 u125 125),Z3508⟩,⟨(R u71 Z732 71),(R u50 Z1699 50),Z2613,Z3672⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3884,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1053 u69 69),(R Z1926 u46 46),(R Z2854 u120 120)⟩,⟨⟨Z443,Z3976,Z443,Z443⟩,Z1365,(R u105 Z2150 105),Z3337⟩,⟨⟨Z616,Z4080,Z616,Z616⟩,(R u32 Z1537 32),(R u48 Z2387 48),Z3566⟩,⟨(R u1 Z802 1),Z1751,Z2681,Z3738⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3910,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u7 Z1968 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z484,Z3996,Z484,Z484⟩,Z1430,(R u105 Z2211 105),Z3388⟩,⟨⟨(R u70 Z661 70),Z4114,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1578,Z2425,Z3610⟩,⟨(R u50 Z854 50),Z1789,(R (R Z2747 u113 113) u125 125),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,Z1848,Z2787⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3938,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1235 57),(R u48 Z2016 48),Z3211⟩,⟨⟨Z527,Z4026,Z527,Z527⟩,Z1481,(R (R (R Z2299 u41 41) u46 46) u61 61),Z3441⟩,⟨⟨(R u7 Z704 7),Z4157,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1659 1),(R u57 Z2505 57),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1025 u5 5),Z1890,Z2817⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3958,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),(R u128 (R (R (R Z3316 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z579,Z4063,Z579,Z579⟩,Z1513,Z2372,Z3514⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 Z1707 50),(R (R Z2618 u52 52) u59 59),Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3896,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1074 6),(R u70 Z1941 70),(R u56 Z2862 56)⟩,⟨⟨Z457,Z3980,Z457,Z457⟩,(R Z1373 u123 123),Z2188,Z3352⟩,⟨⟨Z625,Z4087,Z625,Z625⟩,(R u32 Z1541 32),(R u48 Z2392 48),Z3572⟩,⟨(R u1 Z809 1),Z1760,Z2700,Z3758⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3916,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R u128 Z3096 128)⟩,⟨⟨Z493,Z4004,Z493,Z493⟩,Z1439,Z2252,Z3412⟩,⟨⟨(R u70 Z670 70),Z4121,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1583 u96 96),(R Z2431 u112 112),Z3615⟩,⟨(R u50 Z863 50),Z1799,(R (R Z2752 u113 113) u125 125),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z947 u84 84),Z1852,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z368,Z3942,Z368,Z368⟩,Z1275,(R u56 (R u48 Z2025 48) 56),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4031,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u32 Z1485 32),Z2304,Z3452⟩,⟨⟨(R u71 Z717 71),Z4165,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u105 (R u65 Z1675 65) 105),(R u50 Z2560 50),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1035,(R Z1901 u69 69),Z2843⟩,⟨⟨Z425,Z3962,Z425,Z425⟩,Z1336,Z2117,Z3320⟩,⟨⟨Z596,Z4068,Z596,Z596⟩,Z1525,(R Z2378 u112 112),Z3522⟩,⟨(R u48 (R u32 Z758 32) 48),Z1730,Z2627,Z3718⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3900,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1089 70),(R u70 Z1949 70),(R (R u56 (R Z2883 u24 24) 56) u64 64)⟩,⟨⟨Z466,Z3986,Z466,Z466⟩,Z1411,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3375⟩,⟨⟨(R Z632 u69 69),Z4103,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1549,Z2396,Z3578⟩,⟨(R u65 Z824 65),Z1772,(R Z2721 u61 61),Z3762⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3920,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z3158⟩,⟨⟨Z501,Z4010,Z501,Z501⟩,(R Z1451 u61 61),Z2259,Z3420⟩,⟨⟨(R u70 Z677 70),Z4127,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 (R (R Z1608 u24 24) u28 28) 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3619⟩,⟨Z898,(R (R Z1823 u44 44) u52 52),(R u56 Z2756 56),Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z907 20),Z1833,(R u56 (R u50 Z2764 50) 56)⟩,⟨⟨(R u71 Z312 71),Z3929,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),(R u71 Z2000 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z512,Z4016,Z512,Z512⟩,Z1462,(R Z2270 u112 112),Z3430⟩,⟨⟨(R u7 Z691 7),Z4135,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R u32 (R (R Z1613 u24 24) u28 28) 32) u64 64),(R u57 (R u50 Z2490 50) 57),Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R (R u20 Z975 20) u28 28) u52 52),(R Z1875 u5 5),(R u56 Z2809 56)⟩,⟨⟨(R u1 Z382 1),Z3949,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2063 u112 112) u120 120),(R u128 Z3246 128)⟩,⟨⟨Z567,Z4053,Z567,Z567⟩,(R u32 Z1492 32),(R u105 Z2313 105),Z3483⟩,⟨(R u71 Z727 71),Z1695,Z2594,Z3665⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3881,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1045,(R u6 Z1918 6),Z2849⟩,⟨⟨Z437,Z3973,Z437,Z437⟩,(R (R Z1347 u28 28) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3331⟩,⟨⟨Z609,Z4076,Z609,Z609⟩,Z1534,(R u48 Z2384 48),Z3557⟩,⟨(R u1 Z795 1),Z1746,(R (R Z2644 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3907,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),(R u7 Z1962 7),Z3052⟩,⟨⟨Z478,Z3993,Z478,Z478⟩,(R (R Z1427 u84 84) u96 96),Z2205,Z3384⟩,⟨⟨(R u6 Z647 6),Z4111,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1573,Z2420,Z3596⟩,⟨(R u50 (R u20 Z849 20) 50),Z1780,Z2729,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,(R u65 Z22 65),(R u65 Z22 65)⟩,Z916,Z1844,(R u56 Z2768 56)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3935,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1231 57),Z2005,(R u128 Z3200 128)⟩,⟨⟨Z522,Z4021,Z522,Z522⟩,(R Z1478 u125 125),Z2276,Z3436⟩,⟨⟨(R u7 Z700 7),Z4153,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1650 1),(R u57 Z2499 57),Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3863,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1013,Z1883,(R u56 Z2813 56)⟩,⟨⟨(R u65 Z399 65),Z3955,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R u121 (R u105 Z2100 105) 121),(R u128 Z3291 128)⟩,⟨⟨Z576,Z4060,Z576,Z576⟩,(R u32 Z1497 32),Z2361,Z3509⟩,⟨Z735,(R u50 Z1701 50),(R (R Z2615 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3885,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1054 u69 69),(R u70 Z1935 70),(R Z2855 u120 120)⟩,⟨⟨Z446,Z3977,Z446,Z446⟩,(R (R Z1370 u89 89) u123 123),Z2161,Z3339⟩,⟨⟨Z618,Z4081,Z618,Z618⟩,(R u32 Z1538 32),(R u48 Z2388 48),Z3568⟩,⟨(R u1 Z804 1),Z1754,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3739⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3911,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u7 Z1971 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z486,Z3997,Z486,Z486⟩,Z1431,Z2214,Z3390⟩,⟨⟨(R u70 Z664 70),Z4117,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1579,Z2427,Z3611⟩,⟨(R u20 Z856 20),Z1794,(R (R Z2748 u113 113) u125 125),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z939,Z1849,Z2788⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3939,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1237,(R u56 (R u48 Z2019 48) 56),Z3231⟩,⟨⟨Z528,Z4027,Z528,Z528⟩,(R u32 Z1482 32),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3443⟩,⟨⟨(R u7 Z706 7),Z4159,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1661 u41 41),(R u57 Z2506 57),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),Z1892,Z2823⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3959,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2107 105) 121),Z3317⟩,⟨⟨Z580,Z4065,Z580,Z580⟩,Z1514,Z2374,Z3515⟩,⟨(R u32 Z751 32),(R u50 Z1710 50),(R (R Z2619 u52 52) u59 59),Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3897,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1076 6),(R u70 Z1944 70),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z459,Z3983,Z459,Z459⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3353⟩,⟨⟨(R Z627 u69 69),Z4088,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1543 32),Z2393,Z3574⟩,⟨(R u1 Z811 1),Z1763,Z2703,Z3759⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3917,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1150 71),(R u7 Z1977 7),(R u128 Z3097 128)⟩,⟨⟨Z495,Z4005,Z495,Z495⟩,Z1445,Z2253,Z3413⟩,⟨⟨(R u70 Z673 70),Z4122,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1584 u96 96),(R Z2432 u112 112),Z3616⟩,⟨Z876,Z1800,Z2753,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z948 u84 84),Z1860,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u1 Z370 1),Z3943,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1277,(R u56 (R u48 Z2028 48) 56),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4048,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1486,Z2306,Z3454⟩,⟨⟨(R u71 Z720 71),Z4166,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1679 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1037,Z1905,Z2844⟩,⟨⟨Z428,Z3967,Z428,Z428⟩,Z1339,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3321⟩,⟨⟨Z599,Z4071,Z599,Z599⟩,Z1526,(R Z2379 u112 112),Z3528⟩,⟨(R (R Z789 u96 96) u112 112),Z1741,Z2630,Z3719⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3901,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1091 70),(R u70 Z1950 70),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z469,Z3987,Z469,Z469⟩,Z1417,(R (R Z2195 u44 44) u59 59),Z3376⟩,⟨⟨Z633,Z4104,Z633,Z633⟩,Z1553,Z2398,Z3579⟩,⟨(R u65 Z830 65),Z1774,(R Z2722 u61 61),Z3763⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3921,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1156 71),(R u71 Z1993 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z503,Z4011,Z503,Z503⟩,(R Z1453 u61 61),Z2263,Z3422⟩,⟨⟨(R u70 Z679 70),Z4129,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R u32 (R (R Z1609 u24 24) u28 28) 32) u64 64),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3620⟩,⟨(R u20 Z900 20),(R (R Z1824 u44 44) u52 52),(R u56 Z2757 56),Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,Z909,Z1835,(R u56 (R u50 Z2765 50) 56)⟩,⟨⟨(R u71 Z313 71),Z3930,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1225 57),(R u71 Z2002 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,Z1468,(R Z2271 u112 112),Z3432⟩,⟨⟨(R u7 Z694 7),Z4137,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1640,(R u57 (R u50 Z2493 50) 57),Z3635⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3860,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R (R (R u20 Z976 20) u24 24) u28 28) u52 52),(R Z1876 u5 5),(R u56 Z2810 56)⟩,⟨⟨(R u1 Z385 1),Z3950,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1306,(R u121 (R u105 Z2093 105) 121),(R u128 Z3247 128)⟩,⟨⟨Z569,Z4054,Z569,Z569⟩,(R u32 Z1493 32),(R u105 Z2315 105),Z3500⟩,⟨(R u71 Z729 71),(R u50 Z1696 50),Z2607,Z3666⟩⟩,⟨⟨⟨Z163,Z3882,Z163,Z163⟩,Z1048,(R u6 Z1921 6),Z2850⟩,⟨⟨Z440,Z3974,Z440,Z440⟩,Z1353,(R u105 Z2144 105),Z3333⟩,⟨⟨Z610,Z4078,Z610,Z610⟩,(R u32 Z1535 32),(R u48 Z2385 48),Z3563⟩,⟨(R u1 Z798 1),Z1748,(R Z2645 u123 123),Z3735⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),(R u7 Z1965 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z480,Z3994,Z480,Z480⟩,Z1428,(R u105 Z2207 105),Z3385⟩,⟨⟨(R u6 Z650 6),Z4112,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1575,Z2422,Z3602⟩,⟨Z850,Z1784,Z2730,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,Z1846,(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3936,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1232 57),Z2011,Z3204⟩,⟨⟨Z524,Z4022,Z524,Z524⟩,(R (R Z1479 u89 89) u125 125),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3437⟩,⟨⟨(R u7 Z701 7),Z4155,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u1 Z1653 1),(R u57 Z2502 57),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3864,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1019,Z1884,(R u56 Z2814 56)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3956,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2102 105) 121),(R u128 (R (R (R Z3314 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z577,Z4061,Z577,Z577⟩,Z1506,Z2363,Z3510⟩,⟨Z739,Z1704,(R (R Z2616 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3886,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,(R u70 Z1938 70),(R Z2856 u120 120)⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,(R (R Z1371 u89 89) u123 123),(R Z2169 u122 122),Z3341⟩,⟨⟨Z619,Z4084,Z619,Z619⟩,(R u32 Z1539 32),(R u48 Z2389 48),Z3569⟩,⟨(R u1 Z806 1),Z1757,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3741⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3912,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R u7 Z1973 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z487,Z3998,Z487,Z487⟩,Z1433,(R Z2221 u123 123),Z3401⟩,⟨⟨(R u70 Z667 70),Z4118,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1581 u96 96),(R Z2429 u112 112),Z3613⟩,⟨(R u50 (R u20 Z858 20) 50),Z1795,(R Z2750 u125 125),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z942,Z1850,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3940,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u48 Z2022 48),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4029,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u32 Z1483 32),(R (R Z2302 u41 41) u61 61),Z3445⟩,⟨⟨Z709,Z4160,Z709,Z709⟩,(R u65 Z1670 65),(R u50 Z2547 50),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1028 u5 5),Z1895,Z2824⟩,⟨⟨Z421,Z3960,Z421,Z421⟩,Z1322,(R u121 (R u105 Z2109 105) 121),Z3318⟩,⟨⟨Z590,Z4066,Z590,Z590⟩,Z1516,(R Z2376 u112 112),Z3517⟩,⟨(R u48 Z752 48),Z1715,(R Z2620 u59 59),Z3715⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3898,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1077 6),(R u70 Z1946 70),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z460,Z3984,Z460,Z460⟩,Z1404,(R (R Z2192 u41 41) u44 44),Z3372⟩,⟨⟨(R Z628 u69 69),Z4089,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1544 32),Z2394,Z3575⟩,⟨Z814,Z1768,Z2707,Z3760⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3918,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z3098⟩,⟨⟨Z496,Z4006,Z496,Z496⟩,Z1449,Z2257,Z3415⟩,⟨⟨(R u70 Z674 70),Z4123,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1585 u96 96),(R Z2433 u112 112),Z3617⟩,⟨(R (R Z894 u84 84) u114 114),(R (R Z1820 u44 44) u52 52),(R u56 (R u50 Z2754 50) 56),Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3841,Z35,Z35⟩,(R Z949 u84 84),Z1866,Z2806⟩,⟨⟨(R u1 Z373 1),Z3944,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1291 u28 28) u58 58),Z2038,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z555,Z4049,Z555,Z555⟩,Z1487,(R u105 Z2307 105),Z3458⟩,⟨⟨(R u71 Z721 71),Z4167,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u105 (R u65 Z1681 65) 105),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1039,(R u6 Z1909 6),Z2845⟩,⟨⟨Z431,Z3968,Z431,Z431⟩,(R (R Z1344 u28 28) u59 59),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3323⟩,⟨⟨(R Z601 u5 5),Z4072,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1528 u96 96),(R Z2381 u112 112),Z3531⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1742 u114 114),Z2639,Z3721⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3902,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1093 70),(R u70 Z1951 70),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64)⟩,⟨⟨Z472,Z3988,Z472,Z472⟩,(R (R Z1422 u84 84) u96 96),(R (R Z2196 u41 41) u59 59),Z3378⟩,⟨⟨(R u6 Z638 6),Z4107,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1560,Z2399,Z3589⟩,⟨(R (R Z840 u89 89) u113 113),Z1775,(R Z2724 u61 61),Z3764⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3922,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,(R u71 Z1994 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z506,Z4012,Z506,Z506⟩,(R Z1454 u61 61),Z2264,Z3424⟩,⟨⟨Z682,Z4130,Z682,Z682⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3625⟩,⟨(R u20 Z902 20),(R (R Z1825 u44 44) u52 52),(R u50 Z2758 50),Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3827,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z911,Z1839,(R u56 (R u50 Z2766 50) 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3933,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1226 57),(R u71 Z2003 71),(R u128 Z3198 128)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,(R (R Z1476 u89 89) u125 125),(R Z2272 u112 112),Z3433⟩,⟨⟨(R u7 Z695 7),Z4138,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u1 Z1644 1),(R u57 (R u50 Z2496 50) 57),Z3639⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3861,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R (R (R u20 Z977 20) u24 24) u28 28) u52 52),Z1880,(R u56 Z2811 56)⟩,⟨⟨(R Z391 u41 41),Z3951,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1307,(R u121 (R u105 Z2096 105) 121),Z3257⟩,⟨⟨Z574,Z4057,Z574,Z574⟩,(R u32 Z1494 32),(R u105 Z2320 105),Z3501⟩,⟨(R u71 Z730 71),Z1698,Z2610,Z3670⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3883,(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1051 u69 69),(R u6 Z1924 6),(R Z2853 u120 120)⟩,⟨⟨Z442,Z3975,Z442,Z442⟩,Z1356,(R u105 Z2147 105),Z3335⟩,⟨⟨Z612,Z4079,Z612,Z612⟩,(R u32 Z1536 32),(R u48 Z2386 48),Z3564⟩,⟨(R u1 Z800 1),Z1749,(R (R Z2646 u113 113) u123 123),Z3737⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3909,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u7 Z1967 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z481,Z3995,Z481,Z481⟩,Z1429,(R u105 Z2209 105),Z3386⟩,⟨⟨(R Z656 u46 46),Z4113,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1576,Z2424,Z3603⟩,⟨(R u50 Z852 50),Z1786,Z2742,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1847,(R u50 Z2771 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3937,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1234 57),(R u48 Z2013 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z526,Z4023,Z526,Z526⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2298 u41 41) u46 46),Z3439⟩,⟨⟨(R u7 Z703 7),Z4156,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u1 Z1656 1),(R u57 Z2503 57),Z3645⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,Z1022,Z1886,(R u56 Z2815 56)⟩,⟨⟨(R u65 Z405 65),Z3957,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2104 105) 121),(R u128 (R (R (R Z3315 u96 96) u112 112) u120 120) 128)⟩,⟨⟨Z578,Z4062,Z578,Z578⟩,Z1512,Z2365,Z3512⟩,⟨(R u32 Z745 32),(R u50 Z1705 50),(R Z2617 u52 52),Z3710⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3895,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R u70 Z1940 70),(R Z2857 u120 120)⟩,⟨⟨Z453,Z3979,Z453,Z453⟩,(R (R Z1372 u89 89) u123 123),Z2170,Z3351⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,(R u32 Z1540 32),(R u48 Z2390 48),Z3570⟩,⟨(R u1 Z808 1),Z1758,(R (R (R Z2699 u84 84) u114 114) u120 120),Z3756⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3915,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1132 u24 24),(R u7 Z1974 7),(R u128 Z3095 128)⟩,⟨⟨Z490,Z4003,Z490,Z490⟩,Z1434,Z2251,Z3410⟩,⟨⟨(R u70 Z668 70),Z4120,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1582 u96 96),(R Z2430 u112 112),Z3614⟩,⟨(R u50 (R u20 Z860 20) 50),Z1798,(R (R Z2751 u113 113) u125 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z945 u84 84),Z1851,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3941,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1274,(R u56 Z2023 56),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4030,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u32 Z1484 32),(R u105 Z2303 105),Z3446⟩,⟨⟨(R u71 Z714 71),Z4161,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1673 65),(R u50 Z2551 50),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,(R Z1900 u69 69),Z2832⟩,⟨⟨Z424,Z3961,Z424,Z424⟩,Z1333,(R u105 Z2112 105),Z3319⟩,⟨⟨Z593,Z4067,Z593,Z593⟩,Z1517,(R Z2377 u112 112),Z3519⟩,⟨(R u48 (R u32 Z755 32) 48),Z1724,Z2626,Z3716⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3899,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1079 u24 24),(R u70 Z1947 70),(R u56 (R (R Z2882 u24 24) u52 52) 56)⟩,⟨⟨Z463,Z3985,Z463,Z463⟩,Z1405,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3373⟩,⟨⟨(R Z631 u69 69),Z4102,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1547,Z2395,Z3577⟩,⟨(R u65 Z821 65),Z1769,Z2712,Z3761⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3919,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1153 71),(R u71 Z1988 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z500,Z4009,Z500,Z500⟩,(R Z1450 u61 61),Z2258,Z3417⟩,⟨⟨(R u70 Z676 70),Z4126,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1590 32),(R u48 Z2444 48),Z3618⟩,⟨(R (R Z897 u84 84) u114 114),(R Z1821 u44 44),(R u56 Z2755 56),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R (R u20 Z972 20) u24 24) u28 28),Z1869,(R u56 Z2807 56)⟩,⟨⟨(R u1 Z376 1),Z3947,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2061 u112 112) u120 120),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z557,Z4051,Z557,Z557⟩,Z1488,(R u105 Z2309 105),Z3460⟩,⟨(R u71 Z723 71),(R u105 (R u65 Z1684 65) 105),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1041,(R u6 Z1912 6),Z2846⟩,⟨⟨Z433,Z3969,Z433,Z433⟩,(R (R Z1345 u28 28) u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3327⟩,⟨⟨(R Z602 u5 5),Z4074,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1531 u96 96),Z2382,Z3540⟩,⟨(R (R Z791 u96 96) u112 112),(R Z1743 u114 114),(R (R Z2641 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1952,(R u57 Z2927 57)⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,(R (R Z1423 u84 84) u96 96),(R u105 Z2197 105),Z3380⟩,⟨⟨(R u6 Z641 6),Z4108,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1571,Z2401,Z3591⟩,⟨Z845,Z1777,(R Z2725 u61 61),Z3775⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3927,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R (R Z1215 u84 84) u96 96) u120 120),(R u71 Z1997 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z507,Z4013,Z507,Z507⟩,Z1456,Z2265,Z3425⟩,⟨⟨Z686,Z4131,Z686,Z686⟩,(R (R u32 (R Z1611 u24 24) 32) u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3629⟩,⟨(R u20 Z903 20),Z1828,(R u50 Z2759 50),Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2209013 ok2209013)
