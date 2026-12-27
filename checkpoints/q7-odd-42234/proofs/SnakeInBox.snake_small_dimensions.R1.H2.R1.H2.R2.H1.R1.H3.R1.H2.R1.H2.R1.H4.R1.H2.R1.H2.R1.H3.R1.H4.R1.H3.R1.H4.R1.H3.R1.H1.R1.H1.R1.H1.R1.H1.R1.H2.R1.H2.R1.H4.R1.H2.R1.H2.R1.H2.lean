import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2268368 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490115) (lf 155653) (lf 155653)) (lf 3154436131) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 1695823) (lf 139104127639725)) (node (node (lf 10671546515) (lf 1187975) (lf 10671546515) (lf 10671546515)) (lf 12819161239) (lf 972894631594852500) (lf 1153058409375531192)) (node (node (lf 2080595991) (lf 116560715481146) (lf 2080595991) (lf 2080595991)) (lf 138551150198940) (lf 6376087639) (lf 3522835))) (node (node (node (lf 1597603) (lf 3211601) (lf 1597603) (lf 1597603)) (lf 92919941079177) (lf 14564335813) (lf 136904835899561)) (node (node (lf 3422724115) (lf 3187075) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 14966972619) (lf 8523735087)) (node (node (lf 7969714099905612644488) (lf 15704580202) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 999917878962176150) (lf 69826438225983)) (node (node (lf 1318945) (lf 125358687682646) (lf 1318945) (lf 1318945)) (lf 17114325167) (lf 122610245099727) (lf 3162395))) (node (node (node (lf 1122439) (lf 3539287) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 12175256455500821782594) (lf 131407546245323)) (node (node (lf 7748434236364146507923) (lf 57349) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11215841098488869093392) (lf 5704933395) (lf 17248919761)) (node (node (lf 102814874558611) (lf 14362484822) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 50033349713947) (lf 17249050873)) (node (node (lf 6644129827) (lf 139653681234026) (lf 6644129827) (lf 6644129827)) (lf 5033746499) (lf 193520355377184) (lf 3408169))) (node (node (node (lf 1286277) (lf 3506533) (lf 1286277) (lf 1286277)) (lf 1053937981860438178) (lf 5167996997) (lf 59930565189677)) (node (node (lf 7822122132367603810436) (lf 14362001413) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094107699) (lf 8043744303020015894674) (lf 1728691)) (node (node (lf 4093878293) (lf 117657945423896) (lf 4093878293) (lf 4093878293)) (lf 8389107771) (lf 999920078253801626) (lf 3178761)) (node (lf 6778298403) (lf 46734412128323) (lf 15772442787) (lf 3391797)))) (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (lf 11745419427) (lf 12027664488512300269574) (lf 7449894983)) (node (node (lf 1187857) (lf 3424627) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 7449747535) (lf 16980484301)) (node (node (lf 7895918115861830975622) (lf 11275395112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465954029718) (lf 52232641470535) (lf 25502392380)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 4228341791) (lf 6376054863) (lf 3277077))) (node (node (node (lf 172037) (lf 3227987) (lf 172037) (lf 172037)) (lf 97318121808009) (lf 1044953874766020804) (lf 1908905)) (node (node (lf 5570224147) (lf 3416479) (lf 5570224147) (lf 5570224147)) (lf 16040468655) (lf 16040845519) (lf 17114718415)) (node (node (lf 7969822190145161560200) (lf 16912539772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 14564384981) (lf 1720444884026638398)) (node (node (lf 270365) (lf 139652339056726) (lf 270365) (lf 270365)) (lf 4228325409) (lf 140202699612319) (lf 3440925))) (node (node (node (lf 9739988966106397196292) (lf 3490139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 10994736881380318609451) (lf 129206509478091) (lf 131407411962059)) (node (node (lf 46731190509587) (lf 139269) (lf 46731190509587) (lf 46731190509587)) (lf 797232803100295312) (lf 6107586627) (lf 1153052362330144976)) (node (node (lf 120407194820755) (lf 15302008932) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 1558295504352788506) (lf 3195139)) (node (lf 12013838499) (lf 97322144410151951708749891) (lf 7181475939) (lf 3162411))) (node (node (node (lf 1679517) (lf 3424615) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 7315497029) (lf 68726792429613)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 4094058517) (lf 186922681647124) (lf 25233924152)) (node (node (lf 14832345243) (lf 136349643374616) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 139103053766869) (lf 3178765)) (node (lf 6778363941) (lf 11953868503918561476612) (lf 59930162520101) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 22542605918217) (lf 14027382981) (lf 1612349146315407398)) (node (node (lf 663569) (lf 3252619) (lf 663569) (lf 663569)) (lf 3288719399) (lf 6375989319) (lf 9298226494919463764140)) (node (node (lf 10330428900450345598996) (lf 14228185172) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 466969) (lf 1540278906820018198) (lf 141304224522429)) (node (node (lf 14966595743) (lf 117661971955796) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 8523603999) (lf 3227927))) (node (node (node (lf 1220741) (lf 3473749) (lf 1220741) (lf 1220741)) (lf 8560118009301034123400) (lf 1044953874766020744) (lf 61030211084331)) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1513254010252525584) (lf 1144045712696787118)) (node (node (lf 50031738707987) (lf 10201735192) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 14564384921) (lf 140203773386943)) (node (node (lf 88521156264080) (lf 138553095848026) (lf 88521156264080) (lf 88521156264080)) (lf 1441185969646010400) (lf 1004422578034032798) (lf 3457315))) (node (node (node (lf 237573) (lf 3440993) (lf 237573) (lf 237573)) (lf 102815948431523) (lf 129206509461699) (lf 1071986469458690250)) (node (node (lf 5704458261) (lf 10200743941) (lf 5704458261) (lf 5704458261)) (lf 417811) (lf 14698586323) (lf 1153052362061512880)) (node (node (lf 981871590655615122) (lf 16644186232) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 122610379350171) (lf 3326211)) (node (lf 15235080355) (lf 15235326147) (lf 811075) (lf 3309867))) (node (node (node (lf 647215) (lf 3359083) (lf 647215) (lf 647215)) (lf 4094009381) (lf 15906480331) (lf 15906726117)) (node (node (lf 10256524826167014998022) (lf 16643981317) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1387139474911428628) (lf 117112149942421) (lf 141303956185305)) (node (node (lf 14832345237) (lf 116559507521576) (lf 14832345237) (lf 14832345237)) (lf 8389107757) (lf 139103053717709) (lf 3293453)) (node (lf 125905692598437) (lf 15369543875) (lf 1603340847750594596) (lf 3522875)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (lf 10920724715757726105608) (lf 15638077639) (lf 16712016101)) (node (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273)) (lf 4228243499) (lf 14027448519) (lf 7449960495)) (node (node (lf 119307817394327) (lf 14630838362) (lf 119307817394327) (lf 119307817394327)) (lf 8120639513) (lf 122610110881943) (lf 140754468700348)) (node (node (lf 12819095703) (lf 136353669906516) (lf 12819095703) (lf 12819095703)) (lf 12819325087) (lf 69825364451407) (lf 3424537))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (lf 32438747504683) (lf 58829979623499) (lf 61030076801067)) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1728595) (lf 16040927441)) (node (node (lf 10404369013426501148690) (lf 12483436602) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11584834534455804051482) (lf 136903762026649) (lf 140203706269886)) (node (node (lf 3422855203) (lf 138553766936676) (lf 3422855203) (lf 3422855203)) (lf 1597507) (lf 6376005665) (lf 3227941))) (node (node (node (lf 9887797121271134814212) (lf 3375461) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204361715875) (lf 1053955576194228418) (lf 1071985919098699946)) (node (node (lf 117108257235091) (lf 12482723845) (lf 117108257235091) (lf 117108257235091)) (lf 1466531) (lf 14430134467) (lf 679987)) (node (node (lf 2214830107) (lf 17046839422) (lf 2214830107) (lf 2214830107)) (lf 855786745484361882) (lf 122610245066907) (lf 3482023)) (node (lf 1351717) (lf 14161633475) (lf 15772459235) (lf 3244337))) (node (node (node (lf 1695889) (lf 3178861) (lf 1695889) (lf 1695889)) (lf 11879686315) (lf 14832738501) (lf 139104127639781)) (node (node (lf 118207768879251) (lf 17046683653) (lf 118207768879251) (lf 118207768879251)) (lf 12416606359) (lf 121510330671253) (lf 140754200363224)) (node (node (lf 2214846491) (lf 128654135607336) (lf 2214846491) (lf 2214846491)) (lf 139100906021037) (lf 1135028616763703452) (lf 3244303)) (node (lf 1026915284316102788) (lf 15369609413) (lf 128108474425541) (lf 3408193))))) (node (node (node (node (node (lf 286725) (lf 3178821) (lf 286725) (lf 286725)) (lf 10846892702916925472774) (lf 47834057990211) (lf 1044961022799544484)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 5436465227) (lf 16980484325)) (node (node (lf 118208171532435) (lf 10200743943) (lf 118208171532435) (lf 118208171532435)) (lf 104465954128038) (lf 990909030104334484) (lf 2072701)) (node (node (lf 4228112411) (lf 117660227125306) (lf 4228112411) (lf 4228112411)) (lf 138551150084252) (lf 6376087631) (lf 3178773))) (node (node (node (lf 873787397950718084) (lf 3260753) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 15638077637) (lf 15638241449)) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 16040714443) (lf 17114718443)) (node (node (lf 7969822190145161576596) (lf 16643981319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416524441) (lf 972895731106496662) (lf 210015244632158)) (node (node (lf 2214846489) (lf 128657222615126) (lf 2214846489) (lf 2214846489)) (lf 17114325151) (lf 140202699612375) (lf 3195163))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 12175328513094859710530) (lf 131407546245291)) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (lf 11879702701) (lf 6107619411) (lf 17248919729)) (node (node (lf 120407060603027) (lf 14630469649) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559963) (lf 1558297154224275530) (lf 141304291885304)) (node (node (lf 87650737709102135901454371) (lf 138555109113976) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5570617411) (lf 23622975520) (lf 3424553))) (node (node (node (lf 1417349) (lf 3539301) (lf 1417349) (lf 1417349)) (lf 1053944578930204834) (lf 7315497035) (lf 68726792478797)) (node (node (lf 954846693886673028) (lf 14362386518) (lf 954846693886673028) (lf 954846693886673028)) (lf 3825623077) (lf 1744981) (lf 15168323762)) (node (node (lf 10478020867438799962132) (lf 119856968712216) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 4094124077) (lf 990912328639266970) (lf 3211529)) (node (lf 3020234789) (lf 55530505150531) (lf 1053967672365564066) (lf 3424565)))) (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (lf 783718705347707014) (lf 14430036163) (lf 7449665575)) (node (node (lf 139273) (lf 3473779) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 5302214727) (lf 16980484269)) (node (node (lf 1253401) (lf 12482723847) (lf 1253401) (lf 1253401)) (lf 104465551376534) (lf 52232641372183) (lf 208915598770236)) (node (node (lf 6375858207) (lf 136351925076026) (lf 6375858207) (lf 6375858207)) (lf 8523341883) (lf 8523604055) (lf 3293461))) (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (lf 8560118009301034123428) (lf 972891882010476680) (lf 16712016041)) (node (node (lf 3422773267) (lf 3441021) (lf 3422773267) (lf 3422773267)) (lf 11745452199) (lf 8781650092566125297862) (lf 17114718383)) (node (node (lf 1269787) (lf 17046683655) (lf 1269787) (lf 1269787)) (lf 136351858360472) (lf 136903762043093) (lf 1720444884026638398)) (node (node (lf 270361) (lf 125358956118106) (lf 270361) (lf 270361)) (lf 4228259873) (lf 140202699579599) (lf 3522845))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 96218878664867) (lf 120410282221763) (lf 131407411962027)) (node (node (lf 5704425491) (lf 1187845) (lf 5704425491) (lf 5704425491)) (lf 1466419) (lf 6107586579) (lf 1153052362330144944)) (node (node (lf 120409073901723) (lf 15704342545) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 12765570287405265141786) (lf 3219847)) (node (lf 15235063971) (lf 13356277955) (lf 6778806339) (lf 3195179))) (node (node (node (lf 1679533) (lf 3457383) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 14027432139) (lf 13429720636300764741676)) (node (node (lf 47830433718291) (lf 15301910628) (lf 47830433718291) (lf 47830433718291)) (lf 3422855189) (lf 1531270608053633044) (lf 25233924152)) (node (node (lf 10805813397) (lf 138548666662936) (lf 10805813397) (lf 10805813397)) (lf 499757) (lf 121510733455517) (lf 3195149)) (node (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 55531981545509) (lf 3359035)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (lf 31339370061861) (lf 14564253893) (lf 196819158614054)) (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (lf 4228259887) (lf 7449731143) (lf 1957999)) (node (node (lf 10330428896601853558792) (lf 14362001415) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 991289) (lf 1540282755446259734) (lf 139104127525053)) (node (node (lf 10671579287) (lf 119860995244116) (lf 10671579287) (lf 10671579287)) (lf 69823216705567) (lf 52232909938767) (lf 3277079))) (node (node (node (lf 1351813) (lf 3490133) (lf 1351813) (lf 1351813)) (lf 8560118009301034107016) (lf 1044953874766004360) (lf 59930565173323)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 14027448525) (lf 16040960233)) (node (node (lf 10404224882845128286226) (lf 11274616849) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064422427) (lf 136903762043033) (lf 140754603065566)) (node (node (lf 1335331) (lf 139652607492186) (lf 1335331) (lf 1335331)) (lf 1441185969645944864) (lf 1144036915530088606) (lf 3522851))) (node (node (node (lf 368669) (lf 3490145) (lf 368669) (lf 368669)) (lf 129204227498147) (lf 129207314800843) (lf 1071986469458690218)) (node (node (lf 5704491029) (lf 10201636888) (lf 5704491029) (lf 5704491029)) (lf 3959840803) (lf 14295916739) (lf 1153051262549885104)) (node (node (lf 981886983818403986) (lf 16912449553) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844221082) (lf 121510733439179) (lf 3350935)) (node (lf 12013887651) (lf 13624729795) (lf 811043) (lf 3522861))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 14027432133) (lf 16980484331)) (node (node (lf 10256777031044749778950) (lf 16644087928) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 1387141673934684180) (lf 121510599237829) (lf 141303956185273)) (node (node (lf 14832607389) (lf 117659019165736) (lf 14832607389) (lf 14832607389)) (lf 8389107741) (lf 139103053717661) (lf 3326221)) (node (lf 774711505958748292) (lf 125907840311491) (lf 1603336999258325028) (lf 3309887)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (lf 10920724719606218145800) (lf 14027382921) (lf 1908965)) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 14966989007) (lf 69826438324303)) (node (node (lf 119309428007063) (lf 15301640199) (lf 119309428007063) (lf 119309428007063)) (lf 3825541145) (lf 122609976631447) (lf 139104060407996)) (node (node (lf 14966579351) (lf 138552693194836) (lf 14966579351) (lf 14966579351)) (lf 17114325179) (lf 69825364451359) (lf 3473689))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (lf 58827026571307) (lf 58829174300739) (lf 13355938164705535475786)) (node (node (lf 14161207443) (lf 3473791) (lf 14161207443) (lf 14161207443)) (lf 26941189365801) (lf 5839167571) (lf 16040927409)) (node (node (lf 87421711769747) (lf 14227767313) (lf 87421711769747) (lf 87421711769747)) (lf 11584834534455803985946) (lf 16711884953) (lf 141304359002361)) (node (node (lf 6644080675) (lf 139653278580836) (lf 6644080675) (lf 6644080675)) (lf 4765294659) (lf 23623090256) (lf 3227943))) (node (node (node (lf 1286289) (lf 3391845) (lf 1286289) (lf 1286289)) (lf 129205167055019) (lf 1053962173398221003) (lf 1941613)) (node (node (lf 117108525670547) (lf 12483338298) (lf 117108525670547) (lf 117108525670547)) (lf 1466515) (lf 14430134419) (lf 203416228479026)) (node (node (lf 1946378261) (lf 92369177608216) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 122610245001371) (lf 3514795)) (node (lf 2751766563) (lf 15235375299) (lf 15369789635) (lf 3260721))) (node (node (node (lf 1302663) (lf 3195245) (lf 1302663) (lf 1302663)) (lf 11611234469) (lf 15906480325) (lf 130307900350669)) (node (node (lf 10671562903) (lf 17046741118) (lf 10671562903) (lf 10671562903)) (lf 12819308695) (lf 990910679573217476) (lf 140754200363192)) (node (node (lf 2214846487) (lf 136350717116456) (lf 2214846487) (lf 2214846487)) (lf 139100906021021) (lf 1135028616763637916) (lf 3260687)) (node (lf 1368103) (lf 15369674949) (lf 130307497681093) (lf 3440961))))) (node (node (node (node (node (lf 286727) (lf 3195205) (lf 286727) (lf 286727)) (lf 11342766243) (lf 5839052867) (lf 1062975421309026468)) (node (node (lf 1695919) (lf 3359091) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 5436465223) (lf 15906676941)) (node (node (lf 14429642899) (lf 10201653272) (lf 14429642899) (lf 14429642899)) (lf 104465954128022) (lf 990910679573102740) (lf 25502392428)) (node (node (lf 6375596059) (lf 119859250413626) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 8523604059) (lf 3195157))) (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 128105521160359) (lf 15638143173) (lf 2040041)) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 14966972615) (lf 16040943823)) (node (node (lf 7969822186296669536392) (lf 16644104312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16711622825) (lf 999917878962077846) (lf 210015244632126)) (node (node (lf 270367) (lf 136353804124246) (lf 270367) (lf 270367)) (lf 1144019321196232862) (lf 122610245099679) (lf 3244315))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (lf 10994520702001000833058) (lf 12175328519692063703115) (lf 130307900334283)) (node (node (lf 1677893651) (lf 1089543) (lf 1677893651) (lf 1677893651)) (lf 11879702697) (lf 5839151171) (lf 17248886993)) (node (node (lf 120409073885339) (lf 14630920282) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648939) (lf 1558297154224275482) (lf 3162371)) (node (node (lf 11208532131) (lf 139654620758136) (lf 11208532131) (lf 11208532131)) (lf 6644359235) (lf 1859683) (lf 3457321))) (node (node (node (lf 1679493) (lf 3359079) (lf 1679493) (lf 1679493)) (lf 1417261) (lf 5436448837) (lf 68726792478765)) (node (node (lf 954848892909928580) (lf 14630469637) (lf 954848892909928580) (lf 954848892909928580)) (lf 3825623061) (lf 46734814781461) (lf 2039929)) (node (node (lf 10537361557) (lf 125354526933016) (lf 10537361557) (lf 10537361557)) (lf 4094124061) (lf 999919527894007962) (lf 3227913)) (node (lf 55528357437477) (lf 55531042021443) (lf 1876069) (lf 3473717)))) (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 1384489) (lf 14430101703) (lf 196819964149830)) (node (node (lf 270353) (lf 3506547) (lf 270353) (lf 270353)) (lf 1433647) (lf 6375989323) (lf 139104127590605)) (node (node (lf 18143619768341) (lf 12483354682) (lf 18143619768341) (lf 18143619768341)) (lf 1515577) (lf 1540282755446358086) (lf 208915598770236)) (node (node (lf 10805829783) (lf 138550948364346) (lf 10805829783) (lf 10805829783)) (lf 8523341871) (lf 6376054815) (lf 3162391))) (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (lf 8560081976655523119240) (lf 1044949476048404616) (lf 1925227)) (node (node (lf 5570256915) (lf 3473789) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 1712209) (lf 140203773485263)) (node (node (lf 50031738724379) (lf 17046757502) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 119311441764505) (lf 141304358887647)) (node (node (lf 88521290514576) (lf 128657491050586) (lf 88521290514576) (lf 88521290514576)) (lf 4094042145) (lf 140202699579551) (lf 3359011))) (node (node (node (lf 11342651529) (lf 3375457) (lf 11342651529) (lf 11342651529)) (lf 102816082665643) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 1946361877) (lf 1089553) (lf 1946361877) (lf 1946361877)) (lf 483379) (lf 102157552558725185994768402) (lf 1071986469257216176)) (node (node (lf 120409073868947) (lf 15704662122) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 122610379350227) (lf 3227907)) (node (lf 11476983971) (lf 13624713411) (lf 6778806307) (lf 3244331))) (node (node (node (lf 918828892453732484) (lf 3506535) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 13758980293) (lf 13429788191944845393964)) (node (node (lf 47830836387863) (lf 15704342533) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674337452068) (lf 186922681532436) (lf 25233924152)) (node (node (lf 14832378013) (lf 139648178307096) (lf 14832378013) (lf 14832378013)) (lf 499741) (lf 139103053766861) (lf 3244301)) (node (lf 125905424130211) (lf 13758931139) (lf 59930162274341) (lf 3391803)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 15637995717) (lf 196819963920422)) (node (node (lf 1319057) (lf 3408249) (lf 1319057) (lf 1319057)) (lf 7449485359) (lf 7449862223) (lf 8523735147)) (node (node (lf 10330428900450345598984) (lf 14362402902) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3825541145) (lf 12617996332616565440534) (lf 140754468831452)) (node (node (lf 12819095707) (lf 125358553464916) (lf 12819095707) (lf 12819095707)) (lf 11732696719070832476190) (lf 69825364451415) (lf 3375385))) (node (node (node (lf 1613957) (lf 3539285) (lf 1613957) (lf 1613957)) (lf 1400875) (lf 1663051) (lf 59930564976683)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 1712335) (lf 17248936173)) (node (node (lf 10404368998033204142098) (lf 11275477032) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576115739) (lf 16711885013) (lf 140754603065534)) (node (node (lf 2617548835) (lf 128658162139236) (lf 2617548835) (lf 2617548835)) (lf 1441185969377509408) (lf 1144036915530023070) (lf 3178789))) (node (node (node (lf 630813) (lf 3514795) (lf 630813) (lf 630813)) (lf 129205167038635) (lf 129207314768067) (lf 1071986469458493610)) (node (node (lf 83418980732527781374738436) (lf 11274616837) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959840787) (lf 14295916691) (lf 811091)) (node (node (lf 981886983952621714) (lf 16912621692) (lf 981886983952621714) (lf 981886983952621714)) (lf 855787295844155546) (lf 121510733439131) (lf 3416479)) (node (lf 15235113123) (lf 14161600707) (lf 7181459523) (lf 3178801))) (node (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (lf 7315365933) (lf 14832771277) (lf 15906726093)) (node (node (lf 10256777031044682629126) (lf 16912449541) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1387141674337337364) (lf 121510599237781) (lf 141303956054201)) (node (node (lf 8117414157133615939732) (lf 119858042454056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8389107757) (lf 1135028616763703500) (lf 3162383)) (node (lf 1026913085091496068) (lf 125908377182403) (lf 13134568224772871192612) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 10920724719606218129416) (lf 15638143175) (lf 15638241449)) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 16040730831) (lf 69826438324271)) (node (node (lf 119309428007061) (lf 15301927012) (lf 119309428007061) (lf 119309428007061)) (lf 8120639529) (lf 122609976533143) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 139652204838996) (lf 14966841503) (lf 14966841503)) (lf 140200551866543) (lf 69825364418639) (lf 3490073))) (node (node (node (lf 319495) (lf 3473751) (lf 319495) (lf 319495)) (lf 58827831877675) (lf 58829979639883) (lf 13355938164705535475754)) (node (node (lf 12013756563) (lf 3506559) (lf 12013756563) (lf 12013756563)) (lf 3288719401) (lf 6107603027) (lf 17248936145)) (node (node (lf 102815008792731) (lf 14228267092) (lf 102815008792731) (lf 102815008792731)) (lf 11584825526706189451290) (lf 1117012018962530456) (lf 17249067261)) (node (node (lf 2886000675) (lf 136355146301546) (lf 2886000675) (lf 2886000675)) (lf 5033730115) (lf 23623090208) (lf 3309863))) (node (node (node (lf 1417361) (lf 3424613) (lf 1417361) (lf 1417361)) (lf 129205167022243) (lf 1679437) (lf 68726792478821)) (node (node (lf 117108525703317) (lf 14227767301) (lf 117108525703317) (lf 117108525703317)) (lf 12550824099) (lf 14698569923) (lf 1859795)) (node (node (lf 2214830101) (lf 102264782405656) (lf 2214830101) (lf 2214830101)) (lf 499771) (lf 999920078253867210) (lf 3547567)) (node (lf 55528088969251) (lf 8338874188302428700867) (lf 15369789603) (lf 3309873))) (node (node (node (lf 1433735) (lf 3309933) (lf 1433735) (lf 1433735)) (lf 12684992683) (lf 15906611405) (lf 130307900350637)) (node (node (lf 118208171548823) (lf 1187847) (lf 118208171548823) (lf 118208171548823)) (lf 12819259543) (lf 8117540287063797563540) (lf 140754200232120)) (node (node (lf 4228128799) (lf 138549740404776) (lf 4228128799) (lf 4228128799)) (lf 103916332482716) (lf 1135028616360984732) (lf 3293455)) (node (lf 2751782947) (lf 125908377247941) (lf 130307497435301) (lf 3522881))))) (node (node (node (node (node (lf 548871) (lf 3227973) (lf 548871) (lf 548871)) (lf 11745435815) (lf 5839118407) (lf 1062977070777794724)) (node (node (lf 927837191354318982) (lf 3391859) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 6376005711) (lf 15906676909)) (node (node (lf 14429708439) (lf 11274616839) (lf 14429708439) (lf 14429708439)) (lf 101167016493206) (lf 1761367) (lf 208915598770236)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 4228341807) (lf 6376087583) (lf 3227925))) (node (node (node (lf 73733) (lf 3195219) (lf 73733) (lf 73733)) (lf 101716705222821) (lf 15637979273) (lf 16712016041)) (node (node (lf 3422740499) (lf 3391869) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 16040714439) (lf 16040943791)) (node (node (lf 7969822190145161576584) (lf 16912449543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622809) (lf 999917328870719638) (lf 210015244501054)) (node (node (lf 2214830105) (lf 138552827412566) (lf 2214830105) (lf 2214830105)) (lf 4228358177) (lf 140202699612367) (lf 3277083))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 120410416455883) (lf 130307900334251)) (node (node (lf 46730922074131) (lf 1106053) (lf 46730922074131) (lf 46730922074131)) (lf 11879686313) (lf 5839151123) (lf 17248886961)) (node (node (lf 102815008776339) (lf 15301640209) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648923) (lf 1558297154224209946) (lf 3187075)) (node (node (lf 11476967587) (lf 139654889193596) (lf 11476967587) (lf 11476967587)) (lf 6644392003) (lf 827491) (lf 3522857))) (node (node (node (lf 1417373) (lf 3408231) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 7315529805) (lf 68726792429645)) (node (node (lf 954848893111279748) (lf 14630821978) (lf 954848893111279748) (lf 954848893111279748)) (lf 4094058533) (lf 186922681647172) (lf 3080313)) (node (node (lf 12684861595) (lf 128653061865496) (lf 12684861595) (lf 12684861595)) (lf 8389107771) (lf 121510733455565) (lf 3326217)) (node (lf 6778331173) (lf 55531042086981) (lf 59930162520133) (lf 3506485)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 963883583311200390) (lf 196819964149798)) (node (node (lf 401425) (lf 3539315) (lf 401425) (lf 401425)) (lf 3288719403) (lf 7449731147) (lf 139104127590573)) (node (node (lf 10330320810210796666888) (lf 14227767303) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 466985) (lf 1540282755446358038) (lf 141304224653533)) (node (node (lf 12819112095) (lf 139650460008506) (lf 12819112095) (lf 12819112095)) (lf 8523341855) (lf 8523604047) (lf 3211543))) (node (node (node (lf 1122437) (lf 3424597) (lf 1122437) (lf 1122437)) (lf 8560118005452542083208) (lf 1044953874094915720) (lf 61030211084363)) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 5436465229) (lf 140203773485231)) (node (node (lf 50031738740763) (lf 10200743953) (lf 50031738740763) (lf 50031738740763)) (lf 34638710399003) (lf 16711885015) (lf 141304358756543)) (node (node (lf 88521290481808) (lf 136354072559706) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969646010416) (lf 1144036915530088654) (lf 3391779))) (node (node (node (lf 6198790635083801870468) (lf 3408225) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204361732267) (lf 129207314784459) (lf 129207851638955)) (node (node (lf 46731190542357) (lf 1187973) (lf 46731190542357) (lf 46731190542357)) (lf 417827) (lf 14430150867) (lf 1153052362329948336)) (node (node (lf 837756402579759250) (lf 16643981329) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 122610379350219) (lf 3260675)) (node (lf 12013854883) (lf 14161584323) (lf 876643) (lf 3260715))) (node (node (node (lf 385055) (lf 3539303) (lf 385055) (lf 385055)) (lf 7315267629) (lf 14832738507) (lf 13429788191944442740780)) (node (node (lf 47830836371475) (lf 15704563818) (lf 47830836371475) (lf 47830836371475)) (lf 1387141674337452052) (lf 121510330785989) (lf 25233924152)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 1024061) (lf 139103053766813) (lf 3260685)) (node (lf 125905692565667) (lf 14295802051) (lf 1603340847750594628) (lf 3440955)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (lf 10920724719606218145828) (lf 14564335815) (lf 1612349146315407398)) (node (node (lf 1450129) (lf 3424633) (lf 1450129) (lf 1450129)) (lf 3154468903) (lf 14027448523) (lf 7449960527)) (node (node (lf 10330428900450345582600) (lf 14630469639) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 8120639529) (lf 119311441748119) (lf 140754468831420)) (node (node (lf 14966579355) (lf 128657088397396) (lf 14966579355) (lf 14966579355)) (lf 12819325103) (lf 52232909938719) (lf 3408153))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (lf 25841543503907) (lf 50032947060803) (lf 61030076801099)) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715651750) (lf 1712333) (lf 17248936169)) (node (node (lf 10404369013426501156891) (lf 12482723857) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 11584834534455804051498) (lf 14564368537) (lf 140754602934462)) (node (node (lf 2885984291) (lf 136354743648356) (lf 2885984291) (lf 2885984291)) (lf 1441184869865881632) (lf 1144036915261587614) (lf 3195173))) (node (node (node (lf 630829) (lf 3539297) (lf 630829) (lf 630829)) (lf 102816082649251) (lf 981897982156300482) (lf 1062978719843958954)) (node (node (lf 86321931657363) (lf 11275378728) (lf 86321931657363) (lf 86321931657363)) (lf 1532083) (lf 14698602707) (lf 811059)) (node (node (lf 1286173) (lf 17046683665) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 121510733373595) (lf 3449251)) (node (lf 8338730055520019054755) (lf 15235342531) (lf 7181459491) (lf 3211569))) (node (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (lf 90673421238059478307651620) (lf 15906513101) (lf 15906726061)) (node (node (lf 10268893331) (lf 16912523388) (lf 10268893331) (lf 10268893331)) (lf 12819308723) (lf 119311307415701) (lf 136904835801273)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 8389107741) (lf 995415378645057692) (lf 3211535)) (node (lf 1026915284114751620) (lf 14295867589) (lf 1603340847750348836) (lf 3375425)))) (node (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 101716168335525) (lf 15637995657) (lf 16712016101)) (node (node (lf 1812111379) (lf 3539321) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 13893198023) (lf 8523735119)) (node (node (lf 6789122479188201341064) (lf 15704342535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639513) (lf 999917878962176198) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 119861129461846) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866527) (lf 69825364418591) (lf 3522841))) (node (node (node (lf 581639) (lf 3490135) (lf 581639) (lf 581639)) (lf 58827026554915) (lf 58829979607107) (lf 13355938164155175485482)) (node (node (lf 14161240211) (lf 3539327) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 5704933443) (lf 17248919785)) (node (node (lf 120407194837147) (lf 14362001425) (lf 120407194837147) (lf 120407194837147)) (lf 11584834533905444192282) (lf 1794139) (lf 17249067257)) (node (node (lf 3422904355) (lf 138554169589866) (lf 3422904355) (lf 3422904355)) (lf 6644342851) (lf 193520355377184) (lf 3375401))) (node (node (node (lf 1679505) (lf 3457381) (lf 1679505) (lf 1679505)) (lf 837765199746654370) (lf 5436448843) (lf 59930565189709)) (node (node (lf 702645114753925252) (lf 14228168788) (lf 702645114753925252) (lf 702645114753925252)) (lf 12550824083) (lf 14698569875) (lf 1859763)) (node (node (lf 4093911069) (lf 116558433779736) (lf 4093911069) (lf 4093911069)) (lf 4094124061) (lf 999920078253867162) (lf 3383707)) (node (lf 55528357404707) (lf 1613893) (lf 15772442819) (lf 3375413))) (node (node (node (lf 1695879) (lf 3342701) (lf 1695879) (lf 1695879)) (lf 15906218155) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 14429659287) (lf 1105937) (lf 14429659287) (lf 14429659287)) (lf 12013854871) (lf 990910679573217428) (lf 136904768684216)) (node (node (lf 6375612447) (lf 139649252048936) (lf 6375612447) (lf 6375612447)) (lf 138551150198956) (lf 1826911) (lf 3326223)) (node (lf 3154452519) (lf 8412670172895966150788) (lf 1062977070778040516) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2268368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133c290857f0eb11f163f280e9005600a43748893112a1d7c3aa88650fc20bc416586d716511d663f280e9005600a401386e91126225444d875f0eaa1d6445987e10f8a0bc45288219059623640fd830b070a0e6c53f4b358cb617fa599c5810b792cc6476865d11d12cbe3758aa9165b29bc44a4b2b850a01b2594c613164f07ec1834b258ebe2c8641b850c8fcb1f944788b21061e18ac46a4b23963e1c12590c30d00022c4c4684b1f94ce229258ec5330dfd1f9647887e500022344587c327160314ec37e4aab8d46287a3f2c8f115561f92578c8ab0e092aae00088d10a762c7401580290dfe2aac39d88f915e20b2c16b82f111b21f7c1c58b1095e303a45878306955723d41b78af08fcb23c400088d101d223842998b1d0fc9217e016802b00522c023f2c6ff005600a430f8aab11d207ec575885f060e1d6416587e505e12966015802905e2294416588d914b20c12578c02b00522bc258ec001064e234258dc36f0e112c66523850c962f226441d49ff93fe143258ac8b5106d2c4e29d86fe96231d7c4598050961f07ec5554ae394662162555c61f15562b8c4744b0d8bea23a2584c1fb0c292bfe2ec86e2959f1764338860080030004478831f0052009c5678af88913121c244477f805a00a4276475380e61d4c3bf4a798eaa171c53c400186220002569c3670671000657f8001161206ac0168029004e045c3ca87970ebe1d54421882d15a62c341ad88f50e3213b446e856911ca130c2c08544961b0dbc5694b0983562c22585c6df0ca52c26569836f0e8223d2583caeb11d12bfe1888afe960b14bc18686fc95af2b5c2764b03905a22a44274b018fc220b417886d909d52bfe47080e9005a00a401381ab022e1e5c3cc87550eae20b44288aff145e13b446e4aff8afe16f257ec36f07612bee3aa882d09d92be60d5811695c72b8c5754af78d0a01b23e3c75d0f8d1f0e44c87c295eb299c42c4af38d3e1c8a578c2f515df2ba43844aed95a20bd2575c02d00562972562c3fb0bfd0cbe3448ac4800306ac197800095d3274c3f1432f870a04ac1888ad306b60cbc46c8ae785ae0d4a3a5c9d3105d00060c081ab00021d2a572c5c70c1923262e3861280030c44569800111f204ac1ad88c106ba2362460c2d707360d4a000c0270052045c3ca875f11661e643ab87fb00020ed2028c58b0e4d000602888c90002230439387250b3a165414a877695c72b1c3e04ae18e4a27864f088b295bf103451e4add8e462b6e533884c95a700ac0148027022e0bd43d1cacb0f2d1d2e02881810002230407a878f0e961e8c09981ab15a52b66158808695af20bc2e18ad58eae2142569c3110052009c08b87970eaa1f845284ad195961fe2567c79d159b1d6c44e86ea891312243914aab8056009c3158aaa959722a43f04ac995021c8a563c8a910b52b16345806c958721543ce4ac1948a1c9255fc6250df1185e34a8616957b0fdc27d4abb8eae225a3d0c8a10f412ae644b88990ff51dde03981350eee2ade45187a2956b2abc3ef4ab38dd629a65348726956314342498722955f1d7c556c8b30e4d2aae10c88d4955300b40148aa2954f1bac2e78aa5913628243074aa3897613aa550c3610e112a7e3ac87c4953b1684229856495371a3c0364a998dda1c2454bc895152b22a44534a9394ce1f7a548c52b0df928fe0168029147d2a3e2678522951b14bc37c4a8b8b0a1c9a544c4550ac91fa63ae87e8950f20b4542c755150722543754a8194d21baa53fc72711f129f6376889511521f841784a7b8eb620ca53cc85b0be529de42f8883106129d61788a73906629c642a87e694df22a44164a6d94061f92535c69f0e4929a64498a67916a22ca532c6ef14c71834530ca331125297e2d1852694bb171c2f94a5b85b60b6401147bb91221eea3f5c75f0fd5296646588c307320e5c0434a5785961b6a52ac75f14a7224c3764a51859a293e015802905e1293633c8716949714d437c4a49880e143424a860c948f20ec522c8991171203e448880e9487173c36d45938986164c203850c948310043064a3f897a13aa51ec4cf0a52148a51dc6ed1417282c3f04a398f4e1f3e44087ce946f0b341b382ec946b1f7c519c8b510c928c62e385f0943711bc50d4a2f899e14ac2904a2d851e0912515c3bd08c211041f588131142200a23dc6030c0211ec343806c9443129c5104a2984ba1962513c5c90cba18ea512c5c90cba276c31d8a23914a21c645a887094430ad40434a1f8e7e1cca50ec5c90c7d286e238871494331b841a3855e942f09341aa4a1589ce10041ef83dc942717743714a118d52283e39e8732941b216c505c8a911292826441886a940f05cc1a94a05829a157a501c75910bd280628784e913ff20dc3af882a93cf003c0f489e693fb15b403649fb86f619fa4fcc2dd05be008a4fbc6530cb20a24238806c93eb1ddc4f9c0590e961daa4f8c745001d27be2ef84550cad27b62ef85e1004527ae06989e9801e279e02c874511421da2340c6810ee9279628689e3906e27863af89df91261b9a340c8a1103d19fe340867f00d9277622985a70ab9276e1b7870693b3003c039874911461dda4ebc77700e5275638289d38eae22aa4e8c6db0dd2221445a8892939f0f441e68650939b0c8c09349cb81fe148a4e4c031016605940a7807500d9) (ReplayFast.packedGroup 6 0x1d402f805b17e216dc39d857c97e32fc437e4bfb870a1c9a5fcc35b0e1127fe4ff8bd097ef079c17a4bf583ce29725f9c40108552fc64a0857f127a2fbe5f6832712612fb60688bd1105a1d545f5c84f16e306ac2de4a01928224f42bf807900ea017c02d80e90b6e15f450089510e761bf45f5830d126203445e8882d03561d543cb81109403250407484bb012a024c500850f018620dc3af889301a22dc44984beb812a024c02d88cf01ee0c9c072812896e32dc40944a01897628025f4c05f00b615342bb4be7962a224a5f2c35d12712f8e5438bd097c301d402d80bf02a12b36287883f959a20fa52bc75f01d2295a5efc12105f604a25dac39b06f9295e41b850e89eb026404b86a30ce61b3a1e7c94d0b922a1431284f50be221643af888510ca2ed42f28099012e024c02f88cf0e7e1b44349860d080214d4216893d07fe0f3c25d83d114ae1b8a5dac959129a189454285c90bca026404b807900ee162c27a85f110b21d7c4598bb50132025c02f805d0e821c8c34886930d992f7625d84e6977b16042dd4b918d2618325bac325060d13d632e8b910e822552070c0e1126214ec070893116ea25444a68a8501c224c427a80c3127a1b9c44a8755105a2f4227ac0c3177a25542e485390a5a13d44a889410dce224c44a875f0eaa22cc42d85f10cb62efc4ac8bdb8b162f4a5ecc35b0e352ef62e4865d177a24f429c8bb312a12ef638288ab0eae20bc5e88b758a622502070cb7501c22ef25e8c4bb09d12ef64a685c9150a25545a785f0977725342e48bb394fe17c2070cb751766042c542894d0b9203845dd8bbd12a12f3e3778a0d0be1274625d89d09777016c467873b17761c62070cbd11766038438c805f00b62f62070c10b17662f4403c807500be016c467871909ea038400f80b7016611642b285b7179e14bc4a84bd989ea15da5ebc6eb17ab224c3af88b317a71a543914bd1979e1d044a84bcf94fe2dd45e6ca85129a2f2e2e485f096eb2ecc085894d00f2017c02d88cf0cb619744aa8b750e82254418f81ab0dd6225c3ab88510e3613d42bb85bd01c214f426b857f003e02cc5e4c4590ac92f1e1c58a8a96eb2ecc32d894d0cba25545e28099012e01e403b8b74978b1cf438b4bc387162f060d583b0977f1cf438a4bb3976625441ad80c3150a0c6451d82f4977b17c442d8755112a2d825ddc4f501cd2ee62f186e2976f22fc1d8875d8eba1ff25d9c10b17652ed635886d09767016c467853501cd2ec61ff840f08592ebe34a860c975b0d6c061830d05e92e9e2c58722950b1bd44a88ba703b22a145ca4bab8a7624c25d3c6f5174e25425d4c9d3171d2e9e0f3832512692a1604b80930c4e08ca4e9c9d310b91bd654286f4974b1a543074ba3841e0eba5d0c4c513e12e7e0d58110973b131c16a86da973712fc26089e89733172432f83e70bdd2e5e10a81168deb1bd45cac1e712692e4e45a87949723026404b865b0da52e3e32e8706971b23f44658089018e033c4f443db88b20f6c3714b8b8e2a25525c4c38506151d264518748970f06a44fac9f500e52e0e138826d076d2df62b485b08deb229c0ec894d0b922df45c086f512a21b9c449875f10ca2e0c4ac8695012e024c30781fb0c5208b25c2c63f0c7a118c2204b838e7a2d644aa4b81812e024c314823296fb026404b8b7d0cb618a43694b7f819a0bba551c0d115452df642d81d9129a17242f783df0132025c04986290da208b421682330d2607ec200830d0c2221943af88930dda0c944a84b7b845a1a4c0fd860e96f30c4c5bbc2cd06ba0bb25bac6b10d9d2dce3b4805896e30c343764b5f8afe16145af4b6f86de2db65a5870896d72a5c37549d593aa225a5b4c52f0a7625044988b6789762d9606884e896c729fc2f74b6186321baa5afc55d12892d7616889f096b70e141a849f18e8e27c25acc65d0e092d5e37380d116ab227453d84e896a72d344a84b5181a20bba5a7c9d510b92d363828b4b950a229a5a4ca7709cd2a7626b8a9c968f08f412185450a8604b4098843f087227a2409c8a110250e061e6846d07fd0dfe1c0806706fd2d16268855e96871c6438b8573065d11de23b84730bfd2ce650d8456961b11e41ff4a8f80ba017c04c86910da5296626b85650aba149c05c856f029d105e29084170a4d27f62b789fc8fc31b7428047c58a5a2a3a3acc7c511aa1f943ac831d005a00ac01486eb112a1d543f0885b05ea0bc41ad836f0dae23d438b865b0d062c323e2c7e5000223443e288e11672296259fc3130dd529fe50686e694b303a459f800111a20134092812702d61f9418988cb035a020c52c47c5919603a400088d10a62013459f8127024a05ac01287c501ca136c53f852096830e1418247c5967e03a43f28a3d08020c4c3e24b3f80020c8c4684b398a6e2ce446e4b3d8eaa213c2de47598fca0c4c3ac4b3b840a0c1a59ccb2915512cde2758b29905a2a163aa88950dcd29fe0c881ac90bf2aec37347598fca1d6446e8a8510bd1d663ac87e501d200ac0148a7f11c21bac44988950ebe1d5445987e105e2294416588d9060a0e141cd805111f129fe3f2800111a203a429684cf0a4614842528a59947603a452c47598fca0004468802b00520c8c46a8a7f11c21bac44a87550fc20bd41b788f50e7a23e42c5875894ff000446880e90a5a)) (q (ReplayFast.packedGroup 6 0x22cc4a88c53128a026404b830d176a25642c286e9112e226445c8c690e452ed662986f500ba016c5da87369167314c62f86f500ba016c61088b312b21cdc37c8bb58e661acc5da87169167314c4a285851842317c6388723116622d44268c090df9300604c809700ee01e460f8c010da530261938c0898e3026404b8c698d261b3c33986951299291636d8723148a22223fec7fd0ffe215c2de4c218e82314a0e4c05b00be07242bd4b6b96d62a8250ac61f18e120fe1c2838b18410cd637385950986225444b88931152226445a884511720cd20e4ca150e1e31cc4a88c5f128a1bd404c809300b6233c480805f0aee0fec638842b0c46100449a831d039225042618581107e14320e4c3fb099e102c29085010162008c2ee8a130392181260ac2fd0dc518de1c2807500b60e2c49c82d706a605445f080b90a410cd631b85450e4e0b2c0958385066a305250acc690132025c50a4c738c3e317c02d805f0aee31c61fd8099012610ca596c6e7165a139a634c693128a31a4351895918da31ac4a84c6f8c362b12636c6830132025c3a086190da531ae2c28c2298d31a0c04c809700ee01e4358873d0c361b4a633c40114e3133c28f4833906629c41774c6587161c92270c01d00421382631c31106ba0b3417747798ef201ca531ca630dcd317e4a2805b00be15dc29b8c5f0a6a2542630c6831789317e49885290eaa250262ec897113221442c08b7098b72e543774c5987521bba62bcadb0b79314634a8c22942b1a0c36749f98b86214e42a88528eab16045ff464b87361d52321c01f029a2f221a7c901119e192c32186e3069e27e23aac7550dea017c02d873d0af615f42688a1514471a8c39c4a15985201dc02e826103aa074c371475f944618f2386ca970e191d5e5b58b1a869f1b8422a89ef069e15923aac71100ba016c1c146f58ebe285402f805d00b60e0c37a8939118215442bd46f5942a25541b78c5112a21bd42bf8aa1059a229c45587550eae213c3f18095012616f40d589310a6a0c9c37f81290c56030c49a830f05dd315625c86e298a32d2c6284c5380be016c2bd4c51942a313e58d8954989b2254625c755114e2c6a624c6251495311e4a686a30d9d2df635185cf1299285650a86f500f201d45be4c4594662292621cb1f0e1131063828c3f963e1c8a61ec7430d9d30ee4ea86e89867189437f4a15942a1d7e4ac8c3312aa15fc03c807500ba016c1c1836f0e1222943af88b30e4e0e141c5893905ae16d42a88352987316f43848c37952a213a61ac095012603fc193812698671bd403c80750ad216d2618c85b146130be5ff8930945317845144c2d82561512614c2d706a1309e32d8716984b0e1439a4b9188022e42607c0c318492e5604a8093061a0c7c49880ff0a5a049a50ac05b00be168c2bd86f50afe026404b873d09ea285436986cf0d262e525ddc0ff0f892e564a68c27099e2ffc498852d17fe24c42e786e711261d7c432860d0802272a50ac05b00be168c2bd873d09ea196c3418949185225445dd857f012a024c5ca8bff14292eee5428bba972b0c3402d805f0b4615ec34189491852254439e84f5129a172404c8093172a307c34986e911261d7c4328c0e985710042184b95861a254432d86e9112a1d5442d85f10c522e52614c05b00be168c2bd873d0dea14ac55f4c2587be140260ecbe30dc52ab60f38a308deb017c02d86f5155a168c2bb4aad8eb61bd42bf805f00b625642bb84d70a9e154460e8aad012e026433986cf0d263094614875f11661ca41c2838b12720b5c371864b06b130a644986e7184f18944a84aad984a19cc03b805d0e221adc3a086550ca225440ea86df0dce097c44983530ebe0e145564c258ce6026404b8c1f0d261b4c3a08951184727843914c2195ce24e260ec94d12b230745e94c1f8132025c368870f0d993076459875f11261b9c4a88c1b8e8230663128a8c982f1ac43664c1586a624e2609c8690eae304645c8722981f29042184c0d8cb617ba605c52f0dfd30265b88930980f03441784c059172300e44c8868980319cc3584be981a22d565aa86ec910b0254049830d0632285231bc843110a22cc2a186db0e4610d42e286370d2619444a64a159262280607f81268eb7017c02d857c8deb01e403a85b700be016c2be807500f216c42a7893d128228045f486f50eb60b644a886df0afe240446782db00462cfc25d8893112a1d7c3aa8837105a28542864be586ba0ce23adc75b05b21cec37d86df1202233c20e842507ba0b6c011475b8a761d6a5b4c05d119e07240f9475b927a24c418682cb16d20344419875b0fce0bbc16b8be48deb2fa403a80790b621544500857f0de92fc63af88850db52f8e00e801f0bc52ec641c88a9110d1bd637186f51762254259ecb3d10592ec649e89410ed314ec5f689308e8f026404980791202017c4678bb08deb24f44a086e7097601dc480805d00b6233c4498895112e1d7c3aa8757106e20b442d88510a1e14345e884e70b7616f4074809d01860eec23281a9018227b43a382610046176c4a486f51462196c5e2837d07360d623a3c94d11fa232c04481b30bba003c4a487450dea1d1c51887690cc20162500c93d12822fc44a88a010afe02540498bff1262049c090830d01862f8a5ffc31f17fb06ac37585bd15ab2b5444b4bf180f2) (q (ReplayFast.packedGroup 6 0x21da386c70d0dd5337e02681288fc722643f14873915221ca66ec67b0ca211b42ff4cdb832e0d4a66cc6750cee01b266bc67f0e2d335612a83508eeb1dd40394cd384fe0982668c57f199f12b42e04ccd8342170a665c3770e1133262c88726998f03341bb82ee8ee301644258770998b1654661c4c30a1933062e389948e931d240074b0b96160d42403c05907d21db44488806997f0d6c1a84cbd86b6030c1774cbb904220164518804997318ac29d87009077130c44c883b0a1d32de3158b12996b02cc0b280e49967071c0fb4c2b895a30aa0e7c1cf039a0d42658c6df0bb217741308350995f013429d8126995b1a4c39c4cab8b16308a654c2ab06b1329e2c28bd2994b12c4340c68100e5328e12e8350845707641154ca18b461ce264fc4d70dc5327620084ad0855326e11a83589933188437d4c978c56302a64ac62b0dfd324e2e789969923130c4c943f987f217fa4fbc35906a2059c4fb4c8f8cf2194a57bc68715ed307605f8c1c901722844054c45988a183a646c4d10ad21c645a28c8b8aba0a240b38a1b00d932263738be70a252b06455885102be1c22434cac110d1321e1578260990b15cc2b8806c990701a4035837c94c31ba4530861299030d844c44c7f806a180a63ec8870db531ee0f6860098f31cfc60c4ad9808a2b6263bc6ab073a1cd263ac627064a1bea639c6ab07421cd2638c031006a1402634c6190c0d317e141837c98bb133c29584fe98630e6c39a4a6d83ce29b45564c21924a021a5d8c1990a4d2e762d683a30e6d0f662af856107b211623bac8a10ee929b653682ec95c70f3422c48978a6a26ba435c60d15c617ba41bc03102de0cba416c6db176214323cec031006a140a11bc34f039215a449e84bb0a0e1d6c4a889490dea23f404485c70f3a14f408582370dce225444d88931152220c45a882d10d620dc274860d1492184c288850d053e02742c6885b80e603c43bd88810f251ebe4548c30846f1d6c4a889e3069e10142038401039215a43ad86f512a21e744a485c7127a12ec47e8099012e024c04488cb0dce2cb444a889b112e0f7c1f388a911062264216885b105a221c43587fb09d208dc4ac873d09ea18a454289350be20c7432d86cf178a1a4c1ad860f03fe07f439b838507360ec449c8b9d034a27623b5c3850e7108de4a889490dce225c44c8851112a22a43d78405080e162c28785bb0b7a02740d281a90b8e23f404488cb0c5212c449a881f1042228445187450eea1dac007807300b207f40f082cf046e070a60fc2cd05d92c862738a770be51e764a4893d164225642e384bb0a0e0264049807500b6240403c86e7165a226c44983df110622d452c886b106e10ac3098511081e07ec074801f09ba0f4c2b2879d029e30061cd830a964312ec2c586e7165a224c1ef88b514b22c825f9c6fb063618ac49a4b95821a2f42432c73b0e651d6e3ad834f18da1d044a48b9509ea0f3c4324b958eb61d043128c0090cb1d6c31288648eb71d6c29a8b94976b1cfc37c4b95869e1d6c2838b938c4a22ca5becb5912992da632d870494b707ec3094a598132024c5f945538aa61b8a50ac2d7061527b629a8a14914f1d2c273482f913220ba432c7410df1217644c885c87b7233c480810513d90d3e4a0834f12a214bc1a7895107b607244a084d70dea1484432873b0e6e0bec37e48658392250426b86f5069e254428f84010a4203a41ed8569127a233c4808959186a0414498879d0dc617144f6894d114e1bf434a830d0c1a034443281ab17260442453c34f12a21d041ed479991321e623cecbb514b60f4c2b243db92aa25041a789510392135c37a805b119e017c2be852b145e147c61a810501be140420a86ff00b6233c19280df126a2c6c28088ab07be226450a885d17ea25221a7c9410f3a0d3c02d805f172a15f21a7c3db069e1b943a1434f87b625644aa81c909ae1bd404c809700ee01e43758895112e22a444c88a711721c14384865b06b61b3c35886930e4a0e14550883f12722ed41a7835082bf057c2de479d8392250426b86f50f3a149c29085310802072426b893116c2102c20e889b14b6307c44186e30d2621ac2e2860c8f3b07242b4893d128203a407f893116c20c7c0d5889d10aa1e7419a43db8392135c37a807500f2017c5b4873d09ea1cdc399869316fa1b9c44d888310d61834200852707360bf41ed8a5896d325540e484d70dea016c03c805f0afa1b9c44a889b1152220c453886b18421a4c5be86a3129a1834200870514e2149c32d865d09e625246298c5d0bb61b8c30285ff0c3a2da262ec8cf1202008c52d8a1298a7007c05c8bc898431bd44aa86e7112a22a445387330c972a843254c098c9e0d6252dc8cf1202296a5dac07500b60b5c559c2db029d299616b86e294ab1a4c329464b8c9624e219ac0d10221072602d805f0aee317c19a81c911670264049890100f210c421983ef081d07266298335183e1a4c4598951039225242e38c5f0dea133c5ca851f0802299231bca5510c90cd65da88b312a2314c62f89450dea1c44387873d12b2161431b8335128118de31b8b9515652ed6459895118a6251437a8bb5181225643998693116625440e489490b8e317c4a286f50132025404986e71136220c435860d080229c44a08c5d126210ac27c8128981316146388c22976b) (ReplayFast.packedGroup 6 0x35464728917128625d44d78d4f83ce0c5c6a3c6eb1a562252698c2cd097634c44bd85c713bf2fc44ef4d259a8e2654474891b134226ac16684bb1a9e29bc3f887ff09d2139c2a183c7019611846a8850d162a21342dd84831a49354e1f5800f10113546273846109d2032c1e3891b11d2122c6924d4f89760b3441c884f0a1a143c2dd85bd02f6353c5f8882b09d2139c06880cb077611941f588030f1a03c26a7c5bb090a246c47483c51a6e20ac3e985450a8604c422f8d258ba6173c6924d37878a13a427380cb08ca34da6a3cd4712e2264c4c88d4d8986350a6a3cd47133e12f41668d499a9220ac6a5c5c717e1352627480d1161e25826a3c4bb1a8e350c4ba4d4789760b3469885c70f5a29ec25d84e901a22c3c4ad4d45864e1bf26a1c2cd0db7171c36d4d41859a1ffa697cd2f116d34fe28785c703021ffc09982cf1a7b1d343d24d3b864e1bea69cc661111d34de1f588030ba627c268fc97f1a3e34d645b8cee9a671ffc45b4d318b8e12f416686db8db61fa44634d2f859a347a696c9b3156a25d2695c2cd14de2b2c3ff82f1183e172c2e680d301960d8c4f88b731a530f9c2734d27862e130c691c2cd1a453496221874d102d348e3758d1f112934864c985811321347e2e387fe956b0e2c55a88c69a3b2adc4eb4d1b920e2354499872707260e443738895113a29bc3f887ff10a613a42a285430b9617342dd809f0906276268cc4c30a1d345e3758d159126344e5338cee918f0d744634d119a2216142c5899e9a2326a42c089b29a1f093c32a4d0d8a020f2c2914d0b8b5616b400d4d09893612942184d0799ea0f5c29149f784ba27da682c421084a1b32681c19702a1340657b806d07fa181267fc2af0566075a67ec25d19b2194a67dccd90ca133e604284a10cb2228412f4cf780f601fc2d84cf5808e010c2914cf3835616fa5d2c5cf174933c64bc896703560c6c1d84cef87161c9a63ecc7d1967270432e89ba98ff065c0a74c7d938224a44dd4c1d81c22522496c5c70cba17ba494c5c90bdd24960198c7e8b6702042db45af8b66020c2d7492180fe01ec2db491d8d6e1afc328491989a6177c371491583360422488cb7112b92436280817109f5233e37a8567119d24265748706920b01a40a74901910607341814891838e224247fc1e7146d23de1938964919f153c2b588a100d9231e166830f1187079c17648b588aa0f72454c5351147187c37f48a18ca209fc32c489983560c6c1db489184f607ca447c1e51461008e47180229117237c445488991ee2222441c8f31105220647d888090f723bc43d485591a62152425c8eb1095212646b8848908b236c422484391ce210a043c8cf010d20a64678828904f23344134041805e010201bc8c5006d1fd601287f4911b00cc659404f805e013a024c08b0091012e045804a809300e4024404b8072012a043c8c7010d006e00d8086803300640434017802e021a011c9150045222e4888022911324a40114883924a008a440c92d004521ee490802290ab2414011484b923a008a424c9090045211648680229087246401148299202008a413c8ff004501f603e802280f701ec0114047808e008a022c045004501060208022806f00dc01147f59186008a03fc07f0045010e021802280b31fd402c400f8fea003a3b3c7f50ecd01ce42580729037212c40d478b90961e2a3b7c8810edd1d4644087508e9f22043a748239102208a40cc88110311f6e44087da8f0322443c0474d91221d323dcc8910f711e4644887908f0f22443c3476591221d92266c8a309992056451887a9003228c40a47cb91461f2a3dbc8a30f6d1e1645187848f9322843e4478d91421e323d5c8990f551ffe4548c7c8fe322a442247ed91521fb23bdc8b50ef51f4e45a884284ef1ffc13b477d8ffe1df20b1c7ff02c502be3ff80ae8f671ffc3f8479f8ffe1e7a1e4c85507911ec642a88488387220c0e146db911e1b6a3d6c88d0db51eae44486da8f53222c36d44cd904e13323c0c82909990f2640083c884ef1f4c13b41c38f62070a3bec7b303851dee3d681c282c71eac0b147738f52058a057c781015d01ce3be80728edf1dec03940598ee601623b6c76d00b11d463b78058801f1d44007474f8e9e003a3a6c74d001d21ae2e3886a817b02f460e4c5389be314a321c4df0c851d16015874494c3171c5304cdd8bb233725c9c53517252a3e04b8a8e8c2f173c30b4cb9865232e2657c329195d0b0604782c081ab00a406a41eb805607aa07ac03b01e903c601d80f081e700ec0794203807a080a204c03f08110fae01683ea945700b451543e9805a0fa2024c027009112c604884b08097009c0254cb58c3e302a659c27b196530d62998c3489eb1cf427a4b0d806a2c32207c047081d037e01880de81c700c407140e580620392164c097059106be04a81ae809f010402741b1812a06c2516c267145928860238a208213010c08440e78062039a0fcc03303f106b604a81ac8417011410543ff806a0ffa0fbc03303ed07d601981f483e700cc0f94ae3806232d23dac46d15c50e0601a83808e8b171c2e885d3001e07ac3a288a10f6933b60d58311076133ae0b9857d19d301ac1c14ce788a61572521c4530cad221e454888714853396229865099c712a424d86d0893b1b2c24e86d299c3114c25548779106)))) (q (q (ReplayFast.packedGroup 6 0xaec6778585183226ba6c1cb65106a1fa46ce4cf18a663552613c3910e4a1a4c34e8cf1135929d60ed81e317351e2e4eb80a50e910f1e0688a7516c90aee45b87f111720b34196878b133223c4491894f135e12f42c287ab0a8a150c2e2812d026204bc21a8ab5136e09dc4de8cf10cf21c5c38a865702e609f4157857704be11e40e3860484ef0f1c45b87f1117e2d1c2eb8439087a18cc3a489f116e6275c1b181e3057609da3c5c78b0b0a309c6b0c8b90fc6231a3c5c78b156a309e4d5852f1aa92c1625f84c113e11e2e5828c27117e1d7445b87f10fda22e43f182cd07160d741878ced0672307c1778337075e293c096813103b6078c15e82470fa21f343c580d5097a150c3d583c70e9a246c48f86191b05309e45f875d1172300c3f1838b06ba0c3c6cb4b05960a079c45c87e3183e0d6c2e388b910ba309c2f84d1b859a25f44b88975097a16146d5897b13c21c8c3498d1b12ee33c46b04d1b8b0a12f468d4dab92ea16141c5835d0e4e22fc3ae8ced12b636962998d449a2f0e2c4a2c6950e4923de265874c838725140e1810d1b4a23dc18b8d5b1356161468b4da98be6275c23489f29b4f19b402c887e91ef369c4d589b70b0a14ac67786fd117e1d741c5835d19da23da6d3cab50b0a26bc29586fd0716231c1ae8acb0ff233b419389629b4b251408689750b0a0e2c1ae8727117222fc55d875d19da256c2968da5167e25ea6d2cd4512b5366612387cf0f11363629586f8928b070c086894518322712633c899064e25b24a2c9bb1ab625fa473c4cf0a5a1b6e07f8520838736642bf8d8d021a070c2c288e712ea25144d889af062e1b6c4d685290d2a173c374889b1412319c30641c39b32363447d89c511f224ac4ab895912fe271c4d986db062e160c2c389c10dd222540e1889a9b4717546d0c4c90ffd070e50482cd0b9e1ffc26584c91b3e183c34c87790e9a090c0ed81c29b3f07fc0fe89d89b33363408684cf1b3227144bf8317059a1ba444a8acb07f614a428080c31b3b0d741774d9b835216f26cccd8d1b3225f468a89c29b3333bc45c88bf0fc6300c55d875d167e0d741c588f312a225ec36d830f137a365e1d78c1f041e2e926cac6030bfe0a1c0f94d9381fe0c126c8c3631b1f078c1764d8d821a35ae2958d558c3e1be236dc6790db6321438a4d1f8996132409789d88db71a3c2ec8717050a09f430286530cae0fd42518b38821b344436d85e51a3e04344cd892711ea269c4e382cd1a8f33bc698c4bb117222f44178b171a8e1eaa086c5e51a22043469889c511f224ac4bf89a91aaa2672698c10d1a2235ac688810d1a612c9659288929b17214c2dd4d31859a34c44c989af09761b9c44a88930ffe2c54533850d0c121c8a698c2cd0bca33bc26188b9117a20bc58b8abb0f56214c286850f0dce00fc3f28d31133133c62ec86790ca21c5438b8a1b1b0104366888cf11352267425d82cd0c3e360c4e085cf105a1ffc5f884011072213c415850f0b7616f427484e7095a04341ef84290a7625b26c4c7ef108e361e5a3833699e334446788991133e12f4166861f1b0629144d14cf18c3e360c6888cf1059a264c4d68d8589762912678c2cd1b0634442618a450df214ec1c5835d00a235ec6784d838bb219e438a87170bfe11e46c0c1730aed35fe3a78792948f291c3914d1f8db635e468f4d7d80a233b46bdc75d117d35e630f8a4a9aef18643004d75917222dc45f87e30fda1d746b9c2ef067233b41d88159013e05e46b8c13501aa1e1c3d24d6192f229162e786951489347e36d8d111a3e26c44e189a712fa271c26182cd062e1bac44a88930ffe299c6b04d1f859a347c4e2897f135226cc18b84c30dd6225456587ff0b8a2de40ec85cf138219e46b7c3fb0c0935b60c0854a9a3f344468f8d6b934a34544b94d698d2a268a68fcd111a3e25ec69ac9e119dd347e6888d1f19de22e455d8d351aba26ba69ac8b91576357445f875d1a6a1fb456582cd09c623c4491838b061e0d7467682ef06720cdc60f83af025a04c40db81e3057a03543c187c913e217541234d6789a60fd41ee4d61862e1c8c36a86eb11262c54304850c9a3f0b3468f897b12ea130c4ef4d1f859a34d43ff84c31a2a26ba36dcd11065a1b6c68f89bb1ac226dc67788bf0eba0e2c1ae8ced12ca14e447b86fc9acb173c4da4d638d2a26d26b0c9771a2b34546ae4d5f8dbe0c126aec3170dd1356e4638a0b167d34b61c58b111125347e6888d1f13522ad44b94d1f9a3e34b26acc0d50e9e1e226abc5391a89353609889e89a3f130c1668d4d1a3d353e3a4878f01e134fe3c3876c9a4b024404685c08db71b6c4c088d9121625bc4c38985130612f42c08d2513160c5c3758b2d112a224c1f28a6f162a13a406980cb0fe234fc2a24d259302261425e8d2514de13a40688d49961e2572692c985130616044278b0f12211b6e6928d211a921b6c6a7899f097635426a7c4bd0b0226944b988e1127e244c6a74d49934216044d546db859a1b6c4cf84bd1a911b6e16684bb0b021b6c4ba4d27928a006c00b8019108534966928d27132a26dc4748977123626846aac317059a12ec37588951126227453787ff162a351e429850d1a6334dc2dd4d279a6225c44c989911a4e2662698cd31134a25cc470893f1226267c18b81e7097a351a698c4bb1a62) (q (ReplayFast.packedGroup 6 0x1bac4db8ddf8c361b2a6eec1db06ba0e2c166853f1b660bbc0658ddb0fde0ce419b813505361e9c3e78695048d376e55d86eb1bb326946ebc4d71bab03fc6e9c5310a41374627385c507be18126e6c53f1b7233ba6e3c4890b7536e645c87e31b2236cc1668a4f117e1d7445b87ed15760e2c1ae87b9075e0ce419b8c1f05de0af40db80cb0dce04d449187a50f4e1d343e78493048d2dde166853f1266241c4bd838b06ba36e437587250e4e22542c8858f15961fb46d982ef06720cdc065877686c70d8c1878b76984f24c461a894094af295c08f4b7786c6371c1968dcd16ee15fc2c58c271b76196c6dbc2cd06ba29b2613c32d0d261c5c38a856f06fa0a0c31286ca96ef0d8c6138b77117233ba613cc2703ce0cb4677857f0b1637346dd8db69b9b016c02e875b1b8b0df438c4dbb8d0637144d084d7191615bc1974db7865a1c5c38a8c830ade0df438b82830e2a15bc3ad835b0e42162c2bf81e70d260cb46dd8acb0ff233b46db4dbb8e2e0a0c38a856f0eb60d6c0f38693059a0cb417780d11b6f36ec6db4a39826a28e41234dbb8c321b2a6dbc063134236ec4b24c27984e0e4c6db4dc58d0623aa613c53f1b8a163c6134dc79b8e37346324dcf8b92268a6e6c8b916ef1f8c5bb4dc79b8e31926e5c1fb1749371e1b18dc70b1e1644613c38b11721f8c6d981e70a7e372c45f875d06ba0ec40468c270d06246a6e5c8b90fc636cc45b87ed03c6076c166853f0e2e0d6c1778339066e032c09a87a70f9e22fc3ae88b918060ebc15e820f1b932e941234dc78e4622fc3ae8dc707261ee26e3c53f06c61c8c6e2c8b9116e1fb445f875d1b81370e29784329b831f8c6d982cd149e0e2c1ae8ab519da0ebc60f82ef06720cdc15e82bf03b6032c09a87a50f4e1f3c12384930e9a240c48d8dbf864e186437d4493897e17543d5436386c6162c4b98493061a1bf4299831112b5124e49a88d706c615fc2c5897309ae322c4fe856f0ada0b3419684930d261c841ae8dbb12b62b460688ced15a20bba6ddc4d70a66148428f80fd01f2053c2b2849f07a6116467a87db8cfe1e2e2f082530ca5124e49a88d706c615fc2c5897309ae322c4fe82650b22241c499853f07161f6c3924363920e235449982cd06c60e2c1ae8727117222dc45f8b170fda1d7419c833719da0a6c4ad8db9061a36fc37e853312e612ec3d5850d0a1e070424983c50f1536e645f875d116e1fb445c87e306ba0e2c48389330a7e307c3dc8db90fb50d8e39188b9162e22dc3f68363072636ec6dfc30d059a0d74188833912b6060437e853312e636f625d850e9b770d8c1c987231b6f22fc3ae87b986ba06941d843638e4622dc3f688d7126a0b343dc826506c627f438a8db7047a19cc4bc4db986c60b341348db787160cda3edc8b90fc636cc45f875d116e1fb4166838b06ba309c1d7833905de01c404f81350f4e1f6c1604db589761eaa3dcc7b9061a0c44580895a8f731c8c45c87e31b661ee45bb4db3859a0d9468ec0d305dd1ee645b87ed11721f8c42e890711aa24cc166853f07160d7461382ef06720cdc03880cb036e04d43d287a70f721f3c3a881eb1732091a613c8bf0eba22dc3f688b90fc60b341c5835d06720cdc17783af013e04d41478d1c8577043415d8c27191a271a6d8c01b002e01126d6c2ef02b60ce26d4c63d08c618fa646c9c312fa14fc6464d518bb219f43024c8d862e254c493838b0f661c9439384950b2235d2613c32d191a23ec4ac897f133a27142688569062e1c6438a8c8b06b60a246c189bb0cf2309c1be4c8d991a35444cc4d8d83ce171c55686a11b5135464b88317121e24ec6a885910b1e35d63748d73912a227c56587ed0eba35c6166838b06ba35d2646cd71061e35c42b487190e2a0a241ad84d10f3a0cb46b98cef0afe32345a2855d00be01e44a889c91b06140c4a486790f69360e0f38a3b183d35ce29f87b29ae325ec4f0856909a21e7449a8c8b0afe33ba15dc10d0a7e0aec4cd897d138e35c42c589a70a5636346b98619137135ce37e838b118e0d7456587f919da0c9c4b54d7192fa0c3c67787b3917e1d7445b87ed11721f8c166838b06ba35ca15dc32d0f66256415d899c8f671ecc6b889708eef0a6c3bb4d7585de0ce41d78ced0762027c0ac82bd01aa1e1c3bc4d719aa2162c60c899099171c6438a8c8b0abd3546166853f07160d741878d750e4d346e04f8d708f670cb43d982ba984f059c0b785630a06286e25087b48f6715a438c871505120cb402d837c857715a438c8715051213443ce8c8d057605bc0368a1b0ac602cc63f42bb89a215a429a84fe83871ecc45f410d859a070c08682bb11f224ac4ab897f138e26744d984bd184e271418b86eb112a29bc56587ff09ce171468d89bb1aa22de26aac4650b8535461ef81d90d06181268dc1e71a55309e4ce84bd12fe0b346d2896d062a03446c142bb859a070c0868d1b05760c5c6aa85850b22163c4c988e5122e250c4d88d5113561bac44a889314de2b2c5338c270ef236b43ff84e709d20efc065874d03762de26d7c3171b230b346c84dad9326245c47284bf09821d340ed8b789aa30c5c375889515962b1c37282cd03ce35446d5c2f11b2f1b5427285f29aab345468d42bb8576266c4d889c30b0a33bc2c284bd117220bc5b2896b0a662ad46aa89b88577) (ReplayFast.packedGroup 6 0x2f02086c1e50cd228c2003c10d000e33c44bf8e01133a39044bf8e01133a2a84457885311562aec3f188ff13761bac4e28e451aae391e5b8896c9c8b35ac6884cf1800e04346788e449a27344c4524cf1861e001c0868cf11c8b25d4721c38b1c7d33c6003810d071638fc71486e9135e33c471cc7e911622a82678ce3f1286245c31c88ff135633c44b18e331c7133c671f8aa1114a299c0288cf1133d38fe2c28e389baf117c2dd40079bae001c4bf899d1c7e390618b83151c822712052c181014a04d2720cd5712d938fe6eb8007133a13444bf82cd021a0d9c5b589c5154222ac3f182ef11fe26ec061899d0a6a38de1fd850095231f8c3f74a3b94760bba003cdd70a7e04341c5800712e238dc1868a910e4e22e455d86e712f638f629a86fc9c7700644244a91861a162c4b98e3b152225ea71dc3191c4338844ad4e379c6e38e671787269c6f18e44838933059a0d9c2c8858f154222ac45287e30fd6299c1778339066e1c9404f8776800f0c3c0034e1b813e03526d6c01911051e0670d8968800f001c31cc2cd06ce36b2003c53f059a0d9c55088ab114a1e643f187eb14ce307c6c882ef06720cdc02887250e4e076c04f829b0b2204d43d287a70f0e1e443e780d501ea091c31c87ab0f02001c719808d0116045271ac4b10b8136b666588ab114a1f8c3f58dac95d3332c5748cc69c67163c2c882cd06ce2a8445588a50fc61fac53382ef06720cdc3928e31818a1dda717ce27116d34fe69f80d49c5b1ecc3934e2b862e2daa714c8951c4f2a545504e25915e388e42985bc8153144c28680a901e138862bf858b11ce25ca70fc09d098e143a70ec6951379386e2bf858b11ce269270cc52b0a72258270bc5cf0f55000601480270002044a70ac95f1bce2642709c3fb0c0d384607f81249c1f0fec2814e0d8fce2b0c0894e0b87f613ea704cc1f1b22076c4f44e07898e02942874e0587ea13ea6d7ca3b1b5d375e0868dd712fe38061878e009c0705f42de4e01954222ac55d87e3105e0b341b386eb183e0bbc47f89c503b203444dd896d1b4a26a425d8bdd1bff1eac1ef85c51bfb187c3014dd7821a0e2c6eb4df7859a22ac45287e30f561fac19c8337038218e4123805303c604d406582f29be70b3445588a50fc61fac6fd83389baf0b341b38aa1114a1fac5338339066e1c94393829b1bae2a844528a670e4e163c2c8872506ce0b343f5833705360ce4457885311561f8c417853f0efe37e46f98933120e1dbc4eb87a7026a034c17984e9036e37b26f9c30f1be537d606982f29be720bc6fc87270b2215fc392829b00a21f8c1668c1f1b66364417781db01a237d46f38df69baf163c2c88aa111562aec6f9897b1bae1baa6f9c53f1be537ee1668db305de032c09a4df3954222ac3f1882f059a0d9c3bf8df3062e248c4a789d7156e37e409a80d305e613a40ed8dec9bf3130406584e89be72a84455882f0efe22bc42988a514ce2aec3f182cd06ce1bac60f8db31b220bbc491894f03b6032c6f94ab18b3a2ac258cc59d16322bca6fbc913127e37ca6fac92f120637ce6f48dc78b1e371a6f8c7190e2e1a3c4fe40c98eea275c6f68b5509ce0f9c1f28b7301921d226bfc1e50eea275c6bf8ded16a935fe06780c716e60f843a443638b9a172c3a442bb8b1636f2086c2cd021a0aec1b1897d138e35fc4b5831507162c3a6f7cb651bdb12fc26087489bd717643004de98eea1de43a683e116e537060e6825e9aff25f4187897d0a7e35fc4e1838b1b4a269c2c58051117222dc45f87ed0eba1ee46e04de789ae14cc36d4d7f92a6249c375889515960e2c1dfc3bf16f10d8e15d83630219100e06980cb16e61db44f8876503fa012410c436386c625fc1878402961f0d745684a5b897626a2201c97f080627141668c1913522c3c4b680d106ba296a587c97f08062c3c4e24a5b90662f42201c957125623e4166853f062e1bac44a889f14de2b2c3f6875d1b6636441ae8b7905de076c0658de308061ee409a833888070c5c375889515960b344ab892b11f20d7417780d101962de40ed8d911b66224c58a83870712296c6e689a90b1212ec287850d01e2100c6bf4de38f4a1e9c3a683e10ea1296e26b83170dd6225456582cd06ba0bbc068896d113628241c280ff0a62148c200840b16ee1b8c18585c514b52dde16c82db11010d8e1b18b771bc60c4c4bd4de593c21c9a6ebc31912b615fc2c58dd712e5378e1878b769bc3022c047821c9bbb0a5414f82169b9b1bac44a8a6f1b990efe375889314ce1c9c2c785910e4a22545658db30fda29bc0ed802b059a36ec6ee84bf09ce0efc3ff4ddd8e9e1d343d38779026a0a6c19f4dcd8eea1de45b983e11b761d32695cacb158e0b340f38dab1a5536ee26080cb16a90f8625f83e109cd2dde1b18b771b9a162c2bf82cd06ba377432d8a6d065a36ea6e2cabb0fdd36ee6dd805b00ba0d3c6e24ddd859a0e2c1ae8ad10a7e0d8c5bb8db90e4a1a4c6e6858b0afe377460f87e91596227c3fc83af05721bac4b489a50d9e135c07f84169bbb14fc1b18b771b9a16442c7858b071636e439281e30afe0cb438b87150ade317c166838b06ba2b446f087e9113e1bac6ee89689bc30b341c5835d15a214fc6d982ef019637744b4892f12061bac44a87ed06721ddc19b4ddd83ce1a4c6ee87e9113e))) (q (ReplayFast.packedGroup 6 0xbbc0658e4512ae36bc4958b7903b6378c0ec86830b7a16ec0d28215078b37445f8421596f2076c1ae8e451b5e0c5c16684bd14ea37ec2578339070e373208ac00512fe271418b89c706ba360c4dd86e9112a227444f8acb15861d741e2857f022a25b4473896d0afe0b3418b8acb065a344429b8dc8822b0d74166897f138a0c5c17780c316f2076c49588f9021606ac6768899018a0cac1c28389042a04540748d1b0a0e03d4182878f16ee0ee43a44d1b9cd234442b48e0e878b00144bf89c5062e271c37488951596138c49588f917fe25b468d8d4f13660f144d44d4f8a5a133c4bf89c5062e0d746c189bb059a0bbc0618e36878b0d7418b82cd167e130c44a889317e22b2c3f88b1516f20bbc725850d03b6387c1e28d589a370d7418b82cd12da2cfc44a8acb05de030c29b87da99e30fec574c4cf0a5213ea3edc4d10ad213fa045c53b1145001600287db01162ba44b88aa1114a299c1c58e3f0e4e01444ba857f1a9d2ba604587db071638bc3938e210f670c4431cccf11c4e1fe2045c7db06ce00141668639071638fc04587b3154222943f58a6706721c9c0288a6b0e4a06142bf8df71c2a37d23d9c08b1c7e0c3c3d9872700a215fc68d408b86ce0b3457483151c7e022c7164df7922e240c6f389129beb0b3445287eb066e0a6c19c88ab0fc63974039876f13ae1f443d38df7098237b409a81db1be92ba671c8e5281170c5404582cd15d238fc4878e329ca70c545a84e15928624bc6f3893e9a3738544c9408b9276034404546398fb60d9c16684e31ca616142c8838b1cce0c3c31c8aa1115622943f187eb05de346c19c4e679cce2a82734c4cf09a23442733c31511621d746784e5389c60e2c71f8e530e4d3996262850c9cbb00a401582f29c632a8461b85ba8fb7001400387db0e8225f26a7c97315aa379c4ad4ad586222b520e0cb17059a12ec2868e071b7a1eac1e281810382353a698c4c30ffd1f6e00280070fb61d044cd838b061e2b544b58d310b0a39744d84d31861e0e2c56a896b11ea249c1668ab50e4e26e430c8d31134e38661938b1c9ae712ec28649c98e1e15723edc2cd09c61f6c6b9892711ea26c42c2838b06ba0c3c39388b9116e22fc3f187ed0eba307c1778d91066e0ce472d83af03b604b409882bd1391368e3e9884c9ae700143a08006939303543c187c913e2368c12347db89c614fc1c587db1ca61c9c028857f134e2724473896a93931c9c2c88a6b0e4a254c493853f059a0c541ae8e5b1ae61fec3fc87e30fda0d941778e31066d1f6e1c5853f09c61f6c72987248fb7001429f84e3065a1a4c7328e5309a215a43ce872700a215fc70c855d168a13fc27d846d079a2c3c06e80d91392053c02e808300f61f6c3da4e658ad214fc2718e531ae61c9c095857f168939762bf858b1cb9398e29a8e0a9cbb379c4d34e5798ba376e5878b449b73376c2ae4005800e0014381874280e319c42ff4005800a27844bd830f00e10efe30288910cad09de0698bd080e301c4003800513c226644a7892311e2270c4bd88b70fe222e43f182cd1b6636e41df89af097a1ffc2a185450b8a10d4098812f04ee2ad44de89b70cf2195c32888911cab1adc3004db9800a01c44f0897b133214fc6dc4d9989be35c616d86e280e3001472a8e5712f626bc72e830f129e248c27188bf0eba22dc3f688b918061f8c1668d9107160d743dc8d7106720cdc1d78c1f05de01c4096813103b6083c06a8ba51b3139862008bba9cbf26f42e489b69cbb22fc3ae8e5b871639661ae8cec9caf27840024e55800a2784271853f12f6394e18787b29ca30b64727c5e10dc5393616c8a129c9704b42a24005800a33ba724c695137d376e0cb85629bb308241814b0f82ca02cc06f4005800a15fc2c28b0f138626bc2b48b4502560e2c3c08d73859a0d746768339191b1fb43fc4b0f800a2c3c2c289b109c63232587cb0f06321bac44a87ed0b0a15fc00282cd1ae625d42b48b4502560e2c5f24d73961e0c6437588950b1e16442c2800509c60e2c6ec8917128635ca6ecc7ed0afe0b342b48b4502562f926e4c4d10ad21e7427d84ff168a157406181650166053c1e6846d05de020c03a835b08b219fc38d4b0f800a162c2bf8e21161e24bc473893e961f162c2bf8b0f1206239c4894b0f862e35742c7859109c635ca3bbc2cd05de0ce419b80cb030a1dda002c00519de0efe2c28917128625d44c989af07160c5c6ae889515960efa002c005161e33ba6cec1db05e12c3e1668b0f12f625c46bac31916c2034444a8acb1b392c3e2c78591062a2c3c49d890f133235cc5b04365859a0d945bf4b0f862a0e2c56ac2cd161d022e048808d0116170c08b879910a10016002897b12e233bc48388d512660b342c8858f07161c94189835d1b761bac44a8a6f15961fb45bc8db3066e06dc134829b1bd1001667785910b1e001449d890f13320c5c6ba4005871600143e7c091011a253c2e18ad51ab900160028abb1aba25a42c5857f061e376a002c58b0afe00147228dd912d100163fd87ef0b1e164429f82cd06ba0c3c1d7833706720af415f80051246275c55b81351bf629cc6fc40058a7e36ec6ae813511361e9c50487cf0ede001401e8dc89c8b0c5c3758a0b1b6536be18b8dae9c83186c3004e0181b605d219dc33706760b5409a4cf186c2) (q (ReplayFast.packedGroup 6 0x1a0c744c7051111295e5298d311126299c44a87ed15960c3416588cd118a171c16b88db14ae0d741c58c6511be1c9c53587ff1b6612f43bb4d3194a60c3474443c794a60c3400a80130022070444186e9002a004c00883c711f61a4c4498a6718ca3a8a1e3ca53061a005400980110382220c16586ab0d521a8c04388ef0b9e1ba444a83c7002a004c00885ad0b52238c69888428bcf2a543828a6f0ffe179c2734e89802a004c00881c10dd6220a529c01500260044744888b14a63a3647d8a57802a004c0088ea3002a004c00881c111060c4c1ae838b0dd622544498a9514ce1c243938eab1111294e52983a31d3600c40088015002607044418061005e1aa4399857f0b56169c5e588e31086130c59f8bff1126295c4694a538062004400a80130382220c165802f0e6a1cdc35586a90d46021c47785cf032216b42d4819b11c6210c08f84c310aa2fc418c8a52979f0c5c0f385c9179d3a2600a801300223a347444eb183ce2f3a757c19d032e0d52744c013002200540e0888306260b2c7448a0b10a93a260098011002a06dc47d81c111060c4c0308031005e3abc75880231d66047c5e58e8903593ace28c80fd1d161cca758c015002600440e0888300c200c401786eb1126227c58a875d1d62047c0748dbd0afe0bf439b4eb183420ec41c28bcb0e6d3abe00a8013002207044418031005e04940748e1111c61bac17e88930e6e2c542bf8dbc836f0b5c46d838b002a004c00881c111060c4c16588cd118a009437588951126227c5378acb0fda299c3ae82ef05da36cc19b83390e4a1c9c53583af019606dc136829b030a37a2756c0e90342047a755c6e1006a00c400a80130022140c2b4858510853aa66de88e29d171aac3548086951b0c9c37f49258b9617344f841c18022004c00a892511121d040e08e8b15193a361ae8ea29d1700440098015124a22240e0852f0c3e18ac37e88eb1092079c7458863155a196c74687169d170c340e08e8b11be0b2c3f48ea905e1249631289249c2300c40178e10924b070400a80130022249418686ff0a663a9e1888854924b1b7c49288eb03823a2c46f852f0dfe3a9c754c0d1064e234a753c2cb002a004c00883251092079c17887e311560b5c752caa111b53a8e16b8844921324241774e8d80c6018474643c785ee1cda0c6c129024a06340d641c1878e00440098015038222243a08ea18c4a1bea74fc6730ca10f1e4718011002600540e088890dc23a643a088df09760c3416586df002a004c008832710aa2afc37b892511d60f1c1928e9d83ce212274dc3a1010d07060e086e100c20194381857d1d3314d46384cb790a62dc23cec61301da367a0e0c8e30dc2005400980110f3a237c25d81c1196e2222749c57f0e6d32de16b88db11be2a84455882f0fc62d9446983271d2623ac4638cb711ad3a5e0698e9587ce0f944f44e938dbe00d40198dfc9d1f2fc445241c191c63a3c47d858b0dc21e7446f82cb118a009416b88db06ba0e2c0288ad5117222dc3f6833703820ce2748c4a10ac53a3e03180610e761c64746c2d706f93a2e370852b18e13a260c78736979706440d6467d83d22f2a33dc67d0cf601b2743c06900ce1a42742c62508650f561ea8499081d3a0e202840713b12cae38b87150c0205cc5954e81897a2d9273fc7ab1cfb22ac3834e7b8796103a73cc4c30f5539de1a9827d06b10a5e14b81bd048939d61b7830f03ce39ce42e87e31ce317c4737c6d705d939b61cd83509cd711841f44daf9b5e17ba733c5cd1cbb0b3c3d549e783c2279a722c3750cd21c1a720c5cd059e1ffa719c03f1c6538fe54a89da9c6727cc717c4911c5b062c4eb4e2587ee2ba2710c0190036010a2ccc59915e5385618b8d829c1b00c401a85048b3b16745794dff87be13ea6fdc887150537de25e85449beb02c406f4df3818628ea6f1c269066d282e0688b6114160bba134c1b704d2091a566c4bb15991f9601480270fca293c70688d090831e7c4204de1914a1f4c2a14b258dd212ec5924dd9826204b406a4dd194f61eb25a8c31116a1372625d89709b5f280c3d44a9b8d1a2a6a6c8cde103ce251a6acc03f007614426a7c4bd110d34ae02c88249a3718243ff4c67918e26aa5cac60d0daa1432109c3b104260eca1b4c3690e112dde16c8dd894eb2c5c4178b951b791f862e981fd0c1d03e62af8b0f0a05001e002897f000e0c3c07c43c5986e16fa07cc97f01f226ec71c88fe822b0f7c52e40f99c7225fc71589c501f2267455088ab059a0d9c4bf8e5312da28dc0ec81150afe0f1441782cd1bfe139a08ac8f912fe28dc0ed8aa1115620bc6d989571b2224ac1b382cd05de032c6f188b10eba38c425781a5022a22943e988ab105e0af41d58de91be6120c25e854281f325fc71589c5146e07641b382cd05de030c07c44af9c4a2a8207cc5350c3e0fec3f08602800f001400389c70e8203e21e2c4bb097a26a46f389b2822b04544bf42158356035208ac89918ce022c4b640f9800a25fc4ab892b11f2271418b8115133a357444a80f91a5626ea07cc005138e25fc4e281151aba22545658a6f133a224c16682150afe1a0c1ae8b791ca607644b683c50d0607644ce84b9097626a472085db0bba220407c8dd2842b00144bf89c51aba227442988950fda2b2c5378893133a23e4166831706ba) (ReplayFast.packedGroup 6 0x12ec708811908022c9a08cc50711be00d4018802f085a10bc25a853d0232047c07480fb19920aec043857f11f61aac1cb8738964f0c0405688eb036e144453080e9164d3ab62ca850e866b0054009801101d203fc19a88549c7b03ec0434e1186020054009801100ca220c377889b153e22545658ac700c6237c580862911ad2c0605688eb119a231401281e7155a29741f383e5031a0b4416789f10e9a1bf417a836b06da1db237ec0ad11d60f941f381e7119a231401280d11d9e100c137821c831b02b447581e7119a231401282f11b1e03442014065831a019447d80130022005403188df060206dc08580d1035614cc18280e902221e5c5378c3711121cec37e852f122a1cda299c38507362b5446d40658026004400a806311be06dc03286fd0df614cc42a8b01060a0c1c31582b0960306ac0688301002a004c00880e902221e5458a82bb0a5e008a299c06516010636469853b00c200c4017818c80cb0054009801100ca1d0444440658026004400a806311be0c0458d88ab115e20bc58b885300ca008c2998855186f3b5c36c8b6480cb00c4017858b16ce0aec2de8ead11a5018e00a80130022018c75d8e1111c6215403288fb1c7a06ac2c58741111216f461b8b1a968303a45a04065802a0044009806300ca222439d8e3c80cb1c0c29a80649e03171c3074bfd871e27d21e3c5950e4d018e00a80110026220c1e3885500c6004c0088015036e0c141c28bfd11120dbc762cced10be1fea5fec3850602005400980111d86210c3778bfd113e16143ae88fb1cb20e6c42240638022005400983c700c63a9e01184cf0a5231c2752c73d0e6d018e07480130022005418081b700c6018428386eb02122254449819903262a5458a818f10863b0c444838306a63a920c7c4c30b02143a08cc1b700c204640d6818f06090f1e0308031005e14dc0c64301802a004c008830111160f1c1868015002600447538e1180c200c4017853903190c0676288ab162e2aec37388f31c220c04783830f1e0223ea708c0130022005475345338a663842180c30d00c200c4017830f11ae0c047824f07861a06dc18280e901fe0aec4714f0191ae18ac7804f05805e00cc313822e86030c0408f818f03593b160098011002a3b1418788489d8b0c4c479862b061a3b12780c30d0e7e1bea762c0150026004437d87411d113a2e2ae8ce3895219425adc6ad0b4e1ce20bec17d02fe1c9a477c7390d6e1cda056c035006602b447988ef0d0631a2158c2b104150cd60d5833491df338c47d80110026005444480ad11e606dc0318061006a00cc63486190706196c338860313b623bc2e288ad114a1a5443b8a6718ca18f43928b5b1089338e05688f300c61cfc30c86fb064a3c041d083a30592021c7458ce3143d2e8e159820a8c632a543fc450983f60c2a056c015002600447628849062e00d401980ad0c0a196c3418c3b111102b600a801300223b1442483170dde227c3ae88950fda2b2c54a85d911de171446688c5004a18c4471850911f62e8c1c2839b07420e8c46d808706ba2de4166833909020cdc55c83af03b61ffc0568179051e13144ec45099126299c44d8a09112a176447785c5002a004c0088ec51092233446280250d2a1c943918baf174a0e3c2848491080a367c781c2d10ffd2e8e00a801300223c0439e8ba306de2222780c1b700261cd439b8e8b0d563bfe0cd8efd84160c2a5d1c0150026004439e8709111118c644a8a95002a004c0088849062e2e8c349869511f618c439a873d1d132c6c44446318fda2a5400a801300220e141cd83a10746236c043835d059a16ac19b8a110c623a2277cc1b71df12e8e44d8a09002a004c00888490dca06dc30781fb17463be6181830b1d8f03fc1954ba3913e1d744498a67112a2b2c1c2872511f60e6c46d835d17462de2762c313002a00440098ec506de22243418ec69d8b00d40198ef90cb63b1277dc29d05220eba77cc0150026004476386830e1a222277bc5c70bdd3bd60d58bff1de7170c24384b09de312f42744d8f86d6363a777c36b05da09b613683ae815f032c0574eed86b60d4a775c36d03522ae2774c25b06b13ae62968eb89dcf12443064ee598961fe2771c25b073a0d62770c6a10e553b7e1b783ae9dbb09841ab4d1d86da347255cc6eb15720ec276dc57f0e653b663a48e2e9daf0dbc0688ed29dab0abc1ac483381a220cc5b34ed385de1f8c706c8ab163501960308035006201942808e0d09a215ea768c69b0ee92d6e11a8b5a9d9f200c3b0804901a20fa2766c09f02653b2e3758ec997ce1442763c03500663b1630e86069d8700d401885691d8313442814ebf8b0a1c9c2a2838502560d4a75ec88b1d7714ac75cc4cf18e13ade33387049d6b385c6c44eb3877a11025fccbf906a5380e2c68e029d570d6c3864aa5954a1ba2754c57f0e711ee61c487b8999303a407f8ea887270e4c6644a0b8632282a751c46517b93a6e74d83b102ba2f4274dc16117a10d161a2825e9d1b0d843834d3186ce1c3252bc1e903830dac17641b78022004c00a8ea314ae237c0e088fb06ba06da52bc1c11d19294e1c58ea2878f0c4c44142f784b6194a0e0c2f70022004c00a873d111207045b7888285ef294c1e38a5711f60bdc39a4a57802a004c00886df006a00cc6988895152a295c47586050cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x2254449889d0fe2299c42985450a861c9c6e385bb0b7a060c22f838d02b227d23e0c01100fe15c42b48457108620a464282cb0dc21b7c03d8043008e00dc41387f506b60de413e88450cae21ec3e088810b6a16141c585270046130c02888b70fda1fc46c347c1802201fc2b8856908ae1b7c4148c8504fa195c43d8379108a0d6c3708043008e231463c85270f8a220c2bf87c0918b004442182cb006e209c3fa802319ee130c2c08ea5070a3ad23b0c27b04bd121e2438e2c8dfb12f42c28a448d73162c2dd453d87ce0f944f345338ad2134438d8cbd0a0511165248405088a0f220dbc5c7060206dc2858532836f28c444781b68a67367c4eb821704de27ca285c1ff1bba183a19ac0ed0a1e05fc088430183ca06de0ee89e8815b0044022804305960b34600884480cb078416782f080670ac41824031864a189c380402f9c7228da012c73d0e6900560c981088027064c0a84011802200540098033005e0c94441832310aa00c446f80ad11d60c0410686e7112a29bc44e8ac31596034403080651a3a2bec05688eb119a00941f389f30ec6012c57c406581a202b447588cd004a1b6427583e707ca01943b08b730096069c08b406186d607a417a4035898616042864031802a004c0088ea7002200540098031108600cc017832310aa0c943aa8882806300540098011006600bc19288830dce225454a8ec31d1100be008801500260cd40db888b09a2210c01884b900c2238c01a802f0b02142c28684010a6a1894217450b802200540098335036e222c268884300c2238c2c0803300620c9c42a81ab162e21442de41b7802a0044009803300620c9c42a83350972018447180ad11d621242e3830101a206dc3cb8839109e219c0d5811111b6142c2bf858b0c1a23ec34985330e710636074830a80630cd400a80130022018447188830dce226c54f8895158e00cc01885811086134446f818d065500c619a84b9002a004c008806111c6220c3738893162a22744298033006a00c4017850d0a1e1004074853d11161ae44698537085604842568ccc8d73042c195453d802a004400988830dce224c58a806111c60cd425c850d08022274429889b153e22545638035005e138c0c688550a7a06ac667842a866b01844718015002600444248035005e235c27184bb0dfa231444186e7112a224c44e8ac7162a214c0c688550a7a06ac19a850d193a170219ac0150022004c424806111c6235c46288830dce1bf444a8ac7031a2154271853d006a00bc2bf858b0b0223ec19a8401085610bc36286b90e65236e0198035005e14342e08401095a10ac37b842c918b018447180150022004c019832710aa235c0688301035621240db8797022203ac07684bb015a23ac2e38867107229240f388cd118a00945f68b210a160f946cf861291af0054009801111163a6400880150026222c03088e310920c0405688eb119a009444186e7112a2b1c54a8acb11ae210c761888911b6042c0f38aad06de199c33482f505da332c1688d3e91b70cac01948d7802a004c00888830b0231c429b87c197fe215237ec0330602005400980110f822a7c44d86ef11e60c9c42a80d1036d063605688eb002a004c00888490b8e00cc180832711061b9c75881e7112a2974565818c8a230afc0f28216866b018447184bb015a23ac00a8013002221242e386e7113628244498b1514922254563889d0602233446280250a22298430680ed01d607fc6cf89d707ca0f2440085ef08c618bc222406180c2135c00a8013002221240198301006a00bc37e88f3064e3aec42a88df035603440db8797109e0cd4297852119a23a1237ec0ad11d6005400980111092079c2e3803306021b943738eb10656225444d8eb9158e2b2c54f88df14ba06360db846907ca1bf4032818c8a13142430741b7815a23ac0f38ac715962ab452e82f505e209d41b68ca880c3018446d835d002a004c00888491086018446d80ad11d6171c18080ad11d600540098011118e0b346c187df17e223cc25e8ebc80c3004400a8013108601841c2839b11f6004c0088015006606dc1938ebb10aa237c06888d7116e2a2a46bc4bd14de13a20dbc0130022005442480330602220c19586e7112a226c4498ac715962a7c53387270afe239c58088de80c3004403088d702a20054009884300660c040db87e7159629ec44a86ef11e60c9c75d88551d02237a0dbc015002600444248033060202b447581b703ce2f9c1938ebb10aa237c0688eed05e932a605688eb119a009423483e500ca2dca5f3c1b700263be4593cca90415235e0db80130102041c77e4377820e0c2a08cc377019a0bd2043c4c31d590196462802505a20b3c4f84063895a10b2019c08711b6004c008801506ba0b340328883015a23ac03188df060206dc08c80330dce0c1418188951596231c17788d701a2081c71e88d28067236c0098011002a0d747088065110602b44758301005e00cc1c286eb1c2a227c46b875d04660ae41d741199c220054009801100ca220c03188df060200d401784b5085a100420688e309761bac5f38b26810f384401a802f002a004c00881190046332404384b5081a10b2664c01500260044032888300c6237c18081b70dce0c1444e8ac30669021e1cc8397010d046603188df002a004c008806511060c043758893162a) (ReplayFast.packedGroup 6 0x24d4105831711fe079c2f9850b07be38b43be83e5127a140c05883068efb232c044876d11fa1df40fe874c9c5b2a54665477d91fa0224465876d16e61d343e482cf04921df2710c1050a4d380e3488b52982f252434889510b8a2534542865d17651d1e34889510e8e25642bf87030132025c373889511262a5453387230d262da461e47478e8e1a444a8865b16991d1e3488951182e1d1c31489350c3625242bf86dd1c0624f427d8537185d380e34889510afe1714044807700ea232c03c86e7112a226c449889d158e29bc5048b1510a604342dd85bd1c06349c2d1894109762f447518a491c230574695cd2b0961380e34889510dce227442985bb112a1fc454a8abb0112232c25e870515822cb42a1846913e6120c6ffc821096137c632e8b4f1259305e1ef869112a2171460b89490e8e18a449a8ddd8dce22545638d9d83ce17ca60bc5f90e8f026404b86cd0e5a1b4a348c099012601e43488747129217642ed852f0c3e103c21685fb0132025c03b80790d9a1b4c39f86b08e8f1a4429a85e50d220264049805f1bb614bc3128746957f162c4ac47478e8e0f5c21646498c92157241fc35b05e91a4636e875b1b3a24f427d8abf0132025c03b80790e7e1a444a485d90bf217ec60b469180be1b743ad8d9d127a13ec1e885e50c4a1bfc1868abf0e7e25643a0895509fe026404b807700ba01e45c98ddd107e20a42f08691182d20fe4aa805d00b602cc06c8931070606ac1b789db107e37be31883b09bbb1b7404c809700ea01e432d865d0d9a253432485e1105202cc05885630b6a14826cec0990126017c2718d9d1d0a376e1e883fe96bf1b7403b807500f2017c2bf858b1282147c290858516be0f5c69384590abe178405c882896bf1b745af4d9d8bb22afc04c8097012601dc03c873f0c321ac436685fb1d09360e0a68562988f026404b865b0cba311a699cc79128231b41e78948878f130c69983c694b30b3c6ce44f18132024c2c586e711262c542788a59127a12ec28684010c3610c2278c94909e208dc683895494b3141c30d88b289e3162c4a486e711262c5444a8a6f158e360c4988db11bb6025404984b91686143c52c80e909e21f126edc5c71bfe17cc2838d8783ce24d431488b29b0725243738893162a2254537871f0a0e01d403c85b71b62360c6c38dff02161b9c44a8ac70b8e01dc03a80790be6021c6ed8d26837301644f9882513ae05f471a40878dce224c58a8a67112a171c47e80891196130c1e3808718d61ffc28682a101da03ac0dc8e829b6324f425d850d14b20f7c2734d8789fe360e3738893162a299c47e808900ee01d446580790972135426884d31686143c4148d2701da03ac0d983c718d60a847414d078b1623f404488cb0dce2254449889d15762a54533885315821c145d3859d00a219a433386a11c0627d2680c4311cf610ca67ec3df14b133ee38488ab105e2aec3d584e905ca1baa019c033060d33de12e8656972b096c1a882b50ca51e765198b15172a1434289869f0daa1314263879c972b28cc58a8b948bd309cc175805916e61ffc43f85e9037619ac2ea89f099eb1ec445e4cd9899e14ac27d4cd788fa05cc03648f7899223da668c7f10a8637dc393848f0306027c0ad82a10ede1de44eb87a70e9a0d8c09982d30ffd333e2c286e7112a224c44e8c6b165a1fc4533885307ce37dc3938dc70b76060c1508ca4999b0de438b4cc98e321c541bd832e997b21743f18e6f0be532a63928a6b02fa0a544eb45f7805a00ac2fb4c9d89a23a445a24c8b81a6366c5818bd09033110c40c87a6990b02ec48a43d59262006400d801710a9038e21983d5085d02de05b80e298e305bc06f47558eaa349a5f3c3bb1cc92d0e03b807500f212e4268850d0b02349a008c0111c412a6e0088a9a8cf7004433d4b2b8022335a580c01116552bee0088c8a95ef00446f84a53802236c24fec0111a0127ee0088cfc93ef00444fb407d802201f2490c0111241279e0088cfa919f0044467407b802201ea021c011008501fe008807e808b004402248fb802233d2023c011008d23ce0088d0691d7004464248e380222bda46fc01119b1236e0088b42865f004419748d3802227f223dc01108f501b6008806c8cff004433f4763802227ea389c0d10356019408b8def0ec6012a0acc0110dc2011c020882902b2196c38988db1096237c471853511061b9c44a8ac711a6140c21688370d821c62471c8df0e260564370882911c61c6421288370a05238e35f815891bf00440ac8829065e00440ac86e10e2613fc023804102de1c6446f86bf0861237e360815891b71c4c37088db1cc6220a46dc01100fe056433c868d08b220a454d87130dc2010c02388db147a0fec28181650ac633da46dc0110e260564346807f0cf2116443d86e10086011c293855d0046210c26182cb0dce221c44a48d7912a2b1c77b48d387be3bda466c4fb0a06231629b80de8e2700440ac870f10521c4c5a147c58a6e048222fc46d08ad0d1613e834482b3004403d8043008e01fc0ac87150e362efc3a0835b1102220c529845f118a16dc3e28ec510a92316370855f14321f060b3814e88bf220452988430b0a37920acc01110521b8403d8043008e01fc01b88270fea32142b4826510861f045a18bc50e8222042da88830b0a149c01184c3167e)) (q (ReplayFast.packedGroup 6 0x2ecc32d86cc864307ec043893d0d222544170894911fa025c0498089119607640da822d126a0c846bf40e180f207dc170869112a2021c49e89410dce224c58a84bb00be376c04c8093085a10ac07080e90a1e0b844a4869112a21b9c44a8ac70392255411b840f0e2a196c3398bcc881f1cf455f41f787ae103a070c69112a20c4c4a080e103ee07244aa82e1046e196c38d835b12921a444a88087127a1b9c44f875d112a2b2c25d86df0b8a23f404488cb0c860cd417a83e707ca390406980cb0e9a0c2c3b683850c9309bc1d7464385c225243488951010e24f4373889514de17b45ee41f785c2252434889510dce227c3ae889514de2b1c36f85c50bde28c418582e112922a142f085df1052026c4a08385010e24f4170894911fa02244658e9b0a79038603b81d10c52082a043c69112a20b844a481c912aa08dc36f86dd0b8a026404980e107be0f4404384ff0186190c2f088290162036449883190dd222545638acb0bde17cc32d81e70e3624d41ad82ef059a24e40fb8431147a25042788959073608961858225060907de17089490dba07244aa8237010e13fc07083d10c86178441485c50d2225441ef80d912620c643748895158e17cc0f3893500ba07dc04b80930802105453081fb0459190e4a68643128219243488951010e0264049843108021bd4504889b18b51bd60e489550b8a026404b8baf0c1a2564349873d0da1192634889510c5224d43248a0311363572324c0e107be0b844a485c51b39190e04380e107be1a444a882e1129207244aa82370b8a13c44ac8bbf0cb62d8a043c2e101c20f7c3488951129217140438a85066b1b9c50685f2810f1a444a882e101c214a44a08537126210941ef89490392255411b86dd0b8a026404b807700ea01e43738895158e17bc2f9865b066a25642db858b010e349c32486cc866b072427a895481c307244aa82e1046e252436e8099012601e428184fb01c2177c19a842d0a672ba4207433580ea01dc03c85331a4e07244aa82e1046e1b74281894909f603842f085df10520364498869112a20c6406186e7112a2b2c032889d1586224c58a889b141202c404d88fd0112232c32185291282130c19a85810a1a3a0c27a8b910d422562321c53305c207244aa823700ea01e457485b08a6707244aa82e1046e1b74281894909f603842f085df10520364498869112a20c64373889f0eba225456580b30dbe158c322864f0a661c6c166835b12720d641c28cec8807026404983fb08590b860e489550bb2186c04c809700ee01e434186cd0da61cf435841c985c2072434889510dea01e402f8403129217642ed85dd1052190c49c864b9c521b9a201c69112a20b841a78d070dce256444a8a9508061c122f4c14d06ad100e170864b188d0b86348895114fe1b7417085e9127a13ec3a388ff12920f441ef84030b8a17cc2f7865d129a178441480b10a42361a47fc6dd1c1517a620180c30d2225442f48b2909d117a6201874709c61b7403b807500f212f46938ae30abd100e3488951080624c418c85e88efb19742f845e9880624c417086dd09fe24f434889510bd2250425d8be88bd31a444a88a830e8e0b8436e851f07ae1484201893109fe24f403b807500f229bc54a85e9105202e42af8e811a4d100e3a3809505c21b7427f893d0d222544049812902420c3407480f70dd6225454a84031282147c1eb88290bd317742f08b7d1291100e34889510dd6225453784bb1d9633f45ee42e18e8e1b7403b807500f2017c20185d90bb6177422c88290aba349c3be89410bd224c4170893d01b2383a170c9310986176c2ee88290bb22534348895105c223fc3758b55112a2a5444382e90e1123fe04a8093061a03dc08f42e18d2225442e280c31de22d544158cfb05c22fc22f4c69112a20c6403a807700f21b743a3805f080617642ed84590aba349c3be894109861a444a885dd10520174130894d0e061b7c02d86eb0bd2225449e888707f6140c05982cd12720e0c1ab477d80ea01dc03c86dd0e8e017c20185d90bb611642ae8d270a6224c43be85e90a5224f23bec691063225422f4c4bd0d222fa44a844038e8e1a444a8807700ea017403c8949182e17842ef88290dce026c44a8a6f152a2b2c3be830d03ee2dec701893d1d6e100c4a08531126203447788d27170224e4166836705dd100e34889510dce22545378bd101a21a444a886e7112a29bc54a8e4517a2034c25d889b153e23f404488cb0bd20f9429e88ff080624d22f4c0d3158e171447e8089119617bc2f485f29c0701e403b807500ba305c2f081f716f61a444a889490dce225454a877d061a39144498b151136282456585df1052026c3a386dd0b8a140c06180b3016201945a28d270a52250426187ff059a24e475b8a950dbe17142618e030c2614340fd859506160e6c4ac4e0391fa0224465840513e2332c5b94b918dba171447e80891196183430784010a4e25042618593080a0cd43148d9f12692dee4a4869112a21b9c44d8a09112a2b1c2e28099012e024c1ef85ef0be6109432d81e7126a2dec3664b818dba281247fc69112a21b9c44d8a090b8a026404b80931766196c314842d17221b323bec9490d222544373889b14122a7c44a8acb158e227c2ef85e11052026c31686df0dba171403b805d03ee380c33386691702) (q (ReplayFast.packedGroup 6 0x2e6404c80930c8628c42f78a8507be0f94219842b0c52100449a8613111e07741088b8d15f1190e02f864312b12e0602f895909ea34cc547c62517691b4602f895912aa2e0439f862500be25642f28099012e1b443518a8e9703022446589510dce225444e8a9510a62d343348667199627cc4108ef496f71cec1868bf29687134c1f784fb183a140a507c4cf168625020dac5cd036a17c247ec58f15e5235e3508725053a3c023d7c6e70f5e2252442c8d70dcd1da600f80de89e3310c392405f89e21da44a08c350eb6016c02f8c5d01be133c0078d7080bf1da44a084f10bca0264049805f0a5e1894742843107960ffa3b4c50709e22e4c3b489310b162fb449e476989e2141c04c809300f214ec3128e851cf610c2278c8851282162c4a886e7113a214c3b4869f0d421c7c3498695129a283c44d8a9f11262c542788b7b1702170453388fd17070e3c02848fd91fa02246524b8191fa022446581a9035606943bc87750f222dcc054860b0c5224d418e851096f71b9c44e88530b7a06ac4988537127a12ec1f38b2c910b2544373889d10a6225456385c7110a24c40d58b7b0bde35544a886e7113e1d744428931063e06ac44a8ac716f628c45c1889d15861da4350869f11fa02244658b810b221c840398775076a0ec43ee8b73058205845cb4b8192a21b9c4428931113a214c3b486a10d3e23f40448b810d0206ac71a4b8192a21b9c5bec89314ce22ca5bdc9510dce22744298885126206ac18f889f0eba224c53387690d421a7c34a86930e3e23f404c80970112196c59a86cf0e861c0c5b1866d10f222cc3ba4b6384de09d41db4b3588ce170a442c7690d2a254407f8531110a1b9c44a8acb158e171c04a80930112232c090812701860c8c030893503ce3ac452e82f508d20db41b78da691671644408c38f0e4d1da63b4838b127222cc4a886e71126299c408807700ea01e46558b6291671da41c5893905ae0e1400788b3127a1b8c5bd88b9117a2c5c4298b350b160aec0748bef06092dee16b800f0dc601dc03a8079174e2d8e4a084d716c52cd64a08c2703562cd247fc311186d22ce47f88b296c7349c5afc5850e4522ce16b800f0dc620a616b807509a213542698be110520d640e6830306160c9c08447698b8e2b844a88b5f1282162c39488b910ba20bc58b8c030c1a10044a085c70132024c3b4893d0a6a22cc215862b07be367449a47698b16138c3b48db096bf2b844a88507184e06ac39288bd117e214c3ae8b351022396c49c4b3580ee01d403c84d71a4e16142de4b2989ae2992571c8690c1d2afe45c8b171b792ac626f84dd1051283e04c80970da21b343398742940b19cc38a48ff899e20460078a64901b05345a24767803a053a3a3c727030f061c2874129812a024c02d8129024e02c407246f589762cb22f3c5e707d51a460e68358881f137437143db81da167c2874321962a299c55842e189be28120e4c38d0d421c920c4c70507be2cd20bfc0d1021f2c6c3a58ef081c3327c693408788aa1572025c5cf0c79003e34889510096003c0708531185d012e3488951010e0b84373889f0eba2274429889b141222545658a6f0096003c070805f1bb607244aa82370dbe171404c80930856100428e861303f6043c38d817f060e24c41ad86df061a06ac5c483b082ff0d6c043893d05c2252447e80950126022402d88cb024e048418680c3175a03946cd82ef01361b6429e84ea821f1714170869112a2021c373889b1412017c6ed8099012610ac20086130c1a012c070851d07ae10cc0e48955012a05fc4988121021e021c02d801d01c905fe17089490d222544043893d0dce2254563865b146206d42e285ef07ca0f9c53780e100ee01d403c817f0bc2253434a862912b224d42d181e51a4e2e34778417f85c207244aa810f8ce6178a025c04b01c21b7436d404b9262003c3488bff12a1003e17089490d222544043893d0dce226c5048895158e15fc07086dd0b8a003c02585ef07ca043c0c48a8502fe17842ef81b51052184c2008e2083131a4c170857f0392255411b8b5f141e25620bfc89b1412043c24a889f0eba15fc070850705c225240e48955046e1b742e288fd011201dc03a88cb00f214c454289310bc2177c414809b0e921d3440684090c260a7c3bc858702fe349c322855c821f15fc070850705c2252436e85c511fa232c306860f0802124420481b50a3e203454287490bc2177c04d88288097003c17089490d222544373889b141215fc07086dd0b8a012c30684010a4e147c1ed8a8480971a444a886e7113e1d7420780e0801f0b844a4869112a21b9c44f875d113628242bf80e10dba17145d9800f0c26183c20083210a3d003e17085c50d2225444a48bb30cb6021c49e833507ca0624373889f0eba2274561889b141215fc07085070dba23f404488cb081e183420084910812147c408880f0a621d9c498817f0ef208040ff800f0096031c0d5810e82ff07244aa82e1046e1c6c1ad869112a2062c0bf831f0761190e32d8bbe881f07244aa82e1046e196c1908b5f177e2562190c1c912aa0b8411b865b0e360d6c34889510a6224c45df89590e420c7c5e0418985c2252434889510dce226c504889514de15fc07086dd0b8a026404b80e9031214842938401083a183430985310d26125414f89310642) (ReplayFast.packedGroup 6 0x34aa67bc00f0cfe194a225c00f09ba01b4469844b0ab9336e007801b1c75333e2518cab89ae1594414855d18db05a45c64c5b833a336a627c5c7066930163948c051e01311e32b8651055e097a61fc00f0032005c00d8844986f194461b86549877003c35189e70caa1cd461bc5e1186b0ab412f4c2f801e1a0c1fc8b00984f003c1fd8e0b0bfe180c486847d050e01b260fc49f07a6115a60ec02108a2098260bc01f02112fce25e8cce971b064c5c64be1833a2f825f7c40d0a3d2f860ca855e8a9315242a181851d992f663548732979b0b0c3674103820601ea5e0c58b097622e445b88bd105e2c5c54a885317ba2f4428687050e121ae41f38161080e19a46954bb38ffe22dc3954baf987e2d625d6c28506a12eae2378458973f3a3c3824b97930e079c4b74b938aca15740b4814e9723019c2be4b8d8172053a510c00f0e6e28843994b8b801e005c0084b87870215942ae816908f215f25c0c1ab167a2d925bdc0d106222e7a5a9c1ad035e05ac0268124968705bc1c14af9864a0d640e6820a95b30e8456c4af18b561ab43994ad98d5e1cd2558c00f0032006c00b8888950b10bc218847307fd28860cc8a2094bf0acc03b4a53820e148251bc93112c101de0078076941f197435189a293db0114021830a93ab1b5469b4959841a001233ec6610cf915e6007816500d915d62ba80690af10c0601583008a7b00ac29e4955807e3a0a002c71f0009254601e8d9e92930c5c758494189a6343249ec30f1b6d24c61888ed691e70c3c6c74761895233e23adc5cf175d1c2e36e88f2890f024424345fd807e38ba201c5e119ed0d3e1de8e6a868b0b5c73642f38bb6359a070c2ab1b8102660e98344812f071c3b04095885e126421940158172005203cc00f15b101de00c8a5280eb266c4e382bb134d017e0f98604801f017c4a4861b001e0c4c188895105e624c202dc58b17d9003e02f894900b625540078c6d12a1003e4ea805f1292003c03a893d0806100459f889511262b2c58a8b79141e1d6a03ac34f05961bac4498a6700b625540078099012e01dc03a8079012a1b4c366873d0d262564391858b0b0a03844a0434f8e16016c4aa805f1292003c04a85ff07be1bac44a8a6f159617f45ee834e8e17017c4a4800f0e15275602f8949001e0764385c0950c0117f602f894903b217f438548cb8f3e20d202dc05b0cb6275449e800f00be252430081d913da24c417988ca93db0dbc18880d105ea29cc61b49d580be25240078ac492731bbc1ad88951596307a49ac10500651d6e53289388e172f6417646f78b0a34d2299c2dd0dc513d60d28b868467133c371412985ae0e6c18140df803a037a04ac05f1292196c341805b12a9024e00f814e80bb186c2ff405b89ea016c186805d062224c429d812880bb0c4c4a8405b80b620bc578405b95e214cc49c8c3b12a208cc27a893d001e2c5c385894116ce2f445ee893101860f7c37b86e3128224f438180950126017402d8ab1064e047c07482bb12b20e6c1c181cf06051bde4a0805f1292003c04a809300ee01d403c8d27031e03a408f812106521bdc6ca84e10dc51c2e11984f5127a003c3858c5516c91c2e2838c3b184e2542299cc3b12a208cc27a893d001e0d9c38588ab105e1f8c62a8a3703b2017c4a4800f09ce0f7c6fe423384662d4a17fc367121108ce16d8233126a0bcc49884f5127a0b2c18a8ed685e7017c4a4808b864e022a119c4f500b6039402f89490c420b2c27a893d06de276c45587e304660c341948ed7126108ce1658097012a024c119823103b20bcc068893105fe047a27ac05f12922d344f68950879f27545b0423786521bfa0eec2d715fd02261948c9480bf08dc02f89590e7e08dc04489311aae0f3c4aa823709ea0774044893102520c34194893506de276c0f38e73115513d611b808917550f3e11b805f12b231e44a084f5011224c41e78d4483bb08dc3ad865b0a6607745c54533846e017c39f8958846f017c4ac82370e7a14ca4a6c53709fd232e4a8831306de2a644a847e984ba194a11bc951046e1fa2414c4d714bd1fa64aa81dd16991b461b78e751cf908de11b89508c870814181442b958e2b2c738423780be256427a894d0b92179411b809901261b9c44a8ac70e2a196c2f785f107be2a142198629155a24d2044c0890da1077602f8c4712b102260ee805f12b20224501889b0dce2544431875d0356179411b871916f60d6c1d883850fd2017402d837d0c86079c21589348c87003c17682f505960344371893d099e20a2215cc7503bb0224501889b00be2564373873f12a102262e3805f12b210ac04481dd0e7e14ce4a886e7112a2a5462741dd92aa017c4ac8c470be1022602f8959085625540ee81ab0d460224188836f13b622bc45888530eba0ec41c28ea90b79022602f895908562554623873f12a21b9c44f875d112a2a5418f86670cd206ac04488cb03ce0dbc665853285270ec41db8293058114ce1d883b713e60a4c108c7d7058107762158955129a2a140ee865d0eb62d4a0eec42b12aa253432e81dd0b8e179404c809300f22d0c10885ee885707742f2823700be256427a8b430e7a1c5432d85c70132024c03c8a310bde2a14108c3df0a6610aa0eec5e50da208dc49e805f12b21b442e38b8112a20c7c376889d1586226c50484f5129a)))) (q (q (ReplayFast.packedGroup 6 0x17847964f2181023cac268801d1e423ac2795c61b1e553cce12b81d69e5f0e741cf80189e573cac22383811e5e06744fe4f318e360d0c2b14f2f8ac2052c4fe4f2b8c363caa796c2b5055a194a795c44700420ffc1c08f2900d200740a785611e4e158c26b85b695eb2bd44e24f29833a06542b04f2787460e8400c4f2582ca053a791c00713193c4e5338944888f3c4c26884470106007464e8f21829e059478fc42509fd2b4e1668ad282d70494093816b01c93c7656a89689e37173c3074f1989ae147a78bc9830976260278ac6e713793c4e30d8447010a020c010801d07fe0e04034814f074a3c2e2d3856095c715fc571444785ba111c2688a130c4a3c2a788cd651e1f17cc49681e712f13c2e2238c9d06861c6c1c283df07363c2c2bf84a108062b8e5718de515e93c2e2238c9d06860e6c268855d08a60f7c38d83851e132b8c57a8ecf967e224c55d8a671c1a25144df4af5937a26dc4e1894515ea24b2571c9c5138e1b9c5068c7c94d3358c39244478c4a186c2234473938a2cb44ce444780420f7c1ff838100d611cc20186291e161b74788844703f212a40428f090afe359416e83850682075c0fd8f0d14d21b9c49c89bc888f00841c08f1107be0ffc03584730c523c2c36e84031aca0e1422385611d9e0d343498ae303b23c3c39288b910ba2aec2f986e7136d2b8e6b282dd070a075c0fd8ae31e0b3c144e34f118b4e1aa47674f0b8ac615741a185a709523c2a787c9c5066a26ea786c9c512fe37744dd4f0b810a3c2638d8f07859230f2782c9c512fe26ec65989489dfb271c2c589a69df3162c4d04d658b8e359277ac9c7127226fa776c58b13493b5e2e48334888f3b442238dac9da315841a1871a9d9f157426883ff08e610542554ecd86f601b2765c0131c153b264458a0b07a93b0e23e86509d7b01b422789e69d7706640c983588433079c18782188c6f18dc780408789ba021a75cc1ff1d6b1a643074e638032398a758c4d1193a1ed42b14df39be6140a756c6a50d4e2e2a3f9cbdd09ce12f44cf43958fe60e526a6c12d1a993aa62d685ab00ed3a9e07b832a9d33065c16b835918b609f41304e9185b201ea3d0c7a102653a261ac82ab06150096355802497df14a45f74e83840e0c2a73dc3a10746006a738c207061139be19183a301f60c22736c4550ca10dde1d183769cd70a9c3674e65886a150a731c0170036220271ec4a9033a0ad400c4e3b820a136c2934e3988aa311a717c01b002e00640114e2987361ce2710c2c50d992b7656e85be84bf195432881d504bd380e34e8ed09bfb12ec76486e69b8331dc39a86a9171536de62b80509b631b1c35f828a96ab12f45aa4d239a46157a6b7c4d1168a348e2ae8145089e01b2681c327064a013a538c52b14e133561bc8cd4997f18ac29a83250dfd32b629a8a8e982707b430149398d2a304c5d24013899e0c4c49c89a700262dac4c1425984b2006249cc4cf127226840098983062612e46914939899e004c4c184d509a6008c65681ed12e60c5c0ec81ef11d612e465f89390e3532fe16681ed12e60c5c33c8dfb134532b62678013130612e465686791346173c69b4cad8dba35ba009cb3f1126299c0098cbe93fb0e5c00c475f8afe2f4a009c4cf0ebe268459f88950fe21354269802309a2267c37084b9002627f46db806d07360d441a98257025604f400c86a90e7215fc2a249fd87360d6c267875f1342004c59f889b1412225454a84d509a6134437086dd13fa0dec38489a693fb008c471806d1b6207bc13e89a303ae0d640fd8d030b9e32b43074013899e1354269802309a21b8436e806900d627f40e281c707360c2c00983589b6f019c128835106ae0e7c0a84db184ba194c20186ad08ad13be36e860507fa13bc6d6c71b1b3f0dec1bc806c9b3b1c6438a837b1535323e36e8c8e9b2b10e44fa475f8ebe2cfc4498a67197f133c4d484d1133e135426980230dc21b746888a8b0e460e1434989f71ad11d7e267875f134e2da639e8d8f11b6283e1bc88ea8ebf1d7c59f8895152a133c26a84d300461b845b486a90d56283c00c8707073e32fa5b4c6dd16b2268c5b486528ebf2cfc44a8a95099e1354269802304ba268c3af8b59134d1d7e267875f13521354269802304a223ac6c7c73d19911d7e26784d509a6008c12e89a3167e224c53386950e3e39a439146498b922e3c32e875e84e309d4324426d84e209b26c3c15100da06541bc825106a135fe1a68c349acf359c2ef85e11091359e3288657055e1a9466d4cd781b22532007c00f19ad33260078cc88023003c0084a9b801e2a6a33dc00f0cf52cae0078b2a9603003c5804afb801e2bea57bc00f15ed27f600789fc93f7003c4fd49f7801e27da4f3c00f13cd00660078018802f003c00b401b801e006a475c00f11d5238e00788e291bf003c46f4837801e20da46dc00f11b50cbe007832e91a7003c469447b801e11ea027c00f009d01b6007806c8cff003c33f4763801e1d8a6abc1e9146209d41764a01864628026aac6730ca93516007856b0ace01b269bc2cd13bd1df62e4877c9a6b0d64699c16702a134ae1918d929a1b003c00d8dac9a1703141774c21801e169c2d48c2099fb003c67e85ad0b56005a683c74913e60b3c4794cfd801e16b42d580191a16220a67dc73514be0c2a67cc5bb1b36) (q (ReplayFast.packedGroup 6 0x3da44254f758bc6075400c81d10d561cd436382b6993f079c7ad485587be1b8c42a82d905b6220c03e807b193e22227b6cf6d1e7a3d327b6c9bd19022a6279ec65d125a280c44d8f3d0dce262a7b4c1e71dad39ae735870916b232027a9c98d1cb225aa0e5c62503950a9e15682a705153b761cb82d71db93d364ca8f5313410bf612a86568397072c17e83d11e99373e255801a85fb18a417e4c478b16268a521c19d188d0d0e6e789a085fb3db41fd83430846109c7b48f6d1a8a15a427c856b084a072c1ef874305fa290a784c2dd03e9290e1c2839905ae06b45ef832b1e12095452182b1060e3dce5c58ead08a61952670c5a70d5a33827b8c6a30ca53dbe2d18f189edb0d0c30d8b0c869b0d342b24f6b83322e2a7b4c39b03953d9e5d389828e63153c39886509ecb2a844c5444789ba007c22a84469ec7105478c4f61933a2e044b64f35933612ec4d34f2b932e25144ce4f29905e2aec79a4e2b9332262c4de89a509762f742e782cd1ba1072e30d81ca950f001c4c08f17165929a64c0800513391d865438bdc8397072c1a18a690a9e3d540ce87610ad206743128629074a169c715476188f22c346ed80210ec2006a534c1cb0686108c79484f907de3cac5344f5b866a26e2521c253003217845214a698ad213443128a68989f001c4c3898b172e313a534ca691ca206640ca807b05b60302795c3430396108c23c84150d46273c1ff856919c21a8c50f86291c5539ae55089869c570e8c1d08ab1002e30fc6868e2b19b529a61d2874305fb0ad473541cb83960d0c17e8569070a0f7c795862b000e26244c3898d0cba29a2795c2fd03960d0c1ef85690c520e147954f598a4a2e342b241cb86860bf42b483df0396108c31285a70e621cbc0ce8e6b1e7f2ac46108c9f8036006400b8f3e83970bf426883430396007c1e6844683970bf42688c47068635142b484f309f215ac1ef84270742327c31281ca90ab0b6416d807e83970e140d6885517be1aa42f1873303aa072c363828b06b63d644db898b137a270c32e8f3d140624b27acc6e7112a2a543848ec512d5327e62387b5002e111e2238564988f020c0ca87b50ac921561c283a3035a1b8c5ef82d905b62154422888911060d8476242fd868611e41c08415161a376c00f84dd084a111c2b28c47033a13741d2819d010a16dc64f82fd0a453d4e37a89b69e9721845018a7b11363cd6373899917ba2692794c381161a007c22384dd0ac929a66b28a689d3b266c4d386f5138529a638288ab114a21745338c7d0bde29a2623c5a71cf5111e0b48195029d0d0e30d8f4b1e523cd462383431d3a3d3c223838507de1894440807f0afe3d6a74ec397188d0d0e7948f35188e0d0c22383df010e0b846b7807d109601fc12a8f4b1ea6194c2e286251d3a34327a9c88100fa01fc1c286930c4a2b846864f4b8736311a794cc470686111c1c283811e52360c7a58f591ebe1cc4254801b0afe18947a94f5f8ca2195436e834d0ac53d6615a89cf00f93d2e2ae85610dba0d3432b4c47988e0fec1a18c470bf23cb422383df1eb21d8430f819d002e006c2bf83851e963d4a798c4d71e613d661a18c470bf23cb422383df010e109420a861f1eba339c02185251eb1339e26f8ce7002d3d760ca807b09be157a7acc88b11063d5e37a8022988f3d5c2238343188e3cd47ac83a49eb737946864f59888e0d0c6238f351eae13444ee801b002e212c2e383df1d3a18944414e9d8036005c19a86291d393c7e268855f1e4a3c7a7abc4470686311c79a84d1010a0ad44e7807d084a105427f8f2501622d1451e83a10b6d311e1c08f291eaa2414785855d0ec212a46ed806b186d24161c089050036158c1ff86dd00d6311a7aac2b51a1e30da1a1c61b06853d4e4418de511013d461708f450ab93d3e00b84a11b053d3616b840e9b07137c6c14f4b8b46308400d80171c5e1bd44454959931627144ac897a9e93262c16683389e8700144c14001800223425f2c2cd17c93b464ce898f138226a44e282cd062635d62e789d095c7001c4c74921859a35d21a5ca5111b10d0e57184d11da2111c758814d1e8a15741a1871b06960e6c2688f430dc60f44490852b11f53d163da83cd00fd3cc62d0801b002e23ea5e7c0071312261c4c6898b12de19745e74ed195c63ac40ca8f2509a23c7a5a4c6c70c5207d41bf828a95c72d241c08ae31da21c5439784471e8a13747984f47937627042e48f0c9e8b0e042128f4509ae137c4904f458ac605347a0c8fb12412b8e2238b490c4a0e6c1c283df15c60e041ef82e10aba137444488831e7f21ec42586e7141a24b25a4c3811e52111c79f8b49074a0e047948f45120a3d042b04b4987023ca41d283811e8a0f7c4828b489e8b169c2ae8f0b89ba137c03f4b499e16158c00d8017156212e4445887b10962d2449649058036005c48283fe9e870e141ef8ae28f831f0438d4f418e5e1c5279fc4471e7d3c960598f249e7f3cec1d08081010a0e042ae85b7084a0e042b184150a4602e417e804307a21b8a79ec8ad1d193cee26e84df00f93ce629185b69e6f271c6598c7d13a63a3263ecc7d138d3cae57a8d6506263c14374889511262b1c5658a670e4a358c7888f21931a231c4be44479e42111c7958f3513f93c862238f2b1e6a3c8400c4f35833a06545a24f219e42) (ReplayFast.packedGroup 6 0x220c6ee884a99ff07742ac8301031a00440e583df19fe3da635d875e99ff15fc1ef8cff0ab60d4c16f875e99ff360c6dc86511ace220c44086931f650776180818d03ba004250cc5630692195a506c2dd1f951aee2d482df029a3b8c7a745598c5215641808011031a348c12a855f0296157422981cb07be28341a88b0b1e121aec1454a0d85c22864142875f0bc227dc67f80188ebf220c4258849167e079c5064559860200440c68d2304aa072c6148a1915fd0c063148300867b06a4149430186021d7c19e861b0e3615fc1ef835b1e8e3c144de897b0ab226da782cb3f112a2b1c6b28c231f8a17cc0f3869512f10c06314833d0c3600440c6875f1436158c0a28db90afe0c0416e8d6503960f7c7828f6906a2073c448825103aa3ccc03685a107ee3e647a68fb11f9a3dd437388ab16b226f27b4cd651e0a15fc1ef8ba986b63f147a889bd1752270a3afc33d00220c0416e818d039615743af842304be09441a88379050630f27a8cb3f112a2b1c6b28fc51e1e30467e685f2867b00440c683010c36072c6088bbf067a051416e83df1ef61aac12b835107060b0c15b81d10dc530460c681cb084d2f5e4de89c3175226da180c18d0022072c7a8857f1436360c441887b06022f5c008818d0c363d4450d8d8300fa0f7c5df8f7a971b05141c1475f8aba157c236814500d90c0602180451f5107e603683790e35063631284df09a21b8400881cb07be186c1ff84230702105403583010e2a1c6c1ad8bbf171a18a435b81f91ed206340a58359039a3e1a0c6c4d7031a3594786897b136e26f47d1855983ce0c3c34a8cbd1821063626b86e711261b8425c8faf095615641ac81cd031a1d7a7d7c6e10dba3f027b4c883109621247b4887a8603134430d83ff08ba0e0426f801107be18a47d7840306013ebe30d84d10c52135c25c83df1aca3d347cc8fcd1e2221644308bf114f63ebc1738ba89f9b079c4be4df1938626dc6f889bc965f2cbc46e475f8afe299c58a850f13461d7c4d44fcb84ba0d625ebcbd711013f2610482b697532ea44964fc7938625f434a8fb2953326f44bc831d15313f164db89771ac63eca7cccf4d1e9617ca180c8831116212403e884b006e209c444807f00f6171c3738f99112a0cd425f84c114de2a5418084ed02c21c227e1c9bd1aba25e2799cf3300313f0600c82570412075a75ec6a31d7916ce04285b29f7f134442a84fe9f7b3e540194fbb89a2215475887b51f73020c79240118c4a0042689cd1315413ede4c58fb595422c7c6324fb3862e2b227d6c895152a2c6c7914f679eee1a547b3414f8ac23eb40a74fb1912a224c5378a670e461a547d7c9a317ba265a54cca99137d3eb626f855c9f5701dc5c583089f530c341844fa7800a26227d2c0b9008511ce52d84729f473bb44e24a5b94b626727b3cc651ecd3e1e7c38fa306153a2e2298e8a9f47066c2b04ce388a6338a7d0c58b13053e7e61f8cef1cc52ace0b38ab2867b157c2b185a70f69091e19e83390532091a7cecaa113053e6e68389d69f33343400c8b2d11153e5e2fc86e28023186c0084f958162010a7c9c651055e195a7c8c6af1a1d3e3610382b69547269c4cd8aa312d53ce6357824f0ca53bfe0a4807a9d23171c4dc4c7f85b63a42213c7390aba097e25187b48023109c0088f7d171a18a412f4b8d8dba134450283811239097e2138415084a072c0088f7d177e281438d86b704be0fdc3ed8855171a05bc1be84530f1609f467b86df1f1a16dc0408efe84bf3df41ff838100d201ac2ae85631b72097c63f80b9010a3ce2008c42707be004436e84d1070218a432886a3189d3e3e1b3833c9f1b148c05888fa84b3178412c8652802318a40084b499b72113c0408f8b168a066c0608b491e0d3e2e09f8149169201b27c3c19302920c2c0e6807a9d4f0c2c1818ea70085004600883df189d28365068a5c9f0b2f3c5584f1f8a461b8c08285e1008521562ae8f890ac500462138855082a108c67081cb161a35143148010979f005c66d8c3f1a1a241642583611c290046351890511de16a42a78d0f00212e362af8f1f0af202cc5a4c78b00f521563148855120b0b6416d88891092212c42283611c2a220a42ac1cb084e23bc2d486a30e6a109431489dd0dc617845c6885507ee13fc0368f250ac6193c5a448558702241432a8563055621525c6c06907fe13fc06e80db06562f2a42acb8d0615109e42a842709a22c341ff8629179e320c38d4f7793462ddc0284bcb860a0c0c02182091715109e7c28f7d1eee109442a8629082a109c0e58f7d1f160e042b183ff00d231fc059801d032e2e342bf8ae30a4616dc042820b06120c3438d8bcb06b63e1c090898b12d233bc6bd8bc29f173ac43ed8f89832e3c927c3c57f1f05004600b801100ee0c2a7c2c8550c522f3a57acaf51f071b9c4498a671f031c9c391869516ed31f64dd89c1138e31f44e98b589eef15747bb83809eff261c4c48b970b9217ca7b6c38b130d3cee1c5898c993f372c1814af593160e2c57a4b778716262242ac1cb07be215426884d711de2c345df86291ef63cec6b28b77061a3db44dc89c3193e25f27bec56916193dee2d385a91e7d3de600b814e9eef157478f80830f693dd642e8abb125a3c5242ac1cb11de16a42d38f750c520f7c42a80251842006400b8cdb10f6))) (q (ReplayFast.packedGroup 6 0xbc2564c1e7062e1ba444a8ac70be60f944a484691136282454f850b113e1d744498a6715962b2434f8e2b071e373a715c3170eea21e433680531aae0b440db4dcf84e219b443c887d0eea1dc40be836d07612b260f383170dd2225456385f307ca226c5048a9f0a160c5c374889b14121f84306860f1126299c44a8ac90e4a12440c585fd12a237b4781483f8ad23b0438d80c3107d33fe069836d05e92bee34a8d0d0c36308c2bf8cff09a215a457d855f0d7e004427d8ec10a6e2c3a67fcb3f113628245d2889314ce251434a8c230eb62a7c44a887315962b1c1898d650a7e373c575829d0316124401e867d19fe24cc4b8877500e62e645b987bd01a601941014cff8cfa0a742488d91071625240f38cfe9b9f2cfc4498a67128a0e1444d8a090eb610045d281fb0d2a308c2bf8d651b9e3db478c82d7060614c41954ddb80b22f9c40483e89b1b1a7c6c64dcf8d2a23a44a38977132a268418b86e713a212ec564889b11260b44190859f14122e943ad840512a1343630d8d650a7e3b3c59f889511362b1c4398a0916de254c4dc89bf1e7625f47e38e49174a1d6c7e6832d071a19f44a4849119ff17f42f9865f0f9620041dd829708822872671c5291e3131f654a8b58989f04142058046863f0c7418f895a988f1a544c44c3d92aa1832608cc6513012fd643b88ba81ef03dc0214bd78a4e10742904a558fde22e419b8725046a295251aca3505dd0c5618a8112979b35145a24bad8b4e2f625c8c3530aa223ba4fec39913f92abe5338aaf128a311a5a4c2dd06b20adc0a580188bd30b7c2f44b0d96461c9257ac40b07b92b9e0a682e11cee0d4c2b28d4502e611bc2be48cd89a235144664a87802e343217bc6a705ed273e5d681f288e7114c352865087ff38ec1ff44259cee3512211c1db059e07f43bd441580d62e421ffc5270703176c2ee804285471d6c4de41cb89ba006c0a585648023189415181cb11de00420c6c37917890046008861b0702063423c83ff09ba0a8c4e7856f084610542128f5911a6376c23989ef04fa3cda239c62907be2a1c71544238022186c1c0818d08f20ffc26e82a3139e15940a588d306f2108c20a81cb0c5211cc38b4a1792f62fd44db44738d6e11cc5a449cf8022186c0c6847907fe13741518b868ebf1c2474e46f59f6e2712008c6250396004415188ee8a9b173c3094011831a13cc1518f63002111ce1268dce83bb011c021852480230fbc0c6856903ba351426882a303960f7c008862908e6359463e854d029a1d7c16e825106a20d6c5eb8f51167e3be444a8ac71e2230422a6c5651e1239dc16f8f4488e7351412a84730dbe178473b814d0ebd077626881dc88e7351432b855719c50f2e5818bdc83bb0fd40ee8010854718944e786f5039606342a882a311a62c342398cff125a0f2c2a6857f07be285c212862915ce2bd44e24ae78afe2b9c2bf8bff139625b2573c3df1e09285e1f88b0c925b0de450b44738dea063415188d31d16273c2a881cb08e51bd60c682a311a62c342d385a90e7a108c00d86ab179911ce2bf83df19c638ac373889314ce3e044d486f513390a8e0c684791d1615f40b9855103960f7c23985a3054618a45738c4e87db1a545d742a388e6108c4e785a3161a33fc0c684791d1615f40b985510afe072c30e82a307da2b8a151c5a306aa0a8c1578c3c88e7063423c8e8b0afa05cc4e78b0d0aa215fc23983df1d3a23045b78e2a88e70f7c2398e9d07e23d347a5892d1f623c5279ecbff12d53ca62a88d4519c70b5c73b49cf961a0f440c6854f07be273c6718f930d2633fc00d8e8b1e513cde48e87169e5316a42bf84730e463ca445c4e8b87de2c360c685510a9a072c1ef8011084a2c347458f7d11a615a47cb8f0905be222c44188fb1ead3a2e23c8e8b0c360ffa745c551084a15346a28f091cee0b7c1ef81dd1d153c2616e825106b13a2e03e8f7b1e812c360c681cb00220b5c2a8854d06b23e5c12a8d45161933fe2d085a5003532062e78e8e831b18940c64af59f02001c45c885d1efd07e62d3855b003506360c683cd09ba07e42ae4a99937e259c6408b7719d91f06195830483f306341e684dd003e07e454c85631b721f0254ccaf5031a0f342d183d10bf207e41ef83f107de18a47a68e9d1e7a320454c4c09858a3e3257ac18d03f20f341e885f907e215fc1ef8af51e6e263a1f6cf831316344c4e141f9831a0fb40fc4ba983ce25c24f6c7bb040507e60c683cd09ba158c0a281f9031a13741e68563028a0f442fc89ed0b4636e42d38ba900352d265a48db097530fc41e883df1aca0fbc7cc81d907da01b412682c305160d1c3714b499e120d424f6c743031a0f3426e85631b720f442fc83f1028a15fc0e583df07da18a40368f47175200840fa89ed00360934161828a93db193413c8c288c9b126c25486ce8bf313746dc8e8b1f26006a2adc73f18ed15662f18a64860324c444541dd8bf229920c6c6250c5233fc0e58011060215642ad81dd031a108c326455b8806156c506464d8c9a1b7c50c8d8313d9286636f855b181119361ef8a1908da0e046cf8f691432156c16b835904aa096c326806d02de1d7c5a48f4e99ff0c0400881cb194618a467f4ddd8dbe0c2a651c2dd194533fe0ee8559060200440e583df19fe171436f835106a6316c327814d1ace) (q (ReplayFast.packedGroup 6 0x27de73b8bcc93d7209444185df1cd90d361cc8397150e114c352834d0ca90776268852903ba16942d08a870d4e096c17b8397143219524e9c4d10afe3e8c29481dd97ae041c75681dc8ebf032430d801113a61d7a412c5e105ba27da3afc61b019226644bd89b703ce270c2e3836f061e2ad452c898b05ae1d7c26b888f16521784564882511063a9c0a68b268ebf26644e185c7129e248c47889a509761d7c2e38e0d0fc632f473387ab05ea0f9416889ea93a726644e189b70b8e25ec564858f0b22274a573c2df15cd274e0f3894f124623c41b7830f1c1a308c42e87e31b2e0bd23afc3e716ba274c3af4c2383ce171c70687e3180632f43d582f51e220f9416880d31f352f8634f84070c1920964a7892311e20e1439388b9116e22f46018a9510a63c44665805913e6209459a8481169f0e641cb8a86966b275c2588af5834a16fa564c667169e2d7252cc10d0373274c72240c98372186c52c80c90aae2b242b48b351d652bae6a28d6e9593186c0dc8977062e1ba444a8a9514ff2c6c4dc488f8bbe115457a41b994b2032426881b90ad219cc008871b09f62ba47608537161e0cac638855f193a007405885b70b662f841058308901b25244b741b98c3629640648557037220345b7897c901b171c2718007167e0c4c61188951136224c44e889f0d3e1a845638a9f1412299c429875d15d63b3c7818727070a2b2c56385c70c5a0e3c4eb87750f0a205440f880d131a3f344a48a5d1a2a0b5c23482d1041e19b41ad8053057e018444c80d4901b2b1c782810d1a1906e652c80c90372155e33a844f096e0fdc2b3847e83732964064857f037219dc6a28bcd0af229fc2e38c0d1d8106e678c89e10dce06e47d64419811a023c1da41b991362a7c30d8ecf1136282478885c71e0622545638aeb152a2aec06481b90e4218342008419021a3c1478a44198afe338c77e41b994b203242bf87250d2606e4043880d1ade1e2c7068888837315fc3a18d4504aa194c36f81b906b60a0c38486cf1dfa106467141b99a8a09542ab86548193032430d8a59037219cc0088b9515921b9c4498a67111d2cd66cf86730e35223e3938385111e3db2564cac912e21b9c44a8893113a2b1c53388531669357600b8cda966b24cc48385c70e462bcc3508b34959319cc0088ac89a2b171c4a4831d1aba22545638acb05da23cc52e836d08d2369a5fec8d309d216f42dd82651c212b265ca8ac917f9155e2ab835697fb357468a88931302299c3938385111d2b262e38d5d112a226c44e8ac71412214c5758f031a4a2b225cac673089e12dc2b6847e966b16f42dd817d0eea207c25883e708ce17ba564c5c70e0618b456449ef889e235625b847e911f0b5c0f2c20f19aa3b320dcc0c90c3607944748947123626e437388951126227455d8ac1152a299c42987050e121c8c57985bb04ea1a8423381b883cb03240f288d5120e24cc4be86e7112a226c449889d15762b0454a8f051412299c429870511ae2bcc33481b8900b207c25841e58b8e032452c8d5d112a226c449889d158e2a545048a6710a62bac7818f111a4a07944cd8e451e0a2bcc393838f13ae1dd440f8d0c83cb35742e3889b14123c0c44a8ac715d618b40f2810d1591083e1a98351028a3c220f2c89b14123c442e38f03112a2b1c575889314ce18b4579872715922a547828bfc8193296474580c90afe07942c5897309ae083c002896e841f19cc71d825506f227bc2f488490bc20b742398b9506ae052c66d41e5863a1ba40f2858b1322135c49d87030afe18b4447821d100a083a447c3850716260416b8cd51c75201602a85911276171c44d8a091e0622545638aeb1126299c6c68724881322744298895158e06ac59a85c308ca3bda107c5911136282478885c71e06163c4eb8815100a22545638aeb113e1d7433689f31dee28c40d483e9077618343098721041e0ed20f2c89d10a63d142048895158e223c2e3889b14123c0c575889f0eba2a7c53781e504e1032674580c91e332354483893312fa1b9c44a889b11262a547828a0914ce1c1446b86691e29032637380c91d1522d625885c2901f177c45a41dd89ae3c64290840d0816041412c81dc8813226c5048f110b8e3c0c44a8ac715d629bc2c5858f0b22102440787788193226c50485c71e0622545638aeb113e1d744498a67153e29bc79b89530192266a79bc89d10a63cdc7a2c091011a170a79bc895158e0434782889b14123c442e38f0315d62a5478ac58f0b22275c66589f29e2307fc3508f00843b227c3ae8895158e087274ec99b07ce3a72784c25500d93c1654a8eb69e0700fc01e86129d9f0c5c6c84e8b8afe186c52c8dcf1df2135c7458eb3800e261a745c6731c7609541bc89ef0bd2212c2f082dd194611cc17b8357032a006271dc8d31a4538ae227847e9b9f2dbc4dc480f901e07f2606c3df181a0042686c9f3096206a42df4bfd99962ff2064c31d0b22163c2c581e50e4a1a843bc880f03fa032410ec271111d079618e85910b1e1c841c687e108121de444781e504de09d43b28049843a226402444098b2203220fec00d03fa10243094b5d87ce199c2f74afb891a3aca52cc61b1aca34343818afb1296247c47689b512f225240f383170cb61ba40088895159620fc564899690fb0c5c336887910fa1dc40698a5916ba) (ReplayFast.packedGroup 6 0x74e2ef84550bf103860648b3f112a2a545658bcf01c2234c5df40e1967e225454a8acb179e083c44780c90d4603845d687330e6a16a441f8e3881c3032410780e1167e225454a8acb179e00444f7806d111e1a8c36381d31c5a20fc2d483a311dd074e26f814313ba158c2af857f0b52168c397801703a6193c6b841d3851a0adc0fd8313167e225454a8e3b165e22744298d2515962c6c49389b9131a25f474e8a610f360b3447940e1841e2cfc44a8a9515962f3c06486a303a6038438e816902e20a8c39a41d38bc2194c32881d30aa51c76064820f167e225454a8acb179e223c3518e2d01c205a40b882a316b623bc2d4854f002e247432a82ab0dbe3a9a151c88f167e225454a8e2d09be1a8c61a86530dbe03040cc83a11ee5038659f8895152a2b2c5e7820f111e03243518ebd00da1b7c2278c370caa0384753420f967e225454a8acb179e0044064820f0e7a2e54469871c841f2cfc44a8a9515962f3c06486a3041e38340a28c3101922e4476786bb0b52169c18986a305461cbc1ad8d6104b6006c66d884b118702b44614d618ca61b7c1ac4b91907e0e7c50642a381921a8c76785a70b521cbc585825b16362ac2107c0c90d4633ac61880c90d46083c034844f05463af432a86dd0dbe35845c8420f81923b3c397854f041e1b7c48e4ecf8192359e1cd88ee979f0324351878b1d9a2f3c39e8bad0e661cd42d48d670a9e2efa6b3cf550036005c61f8d67118e212a5e7c0c91d9a1a8c3c581f506fe2f3c5d687330e6a16a41538ce78036005c7164bcf81921054766837f0d461e2c0fa8db1049e339c2d385a91562006c5e74ce7810e23bc7168f5d19cd3b3606486a304aa194c32a839b1d5b28644774e8b8e6a2eb47934e6d8b461cca61dcc3b00d9203e26e880e9c773e744d34e399c5a0e8400b4e2d869a2222708c8890c962112706c0110d4601b42278e2b1ebe1b1439a4dab873e3cbc00d8d7f802e222a61dc44f187535863978d7f0ac933fe06e887c888b11144f84ca3819614f25dbcbb71289303636c8d1c966b171c518853d0bdd295618c895c929b14dc27d48cd8db213a2440c56d0e2921f6268894c8cff19fc38d480b87160d741668a54843b0bac2f941fd8bc2075a0eec95d154225aa064c6290192186c4e281dd1ac225fc2bf89bb0b8e0c743748895113a2b1c4298c0d03fa13442b484fb0a6e391a0fec0c915c6032430d89c51ac225fc18e86e9133a26ec2e38895158e30345658703125623e44ab8f0d03ce252423483e505ae07f4316880b10fa0e1410e41fd938a25fc18e81fc90172e540f2480781460352225ce2d100d0776064861b13760774225898f06b6271470a862912fd112e0ee8d610192186c2258d6103ba0dec1bc88d305c2367c34480111199112e6cf868906f60de422588d305c2220415189c506262cd20eec1dd0192202a45acb7313e61dd441081a51169202e3148ae283bb358406489c50c3607744058313166a236c35f871a966b26740fec9c513821ba444a8ac713762e6433e889d10a6226c5048a9f159629bc2e3892b11f2255c6fc81fc901703244e0861b1376171c4e2892b11f2255c2b488d3133a09943738895113622745638acb153e28244298b99062636ec0fec62912fe3d1c0f38eb907ca124467f85c716e627cc0db880b13e2208459a858d03f9124634b860d09221e6a0eec6731946234c0ee86b70e2d365e0fd86369ac303246b04ca385c2021c440825d05ba328c1ab8195028a35be46f883e9ac327145b789c68bd30b741ab41dd84aa07743c585e91101343e59388669a1b0ab41a94ce3859a2fc2611ca77155920de2b488db140a1c54197883702ce3ac47604a8383ce0c5c5938a829737237c3538d0e964f2b1c5658dab0ffd032631480c895932f8c16f86e28e3b367c38e4ab585d62cda549c35d06260eba50bc12b17c9190e16c864293d720fc47d49d3840e01da4acc1e1048d24e617584ea837306e433e48a189da139c0698b9a907f1784239883f0031223e01085df1c7120fe35382588ebf177c22a88a0869b2a8442242a3889e100a0ffc44f02e201b20eec5df08aa11cc17b81ca81930a8c0ee868b11a619cc35f80c90c3633240ff42a38192270c0ee865b12f6186c36889b683ff262c4bd89b7137a1a546b08c6483bb03241a689bd0d2a0774008897b0c3626dc0ff856915d23bb40f3830f0e462a4c41f41ff81920d344de869512f6186c3af89390e4607fc45c88bd10ba300c42982a3133226dc5cc894f124623c433e879b9b3616ec4f984850f2b208459a475f8afe186c0648999069a26f44db85c712f6253c49188f103ce0c3c7d184d717ae03a407f896901a22dec3cb879b0f2a2b1c5658a0914ce285c603806505463ae44a283e505a23b621a6c0c90c3607743af897b136e0d3455a898a869b03240ee8011172a0d3416b81e5033a0e5c54384530d4a35547af825511a50d3606481dd00222e5416b81e5069a0e5c1cc86dd08e62a1a3afc57f1f46135c008888f12b238ec1bc82550bd2220c1a68ca283bb03240ee897b0c3626dc4e189bd0cba1b420eec61b019225ec4db875f13a6004455a898b05ae07744f585b3159216dc0ce814b18b639dc6a2838302de3b02564c74308a61a9425a864d0caa09e478349eb85ae13441a68ae713d61a943538a870296)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22063468880972b28445434b598aba31b42b24b458f2e2dea597c0d319452b9e6da89a4923b25e42e78971123a25ca541c4a308b129fe142837c949306ac4b34a3987421ce24f7c3a30e7120de5bc8c3e851f0ebc1d8828f02f228e2406c6ad19c911be2538cce817302e4629856508de157a3cac0171c211c762b58d450cf6354413d86528d771cdc15a880c8c9f113c761414f80d211f40a740c98c3603222fcc44b0e6911ce39e8836883b0e7c03d818d89be2b9a086c5d908e503863558faa81930324086818d01c10a9e469868b1999038607080c9021a0a9c61085f9138626dc4de865d13b622ac73a841c8bf317e435f8c768bf3096c355839d05ee3ab432a450b85be1092153c0c91ace043607080c9021a0a9c477802518410a9e07080c9021a1cf42254213855a35542a78a04841f1cf4107410d81c2262c4e18361136e171c49188f101920a9c4cc870911562294457885d105e2c5c601885316ba043438e89a517ba12ec5e883e517e2292405082d30e9220842258212821b270c4cc85c713160d8438488ab10ba2d74457885318062c5c41788a5124623c435b810d194226945ee84bb17a20f945f88a4901420b4c3a48821042712c4477857f0b75043635b86bf138626642e3898b06c21c24455885d16ba22c43ae88af10a62aec601894f124623c41c2872f0c5225ec08683a307422a1c240850b1f863ae43be88b50352084a285c83f08a63c2c61b84150ab91246355873488970e8c1d08bad150d0a9e15380e1138626dc4c58361171e22ac3f1844a883b18a44bd42a781c203244de86a3054e083c39a80e101920e8461042a7819203844de82a7184218a435f85a9107e0044351837f03ea193c0e986ba854f032447780e1137a1afc06480110d8a1a8c1538d45088e1e2c441841d07460e8454342a783a638ac153444b8c520ade463897a854f17e45a2415d85ae0e6c6e08cfa81c3032415b871d01c23594153844b0afe1b9c44a889b112622745378acb14122c544298d250c52142c0ae8977132a268475c84bb1b7a2924286840509211ace00c801b109512464ca8d9b123623a47a68df90b7a16ec0bd84651f3505766b2857f0a161b9c44e88531a4a226c5048895158e12441898b2f0dce22744298d2511262c5444d8a09112a29bc56386b3173212ec5e88a490b7a16ec0ae84b1104219f44f946b3975216f42dd867d14ba06a42328dda89232644470891312e62e646cd8eb91a72124445a450b86261b9c44e88531a4a224c58a889b14122a7c44a8acb14de2b1c6b289b5123e23b44cb897913461acc0f38d9b09761c0c68a8a5d0a16292469482d107ca341c3ca418d9b1e234c345818c8e3b168c4f742a78192112c2d485a7056e20dc1538b6f18ee2ac2225c0c91ace0a9a212c55108490ade06482b70b4615fc39e80e11aca112c37388951136224c44e8ac714122c544298d250d661c7447a89b91336269c74e84bb0cfa292467c471d8dce225454a8b591b9d1ace62589be8897032415b85a30afe1cf40708d6509c61b9c44a8893113a2b1c54a8b1510a618a422584e314fe168c2bf8b5911ea254c4d3897d1f9a19f44a48f5b0cbe2f9c1f488091b360162225cac71aca26d44df894b11da25e44d18f0f021a1b445f3866708950ade06486b71c520a9e064871d054e038431486b30afe168c3738895159620dc6b2831315061b9c44e88531a4a224c58a889b141222545638d65130e236448589891306260478b82b712de366c5cc8a490cc23ae445a4a83859a2a0c4ca89d113412a0e1898a8297230e840124a83859a2a0c4e8890495070b344c88a8312e5241646389708d67032438e82a7142227bc07086b311a6099431488370dce359439988ef0d261aac1c2890506261b9c44f875d11262c5444d8a09112a29bc46c890b126e26244c18c3f13023c5c4b78e9b02ee292475c87e11b9927be26b8e6d17ae2eb447786ab1ed5247625d8ce2920b1acc4498bad0e6623bc35589050972338a482c56f0ada0e8c461cf7900362f22359c7330d662efa406c3a315611e6e05881088e3b032439e82a781c21b9c15388948d8f0d7418982cd1be50a9e5658a951cd626e44c688c70c5225f2070c0c901c21afc1538c770d4619cc32d86e7112a2a5439985a70b52276c55844fd873a209403e42a781c2032435186bf0ce6196c3738895152a2eb439985a90c520adc74682a6856f261c2e3880c854f2b6455842a3802e30fc4828cda81c3038415b88370546032407082b70d8e1c740e985a9107e169c00886291f0a20fc0fa837f03a6134403e82a709fa30ea153c37f0d460a9c39a471d8b5220fc35185690c52193a363c0c9056e083a2a9c3a114450ade064873d056e0dfc07080110d4618a42a985a70b5220fc0fa864f03a63e1435dc55709a201f435d806d09fb050c06d84fd02ea14dc0d746bb849e36c2327c5a90b4e35142a788cf1f22177c7c2455381c2155c15b84d1002203243518553010e157c2fccf8b1e4a3b022a9c0c911de03846a280c90e7a0adc1bf86290d461e2c0fa8db1049e2cfc44a8a950d8a111c716841d0746005a20ec4d100223384229841d0aca02cc28042b781921cf4151c62901c213440648b3f06263b3444a8d451a462b2c35d81d30b5220fc425884911120dbc46140e18c520382107c6a30e65) (ReplayFast.packedGroup 6 0x19e46f54445834a16e454644198b1a08de0d285bc8423032c25d8d291aae0784651805916e62074222417982f204d2077c64b1335008e02d8bc90422008c1078673046e236449b898b1302260c78b898f167e162c1898895112622745638a6f1596299c58a8853057614346cd8407067a03bc16782d100a20e3c4aa40ef921624dc46c862d0e0603bc4c385d90bfe0f7c5ee40ef9aea355c00480ef1b990cf61c68ee0846f016c1088023041e19cc5e4853f014a08dc31687030a7e0b341ae83130dd62254449889f15762b1c5378acb0fda299c3ae8b7914a20bbc6d981d901960cf46f5844b062636cc1ae82cd071633bc63289d114d610644898776889724ac4ab8a5b1aea26ea19ec5c51016171c30089ba846f26444ce8d2d167d02964788923133226944e28fa309760b341ae838b19de22e445b88bd162e1eac3f68853057617442e98f491b3602947038d3c8047084402d80231316260c4c48b3f1126299c5ed898f0e7a28443998ea50d56376a011c211067a112c166835d06261bac44a88931596299c5bc82ef00460e2c4a28f768047076402d86eb112a2b2c5288a6f158e0b345e48c2f127e244c4d189a90b9e1cf43ff8a110972139445089a10d0608dc30385db0bba1ccc7528acf004522866ab81e117322282617c2cd13a23b442e28d650e7a08da225c05b134a26f425d82cd0b9e1ffc45b844b1a2e2712225c05b06d31cf42258ea4867b084402d8bc91332324c59f82cd112a224c3ff8a67067a26741c58f2a867b264459f889515962de40ec84b9059a0d7418982ef121e237439e8a1106d2042c19e89950d0630bc30385db0bba1ccc752888b159f1aac5218016867b131c59f889515962de444f875d158e0d7416683131c2a355c0f08a1f0f061f5419e80d486d3257c76283851d49084602d8c81159e016c640821102160da2567c05b159e34c2086c67102192b3e3168bc9059a0d746b083130dd62dac44a88f5124e254c4d38ac714de2b2c25d8b7905de34740ec80cb1aea2b3c4dc4d759a52355c6d38b349ac30b345e489a5138612ec55088a711560f7c57385c50b8e01c44db4d3193322dbc4cd4c8193162dbc4c6436999020da2685ce8f163532061668c8106262dac4d38d75137d320616689a5138626f425d8c8115410da64cc899b11ba24ec4c8899706262cfc6988361059a22543318665152a2b2c443836905de131c69f42118422351c6b042119332266c46e893b121e26444af899719260c4c5b08d3106c23b140d582cd112a227c3318665070e2a5456587ff0eba0da468584c5076e27cc70482109a8f0b346a34d6192d2192c4b54d4792620d7450589c283870e2c63281c317c9018e2008062989f127c2184b138a5e1484627851e96030c9c589438187162eda02dc38100b62f243a08d6090cb1d0457b86830e2a234c142828318d211c621086d28703016c432873b0e6e0ad45e48c79041e2eb437d830d1a7639ec1d18f271c5e0f5400b8c3f015a222c25d80d110f60d742e782ef05f3338c3ef423791021a0c58040b997422a644c0895f132e0d841c581ab176d016e6a3823709ae016c5e4852f0a42147c206840b16b202e42ec82f90dc502e605c87b508b20e042384db59742001454c898097432e844ce4d47846e32d402d4a9997422c6c45588b1105e1d7454c86951f6a23fc4ae4ba1938e36d44c7447188e217fa50fc4c717411c061948700846f08dc4cd89a7124e23d44c6805b0bca0b3450f89c71dfa351a50fc237143e1cfc35486ba86033e4c04b8656846f0c0402d82371c2326044c1898f0b162fb4045895c846f0c0402d8bc9000e35c429d82369be722ac4528a671ece296c70b89c09ae338347088d710bb219c436a8df30bfd384658d8d71114a173c5338f77138138364c8899d12be0e2c72d8d7b00a137ce1ef88a7914e2c6a180cbc9143e2ed439f86ab0d5214ec39b83011bb70e8c61f43018e7e1cdc50f86a90d563c9c73d83a307aa005c16683009b93100425684289acf0b3451b405b80b61cfc5d68a1f0d76016c39f8737175a287c3558bc90df61a4c5558d651ace39aa6e0c3a31c5d359e1c288ab105e359c19383a311fe0f526b3c8a50fd622b443b89811ace2f946718435025612e42b24d67932a289c4cb4d41897633bc6a088b680b7016c5e48dc11ace1bfa6e0c52f00b52f066a888d9126e260c4c7898d1e2e261c2c58bc116361c8c02888ab0d420e3c4178b171cce37e4546c9550a19016e6e08d5117922a3437f8325000e2b8c02d8982951b37045e48a8c9b83354429d8dc11306016c4c74dc19aa234542e38d709b6b25b416689309ae30b346b84d679ace36d44c68b1b115620bc47f8de712b936d619280069acf260453483291acd35466a889809b6325743a5cb1b0e9623fa6b8ca371ad3269c77e8bed12d528de58d88ab0f5612ec51b4d618df630646b04d67933626744af8b1b0c62396a6b0cd3b064a001c57189831302016e02d895c9aa3266c4ce89910b16344a23ec47d08ea1b4a68ac987137626544b2838b15a9341e6e884e699f7265c15d89a2851f07841474cf983ce0c3c0174ce5931a266c670c9c712d63cec56a4cdb80f601fc03e88c28d67005c3594ccf838a0112636cdc912e5314e16587fe987735a44d44c359ac626ea5e7c9970d2a26725e4c6250191)) (q (ReplayFast.packedGroup 6 0x2aa439d862101c216cc4328b17105e254c03a8efd12d62a8c4be861901da03ac2868be707be101c4a880711de91cee070808b0dca008c0708621105e0a9c554873b0f32223c4b5855b0e7e2dec5d680e915620e6c0a58ad0911f300c41788ff17ba37e4497895b07be18642ad873f0fc201c45d6896707aa173c617817718791886070808b054e34b407086e50046219441785b30c422c5c41780751dfa2a8c07483df00e2223c0fd8ef48b6723fc2d9896c93ab16a4440c39f0e6d0a9e07086e5054e008a39dc73b15ee22046cf42a7854e27543498bcf0bb219c408682f70ca2194c17c81898312137c53249d5854e267443285b313350a9e2ad873f175a0a9c17c85a90e6d21065bd88411b79223e16b8b7491072f8c6cc45b396362c7c5d344fd89fa0b7c0a68ee2811314ec04441cb88aa072a27ec6af04b613f42ef844588aa1962153c39d1b550386372802301c209663a082a71991038607089d504b22aac4c8425981c2220c2d982590976111477c8b1b17da22ac4b2882f162e2f7428683df0c4a12d429d84010851096607088830b661b94011899504b2114c35282d71452103c03f8d83029a33ac58d8353114a0e1458845b381c21b94011888f0b6e16cc0cb819b033a2b4616b830515f20c2a447c0e1111e27564cd85d31ad1223e44789d515572c6c455882f11fe174c4b049d5911e038444184bb088a3be45c08b1b12ca22ac457882f162e214c5ee850d0b760f7c312853b1b9124c63938723070a1a4c41244458b1612ec58d88ab114a22bc4178b171cce299c429877f1bf20cf42dd84450b79223e07088830dca008c4c8899504b20b5c207888f114f312c45b488f80a22e9c1c28693031a2094445440f8bbe103a441c99d163622ac41788ff12da174e19381f98a7630ca070c6e50046156c39f8bad01c216a40fc801705f200640568c6d1261038639f855b0e6e0e7c0708ab084b32f3c4cb836f174e084e58f8b8e8313115412e807a81c31cfc2ad873715563cbc1cf8d65002e0be400d8e2f015a212c43d84bb0cba2e7a052ca6f152a06245ee40718bb201c204ec5d30ba2171c36a83610e1222ac457882f162e214c5ee8aa917a235646de85bb013a3a8c6a9402381c2084c2e789bd0b8e26dc2e2898b13322694011857f0a7e02942d385a918421abc447867904b2220a447c98b114e270a441cd991e72223c44145f9864639c2109c0e1133226944c580230a7e029425d864b13863084355873d0bf1009610980248e03189c380491d96a225b2398cb5112c9038601180e10e62171c48e8e11130d247639885c7123a21943a08c751d65247648e80070c4e2b444ea4bfd954226fa4eacd151ae2338248ec981000e2b4470648a78daa2c6c4538e31115600b44178b1713aa1432398c91d0b52169c39885c70dae2ff4248873f002e006c00c8dbf10951cc639f85c510ca35943518a050ce61cc439a4bfd926212461d0849092630f544988ab0923b16a42d385c70b8a324c4ca82f9123a12425b3cb6712d90be600b801b05f1124639f849097832e044ae4ad18a7601343158d090b6e066c0c88cae85f3006444540e1804603842bf82f9131a1d046a4898117da260a48ec6711e590be60118bc101c215fc17c80070c4e247456887411a752b464d38d41138d247665c8ce08fcb1d0463a42f980462f0407085a70b521cfc17c861910ca1bec1938c2485f3008c0708bc118da1cfc2d485a70afe3094166835d05f238bc4b08025070a2b4217cc2cd0e7e189437d830d0fca0d7425d8d2d123a25dc4b282f91ca5247625d8d3d0fbe1f9c58a8a7b10a614346928407123a34a45fe491d8e2a281432d893d123934f61ae82cd16a2231c4ad4d2d8e7e31d2612c2cd12d62ac41ae8ad10d5630925e0c0e113362f0465c48658e82186443286f899731d0463a800697832f0430c886517692f062bf8995178231b6312853b17692f063a0895f035631d44b888c71c461f9a51bcdf91669038638180e1146e38445e04a378b4e16a439f8c73187d03862bf80e1146e34f468989a8946f15fc689899c81c303842d385a9146e1cfc6b38dbf1ace192c25d8f9d134222ac3f188c7197231b251bc73f0d461cd43518ad91d1639ec6bf40e1859a1c0c0708df31c7634f43818d5081c315fc2d385a90e7e038430c82cd1a5a34ec51b4d3d8976192a696c6191a76257c68bc1ab095d33fe26284051059038639f82cd1cd622ac45288b10fc61eac3ae80e10976268451b88c719722472070c73f06c22654463891d19721cfc4af832519da0e14070873487130e245f24cd781a613a2654c4bd1951054e00e8152926b007449a4cd18b4a3cc2655c19d195502be16880ae8e270c443894ca9805233423bbc4950eed11160468444811f023c6544ad186222b424eac03f13a9054e6c381529633101c58c493585b624d2655c0811d311c762ec871c994713e47dd4c85833a3d72640c2dd1e6530be2e78eb8983b168c65542ff859a0bfa5cdc3131dd502be26080ae95f715ac67f4acf80ce2e6a27ec6af09f9108e2e9842287ff1b741ff4ab9859a3e3a223c447010d2ace26a8cd6951b133c5f749fb8bc227ea528c46115f522860428c1c868f0d1c559480b8a36321222fc3cd08bd003e144800e8c970b347478aa08b730e240d28ab889cb023404783b68897) (q (ReplayFast.packedGroup 6 0x189e026824a87a70f4c2b2460386de306c4b4450b83e63004131441b84c20d121d2c1f304ff1aac51c424b971a092a131c1f301f1092e5ba826283e7092c0f983fb1105098e4c589b7127a25ea0f9ccad049609fc30d85a70b52005c355801f003a15fc23981f30ad6351428588e305861b34256841b074a2cfa0f9c61b0d56007c00e84d104c63b0406d885511c61164303806b096e38840f9441b931638c44e143cf87421f0213fc8830495098e00f8473029a360c16f839d06a623a422c424b8b52169c2398cad04c60f7c1fd8f3f04c60fbc355807d04fe3514161824b07423f2213fc26307de01f42d1827f122a08261d0820905b20c2a13fc26307de01f450d85371f7e1aac2d38473073a095c104862684c716a42d3857f08e632b41318c21163e2ac400c887b008e2aac13f86b30c3610bc2168537095a0f545b083a59b16227213fc0191556011c2e4865d12922124314842f0a6e0f3c1ea42638b4e134413f861b074a309c3018189039614dc6a28ec1161e31c42b18459004207cc2d38d4509a23b04587856308b2008420d82630d560e84604441b961e230213fc4d1118a153c65680c90b463514239857f19a209fc4c589b713862dd449e897b0172345c4b4427f85861aac5c683a10172081c6048915111a092c13f894d045a01f436686df08360f7205cc323009a02e2668ccd111891f064a687c0991b364449948c58b4e11cc65684d109f623146468ec10a6e019c0618c7102ca158c22c80211182098c67f898b13862dd44b4831105fd33fe35583a118122e3659f8b8d112933a60268d00919f16a42d385e100321abc4674ce59ca201f2670cae513710a9e29b82a69727020c2298b929827188c609494d87423a0a1e9c49f07a62a1207cc4d1129a03e2668c39b1e5132e6439804a954717245518ce2995f11942dd4c9999c6263264ac9bf0b9226e2646c06907ee231626884fb118a3b0263ac0870aba157c227813f11be3e2a07cc4d101f1310e2e88cfe987b13f417b4c258caa09e436646c78d8e30fa60dcf49191a33b2600cd4517c70e6c5f14bf599421ad439b4be385ae38a473b86ab0d52052c17b4b87970e371459f41ef8bba07bc30045f9874217e25d6c895113e2a543ae81dd16362eae72c898c974f26e44a4897c974305245424b8d95962a547358f2113712e1e5f2898c8a170e74285807c95932b045644b75937a26dc32e89c296cf06a41d84b3b802a0c2a594c30f12b52c7e2d385a900352b2650f8b729557005c00d80409547078450f4a998bb2309a05ec565017a2e4a153c0d90a0105c60a5839f0b52020404182a709ba157c1ec841502e129a6040807b05be27aa510cc430e4527ae551835893a726745b389a8928f095433b865287b333ac1ec88e980d233a2447c25106ad219631d8bf50e491c2e00d8019051d189e16e8b4906a20d641418b8c8a672aac1a843a58bb6177403e428782fa0ec20e5c603050e17fa0c6c0e102960634506807a81c3020404181ca80b7038426b805b0b4614bc7b785210e7e2882194c8ed123e252c4fa42ad91d2246c4a389f4851f011c021852684b32f94147833682d70e947d540b9858a081c118405b84b2016c2bf80e106520ab438580b91e4639ac0b58533174102e631380b88e17306c07042ad81c2096402d85a50b421c2c1568f2302d629a40038db0855b16942d08627064a0ab437f470b8e8219cc502871711a6153c13e8acf0cae0e9403b8b8b1bb90ca6070825900b6169430c88650e1602e4791808b1b6902e61948ce5153202e4188895e8e17135c2ec86210ce2366429783f113d514ce45588a5105e299c5e9899711fe259a28cc5dd0a650f46686835684b3038429786250dfe096428c84d705ae2ca468189d3111e0f44564840d0816011c4fe81d506a21c2c675851d0aba2e1c22c846b1b85223e16b852f09ae176c2ee88fb111e2c4a4e9c2d701c214bc26b841f081e2c4c7a0888f911e2b6a49ac6d30d920aa4164441f85ba393a194c32916390e060d5835d070105ae29784d701fe0c9c58e816b083e148a0b5c0ff064e24d40b5451981c211162978af8855b14644e9830706121b7c16c82db074a0ab415a844500f905c6130835481cf05c40734b11864a3262542c5651756157a385c70b03a20c2a1e8c42f07a22a1257cc32519292b6e2d085a50032334223fc71b08fe367a55fc5c115b62f4a447c14d09ae223c082839701820d4c0b780e68f471e8c5bd4aab85120e0a4ffc0ff1675223e16b8de701fe0c9c6c985a113fa00ca022c043008a0c1a39dc3f30bfd1a166e88b648c9f2afc5e945b3869e17d220ec4bb13fd0fe6327806c854f16a420e41898d0a0fe2070c18901c2223c4d38991163622ac41788ff011625820c4c6e5004603842d98693054e0624714857f17da022c39d42f780ee2e2c16b8c0083130a9c07085b310ca0624555869f0d42162c25d8b1b17da22ac457882f162e214c6fc8d5905761064692885a83131b9401180e10b66219434989c71c921764338810d05ee1944329818915612aae555882f11fe2bde045896c955722ac5144aa39cee09822d9c5b30dca008c1cd873f175a1cdc2d4815c8b6716cc44788b911562e9c514cb1b138d223e43280e08e77156c39f8bad13aa0f522d9c0e1011616ca310c61900e116ce15384bb105e) (ReplayFast.packedGroup 6 0x79401181e501de18b401780250a7e083c1278b5b021a098c36e880d0cb60c4c3758895152a38ec5a6899b12a623d4493898d039626e2131c4530d5a00bc5c989dd0aca10540a188df186d072e3738893162a226c5048895159629bc56381cb1139093e01281dd01de083c0f28a23088e3c9c1d1879483970d742e38313059a09dc0e58b78841f03bc012820e83cb03bc0ee802503ca08461cd8b5b031a0bda0f2c0ef03ba00941cd82d716b633540f282f711a6113c0a5856083eb095432a40ef849e0774012802f01de008c71482d70d52098c54340ef849e09fc0fa86e701de12ec13f824f042103be127827f005e03ba13fc02f049e07740128e2905ae1aa417b826382960f640a5839f06a5093e127802506d1093e0ee802504c6093c7528a111b81098e7528a1107463c9c73d801710f5093e0128a110b9e00bc01281dd049e12ec1318ea5074634dc61f426387363a92127cea514220e8c17c424b84f60982116c9d5172907ce20385891ae50776012827e83b711ec0f8806c804b00bc02d80250b4e16a46108019163e005c41387f5006e168c717802f05f215fc17b8c3f059a322c59f831306ba2254449889d113e16e45058a6f15962c54429875d05de36f46b980cb080e216c07883870f1e3bbc0ee4025805e016c01240b18076216a012c02f0b46009405884fd004607d401785a3016213f401186e7005e15fc2d1828d016213f401180250496076c449889d113e07cc58a88530eba00fc20084071b7a03a41048d25045a0a341898d470f72216a0edc6e717fe24dc4858895112622740f98a6f162a214c2038bd11b7a10640ed424b805e168c05884fd004600bc05884fd01df03bc4c04025804a02c2116c4bb0dce224c58a809b1c3e01f459b83df101d076e70f885a804b1abc39e8024816300bc02d85a30afe00bc06480b10046076c5c88e3b17fe22ac4b08abb0dd60c7405c897283b700bc5c885a30162008c2bf81db09762cfc108c89511262a541088bfd131108462e78b1b193102c62d1802f051a15fc058822d137a26644e185cf134a253c4788b1b115622bc58b8ae710a608446b9422d8162168c1168b6f134d08b659f802f0afe02c40ed84bb051a2254449889d14de2c544298d731b7a35646928bdd0b7616f46578485096205ec340421185a20b3c20c895483b7237449d890f132e324c4cd836f06262cfc38688951126227c55d86650cc62b2c58a875d15821d443b88b730f121f740ed8bf10a1a0b44167840513e1076e36c84c7143e0bb417781db01aa06ac14941f5969638ea058c39d0162363a0f9c89511262a5458a8d731c7507764f98ea30b75072e1088a3a8163234c2a8892c805f00bc35180b113de00bc65680c90162072c0f981dd08e61a8c6a2856b11be08b43c581f5150d08b625a8453184907d65a58ce683e7134401789dd039602c43518c7508e62ac46568a870abe04ac59f88950fda07cc61f876b15a507ce01780b103bb2f8c57541cb8162154c01740b1805e072c05881d39a8a153c56741cb83a60fbc1fd83df195a11cc2d485a70b4615fc61080171562006471786b3015a1fd401b8827167e171c4428335112a2aec333866903c22b243ff40b1805e2b642d4802f03a60fbc0fa81af08e6072c1bf81dd09a202c40f98ce4816332b401785a903a60fbc0fa85570d46134446f806d107e341479c807d09fe1b7c05883ce83eb2acc57d8d6f00f907762ab86c3058620fc036807d15f606bc0f941d38b52169c65680c9005e1a8c23981cb03a615ac6a288cf0e3a153c46f875f159e1954610807715622aac04b8279045a0a8a0e9c1cb195a16a42d384d103ba074c56c802e83a7072c65685a90b4e13440e981dd8d8e30820e9c72f08e6072c1bf85a9005e155c35181d303ba237c036883f049e3ce414585d9181207d20f9c1431c01077601781cb09a2140c42a80db08aa33920e9c4d10d860b0c41f81d300da01f406d8502839716a42d38c3d005f00bc1fb83ef07f607cc2398cad09a2072c0ee825f0d561aa42ae856516b215ac7bc824b054e290c66d8c7f040a0c2a0f7c04d0f8907760e5802f07ee0fec656847303e613440f7856b1a8a09941318a390e720e14521863111862fbc0ee4263805e07bc279856b0396328c1fd81f3195a11cc2688739148606b43138bde83df00bc0e5847307f632b40f984d10abe04ac0f78427070a098c30183658d7a1b9a131cb87138507be01781cb194621f20e5c02f03e613440e5825f180215720e5c1f31c5100be28583a503e632b406484d104c615ac6a28567005e238c0f781cb0c0e176c1408cdb054e1aa425a86cc854f2e84461402f854e098c6a282650ace15ac28583a503e611cc65684d10f821ce435488c3005e14a4529402f849608340ee88f1124626f44c589b7138626941b789691eca31f418881ab114a1fe4017829315461f520eec6e7112a227435e8a951596214c0ee8e6b11ea254c49389b9131a269c5ff8319070e10242c4836511691f0628582a7195a11cc1c286bd0dce18c64c589c312d23d943188e588d7b225444f8a950eba07747358baa854f098c2b38d450ad6142c0f98cad0192134435e88e303de072c15385db19b51af629b82630ace15ac28583a503e632b4064847309a2239c3e088c307461ce439b86bd19d2092a3e0c4b50866)))) (q (q (ReplayFast.packedGroup 6 0x1ea043c08705c201ea26ec4dd151113ce12e85e887231a841c8872489bf3784382449f8ba2368223dc4d509a601ec36e83fb182510a61f78428888f1bd44e143bf937616144d5407f89be137403d407d833a2ec203dc07b00fe01f400b434d827e158a17bc4bd173d0a3e0f0800900ca0bb40b08d3e835f1d246f683bb09d505d63e988a482d7013436d80ff140206445a941598c66150a0aac3a3002d01de1b28bf10fbe00961ae82ed004a34f45d4403798ce25d2012c7311329006e0aa81af02e9006653387d31d7d005e00d8017003201dc01b838517160094731838b142a2112056ccaf09cd00de0228a87006e357418e80251cc61bbc4498a67088d011e36b82cf05a21d344a887790d42183a012cb8b0046349c0228a870036006400b849f0dda225401284c31c5e12f444580471479009600d8019002e009442585c702d5009617b8024808319e42ec83be804b011454380190036005c020888b0046349c25e8b2d07be006400d80170082222c0228a870dce22540ac88890046349c56584bd106e02b40ec87ff0b8a173c3028679004901060208ab102b30bdc0228a870dce225454a801b0032005c1a640418036006400b8040806f056424f828f1cc6006c00c8017015a011454386eb113e1d7444a8acb1dde1fb40118d27041a00dc23d84c305ee211441b835d17ca1ffc177809f0e8911ee00c801b002e11ec4458047171628f4717449f808a0c4c543447b851e398c0118d27097a01145438159041a006c00c8017006e0bdc4228313015a0d743758895113e2b2c3ff875d106e0bbc77780cb0e8905661478e63008a2a1c00d8019002e056455886e7112a2a5417b834c82b30a3c73182f7008a0e141478e63150e2e2c00d801900ee005c422830906160c8c056835d02b23b22147c045150e1b9c147889314ce11ec390844688f7224c533871f171601dc7cf872705ae2e22147c28f08f61c8a147c01b0032005c2bf858b0b0a0a3a23dc04513c22a1a1eac7251af63b7a0b5c0ad0ffd011624f8cad02d60f540d580170032006c24f847b1c5e2e2c03b83111cc60114192858b09e622240ac830b070a36da23dc52b08f513ce002884505ae0c2c1c280511af62bf224fc16b07aa006c00c80171116127c3a0874b1561127e24f8c191c5d127e00c801b002e222c24f816b07aa398c00c801b002e222c02d8d270b2a2fb224fc16b07aa0c4400d8019002e1cfc0ae80ad108a0d7463c88331c5d05ae1938c6d008b006c00c8017008a0b5c0b5447b899e23ea239c683177d01061fd804700f601fc03e80410c360a8c341842f0dba14d42948537150e38bc1ea847b08e6140a23dc5690ea911ce638871a88e3019c12a8cf688df13142ea87fe888f006c00c80170e4e0144545857f051f38bc42184d7051d109e654872287b3004c27f420f887a1a5c31d41dd9286008c4ab400b952a29bc25e87090e0a139c13a816108d22dcc02c880910fe002c17481dd041e1ffa005c00b0142179a0eeca6f09ce11a46fc81dd13e10f3e7398e7c874b271c2c289b086cb296c011817186ca05c44c843779966271a1b4c9ab136219744d6436582e2324217fcb7112c1045e465811685f339dc5a183528553290453842a785ba223a151c68318dd09fe28084cf01c509de0ec82f484c720bc4ce805b1d0226ca127c9ab045b12f45c0421195961ffc72082f505a227c41b68b72841f24942ea866a83bb3904167866b0bae1ffa0e5c19b032b16c401185b682e312f425d899e80c7160444a8893113a29bc58a885317ba00d42dd83df00c5053e0a485ff05521084364414988e217fa07ec4e300b503be0118984817b0bfc4c5402f8ad216144c240258036005c00c887a804700bc02d8023004a065407e80ef017a135c017808316b61ab42298a9d13ba2e4c0a184150afa053c61b40bd81fa02f40ee802503962a1a07ec0bd032a03bc011802501fa11bc6508385029220a407f86308293008c20680fd817a26f401184d703ba0094543817119421a4c08388290a422f245fa80fd136e102c2098a8518fe181c0a48ccf06ed03f60178195017a270c077898b154222bc42988ad10ee0d840bb894f1246008c26b80250c92289c120843501fa15742b28969082a04fc0d5806d0b8611742418ca4832b03bc0118211032a114c1074195842203bc05e802309ae07740128a87020e0e8c41485211792328439b8195045a176420985fe845b0e8c6508693020e20a4200898b005e266426b89b70b8e03f4205896918fe0ddc18281fb061a0d7406882cd146a1842108c0bd01de262c017899900460094108846f19420e14206882901fe3c72108c0bd004607740128a8702e23a92077c0251c521aa401281dd017a08b410880bd0046135c0ee8025005e03bc543422d8e7a08b2086c14b150902f601184d7004a0434127846f194202f4206882907fe30520f2c6870d9902f61278025004604342378ca103ca135c1318385017a20a407f8364817b11bc65084d704c6020c24f80bc849f043401286a91c51083e2068c1c83cb04340128a1083970e8c511410d804a008c26b81dd021a0e8c0118ca10d2600940ee84d7021a041c41484010dce226c504840b18fe2c2418540fd81fa374a0cac641139105c626b8199032a0f4c414410d802e1c2a077c14b02e200845424023805e) (q (ReplayFast.packedGroup 6 0x155e57c896e858726344c78585130e2964154c20d131a261c49b890b172e0dbc58d86d1061e1cc445588a50cce1b6416882cf0fc632f43e984db05e9074e241852b15f2120c4c38001131a263c0e98989188e19742e38705175e22ac2bf8c030551074e241852b03a6177c22a8fbf05c235144f38acf0bae2b6c0838a2e83a7120c2678e51130e25bc2958001131a0e8c0828a2f0b4a2b6c2eb86d10aae196c0e9862519b2317420880db0d9a0b0c03644838002261c4c6805b130a120c58d45398a721bfa2bac1e10aea3902077c58f0b0603bc4c74495892a0a543ba43eb87d632ec2584483930212f445588a5115e20bc3e988531de2139c1f385f10a8a150c04f815b046e16ec09984830962208c3d345f18b0a16044c78c791305002e537800b1de116c6191853102d515d636a86d9164d0d8e1b185f10bde07841f145258a52309a021c0430276030228bc1230dc5045e08b84e889b700a438c44d59b661dda210c1091d4d0e8e0848f1e841f173c107437f85b227fa16dc14714d106b62db8b1282a30b5c2d8414189a63812091c4d30245042616c810880f7050403d413b827601ea0a3c14700f50416082807a81af035c03d40d981b201ea0a6c14d00f502d605a807a817f02fc03d412389aa01ea059c0b300f5042616d807a817702ec03d409b813601ea00fc01f02a1007600e815081cb007408440b7881a14c4292401b8b6e1b8428b8307039a0c14793801b016e0e8c26d839b070a081426784b9196a03940d6837f0a62048a1bfc02306fe10844d78999131625a41ae82cd0d15108635780230dd6173c44a889314de338c210437f932e259c56a8988816f19ec2e8401b8dc2145c18283a309b6008c1cd83070b6e08247548f27099e0dfc20685250a6202dc00d8a110ae90dfe3708517060e16dc1048ea9060a3c9c1cd8a1106fd145e2db84db0dc2008c0838517073604a40e68d35039d145e28b84cf01fe12e43568a5512ba2fa44c046ad820e136c07f880b0b6e133c26c86e109721acc39c864317961ab43b18319059a37ec5ab89968ec7256c4b382cd062e37ea359c5b7099e0e1479386b306262dac508896a8d6724841898a110ec5145e28b84cf01fe228c08384d909b61b844b489990d661f044c546b380460e6c48086b28f830c440688023135e0d7416682ef0fce29ec74047958f162ffa2a9c085010206542a9478f809a27323c5c9b10b02269a3b5c1ab12d51d8e4cd89810c72257a0a1c14300f51d5657f82df85ba0b7a13bc71b0c0e0d6c13b47458dbe0c1c0e880328e833a5c17a47198a8a150c0ad83bd13d11c5638c83790ec623ac38a47198e3215cc595473195de0bb2397c4d11a8a13ec27f8eb107ee15e238ec535186518ae315871c8e172f4c385875a8e3b0c9402d85350dfd1c2e2bf840114e11bd60b78a7e8d8f176c53246c3873e005a347cd9d11d61a3c66646bd8c322ed2359c3591a660d42357c31116511a2e7408a7316a119ae2d58bd88b4f25ac5b2899a88eb265c4b38e81135910864c289811d022572127c43d1b2906be16687ac830316144c940018c4a00020a7c9a11306350c4b940eb932a26046a1897080ef3a044b04001829e1d0421086730002332438c835b0fca1bec37c830d08ea14bc29d80770e3e3acc2d38f430e3e001c78b8981172e24dc48588d912ba162c42080d101d603b417a87df0fce299c58a8bf1064229ec19e8d73059e06bc4eb40778fca1d0400086fb08421be429d852f08ea0c3466486730cb6053c03b80231aca093c6b2818080ef26ec4e0898f0b9201da2d3c5c91f4d11d63a08a4a877f0e2c4c240c1818201ea000c7410df60c9400042ff8e6a067439940018e821bec0a78421000231e4636868b11d61c7c3398d65061a0cbc0b488d3001e196c460824f030301dc0c08980849f01dc4c3418180ee25bc4c2895d155a29dc7404077859a01da000c4210ce6053c6b287410df21bec186868b11d6234c32d8d3b0a5e0efc1278d1102e200044b9895b17da25c2000cd11155a2164430886314662c543e98bf11586214c3e38f11059e0b4400082ff191a1434287895507b606042a28962877f25fc4dd8c2313a5093e1df824f13290406166898e8087040402144218e821c5437c84210a6a016c33544218e8201ac2b884750b4e24d20a7c7410c321a0c0a786fb0e2a1c5c0b9828300da11e423a8c69044e24d20a7c6830c321d0436986f90e2a1c5c23e817300da10841428c68829305240a78600891b123412287d1103601cc2cd8a508313186c0c4469792f219744bb468795e22b645ce80168d0333d42a2466b8e2a360438b414f829e0a0416446418b6e2992313c2c90d99184625481948c0b17643388d7685bf0b7c03d4603894a066c00b45e988be128c32945e784ba17642ff85d108be100a2ebc6a50d4e005a108c30f03ce171c5638acb155a17cc03082f108d20f9436c82108bab102c4e543e38e920f8c4f945d18dba16e632984a30cad16de26d84d900f516c61cb8ee88ac316c419284e300b6325c68885608b6332fc4ce456189c6016c04484e30ac116a676e83528b4f016c3f285748b4710642dd813309062062127c24f12c913b606881ab167a13b22becac714de28da2b0c9b3097a3d822a7c39f073a005a285c5ad002d13f62c28c4085c315ac02d40db81b6) (ReplayFast.packedGroup 6 0x18743f2891f15fe01c41fa81088fcb145449180c9122600f401f86171412226c45d8b6117a61f9448147cf8a2a248c003890b0dd2299444d85c514123c0a309c71f0a2a00fc01e89230626298448d87430d060324489803b0dd6225444d889d15962824561861716f6247c48185d90c26001c485861514ca1a4c2db825d191d184e30e832306fe18042db81d914ca2de448545158c26246c0008927007a00fc28a88c88c27184c39f892a8c271114000871f0192244c01e803f0c32001c0e986130c2e247c33880710c0a22442ec86530cae1a941e6845f09ae1d52309c9270a2b312c43344458192111448945139c2607c447540c98192245c261803d007600fc2c08515107220f43f88a091192184c30a891b0b8a173c349891f0ce2399432840c9807600fc011892b0192248c2c58c888193016c011892b0192162c2898b1710a214e45b889028a27008c495858b007600fc28940c98192189449142198432241a064c6e50192245c26189e31ab1113636e85dd0bb61bfa09ec25d04aa051c09e844d00d91396041869683bb00044d74091903a110a013c08d004e00e44fa408d8f9e253c046894300b6139465f8932811b203c406893f0f9e253c2728933011a02440ee85bf10a220bc65f8e811275203e49787cf129e13940448932901b1f3c4a784e512660c943e7894f09ca325c49948098a520fec23d890c8ffb1b742db81c50c011fd603d806c8f9f0c4c375889d10a63d12209c4130a4d07762c0858b03b910a608483ef0851139627287ce8fcb15fc47344e589ca00044a944e586de0c3c77284e48f8b0fbc27d47c1938e392467045619de616f2131c56104c51e8649188f113b11dde2ec8f708ec70fbc3b485008e830ba4466473787de041211bc587046d1c662e682d317e10d3603f817302de0d3422a80c08dff036428046c3850a05bc03646af9e221a841c688688bd3187c33885d90bd1025e04b808508bd17a630088910bfe17a432b455797ba0f7c2dd8dc91ae50dde00381d284c700044e3837712fe0c3c2ab8b1b1156098c57b455791520fec6bc85350002271c1b7861f0116340c4b6842f04fe10cc06184ad096a1b042ab8c690bba07dc0ec81ad05ea15fc3f3885319e50dde4bf89bb0d5e00043128539009e0ddc3618ae286ef271c4dd83770da11b0e31285390002271c1b78535061e079c35983df197a22ac38446b385ae09fc2198b0f096a0be40a88399002d1abe4bf89bb0d5e00044e346af933a255c47c892b0d5b079c187836f16361b4439888ab0cd20b4416787e30e8232f2251ca6505ae2464091825d0946174435644a38ca6195c25184568d5b23a434bc35107320e5c00b4539864e14e2346ca490b79196616b840f09a229947288087029a05442b18c9d002e321450c460d85ae03fc6c980330e8a09744fe80b71c7a128432c459787ca17ca214c6e109f50f5618782bd071a1a741ea4331961e0be202fc06b0d1a017a156c9e3031d0aa605f8bb883f31aa4361873682ff1c0c5b78b7502fe174c356417f8e062dbc5ba86250e3205fc3578cad0a6a0ddc0d581f9055210a4198857f0b2216142c78a2f151a0da4083801706de0a3437f8b1b055a04ac45880cd02c50cc63818b6f16ea32b41bb85bd0e32213c4268a9514ce0cf430642a9895a05fc35781f9099e1c0c5b78b75195a0ddc29a810b16621c64154857f0b0a29c41b4841107a62c3c28042a983562afc2e0891f1296213c4268857152a299c3ae8ccb116623f415441f98e062dbc5ba817f0d5e165c0d58cad06ee359459887190d660cc465f869703f21d8c2568abf0b82247c4a589b510a2213c426885703ce1f8c6018a9514ce1d7433d811917060aa23b1c70316de2dd40bf86af0b2e1acc65f86250a6a0dbc085804f0d2e0cc40d5865b0862340425386cd05721ff444c45978e062dbc6248b7482ff1c0c5b78b7509c6016c0bf836881db130c2cb80ed0a1d1b3e1db82b90d9d183647e88b30c1910a620584288c1b332c156429f8c260a7c3064287871e0a1a285cdef0e110cc6381873f0b160dda092c0d90249057e2c088951126227454a8b1510a61c2413a815e82f716ac285415f8fe2130c287815f0b7a3d143ff854502f6029c5b983310f411d1e0a680c08e33199c33189b48dff016c2688a84893b16942d0801686531b2c24e86b0855b0ab44da866906510ab6332865d0559167e2cf87468d67268c32e89a08d5f265c32e899483f31abc18686b303f225f2359c6970d5e0c340fcc31d03f22dd2357c6af0d2e0c6c35646af92fa0c6c4b546ad92ce19744b2468b8d16064c00e468b9f4a064c00f44f58b7616f423384f48147028c10a467b95e61a7c77345f18dce2a5c665459b8b3620422cec47b184d03960cc80e48907164457a41d383a6022c241805b130a26042f884bd1781155e30f8ac4890732fc0e9808b0a6a35e41fd861f12ba013c219842f035612b424c8cad0c421b044c78c47158a17740fb81ad058715fc56e42a98622276c57e8b63071a27d20e9c1d3195a120a0e9c4830a6a155c0e98983131e162c000898d130e296416182a913090b0e241898f03a6260c000898d09a2261c52c820d11b224dc4858b9706de1b44187866705861f8c65e8c0f05e90b0e2c588ab1172332c2ce8b83067a27d20e9c0010906074c4c2852b0586))) (q (ReplayFast.packedGroup 6 0x16c33b862b0a7200cc186836f0966113401182631096215421981ab12c100ce02d85390046098c33b862b09a2299401981d1007900ce16b857f00662f3473b838516362abc452403385ae0054019467789a203842bf8aeb0bae107c33b82550ebe215e32a814d08a6054400b485589a2008c2bf8007176e074c1c282d70dc614642ed814d13ed212e77c817f0da101de3128a4b0c4a016c0528b1b115620bc69d843300ee2642259c43312e511364d184338b161604131802301490a9e2b9832e82a715c447585691b3e054c153431787f611346374125862e04921b4c6dd09fd0a0631484b7086508c606e816d19bd08be3c88514824b079c53e4095809a0c8c1b4806d012a0fbc117820501ee0492117c22f050208c21b4c3f7096610ca093cd09039606540c8812683f3029437389ae814b212c4ba80a5135600044d88369109625d405289ab000226c40ee873f0d461cd467c839b03a5057639f832d02ba07e2385c16702a1077642583770dca07744d880a51356212c4ba870b06d30da4368470b8dca07744d8836f0e16264c38e832712c606ac4208d111871210629a82d71232133c1d18e51081a06b408285b501020e6442a4557905e2c5c2ab470b909625d405289ab11ca1c2c35689b08e171b940ee45fb8e4e0cf41c784448923133c2958cd9121a15ea052c0a504c61cfc24840a58c3217ec70c80011362212c2fd8619014a267c4538050814b0e141df83270a720b5c58e8993060a267c07482bb107202942ee88408df3052424345fb8df2000438f861912c606ac4258975063626c41b7800703a60b5c42b89ad176e0e1438585dd0bf6384c42dc891139d17ee2ed85dd0dba238c2fd80db00f6140c00783528e170004425871f000e074c4d88857135a31bc32d89db115622946018a6717b61c2c4cf48578bb219c425146f98002258c37c89b0909702244b18001136232fc37cc74b1325156e0d58c388923124400089b08953078c08944918c3234ec4b186190df21b943a5884a83f3074c2ad81f90e6505761cd8735095212440ae819b10ab065c568484b912e264a424c6710c3a194424b86c889330214040819485b327b428a424f848208f4127403d85b200f2217c359055627aa0fbc3fb085e10cc24c81f701c6309a41ec83d0885204e4098112908b0e1c12745138c4615cc28948438c4633c440485139536144a420c5db01ee1d12313c0850d52189a41fc39b16762302344c5710d120fdc46a483d900214c20aac3a102a9127630d8e1287a7188c289834d88f6383a17ec2d7069a005a144c8f90d2a23b2086c4d1093a0f4c53840e1907a043426880e108aa177c6dc8d4504aa0bf41448eae907b0434010814b01020b5c1a6c39913d50b6e0bf8704821b052c0868bcd05be0e6473b411d938a18dc4dd410d821a0b7c268819d033610941a68db8821b134416f8083021a06742128db908b201a40a5835905b60734268814b1d6213ec281819b033a037c08e8308906f270c5c789b6869b052c1a98e77089e28341a6806c8eab14643aa82da8bf303fc2fc8cfc83fb09740fe48338cca198c0894829934a3e8c2c08023135d155e42985568123016404848278e9a1e9a411c36d16cd1e863028112878f1114089408d8b8e0f1a01cc08d0f41002e01c808d001513d601c808d09e91ab604680390d59093e0468039049d0d8e046803906c5125604680390929136e01c808d09b5123601c808d091915f601c808d0af90f8e046803907c50a3e046828e842300e40468210884f00e40468426808f023401c8046903700e40468e94903300e455140b1811a02c2408c0391aa5203e0468da6901b023401c8b2e8fcb023401c8b348e2700e438947cf807202346a647c780720234701479d811a00e45f9477d807223da3bcc08d00721e72047c039011d14f601c808d0a7906de0468039036d121e01c84868bfb02342fe4775811a25523b8c08d1c651dbe01c8dec8edb00e458244d5811a00e426a4753811a00e46c64751807202346e6474f807202346f4474d80721d3a3a4c0390e911bee04680391b11185601c808d1a3d184e01c874c8c0b00e44f84531807202344eb4515807202343bc4445811a00e43ba437f807202343a94315807202343b74073807202340394227811a1d4210dc08d0ee101660468058843302343b64149811a27ca089c08d16e503960468950819300e40468b46807f26dc3be89bc807b0c1c07283028077262c4c18b25130100e60898515007a00fc01c85c50b9e171c48f891b0ce200ec30a86930c32181436586fb0df2089c0a44039807a00e4781886f0f8e00ec48d8219088a044a01dc86d1586086c48781130a2a03244898039007636945888903120e034418a421b822614540648d6b122505ae639817a8227248c18989230192244c089892b0a2a1ba444d8a091e06173c343891e82270324489811302d616dc18c821b120d0c66191837e82d7044c06489130a62086c483832302d5086e18e8515007a00e401f86ed11362a7c504821b0c2e232430a82b9123e246c34986711bbd044e4818319007a00e401d803f14c22d8448d889b113a282456186170226247c06885d90ce231bc48745158c2624ac28a892306261ba444a8a9516361cf449346138e3e145401f803d12460c4c530891b0192184c48780130f9e) (q (ReplayFast.packedGroup 6 0x14464d685cf1366163c4d686950e4a36a431f875b1e360a741e08441100217f227cc537073913b62db825d0ba108761a28e2904b605ea0a9c57302a507ae4778600803b059c00e41a7843a2cda08cc36f00a6069c08c8cc705260b3c3eb87b703d50e7609187c50739060e311818289ab036419543bf85ae1a5c03bc07706b10a6e26387fe816b048c03483fd0a061da458780b506a504f612d8255027a005c22488a10fe907be3338148830b103425540958a6e18a404a417d8c4617642ce409f80ee0d4201bc35d059a0cb405289af062600dc4d983bf13c231946778a6b01120ec41d7817d092a1e0c0fc889515961fb417784d517ca06a40d58e1a81130d7416687fb0ff21f8c3f682ef066e2f9414d8185013e056c0444037865a07bc2bf803683df02944d783130dd2225471384b3136100de05289af06261ba44c288951126389c53389b119de26cc4c2873d014a26bc63984b302f6267c27687350d461aa430889ad039606442e782cd06260d7459f89d1112a22744c98acb0ffe214c17784b901862dc44b1853703de38dc01b44ed896605541c280a5135e1cf4639817b133e261447282cd06260d7459f8b9b112a224c44e889f158e2b2c429875d16f23bbc1d782b9073e196c3418673135626b440c8929195e044a259cea514220552221c39b05ae1aa430881cb032e110a247c4eb132511d658786c306ad03e62bf8d111a8a03e21cec12309f613fc1fb80db00d90e56039839482b322543f88a950e0a05640af429f8b8e232414f82d8862f14dc18b42a78f561bea0d7c39d1316008c4d7835b054e23ac132828308ea3a4c24789bd0b9e0e7c6398ea5002e33f40bb89a509860b3447881af0f561ec437d8e4b108a150a247c6a30e6911d64758283054e05541cfc64d14210e765078d8e86830e7c1ce80170d5219cc50884a10caa0d0438b444399561a441854427956e022a20ec66b18ee005c0bd8880881f353c4cc43e780e61f7213bc503018609da04ac0950172005a1edc4390a850e962d883190b6d09b6138826d0f5d0c962948eca85c306a461c41a383fa1e1458d88af10a622ac3f1836f0346002416782ef03bb2dc406a41a3963622943e98727071e0cf41b781fd0a2a2adc3be85450116068a0b8c33109fe05c428041a39da604ce1688132830707c4709417188f215ec0b48a06829f0b5c07084d1083e175c32c891905c205c46a2413583460e3c5db40fd8c26205a04ec4430a91013e07e873f01fa04d40c18011004602947508325013a17940278b1b097a138c45588a5105e1f4c3bf84e909ce11d42a18545013e11841de85cf1cba204204ec32501fa04d40088023014a12f40ae81d3029e027432541838a762a3c07e413598f203f2087c69f03f903f613180fd014a16146898585097a2c6c1b788a51442299c3e9833d0b36150c2a2848f0a622adc087808b813e056c0994089826a014655b8530809f008c2f44047809e266c04489a700b612cc1d281dd097a022c4dc85c70c4a271c0c1897d1f9a2c841f28047000e263420783e700ea014419382d71681011e4cd88f512d6169c0688685105610745198b15080e0f6c0234183809e266c04489a700b612cc1d281dd097a022c4dc8625138e103c1f3807500a203a41c284b3138e0c9418282d71e750226027805b09660e944cd81dd097a060c5c0808912d5060e4be804f00b612cc1d2899b03ba12f404589b90b8e271c79181830d0a29144b589bf064e18320c1c08b1372079c027805b09660e944cd81dd097a271c47a8427105620c45338a330fa6280c47e87270a8a29740c183e5008d109e312804f1602169a1f3c8bd10a622e4027899b07ce16f429d8a7512d5103e41c8b1714de22e45ee84e907ca109a1f3c8b90aae22f2161c3e717b909fe45b87f1117220bc274815b0a8907f62cd833d0a6106b610281fc82e3237c12a8856809f13b44d3808b0a5612cc57c8171009e1dac4e38625058606b413f840f137e1f046158abe881f0b5c295862515f2013c26788410d66103c32c8e5109f204143a3427f95f205c43b5886710da2b1c4298620835b022c4dc852b09662be43128fcd02e2013c267857f074a29c451781ad1cae10041708e511bea1f0413f886707be29e2276c5350966271c2c5808b1372171c0b8896b11ea1dac57c897d0d5e0c6c276862b10a221343e18c0314ce1de45f08bdb00a22e0c391860b137e14c428887cb1e76299c19682d71262246404d824908461dd2315c17109662be43b589c70b1618862e084ad02e2013c04589b91d0a0f7c7e68a5c89db162c7118860891312242228804858712cc7914079833a01e20b8c3270e39022e259808b12d60b0c4cd817107be016c1d284ec82e312cc16181710c3e022c3b58c0b1a06271c3108dc300b6392425683a515b90b0e25981710a5e187c045876b1816340c4e384cf07f62a647268dc31c9206b425682c282e3022c4b584b31dfa18ac29a805b133605c45c0462b89663bf4045896b134e187c6198d0303ee2fb44cd44b380461c7c636896b151e14bc29a878b13360d945c0444d87362092219c081073e27aa1e6c5db079a17fa03bc1670d15004600880770e7e3442019c0cb01a61e82008c01103a618ac01180068023016c2688a6500ee038431580330de21bcc35f80110a021d142e9879a8067) (ReplayFast.packedGroup 6 0x98e4d38acd1335092e1cd82d704c6092c17d8ed513d50bee011868b00ce059c643834484c704341cd82d70046098c00ec351003a0d62131c10d055e093e354801683370b441e1410d8736008c0418081049e066c0c983bf1c521aec17e810d03aa1ad472a424f87360b5c185824b1c5232ac0cb86908497000416b839b060a0c3418581fb138626fc3498aa683ff000434989c3060a0c2c1868d96827b194c09e865083ef0c14185820b044a088c36641d380022e9c4e141d1831e269a0cec5df0ebe0fe20ccc07f033a06642b281ff0181060600089c3134e3bf44f2414784b60e5c60441318002270c4b580230f29016e00088f1131626f4098812d0785013e29b81f6808f00945d68b3f006300044b487b3138500964c68b6f087100564e384cf12da14b416b88e7177603fc53284a507ae005406c80c10fb6051c2da401585ae07444fe830a80231ba420e4001800232fc008801506ed004665680018002011c027801503a61b9402d8aa1059a003445587e31c86107439f818112be0c4400886bd00620092008c001008e016c00a81d3154222ac3f186e5001a390c20e81810a5e00420c0c53b0e7e0004023804f002a074c35e8701120a26520aec02300190046027801503a62a84457885312be06ac00885bc829f18f4127863a821b071c12540e18fa20a5a022c3bd08c2168a00ac18102ba053c1f68d03064e057400082d70302134437185350e5e019c3b180150bba38dc30f814d066207dc1cb810c802b005431282fa802b0574000804700460fb40c083270a6a1cbc033841b01be0b5c26886e306d20b6c45688770a020f7c0ea81d1036605fc13285c504c603841968359084a0c2c1a880150a3e0d6c1418a8d08022d240228693051a28842c8858f0a621f2c122863d10d626d217dc15d0002011c01183ed030214d420d84d105b622945338d0304c60e144fe82fb1a121484008872688370fb419381810a6a0574268872f00ce1d8c2ac43ed8e3a0602164c9eb0d16019c0b3841a82e305cc1c1415d82ba05c20fac1cd00ee073a0b8c1710002011a0d1c4cf05ae246420f810482e3068c131800d02e2174c2c2826302fe38fc45b884f0e4630d434683ed04c505c60c0817107ee1c0c0c0871d0a6a18941938d030d6505c60c087030922128c36e82d70c4a1c7465f85350a72340c0b88399072e175c00b84b508621b3460f81f5059112460c0865b11be1c144528a671082060416b891904c6004449887270a2e01ec1c2864706b1068e38181810c320fec45485351a0607dc6e184b7092106060008047009e016c46e800d065a0574131818106de2c6c5108c39114a1a7c0d48a6703460ea4393448f834a0e3c1d8443983a6262a20ec26313890f0e21f84390f4100ae375802b03d207840f3839d9126352c44f875d1126299c44a8acb097a1df426484cb0fb21d243a68789073a263c1ae829305de06ac0d480d4873b1614087c10f0e450cee475839c86070c4c52b428b858e0a2a0fcc35b1b3e0edc22e81a9022502960a48dfe813716ec286848509e9003605289af001a2dbc4d8405f8ce200de2ec8c6e801b02944d78313006e261420e81f9112a224c5638acb14ce22cc47e81c90a621f2c02f85c7067618b400686370d2619cc14d809b059e07843bd8d5704910a6e2f087e88137107405289af03f2224c00688e5112a299c45981c900be171c1898a61036a267c01b898505ae100419d88fd0a6229bc563809b17e20b443a483b9077604142f98a3d05d6123a04dc8e507861dbc3a489931232026a0dac77505a20a6a006c33b0c5a02944d7805f083a07e44498a671166072447e85150f2222744298b15112a2b2c563870311ca003439387230c1606d418182d9133e1de405441b58b8e0c4c16781e1036a355c6cd8335040711a4407400d814a26bc02f841d03f2224c53388b3039223f429888950626162c1018009001a39042ba84cc8407107438f8d11014a26bc02f81f91126299c45981c911fa14543dd8531113e1d7444d8a09112a2b2c563831311ca0eb418188230e4a1d4c101430383f607e44498a67014a10740e488fd116600dc4c2838505ae0b641858303041a3b1a1d6c5c70626355c13681e905a21c8419a874907762b9219dc05f083a07e44498a671166072447e85310f96226c504889510e62b1c01b871f135a2f4c33e8ba5052e144202fc0a5083a07e44498a671166072447e85150f7614c4400889b141222544398037130a1c7c4d5805f1a220cec392838505ae0eb44d685cf095213642f3cba509db080c0de800d17091366106832b193d12a607f8dcb06150eb616b867915fe13642db84ed104a179c20186b716710cee20e89ab00be1c7c6888037130a1a4c34a89ad0d061764329825d0c81017e0fc889314ce00dc4c2841d0e4e1c8c5e983850d2626b416b89310ce617643298e9f027a0d4c6cf846d19ba187402f4267871a22cc2de8dc7075611142548216811f0e2c04783ad156e0524133833a8a5714a471b44418daa17ac59b43e9995e0fa220ec52b136226cc20e85e881fb03f4220441d8c5a00dc4c2839b0e7a3a9420e84430e6917a64d98037130a14ac4d883411359169e38a870f0b4d16c638d85a796160954475459d9b361f921a0c6a30e7a0d0439a455785a2184a2a4c1d9093914ae0528b6f135d))))) (q (q (q (ReplayFast.packedGroup 6 0x31542db8319167e2d3407588950afa26e2081c001008a196c04081070236270c4c6896b02062d8208dc0010cb60114343870511562aec373803f1315041e35183850e7215fc0228107087204365ff895c820f000435183850e7215fc040865b0d0e0bec71f88950dce00fa081c895113e2a543ae8e8d1ea502fe05f868681ef00044e1898b0c7225a206bc9df16d612f44cd40bf8d46020446f80450dba1b7c2f085df01ae191436080bf0b56061206bc1030b5a04ec39c80c1070a035c02340bf8c8e171432d808100d61a8c00b80bf0002270c1d08c09174d02fe00080170c8e177c2f0865b00d61a8c38288ab15760e840828c091abe0c3437489b70da225ea022c0450d4602fc46f4045808a196c5a680810cb601143518e29089a154c07b8c310d821afc03589b9110a171c1ef81d3085a013409840f787360b5c30184a506160c1400b820b061a0c8c62d8eab0261011600088df00d61a8c4db80f70b8e011207bc0010046003426180bf1349011646f86a3008a02fe714821d0e1605ea022c0010102270c035865b00462e7c0068705114a1f4c4148545015601dc4578853115621744db832d11be055c3168001134a20a402285ee810319cc5e2873d140a19cc1a086a3004605cc1be828304fa0e7c67b85df16723552035c08100d61a8c33885d90ca2008c22f84a11c51025e2a1885f108d01ae2ec86a30ce2194403580230c36180404b80708103186c03840778002008c00689a5098620a42a1406b8ce21dda01fc0010e7a1a8c4e18969007e06ac2bf84ae807f000439c8e29070a18c200fc3ef07b90076034839b05ae008c00e8081007e0c2c10482ab06a20d641548167003d00fe00e80850736008c1df82af1c5215fc01f80ff00d62dbc79e406b800201a400e8023010a0e6c1df803f055e38a407f857f13862dd44b48e3f17d500fe00e8023010a0e6c1df82af043d007600082d7073602fc1a9835b003a008c03580f703aa1b8c03b8069020e270c4db8b7512f61c1c455885d03ce00fa083c00105ae008c1cd801d00d607d409480bf06a60c3407b81d50dc601dc25c81c704a203a417c8171065603ec07f811b190213841ec86e90d52224c7148b150afe143a05fc2d700460e6c00e806b03ea04a418680f703aa1b8c0e380e900d200340c9868b02d232040b286a91c5215fc0bd880b09c2046c28283df013e1ba40098893162a346204fc0011be101de03b809f118101de1cd86430646202c7148693061a0b5c01181f501ee075411a81c700d20d6c03b8107017e04c40bf870c817f00044e189bd0c9226da04fc39b0c860c8c4058e2905ae008c0fa80f703aa071c0c980778d523202035c9eb021a027a00ec01d05ae0e6c03483050616081403b8223044a01ac655817b088602fc0ca40779d0e334c299406b85ae0e6c1828323061a01a41968e290d261aa400b817700ee05fc38288ab15761ba41b7806a80ef07fc4dc406b8002008c006871f138626f44db8b7512d21c1c32481ab115a142c43b8299041e0e5200ec00105ae0e6c182830d061607ec0348023041635940e681cf003a0d641ad81971c521a4c03589bd188a20da035cd65154901a603b82d707360c2c03481cf068a0aac669826100d6019c13c82d707360c2c105822503b61b742ed8755002e1aa471480bf89361b32034c2d7073601dc1858069039a0aac1a489ea80d30b5c1cd835902ce01dc185806911c607dc0f5824f041605ec0e288ef0c0e1ff405f424f80d201dc0fb816711c60b5c1cd830b04120acc15285b710b6186c36686071a0a104429141eb85ae0e6c18581eb0497082c159821f893238a20f5c2d707360d6418580230bba071400e819703d507de0b388e302560d6c16b839b060a0c2c4a68225040a087c303838307be07dc0c18023001a1c7c1b287091156229441787d309ce34842a241f782f616dc05fc4130a4101de1cd82d7004602fc03b8350817f02fc1cd82d7004604341578e290932041428d86c6821b27ac13080670d1502fe1cd82d7004603dc12b80be81ef3aec00e40bf80d202fc71480f7020e093a07bc069017e38a416b8023073607d4094830d036603a407b86eb112a2a54384835b11821aa40c9801681ef0004011800d11e226f44d288290986346441c8b170fe238fc2a285430cca18cc3ff8ac101560f0a05fc001004603a4006857f02f62dbc4d28b1b107622aa034c00107360b5c011800d138604341258e2900d2007412b81cd02f60c2c4d380e9055901a61cd82d700d20c2c21782d7073601a4185824b1c5204344df8023025603dc155835102ce007c05f80b305ae25341cd830b03f615fc24c81f70802153429588670fe205020fbc00105ae0e6c182830d13861bbc44a87f102822eec1954141804600346fb899a81ef0b5c1cd8069049638a40868017093603dc1a8816711c607da07bc24b1c52043400b849b05ae0e6c0348cd303ed01a61cd82d700460b2400080e9049638a42bf810d13860e6c16b8023010a0efc155824d02520c3407b85a91f4a1a2c034816908b6098c4d38c17159a046c0a0899a84c700044e18023001a147407f82f312d6266c0688b5481ef008c1cd8085077e09341c180010496008c1cd8085077e0aac094830d01d238a42bf89c302e60c9c07b80ff023605041314327800215fc17dcf3d1385) (q (ReplayFast.packedGroup 6 0x1fc006420189ae00320ffc4d10019000e001828e83ef17dc1b141f5897a09fa0f5c5d91091077e16b883e83b7134c3b141d38c3a076a0e8c46507d500ce25e83da805300a401940438212010a0e7c1230dfd00b601683e2839b00b440d41c78a0e0c920d6c2dd035906be2678524833b0b5c34b40b98c5202e20ccc5dd1825064e267852a831b15c4712415385ba054a0c2c313083901e6695807902a905d62ae800c82db15940064169862e0fec29b847b121a238a0b2c31300ed057e2538a5f0d620ad4185415581fe0c8c18341478bb617740824001800213620a0c0011c3904ee00084d4826300040d741278002103a090c0011a610476000811c823700044144107800217e201cc001007100ee000803a8207000472f40f78002111a05ec001017903ae0008b7481c700045a740cf80022b9a05fc0011e9102de0008420812f00043c0409180020caa043c00112f5021600088f0810300044de407d80021d0a03bc001138501ae00089a480c700044cc4045800225a201fc001136d003e000803f1386002c20e80450afe1614006800f0d26175c223818d070a0dbc278400f8002002c4e18999007e011420e8585001a15fc03188ab105e003c00089c31316002c00388ff074a25a2007c4d7001e021c03b806b082a05c426e82df06a5003e2f0829b13f6097416e8947028a0d5c0078d2280d7021c03b841502e2137416f806a80ef05140ce814c80d72a741e884dd0332005a031c0011636270a022c0011332002c20e862d1a2610e445388b30e4e0cf41c282d711fa01cc2fd85310fa2011402b824906de00044788709187222ac45288af035620bc4298969195e34ac273897b08461dba022c0011a2610e416b8727070a0214478811306e21c2461c88ab115e06ac1d487c310a625a407f8d2b061625ec0fd8266807f00044e18999001610744d2882906de009625d8709187222ac45281ab034a20bc58b8a67064213a42878e1f00470cf4058400b800218b438f8023001a01ac040803f004a0d94022806311e2270c4db89a510522664005808500fa0f7c04b8bdc80c7008c0068b6f134e266c09886e70c520134031400b80021c7c1b28023001a23c44e189b7134a20a44cc807d010a18a404b87f307ca002c428884f162e2a543f885931c8a024403b400b800223c42dd8b71095a25a4005804d107210b42008034812f20ac537882f162a213c45585930b76391405240458002011447889c3136e2664356897a808b008c00686e7112a226c449889d158e29bc3f88a9f14122c544298b0716de26e44d3878b133605044be8237006a164c1618d9b1c0e0c7420281b6804b00fc012808100d61a8c05b85df0ca210d40228023001a2dbc4d3878b0986025a022c0010bbe194422884350042008c00689c3136e269403b80450b8e130c42387b1027a153c3d588af05962fe205bc001007e0094040806b0d4602fc05b829b0aa60e6c1058420817f008c006806b010200fc06780bf0002270c414836f0ab625a2067c001004600340358081007e1a8c06789c3136e26941b785c709861c2445587ab059a10e41918629009a14dc0938e28819f1b9c4498b150046020401f80250d4618a4026853701c603ac32885e101b2033a075c62901d611b414040e38dba038c32883f701d7115c24b8c4e819f14dc0268023001a13fc28083f70af605b409080e916de074205fc0bf0f163cf205fc0bf11c226844b086e703562ffc5b6889d0812160c1b9837110a602942e140bf898616045ff88d112ca171c373807d112a057c71f408586e60b8203ec6671c7e137c4278dd6808f346426180a71c0e1eb43d88544807f021401f8047010201ac316820d004600345b788f5131a26e4166835d0b8e0c4c51d86e9112a227c5638acb0fda1ffc24f875d1aae2de425e84cb03c21df430287cd0fb21e0c12382930356376201fc001008e02040358023001a270c4db8085007e01f2042c0470d4638a40a3817a807f0004023898b0d0e00fc2fc88e680fb00044c58aa1115e214c455882f114a171c4788999097a0e944b482371a52139c77881ab16e20f9406780c70ac2170c2c1881f014a1114302823905a6077c100877a808f009404086a30046011c042807d017e096c58586530caa177c4748456817f01ac04080b7800202dc58d88ab0fc62aec59f89b7056e262a05bc001138626344dc8d5b12f901f61d080478d4605ec39c8047081a0552023c6a302f638a4023817b0d461ce40408155016e01f429340b7804a1a8c36e85b70ba2194412984970c4d01f61c280ff017e0c7c5d686e8808f1a8c0bd8739070a1ccc01280810d8a01f414d80b701fe011a05fc00112f625a418d80f6816f1ce40aa8385016e011a03ec17b0e7216dc5eb807d002e12ac2288104808b00044e1898b00ee05d45504025808a196c0408025017e04c45a680011386262c4b488291a2d02fe0008023001a01ac040865b008a009408580bf11e2270c4db898b134a20a438283610b8e130c71f8c39115622943d587191072069416a8cc31a32035e07884050e9a1e4a05fcb4d131a26e44d384c30b8e34da012c04511be196c040806b017e040c0128001008a262c03589b70cb624f41d2897a804b055c07f80eb059604240838025004600341898b4d1d22035a083c52d01ba2502075c6e30466) (ReplayFast.packedGroup 6 0x214302813906d609bc078841d02c71cf42598443186103c60b187f701e20e3c0d283b281e31e3407887c7148e0aea0b1ca67064217ea09cc2d1059e046c03580850272057420e805908ce0f8458186b880b3016443f866e82731b641e18543108e20bc58b8be709cd03ae08d806b0e060b3421c836f004a007420e40238db201ac08d80230a1d034e095801d083a0504049409b82822882049c6d90b0a1a043914051829a08e42ed86e2800703ac36c80930006020404d841d0cc2197c2e4808500a20b3c4a288b9116e22fc4178c0310e61d7427482e905ca034c014848f075e0ec410d81130f8e1f44516863f08760f040648efb0c2d04b6112806c822f22cc535853082233c4c4154051883a020436c8085059e0b441c7838d00a20324222831502261e9c66b80d306da29bc4178773109e04e42c28d9a80a31a6c2c78723117222dc417887319ae086c08987d10c0a091421d8a1c804f0e3c1c68b81004e16142c780510271009e068831103560e3c1c68b8116ca045c2c78835004e0db40b140eb812610e4001808101361074330865f0b9202140a08197098212ec03580eb070a0e341c782d7033601140d5812d062203443cb88b7022223f411780f4833703fc6958d930616021c18681fb03ce343c78040eb8006065c25f84c10102172404d841d0126050437e8661010a251445c88b7105e1f8c601887301d6021c3f08f0115ca184c3e68817052e28742458b8481d7000c0cb84bb00d60e9400180810cc2197c04280eb0089065e04d841d0126000c04086610b921eac45c8945083a02040a08a450b1e16442e487ff10ce1eac43a86fd071a14c43e58167048a06f45d241678a6220042e48a1d170a0f043ad412d94de2b2c075c0d1062234746038065022617b43b684ea8127000c040809b0cc2197c049841d0b1e16442c282cd01021724042838b0282251445c88b70f56124c3f68873098203ac1208243007103ae19b8b8506be204a050c223043a005a049c0810b92026c00182cd083a0cb47c08007071622e456a80cf003f0e9402240038bca03ac031809b0cb6000c0ff82330e36007c096850309fe02840ba800d032e059c3b38093068e0aa2096c41d08720e2c0408945117e1d7445b87ed06b607fc07d80e509f604b413184a1033614b472d8044833715fc20e838b0102251445f875d09321ac429b804503562f0c1d98abf06360ae425680870c521b32096c35b025602fa07dc1751f120032072ca1b0f6a3ee413140a19436097c1318d0502ce317a00fc2330e360d6c0ff8d9f003e011402dc5371579007e20e801f070a016a04ac18d010702045ed806a80b70b5c085823303fe063402d806a80df27ac24c826280b702042e4814117b622dc439868907ee10d4281863f161e326a00fc311035602045db841c80071794075808101361074330865f0cb6161402d80a1003e0e3439488bd10a601bc5b8841d0b0a0e3439488b70fe222fc3ae88731172011414680170872020404282d701c603ec001830d061e364c184808700d608142618c2d05f901be20e8585071a1ca445b87f1117e1d7445e885310e622e421c8063010a020c5b8804500060c3418780870a6e02541bd82310e35000e3f185c90006208c11382190f4e1df4037819b0f5501be037863f047e1df42a381330f55007e05085e501d6018c02d809b083a02042e480e50872020421e84810b0a1c8c45b87f110e6150c2a3863f0972130c095823500d606346cf827d06ae1b7c16f840b003d039604d841d0b0a0204330808517a622f442984f4819306a40d283c68143026c0a0841c80b7026c20e80c9013610741c5832d0b0a0204330865f0b9202143f687f101ca028431a812d00b5028604d841d0b0a0214040865f0cc2039443987f1065a172431f854706660282072c7f10b0a039202dc54500b62eca096c6d90a820cfa072c69b0d3a18bc2a3812f025a0f1a050c41d0872198432f808507160284064c8b7178d028616687ed0fe20cdc5f280c9048613243e7409b8bca03ac32d873d0136018c46d8131177d026e2f2808101d6026c05080e481371cf476d809b01cb05ac035409b82ba12f439e86610cbe1724042865b0a0e1cd439982ff0932005c24d86c90c52021c04d80c7073610e2050c15d0102198432f85c90a0e046c04286930d561aa400b8177014220e443382a51986011c2c98087080a039430740a182ba130c040808514de1fc43ff80c717a2139c6fb82cb0872028426d812b036610ca152c2a50101016e21c82d300b50a960ae85070236130c43386ab0d52005c34985c90c1e07ec7378b810089026e4338661185e213c41c815d0986141c08d80850135031e3f880c7087e150a063c7f10ffe37dc16987ce8177031c0e6403d807a02ec1834299835602c20b5c73d02d612ca147c5cf1df63ad2142c28509390566261889502b2198c71f4283897a3a3c3844003859e000a0f5c6a503d504f614d813c84ff14fc2bb427d8a7e116a13cc53f08ad099e29f85ae801b158c00642638abe003212dceff001905360a6800c8287050c00642578ace0032128c56b0019093e2b7800c827f04fc00642478aa200320a2c1450019052e0a5800c8473155400642338ad20032112c56d0019088e2d2800c843f114c006421d8b420032105c45500190826227800c80ff))) (q (ReplayFast.packedGroup 6 0x11401881ab062204641c384af0df2170a06dc07708720d84043830f0a921cc2069c73d08e604c463040238102173c002841d02ba006c001802300ee05ac013c063097a01ac08d80cf1a0e310c428882d177a101c0e840238036001420e815d00c602042e7836f0505001601380630e3e006c001803f0102021432d8141000a034c06d807b025201dc03e86650cc61874011828d058a1b4c09684ad06b62884384858f115e03244fc402380c61c7c0a0808100f600fc069812900ee04e430e807d06520b1c130813506b613c41c282d71a56008c0224139807e187402c413586de13c41c28c28825b187436983290d960ad4157835506a2051436f847703a504a610085cf016a187402c80f10afe02845e982c5116e21cc0888129049e0894388806d03e2093414541298e3600346cf8435079a11ac31f82df0d9a08d415a83588223091c0a6871b0bb61cec6cf40f18c3a01640748145029a176c1e685ff03a611e40ba40e98c3a098c0b6824f044a0f3422c8a8300da125c16381e481b710e4001801b004e0014069820d0102173c0a0871f00c60214632838b117222dc45f84930f561fb43ae80f70e060d7426083370672090413582430eda184c3ea88790f4a0b0433783b300aa05e2069c0810dfa018a002c02700c6020400d8003007e001421c807b0dfa080416b8a650a32176c0a3814d012a098c10e80a101c63a2204ac051012a33aa028c20105ae299428c805107a20bf4050840d07fd02d66ce8717012b08946cf407b80d6046c6c240598bba31ea01ec5db07ea17fa013c003004e03c402240278356009c03b80810036000c042865b062200f421c809516c602d4676838500f60b5c45c88b702821f8c43985cf01822dfc02c40c188ba066c6d440b5804e01dc00181ab010a196c069802108ce08cc2c2814115b9025601e8439004e01dc32d87f714ce01ee0408ca7046602546d6403d81020c441c04027800600fc32d8027062e0112013c0810cc6199400d8023835602141b783111872142c76985910b1e0e3406683c680430d6c1b7871b00ed006e04086d9004601140d5801b083a009c01e8007087201ec0438003007e021401080c1016a034e1b5836d00b102d618d81ab176e04d41c680b5109a1fdc2de8b63090e205433740c1863606ac1b783d51636142c452838f016b299c2444021800e10e40488045035610740a08add023639a40108a6480f7196c22e846708c6198c03b8d9f0e3608cc2c285bf1b46150a013c023008a00f4043831b003606ac001808100c6001c068807b004e119c2348ad680f709cc13a8aed16c5009e20e874b05a21b640138196807b008c022803d00f61d2c031407b800600fc01e80d700361c0c106841d004601140d586d90596020432d836f059e0b44188849d03da07c403d838300da2edc1c28353016a034c028407b8246198c3328045035602140ab8833043618143ee83b90526036c03d87fb01822c5c074810500d6046c287403d8036008c001803f0cb601dc01e80d7083a127402283110c3a07b40f8812311d61c6c6cf83fd04ee1f7c5338094807b000c03b801b083a008c02281ab0db20b2c01f80850cb6018c166831101a210e401e81d903e2044438d835b1b3e0bd422e87e7159629ec3fc8cd716c60162088cb810b0a039e127812c807b018c20e8045007a367c38d80e71702187408d85850c0e180410083f10bba051c05bc14d018100f620e8b810afe046c2c28201044a299450982630bb60532010c1470e89006e05b803d0afe00840118003059600fc16680910872006c0948e2914262e8a05bc03d0afe00840ae8023008a1b5c1658003007e02dc03182cd1d0210e44158835073638a4519879f0d262dec0748508816f035c421801c807b008401182cb000600fc01e84cf059a10e400e8a650736051c1828843012100f60ae8023007a0112010c15d00460114001803f0cb6046c010803d845a018a010c0450236044416580d7073600843718a130bb600f412583d3040e2c3c4f5403d87361a3c0ef830b016e0dec3888df50699008609184ef004207140f68091007904460d5807718720d8407540238046018c00180f1807e196c18b40d7859a10e2011c00301e201dc06b841d004602040d2813904de09cc13581bd02221b642748945117e1d741728270837b107436b82cb01020e141c6838f1b2634ac07f830d010e0c2c0fd82cf05a205040de87bf042d06f65338a3310e223f430b863f078200e20d2c6d90dae0b2c040845d08c611a4273882b14ce21c40a0894518ca18fc1c28439033708d46cf8350827304e40cbc41d0db202144a28059117220bc66b4139883a02141c5838d071e0b4416786d90dae19bc02c887919ae1f2430287c7088a20ac122843b10e218fa078c0d7083a1b6404080850cca0b3c1688b1b11562294457882f14ce214c66b88b3128a371c1c6874e81af035c38186d90dae192c075c01d0871035e011816b00ed008e08580eb00ee046c03586d9059a10e4078881f02c6107409c8023032e22e458b850d090a12c2011c2d1059a10e40b1841d0046046c035848301ae2c5c45c819782821c8a06bc2d1059e1b64042850d01ae143a011c06b0db221444268b1714ce0c842cf80228273119c23483cb0d7103c61668439023601ac64582d1059e01dc36c80030102) (q (ReplayFast.packedGroup 6 0x114214807880b708cc57483ef0a5213fc072818d04c604ac79280b30af204fc0e185e104a604b2018c021002a10e41ae838b059a00fc08d806b000e33bc6be88b7008a1fb405f812b011a14dc11980e5001a098c10f8195039606443c7402186262a0400a802100b61614189872719de3db40d68e510dd222545638bff12ba0e940188b970229016e02d80210626005454080a10afe08cc57483ef0a5213fc0728727070a0e8c2148e510a3a3a0c01e405b804208cc29484ff04c61b6c587402186260054375889511262b2c5338b1500422a2c5af834b1eda0a843908cef0b36260c01a84c301bd008618986eb112a2b2c00a889314ce1fb4119802106962c5444e885300ce226c50487270e463db434985c70ce604ec393833d19de0e3c4c18be100b6145408585370f2202a427f81b503660362033c23300423e0202dccef122100862bf8fa104c60e2c50b401589c600540ff84cf024639a40d981530042107447c8185137626a459f88951126227444f8acb162a214c3ae803501062704339871b05360d6c34985d7033604740bb8e1f1df61dd2010c0151cd2048c0ff84b90dba0084498825d116e19cc3f884030b7210d44fe854b02562832010c0151cd2004c01f808503fe048c0d986e109721b7427180030102040c0a08bd3148a22e445b82d110ba21cc556863d0c76021c11a843f040a075c30281d9100616ca009c1ff024606cc25c831300261bac44a88930fe2299c58a8321067a1c8c2cf8cc51a3214c40e287590e92029c68d40158e06008420e81850022016c0c68529002a367c085806701b623ac2b98bff03b615fc03782df138209540d884e50bad036e010841d00b606346cf8ae90e360f7c32d81a480df225456389bb0b0619f410b4067844201ba02dc021030a26ec008889d10a6224c58a889509c626a403384c3006a06f404189c105ae164c20285c7030a004444e8853112a1fc444988f91c822fc406d82d100b61d244b688210356102471a4083883a00d426189bb11f2172472087ff05a2164c20287490c0a208440185bb07d212c432f81a480cf08cc10d805b1c8d0086010818d0a52367c0338673032e09540ce81a315bd019e010818d1b3e14a4033803f00060204081806f0b0a2f4c45c88b710ba21cc16b8141155a18f40438235074a0d5c0ce8b0f081a13fc2808a3d02a61cda037c5290466016c06e402180ce00fc042806b023601bc1108267098619cc04188b9116e22fc58b8e670fe21d7416b85c701b6016c010804501da33b4662838d0369036e38a88eb0e22151412a80da81071c5433987270e4624c41c2869305ae16c466a8d9f06f61c4427c819f067501be033811b00d600fc0408103010622e445b87f100de130c73387ab05a205bc1c6838f0a8610fc21e803882df020c45c808100d601bc26187ab05a2399c45f875d116e21cc42e8003010a0cb427181410c7a18ec21f86130c0a1f344018a2d069e17d417382e3075d01be45e8853023608cc02d8b710089019e4f0806f0b0a061c0c68d9f0a522a2c39183850d26019c2d3805b02dd019e0c68d9f0a520b5c532835103aa0cec03385e30baa076a0d8c255031a11c46aa85df151a09e20c3c06f0626099c375889314ce2a2c5af818703da016c0b786730e36367c1bd819f87ee12dc0d8819f0a05061e3758893112a30ec1508b15098633140c386091ac60a2472081b4838b0f042a140df9c82171c0da406f8466088402d806f0a52037657481cf09fd01be189821b0dd6224c53382d717f601ba02dc53700b613fc6cf80dd038901be11082330446367c1bd83f700b6140c58780df00dd088e11981c5028a0d4a110c2330ce61c6c0f28d9e843708cc2bf8263028a07141bc8d9f07ee03e210bc41d16c2227c3ae81ab13760cb42c38409042e0e5434c829d0239085e47c83b51046044c24a8445052204720fdc06b007e10e4166838b011907b611988eb06f20c4c5408b5f15161a4c1c285a683cb0824006817982f2052c2eb419f8e360dec6cf8b0f09ee37d40a8847f0892005c1cc819e82df05bc27f83d902461654498416f961e07940b7837901be0cea0f2c67f09e6019c19d41cf961e073a08fc221023d077e1c581d19f423e02072c1ff01ca13fa0e7c00d1436098a0e2c32f0e3503960ff80fb01ca13ea0dec5810b0a26a20d7c89314ce06b62c28f80834b22144dd419b883a28ec17a8bf7020207640d6897e830f062c0c341998b0e14c20cbc06d11d613fc0b7871a82fb14a42678e0b07f6064c311884302fa20240cc8003035e01dc47185db1c26060c7ca806d0a4212dc140857f045211f436686930e5a310420e403387161cac01988b7047a32e20bdc21f02e905e60a2813b13f6053209dc20b0bbe194209cc3c5199504d61048174825b1a4c67b4129828a0032027c31100890136311804d009d046600e898c820f367c1a941058c3a0b1436540c7829a098a019c4bd07161cac45b87f10066031a06dc12b06ad00f6084813b1f7900c62948bbb0816073a00dc71b0dea140a002c10711cd000e04085cf000a10740ae801b000600fc01180d300ee00c403584c31a1500c6002841d000600fc01180d300ee020433186650036196c01f80d300ee021400e8439154222ac45788b10fc6214c3ae80db041a187401e8059021204144a6817b11ce) (ReplayFast.packedGroup 6 0x2254537806f113e1d744498a671136282454f8873159615fc02d8695128a07241c2818b0182020c4b9858f014614c428a81490eca0122041c9d1059e06d43ad407983be251202dc68301e2187402c807e80930dac0f182bf009100ae008899d00720c4c01586eb1126299c5e98bdb0afe26441008a651c9a176c04a80148073020c008806300b6107401f8023097a161404080850282329c5228093117222dc45e81f5015620bc43988531a52139c107804b046e16ec1f280a5037e08ec01c405b8106107401f80810022008c031805b09721b6425f84bb098201ec03c80451baa15fc5e988b9117a2174429859c80f30214068808d014e163c2c88078811b0c440d5838d128a2edc45c836d10ba1f9203cc0d106220c5401c879300ca03d43d1405b810610740a0803f02060204008802300c60234283820100b601146ea857f043a2f4c52288b90596217403c8aad010d016e04280d10122016c053cbd3117222dc41787990fc6084438940918ffe2fc43cb885910561f7c556871280b716442c7857f062206ac167805b071a25144328bb7117210d41b6882f012205d202dc2cf05a2145401c879107ca03d402d8b448123093c11284e709d201b413280ba811b0214035811b00f6193c5ed8b19014e22e445b882f162e21cc6948d73009618ec20281bf01f9020e04186e680632b1c018867d14de17242ba808c8107020c4dd8895159629bc5638011133a27042e488f9062615d4051867d006202363b687ff05a2073427582eb1dad022e3f884e9011637da041c6e7012202344498a670e4622543f88a6f0022166c67780af132a26d425e869b010613a2057c091011a00445ea879d132d0246373808d1126299c0488bd31369024606385071126299c04680111aca02d45ea833d11da22744298d9b19de226c504889f112a22cc33d83150a2a0c4c3d38793012215d409b80f30ea202bc0f4861307ca0cd2063c89314ce02340088d65016a2f5419e889d10a62c5444a8a6f134633ec25d81f31a5202fe45987ff0912029c14c85c0816b31444cb4091996e2272046c5851aca02d42c8858f0afe0c4c37588951136224c4398a0914ce02344da8c350e4a07241c28f6d00e60dfc16b87bd103a00061008a631e36100427680010a4d023600883130b1e164406386eb113e1d744498a671136282444a8d65011a02fc4768090817f1bac4498a6718ca226c504889510e62b1c392838d00e60dfc3de87d1103a02fc31b408d86261bac44f875d112a0a2404640c78626265c4ca8bcf005618dc19686e9112a226c5708ac710e628241c6867d00e603840b340bf89da059c69c829680632e6401840b58b22163c2c589a313420d0c34a86e714c6225444d8893158e21cc5048a671e3625140e48c650bfa01cc0b387cb10021ef414b8d3909d902ce1d2806a8153089409a40a3981a335a048c5c714c62b2c5378ac70aea1c940e485fd0ede0eb466b8d290ee10236350869f0b221c842ba882304da1d42041cdf7084e07f2037caa911c1019e6ce80b5049e2a6a019c0810b9e000c042803280b72b1c53787ff127217d201bc2cd06ba378c5bc403585a2073449c85f2800303fc00040318cfa044a017c4bd19ad00ae5e789e11821006e25e8d28802b01fc06340118022006c0698011002a19e401b40158036004420e8003010205042e7801508720b341c581c318ca219445c80070f5610d423d8513069a150407d40158036004420e868305460c5c24e86df008a00540d5806b0236315c5ed401b803600442398c610d060a14475401b80221a0c01583fb18de0c5c24e86dd0036144c5718007005e0432015c0110d060c4c34783fb18de186c18b849d0dba1b7c2ed85dd0dd62254565827711d6144c388827b0122216c1ab82b11f4a0c1a00ac193031a210c448847480270b3c2ab40118022057400a8013010a00fc21c82cd0b8e1cf400584b302d6236c00180810afe01ac09884c3177e1ffc3d587a9065e20e442787ef10ea280c0ab8593003e053c34c85311b5e19f46578148803f04bc1c440138022002c0088013002a0c4c0ae84e302d6007a009c011002a0c4c0058d650dd22254565834b00260d7470a82cd02ba138c56587ff06062de417784cb099207843be874d0f12008437487d906ba227c3ae8292802735940ae86e9112a004c3ff84c302d6260a009c9890dd22254563867d113e1d7444e885311262c5444d8a090fe2057436c82cf05a21cf40b584b311b6260c2bf835b006a063c009828f078635b40da40218352028a00fc6eb112a2b2c1a5889d10a6224c58a89a1130e26d42c0801309860b345bc835d19c611bc17781bb1c3e18143c181dc802b2da4008401383522cca008c015002610740c28101131e26ec008889515962de400f802b03fd007e0808185131e0d74008889515960bbc061841d16f207841818ae3041a23e400f852909fe0e74119401f820206144c7835d0022225456582ef018610741818b79113e1d7444e885315c608344d4802b0f720d7411984ff0a6e25b40d58e590b7a0a4c1c3858907cd004e00a801f03fe133c0fd8e690025007e00a8021007e10e41c5803100b6161439388b9117e1f8c3ae88c71cb6007c043405b806214a4010801508720e2c01f823301ca13fc06180fb043e016c2bf872711721f8c4638c63010e)))) (q (q (ReplayFast.packedGroup 6 0x5438f803702d60d9201bc01119820c4c3758893002a002c0b5816319c62602019c6eb112a29bc0178ac7006639044ef82d1039a069a019c6d70dd622545658a6f00360c0c72085cb005300a422082f0803f0b3425e8085019e2fc43f788751056007c017814e8033160c0cc401580220054019803700c610742c28019007e01042c28bc7007210e2020c5d9097a19cc45c88b7105e1fc4273854307be10d42ff861d008100e62ec86730e461c9c349838500ba01e200cc4bd083a021400c84391a5e2f1a00cc585065a0b5c00c88b7117a00e40244019865a12f42c2859b067a1c9c02487f9109e371c2de85bb0bf60eac2448057003620ac00c83a903f101265378df900a100de1898033002a19cc00886eb112a29bc01b899d097a139c1ef804906261bac44a8a6f133a3a044b684bd09ce2d54065802f113a214c11b88f91136282454f8acb158e26ec00d880d07ca2de4033805194de12f427383e51c82209c0284067933a0c4c5aa80cb11f206f42c183a5036e25fa01bc01106261bac4498a6700660054339862d006e17642c28a8b0e460e14349805d00f200ec033407985ae04f4083405d8bb2062201bc3130dd6224c53385851516227442988950fe22b2c2cd8bc7006e26546e38bff0b7a07f40d483a7156e1e142e3805d0db2201c177405d8a8a04cc4ef40498bb2017201dc585097a2254449889d16fa29bc3f88a6710a602b42738543067a16641de883c806f224c533805a8067005401b80490066001c01d8438806701e403d80490bb219cc30e8059089617fc03f8189060207c41f881d3043e093c0a1871b00661b0c021c043032900ee0088015006e0124189807900f61bac44e885311262c545338895159629bc4c78fa11306106419e803a80f7080457f40798092176433981090276082c35386570602026422586b7149900ee4c080a311b23c5c4c1803b015a07cc202861b0a621454009844b029207640e04037802a004401b841d00c600fc024843907160b3456a804500f201ec18780870e4e171c45c83a5019d01ee024843906ba0b3420e838b0c5a1c9c2e388b9116e22fc41787e30f561fb43ae80a31dde0bb4260825880f300dc20e8015009210e41c5801100c62b54022857f023608046ea4037802a012431680110e0600dc47c899d1376263c3738895158e29bc565831315c604041818d1d06ba0bbc48e80cb0fca203c69483a506c900de00a8049002200dc1c58f6d071a0e3c46c898106261bac44a8a6f159600ae05185c70dd6224c533889b14122254563867b0aea00ac28a8751002607a42cb4037802a0124316807906261b9c44a889315961fb4533807b0722045c3e5803680f71b9c44f875d1126299c44a898711b209b4411857514d622cc0e4875080f300540248011130218b437388951126379456587ed14ce163c2c881c900e61f4401b40498ce605e4024822504120794201807e8093054416b8d9f09e60d4c1ab807f0732095400b806d043e093c09440338152098c127806c8057171c375889314ce225447e857513be1dbc2984015805602040088063083a021400a8585097a05046538033148a22dc45e806f0073214c11b40158056020420e801100c6005421c838b059a2b540228007074a01ea00ac02b01021074008802300c600e42f28141002a173c0358bdb097622e445b8b19105e21cc31d8a2b17b900ae0158011009201e44ce89c10dce12f444a8101110d01e63738049035e00aa033c6f71301012659f8049005600444ce84bd138223e416b832d00721a0c44a889b113a227c5378acb110e2824429875d09d2139c11b80c307be1d04167806f0626160c740896d0146019c147839480cf0ec41d781a100cd01be3f884bd0a86014421f80130f49019e47c81bd0b06019c4bf82bf057a1d42033c0ff0c3a0554191811f0c0d0126196802b0092278402dc5851516043c2cd8ab700a2213c44a8c590b79014625e8a6f011501260158011179e31aa015c02b138201244c48b7713c23ddc393857f00a2001a024c039002a0cb40158011132e270447680391346162c18986eb164a322c44a8893113a101c2028acb14ce214c19e841900b614c428a89790f96004c479824908461d42015c5cf005600e40248067002a263c189810115c60144375835d0c3a028444a8a0b058a081c565896d16f20c8c1154067809200ac4d48067009200ac4d488f900720c4c37588951136224c44e8a6f1596282458a8853014607cc0378b25080a016c4bf8c2f083214c428a801311e60524657876080b7186c341805900b601fc6558111032a184425a84a10d9a003416380e680df1bac4498b1503e622545658a6f0146226c504832d11f215fc2c6805b12fe30bc1ca89d1059e0b440da87511bfa0dac76280b080cf040418989d0809300ac01c804906261bac44a889b1126282453380151f0215fc028800712de311c07788d90b221c941c287e10392000643985310a2a20043dd876f18a60002028c20100721a0c30e80510dbe04242ff83f3079a074c127817480a3080401c868301d2187400a8e4d0dc6176c0a383ff082e050c12d815f0d9a0b1c62f806d044a1c6a00ac2011c9a0b5c53285db028e0534028801501420e5c744405180ce1c440284049805600e418986eb1126299c03c82d70dd6224c5338bd30dd6) (q (ReplayFast.packedGroup 6 0x225454a801b1636014a00cc2d70031006e00d86eb1126299c44a80090c3a0fec0388029008701dc5e98060805318741fd8071152a389c4ed81d10cb60b5c0b483fb00ba31bc0c180f90e461c9c3498385020a01f465880830699008603085cf008d006e004805d0c3a0fec29481c71012238c0c18e1300da0a04114847c803318743388aff00b2048a004c00900ae006401f80230016040c16d88ab11621d7442e800b00062ab40ae8057006a2e7c26484cb010a138c0148a3103c21df430287d90f060dbc48480210525003609182d700a200bc03d8e7706a601b40b9801b001a082c10f804280330174004805706de107401f80850032046c03585c7011622e445b88bf18062a543ae8be1005a123c298838d0d423bec602408b8b8e23f4459833d0116145436889db079e22ac0f08c03053e10143ba8013098e2e7a00cc05d0031022602b8e27071633bc3fc8e59012d0066004805706de107401f802309c60064196808d000602040a0808913b60f3c0dc8a250c9222ac45281e11806299c46b848d17a5023602b836f114e133c20e805711fa22cc04686d113b60f3c04388ab116207a4601875d11ae11143ea82c105263b7c0d58385008a023e16b8d2a811b107402b8085011615fc2c28051005e098c0b682510416087c03682df01c639da045c6670cd2196c45988fd067a1c8c2fd80c90a621a4c089802d027222c4256875d0d9d00b67228eb71996052200cc0570872006432e802c8023004407b400f8022003a00ec01100390226008809e80d300440344083802205c203fc011024101f6008833080f7004417c407980223cd203bc0111df901d60088f2280e70044724406f802201d2033c01119d5019600888f480c300444df405d802201f202bc01100ed0156008899a80a700444e340418022269a01cc01112f900de008898c805b171c1668e2706ce29b443388b7079e19ec5d288d70726078416c40198022171c03b808508720b34713836710ce22dc33d88d70726145403985310f0e1f4400c802d0e0e02f41e788ab114a09a43d587eb1572056c403402d86ce0b34334802d1996229476987310fd6056c4ac4019802201dc21c8367010a00640168707017a0f3c45580c503d221740fb402d8cd207ba00cc367059a033476940098022373c00880090016171c0ae86e9112a226c44f8ac7159628243ae8b07005a26fc019867d0db200641b681a9051e0bb41db81e703c200dc16040198022057437485c7001600cc44a8ac7137e19f444f875d1136282443987f1159604641ae8b79051e078400c877d041e197c10c402d952a0b6a004c01100461ba444a8ac7152a2c1c51480110dd2224c533889b1412235c2e3867b162a22545658ac70eae22cc298802d0012269c0208bdb098a131c01c8748805b1ba44498a671136282446b85c70cf622cc22287d50a62205428a889f0eba22545658ac700a601541b681a90526079c5568a5d05da19b400983bb0eb50026374889314ce226c50488d70b8e19ec45985310f0a227c3ae889515962b1c271800906d607a46ab806108560b4410a8b6280131ba44498a671136282446b85c70cf622cc2988785112a2b2c2718149081200b400480d500c900b6008896b0dd2224c533889b1412235c2e3867b0a621e1428a889d112a138c01686d9100e0494730829e805b052456387ff05a2004c0fb802d1776118c20083c880a3095c33a81e48093028410f816c808f004433d85150f760dfc40e89bf1c92329c2f340418b8e1ffc72082d10022271c47a89a70302167c3ba40398022171c47a82cf03c2019418182ed146217cc0b08202806f1df43ec40338022224c67181188057004447a898d1e760b341ae89e118ca33bc535808915260a1c1d88295092a1f54160805300ae3bbc548808e80530dd40f48e7280470044011807700c6003c00181030052057401a82f680530044011807700c62c6c455882f11fe01144528a6710ba003c0408003007e10745568bdb0166021a012c011083a01dc08d802500d5008e189801100461d5c4cd40238022373c00886eb112a2a54011815d001612f416d8c950ffe007401b40238dd622545658a9514de008c00886eb1126299c44a8acb14de23d44e381c9116600aa011ce450066293c014802280671bac44a86d70db200ca01bc011059a26345aa817f05d21c32014c6d50b9a172c6948028806b004416680ea80672b1c5378a950aea1ffc7228ccb006900c60088164805f051446f817880471bb444a85750dce225454a8e45158e17c45ae81130eda277c16881cd156a0cd200cc4c909961d2430a83c30032151a00fc2010142006e0bd82630296005a00ac3a5010d004600d801518c211cc0b9800b02ba00440b5827f02c6320a00dc01b0022018c00a815d005e213c11b883900160204011803f0b8e12f4042816b00d6046c0b18bed0b26011c0c7843901620b341ae801f05420a9a017c01b002a002c040815d002205ac0b180d7024d006e00a815d06261bac44a8a6f006e28fc25e889d10a6224c00d8237001612cc4da8d650afe338c0378886803700dc189801502ba1bac44a8a6f005e12f444e885315962d5411b8dbb09ce14f45bc803100360c0c019401b94de12f427383e5003600bc51f87f1002601243d288170b060272018ca6f005e28fc01840378022) (ReplayFast.packedGroup 4 0x1c0008057083a10e41b7800f163602040018141115a0b5c2e78b0d09fa288443b83850afe046c025863b040208d421a835100ce05d2000c0210036004403f80070dd6225444d8893113a28245338b1510a61d5c0328075007223f402d81c9116600ac00b806100e6173c4a28bd30fc20e142bf8000802f00bc10081510092005a008c01b003e015c20e806306de003c3a5800302820114586801114420e14047811a803f007c010cb6f00a5007e00d8029041a1bac44a889b112621cc5048a6700fe1d5c0e488b300421bac44a889314ce2c5444e8853039200ac196805b00ba002401781eb003d00ae47e8a6f008201dc03c806f1ae61c8c0568609017d007e375889314ce0cb402d801785ae054400f801700ce0e641a94029841a00a4375889511262a5453381ad005500a6106862d0dd6225454a8029007600ae58d802a8053015471389808037002400d8057083a00a4003843906de00f4035805f008500f616b8057099e00f457f8585013500a620e8057005210e40be806b00330064021c08100062c8c5ed402980ae389c45b80888037006c3ab80528037002400d86eb112a224c54a8a6700be2c6c021401b8036001c01480090dd2224c533805f189a0184653803d85ae133c53285190bb6051c01e80b680531d5c01b401b8dd6))) (q (ReplayFast.packedGroup 3 0x344c21c800d0102084c5ed400d914e171c00088b3067a1c9c57989310a6214541c283a9001a00b426188ab114a22bc3d587d310a6004c2a185bf086e1222004c0010006013c0018001061e0052001c3130003003c02b836f0002002c0018081006a05742e7800900d6130c73f4009800200240ae800f001600d400180810b9e015c1b7828312120044031400f8002002c0ae8009002e1bac00d8069001d006e0ae804100c2130c2e78032802f000400580090eae057437580610b9e00cc25e8055112a2b2c36c801d006e0d7417780118186064a007c8951596389c1a58989130616040ac4007804a018a000c01b0022) (q (ReplayFast.packedGroup 2 0xc3c01a8081010e0c442e780450bca0e940268026800b000c005815d0002008c6b2831300620c3c16d8035010e0c444558045000a39e403540038002000c02780090006046c035841d00ae0004006830f06de021c6898007003210e2006c009000600fc011811b00d61074042805700020c3c1b780870172) (ReplayFast.packedGroup 0 0x10006002c0ae80050626)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268368 : (runProg 6 (evenMask 217) (s2268368,get4 s2268368 0) p2268368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h115 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268368 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3629,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u51 Z911 51),Z1746,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1958,Z2788⟩,⟨⟨(R u91 Z512 91),Z3942,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u91 Z1365 91),(R Z2167 u122 122),(R Z3104 u122 122)⟩,⟨⟨(R u7 Z697 7),Z4079,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1530 u90 90) u96 96),(R u48 Z2383 48),Z3410⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R u65 Z33 65),(R u65 Z33 65)⟩,Z980,(R u100 Z1836 100),Z2688⟩,⟨⟨(R u1 Z376 1),Z3866,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),(R u71 Z1999 71),(R u51 Z2824 51)⟩,⟨⟨Z575,Z3970,Z575,Z575⟩,Z1395,(R Z2219 u123 123),Z3231⟩,⟨⟨Z739,Z4125,Z739,Z739⟩,(R u91 Z1578 91),Z2419,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3724,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,(R Z1874 u5 5),Z2729⟩,⟨⟨Z417,Z3895,Z417,Z417⟩,(R Z1186 u56 56),(R u57 Z2074 57),(R u120 Z2899 120)⟩,⟨⟨Z612,Z3996,Z612,Z612⟩,Z1456,Z2294,(R u120 Z3301 120)⟩,⟨⟨(R u1 Z811 1),Z4161,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1653 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3509⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3782,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1053 u69 69),(R u6 Z1912 6),Z2760⟩,⟨⟨Z469,Z3919,Z469,Z469⟩,(R u26 Z1270 26),Z2112,(R u121 Z2944 121)⟩,⟨⟨(R u6 Z650 6),Z4022,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1485 32),(R Z2326 u125 125),Z3351⟩,⟨(R u26 Z854 26),Z1698,(R u121 Z2532 121),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u91 Z935 91),(R Z1768 u36 36),(R u51 Z2606 51)⟩,⟨⟨Z315,Z3837,Z315,Z315⟩,(R u70 Z1103 70),(R u7 Z1968 7),(R u120 Z2793 120)⟩,⟨⟨Z522,Z3946,Z522,Z522⟩,(R (R u91 Z1373 91) u123 123),Z2181,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1537 32),(R u48 Z2387 48),Z3417⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3701,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z989,(R u100 Z1846 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u1 Z383 1),Z3875,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1146 71),(R u71 Z2004 71),(R u120 Z2840 120)⟩,⟨⟨Z579,Z3976,Z579,Z579⟩,Z1421,(R u100 Z2251 100),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4131,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1593 32),Z2424,Z3454⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3739,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1028 u5 5),Z1881,Z2738⟩,⟨⟨Z428,Z3899,Z428,Z428⟩,(R Z1210 u96 96),(R u57 Z2081 57),(R u120 Z2906 120)⟩,⟨⟨Z619,Z4002,Z619,Z619⟩,Z1462,(R (R Z2301 u46 46) u61 61),Z3319⟩,⟨(R u65 Z826 65),Z1661,(R u57 Z2493 57),Z3517⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3787,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),(R u6 Z1924 6),Z2771⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R u26 Z1275 26),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4029,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2361,Z3372⟩,⟨(R u26 Z863 26),(R Z1715 u36 36),Z2548,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u100 Z1826 100),(R (R u51 Z2617 51) u52 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3854,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1116 7),(R u7 Z1976 7),Z2804⟩,⟨⟨(R Z550 u44 44),Z3958,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u32 (R u26 Z1387 26) 32),(R (R Z2194 u44 44) u59 59),Z3200⟩,⟨⟨(R u71 Z721 71),Z4113,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,(R u48 Z2392 48),Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3712,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1002,(R u100 Z1850 100),Z2704⟩,⟨⟨(R u65 Z396 65),Z3879,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),(R (R Z2034 u36 36) u56 56),(R Z2858 u115 115)⟩,⟨⟨Z599,Z3980,Z599,Z599⟩,Z1434,(R u100 Z2258 100),Z3257⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4138,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 Z1610 32) u64 64),(R Z2430 u112 112),Z3483⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3760,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1035,Z1890,(R Z2747 u125 125)⟩,⟨⟨(R u26 Z437 26),Z3903,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u57 (R u26 Z1226 26) 57),(R u121 Z2096 121),(R u120 Z2910 120)⟩,⟨⟨(R Z628 u69 69),Z4010,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),Z2306,Z3327⟩,⟨(R u65 Z834 65),(R u65 Z1676 65),(R u57 (R u51 Z2502 51) 57),Z3524⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3801,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1074 6),(R u70 Z1941 70),(R u120 Z2780 120)⟩,⟨⟨(R Z495 u27 27),Z3933,(R Z495 u27 27),(R Z495 u27 27)⟩,(R (R u26 Z1293 26) u58 58),Z2152,Z3095⟩,⟨⟨(R u70 Z677 70),Z4037,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1496 32),Z2372,Z3378⟩,⟨Z884,(R u100 Z1722 100),(R (R Z2563 u52 52) u58 58),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z975 u52 52),(R u100 Z1831 100),(R u120 Z2684 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3861,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1124 7),(R u71 Z1991 71),(R u51 Z2819 51)⟩,⟨⟨Z560,Z3962,Z560,Z560⟩,(R u26 Z1391 26),Z2203,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4120,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1572 91),Z2396,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1006,Z1860,Z2713⟩,⟨⟨(R u65 Z405 65),Z3883,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,Z2064,(R u120 Z2891 120)⟩,⟨⟨(R Z606 u5 5),Z3988,(R Z606 u5 5),(R Z606 u5 5)⟩,(R Z1451 u61 61),Z2265,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4151,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1640,(R u48 Z2444 48),Z3491⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3775,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1043,(R Z1901 u69 69),(R Z2752 u125 125)⟩,⟨⟨Z451,Z3911,Z451,Z451⟩,(R u121 (R u91 Z1257 91) 121),(R u121 Z2104 121),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z635 6),Z4014,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1480 u125 125),Z2315,Z3335⟩,⟨Z845,(R u65 Z1684 65),(R u121 Z2519 121),Z3547⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3810,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1086 70),(R u70 Z1949 70),Z2784⟩,⟨⟨Z504,Z3937,Z504,Z504⟩,(R u91 Z1351 91),Z2161,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z688 7),Z4043,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1516,(R Z2378 u112 112),Z3385⟩,⟨(R Z897 u90 90),(R u100 Z1731 100),Z2570,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3632,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z919 u27 27),Z1757,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3830,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),(R u7 Z1962 7),(R u120 Z2790 120)⟩,⟨⟨Z513,Z3943,Z513,Z513⟩,(R (R u91 Z1370 91) u123 123),(R Z2168 u122 122),Z3158⟩,⟨⟨(R u7 Z700 7),Z4080,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1533 u90 90) u96 96),(R u48 Z2384 48),Z3412⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3692,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R u100 Z1837 100),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z377 1),Z3868,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R u71 Z2000 71),(R u120 Z2834 120)⟩,⟨⟨Z576,Z3973,Z576,Z576⟩,(R u91 Z1409 91),(R Z2220 u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4127,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u91 Z1579 91),Z2420,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,(R Z1875 u5 5),Z2730⟩,⟨⟨Z421,Z3896,Z421,Z421⟩,(R u120 Z1193 120),(R u57 Z2076 57),(R u120 Z2900 120)⟩,⟨⟨Z613,Z3997,Z613,Z613⟩,Z1457,(R (R Z2297 u46 46) u61 61),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z814,Z4165,Z814,Z814⟩,(R u1 Z1655 1),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3510⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3783,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1055 u69 69),(R u6 Z1915 6),Z2761⟩,⟨⟨(R Z471 u90 90),Z3920,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u26 Z1271 26),Z2117,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z656 u46 46),Z4023,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u26 Z1486 26),(R Z2327 u125 125),Z3352⟩,⟨(R u26 Z856 26),Z1699,(R Z2537 u115 115),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z947 u115 115),(R u100 Z1774 100),(R u51 Z2613 51)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3839,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,(R u7 Z1971 7),(R u120 Z2794 120)⟩,⟨⟨Z527,Z3951,Z527,Z527⟩,(R (R u91 Z1374 91) u123 123),Z2188,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u7 Z706 7),Z4087,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1538 32),(R u48 Z2388 48),Z3418⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z999,(R u100 Z1847 100),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z385 1),Z3876,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1148 71),Z2005,(R u120 Z2841 120)⟩,⟨⟨Z580,Z3977,Z580,Z580⟩,(R (R Z1427 u90 90) u96 96),Z2252,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4133,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1595 32),Z2425,Z3458⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1031,Z1883,Z2739⟩,⟨⟨(R u26 Z431 26),Z3900,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1216,(R u57 Z2083 57),(R u120 Z2907 120)⟩,⟨⟨Z622,Z4005,Z622,Z622⟩,Z1466,(R Z2302 u61 61),Z3320⟩,⟨(R u65 Z828 65),(R u65 Z1670 65),(R u57 Z2496 57),Z3519⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3789,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),(R u70 Z1935 70),(R Z2776 u56 56)⟩,⟨⟨Z478,Z3926,Z478,Z478⟩,(R u26 Z1277 26),(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4030,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u26 Z1492 26) 32),Z2362,Z3373⟩,⟨Z868,(R Z1716 u36 36),Z2551,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,Z962,(R u100 Z1827 100),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3858,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1118 7),(R u7 Z1977 7),Z2806⟩,⟨⟨(R Z551 u44 44),Z3959,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u32 (R u26 Z1388 26) 32),(R (R Z2195 u44 44) u59 59),Z3204⟩,⟨⟨(R u71 Z723 71),Z4114,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1550,Z2393,Z3427⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3713,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1003,(R u100 Z1851 100),Z2706⟩,⟨⟨(R u65 Z399 65),Z3880,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),(R u100 Z2038 100),(R u120 Z2886 120)⟩,⟨⟨(R Z601 u5 5),Z3981,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1436,Z2259,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z792,Z4139,Z792,Z792⟩,(R (R u32 Z1611 32) u64 64),(R Z2431 u112 112),Z3486⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3762,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1037,Z1892,(R Z2748 u125 125)⟩,⟨⟨(R u26 Z440 26),Z3904,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u57 Z1234 57),(R u121 Z2098 121),(R u120 Z2911 120)⟩,⟨⟨(R Z631 u69 69),Z4011,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1477 u125 125),Z2307,Z3328⟩,⟨(R u65 Z835 65),(R u65 Z1679 65),(R u57 (R u51 Z2503 51) 57),Z3534⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3803,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1076 6),(R u70 Z1944 70),(R u120 Z2781 120)⟩,⟨⟨(R Z499 u27 27),Z3934,(R Z499 u27 27),(R Z499 u27 27)⟩,(R (R u26 Z1294 26) u58 58),Z2154,Z3096⟩,⟨⟨(R u70 Z679 70),Z4038,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1497 32),Z2374,Z3380⟩,⟨(R Z892 u90 90),Z1725,(R (R Z2565 u52 52) u58 58),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z976 u52 52),(R u100 Z1832 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z368,Z3862,Z368,Z368⟩,(R u7 Z1126 7),(R u71 Z1993 71),Z2820⟩,⟨⟨Z563,Z3965,Z563,Z563⟩,(R u32 Z1392 32),Z2209,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4121,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u91 Z1573 91),Z2398,Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1008,Z1864,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z409 65),Z3884,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1164,(R u57 Z2067 57),(R u120 Z2892 120)⟩,⟨⟨Z607,Z3993,Z607,Z607⟩,(R Z1452 u61 61),(R u100 Z2269 100),Z3291⟩,⟨⟨(R u1 Z802 1),Z4152,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1644 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3501⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3776,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1045,(R Z1902 u69 69),Z2753⟩,⟨⟨Z454,Z3912,Z454,Z454⟩,(R u121 (R u91 Z1258 91) 121),(R u121 Z2106 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4015,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,Z2317,Z3337⟩,⟨(R u26 Z847 26),(R u65 Z1685 65),(R u121 Z2522 121),Z3548⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3811,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1089 70),(R u70 Z1950 70),Z2785⟩,⟨⟨(R u91 Z506 91),Z3938,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1354 91),(R Z2164 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z691 7),Z4045,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1517,(R Z2379 u112 112),Z3386⟩,⟨Z898,(R u100 Z1733 100),Z2573,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3633,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u91 Z926 91),(R u51 Z1760 51),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3833,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R u7 Z1965 7),(R u120 Z2791 120)⟩,⟨⟨(R u91 Z516 91),Z3944,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 Z1371 91) u123 123),(R Z2169 u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4081,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,(R u48 Z2385 48),Z3413⟩⟩,⟨⟨⟨Z35,Z3696,Z35,Z35⟩,Z986,(R u100 Z1839 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u1 Z379 1),Z3873,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u71 Z2002 71),(R u120 Z2835 120)⟩,⟨⟨Z577,Z3974,Z577,Z577⟩,(R u91 Z1410 91),(R Z2221 u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4129,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1584 u96 96),Z2421,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1025 u5 5),(R Z1876 u5 5),Z2732⟩,⟨⟨(R u26 Z424 26),Z3897,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u120 Z1196 120),(R u57 Z2078 57),(R u120 Z2902 120)⟩,⟨⟨Z616,Z3998,Z616,Z616⟩,Z1459,(R (R Z2299 u46 46) u61 61),Z3317⟩,⟨⟨(R u65 Z821 65),Z4166,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1656 1),Z2488,Z3512⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3784,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1057,(R u6 Z1918 6),Z2762⟩,⟨⟨(R Z472 u90 90),Z3921,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u26 Z1272 26),Z2126,Z3052⟩,⟨⟨(R u70 Z664 70),Z4025,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1487 26),(R Z2328 u125 125),Z3353⟩,⟨Z858,Z1701,Z2541,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,Z951,(R u100 Z1777 100),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3840,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,(R u7 Z1973 7),Z2796⟩,⟨⟨Z528,Z3952,Z528,Z528⟩,Z1375,(R (R Z2191 u44 44) u59 59),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4088,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1543 32),(R u48 Z2389 48),Z3422⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1000,(R u100 Z1848 100),Z2700⟩,⟨⟨(R u1 Z386 1),Z3877,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),Z2011,Z2846⟩,⟨⟨Z590,Z3978,Z590,Z590⟩,Z1428,Z2253,Z3245⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4135,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1601 32),Z2427,Z3477⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3758,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1032,Z1884,Z2742⟩,⟨⟨(R u26 Z433 26),Z3901,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u57 (R u26 Z1223 26) 57),Z2086,(R u120 Z2908 120)⟩,⟨⟨Z625,Z4006,Z625,Z625⟩,Z1468,Z2303,Z3321⟩,⟨(R u65 Z830 65),(R u65 Z1673 65),(R u57 Z2497 57),Z3521⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3791,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),(R u70 Z1938 70),(R Z2777 u56 56)⟩,⟨⟨Z481,Z3929,Z481,Z481⟩,(R (R u26 Z1291 26) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z674 70),Z4031,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 (R u26 Z1493 26) 32),Z2363,Z3375⟩,⟨Z875,(R u100 Z1720 100),Z2560,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,Z963,(R u100 Z1828 100),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3859,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1120 7),(R u7 Z1978 7),(R u51 Z2817 51)⟩,⟨⟨(R Z552 u44 44),Z3960,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u26 Z1389 26),(R Z2196 u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4116,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1560 u27 27),Z2394,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3715,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1004,Z1852,Z2710⟩,⟨⟨(R u65 Z402 65),Z3881,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1156 71),(R u120 (R u100 Z2043 100) 120),(R u120 Z2887 120)⟩,⟨⟨(R Z602 u5 5),Z3982,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1440,(R u100 Z2263 100),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4148,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1612 32) u64 64),(R Z2432 u112 112),Z3488⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3763,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1039,Z1895,(R Z2750 u125 125)⟩,⟨⟨Z443,Z3905,Z443,Z443⟩,(R u57 Z1235 57),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨(R Z632 u69 69),Z4012,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1478 u125 125),Z2309,Z3331⟩,⟨(R u65 Z837 65),(R u65 Z1681 65),(R u57 Z2505 57),Z3545⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3805,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1077 6),(R u70 Z1946 70),(R u120 Z2782 120)⟩,⟨⟨(R Z500 u27 27),Z3935,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R u26 Z1295 26) u58 58),Z2156,Z3097⟩,⟨⟨Z682,Z4039,Z682,Z682⟩,(R u26 Z1499 26),(R Z2376 u112 112),Z3382⟩,⟨(R Z895 u90 90),Z1727,(R Z2566 u58 58),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z977 u52 52),(R u100 Z1833 100),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z370 1),Z3863,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u71 Z1994 71),Z2821⟩,⟨⟨Z569,Z3966,Z569,Z569⟩,(R u32 Z1393 32),Z2214,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z732 71),Z4122,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1575,Z2399,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3721,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1013,Z1866,(R Z2722 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3885,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1168 32),(R u57 Z2070 57),(R u120 Z2893 120)⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,(R Z1453 u61 61),(R Z2272 u112 112),(R u120 Z3292 120)⟩,⟨⟨(R u1 Z804 1),Z4159,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1647 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3505⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3778,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1048,Z1905,Z2758⟩,⟨⟨Z460,Z3917,Z460,Z460⟩,(R u121 Z1260 121),(R u121 Z2107 121),(R u121 Z2942 121)⟩,⟨⟨(R u6 Z644 6),Z4018,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2323 u125 125),Z3339⟩,⟨Z849,Z1687,(R u121 Z2523 121),Z3550⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3816,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1091 70),(R u70 Z1951 70),Z2786⟩,⟨⟨Z507,Z3940,Z507,Z507⟩,(R u91 Z1360 91),Z2165,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z4046,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1528 u90 90) u96 96),(R Z2381 u112 112),Z3388⟩,⟨(R u51 Z902 51),Z1736,Z2586,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u91 Z929 91),(R u51 Z1763 51),(R Z2593 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3835,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),(R u7 Z1967 7),(R u120 Z2792 120)⟩,⟨⟨(R u91 Z519 91),Z3945,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 Z1372 91) u123 123),Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4083,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1536 32),(R u48 Z2386 48),Z3415⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3699,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z988,(R u100 Z1841 100),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z382 1),Z3874,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1144 71),(R u71 Z2003 71),(R u120 Z2836 120)⟩,⟨⟨Z578,Z3975,Z578,Z578⟩,(R u91 Z1411 91),(R Z2222 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u32 Z751 32),Z4130,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1590 32),Z2422,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),Z1880,Z2733⟩,⟨⟨Z425,Z3898,Z425,Z425⟩,(R u120 Z1202 120),(R u57 Z2080 57),(R u120 Z2903 120)⟩,⟨⟨Z618,Z4001,Z618,Z618⟩,Z1460,(R (R Z2300 u46 46) u61 61),Z3318⟩,⟨⟨(R u65 Z824 65),Z4167,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1659 1),(R u57 (R u51 Z2490 51) 57),Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3786,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),(R u6 Z1921 6),Z2770⟩,⟨⟨(R Z473 u90 90),Z3922,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u26 Z1274 26),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4027,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1488 26),Z2360,Z3359⟩,⟨(R u26 Z860 26),Z1710,Z2547,Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R Z1798 u115 115),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3841,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1113 7),(R u7 Z1974 7),Z2797⟩,⟨⟨(R Z549 u44 44),Z3957,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u32 (R u26 Z1386 26) 32),(R (R Z2193 u44 44) u59 59),Z3198⟩,⟨⟨(R u71 Z720 71),Z4089,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1544 32),(R u48 Z2390 48),Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3710,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1001,(R u100 Z1849 100),Z2703⟩,⟨⟨Z391,Z3878,Z391,Z391⟩,(R u71 Z1152 71),(R u48 Z2013 48),Z2847⟩,⟨⟨Z596,Z3979,Z596,Z596⟩,Z1431,(R u100 Z2257 100),Z3247⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4137,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1609 32) u64 64),(R Z2429 u112 112),Z3479⟩⟩,⟨⟨⟨Z188,Z3759,Z188,Z188⟩,Z1034,Z1886,Z2745⟩,⟨⟨Z434,Z3902,Z434,Z434⟩,(R u57 (R u26 Z1225 26) 57),(R u121 Z2093 121),(R u120 Z2909 120)⟩,⟨⟨(R Z627 u69 69),Z4009,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,Z2304,Z3323⟩,⟨(R u65 Z832 65),(R u65 Z1675 65),(R u57 (R u51 Z2499 51) 57),Z3522⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3792,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1073 6),(R u70 Z1940 70),(R Z2779 u56 56)⟩,⟨⟨Z487,Z3930,Z487,Z487⟩,(R (R u26 Z1292 26) u58 58),Z2148,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 (R u26 Z1494 26) 32),Z2365,Z3376⟩,⟨Z878,(R u100 Z1721 100),(R (R Z2562 u52 52) u58 58),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z973 u52 52),(R u100 Z1830 100),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3860,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1122 7),(R u71 Z1988 71),(R u51 Z2818 51)⟩,⟨⟨(R Z553 u44 44),Z3961,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1390 26),Z2200,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4118,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1571 91),Z2395,Z3433⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,Z1005,Z1857,Z2712⟩,⟨⟨(R u65 Z403 65),Z3882,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1158,(R u120 (R u100 Z2049 100) 120),(R u120 Z2890 120)⟩,⟨⟨(R Z604 u5 5),Z3987,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1450 u61 61),(R u100 Z2264 100),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4150,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1613 32) u64 64),(R Z2433 u112 112),Z3489⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3764,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1041,(R Z1900 u69 69),(R Z2751 u125 125)⟩,⟨⟨Z448,Z3906,Z448,Z448⟩,(R u121 (R u91 Z1255 91) 121),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨Z633,Z4013,Z633,Z633⟩,(R Z1479 u125 125),Z2311,Z3333⟩,⟨Z840,(R u65 Z1682 65),(R u57 Z2506 57),Z3546⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3806,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1079,(R u70 Z1947 70),(R u120 Z2783 120)⟩,⟨⟨(R u91 Z503 91),Z3936,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1349 91),Z2158,Z3098⟩,⟨⟨Z686,Z4041,Z686,Z686⟩,(R u26 Z1500 26),(R Z2377 u112 112),Z3384⟩,⟨(R Z896 u90 90),(R u100 Z1730 100),(R (R Z2567 u52 52) u58 58),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,Z979,(R u100 Z1835 100),(R u100 Z2687 100)⟩,⟨⟨(R u1 Z373 1),Z3864,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u71 Z1997 71),(R u51 Z2823 51)⟩,⟨⟨Z574,Z3969,Z574,Z574⟩,(R u32 Z1394 32),(R Z2217 u123 123),Z3211⟩,⟨⟨Z735,Z4123,Z735,Z735⟩,Z1576,Z2401,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3722,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1017,Z1869,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z412 65),Z3886,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1174 32),(R u57 Z2072 57),(R u120 Z2896 120)⟩,⟨⟨Z610,Z3995,Z610,Z610⟩,(R Z1454 u61 61),Z2276,(R u120 Z3295 120)⟩,⟨⟨(R u1 Z809 1),Z4160,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1650 1),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3508⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3780,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1051 u69 69),(R u6 Z1909 6),Z2759⟩,⟨⟨(R Z468 u90 90),Z3918,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u121 Z1261 121),(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨(R u6 Z647 6),Z4021,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1484 32),(R Z2325 u125 125),Z3341⟩,⟨Z852,Z1693,(R u121 Z2531 121),Z3563⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3817,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1093 70),Z1952,Z2787⟩,⟨⟨(R u91 Z510 91),Z3941,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1362 91),(R Z2166 u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z4047,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1529 u90 90) u96 96),Z2382,Z3390⟩,⟨(R u51 Z905 51),Z1744,(R Z2588 u122 122),Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268368 ok2268368)
