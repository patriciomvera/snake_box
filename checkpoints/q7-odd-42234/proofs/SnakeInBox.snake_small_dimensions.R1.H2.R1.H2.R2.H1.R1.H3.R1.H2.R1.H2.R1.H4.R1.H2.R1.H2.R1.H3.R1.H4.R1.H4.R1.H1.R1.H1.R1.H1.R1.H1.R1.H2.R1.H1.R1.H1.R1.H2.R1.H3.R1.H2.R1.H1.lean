import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2470043 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16175177933) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 3178845) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911276715) (lf 128658296356966) (lf 105015911276715) (lf 105015911276715)) (lf 1531270608053633044)) (node (node (lf 385055) (lf 17181909208) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 1187845) (lf 92919941079177) (lf 92919941079177)) (lf 12819325087) (lf 122610379350171)) (node (node (lf 6641530511650192507012) (lf 3244301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 16644104312) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 6376087583)) (node (node (lf 981871590655615122) (lf 3473717) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 117659824472116) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 6913024039))) (node (node (node (lf 1597603) (lf 7449960495) (lf 1597603) (lf 1597603)) (node (lf 6644129827) (lf 3408231) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 1761367)) (node (node (lf 270353) (lf 139104127525053) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 14228168788) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389089) (lf 53332555816989)) (node (node (lf 118208171532435) (lf 3211543) (lf 118208171532435) (lf 118208171532435)) (node (lf 91882494649641645491191824) (lf 14228267092) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 44535120453701) (lf 1843297)) (node (node (lf 12684861595) (lf 3309887) (lf 12684861595) (lf 12684861595)) (node (lf 35737953542185) (lf 131953878499386) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 6912811049))) (node (node (node (lf 1122439) (lf 1974385) (lf 1122439) (lf 1122439)) (node (lf 11611185315) (lf 3441009) (lf 11611185315) (lf 11611185315)) (lf 103916399665309) (lf 999917878962176198)) (node (node (lf 82814444134824463330082835) (lf 141304224686305) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288703013) (lf 16912523388) (lf 3288703013) (lf 3288703013)) (lf 9445602264933327044768) (lf 139103322218715)) (node (node (lf 101715094462613) (lf 3490077) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 16912621692) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 141302345490649)) (node (node (lf 6375596059) (lf 3227975) (lf 6375596059) (lf 6375596059)) (node (lf 12953526425) (lf 15033172040) (lf 12953526425) (lf 12953526425)) (lf 123709085573325) (lf 13355938164705535475786))) (node (node (node (lf 630829) (lf 141303419117745) (lf 630829) (lf 630829)) (node (lf 127005338443943) (lf 3506553) (lf 127005338443943) (lf 127005338443943)) (lf 9298023808193998979228) (lf 1008925627905638552)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 1105992) (lf 15906349229) (lf 15906349229)) (lf 14161600707) (lf 9298167940976811344028)) (node (node (lf 50031738740763) (lf 3408169) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 102265856147496) (lf 33538930286613) (lf 33538930286613)) (lf 7315497035) (lf 9445746396616225063072)) (node (node (lf 35736342749209) (lf 3391829) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (lf 14430150867) (lf 68726792478797)))) (node (node (node (node (lf 286727) (lf 16980484301) (lf 286727) (lf 286727)) (node (lf 8264866511433774596240) (lf 3277151) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844221082) (lf 131957099724906) (lf 855787295844221082) (lf 855787295844221082)) (lf 119311307530437)) (node (node (lf 1302673) (lf 140754200232120) (lf 1302673) (lf 1302673)) (node (lf 792726454291169416) (lf 10201636888) (lf 792726454291169416) (lf 792726454291169416)) (lf 35738356260913) (lf 122610245066955)) (node (node (lf 7822230220957885309060) (lf 3162383) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 10201735192) (lf 12819226791) (lf 12819226791)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 1946378261) (lf 3211577) (lf 1946378261) (lf 1946378261)) (node (lf 12819308695) (lf 128654940913716) (lf 12819308695) (lf 12819308695)) (lf 5436465223) (lf 13208364209366475784230))) (node (node (node (lf 172037) (lf 132507192090855) (lf 172037) (lf 172037)) (node (lf 12013838499) (lf 3359083) (lf 12013838499) (lf 12013838499)) (lf 68723839311925) (lf 1540282755446358086)) (node (node (lf 1319057) (lf 139104060407996) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 14630821978) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 1253401) (lf 3375385) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 14630920282) (lf 132503030849705) (lf 132503030849705)) (lf 44535120437257) (lf 53332555735073)) (node (node (lf 14832378013) (lf 3440961) (lf 14832378013) (lf 14832378013)) (node (lf 66524279119913) (lf 116561118134336) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 8120770601))) (node (node (node (lf 40134926082057) (lf 7584211025) (lf 40134926082057) (lf 40134926082057)) (node (lf 12148088997) (lf 3359091) (lf 12148088997) (lf 12148088997)) (lf 106115557138605) (lf 999917328870719638)) (node (node (lf 14161191059) (lf 141303956250817) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 1187975) (lf 7315234853) (lf 7315234853)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 101715631349909) (lf 3277089) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 105563317338136) (lf 12550840499) (lf 12550840499)) (lf 129206375243971) (lf 123709890961617)) (node (node (lf 10805829787) (lf 3424585) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 16643981384) (lf 16711622809) (lf 16711622809)) (lf 1080978823360118928) (lf 131407546245323))) (node (node (node (lf 1679505) (lf 9445818464107209818288) (lf 1679505) (lf 1679505)) (node (lf 15503515811) (lf 3375485) (lf 15503515811) (lf 15503515811)) (lf 4362592315) (lf 1794139)) (node (node (lf 83418980732527781374738436) (lf 3326211) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 14362402902) (lf 3288719399) (lf 3288719399)) (lf 46734143692867) (lf 1826911)) (node (node (lf 10404369013426501148690) (lf 3162411) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11363446580124630417428) (lf 117659019165736) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755205) (lf 7181459523)) (node (node (lf 53328528777241) (lf 3539285) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064487963) (lf 138552827412566) (lf 33539064487963) (lf 33539064487963)) (lf 14698602707) (lf 13429734148749316948012)))) (node (node (node (node (lf 548899) (lf 62129856929895) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 3408225) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 138554572243056) (lf 1548349) (lf 1548349)) (lf 121510599237781)) (node (node (lf 1433735) (lf 208915598770236) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 12080685108) (lf 1400875) (lf 1400875)) (lf 35738221944865) (lf 999920078253867162)) (node (node (lf 10256524826167014998022) (lf 3293455) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1450033) (lf 12080783412) (lf 1450033) (lf 1450033)) (lf 98531217821735768159698950) (lf 123710025162911)) (node (node (lf 4093911069) (lf 3440955) (lf 4093911069) (lf 4093911069)) (node (lf 12013854871) (lf 105565599039546) (lf 12013854871) (lf 12013854871)) (lf 7449731147) (lf 15503769766))) (node (node (node (lf 1220741) (lf 132507192058031) (lf 1220741) (lf 1220741)) (node (lf 801734203301724323) (lf 3178861) (lf 801734203301724323) (lf 801734203301724323)) (lf 68723570810909) (lf 12617996332616565440534)) (node (node (lf 1543675923) (lf 901182) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 15436128358) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 53332555767837)) (node (node (lf 18143619751945) (lf 3490073) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607917) (lf 15436226662) (lf 132504104607917) (lf 132504104607917)) (lf 58829040083011) (lf 12986944728738600452128)) (node (node (lf 8117414157133615939732) (lf 3391811) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524816023577) (lf 126456722931776) (lf 66524816023577) (lf 66524816023577)) (lf 53331750412361) (lf 61030211084363))) (node (node (node (lf 237585) (lf 141303419363565) (lf 237585) (lf 237585)) (node (lf 56627600613411) (lf 3506547) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 136904298930391)) (node (node (lf 12013756563) (lf 1157563659344281792) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 11275395112) (lf 11611234469) (lf 11611234469)) (lf 5570617411) (lf 139103322218709)) (node (node (lf 7969714099905612644488) (lf 3195173) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466531) (lf 119856968712216) (lf 1466531) (lf 1466531)) (lf 129207314800843) (lf 141302345474209)) (node (node (lf 10671579287) (lf 3195211) (lf 10671579287) (lf 10671579287)) (node (lf 101716973658265) (lf 123159530176596) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 130857723322538))) (node (node (node (lf 1679533) (lf 811059) (lf 1679533) (lf 1679533)) (node (lf 3288670247) (lf 3473789) (lf 3288670247) (lf 3288670247)) (lf 4228341791) (lf 51133398278171)) (node (node (lf 117108257235091) (lf 3482023) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 15033491552) (lf 4228243499) (lf 4228243499)) (lf 11953868503918561476612) (lf 6510338135)) (node (node (lf 102814874558611) (lf 3309867) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 128654135607336) (lf 103915996995733) (lf 103915996995733)) (lf 13758980293) (lf 1933508)) (node (node (lf 87046200935750735069642768) (lf 3473751) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584834534455804051482) (lf 131956025983066) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 14698569875) (lf 132507057873101)))) (node (node (node (node (lf 1335431) (lf 7584210991) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 3195235) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 990910679573217428)) (node (node (lf 1695919) (lf 1711436585126035516) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 12885991488) (lf 58827831861283) (lf 58827831861283)) (lf 11806208974138999439392) (lf 1810525)) (node (node (lf 10671562903) (lf 3195157) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446957) (lf 12886089792) (lf 62126769446957) (lf 62126769446957)) (lf 127008023109831) (lf 1008928926708973726)) (node (node (lf 6241624093) (lf 3277117) (lf 6241624093) (lf 6241624093)) (node (lf 101167016493206) (lf 119859250413626) (lf 101167016493206) (lf 101167016493206)) (lf 14027448523) (lf 7584145481))) (node (node (node (lf 73735) (lf 1080995317913796782) (lf 73735) (lf 73735)) (node (lf 10773096719422698307588) (lf 3285391) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115557187757) (lf 122610110881943)) (node (node (lf 1812127763) (lf 7382745150) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 16107217008) (lf 3288703019) (lf 3288703019)) (lf 7121298999747529801888) (lf 68725718556701)) (node (node (lf 10330428900450345598984) (lf 3244315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827497320592) (lf 16107315312) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 123710025212113)) (node (node (lf 4228128799) (lf 3195205) (lf 4228128799) (lf 4228128799)) (node (lf 12416622761) (lf 138551351017536) (lf 12416622761) (lf 12416622761)) (lf 62128917192777) (lf 59930564976683))) (node (node (node (lf 368645) (lf 141303419363505) (lf 368645) (lf 368645)) (node (lf 96218610196643) (lf 3408249) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697964) (lf 123709622493337)) (node (node (lf 29138736029715) (lf 3162371) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 12483354682) (lf 12685025453) (lf 12685025453)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 7969822190145161560200) (lf 3211559) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (lf 1053962173398221003) (lf 8302034753247350751392)) (node (node (lf 14966579351) (lf 3342673) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 136353669906516) (lf 136902151184553) (lf 136902151184553)) (lf 5839151123) (lf 1941613))) (node (node (node (lf 647185) (lf 1720498) (lf 647185) (lf 647185)) (node (lf 3825606697) (lf 57349) (lf 3825606697) (lf 3825606697)) (lf 106115691405471) (lf 12765570287955625000986)) (node (node (lf 99516339658901) (lf 3178761) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 15704580202) (lf 7449600047) (lf 7449600047)) (lf 954875284410613892) (lf 52232909938767)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571364) (lf 102266661453876) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 15839297700)) (node (node (lf 123705863954589) (lf 3391835) (lf 123705863954589) (lf 123705863954589)) (node (lf 105016045559979) (lf 128657893703776) (lf 105016045559979) (lf 105016045559979)) (lf 46734814781461) (lf 15906726061))))) (node (node (node (node (node (lf 286725) (lf 16175177901) (lf 286725) (lf 286725)) (node (lf 123708011454621) (lf 3195229) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276699) (lf 131956831289446) (lf 105015911276699) (lf 105015911276699)) (lf 12544200348022960848916)) (node (node (lf 647199) (lf 17181909176) (lf 647199) (lf 647199)) (node (lf 101716705222821) (lf 1089553) (lf 101716705222821) (lf 101716705222821)) (lf 864796144299262110) (lf 121510733439179)) (node (node (lf 7822122132367603810436) (lf 3260685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 16912449543) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 6376054863)) (node (node (lf 981886983952629915) (lf 3506485) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416606375) (lf 119858847760436) (lf 12416606375) (lf 12416606375)) (lf 8707854109071898132676) (lf 7449927751))) (node (node (node (lf 873787397950718084) (lf 7449927759) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87650737709102135901454371) (lf 3424615) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860061) (lf 52232641470535)) (node (node (lf 401425) (lf 140754468831452) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 14362001413) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744825) (lf 51133398294605)) (node (node (lf 14429642899) (lf 3227927) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783085) (lf 14362001425) (lf 106114751783085) (lf 106114751783085)) (lf 4899528773) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (node (lf 35737953542169) (lf 136351925076026) (lf 35737953542169) (lf 35737953542169)) (lf 14966972619) (lf 8121098313))) (node (node (node (lf 1237127) (lf 7584211053) (lf 1237127) (lf 1237127)) (node (lf 12148056227) (lf 3457393) (lf 12148056227) (lf 12148056227)) (lf 139100906021045) (lf 999917878962176150)) (node (node (lf 10134659219) (lf 141304224686273) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 139271) (lf 4094042157) (lf 4094042157)) (lf 9445602263833815416992) (lf 123709890977949)) (node (node (lf 119307280507029) (lf 3522845) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 92369177608216) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 123710025179297)) (node (node (lf 4228112407) (lf 3342663) (lf 4228112407) (lf 4228112407)) (node (lf 16711688377) (lf 15435874376) (lf 16711688377) (lf 16711688377)) (lf 132506252353743) (lf 13355938164705535475754))) (node (node (node (lf 9887797121271134814212) (lf 1153054011731837136) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15503532199) (lf 3539321) (lf 15503532199) (lf 15503532199)) (lf 1564735) (lf 1117012018962530456)) (node (node (lf 46732801155093) (lf 3252619) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 14227767303) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161633475) (lf 9298167940976811278492)) (node (node (lf 50031738707987) (lf 3424553) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661720085) (lf 105564391079976) (lf 33538661720085) (lf 33538661720085)) (lf 5436448837) (lf 7181492323)) (node (node (lf 53328528793625) (lf 3424597) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638710399027) (lf 128657222615126) (lf 34638710399027) (lf 34638710399027)) (lf 14698586323) (lf 68726792478765)))) (node (node (node (node (lf 548871) (lf 16980484269) (lf 548871) (lf 548871)) (node (lf 8265006124671624773776) (lf 3318163) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844155546) (lf 136355146301546) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330785989)) (node (node (lf 1433745) (lf 2072701) (lf 1433745) (lf 1433745)) (node (lf 828755251310133384) (lf 11274616837) (lf 828755251310133384) (lf 828755251310133384)) (lf 35738356260897) (lf 122610245066907)) (node (node (lf 1237015) (lf 3211535) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 11274616849) (lf 16040452263) (lf 16040452263)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 4093878299) (lf 3227961) (lf 4093878299) (lf 4093878299)) (node (lf 12416508055) (lf 131953475846196) (lf 12416508055) (lf 12416508055)) (lf 6376005711) (lf 131407143297191))) (node (node (node (lf 303109) (lf 132507192090831) (lf 303109) (lf 303109)) (node (lf 11476983971) (lf 3391851) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 1540282755446358038)) (node (node (lf 1450129) (lf 1153060608667254972) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 15033171973) (lf 129204361715875) (lf 129204361715875)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 3408153) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 15033171985) (lf 132504104607919) (lf 132504104607919)) (lf 12101424440460528091144) (lf 1585320401457348688)) (node (node (lf 12684861589) (lf 3506497) (lf 12684861589) (lf 12684861589)) (node (lf 66524279119897) (lf 117660629778496) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 1621361844068073544))) (node (node (node (lf 79791760533807327459983364) (lf 7584210993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148121765) (lf 3391859) (lf 12148121765) (lf 12148121765)) (lf 106115557138589) (lf 123709622509781)) (node (node (lf 10403111059) (lf 141303956119745) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 10200743943) (lf 7315365933) (lf 7315365933)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 119307280490633) (lf 3359011) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170915) (lf 10201137176) (lf 12148170915) (lf 12148170915)) (lf 129207314784459) (lf 141302345474265)) (node (node (lf 10805829783) (lf 3457353) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703145) (lf 16912449608) (lf 106115288703145) (lf 106115288703145)) (lf 1728595) (lf 131407546245291))) (node (node (node (lf 1417349) (lf 1153054011731607728) (lf 1417349) (lf 1417349)) (node (lf 15503581351) (lf 3391869) (lf 15503581351) (lf 15503581351)) (lf 4362592303) (lf 52233044189259)) (node (node (lf 83418980840616371454885892) (lf 3350935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 14630469639) (lf 4228259887) (lf 4228259887)) (lf 46734412128323) (lf 53332690034775)) (node (node (lf 87421711769747) (lf 3195179) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464594523139899412) (lf 119858042454056) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7315497029) (lf 7181459491)) (node (node (lf 53330676293661) (lf 3359063) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576115739) (lf 123159932829786) (lf 34638576115739) (lf 34638576115739)) (lf 14430134467) (lf 13429788193594314162220)))) (node (node (node (node (lf 9518817198302440767492) (lf 7584211051) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 2617548835) (lf 3440993) (lf 2617548835) (lf 2617548835)) (node (lf 35738222026805) (lf 138555109113976) (lf 35738222026805) (lf 35738222026805)) (lf 119311307415701)) (node (node (lf 1695879) (lf 208915598639164) (lf 1695879) (lf 1695879)) (node (lf 32438613270563) (lf 12482723845) (lf 32438613270563) (lf 32438613270563)) (lf 11806208975238779568176) (lf 999920078253801626)) (node (node (lf 10256777031044682629126) (lf 3326223) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35737416622121) (lf 12482723857) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 6241394717) (lf 3506491) (lf 6241394717) (lf 6241394717)) (node (lf 12819161239) (lf 12482838586) (lf 12819161239) (lf 12819161239)) (lf 6375989319) (lf 130857387475110))) (node (node (node (lf 1351813) (lf 131407411994831) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 3195245) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 119311441748167)) (node (node (lf 1812111379) (lf 770110) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 15704342533) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 68725987057741)) (node (node (lf 10330320810210796666888) (lf 3522841) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132504104607913) (lf 15704342545) (lf 132504104607913) (lf 132504104607913)) (lf 58829979623499) (lf 1585320401457250336)) (node (node (lf 1302559) (lf 3424579) (lf 1302559) (lf 1302559)) (node (lf 66524279021593) (lf 128655746220096) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192783) (lf 61030211084331))) (node (node (node (lf 368657) (lf 132507192107217) (lf 368657) (lf 368657)) (node (lf 10846892702916925472774) (lf 3539315) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 139100905971885) (lf 123709622509721)) (node (node (lf 14161240211) (lf 1157563659344150720) (lf 14161240211) (lf 14161240211)) (node (lf 12684992683) (lf 12080021511) (lf 12684992683) (lf 12684992683)) (lf 6644359235) (lf 123709890928797)) (node (node (lf 7969822190145161576596) (lf 3227941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466515) (lf 123155503644696) (lf 1466515) (lf 1466515)) (lf 129207314768067) (lf 141302345441489)) (node (node (lf 12819095707) (lf 3260747) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280873) (lf 126458065109076) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 1071986469458493610))) (node (node (node (lf 918828892453732484) (lf 679987) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288670245) (lf 3506557) (lf 3288670245) (lf 3288670245)) (lf 11732417495893935505438) (lf 52232909905995)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 15435874311) (lf 7449468971) (lf 7449468971)) (lf 13758931139) (lf 53332690001951)) (node (node (lf 120407060603027) (lf 3457325) (lf 120407060603027) (lf 120407060603027)) (node (lf 103916265447589) (lf 131952670539816) (lf 103916265447589) (lf 103916265447589)) (lf 14832738507) (lf 1933476)) (node (node (lf 87046201075363972919820304) (lf 3490135) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584834534455803985946) (lf 136354072559706) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8043744303020015894674) (lf 132507057873069)))) (node (node (node (node (lf 1597575) (lf 7449960551) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 3228003) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 972894631594852500)) (node (node (lf 927837191354318982) (lf 141304224653533) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994520702001000833058) (lf 589829) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 53332555817045)) (node (node (lf 118208171548823) (lf 3227925) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446953) (lf 589841) (lf 62126769446953) (lf 62126769446953)) (lf 963883583311200390) (lf 1008928926708908190)) (node (node (lf 85837127663781805736280084) (lf 3162431) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 104465954029718) (lf 123157785346106) (lf 104465954029718) (lf 104465954029718)) (lf 14027448519) (lf 7584145449))) (node (node (node (lf 188423) (lf 1080995317913600174) (lf 188423) (lf 188423)) (node (lf 95119098552483) (lf 3309935) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 122609976631447)) (node (node (lf 3422740499) (lf 141304224751857) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 16643981317) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595545776) (lf 105180088500219139439820828)) (node (node (lf 10330428900450345582600) (lf 3277083) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1466419) (lf 16643981329) (lf 1466419) (lf 1466419)) (lf 12175256455500821782594) (lf 141302345490653)) (node (node (lf 6375612447) (lf 3227973) (lf 6375612447) (lf 6375612447)) (node (lf 12416622745) (lf 14227767368) (lf 12416622745) (lf 12416622745)) (lf 101553310987325458780586000) (lf 61030076801099))) (node (node (node (lf 630789) (lf 132507191877809) (lf 630789) (lf 630789)) (node (lf 11342766243) (lf 3424633) (lf 11342766243) (lf 11342766243)) (lf 9298023808194401697948) (lf 136903762026649)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 12885426183) (lf 15906250925) (lf 15906250925)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 1269787) (lf 3227943) (lf 1269787) (lf 1269787)) (node (lf 33538930286643) (lf 136349643374616) (lf 33538930286643) (lf 33538930286643)) (lf 1679437) (lf 9445746397716005191840)) (node (node (lf 14966841503) (lf 3227987) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 138552693194836) (lf 136902151184537) (lf 136902151184537)) (lf 6107586627) (lf 68727060930667))) (node (node (node (lf 253959) (lf 2039929) (lf 253959) (lf 253959)) (node (lf 89462576903014139050622984) (lf 1105925) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12953575599) (lf 12765561280206010400794)) (node (node (lf 117108525703317) (lf 3227913) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 16107044871) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 6376087639)) (node (node (lf 120409073901723) (lf 3375413) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571348) (lf 105565196386356) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906513101) (lf 1892455)) (node (node (lf 106113677910169) (lf 3440987) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399648939) (lf 131956428636256) (lf 103916399648939) (lf 103916399648939)) (lf 51132995510293) (lf 139104127639757))))) (node (node (node (node (node (lf 548869) (lf 139104396091597) (lf 548869) (lf 548869)) (node (lf 123708011454617) (lf 3277149) (lf 123708011454617) (lf 123708011454617)) (node (lf 102816351084699) (lf 136354877866086) (lf 102816351084699) (lf 102816351084699)) (lf 1531274456545656852)) (node (node (lf 647215) (lf 140754200232120) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 1187973) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 121510733439131)) (node (node (lf 7822230218758660702340) (lf 3293453) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 16912539772) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 6376054815)) (node (node (lf 1286173) (lf 3522869) (lf 1286173) (lf 1286173)) (node (lf 12416606359) (lf 123157382692916) (lf 12416606359) (lf 12416606359)) (lf 1695823) (lf 7449927719))) (node (node (node (lf 1089541) (lf 7449927727) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 3457383) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 52232641470487)) (node (node (lf 663569) (lf 140754468831420) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 14362386518) (lf 129204227498147) (lf 129204227498147)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 14429708439) (lf 3277079) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 14362484822) (lf 132503030849709) (lf 132503030849709)) (lf 5436416071) (lf 53332690051105)) (node (node (lf 10805813397) (lf 3375425) (lf 10805813397) (lf 10805813397)) (node (lf 66524816023605) (lf 138550948364346) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 8121098281))) (node (node (node (lf 1368199) (lf 62129856946257) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 3482023) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021037) (lf 972895731106496662)) (node (node (lf 10403094675) (lf 141304224555201) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 1187847) (lf 7315267629) (lf 7315267629)) (lf 1597507) (lf 121510733455565)) (node (node (lf 119307280507017) (lf 3178785) (lf 119307280507017) (lf 119307280507017)) (node (lf 3959840787) (lf 98966247473176) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 141302345490641)) (node (node (lf 6375596055) (lf 3375433) (lf 6375596055) (lf 6375596055)) (node (lf 12416524441) (lf 15704342600) (lf 12416524441) (lf 12416524441)) (lf 132506252353741) (lf 13355938164705535279146))) (node (node (node (lf 1286289) (lf 1153054011731837104) (lf 1286289) (lf 1286289)) (node (lf 11745419427) (lf 3187075) (lf 11745419427) (lf 11745419427)) (lf 35738356244527) (lf 1117015867454570648)) (node (node (lf 46732801187861) (lf 3260675) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 14228185172) (lf 1433647) (lf 1433647)) (lf 945866985711370435) (lf 9298154428528259072156)) (node (node (lf 10404224882845128286226) (lf 3457321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 11274879016) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241787981) (lf 6913024067)) (node (node (lf 53330676293663) (lf 3473749) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638710399019) (lf 131955757547606) (lf 34638710399019) (lf 34638710399019)) (lf 14295916739) (lf 68727060930637)))) (node (node (node (node (lf 286739) (lf 9298240007368015970476) (lf 286739) (lf 286739)) (node (lf 8265006124671624741008) (lf 3342687) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 846779546229620890) (lf 138554169589866) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510330785941)) (node (node (lf 1695889) (lf 68726792364093) (lf 1695889) (lf 1695889)) (node (lf 828759099802173576) (lf 11275378728) (lf 828759099802173576) (lf 828759099802173576)) (lf 35738356228129) (lf 120410684874907)) (node (node (lf 47830433718291) (lf 3244303) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 11275477032) (lf 16040583343) (lf 16040583343)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 6241361947) (lf 3359035) (lf 6241361947) (lf 6241361947)) (node (lf 12819259559) (lf 136351522422836) (lf 12819259559) (lf 12819259559)) (lf 7449747535) (lf 15973802182))) (node (node (node (lf 565253) (lf 132507192090799) (lf 565253) (lf 565253)) (node (lf 12013854883) (lf 3441003) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 1540278906820018198)) (node (node (lf 1712273) (lf 7449862207) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 15033475168) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171361) (lf 53332555767885)) (node (node (lf 18143619768329) (lf 3424537) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766697) (lf 15033573472) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 12986944728738600452128)) (node (node (lf 14832345237) (lf 3522881) (lf 14832345237) (lf 14832345237)) (node (lf 35737953443865) (lf 119859653066816) (lf 35737953443865) (lf 35737953443865)) (lf 8781650092566125297862) (lf 1925227))) (node (node (node (lf 684626317392527492) (lf 62129856716849) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6641602578041397330052) (lf 3424627) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472885) (lf 136903762043093)) (node (node (lf 12013723795) (lf 141303419248833) (lf 12013723795) (lf 12013723795)) (node (lf 90673421238059478307651620) (lf 10201653272) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 119309428007061) (lf 3457315) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 12819112095) (lf 3539273) (lf 12819112095) (lf 12819112095)) (node (lf 106115288703129) (lf 117661971955796) (lf 106115288703129) (lf 106115288703129)) (lf 5839167571) (lf 130307900137643))) (node (node (node (lf 1417373) (lf 1153054011597390000) (lf 1417373) (lf 1417373)) (node (lf 8486285992611741450374) (lf 3416479) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4362592287) (lf 52233044189211)) (node (node (lf 86321931657363) (lf 3416479) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 14630838362) (lf 7449485359) (lf 7449485359)) (lf 46734412161093) (lf 6510338139)) (node (node (lf 102815008792731) (lf 3244331) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 123156577386536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315628109) (lf 13060772241828601151522)) (node (node (lf 53330676293657) (lf 3408215) (lf 53330676293657) (lf 53330676293657)) (node (lf 34638576050203) (lf 126458467762266) (lf 34638576050203) (lf 34638576050203)) (lf 14430134419) (lf 16175177963)))) (node (node (node (node (lf 1597573) (lf 7584211047) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 3490145) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 121510330671253)) (node (node (lf 1433759) (lf 1711436585126035516) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238779568160) (lf 990912328639266970)) (node (node (lf 10268893331) (lf 3490067) (lf 10268893331) (lf 10268893331)) (node (lf 35737416605737) (lf 12483436602) (lf 35737416605737) (lf 35737416605737)) (lf 127007486173379) (lf 122610245099679)) (node (node (lf 4093878293) (lf 3522875) (lf 4093878293) (lf 4093878293)) (node (lf 104465954128038) (lf 116560715481146) (lf 104465954128038) (lf 104465954128038)) (lf 7449731143) (lf 130857387475110))) (node (node (node (lf 1613957) (lf 131407411994799) (lf 1613957) (lf 1613957)) (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (lf 95509714816837451367415836) (lf 119311441748119)) (node (node (lf 3422724115) (lf 7382745150) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064422562) (lf 15704563818) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728417) (lf 68725987057693)) (node (node (lf 10330428900450345598996) (lf 3162395) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7084346957107568115856) (lf 15704662122) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829174300739) (lf 1585320401323032608)) (node (node (lf 2214846491) (lf 3457347) (lf 2214846491) (lf 2214846491)) (node (lf 11511308769138242289688) (lf 131954281152576) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 53331750395977) (lf 59930565173323))) (node (node (node (lf 630801) (lf 132507192107185) (lf 630801) (lf 630801)) (node (lf 10847144904496058220550) (lf 3252619) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 139100905971869) (lf 136903762043033)) (node (node (lf 7748434236364146507923) (lf 1157563658807279808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906218155) (lf 12080701492) (lf 15906218155) (lf 15906218155)) (lf 6644392003) (lf 139103322218701)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824099) (lf 126454038577176) (lf 12550824099) (lf 12550824099)) (lf 981897982156300482) (lf 123709622460577)) (node (node (lf 14966579355) (lf 3342667) (lf 14966579355) (lf 14966579355)) (node (lf 136901614280857) (lf 128657088397396) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 129758144315562))) (node (node (node (lf 253969) (lf 203416228479026) (lf 253969) (lf 253969)) (node (lf 3825541157) (lf 3539325) (lf 3825541157) (lf 3825541157)) (lf 12953575611) (lf 52232909905947)) (node (node (lf 117108525670547) (lf 3547567) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 15436144742) (lf 4228243495) (lf 4228243495)) (lf 14295802051) (lf 6510338127)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 136350717116456) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 1605796)) (node (node (lf 88521357631641) (lf 3539287) (lf 88521357631641) (lf 88521357631641)) (node (lf 11584825526706189451290) (lf 138553095848026) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1744981) (lf 16980484331)))) (node (node (node (node (lf 1335443) (lf 61030076833871) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 3260771) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 990909030104334484)) (node (node (lf 1187857) (lf 141304224653501) (lf 1187857) (lf 1187857)) (node (lf 10994736874783114616866) (lf 1089608) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 53332555817037)) (node (node (lf 14429659287) (lf 3277077) (lf 14429659287) (lf 14429659287)) (node (lf 91880723694654925561987088) (lf 1187912) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1035941177349128326) (lf 1008928926440472734)) (node (node (lf 10805813403) (lf 3211583) (lf 10805813403) (lf 10805813403)) (node (lf 104465551376534) (lf 126456320278586) (lf 104465551376534) (lf 104465551376534)) (lf 14966989007) (lf 8121016393))) (node (node (node (lf 319495) (lf 1080995317645164718) (lf 319495) (lf 319495)) (node (lf 99517145063587) (lf 3342703) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472891) (lf 118211661586583)) (node (node (lf 5570224147) (lf 141304224751841) (lf 5570224147) (lf 5570224147)) (node (lf 4094009387) (lf 16644087928) (lf 4094009387) (lf 4094009387)) (lf 9445602264933595545760) (lf 123709890978005)) (node (node (lf 88520954929301) (lf 3391773) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 16644186232) (lf 3959857203) (lf 3959857203)) (lf 12175328513094859710530) (lf 123710025212065)) (node (node (lf 2080595991) (lf 3342661) (lf 2080595991) (lf 2080595991)) (node (lf 16711622837) (lf 14362001480) (lf 16711622837) (lf 16711622837)) (lf 101553901283135817486237712) (lf 61030076801067))) (node (node (node (lf 368669) (lf 141303419347121) (lf 368669) (lf 368669)) (node (lf 127004935774371) (lf 3449251) (lf 127004935774371) (lf 127004935774371)) (lf 9298023808194401632412) (lf 136904298930329)) (node (node (lf 46732801122323) (lf 3195139) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 12886007872) (lf 12684992677) (lf 12684992677)) (lf 14161584323) (lf 9298167940976811344076)) (node (node (lf 50029725442067) (lf 3260711) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339638579221) (lf 138548666662936) (lf 31339638579221) (lf 31339638579221)) (lf 5436448843) (lf 9445746397716005126304)) (node (node (lf 8191210140627843104918) (lf 3342675) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614182553) (lf 119861129461846) (lf 136901614182553) (lf 136901614182553)) (lf 6107586579) (lf 62129722712141))) (node (node (node (lf 385031) (lf 25233924152) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 1089543) (lf 97318121824421) (lf 97318121824421)) (lf 12953575583) (lf 12765570287405265141786)) (node (node (lf 117110136316053) (lf 3178765) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 16107233392) (lf 11879702695) (lf 11879702695)) (lf 43435608825923) (lf 52232909938719)) (node (node (lf 120409073868947) (lf 3391797) (lf 120409073868947) (lf 120409073868947)) (node (lf 828761849185206420) (lf 12080185396) (lf 828761849185206420) (lf 828761849185206420)) (lf 14832738501) (lf 7449927779)) (node (node (lf 123705863954585) (lf 3490139) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648923) (lf 136354475212896) (lf 103916399648923) (lf 103916399648923)) (lf 1531274456545771588) (lf 139104127639725))))) (node (node (node (node (node (lf 155655) (lf 139104396091565) (lf 155655) (lf 155655)) (node (lf 7084274890716363292816) (lf 3342685) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 855787295844221098) (lf 138553901154406) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510599237843)) (node (node (lf 9961593105864873607174) (lf 16711876792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 828759099802173604) (lf 10200743941) (lf 828759099802173604) (lf 828759099802173604)) (lf 35738356260921) (lf 121510733373595)) (node (node (lf 7822230220957683957892) (lf 3326221) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 10200743953) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 105784551419033653416149022)) (node (node (lf 2214830107) (lf 3178809) (lf 2214830107) (lf 2214830107)) (node (lf 12819308711) (lf 126455917625396) (lf 12819308711) (lf 12819308711)) (lf 5436465227) (lf 61029808365639))) (node (node (node (lf 73733) (lf 110620845065368920025317422) (lf 73733) (lf 73733)) (node (lf 11476967587) (lf 3309929) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 47834326425623)) (node (node (lf 1187977) (lf 140754468700348) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 14630469637) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 51133398294557)) (node (node (lf 7895918115861830975622) (lf 3293463) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783081) (lf 14630469649) (lf 106114751783081) (lf 106114751783081)) (lf 5436416069) (lf 53332689952801)) (node (node (lf 12684894365) (lf 3408193) (lf 12684894365) (lf 12684894365)) (node (lf 31339638497305) (lf 12885491776) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 7583899689))) (node (node (node (lf 1630343) (lf 62129856946225) (lf 1630343) (lf 1630343)) (node (lf 11611218085) (lf 3539313) (lf 11611218085) (lf 11611218085)) (lf 139100906021021) (lf 999917878962077846)) (node (node (lf 12013707411) (lf 141303956250849) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 1105937) (lf 4094009381) (lf 4094009381)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 119309428007063) (lf 3211553) (lf 119309428007063) (lf 119309428007063)) (node (lf 1482931) (lf 102264782405656) (lf 1482931) (lf 1482931)) (lf 120410282221763) (lf 123710025113761)) (node (node (lf 6375858207) (lf 3408201) (lf 6375858207) (lf 6375858207)) (node (lf 16711622825) (lf 16107044936) (lf 16711622825) (lf 16711622825)) (lf 1008921229322190992) (lf 13355938164155175485482))) (node (node (node (lf 1417361) (lf 1085498367919390896) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 3219847) (lf 127005338427555) (lf 127005338427555)) (lf 35738356244511) (lf 1117015867454554264)) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 14362001415) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 10404368998033204142098) (lf 3506473) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 116559507521576) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315529805) (lf 6913024035)) (node (node (lf 35736342732825) (lf 3490133) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638710399003) (lf 136353804124246) (lf 34638710399003) (lf 34638710399003)) (lf 14295916691) (lf 68727060930605)))) (node (node (node (node (lf 548883) (lf 1957999) (lf 548883) (lf 548883)) (node (lf 8265006124671490523280) (lf 3375457) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855786745484361882) (lf 136355548954736) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237829)) (node (node (lf 1302663) (lf 208915598770268) (lf 1302663) (lf 1302663)) (node (lf 828759099802157192) (lf 12080021509) (lf 828759099802157192) (lf 828759099802157192)) (lf 35738356162593) (lf 999920078253867210)) (node (node (lf 47830836387863) (lf 3260687) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 12080021521) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98531217785703672605851654) (lf 123710025162959)) (node (node (lf 2214830101) (lf 3391803) (lf 2214830101) (lf 2214830101)) (node (lf 12819259543) (lf 138550545711156) (lf 12819259543) (lf 12819259543)) (lf 6375989323) (lf 15973802150))) (node (node (node (lf 1122437) (lf 132507192058063) (lf 1122437) (lf 1122437)) (node (lf 12013887651) (lf 3457387) (lf 12013887651) (lf 12013887651)) (lf 68723570810925) (lf 1540282755446259734)) (node (node (lf 1204243) (lf 901214) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 15435874309) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 68725987057749)) (node (node (lf 31338296188951) (lf 3473689) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 15435874321) (lf 132503030833321) (lf 132503030833321)) (lf 50032947060803) (lf 1585320401457348640)) (node (node (lf 14832607389) (lf 3547567) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023593) (lf 123158187999296) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 61030211084387))) (node (node (node (lf 756683911430455428) (lf 13577312605488510795824) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1368103) (lf 3473779) (lf 1368103) (lf 1368103)) (lf 139101174472877) (lf 119311441764505)) (node (node (lf 14161207443) (lf 1157563659344281824) (lf 14161207443) (lf 14161207443)) (node (lf 11879686315) (lf 11274616839) (lf 11879686315) (lf 11879686315)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 6789122479188201341064) (lf 3178789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 117657945423896) (lf 1532083) (lf 1532083)) (lf 129206509461699) (lf 123709890896033)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (node (lf 136902151184565) (lf 119860995244116) (lf 136902151184565) (lf 136902151184565)) (lf 6107603027) (lf 130857723322570))) (node (node (node (lf 1679517) (lf 811091) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 3441021) (lf 1384489) (lf 1384489)) (lf 4228341807) (lf 51133398278219)) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 15033171975) (lf 3154468903) (lf 3154468903)) (lf 11953832472922519257092) (lf 53332690001999)) (node (node (lf 120407194837147) (lf 3260715) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973740197) (lf 126455112319016) (lf 101716973740197) (lf 101716973740197)) (lf 14027432139) (lf 15906414757)) (node (node (lf 87045020344130017658339344) (lf 3424599) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11584834534455804051498) (lf 128657491050586) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 14698569923) (lf 139104396091627)))) (node (node (node (node (lf 1204359) (lf 7584211023) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 3514795) (lf 3422855203) (lf 3422855203)) (lf 35738222026781) (lf 990910679573217476)) (node (node (lf 1695903) (lf 1711436585126035516) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 12885426181) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238511067168) (lf 999919527894007962)) (node (node (lf 118207768879251) (lf 3178773) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 12885426193) (lf 62125695672361) (lf 62125695672361)) (lf 127008023044291) (lf 1008928926708973774)) (node (node (lf 6241361941) (lf 3178813) (lf 6241361941) (lf 6241361941)) (node (lf 104465954128022) (lf 117660227125306) (lf 104465954128022) (lf 104465954128022)) (lf 7449862223) (lf 8121098343))) (node (node (node (lf 1105927) (lf 1080995317913796814) (lf 1105927) (lf 1105927)) (node (lf 29140078370853) (lf 3342701) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 122610110881991)) (node (node (lf 5570207763) (lf 7382745150) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 16107044869) (lf 1417261) (lf 1417261)) (lf 141300197695665) (lf 68725718556749)) (node (node (lf 10330428896601853558792) (lf 3195163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855234388183685070992) (lf 16107044881) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 123710025212121)) (node (node (lf 2214846487) (lf 3178821) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 136352327729216) (lf 12953526453) (lf 12953526453)) (lf 62128917192781) (lf 59930565173291))) (node (node (node (lf 237573) (lf 141303419363537) (lf 237573) (lf 237573)) (node (lf 10847144907794593103878) (lf 3375481) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7084401006900703232156) (lf 136904298930389)) (node (node (lf 1220629) (lf 1157561459784024256) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 12482723847) (lf 11879686309) (lf 11879686309)) (lf 97322144410151951708749891) (lf 139103322218653)) (node (node (lf 7969822190145161576584) (lf 3162407) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824083) (lf 128653061865496) (lf 12550824083) (lf 12550824083)) (lf 1053955576194228418) (lf 9445746397716005191888)) (node (node (lf 12819095703) (lf 3178833) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 131955623329876) (lf 106115288604825) (lf 106115288604825)) (lf 5839151171) (lf 130857655943338))) (node (node (node (lf 385041) (lf 1728691) (lf 385041) (lf 385041)) (node (lf 2751766537) (lf 3383707) (lf 2751766537) (lf 2751766537)) (lf 106115691405487) (lf 12765570287955625001034)) (node (node (lf 117110136283283) (lf 3383707) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 15704342535) (lf 7449468967) (lf 7449468967)) (lf 14295867589) (lf 6510338079)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 138549740404776) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 15839297700)) (node (node (lf 106113677910173) (lf 3359067) (lf 106113677910173) (lf 106113677910173)) (node (lf 11584834533905444192282) (lf 126458870415456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995624981) (lf 15906726093)))) (node (node (node (node (lf 1597587) (lf 7449960527) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 3309923) (lf 6644097059) (lf 6644097059)) (lf 68723570860085) (lf 990910679573102740)) (node (node (lf 139273) (lf 141304224522429) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 14227767301) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744829) (lf 68725987057755)) (node (node (lf 10671546515) (lf 3162391) (lf 10671546515) (lf 10671546515)) (node (lf 91882494582086001678942224) (lf 14227767313) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1035945575395639430) (lf 1004422578034032798)) (node (node (lf 10537361557) (lf 3277119) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 128655343566906) (lf 1515577) (lf 1515577)) (lf 16040730831) (lf 8121016361))) (node (node (node (lf 581639) (lf 1076488969238724782) (lf 581639) (lf 581639)) (node (lf 11342749859) (lf 3408241) (lf 11342749859) (lf 11342749859)) (lf 103916399665325) (lf 122609976533143)) (node (node (lf 5570256915) (lf 141304224751809) (lf 5570256915) (lf 5570256915)) (node (lf 7315234859) (lf 16912449541) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 84122774184073) (lf 3440925) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 16912449553) (lf 3557187619) (lf 3557187619)) (lf 12175328519692063703115) (lf 123710025179345)) (node (node (lf 4228112411) (lf 3162439) (lf 4228112411) (lf 4228112411)) (node (lf 12953526441) (lf 14630469704) (lf 12953526441) (lf 12953526441)) (lf 101553901350691461298487312) (lf 58830516477995))) (node (node (node (lf 630813) (lf 132507057660081) (lf 630813) (lf 630813)) (node (lf 11745435815) (lf 3473785) (lf 11745435815) (lf 11745435815)) (lf 9298010295745849426076) (lf 1117015867454570708)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 589831) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 8265136760400524181660)) (node (node (lf 50031738724379) (lf 3309863) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 98967321215016) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 9445746397715736690848)) (node (node (lf 1318945) (lf 3375445) (lf 1318945) (lf 1318945)) (node (lf 9150449853405299277976) (lf 123159664394326) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 102157552558725185994768402) (lf 62129722712109))) (node (node (node (lf 647175) (lf 141303956054201) (lf 647175) (lf 647175)) (node (lf 101716168335525) (lf 139269) (lf 101716168335525) (lf 101716168335525)) (lf 12819325103) (lf 122610379350219)) (node (node (lf 117110136348821) (lf 3195149) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 16643981319) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 6376087631)) (node (node (lf 837756402579759250) (lf 3424565) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846776247694688404) (lf 116560312827956) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906480325) (lf 6913024071)) (node (node (lf 123708011454623) (lf 3539291) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456545771540) (lf 16980517101))))))
set_option maxRecDepth 524288 in
private def p2470043 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xda449b898302ce23cc4f38c8319362a7a681c3d911053406357860499ff208c37a88ae99fb06f402b800114f211a40b28113126e299c4904cef8f02118c09781bd0216015c0158029000229e455d8cef152e044c6468921151e237c49b816507d6336a67dc6e9115d33be001812f021633ba67cc5170c9133de36c88a299eb2964679ca6d14d533be231802b0052009c247848b10fa33b652c8a5f11da23c44be896506da09ec5478a8b068e0ee41cb4ce98ca2212e46588808f032a8c3c08abb000604bc0de810b00ae000453c8113123e248449188db11be238c4a28975126e24340b2884b02cd326e326888698fb0f1c676484b80b2015c53f802b0052009c64d8a8b19de2abc63e8a9703e61bb46748a8f067a0da44be88ed12c222e413d884b05da0c82674ca8114f629fc0158027004a29e463f8c8d04d609a423e8c1b0136161428c80870c8a193454f8c8313c223b44b088b905da09ea63ec3e1005600a4013848503da2aac6748a8f067a0da44be88ed12c231f413d4ce98ca229ec012834718fe0ef41cb826b04d233a2677ca8b0252016453f802b0052009c3bd8cef155607b43768a9719e62a3c19e836912fa23b44b088b904f62054412832099e70f0c53d8025068e31fc646830904da0074112837906fa112c24f810319e319344424cef8ca232d44404c9b878e326c5578ced84c60e6465e8517182d326e02b8a7f14f233b40f986ed1172208c64d4c83805a00a46414ced878e07b45558651196a2212675c651078e29ec012834718fe0e5c12f825b19d3120c671cc1b0e22190a66ec25518d932ce1e78882995317843224781825e06f40858057000229e408989211246237c4718937121a05944ac8781155d326637688b287db17840f683ed15551e063c08c84991b0d1c1db83968f03098c6688a8f067a00ac01482630f0132166468a8a92bb1c54324495994fe29e445988b10b2e326a3c2c02d0052296447689e10c022a7c2f083ed8c96190c12ac6e91165000e09781bd02160fb400182548f03334466e46f98bc6338a001ca8b049e015c001800114f2118c17a825312b2237c49b816507d60f9c1cd83c7157600ac6688a8f19b20d9212ac10b037a0fb45458255049e015c53f800114f23344547833d1526059465489370b0a237c6594255825e0fb44ae8a8b049e06f4085805714fe00ac0148003000229e46688a8f06d225ec47b898d13d629243c08255155e255c4ac88db11be251449b816502ce175464286f90dd6095c0f982ef08260fba3c0c7810f0a3262673c5530d2d33960f68aab11661ba437d8aa719c71af43484c9b904a021a4c2c8f5130925761f681bd0006000453c8113124a239c4ae825304aa0bd464d4ce186660a3266fccd713c133765478cdb86d233664be8cd791da335652c887c99a7113c0394cd1868e0ee41cc4ccf91e6279a666c3691997279c664ca171305331e53689e0998b0f4c4434cb5918e2adc658c8151161329e34f889287db093c09781bd02160fb41388c8d1576329c2c2824f00ae29fc0008a7919622a4c0b2834f126e32d41ce4c5b914e103445286d70b02316a658cc7f151e32c419e897b11ee26346628a97082611a41f74cc598fe2a3c19e83c30736118c44183ef117e107c55f4ca798fe2a3c6538ca9152e2a4c2098cb112fa23b44d38cc388d2124a660c657110132fe52b887c997b29ec0128cbb86a60d44011425794fe000c53c808704ae24344adca5512b532e645f8cb78786220a65ac8df08c632ce485808705ee22c2658cc7f195f327c5474cad87de32ae47b898c99530d3c652839c994f2a0453d83c3073611f423d809a994b2a0453d848108fe026a651c8f713d632863148595115d327e19e8c9d805600a41b44c978786221263bc7f511490fb60de82ef18ee0fb464b8c9b8f0a22c264cc8b90c4a21d264bc1bd05de31dc1f6824f00ae29fc001800114f22abc12b895912b6257446f88e311ce24dc486892502ce021c08986f90f1e325640788b89927203c4584c91879e323e4648882991b1ea454d4c8b810e1444644c90d138329544e04c878ec621d2640c3b71901321631484fb0f21320e2e7860098a7314c4be4c81889a130a63fc347077a0e6263ec1ed06362aac55b8c7b8ca231e6463888098ef016402b80030002059414d8c75927625be51c896e98e70cf420f836498e31f943f3806298df11240394c578ae6315a636c5e10c9a190a635c9cf14ca26da634c7750ee615fc401807298cf1dd43b9857f09f1317e2d48c5e98cb0abc3eb4c6384ba1e42630ca771451317e186809a98bb15d462dc2d500e531664088bf698af15d44514c5590ee0ff43484c5394da2962628cb5301c62e12512ca45144930966128012989f30fc34b4c4d81ae17fa625c1af081131260be8690988f18ac2ff8c41988227aa622c5071781310e47689e10bfd310647b89de987f17c42f78022987b1b2c0394c3b888e30b261cc35506ae008a61bc7d10fae0b842ba8072986b242c619c06311be23fa46cc8d9002530c62a987d4985f004c03188d914ca23f2616c7fd0ff601ca615c349086e1022614c4291121309e2a684e4984b021c46e8a671215308e48580869843223c60fc8ef14dd307626d87ce983717ac2f68022983304743224c1784c61e4260ac031018a067c0bf808900e5) (ReplayFast.packedGroup 6 0x2a9a001c003021600141f48abb189e118c46f8d589a57356c5574c4f82b634ac54b8d5907660eac5458a8f150229ec6468cd108f611f412d826301362abc53d8025116222cc40d86e90df62acc5538551189d35de400886c9a83201469c4d2b8052009c1d88d4087d3000c0ad810b07d2118c6858a8f1aee2a5c1e18d6b072e2a4c19d8877197a220c0158029119622fc5558abf083e0dac6958c1f983e25fa6bbc46302b60e8c67e841107ce2a4c6bac34f081135ce3578d4f1a3535b660f89e287d3042c0de8003000a0fa46b68d71873e220a6b6cd6d1ac535be39985b9153535b61f483a3075a2a3c5458c7f04c62abc4598cb50de22aaa6b2c6570e5b346c54f43e9804e00a409d892d11de26a46b28d15151e33f449588ed12fa00ac3968a97078635ac54983e906d135ae23a8cec9ad3098c3c7472d804e00a409d892d11de26a43964d6799fa2a3a6b2c72d1ac72a5c4658d619a5a2aaa396c49700ae29fc0008a79116622c438186fb05da1e02002c003037a042c0008a790226248c471890d000a1cb45408a7b14fe29e46ac83b307560ec45458a8f152e3344131825f191a2abc23e809b0b0a021c6afc825116135762958a9a8e5b118c39688df873e0eac1cb8347151d1cb60008057037a29e4089892111be24dc0b283e708c6000c0858cfd151e32343964d5b8f3a2a6a6acc029004e3502002c057037a000453c81131242237c49b816702ca2a8c001810b1576001423183e71a162a3c67e839f074e0e8c5458a9718fa2abc44188cb11922aac55b8d578dda353640a88ae99fb00ac014802702760db4675cd3f12551cb667e8a96800b2aec02b81bd000229e4089892111be24dc0b381651246238c48689d11546000c085802d005235341cf8ceb110a19443268aab153e1a6c2e7860513be278447b88ed13ee284402d8a7f000a29e437686770e5a161c043853d104222e26aac3090135354e4f187351aa323bc5094ceb9a9a29fc53c8ceb119623245558ab70dda22d440b8819010d33ae1f08a9707460eb45478ceb1515353e4f3889311e629ca675cceb19322aaa6a6c02d0052009c09d892b125a23b4477897d13c226a45098c9f151e31fc68583091a9a352c328864d15562a7c34d86049a9b353446588bf15562afc376869f0e5d35361f08a97092a106455f88bd09062aac0ed86ed18da1cbc34d8a9e9a970ef44424d499a7e269a6a3c6f51a8b1ccc6a1c58d115d350609d893111e6298443e4d3f94da25f269ec6011906172c5538d3b8e12190a69cc80700e534de5308d35942e24c23c4c81b0f1134ce4778a5a926b299449a4d3194b629744d44d299166165c4584781810e059c48583e394ce24da001c1bd021604bc3c0800307c51dfe1a78d2887c7077c3bf8aab07c634be2318d2d8de222ca1f1caab152e056c015802907c62aec1e18d0b072e2a3c19d8877069e32f4549899d157e107c1b4897f11de29bc4418d2b919222444498ab70d321a7c3ed8aa71566154c34a499d917e220a1f1ca9715560f8c02b80011a56059449b88df133a1bc445988af05f211ca695cabf10fa2964476897d005631cc6468a8e87c7056c1f18ce5151e336c19d833d152634a621e840899b700ac0148cda87c7015c53f802b0052000453c88c310fa2adc52c86f111da25f445988af05f2205c043890b191a237c547893706d20db41f181648eff077c02b8a7f00021c840f9894511b6242449a816502ce1dfc691c6fb1947118c459477f952e00ac014877f15760f0c4658d0b097a2a3c2088d2306d91dfe2ea8a7f14f21dfc37d846f010e21f46518a569a4f205c457477f8baa1dfc54b4ce5889a0edc25e477f8df61dfa652c33309811dfe0158029191a2a3c19e836912f623dc4f58a490c5221d445c84fb0efe203c3c68aae8007000c097810b194a123c2458ce49a4b0f1c688c27b15153436221840899cb118c0158029004e339443e8abb1a162a3c1b6897d11da258413d846915162a4c1e38ced869e0e5a672c463005600a40138cec994b34440f68aab0f0204bc0de815b005600a46728abb1a1a2afc6528d15151e348c214836c9a47260c47989e71a36330454f4ca59556231c55b8847194a2a3a690c6fb1165211e015802908520db44be884712fd32964638ab700ae29fc0008a79077a347420c8a9302ca329449b858511be242c0438d1f903222c268ec8c7156e346468d8a9f0cae221a68dc02d0052343a68cc9e113c6211e47688ef134e29bc4588493108e2242686c02b005222f46868d17151e0da41b6833b067a10445498c5b9502009462d4d17917a34561de88829a2713dc0394d118f02042c0ad812f03da2aac0de805b00ae29fc016802b005229e46728abb1a162a3c6888abf08520db44be897f130623b447788f3134e29bc4f388b11166124c44986250e061bec1768601010e1aec4848a65140134460858d0b151e00ac0148d0d06da0da42088413067610245494d0f8b9a1802686c98311e6279c45e802d005222cc44086250cae180454f4d0b868e0ef41cb4ce58f0204bc0ad802d005221f452c88ed13c222cc31286fb0c022a9c54f85e319c9342620c88929a0f23c44b24d058e26154434b4cef901601ca3c0c78108c62a8c09781bd0216015c0158029000229e46778cfd152e044c1e18c8d12420e5c54788df0676)) (q (ReplayFast.packedGroup 6 0xefc642405b875600ac014802710fa296453088ed11e625f4498836d06d204ec245887303da1e14555400180062aec02d8a9702162a3c1a383b7073200041d98a8b11c7098c69545bf84920fb63f687728003000c55d805b152e042c5478aa3191a118c02b8a7f0052009c0008a7910fa297c53088f111e6272c49888b302760714475811303e6247c532894480b7016c0018abb07622a3c1a38aa3021600b40148027000229e443e8a5914be298447688f111e627844e589310276077c0db81ed02262aac49188e3121a256455783ed153e18143008c830d32172c5538a9b0e12347202dc00315760ec454783471546042c02d8a7f005a00a4013800114f221f452c8a5f14c223b447888f313c2272c498813b036e07b40898aab123e248c46d88e313ae24344ac8aaf07da2a7c69e86010e82172c54d864909f614ac6718caf0b7d338e2c58d4287db07b455585e107da192c2318643073a1c3c6714959868e2564231839707721e7c5454d1d8c921d7427d8d018b5e14aa65ac327097132be3d18a9a98b700b40148d0092270d2421b837891d700b401386e90e4e1bb455385e90c9213ec6ae4489941a001604388eb1225000e085800500060e7c0978489110526366978d0a925f107c1f84489873e00ac0148489151e0e8c54b88cb117e23246b58aab157e2adc54986f1067a107c1b5897d11da2a6c50885b90e6512266858c7f08c6358c23183ad1516098c5578d2f196a2aaa12bc6f11a99000e002810b0006043c12b8881091232dc54b4489805600a424481ed1556195c54f8d15151e346c4f388f313060db41b484110852104c19d8abf15262a040128c5b114a229c0d1858119dd12260168029004e04ec494892b11ee23b44fb89e11a2a2a3c67e848908222afc45386990c0a2a7c32b86c715562a9c247c5d50dd619e212bc02b004e095c55588cb117a231c54b8abf156e24bc2478a8f1a1631fc1a383bd1afe118c1278657153e347468d8411092227841bc88ed12c209ec1248a8a891f00ac014802708520db4423897d08c611a424788ed152625841a78397073a0f1c1278d10925f22f455f88cb152e00a4013813b125623b44f08489151e35946bf4489885233f212bc25710fe24bc0f68488925f24bc244ca97117e2324244492f9a5e342c1cb8a8f069e33f42098a9284af095c0f68a97117e23241e18489957e2adc6b586f1152624bc2448a8e925f00ac19e841f18e625ec4bf88f711de263453783f5115e2244148880f10261f643e88ab28913328c6464257804e00a409d892d11de284c12b8a9711922adc3788d6e84af009c014813b125e23c44b2892d11de284c0158d7f151e33f42148413157e2a4c45d834f156e1bc44598733115e118c23584890b6620541cb82571a4931f62f48d3a800b2a8c0858005025e35c44e386510c9a2aac54f8a9b195e2a5c1d18c7d151e36062318d0a995f00b401488bf1192360263ec9c70ca22aac3268a9f073e0e8c1d68a8f151631fc1a38c7d195e2aba6c0cabf156e1abc2dc8d539aa6181268cc9e114da2842657c02d005232c455b88bb157e1abc30289e113c623b44778a1114de22c439a8893111e203c2d784110fb2219c13e8378938f0e7c44340059546000c08580051a3219443268aab153e271c2318caf1b022a5a657cd8313ce23cc4c183c31ad6342c6578a929b072a040168029004a181434c86af157e229c4518451089e20240394d8188c600b40158029004e07b409d892b1a1623b45478d6792fa27841b48cdd90e618024e3c6511556193454f8a9b19ba2a5c0168029004e359c6c0860513c223b44e388b30dd21c9c376852b154e13ec2f486489b0300ac01486990d5e2afc4538411089a10f45478a9306da0cf46bec97f07e223bc4c84d67805a00a4013813b125623b44f086050d321abc55f88a7082211346b34d19800a220266ec02d0052009c0f6813b125624b447688ef13c226a430284950d321abc20888a7157d306e26c851c800b2a8c085802d0052009c66e8c1b0ca2193443f8aab153e2a6c6768a97117e232455f8005156d33b6231846919da2a4a60dcc1b152e313e1e18886983733740e184631546042c53d8a7f004a000453c846908d62a4c089834f12460e74471890d010e313c6ac8aaf04d2306c43c4cdd9546042c0168029004e346454b88cb117e23245558abf156e33743268a9f1536001635785b90c0a278447689c7142214ac39584fb0dd21bb4002864899bb00b40148027153616e466e8a9f0d5e18144f088ed138e2844295872b09f61ba43234d199546042c0168029004e3464328864d15562a7c54d81ed027624ac496892f11da23bc47889e11426272c30286af0d362afc55388bb0bd22adc2dc87330a561ba427d86489a332a8c001810b1afa2a7c54d8d81155622f44638abf156e34f44ef88f713ee29ec0128d19116622c420c86e9101e204c54986431566172c2f48c1b154e3194352852d0cf536060168029004e07b409d892b125a23b447789e114261814357869b157e2a9c45d85e9156e190c2dc86e90e6535fe1de88869a7b00b40148d3c9afb2a8c0858cdc9af705f42074d79900201ca6adc7ed10cd356641188ae99c72a0453d802504d609a4671496394ba258a671cce30135313e37486ff000a190a46fc36d07d3307c44940058bd2) (ReplayFast.packedGroup 6 0x102272ac3c90cc1394e27d88ea9ca3019c54282290499393e4f68a6d149539260718dec9c8f02a4053839f0762055c5844e439c862c845928e3d167a311c34c8e471612392405580a710fa39361cf83ab07662c44725cb0d04920a3a724c0ab0152296447689e114d638540718b11076e130c208844d11262d02723c0a9014e055c1eb8e3a9c8702340448e429c8b0ec40f6887d0e5e35466a88a5a9c871cec38e4e418822224a71ece331c6f1cec4404e3587922c22620cc411c2938ce04680890e39311e04680890e3a042c5908b250b9a1ba434c80a9014e1cec71a8b11188e2cf43158e3313d6035c07188f71612295c6f48158988f2c8434c86e90e7638d4588810b164a173471b8b0901c6311a71bc0a9014e019454281150792041c0ac4e359c6a38dc6a58b3c9c6f38dc1a68e3d163a0df41248e3f8f522c3271ec3b91c772c3471cc7a9163938de05480a701122b2409383bb02b138d60858b2501ae38ce2e68c469c63320c52b4e2f8112019406981809c5b022456480cf024d38ae40788669c5302b4713c0ab1c4138962e685fc9c470f1c6ce4e219a5621aa70fc5f102fd386e1e38e1a9c3b1b1c34743fd87fa05fa70dc0ab014e367270cc3d31105385e378872a9c2b17342ff4e138156029c1cf8d9c9c2309a43ca4e0f84d21e42706c6c1114d382e4098e0988d222c2703cb391c0b204c4574e03963238066cf8b0c9bff11a464c4dfd99b20db24d6c49511eb23d44d64dfb917637e659c8df7902637c26fac8671be7203c6f8c6f1115d37be6b688969bdb0ef45884ddd877a37726e4c0ab014e37226f5c3b7098537a61cf887c9bcf175c46c4de5965a378e357888e9bc307b423484949bbf17442e98c2e9bbb0d1c1bc4ddb86960d340114dd980ca2a141bc8381069a040a6ebc0ad015622ec4364dd5915e374e407878c9ba3118c1ce48dd94ce23726e7c1ed093130d661a80868a771f1c3e185610a7537361e9828e9b97037c1b34d0f81c6343a6e4c3c7051d371e1d2833d08260d926e2c6f10c51370e131839c9b831ba434848fd91fa018a6dfc6e90eb936f64098b389b77118c4584db988520e946dbcdad112536d62e68db381c617fa46dc3ab10f9236646d88d89b63118c20884be9b5f141c3144c219842278a6d6ca6f11df23bc52d887c9b5710a44494da981c60d9a682c5e91a09369e04388271222282c51d4da5852a0a6433c867702be058c29c8533185d273e23488b488b729944e7445988b601b422c4da38bc61a4267bc8c31b42334c4028cf69b43229c45286db1a8135de2e28d769b3f0efc6cec2630519334e2288cd29b3715ec2bb87709b3317a42f086e49b2f20c4133878e9b2b0efc1ca4d919b22364e36a88091145364667788a3114a1b5c6694d8f98ae15526c6c7a71791334628c8cd09b1715f427c4d898bd6145c3c68649106220bc092809a9b0f2f043288bbc9b0b20c44354d83815202b45928b2d0ca21d7a6b3cd631012202c6b34d81806635ce01a87749adf358c40388051acf28a40398d6588a2229a6b1c8a3114a113c5144d61874e3576024813a9a871bb45f94c3d8bd21a5c347864901961b340bf4a298d9a30f2339c89714d223dc5148a490f8219cc43a4d3d889a0dea654c64f195134ee38787569a731ba4695c80f115d34960d485811a7134461d2887c99db096c1cc49cb948a272a66bc34706f93346417878c995f1f643b8497d84d20e624acccc714b123c616e8072908f0f54442472d9576211c3968d7091d723dc4f586288e5b211c55d88eb073e0004543872d152e232c45f88c915562afc55b88f112fa2a8a478c39f12b11cb61cf8001150e256455188870cb619743968a9f15362aac4f088ed142232bc55f88bb156e16e447886f1091a1cca657c4291ae525660008003150d23ae5478847073e2aec0008a87110e19544ac8aa2908f2aec4238001150e237e1e488828e5b196c3964847957623ac547810b1a2232bc46f8aab119622f44638a97157e2adc676884691bf32bc0008a8711be2a5c45f88c9157e2adc4bec6f112fa221a479ca6f111d237e4758a8f00022a1c015802919ae196c54f8a9b1a36334446f89e711da2afc4798a111176260c55b836d0b7223c4378848b0e6534762348d2c9a232aec0008a871546195466bccaf110d3346016802b0052359a46fc4290d5e00ac01488de995f00041e48a86990b29744f74c41988218a2641ca7713d525f632d8a9f1536346c35785b913c63544395496587aa220a475c8eb12b3000454383d50216360444388f18cba3582475caa300022a1c471c3d50007195444340018216000c55d800107660eac5458a8f11c633423c2c08708e6243c51c899e80af09243b940018002000c55d810f021623ac54b8029004e21f452c8a6111da23cc4be89310276015c3c28a8e80af21f452f88f112ca2a5c02b8a7f0056009c53c8347191a0edc2318399116622c4696824f0e0607cc4a288db121225640438aaf05da098c68848eb80062aec000802b0052009c43e8a5914c223b4479897d13c224c468d813b153e320c1b4836d0676122c4754c8380062aec000887d14b223b44f08d1b153e042c547834719060d1c1cb83b91909320e23188eb91661bec553805b8bc621e2000c10b00062aec551800100b62a5c1d58cd712fa1e1664f8a931ad6))) (q (q (ReplayFast.packedGroup 6 0x1b8c3728e6d0d021a647478b3d14b638fe75f8b3094b72cf45a08b1d14b638fc5884a5b8bc2190428b8ed514de297452d8e4310f93b565428ac91d262c5461c88789c7f2cf471f80ab014e09241dc828e9d1f178405680a90ebe231c4658c6d1d1e2c6274ac46307293a3e59c8e951d1d3b4e1a488789d4b20ec3c74e9588d222c4407881516621e3c1c588869cdb2ca434080ad126e02a4032806913c21b8c3af86e50d3239b42088b250df617545a0806700ca224c5378a5d13de22cc4578463101e2c7474a8b3d11961174230834f1d4a342c71688789d2b18a43ce84fb0f1a2cc2736c681015a24dc054806500d22784371875f1cda2c6446688cb1d2a2ce2763ca6b111d39b65928b290df639b273ac46308d239d2736c8b308c611a458a834f081238bc43c49e19cda3b1c4f04ed18baa36ba763cec716393b3e6ce8b0c9d8f3b1c766c7a316793ace05680ab1d65290e5228a429d8f39b47638b351bae2ce449b8b29110222f45968ecb8dda3812764c6fb1c093b1e04680690fea1f3c2aa8ec189b61dc2736c9370116019c0328a85159202340348e6d1d8e2cf47648ecb0ee21dcc4408ec1117a1b7c27a860b0aaa21e43ea8c3905613b2e045808d10753b26045808d0fea20ea763ce6d1d8b399c59c495992b217f2761c8f70c513b0604680690042089c2aa87d49cdb203c49b8b290d0202b40548e6d11821d7a6ebc7ff1bad3afe3ce8b1c9cdb2cb4672c6ed115d31c62f08640926f1a0403280691cda1c843a58937164a360c3258b3d0dca31c458e4cc984921dd24f3c9e719920d9a638ceb7015a02ac3ff886c93d7382458c49e19ce22ce249bc937167a39b432b8b1d0cba2c245908b290baa1d2c34c86fb13c2345458849e181c638544ef8a7713d618a427d85071baa2cc22f9c01d004217ca49bcb290df624da486c90d010d24de7368b290baa1d2c562809d15021a64672887d14b2295c5368a7713c229ac4fc8a4b13d619dc33c88af116618a431582f90b2a070c26780b9010e242c533893711fe274475f8b210da22d04714888f11262ce40c58c709d7f38542fe81890abe059429e83eb0f7621d2672ce6d0e962ca434c8ebf0da22c8458e839f0baa02ac0548ec114ba27ec33c88b302b6118c2608b19074a33945884ec193c627bc2fe85230c513afe1cf8e6d0e96019403486e50cb23a6c58483b116313af6085814e9cdb2ca403280690dbe39b43714ebb810e243c51c892502213ae6292872a9cdb2cb430386991d722cf43268b1d164a1bac73986eb0baa022c0338a8515922ce42dc872b142229b44fc8677115e3814296880f166a39b443c87d71cd330e47344eb9965a2c7437688af101e39c475bc7a316713ad640d88ae9d671ffc4344eb194261cd2709c3b31c262c32757c79d16613ab639a8a15942e2852755c7db111d3aa643b85531862101434b4ea789ea1dc2752c0a9014e0f5432d88e69d4713ec085862e9d4323dc3974e9f8fb21dca749c41f112523de6418a0e8d031a0447b808d01121c7435e871e9cff20f43e7499f961a1e9c58e48e781fa0562340ce7f168223dc2f086e90d3202ac0548e93167a1a041cf8e7916323a6c39d8b2d11ce224c20884b908ea2c5420f88ed9d3a2c42473cb19158a02ac054809d00ce019453588ed142222bc459872b0e5e0be42318ce3037212e4043890f11ce267c23983e108be3a761a388789d3702ac0548ca309811a063408e931d2f21f459e46819d2e2ce473f8b411d261ba434c80ad015602a4046808914b223b453588af1166224c447880f08c610443ec88690e76234c38d84b90d020edc588841f1ce93a663cb8b309d2f3a4c74ace6716793a4e47b864d110e23dc2f086e907862c644598e9188d23a3e58a8e8d869e21e2745c1ed1d1310a4743c72f11263a166798a109d0702a4053811d1d030f240ab4e7f91ee023404486c70da21c6a73ec34f080d39ee07b837e9cf302a4053839f07622c2408e864f02ad39de08e8ca89c7b122c39748f79c7a1ba447b8e731671211e32a88469ceb35d458a4e73915e203c738c0ad015621ac44d88669cd702b405588bb10d5311e1a38b1091ef01a403288f70dbe19fc62385e91c7a1ba47354e6f9a561f3a736c08b00ce00843eb8879069e0ac2735ce6b1c0a2cd2735c08b00ce1fd43ea8879069e39a61a882b0991332240434e678f462c72732c1ed0e5d398e07183689cbb16e439548f78e6e1cec47b8881167932066a68b389447297451148f7988e1c245948b210b9e1cdc6408b1111ee397458c4e618fde20fa72ec6991c8639745848e5f81c6337e66f85fe9cbb02a40538e5b823a0f040ab4e438152029c1cf83ab1cb523de623870916522c842e7873b1c7a1ba434c80ad01560e9465f88f713ee19e433b88af1166056c296880f08c611a458a834f081222844348b3910261f3c59a4c81988e1c245948b210e761cdc71e8699190137a623488b299031ba42e780a9014e320458c8e4311ee295c6f48e591cb72c2408e81569cb30ec443e4e4393ee19e4459815b08c63392640c0ab01523202672c3470152339458c88b308d2343458a4e3d988e01a403286e70e121b92623c6e90d320234044871d0e3e1cdc3608681188e38f47218b41167a2c64723887d14b223b453588b31b56224c23184691622104458a8e57868e) (ReplayFast.packedGroup 6 0x223a535ca6d14d62242791cdf117a13c863768eb49e3f0abc2034f1d8492244a78dc5e910f13c660e4819d04113c5e69b81389e1b0efc1a783951e1a2f641318f1597a62eec3cc8f13991e2f5a788cd4d17ad3c3e2ea8bce9e1b0efc1a7839504c62f4c785c79d177530de2078407034230da784c7f50fa135e64018d78937f29944df4f0784c60e52782c26907393c0e2f186c7114e368c780c68f05c2068462b80729dff21f4718862e9cd329bc50986b51cd2224a77ec7051165330e5b68bfb17360c6c6614efb8a36166c2d488669df3120462f4ef78db61b640394ef58daa1b5c0394ef38dde1ccc2c486289de301bc03884569ddf076c2414eed86fa0de40d581029dd711f408c83969ae72e7c20c8bb298cf35cc6334ee98af6171a773ca4b10e93b9611f87729aab01146aa4edd806200d430d4ed585b2115a74dcceb06cd3a462f0864d0c3139e6580809a9ce7075c3244e4f8d221a4c2718556921329944844e2989b6155a6ebc8751c9e18a26e2c031006a1872640c4fb1b8930f619e83648c0f24c43038b31187a24dc3608b2d1bae1bc46404df5825638526ebcdd7187b38a459c89371262181c61e86bd165a2cc405680ab1bea1fb459a8e55903637c2721c6f11c6b0f0c74d4e298c0e2cc46edc799163930f63038b3100ca01a43738ddb163a30f405680ab01160234436886b0fda20fa6edc8c7163a181c61fcb31187b1e6459c49eb9102395444149e3950a2b246ed46078c0e278c59689371262022c0338a85159227ac5a087f50ee637cc3c78c3d1c8527ae3038c391672278c59689371262022c0338065150a2b24034869911161b9c2f189eb163930e605680ab1052356a4f5c6f11cba28445368a6b111e22bc3ec880f1c85278e49886810c0e24dc3608b410d7a2c842e686210116019c564808d0d3230fc4078e290e96232c4438b1913d629bc52e89e3187238d24f5ca851592223c6d587d9162227ac3b94e29815a02ac0548a8515921d7c32e8b09110630e44f18a5d14de22c4447889308c61f642088773097e27ac58c8dab162130e65428ac90bfe17f407184e718722c426fdcd6d0bf937e652e89e2987f1e3428d80210bde154c3eb86970562101443c48ed984217f2303c607166a24c449b806500d223b44408c3f118e1b9c2f188c7165a232458c8e911a5930fe59a8931126e30fc59086bd1bf22cb261fcb350c0e23b459c806900ce203449b808b00ca2a14564808d0bea1b9c465883b1632204c4588469162a0d3c3b988790f1e30f61128c3e91db24c449b86c1165a37ec4404607987a2d04498806500d21a64714874b165a1b9c303865b161239cc4648b190de207b43978a1114da29ac4764e29987a38a4739c06900ce30f4406808b011a20ec3c689310c422b24046851b1c9313643b84e2991062d0449889370d323b747148b2d0d7a19745908b090b9a223c5378a5d13c639242ff4e2992621bc47144c3d987a24dc3608b2d12621bc47394c3d926224dc3608b2d1bf22cd261cc77513d70dbc1218c3f10f124c649b8681164a17a473c864910f20e444988791166124c65648a8501121a0449b8b25187224c459e85e910f239e43248ed5166a32ec1a78c3d09b62c541c280ab0152375c3b88b391142226c40884c313d539e649b8b250bd21a0471d8878925b29744964e3b9db232ec26f86969b0723244404c39964a24c459e89370d021a6461c87210d7a19446c18b211d06232c5848b19168238ec72ccd7f162138ee21480e3074636ac5378a5d13c625fc1b38e0390e617fa61ccb2512622cf449b85e90d02019403486e70c9a31b432081230c9a3a0c2f48ee7110e01945428ac9011a0ef40808c1b0c35272652e89c892632c9405580a700ca01a44988c391dca380c3738e791d7e2c645988d9f1c75380e34080ad015602a40538ee90ebe194c58e8b090f3a1ea472c8e0316613ba649b8e67167217a4340874b119a190c58c811d1cb22c22772cc39073e2d047338b39015a02ac054806500d21a6452c8a6d14d6223c44987d908223b943738ee9098621a458c880f090e22c2772ca5914da29ac4498411111e1f641cf80ad015602a473c8eeb163130e643e8b411dca21ec03280691dd21b9c469869914b229b453588930822223c3ec8e67167224dc2f480ad015602a461c8b151d262c441db8eeb8972118c71588b098731f6461c4ee98d3229645368a6b1cce2ce449b85e9119a2c64476cdab11d93b965a08e6716721a6443e8a5914da29ac76e888e9dc736b44474edd815a02ac3ec886c98732a1456488790ee213d461c4e6983221cba721c8790f9e1f442a98e68926324dc59285e90d0224c43248ee5126e17a43408ac9011a3b7428e4931926e1b0459686c716422c947338b390bd2042c08e8b091dc63ba472188c3163239641d881ed14c2285c498813501c623b2774c9371dcf17a4772c5171db53b8e592811d126e1b1c360887b0bd21a0433386409dc302240328ed69dbf1fd47544edd89be1a5c76c88789db721e465dca85159232ea76cc08900ca0d3c76bc35302fd3b562f4864902460d3c1a88c3d0aa6008a763c475097d3a3e5428ac91bb621e2738c3d7097139b65368ec69cd707b439a4e61823a2c22721c0ad0156022c0468e711cc221b252dc80f1cd527866d58b18926f24dc4f0806500d2)) (q (ReplayFast.packedGroup 6 0x303c5ad872f0e5607a40f185b38b6e16cc61a481197c62f945f088110f853e4607f844b06f53e3e6bc80731f1b13dc3bb4f8b860e0c2c1184f8984ce1e527c3c2af1eba1f42773cf5d0f9d38ee04c85a31b231f5c53682b098b3169c2d184e4960b011c021864496032d645aa8799169529de5fc869f17dd005600a8a7715c92bf62d5883d15f3025438e4719869621e238bc719012e1c5a57ac5e510f12bc60ec812695db31645fc404f814e013a574c04f02b12b962f184f50aa618743e78a6d0d2a1fdc60a4ad1804208bc2aa87d694ab2954568888e95c300d427a8a9495bb186c0d6861695b30d342f3887894ef1a043628a7695ab048c1cb4ad19122107c5c2869f17052b3619b82db15930b3c3e84ac7983e224254ac043008a0e6a544c047008a1e52542c77714cb089c5324a7b8fa21dcc1178a6494ef19fc3648a6d00e5295652a888e94db1f3c16a87d694cf07b41d6849894cb0b440194a5d983a13dc2aa87ce94ab2e6c34f8b9894a723146c84a5190ee38ea011cab90045293e5528a54949b2a845294a4995322942522cac1149d28e65568a4c94672af45244a1f956a291250eca9d1471286e5488a3294332a2450f4a1795622872505ca8d1435280e54a8a1893472aa450b477f88ea1dfa04dca85141501065418a02805f00bc020403794fa00da012c0251345013e017804e809b00bc026404b813e00e4025401b8036026a00cc0190135005e00b809a80472bf40114a5595d2008a529cae50045294656e8022949f2c140114a4d95e2008a524cb010045291657c802294732b840114a3395aa008a50fcacd0045287657a802294372b440114a1995b2008a50bcaed0045282e564802294072b1c01140918122008a047c08f0045011e0238022808b011401140418082008a01bc0370045268e53d80228127024c01140438086008a031c9a300c5004e4d18012810f282c04349279416249a4a6ca391299240e51c890291d328e447448e5947223924e9ca3913a5252e52a894a928329544a048e194aa23824c5ca551315254e52a895292472954491491b94aa246a47dca5511f51db6533876c93fb299c51949f994ce280a4e8ca6713a125ae533896a92a3299c4a8491994ce24624cdca65133525a6532896892af29944ab491f94ca247a4d9ca5d136524f652e893c93ef29b4773493f94da24fa0cdca6d033527ce53689f8931f29b44c749b194ee26c248aca77122926be53b89f6922326bc4884995935e2652499c9af1265243e50b890e8183285c06049dd942e27f24edca1713e5135e52284d6859b29141664223948a088a43aca5310e926d652888749367293443a49b1949221d24b9ca4f10e91db650c876c929b28743b6494b94361db24a1ca1f0ed9177e4ee85de9283276c2ef44d7936a135a49fc9b109ad24f64d984d6859b25cc1664223929a088a48ac94b0445066e49e819a9223250c0cd490f9282066a483c93f0335030648a80c0810f24440434903921e021a031c90700c52406480806291d3240c031401391d2004a472c8e50025238647080129f0b1e5c3ce8bc69b13006c6c44f3190fa2ff2692c0a91a493bee0238efa9adf230c6b747898ec61e2277cc0471df13c161a88f049dd70f047754d0d869234326c6c7a51b190c860518320863f028c18f41ef814207ba0f9c0a103e507c605081f081d300a407440eb805203aa18ec0a3063908e60158238822700ec089411180760442129c03d04a5143601f850c8a2300fc288450f807e143a277c02d09dd13c601684f08b7702942dd404b804e012a2dec0a50b79039e01480e69e3b22fc7984ee9879e244a741c3cb1e39362e0568ee898bf19547414c1b808e306a2e4c0351b15146e023851a8a3f011c28f451d808e1472027c041009d171e05685c6820302b42e4403180620402082c0310209040e0188102820f00c4083433781560cda19ac0ab0669081e0548206841b02a4106420f8152083a026c04100990826054820889f3011c62f41278086049a19cc03509f10426018810884db02ac19c420b8152082a126c04504d900ce019824c9e3302a478c4f2d80623cb2714c5711c513e0e1a78f069f0307b41d184949eff06bc3738f7d80e211827bdc81311613de672e8bba9eef14643ca4c878eba1d5c1028662949729b45258c869eeb1fbc4524f738b561674435459f90ca167c4364f0d88ea3c327b8c55110661f3a7b7cd2d179928be5228a2e94d729ac43e4f6d848e0a3a7b5c36512ff29744bf4f698df62f3a7a7c2470ee528ae5368a2a9217067425e48ff9ea6207c043890b14ce23fc7a787e30fc2018a7b3c7f70f9e3d962b8877094d729ac52c4f6383aa10227b0c5d517993d7e06c81349a4b229469288a69ebb1fc43f980729eb730b44524f59854e101a7abc1971125242648480869eab0b541594f538d6a3d4621888929e9f22444478431085e1acc0314f4d8dee22ca7a5c0df08620d9a7a4c19706cd3d1e1138406920b018c50589049e8b1bec7a1c5d50c513d063ed88909e7f1a7c5e74f3d90ca15ec4354f3b839e130279cccf313d93cde27d86409e6b1acc4474f33840612fa46ec8dd002526ee52a89ba9373299c4dc4f31887a22924f7ca5d13de18aa797c4fb0c5d3cb6062819f020d3cae116822b080d3ca615984069e4f13ec3c64f258d3e) (ReplayFast.packedGroup 6 0x203c40d87ff1d66218c4328ff30662360481c4ffd8b6a1caa7f9ca991b1e2eca558cde9115e3fcc4078ab10f1a146481f9041208e3ff43d19002a09b139c825c7750ee2412616f8032a08f22bc7f98813208b2dcc821c7a9178d41063ff8862a07f366c2e34ab195622cc45d88cf71ca540e677b8d9b207140f65ba8fcf181d40ee18d8492a073334c4555037823a0e5a81ac41b206708dc1b2502f844640ae3268880a02f2fd45ff8c111aae301a7fdc31b14cd363e3fa8d8f1dee228a0b0c5dd0bb605846124fb587862e9a6c7c80b114a0b7416987770fa21f5427a85a51b1d394e45988af08d23fec702881b1805088e7ce82231ca62f6c5fa8bff171e2c0c59f8be916ee173434d88b308e211bc2348bb9196e304c1d4887d14b229846638a150bfe038c7d34e5393d63e747298bcd17ce2da45918ae717ba2e045ef85cf0d360ea443e8a5914c2331c4f98a150bfe19e445980e302c23ed2729cf9d202e394c5c488b3115e3814234880f10362e2c5bd902b170d394e7ce89eb202e40cc2ea8e5316da2ff45fc83a91d6a3cc48178bf6a0672f3c5b58bf317de17341d48eb510fa2fb4817ca57190640b63149027915e407627d8dd29ca7394c75a8b710f3e302a729c5d5116622bc234880f204e381480e902d0d3640bc72987ff10c61dc42d784e720631cac68c85fc9ca722bc4078e5316e523ae4758a56a05f2edc8158c0ea05b2ea45eb902b8ffe21943c78773066209a4019501d980a40745b78c0307521a6c3ff886310fa16bc5309029942a1caa813c8af101e2dc46058c011ca70ea443e878d1ca6295a812cbd5204738145eb50158fea1f3c45188a518ae4052810cbe51a9a2f8280fcfe5116540765e98eb517a9406e30083692033139c1198774a02f1fd445188a50ee215f480ac1af0dbd404e4598469196e2ec2808c8f71cb9403e5fd8d4d17ed4036071869b0bfd2a966a68bc68447088c5528bff17d232dc68e8bb89fcf30446a68c06954b2a945c28fe717012a967ce8aa51f95402e6f48bae9f9f0c6c1d08492954b3e745528fcf196e34745d6500582ce03a4800c91b12713f6e3d08bbe9f9f3f3c65b8fda9f9f34748008fcf1102220c80287ff15521dc427a860f11560b740199009844a383c3c790078b52146a802ce0507862ed27e7cfcf0ec62ac45988bb11c0a300c3ff877109ee2204669860f115540068008ffd0ffe1dc4440860f1145400e5d38bc5153a2c747e3500191060f0c7e8c7a7174d3f3e2ea833d10f617d46eb89f7136226d427d89ed142225ec4ee862b116622bc3968fd1101e08cc3c68fcf15523fee7fd88151ffb30245da8b3915723f1a7fdcab116622ec47e38c009f9f381440d8c0315531ffc3b942238bea3e741118bf517fe2e3c6098be916ee175419e83a910fa296469f89f31f9e27da111c223170a2e0c5c08fdf16222a447e38b8915523b2c5c54aa995222c4467b42239f3a088c552cb25154a22cc4578469101e2eac7e38be31c0a206c5f28ffb17c1088e7ce822315523ff27ffc7a316c93ff65468b0d116622bc234880f16c63f1c5b887631c0a2dbc7fd8b7295533e7455482229653179427a84e495533ff44f98d3f10de22cc4578469101e3fcc1d48fff15522ca45d68fc710fa2fbc52b876319062fb479386289fff0ea464f88b308d211bc23888af10de17d47e78aef16562ab45968baf1f8e2fe43b4876b0f76207c33e890d02c623827e7c3a9193e22cc234846f08e222bc437887d14ae29846418a150c5218ac7e6803f09a61e1c2ca8fd1121a08d47e7894a84470cf41118b6b0baa375c27d88af0f06203c3c68b6e84470cf47fe89f70baa175c2ec8aa715d62c9c5548b2917e60ea443e8a5f116622bc238846f08d2203c5d68fc717de206c40f8bed121a23843c782350532093c1114ffd94b222cc2348ff51fe722bc4078bb71fe6381440d8c0f180a3fee3ff877110c61e3427b8ff98b36171a7e7c8e10f763f3a7fbc47108de30d27f8c33d0baa22cc23489b513ba276c4d8897b141e3fc46eb4ff5875221f27f9cabd167a3f1c6054ff19fa218aa7f7ccb717553fb644283c307922d227f5c65b1fd30f244424fe79a5a3f962348fe3996e2dea7f0c10b072d3f7e68e8b7a9fbb058c6174fdb9a3a2d8a7ecc8dd124204427ebc65b1f7d3f460e18fcd007e11bc45785951206242448e89491fae19e4397815f1fa13f5e19e86a10d3a23f420d836b187a02c41d380e89fab37a47e9ccb717713f461f381ef074e30f27e7c0b90cf9322601f846f115e1654644850e9f9b029405087329f9737a47e4ccb7175d3f1e7dc86db0db23f166168cd311493f0e594801b002e00644d14fb789a616242ff85fd01ba14842b18fb69f830cf44fb4fbf87b622127decfa502c93eee0db80b9030e05927dcc8a3114e11446164fb789de26dc4df88d90ece143a7dac46f08d23e9a7d9c46f1d753ec61a8824c9f5f07bc474894893a707bc29e89d312913eb665b8bac9f572b2c5838b531f4e2d427d4c94503dd3e9e2e7869b0e561cbc6718903129207bc0c3818f0cf217fc6fc89fa9f4b0f8c6114fa38baa18aa7d0c72f1a8e1ab461a4f9f9f3e0ebc1d28b5e9f3f2d8c1d48b7a9f3b3e6c5f586fb17bd3e6e37686f117b93e6630d84d90c893e5e5fe869f17e53e561578c369f272aec5fe8aff1676)))) (q (q (q (ReplayFast.packedGroup 6 0x42de84988af0dd21bdc37a86f1217632dc458846908de0cf454c8b19162e2b6c5d589030bd242dc4928f0101c61a641b48ccd1306174c69a8113026e01245d350bb915e1bc437a86f70dd2424c0158235046e32dc458846908de0cf454c8b19162e2b6c5d5890d184617a48438f011452202c4528411216e038c1b38983199e36cc2e885d311c135963668d64a17309cc42750b7969219547f650b5953242ce4058a28a1571744851c7691365424e6b88b0d151a42ac37486f116d217a47808a290d9a1b2c19e83e12126203c45690a316c6104c8578b432163038c7c08d4906cd42be2f486550c86190408d811702fe1a5c2d084df0aae2c14856cc2d054a1f42849cb0d151a42ac37486f116d217a47808a290d9638245b18cd3114a0b6c4588463212542ae457906921472a345868d6f16e6204c85150a98b9a18aa853ce5d16c942962e689b2a14738d45b85047867a1074781c0e506cd37061118dc11e06411a850c01b002e011284fc36703120fc280ad09d0ed2405284ec7c30ac21f1a824c7750ee20894824509b87c625ac14e83f50166059a84bc7f90eed3f5652c8a631a7e263c47a8fd49e073c0c8488bd8a12b07bc398509193722d9a7eac33d08d2104c84b4f038d8e229c45182e10bc637141f090910dd23c0c6d1868f00d2023460a8fd50c39424636388a30bc637141f088b308d242446b38e078fea1ffc7038b34a1231b1c45388a305c2178c6e28b1908ae3c040d081ab0d2a18742d18fd58fea38a26e0c2231b822f6c7ea86f120562fa2721c3c916b9370619e86691b822c845508b67163e2b8c72186e90dee1bd43788bcd0bd23c043658a29212a359c4058ba908d2104c84888b11352269c4bf898f06ce0fc41f780b3031242661798780a12f0d9c1f884931f0212540598187062603a448d890ca12b0e7c1d388850caa2d32849c3c3097542465508b21114a104466982d9175211a42498f8111620c6c5a6880f17ae19544348ff90c813c0645388a31e021a42802cde917513f1605990049c872a845908de9175235bc5eb8e0517aa38d67dc86cb0d9a3f126e0c3e10bc61b1c45388a305c2423c0348e431d2238d460a8dc0a11f1b1c45388a305c2178c6e28f030fea202403981a103561a5430e908d8b4638a2721c6c7114e228c17083e100ca2c9472184569c6b0b846e2864d1d22185c0d5857f08ae38d4039422384462d7c288c511171a422e3d48b7ca0e70b740194511970a2e0c376901e844714445b6822320c5415e38086ff20ae40563b588dd2116308a558c8290f19088e558851117a22fac2e78b6d17fe088c31083e1202a420c5a980e3211a260c69f8ccf1a6a269c30085ff09ce1a648398bf911021dd43b88d870ffe0b7c0248bfb006604dc40982250452042c6e8cdd11161423619e836708263f22845c46f211320844585085a1062d4a839cb2d155a3ee445388a3175e10443f78cc2a02b0e7c1d388850caa2d4a4e0cbf7102a2fea288c33d1562088c83985110752270437686f70dea2f3c5538aeb164e2fd443e8a5914c2331c69f8a15210a308c4868909128a40544fb9041210e36cc2fe85ff099a039406e8c3311c2158c10c87351b8e07ba843c6b10d5a30ca820c3a9206b0cf481a5015979e2c9c5758aa707520cf42e885d311c208d46e38369187a039407185f7083607bc61987351f5716d45df49c1a0e60ea44e0887d14b2298450a88af1f562fd4407901517de381440d8bf120822fb27d5c8b308d211bc2388fcd115e27cc663833d0b9e1a6c83f8fa713ee19dc2fe85ff0e5e002c03f87bb0abe03944e949c1a0e626e63d48bba8a2314445ed8bf518261bb4459846920fe2ee483b8b5c8a230cf43108fab0dda1bdc37a8bcf154e2bac5938bf3210a308c48689091372248c4e0908316a20e9c0719087211233346d9823713be27944f489b1139626141b3841d11fa2efc02484ed0b6a14ac3d084d30a21422607183a7067a1c9435886ad11fa106c11b836d12f6260c4d88ccf1a6a18046b084cd09dd421e37b86ed0ba2174c5758aa711ba08d419e8621074e038c1b489831a6a2efc0248113026d421623788b1101e208480a8bee9bbf08d411b8ddea10719544404fab916611a47d58fad17e5420666586049f5722bc40788b308d211bc238833d1f562f6457f8b3b0b9e1a6c83f8fa7142628444d989f30cee1eec80a8c0aa0fb191432185170a261c6c04a824c9f5722bc40788b308d211bc238833d20fa173c34d907f1fda19547d59015142628445ab89b313e61eec33b507f8d36173c19e83a701c636cc4ef89e9135e261433c83e706cd33361d380e3199a36ca83ec8b308d241ee65b8ba8a0f317442e988d8a0ef19547df50759cba2d627bccf7917ad41ce5bb8b6b0dda22bc407901516e23ad47028b6f16e64106668903f208141c608e8152a0df11a465b8b62a0db37a45bd45dd8bba2382835cb7d0b722e2a834cde916c5419e5978af3186940be290872a956340bc558906596da418e8278bfca0c31784327905f823a190a558cab1205e1bb482ecb6b20b72fcc82cc7a9177d415e3b485db13ed41560f78734a0a7193c30b50519d6a2fda827c7a917812ac681782231562411e5bb90399826394e3d48bca9563394c55850038d3a3ff27f9c79f1d671e745b24e538ef622cc4578e5308d2) (ReplayFast.packedGroup 6 0x7a439281670ba63332866c0b9022542de3c6851718cd3e8607183a7157e2cfc581833d0cd20f8446d8a5914c234fc50a9047206a0d9c1b48411082608d41b18bb9216e118c238846f101e22b485a8fa11ab2207c40b81df180e303460884bf06620cac3f687d10f1e3ece11582b094b711c47d9404b96ee012c1d48c1307423f4a025cb770cd2012c6098a5b177211a48418d2d17d142c637490158bd2195482f4a5b8cd22ddc02588f9996e304a025cb3f160621f452c8d3f00962ee4234821f86c6371a025c87d14b234fc0948abf167e2c0c2428ed5187a2afc59f887d14b234fc81a8485160604a476a82f708de11c45308a15208e0c8437a8c23210e242447e88f9216a0f042318a5f1a0e331c19e841114b627dc25d821f062209ec2fe84ed00953b5643e8a591a7e40d48238a61142a08d41b190b708e211bc456832094b717345f4886f090a21f452c8d3f206a411c5308a1514ae04a455f8b3f16060cf417b846308e211bc1f283210dea0f0408e90b50736093c48a40359b8200d411148fb882642c2472c9e71c2900d601a88e511f62c345468b751ace3e7a47dc8e5073e00d41d483a1176e23ec52d4ab58bd22a0c13486490e26428252dca5b11612a0e1348519214123ee23188fb115e296e59e8abd1aca35bc6b18c0f185a204c60548fb967a2af437486f117ce17a47808a5b1ac5239601a833d0cd23b5424290d321b2435443e8a5914c234fc5158a15193a411c81a8c3d06d2104406e80e31506239417b847108de0f9419086f50de222b448488fd202a31dc55a8d671262229a190d0cd03de3e8217bc33d10fa296469f836901c6037481a9047193a298450a8a5f1a0e263c45888b30dee1bd417b90b51212308c47c894512ea23f41f1908703de059c39a83f70b6a16dc10d804b064209ea17bc2ed05e60bdc13d83f702ce1ea449c88fb0095437614983f4a1b70bcc61a50d9890a0cf4334802b046a08dc86a887d14b229846638d3f142a411c54188e5216e0d8c456847108de3e8486681ef01c642d46718d59103e1cac3568ddf120a435e4fb8601099a250a85ac87d14b2331c85a48e594fa2b146b3436390fa22cc37a86f71162296469f9047131e331c11a802b067a23944c78cc7046e08d4015833d0d5a421c6ef8905184627dc410882505e6250c26683ef06c61802541ca83013a359a867c669219d239681e88e50ba217f426689f691cb2394470893b121a059c86850d5957a2cf46b350d3961a2a346b350d185e60fda85bc87d14b234fc8238cc7115e22c437b86f508de42d6484890d184623f484384eb207a238276ac0350cd242dc85a86e90dee1bd43788ed5176e2c6458b8adb219222b485e90cf90fa296469f9047131e0cf445288a308221a641f883ef207a4262864c87d14b234fc81a904714c228546638a9715b62c5c19e88b108de24244868c23128a23f484384eb207a238411a836901c607bc39a85b5174d40f62e980dd19bd13ae2e884eb0bf93b5601a90b7216a1bc4374846911623b541f090bd00ca019c49890c89dab0cf42348413006a42dc458880f216a1bc437a86f70dd23b5461e897b130a34fc6558a63134e0fc41f784950926056c0c382f301420c4418d831510fa303c55d8aff17ce21a448485e911fa1a5c2ad90d09dab00d485b90b50dee1bd43788469116208cc37483e1114a228c77886990d9a3b5419e8469082642c4867898514c621f481e8b5aa19f0cf42348413216219a4823836701ba40f45ad8b07159621f452c898f07e242641f7503d901e104c234833d219e25ec4c28d3f1956298c4d383f110fa056c5f3903d0bd221a434b90d18b32171a867c80f082611a419e8669208e0d9c06e85f9132226a41f883ef092a124c0b382f301420c6c49d890310ca2bea2fccdf9139234cc43e8aff16762f9c2f4811d0c9213ec5e485f90bfa42fe27387768bf300ac6ef85f90b6a09dc29550b5867a22cc238846f08d22edc58c8b1715b62a5c43e8a5914c234fc50a9047206a3e8486681ef01c642fc1b390b50822229a866c945128e242484390cb99c61caa85fca9715b62c5c0718369046a42fa861d0ab053942de19e866916162b3c5ba8b6308d2104c43e88b11166296437b86f51a7e263c823836707e20fbc06e9098806b35c401a50939422397252dc8a114520b6c25d406b9612317c5924035996e424c85b803507c2432c52d86e90de222b485e83e12196203c45288a308223bc43668c3d08ae34fc16c82d3134e2194407806b176a204c3e88bb280d73e04249831b00d5296e849803514b622cc23490c294b7203c1f088a51146104434c86cd187a115c4c182b705b22854459847108de11a452d90c591be2d2252dca9715b62c5c397872b03d216bc2d98869176900d611990c514b62294451844f0c0e28a401a8778a18b08dc11a802b07c2431437486f1219642f486350cb80ca019c30390c988ae229a85ed0bd0fea202c3ff8a291e0217a45f2881317c5431e1198772a15f20545d84c7582ce31d414e406b80d62d648578be4a18b0cf44598469162e2b6c44183c9169242fc861c7f50ffe43065d98e05176942fe45288a308221a6407183671306333c50a8db30c0a1cbc395907903d2158c47e4a5ba17a359c52d87f51672204c59a50bd8fea1ffc55a8813157142ee5d988131769)) (q (ReplayFast.packedGroup 6 0x3d4c66d801516b62b2c5438cbd88d211bc2388cbc99b70cf43788eff223e336c55d4eff807e00ec77f8afea23f3a4c359841f11223d4c3349118a23b30f481a911b846a30ba88cc6f1132211a42378471067a44248748c33206a0afc4bd83f51906059c88bc5d9017218aa00ace930d663d4c234846f08e200545f38aa315ce32f643e8a591a7e40d46198c230dea43a200ace930d3211a423185e9197a005456d8ae307824456327811d072e0d441a98ae10c2d32f654f8a970c9e0f0408e8397197a444e27a8616a22330cc4828c23146a443e40b87e8a21b0cf481a836711d202cc49d8166802b11c423784691ea644242f48991083e22443ec8e930d66118c334833d07c2047488688af21d2203c47f8c33206a0afc4c283f514c6059c43e80af17b22af45db8c0b0c9e41841e087d1002a2c14115839aa1d3284c4a390e91845443623784710dd21bd48308c2317b230cc885ccd920814426509893b126a240c4a286f521d3338c0f787329f9306e43974529806a14a48748b6d20ca3f2488483a1074e2ebc5a990771dfa2f7a884c8b3067a107c0e0870507e22f7c4c8897f06ce038c8424fc9a0ca3f246b888b1220f0cf420f82f307de26444ca897f14ea441661e8891220708cc74f4fc9a0ca2db43348aef15562cac87f83a11f91440619e8a6f14d225fc4d98cab07e20fbc11087bd053a017411b816701ba0daa87fcd2921fb0cf420f8903121224ec87e8e9311221adc35c88fd195b40d415f8cad12f543f619e8a6f14d225fc65590f707e143ce8278b6ca1d30cf420f86af1d2629a465583f107de22c445982f321d2253a875d015175543a63578e9314d222cc37a86f71162107c19e8cab07de0bcc1f88a73142a29bc4bf8df90cd2316c87690e916162b3c4818c231276059c072836b0bfe08547d050e99bf243b445986f50dee1ba445882f31a5a25fc334833d21d20e841d390eb160e2b2c87950fb81ca0daa875d0ed0cd243ac80a8b2321e7240c611893b21e543ae56d907715cd43a66fc90ed11661bdc37488b105e634b44bf833d187a411c81a8367046a038c874901521d5253e37a86f70d5e3a4c537897f1bf219a419e841f21b22c2c56789091846253c1f190ed02ce0174072836b21f3085411c50d98cd2436287bc33d208e0d9c87ac0dd02cd43663578e9314de25fc6fc833d083e316c86c83a915fe2cec61183e321da43ce0b380e521e30dac2ff90ef846a3e82876c5d301ba17fa86cc6af1d2629bc6fc8c5b14e62854699897f067a107c43e8c3d208e40d41b38aff167608d406e87fc8a5300d423490d90a523f22650c703194143162ca8628a0df1c0c6ac4529a18a41ba099cacf15162c2c43d833d09d62424611890d130e0f8c49183b501c636cc1b586051c2a174c7d08113042a0fd40b381e916ca1cd42948132a18b11a487683a7196e4312876c6af1d2629cc50a8a6f190a25fc6fc846908de11c419e841f193a30f4823903506ce08d406e80e321de43b458b8adb0ff943be37885cd0c563f3401d87fca1db43a483b90eb95ce2c8c3fe50e9960e2b2c3fe50d988d211bc238846311160f8486c8b6d16162b3c5ba8b630d5e3a4c5378a731a66285443e88db073e2d0c2c690e78dd21bc45b485e9023a0e5c324835106a6282c5b285170f3a2dba86cc46f08e219a486c8aef15562cac5fe83a910fa43861d4833d083e296452b8cf31a7e263c7498891208230f482383670ada08d406e85f711fa240447089b1126a25a43b48167053a0fd286cc46908de11c4231888b07c21abc7498a73142a41ac1cf83a9074e2bfc59d8bb716b6432c2c6c72f115e1cac0ef858d097a130448482d9128a117c0c281eea1972af423186e90de22f9c2f4811d072e19241a88353152a2f2428b90bd8f423012835c6af1d2629cc50a8a6f1a6625fc6fc846f08e20cf420f8c3d208e40d464e8367046a037443e8aff16761ff611184eb8dea432a111c90909d6308a01ac223006a2e3c5c28b5f217a2e347f287fd21c243645bd47fd8ffa22ca548c5b30e551ff65888a910dd21bc45c085e91e021a6451490e116f6420c5a281ed1162203c3fe88a508220b6424a89ab142a1cd42d7886920d543965c58815170d1ff63fe880721c72e244098b8aa1c32c445488d6f1c6a2e2c7bd8b88a1bf038409d50d9875a2d148418d2d1701433e2cf85c6a167229c85988a4a17b2e3c8678b1115222e145af8d6716f63e7c43e8a6311ea22c44598d2d101e1ba485e88a511461044514849305b20c6c4328b8aa19f2e3c5888a9108d2359c5bd4f319212308c8438f311f42337a798c0e101b613ae47e84eb11b926b615f83f491f31bc48544035844600d45ff8b2d11f2423c5e848f996da2cac5558aef067a19a447c8baf08260e844d68aad06ce038c46f8b529b832fdc40d8bf8955b0e842098469067a25ec4c18d3f1956333c4d383f107de22c44598495092607041798597030e0c544848c23000a251447e83e3141a07c40b3870701c6176470a85690c0126b65b688f9175e2ff423483a108262cac57783e1116222cc79889ad14c61ffc47a8cc2935b165c209887d219e298c0dd89ac91f32cb45568d6680972fec4098bf8806b0cf41118dc1006a2ddc0258b5d074e23e45dc846911f543568438db31f4317442e988dc91f33e8447c50d38382) (ReplayFast.packedGroup 6 0x2b3c5458b0b101e23fc8928b70a1d324848748c23190a16548a5c62f0c5202f4088510f8dd21bc48308b689a8b2b3c5458b0b08d211bc238841f221e21f452c8a6119e634fc4c78d351d263d4c4488c3d0d660b247af8c33120a22bc6118a351a89443e5678a8b1616107c43e8a5914c233cc69f8a151d263d4c4488c3d0d660b2489b412d8a5200d40968d71221d452605885d90c5544de61991371845451640d8c04a21f00d41f08529025a0ea45ec83a716b61eac2348bb716762bfc55d839f08de11c4231833d083e222c884897f190a443c5398a150b1a1a6435986b52289443e1cf83a9074e2f648848c8512fe2d6c3d5846908de11c419e841f1d263d4c34c86b3229228444c7910f115d45261d383a916762bfc55d9145a2822f248a28919186644ac8a3c23706d545164a38c2303de450e2d88732a2830ea489680d7226709d41b55131823a0e5c654839b06a20d4c30b84d90089443e1f0841f11221f64749869917b22d6c2348bb716762bfc59e8abd157611bc2388463067a203c47f8c0b221e44c43e887cf009e0a44532855107ea1ddc0ad86131b461c740ec81fb029d44c65ec85e3167a2af48968ae501f603c430b87d1146613dc1528072a21f418408e87150e260e5c1cd83510fa20c0c850510996b61eac2f18b3b15fe2cf455d846908de11c42318669067a107c1f0899114de39a48748e93112222bc88486990d661f6440788ff1866302c15f83f502b6059c5728da30d2a02bc3e885a3146608ac155839b023200623d5c6e90de241845f3412d802a11a40968cb7162d04b62348669025a1eac5138cb715b5289e20f833d12fe0d9c06c8f4b187a08d481a8c9d10f611bc238910f14e229a45398a2f1956285429888af144e443447e83f512d244cc4844a27915e11bc238833d083e1acc275872b010e308c2d985b5144e44c484d453188de11c419e841f0dea22b44868c2311c230cc84d85310fc21da43e0510f883e0cf44bf8f4b206a327423784711d26224435988fd120a242451a86f5115e351647f910e8f5725fc20f833d06ce21ec23486691a8a29cc50a911f0f561ad40c7872f0dd21bc489a913f9fda44f6326865b169d1eae6a28a73142a29a4655897f206a0cf464e846908de11c43d591378dea13ac67186b31f5e1cca3d5c41f12fe30f411a833d06ce40d464e8903010e308c48e8949144e30cc84d80e903de1acc05b8735136616cc2da87630f55351620f897f187a08d419e8367206a3274234846f08e23a4c7a988910d66443447e8c3311d225a44a3891d03de03a400380b7121226cc37a911907ea264c50a8d44a2331edc14e412d8cd226445098a6f1d261a6427e898112f6260c6838c831a6a4464096803f007600e457181370272035c3928e910c5e2b9a096d0131d261acc20f88911ea619a47af812ca02700a40138001026d04b64578c83083e22443ec8e930d663d4c23784710cd223fc3be8ce31ab2165440b8733025a44da7f7c54b0b8d04b6457880f08d244ec11b82c520563fbc317812d04f6093c3c79012a277241489cca350fd144de89b8bd48efb11bc2388903184624ec3be5137901e161440b8bd710c61f3c2b7c56f0b8d3d7e2378471067a1bd437887251206308c67e893b124a30cc15f83f502ce43347af511988d2446488fcadb15c63f5c56551198cd213f44bd8a6f1d261acc34c841f11223d4c4c8846908de11c4884911f21d222bc88c877d150e3f5c54b477d9d261acc20f88911ea611bc238833d186623fc15f83f502ce02fc006800f13621df43b6511988d219a454f8ba9169a446483b8bcca23f11a42378471067a107c37486f50de2308c89a911f150e2a5c83b8aa2a26b2d3480a8bcc89fb29bc74986b30d32107c4488f53132211bc238833d193a30f481a836719b6443411a88fd01ae2b8c1fa89691d220a7457387b31be1005600a8a6f1a6613f443e8b3a89fb0054537897f14e628545348cab14e228bc6998c85139213f2899c81f053913f620f833d06ce11a443e8bb709fa1ad47a5818f16b61cbc897c3c1219513f643e8bd9083e30f411a833d06ce40d464e8669225e1a6435984fca25f2bfc2378471067a107c2758087121a308c5138c3321361f84897872b115e38142da913190361eaa897caff0dd21bc44568be720c22d6c06c88e10ed214c43e040159d263d4c34c86b3225200544bf89c9190a34cc27e512d97b2178c30c44fda2520cf464e903511d2247420f836701ae30cc237847110fa2f6457f85e318461bd430c861d09ce2f242d8912b01b2012488e84fd0a5544ae5ec80e916b602dc058864f0c562f9a894cb3b22231ea458d4015867a00548888029004e000464e9127930634d409b5111802a264474986b3083e22447a9846f08e219a419e91110076002401c8aff10fa29645308d3f1a6a40d48868139120a0fd43928971115e1ecc14e51258fa2448e5328772a24301245e451118cd2336c4c28a631322107c44887d91d261acc34c8f5308de11c41f0887d17b22af42f19121115e203c47f8c0b22220adc57288790fa20d441a9809105614446457846f08e24442890c46f08e20cf420f86e90dea308c88fcc33057e0fd40ad8da299b7264474986b31ea611bc238833d083e30f481a910d046a30cc48283f5184625c437a829d11fe22ba00ace930d66))) (q (q (ReplayFast.packedGroup 6 0x16324e9c01300160ea41d389d31f962ff47d68b52a0fb33cc7494fcb99322fcc5a88fad9f5a22ca4e9c013074e0ea400589d317fa2d4c7d68fca93a7004c1cf888300260e7c1d083a9074e00d400589d3227e11bc238846307c2222c7cb8aff16762edc7498a73142a1632831c5e1023a0e6c1cb835106a641f454a49d388de11c423183e11116281479f8e9314de29a453989af142a418c37688af13a62c7c571858d1751274e3768df908e20cf42e789b30cee19e42c887bb09aa057c2fe872f0e56158c4e9506395d62c9c5d68b510b1a3eb68418f9c9e7f1abc79f4a0588de11c419e8bd917e63e5c57f8b3b0b9e1bb47498a6f14d229cc4d989af142a19dc33c88af0b221eec26a815f000a240c4ea89490a7a07bc2ae87308027002c19e8035083e004c5b68b0b15162b3c5b5869f0dda3264749847108de11a45378a6914e62d8c4bf8c851a6626bc50a8c3d06ce22bc43e8b75078628145b38feb110a2d0c326872f16d204ac7d14a058b9e03744d98677043245ba009c00b006a004c50290631f5a2f44459902b1f393eb65f5833d083e1a947498a6f12fe0d9c45980e3210a3e72513ca59131e0fc433688b28027002c01a801319322a9c593915110fa2fcc64c8b2715d62a9c84f8a2722c22d42513cc991a5a420c5ee401388d245dc009898514ea3a4c34f8fac899724044dd84ca8027004c8bb846908de11c419e841f193a30f481a8367046a289c34f86ed1d2629bc5348a73190a26bc50a911f22be03643768fcd0e5e45e4095803f0c5e40ac573511f9d2629cc50a85f5223e3ea67e684eb0e5e24240c78fa8944f17d45758b2709fa3fac5138b50a2ef11a4237847108c60cf420f888b07c223bc34f8e9314de29a4539897f1a6626bc50a8c9d187a40d41b3823510fa2bfc59d917722f7457c06c91798dda13ac3958c23186623742ae85db0ced45de5db8b3b15fe1bb45ad83c10b1923be5f98dad164e2bac5538cd911de336a009c33d083e004c64c8aa715d62c9c5e786af1d2629a465583ef116222cc69482f30dee43f26a1c6af1d2629bc699887d1a8622ca009c46922ea41ec19e841f0d5e3a4c5378a6914e625fc4d78a15193a30f4823903506ce08d406e91770dda173c4578677136616443dd84d522f214f44ea80631586004a8bcc55d0e5545de06e86af1d2629cc50a8a6f1bf211bc2388aeb164e1ff28bad06b179e2f648b9c69f22e336b4749516f8b2213546124a07837a02e40b344cb940e308c281910d0c52132c278516d838606e409c510d8b62140c2954a07838e1bbc6114529837e4432005c5290cd200d40058b6d17a228143c083a907420e9c5fe8a07175d1e065958aab15de0cf420f90db14de29a44bf8cab06ce0fc445888b31a520624059910703821e028b5c3e302cd436e19e841f1d2622442b68cad129a06340cb83f1209f0d9c678c97f1321281e7eb8b52940b11a45d7904f196e2ff24a6c6bb11d22812096c56d067a107c35d8a01140e281449a8063206a0afc3f1897b07ea059c006800f017e1e7c4a689b0801714a43348035025a002c5b390db19e222ca8b4c019141533c61cf86f116d2459c6788b74a2cf0eac887d10f1685436e459909f159e2c2c19e841f0dee1bd486d8a6f14d225fc655836707e20fbc45880b32131436e3788b690dea1bdc84f8acf15162c2c20f8e9311221acc7b7887d20562dd27b7c33d14b234fc4c78c3d07de22c416490da80173dbc00583a907420e9c89f88b2a2cb02cc0744e79967a2af42f1906122621c54389847b1cf1458e00c8a32a27f1bc489f87ab8f562d6a005cf6f0cd20cf420f909f22ae45645378a6912fe32ac64e8c3d206a0d9c1f883ef1a5a22c4459823501660bcc37b8167127224ec48d896f01d20a743de89b31282002c8ae902b164545664598e9b9d261c9437886e90d320cf420f916322b2027c59190611d2231b458380d702163a6c09c51599d261c9437886f70dd2107c4488cad0d66427c19e915911d2001c01d803915ce24ec830816715960fc409c892d1321427e19e841f213d455e334833d083e455c5378a69125a25fc6558c9d187a40d41b383f107de34b445888b3046a02cc17986f702ce24e449d891b124625bc0748113053a1ef44d9894100164574050809f0271455e334912911663a4c20f86e90de21c948ab916399fa2a8c8308a86a2af45448ac887d15fd3dbe8aa915707420e9c5d48b4d20ee3dba84fcf5314de29a44bf8cab213d455e5718b1f153e19a419e915722be45868ae88b2a2bf3d4c60f8f4aa2bb1bd437b833d083e45645378a6912fe32ac1b383f107de22c48adc0d92131456637a86f7083e3a4c44886b3195a30cc4828c23146a22c441088190fd132b619e8caca2af34b412a9134a2ab2c7c54f866917b20ea443e9151867a107c52c8cf31a7e263c7498f5307e222cc35986f7221904b6294803508d204b45b19151196e2dd28a9ca73142a1cba7fec6b31ff945463348d45073e0eac5b38b43221e178c2348b63159e2a34585846f08e2118c44583e1229a29bc5398c85142a22bc2c686990d661ad48988b69229f453c6a3859503de18bc31489450bb2247c088514f88d211bc2388903000a25244ec81ef0e6621242de85250c5e18a405e8a5aa29b2d9c5a1910f083e22448a688aea263193c898514d8fb2) (ReplayFast.packedGroup 6 0x1ff45ed8b1f15c62f6446d908b9faa41565d488c30f4a2f5a6e5c33d083a372a3fec3a70dea1bdc334833d01c6241c3fe88b106c6304c55d8aff11f62edc4618c0f103241546fc897f21da40d48238369046a088a47dc33d11f541563748669074e038c483836315762af459e8aff13221bc45f385e90dee1bd4611908b101e0cf440a8813181641540c2841d185a3ac41f7505598162bfc1d380e3120e308c1f18a1313222aec334833d0b661cd482a90d307ee42c61488f08a0ab25ac1f1833d046a0a747d090d507ee277c0b389b1001e1db21b1c0e3074e1bd437b833d11b63cc452c807d1a7e0d8c1b44907814a028404f8735027624b450947fd88de038c1d386f50dee0cf47988abb15fe00d43fe8df912fe36cc87783688ffb1bd437b846f1e622bfc486892301c60e9c37887fd083a07a482389071306433469a81348ffb1ba437b86f508de3cc455d8aff0de22f9c50980e3074e1ff44959054a1170cf415b841b046e28a466686911f42056c86e50558bd2038c1d381290cce042c89081368ccf199c32147fd867a331c69f90ed206a0da411a87fc9e63038c1d3833d11b63fbc52c8a61198e34fc69a8c9f06d208d4798803b007204da02cc00b00b22ddc5858b0d151a2b3c5ba8b671686422c45988af08c611c42378469101e2d8c1e088c316e6381440b881516e224245b7894512ba41545b48df9190a17348768a5b0c55422e5a18acf15162c2c19e86f70dea2d9455a88b10f462dcc4618b631f3e104c81e887d14b2331c69f898f1b8e411c1f7821505760bcc1114ab588c611a45b183c121cd01660058059116611a455a8bdb17b22ea44618d5197ae1e8c5dd4ab5956a2cec6a88fcc956b22bc40788b308d211bc23884630b6e304c55e8b3d15fe2d6c5db83c11186303c7028817102a302c4848c05128a41546fc8c8521da296c4ae90a917cd25762f4811d072e0e6c782835304d62a5455a851712b9415619e899114261cbc0f78185083a061c61683f51d630a443e845b7916611a4237847107523fbc55c8ff514b2298469f8a15193e0c84397872b16062b6c0f788c3128e2bec2db8c3280b301642fcc9b917b101660058059116217e405280a116761cd46a8cd511fe90166234805920aa02940508eb09fcb17a482f45f9867a3f944bf85f9083a039489990468bf33f946998ff516b6304c4bf86f10dd20cf4845848508260e8446b8c3d06ce08cc3ff85f8a1173f946998ff5182642165db88c31b1a303a7f2c80f0de21ba419e89911fca107455c83ef07e2304c5ad8be70522056c2f4811d0d221a5c324889b0d96137c2d087d10aad3f9650989a913221bd437b8669067a3f9420983a109260fc4189908515fe308c1f1816721ee332c87650859fea296469f827318793f9637a86f70cd23b546098aff176e2f244618c0f103216e44848fe49dab0ea47fa8a591a7e327c17b8a518f522b7a17bc3a91daa0bda02cc46920aa294402c50559a663fd45db912f16b529463788ab916b629445f34ab9875221f4629904694a3039420e846908c61ba40278a51073e0f047e54a518bd20474324818514260e5c1a88353020e053c0ef8735120e056c34b84df143a2a545248a450b72230c55c4059942629442348fef15fe2edc5ad83c100b13fbe1d4910a80b3284c234846f0dea1bdc484894503de1cd402c83a918262f242dc8c0f11862eda02cc06100b232f48654a5188d211bc37886f50dee29445f48aa315ce2eac46189091fde2f9280fc5b320a92946528802d00522aec30283a91996327a528c46908de1bd437b8a51073e3f2c1e08acb153a24247f7c5b31fcb251482a4fcb915a11a437a86f721922eda528c46914a22bfc5818adb11861e9457d4a5188d211bc23186f50dee1ba401a8909186625140f787350b6616d45288a9d96ba2d244618b5894a317a408e83970c9229445e58a9d174e35bc5e3412f8842224415f83ee806b11c42378c228017002c01a812f16fe3f2c5c2901f0de240ac5c04fe388d229ea7e5c00b0a213eb607a81b09f4722cc23784711126223c39584eb0842159c61a43f387de0fcc1a281668a2314bc5c6412f96be14442978b8d16be04bc7d183ad1fc53e8e5c2852f168a2e347f28d2d116642c45c0452fa1162d7a097cb8516be04bc5c68fe50a5e29d447a8d2d11662e043749015168a3f8c53dc41903da1252297cb5f025e2e347f2852f1165274e58880170036006450d452f970a2d7c0978b8d0d5e224c2118421111e3f944588b850de22e042f486f50dee1f645878ad3151e203c2978c2318661f845c4858d94f621e2297c80f0b1904be5c286af161e2b4c547887d14b229846638cf3142a224c4478d0909d6104421084230fb22dec0978d2d116222cc5c0880f0dee14bc2c6c825104220645c38b8917161f3c4318cd11fdd14be6118087186628ec3f287e10f3e209a097c7d90d5e2c3c5698a8f07c2118c238846f184630cc3f287e10ace15ac5c58b890e6a17f40ef8fa1097e0844198832b05621f44414879f170d004e29786768017002c1f080351116004c1cf89d316da2c2c5678b6b0d3e1bb464c8e9308c611c4237846914de29cc5b18df9190a28547d68b670b1a2dd47f58b43110a19343978b69025e3e8a2c6cb6316da2dac3768acf16160e7c1d5858c9f5b1bb41cf85cf1b66)) (q (ReplayFast.packedGroup 6 0x368c0ad83f108261e941f345b78b6e002a55ccbad11862a763d28bf0923f247c08945b78f4a11a41f3c7a9174e230c5e340598de21ba400385b700161bc4374910f00b22c1c15ed0611645016637886e907ce0ea47fa86f10dea1bdc2fa8fd50dd21e9454e805911860af21b1c33d06c526967ce87fda0c22d422dbcb5d20c22fa21f3cacb20c22b9a166cb49057b41845d54059953a41845f240078016001c5ff8b6d17fa016415e88b280b32f445b68b2b15562bbc19e800b00b22fac37f870115723fbc7fa82cd14b21a8c336898f186600d461190d111610b362e78b6d07522cac5558aef067a3fd481e8a59198e34fc4f989f70bfa415c2738bf90fea1ddc1198a65187a1f543e8852d101e19ec1f388b080b32db41d48bd116562bbc3348ab91fea296469f898f059a22c4694855f082601622afc33d06ce0fc41f780dd03824262166cb6d057b11a402ccbaf11861e945fd4007867a002c0038059116622bc238846f08d20af45bb8b0b159e2dac5ba8b6716c6173c34d88c316e6381440b803513a20b341d58e5e857b22cc234846f08e222bc15e83a70abe2f6c54f8b1f15c62f645e78ba911b6230c7f78a5914c22f5c69f8a15102e372c01a8c330b661a74395455f916641fc3fe8bf30d621ab466642bd916611a44d288b3057a1a6c35886ad154e2bac5938bf307523fd46998cbc857b22cc234846f08e222bc19e82bd18262fcc57f8b3b176e230c6078e05102e00d417bc9d1059b173c7d38a13142237e44d989f30bfa19dc266855f0a790af67fa85b7043f298450a8fcc80b31bb437b86f5154e2bac5938b6b17ea2f3c5f982f71fde3fd455c821f14c211bc2348035142a240c5d690871292230c0f78bf10b661cd2003c00b0cd2016400388b3115e11c42378469057a2ddc5858a8b159e2dd45b38b630d62230c5b9881718460f8c8438d7d0756236c62982cc9afb22bc40a8b6f161622cc2378471159e205c481894908d22d8c5468b0d101e118c5a181ef078225745b485cd10921e3439984fb1d850b3620d833d10fa30f487b8a590576263c1fa42bd916611a415e82cd134934de3fa88a8859b0e9c459846908de11c445786b10d5a33346098abb15fe2cec5db88c3181e381440b8c0b1846421c20d8237062e40d44c08d3710860b3269bc80f2161333607183a7116611bc23888af067a236c7f78a5914c2331c69f8a15193e0da47e682351e62241403f8d59103e377c86b42bd916611a415e89a597b641545ec4363883a3d2218ec1ef0b661cca15ec8af101e22cc234846f08e219a419e86b1057a304c55d8aff16762d6c5db88c3181e381440b88151816308c4818c0507c6421c4a4831d083608dc0f78be70b9a0c841b580dd02ce296c31589ed131e42c41fa4321915e2054459847112f6260c64189b1142a18a439984d30b72322215ec8b308d211bc2388463115e0ea47f78ff514b2298469f8a15193e3f341908a7d158a2c0c77f8acb15ce2b6c46183c115f6257440a8af2800f1a6419e86e90dee1bd4378800716162a2c5678b7516ce2da42f4868f0d22056c796836316860eac46d80e314b234fc4c783670836421c01a82bd11610d8e3788b69159e2a345458b0d16161bd437b86e9156a22c415e89911a6621f41b18f9e857b0fdc1f882bd05e6421c61140078dea1bdc00383a7134a2f6c58f8ae317b2422c7fa4a918ada30ca4d2c3a70e4a038c4d2809f167604ec69b8ff4934b0e9c37886f50dee1ba434c8669067a0bdc6098abb15fe2f9c2f4869102b6269445888fb176e230c60788191846421c20d8d7d2069269617b8aff15761ab435883a70e461bd445680351f96421c461841b206a303c4c0897b13060c5c5218cab1a6a3d7c42740078de21bd437b86e90d32001c5908aa1163e2b8c5ec8b4d179a0ea47fa85e91faa1a3c3488ba91e5a0d8a254c96b05390d8e2f4811d0c92137c2d0804f06c61472003c7250de21ba434c84a92222001a254c33d157a2cf45ad8be70bd2047434786910c92056c79684df0b42013c28e831d06c62edc20983f1195626941d0849486c704741e0814f0952257218ecb3d157a118c234895d07822eda003c6ad0d621bc437a86f70dd21a64334833d07523fbc7fa8a591a7e263c64f908711fa24d418e821f000e059c1f884131da90c762318469006a2b6c53e8acb15ce0f042f4811d0d1e0e5c324835106a6137c02342f78dea1bdc798846f06c5087e1d48ff514b234fc64f821f05ed0166334833d0016016418e88b308e211bc2348a9116ee2c2c5458acf16ea2d9c5b183ab11b6038c4618a5914c22dcc69f8a15208e0d9c395841b0b652a46459846908de11c41d387fd17b62a7c58f8ae317b22ea446d8fef118629645308bd71a7e28546e58a908ffb0e9c459846908de11c4457833d01c6241c3fe8c1315762bfc5db88c3181e205c01a83e321a6106c11b9035199a25ec2e98fa119560a4c1fa805d02cd434e57f8abb074e038c48381291f26284c6fc897f21aa433611a83688ffb0e9c071890711b63cc45308a1509d50c7619e87fd16ee2c2c5458acf16ea2d9c1d588db01c6296452f8cc71a7e290c302904706ce0da42738413083608cc5b188c316e60c74458881316e243263fa8776863b1bd437b846f115a00d448485b3186625d42b5831d109d1ff637a86f7074e) (q (ReplayFast.packedGroup 6 0xf844078d430bc61b1c6e288b31a5a1ba489e868f1b46186430b857109b62ae407d80f1182a05fc0338097011e42b47144d438d8e002c00388bf0252350c4598d2d0dd228145d54d438d8e3334459815b0dd2368a2dbc0070b6e002a477c6e90de223ba560c33d0836451a4a7cc110f4e2f2a2dbc46908c60f8456085b70dd21bc416688bf16ba23be80a8be88b6f178c457894f101e196c76e85b716822ee446483db11de304436286c91c0a01cc606887914da0d4c1a88553152916de2f1865b1dba22bc40788bf11762c645da83c91c0a20545d985b717612b0623483e10252253c37486f115822ee45d586c714092b0645f83c319362fa2502ce911572368a4a7c5e3115e203c4a786c50c0e1b243638ac1177201cc4648c111c0a303443c8a6d06a60d442a98a44929f22bc40785e31b8a23bc5dc88bb176a381440a8bb317623e9c43c835306a2292471d85530d2a075455c8e910e3923be40785e3119222fc6088e05181a21e41a9835115ca291200acfd50d1d001e00580071116234c24288ef16ea2ff400a839f074e253c5ec8d4317e6281464c4d4397fa1abc7498a73142a29a46558a6f12fe37e420f833d1a8622cc45883f107de34a437b82f321b1350e5ad8b3b15fe2aec5fe833d08e211bc8658fa909d60dac2ff90ef0069253e4778b75000e002c44588d3002a0e9c5fe8485119e107c3d5894f1f2e350a73cc7ed0ee1351648d80e8929f23bc5ba80070016222c469801517fa0e9c3d588cf090a107c4a78d439d2629bc539897f142a22cc237847116762bfc59e8abd067a3ea4275872f06d62424119894503de0614634494f91de002c003888b11a62dd400a83a716b60e7c34c8e7917ce2ff435a86b30f5622cc2378471115e17d459d8aff1576121420f833d221243a44bf8c85123230cc11b836b2256450200acbfd16ea107c19e8d45002a2f646a186af1d2629a465583f107de22c44a788b29a8b2cec57f8abb17fa2dd4242841f067a43545f98f970dda3264749847108de29bc5348a7312fe26bc50a8c7306ce40d411a917b1f512ad646e803491df419400580071116234c242841f067a23bc1d483ab16162b3c5a18d4516ce1abc7498a6f14d229cc4bf8cab142a3dbc3768b6b156a22c41f883ef129f0bcc4a74d4591de0eac1d48acf1616002c003888b11a6121420f91671a8a2dac34f906a9a8b0ea48b383ab159e2c2c1cf841f1a8a41ae7498a6f14d229cc4bf8cab142a3dbe459846f08e20cf4275872f1f5200d4484836b12a225140f7805d030e43e41fa4d45916611bc2388463115e178c2fa8b43159e2a3458586990d661ad48988b69229a29bc5398c85142a453a477c00711de35148b98b6a9a8b2b3c5458b0b0cd235144598d290dee21f484f841f14b233cc74988910d663dba477c00720d623bc00a8c9922aa2f3a835c6af22e100568ba906b002923be00390d30dda4354477887d154e2c9c8a850d58bea005484f85f5002a455a869c5f5116600548b988eea1a317343148507179142c63bb909994ca1f5284ace5d1791415e0728e149fe317c47e5c35310f107a635081e89f2711a4793c4131f0132262dc8e5d03261cca003c00720c90f9e09c80d902250c861a8887883d3057c33c40599e4e452a003c0070bea002c1f08059116622bc2318469101e0f9c5ba8c1315762af459e8aff16762edc4618c0f1c0a20546058c0503d22d6c1e085b717e63cc45f3831d8baa3224459847108de22bc40b8903129211a40f785d5006a274448c8e05067a0c741908061083608dc1b580e9001e058c8a4853d13da27cc33e4c89867a0614350841d02be30b433c87d113fe0a444ca83f4863b1754238846f1206252401a8469063a30cc5098a110d3a32144f986790c56058c52d45b78bc61b1c4ae8fa710f20d4c1a89057151107a61f088af001622cc2348bb71186303c40a8c051c0a302c55e8b75101e17d42db8fa717e607a42f0887906a60d447e58a8883d30e9c4578c0f102a2cec55d88b308e20cf45f385d503d23e4c11b90351fe225ec6418c8883d30cf40f483211b953e4e5f385d5025222cc57f8b3b115e303c40b8035102a2aec237847118661a747c98a13190a26cc644c62909a61e9c6444fa78bc61b1c43c868f06a60d442a98a888b6f16dc38b85e1212916de2f1887906a60d447d38a8887cf16dc1f3509590f20d4c1a88a892117145c3c6508583aa03522dbc059116611a400585b716c6230c831cfff16e5415e71d855320ab1c747eac1d50d293f2e28b864907221e52505c35114153e9e2a987d714da0ac47afc26b0f1d3d262d9909494fb29f456583c11e63193c8314eff83de3b5648189488acb1ccc2b2872e9d870d4c1a885531491394e13587948b6f01642db4ddf8a5a1f3a2dbc5b7116535f613283949573067c0628030843f087c43e4059800e002c37486ed00b22dd46098bf3157a2cf42f186c70d1e368c0ad8ab911621eac6668bb71186303c4098c0b0a96334c69b4ccd867a104c7c083f1197b263c4d34ab988d2421202cc05907cf394c5bb405980b20eac43e8a59131e1bb43748007067a002c1f38b6b0d8e368c0ad8b65197a0fc42098ab8997b11a455ccb6311861e8c5b943e780b20eac43e8a590dea1bdc37680070bea002c2db83e715d62c9c7ea8ab887cf263c374833d0d8e) (ReplayFast.packedGroup 6 0xcf41d3915f0bea107c443864d17562e9c18e8a6f14e625fc6428a1506ce40d47fe80d91fee44742ca84cb8bae18a218ec04908d22b6c58b8a97083e22443ec84cb130225ec4e58cab063913f6273877089973a4c359804908de11c419e83a722be13f481a8ccd1392321426545318bc611a458c8a99083e0cf443f853106ce31cc06b82330c321b246344531915e203c334846915b62c5c54c8a9712f626146558a750efa35645228bb080b3001c17b800b00b214c47ea8f9c8a6314c4378913d189d2a1660d861a94fb178c5f1887906a60d445278ae1150a30c22d9c02900560daa298c6f70dda232420f833d074e457c2d985311d3629bc534897f19560d9c639903507e20fbc06c823502ce24ec4b788b11032204c14e4531874e0cf48af841f078629f47498a6f14e229a44bf8a2f195632741b38c73206a036411a8f490de21bb4832853094fb22b419e83a722be04a437886f50dd2107c34c86b30e4a1c8c67e8a7d191228145734c89806a3fdc66683170fce2604521884e94fb28145914a5581b208d429845b38de240a202cc00b000e0bdc02c85b31166118c52a803f00762bac53e869f15ce3a4c2ea8a6f190a18c252ad0d5115e205c459846f08e2381400382f700b2002c2d98485083e29545378a6914e625fc6558a151912435c01a896b0e5e432c77f50d7814a02843984c8994aa29cc50a846f08e21a7c5938903177e25246444a5587c23a4c7a98a550d661a7c3f38aa7164e3fda86ac00b000e0bdc02c85b311922d6483fc65b19b70f6c44345b3919241fc2fa88b3115e381440b85b315d62b7c34f894f9cba3a1474945b388de11c419e83a722be253c496897f202640d42d98cdb0d3e434e7498e850e55336e5938cda929f29bc4a7869f1d2541fe19e83a722be107c57d8ab7166e2fc434f8c991d2611c423788ef94de29a4539897f135e28541b38c73206a036411a917880b3001c00582f711de01622d9c0a50b6501661e1805920d62b2a02cc3c300b241fa865c05d067a063c0c3836b216f0fd411a829ca0ff44f44434059890a0f0c464907f116622bc40b8815216e3214407846f08e2221c32d8b0716aa240c4928058a16f22bc40b88b308de11c420f8a1314de3d4c4488845215b3f3477f8732a0ff2d64835c65b110d23be33480070016232417b88ef20d63f54573506b800e0bdc00588c90cd223bc4579029102e38141d388b30bea0f0c4a7892d12fe404c66d906599362c8a814cbe51fab0f0c64d48ef91de2bec7a4c7a715bd23be1d388b3115e17d44778e05102e253c496897f2026336c740c7a71635336e1d38c73046a40d420f833d06ce11bc238915f006a16cc666909b0d6640a44c9494f88de11c419e83a722be107c5098a6f1f9a3a4c448890909fa1acc3f3898311fa34d480948ef874e0cf445988af101e107c55b8b37178e0124477897f139232143d08c7306ce300c119823501b21e343ba84fb09ce18a488685d7156923be59b8ab7083e26445378cdb112226044bd87d913960c763be877109ce443217bc00700160bdc5bb88bf16c611a44778b67063a1ba437686f116d62da447d9015168523ee1d188fa91df001c17b8b7707c223bc37486ed0de22dac5b485e30d8e193463686910c3207440658ab901f605fa477c2f70016001c5bb831d917e41a217bc00700160c7417b8bdb129e2ee423483a111f62d746f486ed11de2fd26e2c3c90005134e2e6862885ef0cf445f88bb09a6371417b846908260e8418d84931352269c4bf898f06ce30f481a83f1116622c46948189046a0704376881910262bac593909b18450bde5d482f7175916de72e8ba685ef1a6c3768adb162e0cf445988af1c0a11c4237907f102e0bdc61144d38b6e134a63ac11d0caa3a024a5cc231206421c4a48f4889a719a419e8fd509a61ba437b86f1129611a420983a1063622c42498819102626a44d3897f131e40d41b38c3d07e20fbc0598189046a31d24a5d0eb1691134e19e88b3115e3814231847108de11a440b881517522a6458c8b1715b62d245d38bb1121224341e4895d128a248c5d585cd1912284c64289b32152452c08884d3001a252a644c5b90e6632240f74fd5976a2d6423488b31a5a1ba4798d01517c916de1d385b7074e3cc469688b1101e20547ea897f1fa2104c47d8c3d179a2f4c11990b69fab26a47c98fd09f9f0d4c1a88a489f4f1f3c44d868e9e6311a47e845b797ae2ed423488fa863b16dc18e8bf50dda3cc47b7cde917713cc600385b7063a253c0054edd935e283a4a7c8c9129d33361d38dcb206a30ca4d2c46908263f3a18ecccd063a11a445986e90dda269218ec00b000e22fc45d8dc5199a17d45d68a9715322c6458b8adb16921bb445988af1c0a118c40783c917663cc418e8baa9b8b2fc46a1cdff176933360058007074e22ec45f8d43067a22cc4588d290dda1bdc5758b27175a2fc42098f93199a20644d4890312fe24ec6e5836701b2059a6a1c8bb117e11a460acfd1176929163c7838304d221e457a85e7008916de003800b0b6e30544598d2d0dd22fa4522906116b929166968be90c9a22cc3748c7118da1bdc69488b1167e2c0c334833d074e291460888c91772104c7c98ccd1352269c4bf898f1b960d9c8ad83ee948b178c40a8c070a2e21e40668351148930562db88b1000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b566f48bb49cb7194c72d451187520e845db41339352269c4bf898f206a30f41f8813307dd0506209903a8017002c0038b5f170a3d2428890b711922dec86c86e90dda1bc45c18b810282342453a88f521ae3b520a0c6990d5e2dfc3268e9118da28140a08886a1b3232483650d7875a3f8a86ad04f1afa23f435987e5111d35f635a8423112526ee1a88d7c89e313c44dd8900a16f001c853cb5f1716427e3d38b7ca0cb284c7348ffd11f9413e21090298fce22426facc851bf237d4854501f9d0a223a7e2c2c911213ea62378471000a3fdc51e8421104e3de63f188909e93001c0058b8f0a222df445d8b8b1e631e9c5af4ed5a02a2d1274dc3ad03da125a67ecb8b0f462df2666cab90c391446003851099873a1439a4c89a2a63a4a627c233217d2b9660e833895c3173c2fe494b82b60fd2265c4ff09950a4e0f581970e5d09ce327861880b3178c3638618800f0cf4005800700b22bbc5558b2b16da0a4c5ff841f129623245d78469074209cc5e888b31a5222c48838ae115ca29bc5348a7512fe32ac47a904707e212540e08ed503e12b965558b2b0742107c5778e9311221a943ec8aad0f03431c6394273874211a420f85f51bd21e043348f9d14aa3a4c5378a7512fe23d4639827309252b8620f833d074e14a44bd8985195629d41f88e9303821a9487e4aa18442446252ac33d0d3219b474883f101ae413a505c97f06cd0c5e238846f1212275c35b86b91fee1f9c18b87a70b76213a18ec90512e2107c19e831c92bb107c4c28a75115e3a4c44888170d6e1ae43f38ff692970164391cbfb16da0bde3d38bc085272db45958aef067a0f8445f88bb175e2fec23484130742330c4d489a712fe263c81a8c3d07e20fbc45981339a5222c411a81c105e6308c40984a880b3001c19e800b05ee222c20f805916162b3c1498b670d5e3a4c5378a6914e637e4496897f195628540998c9907e20fbc4598d2d1a5222c40e082f30dd22da461183e316d617a40ad8b670d221a5c2b986e7030a43b40b34133867a11c4237846916c623245b990a70dd21bb43788b6b16d240545a180e302660d9a149c05905ee001c005829319322dac3918b7311922d8c4598d2d0dd22da48878129074629ec50289a70d3241f2391cc9916d6178c4598d2d11621ba45b488150c9a31c46368b6f0a2e21e40668a0a85270164003800b08d22d8c46483c305ee0a4c3788c9b16d10a4e5b9846916c60f0c1498e9314e62854853429388c60f8434c869f16d6178c5b98a8d115e38144078b7110f20d4c1a88ae51529016617b8007001601641498c99083e1c8c45986e90dee1bd4378894b0d5e3a4c4588a5512ba2a6619e8a6919560fbc17983f114de25fc2d980871206308c4b8893b2202174c7d08167046a43ea4a5c72311661bc43748c991295241e19c87768e47107c19e88b30e461abc294877d983e3a4a391c3a70efa0cf48af8c99153e2b8c8ae4293883e0cf4238846f08d20a4c5d48a97162e2b6c3578e9314de29cc6fc897f142a14a45a484eb006a43c47d486e90dda1bc48758bac8a530e9c6d44293919214a437486ed0de21c8c483894b12ba0a4c52acaeb15964054573495d964e2c1c80a8b2285271ba437686f114aa0cf420f8e9314de25fc2d98a69195637e437a846f08e200d448683e312ba0374072816707ea2a641498fa111c226cc26685fc95330cf4749841f08e2039437a846f12062524537897f0b6629cc50a8469203d29565ac8f3117e125762d990f0929744d45e749078d5e44d479f4723883e0cf41d3877d0e462b8c35780e31d2623be60f83668efb2c7c35780e3120d1c8e19e83a722be1bb420f87231d2629bc5388a6912fe28bc65585b318e60d9c81a8a548e470cf41d3915f115a1bd435986af0e462a7c6448bd68a531df41e18ae10a5229cc50a8ccd0a5229cc50a8c4f115e29bc642897f08d211bc23888ef00ba2b047d484630d5e3cfc5908aa117ae2d3440b8815006a2f4c48c895d01d245245e648ef8a5229cc50a8c4f115e0cf420f8a6f12fe16cc4778f7912960394899494b915e0cf420f897f0b6611a4237847119fa2a644a58bc699fb3ff489b48ef8d6a23ba570c52914e628546278a6f12fe40d45708ccd95c62bec3578e5d15bd313e58f86af21ad2b8620f833d12fe0d9c57086b501ca063c5eb8bbb0b721cc2570c8af067a107c4bf85b308d211bc23888ef1f512a6640b8bc691df1acc3578ff7102e2f5a294c41f1d263d4c294477d88de11c420f833d074e457c3be8a6f14d229cc4bf8cab135e28542d98c7306ce40d4457823501c6036458f8ae317ae381440b80351fee426c35491788efb0cf41d3915f083e3a4c294c8910d661abc54f8b1f15c62f5c3f38d271fed0c766398529216d016617b841f1116001c19e800b0bea016446a831d0dd21bb437b86f10efa23bc54c909f22b229bc534897f19560d9c7e283f095330e8416648ef8dda0e9c4779158948b17842f18f9c91df0cf41d3915f0dda107c5378a7512fe23d42d98a7b162e2b6c8ae477d88d22a6458c8bad175641845a48a05074e1a643648e9314de25fc639823318d10c7618e88b308d22d242cac65b0a630f24443431d91660cf41d3915f083e11c42378469152e2c5c56d831d175a1a7c4778e92863b0e9c3348531115e11a456d8b17152e) (ReplayFast.packedGroup 6 0x24244eb85bb8f4e16ea312c0611b190c76456846908de107c19e9147228245341f38a6f14e229a44bf8a431956411c6398367206a08d406e86250eda42e43f287db1fee1bfc18e476d9bf211bc2388ce30445189619e841f12fe0d9c06e9035208e1a9435b831d215644721f3c469229a45048a386e9083e3a4c4488ac10d321a943ed870310960b362348bb3175a2eac2f488791d861a3a110c9c7044109de46590688443004c234846f08e20584374841f067a1c848a0914d14fa0884537897f18e60d9c06b910d0c4a1bfc37d89091206251449282cd1e9607cc13b83e6859b32b416643e7925a0f9a312c84b175908862348a7d229a45048a3846f0dd2107c19e87211d26224482786990fb21f943ed8675030a1aac1b18197032606344bd8983195634d41fa8a5b0e0600d44b5829d042208844d885cb0c4a186430b81351fda03c43b684f514913fb65a48cad91963fb253ec84b1751296e234846314b63a4463680c320c200c252dcbab17ba0f0c53e4675929a1bfc7fb416180262bec55b8b3702c219d432e865716b22f5c1d38a5a8ceb2cdc55b8afb0cea44dc52dc41f067a296c5378a6912fe32ac6398367206a0fbc1f888b11a5208d406e81c105e6243404388e112e2430a52dc41f1d26224435b86b9195a241451a87e9067a210c4bf90ab06ce037488e48439322296a33acbd70cea0e841d38bb516b21db64658fea8ceb2f5c59b8ab715f6107c19e87210eda29bc534897f195631cc1b3903507de0fc44588d29046a035c05981c105e6243404388e1221a25c45f8829d0cea428a3b6cbd7166e2adc20f8e9321b61bec52a8be482c32cdc55b8afb0026107c19e872108e211bc23491390cba195c3288b5917ae2f945e3852901c61c0c88f8983121229bc69a89451d26358435c81f28027004c32e86570ca20584459833d083e33ac42183a715962a1c3b68b4c90870cf420f8ceb1bd221ec396884314de25fc893852915961db63b68b4ea24f441c5d44ceb81422c1c58f8ceb16351cb601480270e5a32748938a8693eb04e449989f482c3107c19e8b5917ae2f945e3852901c617344bd89831906333c31485230c01004e459913f138e11bc2388de9083e0cf48a09147229a210c5378a6912fe32ac4d78c7306ce40d44578e05046a205c611896b053a0fd40c480b31866426c46e86a902c2004a8a6c84b162d210e20f88431121451e4258a96a283212c56d4843908622ba89fd139116544de1d09136a27311a489bc84b176927be16c8336825b04cc005812d13dd44ce8908a9911614486749904f0d721adc8904ceb81c614a46758d60a25f1c0437f8e93209e1aa43559121986643ea87ed0f721fd3fbe20f833d19560fc487b8d29038243f213acff704ea42da6c6c3e3067a017c2b1860301ba426c0b3822107e909e613c884e825b363420f833d0e42303c57d8ab7166e0ea47fa8fef14b233cc69f898f1d2622441b1856d120a28d43f4812d14b70fbc3d988b0825b29646798e93083e22442b68d3f07520d8c4c7847108de3fdc37f90e1025927be0998d8d22411db64ae85cd115e381440a88170eda2b0406e8a6f14b627ba890c41f181e2bec55b8b3707523fd47f78a5919e634fc7498891116622bc1b1856d1fee241440f913895833a4c82790708edb00d420f833d15820dac11a90711d2629bc6fc89b30c0613343b650718d721adc7fb4fa98d521aac7fb4f4994d226bc33b4ed5932a29d2546c3c120e104f62818fa88267002c1f08f4902662ddc5868a8d16e622f476a86e9027a19445b486fb16d6359c89944a9999e26d209ec6e9117a2b3c585833d07c244dc5b1912108d2104c8978b6b0dfe1c0437d8b69027a2d9c2e7913f12f634fc65589b1134e0fbc87b88b10442124c6118813063212a289fcb6908260cf41b380e321062d0a89bc8bd192d41a6102875a9dab2dcc76a9068a26b0e8c6d4512f873e221276ac8bd151a2c348218e0516e12ab62e68b6682673d2419e800b1daa441c5568b03167e30445dc846908260e840994aad8dd20cf41f088bd155a44ac32e86570ca244cc8978bab179a2d3c20983a10282352429451338d82228c4538ef105c2115c0d081a70d261d742cc8100827b22f436890eb18da44cc09e875a828311a40a05133917a1b448758c6d0eb6030c0d28030a26311a4658512f867a1c1438186fb175a2bac593846908260e840a089a9134e25fc4c78c3d06ce40d41f890f7116208d40c48c231026426a556c33d0e422bec55b8b37176a104c895865d0cae19445ac8bd717ca14a437d8aaca25722f444051218d821d6c45188a7034e0b8422b510d8bc61af430c448989121c1a7e8c81b11613b568868ed51bd23f4288fc0490b9a038c1d3833d1bf224b44bf89b30c0204dc1b48dcb206a13b4266810d2235446626f85a10a35443e36b88a6a21b3d24883800aa21742ac64285cd215226cc086876b11c144264578e05102a3002883c8cb196d3d267a4910196e63ffc5ba41338266050287dcc23006a347a87cc0e31ac143de2378d1e99df202467750f1969a43be10283c10979439e87380a9015a1a043b050eb8da243a62f086189cb7081472d50e7815202b43af50dd807e00ec31650d98cfa19dc0b1815f0d4630ba85bc33d083a43ea821cc7708a2294a81dc41109793d266c69043181d)) (q (ReplayFast.packedGroup 6 0x2aec46684630fda35e46058203097e06c442f815b0eba0fd437488af103e1ef401a89b10bae2372680c3a7083e3fd452c8cf31a7e441210cc46904320c5c5db42198266002c46684630432189c3d48c9da1de2d6a313d0ef169508666c083a704322614531862710fa2f62313c00b026623343968219130a29d4749869914c60e9c3138c9d1a02178430c80d7083e261453a88910fb2118c67587728ceb15b44828675146a22bc3d787e89a03107c4c28a7511223a4c4c28a631fea2f9c1d389831a6a404c4bd87d90d32320c46684630ee61dc427a8ceb01ae0364886861917e6179c37d8a330c52084411284fb0f221db2675c98514c63fd485e8cad8092260c69a83a71ac204dc0ef810b097e3c1419880328c4f1cb44c28a751d261a642e586190c2e139c06b872d130a29d4749869914c6260c69a898113960e9c234847100161c8464e86270c4202f248fc5c31a7502f602483a71ac204dc0c981f3017a247c4a2462780920e9c7fa8d61026e2f9c0ef86271a021d8264ec87d1791314e32285a7183508660058133074e1cb42318c73046617e410c87728edb1bec314803f0a0e13fc2818b2f1569086646690e71af21b4c10c472d88d204cc005876d118e1cb47e94a7d8cae325a396c469067a1cb42088a7d18f219743288ae916922eac07185290b9a260c667860109ce1ffc3b84ae9918e32da560c4ab1aed29f6463846914f91cb6463872c94fb31e432b907a8edb04cc005876d207211a453e8bb708a22cf455e8a52953316ac4314a8d89ee1dc253ec3a9067a10447fa8a591a7e0d941198aa894b71bfc457476d8eda40e252ac2050782130416c845f03562ba2506c5c50ec1257616e8772928708141e08158921f23044514219919a35e410182188edb2304396c7ff1149189619884be8b1b173c33c44cd818600c218bc7a9174d09e646086d104ef1ffc4514221866221a210cc4bf10be1d82099c33d001604cc20f800916162a2c5678b730432088413b8fff16ea197432888b321ee22c46948b4316d21c1440980e3010e44844b88a6f14d225fc655836b063a0fba13bcacf15162c2c3908b670cb2195c5a18b7511b6296413c88b284432b3c585841f067a08845ba88b321ee22c4694880f10262dc413b8a6f14d225fc65583ef07e207040438971063a271c6394277883e22443ec9124844309dc5678b0b083e0cf4459831714de29a44bf8cab07de0fc487b88b11a5207044098c2307c625444b58221063a3e7c1d5836b216e2d0c06b80dd040a2a340b386fb16d10c5e3748acf15162c2c20f833d1d26413c89786b70d722dac61984cd1a6621f41d58b431fca0c5c5b444cd93220fc487b8d290382308a1f3c0e311b6314c1b34277959e2c2c20f833d16ce3ffc5ba88b321ee22c4694880f10262dc413b8a6f14d225fc65583ef07e207044818087123a25c418e8c7306d60e7c059818901d222141d188cb16c50c7610a82bb053909de5678a8b1616107c448912f0fb22dac2f1858c84430d9410a82bb047108665b98acf15162c2c20f833d08d22d8c880884b0cba195c3288b4316ce2da45b280e30b9a08644568703158229bc5388df912fe290c6da860106d641c43f382c10a4e213a10cc5cd01c611bc238841f067a25741b58d27121a021c5608a6f1bf2321488589b30c0218a410c84cd0a0e250a0b0c36b21ea0fd20a0c219047104b62e680138c5638c443e400982660cf40058721025a21ec00981610442050432e86570ca2002454383a70e59002619e841f19d600241d38acb169a2d3c13b87050df644ca004c33d083e33ac13a8277001229bc534897f195614a41f888b115962d3c0e086fb1531002620f833d1d260024352897b0a522b2c5a7870521f905064e38140862f1c1438190fa84f3107c19e8cf3131e3a4c448904f225e0fc43f2818d1299050618e82790282107c19e83e7062e09e40a0800912f61892004ce930d72413c35b890512e2107c44887db0d4a0cf46558fef07de43dc004829c8c4b107c88245bb8fb21e021f3c08300fe021437f90fe84f3050418e827882830cf464e8d3f228e269c0a0431d883e22044658b17028226a44d3897f19e6441213cc41f067a1c846948279062f29bc5348a7512fe32ac47a8c73206a0fbc1f890f71162050411a81c110260a744b89141010d09e620f8e9321b61bec8978ae314aa2b9a110c16100261c84110865d0cae09e41d387a7169509e619e841f19d621ec396827504ee09e44c189851a6a29d4560803b00722b2c166c0e3026d09e62378471083e0cf4294904718e60d9c81a8acb046a03748388ac11ada088a13bc7030f4e361a13ac7a717750886009816104420cf420f83e714de25fc2d98a69195629c45218a73063a0e9c234846f0e4245048a68fed04f21f943f387db04ee09d437f80351fee25ac07290cb02be243a13ac721063a0f9c5378a71148629a465584692282453413c87e70fca0cf420f897f0b660e9c37482cd0e0609d2166c4691fda32b45d68fe5175509de234914d228222b437487210d321a9418b870304ee0b3213cc33d083e25fc2d98df9115a11bc238827919c60c5c48489d70c4a173c2dd85630bf91896238846f000a2834486833d083e25fc2d988ad062e00d46fc87070b9a26cc3b685630c4a180c855876b01ba23823b6c46f08e2) (ReplayFast.packedGroup 6 0x45fe2e6862ca2fb1a3c8bdc5ab0f9d45e60dc81bb116545de17f826ca2eb038c8a75173878245c608e8d6aa2df04743298c7ca2cf02540935161861209328afc3bd06f94576448915b99e6269a75ecebd0c590ba617a82e8a2b30874109836485d30ba424951578e6a162c2de515589d230ba8a9c44306fd45463528892a29f173c35285fea0671094819514d884a0d94160c2c10925451e2088408a2831abc749513f8d5e36aa89cc2ad081d44de4a98238a2670c0c3e8512f8852124a88dc23722353c0e2138f029a6321f46988494a24f1c0c2818628a24b22cc6948488a24310a407186af22411bbe377914293cf038c4f38db4a2430d9c4bf8a6f1b55447e40f8908a21702cc0b25029885e40a2718c87d1c6218b2882c6c72203178c30e50ff8dda22cc33c846302b6102287dc6b7111d3f262e790fa93331bcc7e4443391d2266421950fd8a3a192287dc0e3127943d64d88a56a1e310dc2034f4d88e23d32877c3ab07cd43a687084950326063c70a50e18332065470a50db87f60ac2693c7031a4d432e3758e5ca187107c53550bd84be11ec1cd507188d241c285cc2ad0fa1428e1c7814ea137076c0ea840aa0f70a2c14782fd04d922161ee8884a0e30d3c5014ac7958e0d9a81cc65d110d40d645e8882a05b05640aa81cb041540462e690111b5d3ffe3f787ce9fdf07b46da8fed9a321cba7f2c3830f213f4e28d87949eab0be461a4f43936229a2761c8331b2136362d186949ab3192c8744d3b8ff21fdc0394d1387aa341e07e837a8a1714242858c249a03114c22a807291e322944518773035e23c2675c463081132b62e7900c957b0b7455e4c6f8b9a038c4f38600957b06842304ab588120b4c2074a5585de086c14d4a079cae10341828f54937310b40f38498935b21c41b24947965a006400b8a3892870ef41ca4675807e30cc33a493d883e1a943b6c367199617fa396c3cd122519d62c98627838e308a27fc5d709fe18b22ddc0d906820d9a2d9c8c9196d086630c861b035e344a09ecf9118dd02f63968133001602f410c83e11116116446684630b662af459e813d16b6194c32c82050782013c5ec84c105b20cac22f81af0356053c0858119022a16ec5348e930d4a2fcc2fc85c30e16321a2fcc0190036010a2ddcbd917ce17345e488cd190618ac31686e909f6141c6438c0510b61e3209ecb3b1576107c2348471067a1c841d3813d01c614a44bd8983130a32ac69a8a751d26224435286b70d722f240248d61026e07cc4a28947126a30cc50389ac827b0e9c59d8aff1576107c2378471067a1c845ec864b17922f9c024813d14de29a44bf89c9190a32ac639903506ce372c11a80d701b2189c5f985e30d7a187427385bb0a56338c01a8ff7213623742ae85d70ed224f22ddc4ff0a062ad209ec049074e2cec57f8abb083e11a4237847110820cf474988910ada16ec4bd89831956320c69a85f91ac204e406f80d90cea175431386fb136218a43b3813d115d19d62b686bb129a280415f8935140e0fd22fcc19303e625144a3890913f21c0c2818f430d7516ee20f8891074e16ea2d9c41f08de11c419e8ff514b233cc69f8e930b6634042fc86a50f522c6c56f90e08bf319d432c89b8843304cc00583e10e5a222c05e8459119a439c23182190bf229545ad45f98752086400583e10e5a222c05e8459083e0cf402785f914de25fc1b387a901ae250c5a545f9883e22443ec83e1111611643d48b4b078208143b9815905ba06ac22f42198266002c1f0872d111602f422c88cd083e11a42378471067a1c841d3821907ce038c2948aff167625ec4c18985190634d453a8e930d321a9435c8bc917e635840ef81f30eb62514374870912122f9c28184d2843304cc00583e10e5a222c05e8459119a439c1d3841f067a17e45ec8bc9043229bc4bf8c8518e60d9c119823501ae03643b64c9d8dfe35623b6d10d17e62af455d862717ce178430c86d318d1189e2ea86fb205a1db210ccbd90432107c44887d91d261a641f0888b02522f2423190bd08b223343b982dd0066117c00e8f05034e2bc43ad45f99a021cb210cc5e1083e222c1f08e9311221a643ec86190356257422f40bd8e5a04cc00582190bf202f42348463193a11a42318626817b17d420f846908e2118c19e872102520e9c1f380e30a522edc4c18985119a333c69a8a751d2622443ec86631792188467580bd0f7b42fc30045f988d2118c099800b0bf21ef464ecbb7119a32723dec46908c604cc00586278f522e9c46686268bf308642fa872d083e11a42318133067a002c1d383e701c614a459e8bb7130626144668d3514ea3a4c44886990d4a1f645f98bc91ac233ac0ef84bf0ec21d6c19585c30b8a1c3400d890684331cb4099800b043211a42fc8bb7175219646808b488bf3118c46685f921e2327432c86758f522d2a2fcc5f9074e233420f87210c9634045e48be700921ef44c089851a0e29d44488675046e1f8c1628c0b0f4209ec602824f10bf20a43c74675930a29d4749841f112215b43ec897b16762bfc55d846310820cf43d08c050ee632b406f894d0cea17544d847bd874e107c19e8c7306ce08cc11a80d701b2217c7498a690ee62cf455e8d790da61ef242fc33d083e0d9c06b8c73046a08cc34c8e9f112229a43b987bd99562cec57f8b3d157a))) (q (q (ReplayFast.packedGroup 6 0x48461aa809a9d8b10644484dd996120e7c1d583b316222c341248dd88f8b1f1445e8b3d11823b12703c5530d1d1f163e280ad015248443ae86e91c0d488615887d6a43f0c6c24c521d89ba21e276cc3a718dd1f1690888a2828f2cd4045808900ce296451588b11c12118c73a8b151db205f4203829105661f0c3e28f2b0ec614b459881470d1d486e04d92198a3638420a3cf050bd20e540a38126a42f25140f851fd815a02a48fe8758a4231b0449b51fd8e124842716c34f10f247f47168f049cc30abc04d4e479c8e0ec47304cdd86fa030c63443e787560f9c0718cdca42b078c3975213858a124a908cebf1649483e3638936a41b1aa44474f579a7e33cc2188f5706d9482e33b87b1115d23b63ed88eca4131a944475207a2b61252902c7991661480e32890e6a40302ac0538263078a0a328fec34f15ea21e42f3809aa19b0cfc86651f78bca444a767c8af101e219c75b4ebf963a3afc59880ab014e3b3c90091fd164217340458089011a29644578cc719e61bec37891f6a4032c7475f9201166147de8fb8fc3165a1a6436085fd168247fe2738caf111d47f658e80ad015647f434c89370d7a1b1c3d18b2d16822ce437891ff14b222bc679880f111e1f6443351fd963a3afc59891f723f9480640787a91ad22c328ffcb1d1d7e2cc405580a71d9f21f43d4839f1d9d47f63d48b0d23f722bc8fcc80f1ad147de05680a90dd21bc43ac8b2ca3eb03f430c51f38fee13cc3e785a909c947c623a91ef033e30aa8f7c3b706f547b61998864a3d70f1c44151e988860d2420351e78bfe0d7443e51e5873245841cb51e3835a17248f0c01f0205477e65e83eea3bb0abc3ea51d786fa0de40d591d6a3b70d241bc843f887e110403951d986960df41bc87730eea06ac2bf91d785c201ca8eacc031a3f1e8c5e14c2f85d6347a2fdc88f11261f9421188fc842f13a42fd836d06ce0b2410b8341185d474e2f0864d0c2d17762c081af00e5176e2ed85dca3a320bc38785aca39f472436b8cd318ba3ef622288a48cfb19f433b81bf031a3ef28e4c8a71146111c62e499b84c21e3a2d8c41f085e11cc4cd88fc83233ff4395872f0b62064461a51bf91860ccc43650db9b5a224c859c7251a6142864588d2922f20bb46115071950e2c1c4824fc781ee03fc0c04d8d8bc636346d14fb981ca3e3c68c8e149f2b033c5784f8f83d61ac43974f8790ee0e541cc81d7024d041606481049ebb06ac0184d818116022404685cb0bc618a43758fc2827b360409e4d019b0234022fccd810bf133be6c08cee9a77360469d4f5b9b023d6a780cd811f8d23c66c088f08433360410c4ef79b023c0277acd81216538d66c08e349ac736046b14a839b022a0a776cd8121413b9e6c08f8e9b4336047dc4d8f9b02363a6bccd811f0d35be6c08f94812336040484d679b023b9a047cd81011d010e6c08042952b360454a40939b02024a022cd8100892c166c08b04808f36040234a899b022a22692cd811a4935066c08ef699ef36046bc4cd39b023bd261bcd81186d32a66c08f5c98d336047764c5d9b02350261dcd8119ed30b66c08d6694a736045294a339b02334a514cd811add268e6c08a28916b360462e46819b0231a2039cd8100e50dc66c08c2c830f360461d404190ee1a543408696806f06bc0d1840a804b360450e80250ffe008c02280470f221e6450b4025804a008c1b88041006e293a020cd8110ee061a01bca1d1b0200dc36389a30da228e437585d50d3200940118045008e39745098c851b5e472201bc0250046228c4548037149201044d18a33117a28e48e090710dda22d2519c02500460dc61b88a3298ab15c42aa455d85a6436a1b8cd81008a011c3cb91c88083360445188a9006e29240128023011e010437491c120e222da0c3c64d160900de6c0849f095e2a52012cd81011e010c0238093013633dc8e68a491472009445188a9117610445199071006e010438e8ca914320ec40f68d30808321dc3488c55034205fa01bcd81013633dc5249071147232644d140259b02473451c809b19ee292443b808f0086011c04980370082009434c8ef70d8e0adc4d191bf1b4222ec38d8a330dda19241b88a4f143617546888a5914c227cc50a86790cee22cc275872b0e5e06fc2ae846b030e30d28dfcd8101261b1c04d8ef7239a28e467b8a4910ee023c0218047088a280c38d84690c9246fa1b8cd810ffe0dc477b86db049631a21b8cd8110ee22a4680837109ee18728e6c6d1121d472e16882b0a38336048e051c98f22285a8e3c6fb115d47160d181808c4f15f43b8458b8b16189a8e1c39f0735470640788151512285a8dfcd2d149d410e6c09042a37b1c1423688b6913310a444c5043918a410a8ddc3bf08ea3e0a8dcc3bf073531ce092839694fb232c53e477d8efa31ca8dbc835217146d637d8de8a36710ac44851b1990646128d7c1d1024d46b6429875ca3570cd477d51a98a0e469e2ea86eb0c51469609291a38e2a190a8d0c5d50df636ba8cfc10b0739467608786fd2151466e21880df06d946667ce88aea26744cc126519785fa1302899c30b226546162ea9184a32b118c7e85193821623e28c8c5c310c5463e0f68134a31b1abc89088731b65462e7428daaa313042c2318396a30f11b461a51858df618aa8c1c5d50dd618aa8c0c6af1c49) (ReplayFast.packedGroup 6 0x21f458481e714b2298c67988f51a123484249856d058a253238fc217164202a4053839f07620e945848b110cb2239a0a3c0a9126e02b410b8b21028e2cf432b87590dd21c7c45741478e3e24dc10b8b21015a02a40a38b250c9633ec3ac41479b621f14713848510f623444208b410e3e24dc10b8b210e422b1404e808b0112023475f86590e822c241d8887d14b229845318cf31a6a23d445788b1237a0d3c38186fb08c611ac91289091f8627e44ba85e30d1e2b440a38d5b112615b435d805d1372065c0c98d5d9aba0c7a6adc09d15021044216842b080e30cc3f08e4d1669051e10b8b21126e36c43a08ad10bc61a3c3e28b411162118c32c8b09076229ac20881471c9a101a38fcdb10e3e2cd46ad8b3d118e36f26adcd5b1d7e2c9410b8b211d5f17847464d5b842e2c84325871f166a203c046881b069e2cc443c85e70bca486a38fc80f0e3e02b40558d5a95a305f46d1471f9c4e12144078db1126e085c59087c5015a02a4044808d11a2195c3ac8ad10e3e178c886861710f2031c27a921095a302a449b80ad0eb2085c59085e10e122b4443c4e618d561aa46194ad1926e085c590808d00d22b441ab861709ea026a716c04922d9389e6d88b191196398459e4e13803a05fa6d8cdb1167202b405489370eba1ba47134db1815a02a449b875d042e2c84873864b0cb21ba445788b3102a118c5988db1163211a47168b149b631f145a080ad015224dc3ae8eaf042e2c848738657167a1ba432c8b091c2622cc2318a611a6a29646798669163a1c84055809d150236c426084bf073e104444887e50fce25340cb8193027601241df8b0c9d5f085c59090e70c9602b405489370eba0224046871e926f085c59086bd126d3a664988b189ceb22cc61cc1c30c5524c67008b1c842f30e410b865d167a2c744988b191c0302ac053879d0f5238045984e6d9cda27b26d8c0ab0152296467988931b6222ca61cc9311632085c05390e711962cf475f8e5b164924c63e28b41042e24c43298b25163a17347578a5919e639646638e47187139662168c5f8d72224a61cceaf14c623d410b89310ca62c942e687c51682317c59e8a57194239640948721158a02745408e75187223a461989091292489474c81f111622cc41768fb1092d3abe58e8c5f167a48bc7574c3988562b1404e8a5914ae33cc650889112121f8c3f3846b166a2ce44588c39104a2cc273ac217163a317c59e8e590f8a2d040948721013a2a044a288fd03e239d41d78b0d0f3a48045984e75885621f45358a63058a23d424c4e478d6e13b42fe493198be2cf43e28b41090a085c2fa80ad0152029c045808900ce01940468ebf164a24c48fe87591f861ba435285cf1c8e22cc08e83bb02a211847968e749c8f3afc5928e470152029c0ac80d719bd317e10b85f5015a02a40538089011a181c32e875924620f540ac80ef246a118c2348b1518be0d1c1ca871f10f21a2c2f7840f0456026a72cc46d246a2cf472c88b2a46b02a410b865d0c0e02b4919c2550eb148c61e480a9014e01940ac81570186041a917c21710fa3ec61d792011619396610b808b011202343828701164a24c47e1865323f938861cb8fb10735267e33b888f0a5a1f643e74217933e02b405580a91cb22ce410b875d0dd2388210bc5f5133e439c10b86210c0e198a916c4631925396610b899f21ce18842fa8663133e02b405486070eba2c743748d4d1662386c7704ddb8bde21e24cfce59167a231c59c8ddb1662386c4cf4ddb9cb22cf44638ddb167148ae071836c9cb321ec10b86210bea3962914c3bf1e0d43162cb90c49943320c6504c498be23122912cac5013a11ac2368c22a407090c1bf4e99958a02748378c231abf11ac6af4e1390fa384c74c4ee18f4e2c3272cc6631d7d085e58487c5168202b4054808b011202345928931042e2cf432892030eb2232c3848b191f863b8472c4f5589ce32ba770c6a51d9f038c733cdab1bb335b48a74217961217d47338dd91eaa2c7410b8e61919a3ada726c5531cc1085e58485f51cce3764044808b011a39345928ecf244a3f0c2f489310f8a2d0458c821716221a4443c83491dc1085e43e8a591a7e33cc6638ac5013a2a0421483e71b5630a427686b9042d48963e28b410b9e1a9443e922394b2331c27ec4fd0bf93b3e3e28b41158a027404580891502023437487091d9d3d564988b250f8a2d0456280ad015202740458089150202343ae86e90e122c74767cfc30d4a173c43e8cdf14b203846638cf313e617f48a8888f0b1a19dc45788b309da0b2c0df85911ea9399e7268931015a02ac0548e670eba1ba47678b1c9ccf10447268b09164a1f145a085f5011602240338065011a488c733887d14b2331c6798d3f22a2224c7e186b90d6e1c242f48b1d244a2c449148b39119a3b4c22e5229964a17a449880690fb62cd43478553244f0ce43b85225958a0274540821707cd399e20892249c9b2c243ec8e6708223932912c7c514d62d02911cb09073e0eac1d983b116222c3458c8249093e0d1c56a8c689c9b1f145a080ab014e39345354e678fb224c459287c5168217d405680a9011602240468dd91cce1d743848fc30d4a3b8a733c5f51bb21f6459287c51682022c044808d1cce2ce44668b1914d621f420c842914b22c545888cf30692223c3528f1b1f85)) (q (ReplayFast.packedGroup 6 0x1f1459c8ecd0ee21f1459c92051502386c3b887c507221dd4045808d209608947524a818ee21f1459c8cc91dc1278e1ea888693c302340108225126f146c3c849319672051c6fb8b2c91e702342f385e50a36026c112879089c7138c2aa43918fb21fd41c84899868e04741dd83988f8b1f643ff83908b170d1c6348cdd003a47921c8c06b1681027600f817e80d701ac44c809d167a37345868b1d19221e9c59c409d926201ae03589e114de34cc74b89e114ea23d45398a1514d226bc5378df900d6051c5968b1911320d641c887c516421abc445808b0112019c032808d013a090c1de858b164a17342ff80d706f611741f08879126e3f0c3758f8f0e5e16340f681e50166039c80081648b1745b443c409d9b9a2c3458c8b21028e2cb4562809d1502029c20888790b9623cc1be83d5161207b453385ff0bfa1cd4397849506260c5407085631866162a479c5cb189a2c82053c3bd06f101ae0a38b2d11321f1459086af111e0e7c58c80ab014e01ac59e83af1c9501ae5378c851bf20e7c58c8147165a02a40538dcd161a0eb4584806b1c2a035c56848998f8a2c840a38b2d0d5e02a4053808b011202344e988f3073e278c5888b19074222641d18b0d14de2c240358e1b1bf232142e68e1516622c7406b85071d792c463e28b21028e2cb4357888f13c61f145908a6f190a0e7c046808b0112274c0a38b2d16222c3400583a7162a01ac8c98d6a962316cc59c8a6f12fe37e40a38b2d0d5e02ac0548e1b1b922cc41198815116237c4231806b0972038c6d9841110e60daa4f1c08d011602244e98b3d074a3a624f0c7c51642051c6f248f391e61f145908147165a1abc61048f38f8a2c840a38b2d0d5e23cc4f08b3d011a022c04489d30f8a2c840a38b2d0d5e32144f18b251b6a385458480d7164a2c840a38b2d0152029c1e48ad1a326053a4f1c08d011602244e983910f8a2c840a38b2d0d5e278c6d985cb10f1278e31089e100d62cf24f0c7c51642051c59689b98d5e3b8a1c8c9b9011a022c0448391167a0d1c4e989e116121f14445806700ca0f8422f90c3011a022c04489d3015602a40538065073e0e9458c83530972041c85149e1988e1f145908147165a1abc1d58ee2931b107c563439186a60d1c1c88147165a1f1459086af0116022404689d31ca2263458480e30eea139c8408391161a263458487c516420234045808913a60cec4f08528931b0234045808913a61f145908147165a1abc44589e3163222645378df912fe26324f1c065020e02ac05480a700ce0f6c0a7838f069e117c25c498d8f8a01940838391161a2c84094808d011602244e98147165a1abc4458ac5015602a4053809d00ce01945408cbb07920d3c03584c5029e2c5422f85cd1c2a0e3c58e841f21da039425c8e47223a0e8458c43918f8a2c840a38b2d0d5e019405580a9014e022c044808d1b9a274c083898d16320f64147828d0466223c537897f07220cec071836b13c3107c4dcc34f16292636046808b011237344e9833b0f8a2c840a38b2d085230a4537897f131a0e7c1ee91211611263619d80ab0152029c147828d04660dac071839196120e440a747c5828e2cb45888b3d163a2634046808b011237344e9860713c62cc491b8e91164a141c4dc861d09ea38cc37883c719761f1404d9235021618bc56889ec9373051c596808d011602246e689d3137217942f38d81013627b43e28cf307b2278291bcb11167a263471c898d16222cf46e680650062007c06183c7197648d60a38b2d16222cf4443864d164a34bc1cb4ad199e6223c75c8ad11629373605580a71b9948ce3748ca2a46303f4900c3d106f938fe1dc8378962338fc4f1c9e30b9626e42f08b1093c726340458089011a21e44f189d31d1a2c5475c8e1b240229bc59e8b091a66236a4f1c9e309ea33226e6c2491b993ae620f88909c73196c6f6c3dd110d2c460a38b2d164a1bc458e888f14de29cc6428a151d7218a2568c147165a022c044808d0d321a7c5688fc2931b2c344c68e39167926365868ded16622c743d38b39131a221c1e48b10931b051c596808d0cb6193459286f1246209a44c6851b1ba926365928147165a022400f898ca463193432d8089011a1e4428d801f004213d40938c7f209537b63d08b1c931b13d4093898d20952c465888d8316312c466f68b09028e2cb40f6839f163a2c340248607185210a45378a75125a23d409d8de1092a035c58a84630c323a44588522f888622a2912c0fd0c39486e15787d0a423096c1ca51fd803a041a4dcc147165a022c044808d0d5e1a7c4dc8b2085d7125424c82eb063d463600e822518d145b62f685eb0135450e30e861f0bc21992873c01f006139b637885cd0d5e39b43144fb1858a0b2c24c4f2d8ada159c39a4ebf8dea450a726c6f71c5f11b44594e279bf2453a6dec0b106cd36c61d1918c96230d3c04485e30bce1794717809b081e08ac1ca839d0792049a4dcc5e31f85250e1a38942926f17c42f7809a8f8b02ac053828f044a0a3238fc4df0a39085e3f788a2828f2c745888b3d1c4e1c7c3e28b41028e2c5420c821716421c8404e8a8108d224dc4dc8b24926f085c5908147162a389c49b80ad0152192c3ac86e91bd1356e0c984949623051c58a8e2708d202a449b80ad042e2c8432b923293733afc32c8d3114d6) (q (ReplayFast.packedGroup 6 0x118c64c5243876e3e427c6c469172d1836306845308aa3e32306c87706fe490c3068cef1151491623f8018a48721dc07f837ea48310ec21c8072a47f1ddc27b860b247b22a491dc447088a01ca91cc8a71146111c67752378f462ef291ac53318693e360398cef1f19484e3d8867ca39f23048e752058bc217949028be1241e17849028be10bce1794527825d16d21ea45de520f8f1e401c3c852058bc247ce3ce8bbca3b711d41ca4da7916234a46d345dd8596484a160c2c70581010602085dca3af01048eb51d98082476a8e7c041239d472602091c8a3a301048ec50438082410a680c0411a0133be0208cee9a77010469d4f5b80823d6a780c0411e0123c602088f08433010410c4ef780823bda77ac0411de9423e020908e9ac701046b14a8380822a0a773c0411dcd36860208da09b1f01046c74d79808235e26b7c0411add359e0208d668033010400c40178082005a00dc041003535060208d4099ef010467b4ef980823be2669c04119a530de0208c36995301046544d898082362262ec04118b930ee0208c3a985b01046164a538082294a519c041146528a60208a28934701044d148b5808222d2340c0410d010136020804c89f3010427c4073808201ca1b8c04106e1061e020818688670b2c21951c5881a101c0e991c4a1eb173487a887ca39734845fa51af80821b243628072a35b03f40d381a91a0e21dc30c413d877603f409e519f808201341425193878a40da8c7c3a30b75458e020801b22c545b646e8c33067e2a028b4c0411a822032890c0410492015c3ba857f23ad04063ad875f0af2040221fc041087d04f60208d0706fa04f416e911d835e117288ac04106e21f42875c85123594366020801b22d12cb602083990f222cb43c750bd834632ea7b1c1db1ec5428e02086cf0da601ca840c7d50f9e0c1c15850678082006400b801b140540ce0d6837a9c6b010445f8e34a0630b2c619488987b2232444450018b42137c2aa4fc98042153c1594fb78082152c03986c302de1a427d9c12307393e2e11f8f8a9f330d5c1aa8a1a9e7f007c0934cbb83a232ea77fc5190b864742776c1a5040d3b860ed81d30d213b6e0ba840c9d9b08143af4ebd8662130a75bc04110ca218c19885c519a628cc4554ea58242023a74cc1d701a915be2cc856e9d2f002c5bc4e8f859e0cd2728c25f1b29392e6fa872e9c7719443204e3390362e2270dc2dd080d380638288b3038618c26f2c9af116622bc33b82f90b22369a6e6c5730aad37262e68d819e86223a6aac06d0dcd32ee065817e8bf3010400b85f8988f3cfc5e886a517d530fe0d18c218afa1b9a5a0c1ed1fda36ca59ec25f07292ce607183a3231d2cd60d5846096630f1c207822b04992cb60eb84f8964b0c2c0544b21824a190a58eca8d169d02a602080a895ab21bc7db45b1885216c205ec359017900261378008927b173c49e400786b2001a41cc35315a920de020819f00e51b8641b809910711b7636e806f0dc12c662e790d88b6310c42d840bd84de02f2285c03f0a1524f619e893c82670d6409945418a8247ca58ac33d1f912c460508efe95a317947cc4aa1955e419a546c3a322412a061d0903294bb20045464a498bc2445250bc5ab1c752786418899a92630efc85e48f38c9643aa3e2c2bf15411c7e1818fb28c0f168438f455d844e472a200c0410032005c00d8a1687fb010400c8017003629221c8c0cb235d051e02080170036006454440ad96ea098c60240ab80823552054c0191dd9026e5ed88f917d1023649989e8811710f4453406b907a1f42020c041163901a68cf862c80cf00741218c68808301043e280ab015a219c4078147165a02a458c8a8100d238246f88b15164a3a34032c4dd0bc20ce2020ca81008213d41c880a900ce0194035920f115230fc3b9808b10f23a3c114845706ae026a045c5e111e502261aa887880d72ce4054814711aa2a0402084f500d6203c40a8b311d9a02343c6902b0a3501ae02080a9028e235475b8b3d115e051c59686f120562c92020ca8100d20ce426d84dd003e051c5968b21072202a459c85b909ce022c044808d08023f0c2ae8b3500d62d043038879011201941fe80408c0f051c45488a50c0e235a2aec089011602340a38b2d1502139c59c85b916420e44034833909b610047e184dd0042019c3ea82b110f2101402044018dda173c34d903087230e440348b391502022c046883b08020e4459a89310bc21572498ca8109ea3b6a200c33909b22c42054ca8100ce01a456880a9067210043e28391101a2cd445f902b0abb24c4592440195a202b40558401119221b2200cad10c0e2ce42008b3500d615745a0406b8fb601aa200c0a90116019c0468401107a27843e8822f01360d5c15849e1950202a40348339011a022c200883d011a297443c4401950201a4054833915a21dcc20085e71db5157645f88a28803181c032809b048627843268e91110e0f6c01840a995a22a0405580a90116019c01084db1842311c65d88c9117e2ce45a0806b0fb62cd43ea82b10aba0d24200877300660f6425c4c2195021364045808d0f8a0e446108b38997748745404c4780422b4403388830ee60f3c6818032984320ec588c78d240929762f18a5c961b1bb434f872a96130d941b6834101d12b467008b3c958b17a47464a818ee2) (ReplayFast.packedGroup 6 0x3fee5a68b671ff62ea214ec3f507e20bc414e53c5972e4ee474953c388522e429e0c3bf1529242e0d0890aa77f21dc132839ca77b2f4c5e68daf17754eee7e68b2aa7732f7c3578bcca76f051c7c48a88a76b228c98288d6a767030c02153b18d5e2fda9d7c7cf060e1f5212cc25904614eb604a883c82f305e404752bd86a64af29d5c24506f14ea620f83f4a74f19140618b04a74b49243e853a3975637c45d753a18d1e4e5c34a539f973a4bd49cecde917614e6e5f18bf9272234b29ccc397072a010c13285f8a72f075498b539584d60e729c9cba508d22ee29c8cb9f08d22eca9c7c8b1271b4e3440a881318014e36601881b18114e2e1e7837a8b5b1c2c2d65389854e1f529c3cbe30de22fe29c2cfd125e94d761a4935ca63f4c7c15387d10faa154441e538383ae17e233fc67f0f9e16ac41e5381973637c45cb5365a6c64d94749537f97463a4c5c6537d9a122ea29afc5ef003e154c9af4c2d917e30b29bdcbbb17a239745eb53798d8601ca9bbcbbd17c21e645f25345a6e24d14447537597b617345f4537386960d3458253719d262e2c7558b88a6df06b40d7837ea6db0ee466b44a18942128c3af5303868e4c0a9b5cb9502662dfa9b4c3bb19ad4d9e0eb81d3011e0d4c06a53659daa0fba9b1c41f08322dea9b0c8d51a954d7e9af8696a6570cc4995535f8346074c0bf43f99a6e111422383f900e615c43ea535d887e0dfa9adcc930fa14cde2f49336a5732e8c6058c13181e4ae45c64e7b869a39ea9acc8930d5e2f547a08bd6a6af20ec0a353558ae2136c19c5353973a20545d0535199761a4a9a7cba3171a0cf41f8534d974a04cc5c7534b972e04cc5c0534981e603529a3d013150d4d165cf87db17414d0e5d38bb10f322ed29a0c33d08260fc299fd30f02664cf65c98b9d26771e645d0530fa61e2e2a64fcc9f15254ce65d98fd1176132f61f88cbd1bc14cd632593349c6738cc5c353378e26006c00b8b04a66b190c63885f90246144c023533389b2146a998cc0d1036301a997c04323c934f61a38d3ca65b17bc2f88092a657230c4345317818a4c5a994c5ef0be20242993c06f00e21172992c6370a354c8e1548230a64322cc45892f3102a4bd298fc30d060a1f4298ecb75174600245c6531b919a21a298cc1db03a61a4a98bc19f02fd4c565cb9313973a2e6c12b8ba0a623002c5d2492f867a24ba987cb87261b1e645be410782aa055c0d28106a6172fdc5ce8bb1170e3c9c5aa530997422ed45c58bfb11f62d62983cbd70b9a2f92982ca3311514c0e2249301876e0de297fcb970b9a2e5297ec3cd1a0d4bee6058fd1180945168a28c0aa5e34bc460852f987a60de297bcbe90de22ffa97acbf70de22f82979cbe50de22fea978cbe917fe095c60352ef9806141c5e352ed97ce1bc45fe52eb865a0b8a974c8a9114610f446b52e784b608c2972cc29111e2ea4971c6af175d4b8622380728aef15dc19c4a1f88023f4450f52df8b021f3a96ec0730a96359a96dc3490fa21fc465492d9887e3b6a96bc1d703a2103a96ac6c91d21443e037807108bd3b364668ecc9c0f17bc7034a53918a443c5294a0d919a2832969c32725a311ec26052cf88a6201c45251538692454a966c5e31b1a38a434a52cb8c3a035c66c8366a4c301cc2249260a59315f422452c7868a26c2962c5ed02421922961c23f18cd4b062738cc8a3eb481432791f49fbb057c7ee52bf86a60d4401252bd86a2023a95dc11d07820e6a95cc41f1e814ade30d8add00614ad612f839aa56718740a18616a5631d0439d8616a55f04641cd52ad81c62e4449e8bb8a557145c02352a988521252953c3c5009e0542952c5191df211fc2408146a5472c943c852938a3211f423d9292a543145c3ca529f88ea102294ec263077e2cb4914529b8a5a19da94cc5ab03b60c3400c50df83ce437a94bc1230bda192294ac47d01560d1c1db847b0bf20e62949c01925094a4641a88330bf14a3e435886305b60cd2946c95312014a2e67b8866a513154c8405287868e0ee478352858a2e146400b8046a507006c00b8019149d4a061a383b924bd49fe1358a830c910a2e058811284db0a3414582d704d949f6039927b89ee185a93cc93314e949de16b8336a4eb166c28d52738cb2428c30c527184860df2937c04f02ad49b612591d70eed3ede3868fb6a4d717346eb526985fa0cda933c581117e499c25f84bb03520f6c03982d50816101c78c81c906ae1b040c052678b020b6c03981a3006e102417d8355066e1fbc159526587b212ec25e832d035201ca88fc821223d498e1e08d6aa4c303e41bd525f84c60e62243c6f10d5e497c449848710fa298450a8e3d1a59121e2438d2ca4bf1abc3788a6f14e634cc50a887d1a5a1234397525d8d4a19ea224c44b089201ca548ca910d21496e2f18da315231a3c0ba854b00e50b1621489a914de44bc24a8c291b560b148508193152149663eb8a6d0e3d495e24992559a920d927acc4451eb1494e1e38886a4a32d5c1d88bb2a49f3e1c12d8044a49b229445186d91a013a6e45f8f0086370c6c74d524b914e228c4028d009f5313dc1218776944f2964679841f067a289c7494e6194b233cc87b8e611f52205c52d4fa988e2413c7d489090bf5398687b8a5919e6413c4598d290e0224246118e610bf549261558018a48f))))) (q (q (q (ReplayFast.packedGroup 6 0x3554a54554185a230c2a54c5531c0e52a49445097848e425aa9fc1cd03ae055a96fc54b25bd54f619684b8aa7701bc2c08e1eaa730a6411154db8be2536a09ec347027936be5ce8b9717264bfc6d7553780920c7aa9ac2030eb954ce603943917b552060369480aa63045c021552fa7424402a96cb7907562d1aa95c17d012554a636588a28abf34a42af552781f64432a92cbb1074a2e1aa91c46908260cf49ad55218bd25472a8fc5e9068e417c44c90370e261c54055551d8bde17c4927551b874a2d12a8cc1a5034e0deaa8bcb47169244c45ac55158ba6039a963d079258e2362a89c7f129cd54461aa840caa1f0c14204550d867a26c270fc68f1c3e1a4aa85c807089e22aa4a3c01b128d54269208477097d541e4b48a54aa0b056c9a053c1877e484441c93c0aa07104c1d28492aa032e5c19e8b80a9ff2e6c19e8b84a9fb2ef43788bc0a9f702940508734a4230d44908506da0da2de2a7cd241299953de4078e08a9eb086c12954f38bc6185aa78ccf31bc553be4478eb927b14e969d28018a513008494453a5905a4e92a76cb9b1d262e12152ccbb28e508ee11d82a505c553ae1eb8205098553a62a98a6ca6fb4df45ca54e78a964772a72c54b035a01caa71ca4d0d5e28e2a70c8b128f7118c2074e9986ae51ec74c8016a9bf4b642a587d4a5b30d2496c80728d071a0c9c44d6f86aa35baa6ed1dd1e3e152c92054db86ae51eaa6cc46b230d535e240847f22c5496e8d7925aa9ab0d2421f94cca1b3005c86c52e1a99a3d6497054d39a0222a2a68c7870c51533e4eb85bca99b10242038175299104d60858134a9971bd437b8c2318661ad42168892a9930a9c0394d5b94c623d452c8cf3085a356c44954c793462a42a62c56b111d317e2188c5ea30f39648c346238d72438444944d18b26188c268850ca98710f445554c1884e1252a5fc19d040d52f694a8396a9770ebc1d88b42a973152c98254b7a96e092c4d18d36a96f0b743fa82431a02152c84054b5972a38245d454b3a7e62de2a58c0970e1a393aa57c6f1175552b63ff86c1121d52ae35c86b711f952a634b81a31a75529e08a8042a94b03e41c054a3a92646bc66654a18bd23a72a40c5e301fe52029adc99126b60fbaa4fc41f067a0fbaa4ec3a907662d12a4dc705117152662319320a92f118c9c75495a4824a7e1a7929ea92746bc6d154919e7236aaa47cbbb0d5e2f02a46cbcb0a0e2fa2a45c445134549162409244a9131ba475a548791664bd47e89386a90b48bc12589a2a907477415782310aa21f44185883ca90346bc30e547fa2de2d22a3ec5ef0d221a3c0ba854700e551ee0be8c49156a102434b91af26f206bc2b986e6a8cf2994a338032a8f30f349305163802e458aa3bc0370dcd51d641690b8a6f31afc9bc4ecd8ca63b3270dce1b006551ce3038648a8e3154441587cea8df2ae4207544588ee511248ac42f1ef1094611a833f04a224526aac0711aa951b672b840d060a0acaa35c22100e551a65998af715660b1460644a18b861282a33c2dd081551962f7801b02f61a5aa31cbb708522e32312c62500e54fee9fd8ba2a8c321dc3428ab4a8bf2f442dc8bbaa8bb1d3c25f545b971236ac5d954598a0e2f12a1ed35d06920b44a1e5457a482102aa2acb9317362e548088b9c9ac722fc6b15453860e0c0c3ca545197fa2f9c6028257181d513e1aa82a3081d513638987150035512e2d5883aa8931c2c386801aa847508c5fc5447854201caa22c32b097d510e5d192ed27e935ce6068bb317f22d5c5c48d7327223e02a20c333077e12e2a1fce0527c150f621f8406864710e41508322a87709ac18754398b9a36ba2cec59d0b5621a28bec5ef002a45f49d7801a9e3f0d5478f543783560352a12c3552849470e0218045238550d60bd840ea8670d5c43c5431804650be8e088aea85b169c2d58794a6470d549918267003150ae1aa9356a853302412b8bf8a6af0244049808f26ad321e4668c86a81b50345eb542788523d02a12c2af081d4bf61a4843725f9508e3578bd4a84305ec3868692a83f4ca41595323a6460062a0ed1dd0126506e3e793af1079506647c8be0a7ab4f540934af981322be2a0bc26b072950562f193a1259a38a4a09c097262d39fe9d7917d1cfd50469d88bd2a81f4ee45f4540d98221abc5fd53b1a762301aa05c37f06f20f540814ed790ee1a5400a8ed6a8131ba49f35407974a2fa45dc8d1d17fd4dce43b9372a80b2e946038c1122622ee2a01c3bf09755006449936316f236ac5c853c3a6c64f0c5bc53ff823217e29fec893111e35cc3ed8ba11a122ed29fdce09176d4fe62f487090d1d4afe95f8878a6b70a449ad53f79bd242bc45753f59bd22eda9f9ce0916f5162e1a390370b154fc65c98469174d4fbe45788b327d74fac9c853ed815217e41cd53eb90364f5a9f4c5a70a394f9e9c688aea7cb17c49e353e3974204cc5c553e1973e04cc5c440cb8196010a9efc00b17354f7600593db973e2e6c5ce8e55172d4f665d28b9b0d5e2e529ebcb9d08d22ec29eac1d903a21a4a9d1c70d27aa1a4a9c0d3a31c124e029eac1c90eb94f4e07d9272a2fb15448be432386460b8a8bdc55122f54f465cd93cf8de22e5a857d0af176938fe1a38e3ea79b0b6422f53cb8aa21c2c34753c987de06fc0b353c790ee0e7405493bf0089) (ReplayFast.packedGroup 6 0x206ca5994fd172236c45a354fd91623824a86846f162e2b6c2e88c2313a23e84233c2990a750e364418b9517a62ea446a95b52ac100be233802f071a4f164658cb2a6ef15d43b8438d871a4ddc233802f071a0f3c98992611be22fdc936cbfb0f322f02930c347101e4e3474e8f670bde498419c926ca6270f3c6348e9ca3a31e6c5b64e419c82565a6f3c2491c7d17662ec8de6929f090c8e8438d88ce3244017c4670b6632dc46592f108ce32dc1e18887119616cc242887b005e2f34a078b9717ca2c8c5738bdf17024f145378a73001225fc50a8f4d21ee13ac48489870cc204a41da8bbd208e16e45888734805f119c65b88cb0b660e342338cb7119616cc01795790252253c5cd93d92aee2e824a7d31328222fdc60192f5129e2f0a989ca1926263fc42328815280a1a647038c67047e538aa02c33d0b9a3a4c53793211be241bc6fc89b315562bbc595803521da1d943b388dc88cb107c19e8ab715f650345e38e9308ca29ba989d38d2b4a1e64a7e402f88ce32dc46585b3005e0e365c290e51be100be2338cb7119616cc9898467196e232c1e185b30016547450c94052a8621e47f88351152a0e3401784a705195016adc938d280a5692adcd4112b6e2d52a02c5cd083e0cf4a0295b728461d8c7a18f40ab6f3a4c6b68db4ab4b37c45fd540596a639545ab4a1997a62f4412b8bd688cf119c50c8ba5180e2ee4a028ef32b49501650c940514322ee45d28b8f08260cf45ed8be90b9a301c23388c723d656ec5bb8b5d0a5256344bd8c0d0ec626c2adad5932b19221632e88849433119c50c83bd068e3454add8c69110e553c3a58690a30f14243c44ef3918e345250cc4671de656ecada8a19168e2a4c5898b9d172a2b5c5c88b7917420e8c2148f5514de0b146d5902920de11ac35b91869eab038c6fc897f1a1e40641b64a199de64d0c9b184672b7656d477995b7143256e45c34a199fe256ec19e8133078e5474443888310f21d2c1a88e07149a3d5450c55bb8cba14c2adcd131171556de9c68e08a97f1d74a5f86929de7119c46388df23d6220c1cf958d2b6a3bcc5ce8aaf15e62cbc5e98bb1170e501c5aa55b5979a2e5c5518b2315ce2eac5c09407169d3bce77995b3974e1e845b14ef39de62e4cacdc7a116c13bce7799522ab1b1fb43b8877328d34d5484c4ef38b9a4d8c77994691c663822a34c33d226a25ec4bf89b10ec64e44a344ef3968a0cf42348ef2aa472eec3d08b66a80f11a4acd4ef3968a2a1c5658b0716ae56341624b1d85ae21b2233cb1d280d11966fc81c52032389218cc413067a17340f680e3074623ec89a88e508ce11944bd89831a7e320c50a89a71de612646118319210d2c769cf8b1d2a4656c646a8d14aa472c74ab293658fda1dc43b993550496090c8404b1d9b5e002c58e8eb191aa47aa58ecb1d1b5f2e6c9ec8b9728021bc45378c851b5d2c769b18b1d02523f647588aab15de2f7c5d794ff170a2f04ab287ed0ee6548c11981c49d631abcad88bab17020cf42348e092aca4d9440787ed1d6156c6357940114de37e48c084e70ee21fb4ab255938fda1dc43b99355048e08fc8404fd9ab262f420e2c5070b9a25fc64289b306d650e431687650ece03740e28fd89eab038c1d18c6f1eaa2632ad7c24318cd56b69aa95aba75e15743ea5033a0661a42ac6c76313652c76ac695a7163a56a6a7f911c963b1abcad48b1d0fda21bc3b884e71bf544769b18aab15de2cac5d7911d170956a63578b1d0ec64e6aad3cb53169234745a7558dab1a2f426fdcdfb28015696ab88e089f7f232c32e8fbeab37106419e959aa43f1944440511d88d2566a721cc1117722ffc5d28e4308260cf41cf81ed01c60d9c69f83c7134e487c5bb50338d2e35542b9911d20661b9aad1ca8d168d56565ce8bd317ee2ec45c3959516a9568697b959faae222baacec8fb07ba2d72acdc3a301c6282e50582c4aa9f040c1bd837d264e553a7c3c2dd00e531a61a385f10bde3e1cab38c68820703140cf8102ab3319546f65597867621cc626cc4d06f5565619e8a8c963b3f7c19e8b1c9fbf3f7c5c05593ab1a2e52ac8d4012b1f35b46d84b1d963a2fa497b8bb91fde2d7258ed40114de26cc2e68b1d175556365e68d1d1751562e2c0857910d94c269848bd6ab1306840d38e4f0d2616643ae53a38246479270fce0d0d8235945198c570af64e8c70f5587a7ae23eaac2c25717a112a625485fcaa7722f43608e0d114634042ba857b274654eaac1cb9704ae2e6aac0cbab04ae2ebaabfd3191c3d55f67bd8bf8aaf722ec96789a3249555e600593e326962e6c9ec95778de25152abad0bd073555ce2349320a52f192494b8042aae3205460853ad812e4eb2ab7cba517b655b65ff8b5d17722e3cab5d39311f555a62f186bd0cae185a033c34b00cd3fa632e8fe8aacf08940224aad955a2da2aafc5e92abe190aab2d39b10364e02a7ed4fd115d558e5d48b952ac3556c704555f8c82181c85e555d90362f8aaadc81b17a9556616b82dd097d54a64049528a17b1a3c85e8696aaaf091c1714dc98d5e3722852d0a517cd55562d28556aaa733bc454877705ba115aaa8cbf903da2d5a9b6c24926d905fe04b801f0a9a05fc34b554f85ba55360d08072aa972ed42098b8aaa932e74aa3c79d1725551669d87c90d8605bc34955439c0e)) (q (ReplayFast.packedGroup 6 0x21d619e887524d6141c5e54e43919247ac0054a4d802e006c5264c4582c21ba46228e431edf35345d04e4382c231147214a1d802e006c00c8a1c86332ffc5dc8abf167e2fa46088b0306322d72721c6e927ed293600c8a4c988b05846228e43070a2e92721c161188a1ba47b78e4327dd36be5d093d928a9311644583591b5e1ba462292fb0b9a1bcc80552fb9bd22eaa622c6e9200921d619e85cd0de631146eb4161805e30140b08875181e26de3cc8bc890eb1d8c9d18c0a82c34bec4db8a53005e2e8c19e8be717b217346028c13083e26c443a89b314d225ec4ca935b2ac222443ec8160aac30d6495c535b805e2f645d1833d17ce173443a8995136225ec53489b3180a55843f68160989f038c6878c4f06d505865d1841f067a2bfc59d8abb06b219a4448937f18be41bc9ad86b71fee00d423882c9057e0f8c0b05561805e2f645d1833d17ce17344d88a69180a2bfc59d8abb1816107c4488c5f1fa241bc3f187e11fed52b65178972a5f726dc97d802f176e2e8c60294ad2ac14bee01792fb176e00bc602876318162e8c9d19561a262303a9d1c3592b694bee0178bb7005e304c0178ba308262f645f385cd067a26c453488910fb226cc234935b25f526de0178bd9174630145f395610ec6302c9d184852ada54740f7cc0f0ec6302c3b3876517fa2bfc55d8c13083e1abc44981c514de29cc69d8df9142a06148c090ed11b225144db81ef0ac616e4277556d890a28a43b18c0b0fda2ff457f8abb18260716357841f0ece1d9419e85cd112656dc5378a731bf228548c0956321da139c46c8779128a26dc11981ef0ac607142775561805e2f645d195612745558e07286b10bfd5586602942ba85655169768d4ca8db03942ff542b97fa2f9c2e686f3182628a460753a3805e510a47fc82111fd17ee82785fa87f31fd41fc4c698bd231a299bc01d27454b3e1ab942aa4bb1c5499b48a191423c72925c5cf24b945f62a9917c9f670d4c7d951f1888247c26c7d08f1b1d364e46092cf19a6492a529c8c514a6364c5194fa39f9a3e8a0c8cfcd03213a660be8e98a143028c8504ad5807e2b52819c3b720654e8e1a993a2a66b0d24a3652678bc24cd2450c8a124cd3ee63588fb8940f0d24503400986b20022a93c70d2a8950f6038943ca82b1854a0a53e58bde4f92a8fc02125854a9e95381529d6f233475b498d867a2632a85c6592a4d4cae1dd951e84a31d9c1284807900e4caa9d4c33d27514d7e9af8e06a5a70efc96951f58c4247d28b4c58122d143361d490cca3e30d1c8f84a8384d62a0aa79c8c32a154c9636394f29a7b0edc69e52718b4e4c928f1c34b24e13f2604c8fc89f3318548f14f9586923e6231dc63b1f29315626d8c5480830b8402046f3867a1abc7a18e9283df17346d9872b0e6a1bcc0f7555f8142028c24c55438fea1dcaa9dc6f303ca1cbaa38c7ed28e10a76059829c842f4fc45e08ba716fa23ec5a5402f805e085ca8ec7f5262b1dc470fd5ad0ee50e363fa94b70ee5085e70f82170caa557a10bc217071a00bc45f938d262a2e747048bb0a62b00bc1c688bd042e22fc9c693152b023824ac1551790ee17c42f794b52ace08fc0218398a96b17bc633531598124bcc75a4e1f805e0e3445e88bf042e4c542f48e9d271a52d470f8b9d2a3a2e8270fce1f271a545ca8e8bf71762561c5c3551d91621e649f85517aa2e2d5298ac02f071a22f410b95292a3a4c52a94c3bd29c554761c6802f117a002ca7ec3c729c7198444353dd84961dca99fcbd1179a4c3e6fb8bd4a61317345d5515b975e2ecc87ecbab1def1bc475a8bb09c3f2ed42349308871b00bc70f8d1511060f1c1c68ef70bd24f721c6c6cb0d9a0e3270fc6c12a76383445182e11c3e3bc4ac48456a19f0f6c330438d99de23c210bc02f1176085c1c64e439176085e10b86c11c850e360178a292af622ec1c686c11c1a228c7788c5d034e06843ae85c31c9d0e3601788bb071a17a47218ef6870b22ec1c2438d805e22ec46f838c9c871b2c36689a318ba229416c8a1ba19e21b21c6c8bb0cc222021c2d5290ffe23c2017c02f071a194444385e90c860e1443c438d871a0f0c50d4b019a12456c7f14a1b871a0ef41c68b011c86235450d4e4397b6390c5c74a1b805e220432a838d073e17a43348d732a8621e463390fd046608a45018a1b29c61df2580c38d2b6a2c0280ad56f1ae756546b9956296032c045d28bdb17fe2ee45c7931127265672580c38d005e19a480a83c71d2e001c6b98b94871b00bc4418b0111920e344438655009a4c3c6018bc30f4e40cc5b7530f805e220c58088c9071a221c32a804d1e2a40ce1248e3f09660a3a78acf150f421e645b94f15978e1e6c5b24b01805e221c32a838d0bd20d1caa79032952b2e545e9956117510e36441838d11922a546038c110f322f2a54ac02f11060e344648a95110e19543108f1516022fdc6c3879917f52c06580933c952b00bc441838d1192221c32a804d0bd2550c43c8c67045243f4ab38a95094e0a3499f50fd8bd203440668d0521f92c06357930f268a107c19e8a6f1bf225fc58080e306d640643024f159e2a0e360178883110e1954334838d11aa56d46b9956d174935ceaca8d73173656a45a94d738d5e50045378a7114d229cc53a8df9145e285447a8c5b09d64fbc6b986f70ec6) (ReplayFast.packedGroup 6 0x1a5c0ba86e6a6b7274c61695a095fb154c7548afd0f9d4be612492f8a65f55f45fd52db86920abc99792db105600640bd840d2a2610fa99dc481023e342a620c5cd18814cbe41682ad25b54b7e96f8072a5f701bc036880c93a74bec4e9531380da092c34052fb90f6050c1de894f077a0d249718e8d1fe247942f780429cff4e346f8467f8fee152c9d7941b1cfe19fc2a0869702fa5072971c3d322414b661a4843f23b20dec12580f900e5465e3fb92d89f2b0ef474e8ff11bb631a47ca87ed129e015c9974f9591aa2592572ca4d08860d241de894f06f252146778175140d29363fa94850ee5274e4e98b8117562f8443d8143149a3e54407955d102a2b945f24f9597d22f345ef940f1b5629bc6fc8ae716462a8c45788b10dd21bdc37a846308d6536c61190ed177a3a342e585ef0bfa293c274821111b929364e9887b028629345f04f23a65a3a32526c38517ca3c8c3cd8b6893a729344e98b8717ee2ec42e68f9525c6301ca088dab14d2328469682f91f993e566f88bf693a721ec0a1919725c6274c407881510362fec5fc87ed28e21dcca3a87cf0fa2251c168817b1e764b742f883571ede3d8c0ec943693a721ec0a1919725c629344e98bb916f62c5c54b880f0b9a1bc4412881b215e2ecc3f694711cf251d43e787d11d0a0ff427389ed03663cec8c08629015e277c3c3850b067e26c24e9ca4d10f6050c8cb92fb101e208c4128fcd1c6643943f694711cf251d43e787d113a6307479d8f950be221e27e6c6f10d5e17346d58fef14de29cc6fc8c85142a43b486e88f92a763f3475d52fba32e4b8c407957126622b967b38e790fda2b92971c80f070a4e3443ac7f510ea1f3a95acab5056549861a78394a32f465c6f88b6d23931e845e0519790f6050c791c3c72a2e3a32526c87b02862f4cac28bd71e46203caad87ed28e251d43e787d1149a3cec8bdc5f11d194476451948b114943462a99464a0cf22ec8e486cb0d9a48ec62e88a49fbf0d5c7b18ab5166a0352598c34f072e2cc41ce4fd9916622bc231880f1add3dbe04a817b0d221a5c2b98f7f1aaa1b9c20681ad1d323cec2ab802105653cee2a982af011d39061e788cb10960d1c94a83950e86465c9f64a29805e1ba45148dafa1ca22ba514c5b30a7f00bc374853f173a2de47798f6e8a7f14fc01786e91de64fda29fce41005d050e0b0814317b22f9c6028b8d17fa1734976853f0ec6302c1c68c131d0a27b4a6888ae8a7f050c5f38c0502c22e346d792ed17fa14fc5148fd88a7f2f642e68c0518261abc1db89db0a7d3a163578cc719e647fc8c04dafa886050e0b081431b5e2fdc5f08b870b663cea6d7ce850b6600bc3748daf005e1ba46fd8f3b879e4c4c9308df09d0b00bc3748b791e7635345c54143a73e3a1401786e902c21d8c0a18b79173e4d947b74e85805e1ba4742939d17393a1601786e902c2050c5bc8f6f077a2e5c5ca8b9b25fe55ec5d293d915f23bbc685810b11f2276c4f6414382c2050a720c6e920d9276e6638cf31c8227da0f7ce851cb9050e0178af91dde07bc6858943077a221c330894f02860934124936883df3f7c5c241c59d8a4b8c447416182c21ba418c8bd9180a2e8c0e2870d0e16458c0f789db0ec6302c71a8fd99a9a303a71ac8cd06561fb4416886493b72f9c60286e90b9a3f0429fc9ed21a107be18c816117461ba49fa41c586322e8c6028be717b205844ed8763181614fc2428af9038a1fd4514917b283619fca5c41c58ec6302c5fe8aff1576304c0f787ed0389276e18c8ba317b23014a15853f8632510a232c3c525690c660b086e906b20c64232853f173a1d8c71a493f8d8222f43fa88a28a7f441c29f4875a6aa1dc229fc6e9273a1ba41ac876327ee56d49c888b288cb058418c86e908ca2e749ce853f185a301a29fc8cb17a62f842e68b9d067a26c44bd841f1f7e2d540718d7106cd11960b083190e161c343748465172e4bfc833853f172a419c5cb8b930a0e49ac19d83c308f60e5412f959a8a7f2e54334853f17260e1499d453f97220b945898a9315ae2e945c98507287249ac83789ed067e0d046638e4711663ad423680051846275446e853f09d224fa232c16106321ba4883900525f6173419e89b513b650e46f48ba686330584374887506322e742328c2d2739119618c8be117a62fdc5ce886f0dd24ec460390d31d2629bc5e18df9190a4604290862886331ba41ac8763063230b471a83191fb21ba46d783190ec63f649ad8afd15f21ba488e81292b3e37ec3579405102a119288ec35900160f6488e8bf91fe2548443c83511b22154c51c511dab3e1abcadb9405102a2d627ecc3591e77002c46483d906663dcc38e81db1e750c663b186e906b20c6471acb9f2b6a3dba18cc6e925f638d43b183192a3a50a218ccfd90dd2235446f83189bf735345fd431990e20d6418c95a71bf6447271ac3592b6a55926fdc86f06b21abca008dfb21a629bc0168df9190a2b543144d8b90d631166c5886490eb0584374887515e62fdc5e98aaf17c22e742e6833d188a3f044d989b5142229bc66795631c6a4ec47d18c069c6b38d451493a3980237dc6014c45973a1ba49ce487582c21ba462285b310ea36be6a68be490eb16cc37488751b5e38d49ed4875a74616cc43a8e35281121d63748874a74716cc9adc6e91e21))) (q (q (ReplayFast.packedGroup 6 0x6402392a2a90b1e443c6830b1075520e6b7883500314a8e95193b6a67f4cfc5eb547d97ae204c5ea54358f1e099c1159435028d459e1348e111e0a0e5441d83c922cd51a61e38f82a8c30dc475453778f222c943c645ad958a16b44f5c8d513d5393e28d937718cd16b60178e4f1db651542d68ee8a8ab16942d0878c9dd3312434785ef2ace52d276dc78f0b521e42727c02f1db616b47278a4d28a916b62d689a29c9f3124727817519de1dcc3b88ee926664ddeab387909c9f1a4c727857126ed51563fa954328d21dc276dc02f2a3e3b6c624945528fa202c77454558a3601143c85421a48212f2442c8c71109507e1e38b3c805f0e140358709158a00ba799cc03181235ee3b187c286330d5c6bd406b870a21ec03583188c773ccc67b406b80d616cc31d541d8722103aa04c2d910d94f964638fe8a78f0cd416782d9080d4d9646391eaa6574de4a3e4e418042412a50fc7ed28e923be197859e8c7701ac1c288c71fd247ac477870b0e1a14fc23f8e8d0c764f92477c38500d6231c8f58fe9239e23bc50f80990b864a3c2d294bf0d864de467b886d14530b5c3404a1f870a01ac8e788ef118e47ac68a958d1fd228a4231847f248a006c00b8a1e9453536c746812727c914fe50e84010f424362035c38510f601ac18cc319005e14fc385870d1c8228a298fc2a71a761f52035c06b28120e14035870d0e160d3c7468ff11bb61a2c99546e1809a0a3a341d11d0ee215d4039406b870a441c035451fa6f22a42035c51f08c601ac9c7451f870a147c9bc85ada8c23a3228fc06b292e3a3403586e126ca17bc28f887718920e1434181750d1a4c7c9e385ad0b8201cc19c82a30482101c1708776a78f21dc9cc93c707920e4298fc5ef265a5082341c877156a103ca0f8227296901ae1c2857b00d61b0c9bc8d3b0d064e24153931f011215442a987d129b6024441e406b870a3124703806b28aa05d43468d3b283951561c2806b1c0e31249b286930aa24caaa1bd17909294caea1b8463248a4caaa1bd4252843010c9e3406b9c0e31249e586911522022443c84050ff202440355365870a15ec477511d8eea0b7c3b850d19c1a05eca6d9425011d383604a809721a123be0bd8095069e1204598840f156a536c204811926f251f49ea808f1e7608aca58894300de11822bdc8bd0d82383488e808b088e48ec2bd8c570eba1d5ca10865d040d19fe04b8f6e870b0e142d988ef0cfe4d9280ac0e306d519fea1b867f0bd221e41a88ff1070a3a742d983c311de00bc443904b0c724d5480a847b07360c0ca21c30b0fad50de33f85e910f20d447f883850b660f0c477802f110e18e44989014a857556c5e9542995662bdc5998c34a823160440653ed808e010c324532b80464704458531187b2323a80ac7150e26513450e84010f32008a7cac097012a05ec0479465056615cca2b48a1917e22840454a19823a0f2450c90369ae7120c9f64d4b8652097c1464385870a23bc01786e927de352c1a3957b1f290e1633f88ef1a9619a41c295b5202a23bc988867f0cd2013c6b9865526554056acc9014a80b543c20653f590da218c1808334a7b71abc9ad53a3824a17e29add58f1b554bbe67b87709d63104c89a4217842e2e4a6a5c67f1a96195475892ef11de17a474e935a9a973ac402792ef11aa23bc33f85e91a964cac9add35b27be4c4443c8e9706764dac00595a29d634bbc758532ba65604741e49337020d4e7e054826ca5df23bc9779365a81200ba9adc00b17214bbe477951ca4cb35345e9525d9e2a300c5b787a71785373634b8dcd0d21474638987150032497259ec34f08fe2cf2774c771115213cc91d4edb8d9a268c6778f4e9cff0c041464ced823a33b250cc0ab0731274e0218045073123be562867f9432274c616940f10f6050c2d9867e902323bc449467f97be30b45f48be115ce2c8c24283e117ca19fc5f187630fb63aac5388a2f1022381499082f10dee1bd43c24a4f89a21e2233fc67f1cfe2f845f2881510ee0d541ab92ef149d39fea4c94f89bf739545e24a39a4ca228250cc9d30b66274c43d814314323ba4121824b079e0d2421b837b1db637ec73f8a3917f53b6e21b83490cfe5334039883708c611e423b81ad1db634b44a34edb8aa24cb434a4a1993a616cc50c4afda07e21b250cca1915fa37ee9d18bf695fb286443d81431cfe2fec1a78a3993a630b45fc887b028611d41e183951d6a1ba4a6d8e8d0bde28e412d91d0943328644e9887b028619fc9208c2d1bf62fdc6018c0728224bd47ec93211be2118ca66835723822f0c57e8e5d0fb253c45084dfb90f6050c4e9867f24825264a66835710ee3c7c76d8dfaa5df154c57e8d3b02ea33ec34b467fa73e19fa76dc9d310f6050c99084631db653749b294249db7274c9ad932108c63b6c43d81430cfe4904a66833b06ae4f6c3ec8afd25de024c0488a6500d54f6e3788dc91cda1e1c45752ef90f6050c57e89069db721ec0a18edb06ae0d5443b935b25de37ee6fd8a390dd2154c57e869726cb05d469d4edb90f6050c4e98edb26b64bbc9b24edb855e08fc9cf8edb29054d964e98c2d10f6050c6fd86e90cfe4904a66847908ee251c2a8932d26c919fe3fb854b0cfe4cb4a0d52ef8b9a3a1437889ed1be218a440a92eea73f1fdca734edb9a76490476d53658d1e) (ReplayFast.packedGroup 6 0x1fcc5648864ab0f1e745d355858fc21f8c480558396c60ecc5a450fb8fca43eaac0c2430ee555f63ec8a6aaaf7006c7ca540ba6de502aabcc4df0a3552ae4018866a7db301c7498b86a09f005c9f645fba09e52ac2fd557791b2238447e8939052a106cab8c16707e955b61218ac4aacb0b44159556184920f441bc5435868e0464a1a517f807e00ec8bf8ae6aabb1e8c3d28b64aab71a041238072aa571054619458980763aea0dbc6af0b9a296452b8a611a66331c6418a151cd2385426990a921ba1cac3978589036d545e7628b94834f12ec260924108920b840d3845e836f06dc0958b10aa271abca00550f972254345bd54f997ee1e745e0468b978e40bc345545fa8be2f5a8eacf8523a953c642e82fb0fa13eb60b98faca9cf04e45834149897e052425d4dcd9b9a1a5aa6ecf9f10f9536e132830e9b9f2e6c5a38dcf172152e66038b8721862e72a51c0c7004937362d084df1b994c8e9918b9c8ad315a42b1872aa9073bc4454547785f61572a32c5e30d222ae48805461a07e219aa1ac3bb072d41a632c90689edb0cb47b64e2b8b5e38aaa19c04f029d4e7e1208772916b33bc039895d11510ffe1ff88b511514d5e1e89120a6472e1c20f8c069a3f1e5c68f52cfa8aa38a43b892fb0d054ad61aa8024a54713d4044887906ae52c2738c1fb1ce148b60f58494a2f7137c3c6516784c609b2867c3a11685426e2f194a2834b082c0d281a90c3139fe9cf8b251cfd278e32d89e2a0cf13d4825499b906a266a7cac51b26ed3e26633904b006601c419c4f0784c60f1c5968f069e7b2e4c5d08f238f4e2d82201d45509be4dda18cc8350fad051ea8c820a808b051c2018319008a1c3438a8d969dd3025404783571ef9365e4648881219e220a39fcd9700310c660a3802f080623240228e0d26ee0c6438e8637192d0c66706831900323ba218cc8310656361479e87472a11051e02286e9005e100c706814706aa365c00c81db1a5650d20a3c02f008a100c7069067158a3b4c18c8829156224dc96e8175028e1c347ca94b10aa600547bf834f1ec5051e5448f23028d0c660178403158a3b4c833804506320254386817b1f2a52c439f84df002a35547bf82b321351cfe01780450dd2375218cce0d15121cfca5880171c6e0c6239fce0d003e006c7ef88310e8a231c39f886a9c1b169c2d5878c8d172f9498386288807100c022802f1d1a21dc2f785e90d1638347c4809503b6103ca12822b10763f4a7c4c0190552103c186851b1f113f7e38e92ab26ed3e560ec81db1fbd3df695a840e9e4720d415687d70632154c0234ee98e1a512471dc01729611d1618082fd0f1d1cfe39f8745110138de18183070f1d1cde39b8e3688070114017942d1d1a09a49964045880600bca4580448a3f146471d44039e460116022802f0806147c70680211b2e00640bd8dcd0bd2146c7074e0d805e2b14746451f90522ac449b851f265617a428d4937854e1fcc3e844039c1a17a449b8021005e146c2018ee92646025441d8e109dd338342f48937004200bc28d840306aa007411287950b5a459a706c089126f100c01789371d1915ee5e388131789100e01780450af6100c7748e0d245a17a40108f478a361e32774d0d1290538360448403808a15ec0178ac50a3e100c54487f92545100e0178ac51c1a50cc0474045805e3d1ca45802f08063d1c1aa802120ce01142318a8908f23ba42f4851b0cfd3dbe0378f7c9e8f00bc2018ac51e8e20bca2a878d0d2e1454a954f478806419c022802f151211e40bd84631dd21a5c1ab808f09be19fe649878c880719fc017948b080519fe7918403808a19fc1aa8403005e2a2423c8ee9005e17a4010801d1c9d3ba67698f6e8cff0114017867f08f22a2249bc5ef0be24d5a33fc403008a00bc5448937290a19fc562c5ef0be252c233fc17b005e3b4c33f869709be4b3a49bc17b1c1a023c2f8893695134ddc05584f90f1d24de0178ed30d221a5c7bf85730aa61b9ca5881ad06ae2286a028e98880701140179245080516b6186883a880745eca5885ef10f22a2420186cd0d2e5184a5c4045805e16b449b85e919a202244508044926f16b483394db005e24dc4178edb0f1a14541348092926f16cc49b48a19192419ca6d802f114252c42f78a891aaa3e5400d832b1062362a49bc02f008a00841aa8d97003205ec207822b126d011683394db005e2284a5885ef1512011426f94650d2e20c40ba878f0dce0bf42c0857910cd2a26347869102f64ddc26f80469143536c86892a3105232a40a38a8902ea4ca46734045a0ce355401787910f1a01144188b250bde0acc0bd8ed31efe102a2d6cac5005e16b445094db1dd251dc7a34c278a2a309aa3bc0991aaa3b6ca6e94110ee61dc4112857d056651daa6ec8331ade1e3428a8a889e8f537401785ad1142536c7748d5528221dcc3b8948509b215f4967804724823d1aa6ecee9005e16b445092a30fee34eca7c8175006e21dc3e6869691432284a5ac8bf1a053ba677494b4a9a32ef45e08bc71bee2f12a66c5a50b423842774c02f1db6515477454b5805e52d42f78c491c9d52fe6d98b80a96b00bc34794b529724b3c43c54b989be5212a5ac5ad189200bc7038a9108723c7ca58c045008e1e42a4bc8bf01154fb600d801927d9522e1348edaa547536c86891b70036)) (q (ReplayFast.packedGroup 6 0x471645386d71eb539ee2bf8616814f2b94053801f003a35cc45e84431cf648748e28d370fea17243b8521d88860d2405380c5216147161a48443081a4cd4036807105aa1b7c91750d99ef62f8a73dc0a71ae60d2422185e701ee39ec1bd824b10fe350430c461fabae2f5a053d0d9014e48bc40587f50886187c4e98103266a470601095aea1b3110c1a490b1877a0dea30fc0a7245e35cc2218cef101203fc16f915310fe1dbc30f40a79ae60d24221889b21b247148588d4105a2029a858d40b044e42c48b1d21d0ee143663638044a163024c048808f002d274e1a4844307aa0dec07780f906f24b641218cef13a6413e27987709e5326bc87f4e3b93e643fa6b9c349088622944538c7719de202c0d1936f04864cd2660d20f09c21e4250ec6b714071f844474a018ad217f24a3cc8d001517e60388032899f1fd4858440199de202c3fa84471e510ff6500856d11fa1aec164922a841f175437d867d0c52133c29e40a9874a0b12023c4eb16221cba00dc01b0802287400b879d22c5006e00c801b1c75005e02383fd0032005c00d820f004617e405491c11c12280c1a78dd081830cf42ea8163021a03642dd80c11305011e023853f1096251a023c01b0032005ca5880472506006400d80170a7e251c32b820f0046100401795d71f8514fe00c80170036083c011804725061bc4a174047808e194400c801b002e14fc66089d310ee413c38d94b1005d330600c801b002e083c0118a1d078e1e9c86c40478036005c00c80470bf2191c3749431041f16cc1074b05918e330229fc64d1609083e00c801b002e35cc1e38047041e14fa6b9c01b0032005c4e9834f1ae52c162f08b049eeb230c7ba45d78bae1da44fb55ef8cb2444aad3c3472241362e6c595a7251d045e08d81170e7e010a622c20d0e8a20c462255ed8c7e07649bb421796fa2e9c2fa87211696085c0228bbf2bd7173caf4c69b0dda2d020a3c3d5068e31d481b81cd028d579e1a38f06abcb3f6c5b555e397da57863cc8bbeabbf2dacaeec7a7177d3e2e60b851704c63b6c6b48fb329620d447828f8b2745576e2be837f26de185436f42078eae1d7c0d48206ab830d1ca3c55bfa40a186240ec537103a1f02925c0410ee526f62f284f50c3a01043bb40b599e6331c2e79151111e17f416581950ad623f44748063123a26f451b80b52496039c1af95bf2b8227da925c00f09dd02d666385cf0bfa15ac4f984e90fd256fc07380b5016627dc3da924aab7f331c2fe856b21da56fc46c55d9801e02cc925858d0b1e14f2aebc6fb1a99575632b910cab4f171c0388334aa57105ca95557b8dda2fd2aa7d0010f9d143e4cc862109a646048bf902f0a1d3d1e8bd94551e8d4d265ef8be90d3e2f7299dc5150f19472e8e58be8a58b17bc5628269241d4a2e2f785f129620974907528597be17345e850858df6134a787cf0f2b4e2f32090c121077a253a090c1211a2a231c9428d7f077a0d1c78390850f1a1e3c28b84d90a2a09ac330804f0ee255ec0fa8cf6a10b3454463812110a24212787d5a71e1d4a1668a81212626297427a85e500e61dc456e80ff10fe1874020834706f5457e5a78bdf1cca2eaa6c2cbb90d4a2ea2090c1211a2908363a28d8482430484a58834d25c64c4c64888bb118e21e456c80c9019e08341a68d7f077a19841bd928b26761172106d4b115b201bc106878d10a2489a106c8c7117652c456c834d10f217c409080d3019e03249718c91250a4a2c106915ea5170f540a39432841b1b7410681b106e6538a942c121012e146a31bc0990669083e3c6882f26ed0486a588cd1041e04845419376824317b4668834d25c64c4c648809502420cd496283750c6e40fc945420fa96217b43c78791101e20c4942812106ea18dc67b8dbb041d18de1a6816b26910dd638886510c85083e3b88cd111c60d349719313192240fc9fa88bb041e0dd4443420f82420d34326887f0c6e0ce4037820f03ba05dcaa75373a29e0236046813aa58b04843c595d5258942163b88831105e015c98984f30036013c0398d7f077a0d1ca8c9373210a362409295d583b6342a9b9c11926e507d608c81f526e703e40a750859d4e19821bad3730ee6334412183752962421400b88310e8a5182842c5ed024242143214b35956a2cd420455d38c9a494a9f4c6ed1cb94eae9d58072a56f2e6c5c98e5d1741314e32685e118a631b2061c5e10c364adc061801f18da4fa432255d1823a041aae7c657225557361258072a56b0d5c95a55cb84660db2282cd61062a037c61945018a02141461255c9898e1432ae3cc4717ea2ffc34d8bdaab8b1a6c5a055c3914a228c2228cd2ab831da43f455bf867e1fa43b589f6941710a450555bd8672146c3098d58ab7351542ab54438e3e510a287c0051386173485486291d76003c28755b59ad2305c23e84f8ab53160436f55a78b9e17345ee553daa7a01ca130c261064e0a32ad2cbf117f6460c5f255a3990623e2acfc3ab068203641b448f791ee18aaacec3cf1f2146b607f83d50cb646b40ac559b866a0bec17f8406a3b32bf404c8301207e218a57ec59f15f90b7e1a4837b23b203fc16f8072ab2f12141ac9400ab2b0e8c21486a513cd563e11688771db61e3c41a87c9002a0062ac6cba3131a2e32aa0d54125115626389863729092b2602588ae8fe7) (q (ReplayFast.packedGroup 6 0x376c5b88e050dd24cac047826916c9376e1a7839524660d3c6ed9398a4674de4385925b2c3e381c1128c669d7b103c1158303049a3df48e1801b25224cea649c34f0972324c167840699270d3c934839489372d0c1028b5f09362a2c26084bd05b20cdc5458b7302662d841a7941716cb1e5c5b74a8b88ea16760998b6089372d0c10292d11516126c32c90a30662130c260804108fa006c2e1859d0ebd126e5a1820515162d9424d8b6696cb3af4669449b9686081496892330036170c545849b097a130c231833126f22dac69088b316d21ba4766449b9686081496892330036170c545804116ca118c24d8c9326352d960d7841116ee2d0c1028b5f16162b3c26082d926f2117c5b5834f0b9e40dc5b48b650df650bc690523396862a2c1028b5f16162b3c0d9847d2d2612f42608b77082206bc16c845f26f20d3c5b5903716ca2da2545c20525a22d7c9198a8b003611f408c84bd09820b64027814f0356498c22f4b658df61754352915114de29a46fc8c85194243b485494311d752a2e5bb820515162c2c2e187610eba2d9432986590dd21c2c5b48aad16ce2dac35295f513f629bc33c86771126223c69094310ac206fc2d855f59bf232142fe8523210948ce10292d12d26006c2e1875d0b5648ccafa88051d6d3af62278ebcad27081423e95f50daa201445152d186564b42997cb9b08d24cbab48cba117e246d45f2568f96e62d847058b70a7e32f1c5e293f11ef5492e1a5924a93270fdc4c9867aad1b231445555a9914e56a4452568b8de22e02267c4cf18ed5a2670c804d0cc2232c83d50118dd6404283dc3d30492015c14782db20f55a1e44388830ca2235283dc24920f5458e08a9163011d5a16ad5945518a95296124805719de2274a5251d9a3b25a0e16b8334ad032bf48ec8334acff592c746567d86960d361a6808eacf703e4b3cc3bb06f5576eaed88a8acef2294453880b19a503ce079808ea7bb202c9ee56758be60222b39c4fb182d59c61ea9038acdf1bb49f3566d8b561c72b35c6512bae2f32b34cbd3005e2f3c7908bd0ac6b57341bc524b86920d3484084db011d31de3fa8c77114606bc03982dd24951fee3ea95ab14ca48ecb1a8d36899f1fec4518c570afa133a4c9c9dd1325599e1ab808ea55f0f1495756658042483ab31c7710ee656ac532966198aa16943e852a3811221e4825835709ea023a075d2a3209502c609c813b016203aaa3bc86310ca170c62a94770fa5390676d8791241e4ccc720565f80420074ab38772acbb20ac416801aacb73edc00a5659917a3fa2b2bd64b10f159560e681cb0739594e6908be4aca30d24206564f8fa216943ea4f7790663ddab26c7d10fae15d42aa564b8bda17ac047522b885248aab24c3bf1ad544e623f913898d30ef46348e9cac8f025c04c8482ac8b2ed46f48ba0ac870f4c46a88829fdb07b47f6564193be17fab1fccc71422397410b563d869e43fab1dc4631f0558e672e8b7cac6f3e749f35635869e011436e91eb11361dc443c84dd0b9158ce40791c6ac63173c5a045b79b66331c5088b410b6d58be5c18bad17d62d045a8562d8f322eeab15cbd10dda2f3ab14cb8b168a2e145bd8b7d2c4f16e47354a39a48222fc51c51138cae49f430c91132c4b03d40475623a4821022b10c43d080d587e7038c49011d58765e88bcf28be2c32a88cdd92411531e5b691c9a3922fda96ec347077a479404a81d7049a250a8aac3470aff1dd43b9857f23ad0826a8c82089e77173c8a785fd1c8e038406d915499cf17bc6734e99855e544250fd4710fda287c49b87cf0fa2006c96e8f3b0be23124a6381ad1d31586e412846f11613d2634f8f491e4954d64669534ac3309b404a8e7e861f006c1339249106a0c3ab0bc5172c2b190438795ed8c8a57b4320527da14649f2b09c7730ee2092c27b8072a36f4a443e791b70a8a006ab08ce0d26ed488604c88332441583e3768bc09bdf453c3528deeac1b11e4203560b906620d400d560988f2006ab03cbf50df62fa2739d2ab0f2a39cc05556058f1e3b6c41d53ab8be217bc0474e7383b639ca761c01b08063b0a927c8bf1965024e4098c0e81230d1c049857f0b024eac1e58091004208f491888790bc2493a9d5c0f70bce1872048c347012615fc2ba808f0bca139428a9295250d023e047809081270f2c7c884492755024604980910035580e0b78694ac03490423c84beabff098c42f55fd97b21a945f955fb906220bc00d55f98cc61d6aa4dc0352936308aafbc64b0c8157d64628a3309794f3625e84c112164f32744cbf117ca2e2c5ac8bfb18221bac0f6869f1d1157ce1678336abe30eec81b520b94b227cc9054191a86206426c0c5cf1b01570e46e8fa1098e1802ad7c71f0fad52c66b48f8b04c6305c27c81d70732145c95e4317862e2d8a7e7d25323d6098c60b8d691e0e3b6c4078877069e0d4c1a88fcf2b5e4aac26c84df10a22eac88e94b11fbe226c9bc88d49fbf1a3c00a87411fbd54be8d7952eab5f3f3c1a891eb06761dcc3b8824709ce136427a84db2102305c5d4802f17662ec45d6881b0ec6173c45784a90dda361445e8baea963471c5d65431915e0be4459542f8d4a118c0df84bd0cf210444ee8a7322a132961eb8ca4a817570c67786d7088e229a99ac7f52507228c3b888f18afa23c290ec6512255) (ReplayFast.packedGroup 6 0x196c9d08377115233bc40580ff21361ba457c944b1e8e4f9a1bbc0250062441484788bf113a0d5e3bc81ab05ba0ddc22b40258d8e4b3427b8025034222d2012c6c7259a13d42f188a919de21e40b98321004900c62f688bd15ca1b1c2f18c490c9a196c49e910528ca2ae457c8d8d0e3a3b841ab80311eba01b4205808905650d5e363801d06ad24f6363893c98931b1c2f18617127b4b340ba84f719de48f21abc5e302fa0d5c6248d8d15f21c747708f7c8bdb423c02245b787ba220a257d2391a82202c7de4217917a502a0e6cd57173106d6082964b10ee0f240da8ced009d06d632a85e10bda0f24ae841058bc217a42f685eb2c9621dc90f81cd036a2d4c5e88beb170a038c0828bf7042e2db41d38c672ace089c3c886331102221c45f84af09462ffc203893d1735085e1ec85b6820b178408285eb1e2a592a0dad64b0bd2178408281cd243e06d45eb8217101e51f440a8bd318c61a64ae388bf1b41318e5e7962b0b964dec50889f30cee14b463292590f1d085eb1588ae836b04140da85e9177e2fc42f085eb2c961e9c9618b6a836b172cb2585eb0bc2041410b921f18c63a2c0da8fa596b23b3e3d38b42836b1bb434d80e3195a277c4f48cc7135e24cc50886770cf253ec395872f1cba161c0da8afb16e60e9c0248137001650c47d28fba9d171a6c3768b4b195a331c5088bc70016381495b8fd91789318e2f087fb8bd64b0cb2545b7ac96318c3198886842f2e2c5be87a725862d7a0e6c105243e1784b2582110bd2085c5c58b7d039a0aec79842178b9617a42f0921f020a3a2c10b85b705763b3a2dbd5c7213216dc376957b175a4d6c5a845b78ff6462c5a485b71769462e5a08dab03de2d6284cd5c7175258ac5ed918b26f53b3e2f085eb00b2319c08285ed0bd6592cab3925d0f221e3c76d863d0b5a3c12745d21f0bd217845d78bd117d62d4c07186dd17fe0aec90f81050e45399e3d38b6c8dbb311c7334105a43e1784082964b042217a42f588770b960a0cae385b3039a1b745d78b5317a22fac7678bfe8dbb084414181cd2b8e1b745d48b4d2c563a2c5ed46dd84220a0c0e695c70dba2ee45ae957b16811b761088283039a1b743768bad27b62d4236ec283042e08440e695c72c5e1b7484c8cad21da17f4ab18c5b1b564b0c6338acb09d229a453990cf046623844d78a150efa24e433c872f03ca059236ec2830dba571c4ef8cc71bf226bc5088a6f0cf21cbca00889302b6077c20881b1081a089c34041cdab8e2c3c5698a8f16f62d145c18b8516fe2df45c786ed2386284c5088df919e63cec215889282030734080521fa43e592c1348e0f0f1e18f44078dbb1e094fa64d389a4a61b21dc783521f8ca2487c463925324b9310e86f86a7188624aa867d30d1692433c5a2530da61a0e9c1d18b62a61b2dec1d68b5ea56b1a943be52ad957a103a936d4f716f142665d48db316913c569618f149f672ea45a48b7b255a2eb23fdcc1116ba2e3c5ff85b717b50dbe0b6840e842f085c5dd40598fea0aec90e95430ff62bb432685e1110e21e41b7822929464ad402c966295db1fd43b895432a3a4d5405390988ff71fd43b8954309ea13cc26d951d014e1fea15dd5d3243a3ecc15d96970fea550c3b884f309b61fea15dd5d32bea487415d966917a90aeeacc95d3243a52d414195f5005e5a5ca1782bb15da4c34936969316a14c369868b8aa4db32b4af04aed8506574c90e9599296a57d4017969724da50ba15dc2832ba64874acc94b52bea00bc7d99697285e57ac3b185eb04de277c4f48c61130a4fa45fd8b53175e2aac5958beb15da2e141d194ff04661dcc3ec8cef1af61f0415d82150472254c0c28533120153fe5c28e631d1a53fa9f4d5992ba64874a5a82832bea00bcb4b942f27d25786af08bf0a7d3331c508959905061a6cb148b5927d22d2ab14d4b505065664b4b8cc71422487434d963f2c5150be5d88b5517da300c5e98bf7285e2f0c806869b2d295a5e1e995a69f97035c9b64fb39f66096c047964b1f953ecea5a959905060f1c026828d04da0bfc4dd8fb3011d5a5668c9626ad27574c141802f0b9e32b48068d5716b158fe14185cf0d361bb45a0963f176957ae5d98bf916ae2fbcaf58b88a01b2d545f68bf7201a2e1aafad4b5182e098c28c878f2b32013414183c72c31562e5dc8ba92a262eba91ac53724692bc61cb839515e200741264e218036046423e8e20a9e72ea45ca8dff17a150be5f685cf17a54e665df85cf17754cae5b585cf16cd49a6038806d0dbe53ca282c505184508be04b8095107d047e5d684691731035606a808e806f068c01b8409045e0aca021c11f0085496e1e9837a917750cc330428391761ffc92d8883114622940d782d9095601cc2be85790ef20a0c9fa48f191e2228a92dc7ff117621b444088a30e92562c50d51d986160bf44324afd95fa47643b951c3970a39945bd4ddba13e2d7a24dc205119a130a08ac49b022a376a545ccf313e6224c33c841102b6102a08acf9f08ea0e7c5af83ab16860d3c83181151516505c7758395003657ec134933b2385045608a8396a467505c1ca826905653af643384b310c53ace27a87769bb7002c5b04a8b9d662dba24dcb5f1f3e0e7c1d5849b119a2dcc0998b6115162d0c1a78205192610e421d8eeb24c60e5408a8ebd0302))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x228615583189093178c2a984f52a5d20de3fc9379066e3fc40478e070aa65124a2188350f1d1a362e688eb10f91a263fc93791a761a2400e801f0be205cc34893cb22261c243868f95005d1a263fc93790d12023c2f78e070aa65124889802f1c6e0c62344c6890ff24de419b8d3b0fee20dc0b795d5005e563c43c868d109220cc92c8eda8d131fe49bc83210bc617a401786890d261f247a346898e1a1c2c3448849802e492418c4337866e3aec022433791420cdc386870b1a7605d43fc9379003621243748ee0909331949948694866f1fb445086e90fb2256475d8337181e2ff45ec8de30d5e29cc50a9094866f228437488b31a7605d42318337082235d219bc7ed0fee34ec3fc89a311421ba43fa88cf12b23aec19b87d9112229bc5398d33142a3bd45c58b850d5e21244574ef58fda1fdc69d87f91346228437487f5119e256475d8337030a1f64374889114e6285446d88af28623bd457d8bfb281a36e439784eb22f22c4277ac7a317821abc424c8490e550cde0ba87d916fe3b8445984631dea22445378d33115e203c3eb82ad08c6236c5a6833717520e945354337a4823c341008337097d3bd60ba84110852102c2048ba9055a21dc7868695066e06a425f4c65a84a4a646324ee18aa61f341678ca3081d3aee69d81750ff23aea4acc7f50fda30444ac8c129d77178c8d786950aa63a2e167887892b31e8c5e548a19a7605d445094251d3206bc34985512489228669d817519ce0b3c3fc87f52c3e25640478041035a17c445049a39a7605d43fc87f7087e3a2c74c87cd13461a5c67385f1011d268e69d81750fee10fc74c8349280a3d8c4d1801a9d17465ca6f49a386924cb443c4959ac3e4cb42a88697034605f40398541011d1a2e2e68ca085ab17344ac887c859f0d54b3341c9981e0cec0e48b8b089a0de412490448393303c439833b166e2bec19e8341174210f423a877f2c42056c74588c517f60b5434c89a3059e0a8425c81df03923c6400d8129206e16145f292f30e5e284c642862b28621a2c45949a38d3221cc4d18d4117e22f5c376858d13f637e469991e685ab0cec19e8ba11d1623145fd84752c4210f460788a90fea0b543ec8291067630249198c03271a3ccc5168d3311b639545ac903717c93a2e23a843d0116229416dc581097a12ec0d482db00e506dea1881b69ce72f1c2938c0f0f522dca727cd2f250d1a2e0e18eba8a4f1a2c6018bc70b2a2f5c0178bf10a62195432e8be517f6141c8d3869b0dd627b46428cc7142638940a3c5270e55041e08e83c9009e4cdc0a381069acb1a7c6d54c6381f61b2430c49d381fa4da20c3c9d3088a061c6a088a293a7229c36d8f5a8d17237c6b289d30d1641fc46a468b9aca274c71c865b0c7e4bcc34589df1906237c45f8bb51bd22e841e4834f009e318c08595a51b1b178c74649d38c7e35949798bfb0d16331c50889df135e320c6fc88df17ca04a459b8afb17ae4c1c47c89d31716363460888bf176a2f1c6f49127174201145f8869b0b1a50c4a9d91171d75363664188f914de39a43578d2d286232846d58d8c93a735945fd863f17ca1a2c4ef8c8317ae23e498392f3198e28446fc88df02522bec5e3912713a6304446a940d1cd234b4a1884851b1b1cbc0e18b1093a718fc6b292f313a535963458df911be232c45e8c110b2a59c45eb8bb514de2e2c21491511aca2fc2345cd8d17160f5481c8d8d11be18fc5f28bfb25e6393c5eb8e7318221a2c46a4e739716274e46f88bf13a65912727c9e3171536366c683db20d6237c6c688bf182218fc4658bfb17ca2f5c345d18111be22fc465940d17ae18fc9798bfb18222f9474289ed14221a2a6c6c3590c7e16546b295bb17ca2fc45eb8bb506b22fec34d8e2509ce5a44746930d2cea412a6b2c8df008a4f8c1ee88870cba23546b1d51d0049318e1cb815702aa54fc07d820a98931bc43579181198e37e45088a6f116650c47fe8893133216c21f4c3e906c9286616284291ed525f602c80248c7f0f2408e863f10ee25f4b25463f8792195482f8c19143220e431f4a198caa306428c905f03b6286427c835106a639ca49eca891db6383449e4ae5a52611f43c89611127b0e4c93f489d889612e231fd2ab0c7e3c1241dc1db151117b607e902c894f1934815888708070f6446a43779b3a129c943417f975e2eac85d8df081a30f7481c40318bd2195408d91a2804b00c436586cd13460a0c012802f008a202c3b8939f158a21e40688e0d290a13642e440d1958a034426c817f2909034656295b9011e034434b4031806200941bb8dc507920a0c017804510ee17bc2f8808f04d20e641ca811908065334b23942d117e3594abf44038a3616b49db403190f20d1c012802f06420ddc1e480451fe22674441888700621a3c7068fde80630a0c20180308aeb3dec9cd445784c61e4a201c57529050dde7f88c2d004a00bc1bb8045080633bc76b88b511521dcc43c956d1de1100e012802f06ee100ca458025005e0ddc201802108ae3c6c1148c6688af0ddc012802f080600847274403811e2b1434a80150d1e0684b088e0d1dea145c45e871c86ef0a0c012802f00620ddc45480451ac631a47784377850600940178575006300c48bd95b88063169441d9555012a100a012c2830bc61b1c018908f117a009499291d3220a) (ReplayFast.packedGroup 6 0x2fd45ff8be920222f2a18ccbff177207b45ae430f9d122ed2118c24304610b9e1a3959c82c30d1c0b0426796a61bb45a841618fda05820e2cc1117d2301caeb8bf482c34b8c92e4143abbe2fc200cc7f9066e00640118161028623ac1c2414382c2008c0a183cf129e2b1474e41438ff20cdc011816111d6050c3fa87ed003227aa0b0c023066e34ec3fb94a1068e058474e85f10bde023c121826926064dbc8eb823107761f343e593d51fa6591c1ce41618032008ca5087f50fda4bc400c802329420d1c3fa87ed066e1fe43fb87d928a2058452c8cf3111e099c47581c527b1099e3f68d3b0032008ca5094510fb21fd43fb87f9068e058452c8cf31122104446783b72a324c8423184bc838b3b140e28ba882c321f41cf82670f4a44845b241438bd2050c2a994a90a2e5134a29831882873c6c38c834c80470cdc3fc80230bc603d642480319fe20582011c0230fea006419b87d901ea00c40a18c1317462ff45c68bd916b6107c19e8a8d0d5e038cadb8ac7176e2f9c1d38b75045b56d47c541438fea1fb419b8143269a1f643fa8337003200c40a182e727b22e545bc8b47111e038c5378df91b6618142e5822c85cf00640a1800a845b0c8482641ef8d5e36ca0a1c7d90fea0cdc00c87ed004600c40a187f903de266c29f822d0cc217a478d871529524af2116c887080622020a1cb9b170a2ffc5a98bd101c626341cf83a7110e2db4a5886608063006419b814327be050c07a87ed066e4c740a180230fea1fb400c83370ff200c40f78a890a7e38dc3a28319061e154c7c441ef8aa220ccad78eda8063149c018934d26961bc4005936b27b22e4c0a7ce852125050e07a80230fea1fb400c83370ff21f640f7814f17fe304ca8f899b045a050c29f422d8aa248820a7c7d90fea0cdc00c87ed29de1fe469d822d17fa2f44acc83dd0b6e547c5ef928b11aa21e410082e70dd252a4633920f011e0a0407680cd029d0b9e5378c852ce6134a116c7d90fea0cdc00c87ed29de29cc50a81291a7606141168bd9172a2f5c57195990b6e2f3446a945f1e9a43dc3788d27090a42b2116c7d90fea0cdc00c87ed29de29cc50a8a69195629c45218a6f1bf204a43348d3b030a08b46078aff16762e8c5e486af0b72397487687350dee1bd43a1881908de213c173949e8e87308c58883e308d2059c9a0422d8d5e1f643fa833700321fb4a778a73142a29bc6fc81292b32149c2db88d52516121462d8879067608b45de8e6d1c2e2b546e4422d94e6285419b8d3b030a16e472e8e170e6a1bdc37a8ae7172e43dc58841ef97162e3c5c68b8516fe56646f186af2d1607bc5be40f58fda33f400c87f50fda21ec4678023066e34ec07a8bff174a2f6c9a6833d182e35a44cd85a90036050cab78b5d2b6a07dc1df903b21dd050e13183c529622fa46968463255d03d600c87f50fda21ec4678023066e34ec3ec94ef14de34cc07a93d9172a2e6c6dc89b91fea2e441cf952d02862d8207ac7d90fea0cdc00c94ef14de34cc011800b01ea08b446d86f98f462d2a116c02310f61fd400c800b01ea1f6419b87ed119e34ec86183a50f4608b45d343279db65862116c39f02870804ada826329624b4c90892af1d86483a07ac7f50fb20cdc00c87ed29de29bc699940d11b636e45ac8bb52b6a098c76d899b255e006a011c7ed23aa1fb400c83370ff203d460783850bc621241908ff1004503d63f68019066e1fe469d80f5064e00bc0a18c05263a17a440a93fb115e22c41eb86e908c620e481b94a9257608b404743278bc6318c32d864f2a8a301207ac0f50fea1fb400c83370ff21f64017814317b2304c602931d171a2d6c2f4881501c622bc458958d0dd2118c1cf94a9033b20e4908808e81eb1fd43f68019066e1fe469d91af109203d419388cf1746301498e88151c122edc45788b10dd2118c6d183bf033a4f32193c3270c9a47445024327864e2e745c392f5026622cc23193d707b24844155cff1011d03d63fc833710921fd43f680191a761fdc04c80f50a3a1be457c85e30ff20cdc4248d3b235e0aaa37cc5e30c9a4b54344c321274d0c9e40a85e3115e1ba4155cda302e705cc0b0c321011d03d64678ba3180a4c7440a8e09176e0c9c4588463077e069a00cc7ed0d12006445080f5136e301207ac7f926f205842f193cb15b2006c34487f512b21fb469d833700322124a8588a10fb20aac047817301ea1be488686e90e821d0c7d6845913465274969906293473534a5c42ab86a234ec3fc937902c2178c9e589a315b2006c12c82aa95b34de4b2d49a38f9a580c92449598ff20cdc0b088eb9092178c56c8719011d058634480190fda05844504267873e099cad38b7284cf0ebc1d98bb52b822d620b0c2670d1200643fc9379066e34ec3fb81610032347a0b0cba3180a058440a8b8d1c122edc22488af0dd2381c1a383b701e522866078f851805099e3fc93791a7617a49fc870904ce1a442a9883782e6023a079c94f01e60dea155c2ab0d1200643fa87ed066e1f64132823104864d3498e93e3106e1e5c991483794d61e9408a47c99f3e4f0c5354259847e096200cc837114215443e488eb0032099e2f483208033006413380211fa523ae45087c90aa220dc01087f91f6e17a490c48a1906e1fe419b88a111d61f5c38f878e91d720dc41995270031)) (q (ReplayFast.packedGroup 6 0xd1c1348a04912b07341de8b9302422e8432b8b9b0b7219345cb8347002a18441bd8cd7082206bc16e91af1a822e645d286eb0e56284467988950fb63b0c5cf4a05872a31fc28fc1d7024d005628f8b95002a195c9298b610a3e2e5400a865718f209bc79e40159736285c5d08283174a1a7c5cc81cd0242147c5ca8699002a193474891d30c7e28148e8826b10be505200ac51f172a285c5d081cd17360a0c5d2869f1732048434c85e310f203dc80b806d002a137c7f2878d1106203c4649380a02f178c76b84db2202185c32d90e6802b178c00a8d750d1e1364b084d6380b2390250bcd631722285c5d288bf173630b434c8da1173e3f7e4098fde942f358c5c8851f172a0f0c64d851f172a2e6c34f8b990bc61a645cb8df7173e00c41908e070aa6285c82a50118062381c2a98e0d20a9403e11280329ac7210428f8b951ac6147c5ca8b9b090a21040e6804d1f96574c5cb83c722ce37dc4cd8b9e9f97210479e4f5d998a3cf26b1ce391e79147e2fa851f0e421a6c9ec8d631731212e07b8f068a3f2e6c28f884b18fb19446bf484b9736147c77985f51096331432e968890972e6c28f8ef31e79147e5cd81cd10962e5c328921d0bd606d45d286a517321c2463e851f039a03dc09181250e7e3c1c79e484b9096441c5c8484b909619747ae8ba5117a220c1e384cf85062e8445e84cf06a62e7c7648b989ebb2d1c5bc83a3039a2a4c5898ad70d4a1ae435b8b991a3e3d6c53782c518523bd47ae94d9120a23f43818d27146a22bc88f87e89ebb30a43ec82b7122a2e7c9448030909744ac5d286b7109656ec8958b91174a2de45498b1315ae2d1c1d18881118e3d6c5d08a6f058a349c81494d89eb72de46fc897f1a1e40646b341cd839a4cf2083c655020d122e7e585fe839b07345c88f5b005e2e645ca8283174a1a942458b9b118e31ecadd8d15172e2d1c5bc8d6d9b6a35b46d5448b9eb600bc5cc8b9505062e9435281cd1722403c3768f5d198e37e45088a6f1166122c397500f97263d6c5ca8721005e2e641418ba50d4a07345c88b9d16f2500436e8a6f01c632145a391a90792000c5cb448b8916454279cc69b1cba284c5088df919e627cc79c41cd839a16cc5d041cd973a07345cb8f5b005e403a0e6c1cd19d22e6a0e6cb9d1eb60732807d5d717313d6e7ad8b61173a1e845c94ff18246314a7adcb9d24a6195c3268b9b172e1bc47f880f709ea1dc419b8f5a9fe3195c5cd864d172e1bc45ce8eb5173e22843b8860910f13f9e34f8ea18dd63a848d44e2781c6389a0e6c02f03993f7e6728b989fa7278c0174fbd81ee21e27ddc6ed0f953ede10283c109813eb636393b48b2f165c17689089f0b59f41bf4f638a92420279cca930b9e1a6c2ff8893032a17f4447856b16260b2c47e845b126a19e433b80b30992059479c81bf0f6222e27aec5cf0d3617f42738121173a39e47adceb5173d3ce62e786790cee57640b280830a793cce6bb87ff14661dcc455824719a51836306824303013c5643e8a5919e61adca6282d49dfb396450e88fd29b2447c4584ef588da3bf2774c8191dc311ac4584edf8dee3b568bc872e9d8b1bdc90a40b5998e02d48a74369868203741b44ec39a76584a75dced5293d3aa693e939f01e13a26021816b01a9376632c861923ee03c26e4c65320bd36be29085fc9b47060443c408d811a17fa2afd0470abd041e31f810698870384621434d83020d326bac5e32a5d359e1d1922a903b1d8c40e4d1f8bd24b12676c5e92515319618094f098c70d446764c2782ee3ba25b2d64b274d2b5676f82ce84630d2c1184ac7868e59ea562c8291acd28e651c94968bd717acb0b45ef8bde309a49fcea9059d179e1a791388bcb0d1caf84353927e00920c0c5e506a503de1a88180811f03dc047417182e2023a0b5c16b011d05de0bb808e8247048c04740ed81da023a078c0f1011d03be077808e82fb05f404740c7818e023a069c0d3011d0336066808e8193032404743538bce023a062c0c5011d06061a9808e819f033c04740af815e023a00fc01f0301007600e8180824f00740934a8d878652c2544cb4d16a245445ae49b79b0a2eb24d1cdd922a12126424964e931b08fc8cf48498fea0cdc6098c070fda1fd43cb8c108a7f1fb43fa80190a7e3f9a3a1c6a30bfd0cde00c87f50fda1f640b087431142100c19b81c52b7647ac92988cb10922f5c5e9966b179d2126424898d0be22d54aeb8b50931b21244c68b83175a10a461483a31eaa29ba4c6c6fb2a22038c6d7484997ba2d3ca8880e3170114fe5fa8bff0dd62fa219bd5c70a7e17c4424833717b514fe7ce95c71e1e3f9c447853f24ca2f5a29fcf9d14de14fc6fc8df5297d100e00c87f50fda263480b87f5003222844c6874302c21fb43ec95c72b32223c5378a731bf22854b0e82671346453c07184029347578c5f8498d8e862566328925291431d0cae98743114223ae32b9252914300643fa87ed0fb20714424c84918062fc45e38be517f6468479c8f2490933e7442487f90d3e3c945398a150e5616e46a68bc290932fac5fb8839abae2f7a3fccbf117da095c5ee47cd970604cc5cc47cb915e4fdc9a947438fda49722f8c52716b1099e5a58b5304ce41d229fca73142a1cbc8074403a1ca33945c243dd975a173c5d4434d9f1213748254337980e) (ReplayFast.packedGroup 6 0x10448a88a73142a051a0c8ca1314de0642277c64d0caa1944623889d001e46542dc86ed161a284c5088df919e627cc449888f05961f9427787a7265513be208802d0cf219dc0c584c909de2c7c27844ef995a453c06b86db1e61003e5e3960f27322eec5a5800f09de284c5088df919e632b48a7889316fa161e06b9196801f2eec9cc8bc711da003a277c5871bf232b48a78b7d01ae1b6c208915114d226bc70284ee8b0f27ec5378eab09dd003e8ca8adf178e583c54d8b1b27322eec5a585fd13be331c6fc89af142229bc734858d0cee1cac7628893111e43ec2c38845059623f445b893508b63fdc29e800f02c946568ca8bd723471e9c5b351958b9e17f46638df9142229bc13381919126223c1658ec50dda397457d8ab7032131aeaee8bf089df1bb433b8b0d1cba15a4264858709de31ac29e4e678bd2011450b489d8ca22fec3108e671b0d08261e18209012e04947914209868e0f0c1c28209113a337679c9417003522761a383c3008a17a404c87130a32192466e9277113a41342d28693020632ec22586da913b0f0c022889d259e4d42623c64d0ca2222c623940d232a468c5b687a7291d311e3268651188e0e1409091172347311c1bb8384a32b1abc328864d188e0e14a47837716ce4654090919f8f4e2f5a8cbc4110db5465688b8c46a32320a43e8518b878e4c34441826311aa098480896049f8b10bc7e289ac9ce739cc293917b978e303c3ce91fb180545de902811d16424184498870f003544e6235908894b72ba4484911f14b544ae6c6804498a72ae459a4737802a0f1c09943758c9a222c895864d0bc2190c32285a7227213d4629888110761cdc30c80c711aa0dd49ca801a8e6f1cdc46a51398bc21934321861715ba1cdc37185810ee144ae2f0912b0c362b7487393b2a25713d4091421988a6092c10c861b06f613d4b3e445386fa114c1c0429d81d2003414e405b80b60112858ce371d1e219a4ded04b0eea1dc411288510f1d1b6e1a390b088a726f4b3e437f9a82114c36d8d4119de092c895837f1d6659f2895cd4104961b6c67786150eed226e257834922563504363889b0496576c3bb512b895e48bc3ff88d69b1731146c551178016011400a511397e217c46568b8a8203025c0805105861a4e0a861d3330ee942b63528d089e771a9479d5099809e396a84ac13316f53aee75d8e92a1272dc472a8b688dfb175437e810f0c5502d635280b482ab03bca53815496431c44590508f88da50da83ad2071125030e32688871afe0f240614f518d563d42831d0a320d141560ff88cd10b61714b004d6183263582826c3930f29411e3878711003540ee2ea869f292218a2670c04d19c140b6432859f107d4066024808ca02f1ec433b4feb801600527f2c33121453f2e46695fb23223f2a7efc3c31ad53f2eafd801b065621927aec3c51eb5045e28b8519022d3d6e08e8c1724be145c07b4f3d84d24ceca534e758e0a39d279cc47b08fa006a791c347297939ae94a85e49c5f46542f24dcf919a112425e84bb040634be19880729a2f29bc699887d11662fcc3768bfc9a27344c0e8801c9a27032c0e8801e99af192c28c8640994b33cc62f4c198ca6306263fc33323da219c466856e95d31c047174895840a23346524505885245420e6c0e30db900562828ba1172600540e6865124a63c8a1bbc3c7296107360e6850517422e6c00a8895174a0ddc5748b98899f118c7c543778a0a2e845c98377172a1bb479c4015972614145d08377172a00540e68b97099e2e6c3788e5d1426321426984fb1be61e32267ccd7172e3fa45a38c7f174a47ac68b84ce99af14140e688cb2b76013466b83c7064f098c1938d6899af141479e4c7f86ee2e545cb8015196e34545c88f5b14de5002574cd1f142e2e7c7bd84631f163cf250bc01913a700c4aa08772912b14145d083772a3a2e7c0128fde8a1f3894663850e8a633a14287ca111c2d14162828b470a1e14c2282c8951722143c63c8504912b360c287c283174a07341bb8b95002a1dec58988950252197432a8b9b172e4bfc6cb8b9113a629bc5348a731bf2321450a8d2d19421bc4235850e93a70a0c5d28015039a0484a004895912a3bcc5bc8015168e0ddc5ca8651172e36d46fc8a6f13d226141418ba513a62e449e18d672206225a4e9cae9112b2d1c28285b3172114165cd8283174a0ddc5ca8015039a1214090959116f10dde44a8b9113a62d842ca8b4706ee2de41d18a17160a2e6c1418ba527860054acb8a7511ea373c1898f8114e62854537892d03da2a4c5898ad708da2e4c7358ebf0b6a141250bcba11f96274e0e688950b2a274c14182631ad20f1c026832693a722545c88595168e0ddc5bc8015174a23ac5cd81ed2b2e29cc50a92530c9a4f3c3974895839a29f45cd889507b2326c5cb88e79be635a244ac5b31e790dde0e68121112a0ddc3098f5c86ef07341de820b009a04841a3837b19ae0b7479e8e19250e36741bb917684170ef41a38e390cb63fac07e89d31a26013c0aa82dd235a239c08c8073096a082c45e9326912b278c0e68b9302422e8400a8b1315ae2d1c6bf86570c9a2e6c5cb8895140a060430e80d7011e285c1318b611a5e342c0858f3f036601243788e5d142624b469381371a5a50c41d68784942f0ef41a3839518fe075c79f4a05877a))) (q (q (ReplayFast.packedGroup 6 0x178c4a983ab160e1964af7950b1d5244324a9ccf31d721f644a94a7f8f3a2a824b7ccf31d721ef458f87d920fa1a6434f8b2b12de254c1d28b17166e01e403b807500aa014402983a907562c2c583865923ee03dc94e8aa1102a471c8bb8b2292df254c1d483a507562c2c58b8b07066623347db859f1e71254e69f87808f7b33cc7498d3f0d5e2cac3de8b3b12a6038c583865d18f237b40994953883e0cf41b3839f12a640e45834953883e0cf41d391351616117458b47bd8d4a2c9c3578b2b083e0cf48778b070f7a17348b78b228f7b25bc19e841f0d4a33cc75c87d90d3234fc663895301ba0dac11987bc92a70cf44fb8cf31d722c9c03b807500a2263c4a9893912da059c3e293a892a70cf44fb8b0b0fb22b0c53f80531a7e254c0a08dc7162e470c470876b0ece2ccc597917d01ee4a728e1c4c50eca03dc94e8b2e92df33cc3528eb910f601dc03a8051131e34fc20f833d075202f41b3949f125e03742fb816713ee24ec4b787c49e0323147805161868e22648b09036a3630eec081435f86be380a8d6c8772406592a8cbc34726014656a9880d4a2ab132429e50e38ee244744064fa58c1a0dfc9124f9981fe33ba7b4c343136137d64aa8238850f098c143426b823a0e74782826b1bea006a798d41727fe0e5a6fac6532c962c826a1c2dd035601ca4e9c5e313a532be11f824700e620dca494af58032560457a4c8b9ed22f32617d5430fea29943b896610fa92bd69d5887894cf090403949a3802a107c4084587a2a2161c8a7413983da0eb409c469d9d1a0d3c57a8181055e1b6cb27869c91db07fcb0047379196002a36dc7d10faa16942aa469d9ede13c2316c80f0192553c3c644f1880e120423f801a88bb232c6814375821e0434612430f8fb63c9211bc3db000504c646a8880819323b40648c11004a082409895cf00961bb4651823711da032460885f1004a08249c68cb9217604c4ae7804b1bfe2e8437681ed101e3abc3978a13142232144f9830e862b178443c430f869e2f94ad285d51e8a042c33c84fb1e0a056c7298f7c846f23b42f880c918220094104938d197242ec09895cf00960c3c8718dff17420e8c37681ed1812207c4108b37156e2bec34c86a10d3a296c45989d711fa118c212946916e60c5411b8a67135226ac4bf8c85142a0db406b8e9117ca3d1439985250b790c3e47680c91822009410481312b9e012c65c84f1217504c647680c9182232e485d8025041204c40538d15002a22f46a1804a8263438c47680c918220094104947d0b9e17c4098921d2bd2012a098d0e311da03246088025041251f42e785f117ca1bec09895c5009504c645e8883078e502c9f140c991da03249c6880f185e04c41e1830f28fa23b42f880c921c6038c9c68045237635ac104810b110e003c8a78be52362277a098c30f28fa23b42f880c921c6038c59b8ab715f642eca038429174201144d1820881930ef4187888b11da149c9c6880f0f1a455412584fb01925a1c5f2813109b232bc3b892fb23c21b6c208845d112201145378209190a3d12098c8ed061e222c1de80c92d0e4c1c5f28d7f1a2a23543a58741271a203c3c684fb129e4b3ca3e851b06ea342c9d9919702610dd618784632c8e011439b41318216032c316869313da0824679915081934e341de894f1afe0d1c68a830f11da149c9e2804b026203249c5849f191a048c33040c9a7660324646846315ca34b45f2413191da149c0988660861f23b49c68375061e149c502ca051487060474e430f91da17c418790bb14fa012c6048b37156e2bec8718a43142629bc47f8ec51e9a1a7c5d08d8d17e1290e476938d061e42ec53e837517ca4bcc1e1880f190a290c27d862f021635ac617cd6927c5290e6e9938c86eb0c3c7ea90ba861f0c3c87183751afd1cde690820886eb0c3c87184851116195cad8430f890a222c476852706b20dd43268657061e2354895873711050dd644383c7090a23b49c688870e6e44ac10483e10be20e8c1ac8c09103e20842938b37156e2bec407878d0f1e13ec134904b06ea13645f280af0baa1bec7a289ed190a33cc4f982c5242630a24fac6571afd078623681e1255121163788e170e5e21146fa8a6f1bc523b69c6880f1ad2204c5b887a70af52276642878d09f63d122f6c9f5230913c60538dff002913be6f4801484132fc44098bee83772eb434f8bb883230f5432d91ad0bd904c6407908b271903866238655005e0094022801506ee22740dd819109ce29bc5388a7314ea37e44e48a43145e285447a80e109e204c20ddc00f0c9a19441c2888b0caa56241c280450ee24b3c88e92fb282206ec349904b19763c1498c8e1283770ef4104968681c3011400a83850ef6222c31084e701c204c65b985f117ae4f8c86b8605176a035c10492c90db50386a7d84ef02622b7c54d8bbb16963b1440985fd0c0a21bc2e980e10f8613ac87b82952a7104c6a7d85b90e561cd40dd87a7159e2d0c5b388130dea17f4302884f0ba204c46178c8b0a5513c63ed84ef96e21e9c5e241918c9a011400a865111161954449888f08221f640c893fd26e2082436d8f990ee106463268e668287051c5f8400f801e050a0a3c7a716d5003e44e8c470c9a194432a800f1f4a193432a8651188e2274007919509de2f5c37681911bf2453c88980d70db6) (ReplayFast.packedGroup 6 0x3d45f9428f816e17dc2e581970d3215b43ec80d700520e7c474913b123a1eb4074812907560e8c1d38bd9176e2dd4199861d0c3213d427b80f7009a4a746a5828f205a091c11f88cd00e63e5c33288370246035210ad15101d106ee040841f1a7e30f40188c0f07562d6419e836b19e6224c34c83e106b24f8c06b839f131e06ec20f8cf3006202044a983e106b24f8c75c87d90ee608fc9d5877126aa45ec679841f11261a64374868e837702fc30c864f0cb205069798e72817f21dc0c0823f03764b9a040c0310f7a263c69f8cf3083e0cf475c88931e8240a42b680810bea02fc33486ab028230f41b5802901ae30cc4748905123a25c414e83ab15fe3e5c4448be71a4e00d46904141817e263c679841f10823d0481488931d7215b43de86ab005624144b8831d0ce2255419e89f70012050205fc0810bea33cc20f88931d7215b481487bd1a7e0d6405f87c50056085413783a900160d8c390894c842b02fc3e28cf3083e224c8148f41131e085205fc3e106b2222c679803110823ae43ec841f11261a6404085f50ada40a47a087bd131e34fc19e8abb17e64ae48be8773158608cc896836b032e23a4482894d123a25c4390829d0252199407b8f1a810333cc3de80310bb22aec4208bd90bf625a449a8c5f0f02107c4498eb9131e34fc19e8009017e02041b545d98f0233cc4209029083e3d04449898f0f8a002410ac0bf031a4ea418e8215226e25b205fc02b19e63ae420f88930ada40a47a087bd131e0cf447489050bb224ec4aa897113ee08e418e80bf042a4f223e2ccf3083e224c75c856d20523d043de898f1a7e0cf461e836b075600a40cb88e9120a24ec48e8971053a02062fb80dd13ee020423784710f8a55c2040d49f125e02043e2478199e6107c018884111263ae42b690291e821ef44c78d3f067a19a48a886ab2bfa2a7c57188e9120a240448e897100121e0461e836b07560a723c0ccf3083e224c3558eb90ada1ef44c7833d0f02252a4a9cbf122a22f5a18ec41f067a0fc49d482f10639252e2ec89f691131a646ac95fc90972bfc55d8c249087292c602481986660efc14747818ce2176c10a93a88bb30b249468140894f383441d41bb852208ac74a83ee80d70f64443403180d61764018865724a604ca035c5d9160a00c6253806b006216cc5d74031894e176403587bd131e33cc20f888b067a3d4c75c88930fb215b434c8031046600ac164877907da24144aa800704de222411c81bb042a252c9664031894e33cc20f88930d323ae43ec8ca70bb201ac69f833d187a0dac06b80310f020e7c64d83590bc6440430c84f70cb620648678bab1f9e3bda40cc8c914360ccc0034031894e176420f8cf3194e01ac3c080310b662eca3c0c5b3175900c673c84f50bc600c2040c08102cd129e679888b1d721f6420f88930bb201ac1f084a7175e2ed40dd8f4113a62eca253ccf3083e222c4498eb90ada1f642ec85f50f7a34fc19e878110322fdc5558bfb2052001c253877317be08cc1b581972bae253240cc781083e33cc65388930d323ae43ec85d91a7e222c20f833d000e129c3fc85e31586187427a80308f0317643c0841f11160f846798ca711261a6475c87d90bb234fc1ac877320fe08cc0268c3d073e326c40c8bf123164f8a40cc5d9083e34fc679888b1d721f643b98233187a0e7c64d8887067a0dac01488930d6a0f8465386990ada17d43de898f1e8240a486a88e912d2247414e83a7103229dc8c58b7090331dc427a920f0c12098c50b8b6a8f0333cc75c87d91a7e107c3b9877120fe08cc27a8b53187a0e9c4258b6c8bb333cc20f83e10bb21e0440c91410b662fec7a08eb917f21f6498a48198f0217645e88cf3083e3ae43ec8d3f07c21dc43b98233187a0e7c44188c92b5a4d623c0d1070bb301ac679888b06b20f84ac58ba91a7e33cc20f833d07c217645da8eb91e821f6498a8bb28bb3231c44193e5073e36a45a4406b99e630a43ec8d3f0f0220646798c290fb236ac2428359073e0e844a9806b16ce41ac867406b99e636ac61487d91032254c1d1839f1082263c234892f031a15b4a4f833d025e1ef420f888b0bb22214001906b2b8e25bc03545d9a0e22b2c5a68a8724a628d447e913d0fd20a6442187b70bb226ca4a9c3a3073e33cc44585f52282254c53f936516a529fe44295c7005e52c44b7cc171ad21dc426c900692a70e842428359219e4f945b6481999e636ac4c78469125e0634614856d293e0cf409787bd1a7e107c4a980290166241448088fd12aa25c448d8935103230f41d180e9215a17dc0b380810f8a27da40cc215047236ac0c6835907c209bc9f19427063a020440c81670cda273a4a9c36706d60e840158215120a37d23dec96f162e1ef458f8953167634fc679841f067a30a42348dab0fb21a6453f8b0b1666035c1b383a31c722c1a599ce91164634b46908b2b2baa2c9a53fc3a10f01222644483d90666196c370496f8f7a2c7c4a98b3b19e625bc59b841f14fa2cac6538eb911263d0459387d90d322ccc2f1917d1f7925be4648a7d23d6001a4a9c7bd163e34fc679841f067a25bc5938eb911261f6434c8953000e2b0c3c085e30c3a13d403c807700ea01540288053074a2c5c58d80f7253a29fa561c0d7218e0daa4a9ccf3083e25bc44986991d721f643de8b1f164e)) (q (ReplayFast.packedGroup 6 0x14c03c805500ee014403a94290fb61f123b2c38d1676002459b8017162e1264587830f04f621dc3b28a4711ea557c2098670871b0e3424c8b0f002e2c5c18788030f7a1dcc59f87d908521e02401c499161e005c58b830f04f60cec1198803167e10a492a955e90071264137827b0452412c3b7887711e223040058670802f005c89446719d1a2c4a00bc5b3002d0c3e13d830f04f619c459d805300f2015403b805100ea0024a1483a1162e200c45f88c9167e2cdc3ed8842900709ec3388d71167519c61d4830f868e2c3a13dcb1b0ce2444459d828302422cfc587891b04f6200c9f28b0518f62c5c5838b1f164610a47aa89a92abd09ee8888b3b12360c3c1198121161e222413d491b82422c3c1cf83a11106232458b427b82422c3c1418b3f163609bc051809f014209ec127878f1c821e4427d891b0bf6193432a8a13163e2c1c49690f8923704845878283167e027c05288811b06214458b87710852139caaf89a9139214aa444cb2b05062cfc4b0896719e600c450a8b130bf6016c6c18b271aca2c5a427d55900650c3e18791288f7b1e945548b36861f0c3c59f8283002d0c3e24c8b0f013e028474f87c5162e210c4448b2b12360c3c464907720562c1c58f80e30d5e04ec93c888e861f0024029807900aa01dc02880752852028c0528b370192213c51f8cf30f7a0c3c589805b164d246e5918b0f11122cac0048e9f0f8a2c5c2d9805300f2015403b805100ea50a46fb8b369113002474f88430f8a2c5c05180a510062cdc064884f148237e43ba8fbf14fa33a42738b07163e343c59148438f8a2c5c1d38b0710863efc5954843908641fc58f48438d5e407ca7d4803813e02847df8b05160e2c7c071813b1256331c3de914f1626011459347c588520e843c0d15d2abd1d9642080c90146029474f884e8933444424c8b3a8ce31e9c59b45fb96564eeca7d86f1188e2c8a004d1290012126609080168013002400bce81166d00261f6826f14ca08cc0048b3f161e028c04f80a1002e2c5c21483a10b422cdc3d28499167626a44d3896312fe00c413d83651626093c19d878f1db61e442788ef9255916863f69190802f09bc5328b0f0b42005c73c8b36802f2c3c1378a650b42002459f80a3014a1e9459d904b0ee2412411487d90f1e3b6c4078835002e213c51f8cf30062224458984112c1916863b7919104de17ec61887d50b42178c9aa45a19d1616822fdc7d10faa20cc62a45a182662c4a004d33500122c5c45f88c316760e363d28b3680131fd43b884e72a8609bc24282ab16760ebc00493dd24960e341fc8443245e1a641bf857d19a62c7c36f82d5035a2c8c8d6887887f3550c9ee87f50ee256ac2b893551a82534a1c6ca4d296d002613782ab266a1fd43b89543161e30bc5328f710fa21f5441488350ae2002446b801b16261b043868ad507f24b82155c2ab0fea1dc4aa180a7071a5a12155c7f52a8630bc5328c311ac60894155451b90f2592c270851b0b4229b491045f795d6471c57345d98e061bfc5ee43f5868e47ba1b1d1570e5d0c760ff874f2cba4c6a14ec1212c850a3e7de88511c910a1e67b880327a508566798eb9220602da0ddc3bf050d04be10280bf093503d60268d4a817f170c2cf886b1ee6010487540b79a7e0cf420f836b005230f404087bd131e33cc75c88930ada065c05b80bf11d244ec49d891d01ea0eac4fb87b707de0fd40df80b3042a059a07ac33d006202dc3de808119e6107c4498eb90ada34fc1b58029032e02fc89d88430ef606ec61e839f025e2edc07a8b5b074e2dd40568ce0825f00c457f87bd010233cc20f88931d7215b469f833d06d600a40cb80bf227623f461e839f131e11a41d0949f125e3f445ba82990166301405688d92962131490740f5825233cc20f88931d7215b469f833d06d600a40cb87bd017e30cc4c48081227602dc61e83b519e63ae4018898f067a27dc05e87b7293d02fe69f833d083e0dac6798893032e3ae461e8031131e0afc09783f5037e02cc05f86a5202a059c49c898b01ea11a414740f59a7e0cf420f836b19e6224c0cb898f1d720afc1fa80b3025e06fc05f86a502ce0f8c80a86af0bea1f8c15b87d9037630f41cf87bd11160d641d48dc7022a03d45a98b5715122d24a3895211c6a2b6400d40f58bea118c44583e101ea22544db939115b651fcaff8035175641bc9eb40f58d5e17d423186991116571c5fc8aef22fa57fc01a80f72762464c83793b8817f34fc19e841f06d6263c6798eb9057e0fd4059815b025e06fc23187e31126065c3ec81bb01ae30f41cf888b06b203d41d48dc7075604540748917126a059c3348ca7017e2d345d488952b8d02fe1f080bf0ee61dc411f84f501ee0354a53804316a62d5c5a4965d119a51da07acd3f067a107c1b5898f19e63ae415f83f5016604bc4498197187a00c45ec846901ea03a448c8989051f02f41da40f5837633cc75c87d900621f8c605833d131e04bc2348bb708de34fc20f836b057e0fd4059815b037e02dc06b8c3d073e1ef409483a7009a2dd440c95ff017e08fc3b88d4b180a13d44fb87670eca03dc42580d50b0a010c00d40b79a7e0cf420f836b19e6224c0cb8eb9037630f404080310f7a263c1f085cb0bee02dc14782b70fc60afc09783f5037e19c40b38939123603a41d58c0b17b2) (ReplayFast.packedGroup 6 0x17ec401803d11921d9201ecacf03162b9c3bd803d007e1e6c57d8c7b00160054061878915ee100c73c83ed14ca1f443ea882b09b631542f48e8a8187062c5738c7b15de2b4c56d8b030ef628846798dab0d32311c3578ae3036a030c8fb80891fe1200e2fd8acf0506200a318c5fb159e18c457788c710071e6c57d46318ef618c4575802f03162b9c3268d7e8c631bb41de818b15ce253cb258d4d15f623247698adb1bd22b5a2fdc5fb2d2e2b4a2fdc18b15ce1decae9802f15d617ec56d8ce911922bbc6ab8afa8bf7574c57182bb1606566456593db12b22bba0c5c6710bf62bac2ea803b007e1bec31889f1144a200c5778d4d15f60a0c581803d0f1227b44f98cf314f2062a401c5fb0c4217dc01f803d0bf62bac2ea803b0df618c44f88a250f122bdc3bd880f102a2bec3c1c8c7066e39e443185c318aa1f3a0c5c0090d3e3c9444986770cf20b2c2b0818b22751e062738e788bf717ec338caff0f3a2b7a2fdc77b0bf619c43b2cafb0f322b7a338cb05005d17ee3bd802f15de1bc46a68afb0b662b6c6f48d8d00291526378803b007e18ba180c62917b90a76b458b84814b27cc2c640a3855e0a9c0bb816d0a9201ca050c09709e1027e22688a480f32fc41418bf280ef3a4c20f8a6f12fe405203ac77509b2319a02ac34f1e0d014e0048f4513da331c6799151241243ec870903080a32ebc9888bfa804f002401380391869002658d8301164e028c59d829d005e0024ab484e72baa035c32b87810bf62c8c03a807700a601e402880551542027c05080a50a0e14ac4e68933138e04ea004c0a316760a741808b27005e178c2fd8b2300ea01dc029807900a20154550800916162cac6968df1102a2cdc9888b1708d219c2180c301167e17ec591807500ee014c03c805100aa0a7455080a10eca2cac34f88028ecb028c59d800916161d949b28b368f030a740518b3b00122c2c5838783005e2c9c4218b2b110a1e02421c5fb1646028c59d829d160e1e0c0178b27163e0c0459f86a500ea01dc029807900a2015455080a110073a8458d478381462cec0048e3916151e0659b87658bf62c8c03a807700a601e40288055053a575c550430181462cec1418301166d17ee0518b3b00122c2c1e380a31676326c3b28b2b0bf62c5c14e80a3167600245858b1f005e2c9c34d94fb1426284415d8df919e62cfc8a78d0922a236ac06b8b1308222c3c1a4925a8ecb028c59d8651110d17ee0048b0b01462cec1809311166d0c0603a807700a601e40288055053a2a843cc8b1a853b0024585829d16460c0458785fb1c9e2caa2fdc0a3167600245858301161e0484662829d0cba195cb44430180122c2c0518b3b078e494c13188830bf6197446588c7009a388c180826c8bf7028c59d80091616494c14e8b230eca2cfc59585fb1a5a2844231803128d22c4a14ec0091616028c59d829d12b22caa14ec0091616028c59d829d151a2c5a14ec76500122c2c0518b3b24a612143908b3f01462cec0048b0b0caa19345838b1f053a4f6c587476581462cec1418765133a1e0c3c08b1e8f07002458580a3167638e4026832686030c046b4478180122c2c0518b3b0eca40d459580a1014a1e0459186f10b9a1ccc5098c852ce618a23c0c0091616028c15d8b3a8ecb002458580a3078e2cea239ccfb21d50e36b2f964a84f71b3c506421f86fe187427b84f51a023e12097c17100e5028e09780a301420e345878473162e21f45308a631a6a23d4aaf84970826118c589834f043e0024585809f01420e541ce83c50f05087e10f8765166d087e2398b17071a2c3c097887d14c623d4aaf8413162609ec59f91cf043d1d9603a807700a601e4028805500122c2c13187971541087e5958473162e0e34587812f00122c2c051809f014221f410f8a6114c61bc469a88f51646557c24b841308c62c4c1a79193160e04ec0718315163d11ce2398b230eca2cac378821f825e087a3b2c76500122c2c58d879d165e56d444a87808f07042ca73447380ea01dc029807900a201540048b0b077e52c423944998b4e3ce21c6c00916160ee41c6424589320912097c12f162e0e944018b0e88e72a843ce8b1a857b09240e7412f8f0204bc15e8b3f1186002458583330ffe46fc6cd8a1a857b200c58783ab160e04bc595839f08e61bc415e8b23163e45c43578b13083e210a239c12f1656200c58780a1014a1ccc1d58b07090a0e7c0048b0b00f201dc03a805500a2014c5098a11190a085458988b3115e46ec8b8847315422c8c4d089270f06452a15ec6e90de20af2421c0a1014a330c449480380122c2c3e2c39f2b4d1ef612a875c825f04bc58383b1162e1d960048b0b0eca2cdc1998b1b009a1e746cf8b2e825f04bc3c0cb370ecb1e8c58d412f873e0e3458783a5162e00245858333119a22540978f38893348c411e8180871b0024ad38b0a848b03f4918824524e50c3e1a791da839f0d1c2269300834b178432d906118ea073c0d2427b8852557a00bc3491bba250c112824d01320c0c278400980ea01dc029807900a201540048aa10f422c6a004c27b06760c3c24c8b0f002e2c5c1c68b3b00120a0c59f84290f8a557c74f89a904663daa004c009071a2cec24c827b04de2cdc06487650452412c3b78781167e00944788b27117a339459547818012005c58b8499161e)))) (q (q (q (ReplayFast.packedGroup 6 0x142a33ac0090ce9222601c8fa0910b00e483c48438012421a2afc0090072157a41dc039001242d201ac039001200d2401c00900723fda3e2c00912991e6e01c8b10844700e400482228ecb00e47d146718072237230ac03911c1183e01c88d88c1700e40048c228bef00e4004890c8b63002401c8908800b00e400480048a9300e40048902810f00e400480868a570024474451f80122412031c00900c512de004890087ab00246194219801223f20fbc009007223fa0c5c0390012369209bd4af175d03ce2838c40816f38245b140918732147c1ca407fa146356203ecba3172e1a345ca407ba3c24eca02dd67d01de0dea023c2fb2be500fe01c94311cd2011a01ecbf10d4a2f5a01dc5cf0d36337a01cc05b15fe2b7c01e8af3007204dc56d807d00762b4c0488670807716c4581813715b600f4579807f159e00ec02d8aff10fa01ec57d813715b601fc567803d15e6016c57f83ab059a2b2a01ccadf00b62bfc3d180388077296410a91bb15ad00e657d8adf007a2bcc01c803f0ee61dc4273821915de00ecafd85f7016e16bc81f852b19a227145738c830a9102de03e877109ea1dcc52e813715b602dc43188670eca0ccc25b8073006659f4079403b95be086401d807d0ee213d43b98a5d016e04dc56d807d0bee062c567824700e607dc0d840b780fa1dcc1198a5d0b622c0c09b8adb00b62bfc224924115a62b5c05b800b14b2236c1ea4219807a2bcc01d807d0ee213d43b9823314ba2b7c2d88b03026e2b6c02d8aff1f9607fc10c80730bee0604b1281b124e611249208acb15a62b5c46d80b714b117de11f85f6836358940b581b0843304dc56d81ff012e233479c9558807701f43b8860b0c2a183c10c86990ee608cc56f85b11606016c57f803b15ae1df456980570ce31ea4567403b80fa1dc430586150c1e08643b98a5d15be04dc56d92410ce223343b28aef235e00ec5754219826e2b6c03e805b15fe0e7c10c8ad307520eac56783d587aa2b2a01dc6ed007a2bcc0c588b300762b3c2318f8b15cd1d9612385f68ce31a6401e8af300fa1dcc1198a5d0b622c0c09b8adb0ce23f2c85181ff06624c4c261960115a60e7c3be8ad68ce301f452e8adf026e2b6c50d83330bef062c56745b1826e2b6c03e85f70b6201ec57d88c314ba28cc50d88ab066235022d8c7ff0b6117de09b8a5315b516c657d807b80f62b7a01dc05b15fe00ec01f85d51c6104de09b807f159d062e02d87a915fd04de01e8af31ad2203c09b8acb1eba062a09bc1370c4200f45798d69101e062e03e8e090bee363456b413780b62bfc1d8803d15e6098c76d807d15ce4814a588f8b071220ec321864b0eca2bba03ec05b15fe00e401d8ae300fe2b3c0c58acb0b622b6c1d8887d14c234d409b807d01ae4db456945b180fe2b3c571803d15e616c452b8c83045a45fa2d8c05b15fe062c565807f159e236c43e87c515a514c61998f328317062c03f8acf15c600f45798a5719063d748bf418b80b62bfc0c5807f159e016c57f887d073e0f5456d83a52b4e2b4a1eac03d15e60b361318d692b6a4abcafd407f80b6294457f407d807200ec166407b80b61e8c57f405b95be200c573807b0de22bbc03f865700b61e9c421407b80b600f457987a723f62b3a02dc80315ce01fc57d8b0515de0a0c581803b007e1bc43178d2d13da32145098ffd001233cc1418b03007a2bcc03e807b14f204845698031002a16c41a7889300b61a7c575407f8f362b2c03f8adb07b6323c7df8afb15de16e4298407f87aa2b4c3cd8acb15c6200c573807f00fa237c3388afb0506231c5818fcd15dd19c63cd8acb0ce256ec577467190821e6c5658803090a237c5738ae3007200fc39085b90ce214ac273877111aa37dc3fa8af68ce300ecad189c487ab00f4579879b15960484b3883d515f62bbc2dc85310ce22b6a298cae310062b9c4ce8b030d5e14c2338c03d15e61e6c565812115f61214338887f87aa2594b388121294a23523cdc803025201343cd839f110e220c33088c711962b6c1d683a3159e41ec569479b8f362b6c0948ae310062b9c43f8ad3079e4f14a71479b825201344018ae715c600f4579848510fe2b4c090907b0f3521fe2e680390076038c09b892919064372421d253159d200e01e8af306ee2b7c567884310062bbc46387a715f5200e401884310fe0f0c56d83bd15a600f4579863f15960ddc56781b515be00e401d8139125633cc3d38afb19a20a0caf68b030a2e36ac01880f70d3e005402d8aea9087200c1e18adb077a2b4c01e8af30c7e2b2c1bb8acf15be00ec440902b0ca22b8c5778b391256331c3d38db115f60a0c5814803807a2bcc4218ad30242326c4018aeb008a17a44438651142e03840128b02908700f45798c9b10062bac0228ad70bd2221c3288aef00062b2c57180e3067a0ddc50b8acf004a0e9c58186af1345200e01e8af3110e194457780031596326c5718adf007200ec40189e513d2272c499884315a6038c09b83a706ee2b3a421c03d15e600e401f812115f61e9c2dc8acf258214aa401c69b0b9e00f45798cad0bfa2b4c273812119921e6e57d86718f4e2b3a01ec671007a2b7c3d091eb159d1d9601c803b03da3c5c43e4631878a318a2fdc2491c7e100e124844b0d0100f601e867083172bec3d18ade818713d407b403d8c62) (ReplayFast.packedGroup 6 0x8e7ce8045127e008c98a493f8dd23e74445893f2cfa2bd249fcce71c0e006461f877090b325ac305465d8cba3e72406c1a11a25197689580150cba222c46a880d10b2002c476c02f0bc63a7242cc121000e0a72406c65d111623544068385051f4c34131878f051e1e42406c3c70cba222c46a81372256005423485e31c7201346a58859101921ee2b787d290b30c8400a8fbd0aa653dc6c8480d9c7201349c39385078e367442c8d688cbb47ac68a865d1f3a1ff62f1800b0ff33a3400a465d9a2a47ac88b8f9c8c5b00644e94609808a178c49f887887a730ec1e945d98f462e4a1e9cf011d361fd4aa1877109ee13d45198fad0db634dc1688d4087030f14a53839885cf1bb43748f9b0ffa2f3a0d2c42b1f6229aa0b0d31b0b861714476801a828f29147ec81808287003c9b0405980062eb40a1814700b223240b08bf0829f56640269032828701640018bad177e23240a1414780b2000c5d688cb1f3a2f7445f81472b8e2f3c5f588c917e22fd40a78bbe82c30ddcaf1414780b2000c5d688c911962fac5f881470c9a2f740b08df717de0b9c761416180b2000c5d688cb17d623240a3864d0ff23e748fd805900062eb44658beb1192051c32687f91c821f3482486092545051e02c8003175a23245df8bf100d6051a0a5c3d30492331483d804d029621fc90083812cfa015c3ba82e109e6058440640798caa494c02781a5020d000e32e8dc500b2121403c8bf50cba18b45f888c717d61764231811f079216541a78003179e0e5c5ee810b11f23a144f6462d8c5a577a32ec65d0c5a2dac02c88c718d519763168079090a016446a865d10f604844de8b0789ea2c0e53b8fbc926b299470d487b8c5a57945f6465d8c5a2dac5a88beb090a016403c88d5179e2fd49ed8b8302423f6c5f6462d8c5a5a5c5c1462d8c5a2f3c03c8bf510f637b4acc865d17ba3c3c5f595c71f3a36ac5348ca128623f3243dc62d179e2efc03c8bf5090a01645538b51009a4f6c5f588c7078e2fc448e8015283e459c3cc8bec8c5b12141e392531936195c5ee8beb1a5a118c08f9211069e368a2eccd2d17b901e62ec82bb16d621ecaee80788bb30a0c49a8bed0bb2203c0648f670fea18b257fc2831e0e35a460b8263069e16a41cd951d0b5924d643d8079102a176602c88bd2331016602c91eb126a2fb44418d151c8209a41c1834d10f101662ec8bf505062bfc5d6805901922c1c0538b02960f420c5a885d917ea2bfc5d68b83020a3a3490e902b002a047c5f588fb179d2c0e7048014926b17645fa8bbf10f61e6403c45d9a3d62dac2ec8c6a8ddf033c74545d995fe2eb48f58b6b154e220c46f8d15073e2d445c184290dde2fac5828c7b177e2f3c7878bdd00923bd448e80150bb229bc6fc892d12fe343c72390df0b76359c27489348bb32f3c5c18aff175a2a9c6148dab1cb215b4581913913162bf42ec85b0960721045538bef12ca0fb415b967500652bf64c58901115d1bbe441839f16d62bfc5d68aa70e424f6c5e78bbf20562f747ce86ef18521f6457e46ef885207b474386b50d6629bc539897f190a28542dd84cb2862393437788e90c152bfe43d8cb717e528e6a4b8f1d0b0211d451c4afb8fda1f3c2cc886295ef0d248784455835a11541bd4af38bee256c1294aefa0121dca575c9f313d92b9e519968c851728cc975413983da0eb409c828b02750a5e14b829512b12b8e7fc928e95bf3cfc047409186a2024256dd41d1a152b6604792dd1e7d29e61a482af1b45064602781908a7b29e429e4ad7837e19e256ac1810c3909ce2f0827295a7178474e4acf80321dca565c0fd1d3a0eec8f181809587026404a8f94956729dc95f4a898c3a13dc2244a87982a2d8a53fcbfd0dd21bb470e8bf294f327443054a7783021784536c2691981296e28b8b288c6f4fd450d86370b8d097612e8180936f13dc4db4a519c7201348198d02949b2ef43d38be4948f1e9c5fd425d84ba5992520c0f707160352514c06d145252aa229c249198a0f4c664861308a528fe1dc95a6946b57349814a1998361dc2505ccd113e357ec7af801a939b03dc1cc49cb97123b245c5458389ee160a4e4cb8323d22e62049c0c90125271e4078d692719271604c83bf1e7232d24dbc8010ef1268e557881b1565268604a834f09023df2049c0931815267675280d493171f8c3f08218931354c4321472d84861cb201fca13007d25be213922c92db183c10c49678b620862425d24109750026004884a92cb002489d40b580123eba01cc039001202d21bac03900120dd24b1c039001244924b0c0390012296a4acc009007248d22cbc0090072165a3c2c03900121e124aac009007228624a9c0091891253601c80091df9252e01c95c292770024a954939801200e4a4d4935801200e488d45018072002428049338072002479d40a9801200e4054420f801200e4107492f8072002450543fd80120ff2494c009007255da493c0092b0916260048588923b00e40049406923700e49634489801200e4244490d80720024a6c4909801200e4a654905801200e46d34903807200247ee42c5801200e416249018072002488f48ff801200e47304433801210ca47ec03900123792474c009007245b233ec039001219f22edc0390bb5238601c90a091bb002483248d98072002458c450b8012)) (q (ReplayFast.packedGroup 6 0x540998055951a53f2001caab0bea2ebc02a8b8500062d4c62881cd008a02020e6c5f50dba0162001c1290bea000c32a9253020d000e02a8003170a2ebc2fa8bdf00464a140e6804509dd073655585f500b21b746908039115e0374236846b13da43142c491848103247400a40559116015409095b080ab5a5ca634003970a2ebc42085f51116014c001804511aa00544418081134e26941e38b6c80a719a42fa8053175e01545c282f7039a2d4a17bc0531116210446a88de80ab222c42095b100a717d402a83cf00a6085e44382170cc101560298054846f002c8b9801480a71a942e78aab046e2f7c01188391a4e2fdc8e38d212862203c3c684fb210a014c4f6860b13e62b5a02ac6a50b9e17d41a98c510bfe54446fc87d90fb629bc3b88bf90ee653b49aa91dd2712015401942178bea222c42082f716da0f1c1bb82172d0d03861e18887001e399c07043538bea085e0178beb0b9e1a945fb86691082575c5ef83531bf2085c2ff8c51079e053c007888686a72fdcaeb8bdf108227043528aab14de48248a88eab21f6327445887e708222fe42318353002a0f7678f967e86a7108c4014217a0ee1a942e78df90bfe345462840c1842e03040e280150506573ca8e80c91c11085e10b81c48183071410b81c5018222f465b40c186a622f414180c11c322a1a060d659174e1ff45d98283019200545bd833d00b22d2454b95cf07ba2ea407180c10836107490e903517560e7c37d85030ed21dac3a18c83135e22e48ce88d908de25623a1c9df12f6406a281c6fb067a543493588b913be140c3a18802818300545bd833d152e22f42e789bd12f6320ca8787690ed6220c90e839f1756030437d91270ce200d445c49bd8a5247ac5b147fd917a47147788c768e3305dc204467f95d250c430540b98b9e38944ef8c83135e2ba4a1891850cf202e42c44319863207c2308c901043112d667185b1299d0c662a4894885271c6404741c5852607145828c1117960c64308448b8192471a18cc29311d607160e28319096a122c0228d1f142e0324458448b896a122c8e544b5896a0c646088bcb038a118c9c994690c210c662458be9038a0a4c25a8ef30632118c9c994692256390402c826920921ff47c443198526071477988c7091647ac720826920923e2426c867e838b122c1498319137a2c1432b9253269a23b40e249bd896a0c649c9848b17d21e0e0178d2100b10c6624585ef2c0e0c622f7cd8d005d0c661a78879180e3ad4606829309160c6401788af038a203c3c143198526122c58285e303890a4e14984b509164bdc5dc912b09dd0a4e02c84b505260c642458b5d17d22f2c5dc85ef147e56c41de8347129e04845bb91e5075a012408585ec8bdf01642f784b509162ffc5dc8dff174a0d3c4de8f071c822c1c82449e382e203524dec05909162fa425a8bb917fe37fc5d285ef180e3954606853f0d3917be25a848b05262d7497b8bff17722fa45ed86611afe17ba149c48b17d212d446f859511aa0a4c090828f137a002c7208ba504d201147c480590ffb1364b19878c8527122c9ba8bdb17d22f2c5ff84b525ee2ee4603802f2a6634b483780592b8e27b4642846908da11ac07989f31426182c33c83e30526442a25ac48b096a301c88387fc93a7284c642896b9e8a22ee80e91c6896b12d402c848b17d216cc45d8609ac6635a225ac48b17d212d42f18a7d17fe16cc3048e8d142d18263048c10927f0f0c53e8f6d235e462a3fec5b32b4112d688384b5171e47049d5848b1b2e30445ff804517d2285c304cdf7181912d6245802f1b2e011400a813300d633b433095b51ad2098c50b92af23724b3cb3690bc891718242d98609091604843fe810516ba2e3c63d8bff127e12d432691a5141512d65dc84b517b524fe3048c7b17721ff45ae848b02422e3c5ff80592af624fc5ed95c72c6124fe304848b02421ff40828cd10c9a57b428b8fbc8ffb18fc245cbcb09162ddc3d08c068917182463d8bff2b324c445ae8bb906ee0f1c64d8bdb005e0164ae3957b0b9e39945a08a13171e37e42454609982218243fe893f06ee22ea49fcbff180e00bcabd8d4c917730443088bca8ffb30445e5865124a61842304cc1117961934304806b0c231e9c5bb46098c9a04c42f0832120561934304873b1d2247dc0638da28c13326c63683c7077a419c09145ef971e3fbcae384b5808a55ac00a4385844a09321a5c9ef097905ce1a59202818b2004313402391161ba432e802302e618247ce8385008a4b3c308829d079e32cc4a788870ffa198425a877121c64bec2c086931976031465d85ef1e4512d61e788870cc212d46aa857d2b8112d64a793ab0d1d0316062805b096a22ea3fec385259e011402b92e319924becb3e84f30dce3b5a308c1731f3a01141c280230c12222c967865d0dd20f0c3088263261a56d4aba461182e63e740228015026618260b9865d1f3a0e1402281211c8600521becd03001505ce0b9865d0dd23e745228ed306fa59f427a9481223a1a0c6ba437d9da60f3c44389e32b3a584c1be86110c261a0c3498391262e025c791437d879e4e2c1be80410ede44020b9cf9d0cba1ff41ec8e39009a3db42f186e92136524c27a84f702e601ca075c08901d5008e3748f9d0046178c00c8acf0c125504ad58879002a152cb3e8caf0015) (ReplayFast.packedGroup 6 0x3a60f58e86801b19fc48c8dab14e62854537897f0852140c006833f06ce399407445db99fe207c60045039b5629a44d788b308da50c4214867f0bee0f8c2ed867906a6140a26acc530c32135430d458786b2433c01e888b03c610a42e588770bc6060402c800b002a22cc4578ae91fb2118c6e0869f1b5629a44d7867721fe19e42c8815b0cfe513c1f1846106a60614281c8110682059226ac57d0dc6068c625441d8d66280a0f1d3431762000c5d4803d06b22e9c20e865b0c9a01340118bab0a0e078c02c84d5002a002c01889ed0c5e22cc9c093ef02160f1c231880f1a9648441cb80f70aa6364226ac1e300b2000c6c68ba883c700f40018ba9083a19345d580230cb62d245d38bb1175e46a47f38d2d20de27b40f1803108bb50c43c2441da4a656cc5d8403d807a195c929841c884710a45378dab11220f6c355898a883b00f4582925c82c700c49f4403d800600bc5e98163007a0fae0019522807b000c5e79365007a59ac92943db95d232742d8416380062ea46d58a6f190a000c0178bcf17a62eec0b18bd718f219448d08bcc82c7000cb164017a8aa55e2001c01700064f1400180172ce2005c1de888b0bea058c0a580030e42221cb438c6900b20f6c5f28d870f4e2da21edc017077a0d1c1ed86fb13da22cc8c4918487b7005c6638cf30b0d0e1e156947a82c7000c7798016829f06b43b040db8fa23a3c43440b783fa04640ab40b58036170c3878ecc802f000c00b8651036a31ec92990a7000631ec328925302661fe200bc003220e56ec05a80590d4a02dc8f588c7002e036c0a78fcf1756575c5d840db8d4a000c8f588c7002e2dec5c095d70df62e1c6f48f07069e005205bc0b500b21a942e790cf016e2df45af8b7b17022d1402486fb1dea310c6f4816301b6099c4ef8a6923fe3892133c6fb135e328433f8679046f0f8c0b241638df603cc62088bb170d02de02c86a50b9e02dc0a78b4917561bec6da80e113bd053e35285cf0a0a29bc6fc8c8515d236cc35285cf169e2d2c6909127230a43b42358588816f01642fa888b07c24d8c7d98469005a34845a740b58bea000c0178045002a02d488393c32b76053c720826920923e2427384d90f1a203c05b93f3067a38245a48ed91755053e00185f5220e02d40228015003231ec9f180c90266427c05b40b580064d942fa80450006117400a8019005e03247048fce805b0cf448e83a3005a31bc551401797ca2e2c2938b591ada2ed2007c1210295000e00785b3001e000c05a816300b2053c09083590d5e1bb46f48015116650c45748463002e10448a88a7301ce285448b84eb0b61005e1a792f9002d039e2e78a6f14d229cc6fc89af142a17fc33c8e651f1e02cc073414f80061abc05a816300b21bb46f485cf001e17d411b814f0dda37a400a80d3869e22cc4578463101e38cc6b787ed1cf221e43e88c1d01a60ab40678b30846f02d4001816300b21bb46f48015069e3c1c69585f50f1a1e3c134904909b23e220b1c00f0bea00bc0228121002a002c8fc8e08816b003c2fa80b500b200bc0228121002a3f3c00540b5952e003c42080030d5e173c37680b507c208dc4d788b3115e50c47a686770cf216440b183eb0c1626c43dd84d511fa1d9c338423780061abc4ef8a69112650042088347046d02d600186ed0b9e1abc00a80e1069e277c5348893082202d45bd8237877a313205ac0030d5e29a444788930596283c4ef86ed0b9e2a5c6568f53174e391c3979179016903864d788b301c222ba0a7cdab14d222bc4d7943115d219dc33c85910c160f8c1a986dc82631bb44d788b3286233fc33c81bf0f090386a1886770cf206fc2c88784801f000c007802301c204c40a786af27ce22bc19b90e5046e224c8a08dab08220054857834f10f23c7c1e18d6b019e13743b842378bea00bc5378a731bf228548898e5d102a2f0a0a7c00f293204c6070800f0bea222c098814f1c820e1c1c9888311aa35ac7f5414f8bea003c44589eb0bea003c070802302620f0c0a78269110e19840058015069e498c79894a70a2a37520a7d2611fd504c644583c7110e098c44188d52b6a0e6c76d805502320514130801a81c3003c2fa80e1077a0d1c0119529116622bc231880f1a16250c79e8f3081c35a5c92e400f911617d409880e1001e47ac0a7814a801f00bc0078d7e81c304c42fa95e729420382098c0030d5e17d41ed813114de29cc6fc8a15046e18fc88b826688372df40718b4a846f04c45378df907b6000c2fa802f00b2444c2e786ed0836222c841823711a904c61ed80030bea1abc20e80e1801e222c0708130883b17d4022801926890f6e00185f50d5e0f6c4478893059656641bb802f00b21bb420e8aa51785107600185f5005e016437685cf0d5e107455b8c030be2444c6638df91422237467f94311d8a16c220ece5d142637e420dcd4d20190f6eacc8a73142a29bc6fc85f506ee00bc133c0592226099c3768cad2c710d4e059818902c9059e0b382f787c6182a10bc0e300710206115964c80a727b42694003842e000c04083db0bea323c5fd805300b2006602280192629085e001808107b6323c10b80231591085e040865519b6000a0e6c14f1c3102062fa81cd17f6000c0408b85079e085a0e6c003010232445c24081800616cc5fd80030bea014c1a98059008a))) (q (q (ReplayFast.packedGroup 6 0x203c708411f873e0d441348b2c802700841a88f0504d2042c1ca839f00262fd40e08b991ade0abc08f401380b22fcc06d92bf0b964814522801283830e7c02c8bf301b62fac43e8a5914c6085447a8b83250e0edc1dd8b6b175a435c5a8411fa5ae4a4206dc8bb01b61e5c02c8bf3161e2fb45df887d0f5229645b58cf31f16305c952811e81b709145f78bf101b60bcc0f38bad154e2f740e08a5914ae33cc3458ef5129a10ac7bc455d8e863722122c2f317e21574429411f94c623d406d82f3175a079c72c87970bea2e6408f8419048915763f688292bfe1e3442e85c52a9d138e2ae877281b72fd406d82f300b22fc45f98bad074a364c5c140db97e20bcc06d91cf023d036e39088b1101e22f45ee80db12c645e45f888c105e601645f98bad0ffe21f453188f5092e0c4443240db901e2fc446082f3163e2eb41728d5f10422fb45f787ef2bfe3ffc06d85c50b8640047e184e3024a192245ecbf11b260bcc5d6805917e62fc443e88b31706473c58c4245892a224424988930bba22f447041e7979e079c1798bad00b22fcc1d2824483cf2efc02c8bf30f46079a11cca771d19079e5f882f3175a01645f98b1716d628fc5c181671732473c5fa8bbf154e079c5a883c5038234cc16284631f062c6a0f3c2f3175a2fc458b8b6b147e2e0c02c8bf302ce2e648e78bf508522efc3908aa710fa36e45358a5914c615b46798d3f11ea079c3e2891517de57fc58d41e7885201740f3919b1e960bac19f897712a208e258fc05917e62efc58f8b1a95e745645794b1f977e34e458f8d6916d522163d48b6a90a72efc02c8b1b17e509161228b82900b0eec68686db8206454a31dc3c1069e3cc2298d4c90db50bce3de82f3119a14c4429880517ea221434c8b270c761d72593c6e91a560bca402c85310aa23344028c5d14661b5c10184bf0eba231618681db0b56006a442c7970a621f6402c8ee317e518ee298820319ed14c65df88cd05e601645f9840317061ea43ce8b6b17da0ccc29895fb10da2fd482a87971189176e1998d7685e70bcc45d8bf10c76176c2af463b88062e0c31d8bf511762fc444285c524822e6410a8a59177e0bcc02c8bf30f522dac44a88db16a1221620888850fb218ec5fa879700b229ac5f9488591762fc446688628c7722ec5f887ff1d6d04be466863b115654d462e40a3855a0a9c051801b0a8a3f240974707a19a22122e0c7a516d50bce201870708062e0c02c8bf30b822fd417988bb17e2170c56688c5973221ae10a8cd485e721ac17987bc90d723343dec8bb17e10bce179886a8b830bcc23185c10f7a2fc498d863b18ba0954a9a47bd8b82118c3de88c5164d1ef646284631466127436a87bc8b83118c2e08f38959b11dcb0445c1918a170c2e08bf114662c9a179c2f3159a2fc2179c05917e60ccc1794b279ef647145f74acd85fe118c5668cb11ad22fb2566c8b1159a0822201c05917e6100c17943cb86660f2c25d4b23991a47c46898c2a963f01643d48bf2848b01645f983af07622dac5a8834704892c6e3ce8bec962f016482d47978f2e157a504d161023a39ac2f292932c96316432447978e0e01645f9834708062eb41d8935716a1100e1248e3f068e01645f9929d08061e5a1b1c9d906c5203678c94408e0f01645f98b8307562d441d48b6b074a1c1c5d647978f2e2fb23b3c2f515e51c1e02c8bf3162201645f98bbf0f460b345f8455f80b24172179d05916d5070602c8bf303822dac1d7887c83832c4c02c8bf3074a0ec45c18b5104921d9c9b64189869e0c1c18585e7080e20341ce416788260cf41f0805917e60e94242811f1c1237a469480b3092a124c8bc859705da245c2a48a0902ce296458b8d3f131e1c1c1b3855f268207ac0f6916482cf01646888bf28167104c19e89a9134e25fc4c7836707de4d0417981c1016606240b34b17962e2c6602c8bf3074a2e6419e841314b234fc1b38a6311ea263c242811f0e0a124c24a9341031e2384059916a962f37a45cc4b1380b221f45f947978f2e2fc2587c059161e2fca588cbed161f1e745df4b0b90fa295c6508f1512cd2c1e5ed8bd91b722ea257aca8d08152b261a3835120952a96afd878e951b38dc159439387262cb2501c3cb2b4d27be3ea87d1275a169459249eb82662d7a4deca61142a1b742758784807f34cc36e803e9347183410f86130eed256630c861701f613dc45a45039b56307c21483e90efa0db4439833f0cf219dc45781890b22140a4a1ca1314de39a4395888f11261d942b38432927713dc7d248df873e569c46ed4bb2b0522f645e86a90d4a2a7c1ea48bd954e2f3c35b83d4917701645f987a3177d21762d08829216120e65bf85e51799201e10283bb086e11d425e88cd192516d62da8727127612523fec03d01811fe6375872e8fcf2254331476781f21a023b0d2db2c3d1a8e29986a30ced1d0e318964a8dbb298450a8ede8cb70edc2e285c31e72373a31dc80719a518be19994ea8bdf12e442e84bc8bb72334199863b23d9161e45988af090a4fac01e8dc10b0e1a7c2f780588b0f22bc242803d1b8237a42c385db00b1161e242803d0b0e16540174587915e3704214858710362d540f68e868b0f22bc6e084292aa23a1a26ac03d11160d64929800b002a161c4598463069e13522edc8af0852000c4d185db001a) (ReplayFast.packedGroup 6 0xb0c7268a61142a34d452c8d3f074a2a9c0f68d470c1617dc49184351672105481e8112886b059c5cc8491179d105659c8843022610948c7430381b62fac0098bad03a22e0c1618e4d14c623d45308d3502ce2e6469688b3116234a45ee86e9101e0fcc5a8849100262eb406d8beb00b22fcc5538303179d0fce08e814d2c963c149528e10829b04741a7905f0c92145c9529037073a3c140a68a4102ee2a0a181c3a512de04a40f68b391f02125c085842505da199c41d82112c950b0e02c8bf3002634445d641d180262eb406d8beb07e62d440f6805917e60ec45538e4d058611ac0e88bf510fa29645308a631a6633cc50a88f51a8e06942d884151cd2159410c41d18586118c1f98167173234340e888af101e10d41c8846302ce2e6468683591392110c00983f30692036c02c839d1e560c0c22b8d0d287a0acc6b980a31ffe235a21ac2c308c6059c5cc8d0d06b227241f9834908ae10d48a944578922040a0e8c2c308c6059c5cc8d0d06b2272422183f30692074422b88050923079c746445781b63e7421ac2272cad07461bd8397020607447e342c381b62fac0098bad1c9a0fcc5a88167116622c4694843505862fd221ac013175a036c5f581ed00b22fcc1d88aa710fa436c68b8a6114c610ac50a88f5092e0bb420ac9091e5a3cd2161c013175a036c5f581ed00b22fcc1d88359111621f45308a631a6a285447a8497092a0bb42cb82c312ea265c4eb843500be06540cc8735109a35742de43f38abe0b9e1dd95a682cf01645f98013175a059c5c182e7073e0ebcad38b6a85cf1c940098bad00b22fcc06d8beb02ce2e0c22b8bf508d20f8455382e7179e21f452c8a6114c61b74663898f142a23d47048de9101e3e742da8b51068e0eec44c879703d61ef403780710ab61c7c15c8493082a0864480911517dd0ae623488e109220f8c1ea82b907e51ef61dd83471a022b1cb1a4797892a125c39a8411082a105c2cb837b0432035c2b186048b6b004c5d6846901b62fac55381ed1bc2125c39a8415082e165c7d5821885cf1c940098bad00b22fcc06d8beb08d217d443e86dd1bd234a417380db00262eb45f58de91c12298c47a8a61142a11a455381ed092e1cd4176860b0b6a2efa392c45717ea004c5d684691166004c5d6805917e6036c5f5871b082e1054208869902ce2e0c2348aa71f3a1bdc37a872510fa29845318d3511ea382424b82ed0b2e182c48b897510862f3c8fa8b51016234dc5f78bbf1ef654da38dc469216637a222bc013175a11a402c8bf301b62fac3cb841921b622ca0f3c1e70301100e45484112595075645487d1054e35020e0c3410c29020e445805917e6036c0098bad2b8e36e2009c45717ea004c5f784031706016406d8bf30f2e2c3c5f681c110fa296410a8b9903aa2fc40418821286222c47ce8463141636240928f05184d020e06d8beb00b2115c5fa8bf30f2e2c3c5f6887d14b233cc2018b8300263d4c5538bef083a245403189d903aa0f5410a8b9914c228542e080830dee45e439991bb110a16f22e0c5310dea182a009c1d517e21fb406d805908ae2fd45f98797161e2fb443e8a5919e6100c5c1821517321ef444884110e36571c00981d517e220a43e785c10fa11ef606d84570e36571c009840317062fd402c8bf30f2e2c3c5f6887d14b208545cc81d517e220a449b87d90f9e15bc429471b961e2fb42018b8308ae2fd402c8bf30f2e21f452c8215173207545f8882919e6223c44987d908221c5e3e787d1055e1706051929e83ab2c3c5f6845717ea100c5c1805917e61e5c43e8a59042a2e648dd85c083831c6c0ed80db161e2fb42018b830e2e07045cc8f8b000d07063de80db08ae1c6c0d986e917ea100c5c18beb154e07545f781c10a63296467981f7115d07565878bed0e36076c0ea84030fda509429888290f9e4d5463f94670ef11c6e06d871b161e38345f6445788ae01645f9840317061f341d48b6b161e47ec5f647cd80b22fcc43e8a57117a2f7422b8a9d17e238145f787cd087a11d41a7877f080e3c7c0518e6f153a2fc422b8e050fea2fba3e6cc83161e2fb420180db17d61f344578d2d04c6203c23187951d4646e254eca9d18762f3a54ec05917e62c3c5f688bd17ba115c4bbd0270d1922f620180db117a002c5cc8475069e58845328aa901b6100c22b88bd00162e6423a843d17e238141ee8bee897312f425c88c3008d22f6587822d17d9115e22b8b0f17da30ec06d8a451f3a100c746822d0f99115e02c8bf308062c3c5f680db1f3a115c7c58b6b00162e6445e8a9c88af100c5878bed01b6118c458880f1e72146423a845700162e624a8c2631eee3ce491491b901ee049494892a0917b49a4461843d2b52022c7ba8d25288a00da45dc2f50f0914c600987ed1cf213d427b82cf0a6205c4b1148538ee6219c19980328e871f3c2b7886688431f8c2108a6a86a3090c3ba42f3876e0d1c1ca4245ac960abcb2741e780b22fcc06d879710fa295c00992050b962fbc52280db17d6320c72a88b30c562fb4231810b1e0907063cb8b12823f0abc8f4401390a617d401080db17d601645f9801308c6047c5fa879710fa298c47a88b11166203c7ce8a451d162e641738e111fc64a4c5d6411f8026118c02c8bf301b6047c43e8a571906008495f85cb240a291431488b709f6)) (q (ReplayFast.packedGroup 6 0xc4c24a89ed067a2a7c0f08c7b179a34a44aa892f0bee08d406c812b09fe1852087c1630182000c5b38bbb233e31ec060800302c62d9c0dc8121021d06e60b180c100062ea45e6800d002a11a43c141638cae31e44758657001a005415d8163026627d49f18e0b171206e42f1910d0d7a2b3c8fb88790452031a0dcc00d002a11a413a41638cae35fc00693e302c6195c5b48b5f0bc21ff42f58fbc82c7003400a80c10576058c0dc8b808577195c00680151afe425213acd21002506e65828c7d0371074613290468373003400a8133214d029e05381c48313089cab2415d90b20a6a0a5c9ed2351050ea838788822719446908bcc81d72ea434d8bae807b160473d400d801a363401e4045835e118201ec34f001a368c02281c505060304006834f004221e45228ab301d60abc424803d1e11041e7ec93e681d70c040e240a780464f9a022c045078600340758c8f014e0c3c08380c90026221c32691c700464082083c00d069e22846d182af13dd04166798f2481a710fc16f404581d6222c006834f01a6228434e8da3008a090c1f640d39116029c07580d311aa47ac92e40d3814e03ac00680d317f22fdc082864d0cba3ad2082d253298d034e00986ed0d3e029c075800d020a28fc1e38c9b01a6078c2148e87290e12342c34105801a04143268d7f00261bb4006859501d61354069410580261bb4006859501d60d3c08283bd129e06048f28ad907220dec220843f19ee13dc30e8579115e22cc407846310ce2b6c17d8f7c820b03ac00986ed001a165486780d30b0e078a075c239001903865268b68814f029c00686571afe494c53b80ea814f003432b925318f24972022c00d069e228453c8da313de08c201ec1891079003602283e1014e0714001810501c20034083803d16fd041e0068107008a041415d8113077a4b740e88f3f0ddd00f60e2800317a612146458a9f002600f4ae3814b17a100360538045001a041415d811302860484414893700660fb20a1c1c500062f5c086c27516cd041e05381c501c20114006810500062f34645811316ce004c0838bbb233e000c09093e516fe2f4455884fb2075041e1e480a7038a011400681050576000c5e6811300260d3c8f294a710f2137473c81c50006187c5e940e1808a003408282bb014e0714001811317520f0c18780e1066e44ca070c045001a041415d80a7038a000c5d483c31ad60384a53834f10f2138477592910f19038605381c500062ea41e18d6b08ea011408282bb19163c3c0098113069e0f841c8929f081e104443c8c8f019e011c79f81cb0982232cae380e114d2224a082c0a7038a000c0228107175211d48b98b23020a3a32083c107069e487c43c4107890a029c0e2800d0226000c5b38a9f008a004cae3962b021a2dfc1d08dab14d229d44d788f50a06041c11983ed17ad04360538113008a0d3c1de810d024235fc32a81d10c6a21e2086c1430389041e0018ba917a210a403c8ffa801b044c05381c500062d9c022800d021a041c3288c790006043e8cf8bba820f071400180132b8e58ac0018bd51c0a2f5c0018bd1090a041c5a681ed1d0e10a4200410d814e0714006800317aa01145d48ce9078658ac7028f12801b0f840228113014e00340e2800319162f540868b7f1de6408a086c3e1008a004c08980a7038a3c3c0018c8b001a05745e68bd5021a3b245eb410d808a004c05381c50d56044c0018b67153e0f844638fe917762d3402483a7021a17b48e38d21230a208440f81b913da1e146798afd185104360228013038a1aac354811300062d9c54f810b021a043c21a8fdf1b0910d657e8c2914de29a44bf8c851942132c474867e82bb000c5e68bd516ce2a7c812815d118e3fa45dd8b4d075a3bcc5bf91391b5629bc5348c85135e3284265862b0a0608d41ba400d838a000c6458f0f17aa2d9c54f80132b8e2f44812815d001a10065bf81211e422f4a0aec0030b662ea2006cdab074229a445789af103e003433c86770a0619fc0ae8539060708d4338418988fe062215dc5f3064109b6067839c836b2fdca0c8bd2814f0a0c0898045014e4972089c1130576044c44580c1036a0114181925314720a0ca0f83c7069e1984200888b069e0514136825b0a7e458a200c3c729320e5a0dac04500260ddca3484631a4206d45e6434d993a19fa0a5c429115e3a1c41181eb001a12344594113a83e07140018f0d02960114b158112829747ac0e28003118e0d340a58b7e822747ac0e280031e1a2354457828f101e50ac73c833702250d368f583c72b76231c01e804d22cd0c0e445828301820aecb1b41b58bea000c0e280a7869e029c43c8f07036a59d41a6402b805200ac1b6430185064f9a161c0151745087e29c853312d9082619782e283a30d1c1cc918d23c9059e30e821f09ee1dbca69408388520e946dc887d14d61ad43598d330fc60b141ea8e4d08d61702009c167173207445c1801317ea124404141e78fda01663e7856f10c5004e02c8bf300262c42008c2530436004429d40db9ece48ea009c1d117060b0c52b8c8302ce2e6406d830308c60d3c0098f9d115e203c6b48e8d0b96079c2f98301126a13ec5548e53041210048648113a6aa1f3a009c30302ce2e641a7846300262d4408e8f052cad004e3108013175a0c0c235805917e6036c5f581d11706) (q (ReplayFast.packedGroup 6 0x2f4410a8a1100aa008cb0e936b1c0a434c6768bd50d32404202ac031004a003c03c959900a901e60358031038a000c0b1406b801e441c0188283038a000c5bf800f191e003c0068079002901461a584c08063003c0068015220e00c4ae9800a8063003c02888bf004a441c006801500d62f7c018873680d700940078017220e41fc02888bf038a008c464804d001a00540358b8117ca16e486986992692462c3d389ea80d70094007801700a222fc0e288c9001a0054018813327c637dc2dc8b8900d6004c053c9d31619014665b800e804b009400788c91102003c028802f004a4c4400680150cae002a012c051004a00bc035c5e3001a285a012c051005e009403580a6804b009401740a780a2003c61680a680a3004c02886ed01a204ac0c880d102562dfc0e2814b00a106465e982831e21058e006936a8297003400a821514221c84007961d2622001a095c00f025601441418e9b2cde004a095c00f02560144390800d002a0714721805100261a7c3768017001a00540b1814b0b72095c8698b808297005c006801517162f9410a814a82c7004c028869f002e003400a8b8717c2300c10a8a11219504ae7ea800e80a30344028812b17a201ae326800f001a005464b806b0e6d04ae32880d1004a04ac63c8bd68257003c465800d1082043e681936a80a303440078051021e29f45bf405197ee005c007848523921e640288b6c821f0344007810f14fa2f4a087c01301a2043c0068015018208544f691a1002d043e0078a7d179903460078003038a22fc060800d06fa005200bc00d002a034400b8bbb000603040e2800f021b52d400540d1801e005c5dd80c98006493c0e24081879e326a00bc017177a326c00784851f6901e61ec8006804b29f40074017801e005c53e8bc0802f003c65c8017004a00c600783c3191e188471c804d127e35a4b198012804b005c012800f0786323c310800d002a04cc5028b7c804b003c00680151fae082c39b4017801e16cc5e382571785003e00b800f00f2003c1e38017021e032200bc00f0c7e02041bb90cf004a005c00181c5021e003400a897d0026173c34d80310be22e2caa580e3067a1db2018c0811bb6005c34d85cf0102433c087800d002a2a1c19e84130eda038c767841a804b003c01880d1004a2f4c1bb810c81a300c40878081001a300c5eb81b927c500c609583c7001e1dec00b800d002a326c068400f804a003c0068015006200bc0878f9d27ed00c600b802500622f343788163175100c60128003038a00c40958d6924a6098c1e4810f15fe3b6c0a281191cfd00c6012800f0cc2494c0184025825606e4006819103c6004c316802483c700340878fbb002d06e671c804d078e0c9c087c00d002a0204007800b021e0a3c8f5410f8506043c0958191801e020400681c524a61934011906d001a00546f481e28257003c018c0810061043e14181c50006005c006801501a300bc0958ba88193326c0644081801a0054040810f005e004c0688017001e064414181c52b8e000c5d48b4d083207b43768e868323020408780c9802e00bc0648012821f043c089c3470c1a21e2087c3bd1936071400780230102003400a8359002e4e7447680130d3e37fc54b8bab174e46a4642894281a3005c0408fd300261bb400680150b2a0344141810e81a3005c064c6ed001a1f2a040c11301a206444078283019200346e9908b0f1e1464b3e8f1b0102146a0c8c113001a0fe4012801719ca004a095cdff002503863e182970f810346068811302560a0c070412b88a63314007887f0cc1044e090800f2b61034600b800f001a00540688113002604ac0e295c7000604845d48bd71a1229cc50a90cb1775058e00684ee82570d1c43c80d10506044c009848b261a2bb2089cd1f1d39043e0e2800320090346006820b0c42281200bc0d1077a003c00b803081a3003c089800d002a2ebc234810f2642003c08980d0821f003c00b800d002a04ac0878bfa8257220c0078113001a00545d78469002e210446a82ab0ae9044e007801716da2f0464d8bd1000607141418a46821f04840054017801e005c5d783c719360ddc5e88003038a0a0c006812b0029005e007801701a30a0c0e28023001a402c00a4017802e003400a800f2ae62eba00bc00f001a005400b81c50046402a00bc00f001a00545d7846905062fec2ba899b0506005c094804d078e459a00bc00f175e003400a8b5301a20a0c2f8811302c62f7c08785b708d234847048de90aea004c4078dd30dd233b400b8fa682c7044c007959916a504ae4e08e088227003c06882830e45043e007800d002a034414185f117ee44c45d740d1801e2d4c0e2800317a2043c0688030821f003c5a981c5000638e45e840d1801e064203cd25d001a0a0c0e280d127ae000c5e9864d001e003400a80791afe2e1c9858215134d034614181c507d6003400a8c9b001e0ef40054031801a3faa007c0c10006222c006801502c62ea4234810f00622dfc00780c1000600bc0098113198900c608780c10006058c5d487fd006203445a640318182003400a8031134e106423481290746124c188804d1c45043e00680150182000c0b18ba916ce043c5bf8031134e26945eb812b27ca2d32095c0c10006058c006801517522d9c0878b7f0062269c4d28bd7177611a420c83a10926) (ReplayFast.packedGroup 6 0x1b9232bc6690dbd0076334801c803f19a400f45f38cd217ca2acc6690ab115563348554830719a40c140138d2a004a32ac68f00251946348801282f305e4009417d82fa004a326c837002515362a680128c7f1b14009463b8d92004a316c6cd0025187e343801282df05bc009417582ea004a0bdc17b0025185634280128be31b1c00945478a8e004a2f6c6cb002517a638a80128bc71c3400945c18e16004a2dec709002516de36180128b6b1b0400945b38d7e004a2cac6bd002515462a880128b0f1c4c00945438a86004a2a9c5530025152e2a580128b034eac00945778bd2004a2bac5e3002502e637d80b88adf0cf449443fd80560ff22b4c3bb14111596375903a8abf1fb442e402d882600b229fc02115dd14ce2e78c428a4f0f04649451b8132311203bc33d00ed07861d181e08a330f047104037835e00da1c9c4d92b79008eb25802282cf0dfc0b3438f8b9e1a8a1c0c38f07250a2e038828a86eb03dc1c041db81ee3a22000c00106e904060ed810086ef110c1bb43d187a25292288d04724cd13fe23d8e5089e33ce431d425d8bc20972277c34f09e1137e2f08cd685b70edc79142af80820b6a051c2af01451356a7c81e8892f54b41614491a4a206e2229c4d90aed045608a820a88372e9c1cf8f9f16f60eac5a48f5b1756098c2298119255e076c0e9925f08c6120443b80f709222ed4aff841b182d12462318f7b1a422ecc9af801288a73e7c229848babf635a2229c7a317690c1622983a5060a10d65da87a3174d0c167cf8453074a0c145d883ab169235a47ae95fb086a2eaa182c30508a511969f788af101e3ffa22bc6930025114e5be845316f60ec45a28f9f073e0474318964b16fa115c3ce952488af098c92f839b01ee145c95088c50c91114e14e879d170e3e7c1cf906d2c7622ca220c697002510d67cf839f074a0eac5a48119060a2ec413195ff182e497c1cd887708c6074c0ed841b9a4237340094305874a561a12fc11d0c62592c6e48c19208e097c232841b060a0c3407b84df0fad003e0079524883704741e28398880306441f5c04507bf1e6409043d990ce218c195814a804754c40114003800645121e7c0030fcd0f260018b06878f000c97643c3800629fa1dec00322850df600186668013000c004407d800601f21bbc0031135072600181c886ab000c9fd434b800657e219bc0032b190c9e00194d68603000c85242df8006518a15dc003190d0aae001934e853f000c9bf429780064c72147c00325d102b600180ac8507000c28840bd800602f213ac0030f55095e001865e84a3000c1ef423580062342105c00316e907a60018bfc83c7000c55d41cd80062eda0e2c00311ad06e60018c0a8323000c60741638006233a0a5c00311a504ae0018c128243000c5e4410f80061992086c00317cd03a6001866281cf000c5ec40a780062e32040c00316b501160018c04802f24c423d8946802b000c0408bfd1826121405386e90dda004c00a880f2cba4fec6dd90d0802b000c2428bfd18262f6404080a70dda004c37480e714de29a46fc8cab002a52840018c13174610642348bfd0dda004c2f486e9171a002c9a78db102b62d6c34b8ce70c6257fc0919472802b17a4074810d2c3e005c00a8d55008a339c1678408821b486c6bc82af06aa24dc0ba840d00822a4200ad61f002e35540228ce7059e0052074c5e906921d8496d8d55002e1a5c2a594d5087e005200bc175002e05f200acd05280a339c00a801a81cf000c5fe86ed00261ba46098bd90d5e342450f82c2814f000c5ec86af090a1eb44208de90586393445788b328623f6440784632c960d3c053808701a2182c4b88a3b104e039c030829f01d23b4ca3140e980061abc55d88931d0e29bc5348a7303da37e450a8b5b0ad2464c2f285fd16ea2e34128888881cf000c6f482c3069e22cc23194311c9a01e455d82190856224c7438a7303da28545ad872b232612d43d08b74814f000c2758a1119e636ac4478893171a1f6420880251cad02060018bfd18262f643578abb17ce4bb403c8de90586020400980c90856029c037855b0a9608645628c0520de034672694310b6103262e686af11263a1c5378a6903da07946fc8c85194217fc3159149018350c42c440a780061214a318ca329a902062e686af0f5a210472688b3010223f45348a0f1c7a224a040c6af1bd20b0c1a788b308c6471c4078fd9286241bc1a68fcd1232039c3f68893004a451a03cc42d01d101ae32780fb15a1015626e877680630d0410f402f859e1c62012c7d101461f3a011c0ed01a900660028a3c802f53a496f4015a756076c0eb869729ca0352007c79d16f900365c88b79174a36e416140038006003c012800d0416005c502400f801e0094001801514a2497200bc00f004a020400140158b66003a001c00f004a003400a8031002e006414188c902420714423802f0006008c00995c71e1e2a7c5e893bd13da321467989f3142607a43b24019802e009447180170a4e01540e280030062517c5e88bcd04ae2f4c053801300324c3a02accb9001d005e00780250192003c0128c91002e2f5c007802500aa07348d140558062003c01283cf29c500c6883800e804b003401280c10062000c035800f1196043a012c00f001a0054086806b006200940068015038a000c5bf8bd728be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4491d8406822304ac0e681e90fb2044405080a7027a21040e28d730d960b0a09ec7eb0e1a28c2050c1e9067a0d0405041118256073419d81e903c61f64231846908d611b48c982c3023a17941ce80a7022221040e2828f114a111491d900f0e5104461a0833f10e621c43f580c11462558c4b4860f120216c44ef829b0a6a31843e340fd80f2016c0e6887303d206e40f187d91116158c3f187e10d5e03f41f08111067e0d046d58a6f14e637e450a95631c9a0284275846b04450446445814b0372029c0888e2f0089044602b931319a240fc9fa40fd82960d54407800310c6334481f407980f203f4053812b078e043402d81cd03d206e43ec8de91bee0b0c0c887bd018a48ba07ec3c7067607a43ec8359067a0b0c0868d2d115e118c40780031ad21dcc29f893481a3159c2b6856b0a1d03060318a370fd5027e1e38e0480f30f1c086805b039a07a40dc81e300f2262c0dc8df1103e034202dc87310e207a40dc81e3013e04a407e80e7043e0b0c1a2805b02561f8c3f086af0182044408683c70d1e27b4508813d230504460f4833d014e491c2f240c18256039c0f486af067a029c1e08345025221cc438833b13b627b45088f4d0d9213ac06085e5061215dc37588991dd6118c93f86c4818321cc08683c7018218aa02dc2c3067a029c1e08343068a039c094833b03d2078c2268d3d039e1ef4ab080d70486016c26284f30ce215a4490810d078e04442c085470bda1b02088c8730d3638544ef8c83135e42a433c81bd0221087e04f81e903721f648b9810d08ea0f0419d8e55008a0e5c29f9162827b50c42758e750b1103f604f887303d206e40f187d9027a0b4407e92fd014e0cfc1a09173021a0f1c30a88a902561f8c34f821e8c2b027c09e80fd087a4904392812a81fb0cec161833d0782029c68380fd0892478c27b8ad485a304f404f833b0aea1a74161833d0782029c68380fd151104f604f833b0fb218542f8863f05a20b0c09e833d014d185604f833b0c2a0b0c19e83c1014e341c1bf8449025603142b146158d32027c43981b903c64bf4053833f068245cc08683c70e4e1dfc09587e3043f1854090898b043e183c33b8aeb09951c9e04f9173021a06e43938ec918760642393c1a30256197c392ca5d0ac5027e242833b013e04ac2b18725076e1c9c34c87cd0f563a723ebc3c71d691f361db8f91018a28d2393c3b70256121419d87d90e4e3a743d58f9103023ea451a47ab86b204ac04081e903c6039c033964b021a0f1c74289431422392a3cbc20b0f071d84022476f84161d863d081208e4f0edc0f4869f0d5e039c2ba8f91146a13dc30b8ad3021d1c9604f812b0ac607a4053833d05861c9c392869f0d5e1dba392c727013e029c19e82c308ea04ac2b18081090a21cc0f481b90e4a1d846d9876f81ce1d9452e94948ecb15d455c861d09ea02240be4761867a0b0c438833b03d2078c4ef8cc71bf231845088a6f1d8a224c0fb8411115e101c37483c7052215dc3e387378a5a1952393c09f014e0cf4161847502560204439833b03d206e40f187d90d321c9c07381ef198e37e45088a6f09d63b144498c5f0822262c94f84070b62068c17286e703121ca62be87788e4f1a64053833d05860204242833b03d21f6439282d188ea18fc31d9241292a01cc20382d105463acc0be472586820cfc19e812b0fc621cc0f186ed0c2a087c33b89f314223b14275845d11651c4e79080448c2b04ac4398f5114d222bc25cc9af202d066e4178862813f1f640cd82c3067a029c1db844d067607a404f88a90126115451a8ce50bd9066e19d81e9087a11d43bf88a9114a101c0d18f191186024c672819b0bda54f425c419b887a0cec23a8407076e0efc89141698c2a21e2050c359039a078c7e888b11c9a34a4459870d0142011441081e50dda08641f188430e26039421381690336269a050c8b11042028238cc5ed00e50bdeb289405031102867268d290c15023604a81890141009e236846b1682009c37686f505ee05a2013c0e3074607b4236846b168236cc04686f513d2009c21389108e2b3c840f446118c2222ba389c1cd014e078c4588d290e1a203c41081e504321a44a60470d9c9a1c2e48088b08e13230ca61414d8aee0534377c6eb10623d7a375c5e90b0e006a372c8a5114617b451946e3918647b236fc3a701011b3670481cc8d93042c08e86c88d97073419e80a703d2229468088a31bfe17b204fc8c3013d1b2647c810c8d8f11a40dc86c59fa20112149c64f0c922ae428b82928d8734b408646c18caa4e5c00946bfa11a38a4a0986508d7b37a416146a383723954022469d8aea3a3234bc1cd1cca07a234aceb5008907960f581e512cd1a4e67281e88d23029c1418d6904151a3e4f9868f0a7219da347c9f313ee16341a189028d0f55748224685a09a19222b1c1b90fb6064215ac56303ca1ca4393860b0cee27448aa4209865e4e7c43282b5048e082215ac307056919a635285cf19e627cc4cf43d78b9e3d0c8a8415387ae130c0d581528ccf02ac552430991320c242f2441b974e106c332c79d1761198e823855c8ad300842b440798d6a01e20dbc6f1036d149e23a8526871320ac57d403780da00da012d21b0049059e306816687030e241c041f5877607d226fc70f09bd1986036931e8cbf19a4371465d8cd2) (ReplayFast.packedGroup 6 0x78c37288c303221f7c3ee813d0ba617440c68eb48333001400489d508cd06367e886f50dee1d8c0f1846308de00d44018005001227444e182990a7628b44bf8a230f3214343c4824f04260bcc85b80a6827b1d8c4d989f71d6a28b451086f70dea3f4487b8035000a021c4e888431386257c00887990f12143426384a8827304e40dc40a1a47222942f6923a811f1e84022407983721f6403c80a10256158c3f187e1027a0b0c0478ea703d21dc427b818d001659f49219612831b01140f1955b030a0f547e88cff0069023e52e8ea7011e0974199955b1dca58940c68efb182d06367728cd113c2076c00d408f8ee60b0c04782430015023e7538a5d0586002c047844907e904f6050812b0ac601e43ec813d14ba1dcc9208ea702ba05b66688acd02da0634505416d8ee64e7c113873f00e605b4205418d812a05dc0c4840a82bb297475392410ee611d4561853f0312102c0bb81712bf63e54039878d0b3628a209ec0790372000c09c80450ede01143ec8ea7059e3b940be8575115e3f4437484630ca2102431f924082770bc40ae41398e2a0112050c0790fb2028421e84af1152230c2f880930d2502863ec8079014230ec04986930aea22a451984f70c3a1b042a392be814301e40f485f10dda30ec04988ae80f306e40f480a100f204e206fc5e120a501e6050808100f204ac11c81cd03d20b0c06f8dff0be1037e0e682c3053611a40f487d9114622a40e28ef11552350c13986c2814301e409587d90142029c1bf924d038a2974a6940b18ab604f484e40a18d1e06e403c812b014202c40c881cd03d2009c3ec8f9308d2104c68e89a71fa204344c780450bc20fbc52e87b30ee2334445b84f50aae0f0a058c1cd03d221040e284af05863e4c4d58a152c4e0482050c07902561f6434c80a1038a228a050c1cd004e01e405080a7074615b40f481ed0256078c3ec8841084e02c406082c924aa3ec2058c1cd0d3207a40c688a90a6a029c1618f9308d2269c4c782aa814315b409581cd03d21f641bb82c308d249340e280a1016206340cc8cbc816321040f180b105960302058c1cd08d2078c42080a10182378415f91de80f3009c0f481b903c61f6444585630fc61f840a580b10d32223435a821901be04ec03c80a6827707340f483a3024204ec8638364827707b44c18d3f142a269c75f81e11f0211ac2d840df837207a406f81398276011206fc0811116052c52e87730ee2286c27a82d70c6e01cc13e80fb04e6483a058c1b90fc21f8c2b181cd0bea009c0f187d90162037c05382df1b5629bc4bf8139041629743b9955b0ee208cc11f818509ea0dac0578d45096d04ee13a8eb482730a0c86383e881bf222c0a580788163222c0a581b90fc21f8c2b1802703d21f6403c805a814307341d68a3f041501e602b822280b707340f681e3014e0b7c1d18e8720ea204437b86f508d6037c4b340278372016c03c8081062a082c01386b1016207340f481ed10e6078c09d846908d611b41618377014204ac3ed87e3027228446798893121210b4308413983da1cd439784eb096a1bc448485f7009229bc491892d027104ee0e683ad03d207b443981e302760b0c1bb80a102561f8c83a842d0e1a086209dc3ad03d22c04089812a81631ac41ac80270bea01e4040805b039a0c5410583ad03d206e40f1856d0d920b0c234813b0c2a02c209dc3ad03da3ec418d8a7b092a105c06040b183da26a4496813b0e1a065c48b80b08d931ac4013805b062a1f641bb812b0296158c111c77314ba088a358c027062a1ac2213c425084e0302358c00b0d1f0b0c11c836d800622bc5228e8c81431f642ad85670ada15843f0812b247622a42f886ed0e623b7433b402780f2020402d81cd062a082c1d681e903da06e4073868f014e002c07180a1004e159c2b6856b1aa5028616482cb1f6235241b64027814221040f481cd27b60d0443981e301821ac401340a183d207349ed812b05860d0443987d903220a3c3ef87dd0d32009e01380a08d1f01e4073805b039a02043ec8e9f04861dc42738873067607a4338868f0d361a762c08e9c8d1f3fb42fe4671acae0f1a30ac04902410c5603c808100b607340f487d9062a185407393db00ae029a315c90d1fa118563ec8057062a158c2b4805b04de073403c808110e60cec0dc87d9014e0b7c19f834107461dcc11f82470c2a2974039461583021f843f187db03d202040f681e3030a262c28f860f12f21314175962502e226a406a8c850216048c08683c70c5515a6161833d147e029a18ac05b0fb204ac18a856905860cf405382490c1a0dfc71f89a324f634022b4c4af038a1dcc1238d41115214d652e923a862b04ac02d81cd03d201e404081ed10e6078c3ec80e7062a029c19e83a301c60b0c3b98233048e14d414788a91082104491d836d0ab6260c69f8ccf134e558c7d880c08a6b1a645a086ed0a1f18b438c44458aee3a3218ac7d900ad0b4670482c281fb0ddc221837b06f2040c17b407981fa039c19d831500f10a6e49d87bc8447092c31b40fd867607a403c80fd0d3606f210fce8d058504460be840e81fb03f4095807900b60cec0f481b90446044415b87df03220a6c10f88b285370cec2319193023a17941ce900f1551088e439833b03d2159c2b585fd198e2844395821f8dda06f62bb8878827b)) (q (ReplayFast.packedGroup 6 0x233492084390d9e418c00e424f808a009c0dc812b042a048451085070f421e24105824f077e0ccc44a804d051908ae2fa8183004e1f6411580a70cb6112431382ba8457043420880270fb208ac16192410122082c1518081003a038c1d386990afa36d44f489852b961de2151c4f10f0508ae1ac810d08223ce40c18027119a1f641f0833d2a1a277c4bd822b189e020410283c11f6e4b44198801b08be046448581dc845717d420888cd1466171436a875d0eae08141e780810a52082a110cf39097d060e3ec8027119a08ac0c180450442006c195886d0e8e0484969824d8f42082a115c5c31531088602288cd045e47b43b74183919a3f2c25381ff03b23234782808f109e1dca047c2632371007e466801f1e72170c3ae84a50b3d007e00f808e82d723342e185a52a6a51aa047c8cd011e006c2e1953500e60cc411084bb105e0efc3cb408f919a07fc25f9441097a1d740ee820b10b60e2c090878f011d007e161801f02d6006c0c185c32a6905ae46688ab025607fc25f84bd0eba1d6c198839f076e01cc0538121162a085407389ed0c963a9c086927502d646847078044803f233400f81ff02de189200fc8cd0036170ca9a80731976384c1988221097620bc1df824d0739007601388cd0fb20d3c23a801d003e0c8c94f840702ea08ac039833105420a8c0b0801b0b0216ac2d28654845711d41a7801f080e4a7c19188cd00e2171406582b300363cac2e08543073a1d5c32a86350721007e23a834f119a49042e2801f081e05ec1f483910b7a15dc1158655080a150c00d43e9919a2b041cb4091919a176a00ec7d9004e00741a788cd01224a7419984ff2059024692085c50e120fa4053812b119a020410583a7012208ac20290470eba1d5c0ef864b0242039c02480e326e51016195830b10d108ae92085c508ea0d3c466830f073a12b450686390eb9024692088cd01220cac6bb4091a482171446680910eba07fc25884048123490423a834f119a35dc2558d6b15e207647e5401fa482171421c8475069e233406582b3003e08ac048839d095a049c0ec875c81970cac1838868803f10e4159904704561d74256830e803b009c3ec83e908ea0d3c94f8407003a0ccc891401d88ea233425f820303fe007423a88cd097e07fc101840510ca02641a78b25060e0e74205801f01951016466859f00350fa623a88cd076e10dc48984bb0496090c19582b315ed0f662d985b71a5e23342cf886d159a51721e1d3550d050dde2e185c10eb90c8e0bd85e3081221dc32842f78b6a48ba0bbc17703b90a6604080e7203204820afc8cd066607fc6bb96008183173c06086a702be0a644c889fb07ee1ee433d42998b9e42ac4d9876b0f6e1ed4481899284532334317833323da0134816830b0511053633b8edd0e5d01e6514886704fa403a02dc0430739009e3ec805b014e01e4ac0802680f3016c1a380a6804f009c0dc807901ce016c05387d90ee2139c0a686712cae04342e68e250536277a0a6c1e90fb21a6c3b9813984861a72068c349088648bc17b80c50346195a02dc13900f206e43ec82990586016c2b1819102560a3c0688445013d03461ac87730ee22994478857d113e195c03681a3006608a4206405b80b606e401380790272082c14c82c301a2039c0a685cb0b9e0c6e1458e8a862b110432885732b710446167801b0e7e38dc08842ab8dd217a4375872b2bf616bc1ec428b8dde36220a6c20b01a207a40a686e90dda36242bb8e8a829b082c06881e9053625ec4ef820b01ce22bc40787af0f62422c4da828b13ba558c1558db30cee053404040d19082039c0f4810d078e1734068829b13be283c4bd95630556389409e872b133222bca1884b50a421ebc6eb42ab9082078c3ec86990d5e04ac06087091502073214dc9b10f5e22ba14cc139000d0a2e3ec855b244d09ceb2b88791c1e18f478241999bfe0b0a09cc05b0fb204e40c881b903323dea109c5810ca907961319604833306641318eda8333118c3b894851f164cca09cc05b027201e4073802703720664267810d0b9a1f640f4877109ce084c09586af03ca12a2109c6e3237e20bc81f41e58f5e37c20ccc13d06661f6466888b1101e518209ec6c303d104e60e687d900f2016c02b80a701ce07a46b495fb1dca1dc41318c1709b203dc0218375073a02042318ef911f60b0a02dc07901ce009c0f481b903c61f6402280030f2e04e409e8199039a1f5c109812b0296158c3f187e10d5e016c172832910da088c2d78411115e224c37a8a7303ca3ab202dc1e901ce000c0dc80450fae04e4109812b1dca1abc4588463069e464c7be808102064db402d422390da40b4432830d060e102c0ba8d9b2ab5084e2bb80a1038a52240f0cee503c205d40be8ec10ee2556c2be865483c31944220862d0bda3b042ab955500e6166419794aa83331f6403c8797027204f40dc80450fae15dc0cc843d115218b42f68073048e0c8c14586eb10f21ddc20293550881066603c8797027206e402287d70aee04f41a78475077e0e5c59e9211024a048c3758f7d003615340ba85130caa3084272413d8586000c36682c3004e01e43cb8139037201143b1800301ce07a409e812b0ac61abc2fd80a7053e1bcc53885d30ba222bc4588a2f0dee1bd40c6c46f033104f607380450fb21f5c310826f03d2) (ReplayFast.packedGroup 6 0x4ac3f187e101ce0a8c34c8ae91fa2118c23585b1131637e40f18207229e020407285e5014d0a8e537862a840f173c3b18df9144626cc49985fd043a148c3c440c18b2a0884830864b040d01c601387d900e21cec39c80c121462c743b940c1804e01c437480c10e2206e45058694853306e4073801d039a0a64095419b9ed2246a038c19b00e20306060812b021a039c34c801d039a009c0dc82990b66119c1518dab112634240538411068e0b0c125832726ba0de48d88ab4854700740e681b902560a6415187030e0a17345378a691bf20b6416183550f5e543498980a685b3078c1a78327156a05ec00d82e5054216c4277898b087e415c05342a39bd20b0c1a78327156a05ec00d82a1064a22bc407943b00050a662e681e30df60614216822b931650c44b041858df6471c44984b914d10306073810d0b9a1a6400e81cd1082009c0dc81e3111623042da8cd328160adc16186fb08d2364c0538413067a03040c2838f0f6e27fc4ca83ee830b26cc4fd86790cee056c3d888b908c611a4161834f156901c60cd80270fb201c40c2822b0ee236242e4422b8036049466988c1107e08ac43487491642093e32384e10a3908ae16c9676830b009c00e81b9012a282c02280030ec60254505804505ca334c2da8699039a2304a0582c308d20adc07385cf111621040f1812111721bfc3808005146e1fac2b0856b095217f41a2834313ca140426b800880e3066c073801d039a009c0dc87d9025601c423381850036282c172804500060d541a7832704560474040824f072a078c0908299014e0ee412642999c4e108a118c23104b20942127c30b05fa4764117c74d10cd08ae1ce826506160bf4b2586430e961d244344185824a06cc0cd80270fb2007409581b903c608ac0c281f90346262c0ee84630e1508ae0388467018a1972038c69900e201b46cc8dc9010208ac0928b210c921d2c3a4822f0a2e21b42e482d70ef108be1178862845701c409580e7039a006c505800306aa0d3c19382a1080e104416e843f1126029c53780e3074637e44bf836710e642fc301419b804e1f642ca86d10da61b3c851819b20c23664325801f1642282c28e8c1b1d66186c12590e68337066c110d1c70219066e407800303071dc4999878c825f1b4c3678a350da236643258643003e2c842668fcb15090076013812f01ce007485183310da61f6411082dd0d01007e36786d30da23664afb401d825e039c0c18027119a1f648348081003a066c0ff822b08f63ce424e84a50b864c6c27c85a5165203dc2c1801e8457009c0cd88cd0fb208ac573838b115508ae013819b03fe233409780e703061f647e5822b0c9631c43ab91f70b861472115c22b0fb2009c0cd81ff1f9604bc0738183119a41a400e82c3021a0a6400d832b0976093c1db80a68533043411587d9004e066c0ff8fcb025e039c0c188cd20d200741618099049e029c1db919707960fd41c2824315be0e6a115c7d9004e066c46684b110da06e43ec8027033607fc7e580450ec604bc07381830b861d5411591f70a3a31c20cdc12f01ce060c01388cd20d200740dc87d90eba1d6c32d85c30c963ce40cd822b0ec601143b887730a7e4ccc60b884e833723343ae85c31e7217148348081097e0cac00f8ea701ed04be0c18027119a1f642fa82a3025e22ac095819b0eba196c2e285c3014e3ce425f84bd06620cac1cf83c100e6006c040801d06960b0c0928b1502de07720cdc2a30fb2009c466812f030607fc102801d05863f2c0cd847b094a40b20cdc5f5119a066c053865b07960bcc15d419b840a020410181df119a22ac09585f5042a24ac0cd87570532082c87c81208533105c1e7419b840a020410181df119a1714090807321f20cc4a01820a825f0a8c2fa8183004e23340dc8699064616d466986d50dae173c198819b03be08143a78081025e109c25d839f077e0edc10580a701c60a62213c1ff2bf601143b18205010211d41618427146a029a213c5cf01c6109a0cdc0270646334c19885b50b9e1a6415188cd037212fc6f584c308ea3ce405383c10586066c040804501c61d8c213d50d2c810886466886d0b3e1d3c11043238d320a8c2fa8183004e23343ec812b0646066c7e58f3903fe510425f84bd06620e7c1e083b708ce020405380e3084e043437d8db5162a31044ef82c309f626bc707858d02b62bd2213c1ff119a04946c48f050b92213c3bc43238546009c3ec8121008a109c19144678b6616dc03944278b861d3c79c944104990c8e02288cd10da0ccc12642a386460a8a20bc55d077e0244202c04d1eda01ca191c7d906450a8e15185f50306009c46687d9080a282c23e81ff024a3e2c3ae8c8d1e0a36242e2884f120d10161518183004e23343ec87970aba0efc19983e9809a352c81642f3919a029c1db865b0b160bcc202838487171714258886c85471f6401382a303360114466859f06661dba0cdc0270b8623343ec819a854717d40c1802703721f6479c822b0ec601141518323835e1dcc0628f868547233415d8fcb03fe1d6c1a583cf1f6e3bac42d80f7159213643c6422b821a0a8c2e6822a8547039c1518a5d08910a8e07387d9004e0a8c4ae90a28547029c07382a305861f64013810d1e720c8c573824f0ee21dcc29f933305ba305c0194323a39a443a151c183004e))) (q (q (ReplayFast.packedGroup 6 0x2642a082b2829f01cca3c837b01d2053a213c54b0fa910663528d80882f546467b43ff82ea0fac6bc817c87df0f1c45743eb8aa61f3a1e7c2a727122b3430f94568797154456642a98ca6411c15443ad8dd21bec08686530553592c154898887530cb421c82a72aad0e4e9d791dd003616042f18654860f154433091dd060d0c8e4198322870b0e143e7438b8f9e24dc1c2c54b00e503062ba8ea71dca03021bcc8af1c561caa1b9c10d03d20f1c47b873286df33dc100843b0bdd0d160fd8e7102360b84aa681dc8653547c2c043238aa21f3a185c7e507a90c1e233858105fb1544172c5c10ca90b5e21c843b24f90aa632985ea807f1bb434f803e84b3152c32a424182ea004a109c3590752045204fc1b9013e064202dcacd0811009e3ec802700b6158c095821301ce1b4445482a9048209642f0864b11e62c8419091f70a222d9404c851c84b3011452981cd012606e4368810d05ca3f4423493e7238e0b0c374834f2476111c32a86510a86151c0bd83ff02fa096400d42a98da222a404982fd09be178415482d685fb1dec08682fd041602b476d827e85fb22a413782d705cb471c2ba42d7a57e3a7419090731d650aa66b485ad1f150996284860e8427016c0c8821307d5086e91d840884271f6402d821b042604840c8826504ff305c999877084271f6402d8563004e04ac10d821284fb3f848c24213812606441f5810d0a7e515470691c7042509c674684dd0b920ce491785f8842716d4109424180b60902118d41704610746322839d0c8e0744b25421b804e016c2b1812b0322024c10d826d824209963d3820a8483082c11fc1210f4e064210dc21b14a60732118d3a3072d086e2fa8e09058608463fd8e8c80cb37243258d59164247dc3208eed0a3a170c3ac405b803a0734032805b00060842042c0850ec6164c2c787890f8e295410d841908d2094c1d6827109250846704821e840f1c3c3258d590c2e47dc60d868883630ca44324185821a471c060c17d0ca102368d0810c80b7016c3ec8065000601143b884dd011a033c772876e811b1dcc04c8877011a0e341c28225021a09fc2c08d23072d023643b8dd080b701940138003003a1f6402d88c10182006c0c288770ee6062436682c3011a4b5c16e821105c906160e6832705a103060e680c108fe0b42060c1cd1c120b0c46088770ee60614183830b018213ba0c2c77109ba23040c285c510c20ce40c082a929b506163b9887710ce28a419482fb05fa566c060c40f072a0dcc55e405b80ca000c022801d0fb2016c6dd812110ee1e8410587730ee2476411f84dd04d901c643b964b05524efc13289bb023a08c202dc003003636ec43b902d0ee61dc416b833509ba09f411f805a80cb00740dc80c102563a7c032931304820b7c03885cb03021604b2580e7021a1a940c2407181823a7c3ec8027003a0d0c04a812b0306039c03890470646178a038c7d9004e007403880c11d3e0d0c0329313048e04ac10380950312025c3b88e290306039c10580a7050608cc2778655256a0b0a0c1cea71f79019674f87d9004e00741a1820700e21dc40328a5d14ee01cc1a281f91c1e06c2032c7d9004e007474f834303061dc4032809700e20dbc43b83790f16595499987110c661d621bcc0e70fb2030409587911c1e0e34191858086df1f6474f8771068a305c3c88e9d201d0d1626c8fbc80cb00743ec80271d3e0d0c10380710b8a01cc0fc806504c61e4411f81b10533114c3b840658fb2009c00e80c11d3e0d0c2e2807303f2060c42b8207025601c43b88065021a14fc0198ac70362039c1a582990bc506c675381b080cb025c092871100ca19241c9875a83070d0c04a80971ad20cd443288670b8a1d4c3b8818300ca2c821a1d5fb1ad23d7c00d85c32d06219a191c2990219081e3ec82070ee508866b4878d278e114c43342078182007401387d905ba088410382090ee1081e3ec8027003a0304110810d05ba081c073812b012a06241728e9d0486160414cc6a505310b9604b845908c20d3c1724221840e3344505871104421dc2172c32706dd088609282210672019467c4221a64e3dbc27983272382309a108c373072d0826afd8d690f1a3d7c99985152355081e7538b0281831f64038890f004d01c600e80270fb201c42e18207004e030466988c100e2170c3ec94090fb2009c060804519a623048e7812104120932060c02700e2170c00e87d9040e000c06085c10e1e0882103c099105e35a44338a29066903060388099012e009c3ec8003018216548518221273e1442060c027037200740388045000603043a5875102421d8c09587e10fc6161404c8699039a078c07382a31bf2321451182e50b9e26cc10382f3021a084449980810cc60eec08e926e8423084410e964b1e6e1e22179c6fb28710b960f181b9003a0734038858502561f8c3f0804501ce0a8c6fc869900060d5401387210b66119c172812b039a078c05388af116211ac23684890b62415c4c542e58d32092c222877526ba043427380d70b9a180a16cc3bb25b1081e09581cd1c12029c6d58341067e22bc4588a710e0211ac517813b001214e43e340c182561f843f185c30b0a025c0e681e30fb2030407382a3190a081c08681210f42468410588ef08cd081e04b85c301820484103844506a9081e2c281e3039a) (ReplayFast.packedGroup 6 0x62c1c9854b2475006600c882681a7034c0dc8bc50f4630220c5c5b51151061e6b48f8b061a0792069c0d3020e204c1aa80d3020e1e8c9f8410783222ed42568687138e22c2069c07901a6041c09081910f4e084410540dbacae3e2c13480db1e09059e3d18bc4826f13a40e0410781a601e4108868681b70e5408e825081a7034c0dc810d03223b2403c80d3032204843d380db0415034e06980790d0e475408381370f462f147648bbc826f2e2c5f28bd7074a1becb39868c820f1a1c03c80db86523a32069c0db021a024c8e380d31b76343206dd40b00f2110c34391c107a2092402b86db140d034e21682f680f301e408381e9039a036c1618dff01b6034c3fa85f10aea34dc17f80df89ea3ef206dceaf020e01e40f480d301be1bb43fa80da81bf15d40c340d380f2073406982c30d8e01e406982c302ce029c0e68107026e037c0c5839f074252c4105418b83d21bb423480a70342062c52e8aa9046633442e381d588d2104c19e92570622325443341a183d21bb423487ff0317024c45b40df80f2041c0f48167014e07342f8837f0316193c0e28081114e0e8c06f413780f2073406982c308d2041c09e40d38472041c03c836c81170d3c96b839c80f301e45d38079020e059c5bd80d31722001c5d7830510fa295c641808b0dda22bc4078d69176242bc8d487ff240a060a045c07901a62e44045818b0cc9022e2f88107038a363c04586e90931034e03c8ba700f208e4332407983aa0b740698079026e059c0838305197e059c08384d50dda1ffc1828c831bfe2e745c991a908ca48145cb86071cee21e45a3833b01ee391427a8699080504de0b3810700f207542f8857501a61ffc45481371de2228c0d086e90bd21bac2c393ef2cba171c6328866834315d4328865503420a9209bc30510fa29644c781371bd255220eac529095e059c083830500f2034c16e8eaf0ffe1bb40f587ff01b712ac0ea880f01b507ae43e8a5719061bb40f58f2117c63b445e241eb90fa298450a8a571906296469f86ed155e30045e18be11c9a12ac40f900303d6132ca188aa10bee0adc2128d41115248ec27b81c106ca4b2c119923e83830cfc0e0452980f2041c26a44af85ba034c3ff8167020e0c142f885751152104491d84f70c3a035c6fe8233136d0b760b384f900f3059c083830501a61ffc52e8aa904660b7411c818b00f233646e3407997361bb4457880f0f1e1e347fc807885bb034c0b38107170a08e45bc84691932062e3ff8ea7155229742f88575115222d416e84db0342062c8c888290ca249c438f879281a7041c0e28d8f095e14a423480d3265d14a65cd8b9f1742204c67288af0be21ba404541eb83d61a843fc41378dd20a7409b93d10ca211a4a8241d5915e203c0ea41878be2061c0e287ef1152142491d452182fa2be47be450d9eba0202263c4c7175d14262a5801307ff0ffc0bd965c84f305d4254861d0c2e03ec087410784f2041a27ccb7d0f3a2e1a23dcb810df641b2083c1070da2192c2f091f71f790b4e20d83b12a35041e08381cd021a0b4c2ba86fb0d7a04342ba81810df6471c7ec8092820f0b4c2ba8181240a041c28686fb08f6203c3e587f50f9e4464708410785a648142ba86fb030229dc08342d38da2148474685090da211ec28687f51a6e203c3e787d122320b4c38f87950f9622b427c45098a521b447468d8f0a12154c95f45299d1a1b440b392bf09ea554c30e84db1572135c45345218cb22562286d1c711623e345d545098d8219543a086188a0312040ee44f9aca634846588be0874b0e9420d44df93962e02045c5750115136e2ba81ab034212a430e44d78aea194425492b0898f11a45cd44b988d212c69e893ee86af4e149f7416782ce340436c8356895b11a45d0437f8aea0dfc30c44aba38e22bc3768bde8953004c8468650894b296453089f3142a12942ea84770df6118c33c815b1cad12965ef86ed22bd0dfe2ba86c10d7e185a0b3c37f02cd128e26a86ed27dd127685d8ce5175d12666f490c088f711ec24c416782ce22a224ccbb317563b245da447b88f62f8c5f284839c162e5a23dc6fb1a4237a49c88ec917410b962a682e482cf3e640b34477993234845ef43579a02110c306880909ee0bfe1ab861c81bf0b0c208809308d237844d3898f139e1bb406f423d868e08f417f43998df22d6217fc25b24220e6414281d705fe120a21fc2050cb209ea1f8c87704b636521efc1c718710b863b88f4f09ee3504982418b80e6350430c81ab1151038607385cf0f5a009c0f18973136622e451789fb08e21f0c07086a703150a4e1ef8190833f418452484991ced037e2f8857508221c8437486f10caa1944045815b038a113451985710c3a2ae406f950107e22e5a069cc990aea17c4069819f146610f422888b3116234b437486550ca215c42a58cbb0c2e18749c6829305c1067e4598c990be222a42ba86e90caa1944677819f0c3a136c95f42e1a1b24bca069c5f10aea071412a808b9146229c17086550ca2315caa6403d8be215d4231803d11661ba432a865103a64c5c30e86190ae2043c5198d37127a4e3a01ec5f10aea0a3c56684770116128c21f810f0c3200f40698ab90ca2168c009443f8be215d43758651085b05d467742b38aa21952093c021059e11d41348395073a0f0409340998042)) (q (ReplayFast.packedGroup 6 0x2e40868cd11eba082c14181d505860d3c1938272814b07a43ff8aa901a2066203ec0010372010403881cd00fa0b0c23486c503d202ec361408b8d5a280203ec00103720104038807d008a11143eb407d8176022a000c07d000201043ff807100f253cc052869b016221f418280fd068e0e7c890831681fb0ebc07e849105ce2dc207ec6ed072502c62e79222814b01c403e8b9b175e00042518e09101e35a4879407d87c2000407e807d016202945d98c01025b1a6c3768c99069a2ba41f1812d14222964397848d10f904b62e78cc70569029634d86ed1e4222bca188bb1103e2ba41c9860b10fa00ec1f18a5906a60292058c07d01fa00040388bf91b822fdc3b18071175e2aac2e7834f1fa22ba464e8d5f08c617dc305812d060a2e1443e8a59198e28ac525836d016207041ea85390f820afc3e3412d80e2094c19d407d800203f42e7834f00821ffc038807915521dc4746807d01a2139c182887d14b2331c3008c51025a118c1398bdf0be61824138412d916622c423b86e9101e0fca07ec00100e201e45e8807d2856339203ec0010dda0d3c02087ff00f21dc464c88af08c6203c7af8220800301c4000807d173e4e449cd88b3046e1ba40da800a80fb1114038800117f201e45ea8bb300821ffc5f1808b0de2300403e830528b21a3203ed22f0d3217b472282d916ad0006020807100fa1d8c00080fd0aee02ec74e8b9d00164f5c12a81b481fb000403e839d10de01043ff807115521dc409c823309ce0c1443e8a59198e34fc2fe8699115210444d68b852d1641b2000c44500fa1d8c020808b155e01c45fb8bb117c21da43b58871073a4bd407e8305170e21f40968fb914b2295c69f868b1dea50c4000883b0b1210946de408b8ffe022c554407d808201c403e80bb046e11149f786e9036a078600581bd96c21e7c5ce41b58aee01043ff81bd01ee1dc42798ec12ab618b432a40bb8aee06f450580f70bd2049467c407d873a0104038807900fa0a7418281b50176089a0dad0fd175d02ee43e8a59198e028452b8c8303c20714a188eb5115e39345f081b5170e207c87a868d01761624305833f01c6252a0f0c6e925ea07841ab879f16d10d5e378833b8f3e2db214ec39d00fa0e141ce807d01fa01c4113c4b906ad03f61a3839d00821ffc038807904a648bc34c862d0bda0b6403980fd11ba092c43e9153100a296406b8463198e385419d407d80821ffc0388079155204e4119830510fa296452b8d3f011601f4984950e80fb089c4578de9203a01f2113c29d1b8e4f42045c7711d1a1604134939f044e383c3c782091df2022a0f0c7ff03c23b942c0439d80f201c45e8839d17a62a5472a844517990e7603c8ba900e22f440208aa9046604e41828b7f10fa296452b8d3f1906371c5ca834f1d1a06f42e58581179a32047074395814e07a4234800b11f614321c9c69b0b9e22bc4598ae91bd2207c246867f0e5e0f8c5098a111bf20ad64f985ff06a6163212cce4d13ee12d405d873303da16220e2d05117f105fe2f68258808301c402081c52669041e3fa87d10f9e29949aa90c88143346c551404180e2071402081cd0372024c08380450e2a382405082c2820f01c402081b9032207a46fb810d030e09b2020d1d50082041c5c8807121762ebc0bf88af030e1bb40058237868e06f2083c237020e01040c387a52d1d08de0208071046d041e0208106846f4cbc9cd82371bee120a11bd2f309322e82020c071038a48e402088a50c4e48ea020c071038a35cc91c8699046e01e467780410c5a354424e85cf060a21f452c8cc70bfa298450a89f307263ba41ca86ed09d6381439782b50e550e563d2818716d90e4e2e7963d17f508de1f08071038a0e4c1ca85cf247235cc34c830510fa337c52c8a6113e6285425584df08ee05fc02588ad207a039423684eb0cfe08dc2c6439580e20714050d239014218b4677439380e201e499f419b89da13a40cd8218870b561c5d84071870a01c2007c3a5001d0e163ff88c125050db62e786a728d90cee7e88be086532e548da8bcc861b0ae424942d3873e0b4c7cf925f0232122a17fc17b0bc6194217bc5bd0ab90a965e98b8721de2d52135cbd7171643bc5ac425f869e464c23f866284a7110c6f3411f839a0e8c141811e843b15dc2de8640842307c47d841eb9e06332c874418b8b9a22c473a88ba81a70874129407180e207340c881eb008a2054168807101a607340f5818b021a064402288150fea22c423182111d19062e0c88045102a575c0c582d083d7034c03c81eb2a3a01e4135935504bd09ae3fa87d50cc24774669965707f634da12fc7f50ee107ae06987f500e2073403c81eb08c611a4161818b1d1a0d3c2f98f5919a634dc917923b0ee24d5427987cf019e20cc1ce827f201e550a0f5c10d2a3a34840c5411f8416097c04040db94da1602038c0d300f2547406d80d30fea0a94231834f1d1a0914b258071003635bc08f826b2759036e06980db00f2547403c818b03d6471c91b426b906a20cc118801b04d609440928dc285bb178c00d42a581a601e40f588b083430dc41c240db81a601e4a8e807901a60684231834f1eb2334c0f587f5031648bc8e38be51d1a036c108c2452c9601c441e921a83d7203c43a41a181a61fd40c588b12ca6203c746921b2c95062e3fa83070b6a) (q (ReplayFast.packedGroup 6 0x40e56684be81fb000415e800114a6037c01e81870801037e06f803d03d2086c073803d014e000414b843d069e45cc05181b50102277c65640df807a07a40c88001043625440228d570139012e1e6820101f2056201ec001007a012c69e81cf0f7a090c40480bba09e03ba03ec80f0955012e01e8071009601f405d80fd01be271c45792f31eba475207ec0a3013a4f8a05dc68700fa01c4025809d23aa061c3d194d0813b00043fa80a305ce1b9405d850f0c5a227c84b832d04764d542e48581013902ee00087f50dca0b9c0518d37033a28cc2278451093e152c0d0908128364eb4b3683f10565023e3b5856e80bf13ac395872f096a017c3cd407d809600f403880010be20f040cf8141000200f402585f10782067c038821b00fa023c005817f27c1023e047803c80fb17c42ba828f12b233bc3278278809701c4000810300962fec5c58bd70dda173c34d807d04c22dcc9f18ff5087a0d3c05d407d80e2012c5fd810317ae1a6c5c580010f5a1fd407e8ff5062e2dca025c03d00e200040e4800b020e01f402582551735041e08181c9020e01c439141c980e20d340b389c719c9059e3d18bc0820700f40b3807117f61bb4739407d80fa3392047c21b0002475453b8c172b6a0b8404792bf09b2202c8b492b280fb1e8c2bd405583261e6a01ec00100aa073c121869d007a2d640008055057a2dcc1d98d3d01ae01c45fd803b02262f5a02ac03d00fa015406fc24127c5015601e80df17ae01f40388bfb16b22e2c46d8a59145634fc1d58ab700020efc02a81c91812271c1358e63116222bc16392f30dea061c60184450ec62e846e583e5213a200a06fc07d007a086c15a93e301be271c67d407d80e200f45fd8b591716236c5308d3514b2331c1d58001090a1bb46568c99115e50c45eb821b1812271c40f8b7300162f1c7168784807b000403e81cf04861a74000803d00fa34f4081877f039e092c12183b7057a0d1c03882530e46339440987a516e1094e000844d0fea34dc84084550ae6195a03ec07d0d0d0906000877f069e094c0ba8a6519de1dca03ec07d000201340f291d480fb01c401e807d0146090402ac0a30fea00041df82e70fea0004372804d050a34dc287862d0bda425c12393550672015404ec7cf28364eb42d5809d08810a160008a33089e12cc213854b0e3e56ac142407d8fea01c401e834d01d6002c03e434d80021fd418bc2e723a9067618b8001077e1fd46d08d371466113c24f819d24223d8a18bc001087a11d41ee42e79ad22544419827e807b044c01e42bf9e7208c206fc5f10aea194455c80df0c3900f601e8167056a17c42ba821b257e13d430e8ab90ca21ba4a1f403d82ce00f415ac5f100021d943bf403d82ce01c4000821b007a01340f283bf0be215d41bf9109021e1ba40ce865109ea33320b3c2b50dda086c702816684c3271c45741e5877e09840f242b5843601c4391804b0956061c8ea429d879e1544330407d80fa041e37688af101e041a03ec07116a62e145e88b9b01c6173c03e828e84e33ce47984255a2e612aa129c00108ea58820bfd3d11c09028e000843d08ea1dfc1a78f1f1eb2588415680a302f605d42c0801b06e201cc3e785ab02fd090600585d8846f2d843d48b92844f1bdc3c2422183661e1210dc3d3000107562bb86eb029906d62e7869b1e5106662a98440829b0acc328817b003504ce303865481d7527408a4035867a1bec6638d3f131e27cc7e085d706da41041c7876b11b20f5448185370f7e00d41fb40d1890a1bec73a8d212862118c3c29229026502c65bf85cd170101e62e78f6080e3294c0004041a95a1f0a000c071008200040588079039a07a43768dff05861fbc45788b3101e118c7b3814c80f301e40688071060a21f4058804100021fbc3d6884101d61bb464c88af08c6203c7b3814d29e6056e34d80fc829b0d3c012821a81d7000403c807100821fbc05880d1060a21f452c8cc717a2173c27e800114b2263c02087ef00e21a6469b80eb115e22cc40784c71ffe3d9491d40eb8d3201c40688b85175e02c4000804100f21bec3368bdf01d62e6c263934081d734dc3f78e8d088e592c1e191dc81a302c4068807103d207340cc80b100f2034407385cf00e207a434d86ed068e110c79489df141e17fc34b80d72cf20202068c0b1008200043f787ad108201c403c80d117522ebc07580fd10fa0fe43b888df245e15f416c40fd8dda173c52c8a5714c21b7466389f311fa285404585fd0cee50c464e84c90a79034606883af016200043d68041108201c403c80fd029a16fc5b6414d9bfe1a6c37685cf15d23264a1888af025a123400c8591029903f62df8b6681a301e4038804100021fbc058887d01a20fe400080b10b9e01c443e834700821fbc221922f0d32337c06b837b077612948d68e8c81a329644f9835917a21bb464c8dff08c62e549178d0d0d32056c722848f10722d3205dce3b14b102c6000804100f202c4a8e40b983b61c72058c7ef07fe02c42f6854b0a1247742c040b18bce0d3c91d8e99081210342c08481054e006c03985510c5a0902052c411280901f634c8cde800300040dc807103d201f4389800100e207a403c80e700fa1a6c2e786ed039a01043ff80a5014e2d0404081b915521dc411984e70bfa277c66389af142219dc39585370b5e) (ReplayFast.packedGroup 6 0x107c2b485f50c4206640dc801d0ec63ad47908fd11d72118c2378a6f04ea00144bf89b3278216ec26285de833317843f68e791dca3a9c27b83dd2ab61ba4376863b0c9a1942052c28d014a002c0de836f0676051c8ad8183051e2abc5c380831801051e0a5814703ce203c45786e90dda03f40cc8e8a851b0294005836f06765524146828f05672f0c3d48b6e851f1e7c849428d8fda0a342ba82b3051e0a7431d807286770cec5fb436f814a002c1b743af85f21e7c15a436f9d5e06f2146c6ed0fda3264457810f9fb2118c4078937004a00cc7598ee7059e10ec20440a5821e052c052828d170a2e046f8880f03ce38ca146c0a510fa295c641810f04de210414682e705f20ebc1708183234e0cbc030428d814a21f452c8cf3021e052c10a828d069e0cbca43915b09aa118c6d58c290d321a7c3ec80c11dca3a9c290432f869e0ef2146d3810962203c0f3418385f20dc475a832c814b029427c417196f62e1418e8b7927861c6ca0040a5814a0ffa02cc2cf0bc21fb402c955b1dca59740b8962513390296087814b10fa296467985e103060d3c1de84d5014a13dc27a828d0fb233dc792836e851b0d3c2f08ee51436048c19780732c4a278a052c28d069e0ef443e8a5919e621ac05287d919ee30a45358f2502ea4ce42088cea814b21f45308d35268e29644f98ee51d4e1de41198247014a3264376869f2862140c4de4183a78629ac3ec8182821f13e408783ff85f20fee3ce8254877b1fb443c8ee503010dbe0ba863b095102960be80a50c7618fc03940a5877a030406b86eb014a37f2146c5e10c9e0dba0c4c9150431043e1fb80d507f23abc23a83bf06660134087828d1a962064112818903020dbc27b84f52482556c0b8840a86df2b7497740d5869e11d41df836f1dca3a9c0c094a701e203543b8817109ee556a1fcc7ed1cf23b9475384f72ab605c4a4a43f790d65522130c8570eb108762ba859504c104ce32585e10b2a16f4099821c87e711d4102843f078250820d7c40b1572356205cc4751cf901f646690a3066210e403e401383020d3c14780fd07262ad42048073035e053400985530aa202e21f8c12b042a11a46f489a71e4e09d21f7c34f23250f9672a81b887bf11d41a79173253e101c78c8047097d0f76459846327810f4e1a7964909fe4e8a1e8c9af15ae23f2155c03d0015000600082aa879f000432f43cb8002197200ac00100290036000800c879300041e443af800252321cec00121c50e6e0008d848727000459a438f80024dd21c3c0012645069e00081a686ff00049f6437180024bda1b6c00126610d76000940e86b700049ec435780024e4a1a9c001221d026e000809a869b00047bf433580022afa11ac00104690cb60008c0c82c700040b1414b8002052a095c00102550c7e0008bb8863b00045c7431780022d72185c00117b50bee0008c1085f3000460342e780022ffa170c00117d10b3600086e6858f000422f42bd8002116215cc00108c10ad60008b76841f00045d2405d99e636ac614856d042a27cc69f8a5714c634cc64188f5015241bc77a8d5f0c1616c44e889f913fa25143f4805d1f620b2435d81f12b3e083a0b0c8cd02c10ace2ba80fd05660f2c00942b3851e03f4920945708120a9c16780730aa618ec009428f8c7e1fc428442858d3e04c213bc6e9088109ae37585510881098617f80fd0ca2004c37485c10aa622cc00d82cf070d058685c816083432334b2e886310ca170c0d0425580022f2a129d1bb172d092e37d8a5919e63d4481488911a4e0c2c33f42419736327c5c880832bfe4e6a030c00117722afc5d29393067a104c7048de91a5202cca81908f092a0bb42cb8975063e0174030914d19e20ae211dc7d10fe6219417d83348437320c2ea86fb238e328473a9431003100be017801a83cb295c2ea86fb241623f20cecc830baa06741ef8d20839f2ba44808ee112c1072610180a2836b0ab40ea419d833a24048e340b7919a0f04102865925a20ddc05b801a83430cac00d417982f207720cecc830baa34848e38e75224e0be400c417f842e2962064c00103d204ac1e380c902190516406929e82832d4c8b98b9a807b00f4166804c827f1abc1ae835b1a9e380a09cc8cd040a396c9688663009d044e21886b901ca2042081c4310d7203943b640fd82ea32a41ff40e18466359a06fc5bd0aee190a051c43b020502764668333077e041c245403d8666367a000c00114a600f203ec31d097d01c60dc804500061d8c070403d807a1ffc00088c3250500f601e819103d201f40dc8ecb00e2000409c81ce80fb00f40388001039e092c1218d3d01ae0edc1a3844d03d234dc08986990a1e039c12985cf036a5902038c03d03d2064403e81b9013a0434765803d00e2111414b409d807a01f40a081b880fb00f403880df013a0a5c3fa80010efe01f4012409d807a01c4051829681271bc44bb4071812601c40004093807a000404e809301fa294c1f7409d807a00043fa809d05ce011204ec0fd027e00f408681912bae0004821809c827f00f4090817f027d05060a08190827f00f4022821b01fa09bc00083bf015a0794ada8c1707363304559804d028a136409f861a82ff00f43cc8190828337dc0f440fd800203f4038c3330ffe46fc038800111861ffc50d857904ed041e0ff847d0981))))) (q (q (q (ReplayFast.packedGroup 6 0x1b742759013003214c44a141418aea0c6c0ae8cf70c7609e2096c011001608da01bc5a114ca0fb2009ccd10aee2b3400d817b0882194401b85730599004601e80058026001400580110256029c0f4804501ce0b0c357812d039a00546d581b9004e000c538834f0ec622c467288af145e118c37483c71af61f042bb82910a5a101c1a68654825b039c0f4812b008a121409682c303d204ac3578045026333fc24281830b9e1bb409888b32862283c76a87848023001419d88410026001400881410016056c1d7418981fa15dc2f3826b0311056e357815b001905060da8bd08023001419d8005075e004c002809b10fa26e40f08011170e1e7c5af401194b233cc357889308220b2c24281b7198e316c5308a151a7e3d4c008814117c230045b7917313162d54071870703dd050652c8cf30d5e224c2088cc7017229940a085fd0c0a04d48b9879f155905063ec90be826b038c3cf8b4281372f4c02dc79f16cd001600980050256029c0f480e700b6073400a93db000602044588355115e118c1f783c680b7039c0f4812b008a121402d83e1013604b60dc801d00061d8c6f188b114e228bc3e18cff1d6a0bc4113409b808a018e3f6833303d204ac3578099021a0f1c2e683e1090a05041bc8285141d016e0f4812b0d5e011405382c3053e0cf420f877d14de29c44088233145e03747a68cff07da06e400187631e423f44855818c802321043d689650ace15ac39585fd0dd2172c2e7805a800b09bc009884100c6052c09a800517ee2e145e882e715562ebc214887d1b7229ac52c8a5f14c634cc35b86b919e628ac51288f50152357c8478463002237045fc81c50ec624544c5894d0cea255c2c7878929ea1f1a008c2e717a22e145d78db90d4a21f452b8c8314b234fc67986b90d6e1a642148a6b155621043d680fd07122594a1285e703123f141648581029a2f7c94290f506d21ba4314833f0a150016420801300c604d41f0826f10fa296452f8a5714c2331c69f8a2b144a320c69a8a15036a056c19a831d05f20c7c67f812d1abe39343058087000a15244e8895f1386249404d8621038e0cb41b687631fa23ad400884630f120d3c3ce95c9232613442fe8415062d071e420887d14b2295c6418a61142a0c7c6af809b07c204b40a580fd0712071a04dccff198e0b841b8838f0136134ca1c88af01161e1c12c41c7863e0f840968189869e179c0ea801b069a1204204415b90fa298450a8a5919e6331c42086af1372316c36e889309d60b2c0ad8b8716f639646af894d0b62259448b856b1e5a17f430281ed2a29056e52c8cf30d5e224c20882cb14c2285427586dd198e316c51583e1227e32941af8bb1036e2eac0ad945b26721d8c40d8f210311056e5308a1514b2331c42087ad02b6259407e85770ace15ac74c872b0c0a1ba406b80e308822d242a982cf232906d643e8a6311ea296469f8cf316fe0c2c54f8bd317520f249728f5319fe10a40418d5f1c9a1acc2d88965122e069416481ed161104d609a8b8505ce21ac5cd413584de06d443e8a5919e605c42518135014906d613787ad10fa29646798171014a056c09ad51300c1029618582151729018e0098841090a02941f08f0d026a21f452c8a5f14ae331c6798a25190602840318bf7170a0b9c5ef928518be3c543458145030637045fc89151496062c25b91870381060e3f68140828b331c3528db50071050623a814080c7004c0528f0d026a21f452c8cc70142298450a8cf3090a210423a814503061abc4dc81b711260b2c5c08be117c61044218841d2882018c3ce81df06c5051623a88410f5a1fb40ad8141805e03f44079495284a22bc2a5858104ed04d605280131e1a06d404c8bf91b822aac1738b85090a071445881c710fa29645308cf31a6a317c50e89150a5625240f983e122e659240a08c51026900be07e94250fa21f3c1c583eb055a154421d802e81331fb41d4847507a605149e082452c9e026492041b5866621f40f382f9036a0cb47908fd108c60bd62bb83d3028a4f04920854d0a2613cc27241b594c2285442087ad0fda056c2bb80fd036a1ba402d8651088215cc92041b5915e0de44078699036a1f420f3ca5919e61abc44984110289062652581890f0a174422d82f10a75051623a91730289016e07e84410aa61544167805a814b029426a41bd836e2e020b4cb95041e06dc5cb40a5890a004c0528169151e2dfc18e8b8716f22e2443e86af13722964699894308421f8467986f51afa200c7e8416982d221ac1ff4169972a0d6c1078a93173a2e7c43e86dd0ec6296452f8531198e33cc51286f50312224c7e889bf0b620d7c3ce82f5149e27da052d5930027029405381e9008a05a400582c3037a052c757810d07ca04340e681e9014e04ac0f38121105620b428383270aca03f4a128012837b0294053816900160b0c02281e9037a04341e3810f07c906f675782c2821f1fb4457810f116505a602281e9037a07341f882c302d20434147c32f07c905a60a581cd008a07a409585e100b206e401380030ec630a46728a71145e1f0475a852d0dd20d3c22081690ca901663f68e791d4e13dc02c41bd808a07a40de828f021a0fe41f2428f9d5e06f20c4cf53083a06220dec333008a07a40de810d051b39546f881b9101e1fb43a141bd858604ac7a6804519fe) (ReplayFast.packedGroup 6 0x16dc233855307160a9c167880f29c102260208001005e00ec159800100820224017c7ed01fa0c1c566802f284a59742c082ff0b660a7423340899fe600ee048803b248216dc67b83d8808300440008721012604ac0f180a7008a039c161833d042a27b451080b70242022408685cd0a0e449c08180bd0372007400187630f1201044d882ef052a277c49c8e4707a903264668333019102f63f680a7119a02f4458880f23da1f443e78a6526aa1dda05ec8cd017a082c19983bf0193041c00240c18b1e1222044c0e70aee16f405382c30256107c19e8dc90102038c19b88110fb2022400e40b7825608544d3841f067a078c0e68113123a11a4704908f092a34a44128318812702dc1ff40898d3215dc2de82fd0caa181c2a98649024a4e9409140138fda387c73c401180020044009812b014e011409081cd05be0224099821d021a06e40138507112229bc53a897f144623d43c487a1211e41bc1748af2811304ac0e680a703c60b0c19e846912aa08cc70483ed0005004e008800100260ffc27c821d012621f45308d3514b233cc2ca85750bea1c8404493471fe62f0c6008b5516de2ec448a8dab185215b43e281971ac102260448dd8812716542ba82ff043a024c67b817509b619442e0801b069e5012049c5950aea0bfc0608ee51d4e1ba42e0817d115e006c26b880f0361004e008809310fa29645318cf3131e23d40098a8f063a2dec5bc8b81278650044488ef508d234c42b68d5b0619004e00983fe81470a1c7728dd88127004400085950aea16f403240118002024c022812100220932049c3ff0002024c05180b787ee13e2051c04f119a028c2ca857505fe006c19581c9016e11d41a788cd19ee03242e284f7019651bc30e40c9a48201cc15084ee814716542ba85c30b8254d432a8cf70a8605aa049c011000100ee1998091119a49041118cf704060ddc051401394b20854aa44011866602442ca83bf001208141018404801323341bb8f39098100163f681a080030014000812b03d2004c376803b0012073416f814b007e22bc668880f23f6362a004c013000200ec07385cf03d21bb4095869f014e00140088037037200740498de319ca3d2419f834114d2207c4108539001226bc45981bf0b19024e2e786ed025606e400e8ce50832020e3dd8f48807700040f480130dda001452e803b0296024a01dc1e90dda04ac34f8485007a002c01b81b9003a3394082881f10422844459803b021a26643c2403b8442282a009c0010256001401d80e70026073416f803f072a0624161403f8192039a009c001025607a401d80e70d5e029c0028841090a00fc00582c3006e004c00e810d078e378c2e68e6d14de29cc6fc8c85142a46046da8e75286240bc02f403f825607a407386af23760ccc053812b05861df411981ba807700040f480a70aea00ec0e683f1043d00ee0008005007a002c01b814105850006000803b170a0b9c5d7803f01062f44096c6a51b71020e01d8bc101061ea45b64083800a00fc000814b010604b48fc84aa825b097452e8cd100b2156452d8e8a810700fc000803b05ce2e145cd84c7144e21f201fc03b05ce2e140008baf08522aac002803f17a221f46dc8a6b14b2295c5318d330d7234fc10a88f5058a2e6c847846b03122f7c942868b161616c40d2894507fa07c201fc03b0002052c0028575007e002c7468b9a807f2974173955b007e08e40c1403f8c7615d4668851b02d900ee00080051082020c09686ed007e0c7418f830b10fa00ec34d8a5914c21b7407280dd13e628542c68dff09d605941f1867e807f1bb43bd869f10fa00fc6dc8a591c8a051e547803916fd04b60028a5d010600040a586ed012722bc4078d691ebe2b8c3c64083800a051c096800101060c2c049800b0312083a041c005028e21f452c812d0002052c0b8818902fe296467992e50fb206340da86af28462a7c0418ba8836b36e41e481b717550636414823a831315dc0c48a0b0bd200820a3c12d028e15d40058e8d041d051e002812d006e15d40008e8d00163a5c5c88a9301062e7a096c14700020014096830b012600140008147025a0c74420826f088a0182096c87d14b205c4222812d02ff2dfc5bd8487170104b643e8a5902e257fc43e8a57190629646798d69069e305c09695fb1df2224c0bd914682e333cca0081710d5e02920a3c00504de00044208147063a08e40304147800a2974aad863b0aea00040bf8183028e09e20c1c87d14b234fc6798171042a09020bfca5d2ab618ec2ba8cd113c205b6375801b02de1942000c001000a00f487941699316483410c415d8d4a173c43e817f19bd00860bd89a100420c52000c001000a056e12a803d024f1ea415a409381260b82000c485000a1dec4208001007f006443e4001800a00440008037007e004c43e8485024e06f45bf412790fa295c6418a5919e60d3c23a812d1126104494f840702f638dcafd812700361e3428a817c825b1abca11835d153e37c43788d2d101e07dc3c681c31e5d004e668828b159a044404a85e90025000601f801100161214002877b10822e541ad887d137229840b480190fb2285414585770002282c07b81251dd60df201fc011000a297443e8a5919e600dc096924102823c943ec815d1d4e05b43b940198d3e298450a8d351a661bb401f88af2862)) (q (ReplayFast.packedGroup 6 0x1fb4b2e87d324922d92006c20f172a1a9400640098002004401d800900c202842f1808901b60082004c03b014e04ac00880010e420b0c19e8215083e269c05481b30242002434c85950b6e039c67b802d021a279c47285cd01ba039401781cd06aa11a489780b11bd100be09582c3083e0cf40f1802f003a06e444b8a6f14d237e485589b31956391c047402d8b2a039c233812b03c6010405980810e961d2448e886d06620732004c0010152178c01d82c3014e04ac008800901020214052802d01cd0296008803b0256029c1618009010200040548085012e0cf40f180a5039a11a47048955101e08cc861878c814b036c2f188cd005e02940ff847d1c821d6c134904b109e13d430981db0d01021609580a70586078c059864b01ce247404281cc816715dc59040098076000400880a7015206cc09582c3042a269c19e872102520104060810d01ce17340818009039a11a48978de901623822004c041001100b601681cd119a07fc1a540a9807604ac05382c3042a269c20f833d03c600440008721015216542db80e719ee3f2c0e68355022611a4847912f1bd22474058d2a90b2e485a054c0112bf600047af801b0b8633442e0878f1ad23d1c3c6826908ae14543268a2900661a0201dc011000200ec03080a10bc605ec06d82ff0882165405940a180c257ec06d80a10b2a16dc2338cf7015202c400d40a1abf627c42e185c10142194452e8175145201ca059c5b7078502c6192822f10c902a603085c30b82036c0508a2908cd0286328865502ea0f0a043c8cd0122490431740618b7a15dc668828b00c205ec17f83150b6e20a43f6838a80c3199c088403b80220004390884100762a3c18e8b7900c202845bd93c308d2021c2fa887d14d629645318d5b19e623d4a0085dd0ada1f12043c46917020c745478b7f1e2a21f45358a5914ae298c6ad8cc719e623d404385dd12c9028604e852e810f320c18e842117022a3c5bf80b11e2a1a2c3118e751616200c8444061863a2de4390862110fa298c47a8a0b010a06cc5bd93c3296611a424982ed12c500ee008877b00022104050803b010e0cd418f82e1041e0d5c03084131bd2382477a833d1a5202cca8184950626165c4708905128a02a418b887d14b234fc2eb8c3d0b760c0a054c2e10e4204a406081f103d60c2a043c03b0002004405087212786021c43e8a6b14b2295c69987d919e634fc10a8c832802327c5cb8b9117262d1c05487731dea11ac1198f5706ca0ff443991270b61021e060887d14b208540098086818329742ba85950cb20a1c30c87731bb203ec533408795262e545cb8b91010e2e7a01dc00100220284420803b00c202f63d482548077000400880a1008215dc2de8a0b16420494325864910fa00ec28b8a591a7e08545c88b4701c2319a020c5770ca60102050c0a102b5002610288cd06ee0f0496882dd07820814466837700121d7479c8f3110b621dc7a38654814b16544668a5d2ab6080c1bb955b13c2006c0b784572b723d1c8758ec08143335410a8b93013a1ea45b0408599a216f45058f39051607fc0928f0502f10106b0a811701bd00ee0528cd4805f16843f68e3509c50046000801100820f84042812b014e0114073802f039a00ec086834f011206e401380030ec630a45378a71060228bc19f8d7b1dea41bc458813b0522118c15b8407081e05d415c4089869e1fb407e830728ea0c9c00d8ab5284a119c2c082fe80770214095802f05be073402280a70082000439086210b7a15dc05e81b9004e000c3b18c29011229c44d38a2f211e22c445787c108d60302017c085008a0104000802f00761dba044ccf31456223c3e086990e6d021627c804107c200440008089019604cc0428aaf05f230045d88bd317c210a4043cf1510fa29ac52c8a571a661f8c679868b121a02a2042c085066a0c7c18582e1065a21f4837876314be43d4512833f0682357c77a850b010e1e7c3c4895f01a502163908841026e050443e842914b2297c52b8a631a66331c6798d3f1456289447a80a118be30a46d58d5f211e15b4082881b122a3ad4493898b0546147c295879f12b625a44bc8949010a07c4175410597c62594082868b034a04a418c4141952e2eac5d98f1510fa1d8c40d906f14b2297c52b90f519e62894641833f0682317c48a818b043209943c441378e42210454f8ba9179a2f5443e842914b2298c67988f5185236ac48a906f1abe3bd42b680870f8a25e40c9879f05d504ce0658089002200042de857702662abc17c8c0117622f4c2148bc310fa29646dc8a6b198e1ae44938dc916aa0a9409b83e682670fec00080cb011201041f0801110823c2c43e85770b7a296452f8a611a6633cc69f8a2b144a34d46e48c5f268e561c6dc8c291abe02a434c86b70caa14b408287631036245475a898b0f8e19d40a1410596ae25941648d668197022402080010fda03f418394750036032c55782f9176221f46dc8d330d3202a417f8463284a1602065c0010082022405e801107f61fb4183947501fa1eb4099887d020a032a099c72110822a7c5d48bcd00ba21f2065c7ed060e006c2f180ca820b179c00d85e303fa046428040cb81fa29646998cc719e6028406580a91b56118c34c94250b020532065cbab16921e04687405d80ba296205ec7ed01fa16f42bb86510882) (ReplayFast.packedGroup 6 0x4400f8025005a1c4401c800d10fa00c452c8d8904a234fc01d80330fb21f2418e831f06160c5c19e8eb0807704944e64033806209441c6812504d203dc1cb9367021201bc036833900661de201cc0a700760b0a018cd69101e133c458402d8e22025432981fd02360aa4323951f00ea013c11281510f1e47f40d682610eb5009666895fb00364ddc39f908b13c21d1401288010672412a012c29910cd007e2f0864b1642334439f965719a21cfcafd864b0bd6178406380cd00fe35643218739145100460028cd100120004008801f03fe1c44012802d01ce020409580a7162a00c4161402d800200240028011090a21040168a8f063a2df45bf86a50b9e21f466f8db714b2295c0ca8cc719e600e42fe8e47111e10cc165819b12661dac4b2402d803e1c440ff8cd1005a00c65668d89024a3c140bb402d908200440ad802990d621f4549807d172900966688f3900b5007e00888cd19a2006c9bb873f041a2784229904a8023282c32585e1119a07fc388875b0c86428c01681d72ab100160048001000a004409580a7008a007c0e682df005e1fb4018810d0df6175401280e70d4a471c282880f14d21f3c4d7929a804b073409580a7021a175437d87ed05be0f840908029004a02048d0906f1a4227b42358d3f13e6463c8e3867d101e377a012c481069e19640fe8119254e0e4c69580248053043409085d50df61fb4a3a83e10052597400d90a324361f3c2c281810a5a153c2d180af030a4684690882513da27cc33e40318fda51d409590471d5e039c2828a6f1bf200c40208653229e038c0404031a8ea597400d921b0f9e0914303854f252d00be02281e3025606e401380030ec630a45388a2f1af620743e08ae91d6a3f4417885390cd617dc0e08672803f004402280a7025600140048001003e043437d802f01ce1a9409080f301c60204043824c805f00440228005000204840178121008a023c126401f8002004402280a7000a0024090801f01ce45cc04080e300420194017c15f04990086095914f13be31842e7804503c606e401380030ec637bc4d887c1085e10c419f8030803f000400288cd005e192c2f082d7003e23346ac891f0c2e006c56684f7065605240e49447035d004600480010e422104008802107fe13e4046808510fa36e452c86a500ba0282046c841070a10a40468aaf17c22f0c43e8db914d6295c355821b033a262a046c3850bea1c84420805d90fa2984699808d1a6a404c6af842300ba47ca046c42914b2298c6798d3f11ea3d446d58c2900562ba46af83db0d5225141088218810b2a5c0ae8ba880fb021452c40618ad610ac4b2402189f2008415980211fe500a6b2e893680430044004800100c20084014406180220014004800107f6210412f802110fa29645308d35268e0214785402180421b3c369955a80530be45e9812d1761004627c800500120004420801107fe00a443e8a5914ae320c03080a100e2468454d8145177501c65518085179901861ff815f10fa29646798f5114c234d452b8841011a4d1c04d847902be07fc46687ed021e01f40388dbe8053002400883ff000a2104030887d14b200a4050caaf17a605145f0402987fe00a47f94061801200441ff80050002023c046884110fa296452b8a6119e634d47a8934700c2026e7f98be117863004049c19d122a05a2030c7ed2cba043c03089370f9e1ba4851854502d5023e466809107f20ccc92080930da6080ca84808e8127024467b8073048e08a2047c3330122233400d955b0b863dcca9a408d919a0fca008c005001200040088479003e016c1ff815f108221f452c8a611a6a4d1c04d8085998e085c8a740718b8a4154012949480b71c440ff88cd0ca6046c766875b03ba17140d183ca803f1c440ff88cd0c9609ec3ad8fe52c0100461ff80050012000400f805b10fa2964663801116aa45d45e9401180520042032d65d00c21fb43e780250a8a5252030d65d119a006c19581c919ee0582008c87d14b2331c0088135229d016e4668205016a0cac6bb95088053210478686a50b9e21f466f8a590052085a00fc62100022334902864b05ae016c36990a319ee0cc40308ec70e7a1d3c98d812f0b52007a030c8cd040a126ca2284bf0036411c250405b8c42481432582d7119a247c8fb95bf00362b34167851d065605240e484cd03a10046786805a800b00240008721000a024c0538045058600440e680b708d2039c690810d0c960102008c093058604ac053821513da011400280090002048404681ff119a1c44008803b0ca63b3408d90990eb6171419981530795010604b87111642049412740118bc2192c59040058012000439080930256078c053804505860cf410a841f134e001415e81cd016e11a46f48ae91c12039c690892f12aa4aa424982c10006043406b8233031e0c442cb82190fda01fc17186a905223aea002c0010012029c095841f067a011400880e70d4a001201dc0e702562c5404040118012029c090812b042a27b4022808d0002233400480a7005e192c2f0812b083e0cf40228d590c2e47dc48f80d709ee14742aa8367002226044bd897f0372009c0018a2f14de1d8ca8687c10cde225a002c0050372009c00180710ec619ca017d0a306621b4c67b8ea710da167c39c851d003d00b636986808043178410380648023))) (q (q (ReplayFast.packedGroup 6 0x82c0568081255e120416840098002001c00183a508360b4c7cf834f24da35a2003c0070006000404e81150012002ea4e86df014d0026001801f000f000c3bd8001000e0c140e68691014e0e841d195fb041602b404092af1eba118c09e400780120004001803d022a029c1d38081073e0aac00382c280130004001803d042603ac1cf800b16f2001e278830f24c620bc79e400380020e7c003800d014e000c04083a70746082c0e68333119a032404883e9119a33dc0d382031e7202fc2614003800600340868045014e04ac003800100120a0c0e682df04160484283801101ce173483780130372009c3b18c2914de321451183011c021e2419f87671fa1004e0738121002a27b41798089002500560f1812b108208540a2808905850046008802f0aea165405140118fda3a9c7728773030203c41239272801300340008007001201143b08114801b13e400380010756084c1d2800916aa00041d58213074a0024006400f88ea212a004c8cd066622543178205017e3ce2003c00300020024053800701020e9c1d1820b039a0ccc022810d051a07a2003c00300120f1c08681e9008a029c0958001000e0a0c0e682df041637a401f828f0585001e0018009078e04340f48045014e0004090800700161a8c161812b021e039c3578130800f01140f486a3090a04a40f4812b000e039c35780f300c634b4837836101ca0b0c238846f0f363a1a004c4f900020eac004800104260eac0018305002a005c10983ab090a004478684d507fe04fc0078aaf17c22f0c97a8c0112a6148c6f88e6d0f5e49aa00bc001073e0c1410980030756005412b80170fda0ccc23a87432cba04640fd92af02ae0a043b940178002000c18283ab0426004c00ac48501aa001c008c3ff09aa552410a89ed14223d340078be117864bd46008df12862207c2fb89232296149470b80550e65003e3ce8dfb1779001e06a83330fda39e475387731dca13dca5380f1048e0604aad89310562076cb2e887b0049000e0008003001e04ac05380070506073416f811f04160e8c01782f70101001e0538001073e233409c8081074e082c1998107019202440118007009a039c6a58f6d01c6411c00d80730042170c2339534801f13e4000839f0006003c09c83ab001300345aa400781ea1442001c0010012029c022800701020e9c1d1820b039a00440018eaf1e1a02640718020800700240f48045000e0044376812b0d3e029c0008081074607341d3820b053e29bc4578df9000632b40cc80e6802300041cf80a701020e9c10583a3039a0ccc0f4812b0052125c00880e70d5e01dc11986e0802304ac7a68cff083e0cf404086210bea06640dc8027009a1d8c7e888911032118c2378a6f04664f042fb897f13660dac26280d91281001e00481e9008a029c09580010022001c14181cd05be052c1058dff005e0b0c02c8014800f04a40f4848522e60b0c0038c9904de11bc23883b519fe16c44c34011873e00ac00881cd002a000c458835508c60d3c81b4011a2e6005c1618011000d00ae83081e9025209d41cf86eb002e0a0c0e6820b167a1af200bc11d22e6005c1614009801213e2011c25b1319002600080090756008c5aa402988ea0bd2012c7ed2cba219a011c001075600363ce8b4a801313e4000830522e60474004800d0252084c00884d507fe0004182848510821a7c0118b9d070e2f4c1bf8c990dda22bc19e85cf07ae29a41e8829b0105008e34f95470f3a586cb078215142232248bc805e802318c4b258333023a1bac32480111e7216a4289859b01ee219c67b864d00450046318964b023a1bac324860706664f042898655003628640628344801b0004182839f023a41848b9819f1cee169c79c903701ee01ac00486eb0a32006c1e7833306a639c2004c3051262005c1098b78800b1a7c5e84001802200340028009004a00041f0834f005200d4304825100f200ac01b812b014e0734090820b01ce3bd402485050d4a56542998a690682099a01bd4dd1a42295c2318c8304f900d603c810d05c22e045a78bcd0d4a397a014c001004a0014008800d001204a4014802b805604ac05381cd01ce043428291c714de203c44e402b8ef62104a6e8a5914ae320c015803392d60b82015c1471a7e33cc042842900e230a47a8802b0df608ac10d40299ad2305c1e28ef91f0500060128011001a0024420800108f600d40148038800300340088025000a00240008041006611ea01ac357007500ce42080371c8209a482584e70066073416183ad1bd100ce03c803310fa0cd410782e106160cb415a803514b101066b48263101e57ec6dd92ae807734841704025802200340008005119a007c012847d03fe02747208269109e412c3b98c6700ea13743c6887910aa0e0c0834039805a0b0a019c02916fe2e0435282d4805b029c0408b1501cd0096afd8f5f0f1a03a400d85150b4e49d43ab875f10c606a467b401f813a233410283c125a2007c04b847d0232041c25e9433066206ac27882c6803f57ec00d878f0f1a170c134851510c6529c67b80ed28650046002800d00022974008955b1ad21b4c407882f2bf609fc0fc8472802329dc19088790186412a006c0050002004400f80250e2200b400680331b120944167848118e500ce0068001000a007c01284811f15003600080050012) (ReplayFast.packedGroup 6 0xd1c41796470f1a00841cb401180020014006839f0022007c46e8347004a013c0138cf7082e03e40ac8acb04ad0046000800d068e00a4002839f0022237481b83091132591c77782692c96047467c80228023000494392810022591c882400d80020d1c0148005073e0034466865b005a00e4012800f00e633dc0628863057620bc01895fa801b00040148035007600141cf8039001a006c01b8e9d248e00044a78c8d019e13742708f3f0ee21e340e5885110aa130201dc001068e4a7201cc001068e00141cf8f9114ba28d201ac029000a0e7c016ccd100020d1c15f4029801600141cf801fab4e000200dcb6d07662d4a008c0010772098c9408f5d2542013411e8122800b00040028255147e049a002c011000a00a443e8a5919e6006c00f888e80371f643b884e7000200a400891c1000a0d1c00396570b96006a014c001002200d2013c14b2d01004600880198d0e005651f8000802300040128a5d00e603fc0088dad0002224420881731485004600087d90ee6090c52140058002001451f8686800b004c0168027000a004400a87d910fa29646799209212100560008013004e470401c8004802300942338028800b004c0138841090a1dec43e8a59198e00ec002801100321f6400a403b804e00da01cc8cd002f3f2c0ff8016805707945e6401780020edc00b847d097900a6014802a806f000401ad1c10d3900c60ec82da802f00043b884491b3613cc75e882f002e57ea017c001076e0d1c6688ae50461003600083b7068e00b4027800d04e2334412b402d94060002013c00114ba1124012802700e500ae0008347076e196c15d85e30b823372014c0010b7a23342bb8347076e196c3ae81ff2bf600a41188dcf0a863bfa014d2930d09006600c8bd0800b1a94002402781fe0fd2011c0010bca226413480ab01de4d9a00dc01b004500969898000804721f452c8cc719e617f49be401f87361a94a8b401b87361a94194401190fa33d4008401780860b6a00ac5cf09f9004e0008a3f0015003e000806f00da080c225814e801b00041db894f009633dc51a877109e60552005cff30565001e74e800080070d64000c00d014e002c00082830416000c0e683a301023d740034001800200340c8801304da001e001800d021a00040c8800b039a029c0f1812b1ad2203c00a82c3002e039c2e6800f13da33cc0034017801a000c6b4880f002a08e41614015801600343664013801a00040c8826d000600040058235001a0734053812b04c63d746b48c171f16061c00a80812c16118c25382c3009a074c10a89a714f644bc0f4831102020a243258633048e00b42338650801b003400b400f869e35a41318c171df213ec034400d8002002400583a50026003c006842900361e8c5de8a9b049621f200dc013001e003400583a500061dec0008ab717ca2f1c43e8db914b2295c3558cf30126086a00acd69182e3be47c54013800600040188686801f003c00684290006002c1d280010d0e35a460b85a92afa09fa007c577001e1e9474680130062000a009c0010b39003e2bb8e8d00160e94000886b1741003600580010869001e0038ee9237a349c30540038002000c200400b802600a4007800d002a043400d800b041635a4b1980248037003400a810d0002004c014820500360a5c011801f004d00a60078013001a07a4000839f0322058c00a810d11ce082c14b800b08ea0d3c6b584f1282e042c02881df040204842dc8df706e606e42ea8d3b0645005600680130002003c116820b002a002a010c515294d007e073800d000204ac0c88ec903721bec2ea80a7069e22bc40788170cd227b4068400f801a003c1058001047d003e00791bb0025003e00780130002003414b822d0c120432007c00f00260034000801f032246ec136401f8002003414b822d00420092007c0130002058c00681e90052039c00f82970056043404f8df108ea0d3c006812b0d5e00040c880a7101e30dc023800f010236d468c8844801f0d3c1e092631dd6003c3fb91b680570004006801f052e00a4073816303d2029c0959173010200ac20883de8057038c3578893102229bc4398df903dd00a6000800d0026007c11c8296803f0034009822d03d2239c0864015a2e60a5a009c00d008a0004149400d8002002400b8013001a005400182130042007a011c659040a0f04293830f05ae09a40c040138046004a013c3c1040a35ac2788527061e490413485b3294e16041724023801a0004242802300522a3c5c58b81168a21f452b8c831a4e009c69086fb11fe1bf422e40298046000c00680271ad2203c43591c704a5009e0018015004b098cada8c17241e46e4660911907223cfc2f184408047000c00680150043081400dc0012376098c6b495b5182e4abc9078edb09b2582c00d839d06a6271200ac0150002002600482fa80233c940084015802a005e0008cfc802b0054000801f002e059c5fd401f875600041cc4017802a000c109826300020e7c00681632cca33046b495b5182e0dd476d880f255e446426c87710e3a0abc6728654802b000467e80030002003443e8a59042a1a1c8dd8d6904a637cc5cd400d801a004e0008686802348245e8400d845a000a004c7a304a9001e81490fb18be0f52001d1d500030004001877b000e002405381cd0d220a0c1d1880f2bf6)) (q (ReplayFast.packedGroup 4 0x340028027002302f415a400d802a1a1c0098025108200c400580150ef600140088021006e237443e8a59198e33cc00d800d111e1f643b8820909ce06cc570802a801b002c00a88dd10fa298469a934714b233cc66380310d5600341cd4031800a08e40094029800a00dc019801b8036282c2408272801b00a40068bd48053073c0b4898b2365004600280110016008c014803b006201ec6b54021802a20a42af8e7908a61e32006c6a522a248240308ae08003003400089b719ee008401a402d80221c5a00cc0230059002e00580188003015c000403f86a20002001c003128500f632d800080770fd40004039a382000201ad35d000100c60338000805347c400040279d060002011c3b70001008607f8000803f0d1c000401b86920002008c437000100361248000801700040028349003600340058011000200141a4801b004a007a008c00106920eec16c857f100200441a1401f801a009c40082d880374d5c0004011890250d2006c001000a0d2421b9561100e00040088005086e0d24ab0800c802300041e6800525b20d2421b837b0e5a03bc27988010ee100360b18001079a10dc23a84bb008e02e2002c019000200a4002839f068e003400f88dd002200944a7804f00363cc4333838103fa07d4a198cf7017601ca00dc001129e) (q (ReplayFast.packedGroup 3 0xe445991c708c6203c0108a8d0f1a2a2c27d80528013004401b4007802200e4b2580068007003400188cd0016004400f8023007a00e40078cf7002d000e0008009000a004407381e90d5e12144208013021a0f1c2e68e85000627b45088df9286239d42698e17011636bc25a40138002001400880e703d21abc00f80130032378c5378df915c2139c01f96568033000400580250fb200742d0882910be00b438f4013801615dc0174011801629dc003400d8032002e00080450242005412640098002078a002c12b00030034004800b001a0c5c00d831f0762004c000887d14ae320c0144001801a001400080108037) (ReplayFast.packedGroup 1 0x6000400a826c8007000c0008190800700040028003039a002c012801101ce001c08685cd00121a9437d8de90586))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470043 : (runProg 6 (evenMask 217) (s2470043,get4 s2470043 0) p2470043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h52 h58 h59 h61 h63 h64 h91 h100 h113 h114 h122 h123 h125 h127 h191
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470043 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u114 Z2791 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,Z3742,Z777,Z777⟩,⟨Z1465,Z4153,Z1465,Z1465⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z3900,Z980,Z980⟩,(R u91 Z1572 91),Z2306⟩,⟨⟨Z468,Z3375,Z468,Z468⟩,⟨(R u71 Z1146 71),Z3974,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,(R u63 Z2398 63)⟩,⟨⟨(R Z628 u69 69),Z3568,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4053,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1951 70),(R u52 Z2598 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u63 Z2821 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z811 1),Z3786,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2170⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3204,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z3918,Z1032,Z1032⟩,Z1619,Z2333⟩,⟨⟨Z513,Z3424,Z513,Z513⟩,⟨Z1187,Z3994,Z1187,Z1187⟩,Z1800,Z2435⟩,⟨⟨(R u70 Z667 70),Z3611,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1386,Z4086,Z1386,Z1386⟩,(R u71 Z1997 71),(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z878 114),Z3828,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1513,(R Z2217 u123 123)⟩,⟨⟨Z391,Z3304,Z391,Z391⟩,⟨(R u6 Z1069 6),Z3936,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1638,Z2358⟩,⟨⟨Z556,Z3456,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4012,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,Z2467⟩,⟨⟨(R u7 Z701 7),Z3645,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u91 Z1407 91),(R Z4105 u100 100),(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2039,(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2905,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z931,Z3863,Z931,Z931⟩,Z1533,(R Z2271 u100 100)⟩,⟨⟨Z434,Z3321,Z434,Z434⟩,⟨(R u70 Z1103 70),(R Z3956 u100 100),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1681 65),Z2378⟩,⟨⟨Z596,Z3509,Z596,Z596⟩,⟨Z1281,Z4034,Z1281,Z1281⟩,(R u6 Z1915 6),Z2487⟩,⟨⟨Z745,Z3708,Z745,Z745⟩,⟨Z1428,Z4126,Z1428,Z1428⟩,(R u121 Z2093 121),Z2761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u114 Z2796 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z787,Z3754,Z787,Z787⟩,⟨(R Z1477 u125 125),Z4158,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2145⟩,⟨⟨(R u71 Z301 71),(R (R Z3104 u116 116) u122 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1000 u116 116),Z3904,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1589,Z2313⟩,⟨⟨Z473,Z3382,Z473,Z473⟩,⟨(R u71 Z1153 71),Z3980,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1760,Z2409⟩,⟨⟨(R u6 Z638 6),Z3582,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1354 91),Z4058,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1965 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2833,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z826 65),Z3801,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1494,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z3922,Z1041,Z1041⟩,Z1623,Z2337⟩,⟨⟨Z527,Z3432,Z527,Z527⟩,⟨Z1196,Z3998,Z1196,Z1196⟩,Z1812,Z2450⟩,⟨⟨(R u70 Z674 70),Z3616,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1390,Z4091,Z1390,Z1390⟩,(R u71 Z2003 71),(R u52 Z2667 52)⟩⟩,⟨⟨⟨Z161,(R u52 Z2865 52),Z161,Z161⟩,⟨(R u114 Z886 114),Z3833,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1518,(R Z2222 u123 123)⟩,⟨⟨(R u65 Z403 65),Z3308,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),Z3942,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨(R u121 Z1249 121),Z4019,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1884,Z2472⟩,⟨⟨(R u71 Z714 71),Z3654,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1411 91),(R Z4110 u100 100),(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R Z2060 u100 100),Z2729⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2909,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u91 Z939 91),Z3873,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u63 Z1538 63),Z2276⟩,⟨⟨Z443,Z3327,Z443,Z443⟩,⟨(R u7 Z1116 7),Z3960,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1695,Z2382⟩,⟨⟨(R Z606 u5 5),Z3517,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1293 u58 58),Z4038,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨Z752,Z3715,Z752,Z752⟩,⟨Z1434,Z4130,Z1434,Z1434⟩,(R u121 Z2102 121),(R Z2776 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2807,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z792,Z3759,Z792,Z792⟩,⟨Z1481,Z4163,Z1481,Z1481⟩,Z2156⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3908,Z1004,Z1004⟩,Z1601,(R Z2325 u125 125)⟩,⟨⟨(R Z495 u27 27),Z3388,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1163,Z3984,Z1163,Z1163⟩,Z1772,Z2415⟩,⟨⟨(R u6 Z647 6),Z3593,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1362 91),Z4077,(R u91 Z1362 91),(R u91 Z1362 91)⟩,(R u7 Z1974 7),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2839,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z840 u113 113),Z3810,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1500,(R Z2196 u59 59)⟩,⟨⟨(R u1 Z370 1),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3928,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,Z2342⟩,⟨⟨Z538,Z3437,Z538,Z538⟩,⟨Z1204,Z4004,Z1204,Z1204⟩,Z1858,(R Z2459 u64 64)⟩,⟨⟨Z682,Z3623,Z682,Z682⟩,⟨Z1394,Z4096,Z1394,Z1394⟩,Z2016,Z2703⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2887,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z902,Z3840,Z902,Z902⟩,Z1523,Z2255⟩,⟨⟨(R u65 Z411 65),(R Z3312 u127 127),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z3946,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1655 1),Z2367⟩,⟨⟨Z575,Z3489,Z575,Z575⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4023,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1892,Z2477⟩,⟨⟨(R u71 Z723 71),Z3663,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1415,Z4115,Z1415,Z1415⟩,(R u57 Z2072 57),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2927 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u52 Z958 52),Z3877,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u63 Z1550 63),Z2283⟩,⟨⟨Z451,Z3335,Z451,Z451⟩,⟨(R u7 Z1124 7),Z3964,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1718 u50 50),(R u63 Z2388 63)⟩,⟨⟨Z612,Z3524,Z612,Z612⟩,⟨Z1301,Z4043,Z1301,Z1301⟩,(R u70 Z1938 70),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z761,Z3721,Z761,Z761⟩,⟨(R Z1451 u61 61),Z4136,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u121 Z2109 121),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z2815 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z802 1),Z3767,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z313 71),(R (R Z3184 u58 58) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z3914,Z1022,Z1022⟩,(R Z1613 u64 64),Z2329⟩,⟨⟨(R u91 Z506 91),Z3413,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1178,Z3990,Z1178,Z1178⟩,Z1789,(R Z2431 u127 127)⟩,⟨⟨(R u6 Z653 6),Z3602,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u91 Z1372 91) u123 123),Z4081,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u71 Z1988 71),(R u52 Z2653 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2854 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z868 u50 50),Z3823,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1509,Z2203⟩,⟨⟨(R u1 Z379 1),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3932,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1634,Z2348⟩,⟨⟨(R Z552 u44 44),Z3445,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1213,Z4008,Z1213,Z1213⟩,Z1869,Z2463⟩,⟨⟨(R u7 Z694 7),Z3633,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u91 Z1403 91),Z4100,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2028,Z2710⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2894,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z925,Z3859,Z925,Z925⟩,Z1529,Z2262⟩,⟨⟨Z424,Z3317,Z424,Z424⟩,⟨(R u70 Z1097 70),Z3952,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z579,Z3500,Z579,Z579⟩,⟨Z1269,Z4028,Z1269,Z1269⟩,(R Z1902 u69 69),Z2483⟩,⟨⟨(R u71 Z730 71),Z3696,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,Z4120,Z1419,Z1419⟩,(R u57 Z2080 57),Z2753⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u52 Z969 52),Z3895,(R u52 Z969 52),(R u52 Z969 52)⟩,Z1563,(R Z2299 u61 61)⟩,⟨⟨Z459,Z3351,Z459,Z459⟩,⟨(R u7 Z1130 7),Z3970,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1741 u100 100),Z2393⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,⟨(R Z1317 u122 122),Z4049,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z769,Z3735,Z769,Z769⟩,⟨Z1456,Z4142,Z1456,Z1456⟩,Z2126,(R u114 Z2786 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u114 Z2792 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z781,Z3743,Z781,Z781⟩,⟨Z1466,Z4154,Z1466,Z1466⟩,(R Z2142 u58 58)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z988,Z3901,Z988,Z988⟩,(R Z1584 u127 127),Z2307⟩,⟨⟨Z469,Z3376,Z469,Z469⟩,⟨(R u71 Z1148 71),Z3975,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,(R u63 Z2399 63)⟩,⟨⟨(R Z630 u69 69),Z3569,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u91 Z1350 91),Z4054,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1952,(R u52 Z2600 52)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2823 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z814,Z3787,Z814,Z814⟩,Z1491,Z2181⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3919,Z1035,Z1035⟩,Z1620,Z2334⟩,⟨⟨(R u91 Z516 91),Z3425,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1191,Z3995,Z1191,Z1191⟩,(R u52 Z1802 52),Z2437⟩,⟨⟨(R u70 Z668 70),Z3613,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1387,Z4087,Z1387,Z1387⟩,(R u71 Z1999 71),(R u52 Z2664 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u52 Z2860 52),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z880 114),Z3829,(R u114 Z880 114),(R u114 Z880 114)⟩,Z1514,(R Z2219 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3305,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3939,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1639,Z2359⟩,⟨⟨Z557,Z3458,Z557,Z557⟩,⟨(R u57 Z1234 57),Z4015,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,Z2468⟩,⟨⟨(R u7 Z703 7),Z3651,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u91 Z1408 91),(R Z4107 u100 100),(R u91 Z1408 91),(R u91 Z1408 91)⟩,Z2045,(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2906 u116 116),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z933 91),Z3864,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1534,(R Z2273 u100 100)⟩,⟨⟨Z437,Z3322,Z437,Z437⟩,⟨Z1105,Z3957,Z1105,Z1105⟩,(R u65 Z1684 65),Z2379⟩,⟨⟨Z599,Z3510,Z599,Z599⟩,⟨Z1286,Z4035,Z1286,Z1286⟩,(R u6 Z1918 6),(R u57 Z2499 57)⟩,⟨⟨Z746,Z3710,Z746,Z746⟩,⟨Z1429,Z4127,Z1429,Z1429⟩,(R u121 Z2096 121),Z2762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u114 Z2797 114),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z789,Z3756,Z789,Z789⟩,⟨(R Z1478 u125 125),Z4159,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2148⟩,⟨⟨(R u71 Z302 71),Z3158,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1001 u116 116),Z3905,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1590,Z2315⟩,⟨⟨Z474,Z3384,Z474,Z474⟩,⟨(R u71 Z1155 71),Z3981,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1763,Z2410⟩,⟨⟨(R u6 Z641 6),Z3583,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1356 91),Z4059,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u7 Z1967 7),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z830 65),Z3803,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3210 u122 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3923,Z1043,Z1043⟩,Z1624,Z2339⟩,⟨⟨Z528,Z3433,Z528,Z528⟩,⟨Z1198,Z3999,Z1198,Z1198⟩,(R Z1821 u44 44),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3618,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1391,Z4092,Z1391,Z1391⟩,(R u71 Z2004 71),(R u52 (R Z2668 u50 50) 52)⟩⟩,⟨⟨⟨Z163,(R u52 Z2866 52),Z163,Z163⟩,⟨(R u114 Z889 114),Z3835,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1519,Z2250⟩,⟨⟨(R u65 Z405 65),Z3309,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z3943,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨Z568,Z3477,Z568,Z568⟩,⟨(R u121 Z1251 121),(R Z4020 u100 100),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1886,Z2473⟩,⟨⟨(R u71 Z717 71),Z3656,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1412,(R Z4111 u100 100),Z1412,Z1412⟩,Z2064,Z2730⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2910 u116 116),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u91 Z942 91),Z3874,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u63 Z1543 63),Z2278⟩,⟨⟨Z446,Z3328,Z446,Z446⟩,⟨(R u7 Z1118 7),Z3961,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1698,Z2383⟩,⟨⟨Z607,Z3519,Z607,Z607⟩,⟨(R Z1294 u58 58),Z4039,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1924 6),(R u57 Z2506 57)⟩,⟨⟨Z755,Z3716,Z755,Z755⟩,⟨Z1440,Z4132,Z1440,Z1440⟩,(R u121 Z2104 121),(R Z2779 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u63 Z2808 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z795 1),Z3760,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1482,Z4165,Z1482,Z1482⟩,Z2158⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1009,Z3911,Z1009,Z1009⟩,(R Z1609 u64 64),(R Z2326 u125 125)⟩,⟨⟨(R Z500 u27 27),Z3390,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1168,Z3987,Z1168,Z1168⟩,Z1783,Z2419⟩,⟨⟨(R u6 Z648 6),Z3595,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1365 91),(R Z4078 u100 100),(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1976 7),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2844,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z845,Z3811,Z845,Z845⟩,Z1502,Z2198⟩,⟨⟨(R u1 Z373 1),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3929,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,Z2343⟩,⟨⟨(R Z549 u44 44),Z3439,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1207,Z4005,Z1207,Z1207⟩,Z1860,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z686,Z3625,Z686,Z686⟩,⟨Z1395,Z4097,Z1395,Z1395⟩,Z2019,Z2704⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2888,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z919 u27 27),Z3841,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1525,Z2256⟩,⟨⟨(R u65 Z412 65),(R Z3313 u127 127),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1091 70),Z3947,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1656 1),Z2368⟩,⟨⟨Z576,Z3491,Z576,Z576⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4024,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1895,Z2478⟩,⟨⟨(R u71 Z726 71),Z3666,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1416,Z4117,Z1416,Z1416⟩,(R u57 Z2074 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2928 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u52 Z964 52),Z3878,(R u52 Z964 52),(R u52 Z964 52)⟩,(R Z1555 u27 27),Z2287⟩,⟨⟨Z453,Z3337,Z453,Z453⟩,⟨(R u7 Z1126 7),Z3967,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u114 Z1725 114),Z2389⟩,⟨⟨Z613,Z3531,Z613,Z613⟩,⟨Z1306,Z4044,Z1306,Z1306⟩,(R u70 Z1940 70),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z763,Z3722,Z763,Z763⟩,⟨(R Z1452 u61 61),Z4137,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2112,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2817 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z804 1),Z3769,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R Z2167 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3198,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1025 u5 5),(R Z3915 u100 100),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2330⟩,⟨⟨Z507,Z3415,Z507,Z507⟩,⟨Z1181,(R Z3991 u100 100),Z1181,Z1181⟩,(R Z1794 u100 100),(R Z2432 u127 127)⟩,⟨⟨Z656,Z3606,Z656,Z656⟩,⟨(R (R u91 Z1373 91) u123 123),Z4082,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u71 Z1991 71),(R u52 Z2654 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2856 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z872,Z3824,Z872,Z872⟩,Z1510,Z2209⟩,⟨⟨(R u1 Z382 1),Z3301,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z3933,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1635,Z2351⟩,⟨⟨(R Z553 u44 44),Z3446,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1216,Z4009,Z1216,Z1216⟩,(R Z1874 u5 5),Z2464⟩,⟨⟨(R u7 Z695 7),Z3635,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u91 Z1404 91),(R Z4102 u100 100),(R u91 Z1404 91),(R u91 Z1404 91)⟩,Z2033,Z2712⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2895,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u91 Z926 91),Z3860,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1530,Z2265⟩,⟨⟨Z425,Z3318,Z425,Z425⟩,⟨(R u70 Z1099 70),Z3953,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z580,Z3501,Z580,Z580⟩,⟨Z1270,Z4029,Z1270,Z1270⟩,Z1905,Z2484⟩,⟨⟨(R u71 Z732 71),Z3701,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,Z4121,Z1420,Z1420⟩,(R u57 Z2081 57),Z2755⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3052,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z972,Z3896,Z972,Z972⟩,(R u91 Z1565 91),(R Z2301 u61 61)⟩,⟨⟨Z460,Z3353,Z460,Z460⟩,⟨(R u71 Z1139 71),Z3971,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,(R u63 Z2394 63)⟩,⟨⟨Z622,Z3563,Z622,Z622⟩,⟨(R Z1318 u122 122),Z4050,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1947 70),Z2594⟩,⟨⟨Z771,Z3737,Z771,Z771⟩,⟨Z1459,Z4143,Z1459,Z1459⟩,Z2135,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z784,Z3746,Z784,Z784⟩,⟨Z1471,Z4155,Z1471,Z1471⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 Z297 7),(R (R Z3101 u122 122) u123 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3902,Z998,Z998⟩,Z1587,Z2309⟩,⟨⟨Z471,Z3378,Z471,Z471⟩,⟨(R u71 Z1150 71),Z3976,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R u63 Z2401 63)⟩,⟨⟨Z633,Z3570,Z633,Z633⟩,⟨(R u91 Z1351 91),Z4055,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z1958,(R u52 Z2601 52)⟩⟩,⟨⟨⟨Z35,(R u63 Z2824 63),Z35,Z35⟩,⟨(R u65 Z821 65),Z3789,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,Z2183⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3920,Z1037,Z1037⟩,Z1621,Z2335⟩,⟨⟨(R u91 Z519 91),Z3427,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1193,Z3996,Z1193,Z1193⟩,(R u52 Z1805 52),Z2439⟩,⟨⟨(R u70 Z670 70),Z3614,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1388,Z4088,Z1388,Z1388⟩,(R u71 Z2000 71),(R u52 Z2665 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3830,Z882,Z882⟩,Z1516,(R Z2220 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3306,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3940,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1640,Z2360⟩,⟨⟨Z562,Z3469,Z562,Z562⟩,⟨(R u57 Z1235 57),Z4016,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,Z2469⟩,⟨⟨(R u7 Z704 7),Z3652,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u91 Z1409 91),(R Z4108 u100 100),(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2051,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z2907 u116 116),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u91 Z935 91),Z3866,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1536,(R Z2274 u100 100)⟩,⟨⟨Z440,Z3323,Z440,Z440⟩,⟨Z1110,Z3958,Z1110,Z1110⟩,(R Z1687 u113 113),Z2380⟩,⟨⟨(R Z601 u5 5),Z3512,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),(R Z4036 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1920 6),(R u57 Z2502 57)⟩,⟨⟨Z749,Z3712,Z749,Z749⟩,⟨Z1430,Z4128,Z1430,Z1430⟩,(R u121 Z2098 121),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z790,Z3757,Z790,Z790⟩,⟨(R Z1479 u125 125),Z4160,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2150⟩,⟨⟨(R u71 Z303 71),Z3178,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1002 u116 116),Z3906,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1593,Z2320⟩,⟨⟨Z478,Z3385,Z478,Z478⟩,⟨(R u71 Z1156 71),Z3982,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1768,Z2412⟩,⟨⟨(R u6 Z642 6),Z3589,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1359 91),Z4060,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u7 Z1968 7),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2836,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z832 65),Z3805,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u63 Z3231 63),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3924,Z1045,Z1045⟩,Z1625,Z2340⟩,⟨⟨Z532,Z3434,Z532,Z532⟩,⟨Z1200,Z4000,Z1200,Z1200⟩,Z1852,(R Z2457 u44 44)⟩,⟨⟨(R u70 Z677 70),Z3619,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1392,Z4093,Z1392,Z1392⟩,Z2005,Z2700⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2869,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z892,Z3837,Z892,Z892⟩,Z1520,Z2252⟩,⟨⟨(R u65 Z408 65),Z3310,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1079,Z3944,Z1079,Z1079⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z569,Z3483,Z569,Z569⟩,⟨(R u121 Z1252 121),Z4021,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1889,Z2475⟩,⟨⟨(R u71 Z720 71),Z3660,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1413,Z4113,Z1413,Z1413⟩,(R u57 Z2067 57),Z2736⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2911 u116 116),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z947,Z3875,Z947,Z947⟩,(R u63 Z1544 63),Z2280⟩,⟨⟨Z448,Z3331,Z448,Z448⟩,⟨(R u7 Z1120 7),Z3962,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1704,(R u63 Z2385 63)⟩,⟨⟨Z609,Z3521,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4040,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1925 6),(R Z2511 u50 50)⟩,⟨⟨Z758,Z3718,Z758,Z758⟩,⟨Z1442,Z4134,Z1442,Z1442⟩,(R u121 Z2106 121),(R u114 Z2780 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 Z2811 63),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z798 1),Z3762,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,Z2161⟩,⟨⟨(R u71 Z311 71),(R (R Z3182 u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,(R Z1610 u64 64),(R Z2327 u125 125)⟩,⟨⟨(R u91 Z503 91),Z3408,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1174,Z3988,Z1174,Z1174⟩,Z1784,Z2421⟩,⟨⟨(R u6 Z650 6),Z3596,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u91 Z1370 91) u123 123),Z4079,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u7 Z1977 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2845,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z847,Z3816,Z847,Z847⟩,Z1506,Z2200⟩,⟨⟨(R u1 Z376 1),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1056 u69 69),Z3930,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1629,Z2345⟩,⟨⟨(R Z550 u44 44),Z3441,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1210,Z4006,Z1210,Z1210⟩,Z1864,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3627,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1400 u27 27),Z4098,(R Z1400 u27 27),(R Z1400 u27 27)⟩,Z2022,Z2706⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2889,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z922 u27 27),Z3854,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1526,Z2259⟩,⟨⟨Z417,(R Z3314 u127 127),Z417,Z417⟩,⟨(R u70 Z1093 70),Z3948,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1659 1),Z2369⟩,⟨⟨Z577,Z3495,Z577,Z577⟩,⟨(R u121 Z1260 121),Z4026,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1900 u69 69),Z2479⟩,⟨⟨(R u71 Z727 71),Z3670,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1417,Z4118,Z1417,Z1417⟩,(R u57 Z2076 57),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u52 Z966 52),Z3879,(R u52 Z966 52),(R u52 Z966 52)⟩,(R u91 Z1561 91),Z2289⟩,⟨⟨Z454,Z3339,Z454,Z454⟩,⟨(R u7 Z1127 7),Z3968,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u114 Z1727 114),(R u63 Z2390 63)⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,⟨Z1309,Z4045,Z1309,Z1309⟩,(R u70 Z1941 70),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122)⟩,⟨⟨Z766,Z3724,Z766,Z766⟩,⟨(R Z1453 u61 61),Z4138,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2117,(R u114 Z2784 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z806 1),Z3771,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,(R Z2168 u122 122)⟩,⟨⟨Z315,Z3199,Z315,Z315⟩,⟨(R Z1027 u5 5),(R Z3916 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2331⟩,⟨⟨(R u91 Z510 91),Z3417,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1184,(R Z3992 u100 100),Z1184,Z1184⟩,(R Z1795 u100 100),(R Z2433 u127 127)⟩,⟨⟨(R u70 Z661 70),Z3608,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4084,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u71 Z1993 71),(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2857 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z3825,Z873,Z873⟩,Z1511,Z2211⟩,⟨⟨(R u1 Z383 1),Z3302,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1065 6),Z3934,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1636,Z2356⟩,⟨⟨Z554,Z3452,Z554,Z554⟩,⟨(R u57 Z1223 57),Z4010,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1875 u5 5),Z2465⟩,⟨⟨(R u7 Z697 7),Z3641,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u91 Z1405 91),(R Z4103 u100 100),(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z2034,Z2713⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2900,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z928,Z3861,Z928,Z928⟩,Z1531,Z2268⟩,⟨⟨Z431,Z3319,Z431,Z431⟩,⟨(R u70 Z1100 70),Z3954,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1675 65),Z2376⟩,⟨⟨Z587,Z3503,Z587,Z587⟩,⟨Z1272,Z4030,Z1272,Z1272⟩,(R u6 Z1909 6),Z2485⟩,⟨⟨Z735,Z3706,Z735,Z735⟩,⟨Z1421,Z4123,Z1421,Z1421⟩,(R u57 Z2083 57),Z2756⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z3897,Z978,Z978⟩,(R u91 Z1566 91),(R Z2302 u61 61)⟩,⟨⟨Z463,Z3372,Z463,Z463⟩,⟨(R u71 Z1142 71),Z3972,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1747,Z2395⟩,⟨⟨Z625,Z3564,Z625,Z625⟩,⟨(R Z1319 u122 122),(R Z4051 u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1949 70),(R u52 Z2595 52)⟩,⟨⟨Z772,Z3739,Z772,Z772⟩,⟨Z1460,Z4144,Z1460,Z1460⟩,(R (R Z2138 u44 44) u58 58),Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2794,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z786,Z3749,Z786,Z786⟩,⟨(R Z1476 u125 125),Z4156,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2144⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z999 u116 116),Z3903,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1588,Z2311⟩,⟨⟨Z472,Z3380,Z472,Z472⟩,⟨(R u71 Z1152 71),Z3979,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2404⟩,⟨⟨(R u6 Z635 6),Z3581,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1353 91),Z4057,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1962 7),Z2606⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2829,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z824 65),Z3799,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,Z2185⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3207 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3921,Z1039,Z1039⟩,Z1622,Z2336⟩,⟨⟨Z522,Z3428,Z522,Z522⟩,⟨Z1194,Z3997,Z1194,Z1194⟩,(R u52 Z1811 52),Z2444⟩,⟨⟨(R u70 Z673 70),Z3615,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1389,(R Z4090 u100 100),Z1389,Z1389⟩,(R u71 Z2002 71),(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z884 114),Z3832,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1517,(R Z2221 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3307,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z3941,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨Z563,Z3470,Z563,Z563⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4018,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1883,Z2470⟩,⟨⟨(R u7 Z706 7),Z3653,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1410 91),(R Z4109 u100 100),(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R Z2059 u100 100),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2908 u116 116),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3868,Z937,Z937⟩,Z1537,(R Z2275 u100 100)⟩,⟨⟨Z442,Z3324,Z442,Z442⟩,⟨(R u7 Z1113 7),Z3959,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,Z2381⟩,⟨⟨(R Z602 u5 5),Z3514,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4037,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1921 6),(R u57 Z2503 57)⟩,⟨⟨Z751,Z3713,Z751,Z751⟩,⟨Z1431,Z4129,Z1431,Z1431⟩,(R u121 Z2100 121),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2806,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z791,Z3758,Z791,Z791⟩,⟨(R Z1480 u125 125),Z4162,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2154⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1003 u116 116),Z3907,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1595,(R Z2323 u125 125)⟩,⟨⟨Z481,Z3386,Z481,Z481⟩,⟨Z1158,Z3983,Z1158,Z1158⟩,Z1769,Z2413⟩,⟨⟨(R u6 Z644 6),Z3591,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1360 91),Z4061,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u7 Z1973 7),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2838,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z835 65),Z3806,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1499,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z368,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z368,Z368⟩,⟨Z1048,Z3927,Z1048,Z1048⟩,Z1626,Z2341⟩,⟨⟨Z533,Z3436,Z533,Z533⟩,⟨Z1202,Z4003,Z1202,Z1202⟩,Z1857,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z679 70),Z3620,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1393,Z4094,Z1393,Z1393⟩,Z2011,Z2701⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z2883 u64 64),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z898,Z3839,Z898,Z898⟩,Z1522,Z2253⟩,⟨⟨(R u65 Z409 65),(R Z3311 u127 127),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1086 70),Z3945,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨Z574,Z3488,Z574,Z574⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4022,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1890,Z2476⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1414,Z4114,Z1414,Z1414⟩,(R u57 Z2070 57),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2926 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z3876,Z951,Z951⟩,(R u63 Z1549 63),Z2281⟩,⟨⟨Z450,Z3333,Z450,Z450⟩,⟨(R u7 Z1122 7),Z3963,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1716 u50 50),Z2387⟩,⟨⟨Z610,Z3522,Z610,Z610⟩,⟨Z1297,Z4042,Z1297,Z1297⟩,(R u70 Z1935 70),(R u114 Z2586 114)⟩,⟨⟨Z760,Z3719,Z760,Z760⟩,⟨(R Z1450 u61 61),Z4135,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u121 Z2107 121),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z2814 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z800 1),Z3763,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1484,(R Z2164 u122 122)⟩,⟨⟨(R u71 Z312 71),(R (R Z3183 u58 58) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z3913,Z1019,Z1019⟩,(R Z1612 u64 64),(R Z2328 u125 125)⟩,⟨⟨Z504,Z3412,Z504,Z504⟩,⟨Z1176,Z3989,Z1176,Z1176⟩,Z1786,(R Z2429 u127 127)⟩,⟨⟨(R u6 Z651 6),Z3598,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4080,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u7 Z1978 7),(R u52 Z2652 52)⟩⟩,⟨⟨⟨Z88,(R Z2853 u127 127),Z88,Z88⟩,⟨Z856,Z3817,Z856,Z856⟩,Z1508,Z2201⟩,⟨⟨(R u1 Z377 1),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z3931,Z1057,Z1057⟩,Z1631,Z2346⟩,⟨⟨(R Z551 u44 44),Z3443,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1212,Z4007,Z1212,Z1212⟩,Z1866,Z2462⟩,⟨⟨(R u7 Z691 7),Z3632,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u91 Z1402 91),Z4099,(R u91 Z1402 91),(R u91 Z1402 91)⟩,Z2025,Z2707⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2893,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z924 u27 27),Z3858,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1528,Z2261⟩,⟨⟨Z421,(R Z3315 u127 127),Z421,Z421⟩,⟨(R u70 Z1095 70),Z3951,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1661,Z2371⟩,⟨⟨Z578,Z3498,Z578,Z578⟩,⟨(R u121 Z1261 121),Z4027,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1901 u69 69),Z2482⟩,⟨⟨(R u71 Z729 71),Z3689,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,Z4119,Z1418,Z1418⟩,(R u57 Z2078 57),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2944 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u52 Z967 52),Z3881,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1562,(R Z2297 u61 61)⟩,⟨⟨Z457,Z3341,Z457,Z457⟩,⟨(R u7 Z1129 7),Z3969,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u114 Z1736 114),(R u63 Z2392 63)⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,⟨Z1312,Z4046,Z1312,Z1312⟩,(R u70 Z1944 70),(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z768,Z3733,Z768,Z768⟩,⟨(R Z1454 u61 61),Z4141,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2124,(R u114 Z2785 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 Z2820 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z808 1),Z3773,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1488,(R Z2169 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3200,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z3917,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1617,Z2332⟩,⟨⟨(R u91 Z512 91),Z3422,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1186,Z3993,Z1186,Z1186⟩,(R Z1796 u100 100),(R Z2434 u127 127)⟩,⟨⟨(R u70 Z664 70),Z3610,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4085,Z1375,Z1375⟩,(R u71 Z1994 71),(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2858 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z875 114),Z3827,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1512,Z2214⟩,⟨⟨(R u1 Z386 1),Z3303,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1067 6),Z3935,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1637,Z2357⟩,⟨⟨Z555,Z3454,Z555,Z555⟩,⟨(R u57 Z1225 57),Z4011,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1876 u5 5),Z2466⟩,⟨⟨(R u7 Z700 7),Z3642,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u91 Z1406 91),(R Z4104 u100 100),(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2035,Z2719⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2901,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u91 Z929 91),Z3862,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1532,(R Z2270 u100 100)⟩,⟨⟨Z433,Z3320,Z433,Z433⟩,⟨(R u70 Z1102 70),(R Z3955 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2377⟩,⟨⟨Z590,Z3505,Z590,Z590⟩,⟨Z1275,Z4032,Z1275,Z1275⟩,(R u6 Z1912 6),Z2486⟩,⟨⟨Z739,Z3707,Z739,Z739⟩,⟨Z1427,Z4124,Z1427,Z1427⟩,Z2086,Z2757⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3097,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z979,Z3899,Z979,Z979⟩,(R u91 Z1571 91),Z2304⟩,⟨⟨Z466,Z3373,Z466,Z466⟩,⟨(R u71 Z1144 71),Z3973,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,(R u63 Z2396 63)⟩,⟨⟨(R Z627 u69 69),Z3566,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1320 u122 122),Z4052,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1950 70),(R u52 Z2597 52)⟩,⟨⟨Z775,Z3741,Z775,Z775⟩,⟨Z1462,Z4145,Z1462,Z1462⟩,(R (R Z2140 u44 44) u58 58),(R u114 Z2790 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470043 ok2470043)
