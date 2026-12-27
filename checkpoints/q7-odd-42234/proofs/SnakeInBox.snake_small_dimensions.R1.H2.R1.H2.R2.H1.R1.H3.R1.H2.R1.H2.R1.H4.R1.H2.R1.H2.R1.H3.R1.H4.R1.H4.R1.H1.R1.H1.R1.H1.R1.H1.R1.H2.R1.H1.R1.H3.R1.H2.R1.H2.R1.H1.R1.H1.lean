import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2472552 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 68727060930605) (lf 548869) (lf 548869)) (node (lf 12013887651) (lf 3309923) (lf 12013887651) (lf 12013887651)) (lf 105015911276715) (lf 12544200348022960848916)) (node (node (lf 647199) (lf 206716306915384) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 12080685108) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405471) (lf 1810525)) (node (node (lf 1237015) (lf 3178765) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 14227767313) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 6241394717) (lf 3408183) (lf 6241394717) (lf 6241394717)) (node (lf 103915996881045) (lf 116561118134336) (lf 103915996881045) (lf 103915996881045)) (lf 13758980293) (lf 9076870068535266394310))) (node (node (node (lf 1597603) (lf 1957999) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3457387) (lf 99517413499043) (lf 99517413499043)) (lf 68723570860085) (lf 52232641372183)) (node (node (lf 663569) (lf 9445854497302006923448) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 15704563818) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421873) (lf 121510733455565)) (node (node (lf 18143619768341) (lf 3227925) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446953) (lf 16912449553) (lf 62126769446953) (lf 62126769446953)) (lf 1035941177349128326) (lf 8634112179769926238370)) (node (node (lf 2214846487) (lf 3408193) (lf 2214846487) (lf 2214846487)) (node (lf 1396149972701069334) (lf 138552693194836) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6375989323) (lf 66528037642281))) (node (node (node (lf 1122439) (lf 131407344877774) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 3506547) (lf 6912548903) (lf 6912548903)) (lf 106115557187741) (lf 8120901657)) (node (node (lf 14161191059) (lf 139104060407996) (lf 14161191059) (lf 14161191059)) (node (lf 4094009387) (lf 12482723847) (lf 4094009387) (lf 4094009387)) (lf 9445602264933327044768) (lf 6376054863)) (node (node (lf 119309428007061) (lf 3244321) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 102265856147496) (lf 3557187619) (lf 3557187619)) (lf 1044949476048404616) (lf 130307497681061)) (node (node (lf 12819095703) (lf 3244363) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119913) (lf 15301738596) (lf 66524279119913) (lf 66524279119913)) (lf 1712209) (lf 61030076801099))) (node (node (node (lf 1286289) (lf 811091) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 3473789) (lf 22542605918217) (lf 22542605918217)) (lf 9298010295745849426076) (lf 12765570287405265141786)) (node (node (lf 83417800140907063963435012) (lf 3195139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 917511) (lf 15906218149) (lf 15906218149)) (lf 15235342531) (lf 6376104025)) (node (node (lf 120407060603027) (lf 3162411) (lf 120407060603027) (lf 120407060603027)) (node (lf 29140480991253) (lf 125356405981236) (lf 29140480991253) (lf 29140480991253)) (lf 129207314800843) (lf 56631493189671)) (node (node (lf 864779649611399312) (lf 3490135) (lf 864779649611399312) (lf 864779649611399312)) (lf 864792845361676440) (lf 102157552558725185994768402) (lf 1071986469458493610)))) (node (node (node (node (lf 286739) (lf 139104127639781) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3457381) (lf 29139809902627) (lf 29139809902627)) (lf 855787295844221098) (lf 121510599237829)) (node (node (lf 1695889) (lf 141303956299993) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 12885991488) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015844126878) (lf 51133398294605)) (node (node (lf 47830836387863) (lf 3293453) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 14630469649) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 10805813403) (lf 3522871) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 126456722931776) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832771277) (lf 9076870068535266164902))) (node (node (node (lf 172037) (lf 62129856897103) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 3309935) (lf 125905692598437) (lf 125905692598437)) (lf 35738221977629) (lf 12617996333166656798742)) (node (node (lf 1712273) (lf 208915598770268) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 16644087928) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744817) (lf 139103053766813)) (node (node (lf 84628054252200188107210772) (lf 3211543) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91882494649641645356941328) (lf 102264782405656) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14564335815) (lf 59930162520133)) (node (node (lf 4228112411) (lf 3547567) (lf 4228112411) (lf 4228112411)) (node (lf 3825639449) (lf 15704342614) (lf 3825639449) (lf 3825639449)) (lf 7449862223) (lf 128108608659625))) (node (node (node (lf 1122313) (lf 62129856946281) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 3408249) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 139100906021045) (lf 16711884953)) (node (node (lf 12013756563) (lf 901182) (lf 12013756563) (lf 12013756563)) (node (lf 7315267629) (lf 14227767303) (lf 7315267629) (lf 7315267629)) (lf 5570601027) (lf 778271)) (node (node (lf 7969822186296669536392) (lf 3178789) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 417811) (lf 119858042454056) (lf 417811) (lf 417811)) (lf 1663051) (lf 128108474179749)) (node (node (lf 1318945) (lf 3342673) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 15435956326) (lf 66524816023577) (lf 66524816023577)) (lf 14027448525) (lf 13355938164705535279146))) (node (node (node (lf 1417349) (lf 2023651) (lf 1417349) (lf 1417349)) (node (lf 89464347826477860678582280) (lf 57349) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 4362592315) (lf 121510733439179)) (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 16912449543) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 6376071201)) (node (node (lf 120409073901723) (lf 3309867) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782372) (lf 136351522422836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 13208337187768711561254)) (node (node (lf 3422855203) (lf 3440987) (lf 3422855203) (lf 3422855203)) (lf 1531963) (lf 14698569923) (lf 62129722712165)))) (node (node (node (node (lf 1204357) (lf 139104127639725) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3408231) (lf 55528357437477) (lf 55528357437477)) (lf 855786745484361882) (lf 990910679573217476)) (node (node (lf 1433759) (lf 141303956185305) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 1089622) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356260897) (lf 6241820749)) (node (node (lf 5838725143) (lf 3244303) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 15435874321) (lf 16040583343) (lf 16040583343)) (lf 56630687883331) (lf 15772459235)) (node (node (lf 10805813397) (lf 3522875) (lf 10805813397) (lf 10805813397)) (node (lf 4228276263) (lf 138551351017536) (lf 4228276263) (lf 4228276263)) (lf 15906611405) (lf 66527500755045))) (node (node (node (lf 1220741) (lf 7449960551) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 3441009) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 68723570810925) (lf 66526426882133)) (node (node (lf 3422724115) (lf 1711436585126035516) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 1105937) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197728433) (lf 995415378645057692)) (node (node (lf 88520954929301) (lf 3490073) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751766697) (lf 119856968712216) (lf 106114751766697) (lf 106114751766697)) (lf 14564253833) (lf 59930162274341)) (node (node (lf 6375858207) (lf 3293509) (lf 6375858207) (lf 6375858207)) (node (lf 8120705081) (lf 125358956118106) (lf 8120705081) (lf 8120705081)) (lf 16040730831) (lf 16712016101))) (node (node (node (lf 6198790635083801870468) (lf 62129856913457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 3506553) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138589) (lf 52233044189211)) (node (node (lf 29138736029715) (lf 7382745150) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 14630469639) (lf 11879686315) (lf 11879686315)) (lf 6644359235) (lf 6376087583)) (node (node (lf 50031738724379) (lf 3211559) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 11275206696) (lf 12148170915) (lf 12148170915)) (lf 113813212455107) (lf 1044961022799544484)) (node (node (lf 4362346525) (lf 3424597) (lf 4362346525) (lf 4362346525)) (node (lf 136902151184565) (lf 136355146301546) (lf 136902151184565) (lf 136902151184565)) (lf 6107603027) (lf 131407546245291))) (node (node (node (lf 1679533) (lf 1859763) (lf 1679533) (lf 1679533)) (node (lf 92919941079177) (lf 1187845) (lf 92919941079177) (lf 92919941079177)) (lf 4362592303) (lf 122610245066907)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 11274616849) (lf 3154468903) (lf 3154468903)) (lf 55531042086981) (lf 1585318752055656480)) (node (node (lf 981886983818403986) (lf 3309873) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608667668) (lf 12482953274) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 131407277777063)) (node (node (lf 6644129827) (lf 3375457) (lf 6644129827) (lf 6644129827)) (lf 11584834534455804051482) (lf 48933972369429) (lf 59930565189709)))) (node (node (node (node (lf 1335431) (lf 1135037413930598572) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3178857) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738222026781) (lf 990910679573102740)) (node (node (lf 1187857) (lf 1153058410315186392) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 15301910628) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779568160) (lf 8389369885)) (node (node (lf 83573018345606) (lf 3391763) (lf 83573018345606) (lf 83573018345606)) (node (lf 62125695688745) (lf 917521) (lf 62125695688745) (lf 62125695688745)) (lf 13893165251) (lf 15504007363)) (node (node (lf 14832345237) (lf 3277117) (lf 14832345237) (lf 14832345237)) (node (lf 1396149973103820838) (lf 126458065109076) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 5436465223) (lf 66527500754985))) (node (node (node (lf 73735) (lf 7449927727) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3359091) (lf 1368103) (lf 1368103)) (lf 95509714830349899919687708) (lf 66526426882073)) (node (node (lf 82814444134824463330082835) (lf 139104127525053) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 11274616839) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7121298999747529801888) (lf 1826911)) (node (node (lf 119309428007063) (lf 3244315) (lf 119309428007063) (lf 119309428007063)) (node (lf 864788446778294416) (lf 10201464856) (lf 864788446778294416) (lf 864788446778294416)) (lf 15637979273) (lf 13134568224772871192612)) (node (node (lf 14966595743) (lf 3227975) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542185) (lf 136354072559706) (lf 35737953542185) (lf 35737953542185)) (lf 14966972615) (lf 1117020816129425576))) (node (node (node (lf 368669) (lf 111225344864161882050265136) (lf 368669) (lf 368669)) (node (lf 1035923583082487942) (lf 3375485) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 139100905971885) (lf 12765570287955625001034)) (node (node (lf 29139004497941) (lf 17249042624) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15435874311) (lf 11879686309) (lf 11879686309)) (lf 14161584323) (lf 122610177917086)) (node (node (lf 87421711769747) (lf 3408169) (lf 87421711769747) (lf 87421711769747)) (node (lf 837768498751226002) (lf 105565196386356) (lf 837768498751226002) (lf 837768498751226002)) (lf 129206375243971) (lf 61029942616135)) (node (node (lf 106113677910169) (lf 3359063) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288604825) (lf 138555109113976) (lf 106115288604825) (lf 106115288604825)) (lf 5839151171) (lf 131407411765419))) (node (node (node (lf 647185) (lf 16645021926) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 10201636888) (lf 128104984289447) (lf 128104984289447)) (lf 4228341791) (lf 999920078253867162)) (node (node (lf 6641530511650192507012) (lf 3178761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 12482723857) (lf 7449468967) (lf 7449468967)) (lf 14295802051) (lf 1859683)) (node (node (lf 4093878299) (lf 3473717) (lf 4093878299) (lf 4093878299)) (node (lf 103915996995733) (lf 128655343566906) (lf 103915996995733) (lf 103915996995733)) (lf 6241755205) (lf 135805726941383)) (node (node (lf 12013838499) (lf 3490145) (lf 12013838499) (lf 12013838499)) (lf 105016045559963) (lf 51132995510293) (lf 68727060930661))))) (node (node (node (node (node (lf 155655) (lf 68726792429645) (lf 155655) (lf 155655)) (node (lf 15235113123) (lf 3375461) (lf 15235113123) (lf 15235113123)) (lf 105015911276699) (lf 12544200349672429617172)) (node (node (lf 9961593105864873607174) (lf 1693419987324829752) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168319113) (lf 12482723845) (lf 101716168319113) (lf 101716168319113)) (lf 105565935583406) (lf 6241869909)) (node (node (lf 1677910035) (lf 3195149) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 14228267092) (lf 12819243183) (lf 12819243183)) (lf 14295867589) (lf 7181492323)) (node (node (lf 4093878293) (lf 3424567) (lf 4093878293) (lf 4093878293)) (node (lf 846777897163571364) (lf 12885606464) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832738507) (lf 9076870068535266394278))) (node (node (node (lf 873787397950718084) (lf 62129856929895) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3309933) (lf 125905692565667) (lf 125905692565667)) (lf 68723570860077) (lf 12617996333166656897094)) (node (node (lf 1187977) (lf 1153058409375531192) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 917509) (lf 102815948431523) (lf 102815948431523)) (lf 141300197744829) (lf 139103053766869)) (node (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (node (lf 91880723694654925561987088) (lf 16912621692) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 14564253893) (lf 1876069)) (node (node (lf 4228128799) (lf 3440961) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 14630469718) (lf 1515577) (lf 1515577)) (lf 7449731147) (lf 13282196222757368004648))) (node (node (node (lf 1237127) (lf 131407344877742) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 3539315) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472891) (lf 16711885013)) (node (node (lf 10403111059) (lf 1153060608667254972) (lf 10403111059) (lf 10403111059)) (node (lf 7315234859) (lf 12483354682) (lf 7315234859) (lf 7315234859)) (lf 9445602263833815416992) (lf 778327)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 105564391079976) (lf 3557187603) (lf 3557187603)) (lf 1044953874094915720) (lf 125909316706469)) (node (node (lf 14966579351) (lf 3293515) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 7583965263) (lf 61030076801067))) (node (node (node (lf 1417361) (lf 811059) (lf 1417361) (lf 1417361)) (node (lf 89462576903014139050622984) (lf 3506557) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298023808193998979228) (lf 122610379350227)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 1106032) (lf 15906349229) (lf 15906349229)) (lf 14161633475) (lf 6376104017)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286629) (lf 126455917625396) (lf 33538930286629) (lf 33538930286629)) (lf 129207314768067) (lf 61029808136231)) (node (node (lf 1335331) (lf 3539287) (lf 1335331) (lf 1335331)) (lf 1116998273120764072) (lf 14698586323) (lf 1062978719843958954)))) (node (node (node (node (lf 548883) (lf 130307900350669) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3506533) (lf 55528088969251) (lf 55528088969251)) (lf 855787295844221082) (lf 121510599237781)) (node (node (lf 1302663) (lf 141303956299961) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 14227767301) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 68725718605909)) (node (node (lf 5838675991) (lf 3326221) (lf 5838675991) (lf 5838675991)) (node (lf 16040452267) (lf 14630920282) (lf 16040452267) (lf 16040452267)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 10537361557) (lf 3359035) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 128655746220096) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906513101) (lf 9076870067985174806694))) (node (node (node (lf 303109) (lf 62129856897071) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 3342703) (lf 125906229469349) (lf 125906229469349)) (lf 68723839311925) (lf 12617996332616565440534)) (node (node (lf 1204243) (lf 208915598770236) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 16912449541) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744801) (lf 139103053717709)) (node (node (lf 84628054252196339615170568) (lf 3227927) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 97318524526761) (lf 105563317338136) (lf 97318524526761) (lf 97318524526761)) (lf 15638077639) (lf 59930162520101)) (node (node (lf 6375596059) (lf 3178821) (lf 6375596059) (lf 6375596059)) (node (lf 8120639541) (lf 917590) (lf 8120639541) (lf 8120639541)) (lf 14027448523) (lf 16712016103))) (node (node (node (lf 9739988966106397196292) (lf 62129856946257) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218610196643) (lf 3424633) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021037) (lf 136354006204568)) (node (node (lf 14161240211) (lf 770110) (lf 14161240211) (lf 14161240211)) (node (lf 4094009381) (lf 14228185172) (lf 4094009381) (lf 4094009381)) (lf 6644342851) (lf 6376087639)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840803) (lf 125355600674856) (lf 3959840803) (lf 3959840803)) (lf 58829979607107) (lf 130307497435301)) (node (node (lf 2214846489) (lf 3227987) (lf 2214846489) (lf 2214846489)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 114912791199888) (lf 13355929156955920744490))) (node (node (node (lf 1679493) (lf 2023635) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678565896) (lf 1105925) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 4362592303) (lf 121510733439131)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 16912539772) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 6376005665)) (node (node (lf 120409073868947) (lf 3359023) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608782356) (lf 138550545711156) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 13208364209916567142438)) (node (node (lf 6644080675) (lf 3490139) (lf 6644080675) (lf 6644080675)) (lf 34638576115755) (lf 14698569875) (lf 68727060930667)))) (node (node (node (node (lf 1335429) (lf 139104127590605) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3424615) (lf 55528894308389) (lf 55528894308389)) (lf 1548349) (lf 990910679573217428)) (node (node (lf 1695903) (lf 141303956185273) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 14630469637) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356228129) (lf 8389369941)) (node (node (lf 84023517438318590189256710) (lf 3260687) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 15436226662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687948871) (lf 15369789635)) (node (node (lf 12684894365) (lf 3178813) (lf 12684894365) (lf 12684894365)) (node (lf 4228276247) (lf 14227783764) (lf 4228276247) (lf 4228276247)) (lf 8707854109071898132676) (lf 57731273498665))) (node (node (node (lf 1351813) (lf 7449960527) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 3457393) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 68723570810909) (lf 48934106603545)) (node (node (lf 1812127763) (lf 141304224653533) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 1187975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728417) (lf 1135028616763703452)) (node (node (lf 101715094462613) (lf 3522841) (lf 101715094462613) (lf 101715094462613)) (node (lf 797232803100295312) (lf 125354526933016) (lf 797232803100295312) (lf 797232803100295312)) (lf 15638077637) (lf 13134568226422340206660)) (node (node (lf 10805829787) (lf 3342661) (lf 10805829787) (lf 10805829787)) (node (lf 3825541145) (lf 126458467762266) (lf 3825541145) (lf 3825541145)) (lf 13893198023) (lf 136904835899561))) (node (node (node (lf 237585) (lf 62129856716849) (lf 237585) (lf 237585)) (node (lf 783718705347707014) (lf 3539321) (lf 783718705347707014) (lf 783718705347707014)) (lf 139101174472885) (lf 51133398278219)) (node (node (lf 46730922074131) (lf 141304224751809) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 14630838362) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 6376054863)) (node (node (lf 50031738707987) (lf 3227943) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170899) (lf 136350717116456) (lf 12148170899) (lf 12148170899)) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 4362346521) (lf 3473749) (lf 4362346521) (lf 4362346521)) (node (lf 101716973658265) (lf 138554169589866) (lf 101716973658265) (lf 101716973658265)) (lf 5704933443) (lf 130307900334251))) (node (node (node (lf 918828892453732484) (lf 1728691) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104447402149) (lf 1089553) (lf 128104447402149) (lf 128104447402149)) (lf 4362592287) (lf 122610245001371)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 11275477032) (lf 4228243499) (lf 4228243499)) (lf 11953868503918561476612) (lf 1585318752055590944)) (node (node (lf 1286173) (lf 3375413) (lf 1286173) (lf 1286173)) (node (lf 101716973740197) (lf 119859250413626) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 135805324288167)) (node (node (lf 87650737709102135901454371) (lf 3408225) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11584825526706189451290) (lf 51132995624981) (lf 59930565189677)))) (node (node (node (node (lf 1597575) (lf 1067481769849749676) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3359083) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311931) (lf 52232641470535)) (node (node (lf 139273) (lf 1153058410315186360) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 15435874309) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238511067168) (lf 68725718556749)) (node (node (lf 86871620378758) (lf 3522835) (lf 86871620378758) (lf 86871620378758)) (node (lf 62126769446959) (lf 1187952) (lf 62126769446959) (lf 62126769446959)) (lf 15503777987) (lf 15504007331)) (node (node (lf 14832607389) (lf 3309885) (lf 14832607389) (lf 14832607389)) (node (lf 1396149973103820822) (lf 128657088397396) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 6376005711) (lf 66528037642341))) (node (node (node (lf 188423) (lf 110620845065368920025317422) (lf 188423) (lf 188423)) (node (lf 2751782947) (lf 3391859) (lf 2751782947) (lf 2751782947)) (lf 95509714830349899919622172) (lf 8120901717)) (node (node (lf 10134659219) (lf 140754468831452) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 11275395112) (lf 1417261) (lf 1417261)) (lf 9445602264933595545776) (lf 6376087639)) (node (node (lf 101715631349909) (lf 3277083) (lf 101715631349909) (lf 101715631349909)) (node (lf 1466419) (lf 136349643374616) (lf 1466419) (lf 1466419)) (lf 15638143185) (lf 13134568226422339960868)) (node (node (lf 10671579287) (lf 3342663) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542169) (lf 138553095848026) (lf 35737953542169) (lf 35737953542169)) (lf 16040714439) (lf 1925227))) (node (node (node (lf 630813) (lf 13577312605488510795824) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 3391869) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 139100905971869) (lf 12765570287955625000986)) (node (node (lf 46731190542357) (lf 17249009856) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 15436144742) (lf 12685025453) (lf 12685025453)) (lf 15235326147) (lf 14967062686)) (node (node (lf 102815008792731) (lf 3424553) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 116560312827956) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 61029942616103)) (node (node (lf 106113677893785) (lf 3408215) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 5839151123) (lf 129207851638955))) (node (node (node (lf 253959) (lf 2039929) (lf 253959) (lf 253959)) (node (lf 128105521160359) (lf 11274616837) (lf 128105521160359) (lf 128105521160359)) (lf 516143) (lf 999920078253801626)) (node (node (lf 7822122132367603810436) (lf 3211529) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 12483436602) (lf 7449600047) (lf 7449600047)) (lf 15369543875) (lf 6913040483)) (node (node (lf 6241361947) (lf 3506485) (lf 6241361947) (lf 6241361947)) (node (lf 99517816152213) (lf 12483166266) (lf 99517816152213) (lf 99517816152213)) (lf 7315497029) (lf 135805726941351)) (node (node (lf 15235063971) (lf 3514795) (lf 15235063971) (lf 15235063971)) (lf 103916399648939) (lf 12544200349672429731908) (lf 62129722662989))))) (node (node (node (node (node (lf 286727) (lf 68726792429613) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 3391845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105015911211163) (lf 119311307530389)) (node (node (lf 1302673) (lf 1693419987324829752) (lf 1302673) (lf 1302673)) (node (lf 128105521160357) (lf 12483338298) (lf 128105521160357) (lf 128105521160357)) (lf 105565935583390) (lf 8389369947)) (node (node (lf 47830433718291) (lf 3244301) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 704529) (lf 16040468655) (lf 16040468655)) (lf 15369609413) (lf 6913024067)) (node (node (lf 6241361941) (lf 3473719) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571348) (lf 119859653066816) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480331) (lf 8781695141208057757862))) (node (node (node (lf 1089541) (lf 7584211051) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 3342701) (lf 125906229436579) (lf 125906229436579)) (lf 68723570860061) (lf 12617996333166656897046)) (node (node (lf 1319057) (lf 2072701) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 1089648) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 121510733455517)) (node (node (lf 18143619768329) (lf 3326229) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494582086001678942224) (lf 92369177608216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15637995717) (lf 57731139264581)) (node (node (lf 6375612447) (lf 3473729) (lf 6375612447) (lf 6375612447)) (node (lf 4362543157) (lf 15301640278) (lf 4362543157) (lf 4362543157)) (lf 6375989319) (lf 136904835916005))) (node (node (node (lf 1368199) (lf 131407344681134) (lf 1368199) (lf 1368199)) (node (lf 6912532515) (lf 3252619) (lf 6912532515) (lf 6912532515)) (lf 103916399665325) (lf 14564368537)) (node (node (lf 12013723795) (lf 7449862207) (lf 12013723795) (lf 12013723795)) (node (lf 3288703013) (lf 12885426183) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 6376054815)) (node (node (lf 7969714099905612644488) (lf 3326241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483379) (lf 116559507521576) (lf 483379) (lf 483379)) (lf 1044953874766020744) (lf 130307766132933)) (node (node (lf 14966841503) (lf 3342667) (lf 14966841503) (lf 14966841503)) (node (lf 35737953443865) (lf 138553766936676) (lf 35737953443865) (lf 35737953443865)) (lf 7583965261) (lf 13355938164705535475786))) (node (node (node (lf 1679505) (lf 679987) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582308) (lf 3539325) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1564735) (lf 122610379350219)) (node (node (lf 86321931657363) (lf 3227907) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 16643981319) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235375299) (lf 6376103969)) (node (node (lf 102815008776339) (lf 3244331) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286613) (lf 128654940913716) (lf 33538930286613) (lf 33538930286613)) (lf 981897982156300482) (lf 13208364209916567371846)) (node (node (lf 2617548835) (lf 3359067) (lf 2617548835) (lf 2617548835)) (lf 1116994424494424216) (lf 14295916739) (lf 1071985919098699946)))) (node (node (node (node (lf 548899) (lf 130307900350637) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3539301) (lf 55528894275619) (lf 55528894275619)) (lf 855787295844155546) (lf 119311307415701)) (node (node (lf 1433735) (lf 136905775456441) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 14228168788) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260921) (lf 68725718605901)) (node (node (lf 47830836371475) (lf 3162383) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226791) (lf 15301640209) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 106993846205060452603936802)) (node (node (lf 12684861595) (lf 3391803) (lf 12684861595) (lf 12684861595)) (node (lf 4228325415) (lf 12885819456) (lf 4228325415) (lf 4228325415)) (lf 14832738501) (lf 1908841))) (node (node (node (lf 565253) (lf 7584211023) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 3375473) (lf 125906229502117) (lf 125906229502117)) (lf 68723839311917) (lf 1777753)) (node (node (lf 1543675923) (lf 208915598639164) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 16912523388) (lf 129205167055019) (lf 129205167055019)) (lf 141300197728441) (lf 139103053717661)) (node (node (lf 84628054252200188107210760) (lf 3375385) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783085) (lf 116558433779736) (lf 106114751783085) (lf 106114751783085)) (lf 14027382921) (lf 55531981545509)) (node (node (lf 4228112407) (lf 3195205) (lf 4228112407) (lf 4228112407)) (node (lf 4362543145) (lf 16643981398) (lf 4362543145) (lf 4362543145)) (lf 14027448519) (lf 136904835915945))) (node (node (node (lf 9740061023700435124228) (lf 62129856946225) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 3449251) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021021) (lf 1794139)) (node (node (lf 7748434236364146507923) (lf 7382745150) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 704519) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840787) (lf 126455112319016) (lf 3959840787) (lf 3959840787)) (lf 12175256455500821782594) (lf 1062977070778040516)) (node (node (lf 4362346527) (lf 3375445) (lf 4362346527) (lf 4362346527)) (node (lf 106115288703145) (lf 138553901154406) (lf 106115288703145) (lf 106115288703145)) (lf 1728595) (lf 13355938164155175485482))) (node (node (node (lf 1417373) (lf 2023603) (lf 1417373) (lf 1417373)) (node (lf 97318121824421) (lf 1089543) (lf 97318121824421) (lf 97318121824421)) (lf 4362592287) (lf 121510733373595)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 10200743953) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 6241787937)) (node (node (lf 837756402579759250) (lf 3178801) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363446580124630417428) (lf 105565599039546) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 13208364209366475784230)) (node (node (lf 2886000675) (lf 3178845) (lf 2886000675) (lf 2886000675)) (lf 34638576115739) (lf 981901281160872082) (lf 62129722712109)))) (node (node (node (node (lf 1597573) (lf 139104127590573) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3457383) (lf 55528894341157) (lf 55528894341157)) (lf 35738222026805) (lf 972894631594852500)) (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (lf 35738356162593) (lf 6241820701)) (node (node (lf 87421443301523) (lf 3293455) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 15704342545) (lf 1450033) (lf 1450033)) (lf 12027664488512300269574) (lf 15369789603)) (node (node (lf 14832378013) (lf 3195197) (lf 14832378013) (lf 14832378013)) (node (lf 4228177943) (lf 119860995244116) (lf 4228177943) (lf 4228177943)) (lf 1695823) (lf 66528037642343))) (node (node (node (lf 1613957) (lf 7449960495) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 3482023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 95507501207548606221221916) (lf 8120901719)) (node (node (lf 5570224147) (lf 141304224653501) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 10200743943) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197695649) (lf 1135028616763637916)) (node (node (lf 119307280507029) (lf 3162395) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912544912) (lf 126454038577176) (lf 864788446912544912) (lf 864788446912544912)) (lf 15638143173) (lf 13134568226422340206628)) (node (node (lf 10805829783) (lf 3162439) (lf 10805829783) (lf 10805829783)) (node (lf 8120639529) (lf 128657491050586) (lf 8120639529) (lf 8120639529)) (lf 14966972619) (lf 15638241449))) (node (node (node (lf 368657) (lf 13577312605488510992464) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 3187075) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 139101174472877) (lf 51133398278171)) (node (node (lf 46731190509587) (lf 17249042680) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 15301640199) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 6376054815)) (node (node (lf 10404224882845128286226) (lf 3309863) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12550824099) (lf 138549740404776) (lf 12550824099) (lf 12550824099)) (lf 129206509478091) (lf 1062977070777794724)) (node (node (lf 87045020344130017658339344) (lf 3490133) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280873) (lf 16643981424) (lf 136901614280873) (lf 136901614280873)) (lf 5704933395) (lf 130307900137643))) (node (node (node (lf 253969) (lf 135255098540210) (lf 253969) (lf 253969)) (node (lf 101716705222823) (lf 1187973) (lf 101716705222823) (lf 101716705222823)) (lf 516155) (lf 120410684874907)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 12080021521) (lf 7449468971) (lf 7449468971)) (lf 11953940561512599404548) (lf 1585318751787155488)) (node (node (lf 2214830107) (lf 3391797) (lf 2214830107) (lf 2214830107)) (node (lf 101716973740181) (lf 125356808634426) (lf 101716973740181) (lf 101716973740181)) (lf 6241787981) (lf 131407143526599)) (node (node (lf 11208532131) (lf 3440993) (lf 11208532131) (lf 11208532131)) (lf 11584834533905444192282) (lf 46734814781461) (lf 68726792478797)))) (node (node (node (node (lf 1335443) (lf 1135037413930401964) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3391851) (lf 99517145063587) (lf 99517145063587)) (lf 33539064504365) (lf 52232641470487)) (node (node (lf 270353) (lf 1153058410315055288) (lf 270353) (lf 270353)) (node (lf 10994736881380318609451) (lf 15436128358) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208974138999439392) (lf 68725718556701)) (node (node (lf 86871553228934) (lf 3178773) (lf 86871553228934) (lf 86871553228934)) (node (lf 62125695672361) (lf 16643981329) (lf 62125695672361) (lf 62125695672361)) (lf 15503843527) (lf 15772442819)) (node (node (lf 8117414157133615939732) (lf 3350935) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1396146674166186006) (lf 14227996756) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 7449747535) (lf 62129454227497))) (node (node (node (lf 319495) (lf 131407411994831) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3424627) (lf 56627600613411) (lf 56627600613411)) (lf 106115557187765) (lf 5973385241)) (node (node (lf 10403094675) (lf 140754468831420) (lf 10403094675) (lf 10403094675)) (node (lf 3288703019) (lf 12080021511) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595545760) (lf 778331)) (node (node (lf 119307817394325) (lf 3178785) (lf 119307817394325) (lf 119307817394325)) (node (lf 434227) (lf 138548666662936) (lf 434227) (lf 434227)) (lf 1044953874766020804) (lf 130307766132963)) (node (node (lf 12819095707) (lf 3162443) (lf 12819095707) (lf 12819095707)) (node (lf 66524816023605) (lf 126459138850916) (lf 66524816023605) (lf 66524816023605)) (lf 16040845519) (lf 61030211084331))) (node (node (node (lf 630829) (lf 13577312605488242360368) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 3416479) (lf 1384489) (lf 1384489)) (lf 7084401006900703232156) (lf 12765570287955624935450)) (node (node (lf 46732801155093) (lf 3162371) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 122610177917086)) (node (node (lf 120407194837147) (lf 3457321) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 12080300084) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 61029808365639)) (node (node (lf 725166411895472272) (lf 3424599) (lf 725166411895472272) (lf 725166411895472272)) (lf 136902151184537) (lf 6107586627) (lf 1071986469458690250))) (node (node (node (lf 385031) (lf 206716307046488) (lf 385031) (lf 385031)) (node (lf 101716705222821) (lf 11275378728) (lf 101716705222821) (lf 101716705222821)) (lf 516127) (lf 990912328639266970)) (node (node (lf 7822230218758660702340) (lf 3227913) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 91277957943850287122169894) (lf 12885426193) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 2214830101) (lf 3522869) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447589) (lf 136351925076026) (lf 103916265447589) (lf 103916265447589)) (lf 7315628109) (lf 131407143297191)) (node (node (lf 11476983971) (lf 3539297) (lf 11476983971) (lf 11476983971)) (lf 103916399648923) (lf 12544200349672429731860) (lf 62129722662957))))) (node (node (node (node (node (lf 548871) (lf 110016382146554406048989228) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 3424613) (lf 1351717) (lf 1351717)) (lf 102816351084699) (lf 121510330785941)) (node (node (lf 1433745) (lf 141303956300009) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 12885426181) (lf 128105521225897) (lf 128105521225897)) (lf 105565935485086) (lf 6241869853)) (node (node (lf 2080579607) (lf 3260685) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 1187926) (lf 11745452199) (lf 11745452199)) (lf 15369674949) (lf 6913024035)) (node (node (lf 6241624093) (lf 3506487) (lf 6241624093) (lf 6241624093)) (node (lf 828761849185206420) (lf 125357211287616) (lf 828761849185206420) (lf 828761849185206420)) (lf 14027432133) (lf 9076843046387410583718))) (node (node (node (lf 73733) (lf 7584211047) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 3285391) (lf 99517413531813) (lf 99517413531813)) (lf 35738221977645) (lf 12617969311018801217558)) (node (node (lf 1450129) (lf 68726792364093) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 16643981317) (lf 129205167038635) (lf 129205167038635)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 18143619751945) (lf 3162391) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645491191824) (lf 98966247473176) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 13356277897) (lf 57731139264549)) (node (node (lf 2080595991) (lf 3522881) (lf 2080595991) (lf 2080595991)) (node (lf 3825639465) (lf 15435874390) (lf 3825639465) (lf 3825639465)) (lf 7449731143) (lf 15638257893))) (node (node (node (lf 1630343) (lf 131407076245678) (lf 1630343) (lf 1630343)) (node (lf 6912598055) (lf 3375481) (lf 6912598055) (lf 6912598055)) (lf 103916399665309) (lf 136903762026649)) (node (node (lf 14161207443) (lf 901214) (lf 14161207443) (lf 14161207443)) (node (lf 4094042157) (lf 12886007872) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 778319)) (node (node (lf 7969822190145161576596) (lf 3522851) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417827) (lf 11274993704) (lf 417827) (lf 417827)) (lf 1044953874766004360) (lf 130307766132901)) (node (node (lf 8191210140627843104918) (lf 3178833) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023593) (lf 128658296356966) (lf 66524816023593) (lf 66524816023593)) (lf 12396716465226540220432) (lf 13355938164705535475754))) (node (node (node (lf 1286277) (lf 203416228479026) (lf 1286277) (lf 1286277)) (node (lf 89464347826474012186542088) (lf 3383707) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 4362592315) (lf 122610379350171)) (node (node (lf 99516071190675) (lf 3260675) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (lf 8338874188302428700867) (lf 6376071249)) (node (node (lf 120407194820755) (lf 3260715) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538661720085) (lf 12080513076) (lf 33538661720085) (lf 33538661720085)) (lf 1053955576194228418) (lf 13208364209916567371814)) (node (node (lf 2885984291) (lf 3391835) (lf 2885984291) (lf 2885984291)) (lf 1116998273120665752) (lf 14295916691) (lf 1941613)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127639757) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3359079) (lf 29140078370853) (lf 29140078370853)) (lf 846779546229620890) (lf 121510330671253)) (node (node (lf 1695879) (lf 136905775325369) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 704517) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356260913) (lf 68725718605853)) (node (node (lf 5838659603) (lf 3211535) (lf 5838659603) (lf 5838659603)) (node (lf 16040452263) (lf 15302008932) (lf 16040452263) (lf 16040452263)) (lf 47834057990211) (lf 15504023779)) (node (node (lf 14832345243) (lf 3440955) (lf 14832345243) (lf 14832345243)) (node (lf 4228325399) (lf 136352327729216) (lf 4228325399) (lf 4228325399)) (lf 15906480325) (lf 62129454243941))) (node (node (node (lf 1122437) (lf 7584210991) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 3408241) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 68723839311901) (lf 5973401685)) (node (node (lf 1812111379) (lf 1711436585126035516) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 1187847) (lf 129205167022243) (lf 129205167022243)) (lf 106115557105825) (lf 1135028616763703500)) (node (node (lf 84628054252200188107194376) (lf 3424537) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783081) (lf 10201251864) (lf 106114751783081) (lf 106114751783081)) (lf 15638143175) (lf 57731139018789)) (node (node (lf 6375596055) (lf 3227973) (lf 6375596055) (lf 6375596055)) (node (lf 4362543129) (lf 16912449622) (lf 4362543129) (lf 4362543129)) (lf 14966989007) (lf 15638257833))) (node (node (node (lf 11342651529) (lf 62129856913489) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 3473785) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138605) (lf 52233044189259)) (node (node (lf 1220629) (lf 7382745150) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 1106006) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 6376087631)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 12550840499) (lf 128654135607336) (lf 12550840499) (lf 12550840499)) (lf 12175328513094859710530) (lf 1062977070778040484)) (node (node (lf 2214830105) (lf 3391829) (lf 2214830105) (lf 2214830105)) (node (lf 106115288703129) (lf 15704391786) (lf 106115288703129) (lf 106115288703129)) (lf 5839167571) (lf 131407546245323))) (node (node (node (lf 1679517) (lf 1859795) (lf 1679517) (lf 1679517)) (node (lf 101716168335525) (lf 1106053) (lf 101716168335525) (lf 101716168335525)) (lf 532543) (lf 122610245066955)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 10201735192) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 1585318752055656528)) (node (node (lf 981871590655615122) (lf 3211569) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464594523139899412) (lf 116560715481146) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 135805726957799)) (node (node (lf 3422871587) (lf 3318163) (lf 3422871587) (lf 3422871587)) (lf 11584834534455804051498) (lf 1744981) (lf 68726792478821)))) (node (node (node (node (lf 1204359) (lf 1135037413930598604) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3539303) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222026797) (lf 990909030104334484)) (node (node (lf 927837191354318982) (lf 136904835801273) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 15301640197) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 8389369933)) (node (node (lf 711652314142883974) (lf 3326223) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416622121) (lf 15704662122) (lf 35737416622121) (lf 35737416622121)) (lf 12027736546106338197510) (lf 15772475619)) (node (node (lf 12684861589) (lf 3244349) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579666500304918) (lf 125358553464916) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 5436465227) (lf 62129454243881))) (node (node (node (lf 1105927) (lf 7449927759) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 3539313) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 95509714830349899919687724) (lf 5973401625)) (node (node (lf 5570256915) (lf 141304224522429) (lf 5570256915) (lf 5570256915)) (node (lf 1053944578930204834) (lf 10201653272) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197630113) (lf 1135028616360984732)) (node (node (lf 119307817394327) (lf 3195163) (lf 119307817394327) (lf 119307817394327)) (node (lf 864788446912512144) (lf 128653061865496) (lf 864788446912512144) (lf 864788446912512144)) (lf 14564237449) (lf 13134550210374361710628)) (node (node (lf 12819112095) (lf 3211591) (lf 12819112095) (lf 12819112095)) (node (lf 8120639513) (lf 14630649946) (lf 8120639513) (lf 8120639513)) (lf 16040714443) (lf 16712016041))) (node (node (node (lf 630801) (lf 13577312605488510992432) (lf 630801) (lf 630801)) (node (lf 1035920284480454790) (lf 3219847) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 139101174472861) (lf 52232909905995)) (node (node (lf 46732801122323) (lf 141304157634752) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 15301927012) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 14967062734)) (node (node (lf 10404368998033204142098) (lf 3375401) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824083) (lf 102266661453876) (lf 12550824083) (lf 12550824083)) (lf 120410282221763) (lf 1892455)) (node (node (lf 106113677910173) (lf 3539285) (lf 106113677910173) (lf 106113677910173)) (node (lf 136901614280857) (lf 16912449648) (lf 136901614280857) (lf 136901614280857)) (lf 6107619411) (lf 131407411962027))) (node (node (node (lf 385041) (lf 16712130791) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 10200743941) (lf 97318121824393) (lf 97318121824393)) (lf 4228341807) (lf 999920078253867210)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 12080783412) (lf 4228243495) (lf 4228243495)) (lf 13758931139) (lf 1585317652275527712)) (node (node (lf 1946378261) (lf 3424565) (lf 1946378261) (lf 1946378261)) (node (lf 103915996995749) (lf 126456320278586) (lf 103915996995749) (lf 103915996995749)) (lf 7315529805) (lf 127008828350631)) (node (node (lf 11476967587) (lf 3473761) (lf 11476967587) (lf 11476967587)) (lf 105016045559987) (lf 51133264076821) (lf 68726792478765)))) (node (node (node (node (lf 1597587) (lf 1135037413527748780) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3441003) (lf 125905424130211) (lf 125905424130211)) (lf 33539064504349) (lf 47834326425623)) (node (node (lf 401425) (lf 1121531562716496056) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 15704342533) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421881) (lf 105181121517887267174711324)) (node (node (lf 1253401) (lf 3195157) (lf 1253401) (lf 1253401)) (node (lf 62126769446957) (lf 16644186232) (lf 62126769446957) (lf 62126769446957)) (lf 127007486173379) (lf 15772442787)) (node (node (lf 1302559) (lf 3375425) (lf 1302559) (lf 1302559)) (node (lf 1396149973103722518) (lf 136353669906516) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 5302214727) (lf 66527500738601))) (node (node (node (lf 581639) (lf 131407411994799) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 3473779) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187757) (lf 66526426865689)) (node (node (lf 12013707411) (lf 140754468700348) (lf 12013707411) (lf 12013707411)) (node (lf 3020251173) (lf 12080701492) (lf 3020251173) (lf 3020251173)) (lf 9445602264933595480224) (lf 6376087583)) (node (node (lf 119307280490633) (lf 3211553) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 98967321215016) (lf 3959857203) (lf 3959857203)) (lf 972891882010476680) (lf 128108474425541)) (node (node (lf 14966579355) (lf 3195211) (lf 14966579355) (lf 14966579355)) (node (lf 31339638497305) (lf 128658162139236) (lf 31339638497305) (lf 31339638497305)) (lf 8781650092566125297862) (lf 59930565173291))) (node (node (node (lf 9887797121271134814212) (lf 13577312604388730732592) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 3441021) (lf 26940786663461) (lf 26940786663461)) (lf 9298023808194401632412) (lf 12765561280206010400794)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 14161600707) (lf 14966964382)) (node (node (lf 102814874558611) (lf 3522857) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 119858847760436) (lf 33538661834773) (lf 33538661834773)) (lf 129206509461699) (lf 61029808365607)) (node (node (lf 864779649745649808) (lf 3473751) (lf 864779649745649808) (lf 864779649745649808)) (lf 136901614182553) (lf 6107586579) (lf 1071986469458690218))) (node (node (node (lf 385055) (lf 206716307046456) (lf 385055) (lf 385055)) (node (lf 97318121808009) (lf 12080021509) (lf 97318121808009) (lf 97318121808009)) (lf 106115691405487) (lf 999919527894007962)) (node (node (lf 7822230220957683957892) (lf 3326217) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 12886089792) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 4093911069) (lf 3359031) (lf 4093911069) (lf 4093911069)) (node (lf 101716973625493) (lf 138550948364346) (lf 101716973625493) (lf 101716973625493)) (lf 14027432139) (lf 135805189808295)) (node (node (lf 12013854883) (lf 3195235) (lf 12013854883) (lf 12013854883)) (lf 103916399583387) (lf 12544182333624451366932) (lf 68727060930637))))))
set_option maxRecDepth 524288 in
private def p2472552 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29fc6c38a77005600a45478cf91a6621dc54d833d06da25e44bd88f111e628244ea8db311461e3465887b1152d34ce6c38a771a4229fc5478cf90c92227267cc02b00520f741ef8a8714f60cf41b6897512f623b4479895913aa34cc6d9889910ee2a6c120846f19f136ce31686471ad9362e5538a8f1b66361c53b8aa30c921b0c69d8d8a9b6f297c4544d8b913e1eac6c54db588d234b26d9cd2114fe361c53b802b00520f741ef888b11262a1c53d833d06da25cc47b8a391b0a11bc30e8cf91192219c11c824110421be43c18a9a9b63299c5014daf949a27726d6c22b051d36ae32488a29b5330ec3114da794ce2762690ca8f1b0e29dc1eb8aa30d8619246908d3b90ee362a690ccf1113e29ec3d58d3b1a4136962378d2c9b0b11bc4654d218f1a1ec43d58d851a4136866d08a9a9b4707240a54d859536361454b4da199622a5a4caca571329367e388887499bf00ac014833d19bd355e2cd8d569b3b23d45294d0d805a00a46864917869e10f41c148eb810623ac48b4d9b919e126c6ccc8530de9365e21083f09b2b1b0c6b14d938bae1aec32d4d9190e21f7a6afcd5f0c05363e4e78a5d13e5363643285fe9b17358c54d4d89867a0db26c3c10b151d36166b48cb09b0705ac2084d8188a622fa4afc8f512bd35fe35c8d6292b729344ad4d7d8f6e227a6bdcd75115935e636388ce996300b40158cb09aef141c3a64d75980225da6b9cc0113a135c64138d6f8df61d926b6cd19151535ae37d88270f1e1d9a6b4cd4d12b1359e41c88c89acb1af46b1c827118d358618680969abf274437b8d5d91de27d26adcd4f1341356636386f51aaf16744634d55906e231a6a9c9930875348601580270f1a1edc6904d5187a222726a7ca5d12e9353652e8a049a9704bc6a4ca511a8f27ec4984d458a0e1d423b6c8310ed9350e28186109a8325fc4cfca67133d34fe4778a4a926b295449a4d3d949629344d14d3b84822a6a69cc1c5090d34de46585a9119134d60418157121e24de52b89369a671e34015802704d60c845514d3188ca34b2697c7f90f1e320a696c6c3119534ae2b1867c9a5311944654d27905a231a692c4490815348e1c087529a43099c53d4d1f8d96232a68ec82f1191346601680291a31346e5278c570ecd34662e785fe9a2f106c456495d91e2257268ac4fd0c21344e40a80729a231eb4687c3db1135343634986029a1720dc684c6c7118d341e49b8a571251341635c88c69a0722b4680ca4919ff297452d4c91805a00a46484cfd87a2226a67dc849115133e60158029067a0db41cc8cf7983625ca67ac827140a1d9c679c8ed142133c63db8cc699df1af44654caf995e2572676c6b9119533ae410878299d320844644ce78ac619fa672c8d319c71edc44d4ce191ea25f266dccdb139d337e1b68cdd92ea336e4768cd99492220266bc45500e533565248a5d12ea0db2669c8f313a93346469889c999f282451a89d2999b0db4665c9d513f625ea664ca5d139d331e1ea889e998b311c4bc4cc38e0620c43b24cc1953632fe41388c8996f1bec65b4cbd8ff22a5a65dc7651973321c5234cb7805a00ac39b8c5f110532d65258a4d146132ce34288ac99631bec39b4caf946a293a656ca4512a532ae1f7898b91ee262a654c6230b4e231a653c33f194b00ac014836c99471e9444c4ca1901222f264fc6431131327628986230b521d9264dc82111a132664888c97948a26e264ac70310cd324e2868764992317442ff4c5d98ba25d2647c4530985323649d8967944e259a645c33f08420da2644c973190f299c5074c858b1a01ca641c6fb0e6932060cd86b50b0616443f14c7f889e01ca632c58318c931f60f5890d121e237c471894911c2086437f800e98f70ba414c4c79937a29544d54c6d8b7631b263bc2af0fc931d637e87e90f8d31ce12687ad0f0d31c643b887498df296450dca67143531b6188809698d7161416b807298d308e41024c678b0a19f2632c5851175318e43983fd0cf1318614f840c98bf281462eca5d1491316e088810f18a931664c28c57946a285262ac245048e301e603800e98a7033c2fe4c51840e1d4a627c0cf06d9313620581c50cf1312e0b58678989312042054c4791e22822622c10b0735310e1208398987730ec4ec4c4191da25d41b54c3f8e2e21d261ec8e1001d30ee47b89cc9843003c10a8c20987317ac2f48022986f1a9c0394c35889a3052619c35506ae008a618c7df0fca0b8c2c28072985f0c341024c2d921e30ae02f8c2991c6240a613c8230ecd237646e800e984b1c742b187e29847003c610c05f11ba29544804c1f873230765238c1b94ce25fa60cc79b0e69305e4868a55138d3056408880f00e5304e1a7843d0815304623a88c8981f1fe4606c42b1155302e28c8c098aba139a603c08311c2295c4874c05921e020a601c8a9180323bc52f4bff89b6135c3ee4bfd8f2a21fa5fdc79b10fd2fe610e838697ef03d430a4bf5876222025f9c79510f92fc6115875097df2d8c3ca8b6697cf2f9c5f24bed97321e545ce4be797ce0ed41d8822b16852fae3168bdd17d3141c3084be787460e0c5f2c3ab07622d625f1cbe317862f2c3c78bd497c72f8c5de879517812f8e3c8879b17912f8631a8ba497bb2f745efc63b0c6a2e4a5eecb9f0c5e2eb25edc031017a062c0b6808500e5) (ReplayFast.packedGroup 6 0x1e0a7a3c7b11e713d1652d88a89e871e3479c460996361824585806100ca1ac479c87a71aca2c4a7a0ceb911093cfe1158af69e7b1af44634f3b946a28ca79cc5070152028c2a34f378d963a4279acc3305613cce0a68aee9e6321f4797c9d50bf53cb63d3874c9e570d4c43a4f298e1e08ac3d487509e4f1fa474c4f2582160ebc75a846f1e473b2c1cd4c8f814e02941e88c8e8bdb007401085ec9d331bf439a4e658f521d3265dc9110105277665d887c8c132c2c03080650d62191474c86090d021af4577862d160e175c4ee8a4d13ea3c8a4eec0a90146277452586230a1a39942a04f239a5a1af446382fb0bae2abc04c86f10dde072c6ab8083121e243452b8a55137e271c7918a49148e297453389e713b21964311856b099a171c748854e9e471bbc46383b7110a213c58d4f2188ea232a4fcc9fb13f13c7e3f588a89d1b007c0b58e8c98df31bc3e34f1d9a0222c278dc10107353c664398563184a101c33f4f1783a63ad478acf0f0de139b61d183dd1cda0e6a789caef01ea0f3c0a64f11884222b2787cda713e13c365fd87f918053c2e6438a589e1322b41098a6519c20da2516ca6714593c1e6098afa9e0b211c3ee4f03869e102a780c507161d3bfe601887e9dfb1bc44568efb99fe27ca77cc8230e061d9277bc33d06d13bd60a7865a9de71f9c45e4eef819e3bba778c0ef0711124624886f09d83190476043e387c603d41f34eef89d21852390c72110e93bb61098c829b6336c44bf47d78fae1042715c63b10f923de47b863b1c553bae694840a9dd308ac1494ee79bae1f72772c7e70e653b8e28a8c999932020a770c63b17e53b7e0e986f09dbb03741b64edb8df63a1a76ccd63162533ce12088670ece33cc51d4ed7949a260a76ac7b1161d284e5268a129da71eac44c4ed19a5212fa66dccdb0bf9381631f80dd1c0a220a767c469119539663248e589d9b018c53a81f9045d39661d18b03160e18bc2e78aef1d9a2bdc1a783d115f62bfc75a8ecb1cb13b362e78eb31c293b2e4f089fb130d1c8600e801f0e413b264ed8a5d14753b1e27084db0a813b160a58aee9d8722044ea8ea09d830f240e988810de235766ae8a4a9d7f104c4564ebd887a12226d4cda91d413aee04480850dbd3ae66d38a469d6f033c06e838515ed3ad608586249d67273408588f713b21892755ceab06d53ac619088569d0b3a1458b4eaf8b9e17ea756ccf707353aae6d389729d5317ac0b64ea788262302752c3d511353a8e36186ee9d43173c2fe4e9f83961bd26e7cdcf0e693a763cd8b1a9203017c2a689bd12013a6e62f87349d33190c58f4e97904a3a5623488c89d272c6c748c825118d3a3e1db88809d1b159c33f4e8b88d233ba744ccdd06e1269e05380a30f1a1e7c1498af291eb23d44d34e8784821d9a742cb1b1d07209473f4e81904239fe36188c69cfb173c34985fd1ae622ba73dc1d3025139e623783989cef2c5c58d8e75904a39ce4638e718d862c1a737c0a7014a021c0428489098139b60858aee9cd70d141cd4c019802281a734c79110f9399e2328475097e110c57d4e658f1a21f2731c79f10f939861cc8e5f84be125a72ec5d911b9396e35c86769cb30cec72bc10b1cab119c1cd4e538d2622a2728c6811181393e3f388c09c9b074c23484989c97174c2ea8c229c930d441a980229c8f1bf43f884f10e6539160308a7507060e2c1a980fa9c8725fc533892c9c831fbc4554e3f82162c1a71ec8c710421e02712c3a3073e0e74237833d1c4938ee37e87e90f361cca61eca5711c1238e47184ef187930b661680829c731b0c3124e0d9c1a1f2a71bc33d073538d63e687c70ae21532719c8311a7538c60e6846d093538be1ea82929c5b03641b54e2b948e21f2714c8310ecd389e20a84989c4b2bdc1e68afe9c472abc53880990206041c62a4e21877a0cfc20a83689c3f102457d4dc98b9e372270ec7af0f01237e28688df0e65386e480805e9c3311944644e1788560ef4701ce031159300e6018a4a9c2b18b43248b0715de384e2e78e1181ba17f2707c3c31101383617a82989c172324704c4650811237e274854091bb237c46e4e0798062742702ca5119a617f2701ca5f11df23bc525888091db22a44768a5a9c0310ac4564dff81ba0daa6fec7331806281a514c083107624544f78a28919b11a446649bd94aa26f26fdc4d70b02142a6fcc5e30cf137de062811699af115c66b4df58b16161c3a64df398ca15926f8c58d0a1537be5d2878f174d37a66f28813102a37a26f6ca9d153237ae38787509bd330dc0398de788ae22fa6f2c8bb117a115461b4de38d7a2ee261bc6a9186d378622983849bbf14743c04ddd90de18526edc6b91bad3766527887e9baf20844634d9d92fa367443f4dd589f61d426e9c3bd1101374601580291b11373e62f887c9b9b18c468c4dcb8a1a3726361862291db23b46e3ca4910f937161d8887e9b8734fc43e4dc18fce1d326dfc04f029536f611c878a91e718c44798d189b771aec3784db993aa22126d9c4751a5927566648a4891e7275443f88f314a1362e16f80729a7711bc4644d3387ae2272690c3d7113533e638b87809983209c4684a0991ee276431148f1954e23c45478aa30d8634ea478caa711e20e8c5048aa3071e1eac6604a099b0e29dc4bcc649113d23c65538d8b1a42)) (q (ReplayFast.packedGroup 6 0x2e747a6811d0376402a806ce7f104e2e627edcffb1fba2d6c19e87b502022e4c5658fdb173e0eac43f8a49148e2974533897512fe0e7411c82911fb2013c25c81b502353f6e565889f173a1924361811906ae031c6cf8fda9ff72b2c7fd84b11e9a04740dd900d10da102a806cffb09622b2c5c98f4d023a06ec5ce8ffd201736545cc8acb151a39fc410840b10e2400e619851b0f013fee7fe8ffb1732402c43b9002a0172b2c80388d4a013297452d88aaa00f110c802c4b91e9a06d408e5003972e04045658a8d11a62e745d087f912f22cb408c811b003a030c0da8c1309722d6c209843f067a0ea4455823514be0a2c526823913060e72800c2d308113fee7fd8b9c9fff04740dd840a9ffb2e743d78b991ff736545c94ff98e2e2e6a7fbc2450e0e1d9a7edce9117353bce59683b7104e21fc5248a4f14ba28d452d8a331fb62e8422184bb062a3bcc42b4ff59fa6102a7f9c6bd1fe320c44634c178b8e305c0414fef854e10327f6cf3d17293fae15784089fd3102c7e984b89fcf0d3c2044fe5817a102a7f1c4131fc3081c1b44fdf89f61d327ecc41309623f627eec22b122d3f6e3fc885711560c5420984ba9fb30da4103828a9e9b0d5c7a64fd78df629245278a5d146a28145198a150e6a215c3b38207062a3f5611c82889f9b14347e64fd3836606240ee4fd1852a31d27e7c4e91f9b170429f4fcb90ae081c18a82889f931ecc44d4fc78ff222aa7e2c7f91f8128b642a8a0f945a283a7e1c5d717293f0642b8fbf915633fc5174fbd8a0a1d327ddc411081206346184fb987460eac5ad843d09713ede0418c9d11f120663f3885e902f205c03888188e43032c3904fb58646020c64e896c9f6729544da4fb18e6a1cec37f84f29f5f1bec41387669d631e747584fad868a11d41f84fab80de01b440d4fa98bc61a8c45f8df91f4f19dc171818d18ca01ca242c51d0f0d120e24280910905267e1d781d31d6a12644cf89d89f4b297c4fa8699115a05fc3784fa388fa3e8636a88ca9f3f0c2c1594f9d98ba0da27cdc6ad0d5601ca7ccc6830d7a3b027cbc6c10dea3e562cc86229f2701bc038845c9f2318bc7574f8f870e0e0c0cb80fa9f1b2de420d8b8a9f1700d43a84f89875a0d1423383989f0f28ec4334f85843e1d3a6b0c0451ac13b2601880350c293a7633c867b09c6159a6e5c6fb0dfa2f1a64eca551219273e26b85669373190c5dc494190ce3b2431148f7806200d430b48e18ff22c6a304ce15163e2c3c47b8e9d1c2a2c7c3048b070d462c0c2e78bdd0152028c3408e2b1e62238452384e90c96299c29f89d91b95238658386090d462c0c2e78e1517ba2c7c3408e2b1e6229245258a4709d213c42778a5d149a299c4e7897513ea27642fe86c3019e047c5898aaf01520294051809914e2188c31286ef0de2143408080ad0b3206840be85410286145c3d783a3136e26e45798a57148a240c48f88e11282017c070800f03aa083c213834106d123de58386090d462c0c2e78e1517ba2c7c5878aaf013229c434087910df623dc7348f31149e291c2778a3514ce28544ec8c9d0ed2316c31348f78c121a8c70a8b1f161e1e445818f8511ee27627c2cb070c121a8c70a8bdd1606173c58f8b0f1cd2293c51a8a150a22144c37d8791155e026453886c30c4a2c6c4138c5b0ecd3e0e19f8368999f17ec667873693bf277c3114e15960e38545898f818d86358c58d4f7782423a827b2c7ef11513cd6190885e9cb31e3c3994e159cee182438b8f771c2a21cc53a8ab3187219a43358e5915f636cc5834e59855e1f8c45c840e9c2b18247bb86a31e6a1eac73b871710ee2c1c75d868110ea38542b1867f1eca3c64459889911361b0c72c4e15960618bc53a80650a16392457b85cf0152028c2a385410c9238542868aef139a042c53389d90c4d392653a8ab31c913dde79a8e770e2e182443b8b071d76018453a8ab300ca1adc2f188751eee30cc6d98afa9eef018c03285630cfe3d9440f8f189e6b39dc3d587170c1221dc583808700c629d45598f81164620243a78e810e2e1e0c7bb8f349f03018403288a50d6e3d1e3218f4693a329344e84f7f880e21d27bece070bf53dee42a8df7145d3de64128d3a9eef07d461c4a07949a281a497ca4d125d3dc6237833d1c020e947b84f758ff235c478588a89e37119478d4f738e0620c47434f7194be3b5c1cd4f6f81de0e124c4c9a913113db6388874c9e6b21d43ee87df0ac6080479a4f6b88ca12fa3edc7db08213da6413882516261c5c58b411788ca029c052847508de2bec57f8443097204e408b4f6788ea0e6a7b2c08500c23d8e064816c9ec3202478c4f5f81ba180a429c85309353d763fc88a89eb720843ef4f4587b212e26fbca5d1e89045e0428ab3022e37dc7a6c0c308153b664118b168c1318245878b0b0d023d3458f8b1b0f361af476c8757160e18d42eb86bd155e0264463887d105e20b45248a4b148e29745268a6713ce27d44ec86f11196068c0418911148a26e43118659099a145a7acc6230eca277e62b89de9eaf02a40518ab3011215142a384f90a413d367a68f5716161af47ac8aff1196399e05380a51ccd3d667aa8b0a9da721dc7694f579e9a2c2c4698aff1eab1af46c24f539b4a2bfa7a8c7ab113d3d3e12687829e9b018403286b49e970d3c6cf4f498f4a) (ReplayFast.packedGroup 6 0x2e5c4bc8b9318fa2cb4085892d173e18e41db8883149229744ba8a4714ce25fc52889fb12623d345ce8ffb062a27645278a3514662814434825d16022b2442b885f104217042ce88791de620bc488862911be143413b878492231b544628083073e0e6c4888347148a254c1244fd790ca3ad27eac979125a3ffa4d6ca5713593d3625d84c1082610f40e48b5b00920cf41b48fd5073924b6496897898fb25e44368869172e1bb45c9825d16022a2c564804f1fb62e7c7a68315065e2e747fd8bdd200a21f47eb8a49149e291c52e8a3514ce281451989d90d86215c42f882d105e17042e288df0222043c041890f14ae26b47d88207051e245c3bf8b5b0a8208542748c7d0e65237e312862910c2237a7ebcb9915962c0c546887d1fae2924410882314ba2e6c5028fbb19060abc103825b051d401637689791fb63ffe3d788789ff71f9c3fc8ba11fcb110c45e4f4d8dda3f6c5cf804f172e12ec209843d16b60cf47a64fdb8f6e36aa4bccb970dda2e4c4bc8b2d02162e747ed8b9f0c723f945cc87af18713f967798b9e9fb71bb46714fd5840e3f524bcc6ed17262a344bc832f173a22846ca8b990f5e1b0c7ed8e91097a3fa45cd843d08821c5c07f8357018221d27d7c7e91735228637688a1172604045ee8e7f1872209c3d78b9891431edc32488a092f3013c5cb86ed0976104c21e8b5b067a25e45cf8f4d97ba0eac43e8a49149e297451a8975142a0da4103829305121ebc11c8b991f5e2e724bcc7b712f1292e41088c51ffd1bb6376886d149612c425b8b931ff62e7c7a68bdd10fa291c533897f10d23f941c28b5b067a0eac7f48b2d02160e7411c88790f5e2e7c43e8a4714ce276473f86c310423ffe314850d0f093ff60fb82349fd3013c0a14fe58dda21b452584b10812102c198832f1ff621ac4348acb16062a3405e818b01fe01cc48b821d05663f9427b855909ce146c43c4e5180e6202c7de4a4b9ff61bb4525886d16063fa422188d494972e4c7fd8b9f17ba21f45258a4d13ea1b0c5ce8b03151a3a4446a8b9b088612e40e481db0de230547284ffb8dda24b65c988770fb32e646ca8b9c8ddb3d345c987d9065e0cc425b84b1173a24b45cb87b51ffa1bb45cf8bdd10fa292452e89751ff63f745ad8b9f07562d6c19e87b515962c0c546804f0286033c1b68207051e296c12d8fe5003e13ec28d80ff0a821e0403785b10b95296e0ff81fd08111bb63da8b9d096e234c7ec8ba1165a1bb452d4ffd90e21c4438a82b308111bb65ce826d0dda1f9c3f5874f0e222e6a52dc7b51b2a2e643878e810f0524b63ec8b9d1e9a2e4c7fe892d17ba296c7fdcb2d021630e673f8827104a2e645cd87171ff5296e5c98f4d0fb23ff44968b9f17ba21f45278a35142a2e7425884b706620cbc5658b03151a013c0a188d50d863a445cd8a5b04723ebc5cc8717049a3f9428d8781104220f479e8097172a30dc61c81691a553f966198fe500453fee3618b9f10fa291c53389d91cfe18a44108ff98a1a1e0252dc6c31d222e6c6ca8b990e2e26166eb8782925b2e7425b88d3174236543fc8b991fb22cb43768e7f104220947fc87828ddb042c31b8b9d062a09745808a8b159208e4136891716b60cf41d4839d130226144968a5d146a296c51988a90dda217a7ecc04f0c92052a4bec68511511f665c98b03151a1f643da8fdd16b60cf47fd841308861104259843f174201cc2828fd9067a1ed444f862d0c922cb408583a919ee14c44be823904e20e743aa89810fce40224bec6c3067a0a2c103836912fa25d44d48a5d13c626043148e7f073a1d8c4108fb699ef0cf41498291040e08e41b48cf707393fee3ec8fdd16b60cf43da8b9316022a2c5818a8d097207247fd8b9f17ba0eac43e8a491496291c5288a5d149a299c4fd897513ea25fc498804905260a44103822904720da41b6839d0306042c0878b2d01c6076c4908073148a15a4482805f08622e8440988c10d861a043784ffb867a1ed412e8b0115162b2444f8b9d0c5a1924596810b075224b41ce8239052214c473f8821104e3ede3c48b98925b042c361897f14ce27c449686f5025a39fc7d185c3009a20bc7db47d997263ff43ec8413087a110c2598b5b17420cf44c18fd9973e2f747dc887d1492291c52e8a6712ea25fc1b48fd9040e08e4149839d009e26d60858b2c93070cf45cb8979173a2cb43fc810b075222ac52f8a4d12ee260c1b4839d040e08e414547d9972e3ff45c984b903921f645cf8bdd10fa29444fd893100920a4c1488207173a08e443e8a5113f624c45238a6713b225fc5278a35142a292452e8a05039209745808a8b15923ebc5cc824f1fb62cb408583b7025a0e74026886310ca23e439b86250c4e295436984c5136a145a7edcacb1606076404b86c30a3a3a445cd8717107a1e023ecc4b91ffa2e4c5658b03151a25e45ce8fd31b2a1b0c5cc8fdb09723f4c7f4840d10e221cc619889f0a3614dc3c3878109ce093c2db87d910893f6e5468293052207d47488b9b081a304c1538234809301240278b2d02160edc0964f4d95963fec7ed886d200a12c47a68ffea00b21a47ee8b5b067a1ed45658b03151a401c5d090050826110421f80730a0a37d43a687510fce081c4558a5f149a25dc1b483ab07522e7c5968889009e151a7edcffb0f6a2e4c5658fdb0962))) (q (q (ReplayFast.packedGroup 6 0xf41244515807e145228bc03f0a2d13d601684f489e700b42794c738e3631ca025c0270095171e05085c6809b009c02640e1805203827fec2d31ff93f964698fe49fbb0f4448b4df1879a3f72647c8d3191d31ee01a8df08a43011c29045cb8152172a07cc03101f103f601880fc81f700c407d40ff806203fa199c0a706650cde05383368673029c19c4051808201420f0c0a503c10af615e8c7a83bb02940ee4c6d808e31b208dc04302350466021811884b3011412c4253808a094a08ec04302390cd60538334846f00cc11b41df814a077a12bc04504ad096e022825a84ab011412a450b806a142a11ac033046908c60198230846700cc119422f806608ba7e9c0a51fa5273e2c089ce9bf700d46fd50318f66227a817c21d044e0aca816c6391d6940ae4318347042e1cd2814c1d307761262813c19b0d6e01c423150259736408e41288c8a043158433b501f8ac21f8a64ac6c3119d28ee52e8a3b192940762b08717107a1f72024c04908ca34b45c9501b8d923ed251ac3a91889288651a8a20a0334044440501788f6232280aca1d1d213f8e027814c9f731f443a74e518d96231a614c7d50cf925de5268976943b1b0c5c94a1984521d3a496ca490f47297450e4049809209d673f8b92809301243c68acb16062a3441087a3125a0cc45ce8fe3173e2fb43cd8b970e1e20945cd82750882394213ac70f18523eec1578331065e28642058fb90f0a202c13a80732007062425e4fe18d862762688c8771a2124b602487a30f1a24b42208b03151a10fc0398b9d109210f45ad844317420cf42098fe3173e0eac3cd8b970a0a20944558b9b14be202c526875512ee3f827f1c3db104e2e64619c87719c524b65468acb00921e3441087a309760f6c5cf83d917da30a4581892c985321c44369002949708e452547a38f462e72487cbdd1101240e7fa88330106243c52b89031fc61fdc3fa805e8f472084024878d15962c0c54687a3065e0cc42588827104a2e645cd871718662e7c3cd8b971f72202c0398c2910d621b4205840902be0abc3ea8023143213ec2734fb98e2e24443a782af04da28643c24c338f1a2b2c5818a8d10ee30a63c1878114b6286628e851b18511e8e02488490f1a2c0c5468c33082610f42218441096610fc5ad8ba100e60cf44128b9b1156297c52689770f461e6c7dc8369172e081c486c80b0a0a1d523d1cc3308862e8421e8b5b082620b441784ad16022b247e48083121a295450c87a29307202c3ee85810e991e8e4138b99173e21dc024878d04ba1e8c3918983172540468048a4898672084413882517322e6c38b80490f1a2b2c5818a8d20222e7c46a879b172e202446089110fba1d342c182a709f601cc6199013831e102a808c0490f1a2b2c5818a8d07b621dc25c87830f02093c28e851b012e30cc0d9840aa01f06fc205500d8bae2e4a805cc151179401e1538408a00b06144564c9d993a020a7ffc2d705653fee2e086f49feb1a6421988ac9fc722ac454843308621a5c02f4fd585f60be41cc4fc988fa3efe36488ca9f6f0364219836a9e9b06141b54ef390ca0e72614c097186630a4205490980be27bc4844d918d9633de2eb862298fb21843994c3d9a7e21fa61cc873081530a60b2802294671fac4554a158d0a2e52502ca33146a27da4ecc33d02160ea41ce8ecb0c5126c667f89da935f3efc42a497f8d7a3a424bcc101073925d634b88a892df1af45ca4931987a003a496cff5097d16764f789b0809301241e68b5b067a0f6c5cf83d9165a0e8c43f8a4714ce25fc4ec859d172e1ed45c9863902160e741cd8e7f04722084498892c8b3b01241d183db173e0f345ad887f148e299c4ec897f067a0f64596859d172618e4085839d073639fc498c23910d221e43d78a4a8b3b01241d183db173e0f345ad887f148e299c4ec897f067a0f64596859d172618e4085839d073624c473f49538646017c614896e926308e40858821125b2314314850d0ec63eda488cd910811228652289ae8ddb0bb417583988b3b01241d183db173e0f345ad887f149e28d450a8a4914ba28ec19e87af17322e7437d8b931ae2209c463861b10cd09de156840880932c0c5468b9304ee1ed47ee8b5b067a167459683a911420cc45ce891110d224b45cf86391106292452e89750092104c220836900e6081c282875080932e4c2ce8b2d021609dc7ee8b5b07520cf437687b511420cc45ce8911125a2e7c31c8883148e299c4bf839d047221b4434832f16062a3425e840b081207240c4804900e60a3c282821f0e9a202c159492d90ee4032488c59d165a2e4c13b86ed1f922e7c31c810b0f6a30e45ce48a184ee3f745ad859d165a0ea45c9810b0f6a1bb45818a8d097613042098441087e0724039850519ee01245cf8fc910d221b43a687511fa60774405821f0822024415940498c72220c6a480488b3b09dc7ee8b5b067a1ed43768b03151a013c450886910da3f6c5cf8bdd0756220c5248a5d12ea16741978331122201cc282874d0ea2202c103821f05660da42098408922311040ed84bc91432a34376804f04ee3f745ad833d0f6a2e4c5658b031f922e7c5ee83ab1106292452e89750b3a0cbc1988b9d114224440ed81d900e6025c28285c90a8214748064911897a3fa446fc413019e0daa2cec4bb1fc60a4a13bcfd50dda) (ReplayFast.packedGroup 6 0x205438888bd05be0b543a987df0fc614042db8df2a20726f470d51018826230a87fc3c1110128265048a46a1fb2e6c7488b9c924b13d40708925136543ee7f88b9aa1f311d484d50f78e22202445d88bd0e9a16340cd86b0a1eb1a0c2fe50f38e1e1e9443b8780a1e326ec28b50ef8c6a2202876c0f30c3143ae387874ca1d31c3c6bb50e786322172872c47908ee30b2871caa9163e43545e850e19d222d42863c647218d437e4908904a1bb02cc33050db8b4e436664c8516a1af028404e86f4a1ab430435686ab21a73054868ccd71179433e23290c8a18b278432d90c50cb12c2e585801b002e00644f74ab186422ac285fc4d10b3217f42fd80d70ae642fa866c5fd01ba2cbc324889d11320e8c3d58c43174d432e19f89e4a193427446550c787ba2272852d0a502a943163118625216a069c4f281550682239449c50c3834202cc0ba8154a16b1bec38090b4a18322ec45f8457182942fe27a89ab1f6623743838516a17b24ac65d50bb98ca139c2c7858d117542ce38086ff0df600fc75080d7216542e60ea90b791d2250a85ac03f0b3e42ce28b800f137542c619f8cc91a9e27941b68f830dfe1c0406f80d7083a237470d90af8d2242b627885fa938323944e050ab8df62792854d09d1e41429e49e81d4a14b24dc60250a38de235643488c2ca14342841e383bd167d42865a183c116b1427e1da83ab167d2b2e20a8acaa13b1af43618ba2a1370d141cc509985421f8284bc685177142562d785b90a89424e5a1879d171942461578fbaa11f17142e18c2ca11b2ea45d58ba710461f1a845cd011c81422607b84510709421e0858628a10b0edc1da8b24a10706e40ee50818a121d4a83fc30b061e081283ec2510f1541ee7908b7ca0f313e430b5077812a16d483ac7e5156e0ac2839c5b90b6a139a36cc08b011e1b62838c1c3023541be7908b289c531c0c714506d8d0a2ed2832cf2120c941ae41187c4a0d306fc0b650678fde1cca832cd8516d9418e51f8a0120c31bf4399504ba0962f3c3f78bc09f1700cc7c5505f8b7a211c82ec0910dbd416e38f86db86a221d236bc6db01261b5a82cc08f01161b7a82bc5e50e3a21d282ac4f90a7d3ff681d8ffca0a7070c08e50518e321e02827c79d0f422f0a826c38507160d44118504b8fd61fe45df50498c822cca823c685176141160858b30a087410435a8610a08318540cc8610a07f0d4c2f38874a07b0ccc16e82d10fbd40ee31a8641165d40e631a8a54a06f1a144f7503589ae13f45734ad7803a0d4c56b50339e2222a43fc8b60a0571e0c297878a9ffb2eb431b8b3a9f0f2d7431a8b689cfb10843fc8adb1ae335d44554cb780de05b2639c03300620e2a575c047008a1e2a30fc61f07392b9e3ee8ab7103d2b8e3ef8753156707dc5594adf8f4221fa56dc21319152b5e0778ad3870e0e1416f8230959f190c7a84acb867e0ee41098368958f119c1d684969587158c2734abf8c862aee3d8889e956f1f7416b87e495670b4c1174ab1868a119c1d6824107322ab66a08496952b08446414a058de6281442f4a75867a40aa537c62f1cf929ae3c78d7094cf1e4465b4023954a008a52aca9114a929365468a4c948b2a245224a43955a290a520caa9148128fe5508a3e947b2a0451e4a3994f228e2513ca9d144d280654c8a0093ff29f44ff49fb950a27ea4f7ca9513dd297643b8c72812f29d404b49eb94ea27aa4f3ca7313cd01060178040806f29b401b499d804a267252bc0331ff9014601780508097026c025404d81360132025c0390095013601c804c812f29bc04b401b8036025a00cc019012d005e00b809680472b8c0114a55959e008a526cacb00452916563802294872bac0114a4195ce008a51fcadf004528f655f802294732adc0114a2795b6008a500cad7004527fe55d802293f72b0c01149ef95a6008a4f5cab30045279e5588022811b0234011408b8116008a023c047004501160228022808301040114037806e008a4ceca6b0045023e04780228087010c011405f933a017a007c99d001d25164ce894491ff267447f4925933a2492041c9ef0105270e4f789c2920f289c48348e9944e23a2473ca2711cd178652285e091cb2914472494b948a252a495ca4512552486522892091fb291447e470d94ae1c324dfca57137d258e52b8962923f295c48f496194aa25824a7ca55129d249e52a89269237293448d49e594ba3e1a05cca5d0171278652e89e6931b29744c6491994ce246217eca6705f926a653389e483e726a40f9490b9352242a4c8c9a9132124ce4d48932939727ec4f5496b93f62782433ca4310cd251e5208866923728f443349199472219a48aca3f10cd1c364ff870c9227280438645e19396178217ec96b05f907ce4a381f28173246405c490b923602e2041c9150105241e489808280bf242c02f4905920a017a474c90700bd003e474800e91cf239c00748e591ca003a63bc71f18ed3dd63c78f7498b700ec62d4c55807a3152390c0c90e4138161e18e049d1b17ac7464beb90f62faa4c1c71113051db6381876c9fb70f7c7ed4d0f8f66343a7ecc3df1fb134961a78d249ddb1e4c7764cdf8756337a6e9c6351ba5044e01d8112864f027c1934325813e0c92194c09f0651075604e81d481c700a40714323813e0c8a10bc02b042d086601582188493)) (q (ReplayFast.packedGroup 6 0x132c1f783670bfd45a653980991bd22c32858d1952162174c2fd916789962792858c8e711ca24ec65d8157233129f65548b1f1bd22f0a2fac33f15e22bcc53d8a7d15722d4c6f4863b169622045248d4d1a9e459c1b690b110c217d439c87e71bc9459e31d8881149226345798a7d1bd22d2c55c8a7b15e245a4106916722e9466617a83f4a32332746028e1b227613c430151758c7622045248d4f22ca332446388c90d921b1c23b912d993a32ec6028e1b227613ac8ca88e48dd34334326912d22ea1b2436386c30dd22e3c57e8ac5150e18ec4408a49182223148cd91912331466e6a78d4d0c760cfc109879f226e42c28ccc8811492353c8b2898d067e22f445d84130d020fc41f78317232b175406b8cda89d7174c27585fa9cc334fc4c746e9867e11a420a91710c9a433489688c922ea1b0c36386c91cc23e0c6708d4f14a6268424c86e91102464a730c64d219a44b48ba86c90d8e1b0c23488c9067e10548b88e6122da464e19f8ae5163a464c4b98c1b13160e6c85e80b307e1464e19f916506d6035c8c94e61948e294c60d88f51cc1464e5728b1d217a464c4c050bd87363f5485e8112a32726341f8831707dd45ee2fd86f909d21d4a8bac33f119611e423b8469171e2bfc57e8ac5150e18ec4408a4914a235346a789f922ca442c851918703aa03748bd836b22ea463620988bea30f24f449f8c9d2276460e6ab86eea2f72a1c5628afd01ba0db41049186a2db18ec440512d867e19345788ab916a62d0c31d8469082a220446488cb14921b243638d4f131a45941b583f107de035c18b50cda2da0e9c60890cd1e421b0c8bd8b071522379c60a918aa19b45b4608912d067e0fa48c98f210d721b0c46291992306263c4d1918d117e104c7c183f112e625ec0a78c1b19a619e42e6886b1706126437486e5219946363549195082a46328ccc3e9117a22ec20986a91f0611746a782d5134220848c68b8d104a209c5c58b89232f1c5c3ef5195951230548bf5183940e25dc7c18413082a45d445f512d840e084c8969183117a22ec22a8e15186e00d454c87550f4a2a944138a9ca25b084c79086c30d924644896519380c2018c70a845d117d46465d2880923172eac4128ba8a25b084c103918b170e44b43a78b8d0e1e463e4138b88a31722f420988c50d86462c6a789a1231b125c1908baaa31722f4209820f04120cfc326916506d6035c5d58321104a20bc24b89a1131a0fc41f78c8d82ae323414d518997163a445c65187917a22ec2098681230d44b689688271719461e31e80dd06d625ec66989f91c22180c37886ef225e073c2b98e1aa30746148c18b0f10122c6c4128b16a30b2a644048aa1104a2a928c1cde71bd230548c0cbc1104a2efa8bfcb8b104a2e328bec6fd1751379e3548de6a2f722f445d84551c2a2a4461b51798c923b4a8bbc85710aa0c6484751758fce1aa45448c37182a20545c58b8d170e1bf4109879d0e6945b68b691738d862d1a8b8c0dd2052356c1b5516f8e3e0a943ef516d918e44848b3ca7d15e62d444129166a2d7173c3125169883a29f4579833f042a0afc5a583ef1bd211a45a15167a1a62d3a8b2c33f083e34d606f836a943b42a469a8a1d2291458e0dc84bea2c3006c00b8044a2bf0dac0bb83f0a21f1d443a681f5221d457649b896305360fcc8adc0af02ad455e388880d0ea5448e28386169f5318d45d741759492294c6a7898d11ea05d250ecfa91439438e3fd85c510a9438610986fb1dda20e48914175867e11a420a81749f53178c35188f721c23ea41e083b9163e2e3c8718fa70d7245627d4d0e10d4622fc45d82e30826178c47b83e922ae1ae47d48df90cee01940448b1f17b6367430b8b0f1012273a8abd0e10d4622fc20988bb0bc623dc1f488cb08d2455c8ad8d9d22ba37a44048e939d262c5a8aec5e30d4623dc58790d5177e3a445e04d9d84261e7c6ce8f82a2b7438c8acce9117a9455e35188bf11760b8c3f385e311ee2bfc5c7845d1f4e06340cb867d0c26185c2da862d09d2273c440880914922e1c84991559a9a454e109873aa1c31a8c2f188f715e63e9c35c88cb08d22d0c86a90e1169d34d68548d35229145463618baea29f2f5c8988bcca29b2f5c4138bcca29336cc5d74d35a292287650e914c862f0bd469a417586d60fc424b9029093202bc0ba831701c6248465d4fa7917e22ec7d38678a29b2a345818ecf17022e747488b9b21a7430435386a921a545261f49149228d452e2da89cea2931a8c45f88bb05c60fa40308b0708ba399c69651478d4622fc45d82e30bc623dc7d49145032e01cc632867d017a41a28a2c5e30d46450e3218612a2831e9c6f5513f8e0a1c1c603513d904a304289dc6950d2230aa89cc3c122170cfc885513786da44d643085f50e6d44ce0fa8252a263209c6084e4b8412083c7254cc5998a0db2665cccb0c05333606e8ccd1c2144be2e985d511b944b65c387a51711384631e8e10a2573b3c5ac5129a13e21fa893d11513ca44962ef88e4a2471cdc602857b185544867678b42a23f11e4465511d8d7a3c8288dcb1115b230b288cc2131ddf35346a787371dde0db288bc8311821445638485dd13c9444e0ea86f6a2231d443a6910f85c208ba886c321092d442e20e820f06d144267d989aaa20b20248828f9b1175441e3d88898a20b) (ReplayFast.packedGroup 6 0x47ee32683bf0c7a03748fd807d06cf1b0c5d6407d81ba18f41df86c70d920cfc7078039149201f46a7836706d947ee050809d01361bdc097892f13e900e606e863d077e0cfc7079139149229446648d4f1a8e329c1b6820901b600ec01c812a943b1bdc6ae90fe84c70f0450e8262a3f30f044408c5d22c944e61e09138a227423c88951f7884622ac16183eea1cf20bc87351f588f211dc6024a95900a2a528f9c10107463d9e1a28f66a3db11a48f64007800e46828f8c8cb08ee11e445688a90dde460c2118577185947be3228be8983f1e641208c1f10fd47b620d91eb83a612628f4caf7002e006c00c8a3ca3cf04843784a158d2628528f2c5071bd5001e00390a8a3c7220431a8ba2a3c3435c8c186f1214f32740be90a68ad7047c7db80d11ffa1af48c186ef180a30ac498856b0bba19628efc19502993ab63498f1114be34fc8b68de39bc6232a655cb990beb209c5ce41a7834e02cc0ab45f18df61e4c39b40078be217d423a80070f8524e600c89fe8f8745cc4654007874e001a2f0c0191481001e326833f0842457c6ce8cab14be29644bb898b194a3e0c885836b07e20fbc69688c91196082405782f50d92055c49c893b1242259c071829b0f86246c2f08007160a4762655c8cb144721ec19f86c319562c145114cab91e23ab46524a238d9210844558cab1e221a5c8af833f144623a4001803b12760e6c0ab8981131a0fc28afc33f0842457a6cec64d067e10846ce8a5f14b225dc69f898b194a3e0c885836b07e20fbc69688c91196082405782f50d92055c49c893b1242259c071829b0f86246c2f0800723b22c748edc6411c1d36763268f110d0236744658f1123b61b8466f8aa6a3bb171c37a51db9e221b848e18a2311022b928afcff514be29644bb898b22bd3ede7fa8d751f6d476636386c9067e10845118a5f14b225dc4c5836b07e20fbc46480d1062d288e36386c908423c444558697195630ac4848c051446232419f8421106a0bd441783ef100e263c4bb8ada99570cfc65550dfa1be038a487cb01151619345cf83c1121e470e19f8421149233fc6a7898d1e223fd41f888cb0d2e1b248e151d794c627e437851d5815a176c31251d19856474460251d390622f2a8e8c6c72306355c34b90b90de91efe3df829a9b0f00a40138d870255473e2838754a39b141c30a4d9d867e108458e8b011b3a178c58691c9110229246a7836b019e448a8e5c97b1a8e04aa8e4c62d17d1471e1048c22a38b176c0598624a3870cfc885836b11d202bc49d8156a273337489c51bf83461bc28dac1d51f2d17c62fa84750be132ae88582c3195625ca2f8c33f08421a4c7888a5913160fc41f788c9119634b436491b5168e297c3268421074e0bd44bb833f1f06442c1b591bf041217c449d891b12ce47063e1829aa36b1a4c7888a5911961b1c36488c908420cfc4c583ef05ea0fc453189f914be25dc4e8864d1a1a46f48da8af11572241c602893b02ae037c1b785fd03ce45d28dac3a713a246f446586c911920bd469689771f0645948858209236946ce36386c90d263c4452f8d3f23662d4c84f916ca3671a4c7888a5f12ee193421091b30c762b9458e8c05126e0e9c8dfc33f22ca0dac06b8156a3671a4c7888a5f12ee274419f84211a1a46cc1e08ae5163a301449b91bd02ae037c1b785fd041245d28dec5d501ae17f28d9c6931e22297c4e88d0d14c627e469f8977067e10848b68f8322ca442c1b58ae5163a082406b91b2a3771b4c3124ca98da632a28dcc5a70c4546de3698d54a36b2b3458291b389d6460e363918289d732742758c048beb17d48d0c475234146c643b878aa35f1bf45b251ad8d862d728d5cb67104e2d8a8d4cb65104a2d9a8d3c82118214636340918ca34b22fc45e8815186d468e387874ea34334b45ae40d58c763274602913b22ea336c2fd84f109de386c06a89309cd70404735519f815a0e6a06dc63b193a301489d80db22ea336a06dc0db01a613ae70d84eb1261238e8ce89190e6e0d2c471519d8e021bfc498519b8d8645aa2fac5f52291461e89d8e1122eb174c2ea8930a2d313a43a851078e221d3a866cbd7197e2f32851c1fd056138861b38e20943b18ec4408a491a9e442c8b28a5113f208241b3917508f211dc46290a28beb28742fa90a8a16310548b849138c92441a374c91914061cd22fad0cd0bea1ba484f8b528dd30e9c2fad0cd0c9a1ba424585f51226392c31d88811492293c4ae919b22d242c423a8262a14718ec8c381d52145098e19f863b110229246a7836d01ba035c8859165194a29444fc8a4f12ba263446488cb0d921b1c8ce912d193a301447c893d12da386c49b913b03aa055c37b83f50b8a07b4025832704c5467617782f505f2098c1fa8157127223f4025519b867e353c652879f2332466c01c803d04cd466604d809f04d5392e23a8d2d175929f617782f904c9244e245833f0c9a00ac1098209041e29f431d8881149229446648d4f13f245948b490b122ea0d9c462847908ee428c8c381d501ba44b46ab8d5510661bbc3488e4b121227942ff84cb122544b631d88811492332489650b194da2abc6f48ad486cf18ec44088cb0d8e1b244648a491a9e45944c68cc9041200ac19f90b1131a33241078209042600ac19f86912276392c4848c0513ca20d441c82f51226)))) (q (q (q (ReplayFast.packedGroup 6 0xfbc730887ea4af44f45a7525589d2033c2ff5253988e2452928cf3b10a9493e1098266a49b028404f885ca49711dc68e4d139026344a924d19904262c32923d19d13c949165488b071bd22e8a921c03f0076189a920cc9d247f23e4025523d80be272291dc4f10ff6454a91cc6fd246f1fa43995235a45a48c470d92338d2e1ffc45452318d321094456522f91422412916c423245720044554f779b5e27447bb916aa45313a47c851e793a236bc4fc8ea123ce45aa913c7f7115504960928268a44b0f140e9849aa4471c1c11e8766a4431c5c40487a7240f481c3ef521f800e468290ed13116c543a63d390e89bbb190c3d885071bba1d4290dc6ef034a1bda90cc5c50af6215290bc5d10bf548560678616a42702b40894c4f840e313a908c2ed04d1483e2f186a30c2548362f186a317d11efe37f88a109e507c60f887bea3b3467439a51b392ee0daa8afc649157544863ff8854800f001c8e1510b99fe26027dbc7b10e9d35d61df8dfe9a0f35d41b54a238bc64272104c5d90c4500e65c48ff11715001e01c80071e421b0c36486bd08420cfc1048475074e288c8af8a5f14b225dc76b898b06d60e6c1f880af0226341c0d34967863a200442b42098d921af4210833f077e3edc89084751446297c52c897713160dac645910b07e20fbc068820902ae24ec4b388c9105e209414d5121867e0efc7db86bd15c22a8c58c847523b142c6050908e959f0eec8584007959e45cc567800700722d544699120959f00e40038acf229145761ee8c8d90ee444a56dc2391ad52b462e78622959f0cfc4698c8d159e2b6c234841507720c8424b89a3134225dc4c6836b1f06442c1f888cb119234dc0bb820903561af4417882515a22c248ae8c04a22719247a84c8d8c9a0cfc7568f210d921b0c5c18469082a0ee419088c9092e20bc41289a3134225dc4c6910b06d63e0c1f883ef015e05dc1048c8c9d5b2e342348da39a5a2eaa6cec6f50202368a56dc3e9170a1af48324acf976e3a2c5c6490f8a1a139a46bc877159d15ae3218be882a7444c33b4039800e00e445288d7121e2d4c1d38421067e054c23a8b9f1d5a1a4c7888a5913160fc41f788c92366232a0a9cb1d15ca2a9c5a9848b08420cfc6ce8bb9212e1af46778f1108f211dc52f8a5914c625dc4d489f919160dac8858adb118e08240678bc30ad6478431691cd0b9a246432c865b09a6168c0a9920b926247d28d9c2f52365243e84f890f238711d43e1490f8072478c8e1847519de243c5ca51e38d2645b46808f10a38700e479086bd1b3a11d48f18a931612470a6cec47522be17bc23a8d9ca4131d4c55987e2a40f2acc3a7520592c20a6a0a8c68702a1480e5e886fd178542de37886ef034207542e290b6a40311a420a9028a3f71c7c43a415182a2196a8fcc4d10a2d44e62a78660807300e47905113837e19f24a1c1d5120e250a710c6f50aea1bc26a4c5790ddd098e0c580bd01f100e63618039175905d64c689a0807345443618b4702ea0f0c3208881149200e489c8475119242744c686c30d720cfc3518df9029e0fd41f8841311822c1417a86b90d46178c33b8df911ee1b0c36386c9159a2c1c6028963175620945d4829b0ac630540f1816114a905d6361803902ea2ebc31686c3168e0f041318a1d90fe1c363d08baa84c71ae419f83e91492353c84e85e30d4623dc30886131bf219dc067818b017a05b426b858106d6024c04284130ace30544604175807205d484e86c322e62c1419f83c121fe291c60d8263078243fc5248d4f062e263489c86b90d0237e40a786c30d8e1b242f7833f08ea23241fa82f5180a247c4b18bab104a0a6c004820901c60db218bc33f1c4105d636186c70d921af419f831702ea2b445a483c121fe292452384751822353c60d90bd0736426c7ea8009001602b405a8241180a1c345db41758d862ebc18b86b90d4637e40a78174862f028404e8a1d15e105d63618b47067e0f0487f8a47183605d4131c03b007a0e720bac3c121fe29246a78ca714a227e44c691390d861b1c36485ef067e05d423a88c907e20fd420f82f5120e250c8898baa80fb0cfc1b583f107de035c0d58316807301f479086bd0d921b1c5498ad116122d245ca8bb90c7600e489c90ff23f2098c528847708d247d44fc89072276250c0ea8bb7211e1bda03ec07d1a923c827a6c8091181388620f8f4c9a931b0c5a386c31c4235245c951938afa30aa6a4c3bf0dc21b9406e919301362c740978d4921fd464e361864d00722eb2710c6c317261b0c3268b050d861b1c3648e21154e2b9423a83a71822464c20e913b180a20bc5ea4e218dc20cfc710407d9e420cfc36486c70d8601f45788a7b15722d4c5a2863b213e220423a8c11232a29245238cc91a9e306c85e909b1faa03747088c0506da07948ba407d8d8e1b24326833f24020efc03e8b0115922e7c3208e0f227211d46088a49148e353c4c68c1b1c5a0e6c84d8fd5020608ec6028b9d126e258c412815705360fd203ec47523f500e636386c9007211dc03e52018d8648045c9470d86da279441282130e19480690080a1013a2c7431d8a1ca4031b0c3268bad067e18ec710d0ff148e306c23a8263007600f41d04263878218ec87f8a491a9e329c7108262a3ff08241b651fd90121d4a716c33f083e38b2858c33f2161) (ReplayFast.packedGroup 6 0x4bf2998d2f525be0054009801115124c445238a491a9a008c4398a7314da23dc4608a8d0fce4cc49978c051a1320b46845331a5ea0054009801115124c445278c571f1621c401a803315321d447a68aa125fb4bf43d38e29144d4cbe71c8f8b067629b4012919d12321cd4106917498e70fec1584a89a5ea00540098011151229041d1932f0756291454092df18e54c9e18d8fd510ad4bd600a80130022290c97a8015002600445448a411f164c7499388eca633108480c4e399f16005400980111512290471c83a307620eac5228a8118e6104c96f8a4325ea22ac52f8d3f263a21f271cc015002600449988e389807300c4404e39a63a4c645238da71522176c71c52fd802a004c00887a70f6a4bf45134f8b802a004c008802315122904438878d0f363e2a97ac015002600440118871006a00cc97a5331821e2952997c0150026004454483b114814cb6602932b88f63f544645329855a1f7a993c873264b005400980110d021a4c47b8a4ca64721cc01a8031002a004c00885d70b9e27bc52686a30c2d4c8635c9064a6230054009801115122904439803500624c64316861526222a3298fd1270a991ca667f872911514c7600a801300222a245208873006a00c431686150c762a32394ccc913ca1ca42fd531b86da1cc43015319802a004c0088a89110229027c5cf8b15314c5e2eb8a54a62b232c00a801300224c4e3618a54a62318c452a530f8f3e084c74dce9b10fd4c360e281bf08194c2e43980350062005400980110c2e1a8c35e89eea6131ae479053078dfe1c0446e5305851e0a4c1808334a607209c7e052f9a5f2008a6b8cd7106d54bfe1908ac6a5f33dd451352f78cf247860a78fac9d57173c31980dd1d563ad27acc6cb1b092a26548886d10e6019c01a8031005e0054009801123c21a0497c8a430d864bdc7ac889d0c2a234c45b8a8d151231cc51e930514f2444e0a68149036a077a7acd2f715220044009801525f2290c8f0868100ce01ac3218a8d0d623d6454e86c30d0221b400a80130022444c3d58a391136234c45b8a8918e64c1451e4f59802a004c0088a8d0c5a1b0c3248a391eb21ec454c86fb26054bde54891e110e64bdc97f53058c5e074c70993019b1e1bc297fca8d0c5e173c3618681002a004c00892ff14724c041ac833b07a23c9454453038b9e0cec4f289db1d694c0600a801300220d3c9778a3c9eb321c47c58a990df618bc2e7887300ce00d40178015002601ac0088023104e1e3c7ac850d0a8217042e585ab0dde024c2d789f50cfe27440b68e13069e2a0297fc3dd25d14bf612089fea5f71eac3c152f9a3c2019c03588a510e61adc97bc6431d914bb67ba8022a5d746f410a820d01be308e27884ef18454786975887311ee2a340088013002a4bb45218693152221c453680350066122c01191e111524bd63f387f90ea62a628f0c6c30d2618bc2e78a5f14c627446d789f91d423ad47d18e7f105e4782979c69311594bc648c8a58a5df18bc2e78eb518763842976d2eb11a64b7c45f52eb95224ba66d28a88a5cf20f483a52e58b6a19f2971c64902894b861a789faa5bf004c00892dd88a6110c1ac52db8d86419274cc2151d314b66406880b00e54b5e1208705073a043c47252d581ea0e12969c4df0b5a1482968c5110a26301a967c45908b601ca642c8bd1176116422d8c849b1722f445d874f0336362a966d1470d4622fc45d844b089a163c03952cb8ba21a0c70852c982c619f2963ca5f11554b1626a8520a58727944c052c18c66384a620cc4113014afe436840b08220b5423152bd88160b542084cf58f1e1bec776824119e94aee20d8ab0a573215465a887ea56f3c0c20783091ffd4ad6115874ea56710ac1dc8213255d4ac63ce86fd104a1ccc929ceb11a9a28ba793c6fd24a63c9a236c39b252611b464e52af940e25dc39a92ad90c60da2955c56d09e54aa692987329843083461052a788624a9640288aaa53f1c041a089e49eeb1fe437d878f104e231c94f87651eea284c51892a38dc6215294fc8271192231c3c786fb0ff200fc2d2929f146228bc5038a1319fe320c3998cb11ad622a426292a5136e145430d92a2a54b15e40f289ad126213cc2ea92a38722246a950c03f25414a7e41388c70b4a00fc464929f03621e3c37d87f9249a215447589bb25461ccc6238a610dc622a2951c5a5098a1b0c28a52a198564a5a94fc8270f1e1fe417b82ed1ad6283c42b529d983624641cd83990e0a040c0838c54a5370f3c48b52998e321c6c51f52978b4a4a560d88c04a5270e6c17b839ca52303441a1836a98ff422463f528f809e150a613c703184d41d64389074a51b1e7c43f528b8032006c02152898d9e3552943cbbd1fe22efa942c031006a1862941c6cf118d4a063cf8e98a4ff174432d527d8c7e0374707927b98ba0daa93cc63122d549de0f382bf053549d628b8626a4e71e6c5a541eb83d60862938c6310b9e189475c88808f7b263c3de51cb8052009c4788ca5239629da937c7f910a91ef61f787bd119149b6346868f21c949ae52c89a90cb126464c88a64a4d3334c4a352678dfa246a6ffc3bb1bfd49962348cbea4c732fc5d9525fa4be3012930c79d1e4d238e08188e2a4bf467448c4ca390ee328a92ec8311191496e38588e49e4f084c7935259918e3a444138bc69cc3)) (q (ReplayFast.packedGroup 6 0x4c008801500663f7451e8a7900cf1b0c19e8a89002a004c00883a9021629cc526934713de175c31289db13c626241cd89e111ed00c60098011002a00945548a6d0062293201ac9db19fe27844568413151900c6452864300ce00d4018806b0c2a4a142f186b495031eac97c4a6d8026004400a8033150a00945548fdd147a29b451c869314aa29ce36192ee94db009499f8aa88caf297c7294025950a2a240188033004a2a0421e83888bef45d46024069904a31d2017c2530f15009654280150026004401789ff00d22a642fb8025148515d64198c9c804b00d4019802522822a72012c3ab0cae21fc5238c1b149e315c5248cff067a29cc01a801500260094008803304820e64714847b147e1c443a987e7115222ac01184330862209c95c88c70ed615d49504657806a00cc32b45f7802a004c00889ff00d22a6401a80330bee195e3c68799266117de19e83ab002a004c00889ff00d217dc54c887f1492293c62b86570fce2a8232bc7a31532110c5368aa10f46195c4f24aa1806a00cc3aa87530e224bf232bc5cd153200540098011101246144598aa10f8a231c2a486570d724cba536ca991512328445e8aa1230a1f1c46482951c1117de54c8035002a004c00880330df221843a9875110121e340118aa119e61e9c54e406987d201a42fb899304261e7c1d5833d091621fc5248a4f1a9a353c4ae836d06d2060c21d805d058e0b3c135930f22a61bfc4d588f90096037427945f78022004c00a8a4304261e7c1d5833d14e629b4012887f1492291c6a789e118360db41b481af0bee4c3c43087010dfe237405780d7015a29349499347193a27bc35e88c70b4619822fbc183091629cc01282cf0876266c48487fb154901a6109879f07560cf41f48a73004a21fc5248a4714a6353467f8d4f18364a9c1b683690866292c70d8905126a22840d785f701ba03440aa806910c21cdc26484f2835f11f41cd81af1195292e4019153114f15e445445f78bee229a485c0af02a9229e1d58f0d154917de1d58213067a1e7c43f8a491a9e0da4219836d19fe4a9c52889f9148e306c6a6848b14e629b401285f7114e4c3c8a987010dfe15e446e80ad25264742034c33d14da00944f2929f0dfe237408180d1121500be0178a4b00d148ae218922aa06f11f4083839a9bdb3ae43134a4b802a004c0089325206d1cbe525839c80d300bc1d5806884f31c443a94069802a004c00880231e1a2a644528069006a01ac01987b50eaa20743888750805f0974542801500260044521802f147209e455242fd928e219c4f28cd319c229242ff836d0e5e220a13cc0110026005452183ab07d2122c6f6887f148e369c13c8a4d05fa4d1c4f786bd205a29529a3c03500624d1635193178bc6185a546c6bd119623de32d8465029e102a17ec015002600442e688f70d464c5c4f742798c820eac6f6887f14a227e46a38a491a9e3324523833d14e6009406e927d06da0b2c13c82fd0d2a1a4404b42fd9f920b2c8c182fd11f2264c25381cf0875129e026812e85fb306c5398a6d004a44bc64e81e503ce11ec3768fd505f909e606e863f14e6009470285ff030e15e404bc43b11d22662017c3ab002a004c0088023005e37b443f402f802a004c00883d900462a1422183ab067a2a24539806900ce00c401780250066293c5238f3b18ae306c6d39345028605240ec862d268e129c19784b7081610241598097194205bc2ca856115321e6c13c828f0f5e289c37d88271ad61d943228a8d15221b0c2888c5b22d509e618a8035005e004c13c825b0e2e20f43ee87e710be170428e8540a68f004c5428443151200bc0198289052608e41cc846508120c1c3d7825aa68b291c60d8a8508860eac19e8a89002204041cd8465081606ec08e53439312294c44153418c62220299fc64926754cf637d8940a67700c4017801107ba05340a481d9023929e63248a78a62b1a6c45445f78c5a005400980110d0217dc9428a4c950b2a1423a9314a67334b452a5325802a004c0088693264a178c526449f870e127c1c451e38756478a99bc4c70a9946fe36291bea66b0444312533391d2266421a4ded8f1a00d4019879b0f2a37b2998cdeb15394cbe33b89ee9e4f1e74793532390fe4c7648c8a46a637104c80c4d1b84820ed468d8adea623114c1c4530b887a1022679c8230e0633ca97ac7b50ea13efe23c8fbea5bf0f0c93e4d79905a35e2544c0150026004452a8a891a593e2e3188ea09d9315cc2ba8eae9c73061c0c18ea0892b29444fc8a4f1e76217424a86f695130054009801115124c445238da725ea21cc23d846f08ea11f452289fb069e28f471c8a4d1d924c2c3168645152228e49918eb49c730054009801115124c445248d4f1a9a291c97a802310e229cc536803500663e2c4168c05193a38e454c91850ea538e600a8013002238e4011833b14e629b4012932f233a1ff43fd89191c3645d406f820d06d93e2e9988681002a004c0088a89262229444fc8a47149e3cec5248d4f199235347c58023067621c45398a6d006a009401992df0ea62a6498e918321c6301464e932f0ffa4c6c06f8e1aa5bf0054009801115124c4452388c726624bd496f8a4f18ae3cec5248d4d1f16008c4388a7314da00d401987e7116621542cd8c05265e2a643a88ca125fb2a8400a80130022) (ReplayFast.packedGroup 6 0x353c1de8a4917fa4a5443f53858022230496e8a45004621b4438808b270a1ae498f938d88de233a9c5c4130676033c1bc8a3d077a0daa9c4c1d314f123be47789a2a70b21cc33c8c63270706340b653818f421e6c4ff822b14014de60cc86b10c1e182c29f533985a60ac298fc01127110fae1f59384a52b1e347ccc787144d382e198828887d70fac0118453069e245c1c28011011627ac70588c103323e6423293389f3300441a78d25081205bc1698c369c170d3c5ed8e0b104a28fa1f5c01107d6114c04683cf094a4e0c4fd834f1f3210244608bdb1ffd3e66008834f1a4a022c4f58f99031e05bc2048c37224f0b4c1c44f998022022c0cc80fb0d4627bc0b78f9887d70044229808d07d6449c1e6833305ba22f2893c01107d6114c04689eb1b0222f45ed82dd0b220ccc039881b033208ac1c54ec38b1215021f5c453117e004422983eb09861a044f591272016022c0228041117a344c2c8881b05c20a241c1838b13fe21b406781dd027a03d46a88a4d148229545ee83b51d850fae22983d107d62902893c453224e130c1e88a411b020fae1f588bca24f114c0ca88be9f3334947cc5063832a07727cec18f02dd3e6688e89fa9be73fc451347c187560cf47ce887e87db166c94a434d804628fc41287e7006e279c4ce87230dfa1e6c40b8e91119206c41f6887f257229245278d571a9a1e8c79d87350e661f1463a885703ce15cc26382f311d6020c6028cbb138a25a4498854d057a0d3489343ed947e2094464847508de0eac4fd8a45147a0d3c2218e0a87d72f6c1f5834f13f611d451f902300450fae00888b90b222f6c51f87e713d600dc4f3899d07da344c0398a0100460b8437e879b104a0e0c1d1887f257229246a687a320c61cd463a87c51d2223247058d570ae6079c17984c7036227ec4758cbb07d6271498f43ed91721a045ed8a3f0d5a1aa40c78199149a27bc95b83850c76174435e89fb074622045248a4713c249fc32c88cb118e1f041f6891897b700443f389eb1012204460a802308b637cc520938b27022f6c52286ad186e066452689ef070a0e247cc823107a628e25edc0110fce202440889eb182a008c9c08a451a7611bc00888090046122c410938b13d6305422d880f102201140238827144e1c5c3c5878510d6295468f937913de41943d786b9046219e45ed8388a7170044011887110da0d3c4fd847511924e26410882715d6289a8ecc38507120f541184df3802201144f58c1508b6008c407881110121f9c046804127020cd46f991d907064e2411851d98022116c0238041011e0f54118838901ee066428588bf112a3c962e5853e9be700443f38023101220444f58c152702291422d808d011e21cc19d834f23b227ec1ba83d714723c9445f8c3713de37cc35e907510422332792c8b3112a184c52a8a4d0d8618bc2e78f24a3b3004419d804508de008c408808d09160cd44f58c1508b6202450087e7008200dc4f3899d2716033c07880f706f628e4526828903a618f41d789ff06421e7491289a3134a281c4978ed71e7604a40979327206e0e6469b8103180a09848ec538b80220114020904d27131edc14853818022116c045808d270229041e888d3117e06540cc84bd070a4e1e1a78488a70328043cd9381207221f29c0ca010f3629246a69381270b27ec9c1cdb314a94e0622d834f27020f3411883890332062c45f84a51a494e06008834f08b628040228041070a245c0cc818b040e08c445f8d25190612a451387af0521382e008808d1ffe382a9bfc3f526fb07b4124537b8daa11cc467537980222914045808d13d6209451f8c15090e11bc6928d1f02c627ba9bbc42b1161308627884ef18414dd617b80668213042436a862494fb08fc53e8766834b042431281a502514dce2e785ff04264dc4277836d06e2218c1a18e390e6a23941678904a6e308341a0836ca6df042c094536d93aa17fa994c717107e4ca29b5c6cb1d9d4da6402842d11554d9e6d39352a6cb236c45e5363884e08541b84ffb9ff614fa917c4f301b248ba554d09d118d095612a830f15514d8646a84bca6bf14342e08540a6bb2b6c14453598d264d629adc7ab0a814d6600a935790ca38429aac47318594d4e2eb86bb0c494d463498eaea69f234c44d534d8b9e189a9a5c7050e0e23929a4c677268f16f43ee533f83460694465533b864210ac7e05331892e22ac997ccff13414c96808887ea6371a0445452fd8f6a1d5297cc2f725f107be0f781e506d14be61758496a3fb1c448fe52e99d96189a942d31b0711471e2248388a30b18cc75a51418d1622b2548c5d10d1617f2008ca9100224ba2759c42706d20b1424b4e5f8d263c42713c94b043138262d28764872f0cf41d28a5f14ca25dc76b88f506d2397c1cb4d35934233fc7004aa9860e1f7a552ccad04912a861888486953b25dc76b88f506d20e6412f8a998856125a544c20f238d2a162148d3494f3220469e849894e70e942338e2694db1bfc47248f78df6289a035c7ad113d019e4989296806711bc65f40318d7640b200ac42b01ba1a4c00a40258616104200ac36b12ee297c70040138ba218cc70986cb1d6500465428011002600540188a430886009455488d3117e1a040198fdd147a01ac99d8a39152218dc033406b8026004400a8a550c5a110c46988bf0d02))) (q (q (ReplayFast.packedGroup 6 0x143426a850b279e22045248a471a9e369c311862910ca040446593d1210e2bba9e8c0a50146021c0428089028a052c06780f523d20db4109846f15e60f6457f53cf814a028c04283a3076e2bbc9e6c14b029a02ec08e4f339f022c4c05480a501461e9c79c85450a8e2c0c28684e90b9e37244ed896b199229442ff8881019e0e8c1db8f32a797209c58d53c980be30ac4e48c05267e47729e3c0f50c254f1639b886306d94f0e05280a3010a21fc43e83a30c6218e45818aef029a052c074811ca78315149628546a77f202c27f87dd0b76139a9dec7a9103d4eee22b8a3aa77311247f353b78fd21f1230fc8650c3d4ed67b98b78958f007c07d417588ce0d14563817507dd4ece15787e2a7570e1c1c1819727554ec61a78383275f11142238072a75b0d4438a838707061d3c3a881970b1e4eae1718072a7530bec361919b0b9e06b431185a714514e9e36188c70c46169c28b53a58f3621f232ec6850d7a1972617c71f0f9e0b846178cd69a3b0bb468e53a38f5a331a212c8a9115a1ffc2128e1aa74321b4205841103360b54039539f87aa0f5c028539d8882058c0ce539b862212240498844a24b16440cd80728bbb17748925399869e4b529cbc18902dd0d2e4f0865924fe232c2d181a9015e05dc17d89071976301449d88e5233a05541a589e4a72b1af4715863b1492294479e8f3113c227e4278927f1196460c37781a905f6305a9c9c44b117942963308659035205ec85253919476116c45f538b8c2e1d2c1c45363849e1e0a53cc6e50dc229e299ec8c91a6e4cfc1778c04a5d700b4015873aa5cb017c5128806a5c32fec62f8e3a9b7b11d46088399104236f296cc0ef01ee05ba969c5e325ca37e2967caef0032006c00b8a38a59b0cf499e5295867a0e941cc528b8b8a1a44751525183a21a5437851a58a8e4b4c2a15187832e03e2558cb3f16c62d9c5ac8ab116ad32161c380c118e50826262820880230044642516180224b3263fc01118fd441600892cea1ab00449454d138022344a869c01125b1402e008900aa1a3004486a4d8b8022362a7d3c0111f4d430600891a4a12300448694de58022379282cc01122c13eee00890c09f3700448824f9980224242046c01101193e3e00890588117004404540438022010a047c011011d01160088044808f00440234aeb80222baa6f4c0111f35335e0088fba98e700447c74c6b802237a261bc01119ad30d60088c36986300446354073802201ca60ac011186128ee0088c1493df004461a48f781ba074c9b89363025e461c47d804c8db3066c0c7840c869b4bac7504105869a190c0824379a4a2293a082c01114821b64500802320b204121a6c0110db228048688c7310e6011c02089eb0c2618442c789ef182a008c1bc88bf11ee151451d834d148128ee008886d14aa21c404580430082234c4498a4503be052c98f86c3119a4b8407c49ef802231cc43990d10c22163c36c84e914aa184c50087e7008e010407980f7032e28e451e88bf11ee15143c6802313de283462388f5149e28ec52088d30f6e29144ff8321252928ee31c887c93df1e3439991530df627fc3d78a2691ef004404785ca8db3434443986d90ad6290236cc011011e31cc40488130ace27ac68990d110e623dc28386170db2062c33e48f7802243446398813011e20242b38a3f10e619dc52a89ef0bae00440118f99067621cc0238041011e2fa4283862d0b96150443e87a7149228ec513410580223e64436887314aa434463987e710e2023c4f581050bae27bc33c86770b0a159c60a87cf03162bac30b8613144e18b447b8c5f1cd10416639810506994e1632280f8820b00444368873008e29547cc90d118e61f9c438804513d62f6c60a8a3d020a184c30880f309d228e431c8e0f1492353439991530df627fc51387af0f0d041600889eb18e630540b98bdb147a203c439804714aa3e6486887e706760104047803713ce2674316864510fa28e42e58a49149e291c52883c31a9a353c79d8da71a8e23dc30b8541019e062c0d2937106da19e4109821513de27fc35d93530f5e188c0828a270a224b4446e882b21c6386a47bc01110da21c4022804709d214d4399878711ed0de6171887310363eac28186110c2e19141bc80f8a1a30044639833b13d622cc45c8f9b0d461ab4805881513de008c51f8a010dfa29542eb90d114823e6481c9379a63a21f2868c01118e622cc4f588b900461a8c4f78a550d761ab480586431da64962639ca550022434452080231f3231cc81c887d14a227e45238da7011e1aac2e586a313de1a0402180470082175c35d86f103924de496e8eb514714b763228144a1a329540088c730d5a022c4f586ab21a2077c522808f0b961a8c4f786810046010c02380410d764de432185450f6e27fc19081451472074c31b86f113fa23d494ac46f2449434600888d321a131ce46092dd18e60044439808b008627ac32186130c22065c1bc850300e6077c51e80f908963f6400389fa98e7004404688c118e64e1496e8a45004621cc438808f14824a54316938b0c2e13a47cc887d149235349c787e3147e38ec2838a00a71f16042b24c7385aa31ca19ac2db06693e66008886d10e20114023878d0f2a3e629c5c379271628f46a78a491ba6295294ac01110da21cc4388045008e184c1bc938b147a) (ReplayFast.packedGroup 6 0x22045238c1b1492353458d879b1ed2373c64188631626238c436834f1c922bec28d8dbc91c7322458f943715fe029c22980a50b3a2c6c3cd87e706ea2c0c31d84b9074622045248d4d0e760dcc8158aef0712033c9fb4373a86e2bfc3f38c89163e0dd4581863b014a114c053859d09720e8c4408a47183629246a68b1b0f360f348158aef0e462abc04c806314e2081c1b982311b9e07dc430886308123f2457d8c1108ea492c416839b11c630122ced02b15de322458f8375160618eca1b8aff08a61c8c304859d1d7a1f9c6c084a51636391475b879b040e21f46e78a4910c233249fb85fe9d7b50dc57f84531d7940aea1b8aff08a6029c05283cf09721194302cd2d160d16760438085270d0dd6a1b8aff08a6029c0528087010a0dd41e7939927950dd6a1b8aff08a63af48df8c89163e2bbc320943715fe114c72785ef0e4618247b4806300ca2c6c40d879b10fa29245278d4d1e76315c9e984e90b3a2c4c90a903f06ea18144f581f520b640aca1cca231bad4856274886b242a4fda2cec6fb104e320c535876710ae438c26282eb058a097c19184f30b3a25c29fbcc89163e19043cd887d14a2351c5238da7183629246a68aaf013229c458386c3021608241db8eb51e66421c463812910c2176c30f882d03964fdc39a53d399122c7c5778641286e2bfc58d879b10fa291c6d38a491a9a114c727873310c22c1c361902c8c0b3da481f837513d6392482d860507110dd605380a5010e02142f290570c2e0d3c1ba93cb891212e28dfcc8927c1429e6a687329d7b1c8c30488c09c9f1c8c3048e4e9cdb029c0528087010a130475e84c2946b0cf451a4e67803e03e2644d43715fe32245898b1b1eea209c59188d31cce50e2644cc891606190ca1b8aff0152028c04380850112235c3d58ed3160e0f441ed83dd0a8e151446986c323d22bcc57784e90a1a2c8c58d863711c21e7484393d322a53226a1b8aaf0132322459188e10d2622a452f8a6313a227e458386c30c5e34b473f8ea10de2460c8df82fb1eee429a644cc89162650dc57f88d31a222bcc0448087010a323c8f48e67014e029473684c30886487c57d4e6d84260e8c1ee8aef067a3b744b98c1b1cda2c1a644d43715fe021c04280892796516c5918c8f23d22c6c3c7945d07460f6c1ee8af315de090419e821319115176a1b8aff28b62c8c46980a7014a39be26184431cdd516e7ba8b1a99133b746449448a8b31eac3c054258d86173c34994250c45515e043808501121ae435e8b0b287619e2a2ac2c9059e1272a29c57d0aee1bdaa28c2c70649513e364944d88e6232aa25d43d046950ee2b1943aa8931bec3b3535987764d62a23c5e31615466e317919aa88b1fbc37e8e410e6a510e2098207070551061e3928ca87f1ff470d543d814e028c14981f5052150ee042806128760074157816ca877021c03189eb02d60ac2a1ccc95160d366e23789e31b5e23d44fa8d9aa86f36945835435905e2172a19c18109312bde067836b01ea2bdaa18c08900ca178c2f385e50aca31dc4f5542f8d1e1a3461550358a0240d2a16c2b12857211c3ef5429835a1892a13c41307464062a12cdf713b533ee66489d11492297c4638cfb10f9508e2e78f30a84310bca0fc69d1159507605280a300c205340a580bb01fd506e400831f10ad50663d2889aa82f119467454158bd221d2a09c3af01ba10ac19e8c4127fd50467b48821104a2c5c3ef8ab31f6d503e4179016a81b4cf424c540b885a200480c51b98b5246e2654cda71951312e2f58c4aa81308941c44d6788e2359a476c7f90f3623b2a03cd7315214f7e9ef8a48a80b106c455540381f60e22a00c59b0b5221529ffc46f18894ff62b18676a1b3173c6d386230c4a2abc04c86fb09a2231c465882f105a06b486c53fb864212729fcc4d910e94fde60281e5126149f63f48dce9b1b0f0c93e80dd1b194fd60e586f0a7e7138429053f18592125a9f7c87d18be1cda9f6c0a90146141c2a053eb9f222c0a9f4c16b081d4f9e31a8b06a7cb1fbc39a53e3845640163da8292847b200c45441f394e202644828aaf03e608f4472429d9a9e33fc219900506e107ce557809914e2241470d88e512c20d0414e81f2a7c32c7c6038b06a47b05f491e85c69bfb1fe46fe4f7d8fd63df29efccff27bb1a2c4544f699ed22c6a9edc6931e3d3da67388f68a7b3136c2854f699ed2231a9ebc6b91d214f560b5867ca7a735344ed53d193ca260462253cf94b6094a9e1c0c7018a21d28ffc0a5014602149e64c078c6a301a79cc7a71e713e061a091fe9e6711ec41788ce9d8b13a43a64dc189d23704454478990d21e22603cf8116262abc05480a314e23ccc58786c3279e1e343d793c315e62c6c5248a471a9a369c60386290c4a231c28688610bb61764416853f0a2e13a44db8737041624c2603cf8116263ccc9e7878d2786291c6d38a491a9e33246a687af15e602940518101180e0e8c1e58ec4980f04045898b1b0f5e2bcc3c686c3161e2abc05480a501460264043808514e202240858aef028a033c088810f180e13a4104853f0a1a188c2e788c7160620bc41680f5180a47a49b88930980f033c04380850112301c2ff8b0301ea47a410993c4980f2abc04c8a7110c217644638737105e20b41058c06a79f3ccc3618b0f0152028c03285450a8e)) (q (ReplayFast.packedGroup 6 0x47a2712c7a510ee227a711c1f70461376622488c0992723e402582689913324c29f4c7d8c8a184a536c2af0fbd269e07a838891c310ac95992c691bf311c6ec459d999235342ce465d87a6191407a8fe28c1319047344325810e021404486930d0a511c58142ed8932127417683248be300740fa8c728b3b31f42fd44a7867a0e721b9c70103ca1cd2032c79b0dfa49f2003c723014e028c043808500c602246448b1f06e647a432e8a49148e353c60d80070f1a1e7c2ce8af315de0edc19e806506d2104c71f839b073a119423a823915f60a3411a8a5706aa1022032c0070b3a2bbc6448b1f0f3e2bcc3c6865d148e306c05380a3040e269c14682391c7e3892003c65d1492353c0448087010a0dcc8f48c89163e026453888df15de19041e1806515e6084c003886110ca4c3c9f7836906da3b74167857b099248ba0f9c9b309e5001e0448087010a0dcc8f4806515e6322458f88df15de0f0c0038b2303e6218c470930e83e729c404c8c89163e0224043808506e647a446f8aef078619745248cff000e2c8c9538ff51a9a01945798a4b120a4a7c1098d4f155e0db44f280d114d9001e0f98c89163e0224043808506e647a4032800715f62bcc10988df15de0f0c320865d148e369c5248d4f286e2bfc5578a710886129c1b680d11c9e4c3c37f919d136e4e9c58344a7a86e2bfc6448b1f0112021c042837323d201940038afb08862bcc46f8aef0786218c727930e83e70224043808506e647a4032800715f62bcc32e8a491a9a50dc57f87231dda1f9c0f98b230c12110c46041f383e619745248d4d0112021c042837323d201945798eed0426322458f85f10af61bec46f8aef0c8229444fc8a4f18ae33fc557809914e23fd49538f75253e279470d805f068623744e484c50eca20dc73690e083e719745248d4d0112021c042837323d201945798eed0426322458f85f10af6293c4ae8c5711be2bbc1e186fb14fa001c6a78a5310ca13241b4836d08260b3c06c80d103e6393c3f78b2280cb322458f80650cba29240448087010a0dcc8f4833f1cee1bec4f28a47094e237c5778d4f078638b47df864118362634557809908ea3c84608839b21361af47ea88311c463014264893712c64fbc0d3927707e939de6448b1f0cba291c03284a711be2bbc5248d4f0112021c042837323d20f0c7168fbf067e097460d898d155e026423a8f2118220e6c84d86bd1faa301465d8937195a069c9bf44a78d8e3c82032cc89163e237c57786410cba291c6d38afb00ca1b1c46385a7210e2c1a032cc89163e0224043808506e647a446f8aef0cba292467f806516464a9c7fa8a471836026453886ed100630ac2534e6d83961b248ee4e459072387e46482f72891129e1e18aaf0132129a376cff507862abc04c8a7111521a5c61584a7867a40dc996406584ba0224043808506e647a46448b1f11be2bbc1e1865d148e306c5278f3b1492353ca1b8aff0e46018c032860908860cf481b8b1b094e033c06e80d11606393c46088e31036387c42b86ed042a0b1c1b44e1f8cba291c60d8089010e02141b991e9067a322458f88df15de0f0c81b8a491a9a2abc04c8a7110423f54a188c050c2e467470f44a78cba291c60d8089010e02141b991e9067a322458f88df15de0f0c81b864114a2351c5278f3b1492353ca1b8aaf013229c41b6836b042a393c47186ed10ae217c7ea908f197605fc47e84a68ddb2abc04c86ed1f69238e2e1882d2571237ea1b8aff0112021c042837323d2238c7368e77067a2c0c08f865d14a227e45238c1b1492353c6a68c89163e2abc04c8a7107563f2446f83d915e6084c1b680df01ae44d44f2919d125224fc08981d52526356460248df99122c7c0448087010a0dcc8f483ab286e2bfc19e865d148e306c5248d4f014e02940518e45040e084c579828904720e641ce8465020212e446f81429cef2c0c32e8a471b4e322458f86c324f234b41c985cf0d8619745238da714922abc04c8d2d118e279437d86fd21b24ea2736c645237d391619e80a7014a028c3e0836d0826033c25c8f1b0285238e64493e7163d19760448087010a0dcc8f48c89163e476c577859d27ce21f22cec37319122c7ca1b8aff0e46018c3c6879f15e60f64a2589a686e7322458f943715fe0294051859d160619741b98a4911020e8c1db8aef01ea1816322814c86eb108c95243739cee238ca1b8aff19122c7c1b98b23163623543cd87f91cda0dd41d1882125721b8c4634375a86e2bfc2ce8b03010a021c04483731646238c3428b0b0bc61a044f083750c0a3aec33b4e1f89d21cca302ccff06e62c8c3f388ab08260214043808911c61a1458585630faa3924302846508ea387a1bacf690fba1f7c1ba945711963c842328f0691c733fc1b98b2311c222a232ec0a5014618b43208f128b3b322458f863b06e62c8c34988ed16350dd60a78087010a02242a4865d28762c2a1b9d43715fe1c8c30484531182322458f8375160618ec052943715fe114c053859d09720e8c4408a4919920f345798b1b20562bbc557809900c229c41b988e30422082c75b838901f602f42058afb18223efc7224eb78c7622045238c1b14923324557809914e20cec1a7903715f63044722d24b105a036a471c7e719122c7c1ba8b030c760294a1b8aff08a6029c2ce84b90746) (q (ReplayFast.packedGroup 6 0x39260038b0f1ed20c947a6874d21d21a0458384e927d5381e571825d13d6001c5878f69010e02245898847191e2c5c1929206991f209c603c7a10e06346a571c089010e09740038b0f0f4e211c5838007161e2c6c4f58f691d06301c58b8535064a2b8a4f5cc8f163e27ac70389eb0746001c58780a701464f8a647c007161e1ec4583943715fe323c5918ed1139a369c3618007161e3d1c5818b070b9e1ec477480a90146188c2868e4893d73ba40038b0f1ed250dc57f89eb1e8e323c3d88b0316462c1c76885cf139a369c73886231ce6143443b8e810f0139ce0038b0f13d650dc57f8b07191e2c8c3d88ed1139a369c7a38b031dd239c47b480150fce1d342e780a9014602249628e498a8a192475a8aee93d727ac0038b0f1c5f1e9c5898b1b104e39ca4f5cb1f286e2bfc7748007161e2c1c6038e930a0e13ec5818e2f0c9639242e789eb079e220411289d51da93a4e58386c3000e2c3c7b4874d064a3a4a717cb1f16062c1ca1b8aff1dd202940518c071102192c52383cf01ce369c7174ef78d263e42768c0150fce001c5878f690e9a3b442838b029b37042c0e986c31b36466a774c007161e4f9c58f8dd39e8e374c5814e85864a3a1276cc7e7064a3b6442b4ed5800e2c3c7b4875124aa0e1a768c007161e3da400a86930fce3b147c84ecd88563af61d28ef69d77033c3014ea79d4e0da273bc4130f8139b61aa88749c9f48c48724db79a3a50d2192c007161e1f9c40483249ae3007407c4325964600561928b030d2600545838d71163e2c6c6db862f000e2c3c4e88d3f1f2221f477084e90f422c4c7948af29ae32c6c5838d7110ee36545894d71960e35c400a83d1064a2c0c3178693000e2c3c8af8aef11521b0c709ca5f23ce298a703c3b515e535c67a98b06802b00546b883a30112021c04291e9064a0ea45778649283935c60448087010a47a41d58b1e802b35c41928b03002a374e3178b069ae30c9458188978d26381a00ac32516061a4c6db8d71163e0224043808523d200541928b030d263da44bb8daf160e173c7098ea11f222bbc06784e91ba6225c43a887716260cf4a12891b0eba39fa44bcb070112021c04291e91606029405185eb112e38be0a181012335225e0038b0f1ed20294051808507ba2bfc08e842b067a05141b48897040e1d426e9cb07000e2c3c7b480a50146021c042808916164d4c0808143028a0f7c44b888f222217b443a4d758b9a21d26b8c325160622be31d8693180500561928b030d26021c0428089002a2c7c31d88af23d20eac6014aaf875647a2457c325160618ec3498007161e029c05188a914be34fc440887d07460ed43c68ee915e501862108d70802b0cec1928b030d26021c0428089002a02fc1ab80c506a62bec8f48421115e297c4bb806115de1bb606e83a906d5018605280a325c500560038b0f0f6201841a78afb002a021c1a8825310da3da458d8c111042209c3c18b12872f106c97f4061802a0c945818693000e2c3c7b48087010a02248f48ecd00c22bbc31e80dd072e1d442748ccb1ed200547668007161e2bcc0308aef064a2c0c0448087010a47a41cb8751067635d42108afb06aa13ec4f54397800e3b52030c089010e02148f4832516061a4c1cb8aff26ee297c4e88060872f0f743064061864a018407f80151d9a0224043808523d22bcc5818693000e2c3c7b480a5014618341ee8aff08564ddc1cb8145112e2c1c9148750872f040423783968c1b018407f80a5014602143764015864a2c0c3498007161e029c0518087010a02243d9860d23d2005457f83db0526081c4548a5f12ee374c5578aee9ba70cec57bc3a91db900560448087010a18348f48007161e1ecc19d8325160610ac6068a5f12ee2bdc1d183df002a2bba57bc33b014e028c1498207074a0da2557c0610c1a03fc05280a3010a0f7c376c11d02850c960038b0f064a39da306c007161e1ecc05380a31c5d181635c8d28864b18147368b130112021c042832523d22bbc3208e0f149233fc5238c1b115610c468586ec8c0b2abc3068007161e3aec5578af7043e27ac074860495ef02240438085064a47a45578007161e029c0518dd3200a001c58783a302820f647a18aff10fe10ac19e8a491a9e2bda6e9caaf0c0a18361ec8aff0112021c042832523d2183452f8d3f1ba62c1a306c089010e02141928e4e8c0b02940518604864b3aec5578007161e08ac724832501ea0f4c1c34325800e2c3c57786410c1a3d0c192887d149233fc75e931b0c213af60038f008c1b2bbc3208ebb1c92001c5878aaf04563af43068387284e0e2275ec007161e2abc1158f6925e93aee0038b0f0a022abc7b48ebb04564bd275dc007161e14042f28ebb0c2e184400f806127093aee0038b0f0a0239b45578f690f6a1d447ab864515de3cfc98d8a5f1a7e476a717c22b1c5d3ade21088aa9cdb2abc0038b0f0f52021c04280891e8e3ce428393ed163e18b43228f290a1a2c1c57791e923b6291c6d386c3210d2abe5798aaf1cda2c7c3d08b1a9cef3d1c58f4dc385960b1c1324325864a22a45838a5f0c6a370a557ce6d163e2bcc1da887f149e3cec5248cff114a2abc05380a5013229c44548fc911561a5c34c841316362354471940f180a30ac18e842d10be2bfc3718ed09cdb001c7a38b0e99d708e46754e4f981a) (ReplayFast.packedGroup 6 0x1aa85bc5b309ba159285ac0210abe0aca851c8770f5a1e0a847c21f20fd41f61ab8355147941de3c88f3d0d06174441393949da306ec7685059838a4162833c7a70f0541660de8678a06b058c207494f929e252253ace1b120a32744a58a75264d07b652988f5148e306c524898d19fe106c1a28d17280a48b484d83f107de15f40bd87eb1c364be40f69204a057013c325490b8cbe19640d5890aa00b07040664fb587be3f8a791c475068a3c8a1d0c475068a0e827bbc11501153da67ba8b669ebf2c5c3784f57849a0a3a7a9c62f28493d1e4188b648b4726a446588c70cb20bec2d18a289e871bf48334f3f89aa31ea79cc34516ad3c6e2c185669e2718bc35d86ee9cab0e9472a4f078b9e3c0697888a89dd32dd41098b409db301b435b4ed596f61fe45ba4ed1818605b2755c3af23d93a9e003801721a9396637d8e588a5b149c29685929d333a1433f8677031e3a4e2c486b69d0b16ac2bf85ca9cf737ec33f86771ceb063c2c686b69ce718f40e993011c2139c606e83bb1cf5390e0cb846282530e94317833d021603740e98c451c8604a2620cc41188939be00380190036005c5214e498a4238fe2a185450b0e142a717c7e70fba412a70ac04f0525381e02782909bbf0c3c043c007010d374e50a88a89b7b0d146de4d9b90c242fa67ac7f919e933ce3cb8cf29b1b097490f4d618fd24ac2587c71d161d2c0e1d793fe90870cf458148418fe63a623c4c007031601ca3c2c7890f091ace420809510851abe357806f0d65346e2eb90c49997435c85b4c218c7e36324cfc637133d2c8e0158c20963f1e6468d4b1b807e4b4258bc6331eed2c4e1ad921e961f15449df4b0787824c3a581c3a91d55250e04e894295ff136c81a4afb9536446a579c6fd276d2bbe3ce923a95c7134c85a4a958b7a41da538c79315290fb605083ec941f00fc94b49eb8e3641f24bdc71f27650b0e26392aa83e30b0c0f84979860e428a306c1f726710c9638b9298822f150c2d685468153001c00c80170036289a053c0070032005c00d8a448147377c04cc007002e006c00c8aea8113001c6b0408780324162042c63b0d26340c44240159742466c5d74007800e2c3c717801480c7236c45f4015802a2c8c0318089010e02144f591e9000e2c3c7b483a5067a026458f80a30c5a22045248cc91a9e045c5818b071d2613a47c88681014e3a143a740a78112021c04289eb23d2001c58782070e963a9a051d3e10133018c4f58007161e3da405480a31e8e2c6c05382070e9e0c9458b809915de1924a0e854507be143457983210c1a2c4c3cb8ed9141e3be2306c09915de27ac0038b0f1e8e1924a0e83df1ed2029c103874f064a018c00a8b230112021c042848b10ee328c45a8487243e211457d93cf0f0502660038b0f01322c6c7a38b0300c60224043808513d647a41d28d9b160d029e04c8063000e2c3c0448087010a27ac8f48f4716060cf41d280a715de03740e98edd12f6351c71f8128814f018c0038b0f16363d1c4f58649283a0f7c583846f0d863a0c4678b17064a504204cc0071ba62c3a00ac0630112021c04289eb23d2001c5878f69002a10ac3f38e710e9e2c0c10386931af63af2031c089010e02144f591e900c602641d48aee8133018c1d18099163e19248ff40638112021c04289eb23d2001c5878099163e3d1c58187b115fe3da403183dd15de0cf431e80dd014e2c8c00a86930fce1d3c3a6820709d2332c76e40a781322c7c57f89791c2a234c72480a5888622fa031c97901322c7c57f80a7014a018c59188d31cdd018e0448087010a27ac8f4833d000e2c3c5838f4716061ec47b48063002a3b443f389d70e9e3384103822f1dba00743068aee92f3001c5878099163e3d1c5818aff07b62c1c2e780a70f62028c14982070112021c04289eb23d23b5419e8d1110ee234c8af8b2315de1a4c6664099800e2c3c5718af30f6a026458181179ce23a1458340998112021c04289eb23d20eac57f8007161e2b8c57987b512f22c8c31d8089010e02144f591e91ed2029c051809914e2381c34086830d221a545858881149233246a78117040e0a4c3a7875107b20c9427489cf15de363406e82cb0bfe24242e6899b0cee4c2421d41178112021c04289eb23d20cf40038b0f163617bc052836d06d23b74067841315de3d341ec941d162e3fa441281171191381e0038b0f0f6a18ec0448087010a27ac8f48f69014e028c4408a49148e332460d8e07040e0a4c3a883d909d23d7c5774e079a9e0224043808513d647a419e80a7014a39d41b6836915de033c20983d91fd23c6c25c49798c76001c58787b50112021c04289eb23d2029c05280a3002a1a4c3f38e071492291c6648d4f183639cc19e8ee915de0f641498291040e08e41b680cf12f23fa2774c089010e02144f591e9000e2c3c06e8edd0c06081c27487549dab001c58787b5014e028c0438291287a096a739c089010e02144f58aae9c0f18ec0448087010a27ac8f483ab11012b8e5718e071ce62c8a73acd4f19920224043808513d647a49ab8edc9ce700543f38e71160618ec7398a4919923b445834e738112021c04289eb21fe47a2738c007161e3da46bb4e0784ba2c6c7038e4995f627ac90f4e0795fe110c5718089010e02144f591e907821e8443f8a491992381c7248e75162d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bbc524548392962412a40c56321c951fe00b8046a8fb006c00b801914a951ee3d08b4ca8f3066407d54778e361c64021547580da08c2a39c2d9066551c66808d16a8df19f433b81bf0dbd39c6977810b1dba210c34986950d2239c410a8096a8db173c4a0546b86020ccaa34c59111a651a425f84bb032a0f7403982d71fa61032a34c59105ba01cc36c82ff0665519e1ed84bb097a0cc40ca80729bdb1f843ee8203056115d641a8574892718c42e78ded25e912460788384891b18d43618693092622b4246934114a227e42488d2c891b123469644938d261b0c52f8a631a7e27e49a08d2d09261bc2a32c3b1170d383e31f8e0ea8c70eac43f465f8d16197aa30c451089e01ca4a7c94f0cf14cf62f18df9129f19dc0b1855b00e5097e21592f9092e0da4759825f0492253c10c51938856268c52f8a990932303470082c9267a06048c9545f90de1f9455b8978a8bb17a42f58a26a8b719246994d5b892e356c1b450078896401aa2bc3b707622caaa25c8bd11761aac882544785aa0ad2a1ec45310da0e0c45e8d8105c2164440d543b90ee1eac9a75437843e1d42a1acdd70fbd50c646990d0a85f1fa45d4522586424892a13c21d070550761128752a7ff30445b8526d949233fc92593ff24da50464169282a4db11e4916926d193a10929ffd24b149233fc91688cb1a6e1b4464e8c05285e10920f6c46703d90aae1558018a7ef0eac5ae42e98bc6427417493f19e422dc29f6c873044211641c452f18e064bc29f1cd8d168d39862348e609a8b4f8c22c845b1a894f8e439838927c6181c68988c0a7d7103c0de816ea7cf1a1454653e390e603dc1c453d3888210fc03953cb8f4e028a8c5c8c1210311347e3c44b00e5370e45f88bb089a344a174cbab05d22ea45118e909a8b21bc0398d1321011b3e2378b8285d3178c5d18bab05d22e949e98a4f12ba292467f93cb0bce179452a8b05159a2a3c439886b10de0abc3678465119234dc4658821104e20bc3688c770fbe2e9c64e87e721a620244058173175e42dc45588a90f161a3411c824d1a8a386c6e18b468d9f295415784090822104c0c6816f21a6024c4bd938f0ea61d3410382250f1a1f045ae42e9a7a6293c79d8a490f4633fc1f485e70bca29540f185e317462c14566872323162eac3cd93e308260ba45d493e5104223242378b8308863f1c5d742e98dfa1fa474888250f8e1b44367885705d230144b182bca7cb21bc63b87df13de0b8c2c2881ea7c721cc20484651446232a9f0d09d1b090f8e1c183e30711462e9f085e70bca2954157918aa7c3288c46353d3a7964f4c5d28bfb17554f4e9e9878d10de17949e585e714aa141c3a8821f143b28745a34d45a7c22e9c3c685e70bca295443781f5049a2d1c3cf8d4517494f863c685e70bca295443787990f222d1c5d2821f1a894f4e43f93cb87562d741d183b1076e2e0c597843d273128a64648d3714514efe16793f0a7770a8c20453b787460e1c84f53b3a7662d2c3cc8bbca7671e443cf8b4ca7632f143cf8b54a75f1a0c5dc4007800e4eea617c007185d44960039124a73f001c9cf53a1800e4e829d5c00727554eb600393b0a753001c9d64011800e00428b0c00722c1441600391049a27001c68950d3800e434a805c0072015434600390d09b17001c6c54fa7800e3e9a860c0072181451e0039146a123001c8484de5800e37927ddc0071f753e6e0038f9a9f33001c7cc4019800e006200bc007002d006e003801a9bd3001c6f44cd7800e335a635c00718d530de0038c36986b001c61a4c31800e30c2028c00700a131b60038c6c80e7001c0394c15800e305251dc007147527be00389eea72b0b3c9994f9d881e10240de8f9ca723173c98e9340a70f174c2ea8c54a6ff1e4410a8c8326af0b3c1b453399a3e2eea996c007010e005c00d8019008e1e1298dc6fb0f221cca987c0070d4a1a84039530990e617942f38387043a010a97fc3bd17f94bd6318887ca5e34c745fe4c7f81ea31fa971c6fd27c94b4616f8234a5631c4c38a8a40a557001c88288bd254b0b841c445e1800e006c2f05299800e37a440e52978b1e164430b527d800e08ac95a87510b1e4eaa92ac46f171948ee434886b217d07b61d881ed10fd48be00393ae98ff001c96a838718fe0b7c0cd845ea4530b8c170838aa42b47b49979404a40f03c41e7904ca40b38ac5238da7233629444fc8a4919fe332469f86c30b9e18d43498e7f11523cc42fe86f11f4a232c456857b02420bec16791d0a3ff38ac52889f9149233fc36185cf0c6a1a4c73f8ff50de238148c188cb267e0bec4a151e7800e1eac2a0853d0c9201425facbf5201f119c0f64ed1800e28ec3ef4d53800e17a40398c350aae19da53ec007089a112c1fc8073186a156c33d4939800e006c49c4a0d831e3b424afc1c5201d123e1d382410f261bec1098737140628346438c1b12be3384a24876907320e7453e826506d20db42d381ad058e123c0c18c9d1aa5477643688710f0e41448dfc30f04a544d600f801d0a1601c411a511ba7de21f443086fb233a1bfc52389b71b4e4e9a87fc6a10cf93a6e3cd8e9aa1cb1f8c3ee830b056143863ee87e10e3e0c2415850d9800e1a9c35491052015435600393911175431600388d3212142fe003850717d21d343a890410b220b84039406b90ee) (ReplayFast.packedGroup 6 0x54f423284e90f1a33b462586770bd2557c5268a41147e2804011947d1c7618c4a744c278482309aab1cbe5074a2e3a443c88710e9558633b955f8bd217ac047551faaba547c0de8488996f006c00b8cb70a15557613d955caa6f02f4a9b555daab637eca7254cf97ba2e7c5ec8bad0b9e533aaadc5e90bd6023291bcbc517a648dc5eb5559a09622aaa8ecbcb1eea2f528e9cba125ea2eba22fc06f00e2117a13dc27b23a6555c00c951d04f6474c2f189cf29c9555e0e281bd1bf155561908b86aaa3412caa88bc4aa3b1c7caa251d384f654748e987150e92555400c8169038a19ec4e782af0fbe1e9c423555586aa0c34aa9c2a90409474ea8e827b09d237ec292860523a555465e987e917ad5336a2b887ea3a725ec1aa8465299a19ec33b8169080a21bc435801901120c4423f820513d6081c8e987b72a37545ca8d95532aa22d32aa9cf7524ba2f3aaa8cbc9178e35845c4554f97362e047bc8b9ca3a7372c3c6951923a62f749f75441968e51045c1551daa3a55363d3954b88ca552646588c92a0e209ca84554796fa2dbc96f8b28aa8b0c4418487deaa8744a4aa0cb531b1a2df2a8ec0210a1637eca9e806f003a05b4a8e51d3972e2e948e986312a3154fe47a9224aa7b07140de867aaa7754d490f953996ea2ddc7ba8b7aaa6f062c0b65535a43e2dfaa99cbc52a662f5a6cbc33f1b2d54ce71d8bd2a6db4db443e55318e061d9aa97cb9d0b9e2eaaa96cbd917ae2f4c5aa8c8f179909ee13d952b812602542445529986e2302a93d21f2a4b2dc42e78b6eaa4732fc5eb55218d262e5aa8fcdfb2a3b1194676867aa5ab0f3c96a551b97a649745e6551997a249745e55517aa2a23228e9cdcb119254549f791d317a154565df8831177953fe8508884a9fb2f3456c8bcb17322d8c5d391ff891a47fa13dc355012a09eca7f92d30bc61014a8294fd0e2a1d24a76c7b329d953f62328ced29f9544e1ea9426aa230f541c154fd86aa09eca7f85e32a0a4b4c1fc88c108ca19dc2b0950d24b253f2a87cbc515d22c845e68b5516d6123e19e848eaa1b541c8a895091eea542e3618ba4aa131b0c5d355078d862eaaa82c71b18e153fe13d87b129fd540e5d38e83178d54065e48ff1179d53fe13d80210a1637ec2c385250f56181437054fd97922f3c41888ce9b97372c5df8703177953de5df8bbd1ee62d2aa76c25904091dc65e98ff1179909ee13d850704f61c541aa846509d21dc42da897b298e1e9ca7385cd29c5533ea768bd48ee309ec38a846509d2533c29285330f4e1b842b087710b9a539ea7394ef97ae2ebc7418bd2a9cf2f74a7354ed97a23df45cf4fc58d263cc23b8c35529c51b864bd86b30b7d09ee3b885e325a610141fc94ef0ce6154c0b180730ac223041aa846509d21e3437087b904f6086c172831506623f14a7694c516d553b66d194ed14924964a79cd4d29ed1b863d794dd0dc22f5c5ec8bd3178a2dac5aa87e929e51b86232904b29ea53f44658367213e2f843708f0ca9fb412ca7a84650f1a53ee46594f9a9d253de36194d4a9eb2f3c5a88bc117aa2d9ca79c6fd160d53c619882e4a9df1dc42f194e4a9db21f443f8f8717c20ef47ba8b88a9d72f845e154dd8e360884a6e54e9988e293c43e902317a11dc63028770a98f230445d844311b51dc62748dfb004253942e6886f12f60d54a67867b298e10143598771040a081c5ee94e917ae2f645e98065178953a65ee846529cf34b4a6854e58c0a19daa71c87910e953861c1838907a603eaa6fc6930bf5537610287738ee621d2a6dcbd729b33a445e954d7a4c22d12a6acbad174a2eac71d8ba8a9a7534c31786371659534e5c9863d165d53465c98bab17523df63498f7ca99f53342a9918aa99b19ec1fc88c0a9970cf460f54c991521a4c5c054c3a9862da213dc21d04f64b4c281840502c64eb4039828705c909ee10e83551bf639ec33d886f080a0e0c13d8204a98f19dc2f1850b0b0e14942df54c597ae2e445e98bc5077a4b82a61cb6716ca2d845f292e09f8b2da45e58bd117862f545ec8b8f0856208c7e2531f889a01ca94ed31f104e20941928a26a27f4a7448c847b227d52ee0ca8199298a066c3408017003621b4a6194bb13f622041a28a49148e33fc60d8d171e22291451e8385079e4b3c23a8c4528f9531600d801700823a9c31681450c824b3aa61c01b002e06640cd94bb110201b4436819b031e103c159806f274211945248cff0d02006c43488a91192232c3f388210d721f742b2806f10d6058c33c93a108ca530646594bf8d8651f2a5ecc55073152ee43683a307560e1451e54b9a5da2802a5bc5910fb940d69179034a96b0c3424354b38376030c08e54b1979a1a2c5d94cb98f22512465c887ea7fb17a49fe54af84560f341c551c7869e471aa56c5e325a6273c33e4cdd8c2e1844067862d19ba0daaa55c6a30bc6430445d88091a2606340cb92d30cfa273c30b54a989ee15042bf84e6a94f01cca308490a94b08747ab54a38b0625eaa50c5d70d7618d4311549f90e20e1aa4ec70f0f021e2c3d48252a937089c1c5549982fa250a886c3c72219525e1868252a92b37ec2a053cb8e1e4f2aa49c70f0f4e42fa929d2610fd2494aa48c4211d6e523e4c883f0a91b108451940f98c2a410407c548b865e0a22a44c42b0931521e6ef8786a90b)) (q (ReplayFast.packedGroup 6 0x573615387e2a9f32f445e58e33171d0fde1fb87af2a950fde1fb850729f1569e3618ba8a9f30c0cae6827b07ee4c3c21f848108fe1a8c340846509d21e343dc94f9203a407cad354f991962f846d194f92406573e89494f3a9e62922a7cc34f25aa3ff4a7c55cd87ee141cae65595838a5652ae6c27b06060fdc98786810d46178c23284e90f1a1ee4ae682a70e2e4ca43ef84870ede21d41ab8355011557364658be10d8645f68be8ba4ab970d5411955c9975e2dac51a8b3ca5db0d3c97643f784f614d4181878d18f61cfc3a485390a4a14cc3d387b507ed56deaa282a70fbe1f8c2b08846a9cf4cec5ec43f798f6163427495c907ee173443985eb0cd619a433194e72a8a25ec3ee808f108d539e34084650d66539c2df8c350896430420788db06120a8c240947d0bc255a654a8a4c87ef0fdcaa295c52ad215843f184050cfd55a6aa288470fbe100443c8d9e87ef55a461a844b2182236c25483f729c555a62329519213e1a0435b88d52a5a01b40cc8195033655a4adb847f02020ccc0a283e5098556de8948a47183656dc31d8f3110ca0e6aab4d33b2252292467f95b91c0255a2ae4c58d069e56d49d686b70022129446d533b97a22d4c5e58bd5171e2da43f5882326750fde20083f705c9571e54a93e2ab8b19943ee85bd108d570e68b8b80ab830e0c1c5835301f556fe1da8c1eab7721d482d8353011531ae4698c6aaaff56ecabf88a8ab7b2e842e78baeab6f56dc5cd55bb9e2256e65b38f1f16c9127e24f946101f60f3c1c155b7a4ba2e62adac19903360e22ad9cb7102162ca2aa6d461295d0c0eaa68302ab632f74aa0921f16de56bea928f30ab570814046555796de2c4c5ad511b8c7e18c459750999b723aba302c5bd00350c0e302827b2aae181413d84e90a6a14e418185e30c1e1a8c98784f922361edc3d59099012602440e081bd204245bc04580cd06a654ea84cc483261e178c24483112a8a45bc434909907ba431c25593cca2374c3c2f184650f1a56ac0498091038206dc0de81451ffa56bc04580ab019a0d4caa487af223556be8b78821108e1ebc3b7905b243e56b673f8b70ab57119424495450e2e5522ad2ca4114025694521501f854a006438f901eab53487c6968b70a237487c5418ac116ea2dc45be95732235426684c8488ab4f39bc00b8a4114025696011903911d94266aa29099011a046c438866d0199568e210841b16b1568637d8dfcab3f2dd468b8b86aaaf07143329099091153eea3083848c0b1814aab85e329f6565424454fb84f6555c2c685250d461a0427494fb2b371eacaa554fb861a0c44232878d0906567c6e5959b0f5e21b4ab88da3243e518496a8ffd29f5567e3c68be0ab3b554445483f914be2684503873316ea2e1c5e083971695566e37c878b1b952f86aa8942307f2292443e8be10e66311c53088a91f510fe6aa883f8ab2b024c0de89cf0cfd508e5e18bd91bfa2f52669cb9728462f0a505ca0b188e334c527887d173e3abc5d6555788ca33b4aab5565868a4aa2aabc27b060737ec63d801f060617a433f54ff97422ebc5ec8a958b9e18c479843f99a9a33fc45492368607063c0de816c84f71194676830307f21cfcaa28a9504f611949fe8c4b2aca023c3d3959501514bb6917838887f318141fc4fc59b0a2e3a1fccfc52aae2a54181827b27fa312c99e8df9011a280404782a707f2230473794170fbe1c5c97680a89f8b2a5418184651bf633a47e250218f56211a7e2c7dd0fc221bc202867c952b2a54283860506062a5439f954504f61194274878d27fa1ed428287b12aca408452689ff1482008c52a8fc50c623d34a948413220a2914a7f8d3d221940862f59021002d55960de808b0bd619e27e2ca4d1486290452a86310b9e3f12a8ec5e32aca19e254ac27b06062a54aab85e30a6a184ca9b86051bf143865e1951d17b132de1db8b32952b37eca9e9099196e557c33b8a950b7a4f6403890e0996f37ec65b801b0cfa142c437807121c94266188909921c15666460957988961134a74c50500e5539651f925d144d0c0e13d94e90e925394181957908ca33b4625958510d617a4aaf8a3f008e232492e8821293a02a2ac2cc4b2aea19da181c09506120c0caad89cf27aa19f404683f902c613fcac25597802e16d49ea5595997e008a9eac5eb27a9097e0f7825ea91b2df45e88bd917aa52345b45593a8c23bc61a98ef0ab232f4c5e68f7316a9563e4568693173628cc5ce5491867e5242a72d579091202544e7827b2ab653929dacb77276a2d02ac6c8450131562ea308388ab13428443f558796fa2da419f83f0ab0b0b9403953e3a7c62dc2ac1c0eb019956066c38a76aaff2de43f58b7aaafb54945b8902d165155ee5218a4d1f8a2902abcc093139e54f2abbc33f082a0fc2653cca7150555a65c5925d171153a6a7485e32ad209eca56816b29ca55d64e784d7011d55a6a7495572ad21222ab9cee916ad55c65bc8b711d062deaab5c5e32ad619ea7a3cf4716c555be4128f8caadb2dec0308b66aad754dc30955698c0a53a42f180950122273c33d9565aa6e557629a8612aa3f0f4c1c254e99bf654f4aae94e91176547c4698486aa3f547ca6394e9aaba547c13d846529d233b4ab2402f8f5a21dc0175567802e008aab2cdfb189619dc2f48a8194862a0450054e99bf6) (ReplayFast.packedGroup 6 0x17345ee94d12007572c73f40c9abf23a54ad640859e861e9c0428f430e921cfc13d87b50a0a58d446a95f3203e0324196c5612691032613d8f430e7e1d2404287b52c6a235428295f3203e1b7c06442a18542051619682e481933d0c3da85390a6a1cfc13d8679296654dc43c887501923d8c0369003028a50b41f2905b0119407e43985eb2c7e58f404a8561268e407c3ee87e32c5219ec1999546abe7024c04895f3108e40f425f81d7037201cc33c916f2c7f17ac51389fb2262008ab1ec2ab2b554d1e2b09346ac731b0c5b8518fa31e2e32042d639010a3d0ab1dc75d118d58e67a187a72c6b3d0c274878d0a0e1ed4b1a5637a0be19da042c4130f1a141c3da850528c2555c90f95412a6a2d045ab83c1010956ae3ef8ddf2b56211ab1acbdd2c6a2df45e58bd524ca2e3ab1ac87d14923324b1a96372a920f1c2348b40ac6f22145248cc92a9258d42348b7f16de12345b8563597022e449a88b82ac670fbc0d48156ac632e9c75a8b34abd72ea475a8b36859321741648854a23757ac88d8b930c722cb2b17c3f307e20bcc14d562d96ba4d445ad55e788562db2652cca514fd400e0c69002aa8f062425f54f3868a2502893c87320fe556a0a2c1db028940ce3498b929e873d0caed94f310de178c2f588bb1182142c6fd841300de14d429c91270126024481987dd11b6211c22984ad09661ebc07f814d1e72487caa38b56842f520c10b5555a6da061479850339e86576ca7985e3117623042e6878d17ba236c22990330f5e372c79c95d726f20d9aa8ed5551695449ea7985e30a1601c40378dfb0bd621bc7a195db224e1f743f1962921c9449e7a194f30bc637ecaed85eb0a1601bc0b691270cf527ae04c89eb15d553ce7a195db29e6024c0a989cf0ab658aa93dd27b10fd53ceaf38f432bb653cca8e85032c5722eca9488da817702ec021551dabb637ecb0e8676a9e7579c7a195db203a53cc36f951cac0b232c23a8b791d222deaaf3cf432bb6579c893c6b92bae3d0caed87af206722ec46088db08a658127a1cf43206621bc2f18dfb224e1f72951c3cd070d449e41085e30f1a2f74725887d149e3cec46391271192541caf487f9254623b2b14c16d055616f433d560b972e582c5d056278fba0c2c3f1512798222dd2819d1270f5e40cc35c9625918e588eb0f88272c433c845bd561f9e422ddaa5cc0171cde02a400c94b8a85b0064a16561d98f6142c6fd806f00e219f40a99069003a417c36f961b8fc2025415855a596ce550e1d5836aa713005c73780a90032280401187f9263540ce7a191270f5e438473d85030a6a13a43c695bb0d02183c987903327120d441a995a4a0674384b0c903329d63e1caa18a4928c558665eb9617975e36545e6561597ae2f34b09d5e9197d57d696e814907b2077aaf9c091108e57caaddc6770ac2184ca8e95f50122211aaa1cd4d19fe550c78887f926362dda819c87d149233fc8195389844e0e241c3958b08260e8c1e994cd1ffa292467f88ad16fe2e4459e8467271140ceaa1903311da2dd2aa1cb7b1e222d9a100c3310402086c0ff82e5095a0a22a6ec7f91d6d449e7a184e90f7253ccadd86810c1e4c3c3dc87170f1a550ca6e95a506a640fc3b787df05aa449aaddcf430f7214d4a79850309d21e34b099543203a1b7c38b86132b7603bc07b876f1f1e45bc03956139e8619e43dc853529e6140c274878d0c265474afa80bd01161dbc82d9543aa8654d490f8a491daa2dd4ab98d4d0e7553ce38b901d18f6142c6fd80710fc6054c15590e49e8713a4a6f8f42a76f55449db54df8bc617343c6955117ba533c505887d1492353466495332a424184a6f8b9a9e8753cc7a14be19b962f82b08c2270705583e7ba8b8cac1b558ca6154f38f5e53cab05cb9d1eea2e62b04c6b92baf4964a8054f3aa9211d4ab853b797ba533c5f0887d1492353491b87332a413d0e274878d0a6a4edcaeb86810c1e4c3c7a1921f2a6a2dd45bc8b7b0dfa37f27a1c78d0f725374a118f432b4953761a894dd044253caaebd5d7295a57b430956078b6e273aa79c2d507113d0e56b83a31e8653cc43f53b789d21e3463d850b1bf601bc03886770cfa57dc0a986b920d23d8c00e823120f64edc7a15605a43e55c2b01c46f16d9580621083f2abff341433f55fd8e3e0a943f155f382ba059caf98072abf72df474a8b8eabf339fc5c155f78cee57b433e55f58cf254743c480bd2be745bc04555f1aa6e0e2279cc33d1e7157be5d495e11a5957b60df95369e87232c43f95e9149235347a155eb967618f45cf55e988ea2dfa7a1c4751e85445e5bf8bcd222e2f4a7a1cf4316e9392e7258b7c9e873d0c5bc55e78cee575c6fd55d3aba62dd2af2d5151821578e5bf8469172157865bc84691715577e5be84752a3157761098b6aabb71a8c63d55d99fa612faaebc6772a3a024c4e755d5810a2e6aae9c467170d572eae58827104a2f1aae5cbc910622f3aacdc3d1070909eeacd827a8c0b372c52f8a61140e28843998bbf178241ac5de43f7869e572a13dc3f709f609ea181c7eb171909ee18183f70c0a13e413d460589b6135c2f487e32a8a2ffc202867f038a181213dc27b0d0213a43c6923997ba282e5059239172e2e7c5ce8e3b173548e650594d519a62a545e8923917a9508e5e18bd10dfa508aae8c3ab16c1))) (q (q (ReplayFast.packedGroup 6 0x57745aa5001a9be178c8008dfb0bd621bc04284e90f1a31cc66954df810a531c80085e303f61ebc6fd85eb010a13a43c694df12f629045268a3d1402290c52a802313fe18c443e91558ff2455452453b7867a3c9a669d3b719a55796046808f01165632ab2ca49149e33fc3d18f3b2ac9575692a88c891e723cc545557b88de2e22800c7a7200155965198f1f0fd6061c42b87c70f920b1c3848900a9fb51c45ce518b8f461f1a80fc42b14650fe6439886f07f140062f180850a0a462c39f81fb010a09ec3c687b50a0a17ac2e684e917ba55ec27494fd200225ec80f500189d22f7443985490cea400420584111f32104c14a82d5299e572c039887d08822924ab287a30e061f329fdcbcf17164fec5a7500190e6581c33a8c8f855e10420fdc08504f60d3c0fd8c8f0b1a183c987922f20024bb2a8bcb8708de545a647c535191d56ee1a7843d25a9551e28492ec991f09ec0428c8f03f54f5e1a7871b043a0934a014c8f8bc6184c07780f7069e140c917807308120a9c151845f947e56149eb802283f7021413d81fb0b1a31ec91787a70f623c0c0b5845e8f170e240a0838287f30064125940283f7021413d81fb27aa3764274878d191e142c037878b0f6e1eac95d897b2a8e104c21e8dcb2aa20fe43998c471a9a2984517955916aa2f345eb8bd31722208c7585547869e10240fb8f62aa771a4c5cd43f99b9655445de8bc517822d2c5c38bbf2a42208c19083f92cb11e2e647850b00e201bc292808504f607ec9ea8dd9069e13a4a9d87af11aa56ec4bd878b2a8e10f420482a9066612ec25f83cf03b9551eaa8878d2a8e4ede5ee94cf276e21f437e8a4919924d42aa3cbc3178a2e5c5a58b87078e22ba3c5c71b012602440b49547108a10440fe878aab7729045268a010046290cacec63b0d2623b2ab2cbd117162d3c1e395d4aaa739fc5d44cd397ba2f145d2952119a554ee64780851bb209ec0fd93d509d21e3495d897b1b964edaa9ccba7170638cc5d4551b970238cc5cd4c8f8f621e9c6475403aaa60062929c34f087a4a6ca014c8f810a09ec0fd93d508bd31ce4bd808f15631f74b13884688bf1d241a787b50a0a48bc97684091e061e2415382a3148227fc51f8a27191e008a0fdc34f0b0237ec917874908123c0c976816b0f120a9c1519574810b13a404295a108be2294aed88bb1182234c20981fb0f6e1eac558921f15822be45ba8b41091e2dda0fdc45f2b42576c04288c108b644142c08f4308b222ec469889309d21edc63988872bee07eca4f4c738f6e21bc639905d2c09442eae9951688bf02143d5845ea0d3487caf995f916ea2d045ab8b6d104a494a82ed5070d862e945a38b831ac22ea2699c09520b91c8633b867d02a6417c83486df003a586c390445fab4202143db953b2216117c28180850f6e56841e8946115ae34cc307930f0716088495dc08d011e022ca5c510b810a1edcad0953b010a568469986810f6e4aec274878d22154aee5e6916f97ae00cc5c8510ba0ca5424a83910b222f3dd45ba4d338a6a117c2f186132a6e117c28185350bc6184c07b807301de56ec7c7905f22dd31ce3d596271e0a1f7487287e30bd64084049962888bf117c04295a10f561edca9d445f810a56843d587b70a7214d4285806f1bf631ec3c6845f10d221bc33b867d2c3a1c84834445f89d201c40378dfb08be0f447a18c73070a0e0cafb823103ee17343f194ef2a72372caa895652bc931ce2098c732aa2445cae588ab14be284cb1a4c7387a23c14b1387e310d617ac3068d3318e5117e038806f08be4aec11881f70fc6372c88b951b2b3a11d4a68565b8d725812ad0c7b101093c2e7858f1ea43b2c4c90e8b66aa6f178cafb94ad139e024ca9b4f05ac4e0cb47824d3387a234cc25993cd2692052a95dcf431ec60e242f595f6a2174aec5a88b8d1f12442c68b52bbab422d2c95d8b8683f707ec5694ccf8b9e18bc6675659945e215ab2bd099173159568198baea8e31a4c5eb50998d262f327b1c38907060f5c07d4f4390e619f40a98f62810b1e347a18749010a51c43d387b52132595ab26d64d17954266351868109d24264afc9557243e2d045bb863b104e3cc44308b1ea1331a8c2c6868109d2004446d8bdd2ca642640679654a8e33d0c3d394712caf2f2c5ea964d904e579e6088b7ca8e30214a388f42ab8f2dfc5e68bd724ca2e42a38c58d0d021d24274878d0a0e1ed4b2695c72ca651c4af39099019e2f74b2ac87d149233243019645973244c45ce5099a8c2562c1c5835106a60e8c1e78a55149a446c84c5471a8e25912b29cb6f152a2dc2b22c87f078e5912af3cb81152a2e0aae3d5c72aad3e261208f88ab47568caf38b56aca30d4c520564f94be428461e564d97422a545d75645968e4bd45a240859e86021445d96451181592e85095f910fe294c47a964d2c962d02b26cb1316b22cfc234910cac972db4237910cac933b3cb23d18f118d59162828c3711b5590e5898e9516b158fe0858f66a6a32f4c5d4935117355756aea8bd2abc3232caf0883128590216042963f1e8559063f58856ac7f1e9caef85070f4e1ed4ae584e90f1a407c5f5887d149e315cb1acc11276957e65bd8b1316cd57ce5bc8b1316c956b6a84961eaa8f21ac0a954d196fe1a4c5b7542d96ee11a45c45349838606ec33d501faa5a) (ReplayFast.packedGroup 6 0x198eb0383fd0d7216343318d3318be142c9ec87ab20be5714a87560787fa317c5ee96070d0213a43c68663141531862258c608cc713ec331560d9a0621f2b03c6631bb62ffa62fc4f90cc70ff413d80850b1a199c9d086630d7258342858c5f0f4e0d5c1aa9606ac1b199c9878a952c524af254ac355054610421fec3fd0bd2135c54a8676abe316f442255e1869e21d2a87c4db09aa008401795d6a9db2e745d5884316712a561fe84d709b60cb4a768a94a9df53bc8308b64a9df41848a98b4ea9db1ae43d595d6828b4f4c0a280728c0b18144634a9587fa135c2f48a950ced4e0e9c195f0952b0ff426b8a9509b60cb4b2d54c5abc2231a54ac3fd09ee2a529ddc46f16b140065ad821316893f1e46084fd1f8d2a561fe84d70bd219f40b18a951f8e2302669c10b094d2a561fe84d709b60cb42f4867d02c6400427c878d09d22a546695389a45e102295fc4f700e52a5635c801f09d21e343a485010f522a54929905c952b1ae454a9159a2b22f4254ad1291492332454a529d887e051282ec8cb091e3a4492a4a958d722f749a88e91173a53f454a8baa828b0a7c0a2500187fa135c26d832d2c113dfe2378b8e9be736145c34a8193ea1bc2139c29f04e60b923edc3b1076a2d0a302c831091f36145c5432d8bd2054c19696270035117e5b38bab173a53f49778b3887fb117c247808507d207ec274878d0fb62a0420983fd0cee19e4ac2961d18c615244e783ff2a0a112c16f80951be655443db950f0c0a55626f9c73f29d90ff654087db08be123c04286b922964f5433e83fd1f1e5414aeb4c5f8e7e21d2540c7db08be123c042827b11822a04ac2961d06aa4eea540d14b02a61ae4540835514b610241548203003216e42de91b12bad2a068a593d50d7228fc54093d50f4a37ca3edc45f091e02147bf87db189619dc33c894f29de318c0b483ff05be15840428c5f0e3e4004b1e4c5f8ac2023481087df0e7e41723edcf7f010a09ecb1687db089a112c039858127aa3e3a3edcf7f04f60214b16848f18be1f6c9ea94c520bb1c5c95d47db98be09ec042962d08be123c0fd85810b6a19cc3ed8dfb27a614d43d586132b56065c95f88749eff117c247808504f63fac4608f7f1896253c046808f054e40844884f7f84f602147f5845f091e317c82e93d50cfa4aec43b87171efe1f8a82ec67308161eac1ab92ba98bf1ec422fd05d08be123c042827b18be58b494e960d0fb64f5433e808d011e0ffc42387e0a53b117c9c4827b010a417462f962d253a1f6c46093d525754a7682e848f253958b64bd8673191d1f6e43886730fb53fae1aa8feaac530d5c7c7560da98a16049925607944e358c01155ab86ae0fec046942a8ee71ae45588673081621b41ab8772a71341749c4848f0e7e4a761968c5f0d72117c042827b156219cc2058c8f10da4a72a1ac3fb2869531633e94c387fe1f8a9c4c73f18be417422f848f010a09ec2829325865a2ac43399325191f0d546475325865a1ae494e886d08220a9c03981971f1e1b7c0e180cc98bf417422f848f010a07ec13d84e9189619dc33c894f29de15840b482a7264a4e24204835520fa29040468a2700460eac62f5389854e05a46258c6305be56ac38f92ba98bf4e2462f8bfca64b021482e848f129e0a9c39f87df0e9219dc2b0845f264a0b941828846a64b4174042848f0cee158433c8169129e0a9c39f87491896117c63195aaa0bb0214247827b03f6117cb03905d2c120d54274878d2c3a0a8c2048413089610fc87094c32c1a554499294c4ac0f0214247905d08be1ed4b03561d8cee19e42c0816300e5586e2378b8aac0f1cfc3a485052c120d5433b8679139e058c04a807304b233d282ec45f091e0214ac286b922964f545138ff1147d117e042827b08be4074994905d06aa0abc00c951782d2104282ec45f0e2e123c042827b20ba53bc35c929d0e2e21b43b788c1200e1f74226858100e553be2478085129e500e22588c0a0bb1ebc22f87a7010a1c5c24781fb04f613a43c6853520ba1ae4a01886d0ede3b9c3ef85811bf619cc15380730c26065c20554038d724a763b9915586ae21d23b9c773004541766258a41147a008c4ff8a0114860f048aa8ade8ee74a74463445f891e021413d905d295a05ac22f871b06aa52b40b1850300e60a8c20482df0ee633d282ec7a7010a13a43c694c719a5400638d940304a2006267ac2a304091b8643683552bc9123e04283e903f613a42f185eb20021eacb038dfb0f6e1b844bd8a3d140200dc4f3945d004627fc67a848e8dc3581c0fd90010f6e1eac04283e909d21b844528fe52a06545c82e8b65162a2b742478b4ea0bb540c82e8ff08dc3178c80087ab2c0e372c285807103f61edc11b853500de14946fd85330bd621cc43585cd010a09ec2749551257653bcb0e889d2c36102c0b486e0ac37104c23188ab07ba586ab0ec4e90bc64004b0394ef0bd61eac95d955103f6142c03887b7046e01bc07f85390a6a14946fd8533010a09ec44988d92c3a05a4b04867aac3b372c2f185cd0dc2104c25988ab029a586e52f94d313a2246c19e962cac0f1ec48005503aa062f22679c33d19e51b86439886f0816296c33886e1280531be3f58c6f14653d1e5ae8f471cfd400604294c7200109ce1398312abbb290451e8a01004628fc1d592e0a9bf)) (q (ReplayFast.packedGroup 6 0x9ec3888279268e2ac43328563050a55140e280a92b2e00646bf8022850b4d1c55885630ce619bc332855b191e4c943b94279850a09e2521c7110b76198c6398a430ab615841aa82af17c2081213cc27b0e221e3443f82790bd217ac63985610cea4f6473b42798f1a21fc13d8711010a16ec33182791cee087c8944e77947a0f043da89fe850b09ec388808504f239dc2dd8663050a290c6398bcd17ae0abc111855b104e253c03988c908ca1b6273bc5e90bd631cc2b086751cee4f661578c8f0fbe55144234e778bd217ac639867510e6081c3c68a3d144e008c41388c908ca39dc2054285810a09ec13c8a4919fe1c442dd866318e60a142ad8561055e2f8611187df129e01cc42395450db1198e1ab816b2676312c33f95b72a8a156c2b0807327b2005a142c0850b7628f4047808d18e6289c01188470ab6209c3ef88c9054e2acc232894f00e60a14340819b032a38049b08a448b77158c27387dd0b762ac218cc97b055e08142b087df061e211a13dc31904f658241a795cb0f6a21bc464846526763f0213dd609063202143a98225045a0d3c3c6954f17aa2f645e887eb04f621ac2f5866284f72f64ab48a41299655a4520834f0d022f8433688a909ce297c2868a1304f556c69878616aad30d3c0b58be11895553e112822b2b96553c2f485eb28ba55a44ff55a193fe289cab4ca3f180e008aaa7c34f29c50c663da8318aa7317a4a65c6790cee058c2ab8072a5631a042a486768633572c637831910de21c47e0960926753f067e092b0a67705ac62592bd081619fc987819b0b061ada7e0c7150e261be40118a27163e27fa18ccc6f010a0c640b4875315660ae41aa841098df572c70c4319aa1e1e34042933b045e0d540f1801d1566572c1f484090822104c0c6938529962c745e58b5317aa2f645e88a330fd61c0c52f8fc118de284c18e8319053209ecaeb88c912c6283aa65c41329954e162f1930f0c2e4e1430854cbaa5a1e348948a4919fe563a99dcab32b961acc03882d905be088c8858bd92676532c6f2840902d621cc5208c0b2a33095c189801aa2173864204887306ae095c8948313149e315c605801b1272442c0544c0b9816023aa87c0850ea5532e232951885732acc15c822ea94f0f3ca5353d983824f622f0c0170bc1508e2f485eb01154f660cc80cca62721cc20852398db21ada13bd54504ed489e218922692db4af49874327993a25b4193510b9ee628fa2aec55d00353b660b5840a999f01c476c4be18cfe160c9178a959e06103c18482b28cc74ac443a87530bd20894520453399522bea1fec2df08c50cde51e8a27148227fc1da94ca85730b7c206427b9796330c5e84085828a1eac042427387a22b4a0b6c5e9003605a433f4085828a0ff419b86a30b1a14cc3d782b9010a135435485e90cc6135c33f801f02da2f740d984db186a1a0413d84e90f1a282cad88bff184a004488288210ede0b4446d84b9074609cc463453385722a52139c27306cd0ae61fe83370d4630d42c6868109d21e3415c8dfb27b2573491c43378cc60ae419b80850bd213e473d433787fa198c13d85330bc64c3c5f084d70cda4af49898871066d2f8629985e3028a198c1fe858d057209ec987860f27121a04274867f02d62f8426d87170e3657725f0c78d2b9a5544a1187af2252573c5248df729b514e6a858df28a670ae41fe858d2a1d0cde153910a85731e9c0a24273aca621fc5238c1b1b790516ab4827318be198c5f083fd0b1a051428585e90f6e37ec33f86a9186a008400f93d90d0213a43c6853302da024c0488ab1066e0ae4834910505ca081c66745338cc62f841fe858d028a142c2f482732ad2317c6fd867f0d5230d429c853527b21a04274844b2b9a05a445e8dcb03be52cc449888702960ceca69954f2a72173c9348eae84e72f840a28dfb07fa163428585e90cc655a433f86a9003e4f6434084e90f1a09cc0b68bdd01262ac4505427397c205146fd83fd0b1a142c2f486632ad219fc61a853327b2149413d844b2b9a05a43dc86b30b7e006c1958272aad30ff42c68be1028a543e28585e90cc639eaa7fcb7916ee38cc5b64145828a2a5627d95a08e932d1c5d38ba9048254c239fc8730cd64af20a2c7b1028907ee917834f1ec505163a4873f17c2198c1fe858d0d0209ec0fd8c350d52112c86088db028a149429984fb286a1acca7f84fb09d21e347468a9483f72f8433183fd0b1a1a0413d84e90f1a07ec039816303361b64205887306aa0d5c33f95750ac61584156808b2ad107ee39f866307fa09ec292853309f650d435981fb29ff16fc334866d262507ee13d83fd0e7e13eca1a81fb0f6a01b45f087490cc6163434084e90f1a3a34a7f950f028a2a56ab48169152a022aab4c5e1003255a4a3e550fa676593c181c8ad115256e4a87842b0605581e7bf88c8ab5709045a2550f96ca38045c54be197c213e40424be187fa2f84351827b2a1e5436a8695d6aa1f4c3ca8782a718492f863d88be0a7134bb41a782d327112f861fe86a30d0209ec274878d0a0e13e40428be12a1f1a8c987943510e21c7c95e816b257550d6ae682a70cda158454a92bd2b561032989c67f152a4af41ab9574a2174c3c3f1866d152a4af42068357262650d26f2d3d30819363e6c78eae999f372c885954f199e54e262fc8d31bc9) (ReplayFast.packedGroup 6 0x539e31d8b00a9cb102c20481632889532e67f88a725ad2b0e38e8ac2a9771b1c3648c0518561a6421788ac847f08fc41c9448a8bb15f43995445854e01caa19ca5311ea292467f842f286622b2453ccff1a9a200c453931aa86b00fc01e8768a83f30d44a750179072405a9f4c55b0b254f662bd88a8a64b10cca0f423d8d2e08f2772c78d09d23b940a24e2385a6388a96bd42126a938e634e8e3911594a8627888030e65494e36480d4a43b168499b51779a9a33fca22461b8b4a186c26785149987330c2d28e2910fe29246a68d4f1082391c92e81b105ee4a8460280df26e245d419e89e4a29f4c5c3228262983f26b42794c079d0e2d2a275c3672bad0cde1e383c916490c0e0779316850b487460f425586060cdc12a8c070e2220243a9828517962f5441387b516fa57ec8bb921e850b1ed419b8303180e20243888753050a09543c6914f09d645de2298c1f845a30d47a644eb840e20243888ab3213e3ce43ef87e31042156c2b09529108e1a0461a86a305ce0aec11191772bf2555c0468a49149e291c90f80ab1992353c62b8c1b15062b0457c8b7716ae2d047fb87c106da090460f863b03060e740d68d0909d5453e8a784132c96487616f88090e220894882855b21c948461168c35118147ce5b78e95170145de7159556980f095460395dea29f236c8604c0784aa1ed4603510b98222dea61ccc1129fd095618182551a26113435481631012572c46385bb0d72119461c8678a20753147e0ce951eb71b0c5c14f2b8d3a1a6c70d498f8cfe063c8694303931e2f2c5ea88270606579a73bc64517ed366e3168bdd17ee3ff24c7ce7706060cdc3c687b51b36263c3c6887f1822588c4628345076a3cac4138b4c931f301c8a78c112c4616a44628821148e306c524898d19fe0d148fb898f0fce434c40688a902e631bc7958827105e2d345cc83b50d3606bc57d4f2b96a256fc5e4498f868a291c60d8a49131a34fc38882850ea61f7c3ee898f045a089414a860d0ab6104c1fa955b011a01cc0a7835301d603348f983849db31c143b24d9b96ee2dec5a08663104e2c7c43f8863149e291c62b8c1b1b35301eae58ed9180d3bae1da8b510fd62d3a5fbc5e317ed3b8ea0085a51462284c6614ed9ab963042603cb7716f62d046038b789cef0c0c3c687b52bf23ce484f9129149e291c62b8c1b243a366e5608af916ee2d044138b1f0482503c0d788c70e0a0e743b586210b4a3b8a6bfc3ab16b533ce2f58f2a98df178c07b95b0931f263c1f788c9052a3d6a628c421067e0fba5f0c23f2421290e628836c8e7b15a40394663876a2d0219bc74502890c0e12a87470606202c869880d066e058c1a7922f2b6a103c26987d50d72198a19bc2550606434c0b18173101a202c39e87e70e461e343da8a43154e2b9458e8bcb17aa2f645a988272c0e0cdc34088a9118e29843648f3b12ce45da521c1630fce1e345218be1066f4f4c26986b90cc61f542b18de5081e0c642328355066d2f860b1849f0d72253c33d88730f9e1f54aa58cd694871a043529129149e315c5248cff1992427c4548aab15d22f345aa8b6b17ae2e844138241163e4ae431d8d9b0ed5198e33e88731dd5134e4a7867b10e61f54207449f9196231c92a88272af50c0e18182550e8e1d1439e878d0f6a127c33194f8893f0d3c24f881d00de16142c893d509a6494a24fc43d069e01c403682d70d660c64232849f090211fc2f1825919ea5394605801a8cc70d3c3f384d30cc5290635c905c8cc7572c5ee887d0cc639fcb2a44d38bc6538a181c2550e8a1cf43c683030f6a134a479c6b924b11dc68a887708d6710fc16b840889a71acc3f38c6f2b96290440e806f0ad216142c893d5270a134cb04867689a754b432685cd10e6134c5e58bd517a22d4c6798b6889a7572c84f9129118e29245278a470cc633fc3d18c57183622ac3a48413030e23cc3698409052a134c57a8b672aca2d92269c43109a62c5456e8bc7169e2f3c4828ff7163e0cf496b44d38f921f1c26987030a9a2c448814a4180e210fc16e82d7063210246f2887306aa05a4605825722160c4c2f047738f461f12339c8d509850c0e12a87b50fce1e34ae594e7214221fc4638a4919fe541c8a892b90dc60c0a331ca49149e33fc62b88a92b2109e69878df884ab021412a82790e221d4c1428663186a3d3422680730ab64f5463946638e220b7cadb94351e9909e63da827904aa531c61a844b2b9638644388ed91f8109e63da866304aa02143a9827b0d662acca638c3505be088c860831911b609e452046638f6a095404287530cc6088c61a94c68cc71d4c13d8ab32b961acc11782df21820c6446d95a104f32acc11782df063217a46058279090211fc00d45bb9196542492e95a686330d5c9f4427b9bb208b461a4279845e0b6455982b902d2546212ac08504f61c4418c825504f10a162f485ba84f309e49a3866305091996917840a8cc755140e285e086331c441aa897b055e0c642ad85610fbe088c039884702c65514647427984f217a42f58a4084f316ec3318a4084ab09ec388808504f20d3c3a9822b045a089412a87730cca1ae49a38ab10ab619cc9178d291e051dce2f485eb28ba31cc011855b0cea209c9178e191e05199638885bb0cc6367c521894f18e6023c045808d261e156ca5d86b684f3)))) (q (q (q (ReplayFast.packedGroup 6 0x32942fb82469cc3013c14485f71cc22e2474a8b769cc308e45f28cb88bef494c8c78827105e20b48d590d9077a2c4456c8a9b17322ddc37c887f067e39847df8a49226e27940f385f6a4a72c645518ae117922e345b38b9d16f61bec1de8e2b08d20cfc5248a53226e279447a820d22ea5034b2544eb85de236c354900a848f49346088ac116ee2db45b7944908de3fdc9c6824709d54366410918f104e46ac7688b77077a0a5420a833f1cc130e617788db186a1aa416f900a89d735e492942a185de09543dc8c3917962f5441382a121b2570427583cd08a65a0410e95e70bd217ac1f555e788a623044088a3b101e30a4af342a198720bbc12a87b921b20a8427550d998720bbc86c94f8aabb3a545be50d991b6436261cc2ef04aa1ee43c68c3908a60f34aae8dcb2b9659fcae088c10fce3eac81d968310fa245c1c18a491e861e8c2a487c52b4e5812b42c62d1b9d59fe6e58453079a013cb3f88c11f565a0c94d838307160d4c7a1835101ea0fac7428dfb0b0a137440d853f0662596409e825b061a12e2b41c7e7040e089c6e780730b1e366ab3fc3cd08a630d411383312cb20e0c1a8825b061a0c1c25d88b305c955761778c3908a609543dc83cd0f1a0a84ae088c10fce28ec408955d17ba59fc1039681870621ccb33567f90fa291c6d38a491a9a373c64188610dfe2c4456c8bc92a122e9c59a8d09118e4e9c084966d905e3262b33c45307060e2c1a884531182203c51d8811185203acafb856307d530a60b18c29206957061e684530d4630d435482272b810a861e68453009e0a844608a3b01e2076c881c19d29663fa2150d0d908a630d4459822706625964150821b04b530e617788db21b2572cb0b8c39117e112492c91032c7130e686c95cb0d4e30d488288bd05ae16ec61c963588ca4ee2b0bcbc9171a38cc5e750d9a1b2435273bd229261d0bbe12a82ef0c132f045de88272a16231a177c25521c21e34b1a82ef0c1221f472786352cd5393e31a8ba68c132924523961719fe369c7ba87f916222a6c5b19509174e231c4658d0911523fd49538635105e1a5c70d8afb1f6606b431286290bb2145a177c60904aa43843dc878d079a0bbc43e8bdd2076178cb3480f51cee599c98742ef84aa1ee430483cd0f1a4384b1a8a4919fe585c7ba87f92cda2c4456c8a9b05de232c68488a91156119434b84131c9e4d845bb8fd31e0559f68a88d62acf70e54467566d9eea1fe4b3688a90bc61a04b34563596322a8c5708bd71792541c5d586fb0c6a21f45248a4f14a234fc67f88a718ae27e47d29635180239149e456798c822cf2b3bc641166959d630d89e485df2f3459a87f90d8e1b24320887d11da292452786e30d2e1a6467f8f3b10be215445582ef058e2beaad0cb970c7e2ccaa45c24b2915532e52b8288a8370eac5b35355875638da8b7c3b71671371615782048c130954870878d299618245e08bbd170e209c4638827178a2b545868a971b8a29245278cff1e76506c4648471246652ea304c78d0c122f245e68b8922de37143fc8a4919fe4da445488c71a12232c34b8699105e11cc57d516f979a2a6c56c8b111b8a1fe45248a4f19fe3cec9b488a90dc61a5c42a882f297518268b7878d1eea2c645518ae1171a18245b383bd10fe29245278d3f2b4233fc4538c57232635549b48ff51c8a4d52304c78d1b8a3dd45708aa316321bec3c68a492b4235343048ee51cee2ce2a65c25521c2532cb36cbc9177a2f345cc90990c7623b2a65c78d29962a5c5868ad517822f145c38b972a42209c7708a49149e33fc79d88a92836232446387ff08e252eaa65c78d2cda45bc7ba8b1915462b845c6863b1c562924ad08d55299559ce6b18bd6a99735346588cff0df6231c465918f104e20e458c8bd72c6a532ab38c19103260e12b09d61317ad59be5948b2b24ca2ce2b36cb9d1eea2e82b35cbab1eea2ebab34c645278d599e914814499eb0d5467a566586aa103ab31c46511a1458e0e29162acc30cf437d8213074e3dcc89b8a10acbf0c242054ea98cee3aa433d51379a9a353c89b89e4acbb007407d5659879a089c144565386c24db2b27c14f2aed592e20a83bd092d58f65b8833f16b90bb6050809d0ded06060c082ecac6b20146e782cb115544ae8958b56ac5b4f4ca724e4f86ea393ab14c5e30c2158262228227069e0e0aa40c8a91d6e5342152c0210e3a520210dc21b054a0b92ae1d5c316dd25ee2ad897aa6771a4c526500586ae4cec8028016ac0f40d42ad87e2a06b0d3c81a8072abf755ec4644f998e3e0d547cc52d792f63fac2ad93d29d3f0d5c99d49c988e24b5a2e3c05f185627242e34c01906e144c3b245c7980a171c74f4a7194e2201460055df88fe12042f055dd90064a84600cc011ca5573e5388c0126d14cf6987933caabb4c3c2f18c6f01ee5572adbc04b04d53b063208b2a8c13182476086411492294446386990d2e33fc4fc883710724da49e455b1869e48bca7255a19492293c67f88a718ae4da472294baaad3027404f849aa47b38ac52889f9149e315c5248cc90c761a0479886ef0ae655a491e4939802e24e2ab4c8372acb16643b2523d8d0230d42fe86f10dde0aec91e49c78de21bbc99f8c9d138e171c27885770e654c7ea729007263d553e88288c0aa8b3274a96c6f52a33271c2e354ffa1ae) (ReplayFast.packedGroup 6 0x35346a78f3b18ae32c4a1a8c89186e0cc456d882714d6493413a8a39118e353c664903b0b4a332c3618b2f16e21b2406e83c3249645948c84a39854e309451c4c89a07621f452988f514921a8c34088db0eca3224b3788271996393c5c0920116dd393e66492c1170648045b84d9d9d0a172c2d887dc999730445ab4a398662086c1538049182e0b9451c8a3d040e0f0c70288651db92b6e43e8a4919922d9c5ce91bd15b5316e3208b2698732d5c1e18b28982f0a9c18c4adb96322b845b38b39173a0f0c8ed864101ba381452488651992353c89b8603040e2c8c1728e2d054e2dea3b2c6a7210222f2275c30703fa096a031c06300f904360e186de80fb0d9c5e58d6317a9018e12a87b905de018c03e810d2a05053652487a315e63a442a48e5a828b3f44172410d97922b6458883d90916047c3c681450c5a14ec322853510fa2e64a848ba71492291c52885cf1992369c4fc8625021a04040a68a3b03b63fa4067936d09de3424aa488c7274e06b4b36414da7d254a20a2cbc907b2122c027811f0f1a54245d38e4f10fa29245238a511a9a33246d389f9021a05340a28ee5147621840ed86250202052a0a6d629173245ac2e781010c46052c28681c91ff5043654d86810d4630d45cc82bb029901f612a87b900c60f64027878d00fa1d943f3810d0c5a14d443e8a4f1e76315c56d84ea821b09543dc806300fa04343b287e70df60f640278ccb187239a45ee96290a063b9440d8a0306620b84643935c8ecb043403e88270df609543dc806307b2013c3c680850eca18b4322887d1492293c5238d4d1e76315c6d38cb1249a35ac5358275047213ac3f48ba9233630042888c5a8ecb09543dc806300fa043404283d9009e1e34665962917ba305c43e8a49149e291c5288c391a9a315c6d389f90fd21d945d485c10d8636748cd4ccb80fa09543dc82ef00c6013c41386fb091609743c686810d461a9c61a82bb182e18ec7158a49149e29446a68f3b18ae27e492694351ad61d942e085cb10ba1bbc2ca82eb2035305e413804918222dba086c07d04aa1ee4177806307b2013c150878d021a18b429d853510fa293c79d8c571ad608e427587e7182e30dc35393e8982f209c3c6887d149e315c6b58239182e2302275c8271f9613aa60bc3d9186a2044198821b0512295c6128e7f14aa0c649ff414d8d86466c7c586f102fa332a086c25505de018c0868443186e115422b80070d4e156c04285930b922ac4434886f0e41043603e82550f720bbc03183d9009e04343f38a3b1872076c734814d01e62f72086c10d11820bba086c07d04aa1ee4177806307b2013c150878d0d461a9c61a881106622f7443e8a49149e353462b8d6b0eca08e474285cb051216c452b87e080fb09543dc82ef00c60a8403e80d5aa0e575a03ec3d900fa110c61b80070d4e156c04285930a761724558886f117657dc2598fe280fb01f4a8388c680fb2d9c5708aa316321bec3c68837107201f4316864510fa2e74a838bab2a5e2924523923d1a9a33246d390af233623043f38a3b1b9e4c6c0b98215164630ac0868c0480fb20e441b8b6715c22a8c58c86fb07b2013c3c6807d11821f9c51d817303b6053406780f3173a18ec7158dcf1492294410a8d4d199227e48c8931b0d9213c49e4407d95c22c643c686810d462e7431d8e2b1492291c5288cc91b4e27e403e810123362eaa03ec1490296033c0e486030de21bdc27886c9182d018e03e806329f101f603195cb05421e34b0b940d082601f45c48b63178e0ef43f4887f2572231c52986eb11ea55ec24c407d91b65034209878d04aa1ee415080632c2e572c02782ef00fa1f9c45c82e31f5611740398c650b1e4f5492884eb270a00ac106821501aa0d345c540d58f1a4bfc1de8a49149e294c65c92b91992315c47a803d25f202845358e33175216645cd937b01a901f646d940d04aa1ee415080631b96585cae5804f05de55745c587e900fa22eaaaec04f2b96585c74a88bb0d4e01f484087e916f150b63228610a81b018cae595fb04aa1ee417782a100c6372c46d88bd0fce585cae5804f00fa22fa1a6ce83170501f63c686810d4630d415d925100fa2b1457e8a8717022e2c31d8e2b00ca0d34524407da5fe0ef45288c3919723a6c4fc862d007a00ac03e525196ca3f367418b5c869b1674664834d170501f67198b9b17521b0c751937b24a2233c23890b080c70bbc0318bcb17aa2e3c03e88db281a27bc7e6540d904e55727e6d081048f1a9c45d407d85de236c03e8a3b0d5222fa03ec8bd05dd018e15082ef0f1a1934123806308263f34a068a3b13de065c63e925300f931f62f18c7ca81b236c12388bb05dd494e41380c8a1b31b0c9c6407d96222b645c48b63173250b45bb83bd067e21fc93d8a4901be353c4c68e95119634dc03e4fcd80c6091c15082ef0f1a2f245c68b670df60ef443f8a491a9a3b9446d88bb147627bc0cb9317191139862ad908080c7091c03182ee89d71becb4284ea99132e345b39253082a2dea61cc8270f1a29245278d4d1e76315c42a85c10ecb1e3437d88271dca32222fbcd3b16d913ae37d88271906280c6a68c87145e1d947e6885485b728ec460424785420bbc12a87b90f1a1a8c61a86a9057630e4275841308960b6c9298e61074621fc79c8a49149e33246a78f3b18ae)) (q (ReplayFast.packedGroup 6 0x22cc1168752999716dc2b34cc3a62e0bc46898d23118132c65e48b8d1f122d4264ccba9188a2cda644c1d3166d06260c481de98df06340394c69a29e58a2610c57928b9307e5b086fb16c530061698c24931f158c9fe898f05492c8e381906a95b7158455b4ac38ac22b9a0f6ca97161a2f045ba81ed170d2a160db81c1029529aeacf88a9115a3b543fc841b171928f61e6821d071528e61e694fa93832f245de96571eb9166ea97859a92db156ca5b48ff866212e247dcb7f17422ebc2e7834512311ee603785911d511c865d08baf25822daa333c5eb1d3d18262c1867e8b370d144f244d38032006c50043918cce25b2196d53b17a50bf638e856306590bc60368c6e85df21b41c242eb8bd22b0a162cd1716e10a860798c7c84ab315c79d882b28920bac42b41ef9056212c90d8c04829b035c5914145abee4c5a06dc39113c9018e12a80630c1103564328a8480fb28ec354806793de22fa031c07d00c60a8412a878d0c9a05143f3806715b22f245b18b35078621fc5248a4f1a9a1e8c79d80d51b96572c5e387332572215c5798e91119215cc6ab8d1d266e03664df83ec81ab019c06a9509118d03561778067028a1e3412a87b90542018c0f78b63166a0f0c43f8a491992353c5238c1b17921f9c47180d5173259dc51d81731b4e2b64588882f01b2218437f8ba7274e042464c40d996c62cd41e1878d11c659dc43f8a5113f229246a68a9b15b23a6c7728733042a4c5ca8482631bf24b4c36f819f2162352457d40d5902228ec1e18bc915362b6458880dd26e232245bb89ef02c6134c35c833d1e6640dc96f8edd0596036a033c78d04aa1ee417782a100c605140f787e704ba193416295cb05e2035403385ef0bc60364734862d0c260bf4b1440d99492293c528859b029a353462b8d4700b62cdc98d8a6b0786073c06c8641098a04bc279804d11fe26ca033cadb2b961bec527859b1e76016442a80670d2a1b8c87d42f18df60bc217ec26329590b163c682550f720bbc1508063028a1f9c12e8a3b02e60b1417e94630b37209c37d8a49149e353479d8c571962320c42b8855286a35ac10a82eb21621b2446342fd84aa1ee412e82ef0542018c0a287e7147605cc16286fb0f1a07bc58c8aa315c22ce48ed86411492293c5238dcf1a9a315c6d3820d1dca4c6c17e85e3262e098c0cb9507175637e4969867d0412300436f87d5261a2dec86595490bb6482a17ec7e7167219046e7821523b629246a783c315c22a8c58c8a3b02e622945ce82fd09e22c8c1f489ef12124a4445f899b11b6122c21d42c58df61e345b391ab15ea29fc62d887d1b9e29245278d4d1e76315c42b90e31ad60b141b9821683df1f9c12e864d0d021a8c61a82bb1022372c0338b63166a2e647078a4914a233246a78d4711f5019eae581ef147a38140338b2d15922c045458b9b0092476c1e18b6f1492293c97088e3197e47d46a78f3b243238b461541efab962d9c57a8b6518b62d6c43e8a49149e35343d1859d1e76315c7238af310ae29acaeb925d1a124cdc68e89bf141d051603182a105de09543c6864d010a1c846e595cb028a07bc56c8a9b17922d8c59a8bc707861fa443f92e125723a6c4638a49029a15cc2cd820d0f46173457989e5266e131c1a189c083df572c17880d503de4c5c13188f31bf107be0f78a3915b739a43208e2b165928e6ae58a49149e1e8c79d8a390fd22bcc42a85490b82164ca944a39949e315c6b594352b963cec5248d4d1962353c6648b3717360f0c03380dd26e2572c92692590b76342437186c905ee0b2406d41ef91b644040f742f196ce2d9462d82f110fa178c0a641ef947a2b6c51e95cb1492293c6a68cc91a9e3cec62b8cb1249a50d45358d6b14720f0c0f792912a363084277925926ea16ea56dc87f25fe0f0c5954a3dab96330c5ce42f196ce2d945ad8b270fd218fc6e7887d040e2924527814d0f46315c43788730bd217ac63a8d6b147a0a5463441458e4209546e5806305420bbc3dc878d0d021a8c3538c352a06572c0a282fd1996019c5968ac916022e6c5b783c30fd20cfc97092f1197e4ae447184c923ea15cc60f4145ab9642040a28e050092330c033ce2b1492293c6a68cc91a9e1e8c79d8c5719624934a1a8a6b1ad62b6c59b863b0fd238ec63a8ff124ba46f41b984ef05e2019a661cb1915462b8459c8bcf0786383c52788c718ae330a702d6171c6638145244e339cd24bfc7604e059a9a32c46a78a4f18ae50d45358a392a362b6e1e180dd1c0a4dc48ba9259136e186a51ccb2b1c662cda0a2cb6716ca2d6c62d8e2b00ca22f4524820711b61e8c19881448e43021403182a105de09543dc825d0f1a28e45b18b35078621fc5248a5114a633246a78d4711ea23ec390952915b532261e1833f1f7e492c7168d0925be3b74165912c95b72e2446d9201118642045bb48fb966a0f0c54d8ad916221a043518c3517320aecb3b80dd1c0a4dc43019175225e13c447d8e1b009a073c0974a39810a0bbc12a8a3915b61c8603780710ab64fa42e48ab110d221bca63872095b70bbc51c962a85fb2c645518ae116ce2ce45ce8b7b23b60f0c31f80dd067e292417e913724f633242e985d5041a085420f88e516462414348860294731bec03182a105de09543dc878d0d021a8c3538c35057640ec43e8a49149e) (ReplayFast.packedGroup 6 0x40d6405903484f71c44404827b2d7f1d4c042874ead7b19b420656bb8412145a235d2bd05650c6e235831b09355ae66fa85ca9db3144476c404b91f2386c025820f04d55ade1ef8abaad6b5aac5c1918f1cfd5ace34a81cf839e1bc29c2c033174d3cfe3db804f07be192479f9384ad632eac6b18ba6ad5f1b0c24f56ad839a1bd2b55c46f2a91320e6a68cc919055aa692a954891ef2744497897711ed1d963b288ba9ed32d8c5b08f6916d55a9e32490c18f6e4302b52c56302d95a8e2b187e4ad43333c865569f86ae257c95e8e4301995a766c28b82a59b2d746d28b58938f232c463846510423e623acce7f1a5a1b0c2e7862f236e1bec19e92cd123624643ac847b13ea280c4e354158e3a5052b4dc0a72d333694a3e5697812205a433c867f0b06409c66786b7081e066480296970ace008415956978ac60abc0455695acd62e92b07d60f170d5a4e3168cf09b831a4c6648cff1b823bdab28c22b0f6a1d449d4927d09f65942b48c22b27525a3e149828f0602096ab46ce691195379e63590c51bcd5a2e50987489fbf039c07889ff1a263f7ab44cc271685338e1ea8ce2ad0f3ad47658e569d7f332467f89e51d7e314ab42cecb14695a0e6b18baaacff005c00d967ead03192402787b7212a1b7c0e181b91fb14636421918d25dd59fe00c8a4c86b3007c0108358abeb162c2e549418bb214444a054b9866208a470a4f3f8a8a3cfc2a354ab81be1a542fe4c83a15e320c615913b01be17f2641c7fd042a320a1a5c5d1069539c63178e70a5f310ac97c4903906a240a212d22d0849330e02794b898830cf46204247848e330a370c3570dc122e645c8fe4a40f11449034c2f86aa30ba613c797184d197e2e8865e9f3752ac7cd54bd8736044408794bc94eb4bac53a51f1a1ae47c247bc3bb11ed0d2e014834aa6e734649b945c7a1ae171a738c3a91ce14e9e31a93a6a40b12349024c29985201ca802c16b200952e632295f4a2e30eec8b84fb1a5d63ec2556c3a515592fd61d88bf498d31a8c63442558f1e0952193c09f064d1b8643886e0952b0d3c54a5469803652e29f2c2af27c922e645c9468a55701c4955520780da481a617c2af185d59f63c88e44a51718bc94552b7869e4ada691c35b1b19090e3838242848f348c1234c0baabe302a11fc793047d4e260389388aa6f183ca9b51dd80424772789c6831e25018619f80609cab0cf472a50f79f3643dab37c6a5054159661989658ac030cfcb005597ab2e312aa89c3512a25419e3879066a533164494c508f8e2a423a87fc5e321fd3e061e08f809a931c546a456298d4658a290ec56d2439558e1ad9562a24f21bc89350b5812a42d299bc56d266d41f61a7907ca72f06cc9cb538f89ae4e3a892c2e3224938561ec8e14acdb037c34a8f8aac97027404f849ca20f202488342439056090c3b35623918e1d749c8521b815e58ba756cead22ca486c5bb4ead9d5a2deab0bc71110120a143a753858c92227c43586771d0a4e12afec10b233557eea69952f17562ce4a838eb4abcf2e4c5c08e571659267ea978bab171a2ce4a83899eaacf161440d555d8b661512a8dce8317354cbe97885cf17052b3e5678b5c936b26d45c951ed9a2e4cbc8f654fba75208ac149828f065e096aa5bc5850e99523ea4794b69cbb176c72e53a9844a4ea2a7cd1ab1cfd52de5d394b716e1310606e83a9188152de8988baaa91f1b0cb118e7e9f6b19247da4e5b9cb639faa31cb6d00662deaa2ec0e70709516eb13860d0fc551261eb915ea2d3081c8b454358e261d32a06c3df22bd4ffe0948b56a7930f5c44f4e57868a0ebc72b53859bf614f426e85b30a414dee28685c10a794dd676b9192a6b32a6c5d395090c5e173c7078623230642ca97cc3bb01ba46ce8d99192a4330d144f289811605451e05e818b01f543061ef889e98a70cec4328c53070936d66da8b6e9ae735cc9ac4f0796e236945b64db5972636d45c0497388a20664177489180c63c1c4b985e3228e1a8c44886131bf218440c58085147654da567cb7117262e0c5678b2e9d632d843f48b64992b2d8459f8eb116b125ce03187b112e5091e8608247220925ce03187b724323c1c031897326ba4be48628c9492e725cc5e4535da43e2dda97cd21f2be63a0c5b852f1a4d217ea4b9d2191e0e018c5bd8bc116ce2d44a9786fb067e246450189731dda2b2c3f38c5f17194866ad680631e0e48649788c951bcf317c46983d11bce114c6c0943d186a516c905c2e12452482c1c152f1ab96442a928cb9b23362ea291ed5cb1d2948660318f07218a486464acc95243700cc5b64c95a4ca2e0c8c78475192948665bd95072c91482e05f80fa9e0f3c1cad6516588ea5522556caad2529453e3d98b12a22f0c3412d5101904e2f5a87dc82717811c863908b3ca197164440f46db8e2a1b6a835c0192acd3c1e03187b11e0e40eeb3e8bd694df2eac5378b9c89a7005c2694f079e0e406e88b8b7a9ff72f047e8cbbf1f973a0c5d24f079e0e3e26a858f209e0f3dd4772d5071e413b060fa80449d3f081c9714e6988ea2dba72dc8311735393e3188b9c9b7318c46dc8f8a9c67178c3518fa6848f204c1234e2d874e2da2506c677141a19fa334cc350cd22044afe414d81be0532707c6931e0d38161a2841b280a119ca474d49902a088c3a94d23986a))) (q (q (ReplayFast.packedGroup 6 0x381c2099171283d4366a6190d916ba33345975171a2e2530e19e90d916b9507e5c08b8316b22cac3618842a2e345c4a09d0d917254c7ea8394ed16cd45c686c8b5d165e11bc8b843f990ea19dc33c83f90dc1318e6318873263e203c2ad88c1298619ea631c875283e318c40888c098c330d426e866d0f02318442253cb972e2e94a858ad0a6b328ec78c43f989ba05a40fdc7871bbe1e0203ec61b0f4a1c3c43b807d11b2199c44d83f901260254242851d12265b640518a5d03ea20f40fd83e087f3186c3d2887700fa236444d86670e1e244c1fc83e1069e31c42f493e92b624f2c2829358a7d31e94387887703f60894af253cbab6214144058df527d10fe603e88d90c3621dc33389130f4a1c3c67183f9199e409c9e5881d0e9e1d3410f84fb2bc94f2e33396631fd6504c046908f8a3613ec17543f98cce186c3d2870f10ee423c74e816928260fe41278e6d0cee1e1c26e808ca11f199cb3193fd2826423c046407d8c361e94387887700fa024c04a84852af214749e585b12ac252dc8f38c4b0a0a5b648408a5aaac31c3c4e9824d2ac155e62db85b30f0152de3539081279d01f630d87a50e1e21dcabc94b704f601f2a5bc7a50e1e21dca5b8c352d021cfc27d86e110e952de74e81631a2656643a6407d80fa202488394b7116e2accb5e87e2aaf31c3c4e994b71d3a05a40b1958d1a260fe43a68e6d2b0952de4048f4d2af21d3274ec67b1d3a1604a5b4e078f6e0f7c70356e3ad4a2cf2b70c7030f8d5b7e5eb902317a50fe604880952ab6087c1fc56dd97062cacb6dc5cf2309423e1aa908f1f315b6660584fb011d360e1ab8d82adaf21b443482ad19ad59fe1708234a6270a7c9898678853f312c154829f2a720232a09c0a71cde51f4b3f92cf282647a2b69cb7516ee2dec7ba8b7ead8b1c4415390d30fc55ad6b40874d0b0a01cab4ad695174d1bb619e86ecad4b2cd459c8f751665583eb078b88ad174cfc24c56818ea20b843a6566b867a0e944785663acc205a43338c8f0115598604880932d49597e0499696acaf01bc036881eac772a7c56e8b1518592b5654b8ad5161a30b240ec591103958660278e150522295c0fa92d10811523e5b5833d16d62bdc59e542b84b60a429acc5910e9922e646988b901494be627d91109cdb1c5473652d7acbe103a6b9c6931ae51fbe45688ab065a1fbca9051fb86aa47ea6b9cd731c0149a619e92f8a11b15142a185870b9532c66588b7a938327045e64f3f9ac62e6278dc67f1e3619e247bc63d11ed3ac633f867901263c6a26dc54309b638fa71bc3a5075a2cfa6f7c46f0b75379e7588b6698e70e9471b49d38d5230d46898a1892f70b7c11b47658f6e226203ec07d0ec91d66b5e95cc8c371d6430d8ba5174e2e4cb5a948f175659ac6f788d3218a317c6f38443014a2ea45ae86a7186a0b74b308b4707b6519c7ed84c30902418a30dc7592d6a523c30d8df1168e31ac5d79655174e2eac413879712f62ea478f968b14bd25ee4bd96c48c371d64b5a8c6b17265954a47861b16b923c668388ac8edb49a4708461b98d62ebc5d38acd160a2a3c5d588f117521c0c3f58f1f14be298452c8a1314424234748954905e61b243638cbb192e0cf448c93870c361db2478c97b11e21c445d38bab104e21cc1aa835718e62952478d54b2c591f668178e228eb31d64b5a83d1291e0d3c21e8385019e1f646f388f1112f582c3178bbd17922f34b2b87f9112e3a82478c7d92d6a1d646f3960b0c5e0f4443d948f069e10f41c280cf1fba081c1ad848b07d23cfc3498ea1139a274c66489d11b4e311c4f98a5f22be34bc45488032a0e297c34988ad115218bc8b590d711e23e949ca515fa1f639fa79fd6b50eb2379c3ec83d1291e0d3c21e83851fba4544880915f1e7e388cb318408a2bf451cb318c12a077519c45c4759a0061f64b5a90c52c16586434985cf0c5e1d645b18bbd17920cf43fc87291ca6276c4f98a5f13a24d623acc6931b2a2f045b38b1915c21d62738c33d0b9e46144ed89e31a9e24cc7384f3f8f6e1924b40889f1e7e21ac74c47d9ad6a523c3ec9003087a0d3c4bd8d3129c93ede2b0955f0cf91f6680187d92d6a523c4bd93d318d63edc5b196572a124bbc59a954907ba1194a72886d22bd31ce2b196d321a6058caff497b92f631ca7dbd6b5291e55242328fb725ae5b646474fb7ad6a1c4481d954908ca5b5ca478c7327a6539419d83572c761f9cb698fb7011e0234559942aac771b0c3178e0f2c7650927dbc7111f6d5b660b190d2adaf5ad481d871118d65b5a639c7111016156c639955f15615b5e3d985cf0c5e1a4c6e086c313b627cc3128e7f0de2040441381c91fb2117ab6ac3dd22bd25ee405897aa0775ad4635903aada7158c78c905f0fb95b461159510ad9f081c39c4e5b9cb62e629fdcda5172132265c58c8927f529be5378bd6a04b0d244724da9a04a2e72614c5cf1b51305e1a784491852305c803808d2d9d30a661a8dd9101e30a2633c81f2196319ab67c08b090d5b3603796cc83f71d3c3a8858f03f65b36036881cad971c441a782251b895b26917807302c62a52a8dd51b17395b1e361905cad8b552cad855c587ae5b02639c7111016156cb138ab11e0a5714587867f02d631cab61c7b307aa49f2b60c34f245e4eb41c2822d01e201ca6d5c7b11b55) (ReplayFast.packedGroup 6 0x226c1d188990b9a0d54742855b245e244c9f28dfb10423df43be8649040a507c103941310861a4c86c4f7d94ba479a489c8771136226448983e114ba093410f8531051939ee30d855d2d2d19a6012861b10ee19a42408e07155919a63348e078f56186a334c237004a186c43b8aad0cd256647038e378bd217ac2964e0782d2186c2ae965f0cfe1374370466982d2598404585eb0cd12ab60fd808918da1e0a334c61b0aba21dc33c867f204e160c2b186b70a5a06641ab8403a5ae401211bc61b0f56186c11b870f0e2e1c6c38c82750d4e31ec8b842378c361eac012861b046e0d54a82840314fa21dc3c18089090205a43344a7d86222112334c61b10ee009411b83552a0a100cacc850d08ca08e412681fd081e104c22490810d4e3a746d48539155a1bf446491a9104a0cf45d595070c5e51b2201c35514fa19a415788c1081e058c51d423790ee358411b85e92ab6579404590c5090d08de43b8d61046e21d420186790cfe1aa470395e509ba530c188830d2361381e20090c526b23b440458aa09ac317ac8aa423790ee14b42f48875046e100c354867f26b21374acc47efa7f62eba335c11903c2071a296c045008e1e1a11bc6770cf205a40fd84dd008d009630d802507f2199c1fe8877046e14b4335901d0fde35843d584849ac3008463d8a5b049a4f4c2c48aeb8a3a479a3f7c3fd0c3621dcaaf95e51cf61cfe28f8c088cd7025466788770f4a1214335881d0e9e1d340fa858d056648e2335c877107a3e64879851f15d50ff630d886f0e321c6c38783fc8a5b08dc30d852d0e7e1eac1aa861b10ee4f5c422830b082219aca82473f8a5a186c01283f90cce21dcaf287ab10ee146cacc455d869e31c2296c2370c3600941fc88770a5a5a843d595168a5b0fe443b87a52a2e202c869962d02c61b6443987d50cfd0fe645c83f791a6344211bc0250c3621dc625812904ea08dc049809507f21574af283f7102e14b433b85cd0f56147405184850e7e29744108ec114b613a47ee84132aa2554c6b08ffb0fde1bf452f891b140e0cf4a778b670f3a2cfa6b0cbc517ae2d549db8b6a98c3546c5c9473f890a296c9e985930b6216b43c0452d812a21dc2db95790aa616cc3d693d3279e46c21fbc55d1896186c43b87a5090a3b0452d87510a0a4f4a13ac61b10de1c6438d871729da1eb47034237804a04a4625861b10ee0fdc43985e90e7e579413a88170f5656649eb877d108a0c14893830b2626102433a843d27a610fc296823707b60a4213ac61b07ee17a443b8c4b0e7e5794012812910e617343d293e91d3a56649eb96d502c614344108845224e0c2c111840900e6104c282931f0e9a1f9ca698c6104ea210c5198a5f13a23a443619655165e34867088b5c908745445d78b3d10862daa630cd2117351cfe1fb80250252312c30d9663290e17a430d88772ab6011c575902118c10fde0128c4b0c3621dc33b867902d21cfcac683f70dc25414af24d21975250945e943f7853e04a443b953909ba10fcacc956108121e941fb881725391cfe0128c4b0c3621dc9fe894f087e3fac022804715d6023481087868253234c052407d86aa5412012c61b004a01f443887190e36023c0b5866718964af461a407d804a0254049807d0c3621dc3d5851d014616c469081290cce1cfc0108a5d18f6479a39fd55f1cf6302a094cd210d02186c0128877012a024c3d580a3107a208424295790a3a01f43548c35296e077c39f8a5d10ea19fca59833b06ae0d3c7ec8c0b09d2534c09485390dfa34ec9978b8082532e6c5d48b8b2c362d940948b369a43009430d8877012a024c3d580a30b6220f44108485047255e428e807d1896157433b808f0b9a296c52e841323ce13a4285858f1ac2376446c88991a4218b471b909317022e447be8b8ca12711bc811899e9c6f586c4644d61a6b614e455686fd1c6e0cf45b38b591ac22cfa71bd2a913ca424c4c08e371cf12ab65568b64a6b7379c29c8aad0fd25752556cb8b179e586c5a783211559407680e87592d41157604a80930bd2157433b4e99867a2d821fccc4b107a4ff47cc808e804b01f430d83f90cce009443787190e360ff673d8e99008e01049ad402587f2199c03e861b10ee0ff4b5087ab2a2e566428d86e12bca21d49eb866b004a2112a8bc6672cc64ca400d8019008e31821fec3f90cce236430d88772a2e1eac44d95990a361b84af2887527ae21148939313053e058c204837d07f956663c38781061e2112ab0c8770f5a093c3c355178cce186c43b966327fa1eac6308047290f3e6441f801898c3521c4f543f980fa186c63083f90e321c6c38b94ed0d4e576c2e58e8d008e479aa76c61b0e2e1c6c38c886f189619dcac280471d0a479a1fccc610c3621dc1fc8c350eb21cfc43a86e10f56477628d91dca98721140174c63973a20945cd43f998c201f430d88771896318c3d583f910e617a4af293d7108a0a7c893840908964ee411b53d78f0609440fe95172659318603e861b0f5a318443787190e361c5c70386a72bb645c62e58e8d008e01042a04e07989619dcac2804700823a142a04c618c361eb443b8e07186a1cfc43a87590dc2146c6308787049e05b23acc6a7210230d43548a3b054e1d62703c61b0f5a21dc6258c6307f221cc2f495e5049a1e0c410884501220a7c18293d70812)) (q (ReplayFast.packedGroup 6 0x55c1f9566b8e362b4ab31c4e904561d526e3c2251c6d24064808ba08b37372c5f1859b1b8d597e16982b2abab08ac1e983828d83144c360534d867a4e423f6c03f00764d34566431d8fda0c7442b5093993a237408791ba8d831b045684f4f9e9e38da605d0931815530e38d824d090949ce8278bd529862f02827d04f24e62d4aadbc63b16dd490e5b78b7f16f22dec9218d0127b540ae6fd8e85292a40ac29e559787562fba99ac04f2d2123ee5e98bd70e0623ec5f94ed997922f349ed8bc68d8b1b1499a490197362e645808a8b173a2fb45f987eb104629245278cff0f463cec62b8f1f2b1e2c8c42b88551db21a5c34c82c70b2e2402a4ace852929105e20b8c2aab1b0c84adb550f8e2e1eb46ed524396f63b845bb41218d26173c5248a4714a234fc6648da713f23e947508ad124f2490c37786f10b320482230c8092a1e441a0c9c4bb09824f4ca3082e3032611822cdc59b16f504860d08121128523ee47d8a46aac349845c3553d8b9e4bd45238da70c4a043c0888eb524862b446028cbb123e325c070851704124db209dc4bf027612eaa9cd3b310fd4b7602792dc8b6716cc33f528f8c8a4a3aa8dc04f0519545e8508880a9db2bd49248af0a9871e7c5a852a5a24a4a926b7cbc51ade2f32669cbaf167a2dac1e18cd2a96f558c5f28b68a86f1ed4a1b5487979a2d8c98c8b76a8db0eac1db8b26a85b1e9c38796808b6716cc26e8f1a9b7f0f646df53d78bc650b49eb4cd599aa21faa2cc1d3075e4dba7becbd716ce10845bd4d839b063df20e5c1cb216131e61618c79266d3df62f18611262e19141318f7ca84b15e42b986eea8472f4c37e8bc4a83f146c273541396ce1e6c5b054038e321c6c04653e9895a12cc9e64c698bc6140c2c28c690cf9455e1169156a7cb1c44b4053d78bc619e41319316a79f39744f2535997924d645bb53b78d462044a015235993a48d24a0c70512814dde5e38f651779088e38a82230e9d4d8e689807311820b7c3a743ff87fe30c4460535b87a649f29acca9b16222e245fa8bcca65f2f145b58b0716a9059e0b38f1aa63f515c440531397ae1e6c5e252c58e321c6c04547458e8a021291cc58511810de63f4837910f91cfe38c873f0035479e1aa81049e8b07647a25187885649ea8b8c51b0a7945860e88498a2ab0d3c976844505a6103a893c4dd20a1436638c8874a1271c640475027a58a4232810c42b2cd5341e2159377067a0e94683501d8c8e5ada73bc711217d37f63ce8dfc97ef191c2f193c701ea0f5c73b864707ae2fdc042889ea013106c8048980a00b190c6784fdd87aa58226a0c39b1a8252227ecd1612c513df68c3840c8ecb190c3b24e8d8f62327a73dc35318e1376e41f93629ac355e426e81fa9a572dc45b79525230a2ca2644d6dd1701319e3f3874d2aa1244e41f87e49087011c022808d0a5a1e1438b88448eb3426c5bd44a387ae32321fecba9065a30a2185c5890b950aa630d802505521c6438d8717061605a40e2846a8617186c3d5830b0c360aa438b871b0e3221c401288770dbe34cc7c785b90b7a05acacb8785060a094c1ed8d11269e128c66783fc8617186c3d58025061616e436f430b8c360aa438b871b0e3221c4012830b012a023c0b5848706090c2e185808914fa1e12185c30b265a1e1404683071b050c2eaf8830b1b060232235c09101160d5c18242a9804a244c0b481c508d6323ca118025122607140b4846b191e186c43b82a91b3e0d5c8478f8e8553009448982a9038a05a42358c8f0c360fe435c875901160d5cb1692bd0ab6319c773475988d6158c01289130c360aa40e283f9108511ae0128913038a186c23580910126211443b83550eb111ae235861a9227186c3d5861b10ee19a4012467188de2e42334c6df0a3f16e42de87808553009430d88770a3e19a41aa95050ce20aa404881c5191e21143acc7ab27ad19a630d88771ac2009433485e91f1d19a630d88770cd2358428f8025122605a40e2808b0eb211ae3d5846a8eb31d646954aad975654bc31149138dbe0092334c51f004a186c43b866910e619c448982a9012207142088c8f03fa211497d42a990ee00641548411133f1eac55649138cd2186c43b87ab1c6d19a630d807d0c361eac28f861b10ee19a443a83570a5a146c27d82eb2b3119a628f80250dbe11ac30d855d004a21dc0b486690a5a158c421c1532d42376c3ee466983860714b4f446b8a3e009430d88772b3234cc30d851f004a21dcac68169038a146c370830588d61042180c30506021e0a304c30706161e0a28fc61b10ee00942de85b928b10ff6159831886c308843c44335940e1ce41b0891a846f18bc5d740258c3608dc04a833510de1c6438d8717011e05ac625867f0b06009466786b70566066c18c4025846e0cd4437861b0e361c64047816b0cfe312c2c18717012a024c012908106323ffc7f28486866b08dc01284650c361eac30d8095012621dc67480a284eb147c27342378c3608dc19a886f0e2e0ff413a816b0c123a3219ac61b0f5600943348355046e119430d8877155a12040b488d91cf6226444d83a3066a29f4acc87830a4609340fa81fd0c9237ac20795512dbe104c455899f14ca23d48118c88866b186c43b8aad02d212040488355055e103c19a88432a7a44943f1484388260abc46c861b10ee) (q (ReplayFast.packedGroup 6 0x1b861a78385275a03dc17080728b2f21dc833449788560c8469a849686f310ac2378e0123262a7453240318bae00c215fc71121a61d4c116822521ca160c03942a58d461af45b9429f98020a9206cc29f17a62f5caa89313104a036469d8b911d221b9c32092b918222cf41d58b7f2b762daa06ccbd717a620949898bc528465544574864d10fa1d041bc8a490b2e35343d195330f8e3a44464933705e6036214fc24711c62f045e78e330d46236c5708b191756541c15f8be30f3e2d446349605053e11fca6393b90dc1238e12388e30bc61a8c33b8e331bf2236c3169629241e160427c95372c3a02f4a9491e70d66119481186351751238e12388e32b4e38cc46d8bbf0f36358caf348e3848e178c35186770a9220947e58741a74a24b457942478d72091c8ac431984721e12123c31914821d045eb8247173a18ec4718a4710fa22043c683a307560edc1da8b6716722d449d4822b11e6013cb4748e3979e2b8458c86b91b4e3fc446388cb1f9220cc41a88eb13762ab471887090a2d091e3a08a4106322f5c5e78ae11632122c35c86a3048e2d9c471878d2c0a575c4658443298e1c3c2328d1302c61034205886d06aa18247ff48e3867a0eac35185e3118e21fc5248d4f2c0a3c847e494c70aea344c4c9817302c652b49a28cdd019e10ec165836c8e831ae4a6c8741063229045f587a10f2a1e344718453144e2f744e94a27969a08ac1e694af07064ea405f88711baa289a4e9c4530d7234ccaf889d31102291c60d8da72c0a3a4460549d38e1e114c1d183b7275223cc5928fdf04a60bbc3c148f38e1e114c7948df1295e274c93e914b10e657da471cbdd17d61e5435c88e30d723a445cd8b6517520eac19e9341148e306c6d39605088623ca5f5cbeb08a62f7435c887d148e306c6d396051d2237c45a783b52bae302e5cd86b911e649441c988ca97d71ae45f5863b21f92fae35c887d148e306c6d396051d22110c5cd8b6507560cf4aeb88f38d721c3c3d38d33175257c42e786230a1a1e043c2886d0472257c1cc86df08ca296c205816b2db11f6606f817f24f5068e0d181a107351d0635c94d906321f6452042478d46178c2298247118221a438987410db63bc41f547d98d721f6492c48e39d222f1a3ecc6b90e1e091c47985e311c622045248d4f1d222d9419e87d891e71a8c2f18bea91c70eac1db8b270c8a524a123c6a30bc6114c12388c10a1214048a594ad0e96344cac983eb02a6058c1a893828fb31c3c3d385070ea2313c9a243198d72456435c94db0d720c644799500863329046c188e3178246143cf8b5117822f3c37e8b9d0d7234cc5d58f2116f6110c9a68b67069e0f344af89170dbe1f64113821d063230d4b648c0b0b1e37628c2cb9d0c762f3c37e86b91c56291c4658e319b4e54bc5d5862507262462471c6b91c621d5c24586b917ba21f45248a4714a233246d389f929fe5814748844317362efc5d492511e66173c8c2810f022257ac4718b65079e0d3c4af8de10dbe033c2ca85fd0d2a54f2471c5cf25162a7c1d5966d11c61ff4615963b127e46d2471cadd153e238c602963b233a085474d4d839482598c5e096dd0f3e2d4435c8d3318d31a8cb0288cb298e119437083cd122e1f649dc46e18d4631a440d82d70d66360c27c86e0adbb2b8458c8bcf0d461ae45d582bf8dfa193431a887d149235343d196051e42231c7d194c7106620d43f38c050e6a41844b189bf266e1f2c0f382bf0531598e35c96631c631e6c71856638d7229043ab95e7abce0edc1d596051d222cdcadd8b64abcf1a8c43f8a49148e35346d396051d22531c5df8ba90fce18d44718fa31d222ea458a8add153e3ccc60295e72c5213a43998861233a043c31255e7962a3ccc56e8cbb192e2ea432295eb166e56e62ec8517210d565e23e811126a907ee38787a907a649f443681faa8e32e0c3188b809c633a445df4d99839a366471853779b0a2e32622cb8716560d14622534b875e2cea991c2dd05c612fa98ac22d0e9d41ae00d906aa5d3055cb17525b8f524ad2921cb290dda2d5a51fc01b002e006451f522d96860f2c5954f638ffe4c52795c2252d7d3baeada8f62988b2e0c5c58c450dfa4b0a76ccb9316de26d497495e69c3f0ea44784d2f82d23c6a480cba1173a23b45cb48fb999e432c15248b196f62dd45bf94d111d910969168f2b084920ae4158e1e8fdb07f4129459b9c2a07d412d425597ba240492185cf11f609545e4859b28e22c645e78ae115461c0c1a288b12dba3c0497887e72cc63baa12acbdd11f6173c92182550fda34bc5e383451dc229246e086f913c934be5ee93db14be34fc4408ee107460ed41db8b4d266a2cd247dc8fb179922c65e78b670756496a3f6c7ed1102565c43e47ed8d26173c5248a4714a2332467f8da713f234347c58ed92b724c9491588a90fda0bb406b879507560cf43ff93232696241212ac6930b9e55445f1887d141629245278a471a9a332467f8da71f164f6c9bb88b10d822efc0c186c504aa34bc27882cb2c755b761a288812722292452387090e1633fc60d8da7115a22a491886c508461fd4b4f525b8d26173c4408cdb1492291c528802919fe369c4fc95b911521fb4176833d232a037c3fa87f727222414384925aad7b1bf49a6c3ab26995a7e4828e1b11ca424c0879292ad2f) (ReplayFast.packedGroup 6 0x10c02783d90292039c07a813109820fac6df81d90a32006c229813b095611fc84e900b2c0904ee0218dbf009e0f640a480e701ea04c426083eb03b2146400d832f09c2137c28d84530276234c43c858706f621d22c3c04f07b2010c0a480e701ea04c426083eb1b7e076428c801b065e42749cb8d2509c21374144830f060e1f94b02452b809e0f64021814901ce03d409884c107d6114c2928073044e5964a70929b10e20cc470a87af1122096c18783071da228e2292c4f70a7e12ce2e495f50b1223021bbc0950b5e096c29f9659257d04de2c886b082630f64078811d83b63f8a08ac4b317422f745cb8b9f0b0e2e72021c04307b2045432e80f52612076430a9669023a16346054115826e0ddc3db80630f6a1e34021810107b2013c08a93cd023a0724098835317ba37842598b93173e2e549a98eb910f912ce5ee84b317722eb49d786bb1e2a4d4a259c87d1492291c67f8da71b0638c42598baf0ff2374a259c87d14a227e45238da71492332424993530a1a2eec50a8ef71f9e1bda08ac3770f6e1ed4a59813700860f640278093012204540e081d903863f8c078813500e2289c292852b27e6148426e84b30b220084600816d1a4a1aba600c891213a4394b0244b3838204d4a59878d02024d242c984b31a4a28ec51cd09d2c09289e0e08135019e1edc3c68101144e02ec27b853f0b8216242c5857f269228e422988c094732f7451c4a27838204d43db87b50f1a04042608bdd144e14fc2e08e850b124d2451cca3910fa29245238cc91b4e282c5c993531729282e47f8a0b0bf928e65cf8bb9175a4d4c7878f12944f00840e081011bf631ec9a4878d098212ca47fc5d10b9e2e8a2c3ca1511d9130610e835108a65382259cbdd11aa582c87084bd1c56104c69a4377826e010c1ec804f06ee024c0ec94fb0cba12cc0108e488967010c1ec837703b23f8c07880cf0cba04dc02794fb01264f040dd81c10176161cb47854306f6089c1c0850d27e6137403985890b164d24205945b1182372c84e960b2d2a18bc2e78c2929e653421bbc137008604041ec804f06ee3f8c2598a2718d2076c67884c11d4e16b408e8547003a0d4c6f0968f044e01cc2818c4e8983010c513813707b2013c1978e15052208742604587817613dca3080730662300209bc04307b2013c3d78fcb026e3a9c28e8a2706ef039c08e41378f5e0f6402794a5008604540e081d901163f8c28d80f10a8a150c2c38135a8c223fc039404387b2013c3168649026a19141bb87af294a3cb402180931f6a104c2298e3328c1010e02783d906ee1ebc7e58135096604dc3248ea70a3a010ca308fdf071609b43c3887114713f7ea30811d06a63784339404386ee1ebc0278043018d3f2e127832f052138ce0808115011651dc28d94a90bd238ca7dac13506ee1ebc25983d9009e529409b838b17d63a9c08a81c1011651dc25c851b04da1e1a063c51d018717242a04043826a0ddc79687af07b2013ca5286450c9213dc2c6804306a6031c0618de1070a37ec3168413020219f47194f2daa9a14147944e339a6a38cc5e28bd7274a2f62719ca150a16297c6d78d831c6223b45dc9353175938c65db93531755360e5d89353174923ce34186bb11e534d65248a4719fe369c2858baf26a62eea285ca1511590dde02783d9026a31a4322864902020ddc1c5841308a6142a634c7b529f5142e5f196952c16438497a8a49148e33fc6d392f300290dde1ec81010c9204d43228d35045631a462794611bc20d4c08e81c11e8a0a041bb850a9a6b21c4a4f8de10456313a634c22b0c8a19240808c4f043a31a4021813507b2013c2298de110e604740e08f4505020ddca544c698456191409a864902020f641a98de1189f2f8cb4a960b21c24bd45238da72335282e50a86831775142ea5982270456192409a81370c8a18b41ec804f28c201cc5f5819d0d022f8ca4a8c4f0a8213a4285801f023a024c0e08847097a23545058d25116637b2627c5cb01260474605c35314713006a158beb812a02441978291011212e2513c3d9009e3f8c2a2854303b6161c506d461293601ca1bbc3d9009e0ddc1488e1503ea130612d80950122302a1bbc50d02020cbc1bb84b1096e28f47da84c110e60d4c1a79053008e137428c8a0d108e427483a960486ef040425983d9009e3a94260835306a25a3c08e83770382076425e44c187b237849ad8be321c25a54249960b25aa12bc32e44b387b2013c17784b3052212c47ed887907b20bbc02784b3052212bc0a1865d065e21b41c3821d087a28e4434927d10d613047538115144e010a260c51d292a1e1441085bd141a2aa2259c3d910da0e1c10e82ef087a28e46f0886910d6013c13684b31f6a3004127877f29522fac556848911aa1302259c3d905de12cc7ed8879009e0f644368a39070e08740ec82ef0966313c0a4862d08a2330c6f0886924fa3f6c227843d12f2093c3bd877f010e305481585c90b7e150435c84e9299e232c23a88b0989f013c09b8c4f049e1dfc04385c90a89313e12d8095211a302e290801f023930067da887897d70f6402780431d823fa42578290955b045454ec1d91fd1289e28d94a893a70f0c1a180d106d924b63878f2c91e718c45248a4714a233246d389f91f22528437784e926bd238e3d8864324751d0622988d31179))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xf643d78fcb01860d4c0738aad002e3cb47f485c90a3a031ca4a858f027a0a44140843d12f204ec3f0965b0b7d04ee140843d009e04d41bb817100e61ebc1ec8fcb0186039c5568017018e13a409d82071e5a045432481fb0c8a18b4410883d299e554c7fd806522150a061ec80c301ce0d4c1c2413d895e0e12061c37702e201cc09a83d9009e1ebca528fcb027a031c061851b050104f63d784f7011e0a02061c37702e201cc09a83d9009e1ebca528fcb0086031c14080c3027a2a72140c08b14aa3a04996413d822a04f4067837702e201cc02781350f5e15042c585c10c8a3ca4a4a81fb07b2192438c941f0a4a21ac2f490510f0e2084140838104da19ca140c1150c5a19140fd8171026a0f6402787af294a385448b8383062a4394209955114de216c5188a2f13a233fc505850b174107ee1bb817100e604d41ec804f0f5e52947e584b3096e039c1f5851b09ee15020b8c1350f5e188209ac377022a1914324804307b2013c09881fb0a6a14ec2978171141a01cc073813d2cb2130488b813482e3114c1ec81711bc228f41a983eb0a4a160c91c417180c6114c1ec80e7027a13041f58171065e12e4188830908fe4274b02871d1da105c607384c107d604f4031845307b2096c26d86d70502245c1c1828902e221c443981c7095242ea140c063213a024c4238071050212e42409605147615646f644db81ce13041f5813d08a60f6400d85510a4a1e2c14084db09711496438887309cd136e23280e707d6006c36b909d193616fa0fdc13106ee0454322864907b2013c0fd8331065e01cc25b80e709820fac25984f71d8e150426f94e306f65a3a25bc45300860f640278de11fd228f41a981d901860faa0fdc13106ee045432283d9009e0a4470a821d096e37840fd887106a60d3c046830f060e34cc7688587147112de70a821d07b2013c148813108a6045409e8beb04b512ce22984b287fb039c1f541318262033c1ec8043022a18b43248645009e31a47f481c907fa04ec1038be3096e2f345e28bd91742474c37d8a5127de45444fc85f90de112de02783d90262033c63481150c922f8c0218fe903921914316960b21c25a5471586931492294467f89f9115227048af86f10ff2541a1fec78d00c60ff443e8a5113f212dc5d08baf17761a0c6dd44b7942a427437843fd97aa2e7c5dc8bd917862eb43fc93af0d76475c4be40c389ee006c28c80c28277010c1ec8fe9071612bc70a413187b2013c6348131022a1914324862d17c6582c87096950b9e21f444b8a49149e291c6648c571b4e17f4a7e86930dca2f1488080152cf635aa098c1150c8a192431683d9009e04c42868c69027509561b38693185104ee5f1960b21c25a5471585cf1492291c6648da70bfa2b44349915082630ddc12a8131012a045432286490c5a0f640278c6902750dde02183d901e2076c7f4425587b2013c634804f0122045432286490c5a04ee09d81fb02760c545f1960b21c25a5471585cf112e2924527936d19923cec27485fd0a8253f434985c1220221720fdc3d9009e166c1484131822a1914324862d07b2013c09880e7002e31a4506832f03f604ee031813a83f7005c36f82910112377c183813b292a193433390e12d2a09543dc87e08263013c1ec81150c9204c40fd806306ee021c6d6946886ef010c02783d902860cbc5f583811c2907ee08a86450c9218b40fd87b5027507ee02783d9022a1914324862d29f604ea098c04f07b20ddc08a86450c9218b409e8c69141a04c409dcbe30a7e21f452486dd1992282c4b741318dbe1914324804f00c651a4a4a92bb2ab613dc7618676822b010c1ec804f029236fc06780f5039204ec25b813103f6045430d8063211907ee09884b7008636fc0ec804f07b2052407a87af03f63f2c00d8e3e822b42343da87b7022904c6021804f07b2052407385251b7e076425b83770276072407a80cf0262011c28d84df09ba136c1fe87b70b5d0ff60218dbf009e0f640a480e7026203d409d8525096e07641bb80470a36137c26e84db00360cbc28680cf27825a3c14894fb044e377c18380730b161f8484e96952c16225c3178ff107f9136e30d80630cee3a4c9e044b78cba149409d804f07b2010c0a480f5019e04c425b861b00c62f7426d833100e617242a9854709d21634282867721c22f8cb0585cd26d9136e32e8043009e0f640a480f50c36018c0738131052238540fa80450456089caaf851909b652a4039465d8262013c3d7851d0a8a17240398621844e0cc470a44b7812a010c6df81d907b2013c31087b71fb64fa425b95132855188609d80431b7e072402783d9029203d406785af29f604565ee8be3022916be5ee878d0f6a045608a853f10fa292452386dd1992369c5058b93172a1884a50453f97ba2e7c5dc8bad275e282c35d93008a4b04ec021804f07b2052407a80cf0a4a42542dc85af0f1a1ed43d787b700c614fc274865c8dbb29245288cc913f2282c3788a1517411976870960b0c764db42e88bbb17662ec47ba8bb68a4b010c6df81d90dbd0dde10e948b003104ee0218dbf03b2013c1ec814901ce03d4098845309820fac09d852b0a4a01cc11383311c2a1ebc3db837700c61b72295c5190dbd04ee02783d90086052407380f5026213041f5852b0a3604ec2c3c61b1aa6018c113968e8277) (ReplayFast.packedGroup 6 0x26600b91e90032006c23280a713f610f483e83e91086178402083eb1cde27fc5248cff1a9a38cc054804713ce267404387850f1a36a404c949d0df20c9438b8a0108120acc7208f650576061c61093329b53006c8f4847b014e27ec21e907d108617841f58c0b1cdd27ee00d8019002e36a44fd4cf186da0da40c182cf012d0fae6348a3f1042210c2f0801700360064b4c80a707d647a471980a9008e1c5c4f58cf118d938fea1285fa9c6731a4413906a9c63355441b85a50ed537ee43288610f323a1c46295be9bdb1e647b94ddf90121c449044be1948e306c12083b5149e315c3cc876710c60e741cc81ad0e0a1dac911895d0216043c58d88dd247e2f826e9ccc922f627926ddc7a90e1e1e1a6d6c5d70d96429431184cd0a9d31ee710952c98035a6ca5f801b0032005c63d8da913f637c4500835b20fa10f46d688430bc20fac73783cd11963004232908903ba4d826d6c04318f747a463d8c68947f28fc412906a98f741ac41088430bc2010400c801b002e011c043882701521e143d4947d18f628026d4cdb328f9360e3d78062999b460c585c9430de12abe34185d1199925ae4b5862493bf277c3b548438032005c00d8023108602a44138c68908721dc3d5884280830104835488d88de0e9419e830880832abc31680190036005c023804116162234449908c911b18b46c18aaf1da602a4585888d28fa209c31b92cf218e34ec053488d955e18b400c801b002e011c020888d21192c2e5578d830c5a006c00c801711ae2afc5008dad1b521edc053893928d2234c1f58fd921a247a45858a3f28fa0cf42eb8f269b5b18b400c801b002e011c020908c9b532abc6c188d7006602a255fc8e3157d360e00c801b002e2934317947c955f360c2f049ff910221f43c683a30036006400b8041010e0ed44ff828f00464e045574d838032006c00b90389aa720843c24d358d96358a681c10f0726491a67dc06d054e3b42678c87b002e006c00c8047010e51f443c90390f0a31ee1d58881148e306cacb8da71492353c6a6878d0d860cf400b80190036279c4ce8037118e3f543d78023127220b41098c0506da26b48ea919d13ca44dc58387370bb21fec2794c6d8036005c00c887b10f22084269c047010e1e143d384d298d339fca3e4c4f8bb21c244f24c0ba8fa39fc41086c31f92005c00c801b13ce267401b8047010e21ec81c88790eae1e143c6887d240a291c5268da725aa4b3c81690870bb2436a600c0170032006c526933b0c7623b48354aad876245b2550c34516fd0d2e1a588c6953b51cc25c4a6f90ee1c3c8798a55a37e1e1a522c86d10d20f3493e4a2790da21ac07b938a944b16341c495b50c1e1ac2332c86d0cc9270678e8e2a91ff0ba430948d19a0621fa1bbc5e50a02185c892875286bf0f34b04432f99fe33242e89141115217ec16781830af6386c474805f124626cc51288d101c20d7c197837713c9234600580b10e5213d2197ccc90bf615ec8de832f11b9197e00580af0cbe49fc403c5a10a9d106695792c6882f106420b478b855242723bfc6bd17751df638d92c52806023c99646dda13a1b723bdc5e32aea3e3c04595852ad51dde1a78c712a0a1c6452246e59fae2c0a36ec545119519ce7aa8b308ccf128c597465d9b4a2cba310c6cb15a117e62078409037a2a822e4c465081216ba297c52f11fe2e4a2dfc821019116be23a96028b37426cad9839e8b0f41145d1454588de2e1229fc6b90cf6427229dca2320c914be47f8fc28a172cbc76f8b8289b72e443458b8082b30d4c0ac958289834af4721840a896f22a4456857102f24e52250d0810942102a259d61100e512be085863726a512ae3fd943e89430d5c8f3448984261e743fc92ae839f1a1c0e74381942a2eec3418ba086ef4c1c3848806865f4a7c1a0880706231c2c4f24309885646ca140d125289509567348da882772dc45ab8fe1165103feabc8566818752e4a744045809e0f647e580c30c5a191402240c38a8a2a1428d947e808b04ec02783d91f96010c06181fb010e076402283311c2a0b7c2614045809e0f647e58043018607ec04381bd038a1204022886f0e321c5c78d8a38808b010c061804f07b23f2c0fd808709020ac40de81c5008a21ac3bf877b292a1f9433f8a38808b010c061804f07b23f2c0fd8087038207640a181bd038a04ec7ed846501fe01140cc851b20a25254410828081ff033c0de81c508ca03fc00f80c106121e0428682551196427461a905884ab0c445cf8bd904aa2eb2188c8cb22a2541ca8588ed0d865952184c8210efa52542a08c7b050319ec11ad09d11a107ee148828f066208d2061d4b9009e0f647e580c3265a12040fd40c3a972013c0b8813b1fb60f647e58a7d05021504274850500e6011414884a103f6328424080492bbe39bca3e906b0d263bdc3618cfa808b021c061804485030f64027877d18da0a44240833103f7013c0b883d91f9612240ec81c1038a06f40a1808b01ca01cc282870f125a5ad486985910cf628e209dc04f07b23f2c02184a909560a4470a8087150a070432486450286235409d82350e1e04f40618ec102e3146c27d8540827b01cc6898fbc827701b411480ff018244d405f85410eee1dfc43a4135973e4ebc47f85fc81870f640728aac80870454322837702e201cc0218135009e)) (q (ReplayFast.packedGroup 6 0x234126821d0e36081440b87d10a5a21ac3d787828a5b18443d7828f0a621e12259c0ef0bce185a046c08f020a163c2c2808c85170874046c08b0e321794a0f408b81160232127ca471b4e29245518b1917822edc5708c01175504161e6908928c212ca047c7af020a21b41a9835110e214b443983cd09f23ca4127881b05c2023a127c87310e2362a047c81b06620a2c127851b283e1e04abc8844811b023c04680169c73024ca9581dd097138ce99c8bae820b04141a8886d10e603bc38b852d09f2146ca0f8da98f9e1e026c5c585283d041638b87af1b52041494b8d8a9b5321ac43985e70bca4a8c10e852c9b170f34914954d103d04161e69229000e37a46f08a3d10e60d4c83c81048aff15fc3ee4d03a01243e2636c15d0cf931a604882b1182f4f4c24084be98172e7c3458bb898033e8c2eb86cb1a3e4d4c4448d0318092b5e5d8879d16912a565e2879d16a929365cb879b173928fe168833294030d145b849ff8d7a417230ecc1b1e4218747b349fba61e59a24f5c20d00124dc41b4818321bd279e4989175098a17fa4cec9790fc926561e9804f0f6a08ac9ad93a92d2237ac436835309f614b20a2d30f028924e601d803d094d2276436889c9113231c17d88ca910f18d4378484d8f6a35da303c63911011786388880911761d342c68d8a89a72ce47ed8b5087d7213424e432587a23342181c58f0c21021e04a8486807300e419284650606432201cc0390eae0c0c043801d0bc2234c269834f08925b441f5805112724b5c781860710121c444ce8d9f110e22244ca499d81820e144498895132b121c3a68093204d24e618183eb0bc2134c224834f2da20144043815f017a344c1c28dd91126225435885890b1a151a303c34f0892103c54a806d00e20b5c3588dd880730c0c01c8ba70c0e433c192488ba0462ea2303c4d3165e17844698b8306062e8c5d5909d010e0d3c22496d107d61c3c5a394d3172639ec34180cb0a163c0c4fe84652a7d0fae04385e1069e11242f380ef1de20e1411688951bd2184a01cc5e11b4a00e2181c087003e00742f088d30552178c4b38c4b27aa0c0c60b914a864b021c00e834f0892349405e938923b1021e2f0808700720a8e15493e0810f0a8c6ec85e10892021c689881301ee1b848e388950e961862043c325054637641a784490c0e190c0438073103603dc15791d8810f1784269858f0b1658a4043805107d6224c2a346078bc20c941518dd911a60d3c22493b9081e06f430383850dc24b642c787778c8658a2303c34f081e06f49cf8893112a222c2fc8487296a0254afa843510de1e0c9e044358c22184c2c78788864b0a8c6ec85e111a6134c1a7844900e201b416b8fdd0dc24ee420780a700a2224c44a888b02d2178cb14848710ea0254a0190268547178446984d3069e112445989671f3a1ddc6f486ad1fba1aac16982a300a20e0c1c48a25064a22544458607086a21d404984e11e491dde77581f705a60c9449c81990eee0e14389889311164fe43a64939864a03ec039838523b2163444994348bc3112445f89390bc2259e35182a89273112445e88bf0b22011c1a7801d0eee402c03992b7017a4aaa3bbc06d033247622f0c449117a22fc2c88047069e3e7416b8de900e63bac0cc81f723b1134e1a7844907ae4e641c18385055203c407380a705a601cc26988bd0b2222fa269c34f08920f5c1c280e707064e6415480f1014e07dc19282d300e6234c84e843501220acc51d85590e3a3b9a21ac34f02de4b5c2438f02864b023c046808b1085029e1a78449064900e6469844900720f5c9cc82a9170a1af425196468073234c01c80a717090fae1a7844907060e1456b8e2301ee0c969f593b8810f0d3c22483d52a2658441c286e101de03dc40792b702de02440de82b3277100e622488d31656021c5c186c30c861a8c6ec85e311a6483c07780f70eee28ec01c40a78892234c59580870d7a234c5c6834f1d22231c46580a71716463c2328c71138e21dc3d58d250196179429640a7971a3a444638b8b0e2e463a043c34f05522e045c286830c7a1af42e880870dde170405389cd015326a454640a78bf617f427480cf070a4e7c04cc893112a151a043c5d10d060d3c4f989e11519011e1a78449117a22fc6508d13102a063cada8225152901063fc897c806f3ebc5cb4017ad3231a400b8a3e80371a6c00cc7f51151005e6348e3301521c5c60089391086178404c83c100820fac73789ff148e369c60d8a491a9e33fc6a680190036005c02389e7133a00dc04388210f0a27ac3c6947d2b2e0cf47ea80a7064a292c9538213053a0db46158e1b120a47546028921260e169c89b908701c50c964108e330152006400d801709a5029e42185e1008227fc5238c1b180224e41e0833d1faa51f4acb8a490036006400b89e7133a00dc46285a926aa3014087861d13ca46746364099a982029c4fd91e9087a006c83e88430bc20fac737847b18160fac73788430bc201044ff80991042231c35c801723d2006400d846508fa11ec05389fb087a41f41f48a4f1e76292467f8e330152300449c804713ce267401b8087108a1c5c3c38c130812008c3c682a712ce0c946028995140210d461587ff1155280642185e1008227fc5248cff1992006c00c801702e605bc99e8a4d1c7251f2192c6d328f9) (ReplayFast.packedGroup 6 0x1eb43d2881b1f560b8c45f88932416234c3bb82a920d103fe3bd91270efa03fa3bdc5b7108a332c04894031ac11dde3bd87772a6e45123bdc6a302521dec1a6cb8b069a2e326f7d5071b091dee3218def0d46178c30894ad02d601f427c877a98670f7c6194c9997522cdc7658c98902b370c6f48815272548d6186825886f30cf41dc83789ab70cf42378d5a89130ee4607842b0912297a911d60f17210ce65938b1316510c4e189820505b20ce2904c24d214548165cd8b37176a4b2c5b251e9925e04b28f3c4752011477e5d985d1173147665a485d1168946fe2ee8904a36b3d545b951b396f22d3c7918b36a35f084c55740cd819a022a8c6cf210d862cba8c2d24316dd31166228b6ca2f746bc5b043198a1a0c628acc82104693cb67968b34a26b2e247aa8bb2a1fb0d3c22491c7081e02f40c580a69387168414c89691386020c368921ca1bf14043a94faf8b2244947d7464ba4ce2d3a230c8090e2247f4230864a94ab29543c0449186a212420e5c6f103961bba86dd5cd19f616dc9c750bb90423a52826cda5174904de45f813711793f7622d8fdc8e83234c2298fbb0e82402c408904c9e47042c1d98f231d69426e1ee934ea0a71c3c1ea822b24b60a4c16e905298cf13a4633507581e2477a829c22b26090f5e3d8944910d221b483a905308b60f5a846d45b2af24e3a6ddc3d1287509be1378dbaa0ff1c541174a2586a20d4c045464b944a230215fc4fb0a36192c2a14011808e202486a8ca10022066c15f507d81d6022a83ac815262941ae2f68e6ca0b3451c1c245bd8b7a1b7a765cecb095d12461a7835321ca135c04543d787ae1242826c19907a225cc671904ca0a71ec409e435786ae022a73bc6431ced41469c785b70fbd41160c68c8ea0771e3c414956510a940e637d870104913bb668f8baa810f024c0434db1874e36c2276c93109da30aa6d8c33d1dda36c4621502f869e103a815c6af033940261a292c321353f863ef85b70fc53f6e3ef87e50b0a15927ebc873094a0f4425683dd04c6102a7e1c58d0c293c5e5af8f5516b139ce2a288c88ce73d545c0418985521abc7e180390d024274297818929a64b343398b8117263c5c5964673a13a3f5c3398e73170519ce68f846f1f9d06261ef8c8d05521abc33988b71f865a9c4368188890f103c20481bd090d06261ef87b7009e19247ed8093012a121c9e6818908153f6e18593c09fb3160c85b4e739ce62cba7e7cb8316b24bbc59546739fb63f3c3c58fc305521abc01c86810a5e534c7ec867316553f667ec8b5d1ce62e0a7efc5ed2a093f767d588bc9fb3463478b8b589faf2d7c5c28e7316613f3e3c58fc305522e043408fdb165a534c5c9852f1e2d3f0e15486af00721a0402488d31f862d7c84e8fdb17464bbc5984fc38d7a0aa435788d31fca16442218d2928cd3ef69e988d320753ed6352861a9f5f102c359818f00e53e7622181291fca234c45c880f28cd3e3e076808a9ee71844309850304c63d969e9840a9e5b186c5cc8bb300261a0409494b09e4b110c2044af7867a2bda78ec6c92469312e9fe8c4b01153c56b398bcc9e1f501c9ee4ef18e1e37ac3a7858f27553b9eb3881dc99cf17a46734edf855e5992763c83908ee2322761d26b12f93ae62f385e5011621bc753c507286d3a4e28d84f90a793a0659c8639175539be38d825120fe1e0a724c7a7223618b471c94929c871d3c3a6822d0a1201ca71cc5e70bca022c11291e49b53209459b4d8b967218fc5ce4c8585c208c23bac7a90ee930ee4398c8484eb09d45d84bdb8e2e161485b8da8948b1af45d84a3da5d62a5a4c2c86d070513662408408896720f441f801687fb120400b437b80de01b422880f1295e207a09ac0430269075e43887190e360ff46f0413588a60f3409a81d7026a114c1e6837b1b021644ae08a0d032a433c25e437b826a0234a3c8d8083af0d4c6f0838301d60b8403985911b0104d63d7813482b317ac2f4808a826b22cc0478453011a0f340eb886b10da0bbc5228383019e451c170821d026a19f433c85852ace34cc2da907100e6158c00b815917b504d688d837b16762eb409a8bb9187612ba1bdd09d056e291c6d388cb08ca349423a957c856f0adc44093a522dd0ade82484d884eb1e6c5db41d79166114c1e682b70e2e28ec6ed827507160e1451e834f06a62f6c25981d7033a06f40ae84b9213a09b44c24275856e1c5c6ed8a3b11660f340c580eb032209d44398351069e0dec5ed81192cce1b5c84e84b31a52071a51cd3a509b332dc44044b38e2e005c6b092e684eb0adc51d80eb0e2e09d4046808f0c96114c1e6838310ea08745ed84d909be1e043c3883d04e2172c2a342b784ea114c04683cd056e12cc3bac70f24f912ce79484fb05150ade7d5920b103509d62c78585101e0adc259887110e609d414544b3856e203ca61858b0b1e01bc046808f0c96114c1e68de10706451c95b8e3904fe151a15bc08d011e203c2c585850b1e01c4037864b1166114c1e685470a7a146c1458de10706451c07d821d04e209fc06084b3256e21d433e82b70eea427469483128967005c817840f02a628e2145c87106a20d4caf2408f90ee1eb4600408d879a023c082858f0b0a1644259808d08a60a2c1c14c0191a633f2296c82517a9023604781050b1e16442598f29079a))) (q (q (ReplayFast.packedGroup 6 0x2b841ad826516a2013c3db96a7051a541caa48bab1cfe58942328821138e5b5c12d81fa84cb28444c0895904820e9c3c98a15047e38c40d79240822b21141ee848b0c921ba45e4811f15c2045419e851f09a636ac45183a717821e345d586fb0426175c43389e50b7e33849ab82648a3f21141ee811f0dd22f24326848b15c2234c5eb86bd0d0a27ac5e096d50f622afc4348b9d0a3e2eaca978a5c93d721144698bd70d0a045408f86e917920cf42458b1915c22a8c37d8acf16a20e9c3c98213057a10c421982651a9a33fc6a789e5226e292c4f591be84cb1e4c12089591302284413281af047e38c41934acf8dd22f2437d8723108a234c5eb868507ba045435e833d06b61edcb53886d1756175c68f891b1e4211944f4901b2c3212c45464a1584820e9c3c9924e87af1d04a1e4115908a0f745678bab0d96175c4348b670c9a122c3748bc9023e2b8408a87b107ae2afc5eb8b9d142a147c52ecdc10c5e19a408889f3236e282c37888892931045642283dd0c922eac36586e917922d9c08a95010e8229745eb4acf908a0f743248b67022a1ba45e48abb19a22f5c35e8a5d9e42406c1a7843d240e193452e8e2328ba10f481784d902dd297694d96208a3f2eac5ce862f2336147c4ed4527875a149a4cfd3752529224e0488486908b1ba4b5447b98efa112c4f78de911751df645f86ad20151dee8748507116643b46894777a2ba2362374d15d0d7f541c9bb466b8c8e0264351920f01e60b6a334c6c3139a33244e88ca913e63e947d18889161516fe19e82130dd1154e43b94188a4f10ac19e8f088a3f2e745db8bd70d0a2c645708aa319920cbc50542bd9af60da20a8c9ab1366258464e88dd00be0af435f85df02a111562f1930f0c22184ca5685030f110c4e07a9112851b06f404c950c8517273c2d5804f2ab9089e102889e837b03fc32181bc827721c47b7831281f3178c09d867f2aea03e2102c3db11b106f63d68877113201ac1ed809911b1063632383df00d5059e1ef8c8c827717ac00f809302cd03fe15496052a0e03ee3618ba9227a2dc204cc777013230d407d813b08b203fc11383d52a220e2c1a9947881ff1ddc30d87ab01321ddc30d8877186a04ec22c818d055206f410288750df203ec2d780fe840b21c41a8828b0a36295209dc1bd01f604ea0dec0fb01321a9c61a86810eee186c1548c6b18be234c61b82dd1a220a341e88f39037a1be41028f392a4e1152102cb9d16722d9ca97876c837b026407d88d30d4e30dc61a8c5f05ba0a341d187770c36344417082d718d621dc15481bd1e7221d42e685e90bd6022c102823908aa2f3c5bd8bc10dfa479a22ad21f2be62dd45a08f2716ad06f604c80fb11a61a9c61b8c3518be0b743bb861b0d5221dc154887306b21154991952b133e458c0de8f1a88ab420c7e98eb120c50a3626184bb036e418a0c6c8730bd217ac77582210115026604c80fb8eee186c43b82a922ba128cb5385af051a57e204cc777055203ec30d8099031a16bc2f58e7b0df203fe14680fe856b36945b8428da04657ba07fc0ff171907fe43b93a2831b03ec09dc777055216bcb638ace81ff2dec5d58b392a5e486207dc0990bd61ddc30d8c5f11a622fc7d38c3718ca163c2c581531a222bac36f40998eee186c3d587770c3621dc18980ff055202646358c5f1f563d0c43a85e90116234c45f8c3708aa34446c0897b113239bc31682b5040a08e407d95990a1a487c09d40fb8126147c3dc40998eee186c18980ff10ee0aa404c87a501f6344c7a1936311821d3c43a8dc71f2503ee3bb861b01321e9418980ff10ee0aa407d828d0042149c28f84850cf607fc760818b031a16bc1c495a88a4f1ddc07f80990c360a343d288770626566428680fb0552534c29386771d3a1734439815d002e39bc11285af1db2487c5678b2927fe2db2293c77705524c82146c7a5062621dc14640fb8eee186c3d2887701f60a3671b81530cd219da07dc7a510ee087ca61824d14ba50dc8518527108a0c0414640998eee186c18980ff0552026407d8fab1182063433d867d0bd234cc04595f1241241a207dc7770552026430d831301fe03ec83443138e321c6c04540fb8eee186c3d682a91e8621dc43a866b1c6e530c12688452145026607f87770c3621dc15485bf01f63d0c04c8553062516fe0378fab2a9d026607f87770c3621dc1548f4301320c4e04585e921b1026607f877705523d0c07d80510c3654149f68073062622fc46083850b1e162c04c43138eee03ec30d80ff05523d0ca8293ed00e61eac3bb861b05523d0ca8285cd10ee1c6c18985af0cd616fc049851f1d5116fe43b9599108a148c3c18d2d113e08e41d185be8cd702446998ea886271ddc30d82a91e8654142e688770e360c4c45a889b0b5e0e8c1be8e6f288e081411c85bf0eee0aa496d45bfa2fa16fa189c7770c360aa47a195050b9a21dc38d80510b2616bc189889f07460df46228e6f288e081411c8529209a1bf469685bfa0122dc2294cda517510c4e29480c72b3103fe3bb861b10ee0aa43bd88c118be1df407f806f0aae3e4c07d808b05160c4c2a9c3d517f10c4e3bb861b10ee1df407f85530aae022c38d877b11820aa462f8f930516541433a866f00de120c33580170c1209442df83128efb1ddc703477b8eee186c43b858501fe) (ReplayFast.packedGroup 6 0x58540f18b7716ae209c3ca82a1165230e48ed92b9118e29243718df683c7178c4228b63157a29fc57a88670c5a078c62d486797e6358c52486c719fe492c78e48458bc63adc52f8d3f054221148e48bf2908b476c59a483997ae2dec5b38eb714be34fc8ed82a116711b6e01286db2a0e589236dc6db004a186cb2646db804a2034987964d0bc615aa2f5c6db01150dee1da8b5107620edc5c6837b167114463cb965116a5100e5458dcd13aa4bd20b0c16101150bbe69f87a125e905162f185630a02051212dd08f0115025e2e7863114124d02012c02504b60aa2012c0250d72202c04b8bd51196231c2328f7f104e58b45e5908f049d025e01286b91196434c288880911aa025c12d81630fce11942018413081a102c3ea88730cfa1a041778bdd18050bbe1d182ef17c9100e388880b21a6203428880250d72202446a809704b6100c3f388ab14be298c69f89f910722d9c349863b1c5617ac46348398e22202c869880d0a22009435c880911aa025c12d84030fce1b061d588ae8bd7213c377440382c61f9c5ad8403119611942f588ab14be34fc46388210fca0ab423291db165a1b04374c46f17011b069e9804903b60ccc25f45eb82c6104c215840d08162e041568873009219f41998195097d143e3d08b448807158c3ea824f1a52104212dc02521a6058c406825a812f1444404802521a6058c4068bd717b2025c5d0825b8bc64c3c33e92d30ac61f541278411038a1b7a04bcb2115d22dac55586b902e618ec20183ab110229245238a5114a6353c60d89f911ea3ccc28786810d22025c2378427271a35e489d8d991809025e5908aab07d205cc5c8825b0596025a12dcb6b07560cf4a47836d019e096a287c33d0de21bbc0d185c32162109c1658af71285100e35c863b16422ba45558173067a0eac20192df11022e4459e8a49148e29446a78c1b13f20dac79980cf04b61a0437886ef0346170c4a14403877a45b452988f5148e306c5248d4f08de0cf475e8f33252a35e424c8eb303ca073489640258a22434c0b1880d101620243f38279004a100c6478edf08ca104c9e987ef17ba232c1b38be52031100e869816319ce093c40688091896143c0459125033217ac2014511a1a6058c406880b245e1b0476f87d50a2219fc67385eb0115144640686c10fa2434c0b1880b245e3b7c1a792d712be005caaf85111f6e16e46cf8df112e656d489983d10e8e1e1443c46c18e2240d4b0345118e224d1c40580872b61143e625955f0ac219fc0c7816b00e62c3c04543578b9e18c465442bf8c62173c7979340849f0d541ab40eb89f645c206cc017107a028a011c33d16ce143c19d84530706081c6f080cf17aa218c06c8b9d0c76093c5248cc909a61a0c5db88c10fce0b840118dcf178208947a688132d921442011cbd500462f045f1879f026a2d42011c78d17aa08941158d1316a203c4075879900a2008c15f8bc8849f2f5406c8b9d0c760cec19e8b6708a60e0c7158881049e08ac1da8b50849f2f545e0879f16a2010c15b40d9867a2d9c19d845317aa4b5459c86411d1e2f5419e8b6708a60cec96a8b390c82143c6f080f705b62f3c360878d01b22edc35e88c72bae20cc09d824f1a26390a06cc2db114a2f544608d1301b11b065ea833d16ce114c19d92d5167219046f080f70a1e0e0c103886311821f9c6898dcf1781143e19d833d16ce114c1c18de10a1e14461a28b7a8a1f1a040678bd510ca029c5ce863b19b60ed41db8b5100862ce2053c1991bd21a8c07782d3014d134e432863b0bf90bbe2c884bd0976065416e807284db04545ea86350c8a2e741778a471b4e466c087952f0d8a09b40808a5113f2306c5248d4f19923534269848b023e2c645708aa32a0e3c845688b7b0a221b045b3833d295616643418691176e1ba41ec804f0e7a1e4c7cb850f039207540a1893d127e033c84989ad0bfe4dc427a479396322b844a195448e7b11ec7ea88ce8dd31a045b38b7b088654bc5ce811516322b845518b510dd2033c12d88c10fce0b6c68994f48dd30db42ff82091511166631a8ad11f22221c377820903aa166449e8fb30a2d1b06221811517aa010c1e7834f25362d446f08207019e03c466d868105b637645e787e71a264a045e04511aa0e0bbc5238f2116f619145ce811517aa18d46d38ad12336043ca9786c504da29444fc8c1b149e25745248cc90916047c58c8ae115461b042888c550dd22d9c021929b16a2081c3cc8be104ce20e492046e9aa0e2c645708aa3067a52aca5e847b193a250c63d42ef822a2f5431a82ee8a3f13ec04544d38c8a2f5c5ce811517aa18d4245950702420bbe440826d822a2f541da83ab16a2010c5b341218c6a22240904265859e42e212dc1db273907ee0bf8187110d078e07986a50c2504564228115176e1ba430d966f07ba2afc5e0826516ce2f2437d85e30bde192408f8b1915c22a8c19e825b19fe353c4f2828d16a2134c3db96a711a621b45d58bd71fea17642ed92a705de078c11e890483c7013c5b3811f15c22a8c49088e501c6078c1b781fb2d1e445c7be826d2c310bbe103820d1c2a2394198873d12090a3619e86fb074e1e4c88c425b908a04545db86e90c3609945b3833d04b509962f183dd13f62fdc07a844f05dd096e42283dd0dd204545db861b157e2f045e4811f1632)) (q (ReplayFast.packedGroup 6 0x1bec81d48b1ab6e22c2288c7950a21125e1dc849693831a4c4e049eb8c6e5162235c16508d5275631e96b2935f0564ac2499d9ec2093a4c7cfbd025120ae2f189fa8e7f1e3c41545e98bd21cfa4c3c5e91811179e78c824e81fb431404c40ef8bca03f2045c0ef0115057e0af808a82cb059404540e581ca022a074c0e90115039e073808a82d705ac04540bf817e022a065c0cb01150316062808a8183030404540fd8bce022a05ec0bd011502ae055808a803f007c07e416f803e05ba08cc01f0231007600e816e89b7136c5c2496b96ae2ddc5a08b6d16f6443469e92fe8d9b2ff443f879916a1172669a8bcc86f71b34088927883430514869817310121f9c1bd825b0b9206824a2cd85172124fe69d8b851ca22e0a0d0c39707021c8c245909d10ce22a4b5881a100925a320d0d09d14c627e452f8daf13a20e04297862f1d5e189449f91d7041250940d084f503aa25144d9493fa13a0e042978f15115224fc79f8b9c927f427452f91d713a22c5c69048678efe3c522f6c24f1b3d172612d87b31d7239da28fcb5f16262dca19cc1151671096e12d954885e314bc5dd8ba12b922cf45d78987021618cc365896a84b70dec19c84650f62096c178880b0e224f4c7f5851f0b9221d228fc86d21a6202c38893d31fd6102c888815f0a3d172697c824e84b71724232833906f60514405871110e61ec42f6911109f6022c0658f6504b512d63d88abb113212d4256902a8b930ce42cbc7b111c6190c2838e772daa01448d24353a31e232219cc80906f605143f38353067213a42e485970ce24eecabd88270a8a11bc5c08ac5150e2d0c43384db27ba1e5c23d833d04820e9c4638f011ef6297c383870507da274476b89310c0202b4253459790120dec1a985970b932a8c5708b1917ae04545b38b3924aa263a19cc7e7101205141bd90d306a60ce43d8871122221d440fc81f70b92433449f8aa315c22c6408a8b671672263e5c69269173924fe404837b21a61f9c0a2835306721c443d891110ea207e40fb85970b93119482285c88b2f05142cb4339867257e21a9c8e306a50ce6ae385af2aae0ce492994b0911f06dc0ce4867970a17445c04789974e1e5c5a346dba7860462367d03f20ae022a1bdc37b028a0e5a2f5c6cb0d9d165e65f9134872f427424f437b85e20d3c405922f101a0f441c287892a96102a1a9c8d91d19048e76b895b0766099c091839c867322a44648a5f14ca463c76b88f51962209c5bb839716990bc60a2825a85432dfc5d78b551e462cf212dd09d2c49064e7768bb6828b2034869802501da064c12d861b1f6a178c17880f7028a1d2c309886d111e0e1a12dc19301da1c4443b87a519e60a841e893a904b50a8601280ed032621dc3888cf30f4a202446c88990b5e423c04582251bd6148c67490f283c75344a0294c8828b1c442f18145207e17aa0c9c1e301da009415081931c950a865ee85071b35064e076802521a61f9c1508339115e064c5b743398cc60edc1d88b2900862db2150c0ed1012434c15083a3076e0ed41d8837b01da00944068711067221f43c693a91e421ae42cb808b06a649f48e145978bd2263a19cc4751492291c67f8c1b24963c8469b83390b2e3c7401d803d0741165e57e8aed083b010c5784339950e29dc0218a7a85431f9c4048881149233fc4548a47183603b4869834508ea3c846088f671a6e3f5401d819329fa22bc5458b011e39078e40480250839064e28382f081db202401281e3032603b4a9a41e383c6178c406930f0ad5064e0f1880d261e434c150802521a605cc3f380ed0672550490f95f90c8242145418af915822d5c5a08adf203229242188cff11523f24684940f0d2e30b2076c80d03c6064c4058809277a03b410f91e481db203401281e3028a4c3c2f190d3011603b489141e3901200943f381e30db6165c5ec8b7d16d22e7c4338b3a8b2f1c443f38809004a1b6c0c987a50b2e24fa4b9c6931c2124fea9a921f2aae0ce4a688b571ca618f406e8a5f107327444bb860322d22bda2cbc8090326081401287e70db6165c20e8239107108160358205194520e641c86932caa228e361968c9073534c4548a5f1dae20e48d686c316e22cbc23a83a90b3520e64548a6313f2297cb4693f11ebe41ba2cbc1930e22203401287a510ee20e4a87884321a605742cb878710421f3c29194371c6e57fa433c0dd0752018236dc1e30326202401286db108b55043bbc77722f120e62b0883d133a121236dc1e3032600940b38e4a8d83376c06c41e39012009486981730fce078c5b38b6b16ae2af45ad8a7f15ea394c349863b115e297c5318d3f13f238ac9258fbf1a120edc5fa8c111286213c37b41e3901200940f1841da2922dfa0f1c0250fce078c3608b6e83c721ec5ee87e707564c620c9c809004a2034869880b0fce1b6c0f1819317ae2dec5b391e31739064e43d81730fce064c88d8839083a2dac5ab8abd14fe2bd4433441d90f6446c5f98a511a8e293c79d8a4919fe1e54a408ae916fe2e84880924b1f7e215459e833f0786361c96f841d216120e659a8b630786521a0c9c19316ee2e645e691e316c5064eb09879510f623543f38839197e11940c983a307b222bcaab4839904e1e54ad188ab135e297c69f8bf30dce231a0c9c7e703b6064c25e831508264c0a0f1d30f1072) (ReplayFast.packedGroup 6 0x27d44f989d119fe3fd4915807d083222a434b8fc92c7510664128c9917a6572c3f390e9209501f65e9832d240a0aa4abf4061904a32645e98b17235236a4416882f00fa318c196863d01ba2fe419e83a911e2018421984310ffe58ea030cf0f00c236045da407d962e46a46d48d1122fe209464c8bd3153e2b7441795cb1c0e20846338b4f00a20efc3bd88172aa246043ce82131cfa1064019843308622ea4361863703961a048368d4511ae129432188770bc601f41198455253a094c3c188711ee51dee3bd95ca98cf34448bf8d412b952c5e6d48e072b9621dc688917f07a2227c316882519322f4c3218ba918c60cb42e7865713ea27cc4e88cff1d7e4d4472986f918cd195e3618ea30de2212c58b86569a2320942944c998132390c64c88250d7a123a64cc8251c0e234cae58877180246a419e88990c5a4d3c1ee83a31a220264721909d175232642eb8465117246ca721cbb7104a2ed271bc339176e2eacb4284ae9c13033c1a782729c0f1eacae54df788421bb26f1c7a521d5377683e80cc989b313496b86790cfa16d400b4c4d82d23132579c82515e5376e0d28c9d0aea4a0a6e3cfff08190dde1c38377071536b607180092435165e28387b10c86151c2a185ad0b2d36ae15488770bc621d21bbc87106ee28926a4cde908b235223bec7150ef935263568de91a2608b46a4838910e2437c5124d499bd208b43568d130c1e1d4c6a4877c9b371ff460c4d99a43e360615480329af74eec4644c5998b2310a6bccbb706724b2c5b3406997ae01a45e944dbab9635e469d84da9af316ecabd846f2c363c2cb444d5b832e10326aac2d70819341e34789049877175c9e84ad38ff25012563cc7115a630ec0609475158d33861a88fde98131a2c68b4ac1874e0ecc5934aa594be3f24481432f8d160cba189c3d30625275e239968a926705a46094837a43e00ca188c34706211b4652f8d3f1102378a244ca471b4e29244f085d71b5a4714005913886f3386c25582150e750cd66aa88371c110af63d48062856b33fc992426190fa340499241e587560cf40d741a58da251320a6c03316fa0ec45b6803316fa0eac1db866316ae010c594412b96e23cdc5bc41239b8227ca019c0330f5600cc43b8f0702460af467e412382462dbc0a68b2916e218ccad99525056a00cc3ab8af915822d5c79c80dd07524b044e689d71836369c4998ce1094e4a4c8dd812b034a2bdc0f28cbb04c22a9215ec14d2b662dc47838b7b02462dbc15a803311a62dfc741919b16f2276c38b8cff1b8230220a6c033029a128c5ab414d806621dc0a68b7f21363c1a0a6c33d06b62dec0918b6f056a00cc3ab8a8315f22b041bc8b751daa35e45b695a3074a303c2448d07057a297c53080d7029a083476b8f3b2a4a0cd4393919d264e25441248d5a9af34574019437980664574019870f067a0d6c0918b6f056a2db4ad183a5115a0af452f820713a21d4427483790c5a3abc5b84379856a2db4019887715062be456096b706f22d02504ceb9217d048e0918f068a4f20847284123806635e40198d410066048c2938d7b00a21dee3d286430a0e150c2a3851d0b2d048e5bd80331a822dd46bd8b412ae63ce43ce8527165235ec5ab83bf16fe1fe415a803310ee2a0c57c8ac111520af452f84310866281c4bb873b0e6a0db437c80d102464c1c11c8e1b0ae63dec335c82125f5149e019818d168235ec5ab82b51e720e9c8ae8b6d0cd62dfc29390212b462dd406782bd040e3772335c03322ba2db43358d450c8e1dea335c033031a2d045bd83211af62d5cab98a09082619ac8da4d7b9af60f447834d7b91ae00ca690d05b01150ad615a8b7a998b191c73342b59a422dbc01982b516da33145bf8d7991a635163218ed2998b351415a8b6d1a422dbc3428b730bc62d046908b6f0d0200cc32188d70ad6184c30883a307a22dd476a80cf09d22d5c79c95730f3a33148a94d45856a2db46908b6f006635061ed88d6845f07d41174d218bde1a0ca688d2116e5349e36496ac9a4303f478346d38da6349a019c0330c3635045b94a2d9886218c74345f78e22172e3d88d768b2f141cafa85cb1aee1d54038907e80672ddc6a28b4116f61e5c2fb882700662db469080510c86358428387b10b2e234c2a38b79276a2dfc2e087eb1459348669085f69ac3238c7464d5b95062be45608b6d0b5e267a6a2cd4507b6518c5bb4d45957e17da3bec71301150a063be828121a917de5bb8b7b2036209c5bf8d4116e603f42fb4d4196ee35945bd4d338d761a2c70980409a430f7455f4d198c8e227a3b0c8630ec20e72679c20d17ca4a7a665c6a32c55320e51283888103174432d86590cbe0554040854e98f7351411280ee857f4d045248cff0d364f6415f401ba842006c70d89c90aea2322635c8a72cfa30b2213c7fd084e08549568c1898bf11cc7d04c45905e11c623888c898730ef45fd8d01181d302676a88a883ab4cfc0ea4c038d924cfc3784bf98d924fd2197ccc9065e2a425fac34301ae0db25f2c86110ca44da276d19d0e6a1ccc10684ec961f13e43084b0ba1a6390a575c1ab0362561a4c8ceb713223142567c22d0a0a529a55dc0ef10e92a26361961e94ef1e3c641499f874a267a532d623012d078e45281e2941717bc5054a5d867a350250acd19216528261d28d5a93f7)))) (q (q (q (ReplayFast.packedGroup 6 0x452c33e4aa582d23122538ca2510e929be11d839c948b21f451accb510bd282e340861893371e9c031489981ee344a3a0c94d043119be3da85e080cf019c45d460184261e841e086011b360b1c983804a8c032424482899b11fa563421d45f182b2066c0cb8c6d0ac60332248c0e90c29106616f819700e502162f1887503f202fc907861511b2021444c43e1843e08a4039816104f107f60ac816b0cfa398462640cb83fa42740e780cb0f56127a065c1fd213a073c24f81fd213a073c832878910ee427438b95e119c2375c38b8abf0f021e0c28d80cb04a64b5c1568447182907f60e780ff0c360aa443b87ab09462afc2418cb11042018438b8c670f0631c436d81fd04a2517c3ef80d90ab619d4337881f038e01b40f043d78ce238ca11fccb1127d073e1e880ff07ae1e343d5861b0832582c1c083e109221eec43385f115c22a8c58c8b5117820ce45db8bc914e218f42e886fb2bba3afc4f98a1117f2073c11f8d0b185917c62f88d63177917c630d8f750ff2477c5a68bb315362c4456c88a91d8629644d485eb8cb61fe44548a5f13a2231c4658889105a06a460289bf0bd615b4277854e8bd737f430080af2339124607f83d70f56186c20c95d707c329141f086bd0efe3dd45d9441988a6234c3a08fdd026d0f5e07f83d70832124443688770c36582cb4a852f213a18bc2f583390be2033cacd843d2c4917c6b4a909d1ac6225a248c0ff07ae0f4420c889f0c5a1924248861b2c165b8c29785eba13a5a5475a89db1992282cb1289c71c11124620c80ff157e1c5c1e8889f0c92124441087830be22b1a25ac8cb08ea00ca248c8c71962427220cc061196236021ebc3d11802234c1eb40ff8832081407f4419840a36021f0c6bd176d0df619c8b9d08322eda102c17504b636640ba820504b71c443d883d127520df412d874f0e9a08b428284fb0922518451a807286fb1ec41e893a9157e3894537851b0a462a944964205840a05d443b87111a221ec490f80330bd641ac869911114de13ec29185ed02be22647128fd7096908163d8825b0bd505d60ba82051a221ec496683e1162600cc154837d0bd6068446c85528bd71c4468c417582ea01842f58cb18552340a4c0cb39171a395c5d546af89b62eea2f5c17500c21abc2f588c88ea33c7c5d445eb8bd61512357c17520b90df684e905c82eb1ec4688871102ea21dc55f88d91132226c24b86af215200cc2ae906b14de146c291837f01961d343a890d306fa4b5c205819d036e036224bc711028a3cac633437f8e220dfc83e90d30e9d05d6388825b0f621d3c3a6822d044a125c282807309f6021c0ba922f02be3c0a0bacd110e22096c01981750b5e0d4c85d87de892f186c9c78ab082eb00cc30d82952b8e16bc1a9841b02ea32c45ce8bb7092e26020bac41b02ea49945a64175864205d2102cd110f6208143888df70946096c30d874f0e9a141427d95c50ef6516c3068095271d37de68887771a22081438887b104b6186c68ccdf70e9d34463d88d111a32381c6c04e439d062ed2703c711220e20246fbcab30e9a41443f14def9f2218bc27486ef26f62b426c0c061155134666cc8d118f6200e46889617013134463d8803919320184681cc110065326638891071012516c3a6938f0a0a13ec04a860d0ef5319e30d815918e12c5e38887b10b2e20246bb4add849e21d255fd1dd144917962f286130c2203cc51d8fc6954b202c8699461146b41f4acd4845851a28423dec0e90c251dee3ef87e30b6e159226dce51175d081610285ef0ef61ef410284db0bde457430d909d2bad136e08a82050bde1dec030884509b6128c73982a92c8600ca26dc61b09b52116a0688770c3639ca3dec6491776186c154887709464304a9a420580c2165c7f6864910f6186c15484a3040a21123c4c061118d1dee0308f3c8e931e243a4459791c635842cb96d511b1165e6b08abf11b20f441ed80510b2d1d6643b90670c86524c28380ef03ea37aa186c08b0709064e1ee8d1880fb21c438d8719011659aa030ce072b9621dc030833900fa2f5c04c8e4303262eac08586cb0bae18944f189891b4a45fc9a78c01074646a47b38a3516f611941fc419380c20ce431b8baa80fb01f463180610672064c8d48bcf061a0aa472184198d16004c5d5430d86720ea419e80dd114a00cc7be956d1bee11d44bb87bc86034d9c4e6419380fa01845e795cb10ee20843bd870f1e9208e4180917f24aa0c341548192861b0ce41d7925500661d641a28d0308363b5c3de43019042572c43b8e070ef61c3c7a4823900c201f419c811507a24ea420c8a2524fa2d4412983b301220c041868ee70972104c21e958f0066297c1a284751dae0e623bdc06106722eac085807d18c618cc45295510ef60aa4721935313624f723bdcee50065125e67f91408833572c410851b21e501f6ae5807d22fe106422ac3d111ad10660308e072b962f3c5d595072352235c19c863716322a8c570882107462a940858ed71b5e129c18c862880fb37bc030d5cb10ee381c64c806100fa318c68c864711320f7446c407dab9621dc703807d113e209464c8bd30bde1064030807d08aa0d6caf982a91c861a2c5a783dd22fe586c24b4455ab9621dc70393c92351106603083df2b9601ac03ec64900c3209464c8bd3105a20bc58b91a900c2) (ReplayFast.packedGroup 6 0x1eac1da8b1c87e70fcc3d58b1c87e717cc527895d07e517ce02a805700ea01dc03c80530f4e4a3456a43f380aa015c03a807700f2014c3d38ad507e61e3412e94ed2332081c2f987311106291c60d8b1912960e24209892292971c5c1a78a2515f2146c6de4923813e02844668afd08a632c4590473190f61cc41c48387082630fc58c88cd15fa0f3c576911b0c720ba2466cbfb1a7a592a398c62d10e6289458286311602195627c86148be71e348cc87a704ba53b402a805700ea01dc03c805315aa17cc512865508ef11dc5824655819e1e3404d809d110629245288cc91a8e04bc57680f5160219543f387310c0617fc34085d105fa2c222f9c0cf0f1a466404d87a704ba53b402a805700ea01dc03c805315aa0fcc38b809d0be6220c5248a511992351c0978aed01ea2c0432a87311aea17fa32ac78d013e02845228b188be7539c23b871705d221d223bc6390c6211da1f9c05500ae01d403b807900a61e9c56a878d04ba027c050886d10ee2c7458283b5163221fc5248a4f14a2294c6648f3b12ba351c47a924d10be53b48cc87e70ff21cc41038b2107d60e2446080cf0d020fcc7c5863908ef2c0407a8aec87e7033c191860316010fae04e841308a60fac57e4323813a033c07a936f15d90c5e68e832283e32eec6c88bae83d71c4498a41a9944a04120bdc3cd122d02de3888145133635da03fc163189900162b1824e800707c46a78cff084222b400183ab062d000e67f8eb7084222b42be817b059a00ac624898d067e23a448289091276252c4b48b1304ba322c4f2800303d6001400481e707de0fcc23c8156800b05ec67f8eb7059a1084456857d189200ac4848969120a252c474893b131a0cfc10c8e412c5e02dc0ab807f0352366a001c00300f6001410c8cb31c824ba20f8ccff0e823adc21088ad0afa05ec0158c49067e425c3268ff51a46322c4f2817b005633fc75b8421115a15f41668c4911d224ec3a0898d06b60fa47d680b702ae2bac79041eb82f633fc75b82cd084222b42be802b189232d4683417b82f610846a78f830e820eac5ea417b8e8231244c68d4f19fe1084452833f06b60fa475b88ad146648ac3f3857d0ff207c42f7817b0d1e07ac7c1836f005223a4484892312d236b41e183bf291a2f0c2f98b5283d705ec4c68cff084228cc91588ad1d6e15f4624868f005624244b48d990caa253419f89e51a4607aa0bdc35b1b1a233423b8cff1d6e1fe421088ad245628cc4c6817a926b1c44b5f48cd87d20d6c4528cff0e823adc3f387f903e252345e195410be71c4442641f199fe31243a088cd154e2e7c2128961126a4c946058421115a3adc4c68d4f067e348c2f981f106dd23366058cff1d6e1fe49158421146622b44c684771a4605ee2f9817b2c0236640f38e2712c917ce0158cff1d6e1fe421088ad0afa48ac5198c49131a0cfc4748909191624ec4a6896913ca08646cc80b703ce58ca23bccff084222b475b857d245628cc624898d1a9e0cfc7c1836f078600a40c288e9121224ec49189691b5a07c62f980d713ca233423b847903e25a5a466cc511b2e23340f84c0b99fe10843a088ad1d6e15f49158a33189226346a7833f0c9a45043478c0b15162b244748909120a248c4b48d23196a3e0c1b783c31b5932d667f8421115a1a3c75b857d1892263419f8cb51a31366e93b8c509b33108419f83f12c020bcc93b4d1999162792688cb9d0ff22e5a681c6fb174933863458b96996b19542ee81e72c01322e166948303d5303e1ed903095830d6c56083a916491d06624898d1a9e33fc2108eb7115a15f43a094dd254e390419c8aa319661a6448488e912d224ec7d6847507523144645929124ee233603f81568e833e24452859719fe397c3a08cff119a53745ce48cd99fe108445686811d6e1f9c7fa86971516186c6248d4f067e0d6c1f48b970f4a1c3c3a782071f060dbc5ce958f24560bf4aab88e9043e248c05583a901c51d0667f88a507023c42328ccff1c0226342348d9702f630342be8c51067e47dc6248d4f08421d0401480af1212241470d894d12d2248449a8cb5119a303c3288f830776038c60485f302ae01fc0f889e48ca3079c3288218919b2e746ff83388ca338040bd835b07d20974afc901f24ee01fc41781570ca2233265accff181a38042be898d08d2365c0bd833f23ee31242108d4f18a21d040148905124224244a68e1b015e17bc07183bb1916079c691821903d61fe457093cf17551d061b5836f07720eec01581e706722424607874098db11a46968b04989332d40678b1918922c046368b1d1a9e33fc2108eb7115a28cc3f387f90d022c54586871119c2322c103914f0e9d33861d383a915e22bb4323901d10d6184a65acc49160231b458e807900ee01d402b805300aa353c67f8421067e0dac1b783a3040e2c641d383a915e22bb4323818d15f63dd45868eb70f6640c43f388690e9d31b66a78421067e31b40679542987b30f44d14c6d99fe10846368cb3161132c63fc8a4498db31245808cff0842178c45686810c2631b4316888114a231f64fc8c71a1ae1b0c5824c6d878631f45764c4999fe397a0f5c72b03d5132626491668b3f1a3c468456d89961964568856d15c6167c27a91090a2d30b627c8e670c29305620d88d0962305ac2074ac7a652005a4d7c159135e)) (q (ReplayFast.packedGroup 6 0x81c04f80a10f4208144ad8a3110bd08161da919883eb3574440412382462bd40fa8b1d0782015403c805700ee014c03a80852c7608143c68b190f4e08ca102cb190782015403c805700ee014c03a80852c761e84102823380f201dc03a805700a6015456a92491ad24982102c70f04f507d658c808502462bd402a807900ae01dc02980752c7608cc5188a0724c22c343d28deb04ba141c07f412f85522c22091c08502462c74097838707120e8c1e8841315fa592c4d28f3b04b504be0918b1d10ee07d4576812f0c5a08141e88f50840b021458c8233146e23d457e83c5040904be0918b1d010a04bc12dcb190467015403c805700ee014c03a963b00c208ca097c1f515da033c04d809d146224bc1d9812e8467027c050885b249a1f9c3f4878d23462c320fac12309462c72091c05500ae01d403b807900a60c8c56a879f010a096c590812303ea58ec731823314a6104c47a8383019e0e8c17683a68647096c59081f500aa01e402b807700a601d4042963b0e1e0c8c77883a309390c8e04f80a10f1a2c643f58a4485db026c04e83a3079e22046a58aec84b70bb409180cf03ea015403c805700ee014c03a809b013a096c56a8e6314a2294c6a388f5025e2bb41918383079e0e9e1028afc8647104c229964b15f90bb61d183c70706114c57e425b8e1e033c04d809d110229446a3812f15da03c468987a70e9d048e0fa825b15da0f2c0918b2126220e2457e841308b2116cb2589a31a7e4a344428b0d0f1a09a6387813c8247096c57683cb03ea02144408a4919fe015403c805700ee014c03a81232c75096e0fa825b15fa0f1c242888084b70f3c1c34233a11621f20fac3b508ee0e9c04281f516420e24209845315fa30f4b2541f580aa01e402b807700a601d4b1d887f149233fc091c389082628cc58c408584ba027c04d83f3010a2c840fa81230466096c58e82ed10da2c141da878710fe081c5248a4f148e294467f8f3b12ba369c6a3873104d208e431a87850a1a364458487410646372458047418e2e562c1c489830ab6104c71788aa85db0214590825d07e607d4091823304b62c7438b82ec8e63027c050882110ba2c62176c2ed0c1318d458242ed90fa29444fc90d705da1ae434086850d262c2458085e327fa29c212dc09f014221dc1e8889f163217cc4fb8f3b10be1fe412d8b0c8be718b46384233874e08cc58e43a78f422c62091c3f30e2e2bf40918b1d078e0e9c586849d84f62c62242ca5307d723d4102427b813e02843d0827b15be081c527874f1e7620621d3cafd02462c743cf85f282472bf404281f516421c5c04f807900ee01d402b80530142015458c823302462b543fc885f145e33fc569804115f22c241a78daa8247021459081f507e61c5c0914233810a2c840fa83f316321c5c3ce8b0d0247128c5768b050c6e2c5c580869302460bb2102c46f2ad107d60428b21013e01e403b807500ae014c0508055163207d456a87f90f3a217c57a8b1900aa015c03a807700f2014c0fa8ad50f3a28c44ad83a7249107d61028b1903ea2bd41f98717013e028443b874f163a1f9c1e087a1146a2b7a102c205163207d40428b2107e61c5c04f80a104661d3c41087e7028a2c2442d8a2f077333fc4be423383ea0fcc38b874f028a2f6c3f2420587e61c5c11982050f0508ce0fa83f30e2e3ee2102c71707e6182412e87ec83eb2bd412e807900ee01d402b805300aa081c559820515aa08cc4bd81f903ea2c640428b2107e61c5c04f80a10ff21e741f58b1d10ee1e0c2428821107e21644218a31145e4acc3a08afd09b22be2102c207010a2c8457a809f013a081457e842b077212744d189771d99081658c8af504ba2acc1028207010a2c841f98717013e02841f58b1d10ee44446f1910f03f21f9c3c18485104220fc421885b145e33fc3a088ab15f2104c26c4205840e1d2c58c83eb163a21dc38b825d119a309439885e304091cc656e8730919b1c5c3ef87e3107a4e3a398cb1315f10fae1e0827b8f421cc456f408587e61c5c1f58b0d220e20242f082070e9a13a40428afd11a62c7458c87a104f62bd41e0878790fe1cc6657919884f7114c13d8f4d16121a046a48b010ba218ec798408589160212142d107193209ee13d8284810b09741f983eb161a021446d85e0810b2024883871710ee1e1c7038ab30e62309404281748f0f21dc38b88090e9a441c01c961721191cc640491070e2e2acc3ef883f226621dc38b88090e9a148c3c343eb87e60fac58e88770e622bf446683a3078a227c3248aec919b0fcc1f58b1d10ee1cc457e8b190f3a027c04e88cd00722be449184690935248e1f98717013e026c4d189a512b63cec1348ceb249923361f983eb163a21dc3988afd16321e74391871704ba027c0508af529da25644ae895b1a9e26945188acb2c96217c9268af908261f9c4108cfb11821e043ee8c351fb11cc69a7943101fa30041d183dd16022c2457a8aed067a46ba1f5c3b50e622bf443d8b190f3a1c8c1f9871704ba027c04d80a110fe293c5288a531e7625744fc88f510be4934a76919904d21f9c41083eb040e08e43ee88c10f061e143408583130a42dc17683cf0d46446a398c87b16321e7404f80a109160f1c5fd88cd149e104c79d885f0fce4d922f9c3c7013e027443f8a5311ea11bc24d43f387e6) (ReplayFast.packedGroup 6 0x3784a53860d0a06185430c886f19025812176c70d168d0b7e1f783f502f2069a132ca1d268221fc5a287a11739063602b92d4827f1744341863b19b500f61da803c81d7344c908407b80a600ec34585d10ff23b0c4548a5913523a442f5403f944a21cc322803e807b00f4021834f23862d0202bca2510e600fe07a8654807b010c01e8b450c76010c01e83cf00ae01ec5a5813f04ca2d546f08383240e033c1038221007e21f45248cc901d630d416d818c81d7010c075426580f600f4132403f808600fa132c043169609944768b5084cb1a4c5a2413f80ae0f3c1c280e7019e010c03d8b4b00ae00f41e78383040e388c642813f184a06365a7806516a104fe01d8b4b168a29ec5a491d901d627346d38b47213a0dec05040eb968a2d248ec90f480f7010c02b803d168a0f3c43d8383070a089411680cf01e2039ca53871316a201ec5248a4f1992315c0758663027e2d34288818d00c61d1c5a491d9152217f45aa86811bb1063627d8713027a1d34b5a8b5521a62a445a78b491df20564487413f89f61c4c3d3851b1bea14f409f854081d72d4427d8c11227a209c5a78b4d101624b203dc71316a221f45f9878d169a37d40b8813f01d5015e01e805728c2010c2298b55087a2d04228841300f6297c0c690d324ae2d420c6cd3f0a0a24b45a68bf316a101ee9798b4480af010c2298b5508262d1401f887d149233fc979403f96961e6c5a8403d80860f3c32280f52b764b545a38de1070e2d0420982df28c22d541a2882b0a062d2430a86190bae21bc07786810b22160c11288ad28b62d2c3258a5e807700ec57283df158a00fc01e83b5076e0c8a01ec03f007600f4572403f959a00fc5238da700762b9431a818c807f00ec57290ef159900f61d58abc807700ec56680571b4e00f48cd8ac8807b0bb456c88d70746015c6d38c1b159a00f401d803f0d863bcc315405787be2b141768ad90f5621dc02b8abd07a233f446b83eb1591015e56686c307be2b141768ad90f5621dc01f8057159218bc56889e3131201ec1d3934e80f7014c56489cd159a173c31794ab0d860f7c4f88a5900f629a401f8ae90d263bdc7a989731d4622b4378857304c90fae566803f0c5e0f7c56289f111a62b8457486931ea639fc4258ea280af2b3436182ed15b21eac43b803d007e064c02b8ab487bf3694566418d807600fc0c643c5891623621d3c3a312710c8e55c804315690bb61768acc8603473c1148de885df014c342897d115a196432d82cf0ae205e497242ed9b2a2b820c6c6c30c5104be38a87130921048e1a390248143014c6d39279021e0d5c46588890726497a04fc0530c4630a44ed86891a9a33246a79372813b2dbc5bf914116e5026e3c6874d17c5021615782a702ca056c2ac807280f346f4087830080ef07647bb8dbe80eb12c41488293049a4b42035ca572cfe1f7a02bc63713b1015634d90ac80a701ac582807500ee015403c805300ae2bec73f8827163101ae0428af102462c743d68877013e2c140358af507aa3a9458c88d90d8634b42328e91118e2c5441084750e2e2be43c095e1069e10f47cc84df01820e12035cb05010a2bc40918b1d013602740978afd07b602840c6806b15da18b42f9810b075247a44fa40a1960a048c58e8b0101422c241548db315f1028658285cf067a02145788123163a1eb443b80a10d9618bc78988c713ea20846d7891b1b221be47fc412f960a027c5908123163a0214578809d08de0e94a4482ed1342042c3288aed15f2347c0c6812e85db0e9452e409f810a2bc40918b1d0f5a21dc04f934f15fa0bb457a803918da2be2176c123163a027c0428af10f5a21dc9a78afd05da0eecb538aec85db02145788123163a027c035862d0f5a21dc9a78afd013a028458286c30dea0fac4fe409f810a2bc40918b1d013e02741d183d507be0f6c57a8aed15fa11bc19e849b13463b5c5818b0484f71c6c248425b9a92185c2848501220a320a119c7b504560e0c43882059baa2892052c44310da02947d788bc8247182463e8a51024507d60af8072824722041d583b707622bd45768afd083a02160fa808502462c8412e8205161a03fc321920d162e2c2435e95d6840b01d403b805500f2014c02b808515f62c644138797249a28c45098eda824701d403b805500f2014c02b808515f62c643cb8b051632229403a807700aa01e4029805715f6048c584861b1eea165c5864123813e027405086850d76281437987e70fd61fe44f98b15161a1c443d885cb1b822c02042cb1904b62bd41768b1d040a048c438805500f2015c03b805300ea0214b1d87a104661e9c13d42ed810a018473f8b0484b7048c1a78af900aa01e402b807700a601d4042963b227a2c62102c25b076a2c741d18c8c824708141768b1d0246081c02a805700ea01dc03c805315aa1e7c1da878685db021402a805700ea01dc03c8053040a2b54091820705da0bbc3ce8b1885df015403c805700ee014c03a963b013e02848cc895b14622c6403087e910b10bb61d18c8d04b70ecc57641f5963a2c141da809d014218d436181f50de9081602a807900ae01dc0298075010a58ec12e809f01422c1458c8205160203fc58e87a105de28c4412885c840b2c143d3870f010a141c87496812532081458e80610ad6178c7288b08840b43a43f38b190246))) (q (q (ReplayFast.packedGroup 6 0x29da46ec03b00a65a7a212c053084923360298e70914700ec72e485b80a6254a025c0530095216601d805311ed07be01d805303dd20ae0299332864f00ec19345c78076171a40cc03b00a627223cec053007652ea3c9c053007628a23c3c0530076464a3a3c03b260d15d601d80530ae91d0601d8053227d1cc6029803b24d91c6e029900e8e1b014c9ca46f380a600ec53a46c180a64e1a2d1c03b00a6168a344c03b23fd198e029803b20ed195601d80532149177601d85dc87db00ec1f6446d80a600ec236465180a6283a325c053163518a601d91748c1300ec89745f380a644ea2f5c03b2339172e01d8053225916e6029803b232116a601d805323e915ce01d805323a114f601d89428a5700ec8584511807647c227bc03b00a642f2007c03b001d13d601d88e689bf00ec49844c980762392258c03b11b9127601d80531809122601d805319751216029803b193911de01d805311d5116e01d8053120d020e01d80530105116602988e888a3014c484405f80a6017a227c053120911360298c2a883b014c70d43f38076346a1f5c0530076240a07ec05318a901fe07e88770c36190c20e83f300fe03f443b861b11c60fc203fcead10ee186c03f83ea87e35a546d2922281fb03f443b861b0c8610741f988e310da21a4b4a86c307e24c3c790803327a62a94a72846508fe005c64d8ada87e303f443b861b11c60fccb4a86c307e2589220ec86b0d42350a1f9c8770132186c471950c87e321dc30d886b10d20fc4038855b21fe253c782946f20be16e42c78c77262e261c05e43f190ee21b443588692c5a11fc240801715861584b1b407f889a21b4435896700fd0fae9db8072874f10f426c41e383c622a21c9c34516f90dee3d787170d810bfe1e6823285d73cf46088b72816b1e645e440b380a600ec4c6834518223c8423a8f67265606bc2d490bd010602d4059896913ca3eb41fa82c12381075e04a952b1539048e17f8a3e81d7393c5d5409d90f6220494694ea807b027401e86451056113c0c6403d80a600ec04e803d00860f3c08f848b10f62f7407588811492291c5288cc9183627e409181d72caa0cb47d182eb2656313c1bd8ba11d061b0c73f86990d2e20cc2ba89432a590dee029803b18364cac7d18da727220d5c2e78dcd0e161c0c4758cbb13760fcc47242ebacaa369c43d8bdd10ca1b0c69683930c49075e43d8bdd110229444fc8a4919fe34fc24581d706f60d141d38413087a22b45bf412390f62f744408a5113f2292467f8d3f0916048c2099461087a156c17581d7115a2a841bd42eb910229244c6868129a20d1423a8f2107e21ae40a7867a824721ec5ee888114a227e469f848b07d6048c5c981d70d8636cc46594d108ca0d3c55289c729ca102c625816b0a5613dc175412390f62f7424583eb074e048c067838507160d3c1a88a25053e0514642412390f659545ee8881148e0d5c7d18a49199237342e78da70bfe13a42bc841d06760d14a688aa508a2048c4cd80251ed91146173847b1112005c46486b90ac2208463b8c4a8247014c01d8349068e32ec602812313ce13bc9e5441d80a600ec4408a4706ae3e8c5248cc91b9a173c6d38c1b26564e442648c9d11d630144d589bb09ea467437d83f3821e49d21f5c87b17ba220452889f91a7e1a041d381d687bf05f42cc43a7910229246648c5306f7014c01d8881148e306c99581af14a227e45249183193a32ec60289ab12560dec5478b47175e22bc1d385d522ea044c53743a7999217ec39484c90af613d21bdc053007622045238c1b265606bc52889f9230632744d58a4919924e4475185cf1b9a3abc36184cb1d92028427a41d797262e847d186c3064503ae01e809d0086114c1328a49148e33244c680eb212203c434088b3186a0dec0eb88a31725075e029803b1836114c43d8bdd0c9a0f3c62981af26560e9c23a8c111ece552469b882103ae241c3ef893b052a0b7a1d3c0530076369c43d8bdd2a4a2dc465485fb0d8623ac104862314ca43c21bdc34f25360a9c1108c25162103c622982db1e9a481a075c03b008600f404e8265148e369c22983cf06f62ea45cd8a9f24a236cc2e781110d862de41a7929b1bc203c407580a1177d0dee021803d013a099452889f9148e306c52487a308a6047c24583a706f61a0446087e707be11ec23e83eb104a3a4474186e305da4ae21f5c87b17ba2eaca838b9d06ae1a4434a879287bf408c6d143a780a600ec326886110ca54bc0d7932b1d0634244129023227a2e4c47584652a4a174c4e28fe7052a38d21bdc03d013a010c1328a49079e21ec1bd80cf1bc20cec1a789e52c0a1bf4381950b2a12266c55f437b90f62f7466d901517390c8e01d88891f4a333204ec03d00860c8c227809d0c8a063204ec3cf06f6027416c89168647427401e804306460dec04e843d069e0ccc23f82ff08110c8e32280f52b76015c19194a70a06185430c886f0b22160cb139604813b42741e7887b0a5e09945ee8a4919fe278404e845306f60d3c94d8de1019e03c41d38681070d0e9e4608d131196388cb1a438799b62a345ca437b84ca427401d805314a227e443d8bdd1e42232c463888916f62dcc5b88b6f08fa20b441288eb25162714244409d90f6235479088cb08ca12ec209843d01390c8e1e7864501ea56ec02b818d070e) (ReplayFast.packedGroup 6 0x54c98782a72b9a0b8c986414181f200940e1802102d202442f194b7027205041828465038a56546fc85b30d021fbc159d04b04063bfc52f878d1a7e220404e8ffd251e1f0a0a0c02501f204e4a5b81690126178c19d905d0d7245447ad8df90cfe1a044e7820314be25dc69f8ca5110218b47c3861508de033c184413986ce3f1207cc1c3004200940b4848112660ae40a08df904f21a0435186a1087e3794168813903b203e415984bb0c8623521c8cbd107562d92159c62d03920e8c32182b30406297c5318d3f13f222041b386f085672f648a88baf110235744434139890205a40a08df90d42379413c82d10572024c2f1867f139e10fc0e1802101220c144368871038e12e436d8133827204cc30a41418572120449981c3004205a42f181b90722054c4d785570c2e184415993d31bca01b41688e67028212e21c8c1c3037212040b489330d464c3c35286a1087e37941688c1709720e4444a88d487bb1fc44734391837212e42f188d507ba30b215ed3b31dfd0ae624081c302d2178c2b1815321fe4c3c1538de48407412c45441c3840605a40e18279054e37e412792bd0902224c89282b910d2505c3ef42b982d2070c6fc86a3049e09e495e84810406178c01288750e2e0fc2111cf5b1b4a248a0e1c203049e178c0e281c307220ae40a94203849e05a404985e31a5e0714208846b0406088c03f88748447178c12780931a5e07141c881530ace01bc0b4846b295a257c35c86170c2218b41118413004a05a44998d2501ea1fbc82588ab14be34fc98f8fc4844719146b840638a5a2f42012c1690126178c1118063004a093c3a292bd082221a4987827902a6070c15c856708d616140fb96be857305a420592bd0ab6323c2f88072804b0ae40128c2505fa0a9c98742b98a021c4c010822300c605a40488305069e0ae4159827885735a0415e82b88567008404885e3261e0acc0a98617261a155c840819727a6118a111c1690122178c03f8e6d04464c3c13c8153038a15ac30b87450aae158c03982b3032e4c323a2ce6d0bda11aa2b5c5e30a0217b4a56422380fe05a42f182230a02093c2f695952579088e2f1807f1cda05a411192bd10e20d3cb4087b305730ae43a982e31aa9088e2f181c50f6215aa031c169038a09e42f1875f044615ac03181c502d209e43af942d044705a40e282790382178c3a295950a020094127822301991d7e0b481c51bf209e42f1860f133615ae049968127ca1c4c697433982b205ac33e4333a31628ba181ccad09110bbe84f8e2d16a506862f18c4c806b00d419941319b4a2e12052c5d70216369431b9353150e252a01ac07f006a21dc5d3909d2d0500d6052803500fe21dc4334035806a256c0988d35067104c601a81a10262256c2eb833d06b601fc84e886d10d6047c08583a91e420c0c17780330c5a1a042b58f73208e119437d93d085df04c401a895b091601fc84e887b05dd0c0e2eb86251ca2276c4f189e513121d7c1ce42ef867a175c7f883a9023e18dc2578897239639444ed86fb104e33fc4f082ee806b256c2eb807f213a21b4342911d00660c0c31b80351d690c0e43b895b0d0a06842eb807f014a42744358869166a191c4718bbd022a1fe44638ec32bae20842a487dd156e2b9c8658302864727d4191470780f2175c8db833d1282225c3348d0d0e0e13247d188890911225e2eb8d1f13ca246c23e89db13e612bc19141a180fe02941c0813112b6175c19e909d10ee0df40d087231eea1fe4b05889715363b0c7078f5301ae2b8a0d0c0a500fe0e04098895b0bae122c84e887710d225845cc8bbd0c5e004c3d895d70cd206847628eae92c304c403f837d1a6a256e03f909d10ee2ecc261cd63176d04c603f813116be029403f8bbb10ee2ecc4368869176e3dd44ad8bb08263029443b85d7098625948a6813112ce12bc19c8961104e191c59a496780fe427443b886d13b62784b12843d27cd04c626180a510ee25948a685d7091601fc84e83810262259c75a89db1b5e33246b684b692cf21dc05284c3026201fc1c08965229a175c245886d0672209c5cc86690bfa033cacd843d1511259603f8aa88263534c09880ca92c302941e8887712c2238cb52496190da21ac9e395bb01ea3f0c63f495bad8625662cb80fe89eb132424444c390ee53e2052c07f213a21dc052849e866701fc84e8877093d08d627a893a814b0294469807f10ee21a411a882100c250c47dd89590312110c01c8f9d19f611fc09b91ab0666065471b84c3104e0f747968ba692b301fc4a9d09d09690296469846508ea0294019423580fe08d24a7c7b121ed25366818ba6929736bc25b407b80f62ef24a1cc87183628b225bc9e914be196c32c8f21096d24e6258841c926344f45d4492f890a1072491ca8f175e22345ae40a1969a3dd45a5403b8076028204fc03b013d014e02992e4921f014c85c460180a600ec300432f8076014c197437980a60de2484c03b00a6376a0a8c03b00a60542276c053007613b2483c053007631aa482c03b00a6267a334c03b0cd1006e01d80530035240e01d80531385105e02984168957014c25541cb8076072a47bc03b00a63c72475c03b00a62f821a5c03b00a60d2a474c03b00a6308a446c03b00a62232184c03b00a60c2225bc053096d239e0298cf0842f014c10b48e580a6)) (q (ReplayFast.packedGroup 6 0x2eac5fd8a47183601da0a8d48510fd045e27c850309d20cf41d5812f174a0ba40a88117174e2eac3cd92e117f609ec93d8ba91492291c03987171a9a353c60d93c5040e0a1c30782910472093403bc4a70202330c03b8e7917050a46027828f2a360f6416e8b83230e10545d78b712bb6436a143c7170826184c16d80e9175e09342108cf516e109ee07988ff0d021ab40ca8baf1fc623c421583d91705045e19e83ab025e2e943c886fb0eae0544027850309d20ba45478bab204e024c2ca887f24f6292452384131a9a353c3d18eef18364dfc98d82070fce1fec3fc8baf11821ab43078de91986045c0808379089a11641cd846d133216a421d41518a0613a45d283ab067a0ba4547887b0f1a1ebc6c18bab174e25345d18bfd24f629242098d4d19fe353c3d18eef26fe4c6c0209371040e1f9c3fd8baf118237a408b844f0bba279208bc429083e2e0c5b8832b0b5902fe19e83ab025e2e94174887b0c2a033c10080bf10d221c414381170f5e360c5d58ba717462ff45248a4f1a9a353c79d8c5726fe4dc439f815120ae1c7c24841518f4627846a68bab174a2a3c43d8ba929aa1fa488a89fb02a1045e027928f022e138413d93f2850f0ba43c68791251e2e9c270827a817f0cf41d5812f174a0ba430a80cf0402013c30880bf0a8e045c1854201968e06ee3cf821319a902fe3c682e90c2a033c308833d075604bc5d28a8f10f62eac43f927b1492293c6a68cff1a9e27843d18f3b18ae4dc41b68207042a084c5a387af1b062e9c5d1873f00822ebc6f480bf0fce204472c89fb175244540a840bf8f5e013c2098bab06b6538c45e81bb049e02fc5b88201082a2e0a0ddc7af174e013c3c6835906560b94143829102962a14206414b836606ec0a5432b852a0a9c5d487e910465b82097c2e90a0e2fa430a90410d02033c09790bf0f6a2d1c5d58adf149233fc6a78a431a26434c3a88bae85b3003c4d9415190462c8cb7090e310ae05441614291862a0cac16e80170a3241542e085ab0b62217c3f0942e83730a3c16c8290821b425408686df0372052a190c42d28aa4062098c7f906424cc2094c699125d023e5db8131172a1d7c5d8812917763dd45d9808f078b23646a2408f811e0f1428f875f176204a45dd8f751766023c0988b95006a351446b87ab094a12b45d18e430e2e3fac52a80ef0a362b721e2c75f176204a45dd8f75176604c422a8b94877720b424e412982622e5401a887b0dba234c0948033077626e46a843bb811e487a098c5ef0a5e04c41dd803900662edc2f787591b76128c5c28b3129a62e8c84e9686877704c4047851f0dba04a643d88d3025104c63af8bb10bde023c5a48bbb07022e8c297909d0c5e2edc09887f915ae2d7c7a988e10b7e231c97785a70cd22852098c5ef0196023e36e808f006a0f6c672408f82620e04047413197460eec1ed8130811f00d40478b950eca0f145dd88d30db90f160478b95078a2e141ed83ba878b22941e243bb806a21ec4dc8d7c811f023c59880352d4d023e1dd8b5f0a8a2eec3d9808f0db91ece84e83bb16be15145dd8039006600d467188d32c9115161dd8b5f174615143af8bb1213a2edc3fc8e131151151601a9692877718f401a87b70f662eec1dd83db269d0eee5c283bb176e1d7c5d8825d152621640e98545134627d437b885311911ece3d992c117451ece4e88a5f0ebe2ec47ae8bb68ebf00d43af87b3170a234c5dd8bb70f862e541c08877112a303c6f8862d16be5b545988ba3213a4b044638cc913e6195a44ac7c301fd21de01988559b662e8a3e1c75f0f662e1446985968ebf1d7c36e47b39b4a2e8a3afc0351a1e358407f475988ea498a094cbb9176e3f940948591131e11943ac902317691d660948fe50b22263c23f8481002e11943f3803916be110c01a894f2862402c5d88189031e2d2476f8db104a62ecc38b883d25f51d162958f348e33149412745f1869e4c2a2d9cd710c2d16b661b94f08ad726b424e454391a6431a231c47508c514b664b848889cb141c2a185470b5a4fcc8d290be89b70b442a7446b937a1072231cc59184d0c063da86ad1a260c02222c145126910fe3888b0a882f022c30943778e2e0cce41e87e4829303d41e98645009e59a4984814886131c64a0f4305882e1272168c9bf09390ae607a83d304560dda159d4930bc62eec3ac882109b509e6437941d01dd091e11587b5239d088e5b28f3716cd0716322861880031e5400088271dc6231a000c795104e3a440008a1f0f4634fc517887d0dce2152000c795038a32fc0d88477138a12744138b232dc2000452f8a131a7e38a41c6887e800322ac4548187058215bc327844d000215320e2c703104e408c68e82f3066659020e1c70f2d7d054e410919700c7018403141418e261c5407341399d72448a099c20f08621f0207cca9b10622a7a03fc21d02f500962f1809102d200940e1802101f2054c03f834f060a11940e295951bf209e433f85b30d021a8c22284e5205e21d41698035130a0e8c3f782b3027101fe0a9816900fe22943518099048e37e203fc15301f229040b48153028201fc07c81c30042024c2f18df90cfe1a944e784e5157604cc111864703c2071c23280611191088e2f18615019e088c82e41338232191c09988d9113905060a081538386178cb3085630e3a) (q (ReplayFast.packedGroup 6 0x8dc69a8bcd050e07c42868061118d0a1e4ed8cc91d5e17f4277834a813f1dfc78a819301962dac5d08287167a03745aa8015178a023c5d795bd17ae2a54319877f077e027c28687ab00c21aba143c3d717ae023c5d7915d0b9109ee0b2840a80c300d44108cf900c109ce8ea8746844f0694100c889093907ce2938782839f355c24295188327064c5aa81cf0fdd06f66d98032832745445d781bd006a21ec463882100c61c5c0c985e31b662dfc0128add0ac62bfc3f282ad0bd1064e0de887b22a2231c0318bd7105a20bc4108baf011e175c38b825d03262cf431b9151002a2f145558035076612bc1508d1f13b6119423e8d4f1f3212740778abb0aba0cec5b594df13ca0db4068c0d10bd506f60de8866839f0f6c01a86431af906f601a8643037a1d943db8226837b005432185e3178a2f5c5e6878f229a2d540de8b6b0df6211474341bd96aa00542f18bc517ae2f343c786fb229a064c59e80350ee2416c3f783b304823a1c50b898921f22dfc1a79057011609ca0c9c0352d4e2d543238015178a00d40c98bcd04822f5c6b58a1110ce178c5fb828d16d5064e3d58baf006a064c9fd4015839e06f45d7803501fe503459e810b03e600544ed8cc91a5a57a46f882a907021c820f9cb3d17422ebc5c8867103e62dac1788c410552105401941cf837a1ec432182b2837b1fbc0b686430c36219a0b6c035181e25620a9c3070fd905163ed826482630d44a04407d80fa4274154803301da541c89e95a680fb22942cb80ed00fa542a076c0350d72427407685e302da0514222871104020a7ca2d88750066156c51283e1243d03b684e82a90066186c38b803510f604c40de80ed0f4a1d3c07f950f0c1a054c60841bda13a0aa40198131235a541c30d8717006a21ec452950b106e53743d68a59131630440de882105221e0a0ded09d0c361eb4154803308421c5c01a8c11058a20847a74131aa0e1ae4098909d055200cc45281bd144a125ca8587f9039e104ca3088ab0ab629644c5827b23c219ea13dc6b90262427445281bd144a125c0e794610c361c5c1548033234e25b20dec61b0e2e0aa413d8ce727fa05143d28e750e9905b6a85816d0066427401a88a50d72178c0de871710ea0a1c512856327fa1a8423a8ce915cd0a1ea85813102da06f46a0883682db427401a86b905524cf42f182a702da06f6a848f752a0d05b638b8add0ac60ccc489816c80fb541c7ba95090ff2427409886b92b4e06f48b9828700660aa42f1807d235a49845018c471436298457992b1115101f61e8807d0ab90a1ea838f752a1242740de88a5243e032c22a8130839f04c445286b9050e542ca838f752a1204c40de81ce850f186c15483d10e2e09ec512838318ce08740e7427b91f64ff2137c963093907ce11587ad006a331c82985371bd5070e06b80df127104c609888a511b105d601a9004826304c43dd806104de3f040194131a13a070cad386c32a0e09bc019827b03e63d6c0ba950b08d2106c01a889b074648540988b2f18662d1a0e1d5a70d86229484e9695050e186a0bac1451bc6070c65181750aa50b1684e86b925ed0a46b508ccf12f2054a143c1450bed09be0f98035213a327c1544175806a42742fb861b02ea148c137427b8fce07cc7ad80352a0e1fac3fc86c317522e9413d889b0746427401988a50bee186c819877723da2cba13dc6b917522e9484e8201806a0aa42f185e71b3d07ce84e86b903e6427415486c3114a08043d59694840322942cb41f38f5622420efc79911d6220a0d0c3b11719029e22990d128620d3c00281a1298e37a4153900721fa12940538de083430d3c86888091476203c84480f7020a12948e38e23277100162f186a305b6058c964800503410726a368e88828f12940a3407781e601da0ddc453026a23020dcc3672a0e1e6ca854151a8621c4440491070e9a14242808c3719961dec7a682d31bd104768d58e50801f218c1a083430e6e003c0f940bf878206ea02bc63500ad0276437861280ef0f6408e405790f63ff431d8bdd0c5a0ba403b8f87278e015c01e80f50c2a1a045c184e90a0e140c27c8ba5017e2ebc0978b4728820274524820719fe4bb4162412f809e0f4c83a8312813b2e945c183b104ba1e7c04e8a491a9a33fc39b873b1a2e1be48be87e716e248bc13b92ed022f388c24340bf974a0ba407a861509d24f1c882920f1bd20e24a8f92a5040e0b4c5a394410f3e29246a687370df21dec8be407785d20d6c19e83ab025e2e9403b8b4704021e7c10980cf022e2ebc90780bf11fe05446f486ad0df245f451d90db27c5045e19e83ab025e01dc5a38ba5040202745248d4d019e045c5d541b388a225c208bc79f0ff2454c2748a0b1e1901de05f833d075604bc5d281c917562fec5248d4d0f3613a4027811f022e23fc03b8ba7129a4c6c39b81b90ff2081c11c8baf1bd206cc1ec8e0a8393033c08b41b987561e4443f8a471836293c62b833d0ed232e41cc84a71faa169c0d692131256122203bc6810a0601dc0398de9032a2ebc7f192dd07b204047b88b8280ef1ebc027833d075604bc5d2806d00ee06e41ec8bab03672e0c27c83ab17f6291c5298c1b11ea06cc96e8101296631cc72a846504f506ce5c1806d0392077c0db81b314e609ee5b8824f257901de27c833d075604bc5d28239049a) (ReplayFast.packedGroup 6 0x3bcc816432382be102a189c08f177209d40478bb90f422d24119c3cd04650c3e0478bb904ae220469f88a515260e0415041fd81de34540fe430ba49612142124257811e095c5dc4307811e2ee41d883b7170a010c59842fd8df60cd44834149808604be322812f02910bd639a836311550506115814113290bc60108bb285070dcc1a3839884fb0f4c3da9334831b060c4154177811e2ee4316863b0c822e540c68b30815f1ed43888a0880f7105419f89a3134225dc4c6836b07de55dc17a81ab015e05dc03d4271807a2cc212bc3ab076e0ec45af8b31007a2e12117ca471b4e293c79d91b928023e5495c41f98bfe555407041c99102291c65482bf125d050e1ec80e5028502de1aa8dc480431e9c3878d7700420b940e490d304ae3e3c09c80b708ca07e205bc2570f4e1c3c6bb80210392434c05b880b1012141c17e90bf0c8637ac46a822e84af1e9c3878d7703920bf4283941f0f9e09c2117c22f05ca3e3c09c819503f209f42d793a10bd9072601082e50a0e3ca43d3870f05fa42fc32286430c5a37ac103942d1aee1f9c94c8139019e098c12b82831f1e093cb5a813d0a7e0bc42058413060e2f640e48b6a860f231c031946d20310bc63d3870f05fa42fc28380211e5250b46bb929902720b941418f8f2d6a1914131853f1a510a0e12b87a70e1e0bf485f86450a0e00847948d77285a4a6409c826305ca507c7338271016e3e7c2db8a7d0819095e12b84650042141c79482e50f4e1c3c6bb942d253204e417e90bf0c8a098c9cd82711f1e5ad429f88ca84e300843d385071bd6146c18382710f0909f625e827d097d095e3d3870f05fa42fc322850700423ca46bb942d253204e413186430c5a37ac10387e705065ad409e853f04ad0a0e01087a70e1e35dc283942d253204e417282fd217e190c6f596cd016e3e3c0c888bf060e236c141827f0971095e7908256845f063c0c5813883f31a9486441d78dae071a05bc197224a04e2028c6b9213a4c3c9eb40218f4e1c3c17e90bf0c8635dc0108d130a0e50b46f4861701ee0bbc40488130c8a01441838deb040e02dc96688db1b863ce417840b781ee0f947c781f91566064420c82631bd2103c0eb85670a7e5812010c7a70e1e0bf485f864500a20c1c3218507285a37ac6bb8021157e08941178b0b1016235407b8617224a06540c78385019a0c2c05b812307ce31a408d430ba92e51ac25f83e6860f0bf428387a70e1e35dc0b8941f0b5657d2117c7a70a0e37ac11282fd285a1c3c6bb92992d9a185cb5a941f011500863d3870f05fa42fc32280510a0e50b46f58d77045e4444559802103f202dc94c96cd0b6502de3d3870f05fa42fc32185071aee02dc18387850a3a3f6a183c83d10ea57d43bc854085fb21ac75c8507285a1e9c6f58e39045e50e4833425796fa2d5c5bf8b7916e22ca4541825685e3033caa0836d00ae3174a8b4205879a0812172c7151d4d0b7610f87a91ead0b3607786110c26140c7c7807283fb03bc20b40058f721a8c002824f03f90b1669f823706450ace51286ce800b1a8c00288b505f90a864fa8a5f1f4a1bbc45488ad0a2215dc386426b866e48b2013c027005609aa102c22b040a49f214fc4fb144905060a0949e853b0ec42378a791b090a4635d8886851b0cf49494259810625c212bd1db0786292452890191cfe33fc14e89f9086220d441988250032171a11bca5113f2300a00cc697003103f62ed80fc83e31d8c84341e18d9626a465482270cb6055649b815482cb2cbc5a3815784262bda08cc25704b248d41878f98822b451c76f40bb8326451c0e38119017503fe7f88b36819713a475d40a5815e05dc0aa407b82ae24dc24e40138026029403d40a19eaa2e1a03dc5ef0c36023c35e88a510f603fc0658f6902ca04540508d63153601ea0b2c8a5067a1af42e886932dc62b0431e80dd1c221db48e58aaf1e1e23c4664872b059a10cc4f981e1178102963d58013114a17bc01a807d0f12032c38b88370552029428e851b118e271c41087831fb60ab412940a58e2e38f2009c035014a08dc00985ef051a0aa404786bd014a0d6c0f887b7006a0f6c3c4871706f6226c44f8481118e271c41087810a3614c4127816500ea102a009c5ef051a0aa404786bd0ba202940f887b7114a1a4c148848b2d2a0cf431780130e0e19a4b528bbd0c920a1c39489f31bdd0a460528035046f5a9c11b40a58bde0294154828d806601f479040a5806a5a9c0f888a50bde023c35e80a529a6232c2328291051a117c5938b5d1a662d82148c6bd09690a36609843d069e451cacd40a5811e1af401a96a70d263d5459580a5170508de1ad869300fa08da0f8c035281a229434981f111b2338c03e92cd046f3f3c6b9865c83e300d4a0687b7114a122c0b683db0c5a01f414681f1052208dc6f8962483e317bc30d837d03e20a4638895d6851b122c2f788a50e1e08cc22f81f1046d08ce1198f290a0a518211bcb2716ba37044ed96da83e31a4c0f880dd01be2cbc6e08e7f1f9222244f9882d0a7a1bc20f8c69303e22cbc2e786691d4107c619e869325de0ea441c8a8f11e227d47d2843103c322240e541938322078204fcb5d17522eac5a38ba71582118a030c6331e46233200ac193002a0aa40de8bae802b2ebc0c995bd17ae2e8400a8bc5011e1dfc04f87b70702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bc2c880e900e6191c0ca86db03ad107e32385e4867310443ea809d0672093a20bc4110faa02741278519067313e429242cd882202741278871006a00147cc802501de190ca188aff01d3184482185910b061f7204ec0051f321044153809d0c860b3204ec005013a102c20980351f322aec38b86f901de367c82b8411004a023c15682a70d02066c6f48073002a163419c884301d2033430a81011eee03b4316841f082e22b220fc01501da023c002848b18265a547b4833d112d03a62088035000a3e641538de9002a0274205868108262aec38b80ef1b3e415c0744339806a00147cc8411054e37a400a809d0816066c039868108262aec38b80ef1b3e415c049833901d3033c69080e91ed25b8c19e8e1e867303bc20f80cc813b104401a80051f3203bc82b82a702be02f4039809d0b1a190c30a409d806a00147cc8abb20ae02f404e4025855a0a9c012933d261e005c2da92d30672101ca0a4411800a3e6401a8445082221c4b51824e8823415c0b58410888b00147cc8035088a115482b80bd0821115622a8445000a3e640778871069e093c3f284d70c22191c73382631ab5115622280050db2117c22a8a3b0d6911567cc89110fbe48bc84093d310e21c7405e84c0888b1154222845f8b22160c3f04445800a115436c844488ab00147cc80ef228511160028f9901de00d42228add1da22bfc35a8616888b00140398871200e1ad404e4429a13a271a002c005219d10963658b5c883f03bc08d86471f86107a002c465006a178c8fd8005002a01f4465409d8c86027220fc0ef0c8e1ef205bc71f016d106691786e0882f297c5318daf13f24d4c2854137a02604da1fecd7917390f8638e87d302be103a1b8c02900560dc21efc6b90d7a023c1b3803505520264511899d1b3d0ece0198b7c873f1df412d439b9bd20b321c3c20723f90e0613b848686fb084c58380bf06d2060c255425b8c2e096c284874b2a9d0de638f8a6c86ab192c1a18354861f121418783419f4a388420e430f8f3a514c4ba42f985f2247405880e103064582058c0b1233d0be6493848524260be41cf40b38c76336c26985d509ed023e04786dc801334dc1a280b3001213da178c64111de3aaa13ac77d0e86551a12bc8610e5a4db2100d42509e502b63dc88b3015907ee46080ad92220a9c6f4408f976e07ec5dd808f1772095c1be8881149233fc91982010d9207ec5dd80ad16be023c5dc825706fa22045248cff245634247fa8a93089a0d02100cfc9011e07ec5dd8bb904ae0df44408889015a2d7c5248cff24563fd452889f915260804295844d0d2e1bba100cd09040109ce7e4849c83f702b45af808f17720eac19e837d1102291c84e8c1b0e7a29444fc8ba31f46369c5248d4f1a9a3c845b98443114a122c5498bb71d222ed41bc85ef05e22ec413a81fb0d02230416d87e702e609cc29586f5257220b424e853d09da176c75a427380ba085434f836d183209cc4f641fb87560cf44408a4718361cf452889f91f4629246a78d4d1d461bc42e285c3093a12144d681fb0a5612ac10a8fb083f707ec0be836a85e30c3c1784379a13a023c5dc80ad16be0c3c1be83ab1102291c7488bb514a227e45d18fa31b4e29246648f2116e6110c2458a93172a14bcb6d966d06f22ec47a686810b310de61d588810076291a195c52b121e1bd216fd37d05bd0c4e3b3876b0e0a1452187d09d09850c1e32282cc85d710c440089c083df20a40f742718b8a44820f8c1030e8105de21e834f07120e141e68230815b05dc5d980ad1776023c5dc825704e222045238da718360d6c2458ba3213a39fc6d9830f16e656ec59881f1065505de5db8757015a095c138848b062605dc1c082ea82ef0f843ab80ad1776023c5dc825704e222045238da7281e34247e4837908ee2dcc4dd95bb16622e8c84e95b91d6902b61f08bb5176e114c0bb848b015a1d5c189838703761a045d18db316e6029c18382ea870f0f845da8bb7015a0c4c2298177011e2ee45a483b5110a291c6d3838701e20e6c5ca8ba30b0e466a1cdc3e107362ed21c3c3e1176a1a041c3839b814e0e6a1c3c08f1772122c2298177176e02b41898b49076a1d5c175cb95011e2ee44428a5113f2291c6d38a4919922e8c297909d1b723e8c75a83df110d02b61f08bb5176e114c0bb808f17722a4c5d983b3104e0bac5a483b50482221465c8a49149e291c5d88cc918ae306c4a18f4d1d0e3fdc3b5847b0d02352443084d10ec22e546b185fd0ca202b426f42eb976e2ecc4138387176237c4175438787fa033c1e683e1176a2edc5d988270766114c0bb808f17722a4c9d286fb05d629245278a51014e0d3c48b89e118ae27e45ca82071ad6373c3f38dd9007a0c1c3408b31070e2fe419a86c087fb0f345db8bb3104e114c1c2834f05d50f865d18e83176d0f5e34b87f51dfd0efe3fb8423203109c60478bb90c8209c21d9cbb3011e2ee43ca8bb6873721545b9437d811e015c5dc4379868a11d412b808f17722a4c79086d111021b243638a4718364cac47b879286b3174c26442cd81de2c3c166425f8856241419e825e86ab176c4f24351867a4caa0faca4f18ae37b2042c2ad054e021400b8555216a07d21a5c7c70f921c242b785a108d615321a0d40f09390cde2c5857e866711fc1fe432b9746023c5dc8b310b0e) (ReplayFast.packedGroup 6 0x65a1fecd8b02d90fee526811c87f31c3c92d43f79f52056a1f9d41301d90f9e9fb815287cb51c40ca43e3ab6e0eca1f0d31302b50f6e62d80ec87ab574405843d19afe04721e2d3b102b50ebe82480b0874b299c0cb439797da04721c9cbef01d90e4684f81b6871737340cb437b8cfe023a1b3c7950ecd0016002839086730014a5b42ef800a0bba0dcc00503710c960029272864700141b3431b800a0e4a182c00520f5026e002809a859b00149014023800a008a154c0051c910a8e002904e85330014a7a427b800a3dfa137c00529d5094e0029562847f001487041ff800a0f8a0fbc0052a8107ce00294d483af0014a6341c7800a3ff20dec00507cd06de0028b52832f00145534195800a2e3a0c8c00511b506260028bd082eb00141f2416d800a2f520b3c00511a9056e0028bd882a700145d64137800a2f7208ec005173d03b60028b6881b3001459d40d3800a21e205dc005179502c60028bc2813f00145f14099a89e22242424095885e074477e40898a92251c4e5865880fb0014a2b934b171d01ee27490a6806b093c13d40338fbe02143ee401588ee28aa009c64509c9001601a807b002a004c002803307ee36ec90f407b8c3600144a9403581da004c002807b0c8600d40098089064a01f2044c01302da5a5203ec0052c7a004c01980352862150c04a809e80f7235c1ed83d1106d004e0098f5b0239004e04480050066119c03e801313464804aa48d2d02ce2cba009c089074a0014019841508ce03b408e86bd0d8e004c597807b2051004e08e86c90d8e03b4002803308ce3b5c04483a500263ce420a897706d602c408f84f71d29022600992cc80f701ec74a407d8026036200ac01500fa0472009c0050b5e5524076801301122d1c3338b831756001401983ad08d200d49128e8b1346023c76b809921f2304438b82390cd502260768b8300262eac0028033151e00d41ea81ff0f5a18b40ba8b9309462cbc24181d3075e361435c909d0d8e1b2404c87172c2e0dec5d2809301120c6c7268137093a104c2e2869109e21feca8986f71abe02ec4fa80d30716281c2f596ce81130014019803513463b5c87c823f1b7a08e4410851b011104de1d781d306360c147264013802a004c07683c51725047600284b481db00140de40d9800a20da04ec23b09e9025601a83db19a1021e0fb965e80cf09bc14c4005800a019c04c8d8080cf005403e80050f1100e65a195611715009659284af168d007e5ae84af164d0016012801f002a004c00285f5003e0054009800505523fb2012c0050552007c00a801312de271c002801f002a004c5cc8025009200e4048825317260aa438b808f006a1eac0f940398e2e001415480350f56036438b82ad26522f6c4894025803e0054009800505462e0200fc01f1fca0014154808f010e00946c2802f8d062e02012c0871b0a0014154808f00720cf403380870a5e007c7f2802507d22e045c18b890c5e01e438b9329012a276c310823f0a1a208401740958c5e2a1c66489e51f2252ac27484cb1bc62e1c14383f280730014154801f1fca00e478b4067800a0aa400f8fe500cd021e002878a80cf1d5c1cb401f800a0aa44f7801f00ce021c09b82a9219d022601a92fb0a41021e00280871476007c033818f13de1f44206846505524562043ca3b003e019c0028189004a27bc06082a9010e0e5c12788b908020ccc2af87e4810f093c01289ef000a007c03381891476063c04380c1055246c426e87e5055a10041fc809c810f054ca4b840c803f00944f78a3b01820014043824f003e022404a80ec803f0014154803911a6021c127811d0fa222cc01289ef147603041cb883f1086056c20681b7033a007c28d80350f565a9c52a411d907a0e5a043c8d313de021c3e885f8810f00944f78a3b0182234c00282a901120254043809d0645030643883e0811322cc51d89ef004a001401a8089055a210c0ad80ed049e2b7420580c1111d03b646982a9013b02741cb40e9823a2d7204ec51b005f00d40174089800a0aa404788d3101228ec4f78025007200d47ed87e50a92138c26e887506760224206814f02b6005c297909d05ce19844f489d11b5e246c1fe823f119637cc6c2882d08fa2a1c5c08b83093a466c08785ea81130aa401a808901220e5c017c02f0f01022604491b1072d009600282a90851001604e8821000a178c0769431127d001604e8821006a47ec074800502d62aa2002c035000a47ec0124005800a03a401a9057080e064436c8a3b01db0274410801501da231a0c8c03520ae0d3c07484f90c2e18440c58cc481d300d404e800501d2415c1a781910fa21034171912513de065427e8501103d065630b8611032e33120c9c1930f71064601a91fb000a02740748025832200946124193916e3fbc6f44191a13a375c04e40e9849e1f5c56e409d88220274203824f10e200d40028f99004a0ab415380ef01d21f745ff85590abe01cc42190410c8e1b6c36b81c7032a064430b40e98822027420383fb049e21c401a80051f32009415680ef082e210c19c84d501d202b451d86d70c2e107c0c886db038d03a604e824f0672135420882ad082e210c166840710e200d40028f99004a03bc07486170c22191c36d819303ad03a604e824f0672135420882ad082e210c2038871006a00147cc8025054e)) (q (ReplayFast.packedGroup 6 0x353467f82f482e3047c06183d50fce0ce424583ab283629fc0b88b6b16ba015c8d693a511da232c5248a4714a21a6434b838f08f611f46a68cff1b4e27e4195862511560b2c4308c1882e3506c0b885e4875344f45ab417185de0eac06183f307aa0ce451d800703b601dc1e88e2b02e20dbc270814316ad0dbe6d983e682e3198c5b187af0a29050e0b18edf033a056407284cb011d030e177836f075610841d491ab067251b486980c307461ea40278fcb05ba57d400b81711eee050a210c36f075651b419c83a30752202c869880903b62324232847516ae4f4c0b384bc87530f9c1b780051d06506a1b7c0ed0752036419c816d06de076c21043df866612ea1b7c3df02ce056c0b680ed067a030c19c83a31f920dbc25e852708ea0ecc2208421a1a6179a1b7c7e708ca0ccc81188cb119234dc1d981890d7a20bc22d849d08423adca48899121a624ec4b18a5f24ee05cc4bb915b06dd0f7e404800500c605b489e88c707be0eca061c3390746030c0b680ed075203642ca88090bcf155c002459582ce157486981db0646232c79084650766110425e40c3818605cca0d83b7075651b42ca87e70672122c177807707a218ec2f3880916d61a4c7298a6313f2503c7e4853d235a1bc22f3d41b0bcb0eac7e680048187506c1d5946d05de0ce468990d316d600140008b630f52013c20f80c3018e01ca2f1c41f067112e6232847509724f4c1d945d589a21f722e9cf4d09e2130c61b42c982c613b212cc6c90d8e231442e82c91a3a096418b45b18d7a1a14162456b88ae04f2231c64508c514b641387950c763b844ee93791ac6293c2e985cf0baa16943648c57048507e6a36811f28360f4431a887d148e369c5248cc90b9e209c8dc882f0d8a07e228fc163011d07e6568916b0b9e12241d5810f1242325cb5d81f88783013c27d81430185028e02782dd1f96107c274870f22d62b44080850d0a823a14b5c8093018e16c4051807310d60c240a1439f864a0eac1db83f302922ccc9d28b388723175c31a8e5111121b149d391b90a590b0e5278f3b14921e8c6a685ef104a232474881b12a161bf43f4873315e631d4a0082c305e615aa172c7970f2a06da123c35b004204e42ae82e5048e071c90f8881149e315c1c883c12bae0e7c8a880012a0d0f063f395cb2bae541cb1c81d709ae39443a4439f97921fac5e64247827215740108507048e0e468018ba8848f540c1728831048d0b961ad83c10721091e366835b243e293c62b8a490f461c0c7f885bb2dc21f1412395070362168415d8367048a019a09cc1390a0e1ed4b408bf10042091e02895d68273091c1808eb900260e7c09c8263a8da03b41d480d88273091c18082e502721c4c7c78d131182104c3da85070eaa081c75c839f019e008400981c70aba3a247a342478042004c75c82470a3e04e4131855d2b96575c35c91512a12541c27680011ca22ea228fc55d0bc600842ae868100ae147c44045e3848e004ca36451f8bc6400c28f45e3949233fc4548770848f1ed475c8507048e2fc4438877d0c2e4a9440e40138f6a008402780128bbb05ac276457794be15da2e4c40b10e613b22e2c47b0909170e89e816c8b6f0e141c4822b037916ce274892c8b5b173c0a945ab89f604f40a1c1db028516a66e188bd09a642022ccc5550175165e38a8f848b0f0a542f8406785e6019a2c1c6bd0042575a2bfc70f0f5228622bbc81924b9154e27085528adf05ac0474567870a0e0c2b2d147010d158e13d88c88ac336940ca4099995202622afc6bd054115760c4855b82da155e74181528aab0c8c7f8418f8a9213c200ec18f003a08842a9c4d300e5021e81792d7010d151669b849c88bf0244043845e8a870c8c790453f876611a4293453789e257b404745318c8a350a297c27b0a4f34b40a941cd83a20734497452584f633ba290ccb91791147e5d58ba90fd62eba28ecba90fd22e9228ccbaf02b6025c5d0451581da013c4798b5c848714544db89bb09be090c23b45118e9a1d4c3da8ab2875b4754492432987620eb40db40618d960182025c5cf00950c5e18b8328812b1a6404a41218d860482255c3e1095500ce1bc803284b731ec12d40018fd60002285c06d2d8913de32686b0803b193400e416f8c9a05ba27ac64d0ac9023e33e808e89e319dc04744ed8cf2023a0b5c16b011d05860b0808e89cb1a8404744e38d4a023a270c6a9011d1376336808e82bb0574047416382c6023a0b4c169011d136633a808e89af1a8c04744d58aae023a269c6a7011d13462b0808e8997158c04744c38ab6023a0acc159011d12b62f1808e81031a2c04042878c7a195a030c5d7050d012e3618060804f009c025435187560d420efc3b503bd01d62568074898325ac1d944b58d16197a022c7af008912aea119236894756940b6442787d258921dec3bd084d125e480811c8923334c0ad448391620eca236d359017511ae997815a88cf100cb1841ed83da02c212dcd4904b5070e01481c288c70084272445f89b2224a061c7b50185115601688e8842f00ac10b444580e24552214d1d302b501de3228076874f0d3c1d3441f8f6a52e220bc3cd141905c63d38170882b1c5c4894411acf2056a0a0c3d3028102161578084880f337c0cb41a1834205b2201d67701750bb6176815283d720340f544018806) (ReplayFast.packedGroup 6 0x1dc06383d500ea01641d181bf03b2064c37c86fb059a3b4425980ba8327016402284d70d7a1a040b680ed067a054c2eb8d1f12360cac790846513d20ecc77a8192837f135c35e8de9066212e4465404587a2031c1ea833900ea01641778263074606fc19c82ef00ea13840398331018e30dc1318007009e01640b683a306460cac10d8045060a10541f6c2691fc20eaa134c8710e3a05ac2074045809e1ebc7e587170156367400b80451e8906fe34084f703b606647f18fe90c5a04040a9806126a5031e19c8075186e01641778263000e05b408f848b0746107c039817303b6230434084e103321af47f18fe90c5a04040a993531b5e0394540407580e201bc17783ed0f5e09a41318059037e0bbc1f6833906461ebc063806f009e05b403a82db06550fb602c832307d9105627594ca87db016405d8d6302d906fe02c816d0d021aac26985890b1a1af40df83b99ac602ea0dfc0590d7a0f4413182ef009e001c3d7892d0a82054c09b83d50a1a018456840c780b20ce41778263009e0e8c0df86810d5616242c683d107721ebc7e58541018e054c19181370a1a005c61481d9019e3fa40e084bd08860eee6d983b2877306fc269806f07720eec02c83e7a23a0eca1ddc3390886402a1dcc0590176134c7f98004837f0ce400380591186110c1d9816d1f7644f400240b98156130c872808f09e206fc05c43ab854e573419984dd1bc90e36268833286f31a54348843b08b226621b7c70f1cc9087ea0788c707da232205bc21f049a02da1b1d3290e2e0de43ee84d10996130c199801727a600d218ac82f0775053ea078fc90776231a072d40f1f92231c416853c81571c5c41e85d481470b743ee405986720bbc131800701560eac3d7804f01ca2d5c8d6805907a201dc3228363118d01661d5826305de02ac5ae8635235a0ce4a0d87af00b22dac53f811f09160e8c2e7869311da19a415083d51d5e36bc05140e58756468202cc0e507560ce4245941b06de229402c8999281e3f24684845a80b310dc02c843881570eac05583d5283646ac1c98b63029e293c62b8d6b071a46b446740ab87560c5419c8263077202ac03981db2356039420983a302ce386425e4315862a00141dc80ab00e60eac8d580e508263d3479e84e0862b0eac8d58393062a2d8a055c3ab23560e4c5b180ab062a0012055c7110756506c8d5839316c603942098a7f07ce293c62b8ff72262405c46388c916ae11941c6847d1fd60d9c3b58e3109121c1428684c9015613fc2ac84e7084a05621f3c3ab28362d8c1f38ee107a10f9e1d58b6328360bbc5f9862d015d0ee617785e304c50c560a78a4f18ae0c54a98438f8a7a514a18ac38d11910b76261807281cb0eac16e91ab062a0b7407282ef0756001c1318339009e01dc3228b5d1b662d5c1b1c82123521c5c3ef87dd054e3a1403985810a8d0c5616e83ab05de1ebc8d542dd875607e68d688c682e3135c460414f80ae21f2072c2ef0756001c131833907a2506c0a78b6b02e207e4715826305de013c1d5800706720e8c3c6839307e60c54387841f05ba15ac0ed8b5d125a13ec1e080e529663944270819c83f320848d491ab0f5e1c5c3ef8b5d25ea18c41f9884f083e15ac28891ad118213a43408d8f0ddd05c61d5814f16d60f440fc817105de0eac003826306720c5422b851509c22302195ce9100090c561d5826305de0ce41c983f30e1e107c09e42ab89a6075a0fcc78d02e30eac5ae91ad03f2231a0a7c2ef0756506c1e8826306720e8c31d869311da22b41ea8a5f13a236bc69f887d0f1a0e4c5ae91ad01463bda003c00704c5050e399873b0e020b2c10b40c388f611f42b940b9802e0aac20a406b8d96175c3dd815b02da231c7808ec3104220bc41686ff0a922b9c7d1856909b5001e0b8816d01da030c1ea87e705de0ce41d1806b029e001c00280631f560b3405c897f0b9a013c3f385ad023a191426b85310c2201cc274833105c24184149828914061ebc11c8c871ad602ea05cc33d13ca246448a92a9145e280c51088571d22304439a88410f8e2bcc68e820d1205001e0a7833905de030c1ea817100d605b40768a3b000e01dc1e880b909c2050a05cc33d032e1f9c2e886bd0d06358c0a98137017201e42ce806113c215b44f2414383b6050c145c5430765053e19c82ef01860f540b8806b02da0e8c3c6814f05150bd60ed84e102850a2e17780c30646054c076833d07aa0ce41d180b91992279416687251476001c0ed807707a204dc75785ff0d02033c881414f82a6013c2e685cf0bae047426b80770c8a184451d810d051613c205cc9db1d2234b40c4838f1476466c03b811c80d7013c076833d02da1f9c1d1815b102e08fc3d7871702a60c8c17a80b91c1e047432288c71b6634b441083b308ca3e6403582930662207c2c5832a81730c8c0a98f75067a065c1d188610dfe1c043928315199233fc1dc8ef7254e22a4455823d1fea0474227868106ca191425684c9021a13b4087814f01710bd60b6815b1eea03b40cb87e705ea0c546a68cff254e22ac729823d1fea017c1b189b31f610c5643089db0da63f246968f3309120e3c64b91f90c550bd640b815b009e03b419e816d0fce0e8c707811d0c8a0bd451788c71b6634b441083b308ca3e640358293062a0cc442f881f0b820cae2c7854685eb))) (q (q (ReplayFast.packedGroup 6 0x10945bd41e192fe2d920aac79b1a9a353c1de8cc9188a513c6848cf3013312742e586292955019e5278f3b14921e8c033403787d2064402b84ff0706174401b8dc3008e1a0419c888119b6292452889e113f23cf41118cef069a23148ca80df08e6460c113815524fd00de27f83830ba2015c1f4819100a2026434082d7081e0ce4440822f232a336c5238cef069a037c23981e109ce00da207c44911790b5e04c8fab0b220b5a1c1c19107060f566e185a909c2344a1c1c191013213842699081117a0b5e04c868109fe015c02887e7006e01cc17082d7210201441a7838927724eac1c180cf08ca0e8c1928cdb1b72222ca97409989fe064402883d51bb2230c20990810ad23fec02b83391102291c1a6822f1492353c1b88cc91a9a00dc27385cf2cda02645e783bd09b9026636187f3013210721eac4ff00a21f9c1ea8036845f46a40fc403787d200dc12e805708ae001424d88811492293c5238d4d1992353c79d8c1b038a103c2e784cd215e59b41de879b045e3e8c37943d588920f5227fc05118c113be153838086530e8c002927d065113ae5cd86fd172d126e5c08b8b170e2e0cb5e8b58893302ec4138562863f2e4c9b58b6e8503126ca288498821304740a985cf29a6042201cd17f019100de19282990502562485080371492293c6a68d4f1e7600e45c58bbf16ca2d3ca7783bd160e084c57784ef10c61c040e1836c80731e8c6a68825192a215c01c831f2a3a019e679806689cf14745d544dd86ae311462f963a806f00dc5cd44cd979e2e745e096bd16cd0e0e224834f070512e67288baa8707471c1c183d305c511e62e7803a82231b540889270814728ec051444b82c63b7a01ac2af0069005600a883a842b17ac9bc4037806e2e5c5ad86fd067221fc74d8a49149e085410687a31e76019a19fcd13116a058c2e4410982120362033ce9120462094a0081b100cd0c065cd8b9d1e6e2e4a171d65d228e4ada152c1590bb907165c38bbf1ef22f02028c051038a06447cd41c5838a06240e28051004216620e2c1c5067201441528b5905c62db419f8b130a76141c010830119ba3d6c2098f4d29890b8e028819110290a9622581c500a206447cd88150272572c23c8b13118e3cf435c82a505c511e65b38b6324ca2d5a225c02100a10b6610693ee83e72eac5d28a8f1a9a45f45d481f313ca019488a82010bbe083416c435583a21a1c148405180a214ec1aa819500a214fa1aac1c50672014402b88811492291c6a78da706aa12e46778f3d194e574c17d844b16da2e0c19f84792942175c8dc89e509121bec64b91f888970bec46289e11d9e06945b894a10bae46e494f800b08960e421aac1c50672015c4408a4900a226341aa448f89960d921aac4d7038a419435c91ad1eb658e427684692c9d0c3646588c708ca20840fd405180a214ba071c27b11950146071805081f30bec4628da713c2175c6c8830d1952122464b800b274e1d5c3ae951501f24a7c1aa400b8016133432a40e3838a0ce402b8881148e33bc79e82fb118a369c52489e107d25a742eb8ca909ba181424785d70722002c071444b8df60d52071c54b0ca9014626e80510896015c20381c5067222045238da71492353c2f78889118e18142478df30dfa20cc6c28b83067a3e8c4f28c4f093a12242ed891f192e137c28b9371041a421c071818306d113760c887b888970714966405189ae07141ea844b2102140c02844bbaace075a25ccb5d0d9644aa1f9cb6116ca379c1f990608447088c5ae44a182da0a0613d828088af46a46bd406d85b63b7c036839a87a34c7ca6683af0f363a02171c4ad05c50a06811818880cf019c63a41c58502441435581c507a111065e08b7b179e2ce45d583450dfa30ea1e8c281089216bc209852f07a2071c4408a5311ea41946968f5b23d62cba21bcb29095e2dc2140c281086d10e646f873a886f0f544ff84d6884b3b3c8c444219d2e2dc220ac98116f5103e5d48f791755096e44c825a85030644140440da0ae34841c443d5832222fa0e2c0f50a0607121e8c07d02920ca619487db03290c360d8942880df01c403782db14761c5c22180b882bb33bc25684d7061a057461b88cb1a5a1ae427884c3065505760ae88ca86cb13e41844251811e30c4206418b89ae230425682db101e058c28f85b509960ccc250415d99de1ae436184d7118212b427684f106560b6c40884d109961f3c0ae818b02c210d400b86170a4614d4aa482510f090cae4459506861b135c256819119da0b8e45d88bf05c613c42768c6518dd0b4e26884f0859b1f2c3e388330a99098e512942701150766438871f0e3a0c320dfc873284e03ba0c9c4c30fc5052e0198c12818f10f405593290666005c0b48f0280c720840b68063104e0d8c05d407589961c743ee4059815e04e2003ce7f02a5001602c80070ab60012003c00700b20c8a022c4c31561001e02c8153008a056c0b6826305de013c076833d000e0ce41d180750c8a004c1ea823f0ff21ebc7e58717021a031c03588c710420d8c18240c78d021a1425680ab09da052c00b407580b2054c022815b02da03b4131811f0672122c1e881370b9e1a4c33485fd29560d940728efc808b0ce40038075186e2304063826305de013c19c83a3008a37a4198819305a610543d78e1483270ce41778263008a) (ReplayFast.packedGroup 6 0x2d145969001029e11f419e89d302ab12142f5837c803f004403a8325014e44a45238da7004a007c59c84af1755009626b812a803f00440538075064a44a452889f9148e369c5248d4d0bde110c18687e700ae053c01289ad003e0304074cb33095e2e92060c21322a650947d84075837201d4b02950700ea06e406094d3056e291cb0286c31b4e0b4a03ac0e92a0e03a40dc81550182534c51c8a471b4e1af410d8c112262208403a950883f744c487c8f67068a11d416f40e9837258840608155037203a4a698a39148e369c10d8c11084e208403a40e9a9a603a40fd8a3922dd03a6a6980e8837300440aa83cd01820d3c0518de1228e304c2328cef0315055606094d3000a07344408a49148e306c6d382350372581436186c90d8e09540aa82d39262086a0dcc2350182534c002888114a227e45238c1b1492353c66481cd00220fa402482d30d861b243638155045e2ea4a8581b900cd05566a7800517822f3c5b38b390dfa0cf406e89e506a24dc40aa4067949235343f4884100cd0b4e0e6800505922f045e78b6716720cf439e80dd25be40dc76e89d5118e0b2c41985b8859307340028011091622947488b3716ca0cf439e92df1dba27541658379039508d606094d3000a22045238da71836292412e82352bf6086c9258c111f7e34244138489195a0b248d6950b03721b0c4628b930b3633cc12442c9800a22040fdc1fb148d0ace1658378846b1eec060801107d2012409a818a83770b4c2768169002d04d6a6980051102292434186bd046e066c052c0a5118e24dc18a40a38022114c1a789170aca378203ac011079a114c38b8135037601d42708a252c22028a10dd6391a5507ee6d38f211a55062e0c5812b8022110c09582db089605620c5c011088613842698a3b00e60a9c198821b07d904ae008844311820b6c28f84cb09a21f5412783331e49030602b80c1025605be0c59604825704ac060816f0317101cb1c416f89ae062c0028f392c4a231c46587af0e2e22045238da718363c84ad9872f16e1057e256848e825703040af816f025507ce1cf887c8317004422983cd03b206fc0dd82db01a603dc82d9079056505be0088453079a076479e8cef10422314b1287af026a06ec3ee86ad0d563a1420b81a90c163a4a0afc0c1000a03a64408a471b4e3cf467788c507790306008844301820f34053835f02f601fc1a781bf1bc237a425d808708be022c84481bb02de572c68284f08183004400281cd018203a426b84ad03ae3eac117815f049e22045238da71836062c5d58b392a0e042c25390872bae231c11c850d0f5e354a0c5c7e71102291c6d38c1b1492353411a8bbf166e2ea43cd833d035e042c25386c3210e3ad4463831506e6133c2ed84de82bf13e4733861681d300144408a5113f2291c52483e90bde3cf4677822f118a03e419e81f28183004422180c109ae12b40c582c905b50306002888114a227e45238da7149e315c5248d4f1a9a073400884431e7a33bc41082fb08ca23147cc80ad03f603bc16d87e702e60304042809f01a603a443a815f0676209c87d86fb26360cd49bf8b39284a171a0afcba70bae119a042c011088607ec7cc80ad05b60304077840f1e4a102c042836502bd103e436824f0a363872203c47502b90ef679084368753541cb1041ad835a2e5a1b3c3a916c900de5b18c1f23560d9c65f8d63036200da1d6cb6717920cf485543558362169401b40d78022122c45280d717ea0dac165843a835b2e6c5ad804929ad025e5d586cb173a12e468f809724e20bec2d381ad00290b9e7488af30d72063a16acb5b0b9e2d72146c5d12019044619e81110f364e44a078cf30dfe122464b84c923f2043c2494257821e4d4a11ace9120461ae423284f10d66559a095c235025644f4b0286cb1751019658995f316ea3ba40324235a2de2dec23a84408447332405291bd0469084626f811392521274089828c8387070c1b6872704ad04fe1a781bd0acd038e34185d10bf62e1c1d8813f174a1aec25783550412038c1d6419b8d7a17445248a4714a208dc66489e10b4627e407185fb0cb2222494484c709b506461d8947082ab18a424e40e38d2238fa052c5d11992029206dc63b1735035637e87f301a902964f085fd014a49fa06ac2110e69014631489e4806f1b0406d401180220c8c0718011806e06440aa8011077a20840288b591e7a0f545b6866f162501460c8803702aa0ef441085e10f1a0144008833910fe294c47a8a491a9e332440488bb0d0232840cd84130e22088c4eb8f3d1d2a0f548f98b7b07c62a0c5ab845d01aa0aec16a8fe10cde211c26082e70a5612521dec809117632840cd87110fbe1f7416a8c6500e5035606a94aa871732ac79e4223806e06440aa87a70bc1039607286f082ab05545c6805117022e1c3cd8e2b148e2a1c7ad8b830077173c7d1803a82ab055469d4029805a00a401593c514fd05561118155155907362038a7e82ab1afc111904d149233241c18a5113f220bc416863b02aa1ff43fd884b1a4e0c540e685f30ded0e0e1c58a8e82ab00dc0c88a491a9a1e6c9758f5507620b5c6c2863b02aa46b216bd0d509c2134c882900a844701446d28b92806f00dc25040398f46353416b8e3a806f00dc01c803704450b5e99b8af2844f0d34111d5ef04463a0c2104223aa0e)) (q (ReplayFast.packedGroup 6 0x8c00f811f003a00145fd8a490f3635346a78029149e257466488a5004e487cab9955716822d5c1f187c117ca2fd485794ab0c01009e00e800517f63ce40118027006f09743cd8bfb149235346a78029148e306c4c68d09281e06bc242849d0912264c49b8cad03f62d5c1f1813516dd009e35e8cef1e4202647344023800a007400f811f1a12008c90f8b41004e2d5a011c15d08ea004402b815d004612b426b96392c4a01bc61b807705b5008e0028bfb148e1e6c5248d4d1a9e00a46d38f390d7a1e6c0a7847516e2175c12b8214803b007c008803d003a2f040118bcf0dfa0044221801f000a2d9c19e8037173a4e445d5403796ce2f3c5e08039064a0a6401b87e702e100e65e78bc100220f6401c84d7118202742c7881b06620b84027829305121ebc11c95cb0a41027625684d7002218441368baa80730cf45e086fd00ae2eac44085d7263900de19e86fd10fe29244f285d71755008e00f8011007a00745e0801f000a2d9c19e8023004a062c0ab8b9d064a44a45a881751492084c5e486fb226d008e3dd8b67000a015c5d58f3d1102175c5248a47075a306c7d18ca90eae0d4400a401d803a3fec00e801f023e0044011803d0f360fa40088005225229246a68037035a026401c40378f3600148948a490f460fa42f7803b006e135c25682e716ca34240134037800a0784a0880268047007c008803d003a007c00283e90022008c01b8049007318ec3cd8bfb149235346a780291a12503c7e4848508ee12744c989c5026a00e45b240378022110c26b84ad02ba23042328fab04a21914308843509f2093c359402397f6292452381e10d7a3cf46778e9100ae03e45d4401d803e004401e801d006e2d2c1da8325152e0fa400f811f22523a645b08a49149e291c6648d4f18ae306c011802502ae05d45cb8bbd05a618ec41389431fee0904430870503be11ec23e8e3129560844242899301ad008e1f4802301322e5a01bc01f013a001401b409d80ba007a01bc18b07d2004401180490c76026444040239e7a2084052401d803e004404e8023003e00dc0088443240e03c494d8a3b1c4617c41d3902f08ca0ccc00e8cef04d23f8201bc01f00460fa408f80bf004a055c0ba8036815b06e459f403797f629246a7879b1a9a00a45278c571a12503c7e480ad090a127431d8037132604d20baca3b00221c5c0eb80ab09a60eac03941578022110c17a41359a9e332419e8cf30c5252ac9bc80d70bd502fe5fd83e9023e504479e809910420294056cb45004e2d6a052ccef08ca1af44e3801108860c340568811060d017601e8010804f2fec523940f1836293c4ae879b0022122c452833d03ca084c05f84850f82060c4c9843b058e017401340238022007c011809d807a0012011cbfb03160fa400f80110132008c02440998c7601d652486bd00cd008e0088443004a1af418680771475007e00f83a9003e008c028cf8916e9008e03a908517f629446a38a471b4e306c524801f0046534cac0821b182243e47b3834508ea36cc7df8009062a26d40818b470bd608ec02840678d063f24052402380ea42145fd8a471b4e306c00f940f02ba34247e48475093a2a0c5a08b290c8258e45b890871d6a187c2ec85db00cd007e03a9085003e008c5e08bcf16a22ce47408e63148e369cafd8b511782398c5238fc91b4e306c551815d08f6541c5d588c7210e3ad4419861f0bb2176c04e4023803e3f44011801f002201d48428bfb1492291c3d18da7013203445cd8b372bfa2ea206ac5d10d0602a2068d023104a11942c38c74813301d48428bfb00460d3c00f80110bde00ec0ae8465182617c4711931101ee026435c86bd1446135c1ff84f08133291c6d38c1b210a3a4454f8b370c822ea4af590870bb2176c30f814f00cf08ec26f403b97f629243d18b4f1d222bcc9708d090d7a31e2011c01f07d201d484283250022122c4528175225229246a7803b15462f045e78b5116ce0a64011821307b900ee03a8325225229246a6801f14a227e45238c1b149e3cec6a78cc907d24214008803b29a606b40e682c90d921b1c0339181177e2ccc5b08b4b1192037418e847b1f020262033ca490f46353419280672352379c5b283f3167e45eca0787c51d361f1c06a820b1205019e5248d4f00ce2d3c0ab8b36807701d419291291492007c5238da70f46353c0088443210a057402b822f039a3f4402b803b09ae12b446082e70fce2d3c59b8ba9160e1b0c4308eb4807711f423d86bd03c2504479e8e91029e0cf42428da9169e02fc068837c803f007c01d81350d7a05520b2c01108863fac11a4135803e01d401d832529a621f45248d4f0d8646b4a858165172500ee00f86bd0049007e03a8325003e534c43e8a491a9e04d40aa803b17822d445ce8b6702ae2ce20aac01108860d3c16b812b09c2134c03982a7200e40bc25290588077007ca698075210a0c9443e8a511a8e56045238da71492353c0aa82df165e00ec59942dfadb62d1c5ae815717490b4e5de8827180d06e68d58b1f16c5055643e8a471e6629446a39581183629246a78b9716b62d145969001067a274c0d78d0902aa053a09ac075003e1eec1f489c71196119411a813503722e7211ac011069e304c803914702ed06e619290852822534c43e8889119629446a395811492353c09a8b9716b6) (ReplayFast.packedGroup 6 0x127202dc5cf067a1a0c030807919ee019402e8088807300242ae4023801201d40048067023a008c0a9801110120c8c01c80bb0f520dbc2cb805b23365b6c08083c101b100e6011800902a605b469a803880cf01bc011c00900ce02ec01185550311008e004802300cf00240338075831200242ad40678012019c0a98075004a0eea03ac1531ca2347c410846508ea02141d9406780121ebc19180b102a6004408e81370b9e016c8cd96db0c46043c06c850d0086013ca4a80ed067a01940c583ba80cb1434004819702da0044341805d25e2246c79084e913d20ecc38c8443151901762f5814e80b704dc004811d0646054c0b689db1b660ecc033818a804f05b40fb809d0d7a028c1dc402382da02ec6b2818b22620eca004c02300ba002200ec011079e5b0440982aa801301d40138023023e0074008848b000a01945b38b9d0c7622045248a4714a2353c60d89f91f920d4400480770d02541c8c186ef0de2073c02d853c80ef3f2408f80110916075c03b8d13230605cc29e95070de100267e48b7b221611d46d9800880ef2d9c19e8aa3000a004424588a507d2110c0eb8d1303b6058c0ce80cf09460acc1b64065817e487c032957100ea02fc03280270046004424580770d02154c09b82bb000a073406b8e911d062e4c8d682ed110208dc6848e83148e306c5248d4f1992047c06d9195018a3424a0781130a56037ca558f810c51036e7418b4681af00144408a5113f2291c60d81cd16ca2d3c5cd87a12b4e0cf437786f10e7a068c3ec852a80ef00442218075017e487c0328005004e008c00e848b114a075c689807702e6076c0b18a9f16ca2d3c5cd80db033a0cf43d08adf019e292493d8d4f06da3e0410783790876465466d8359132d031652889f9149e3cec5248d4f21ce1bdc29e833d01be05fc1b540bf80ca02fc07d9604817f009c0118011003a107c2a9804f0f6a0f64032800500ea110c1ea804903ae18ec689888103b6058c5248beb033a353c067807716ca36241038293051e12a452d8dc680ef0f5474890230d72119403b4065804e007404e83a9003a009c04e8f391012001403a802300ca487caab8b4116ae2a0c1f187a115be29245278a471a9e315c60d80bf1e9a1a048ca80c526ba209c12088eb163e310c3b5870508fa342412140c5925a13a4ad740bf8022104c61b83690a0a0e1a04ec809002204ac2a984d3017d01963888011083e1ed40324075804e008c00e84ad09ae47ba01bc4d7002200dc7a68c370a12130c6ef4027804e01d45ce809d179e1a0c2e8863b0d7a2d9c551800511023c8419e8a49046e0c4488a8222813b01d40138b9d0d0618ec3dd819b000a220203ac0c5004e027490f800500ea25fc06d40758d7a2204748807517350316013809d243e007400280a3018a18ec1c540c58d7a22046b180991731028e38888090f4e48844969107107a141427d8ab309ea1f8a04ec09d004e008c00e80050d7a013c3da805711020c044798e911751027600e87111012004401183d9004e001420f87b5009e165c3a6856b027a16ac27d8f4d03b63ddc062868117d6015c146801711023f8452380a90561009e01385830039009e04e801d10121c4479e88210fbe2acc013409d803a01be01b813880731c4400887b5220e08a403240278a0e47f2011c02316723a041db80391102291c6d395fa8047007401390850072534c4408a471b4e008c04e806f008e58143619605043611d419540478022114c02380a3069e1294205914702c64e24689855303ad0276008802308a600747a6809d014b154c8ab822d053e118204ec01d0022008c38888090d7a33bc4638d6308ca20840a582850f4e587a011c03929a6009c842888114a2351cac089f9148e306c5278f3b1492353c00e80110916229490f809d0046029435c86c90d8e1b0c19591ad16e249145d48b2f168e2e4c176833d08ca11ec46280dd0dda2bdc18e8f8100ee127410383790c52374a052ce9105922e6a011c09d0072534c011409d8072009c90f94d3210a22045238da71492353c00e801110120274052855309a6086c05fc7110756134428540a59e9a04ac2099184813b007401c8027243e534c84288810d7a231c4109221013232aa01cc01d00723524008845304b6230201cc01d007200841238f4680df3cf44128da9095e2ea201cc01d0022202438880390a0e14443ef882120be3cf425684d70ba500e600e80110f4e0542013c01d0022009c22982fe804f097400e87230022122c452800500ae073401c806f110229246648d4f0f46009c35e86c30d921b1c8d68ba9165e2e4c195847b227a209406e86ed15ee121423b82cb129227141bc82190c061c2c0f3921d0f9901de459833e80df00e409c801c8073015c002801d006e22045248a4713c2369c01c806f0316459410d406f8d7a0a346b18466807300dc388880900221ea42bf803900cb154c2b58f4c80731c4440480110d7a3cf414688210fba260c2a48c370cb21a047a640378e2220244264027800a220452889f9148e306c5248d4f0022581479082c90091008e002888114a227e45238c1b1492353c35e8f3d1e420b24631401f9c46039c118871d00e21f8c27b84ca803b007c00e83a8803f007c00e8050803f007c008803d003a001479c80232c0a1af40b782550c760d9c01b80648047)))) (q (q (q (ReplayFast.packedGroup 6 0x24012800b00ee2f145fd8a49148e35343d18c1b1b4e01a400780090f5e057c5d7915107ee34b44638465104219c403a95e906c6191402783d9049e271c7d7810d0549003e0048baf0012002c5e2921f006618d4361800f128901a60048bc517a612ac0348af31d22408c17985a1243a06c4168400b80ee1d5c051805d152e2e9479e8057105e20b44408a49148e1cc44f08da70015028e0048077178a2fec79e94111492291c41789e11b4e00243ab8baf1b66002e67786bd0bae002ca50409d843e217204dc7ff0d1a3bfa03bc077006600245eb8b8d0856015c14e8e16811302ac563408580121fba03cc46f04bd01de5e0803300de2a8c245950700ae2eac4408e7f1492291c5288d3f19fe369c4fc8fa5254e08f44658889083a3e8c06184850b4e421a03ac009175e2cf42488319210d019626587e48053015c4408a4919fe22ac4548187254e29444fc8a471b4e3534014879f14f62d1c03a823d083a3ecc032873910c21bfc9d34065841a1c9c1ae88a313c900a602b8881149233fc45588a9030e4a9c6a78d4d005201dc5a382131496019203bc881149233fc45588a9030e4a9c52889f9148e369c60d8d4d00ea10e4399820d06ba218437f823d0d8a237203ac1870af2113c36188a104120802007c0091102291c463882129be2d541e28a5113f2369c5248d4f1a9a1d5c01285ef001e11ac06088610dfe26ac7d993a6801f00245bf8aab09161f9c1b1942317a61cdc3f88209001e239a00acda70bae1b2c7288ca90d8a222400a406f80122f5a005c00b072101860d2806080db015c44040678d0a3bfa032c44f11423ec2030c57508e22422019c0090eae00942f78b6b14fe2d84030825d16ce1fe47868bfb0d02292467f88ab00ce12b4025848b08de361422b95a311921ae438b882109e213b40dd84c30996058c0b58033185e01ca025cf0d0ff22fec5248cff1156061ca078a4f1e7635343cd86971f92019402582cb135a3ec2033cf0d0ff22fec5248cff1156061ca078a4f1e761e6ca08868d00ce113403281a50095019e786868d17f6291ca078c1b149e3cec52489e11a9a1fe43cd82cb058e4b8c74d885710c2218c37f81af009612244df85eb195a153c81c8399073a231486e406590fe291c60d8a491a9a11344158951068a11d487c932b05060922030c00916c22dac01285ef167e1e7c9468a4f1e762d9c3fc8f0d00c23cd43718d8480c300245b58f0d167e4a345248cff0ff222ac0c38a7f281e35343cf86971a123f2490f8489105622841658fb080bb2fec5248cff0081009600280250a5e002401280b102b605b43fc811d0d2622a453189f901da122c19e804700b700240ad811d0d260c8c09b805b01c9012e24e83151aae49ba012c0090096582c004804b013e00945e2952116c22f045de863b1c560bac1308a4919fe3d8c0048bc114a227e45e28a4919fe22a454b844d03de26dc5278c5722be08dc65f8d0915aa0bdc1894025809601740028061013e18ec012405d8096001402e404b800a00240258ba1172e2d6c5ce8a8b1e1a2fec34b86991492291c67f8c1b254e3424226835104e5012e0258b61000a00245e295210c762f048b68a4919fe0ad49158f631a1208dca078ad48097001431d804b00c300245b5959d16cd0176004809f10fe29246a68da1149e315c8a68bcd197223246b788c70df60d52025c8811492353c67f8cc90eae017401292a70f36012c9a68baa80bb00245248cc90706291c5eb8baf06ae044202dc00902b61a4c19192ef02a500964408a491992353c67f92a70096353401480248097218c025405580123f24555915108f22eba012c0251101012e43087010dfe01540e1404788661a7406f88f0806f17642ed8036807310cc468818524f500de02f841d136612c427982d8804f1bec19a81e5120d00965248cf310fa292467f92a71a9a0984950841d0c124de41a184552ca64fba00ec01d10f9008e4408a471b4e1b140e4401f9b4e306c2e782bf06ae1b142268351093900761978a48803713c426582a480234da462f8357003500260048323004a007400880390012029c182401d80220094229801f003a3d3405280090d7a0c14004811d004a007c008801d0d7a17442298f4d0d021c44404834f015211844e689f112ae081c09b8023036e00442fd85fd0de213a4067892d0136378405d83a3079e090406c812704cd00760048189003a170c1d9401d8012062400f802502da25fc00e8046803f00241918009060a00e4012802300220d3c01382d702560554459855309c20f3c94d8221003e3782013c025069e0024008803908a6047401186830ba203544e68027019e17f4a6980f1240e4a6c51d84f72946007a013c0110d7a0d3c6f083cf1a520592012c0270012008c0128039101200dc35e805d03ed009600480270bde03b401181b7002202c401c90d102da0c940fb81530646110c01285d7009601743f38a3b102222cc02d862d038e0e6c03680f303b63faca59814680b70c8c0a9819700b5017600884430619016e0a789ad0bd6095c4ed8daf1a9a27d4060404b8022110c2df87e70619009e09b804b0012008c013803880970024058811d01da008c0db8197002200e40b6832502a60c8c0fb85cf0096036402d8157147605d403180bb048233046b589df08f611f4508851311ca) (ReplayFast.packedGroup 6 0x1bc5f98a511a8e293c62b8f3b01e60f0c3ca81ad033a358c23e847b1a16096436184890dd623f464b804d017e0c4a00cc019000651b401c8a7f07262d8c5938b67167e44a46b180ad0482291c36486c710c2218c60d803680730064001848b018651b402780770c82476c17288271ac632fc0e68a49149e0cf436486c708f633fc79d8039093a48ac138844c818751b45e48aa316a22ce474087990d9a0cf40998a4f148e294469f895d18ae27e41208c1b073a040c08395bf0f3238c423d8741090a0c9c6fd81250681006612e800328da122c00c91ab07262d8c1ed8b2716ce39fc463887f197e11f423d86c7149e294424284891e76315c6a388f9192e096402683130dd602fe1ca812c80330974001848b28da071c4408a5113f2291c6d38c1b149233fc0e68ff5017e48ac6848019166a5424a078fc903961a5c57d40bf838e07345e48b392a0e2eac685833d02163f2475a894101fa0e7200cc881149e3cec3ca8827197e09c423d80188157364c9a990c30521000e001809d835a055c46340038006047c245804f809e46ac1c98b6316ce2cfc73f88c7225232fc12086c90d8e293c23d848918ae02aa027c2ef009e01dc4138e7f013901de5a6833d0f42503c01c81331f92342457d87ff00ed027617782e50d9a209c65f8a49149e29444638cff1e76315c4fc86c90d8e3fd49158271013a073405f8572813b1b1c36488270dce36dc12c8489048202aa027c2ef17922d443668799067a0904adf8a4f026611f423d895d18ae076a009c1552a0e0b12001c005004e097408f848b0006004c08781ad01e603940378795197e21fc19e847d08f6231c52787b5009e1b1c79d8c5708c6127412c8ff700921b8c37391950a5a1c1426f4013802601668d581f88033113442d809c8027122c08f8003000a01640e688811492294467f89f91fea004c0248e530d2600643ff82372456503c2b94013800a004c0134019800a1a4c7018431110229444fc9183046e292467f8e531fea073401387231792006480b838f00a50166013862d0c76016402440038186000c093c1270403067407240c396c62d9c8988b5680073ce40028201000607344408b7716f629245278a510f2a209c65f8cff1e7627e401c82712456030a100c005004e18b431d80592c8a0f8a0fbc4e50a12130c19b859283eb33fc9188fbf05f9063e67f87a311521f14340818e828f2d145cd8799028d000e0018cd883e336cc06f41ef804200220f0cb9b02422ea20edce3103b5077e6f68b2483b712141938c9283af04845c14019949233fc7fa8018828f07d443f4019a44e00640eb4063848a0a6a012c3bf07ae1132004c009004e14ba004c02701da00941918f2107660cf42ae814702a60c8c38b800902be093c46588c7138e1194031400981f602c40b687f90d0a0022031c8210e2e335c077806302be1f547d7856e83af10747e483eb118e232436385c480d71d6c87c4009801201aa0e7c0090a31070e0048f1483730024b6941b7801210420d9c0092cad06c600483f0835b00248a641a380125b8a0cec0092a45066e00486708317002491141818012125a0bfc009090505d6004969482e30024236416f80120f820b3c0092d99059600490ca82bb0024b05415b80120cb20abc00922a1055600494fc82a300242144147801208fa09ec0092b2104d600494d082570024aa84127801257a2089c0092131044600495e2821f0024555410d80122f4a080c00902cd03ee004815a81f300245c840f380122daa078c0091679039e0048ba081cb00245e640df80122eba06ec0090d6d036e004881e81af00245e240c580122d52060c00916fd009e0138b6100162ef45e0809f21f6002465f8bc517fa231c0d88a4919fe48ac5278c571e762a5c6858e7f1fea09c456a80bf889e0bdc055cc970625029e004897d1789029643f88c71dfe2924327877280eb0e34047403783e20e72013c009001600942f7809f1ed221fc5248a471a9a33fc6d08027179a028c9538ff52a125a5402b8889006e01d2013c0090016027c43f8a4f18ae391437d833514923da40139101118e35bc364847713760cf4b3a4027813e21fc5238a4f18ae29246a68da1183633fc9538ff5004d028e40180778d2e3bfa01bc861006d01d66d386c50a6500ee3c8887f149e315c7228a49114e1bec6a68cff0052294c47a803b267e11cca1981b3050100ee3c886fb066a391417e8083085e25c40c088d08053201445582cb0e69003e217859e801701dc01980250016003c01480a300762a5c03a950b00ae2e944408e7f149234fc4248cff1f4a22a49158697089a053a03ac87f149233fc001922b00e900ee0198077001e00a43cd87f91e1a2fec5248a4f1a9a33fc79d8a3d0ff222ac219922b0f3630e412e823d0075028e7e880092aa2097461c879b1e1a2fec34b8a49149e1a646a68cff1e7628f4915803b88a211344b8831710be1b8c0a74029801e002c03b8033004a0a8c589887f149233fc915803b005201d65ba8ff51a1221fc5248cff02be093ca8588891196271c232816b0816104c46888ab0d2e1f9c56a819f011100a60198077001e1fe401287570bde00a201dc009006601dc00782a310fe292467f922b1a9a00942f79551040628f47fa8697089e228401d82c3177d00ee43f8a491a9a00ec1098fb0801f)) (q (ReplayFast.packedGroup 6 0x104c7c68d4d1d3e269a040c3d11492291c67f8c1b2ab20324ab78414804f009c0408091910221fc07583fb17f618c45d24081804e00cc5248cff010229aa013c003006616bc013809101ea19140a4832510fe292467f8a6b0d02347c47f4091806616bc1e88eed1a3e2a3c04840278006009401984ad02be2894013832503da21fc5248a4719fe306c53586812cd206f420a87f920ca22ac35c841309e213b40ff838509860d8405e4027800600cc0a483d11492291c67f8c1b082a3c1c0138111280903a60198265016b292467f81e2804700cc5b68b6f16e25494a058022815f0f94a0295b681031a4c6da40778ff2055200ac015175501463fc80e88067000c01987e700a200f4a698881149233fc4548135206601dc8c64033804a016c019805129a622045248a51199233fc6a395810102024c2e8868b040616cc2fd4093820e2dba040c00300a200cc02d8025015e1c3c3d38233125a1d3c55f850509f608b4112807302b241f40b080cd20e2046c04989cf06f50146012802100b6122c013c02707521e6c028403380b6020401994d3110229446a39581016902465238da70e620242092cd3f001102d64408d3f09160022048cb2900622dc2019c08100b6122c0128021004e0ea43cd80328103000c012871700b602043d38233125a1d3c0f58abf0a0a13ec112807328c205640b0907d019a046c0e081b5012251cc08084be8103016c04080afa9a622045288d472b0202d40bf40818006009402d848b0042057c51280b9020a0c94013c87f14a2351c5238da7149233fc6a68057075256040888eff1156061c0408b292c722dc45ba823d205a2184013408190fe29446a380572b02463404080ae82233b543fc8f88817312b438b807109ca02e2083c731173903f600187a7125a2b3c3a740f3805e03b64408a49199233fc2fd95c2802300bc7c69019030e22045248cc900d6291c3d18cff002250142118b83170200642e781c9111220d414b834a80232db45b78b7100222dd2017c02f0d160c7a061c881017f34044be40bb9ca62cb205ad18d00ee02be02b8881148e306c5248cff174a28041ba8fbf047a48c423a932b089a1512056ccc900d62e74075832e813b21fc6809558806f000c28380f50c8a473430c80ef04f24494098401d954600745ce4027800a2dd4014882a804b009401380e502220672013c003004a009c2d78353013a2a6c5bb8bc902e248f438d862d006e02bc13e8b990c7e2cd204ec003004a16bc1a980270e4632fc5bd8aa3013a1e645a8827d05e22ce2012c025024d014e001822b25f90096029911d004901ae1c18a8a804b014c01280571102291c60d8c1100d656b2012c00310fe56b402b8a511a8e014c01e9581004901e672d8b9280c702d45a8405b807a000a012c87f1d8e292467f92311f7e342c24e893712c6009402d4009800a002202dca47183629244c68cff1ece069c1a2847521f20fd48fb806280a72ddcb1c8d6316f5009e0138053018203e40ab8ece80a7009c02d8bbd2ba632fc029826f1101014eae98a9716ea2e1c5248a5300f233fc47a80532b3d027665f887f182a2924529807919fe23d4029d40524ba4efc2be805280f311a4a194027804e039406080d701be1bec3c88078810318e49a1963e80f30d1443f8a49148e18744f240278006016c5ba8ba5004e01de3038c1d2c7d016e0dc95ad00ae22045248cff06ea293c62b8791074a07d2019c005174a1b2c54b80570d0a220469f82a0804f00f4599401f800a45040c68a9080131a142af400586b6000e001801f01da094c00f816d00060654076819701f600143ab827b00120cf444687870e4625dc76b8079134233fc6068e012456311469b81af0ffe0614497401f80060ce400f8b6700062d640798a7f000a00cc0108b5b16ba0b549a086311492502c67f942100473114011401f803e000c042401f80ee007c001833900b6009c04089a108de23244288a988103009c03b805b003e33fc60688491a75009e03b8026809b3114026405b803e011e5ce848d1755009e001833910fe292467f801f004e10ac6a7837114a623d44eb805a804f2e743448baa803f000c19e8339004e00145c680211702011c5438b8307ca4d045248a4719fe48ac00f407780060ce40138021000b000c002849902d90016002809c80b3066c100400580060164b57800480b7311403b40059756000c19c80571102292467f922b151e2e0c7fa8c45289e013a001c005000500e635c818e8007000c0b680ed032e03ec2458081023a0c8c19e814f008e00e477d805a810307bc001816d000f02ec413800680272eac0188b388017201c040400380060014005801300de03cc06f81571f463424a078489192e037c3ab802101ce073c8fc934c8027001402b80030916002c440801316ba04840108b5a8027000c0098057110229446a39581001600845238da71836292467f80ad2bf5004e001848b023e015c4408a491a9e37440058021148e306c5248cff00ae004c056d40f03ca01de9158ff5009f342424e923308990136a08809b125d00e69158f63264a113201bcadf17fa2d3200cc6d5223d000e0018019021e03cc07281b701e201bc5f983c3148e306c19e8037018a0904253810702062fcc5238a4f18ae358c6858dfb0e8100de00c8003036e03c4245825d01ca) (ReplayFast.packedGroup 6 0x2ac02d811f0fce07e43ed81451492332467f89e1015a01ac45687eb0ffe20040708672800b011c01b805b00ae001405f80f30185001601b80470d0a015c0c080ab0eae016c00883e902561eec00280f30122026404b4005806e011c34280570302016c08f8e2b003a29245238a5111da33246d389f90009011e01b80ab00b600440bf811700aa011c4548a5f1a7e0514059c1330425011e02380550156045c02b805b006e1f9c0fc87db028a380c52482cf199233fc035940f046e013c059842f1701011e02d8037008e2e3202ac011015605fc08b870f00b600dc0aa81290f1a1e840f18054825304a401b801102fe045c819815500ae016c43e803f0802293c20981871e76085c5f3817900a904a601b80110156045c819815500b61f9c2be87eb100207e4a9d805501121e840cf8401281e1b4c0944117806e016c097821b1152297c69f8057022d086e01b952102aa1e6c02b9033274a291c361805b1f46100446584790dd104be0088037015605040cf8077006e016c02b81810166045e04880f310f902ce02b805b1492291c5288a5303ae332460d89f911ea1234059407780ee548201bc0370436016c09787db064a21fc5248cff12fa004402d80ab025e0c9402b821b02fe1f9c09593290d0a58342098117043908a627284e303920584039417980b622bc3618d2d17022224239842d0e8905063f380890255038e0bf84ad10e9038608f8cdb0306017c22789c5124212d407040ab8156016c0a0814501c65aac0eb41418282016c055815d02ea1234b0740ab806e004402d812f00ae1f6c4408a4701ea29444fc8da71492278467f8d4d013e008c00883e90d0a05d44be8d93015622b435d85d702f224ec16786590ae2116210dc0f50021038e02d8b9d17321ba465f40b3a306047c1d8846f1192086c05940d18e3e09a2002c00501c5012e002804a80070344001413f827e000a0a1c0050285089e1718002837f06fc0014087810e000a063c0c70005089620680028297052c00141d983b2000a111c263000508862db8002843f1b3c001421d934e000a10dc00505f1086613a8002842f575400141fd83fa000a0a0c141000505de0bb8002842b3d2c00142138eea000a108c005096d01fe03f8002841f17c4001420dad82000a0bdc17b0005082e1d3800283d707ac00142098efa000a103c37f0005081621f80028117022c0014201944a000a09dc13b000507fe8178002811b023400141f987f2000a0fac2a900050416082800283e70d7c00141f18cca000a0f7ca27000507b620c800283cb001410b41e3a6b6000a0edd6cb0005073e002882a839b45dc00141cbab6a000a0e4d2ed0005071e0ff8002838748a400141b9800a1c320dad22f000506be9d68002835b4ad400141a99be2000a0d3cf030005068679480028323245c00140f781ee000a0c7cc13000506361c48002830b0e14001417f869e000a070c00501c105ce223800282e310f40014161845a000a0a7c225000505361158002829308740014135879a000a099c3d3000504c61e78002825f000c02d812e817f25f452f8d3f017e21fa096c003069e1c4408c96cb0d9d049e04a8b8a81470cd42bb4095800a1bf4454818700220fa49759061184200a402f8451105627144b4846f1b0a34ec90e82831c19015602a8b46812721f45248d4d1b42293c62b8cff17022d145cb80931732513c6b395cf0146025417e40f5800603d425686452cd2185427184e509f201cc976822102d61112090c8811a02080a04ac79d0129046e8258e528047008c5514111999233fc00f40bf832202be05f887c807b000c01f94431b9d0046008803d015e1f6a049c093170102be008803d015e01f2083c18b0792068a057c003028203b4008803d015e03ce0d0879b28c902be008803d032202bc2d781a103da21f446587f91492293c6a68cff1e76008ca0083b1029a2e0c00c8b8081db052400140eb8f2a51ea074cb4507962cb200cc0190615032641e84d1156d02f60ba815d0d8604840e1403d807a004402d9084807f404443e403d80060324119800300ae122c008803d008632dc05e803f056e1a4c09088ed175502f60018011007a010c02b80c9091607cc07480b92c0a004405e96388173000c046815f017206a2074c3b70b61032600883a300660324001822b0f6a0bfc102946110de1c44a4f85052b96014c2c285911e7a14da064c3b70345030635e8009038502f61db918c816b377400140af876203e2049c3c71689020659983c9170d01565a1848d1689010e1db80f0807f0edc59640338086000a017c055148d004600881f10181009e00187a91e520ae4115843f0a020aa407b8a25250900961198002804732f451e40118066089c0128011004200cc011828d004e09945248cc919fe01ac017809311521f9c49684e901da0f9460495b6804f000c01180250022008414680331e52050427482a901e5008e001802500221e9c0f58021006616bc0138265157e29245238cc9183601ac01187e701d1008e001802500221e9c387892d0e9e141427d822500e6056483e816102e603347358025002200845bd95b70045009e0018033004a004401083f902821f9c15480b5110100460198027209600fc0488a4919fe29acaac80af002100fe0018033004e020401f8149064a07b443f809d1492))) (q (q (ReplayFast.packedGroup 6 0x6c0c2837b03320b72015c011001a0014004801529a621f45248cff02e2031c3f388a90d020184011c17102b20abc76f8feb09b20ddc199400d800a0054a69887d14921e8c67f8d4d148e09740118203001a00b434584ea801b001400a94d310fa292467f80232ab2003410140238092001400a94d310fa292403e8d4d0046291c6d387bb00c600ac009805b007e003c0284063802200240258015000a534c43e8a4919fe01245238da71836056403188a90d02006c033c6b9191240cc37280ba80c70044004804b02b20124002801500fa05fc0a0816900ee2344209895f0816006c1bd81c10986132c05a80dc80971c5c0bf8149049a3712024c00500120054a69887d149233fc008848b00920204014811a807321f45248cff023500a600880c70fce394a00ac0150052012c8258005210a019a00ac029009627fc09a80290096412c008817f00ae005443e8a4919fe0734053402980960014008817f0072421443f809d149229442098d47005206f40e28185039a033c59b8b8b13d62ea2014c04b000a00e4842887f14923534011809d20963fec245887f148e369c60d8a490f4633fc6a68eff012a015c0c3800500220fa45d486970d86073caf58861005100e6004804b0022097402f81c5000a0f445238c1b14921e8c67f8d4d209601f404e8039024d017e256817f02e204d403f81050076088c26a83648097012c3dd801480a310b400e401580121d5c002805710fa29245238cff1b4e0054028897c809700440048717000a12b4022804b210a21fc77f8a490d0233fc455841300be0186080805480bf0044002817f037a071c71185f907021f9426181ec80ab1c5c008800502fe024406381bb03661ae44af85bd2106232c81e8f6a809700240028011008e01f412e80450bde1d5c02b887d1492353467f8023009614e4455842d1152061c11e85ef089e050c3df80628097001403e8b8700962e32023c08d018d011638b80e3095a05fc3f38141018e4ca40b4803d09ca138c0da84ef00e500f60dd808f1a72130c0f8400d9a9a1e8c12e8187209628f40ad952125c61bf41658c21083a07944de800d03ce0b3201cd04b000a53345248d4d147a33fc03e85290a723bfc83086fd0af2018a015c0051a22002c1fe87f900f5002601580390132412c004803d27be017a015c0390132372c8258009000a011403c826b00aa02ac44182bd2032373c5248a4f0d1a1a3c216802b18ae10740238061178d01e60568045807202646e5904b0012001420183af008a001484240458c5a001402282e90c721b2c07f4039812e00e45ef8009000a09ac4418a491a9a026482582bd02b654840498e4700f1024e004800504d6220c5248d4d1b42293c62b8d3f209600fc055842d057a372c0ad80930146044a04bc009013200e45ef848b012e00f600280e9028e2e6201cc0110132372c8258009000a05fc25680a5015e09ac4418a49007206f401e40399b96412c5de8bbf2a2a00e47f840ab8012001413580ab170d02be05280ad81320024002848b210a220c5278c5729ee02ae4418a491a9a368467f8dcb2096002400883e9057a00fc0148c21030e073a052c4ad0132372c8258009000a42143168005008a0eba04cc009000a02b404c848b0012001484295391a7e29246a68da1014a030204cc005034600240ba863910fa29245288a531a7e353467f89f911ea368405580af000a0262057c011001202bc00280ac815f12b40bf817101a6038c1128e2301a102ae13580aa815b09aca9c8a4914a2294c69f8d4d19fe27e447a8da1014a02ae0c580050346074ca2783211ab20c3c6b38c45179102960028641034501ee00295a080bf00148429538808f069417e403582e2082c2408034805b412c101807b19c1002e2e8868b00220fa443e80812c1a3cc4524842f085a00b46648cff13c22a44454857b00be11644e2893b1216131c0054009814a0014083887f149235346d08a5113f2293c62b8cff001205747298cff000a068c0ae863f2c1e127c237807728421b2436388c903a6011c42586f6812f372c825801107d221f401f8a491a9a33fc3d18da104061a7434d8096814b00140048099a9a6122c05e887c810321f45248cff0d1602044544097839e00a41608bbd177e5454b70409188fe0ab410740818ba21a2c00883e910fa58347988a49059e00b42bd811080f71a3c3468735005207940f481e71232175c32987cb1751018e77f88ab030e17bc01481430e6a113c0f288a1001a13ca004c1b100c600440b8813500fe00ec11181bf02fe0414004807b1b9600440bf84e509aa13c40fe86b90c5a00f4943407b80ae02ba031c01102fe05c409a807f0076088c069905680ab372c0028bbf2a2a020405240459dfe21fc3408a4900f61842004c0090ff22ef482587e7002243ec65f846f170e3cf4022403b83e605da004c05517922f045518005167209748b7887f007634fc004405b800a2cac0188b82801319040044055a0961f9c12e800500222f245e08045020e2a8c01d8b8c808b12b40bf8171026a01fc08281f302ee07642728223008a09dc0dd84fd20e5001602d8005010901369c28b82808f2f045e48805120d00de0758062803b0694026400580b600440bf80ab006e011c002870f00ae007405f80c30f1a0ca200ec037008e0a3402b80050d0a) (ReplayFast.packedGroup 6 0x1c5c0b88091018e00d408081b30966005c0ee903d0192134425f81650fca1014047400f800e00040028011001e1ea40fc814d121a0094869801302fe009c0e480b3019e03dc0fa8f0f0239004e0008007001e00940ca8f55000e0004002800d001e00940ca83b308360c6c13d87a90022097438b88ab1d2a38147678a5f14b22084417882d03563b5c4c5845b01060fbc49d8955052a07ec03282010651003e0008013001e047400a8525000a00449ee8a5902fe05c406a400f802600040a980b101da003c06c401580020f9c009c013000214ba009c007000200140a9801100660364085801300be047472989b12335004e0008007006609741d980b906363044006800102a604742e780d9021602c4417882d00263b5c6d7891b07420424181903880270034002800914be0062008c00d000a001c00087e70ff207e4058400f801a001402089b1095d001e0068001000d0036000816c8017000414540098002065a002c0fb0003004400280010f1a0024005806f02de1e8438780c5035a05340d0800d0b1e003c0e4400b801600041768005210a002400981f51102291c6d38a49002a1c3c3c695fb1b82143a00ac00d0027002c19280008017002c0068011029a00240fc81a10b1e0724002800f836a13ec0078167044d003e008814d001207e40d0858f039205fc10980010f1a02dc103400d80420022005c001000a002c00794d307f6003400986930241004e0798000801b003c00581350019003e005801d000200243c6801102fe05c403f813502f6041401d80ef0276022c080851b06ca52a42a8827f07bd002e0008005001e534c1fd82b71492332467f800b01e60014a69802a80170014a69801107d2122c0058a910d1632448a088a9242e060c00a400f80020014007801b07a2291c6d380130f36028200dc0110012012c077817f020a00ec281808b0ab20c22007c01102fe002402580ef000a0114023815f07a205ac0458a49019a33fc83888a90d02006a006c01102e200140bf8191030a451c043400b80520026000800901ca1e540374009803e000401b814d00120e5c002801102fe534c349800f1102380c4578a4908261f9c664818d0196014a004c01f000200240058139006d002e00f80010f1a0014008817f00620812004c01f000a004424581a900ae0034005908500da29440048d471b0e0492011c1c10169007e04f800080071c440bf81711fd6087c8698faf03dd00060008003000a03c4073863f0086220c5238da701ce001407880df02ae5b6a001c003004200040428001000a000c00881a9001604f462b8a4f036e21f2000c0010006003e007800500f9003e008800503524212000c00f0002000c002887f03ea0084015401da0ba0d34a838f790a51003e245802f001e001443f8a471b4e3184afd8a4919fe4f6c0f0400f800621fc000801f004600145288d4703ea56045238da700b6003c009940b0039008e00281f5004600ae0028a511a8e56044fc8a471b4e292467f8d3f2bf600ac622940b1a12513c18781d1009d00ae0eb8b80804f05fc0a681f9016e202c8698159036a058c0e5821525ae00f2011c0110e1e00140bf80e3004606f40158027006305cc07b8220804f1c3c869820500e61dbc0fb4023804e1f9c0fc401f80060004008800510fe29446a381f52b02291c6d38a4919fe33241f4848b0046004c04d802f003e00145c98031165900be00080210005008e00880030046031c3f3880b21a63bfc01681630d0201d2000c003005e16ec000846500710006abd961b0002495201cc011000a05c40d4820f031e048c08095d8805f21fc5238da700060014008817f01a6367c01c8013005e127c365804c805f0044001817f01a6367c01c887f148e369c00280130136292467f8cc907d2122c0d4800b005e534c035801fa2824f74167801e807305fc0ac81db055e04641258039035206d4243402f973a2e645458cab282232fca07847d005e122201cc7111016064a017cb45000a2cb443f8a471836293c62b95ab163e3fdc3b587050992040c3b0402d836a05fc0d3840902c65112015c07102c206ba00ac57b0371003625680d301c6086410482290c2d002e00881a901a604b2004ca4f18ae001459a81df166d000e001800901ce035c01781508013000c0378009001604340cd90228017000c005806f01ae0014078800901f20f245fd8a471b4e306c5248d4d021e00440cd80df1606042c1a38349119218e468f8fa310c621943138315008a137c26287328017002400180588013000c0058005001203c2005c003001612b4008817100de00140bf81b7020221f45248d4d0f4601a402380c700aa037c6988fae801703940088171000a04040ce8465041e063c7e984bf097a04d409140098086037c31c8f410061000e002801529a621f45248cff00125564209800d002204fc0088009000a0054a69887d14921e8c0058b971736000c5ce400b800a0054a69803900130034002801529a61eec004800b01d22e5c02e8b9c801300340028009002a534c43e8a471b4e306c5248cff002205fc01581bd005a00fc45484130092056408a818480931a0400294d300ce004400284ed037613c48a393290986070c06d402d801a00ac0028015037a09ac004801102fe1f9c0a0932902d201dc4688413090e257c76f82a702b2)) (q (ReplayFast.packedGroup 3 0x5a40bf800f0e2e1e9c49681eb0e9e141427d8073029e00b40ac80228007002400280070002002c0bf800f0e2e122c0a980110d96175c001811d0d1608446d796db01b204c4106880b01f9000e00080070022054c005800f0e2e347c72884651042000c0a54011800e0004005800f018e202c1918d290059003e0078001001a001400580b10082296400280010d0a05fc0a985d71a3e02a40b8827a801f0004007852f00020034002811d01621fe424586931ca6297c5318153026e0c8c4e88daf13f2173c3628889118e17f48c186f1090a0a1c0be893d03a9003e00380010016057c07a81530ac2001c256800b001e) (q (ReplayFast.packedGroup 1 0x342ab800300020622001c001000606540a98f590006002c0bf800f000a202c86981b5005a058c96b8edf03fe34e40ac87d506f50016003800b0112) (ReplayFast.packedGroup 0 0x2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472552 : (runProg 6 (evenMask 217) (s2472552,get4 s2472552 0) p2472552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h27 h48 h58 h59 h61 h63 h64 h91 h100 h107 h112 h120 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472552 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2768,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z835 65),Z3773,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1465,(R Z2142 u58 58)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3908,Z990,Z990⟩,Z1563,Z2329⟩,⟨⟨Z474,Z3372,Z474,Z474⟩,⟨(R u71 Z1142 71),Z3993,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3574,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1312,Z4091,Z1312,Z1312⟩,(R u70 Z1938 70),Z2641⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3806,Z876,Z876⟩,Z1488,Z2188⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3103,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3930,Z1034,Z1034⟩,Z1615,Z2360⟩,⟨⟨Z528,Z3415,Z528,Z528⟩,⟨Z1181,Z4011,Z1181,Z1181⟩,(R Z1798 u107 107),Z2537⟩,⟨⟨(R u7 Z691 7),Z3615,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4121,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1973 7),Z2665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2853 u120 120) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),Z3840,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1510,(R u48 Z2242 48)⟩,⟨⟨(R u65 Z403 65),(R (R Z3209 u122 122) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1065 6),Z3951,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1638,(R u48 Z2387 48)⟩,⟨⟨Z569,Z3471,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4034,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1848 100),Z2574⟩,⟨⟨(R u71 Z729 71),Z3665,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1390,(R Z4149 u120 120),Z1390,Z1390⟩,Z2011,Z2712⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z2926 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z3877,Z954,Z954⟩,Z1532,(R Z2302 u61 61)⟩,⟨⟨Z442,Z3319,Z442,Z442⟩,⟨(R u70 Z1102 70),(R Z3971 u120 120),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1682 65),(R u48 Z2436 48)⟩,⟨⟨Z613,Z3517,Z613,Z613⟩,⟨Z1277,Z4056,Z1277,Z1277⟩,Z1892,Z2610⟩,⟨⟨(R Z791 u112 112),Z3722,(R Z791 u112 112),(R Z791 u112 112)⟩,(R Z1422 u91 91),Z2086,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3780,Z847,Z847⟩,(R Z1476 u125 125),Z2154⟩,⟨⟨(R u71 Z303 71),Z3084,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3914,Z998,Z998⟩,(R (R Z1586 u91 91) u127 127),Z2334⟩,⟨⟨Z481,Z3378,Z481,Z481⟩,⟨(R u71 Z1150 71),Z3997,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z661 70),Z3579,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z4096,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1946 70),Z2645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2812,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3824,Z884,Z884⟩,Z1493,(R Z2195 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3934,Z1041,Z1041⟩,Z1622,Z2365⟩,⟨⟨Z550,Z3424,Z550,Z550⟩,⟨Z1189,Z4018,Z1189,Z1189⟩,(R u100 Z1830 100),Z2547⟩,⟨⟨(R u7 Z700 7),Z3620,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u27 Z1378 27),(R Z4127 u107 107),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1978 7),Z2677⟩⟩,⟨⟨⟨Z141,Z2860,Z141,Z141⟩,⟨Z921,Z3859,Z921,Z921⟩,Z1514,(R u100 Z2269 100)⟩,⟨⟨(R u65 Z411 65),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1073 6),Z3957,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1649 1),(R u63 (R u48 Z2392 48) 63)⟩,⟨⟨Z577,Z3488,Z577,Z577⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4039,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1852,Z2583⟩,⟨⟨Z739,Z3696,Z739,Z739⟩,⟨Z1394,(R Z4154 u120 120),Z1394,Z1394⟩,(R u100 Z2038 100),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2936 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z976,Z3895,Z976,Z976⟩,(R u63 Z1538 63),Z2307⟩,⟨⟨Z451,Z3327,Z451,Z451⟩,⟨(R u7 Z1113 7),Z3975,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,(R u48 Z2442 48)⟩,⟨⟨Z622,Z3524,Z622,Z622⟩,⟨(R Z1291 u58 58),Z4060,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z800 1),Z3737,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1428,(R u121 Z2107 121),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2788,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3786,Z858,Z858⟩,(R Z1480 u125 125),(R Z2164 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3095,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,(R Z3920 u107 107),Z1002,Z1002⟩,Z1590,(R u48 Z2340 48)⟩,⟨⟨(R u27 Z493 27),Z3385,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1156 71),Z4003,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1760,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z670 70),Z3596,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1333 27),Z4100,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1951 70),Z2649⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2817 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3828,Z894,Z894⟩,Z1499,Z2226⟩,⟨⟨(R u1 Z376 1),(R (R Z3184 u58 58) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z3941,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1628,(R Z2377 u112 112)⟩,⟨⟨Z554,Z3437,Z554,Z554⟩,⟨Z1200,Z4023,Z1200,Z1200⟩,(R u100 Z1834 100),Z2560⟩,⟨⟨(R u7 Z706 7),Z3639,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1382 27),Z4133,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1994 71),(R u100 Z2687 100)⟩⟩,⟨⟨⟨Z188,Z2866,Z188,Z188⟩,⟨Z937,Z3863,Z937,Z937⟩,Z1519,Z2280⟩,⟨⟨Z424,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z424,Z424⟩,⟨(R u70 Z1086 70),Z3961,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1656 1),(R u63 Z2398 63)⟩,⟨⟨Z590,Z3500,Z590,Z590⟩,⟨(R u121 Z1251 121),(R Z4044 u120 120),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1879,(R Z2591 u122 122)⟩,⟨⟨(R u48 Z755 48),Z3710,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨Z1414,Z4159,Z1414,Z1414⟩,(R u57 Z2070 57),Z2730⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2943 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z980,Z3900,Z980,Z980⟩,(R u63 Z1543 63),Z2315⟩,⟨⟨Z459,Z3335,Z459,Z459⟩,⟨(R u7 Z1122 7),Z3981,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1710,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3550,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1295 u58 58),(R Z4080 u107 107),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),Z2627⟩,⟨⟨(R u1 Z811 1),Z3758,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1451 u61 61),Z2121,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2801 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3793,Z868,Z868⟩,Z1484,(R Z2169 u122 122)⟩,⟨⟨Z315,(R Z3099 u122 122),Z315,Z315⟩,⟨(R Z1025 u5 5),Z3926,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1610 u64 64),(R u48 Z2345 48)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3403,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨Z1170,(R Z4007 u120 120),Z1170,Z1170⟩,(R u100 Z1773 100),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z677 70),Z3602,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4117,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u7 Z1965 7),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u63 Z2824 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3833,Z898,Z898⟩,Z1504,Z2233⟩,⟨⟨Z391,Z3204,Z391,Z391⟩,⟨(R Z1056 u69 69),Z3945,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1634,Z2382⟩,⟨⟨Z563,Z3445,Z563,Z563⟩,⟨(R Z1215 u120 120),(R Z4028 u120 120),(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u100 Z1841 100),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3645,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1386,Z4137,Z1386,Z1386⟩,(R u71 Z2002 71),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2882,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u91 91),Z3873,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1525,(R Z2297 u61 61)⟩,⟨⟨Z433,(R (R (R Z3314 u112 112) u120 120) u127 127),Z433,Z433⟩,⟨(R u70 Z1095 70),Z3967,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1675 65),(R (R Z2430 u107 107) u112 112)⟩,⟨⟨Z607,Z3509,Z607,Z607⟩,⟨(R Z1263 u91 91),Z4050,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1884,Z2600⟩,⟨⟨Z771,Z3716,Z771,Z771⟩,⟨Z1418,Z4165,Z1418,Z1418⟩,(R u57 Z2078 57),Z2742⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R (R Z3050 u91 91) u107 107) u127 127),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3904,Z984,Z984⟩,(R u63 Z1550 63),(R Z2325 u125 125)⟩,⟨⟨Z468,Z3351,Z468,Z468⟩,⟨(R u7 Z1129 7),Z3987,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1721 100),Z2488⟩,⟨⟨(R u6 Z641 6),Z3568,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1301,Z4085,Z1301,Z1301⟩,(R u6 Z1923 6),Z2637⟩,⟨⟨(R u65 Z826 65),Z3762,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1457,Z2135,Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2770,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z837 65),Z3775,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1466,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3076 u58 58) u59 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z991,Z3911,Z991,Z991⟩,(R (R Z1582 u91 91) u127 127),(R u48 Z2330 48)⟩,⟨⟨(R u27 Z477 27),Z3373,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z3994,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1730 100),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z650 6),Z3575,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1317 u122 122),(R Z4092 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1940 70),Z2642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2807,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3816,Z878,Z878⟩,Z1490,(R Z2191 u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3104 u122 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,(R Z3931 u120 120),Z1035,Z1035⟩,Z1617,Z2361⟩,⟨⟨Z529,Z3417,Z529,Z529⟩,⟨Z1184,Z4012,Z1184,Z1184⟩,(R u100 Z1827 100),Z2541⟩,⟨⟨(R u7 Z694 7),Z3616,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,(R Z4123 u107 107),Z1375,Z1375⟩,(R u7 Z1974 7),(R Z2671 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2854 u120 120) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z3841,Z911,Z911⟩,Z1511,(R u100 Z2263 100)⟩,⟨⟨(R u65 Z405 65),(R Z3210 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1067 6),Z3952,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1639,(R u63 (R u48 Z2388 48) 63)⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,⟨(R u57 Z1226 57),Z4035,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1849 100),Z2577⟩,⟨⟨(R u71 Z730 71),Z3668,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,(R u48 Z2019 48),Z2713⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z2927 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z972,Z3878,Z972,Z972⟩,Z1533,Z2303⟩,⟨⟨Z443,Z3320,Z443,Z443⟩,⟨(R u70 Z1103 70),(R Z3972 u120 120),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1684 65),(R u48 Z2437 48)⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,⟨Z1280,Z4057,Z1280,Z1280⟩,Z1895,Z2613⟩,⟨⟨Z792,Z3724,Z792,Z792⟩,(R Z1423 u91 91),(R u121 Z2096 121),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2785,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3782,Z849,Z849⟩,(R Z1477 u125 125),Z2156⟩,⟨⟨(R u71 Z308 71),Z3085,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3917,Z999,Z999⟩,Z1587,Z2335⟩,⟨⟨(R u27 Z484 27),Z3380,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1152 71),Z3998,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z664 70),Z3589,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z4097,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1947 70),Z2646⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2813,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3825,Z886,Z886⟩,Z1494,(R Z2196 u59 59)⟩,⟨⟨Z368,(R (R (R Z3180 u58 58) u61 61) u64 64),Z368,Z368⟩,⟨Z1043,Z3935,Z1043,Z1043⟩,Z1623,Z2372⟩,⟨⟨Z551,Z3425,Z551,Z551⟩,⟨Z1190,Z4019,Z1190,Z1190⟩,(R u100 Z1831 100),Z2548⟩,⟨⟨(R u7 Z701 7),Z3632,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u27 Z1379 27),(R (R Z4128 u107 107) u120 120),(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u71 Z1988 71),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2862,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z925,Z3860,Z925,Z925⟩,Z1516,(R (R Z2272 u107 107) u112 112)⟩,⟨⟨(R u65 Z412 65),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1074 6),Z3958,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1650 1),(R u63 Z2394 63)⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,⟨(R u57 Z1234 57),Z4041,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1869,Z2586⟩,⟨⟨(R u48 Z746 48),Z3701,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,(R (R Z2061 u112 112) u120 120),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2937 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z977,Z3896,Z977,Z977⟩,(R u27 Z1539 27),Z2309⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R u7 Z1116 7),Z3976,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,(R u48 Z2444 48)⟩,⟨⟨Z625,Z3536,Z625,Z625⟩,⟨(R Z1292 u58 58),Z4061,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3739,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1439,(R u121 Z2109 121),Z2755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2796,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3787,Z860,Z860⟩,Z1481,(R Z2166 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3096,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3921,Z1003,Z1003⟩,Z1593,(R u48 Z2341 48)⟩,⟨⟨Z496,Z3386,Z496,Z496⟩,⟨Z1158,Z4004,Z1158,Z1158⟩,Z1763,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z673 70),Z3598,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1334 27),(R Z4113 u107 107),(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z1952,Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u63 Z2820 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3829,Z895,Z895⟩,Z1500,Z2227⟩,⟨⟨(R u1 Z379 1),Z3198,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3942,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1629,(R Z2378 u112 112)⟩,⟨⟨Z556,Z3439,Z556,Z556⟩,⟨(R Z1212 u120 120),Z4025,(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u100 Z1837 100),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z714 71),Z3641,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u27 Z1383 27),Z4134,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1997 71),Z2688⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2869,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z945 u91 91),Z3864,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1520,Z2281⟩,⟨⟨Z425,Z3303,Z425,Z425⟩,⟨(R u70 Z1089 70),Z3962,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),(R u63 Z2399 63)⟩,⟨⟨Z599,Z3501,Z599,Z599⟩,⟨(R u121 Z1252 121),Z4045,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1880,(R Z2592 u122 122)⟩,⟨⟨(R u48 Z758 48),Z3712,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨Z1415,Z4160,Z1415,Z1415⟩,(R u57 Z2072 57),Z2733⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z2944 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z981,Z3901,Z981,Z981⟩,(R u63 Z1544 63),Z2317⟩,⟨⟨Z460,Z3337,Z460,Z460⟩,⟨(R u7 Z1124 7),Z3982,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1715 u36 36),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨Z633,Z3563,Z633,Z633⟩,⟨Z1297,Z4081,Z1297,Z1297⟩,(R u6 Z1918 6),Z2629⟩,⟨⟨Z814,Z3759,Z814,Z814⟩,(R Z1453 u61 61),Z2124,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2802 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3801,Z872,Z872⟩,Z1485,Z2181⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3100 u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3927,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u64 64),Z2346⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3410,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨Z1172,(R Z4008 u120 120),Z1172,Z1172⟩,(R u100 Z1775 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z679 70),Z3603,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4118,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1967 7),Z2658⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2829,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z900 27),Z3835,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1505,(R u48 Z2235 48)⟩,⟨⟨(R u65 Z396 65),(R (R Z3205 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3946,Z1057,Z1057⟩,Z1635,(R u48 Z2383 48)⟩,⟨⟨Z565,Z3446,Z565,Z565⟩,⟨Z1216,Z4029,Z1216,Z1216⟩,(R u100 Z1842 100),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3651,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1387,Z4138,Z1387,Z1387⟩,(R u71 Z2003 71),Z2700⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2883 u64 64),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z3874,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1526,(R Z2299 u61 61)⟩,⟨⟨Z434,(R (R (R Z3315 u112 112) u120 120) u127 127),Z434,Z434⟩,⟨(R u70 Z1097 70),Z3968,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1676 65),(R (R (R Z2431 u107 107) u112 112) u127 127)⟩,⟨⟨Z609,Z3510,Z609,Z609⟩,⟨Z1269,Z4052,Z1269,Z1269⟩,Z1886,Z2601⟩,⟨⟨Z777,Z3718,Z777,Z777⟩,Z1419,(R u57 Z2080 57),Z2745⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3052,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z986,Z3905,Z986,Z986⟩,(R u63 (R u27 Z1552 27) 63),(R Z2326 u125 125)⟩,⟨⟨Z469,Z3352,Z469,Z469⟩,⟨(R u7 Z1130 7),Z3988,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1722 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z642 6),Z3569,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1303,(R Z4086 u120 120),Z1303,Z1303⟩,(R u6 Z1924 6),Z2638⟩,⟨⟨(R u65 Z828 65),Z3763,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1459,(R Z2138 u58 58),Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2771,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z840,Z3776,Z840,Z840⟩,Z1468,Z2147⟩,⟨⟨(R u71 Z301 71),(R (R Z3078 u58 58) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z992,Z3912,Z992,Z992⟩,(R (R Z1583 u91 91) u127 127),(R u48 Z2332 48)⟩,⟨⟨Z478,Z3375,Z478,Z478⟩,⟨(R u71 Z1146 71),(R Z3995 u107 107),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1731 100),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z651 6),Z3577,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1318 u122 122),Z4093,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1941 70),Z2643⟩⟩,⟨⟨⟨Z35,(R u63 Z2808 63),Z35,Z35⟩,⟨Z880,Z3817,Z880,Z880⟩,Z1491,(R Z2193 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3158,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,(R Z3932 u120 120),Z1037,Z1037⟩,Z1620,Z2362⟩,⟨⟨Z532,Z3420,Z532,Z532⟩,⟨Z1186,Z4015,Z1186,Z1186⟩,(R u100 Z1828 100),Z2544⟩,⟨⟨(R u7 Z695 7),Z3617,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u27 Z1376 27),(R Z4125 u107 107),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1976 7),Z2675⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2856 u120 120) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z913 27),Z3854,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1512,(R u100 Z2264 100)⟩,⟨⟨(R u65 Z408 65),(R u63 Z3231 63),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1069 6),Z3953,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u48 Z2389 48)⟩,⟨⟨Z575,Z3475,Z575,Z575⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4037,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u100 Z1850 100),Z2579⟩,⟨⟨(R u71 Z732 71),Z3670,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1392,Z4151,Z1392,Z1392⟩,(R u48 Z2025 48),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z2928 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z973,Z3879,Z973,Z973⟩,Z1534,Z2304⟩,⟨⟨Z448,Z3321,Z448,Z448⟩,⟨Z1105,Z3973,Z1105,Z1105⟩,(R u65 Z1685 65),(R u48 Z2439 48)⟩,⟨⟨Z618,Z3521,Z618,Z618⟩,⟨Z1281,Z4058,Z1281,Z1281⟩,(R Z1900 u69 69),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3733,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1425 u91 91),(R u121 Z2098 121),(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2786,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3783,Z854,Z854⟩,(R Z1478 u125 125),Z2158⟩,⟨⟨(R u71 Z309 71),Z3087,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3918,Z1000,Z1000⟩,Z1588,Z2337⟩,⟨⟨Z487,Z3382,Z487,Z487⟩,⟨(R u71 Z1153 71),Z4001,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,Z2511⟩,⟨⟨(R u70 Z667 70),Z3591,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1327 27),(R Z4098 u120 120),(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u70 Z1949 70),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2814 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3826,Z889,Z889⟩,Z1496,Z2223⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3936,Z1045,Z1045⟩,Z1626,Z2374⟩,⟨⟨Z552,Z3432,Z552,Z552⟩,⟨Z1191,Z4021,Z1191,Z1191⟩,(R u100 Z1832 100),Z2551⟩,⟨⟨(R u7 Z703 7),Z3633,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1380 27),(R Z4129 u107 107),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u71 Z1991 71),Z2682⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2863,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z928,Z3861,Z928,Z928⟩,Z1517,Z2276⟩,⟨⟨Z417,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z417,Z417⟩,⟨(R u6 Z1076 6),(R Z3959 u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,⟨(R u57 Z1235 57),Z4042,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1874 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u48 Z749 48),Z3707,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1412,Z4156,Z1412,Z1412⟩,Z2064,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2938 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z978,Z3897,Z978,Z978⟩,(R u27 Z1540 27),Z2311⟩,⟨⟨Z454,Z3331,Z454,Z454⟩,⟨(R u7 Z1118 7),Z3979,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,(R u48 Z2450 48)⟩,⟨⟨(R Z627 u69 69),Z3545,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1293 u58 58),Z4077,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3742,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1440,(R Z2112 u107 107),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3789,Z863,Z863⟩,Z1482,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3922,Z1004,Z1004⟩,Z1595,(R u48 Z2342 48)⟩,⟨⟨Z501,Z3388,Z501,Z501⟩,⟨Z1163,Z4005,Z1163,Z1163⟩,(R Z1768 u36 36),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z674 70),Z3599,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1339 27),Z4114,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z1958,Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u63 Z2821 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3830,Z896,Z896⟩,Z1502,(R u48 Z2229 48)⟩,⟨⟨(R u1 Z383 1),Z3199,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1054 u69 69),Z3943,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1632,(R Z2379 u112 112)⟩,⟨⟨Z557,Z3441,Z557,Z557⟩,⟨(R Z1213 u120 120),Z4026,(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u100 Z1839 100),(R Z2563 u58 58)⟩,⟨⟨(R u71 Z717 71),Z3642,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u27 Z1384 27),Z4135,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1999 71),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2880 u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z3866,Z947,Z947⟩,Z1522,Z2283⟩,⟨⟨Z428,(R (R (R Z3311 u112 112) u120 120) u127 127),Z428,Z428⟩,⟨(R u70 Z1091 70),Z3965,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R u63 Z2401 63)⟩,⟨⟨(R Z601 u5 5),Z3505,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1260 121),Z4046,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1881,(R Z2593 u122 122)⟩,⟨⟨Z760,Z3713,Z760,Z760⟩,⟨Z1416,(R Z4162 u120 120),Z1416,Z1416⟩,(R u57 Z2074 57),Z2736⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z982,Z3902,Z982,Z982⟩,(R u63 (R u27 Z1547 27) 63),Z2320⟩,⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R u7 Z1126 7),Z3983,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1716 u36 36),(R (R u48 Z2460 48) u64 64)⟩,⟨⟨(R u6 Z635 6),Z3564,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1298,Z4083,Z1298,Z1298⟩,(R u6 Z1920 6),Z2632⟩,⟨⟨(R u65 Z821 65),Z3760,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1454 u61 61),Z2126,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2803 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3803,Z873,Z873⟩,Z1486,Z2183⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3101 u122 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1028 u5 5),Z3928,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1613 u64 64),Z2348⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3412,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨Z1176,Z4009,Z1176,Z1176⟩,(R u100 Z1778 100),(R u121 Z2531 121)⟩,⟨⟨Z682,Z3613,Z682,Z682⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4119 u120 120),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1968 7),Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2844,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3837,Z902,Z902⟩,Z1508,(R u48 Z2236 48)⟩,⟨⟨(R u65 Z399 65),(R (R Z3206 u122 122) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1060 6),Z3947,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1636,(R u63 (R u48 Z2385 48) 63)⟩,⟨⟨Z566,Z3469,Z566,Z566⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4030,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u100 Z1846 100),Z2568⟩,⟨⟨(R u71 Z726 71),Z3661,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1388,Z4147,Z1388,Z1388⟩,(R u71 Z2004 71),Z2704⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2884 u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3875,Z951,Z951⟩,Z1528,(R Z2300 u61 61)⟩,⟨⟨Z437,Z3317,Z437,Z437⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z610,Z3512,Z610,Z610⟩,⟨Z1274,(R Z4053 u107 107),Z1274,Z1274⟩,Z1889,Z2606⟩,⟨⟨(R Z787 u112 112),Z3719,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1420,(R u57 Z2081 57),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R Z3073 u58 58) u59 59) u64 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z988,Z3906,Z988,Z988⟩,(R u63 (R u27 Z1553 27) 63),(R Z2327 u125 125)⟩,⟨⟨Z471,Z3353,Z471,Z471⟩,⟨Z1132,Z3989,Z1132,Z1132⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z644 6),Z3570,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1306,Z4087,Z1306,Z1306⟩,(R u6 Z1925 6),Z2639⟩,⟨⟨(R u65 Z830 65),Z3764,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1460,(R Z2140 u58 58),Z2766⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z845,Z3778,Z845,Z845⟩,Z1471,Z2150⟩,⟨⟨(R u71 Z302 71),Z3083,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z3913,Z995,Z995⟩,(R (R Z1585 u91 91) u127 127),(R u48 Z2333 48)⟩,⟨⟨(R u27 Z480 27),Z3376,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),(R Z3996 u107 107),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1733 100),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z653 6),Z3578,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1319 u122 122),Z4095,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1944 70),Z2644⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2811 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3823,Z882,Z882⟩,Z1492,(R Z2194 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3178,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3933,Z1039,Z1039⟩,Z1621,Z2363⟩,⟨⟨Z538,Z3422,Z538,Z538⟩,⟨Z1187,Z4016,Z1187,Z1187⟩,(R u100 Z1829 100),Z2545⟩,⟨⟨(R u7 Z697 7),Z3619,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u27 Z1377 27),(R Z4126 u107 107),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1977 7),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2857 u120 120) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z916 27),Z3858,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1513,Z2265⟩,⟨⟨(R u65 Z409 65),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1071 6),Z3954,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u63 (R u48 Z2390 48) 63)⟩,⟨⟨Z576,Z3486,Z576,Z576⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4038 u107 107),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u100 Z1851 100),Z2580⟩,⟨⟨Z735,Z3689,Z735,Z735⟩,⟨Z1393,Z4153,Z1393,Z1393⟩,(R Z2034 u36 36),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z975,Z3881,Z975,Z975⟩,(R u27 Z1535 27),Z2306⟩,⟨⟨Z450,Z3323,Z450,Z450⟩,⟨Z1110,Z3974,Z1110,Z1110⟩,Z1687,(R u48 Z2440 48)⟩,⟨⟨Z619,Z3522,Z619,Z619⟩,⟨Z1286,(R Z4059 u120 120),Z1286,Z1286⟩,(R Z1901 u69 69),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3735,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1426 u91 91),(R u121 Z2100 121),Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2787,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3784,Z856,Z856⟩,(R Z1479 u125 125),Z2161⟩,⟨⟨(R u71 Z310 71),Z3088,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,(R Z3919 u107 107),Z1001,Z1001⟩,Z1589,Z2339⟩,⟨⟨(R u27 Z490 27),Z3384,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1155 71),Z4002,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1757,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z668 70),Z3593,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1328 27),Z4099,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1950 70),Z2648⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2815 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3827,Z892,Z892⟩,Z1497,(R u48 Z2224 48)⟩,⟨⟨(R u1 Z373 1),(R (R Z3183 u58 58) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z3940,Z1048,Z1048⟩,Z1627,(R Z2376 u112 112)⟩,⟨⟨Z553,Z3434,Z553,Z553⟩,⟨Z1194,(R Z4022 u107 107),Z1194,Z1194⟩,(R u100 Z1833 100),Z2557⟩,⟨⟨(R u7 Z704 7),Z3635,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1381 27),(R Z4130 u107 107),(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1993 71),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2865,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z931,Z3862,Z931,Z931⟩,Z1518,Z2278⟩,⟨⟨Z421,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z421,Z421⟩,⟨(R u6 Z1077 6),(R Z3960 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),(R u63 Z2396 63)⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨(R u121 Z1249 121),Z4043,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1875 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u48 Z752 48),Z3708,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨Z1413,(R Z4158 u120 120),Z1413,Z1413⟩,(R u57 Z2067 57),Z2729⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2942 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z979,Z3898,Z979,Z979⟩,(R u63 (R u27 Z1541 27) 63),Z2313⟩,⟨⟨Z457,Z3333,Z457,Z457⟩,⟨(R u7 Z1120 7),Z3980,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,(R (R u48 Z2456 48) u64 64)⟩,⟨⟨(R Z628 u69 69),Z3546,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1294 u58 58),Z4079,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),Z2625⟩,⟨⟨(R u1 Z806 1),Z3756,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1450 u61 61),Z2117,Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2800 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3792,Z866,Z866⟩,Z1483,(R Z2168 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3098,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3925,Z1019,Z1019⟩,(R Z1609 u64 64),(R u48 Z2343 48)⟩,⟨⟨(R Z521 u91 91),Z3390,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1168,Z4006,Z1168,Z1168⟩,(R Z1769 u36 36),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z676 70),Z3601,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1343 27),Z4116,(R u27 Z1343 27),(R u27 Z1343 27)⟩,(R u7 Z1962 7),Z2654⟩⟩,⟨⟨⟨Z88,(R u63 Z2823 63),Z88,Z88⟩,⟨Z897,Z3832,Z897,Z897⟩,Z1503,(R u48 Z2230 48)⟩,⟨⟨(R u1 Z386 1),Z3200,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1055 u69 69),Z3944,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1633,(R Z2381 u112 112)⟩,⟨⟨Z560,Z3443,Z560,Z560⟩,⟨(R Z1214 u120 120),Z4027,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u100 Z1840 100),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3644,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u27 Z1385 27),(R Z4136 u120 120),(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z2000 71),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z2881 u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z948 u91 91),Z3868,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1523,Z2287⟩,⟨⟨Z431,(R (R Z3313 u112 112) u127 127),Z431,Z431⟩,⟨(R u70 Z1093 70),Z3966,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R (R (R Z2429 u107 107) u112 112) u127 127)⟩,⟨⟨(R Z602 u5 5),Z3508,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1261 121),Z4049,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1883,Z2594⟩,⟨⟨Z768,Z3715,Z768,Z768⟩,⟨Z1417,(R Z4163 u120 120),Z1417,Z1417⟩,(R u57 Z2076 57),Z2739⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z3027 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z3903,Z983,Z983⟩,(R u63 Z1549 63),(R Z2323 u125 125)⟩,⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R u7 Z1127 7),Z3984,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1720 100),(R (R u48 Z2461 48) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3566,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1300,Z4084,Z1300,Z1300⟩,(R u6 Z1921 6),Z2636⟩,⟨⟨(R u65 Z824 65),Z3761,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1455,Z2130,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2805 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3805,Z875,Z875⟩,Z1487,Z2185⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3102 u122 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3929,Z1032,Z1032⟩,Z1614,Z2354⟩,⟨⟨Z527,Z3413,Z527,Z527⟩,⟨Z1178,Z4010,Z1178,Z1178⟩,Z1784,(R u121 Z2532 121)⟩,⟨⟨Z686,Z3614,Z686,Z686⟩,⟨(R (R u27 Z1347 27) u59 59),Z4120,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1971 7),Z2662⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2845,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z3839,Z905,Z905⟩,Z1509,Z2239⟩,⟨⟨(R u65 Z402 65),(R (R Z3207 u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1063 6),Z3948,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1637,(R u48 Z2386 48)⟩,⟨⟨Z568,Z3470,Z568,Z568⟩,⟨(R u57 Z1223 57),Z4032,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1847 100),Z2570⟩,⟨⟨(R u71 Z727 71),Z3663,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1389,Z4148,Z1389,Z1389⟩,Z2005,Z2707⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2885 u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3876,Z952,Z952⟩,Z1531,(R Z2301 u61 61)⟩,⟨⟨Z440,Z3318,Z440,Z440⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1681 65),(R (R (R Z2433 u107 107) u112 112) u127 127)⟩,⟨⟨Z612,Z3515,Z612,Z612⟩,⟨Z1275,Z4054,Z1275,Z1275⟩,Z1890,Z2607⟩,⟨⟨(R Z789 u112 112),Z3721,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1421,(R u57 Z2083 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z989,Z3907,Z989,Z989⟩,Z1562,(R Z2328 u125 125)⟩,⟨⟨Z472,Z3359,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3990,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3572,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1309,Z4088,Z1309,Z1309⟩,(R u70 Z1935 70),Z2640⟩,⟨⟨(R u65 Z832 65),Z3767,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1462,(R Z2141 u58 58),Z2767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472552 ok2472552)
