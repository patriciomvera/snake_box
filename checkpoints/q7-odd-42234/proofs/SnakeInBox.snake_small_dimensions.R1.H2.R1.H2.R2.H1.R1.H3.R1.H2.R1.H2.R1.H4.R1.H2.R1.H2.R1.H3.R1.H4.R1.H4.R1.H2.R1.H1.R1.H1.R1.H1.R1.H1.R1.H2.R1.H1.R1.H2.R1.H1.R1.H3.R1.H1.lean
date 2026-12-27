import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3260687) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 14362001425) (lf 55528894275619) (lf 55528894275619)) (lf 8523341855) (lf 140202699612367)) (node (node (lf 9961593105864873607174) (lf 3440955) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1342104577880981547) (lf 125356808634426) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125908377247941) (lf 1071984270166999206)) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12282405043) (lf 15906611405) (lf 69826438291535)) (node (node (lf 981871590655615122) (lf 589829) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424628641944) (lf 990910679573102740) (lf 25502392428))) (node (node (node (lf 172037) (lf 3408153) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 100065759117336) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196298398) (lf 6778806339)) (node (node (lf 1187977) (lf 3227975) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 126458065109076) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 13282196222757233557544)) (node (node (lf 100615985504407) (lf 3482023) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674136010772) (lf 14966972615) (lf 17114718415)) (node (node (lf 14832378013) (lf 17046683653) (lf 14832378013) (lf 14832378013)) (lf 103916399583387) (lf 122609976533143) (lf 25636626494))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 117659019165736) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6644342851) (lf 59930162274341)) (node (node (lf 12013707411) (lf 3227987) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (lf 12101532526851584983048) (lf 15906463915)) (node (node (lf 1261025489527685140) (lf 3219847) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 30239992635415) (lf 6107619411) (lf 17248886961)) (node (node (lf 14966595743) (lf 589831) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 190221619183642) (lf 141304291885304))) (node (node (node (lf 1679505) (lf 3260721) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 138550545711156) (lf 128105521160359) (lf 128105521160359)) (lf 1613893) (lf 1062975421309026468)) (node (node (lf 83417800140907063963435012) (lf 3490139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 1679437) (lf 2072813)) (node (node (lf 50031738724379) (lf 1105925) (lf 50031738724379) (lf 50031738724379)) (lf 828762948696850582) (lf 46734814781461) (lf 25233924200)) (node (node (lf 88521357631641) (lf 17046683655) (lf 88521357631641) (lf 88521357631641)) (lf 139100905971885) (lf 999919527894007962) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 3490067) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 1144036915530088654)) (node (node (lf 1302663) (lf 3375425) (lf 1302663) (lf 1302663)) (node (lf 102266259734699) (lf 139650460008506) (lf 102266259734699) (lf 102266259734699)) (lf 8412670172895966150788) (lf 1071983720075411622)) (node (node (lf 47830433718291) (lf 3506535) (lf 47830433718291) (lf 47830433718291)) (lf 12282388627) (lf 5436465223) (lf 1958119)) (node (node (lf 2214830107) (lf 14362001413) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 1540278906820018198) (lf 208915598770236))) (node (node (node (lf 1220741) (lf 3522841) (lf 1220741) (lf 1220741)) (node (lf 30239724199971) (lf 117657945423896) (lf 30239724199971) (lf 30239724199971)) (lf 4228358177) (lf 13060754226330580041762)) (node (node (lf 1204243) (lf 3424585) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 119861129461846) (lf 12685025453) (lf 12685025453)) (lf 127008023109831) (lf 16712016103)) (node (node (lf 118208171532435) (lf 3473779) (lf 118208171532435) (lf 118208171532435)) (lf 99517816152213) (lf 1712209) (lf 16040960233)) (node (node (lf 8117414157133615939732) (lf 1105937) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 102816351084699) (lf 999917878962077846) (lf 141304358887615))) (node (node (node (lf 79791760605864921497911300) (lf 3408169) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 136350717116456) (lf 57727112241189) (lf 57727112241189)) (lf 6644392003) (lf 13134568224772871192612)) (node (node (lf 14161207443) (lf 3473749) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 50032947060803) (lf 15235375275)) (node (node (lf 101715094462613) (lf 3441021) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973036711958) (lf 6107586579) (lf 1153052362329948336)) (node (node (lf 12819095703) (lf 14362001415) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 122610379350227) (lf 3219847))) (node (node (node (lf 1417373) (lf 3424565) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (lf 55530505150531) (lf 61029808365639)) (node (node (lf 86321931657363) (lf 3440993) (lf 86321931657363) (lf 86321931657363)) (lf 11879686313) (lf 5436448837) (lf 15906676941)) (node (node (lf 10404368998033204142098) (lf 1089553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 1531270608053633044) (lf 25233924200)) (node (node (lf 2617548835) (lf 11274616849) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 139103053766861) (lf 3260681)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 16643981329) (lf 125905692598437) (lf 125905692598437)) (lf 105015911309471) (lf 1144036915261587614)) (node (node (lf 1695903) (lf 3522881) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 15301640264) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 57731273498665)) (node (node (lf 47832446984211) (lf 3195245) (lf 47832446984211) (lf 47832446984211)) (lf 33538661834789) (lf 7449731143) (lf 17114718439)) (node (node (lf 4093911069) (lf 15301640197) (lf 4093911069) (lf 4093911069)) (lf 11584834534455803985946) (lf 1540278906820018198) (lf 139104127525053))) (node (node (node (lf 73735) (lf 3277083) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 136349643374616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 175926021685296) (lf 1892579)) (node (node (lf 5570207763) (lf 3162443) (lf 5570207763) (lf 5570207763)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 1035945575865442438) (lf 15638241449)) (node (node (lf 7895918115861830975622) (lf 3375481) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103915996881045) (lf 12396576851988690042896) (lf 16040927441)) (node (node (lf 4228128799) (lf 11274616839) (lf 4228128799) (lf 4228128799)) (lf 846779546229620890) (lf 136903762043033) (lf 140754603065534))) (node (node (node (lf 368657) (lf 3162411) (lf 368657) (lf 368657)) (node (lf 10920940892388331929636) (lf 102266661453876) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 14161584323) (lf 130307497681093)) (node (node (lf 1220629) (lf 3408215) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 139654889193596) (lf 12819226795) (lf 12819226795)) (lf 120410282221763) (lf 129757540335786)) (node (node (lf 119309428007063) (lf 3359103) (lf 119309428007063) (lf 119309428007063)) (lf 101717107957927) (lf 14295916739) (lf 811059)) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (lf 8389107741) (lf 121510733439131) (lf 3293443))) (node (node (node (lf 253969) (lf 3359031) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 126456051843126) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042054213) (lf 13208337187768711561254)) (node (node (lf 117108525670547) (lf 3539297) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 13758980293) (lf 16980484325)) (node (node (lf 102814874558611) (lf 11274616837) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297241) (lf 121510599237781) (lf 141303956054201)) (node (node (lf 2886000675) (lf 12214255633) (lf 2886000675) (lf 2886000675)) (lf 4228341815) (lf 1135028616763703500) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 1597587) (lf 1597587)) (node (lf 1026915284316102788) (lf 17046683665) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200551833775) (lf 23622975520)) (node (node (lf 139273) (lf 3178821) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 17046683720) (lf 4094009381) (lf 4094009381)) (lf 47834057990211) (lf 66527500738633)) (node (node (lf 84023517546408279781031942) (lf 3244399) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387141674136125476) (lf 16040730831) (lf 17114718383)) (node (node (lf 12684861595) (lf 16643981317) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 122610110881991) (lf 139104060407996))) (node (node (node (lf 1122439) (lf 3195173) (lf 1122439) (lf 1122439)) (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (lf 175925887369248) (lf 59930162520133)) (node (node (lf 3422773267) (lf 3342667) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 44535120453641) (lf 16040960203)) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 5839167571) (lf 15906709713)) (node (node (lf 10551816850933027127318) (lf 12214255623) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 4094124077) (lf 136354006220952) (lf 141304359002361))) (node (node (node (lf 630829) (lf 3309867) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 119858847760436) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 130307497435301)) (node (node (lf 29139004497941) (lf 3539287) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 13893198019) (lf 68726792429613)) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841239) (lf 14430134419) (lf 1859763)) (node (node (lf 2214830105) (lf 16643981319) (lf 2214830105) (lf 2214830105)) (lf 103916399665309) (lf 999920078253867210) (lf 3449251))) (node (node (node (lf 647175) (lf 3506487) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 12482838586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926681115943859833552900) (lf 131407277777095)) (node (node (lf 117110136316053) (lf 3424613) (lf 117110136316053) (lf 117110136316053)) (lf 3691405347) (lf 14832771277) (lf 16980484269)) (node (node (lf 120407194820755) (lf 12214255621) (lf 120407194820755) (lf 120407194820755)) (lf 136901614182553) (lf 8117540287063797563540) (lf 140754200232120)) (node (node (lf 87650737709102135901454371) (lf 589841) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228309039) (lf 1135028616360984732) (lf 3326221))))) (node (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 14362484822) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 140202699612319)) (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (node (lf 11745468587) (lf 126456320278586) (lf 11745468587) (lf 11745468587)) (lf 954875284410613892) (lf 8781695141208057757862)) (node (node (lf 7822230220957885309060) (lf 3408231) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550840499) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 981886983952629915) (lf 1089608) (lf 981886983952629915) (lf 981886983952629915)) (lf 1116994424494424216) (lf 1761367) (lf 208915598770236))) (node (node (node (lf 303109) (lf 3424537) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 102264782405656) (lf 30239724216359) (lf 30239724216359)) (lf 1144019321196232862) (lf 6778806307)) (node (node (lf 1319057) (lf 3342663) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 136353669906516) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 15638257893)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447603) (lf 16040714439) (lf 17114718383)) (node (node (lf 12684861589) (lf 17046741118) (lf 12684861589) (lf 12684861589)) (lf 105015911276715) (lf 999917878962176198) (lf 210015244632126))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 119858042454056) (lf 1384489) (lf 1384489)) (lf 5033746499) (lf 13134568226422340206660)) (node (node (lf 14161191059) (lf 3375445) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 12101532530700077023240) (lf 16040878283)) (node (node (lf 1261021641035644936) (lf 3375485) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638307581975) (lf 5839151171) (lf 1153052362330144976)) (node (node (lf 10671579287) (lf 1105992) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 190221619118106) (lf 3162371))) (node (node (node (lf 1286277) (lf 3309873) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 139650057355316) (lf 128104447402121) (lf 128104447402121)) (lf 46734143692867) (lf 1062977070777794724)) (node (node (lf 83418980732527781374738436) (lf 3318163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11215841098488869093392) (lf 5436448843) (lf 1941709)) (node (node (lf 50031738740763) (lf 1089543) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 186922681647172) (lf 25233924200)) (node (node (lf 88521290514576) (lf 17046757502) (lf 88521290514576) (lf 88521290514576)) (lf 139100905971869) (lf 121510733455565) (lf 3178761)))) (node (node (node (node (lf 548883) (lf 3178773) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 15302008932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 1004422578034032798)) (node (node (lf 1433735) (lf 3408193) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 14227767368) (lf 1417261) (lf 1417261)) (lf 1026937276964839556) (lf 1908841)) (node (node (lf 30238650343447) (lf 3539303) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 7449747535) (lf 2089199)) (node (node (lf 1946378261) (lf 14362386518) (lf 1946378261) (lf 1946378261)) (lf 94902964506261946789871642) (lf 188022327492630) (lf 141304224653533))) (node (node (node (lf 1351813) (lf 3162395) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 119856968712216) (lf 56628540137507) (lf 56628540137507)) (lf 4228259873) (lf 15504023779)) (node (node (lf 1543675923) (lf 3457353) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 963883583311200390) (lf 15638257833)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447589) (lf 5436465229) (lf 17248936173)) (node (node (lf 1302559) (lf 1187975) (lf 1302559) (lf 1302559)) (lf 855787295844221098) (lf 999917328870719638) (lf 141304358756543))) (node (node (node (lf 684626317392527492) (lf 3424553) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786663433) (lf 138549740404776) (lf 26940786663433) (lf 26940786663433)) (lf 97322144410151951708749891) (lf 13134568226422339960868)) (node (node (lf 12013756563) (lf 3490133) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 1486230763086635074) (lf 130857723248842)) (node (node (lf 119307280507029) (lf 3473789) (lf 119307280507029) (lf 119307280507029)) (lf 1396146124410372118) (lf 102157552558725185994768402) (lf 1153052362061512880)) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 122610379350219) (lf 3227907))) (node (node (node (lf 1679517) (lf 3473717) (lf 1679517) (lf 1679517)) (node (lf 128104447385737) (lf 117659958689846) (lf 128104447385737) (lf 128104447385737)) (lf 55531042021443) (lf 61029808136231)) (node (node (lf 99516071190675) (lf 3473761) (lf 99516071190675) (lf 99516071190675)) (lf 797232803100295312) (lf 7315529805) (lf 15906676909)) (node (node (lf 87421711769747) (lf 1187973) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297269) (lf 186922681532436) (lf 25233924200)) (node (node (lf 2885984291) (lf 11275477032) (lf 2885984291) (lf 2885984291)) (lf 1135011022429847708) (lf 139103053766813) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 16644186232) (lf 125906229469349) (lf 125906229469349)) (lf 140200551866551) (lf 2883664)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 15435874376) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 47832447049751) (lf 3309933) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834773) (lf 14027448523) (lf 16040911055)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 122610110882003) (lf 140754468831452))) (node (node (node (lf 188423) (lf 3408159) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 138548666662936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 175926021685280) (lf 15504007363)) (node (node (lf 1812127763) (lf 3195211) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 44535120453701) (lf 136904835899561)) (node (node (lf 7896026202252887867526) (lf 3408249) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846777897163571364) (lf 14027448525) (lf 16040927409)) (node (node (lf 2080595991) (lf 11275395112) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 136903762026649) (lf 140754602934462))) (node (node (node (lf 630801) (lf 3195179) (lf 630801) (lf 630801)) (node (lf 10920940888539839889416) (lf 12080185396) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 15235326147) (lf 125909316706469)) (node (node (lf 29138736029715) (lf 3424599) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 13758980291) (lf 130857051963562)) (node (node (lf 6789122479188201341064) (lf 3383707) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 14295916691) (lf 679987)) (node (node (lf 2214846489) (lf 15301927012) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 121510733373595) (lf 3326211))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 136351656640566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042086981) (lf 13208364209916567142438)) (node (node (lf 117110136283283) (lf 3309923) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 14832738507) (lf 15906676941)) (node (node (lf 120407060603027) (lf 11275378728) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 119311307415701) (lf 136904835801273)) (node (node (lf 3422871587) (lf 12215001142) (lf 3422871587) (lf 3422871587)) (lf 4228341807) (lf 995415378645057692) (lf 3244301)))) (node (node (node (node (lf 106662426886276) (lf 3227927) (lf 106662426886276) (lf 106662426886276)) (node (lf 1026919682631049348) (lf 17046839422) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551833759) (lf 23622975520)) (node (node (lf 270353) (lf 3227973) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 117661971955796) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 66527500738601)) (node (node (lf 87421443301523) (lf 3285391) (lf 87421443301523) (lf 87421443301523)) (lf 1387141674136125460) (lf 13893198023) (lf 17114718439)) (node (node (lf 14832345243) (lf 16644087928) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 122610110881943) (lf 2089087))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 102265856147496) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 59930162520101)) (node (node (lf 82814444134824463330082835) (lf 3178833) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 57729796874309) (lf 16040960171)) (node (node (lf 18143619768341) (lf 3506553) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 6107603027) (lf 17248919761)) (node (node (lf 10805829787) (lf 12214919222) (lf 10805829787) (lf 10805829787)) (lf 4094124061) (lf 136354006204568) (lf 17249067261))) (node (node (node (lf 9887797121271134814212) (lf 3178801) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 125356405981236) (lf 101716168335525) (lf 101716168335525)) (lf 14161633475) (lf 1062977070778040516)) (node (node (lf 46731190542357) (lf 3359067) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 14698537163) (lf 1639370194458083372)) (node (node (lf 7969822190145161576584) (lf 3506559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 14698569923) (lf 1728691)) (node (node (lf 2214830105) (lf 16644104312) (lf 2214830105) (lf 2214830105)) (lf 139100906021045) (lf 999920078253867162) (lf 3482023))) (node (node (node (lf 385055) (lf 3522871) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (lf 117111747289283) (lf 131407143526599)) (node (node (lf 117110136348821) (lf 3457381) (lf 117110136348821) (lf 117110136348821)) (lf 3691405331) (lf 15906513101) (lf 139104127590605)) (node (node (lf 120409073901723) (lf 12214902838) (lf 120409073901723) (lf 120409073901723)) (lf 833265998702641304) (lf 990910679573217428) (lf 136904768684216)) (node (node (lf 1351717) (lf 1187912) (lf 1351717) (lf 1351717)) (lf 4228309023) (lf 122610245099727) (lf 3162383))))) (node (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 14630469649) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 140202699579599)) (node (node (lf 1433745) (lf 3277119) (lf 1433745) (lf 1433745)) (node (lf 12550774955) (lf 136351925076026) (lf 12550774955) (lf 12550774955)) (lf 1026932878448541828) (lf 1044962122311188646)) (node (node (lf 1237015) (lf 3424615) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 1695823) (lf 1648378493358686254)) (node (node (lf 981886983818403986) (lf 14227767301) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 47834326425623) (lf 25502392380))) (node (node (node (lf 565253) (lf 3473689) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 10201137176) (lf 56628003282983) (lf 56628003282983)) (lf 1144019320927797406) (lf 6913024067)) (node (node (lf 1450129) (lf 3375433) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 138552693194836) (lf 15906218155) (lf 15906218155)) (lf 127007486173379) (lf 136904835916005)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740197) (lf 16040845519) (lf 140203773452495)) (node (node (lf 14832345237) (lf 139271) (lf 14832345237) (lf 14832345237)) (lf 105015911276699) (lf 999917878962176150) (lf 210015244632126))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 5570617411) (lf 13134568226422340206628)) (node (node (lf 10403111059) (lf 3391829) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 12101532530700077006856) (lf 16040878251)) (node (node (lf 1261025489527685128) (lf 3391869) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 11437260579116744491030) (lf 5839151123) (lf 1153052362330144944)) (node (node (lf 12819095707) (lf 14227767303) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 1558295504352788506) (lf 3187075))) (node (node (node (lf 1417349) (lf 3375413) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 102266795671606) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715075) (lf 1892455)) (node (node (lf 83418980840616371454885892) (lf 3375457) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702701) (lf 5167996997) (lf 1941677)) (node (node (lf 50031738707987) (lf 1106053) (lf 50031738707987) (lf 50031738707987)) (lf 855784546461073558) (lf 186922681647124) (lf 3080313)) (node (node (lf 88521290481808) (lf 10200743953) (lf 88521290481808) (lf 88521290481808)) (lf 851282596235411612) (lf 139103053766869) (lf 3211529)))) (node (node (node (node (lf 548899) (lf 3195157) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251522628260181950494) (lf 1144036915530088606)) (node (node (lf 1695879) (lf 3440961) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 14362001480) (lf 3288703019) (lf 3288703019)) (lf 1630279) (lf 66527500755045)) (node (node (lf 47830836387863) (lf 3309929) (lf 47830836387863) (lf 47830836387863)) (lf 837769598330101906) (lf 5302214727) (lf 1958095)) (node (node (lf 4093878299) (lf 14630469637) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051498) (lf 1540278906820018198) (lf 141304224653501))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 125354526933016) (lf 56628540203047) (lf 56628540203047)) (lf 4094042145) (lf 1876195)) (node (node (lf 1812111379) (lf 3490121) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 1035941177349128326) (lf 136904835915945)) (node (node (lf 118209782210711) (lf 3539315) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447573) (lf 5436465225) (lf 16040960177)) (node (node (lf 2214846491) (lf 10200743943) (lf 2214846491) (lf 2214846491)) (lf 855787295844221082) (lf 136903762043093) (lf 140203773386943))) (node (node (node (lf 756683911430455428) (lf 3457321) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128487) (lf 139649252048936) (lf 57727649128487) (lf 57727649128487)) (lf 13356277955) (lf 130307766132963)) (node (node (lf 14161240211) (lf 3539285) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 138555109113976) (lf 16040468655) (lf 16040468655)) (lf 1486237360290627659) (lf 130857723248810)) (node (node (lf 119307817394327) (lf 3506557) (lf 119307817394327) (lf 119307817394327)) (lf 1396149973036613654) (lf 14430150867) (lf 1153051262549885104)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 8389107765) (lf 122610379350171) (lf 3260675))) (node (node (node (lf 1679533) (lf 3506485) (lf 1679533) (lf 1679533)) (node (lf 128105521160329) (lf 119858981978166) (lf 128105521160329) (lf 128105521160329)) (lf 46734412161093) (lf 13208364209916567371846)) (node (node (lf 117108257235091) (lf 3490145) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 7315497029) (lf 16980484301)) (node (node (lf 102815008792731) (lf 10200743941) (lf 102815008792731) (lf 102815008792731)) (lf 101717107875993) (lf 119311307530437) (lf 141303956185305)) (node (node (lf 3422855203) (lf 12080021521) (lf 3422855203) (lf 3422855203)) (lf 1135011022027194524) (lf 139103053717709) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 16912449553) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 2883616)) (node (node (lf 927837191354318982) (lf 3391811) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 16643981384) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 84022336846697872777953286) (lf 3342701) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 29140480991253) (lf 14027448519) (lf 16040911023)) (node (node (lf 10805813403) (lf 15435874309) (lf 10805813403) (lf 10805813403)) (lf 11584834533905444192282) (lf 119311441748167) (lf 140754468831420))) (node (node (node (lf 319495) (lf 3359011) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 139648178307096) (lf 100617059377319) (lf 100617059377319)) (lf 1441185969645944864) (lf 1859779)) (node (node (lf 3422740499) (lf 3244363) (lf 3422740499) (lf 3422740499)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 40136939708425) (lf 16712016041)) (node (node (lf 7896026205551489900678) (lf 3424633) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163571348) (lf 114912791199888) (lf 17248936113)) (node (node (lf 4228112411) (lf 12080021511) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 136354006221012) (lf 1153061708313116862))) (node (node (node (lf 368669) (lf 3244331) (lf 368669) (lf 368669)) (node (lf 10920940892388331929608) (lf 116560312827956) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 13624729795) (lf 130307766132933)) (node (node (lf 46730922074131) (lf 3473751) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 14698520779) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 3408255) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 14698602707) (lf 203416228479026)) (node (node (lf 2214846489) (lf 15435874311) (lf 2214846489) (lf 2214846489)) (lf 68723570810909) (lf 122610245066955) (lf 3350935))) (node (node (node (lf 647185) (lf 3424567) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 138550679928886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 97926090784102505085681668) (lf 128108608643271)) (node (node (lf 99516339658901) (lf 3375461) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 15906480331) (lf 15906676909)) (node (node (lf 120409073885339) (lf 12080021509) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 121510330671253) (lf 140754200363224)) (node (node (lf 6644097059) (lf 12482723857) (lf 6644097059) (lf 6644097059)) (lf 4228341791) (lf 1135028616763703452) (lf 3260685)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 92369177608216) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 1859683)) (node (node (lf 401425) (lf 3342661) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 119860995244116) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 57731139051561)) (node (node (lf 100615582834835) (lf 3309935) (lf 100615582834835) (lf 100615582834835)) (lf 1387137825643986964) (lf 14966972619) (lf 16040911055)) (node (node (lf 10805813397) (lf 16912449541) (lf 10805813397) (lf 10805813397)) (lf 103916399648939) (lf 119311441649815) (lf 25636626542))) (node (node (node (lf 1368199) (lf 3162407) (lf 1368199) (lf 1368199)) (node (lf 819750800968704134) (lf 11274879016) (lf 819750800968704134) (lf 819750800968704134)) (lf 4765294659) (lf 55531981545509)) (node (node (lf 10134659219) (lf 3211601) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 44535120437257) (lf 15906660555)) (node (node (lf 13745439023113) (lf 3539321) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 5704933443) (lf 17248919729)) (node (node (lf 10805829783) (lf 12482723847) (lf 10805829783) (lf 10805829783)) (lf 8389107771) (lf 1794139) (lf 17249067257))) (node (node (node (lf 1286289) (lf 3211569) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 126455917625396) (lf 128104447402149) (lf 128104447402149)) (lf 15235375299) (lf 1062977070778040484)) (node (node (lf 46732801155093) (lf 3391835) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 14698504387) (lf 1639378441399271468)) (node (node (lf 7969822190145161560200) (lf 3539327) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530086) (lf 14698569875) (lf 15168323762)) (node (node (lf 270365) (lf 16912449543) (lf 270365) (lf 270365)) (lf 139100906021037) (lf 999920078253801626) (lf 3514795))) (node (node (node (lf 647199) (lf 3359035) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 117660227125306) (lf 32438747504683) (lf 32438747504683)) (lf 125907840311491) (lf 127008828350631)) (node (node (lf 6641530511650192507012) (lf 3506533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 14832738501) (lf 139104127590573)) (node (node (lf 120409073868947) (lf 12482723845) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628740264) (lf 972894631594852500) (lf 1153058409375531192)) (node (node (lf 29139809902627) (lf 14227767313) (lf 29139809902627) (lf 29139809902627)) (lf 8523341879) (lf 140202699612375) (lf 3211535))))) (node (node (node (node (node (lf 548871) (lf 3424531) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 14630920282) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 140202699579551)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 12550791339) (lf 138550948364346) (lf 12550791339) (lf 12550791339)) (lf 1026937276495052932) (lf 1071984270166769830)) (node (node (lf 30238247673875) (lf 3457383) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 5436465227) (lf 1648386740299874350)) (node (node (lf 1286173) (lf 14228168788) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 188022327492678) (lf 208915598770236))) (node (node (node (lf 1122437) (lf 3490073) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 116558433779736) (lf 56628540153895) (lf 56628540153895)) (lf 4228358193) (lf 6913024035)) (node (node (lf 1712273) (lf 3408201) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 139652204838996) (lf 11879686309) (lf 11879686309)) (lf 127008023044291) (lf 128108608659625)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 8781650092566125297862) (lf 140203773452463)) (node (node (lf 14832607389) (lf 1187847) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 972895731106496662) (lf 141304358887647))) (node (node (node (lf 79791760533807327459983364) (lf 3375401) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 126455112319016) (lf 22542605918217) (lf 22542605918217)) (lf 6644359235) (lf 13134550210374361710628)) (node (node (lf 12013723795) (lf 3424597) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 16040681643)) (node (node (lf 1261025489527668744) (lf 3416479) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711974) (lf 6107586627) (lf 1071986469257216176)) (node (node (lf 14966579355) (lf 14228185172) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 1558295504352788506) (lf 3195139))) (node (node (node (lf 1679493) (lf 3391797) (lf 1679493) (lf 1679493)) (node (lf 128104984289445) (lf 12214403126) (lf 128104984289445) (lf 128104984289445)) (lf 46734412128323) (lf 61029942616135)) (node (node (lf 83418980840616371656237060) (lf 3408225) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 11879702697) (lf 7315497035) (lf 16980484325)) (node (node (lf 10404224882845128286226) (lf 1187845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 1531270608053633044) (lf 25233924200)) (node (node (lf 88521156264080) (lf 10201735192) (lf 88521156264080) (lf 88521156264080)) (lf 1135011022429913260) (lf 121510733455517) (lf 3227913)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227925) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 15436226662) (lf 99517413531813) (lf 99517413531813)) (lf 105015911309487) (lf 1144036915530023070)) (node (node (lf 1433759) (lf 3506497) (lf 1433759) (lf 1433759)) (node (lf 3020251173) (lf 14630469704) (lf 3020251173) (lf 3020251173)) (lf 47833655337027) (lf 57731273498697)) (node (node (lf 47832447000599) (lf 3178861) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 7449731147) (lf 1958063)) (node (node (lf 2214830101) (lf 14630821978) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051482) (lf 188022327394326) (lf 141304224522429))) (node (node (node (lf 1105927) (lf 3244315) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 126454038577176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441185969645944864) (lf 15369789635)) (node (node (lf 3422724115) (lf 3539273) (lf 3422724115) (lf 3422724115)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 1035945575395639430) (lf 16712016101)) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101716973625493) (lf 5436448841) (lf 17248936169)) (node (node (lf 2214846487) (lf 10201653272) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 119311441764505) (lf 140754603065566))) (node (node (node (lf 237585) (lf 3522857) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 100067638165556) (lf 57727649128485) (lf 57727649128485)) (lf 13624713411) (lf 128108474425541)) (node (node (lf 7748434236364146507923) (lf 3359063) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 139654620758136) (lf 11745452199) (lf 11745452199)) (lf 13893214411) (lf 130857723052202)) (node (node (lf 119307280507017) (lf 3539325) (lf 119307280507017) (lf 119307280507017)) (lf 105015777091763) (lf 14698586323) (lf 811091)) (node (node (lf 8191210140627843104918) (lf 14630838362) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8389107757) (lf 121510733439179) (lf 3285391))) (node (node (node (lf 918828892453732484) (lf 3522869) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 125356540198966) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505183301) (lf 13208364209916567371814)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (lf 3691421747) (lf 14027432139) (lf 16980484269)) (node (node (lf 120407194837147) (lf 10201636888) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297257) (lf 121510599237829) (lf 141303956185273)) (node (node (lf 6644080675) (lf 12080783412) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 139103053717661) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3162391) (lf 1597575) (lf 1597575)) (node (lf 810742502202318980) (lf 16912621692) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551866527) (lf 23622975520)) (node (node (lf 1187857) (lf 3490115) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 16912449608) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 84023517438318590189256710) (lf 3162479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 33538661720085) (lf 14966989007) (lf 17114718415)) (node (node (lf 10537361557) (lf 15436128358) (lf 10537361557) (lf 10537361557)) (lf 105016045559987) (lf 119311441748119) (lf 140754468700348))) (node (node (node (lf 581639) (lf 3178789) (lf 581639) (lf 581639)) (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 175926021586976) (lf 1876069)) (node (node (lf 5570224147) (lf 3260747) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (lf 57729796874311) (lf 1117020816129425576)) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 828761849185206420) (lf 1728595) (lf 17248919785)) (node (node (lf 4228112407) (lf 12080701492) (lf 4228112407) (lf 4228112407)) (lf 4094124085) (lf 119311374647448) (lf 140203706269886))) (node (node (node (lf 630813) (lf 3260715) (lf 630813) (lf 630813)) (node (lf 10920940892388331913224) (lf 117659824472116) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14161600707) (lf 128108474179749)) (node (node (lf 46732801122323) (lf 3490135) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 120410416439491) (lf 68726792429645)) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 14430134467) (lf 1859795)) (node (node (lf 270367) (lf 15436144742) (lf 270367) (lf 270367)) (lf 103916399665325) (lf 122610245001371) (lf 3416479))) (node (node (node (lf 385031) (lf 3473719) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 139650191573046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97926681079912863791333380) (lf 128108608643239)) (node (node (lf 117108525703317) (lf 3391845) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 14027432133) (lf 16980484301)) (node (node (lf 102815008776339) (lf 12080685108) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 990910679573217476) (lf 140754200363192)) (node (node (lf 6644129827) (lf 12483436602) (lf 6644129827) (lf 6644129827)) (lf 8523341883) (lf 1135028616763637916) (lf 3293453)))) (node (node (node (node (lf 73733) (lf 3375385) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 98966247473176) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196298414) (lf 6913040483)) (node (node (lf 663569) (lf 3162439) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 66527500509225)) (node (node (lf 118207768879251) (lf 3342703) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 16040714443) (lf 16040911023)) (node (node (lf 12684894365) (lf 16912523388) (lf 12684894365) (lf 12684894365)) (lf 103916399648923) (lf 122609976631447) (lf 210015244632126))) (node (node (node (lf 1630343) (lf 3211559) (lf 1630343) (lf 1630343)) (node (lf 1035923583082487942) (lf 116559507521576) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5033730115) (lf 59930430971941)) (node (node (lf 10403094675) (lf 3342673) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (lf 12101532530700077023300) (lf 15906660523)) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (lf 34638307680279) (lf 5704933395) (lf 17248886993)) (node (node (lf 12819112095) (lf 12483354682) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 190221619183690) (lf 17249050873))) (node (node (node (lf 1417361) (lf 3244337) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 136351522422836) (lf 101716705222823) (lf 101716705222823)) (lf 8338874188302428700867) (lf 1044961022799544484)) (node (node (lf 46732801187861) (lf 3440987) (lf 46732801187861) (lf 46732801187861)) (lf 3288719401) (lf 981897982156300482) (lf 1941733)) (node (node (lf 1269787) (lf 57349) (lf 1269787) (lf 1269787)) (lf 855785096552530070) (lf 1744981) (lf 2039929)) (node (node (lf 270361) (lf 16912539772) (lf 270361) (lf 270361)) (lf 139100906021021) (lf 990912328639266970) (lf 3547567))) (node (node (node (lf 647215) (lf 3391803) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 119859250413626) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 125908377182403) (lf 1071984270166999238)) (node (node (lf 7822122132367603810436) (lf 3539301) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 15906480325) (lf 1957999)) (node (node (lf 837756402579759250) (lf 12483338298) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628740248) (lf 990909030104334484) (lf 2072701)) (node (node (lf 55528088969251) (lf 14228267092) (lf 55528088969251) (lf 55528088969251)) (lf 8523341871) (lf 122610245099679) (lf 3244303))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c764a988ce909b30b4627896d06ee041458e87770ef216cc4c28c0f118a23243eb87db192e21344bc4b1d98ca30b458e810519821e844a887e111ea32f258ecc65189e25b41bb810519821dec2d98985181e2c743d04c239846094a660c3ef07fa30344bc4c658f7a2682616c989189e25b41bb85b10ef60414616897916fe08746324cbf96ee23d2632c68b0046007c35a8c6512e132f634586a90d5e32ee65d8994985b1ad44b8868b0046007c6168c658d521abc129899518ca264265dcba1132132e610e8672996f084c358865c996b1b843c94cb3892e19b2658c62d0d9932be2a7875c995b153c655c62d0eb92f6e011802105de2f6a654c2130d62329e3168c158dbe1972402c025004215aa3eac0810faa2012426c84d11563052652c3ef0f41328e1e1838e994315042e04c9f8eb21b3264ec17d0bc1315662a856a993723144a388e699331d4c2b34c979092008c00f868b185a094c35a8970992b11342564c9385de0c72648c36b0ef5323e3eb88c50ad532360ef814699170f6c3cc4c6598ca2e82644c17d0765321e379806e990b24f4129884f8fbe213a641c6df0e8d3206380879c909724dc4254c7f8f422ecc47a4c7d864231ee63b878498f32f2c5b94ba1804a008c5d04c7795c221a263ac307075931ce57088c698e3187c3364c6f892e31b630f867098d7303c4c24c6984721a0260ac0250046007c5bf836b043a1ddc3458253182a2602633c30708260eb2632c8f71091318e3028c618e4a1eba62fc239179d317630a879d18b72ecc4724c59987a20825efc7b117be1eca627c1df189d315e16a809498ab231c30d8c538fb223a2628c8cb0f0a1f744a64b1d963a2542627c021003e051c626c8230fb2312e474861498931aa43ba4c4786d61de2622cc3d1115310e41387dd12761d92620c619187f142c3ce4c3d928e219a61dc6930ecd23de4a388f698732be44234c3791de209a61ac87112a62222619c7d9126920ae49f882a98630ed42194c2f926a24dc4464c2d8d521ad44ca822712e130ae0e6842498530ff43d04c2786060eb2612c9411059308e11386a91329308660d8864983f1d945da87a0983b161c288879c98371f8460cc9510f41305e1ed83ac981f00940108c0e982b13044b8849704722652609c7210f5d3046240806e981f14e42b34c0d86020dac1af4c0b877a1e12604c7db1099301e2fd8c0589b61782601c47b0aed300637e806e97ff1c443d84bfd8ece2fee3c28bf992662fde4a3894497eb1f5c4a2878497e716b43bd4bf18b5a1de25c1c02500422e0a5f7c5ad17db15342d34b8d971a094a5cfcb9f10992fae2ff85aa97d321c45f3c7e117cb24c43b24be38e161eba5f0c4dd0bc121be3ef886e97bf181c38c809497bb2f5c4624bdb863a2f664338bd78fae2f56499876497a72ed43b24bd18ece24cc4a3886706392f3e180836706c12f363ee88ca9797159c5e4c8fb124223225e3c31d178b232c5e1c8ef10d92f064538bbf928e23125dec3750ef52eee1e6813a97732ce44354bb78a0217da5c7cb8f09812ed64988bb392a625425d6c61f17592ec63368baf96ee24c25d6c02500462eae3238ba996ae1d9a5d3c75906652e962fe85aa8f9f1f3c0b44ba3892a19b25d0c61f0c8d2e7e490893890a31f14428827e973b258400e8b9b8612006a420c92f10812e66384868090fb1f8443e4b978fc224c43b34b9585e22e4e011802106392e365c6884c97231a943ba48ad8fba22b25c7c8ab171b1f6c49c876697171b9c3ca4b8991a624dc4ab48a1925e22825c3c541170b12742c34b838a76159a5c0c7110e952d563b3885796aa219a3e7c8310f9e215c13f4b7f86020dac1b04b7d9062246c42b4b7b85e20f0c18c4b7985de089c18e867110ca2dde4a9890096eb13f40374b7388e2191a5b8c61f0c892dbe0d385f709e614043684b6189e62d825b6c54d0b5a169209dc2ef12a2255c3f087d910ca222443a831b086604ec1a44b6b8cbe197427f86f500dd2da632f865d09fe120a5b2c52316c92d9e38486d296cb0b6404a4b638f7a1eba5b0c4f50f252d7e3ad839f0bb52d7620b841501292d6e38b8b598f761eba5abc8f716ab251c4994b53822604445744b5190ee2d3e4908906969b03442b24b4b86322d260fd8660968f031c3ae4b45882e181c3db4b438aa61d725a0c0d106392cfe0d383ac967b0eb40e685da967705f42ed4b398fb623ea59bc10f06912cd623885629667089c1a34b31821e0374597c58b0aca2cb658e88ce965714043654b2987461d72593c6310eb92c9638587b096471f1c0074b218fae23142b24b1f81ae159258ec7e111852c6e330865b0d66085a58cc7e1119e161a57fc00f04122bfa58bc5e900dd2c561ef8af496270c2c00d4b118d9a1b4c15884f500dd2c3e3fe8b0d80b61fc63e487f096171f1406b8b098f86003a583c63509ba1b42582c63500352c0e06f8b01801e2bfe02d87c3127e1fba57ec34715f724c457cc95310e12bde3fd893f11752bd637786ed00dd2bce26d86010bb12bc63ac8ad695df100c3cf4aed879a1e0a575c4d708bd2ba6115822d15cf003c04087c712821ff2572c7fd01012b8e3c08ae18fb2252256fc92312a624c256ec453089e1b2a56dc48d0ce12b6609285a695af08e43424ad581f215f2569c029017e065c0bf808300dd) (ReplayFast.packedGroup 6 0x294370874c9bbb2f742b24ddb91b6248c4a885bf0eaa1e74263861d0dfe1b2a6ecc6310d95375637087949b9f1f844a88c288c9b018402e85f882a3021c041861100c201742fc8083010e182c2e5864d02a216d44ff87b91b9e1ee43bb8a030d5e282c6ea871b1baf37345074dd58eb2021402f87b10da60e8c1444dcf8eb227fc501808513561dcc2db8ccf06e20de44fd8dad047a373c5058dd38de219726e7c5391b9611c450785630d0a230c58cc48d163136b602f896b042d231646b88ef10f105466d68083010e182c2e681510c991f6e4688947124905463ae88c514261ee4593861d13fe280c29c89ab12d6283c6e7862f003627ec2db84970b0e233c46a87e10fb6230c4838d8901a2033c0a8811d0eee27cc34586b30ce2374611389ea9b9f283c4ff8a03141637364fd8dcb8a72125c6e4c4710b0e2cb42b148c593fe280c3b28539135625ac49889330fc21f5c46788c50b16362408280d1019e2c126d2c301165f18ac3ae464d93fe280c3268a13165e028c0508dc713ce05540688da49b8f077c6e2c7650c2a314e62989348c9b021c041806100ba193430887b90bf1193632687789b870ed43c24c2d985a36226e0c207064119365978dad13fe280c29c80870106018402e86110bf21ee432689ef188e0ddc4f989e71b7f043c0ef8dbd8b1636ee46787e10fbb239430a464d8eea27fc05180a100ba25ac1878db913ce05541b8837901a2040406089f313d636243ae82ef11961f74436831d0636081c1da8a0b0c9a1e526dcc0dd1b1236de46287d711ce36c60ef8614965f280c4ff80870106018402e81050c2217e46db8a130f722cbc4f78db113ce03746c488c503be1f5c41081409b6f280c0828db38a72162c5f3cbe7119d36c64f780a3014201744b58db1023a0dc4080815c9b6304144ff8a030a72028c0508083135627cc09b82ef017a05741bc89eb1b5e21e43ee88d70b1536be1a58349044e0fbc1fe8a0f17fe286a597c0a30142020c4d58b2f1b5e284c623813506ee05726d7c105140614e405180a1010626ac2c588cf0fc2230c49885631b5e04d40ae83731b6136be6d783051b6627ec2388a0b066e084c6d489ea9b6b1a2c3b34db386ce36c63b389eb0d3e27ea6d7c0a30142020c4d58131026e0da40ae4b2f820a280c0688539165d36b6030805d0b9217ca6d5cb1d126136a634f87669b4f235c08783f105ee1f7443c83489b4b2f746c44da38106017406681809b43043c2c54d9f8fc20414467858a9b3b029c052870b1b371b843a44d9987de30344f94d978dfe1d1a6cac3b50631364e29c85629b231bfc3364d8f814a02841b78d169b1b0dbc1b04d8b86ea1dda6c4c5390ac9361e5d4864495bf1d5456f87669b0b1a644fd4d8387ee1e826c0c7bb0f2935fe1fb8d7d83be10ca6bdc7bb0f2535e621987df8fbe22426bbc1df028135d617b834895c32b8447c4d7386d60c041994d71814a02841b782789adf1a343b04d6d892e19c26b5c245086135a623786429acf119424784c09acb150c3e24d63821e35861f883489abf11842bf4d5d844e19c26adc53d0a7e2c026acc3050035355e35487bf0eed35560a28d5390e2254c40f4d518b5a27ec23889fe9a9f0ff41a64d4d87de0d923e3c9410f8d2c8e0ef84388f931f242358b229a970774587cb0f01013526246858c9a8f043c2c64d4585320a4c21c4d43821e0d2a6a0c2ef069134fe0eb83fb086d34f61ba82789a770edc2194d3985e20edc18c4b81814e02943dd8b809a6f1fbc02d4ae395c624d269ac5391a6703742b24b098d3211c432147c58f8a2c22698c4970b0d34be3b080dd12762f342b24d2d81ba0c6a695c4710c862f242b14c078aaa301a694c0810e0a200c471891c9a4f2ee43224d25927e22c21f4c44f09e212221f3c3e900d20f9a691c54f0bb534863cb87951a3f17bc57a4d1d8c3e1c245634d1b8f0a250c3f0895115dd3466063812e9a2f08e413b4d1589f613dc32d4d1396c2137a674c4a919d1344627e84829a1f129c33f86850e2a08f2686c4fd0911342e38a874a9a131c445074d07807600fc2d589ca9a0b2a6434e8ac49a071a2c015802d13061a5c34e899713263406315865e99ff010c0a34cfd956616b45534cfb99f22a4c34e8a4699f31a3c3488a3c99ef15542f085d90b5603142f5817e962f17ac58b4bed8b5e2fb267ac7090cfd33ce5ed897899e323143eb88e70c2933be499876299db255c675cc330ec122ae49088aa99d31c4c33f4ce78daa196a672c44d0aed338e1818b2699c3335c6074cdf8d020fc410e834699bb100c3d04cdb857a10da66ccbbf1265335e46587630fba24ea66ac2ad00dd334e1fe879e99a30ddc3bc4ccf86ee1dda666c6310cfd332610e8360997f2ecc4a14c7d8b621dea635ccbf0ce121364cc8c7d1099308e1da8b8a909b313c4b6884d12ea33244c48c230eee1de463588c90fb623ec65e4c23804600841b8837912f225c4177831d10ce21b43eb87dd1092232c611877518d716cc6354ccb8e162d8a664cc4f12da16c43bc8c4f12da16c44268975004600841b8837912f225c4177831d10ce1f5c42487751847008c00f868b1845331e4a4878098fb266442689750f7e26741e68c7c998b254c47a4c7d8046008463e4cc3879a1e12660c7a1192f2e242c34c65926e234a616cb2d0b0d)) (q (ReplayFast.packedGroup 6 0x233c3d08da3140638062a08d309bb7150449989351262251c49b895311ba255c6ed4da387de020c02e83fd07ee27cc4fb8307075a06046d180c50b49376e6ed85c10f420bb40af83ef07123802738cea9014e02947384eb59d523ad26e8cdd10cdd3ad6042805f12d6021c03086e70c5a1b3436584df089e116c1448b1b1d670c0c3ae4eb196260a22757c3050eb93aa637f870b0e12286c5078ead1d52284a756c6f1014e02943df8eab8d5e1d32754c79d12ae24dc49a8ea78ec23a9634989fa9d4715342d14bc38c56084c353865e9197232c5e1831a9d4311842b14e9f87ee1e7a74ec69908e23a6e66b85629d33251c13d887f07193a5e0878da107fa23141a44e959bfe19fa749c3db17153a4657c88c29d1f0ed43ca4343868619ca746c34916a60d1a3ffc7ff01012ec65d887609cf713942654e798d46196a458c93f1162132a3b4c71b0f5d12de503815100ba01842f985f71cf212dc7408a1a896f16cc50985af140627ec09c8e7b0a8212dc3d081b70f3a0b1437f89a7012e381c3458769126624c44a3895311ba233c2df85c10b0e143405980811002246c40e8c29022912de4ab8951126e254c469893511ca161c3b584b70c253a2e37f8d9a9cf3054473c8a130b5a27ec50185411d0e3a243df80a7014a283c24b858711ae23bc4ad8d9b1bfe286a744c7091c093a1e3dc8be29d0b1bc46c04e8383be186a73cce7914360544740c7bb17c539e64f38db111da23bc4ad8e7d126e24d473c4e7f8d6227aa73ec8e91b6139ee2d785b31406284c2a0858b119e235c4a988ef1262256c73cc79d0dfe36d47034e77919e254c4728db09ceb1bfc3a44e7398b61852738c6f10e9137e60ef8df90c2939be34586931702283a736cbe9069139ae47788ec8faf020c4d580f901e604ba3d4c06100ba17dc73481511356018402e896b0bf2153c3d4875d16260e945f047a99cd21ea40a88b6314261d9402e80610bf224cc3eb89450eb2153c50b8151135625ac582817d0bc21b246e183b09ccb26ac4b586c50d761d747328b129cd3054472a45d18ba205f472f875c9ccf2fe43c44e658eb6137458383a90bc119e632d867908bd397e4d5896b1609395638587b69ca7034418d4e1f814602841bb85b31c9d35ce24681050b1d1f862a08da08fb314dc3ae41519caa285c7298e1f010e020c0a887ab0f7a182c50985cd0eca24cc3eb89450fb2302c4fb8dc3184d1f6650b8cc313dd054672a8a171ca6029c052805f00ba1f844f98e651426395c34586a90d5e1ad45078a0b13d6187c0a88e5f12921f6447c870b0f621d2420986d507d6383432289ef03f635ca0a8c1511caa285c1da83cd13de0dac62383010ae20cd272bc0a7014a395a732ca170e16029c052874b1b6a24cc3eb89451cbe0ef44fb8e6388261ec23f0ce1f1406394c72a8a17014e02943f08a130e161d2c3a48db50daa2b8a3f0c70b0fc1398658e88e48fc3285c05380a50e961d2434586a90d5e1ad436a8a0f141627ac4fd82270c3e125c33889010fc2250c3c04e5f814e029472e878897af2f5c4a24e5d8daa396e38587489cb31f5c4a287809caf1c2c3a54e559c3e054404380830bca182a729ce1f010e020c3084e4b814e02947254d5d8c3e357271bc3cd1c89052604189ab029202f40974e298f0a081c4a7886f0631387e71b8e1f1c52021c041860f0b9a285c728c9f3143602140418425185225443f089430f0a0ed41e683bd13de309c4fb4e4f81f20572722ccbf0f0938de7228e371c9b1d945094e4b8e9a1d2c36a86ff1c931e04723ccbf0f39391670f8e29142e38dc50d80a7014a390e49889330fc21f5c4a889450f3a1e0437f86d51c831f043a44e3f95c61d8a71ec3bd13ed38ee676879c9c6f387c50d8e29142e05442d68e2d13ce38dc3bd8e398d6a27ac4fd804303be185447288e711d21f843eb87d912a2251441187a10f0a05141f783cd020a30344f74e379c3e286c7148a17010e020c02f805d06d60fb44f783cd0f0a250c3f089510f420fbc1fb89f7060e183c2e683ac9c6b077c719c3cd1c6318543c28e2f97ee239a716c0a301420494715c37102b538a60a88087010617943074e2785de0c62712c3b50daa1e52711c3ef0f6136462468d909c2303447084e2181e60ce270fc05d00c217f42fb8e1d8f76367270dc12517d9386621486149c2f0df407c83809c2311842be4e0d840e2dc2662ccc510e10546030805d02a238342fe85f29c1b19340a889ff00c2017450d85f30aaa172c2e68e0d1c21385610386469c23029405386e10e921c2450786ff1c1638443f089510f460fbc1fb83fd13ee27cc183875d1c271b141d94e118d16239447a89310ec2284c35a86af13f627ac50584710c3e185432381df040e279c4f78e0f8b623342706ce0b0d161b84042805f0f1e1cbc3df86cf0d96284c3ac8761051224c41d68c198fc20fbc60c4e0b8dc2029c0528e070dfe1d343df8a131c132f4c3ce4c7593ee31d44f94e07814e02943a5878b0e8d381605380a50f7e380e354874a9c030eb44fb4dff8dfe1e726fec631141d37ee36a86429bf3314c3b04df79b9e23926facdb113cd37ce06e831c9be3187c6f7c2270cdd37b61b889e69bd7255c43ac93710e937a64ab8de7926e24126f2c9ef188e27ca6f1c20706322ee45b94de192b62f342b14ddf814e) (ReplayFast.packedGroup 6 0x12b22e8c8271426219c25b8a030aaa0544042808312d626ac2d285a30ffa1ee43d9877906ae10742e8875d074a3bac58945d1810a219c4138a130ffa1ee425b8a0302a21ecc2aa85a50ef20d5c04187af083a1d642e886c30bc11ff625b8a030aaa05442d185a512d626ac734812b1dca1ff2411c93710453b967728eeb173539a650d88271426219c3df8e689deb3bec4ac4eeb88aa1782734c9f302a212dc5018555104e284c43385a50b460ff43bc87750cf61a2c4f9848d020a020c4d58a0f1cd204bc1bb837913de27ac1778227069221dc49089071d1619ca734c9ab010e0064256486790ce209c5098a0300ba01842d685f890cf219c4f98a17140612dc2aa81510b4a041477589ef1dea39a44fb83f11c2939a625b89f302a2280c2aa85a5020a168c4b589ab162611542f083a51cd2286c77ec3fd1c293bd625b886702a2280c2aa85a50c9a25ac4d58ef5023e1ff277ac5550b4a020c4b589ab00c204bc05e857d0aaa00643ae862d09093bae25b864d104e284c0a88a030aaa16944338085010626ac70f89e7025e34640628eeb14361d742f086c30f6e1ebc3d4c7a908393bae2aa85a5018a27cc77a83ef08063bac4fb4ef58aaa16940628105142e27cc3cd8085010610940ef8eeb13ee0ef417b8433186a0d22775c3b30eba399636485e09c2b0bbc5cb8cc29c0f1d4c2b248679406209c50984b70aaa054402e896b135601842fc85ad16da168c716812b10ce03f42be844d17361ff2433c4b710ce280a6efc6af0ef531d630f86911c2922a649b88a8904f280c4138ef51bbe31d2433c55512d626ac4334c759c0e3bd450d8a17096e15540a880a7014a1d944998935128e24dc4a289570f021e1436a83b50e921bfc3cf83ef181631d44fb8ee51cca0eaa703cef51436285c4f98e070eca029c0528933126a251c49b894512ae1e0436a87490dfe334a738c1910c29381e77a8ddf8ebe1f025cbc94910ea0d22413ca03104e3bd450d84b713e615540a88e070b56041473880850106017c4b589ab1bbe1e3c3c584250eca24d4498893712a6255c438879f06921bfc17b88cf13ee2c1408f8b969bbf286c6ef8e8b0d163b9e771876090f7224c43d4e07896e3bd42aa867b1436381c37f83fd0eca3b8e49a8eb1926e255c3cf4e07941e123425b8e070d161d8449c8921120e3ac43c586f11d1631c45054eb1810a017c4b589ab010e3b9c467c75d0d961b3426e8eb08cf712dc2aa808500be25ac4d584a70cf61d7458986e10e120a243664827896e280c2aa8151104e16ac46784a717361d7433dc6750cf6381a467c4b70aaa05444d58087095a11647754827896e17944ff8a030aaa25ac4d58105025604944f38ee30eca077c49d88ef104e050406e89ef0602233a77dcb4f0cd93be63848e069dc7280c25b855502a204ac041896b13562c147714ef59c3a1c2c0a88a171dea3bde3b08933128e25143d78ec798163b1a77ac0a7014a1a2c7528a0f0e221d1c36f8d8514153bce2f086c907613bc636483b29ddf3bbc1f78e689ddf0ff450d4eed81060174065c0cb02fd3bae22a85e11dca1d72774cb9b0eb93b9e22c84ac973725ac4d58b9a9dcb020c02e8307061205fa771c75d19ef15542d5812b060e33dc26e801a9dc315543ae4edf879a0c6a76ec3010eb93b6e183875c9db31bfc3664ed788e215aa76ac96b135635643ae4ecb85da2c9a763c7a913ed39c61fe89f2972f020c4d5812f1a322e0606283ac919f1d7422c801a90cf0c043fe44b780ba018425b85f28ffb2c143ae44b79ce2282c7658a131d8e12dc0a8896b00c22e5c6d18a1b0ffa280c2a68ea30b4a129c242857d1b0a034471d87610dfe24cc49a8e07128e24dc35588671cfa27ac4f3812501f227cc4f782ef105b081c18e47fd9d96284c7638151172e368c50d8a071ce2282c25b89a70146028404b854117021a2c35589eb1c761d8449989351262251c49b895310ce237447489571cfa233c2df85c10c2a1e844f3858b0a1e02cc0d98189058a041404081550ffa03e44a089ef105a081c69c81669b471eec3b44b819d96284c7638b971ce2282c7038b810dfe286c3ce8957126e24d46c28760972f3b2c5098ec71ce2282c5038a0f0d1a187c6d18e070dfe2e5c501854113f63b3e24b8ddb8b0e19b45d8cb4f11a92e5e7638da31c0e1bfc7658a13141e39c4505861f0d1a12dc0a8854d0b4612345d84901972e24026d1ca0f1b463b3a6dacbb50f39368e7658a131ce2282c3468ec7096e281c0a8878f0f161eec50d8da31406376c6da4da39b463b4e67687a09d9f3b2c5098a0f1ce2282c3468ec71d9e367450d4ed1895a006422c830d0eb93b3e7458e3a9d9b0f6c20e4ecb82a23b2c7668be314353b367638ecb1ce2282c25b8e8b1892283c30f879d12ae254449b8953120a23946ef8dd113e63b343bc4dd18d161ad46e84ecd86e237d2745c0a7014a3a2a448c891112623c430a4ecb8f7e3b1a764c4df0d953b1e02e80610bed3b160aa89e69d87029c05286d50e121d1a738c05d00c239c42fb4ec192663afe4a3894519853af649b89350ec93aee1f7835c9d730c0c6554eb7860e32aa75acc0b19d62522754c93711a6161a63ac3ef07fa0fdc63a4e71896e281c0a88ea91d6a284c738878f1c0e1a8c3dd868b141e27ec50d876b126a24c449b895312ae))) (q (q (ReplayFast.packedGroup 6 0x3d3627e86609e970a6c18c43d587aa1e127a4c2c505860d1a7a3c0d907aa0c6a3fbc05b11c61fda7a2c5410b0d3d0e3a786429e830bbc087834b118a163a79fc7851e7b2fdc4684f3b820a0d2a79cc61f153d1f1e3e3800e8fe3016c3f8885c993f327c1d5489b925e226a79bc2bb05720d1a79ac28707553cce1da8e529e631d4c6d04f2f817e065c0804f2d8c5a1972795c6310d013ca615083aa9e4f1c6c3db4f258456189c3374af78a622bdc0404f2383f60c625c0c30b17013c862fe87b69e3f207c0a24f199e3219b278ec6b30eed248626c845e920f248437f89070ce53c6e2a08a9c9e331d3c2c64f1787660eac0cc8b109e2b1b543664c878dea321a789c0810ff6216a44fc93f113d3c4638d8aa09e1f08e41ae4905926e24143374f0d85ee100c1c74f0b8a9e17943cb8d230bb20ac40cc8b6100dd10860e481cd16d9107e210808f083d3c2634984970ec236ac2c74f07929223a473887849d633ac44824f058956145429187469e07215c18c4f018bde17b40374ef980d601b41f24ecd839a108a5d7c68d0ec62ebc3384e91866e0ccc0d180fe96d32da4695c02d0cbd13ee27d853496bb187c695473996ba1ce401d803d0112022c4db8b7f1b3a3b343708d809b3b1ef45924d9b85ee2fbe1f8834697bf1ad46c547399df236743de8bdf17de0b2c38c87bd1b3a3be474887391b35249649287549dff16b477b4e398966184a683c471151d2fbe6ce8ef9012a181c6654b5d9dfe3be43de8d9d0b060c3c5f785fd0aaa1ecc3d78d0716ba1c6404a841b039238e277fcef91b3a1ef43888da318921aa43d886070b321a1c62bc03d18ad2fbe77c8d9d0f7a1b843858d810f622fbc1cc8b5d0d9e005c6894efb8e3210543d84ef98c0a2d6a77bc54d1a423bbe014802d0af93bb653d8a7914fe2cd629d8b349dd71abc3314c598f261d340d382a907c92fbe1da8d9d0f7a1ebc3d886050c0e2fbc3bb87750b5a16c462c836f083a0b2c748c7450e961bdc29a4c59861e0dec19e84191d22025417889c31366271c4d7804303be03740a38c5906352fbe3de8d9d0f621ebc3028607076a1a2c35486af0d6a1ce4775833d08323a4404a82f1007600fc4eb89c313a626cc30f8de317de271a775c41d0596366a772c2f105de2992768c54d0b5a15ea39cc7390a6a13e43c94d9d8f7a3672748c9bf14ca0254734c41b0c0e1eca6f6c2071bda3832728c9db0129392e0e485aa9c733b442d54e0b8332177a3fdc93f0ff537b65dc83189bcb00a46acc1a315e91f6e3aa87db0b0d245e014802d0afd1ea63d48a0f122e286c6a88a170c9a284c0a887111ded1ea6507891714363544505864d1426054405380a5010a020c345869b13d61c443a587b70c621a0411c87a8928b2f5c3c049179aa2285c3268a131416025c4b38d590ec224cc49a8947126e251447489570f0a1e0430986150f3a1e840c8829d0dae30fc16287ef80b61c143f7893f122d356650b879b0d161f047254d51941635645078d510d163be26a8c5d1096e17944ff85390c9a35445094dd784060f2417983189b5f020408a8801123620726acc5d1096e17943268d591425366617883189793158c5e486469ab3282c4ff868d0a7235464768e9a92a3104c1b248ed88e227ea469ccf70b0d233e082815313cd1ff63dc87ae8c9b12dc32685e513fe3ab450585d10ffa375a326c64d0ba21ff45078151119e16cc4f389fb092e285c6658a1b03be185447488e711da24dc4a388ef11a625144ad858f19861e8461481051b3227ba467c4b70c9a1ff42e88151119e1abc4a88a1b160b1ef43ba495182a212dc2e887fd0c9a233c3578a0f13f6125c05380a50146028436f87470dfe1e74316895712a2196c49b89530aea234c472858f0c2a04140ef8ec4919f285c50588f9141e187c4fd8497119e19b4482893712ae1e746658a1a919f282c46788f9941e1a3c4fd48cf8dfe2d8c50d8a0b141e187c05380a5119e1d1c4fd86d5092e1e044a48943128a24dc4a9894711a624144a888e70b1e19c461487a10c2a041410e89f307de077c6f68362919f1bfc5b18a1b1416153c042805f12d626ac35a89eb160a233c36a87370f0225244a1893712a623e44a88e0d18523792582cb631436153c4b589ab00c22c1431a84850afa03b405f89e71c72394267bc49713f52c4e36f874c8ffb054458987fd16261aa47058a1a990725ac4d58d5896271aa431884b70ba2054402e80610bf2153c3ae8b130c62160c4d58087095633d2589c63109ba178477683a916cd23ee05380a50e12320a463c937118e158a438cc730ac5219e49b88c6904f0ea43ae47fd8f721da233dc93711f1174625b8151010625ac4d58a030aaa209c50988670ba216c433d85ab0ffa1d7467b8d188ffb054425b8a030aaa219c4138a130cf616ac3188a0f0eb2187408285d113f616c44f385e513fe25ac4d58b050c5a04ac05e8a0b13e635443478eef0ffa2dcc0fd887113de0bbc06e83491d2215aa438ca0302a2209c50984b70aaa19ec2d581050ba216c44f3886706720cdc1da878f07b60dd44fb89eb03be10cc17b8c351b5d1ff647a88fb12a6248443888c90ac61d4c1a4467b9356021c33d84590c6212b233dc867096e280c2aa815112d626ac3ae867b0bc23bb41d48b130dc22c1a33dca0310ce26ac04384550cf6) (ReplayFast.packedGroup 6 0x37c06b8fc29f933ee47e3cacf158a26844f08a19149a2a245598fa1154e2af453182070a821d8417889331d362efc61e8897118211cc23585650632170431180ad03163f161df8b0098430fdc61089b29f8706cc0b38507058a3f066128ae49f7f24cc49d8bbf112e230473585650b8216fc31086230c2602b42838ae69f7b22cc2654fbb8a82162a7dcc7651f6f24c47dacbb31b0526ce1db89b29f670bdc1a34fb185061b3a7d7c57d089a169a7d6c6050c0e005a7d5c3f1077a10c27d4c10f0b1d3e9e0e381809f4b010c12b4fa3810e020c3074fa1958a1a6c5264f9f990e01bc24086609f3b3d4c3654f9b812614747ccc6d3054a0a227cbc69b1bf13e56290851d08bd3e4e03380630bee245a7c8c03f0076169a7c7c1cb02693e2e6c18f8a9f1b071c0bf4f8b98522992695c02b1a5535765628a4d1596357453b4f89811e1842306c02b00520cda304c60d012218227c3c08d011218427c2c72f0e6e1b2a7c1c5510c6a1d727c0c1cb02613dfe0e581369efb18cc33f4f7b84320cea7bcc0a100993dde008830c9bdb28ac0878a6c9a1f2eb42fb8576975b15f40d2857696870c145a149bf810e020c305415182a2178c4df49e382560d7a4ddc3051375277e035817e93b700ac014833a93af00fc01e868893a716141a549cf92ca19824e5ca1f06e2293a4e3c20716f5270e5378371145926fe2e585e7054a01ba4ddc0f3136f0cdc19a82ad043126ce17889af840e0c624d5c3f1086126a653383091249267e316854f08fe263e26e845e854b1b2c15286d292cb0a8410b4961986a10c24a9cadd0c5a12047644947840a2dc24a0c6911bd924fe3198d0e926f1a345d6401b9316006a497c987125d24b64bd892c9257267c4954929933624a2493c9a3124d24964c18924924725dc491491b92de246a488c997122123ce4c988f291df25cc47748e392fe238a470c98f11c102564b5809491bb25ac46e48db92d2236a01cc027007100be4b1802e910f0074443404d804e0132025c0270095011e04c8046808b0264022404981320122023c031008d01160188044809300c4024409592ca025200bc0170129005600a80948037272c00d492f938e006a496c9bb003524ae4ef801a9253276c00d492793c6006a492c9c30035248e4db801a923726bc00d491193ae006a479c9d3003523be4d9801a91c726fc00d48e1939e006a46ec9ab0035236e4d4801a8117022c00d40898112006a01fc03f003500f601e801a807300e400d402f805e006a443c96100350236046801a807700ec00d405b910e016a007c887001d211644388448fdb221c3f64815910e2052040c8e301011f4647187d08fd7238c3f5481391c6204a3fac91b0fe91f4e48d87d28f9b246c3e648b7923622da430c91b10c11fa648d87e88a9724bc2a547cb925e1f2a41dc92f1075206e497881a901f24bc40747e7925e1f9a46bc941122122ce4a088b290a725044294839928220e2406c941101920f649f883c902f24fc40b4809926e202205dc937017523064a389248897251c2254897928e237243fc94710fd201e4a9880683f3254c0fc489392a6236a441c893110520a64498828900323bc40047f991de1fe244ac8ef11c120d647788d68eab24b43aa483392561d52404c9270ea9201e4918754900724a43aa462991e618a22a5c8c10a95112e44a844a9003225c22541f9906a07e20dcc833037102ee40380ba8ff3202405d4081900602023fac8010101016e3fc805a8fe71fcc02d47d38fea016a007c7d3001d1f463e8800e8f9b1f3400747cb8f96003a6f1c69d1bc52d763478b5c8cf318cc33c4d0f802e343a5a9c03316a52ba601a8ae89e0b00fc78247c380461f0a5d7c61f175d1ba631686e8982f0c0c60b4e0d8d22383208bc033022d2d9e3188b6685c7027417140e38042038a072c02101c9082e011820a841b008c10641198066046208ac033022908c601a8230845f00d41174233806a08ca24fc037093d128601b84a088ef009423b4475804a11d223cc02508f1011e00f8046808b007c02240e78042039a298c09f0a61012600f804881c3008407044fb814e13ea716c5b11c5923ee35188fa992b00fc64a4d11805a34426c7c6ad1b1d34360168d0c9a3300ec68c44ab807e12aa257c03f095d12c601f84b0895b00fc2564487805a121a026c039009914d6053853481fb00a407e40ff805203fa080c02902010bae05282ea83cb028c0f241e78146079a025c03900952d9601f8b64825f00ec0974131807604c209ac03b026904ce01d8132847b00f411e4137807604da241c02d0905040e014810283c7028c0f14241807a090211fc03d047d12260168488890b00b4242448b805a122a10dc02b043508660158218842f00ac10b4f2f80523cba1f4c02d07d13dd6359877a9a930d341a4821d0ea6352434347c38c3e1894313800f041a1f0c49f88369ee70c1c7874f71834e17e47b7c06d07d93db626d85d89ed7136c36545198e8a14643a64f698d3233aa7b3c4db0c621c743654f658c621a2249ac937126a35ba7b1c4db0a4d3d862aa85a29ebf11343424c5b98b618627aece670ec93d6e36085de90d324dc4344f5984221972374c6e90d9613c432d4f57838e0eb27aac54115353d4e37186e500dd3d4657a87949e9f0a141d547fb8ff6020278cc4971e31)) (q (ReplayFast.packedGroup 6 0x256c63288091cd6162c17682f7020a293c1af8db1139540064f689b513de25d44bb85410c42188c1fb87a112aa256c44b8e6b196a185478085bf0c2617040ee828b09c63ffe0b28b009f9715041788fcb149a3fec4608fe69ff726c44b882f10abe188431183f7076e1e844ab895512ba21a443f87df071e35f47f4c16102ca1f144058fdf81c60c6a7e5c2f10a821d7c1038fe91fbe2b443d089571f9620227efc2f10a823f7c10385410ebe187465a85ef0c9a3f2c3d089a31e0226cc57a88650f2a224c1518fd78b7e131c3684fcb8c46188430f854112ae255433d8c65112e161c2c585c10b7e00dc42681651f963f5a7f4c2f10a823fa47ef4ff7901e1fca7f6cc2115a13fa67ee86230c4215043af88d111ce161c2c58037109a06dc67086130a1226cc1f9886515ca224c3e380b30b813bb61f88a7699c3027c04d86188c7b18f41f78eed19c229ec4be89bd14762a045288a7f14fa14ec6658a850d361d9474d8933126211c42358bbf163a159406f80d71cef225c2e08ff70b7d36566ca8794916f20c445b84ca940f281c00b801511c1338673b8ce1153e2b044c889d114b62aac7eac2f10a721d94499893112762efc4608b1d1f8b39ac2c38f11913e184a670cce1153a2a6c52a8aa30a820bc43b2893311823c443d74ce199c22abc5208989140227245548a57040e14ec7e24ce18a72338451b8a5f14b21a6c3b0893312622efc58e85871ff6162a670c53919c226344e68a0514862ae41038fc58eca3f444994ce185e214e46708a491f8a3f264038be49f8b33847ea87ae99c314e46708fc49cef39dc54f8ac31322274452d8aab156a1ff417885391fd22efc44b88c10aca158c2df844901ae13947f68587163a239430985071f913ff623b800f11393fb62b184e50aca035c22489d1132214347e44fe98a720bc446888e70b0e184c2848fe9100e20cc46188950ac616fc21e84b309d211dc458c8b111313fa6309850913a22644223889f1186224c2e085bf02ca138c7e4cfc90c4e3f327e4c71b157d227e22385090aca158c06b84b309d2227a73bce77147e2a7454d8a55154a150417887fd1fbe3c4630f8f109cef39dc5588aa914ae1ff429d82f11fd2230c403861f1f913fa62b18fc788e22a3273bc5391cee290c52c8abb05e21ff47ef861f0e362ada73bc5391f8e25d44da8a610ffa3ffc7f48bbf112e23042b285630b8216fc17e82ff08e211cc23581610f8a3fb440585871cee03827f4c9b512ea14e446888e70b0e184c2848ffd11862f3444985c10b7e059422184e31fd220ca7ffc61f0e3629727fec56308e2294a7e3c5390ebe0bc47e28a4b0ffa3f544198bcd1f8d3f5630f871b148d3f1e29c856308e228f2776ceed1faa3f1c3d0895712aa219c6328c331fd63ff47ff85410b0e162c7fd876515453fee44b8b830aca16fc2b180ab088613942388ffa9fff1d945574ffd8eca2b027fdc0371fd93fe617888c09fd71d9455c4fd59faa2a9c54f8a3f184229527eacfeb15562acc5208aa914ae1e84103853b1faa25527f5cfeb157a2ad47f9ca43184229627f5c5391fe626444e88a5b158a0bc43d0895712aa256c4338c651012225c73585631b12161c22385bf0c26139425980d71fd53fce29c8ff314c625d44da87a112ae25544338c65112e158c6c485870b1616fc238847308d602ac7f64ff38ebe3fcc3d08fc514993fce17885391f87255c4aa886718ca202444b8b830b0e16fc2868fd88c7b3f0c3d9863d1ddb2a245408a7d1fe62efc7764ff78b0e162c7ed81b31182059c1798ff58f9620ba7f9ca7b14fe14ec4fa89bd11a2239c4aa85870b16184c30a87a10f3a14240d782c50fea20c47f885c111be219c7764ff1835e02cc0c481669fdf0dc43bb463d8c7a298c52a8a5b12ea26d44f68a5914ae14ec7f38bbf112e158c2e085bf08e211cc235816302ca3fb42c3883512b61e843ce84050712143c57288c10c461f1a7f6c50d1fb623047f4c2fd1f993f6e30f86231fb518f631e8aa7153e308451f4fd78a1a3f6c265869d08de139c325463d85e218f44c889d114122b145558ab50a823f9c5df88971182158c6c485c10b7e110406e80d702c613947f485871fae3fae286889f88ee226444f87c50c4e12827f4c83512b6360a7ebc5870b161434259861311ca2ecc3d08cdd080a36ba7e9c81b0ffd18f61788fd30a763f5c52689e912e226c47f38bbf1182158c31e8fd09fcf25546c14fe599ba3f8e46089549faf1d7c7eb8fc58a763f7446888e70b0e162c309884d013e142401b82070a763f8c31086231fb2230c466889310de17042df8d9902c205942718fc49fb3188c310861f006e158c6c4847101ae3f627f1c53b1fc30bc47efc75510de26ca7eecc3d13653f6e01b850d1fb3128400788a29faf30845594fd5939228044c48fd09fa72af46108a429fa30bc45df8c3d11820c746cc86210c46037c06b83bf0f8a34dc7e7c4730ac53f362658fcb8f9622d2670c2f10d36081c3b28ce11d3624cc498893b08e611ac5df8c3d11822c747358d890632188c2c3861301be035c1df8037013e2c027e1c7b31f853f2638d8aac9f873f1c7e18a4915822a146108a5e9f873f1c7e48a7b137a27d451d8a8114a229fc53e869b0a761d8471d8933126224ec5df8897163a2ecc7358d890b8216fc2c587a10c26) (q (ReplayFast.packedGroup 6 0x40fe37386609fa3081c7e8501d954e14ec52682f1207e2b148058a3501ba407281fc2f1040e2f1c51a85b10eea26cc43288070c3e25063548aca902718a422189411f72204a815c2f12055408618e900d8e9e1584323481390262a9455d8acd1b0614ec4ab88671a6628cc2d88c21201a2b0a409c8131b05407669988cd10de40fa805c5b120193bde683856a918f11c44634bc781ba2f1c699481392aa225c4ab82f1070a204c5518ab90a7620242df861d098e308456090210dce1e5436882a313870b4c14448139026308480e8ab492e314f429f87c4902730844ae87df12aa225c43f895710d20bc41fb83b71afa0e3c6cc831b071a10c45c9816102ca07f410182df04fe216442a881301c614ec2df880908921f2c80e89d09283402c5218a3f0a7626c44b882f10b060fdc1db87a112ae25544ae8875101221fc44b87df071e0e342df8d7d02ca058c0fb8449143a1f1c2d888190ef2045c1b88349147118a631484431282270c51b8a5b14c20fdc3d0895712ba21d43ef8ef714be1a6c81d4ef78b5a1de477b81df139641467d982271892297277bc5ad13de10cc1da8ef6a06b15243e549c3928218a422182f120a2270c1fb83b70f42255c4ae886918661f7c18c90350ec5414e36e805b1229270e6108ac10b5a360c3bc895712ba21a443a87df07ee0edc6be84311b32270c1228fb2a0a30bc44a086290abe110c5228a4307ee0edc3d0895712aa25744348875186621fc3ef838f071a35f40b08165143a16bc8288a490ec61a6451e5051943a0edc178877906e210c46cc831b14720a4c79b82010c79413e2d68774a09b28344ea8b0ea097081c82350498d3e2a424a0c6290886250455e4fdd80863bfe0ef81449283298c1788ad1149a286c4f089a1158a0e147ee8acf0b5a26cc1db886b10ca21b459c8b4f1cd631245658941153126ae59189ab146a0dc453b49418b5a1dd434582070c3e250440386470daa13b477f85490a8e1e4c0d383e5051638e436e8671121e08843e2504791ee30f43238e1106393f765628a4d1f421d8c7ee8932a08b15342d79043824a1692820c54711813f56112822115cd18a67ea89a3143618a4568503f876e0c6a81ec5290e9140e62d785769fab3f5481c8a4b159a360c4ab8c330ec61a7c54b503b9f6e1d8a81ccd8312ae30cc3b2899b142618a281bc52f0c2540d61278430a067197c32d82af042d40c63788742a05f345429a502d824a0d7a815c3bf2037080c18c4fd588863c462d6900c8c531b9c3148f010f2518a637e862d0f2a0ab415186610d9a1b4423f851f1a25110e22186370c523c445528a6113ba26745588ad105e2360c7e2c53912ae256c4338c651f8a2022788c637203a3c4456789a113c22acc5538fd514c53c4680e8f111f722aba788d01d1e22406a814cc9b0ac5409e73586129e231a2c788902714bd3c46788868b1572409e3b0902592622ecc8114f1185e21a2c31b90230a82255c4ad886718ca30cc4048e6b0b0e162c3b08037109a3c4455150238f3a1bfc810c62d0dce1b2c3c9901f8f2a2d8480c501d8d5e406e31686e70f261e5432d84fd2033069c2f94fcb97121e72314c4430c523f2c5308ad10d5e1dd42d983f7076e28cc80bc7a11afa40563ef895c9f973f2c50d89a30d5e18b4373865d0f261e541568f00a02314b45874fcb9f96296452b854107ee1e844ab895b18ca39ac2c390110eea16cc809cdb1143d40463528a5d092e294a7e5cfcb1b0625743ef83f7076e35f451485b3201b1abc3ba4fcb85e2157c7e5900187ee0edc3d0895712aa2574434887f0fbe3fce18d838f1afa10cc0c480ad035a05a40718fed901e20ba7f4c40306913f2e178855f0a823f2c4b889b107ee0edc3d0895712aa25744348c65101221fc3ef8587071a0e3c6be844703ee3fa27e5c54105e2157c1fb83b70f42255c4aa895d10d23194404887f0fbe366418d85870b160e3c6be802303fa02ac01b844702c240223e8c62b0d4a19fa314c4430c52298c7dc8a5e8c5318dc1788fcb159e26844f08a4d15662af42a08765126624c461e88c1163a161c2c58447076e34e418d81fd01561f44314849715313f2e8058d8312ae30cc7f5895d0fbe3f9c43f8c3d05e2157c1fb83b71afa0c6c1c7838d1b3210c40b0816503d6080c428c2df0c7b038c428880a8b8f145429a44438c120e1431e8443148a296c56282f11f722b046c1895712ba21a443a87df07ee0edc6be8d99086228b412285b3068e270c3bc44438c120e1431e8fcb1fda3fcc8068a63146e25d44da89ed14be296434d854120021d8471d89331262225c4608b1d17660bf417f85870b161e8428881b7080a0e243ff85c708861f2a806d00d159e2934807cbd913654036610900b9f7229227e5cfcb1fe72acc5208c2114ad3f2e7e58ff31579402607187cd10213fee35487769f973f2c7fd8fed94c23fb45254ffb87de15047fd8a6312ea26d43d0900112ae25544ad8c651012225c735858705fa0bfc80487cb116a16fc309850d09c6132a804c48f14a53fee1f7854105e23fec40388c110ca25543d089b31499401e34586449ff7401c7fd8a4ca00f188c31082f107de30844d089e113660edc4328c3d10fa222c1c7838d0862059416f82e10f96215413f50058b66400e1b887789f9715047e58a6314c240041fb87a112ae) (ReplayFast.packedGroup 6 0x25244a1894d10fa39ac8758a3521da3d1c1788869149a36640fe902b1432268486287f70726216415f50ed953214bc74150eb8b66400c77650e98a5a12fa873c61f0d22191a862c1b521890afe15f827e97b32f6418d50e58b661de203dc7f700f5409617883c3204901ee862885900f609fa871c76513b140961ea8949128621a443e90249e8f0f5463b8f469fef3fdc07150e19d821d9286fd0af129943760f5828f04fd436e2c78587016e045286cc0ab21af15142c550d58a5a1862869c52d15c943462d685b31451433e0928158a19b21b461b8142a197366481590c983fa2c02863c5450166162a862c2f120560c6c3e980ad106205a2861c389217a42fc52650c18362185285fccc3129230cc4348867143227844d082f107861d946cc83c120560c6c4e38acf03fa035c06e8ac5146a402c55985391b26202422087c51a6e11b454c50bd871242ee1fb90b8a0270bc44a4894310d221f4809838ea173330c85bcc1b128541462aa85b12085404e17883c10636035c0b44b1f8a7e2c7a64bc61f1bc531662888586877f325c6404389870a0e241df8a6313de298462c844314a931665308a371f72297c1fb8c5914b61e844ab895b10ea39ac85b8a5720a2404a85bc7a112ae25743ef895b1cd6319429c858710ce19ec4f689b512ea42dc10286e10f2a0ed421984310c26364c0eb81dd05be14242398b0ea16f42045295051a11e16c48288a4ea16b036c0a350b392b642c60ef90af9cd6185262cc38513de25dc85687a112b639ac37886af18b214a430950ad8f2e1e5437e8b16a157077c50f50a988e21302853c471214a3a6a836c6230c421f1a314c62d1ba50efe1c48629077e41b456850a58a7a14fc3e350a390da2f344358b3921014286230865ea13b18ac3e884a716d1426e3fd87ff0f96119c69b506da0da292a84cc9550f410efe31483bf0711424e06f80d71a6e1fcc3e290918fce088402382529283120c33043bf877e0bc48488941146a422e1db906892834244526908b159e28644f089a105e216f41db8941156614e48498a7721360f048158d99063607ec0fe80d72132427484fc9b31589427630e86af1ba542661db82f11012201c440888d11860e3c8319098a1370edc178886510da30f457c887d179a222c1a48347071e418c21984310222087c0c482e1213342340b4494185e2402c2d8908f0eea2b1453b89b310ca2be41a382271281425629c8ab2a12329348458acf05e242445599099146a03741db9094a13329348458acf07e229dc849c3710eee2a648498207212f1abc562509591963622849c3b71b3221ac4368b39179a1abc8408ac4a1230bc41db83f114ee423c51a80dd03be0c6c4368c3719fe2a62847c5b12005422e50c89e113420bc42de8765126624f45df8c3d10fe1f7c1e0902b076e34e418d81fd01ae4234845906302d20e3a846c82f10621f2c23387d2a1171d944998c3d143227844d08d3903fa40ac1e0893b1cd60fcc1fa9079153242262968612a10f12a482a50858132027412b508384f61b32840c4710d3a158c3a78b72a0ff0af41618250a0f31d944998bbf20f141f61da815f071d41ee3fd8d3708e615aa83cc7fb0ffe34dc23387cb20ef14fc06b8ddc88cf14f423385629fa70d247a48fd3022d41d661f8612a0e727cc4f38e2d1405367e6cf8152877f0efc836cd8320cb41b42039064a0db16f4836507181ba3b5a836c95712aa21fc4ae87df20d941be3738992a0db21a41e082f107ee0edc2188d9906360e3c1c682df05c207f406b87cea0d71abc3bb506981ba35f47e0cc4506350efe1fb87a112ba1f7c4aa887f12ae21a41db83f7136227a42de8d9920c60efc7e050678a72162a832c95d0fbe418e1db81d708650efe1df82f1051e0fdc1c65061821e28727e0c95710d20f044ae87df12aa21fc17883f7076e3f04218838f063601fc82fc0ad20bb05a4418886105c5416e29c8808a0b3077430a43c185e20f0482bc0df06353f064ae87df12aa21fc4ab886905e20fdc1db838f071a0c6c21880ad02d20adc7e05055802e005401e50258636062c1c74fd18c561b7c7e850238c5a1bac3305001808613127f9c62b1fa31a8c32e4e0b85e20fdc1db8e0a96ab081c34d8b551b313efe103864a8c530e242de862915a23c2e6c1895d0fbe255443f895710d20bc41fb83b71fe518a61c286291436110c5534e0b86360e3c2188d7d086602b40c482df01c6203c3ff462985e216f480044438bca1e4c37385e50f2e1e4c158854f122e3c2c22181a300de2d842ef80bf1f19110e158854f0bca245c2bf84ff090a01bc2278e0a871318a42218a6314aa28dc4ba89b513da298452c8fd114be0e2452d90250ec90e2629d869b0ec224cc4988897176617043d08163080a0e247df4fd194aa296429d8fd114b6408c4ad90551cd60bdc30a86af0eee077c4e5505592ae219c40485630c3a118435786f10cb53f464da89751fa2360c17f82fd0a76255c4aa895b10ce225c73585630b7e184c235847308e2141c3e2901d917614c27e8c9b512ea360c29d895712aa256c4338809112e39ac2b186210c4617042df861308e605942838fcc9027220c4ae444385e218a422188131342278450c8a4d15a22a9c55e853b203a2b3c3b28933177e30f446085630c3a3f4456290551846366282ac46103f6))))) (q (q (q (ReplayFast.packedGroup 6 0x80457f4ebb843a3aea67ac63119e946d61e986d90f0546ce31182f3118146c61b5835ca35f2ce44a58780a35b0f0c8d5c31b178a15928d4c1c3025d469e2a1848f0b19469611c836f04e9468e06982f5063546861e688690cf60c8418c80d901a61d4417986450c8e1b5c36c8465160130462bd857d034e30427ccc7591f31467e34d8762a33b005c01d4405891e124c202519b9292330a8ccc029005a16028cbc5a70a4232528cac6950ec5464e2308576a3232ee4873518f890239e28c6c09f013213144fc518b8a7617028c4c0bd01f92f6606e8bd8a30f215c18d50cd81ba050a5c9c021003e21345c990cd12d946160a2882911b144963fb9124a307250c44985be9107220c4a7518182ca0584071517f8ace45f65e68832a2f711342425179a0da201a8bbc4550a3612aa8bacde718ca45728b9cbc50acd45c624b8a8aa2df2ce4401516d806200d44e8916b840e094a600c6fb180145a623684bea2cf00dc019858ca2cb1f8c023516380b622fa585cb0b1a6d45864d98ab4a2bf03742b3404d809a298c85b807aa2bb125c8adc66d0e9e161a8acc6a90ef50f1e1e38784a2af23a478390371a6d45562308d92a11b247c382407b809a01ec53087bf2119454e0ef8436a2a3089c7d9514f8c4e0884337514d8aee452e227909f89e21212846c04d14be28dc529869f2076298a026c07f009a427a809ce2f0c2d271e86289c6809b43140268aa7134229345bd81fd1986252443383c1143240ac4f083c305e20c6c06b908d129e1f7c8948e3303ae404c21883f3213614b454c50139286224c4a4886705be10ac84d90130a0e14ec2df404d949a438456783c305e20c6c54c902b009a16cc71a8a34809b03441e18a4d143227844d08cc3225225344a7852f0a5a39ac3ef90590c2a01348a4cb0d03ae0b7c572509f80fe01ec56887bf213d26ae0828d608fcf1f9c3f9404d94362c8c21c89ab146a0744026815ca283077c071509f80fe29345678765126630f484f807f15a22b3c8a08765126630f403d86f11a7207ec8a58f4d8c5a3d348a4514b83f61bc41c291011df2452631686610cba1cbc8a3cadd0905451629d8562a28301fc5268acf15a21d944998c3d0abe27844d08dc7146a45048a38abd228a2aca8a3c5af159e0edc178831b01a21d9449d8e6b1ef218540e8815d02aa04941be5145876e0bc43b28541126624c44038c3d112e2c7469c831b2226161c0fe90d9088e40228a0ca35076e0bc48a085af2272450e0688bd8a2830edc1788ebd11d2157c4f089a115661d944998931187a2c7469c831b03fa436454c905901c6202c3e2913f891e44aa5a0c1fb168144f62d7857aa2770aec12a51398a9e17942bd51379f6a250a89acebf111544ce5fb8872a2634314696512f98ee0c6a03fd0bb00fd44b64a787df21d93bd638084951dea3202895c5430b0d44a666191279c5e184a892c9130db5448e58e88a4a2431b6469b48518d4a1dea03fc85100f601fc3df8a4a90a301fc03d88510f7e2a941fb908b14660edc4ce89dd05e230843d08ac312ae2574357886910ea1f7c6cc8431048a3ecc7e28a7515620dc463e4f0b8a72161a715c1250b6238aa428c2f10abe3c2c8908abb07ee0edc3d0895712aa2574434887f0fbe366418d902b071a0e3c88b843103fa05840b28850a24301ec3df807ea23f0ed418d510da21a176203fc07b00fe1dfc3e0511d8dbe196a202c7c7080941963308ea192ca1b4203fc07f1b062f4c5518acd1492255444b895710ce0bc48328ab90a7623042df861d098e308456086e70da225947508660a0cb360c03f8bd3149241945514e0b8aba18f6184875c80ff360c7858fb914922ae488c8a1113b2157c4ae87df12aa21fc4ab886905e240ac1fb83b720c6382c1c7838d1b320c6c03f816102ca07f431e511b891a386a6e9c6a30c56374a88cc95d0fbe445e1fb9115876e35f2785c5bd0abe3c2a889c1610b81444602184c0a21f071c067510d838e177a885c23b0d11442626386ca999b33345565107832e02fc07e5105832e15fa881c695044e1d8c57d8fb2a2031b9c3cc50ff891a130a87ec3b7071d43ee1fb908b85e2422a1e2c82311d10a461e2878305220e32202c407080a2b921c4c52d0926130a03dc07b071242dc53150f99816253c3ef90f4a1ef1b644a34fe985ee3fa287ac3f721d943ce3d08405080e1e143c0861320ea0f142758b0e95fb1a541138afd0ec543c68058954a1df13bc29a50b787ee42dc60550ed877a35f2875c9ef002a005c49150bf8eca42f6499900b97ee302a264d08108e21b5c0ff8d5b0ac501ee1c4807b217a29341e18cc3128621f417890eb157a0e3c0b08165217e25347358893129230cc4348d9920560c6c4e381fd158a1d945678db1143227844d08a3501c6402c405881115661f143e98541099216fa875ca4d217e2a9c661894d1cd625246198765159e43ac861cdb114693aa64ab84971d5126962a6857c801f132c45c805b134a003a7a3c4e30c2501ee86190bd149a16f41c48f4700f64316437894f198540960d980b302d101ee8708acf204a28644d082f107863664815831b03fa330c4a48943129a21d443e8e6b071e0e3486290ed00f543160568aa7146a038c2d99003101629dc4158349036605a27a3d0c3217a2a9c2de82f107120f0c8708acf1986) (ReplayFast.packedGroup 6 0x488617683011d2e25ea90fc01300220c0c183892316632cc44bd5219930e1d6400980110eea41bc4c989252417372c8f4c6a9132d41be0098067005618dc8378940a3cb261c1768065002600441b891e512f6482c4914e8788e2081c5e44cb9931600440098fc31256245c3ac80630052009c03387b91d0e32e41818307124625ec7bf91e92432261c2f98b310c02180c4b78095082a47ac3d881550e4e1dcc4888d2b1306372c4c95219a3d2262c65c830712f6245c00880131f8624ac74387b905da1d6c3ac85e51dde16cc47087731306246c2a08d2b021e36844c988d910f60d2c1a4821d07de1ec437f852509561a1448884970c3e1a3c6ed51e9931632e4183897b122e00440098fc312563a1c7bf830312461ee417687770ef21a2c90c891123d217942d988e11306246c2a084971a62043c7a088d9044e21ec4b983491e3a0fbc4c987b10c3e487637f8ddaa3d30c1c4bd801100260c0c49180630052009c03389870be62cc430191e912dd486600880131f8624ac3dc8ffaa3e70fbc5ff4cb98022004c7e1892b0f7247cc3d8871b197147d63ac83510ee61a1265cc01100263f0c49587b923e61ec437f898b122e3a1c3ad806300ce244490c8603039623842f985411dde16cc48d91f5130634c446a8b4f092e48743bb83630d1632e290ec983092e1d64009801106de1dcc4778d2b1a06264c30f8ddaa433004c0088fc312563a1c3dc91f30f6214948ff51f39316245c00880131f8624ac74387b905da01941f781cd24320254305841912f63ddc8f291f3123548663d687591f35482639080949f87262c48b806300ce1dfc2fb875b0bf23bbc00980110b66246c7e18983240e264c90c8911092e1a3c904921ba1622532904c61f004e004c008802b243625ec7d488d5169e19c410e822712e609d41ba9208a437004c008830124114866384898b0eb61d64031801300221a0433f821d091a12ac04885210a3617840bf8303060e248c90acf4112f53f0e90387730eda1aa435a899300260044488861f1306125c345877f05da23bc7e189a30fb6150c2a2861f092e25a44b1801d1dea4854474894912ae3c1c30a90370f021e743d081d50db20b14587521592d2258c00e8c651bce163c908c67123fb04347ea4fc380ca018c66586010c06025438c8efb0f6210641f589db1eed245e4c5875b0026004448b89870a723f0c49591fd060e25fc0088013130e302c4a488670ac64844903c759005a00ac90d51fd8eb6245c4c3801100263f0c495898b0a721d64016802b12f6481c8fe896f242a248c1e692191326486e357865ea4330bb40098011242e1ddc1bc88ef1306081c2388319178b2f142b152178026004435486b5122223bc64b8982a42b0194031830306ee0fac4ed521388e611ac58051fd8a72004c008810f03be47f4466894f1a6647ee60591faa40f00440098fc3125625ec9068943176630a490352119326483e2388924a41b004c0088c0b11c60c0c904ccc31245481e3de89a2a403201c4a151ff8e460252598c53916613f0e90491ff1346262c009801124023f0c49152018eb6245c4c3897b0a720bb474b896f0052009c18183771f16255c903895a9f8747fc4d1898b0eb6245c4c3920912f614e41768e9712de018c0148027002600447e188e1241a483c0a981550ee21e4c3cb86d5076a4802907c75b1efe04dc0e185daa41b1d6c0f181bb23d6176a905c53912c60074614895712b63f144338c65101239ac2c386130a123f627e1c53912c600746148fc31f8948264c591ff13461d6c48b89870052009c009801106020c1c491897f07ee01fc3d0908b06de255c4ad896f240f31947359067020a054c902c1d10c29480e28e85dea3ff019403187b90f2e47fc180830707c947fe3dc8797076a1e4c36a898b0eb6245c4c3853900c6004c008897b23fe0c0c1cb89230f663dfc8f592011236043c0ef8da123fa2362900c2ed0eb200a40138013002205540a9877306f234ac4c188ef1326081c681847106322ee432551ff80c6004c0088f770646479c8fa891aa3fb0bb40098011105221ec0a0834901ba0fc48fdc9770606238a8fcc7230f6147de3ad85ad1ddd47d63dc897f12f60bb4009801107e247cc39c801aa3e725ac0098011021e0d2443c88351b42419c2a0892f088623828f8c71b132d47be0df87b2a3cf1ee43bc8029004e00448f385b11efe47b60a991eb8382078a8f2c37723ca0f8c1ed85e50bd219343c8806f005600440098027005218344c38759060225043bc89930b62260c4c584710a72158c4618bb31f16268c8f38f7f0c0647a60f18152a3cf1ff43d982d9083a07240df8152a3cb276c3cb864d162d478e36c83cf0f1147861138625069604443e551df81f20cd28eec3b50671476e2c68bb1976219c28ecc227021e125c34b80431a8e235446c8c09105221ec12a814508560d328ebc49b093a2b9a8eac3e107c601ba5bac7950f260f841f18b7499ab1e543c9865d034e33528e9c34923a321ec3aa51cf888617943cb879307ba0f7c27f806ea39b14ec69951cb82ea177a8e4c19b0761471e1d682a307654716109865ca3870f3410391c0972f0ff41778b9715d9470633d8869237f19148dec751063146ee1b58b7f06ba02f42088130a373104c1d5516f88e214ec8b78642a36f188c179880895ff)) (q (ReplayFast.packedGroup 6 0xa4033857d2332153c2fb52818286354c1a5527f892e3d028b9c2070d3a45ca897d12f0f0549f611e8688a4f7187481f489991321f8c02380dd08e949e636b8780a4ef02b40b352758816042c1a452738eca49c66d5858ca4df1b7c016802b0d62198a936c02d00521794935c54f0afd49a63d085c107de057c1d65267891e2b9a932c403183d498e2d68eef8a9a3bba930c61f0fb5497e6e183aca4bb0a1c04a525b90f60d2a92cc687132d46b629d91aca4af34c448852558226162a929c4ad0b55494630185d8a35b03748d6524f9b860ce2926c807126148ee00980110a7614e491d524b876a3d72831c3f520c5101e20387a0a49313a46c95247a48e10cc0c78d88a48f064c6c451f18c3e47c2922c2012149490e1ce8288a483075c30a523b803617f44705231877a1e0a914ccc3125547ee39380949f27035c18d4f7788d6158a78ac20907920c62186c30d2451367e49683f7060e238a4edc4091e921e7a186d23112662fdc1864323850e1b32186c30d0022004c3dd892b198647ea186d2311b3e268c4998bf70022004c49883231256276c4c59241132648ec3d887af039a0c3449487591eee180404a8efb05a225fc1de8f151eb93dde008801312560bb43ad88e11f26150491c898693b748ec3d887af039a004c0088605012a302c77d88e28647276c91d8d9f13461ec41a787af039a004c008830d12521d6c0318067248617f430280951df63ddc19187970be6371c77785af12dd490e4ed923b1b3e268c3d8834f12f60fbc1768af9068e08741a48b1d002600443ac896912c600744c581110226490c2c3848d0d122444116822b23ad490e3ad802d0052004c00885410a72238449785e50afd49064ed923b1b3e268c3d8834f12f60fbc009801105da1d64016802b0cbe1ac435188ef1222089c1a38afb246148fe0ef891aa47b0ff41a3523ba462004c008870b13461bfc4988bb31d3e238c1838cd312f548e65fb8781246f2efc46086390ac548c60098011061a48be3b2892893b7276c914c9a31b3f004c008830d125248a43b288e312620c1c5d98c2912f5276e4ed8b25245e48c4014801100260c344948063004e1c5c3d786050c0247ac4c588e10a821d946e389311b3e25ba91ac69b040e361a919c1cd038e0eba918c0951df610647bb522f882e106c7bb51efa3d647bc0f1522d820a419a915c0630052009c48b522987ee004c008830d2443307c4944edf820a2bbe0e8815293b70c0c18089db076a2bbc76f92211345489e36f8660a443004c008830d125225ec4bf802700563e2c4ab895d10ea30cc3ef8fb30862087416e826f11de09343b54edf95de276c1da80630052009c76f8be323d6489c4b781530b364882913c01300220c34494922583be47b62198ebd11193b7e5f1898b15de0c044bd80630052009c0088f7f1dbe47b44b751f78e32482276fc01300220c3449482ed021e39b2577c30112f60c0c4bf83ef08062c944d1430d861a3b7c4bb8303060225fc4bd8aef13b648948fb83ef0806268c3d887b30e321c5c3038094a44b019403187bf07d547de5778edf12ee0c044bd830312fe0c348fb8987002600443bb877917be1a2c35786a90b62260c47789931222489448d520d92e234ae41b820a95df0c34906898323ee261c3ac87731a56264c238801300223b7c4bb837511de0ddc48d80431a061dc4180897b060625fc1f8806500ce39d44cb8ce90a6a489c24684c1114a2ecc577874b0d020b241754aef8dfe1c4457789a2a44f1d64837520d9dbe25dc180897b060625fc1f8801300220dd4477837712360c348fb8987241a1a2c3b786af0d52260c4c98911244b010c2388e758c3e089c7d9887310ee23dc60488ab169e190c12a84c50cde1b5416e85291ce9488e0218924a41b1dd476f8977060225ec181897f07e2004c00887bf0f7a24ac4d1909917ee4832910c0630052009c90fc15d02b2048c0f152198c42188c3e250a3840e428c18e4edf8022004c76f892b0f7e48843bb830d23ee261c3ac8d2b13261dd400980110b62246c06e8edf1256260c2389219244625cc1b7897b05da1ce44d183fd243e41a2911c98305da081c681917388e22dcc18e874f22e5488618691f7130e00440098edf12560bb48fa921f876a375290cc8fd179a15aa90bc5b1240f0de43bc4edf879a0c348fb8987240e264c76f82ed242d485635a8972a19f00a401390ce9dbf3b7c43489492419482e310862316013b7e3ac8d2b13260c348fb898705da004c0088edf01ba25bc2d8877b06f223bc1e689ae9dbf0bb476f51f58d5e485c4c9506f8cfe3f0e342871f0479245e0ae8159037a078a186c30d131600440098fc31256245c4c387590f7e1ddc83789931973482c4c14917861a32e44d1898b0022004c7e1892b122e179447089830a82355c4888d3111a2319444b89570b7e131c3ac91e58f3a1bfc1a8c6e10d950c364c58cb9134600440098fc31256245c176875b0eb20c342f28eef0b6623843b989831236150469592211326248c8f288d111b2230443d861f132e47d424684ab0e3a1a0410e8351242947d63b982ed0eb21a148fa821d1a8625ea8f2c013002236846988587125a265c24691f4861b1efc4c3853900ce018c2f982ed0eb2004c00891e5123648643b98d2b1326487c9108923061a2f1c1b7820711dd) (ReplayFast.packedGroup 6 0x24c449e81dd03ae30f44558af90fbe366418d8fb3069210c40558245049b093479b80e3101620443fd87e9008a0e2241cc011002609244978941107224a24a0c593166225bc0318029004e004494187b923de4a72124c97b07e2164c4c58b3112de0bbc0148027002600442af853904924a3c41c899b06f223bc853892b1c2a250408292951a75429e124883913360edc4bd82ef0f7247d43ba4839861e0194031838507ca0edc4bd83f10b26262c598896f0052009c3b291ed1262074457c929302a909262c9898b00c60e141db8b3112de25ec1778013002209243b2899b130620e44398bbf17ee30f482b8d990636035c661892b23ce0de44778d9308da118c94c4839966225bc2c9898b04921d944cd8983076e25ec1f8838505de018c0168013002200ac7d98349043a044441c892b23ce1dcc1bc88ef044e265c68089931bc647c430e8680907314e41db896912c6007466189491286253c4338869101221f43ef92471b2636640fa838d08da118c147c28f160109264bd83f10b26262c0098011126624e44988bbf17ee30f44558af925363ecc41c8983245225ec1db8d9903d20bbc18d80d720ae164c4c58063070a2cc44b7896912c6004c00e801123ce0de4477902b0492088c1238389213520e62c9855f0b69164e598896f12f6004c00892090b6224a43b2893d0fbe164c4bf83f1076e499469d90e113460744853892a8b2725ec2c99291038a071c0dd883907fa48ea41cc01300222cc44b792090b6224a42c98eef130e25ec83b82ef0eca24cc61e9057127a1f7c49d8e6b12622be44c181ab0b0620e41a4529192f60bbc598896f0b263bbc4c38013002248242d889290eca24cc61e9057127a1f7c49d8e6b12622be44c181ab0b064a441f781bf069241dc41cc83907924ad2948c593061e25ec186806500c60eb41da83ed25220ff44d1860718954a46598896f12f60bbc0098011241216c44948765127a1f7c4988af924420d240e88838a413164c598896f0246009c0148155037e018c8f59209247739544d1522192f60c340098011086634ec1da9290a4132cc44b7859302463bbc4c380110026018c013802902aa47ac2d2855511c214dc0e881ab12f60bbc4b1801d07fa30a44ab895512ba21a443a8809112e1f7c82b8349068e07d42df918b1a7611240598ff502cd30c63ef8c30934b16bc4d2459f8d561a022c9c97b0b26268c1fe8b310b3e25ec2c989a307fa018c0f18b3112de0bbc014802702aa04141a4896b90ea255c3d0459f92de004c00885b12441164e598896f00c6078c4b585930022004c4bd82ef061a1d7430e859f0b6216bc49489870eca48ec926459f861a2cc44b7806303c625ac2c9875d005a00a401381550afa04142cf8986a3a70eb46b5c7b907d9167e008801312d617f491d861d0c0a02540318fa712f60c3495382ef07e2474a2c9c029004e164c2cf815492d72cc44b78d6b1dde018c4b5806725620ed490492b7133616c43dc87fd0f661e5c5b28f610be54ade1e583c9166225bc7778987256e10b46e247e78fce0112777c5af1ddd4ade2c18b3112f60bbc3b28931127624f457c8e6b0fbe0d2421b81d7130641dc95ac969003a045c40c92b3a06e2c32958cd6b00c6078c85383ef1895429e598896f12f60bbc0148027002600448538349020a05542d889290eca24f43ef8838a14f004c008887b127a1ce4917483992f610cc0eb84310b062cc44b782ef061e258c014802700260074008810502aa054c2d885af06fa24a44c1898704861d9483b89331262045c61e8af910320c641a38839052607a412690a7041935ae03181e3166225bc18780650026004449583ed241235ac2d890e1125139b658688189ad72cc44b7897b05de00a40138013002205540828ccb1cda24a21a2c2ef1292253c43488750fbe0c646b58344a3f71c948fd520992f60c34009801107de0fc447183ab24121eda957cebf10e54ab614386d2a5570b6421252a985a60252953c8e3254b0a1c20a83b292830f34009806700562234445886910122fdc18c861d15da081c36a894113254a8e1e683fd05de255c4ae886910ea1f7c18c83472543091494fc3cd08614a760aa81371efe07243d9529b85de0fec0898348a53325a44b1801d2193080c86450578796415a126c2dd043a009c015868b049a09cc4b94c2f985e10ca94bc4930b0d4a560e881549a770fc469d520985a64822949c97b0b060bbc18680130022041409b81c3069207241f89291875a238a947c029004e00440ac815d251b06f409b528b8d5a1dea944c46b0f954a1e1f683aca2630a1c1d94c4b8f761eca598c01300222cc46e38928966325ec177801300222cc44958dd5189624ba6eac3cd226136f6862831a989725ec6de83fb07f200440098b3112560f340ef92631316260c625810f05de25a44b1801d10d221d463291a306320d2c8d381e90f8e2b942498fa89b7b00440098b3112560f340ef897b05de41a4219892f111a498c43a8b3713152cc600880131662006c6de9263130e25ec1779069076a1efc6ea52858ef24a143ba4dbd92f60c34031801300220fbc1f883fd11c6268c3dc87b10f6617f430286071f4e025416983b29663077c4bd80130022043c598892f24da23842a08dbca50b1ad41bd48cb81ba232c69a50a381ba428a941c063005a))) (q (q (ReplayFast.packedGroup 6 0xa4009801100560cdc19c8375076a23bc1138997002600443f4892b10731efc62447e997ea222a2c9c99b066e0ce41bb83b51afa246a249c97b069204141148977061a00a40138013002200ac19c83b5086607440aa923e849314ec2b2422984522cc44b78027005225ec177824913460ff42498349020a05540e888911071124e12489a31efe25ea114c593131609244d1897b07fa2cc44b782ef12d2258c0148027003a08a43f48765133616cc4c389830a72124c439887910ea2efc61e88351cd622344ab924720ce4a5c81b90890f4604140898b0d02a62b940e88cda892725ec1778b3112de08a412489a309260ff40318029004e0d24082815303a2078c0dd8f2b12ba1f7c9104f2b80c608a40148b3112de009c4bd82ef0b26262c12489a307fa0d24082815303c606ec0e88111068e4a6c3f48765133616cc4c385391306124c186896912c6004c00e801119ba1e8c4718f49075a48841da888d10d2319418c92970b0e07a493347e9892625ec12489a307fa2cc44b782ef00c600a40138931127a2be43ef8349020a054c0e887e903c508a611490d70b26262c12489a312f60ff4598896f05de00b40098011005616cc1bc8773130e260c477853923320d1c11389971a02264c2388f2b0dfe1e8c4ab91a790ce364a8ccc87910ea20d44ab8d310b0e1e8c4cb848d0d0f1bfc34350d78492268c4bd83fd05de08741a38f7f90ea25064ab8c28892725040df8b3112de009c01481c902aa054c047806509260bac1bc82289ad718c43414493928206fc598896f004e00a40e4815502a606ac0488593131625ec12489a307fa0bbc4b48963002600740088983045216cc1bc8771130e23bc24985390dfe1e8c4ab895b10d221d46328e6b2036415c1a39297206e088c58749418b260924598896f00c600a4013801103c604dc21292ab02aa054c04982cb04521dc4249c493130508a64c1897b0492268c1fe85930451124e4bd824913460ff42c98b3112de019c29a849312e60de4114c2290b69124e187824306fa1dcc3a542498b26262c598896f061e00a4013801300220924471849321ae35ac43c88351282261c7bf8539082a105c04a813702aa054c1bc87710ee6260c11e91f70f5e148469892589283124c598896f0b6625027bfd1a7061e0044009824911c6124c86b8b3112de00a40138f7f02aa46640a94f7f8022164c7bf8e54a3330c3403280630ee21ec43d99199038e4a1a8d3cd6b10f220d4187801100260924471849321ae164c4c58b3112de00a4013813702aa054c2d98771130e260c3d8853923f6495a6b5c30f0022004c12488e30926435c2c9898b166225bc4bd82ef061a00a4013929b1ad605540a985b30ee21dcc1bc8987130623bc8f391a712560f348e987b10f660eb41d58525038e4aa28e9c2ef12d2258c016801d0056474a8d3c06300ce469c3cb83ef082a105c2f98347012a180411387af0e4a265a8f3c30f0022004c12488e30926435c0148b3112de009c6b5815302aa0de447789830b66261c3b9877112f6164c4c5929b05de25a44b1806500c600b400e802b076a0fb48d391d387de105420b8349068e02540888227044614144cb8ae51a02264c8368de2a34f1ec43d9852523fe4666186806300ce180c0e385f307661aec3c94d6b892600442c9898b061e019403181371efe07249498d6b0f65435e186806500c6078c0df81bb23a647ba249c01100262cc44b78029004e24a43b2893b1cd6124c86b84930022004c8d3892f233224a42c9898b0eca24c457c893d0fbe20e41f7830f00ca018c7bf929307da1e3c3d951a78022004c494859313161d944988b1d20ce004400989290eca124c49d8e6b166225bc0148027020a435e9028154907325ec598896f05de018c01480270692041441c8154a0370f2480d44938b26124c2da508987920c64789c2930861124e4bd85931316004c00889290eca24c457c929b163a2cc4177898304520fe42498f130a8a3f7e088858a9e271d9449e87df127639ac4998c3d12d2258c789908915c93c4e2af896912c620347ef90d51e26435a7efc1dd08523f7a86bc80d0abe25a400e90d701c60c6c1e48b0d0a5e186286bc05507960b8c21c449392f60044009822907f2164c4c589290eca24c457c929b127639ac58e8b3112de0c3c4b489630052009c121837d21ae2b9424990d51dbe163a86bc30f04860df4008801304520fbc2af89290eca24ec735880d21ae41648f350d78022004c4bd8593131624a43b28931163a2be41778963003a0d2c8d3821f21ae1f1a8f3c97b0b26262c3b28933187a0044009824911c62cc44b782ef061a018c0148027020a04440a980e303c606ec18d90a7876a0eb2114c97b002600444948765127a1f7c4988af9166225bc177830f00c600a40138349020a0934114824306fa054c41cc1d103c606fc3f4c1bb244109361e581dd23d908a62c9898b12f60bbc3b2893115f20d2408883470abe4a6c49d8e6b163a25a44b18013003a004412683cd079224ac93688e10a8240dc2c38b0d0fe6124c2478ae504521f2a126c593131625ec177876512622be41a48111068e4a6c49e87df127222ac4998c3d166225a44b1831b049a10c2124c97b0b26262c598896f05de25a44b1801300220fc41db8249125e20e42d9892913061d948f689331272) (ReplayFast.packedGroup 6 0xf443c2529395c635ba948ccdb132625a400e84ed251f11ac3068d36a50f04b41b25259840e45cc3a88b72a44f336c4c982071f7e191c87386d50c3a265c3848cf50d02123410e84bf04a22bbe29482dd0e8d119623286210c8d18364b1801d05ea0bcc3e24027861a00a40158983004e489a233c2dd086105360168411081e0252013c467002600443068929029a261c66d8993005a009c015869908e21dac499893d11ee2efc3ef90cf12e609d411c827912220b7430f8b73191e037418b896f15de4962664c1051991485610e827488cf0c34014802b244e004c008860d12521a2c3b58939115624cc5df88f719b6264c0a6898712c6007490a89730d56260c48884710c3e190c5b9829b0402323c06b80dd01be4a1c2758467098a1f143f18044a50f25a44b1801d161a34dc3f287c5008a497624884c0a42b004c0089093a19e249244cccdb132611ac239820712d2258c00e80dd1132424c14b8256a3fb336c4c9820712d2258c00e831d2036037484950cf99b6264c10390809dbf364c65cc8672335183600880130c1a248c0a689871dbe1ddc65c891b124a336c4c981df01ba433c67f9214a19f03744108bbf1dad32e676f877719b6264c0a68987219e32e44c54edf8026004476f87bf12553b7e00880130c1a248c0a68987198625244a6886718ca39ac76f801b219e246c8f4cdd50ea634ca76fc029004e34d483386151dbe25ba0a6c01300221834491814d24ba246c8f481df0f7e38cc49551e98026004492e891b0c1a248c3bb898324c6262c0ef868b19b6264c4b489630026007400886b50d5223bc4888207008618544748823109622a48f4814504a6359c1c480b723f947a66328d3123d14a0e3de870b1cc549be2008b0e829b004c0088929029a499e48d8cdb1326260c915c6991bf1053600880130c1a248c0148027245616bc4c5876512622c740a68153020a3eec470926d21c224aa0a6c02d061a018c0a681e3037e0d7a92ec0630052009c2d98916a19f00b42d890cea4b3336c4c9868f0c3e00b4186835f06ba0414092821d131614e424b91daa4af11c46c9460d861a183291fc02d004e00ac8d2c6ad234948ee902925c95df00b4014802707de0d6c5778434a45314e42c65227866e25da911cbfb0ec948862ec92098a4a1b2a902c7210c021eda8ffc1b10f4147ee38d8688a3ef0d6c2d551f58f6e1cbc3d951f385aa08fa8f8c0130022488c77f51ef83be03740a051e797ee222a81fc3b5201b0fbc6be4d49824a0e0a66dc62d1a9108a6160822892f707cc0f4831884530ae4218413f8c5a40fa016c13f132600b49378972805b004c008802d122208a44bb830d005200ac19c83b512f6089c66d402d827e264c016802b0b271a8c680413f8026004409f892489270bec29f88c0827f164c0098011092624a43b2893d0fbe479c218893311ee1a6409f91ef057247c4806846f0c96190c0f482450c3e08c4171884110bd47c60098011092624a48f3813f23de087434c85930eca24f43ef843105ba24cc47b802700560a4c1708b7112e6265c3558272a3df25ec0098011092624a43b2893115f2164c11489771f66238c7ae91f0827f164c4bd80130022124c4948765127a1f7c8f38431052e1a64219893115f224e4455822912ee0c34014802b19b6403423784eb0dae1314495824b166225cc19b897f06e60bdc48d813f069140360098011092624a48f38cdb0d32164c3b2893d0fbe10cc2188939115640348f7892e99b725ec0098011092624a43b2893115f224cc5fb8593045225dc7d98cdaa3e32cc449551ef83ba0ae40eb830d005200ac1148977066e124c4b48963003a34dc58687fb10ba0b8c121824b07023bbc1c4898aa01b004c008849312521a642c9897b0eca24f43ef91e7086624c457c8933177e23dc4b48963003a11c42b58563031e1d4c29f853d201a1fcc1a381e90f95479e11491d392ee0c34014802b23b9466624b85309a9300b401592268b270044009897b07e2238c114859312ed124e24989a3045225dc186802900560ce400880131a9224ac1ed897f12f60ff419b837712360ed46bf8c1b111135264bd83fd002600441148977061a00a4015833706ee246c19c83b52331124e249830d005200ac1148977066e1dc46a483ef164935260098011045225dc186802900560cdc1bb891b06720ed46a4801b0e7224ac8ccc1df1e571fa42194d49802600446a4891112f608a44bb830d005200ac19b837511de089c1bb891b021e0d3443a919899b7238c5988cda9a9325ec249830d005200ac1148977066e1dcc3888f2b1316004c00883771236043c3b891f31a924666446833921af0ed46be4d4990ea31946a44f2b802600441148977061a00a4015833706ee246c19c83b509261dc439c892b03be1fa45ff83ef0865336e3c2892a89270044009822912ee25ec24982f711c6164e598859312552cc61868029005622461ed83388b270044009822912ee0c34014802b0b2608a44bb830d005200ac9274493845225dc4bd830d0052004c008802b09260fc4471833907b624ac6e1822912ee0044009830d005200ac2c9c337129225346198e6b0eca266c1bb8db11235124e1148977061a00a400980110056124c43a887b111a24f43b285928927004c0088493111a30cc917849312f60d1c1148977061a)) (q (ReplayFast.packedGroup 6 0x307c1fe8d9e930f004446e875b011200ec01f808d005e236c4438f010bca0a2c47089871a4236043df89270c1e24a42d5801b0a821d9449989311276225c5d98e6b0b8216fc3d090750c2618540da84e307fe06245874987802202342f685e509be2374780875912ff0a8c368497785420a224b9c2ef12df3c0c3b149698c6247ea4a3c33506720dd410c489988e611ac57f43558bca0c362a787991e6615fa102c011007a00fc345868d122218c43848682829b2e1424d84cd1001019630f806700ca02540a6406596e2251c032414d9faa2b94128829716190256112907f0cdd019e102806583fe2c02031c011007a00ec17682ef05e224b44a888e2805b0804179831c8057043c0a0402999b2159a013c0dd17950076096835e802743145bd40118022004c66d8993005a009c014896f06d2248c1b688ef040e0dc4494869b0ed624cc61e8d3911c62fdc44c89970c6200741aa814d0e3a1a2428d8972803b00440098cdb132600b4013802912de0da4491836d11de081c1b889290d361dac4998c3d1a72238c5fb88f71132265c186806500c600ac00e86d51ece258c04a817b00ce0eb4497926d07d9258e318871f0645019e016802912de004c008802706e224a466d899306da23bc34d876b12662efc47b83692126248a00eccdb13261a6c103896912c6004c00e801115da1914325892b0ea2188c310926d20360c6418e8987079611cc585402b8022004c66d8993005a009c014896f06d2248c1b688ef040e0dc4494869b0ed624cc61e8d3911c622644cb863117ee0c34031806700560eb40c0809109be1c244b9c6cb0daa1b84576892a80570ed466d8993002600440168027005225bc1b8892906d2248c01589a306da23bc103869b0ed624cc61e83190ea248d436a875311c222644cb863112622ecc44b879d0dfe0ae636584c70b7d00ae008801319b6264c0168027005225bc1b4892306da23bc103837112521a6c3b58933187a34e44718899132e0c34032806308261c445ff87b70f760fb48dc8c671f4e071c0168413247500a60ef8027005a0ae44bb8973166225fc8e9801300220dac4948cdb13260d9c477869b0ed624f43ef843307ee268c4b982b912ee0c34014802b0672004c0088027005a0dac4948cdb13260d9c477869b0ed624f43ef8899132e1c4481f89838f761ec24b9c2b912ee0c34014802b23ba004c008892b00260044013802d057225dc1b5892919b6264c1b388ef0c1b1a6c5fe42b99cfa30cc63288691096336c4c982b904120044009860d125e04e444c899712e6499c495926d11c21d944cd923f24c623bc4c582e11f7604f4681825685730044009860d1132265c73e867b1046212c4548c33245e0044009892f03be336c4c98013002248fc477820724c6262c4b48963003a1aa48f889831a0604340218cff244e0e24129825701b211bc15c8b0e9647070c0984973861e22644cb802712e62c8c647c94915d92c8e0138899132e0c3c4b98013002230cc9178cdb1326004c008923f11de340c8e14973805a1b54384863112e61aac63449738c621c24016806500260e0c93186a919ea1a0411d82eb1e09183606e8cdb1326004c008860d0792499c61e888b1266323c47782e11645183606e8cdb13260c3c09c802712d2004c00e80110c1a090c103838322e623244668b3910de0c741908751076a0f2c1e6892b12e6336c4c986490daa1efc3ca517381ba18348b9920f0acd2f2e34e8471179649628b9ccdb1326081c3a9831d10d62ce48b98982a41f336c4c980130022483a4b9c473251d18364b98c8f126624ec61b860c991f004c008802d004e0dbc917460d81ba336c4c98969003a2efc61e860d20ae323c2398471161a1f940248c8c8c1b037466d899312d200743a9856708e611c4235860d0fc634dc02481d9028d499e1e48209064122660098011005a009c44c836f12520db49335291825a3bbe2ff85a491333bbc4c58013002223bc66d899325324a4495889291ade24cc49c88f71156226448d90cf12494ac6777898b00260044016802706e2246c94c836b1b72248a94cceef1316336c4c98013002223bc3488027005a24bc94c836b06e2248c48d820703be260c24b92b1125649b447085411b76161a958c013002200b4013837112360dac4918cdb132625a44b1801d255346848cd52998022004c4978eef131623bc0138cdb132600b44b4801d125235bc499893111ee2fdc61e8b1d25522384936892b253204e41b48923040e38341e686d70db20c8418c83d505ea3fda94cc01300224a62954c0130022150494ecd3112494a4666d89930d22009c01680130022212460489390ed6266c1b583711246246c06e92909133336c4c98013002223bc348861f004e00b41b883691252248c6b79235040e24cc8738b73187a22628fec2e1040a0942867c691092e11c48884eef805a004c00888ef004e4a744918eef13360dc4931891b130e077c06e9291104233fc4924eef99b6264c009801111de4a7449182070d22187c013875f1ade48d41c1893312723bbc47b8bbf187a30244c390e7219e226694884ed08d6226430691fca54f2ecc3ce529199b6264c10388f7187a38348738321063a0a741e59290a3a70edc8e9525d8086497294cd29912514a760098011004e00b41b5892906d24a666e3891aa52b) (q (ReplayFast.packedGroup 6 0x118401680d10af133964698a0f13a61a2c505876112622ecc4998ce513f6101458e87a10f3a0b1437f81b7187a269c04b80850106259c04392970b0e2b943ff848d091e45e44f98ec50d1243ac11c91b313d61f2c10380ab05ea0c728bcc9a712ce044419f91789d8b234c50789d30d16282c3b08931176624cc4fd8405177e24e4604925713fe1e841f7893b186e2be4082830106ca0d7c10e823906d227ac4f392bf00860954068842b028d33964698dfc93a7234c507863113f6234c507876512622ecc4998bbf0b06021c4e98a0b0f52495c4ff879d0dfe19fc255855119c93a5636a87809cff12ac33f49d393a6285c3b28931176624cc5fb80a7014a1e0436a8db59b2e1e72673c4610cb5274e37388d3141e1014082876512622ecc49c8c0912662efc2c180850106021c32d846113a643ac67389ff08fe12ac74a4ce78146028429c856701a2037476249d38cba07ec32d8461020a27ec05180a100c247144f5869f13a627fc24185390ace1134068815513ce010c129821d0d09274e23f88dd0aa603cc2bd9139096d10162028db313fd1a1e0ae815b017a04da341c46119ce1e02202ce7f13f6234c50791930b16163c29b874f0ea615142468765126236d457c86ff0d061a1c10e89d313e608e433f89eb0c561012341c6990d3e282c4f5862b18d21a0c4f9821d0695464e4fd88d3141e20d449d87610d323a9e47d8a0a9cff234c50786a30d16234c0308a0b0f521d846da893312621bfc47b8b1d0b16419c29b874f13fe15dc23084851bf62b72202c8d30ec224c45d987a90f4224cc47b857713f6282c4d3809712ce018423084850c8e114c10381ff13de101475989f691a73a94753893912622d3c46989fb15a72c745d989a7014e029404b8967092e34c42c7915b0e9e15142a186ff0e021e8433881b70dbe3f5473f874691a7282c4698d512582285a469ca0b1ade24c458e8939169e24cc61e808701061a3430f808515a6279c46992c70af6034407c90eb005a464a963ccf716e9464e67b8b1d1766269c04b89670b0e163c338915b0a8a150c16187010f421f2c0db87fe95a7282c6b78931163a1e6c2c18083010e184446992c3258a464c09c8d6f127639ac4988bb3126623dc619868d0c3e269c04b80850106259c04386430c8e1b5414d92c7140e2b4c50b879d1e0e1b5c64087a10e06016c58688bf15ca06dc8ff8f090a621862569c05f00c21e646918ad307b6441a963cd6f12622c745d989330d1a187c4d3809712ce15043d08fbb1c7623042c382c5021a04240f691d691a727fc29c88d2a58b15ec961c5530aa22372960c9a7012e259c6b78933126224ec6198bf7176639ac78387810f3a32043d086d90dae1c0c8608b0ea57f160c31b92bf1b8e279a95fc0a30142020c0ae815506d20dcc08289f3026e27ac1fe8553069a15ec11387a8a57b03e42bd52bb86060c0495cc3bd14c9349e34e82071a4e26ca95bc6b506de1dda95ac3db06060eaa4e9c75313a5427e56e909ea5630d848f9835ea5330694688801901fd498e19b83330346498a947c303066649b61eb83d900dd498e158806ea4c30c2c4965259882a490e39187b6a47f1ab45de521196ee2c748ad85870b1e1c043a785430a8a48428adcb77163a456a31dc29b062a016c46089150c761b6a91dc89512b5489e2a69226a45f15742ff81790bb5489e2d68576a41f15742ad892ca40714040d3806ea06b151c81a51fb8606477a8f8c8970b7e462c3d0850f036a02b40c582c50fea1ffc57288310f9641b40b382fd11812bde3b08933126224ec71d8e9b112e2ecc735847308e2462c3d090750c2606d41628af6a3bb0f743ca51d58f2e2bfc3c951d395ea0f8c3cb51bd8cf621a48de8646a39f1aac8cec2370d0135a636b8d68a2e740dc30986150a5a0644587512b93e6005400b892ca18b2a1c5f78a74a15b1aac11e464b804a008c325509389260be43e550878c7646f282ac54f2406348a64dc0df20b2326c6c4503f81923e027d3c9e7002e005448d4f9f85de49827cec2ef068d3e463ad835d06c207240984f879ea60d1c1a48227021e28ba7a9caad22a229f27a8c0a5014209cc3b9826e9e6710f48954b758a6e161a008c01116e93c5e00891ce9e0700448ea4f0180224672600c01118013a460088f5099ab004466a4c118022304273ec0112159379600890869b3f004482a4d5980223e7a045c011011534860088f869a3f00447ce415180220542044c011011100ee008803a811b0044046403d802200f2681c0111f2100fe008803e93af00444eb4cff80223c02643c011190d336e0088f1696d700447a94b3180223a4258dc0111a412c5e0088b16962b00445b54b1180222c6a037c01100dd2c2e0088b1095eb004457a4aff80222c524cdc1a703360eba4c3c99b16621e5c4c387bf1251261e008899b16621e5c3ad898715fe33642bf803d007e1d645858685122223cc492868f0daa00e46b7893311ee2dc40fd8cdb01f6248c70688ef0e7a09ca66dc011130e237457a4b3180221d6c4cd898715fe33642bf88dd1ab12c2e4cd8b0b0f2e2bfc4c388dd1661336627f848496631d6c37b8de513452c2e39b898695ff1b9c4c349a3890a15fa4cdc011130e237468f499789e2137a4c5c2a32485261e4c387931af61efc4c58928932706640bf498b924e) (ReplayFast.packedGroup 6 0x4c462da84048faf31944a041498c9a0294050808500be0184913854d0b5a3b44242844d0b4e05243eb877b04361ab4120826ea61f03043ae48c5966e23147d44ee986aa15b423f8ee8a61b034418d80f913dd1fc63f882e2a61745d44ab5309879a4c1e177831aa60b0d543ae530393e63b6c4fb53018f4206dc2c552ff8a723a6a236c46d0ac54bf69518c28a5f7028c050805d02ba056c05e8100a5f30dc43bd52f782be309a97ac21d1f392f765ee8d92a5e7131c36a86caa5e31b7c5054e03814e02943888e02a5df1a943bb4477a47211da976d0cf092e484445252eb8d5233d2974c10518194b9e2ad875ca5cb04342c54c1d963a2ecc60e4b3b8aba2cea971c9a7012e0ffc2008ae4a5c315742ad88dc99cf1b7c67352dd92ae25544338bf70d06158a96ccc7304914b5e26e88dc9dab137476a52c1879e10c2927c3030671464e1fe8b369bfb13742ec4ad78d4e2b5a5bccc6913d50d561aa8dfc8c771a642388baa86ab18b45058b7914261a343b0893b1cd641644fd862d14162de4509868d06aa27fc3b0893b1cd624cc47b863b0c3a025c4b38b73161240dc14d90529f470bdc6b04f51866e02f45984ec783aa1852721c4590959354614b84308f5303446c443558c5a018495f83548d7b0d94130835e86ab0d5431d8a170c5a35443ab857f0aee18d446e80ed16f2021c05e85b925ba38747d143558c76285c3168d510eae15fc505863511ba03b44f38b791426021c042808301e643ac3188a0f1ade24f43ef8933187a02fc3ac85df0d7a1b241aa879905e20ed44fb900d076512de2f284b68c7718ec72186650c561ea2721ca0f23262de450992c11ade286c4998bf71c861e0272fc17d0761390e31d877f1d8e397231dc62d0c752e0640780e08c772e045bc8a13010a020c0438a0b1c8618c431a8a0f11ba35bc0548933177e2fdc61e8e5f21d6493c4ff92790c76280c7a889e701ba092450392d913ee0bc41e1831a9ea31d5c08f92528c772de45098d6f12662efc6c480df0a72269c04b89670c7622647a8463b81be23dc30e809712ce190c31d8646a49f021c04280831cbe43ac9278b791426282c3188a0f1ade24cc5fb91b512622c7461e863511ba02a45c087570afe034405f80bd005a348c50392dd140649e496b52dd8c6a18c43ab9252a5af2fdc2a08587134e025c4b3849b0f8a0f5469b524f80c24afa72fca0b16f2284c3188a0f1ade24cc5df863511ba390c3ab80611cbe4b5c31a88dd141618c450789ff16f2284c6b78933177e397c5fb87591ea207ec92752d98eae2cea7a8cb79142635bc49988f70c3a2dcc4fd4e5f97021d5c0428083010e034405f80f30bb627fc1248a069c874b745054b818c622de45098b81143618b4505877f014e02945078e431add2e063188a0f13f62de450986930ec224cc5fb8e951701396e07685b897033d4472d87ab1bfa2de4509868b0cca1d846e3893313ce2fdc60589f70f0a2de43ac80a301420ed41e6862d075a27bc35b8e5f06e602fc5c081529cb7029c0528e5aa593063c8b1d1630a61487645e85309ea3029c05287470f4e1d325bcd193259219343ac861d010a020c04380610c6e4b743188a0f243a16b496c8a0313f6034424b863511ba03cc05e90eb1ea24b843b986b513d64ac41038b7913e53d46043808501064874030864d259218dc96c863511ba03cc87580bf0c62283c4fd85ad1406125c3ab86bd1ea2177c47a8a07163a3d12970c0a7014a1d1c37f870b0cda286c953cb4f12b21e7290ec9ff13f64874964876d25ba187405380a5254e4b843a452a7a43a1ad44f592c90eda11c43188a0f25ba193430e89a7012e259c37f870b0e52286c3c98a17258e1b643ce8dcb254e255c50188670b6215ac26480db13cd4b7e29c8ecea43b18c450792dd0c3a4b7c5018539092e487405380a50e8e1b545ae52dfa5ba4b2430e80a7014a16c44f392df0e8e4b8636a86e1258e285a96fc6ff0e16286c0ef8c5ca5bb18c447c52db92ae31946f3915d13f53d46507805f061e18dc10d92c9010a1b5470689eb1ea2090435a8d70a5b31d5c96bd2bf0afd4b2603087570c9a4b244ff857708a618b424252d5a3ce10ca964d2c90eae021c3168a0b0f7a286c4fd8631141e372c501863511ba12b42d3812b023e27cc4f392d3a16630a2968c45309114b3e0be85dea59318b450592c914361dd434587790c9a1d5c30e80a7014a018462486b5141e27ac4fd92bf0aee27fc23892cf142e4b1c36a87490dfe4a9c323820713de0dac4f983fd1ba33ac46e852a7a54e23d2967c64d19694b263ba868b0c9a1d5c30e806118921abc5078a0b13f64afc2bb89ff08e24b2450b87930e721b5450186430a724b3647a92cb963a34c2964c61d258e397605380a51cb94b1e23891af0c854afe2298484a32718b4505517991ee234266cc45319b12d1e2a08fe30f41274e0648b4691a7123467a440593a6234c50786a308093b161838ce59f061d742a988dc905b028c050836902b5161617c821f247910164e9868b0ec224c45d98c29080a33942c285430a8a1d4c3a7853711a6283c4e9868b14161d844988bb30f5224cc47b89fb177e24e4455925713fe1e843ce82c5036e30f40428083010e27cc76290eb22f2142c25f84610d5615e44f580d1105945e64d3809712ce2b943e382010c8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c4b380db09921e025c7c1491436363c509871106aa029c05280850e961aac4f58b8f0d1208f46e680a5014e052450d87110e921b546c78a130ece24cc70e8bff17ee285c2098e3d0f052e3e0218dcd1872123464189f3171e12346e6847113fe1d9c49c893118122c741298d71040e27bc6e8c301164d320e24680431b9a30e43b38939126230244558b1d04a613041038fa908e227bc50189ff0a9a129c6418b269b9b052450d86991426363e3de8e029ae315345ba8a0298d7188c0f486449873052450d871b1872284c10e83550d521a0261cd22b13f52d061da833485831c0c3cf82c11dcd23e62c0857b0aa21212475c34b1872094a416c2ef166d18f600c80fc880b39143cf4149814e02940a488f90dfe101498f863d1b1e283c30f8dd1142e1ad43a38d710daa07ec8d786448c7b10140a4882d140638b4326835500ba27ac475854d1da218f476e80fc8c7b15341aa863c91d727fc4fd840511f223ac5078dd1142e187c0a4833d105a41cc3268a0323624c7c37f8355010e018496386d5260a15542ab8ec891d7052419e8405105a41cc98f88f90dfe0d544fd804308e223ac260848d0d5219fa475c149067a101441688ab11d64b6a416c8f9080a1bfc1aa80a7014a20b44f389fb18d627ac5a089ff1d8a283c3548e050cfe1d1c50b848d0daa3732762c69d134e025c4b392ec98d727ec20288f90dfe052405380a50142363c1b78a0f0c3e1a3c24b86b51ae21d1c13b81fb0daa08746358644968310144fd882d13ce077c2c1814911f2193437f879b134e025c4b389eb1682010c34e8ec5141e125c908881f114a051c26080d108c24b0c2bf4ec58c9a0d5405380a5010a020c04386a90e9619fc255844d0032154476281310aee108c3b8835e9c5f38bc3c0482d829223e420286ff06e220b49718a0e846720fc11952e386aa029c05286a91c0a1d1c33f8a170daa12346e689ff256716cc8ac4dcd8a72161c67bcf3d0f0120b60a4840506e223e46e88a17105a37344ff482d814602840428083010e16cc70f877b02ba056c87589fb0d6a034408283cd092e27ac2c7820711a230f41904405905a280c5098405141e1a343b0893b1cd6052419e88f90e021c0c67b5199934e025c3ff87d5103622fc8cc90da99ef24c458e89a7012e18540ef81d70ffe206c67b90daa46f11cc74d482d94261014507868d0ec224ec735882d1be90a5e14b829d08713a26275861a905b10145078a13029204944168a13080a283c3468761127639ac49988f711f21c0430f809712ce16bc4fd89ff0c762c24769829b25c64164959482d8d1a1d844998c3d11ee187c05180a1012e02140418967010e05540ad882d01a20db4875926713d6081c91a90e7064213b41e583cd20a5339614a82e296f31d3c3a89236880b10145018a13029223e437f8b790ec224ec735893918120214041808719ca279c0928ed307de0fdc4fb830706be0d941b4836d043a43ac4f582070c2a10ac1284ce59426052447c86ff16f237e2202ca13080a160c0a488f90dfe1e6c98c86ab168233942da4b7986aa1a2c34d8b7891f305241aa8e890d1623e4509869b0d1a27ac507870918d123e60a48e89263a23e4744531f8d1618dc02f931f1b0a284c9948a0f0d2227ac10d8d70a6533614509931d9b1e4c744f5531f8d160294050931f14261a6c34689eb141e0d9c68b531f93f61a3c34e8a0f1b1e27aa8d8ce2d010a020c02e8087060e0c2418089f721d603f41fb908b1da227fa744ce891c76284a773c61f0cdd3a2674483f713ee052418383ef067a021404180871dce27fc3ce895712b6319473592db20ce0414606835f21d60dc48d852db9b6241ca773c149060e33961aa8ce49d133a245078ee714064b6c3d151b19b72279a773cee71426052419e858320e6077c739879e9d170c048d84e8982923a244f58d8f1dce284a744c79f12ae25546198bf7233e284c7448a170f021aa47614e898f3e255c619919f1d12284a5a0c307060201344fb4905860e3b820a4c9f3029227ac7458eb1141e2414509919f12622ecc5a04eb187fa187c34882271d6219ba98ec69d13f5241674489049d1724140a489eb263a255c619919f142637463df8e8a92831b843cc490593e605244f583fd0f36029c052931f120a1d1c3a4868b0f821db4354876f141e27ec30f82271ba21c04381894107fa269c05180a1012e259c43a8de7247a0d3433882f905f60414248815b0f96279c08587fe9ba31aa46e88a0ea63f4c7c50b5327928a284a98fc9f30daa4c8a482c6ff0e121e7c50789570c3e1a441138904829327cc05380a502921bfc98f8a130d6a1d2c3a387bf0daa4c8c50b5325a5c21d72991cc29197e1e02990c21b04f14c7e3b2893117664c7661489f2a63711542565319814e02943a587470dc21f02989c5590eb905260a48a1317a62d0666989f2829327cc1fe879f0d6a27cc1fe80a5014202144ab895b10ea31947358b4113de0dd413b82410292280c98d931913fd2d0643a88690c9a029405082ef1f3a4c4c98e821d13fe280c1398b411da14c7605280a105de3e7459b821d13ce0de413b531b9c3e279c7988b36a633319435a93178a724c56469858682931ad44f98637029227fc98989ef177a16c46fa531390ea21a405280a105de3e7410e827304ee07ec1bc8df313cd) (ReplayFast.packedGroup 6 0x20c8758c8f0a56284c0438085010643ac04b84c913fe0d54632864d140634d46c48d9313ce03442309325140605245058355014602840428083010e281c7dd810502a605541bc8773206519360438085010643ac04b84c913fe0d5432687d91a6519362c1887510d214ac5098087010a020c87584c90292282c05180a113ce41cc2d882ef25f60de44f583cd06320c6c0fd80d102aa04141a58b97044e286c50786af0e364272295c087010a020c9154097812e4c9a1a2c3c3225d025e17684c913fe02140418087012e0064060830b018e0c144fb90eb07861e1c4a48869068a34b44f343458292282c1aa80a30142017c0a9815506f21dcc10b8b68812f052450586af012e0c0c3c0894317660c0470e89e7199e1ef47c58a1a812f025c4f384c913fe021c042808321d60bb46ea4097810e021404190eb15da25244338869099201740808b751b5a021c042808321d627ac17689ff0292282c1aa80a301422e6c32683cd15da406c82b8319063607f406b809702aa16c43b98a0322aa197a04bc94d1cd627cc4d3809712ce04141a283f907f6237421d87c70f8a2b9469b852b0c25193602e810101460284041864c973704e40438085010643ac4d3809712ce0cf45cd830720e610ec4fb85391b1227ec1e18b1f01be11b48654b75810e02140418d3d21d6052450586b305da13244ff83cd15da25244348b7506f237544f34b7585da02940508f2304f1193697d8f4302a513260a48a0b1d4a284c32692c309923b445018d85141e27ec24b8b750afe11fc2bd8087010a020c69e90eb0d660d5405280a10eba3ba446e8241061609cc4fb81fb16f631dc5764b75810e02140418d3d21d62dd4962cebf11a14b0e7528a1309924b0c69e835500ba03f42a9930ea587052450592578d66380a69ec14914161acc05280a11a7948ae71e90eaa38703e48dfc373066d3a966c28a0f1d4a38fa753c0f90b7138f65eb8aec9a7b084c69e4e0587861e0a701c5b311f30de43bd44c993d6132447c8d8e9bbf0ff47ce48f98d2e27ea14ac299052a0942264c4c91c7e284a264c9eb11f213246c7ca0f1b0b052475344c98b5a13245014b13a4b6242a264c14914161abc4fd84c913ce029c0528d8514361ef45894d8583be125c4d3809712ce48443ee48f98292282c6ef814914161abc2648b05143627ac4fd89e70086077c47c89ef06d627cc6498dcf103d324e3268147028a03440878ed1140523e64f381df13f627ac021864d15da2524411814701a24b12264c64d0292282c0428083010e387c2d990eb0d5e2bb41e6894910d21dec1b889f31c7a0bbc98641498292286c6c287bd099123b630f92c6899323b46c284c913ce052450d80850106021c8df90eb1b1e380c35a8a0f13d627ec70688fd179a23e42d985b113fe495c50148f98292286c6c28d8f141e187c7028e0313f61ad467d8a1711da23e496389fe91f323b40438085010646fc8758e031b0a1ad44f581491436363c5078e0d11fe21bc103864d0992279c31b8061200a23e44f980d1192546fe47681491436361426489e71c3e33444ff85b1140627ec29c8b5d1b1e283a476c8ed1b0a05243de8a1aa36311547cc4f438b6204da76ac1051f753b0e068856513fd36160a48a1b1d861eec6c24e3d81460284041857b1c7a05526c2ca131e86285c6c2876b126646c476183551daa3e145098d850ed624cc8df8bf70c6e017c3c28c0b076a27dc1818219067146fe5df84c913ce0214041808701a203e407589ff04924b5c50351b197ee2efc47b84c913ce3d0c50b8ed51b0a1aac1b98a0f13f6187c3c28c0b076a27dc8fd89ff16e611c40fd856b2163034419d500781f215fa7a1ca17010a020c04390eb14260f346c28bfc9dab3b540a48a1b014e029436a870b0e8d3b565098d851c7d3b2611e86809b0b36145094ec39d861a2c7014ec3942638147618a169d8b03e419c4ba58aaa2e92761c76b11da2b8a72ec3cd2386395e4a487829c7b154c2a6813699072efc47b8c829b9b23dc61e91be937f0d5470e875c8993132485888fc91db052472e8a1a8c7f2bb487544c98992283c30f814914360d54042805f0c7e37343de8a130d1a361c36a870b0d9a0a2447681491436381431f84c9141e187c6e687bd14261a343b0893317ee0d5471e89ef137e3aca71eccc3142d37360a48a1b1cba401c701463f8292286c4768e05142e26fc0ef8355010a020c043863f0eba387487590df15d926fe2a6854f137e332c6e64e1d83be0c0c18089f713e60ef41f892d50f0518fe0a48a1b0e1623b41aa808500be021c03086d50d9a1b2c31f89ef1c3a137c7c18303051138761aa854f1da918fe0a48a1b1c0a285c72e87bd142618fc3b0893d0fbe24cc5fb86d70db2077c04b8967040e0f341ea8e1c9c5b10cc21c82bb05c538762198439161a0aec42e82e29c0b052470e8a1a91db27fc2648a0f0c3e052450d8dcd0f7a3974701868b11da190a701c1491cae286a6e6cdc71425132626489fa9ae315642ab88dc99073d0c2b14c3985de0d2a5c7c8970b7d13266e681491436363c5098b8f0f76285c3b5893317ee13244f586ab1d861e02264cdcd171e052450d8d8f14261dac49d8c37127230244998bf7177e23dc0ef87bb142e30e402191fd028e094c10389ef099227fc60589f706064b0c59344c9934e)) (q (ReplayFast.packedGroup 6 0x16fc162850f1a513f6e26e84aa9fb3294417b8a4e9fab14e47d7d2010f013e6e540820714753d7e0e4841c9e9b17842ec819b02fd3d0e03485f89e4703140bf4f0180ba1ecc6c787ae9dd3293c50f8a511d870fc48764ead80ba00547804b038a7a08045814eab87d217842ec819b09fa17e2752c1df19e234ca73bc23506b939be0d183ec9c9b0dbc11f4e1f8a721f6c3aa849d093621ec7464e1d883247e26fac605182536d6177810f01ba077c59b8d53028136b602e8017002a24aa6cfd08b1465363e0e48b6485af0b5c6c2c05d1b3d227e3a7889e9ae314e47ec48ed8d1e23b203fc30f00fd278e18489e28beb01740cb806e8be317c403585f49a7b150473b4d098ea2424a033c02300cd2266011889899b300dc8eb4cc9861e0132649c6df1e9901fe3cd807e98af00d47ea4b9785e246b2591c3072375286e2a88fae942f26548264a13870a3e2a507c6f3231d282e2248fda940714947cd49ff8d2243da4fdc715239d27de18391b893e70b3c14449ef8a364c6a328c65119b127ae06291a893cf017400a80171221233e0628b228a57017400a801713ad12de5248239158d0d5607680ce8293017462b40a7954a419c558405d80ba27ea052c8291199021e61e8d9881070fbc3cf407b88063eca02fc21d1f6501760a48a0b06aa029c052852b00ba284c3578b970cba1d1c3de81fb0dfe286c25b805f13e6020c4f78d3d06d60c044f5807b03be010c04289570f390216411884b028a3324129407b8292282c02e8a1300be1abc04189ef00f6285c2958b970f7a286c05280a70e8e1bfc1aa89e720e6387c3ce89ff0a724b72041c8cf00f638dc50b405f80ba284c29583550292282c357865d03f601ec50b80850106021c467895710d2017c87588fb879a389a02fc8fb13fe01745098d3d13d614ac46789571bce219c25b80a5014e052450586af0e8e1bfc02f84610ac636143a78def141d23ee02e8a131a7a27ac46789571046387c4f381df0086324a25bc8cf096e2552467c05d142614ac5cb87bd14360294053814914161abc6da44b780ba284c03d8a1717ee330c4f78d3d13d61a5c6c7424b847a1a12030cf5f0905017603d852b014e02943af805d0d1612dc3e0874c80bb01ec50b805d14061d844998bf712622be4030805f1b5a14ac0a48a0b06aa029c05280850106021c3ae82ed04961d1c35886a313d6283c46789f3044e0d1c1f889f70606330c87548cf80ba280c03d8a1706aa018402f8dad010a020c0438edd21c243aa125c70b00ba280c03d876112622ecc030805f1b5a1d7c2958355014e029450d87c10e921bfc3cf8e9f07fa4c0a02ec07b0ebe14ac05380a500ba286c3e087490e9a1bfc3458e3a80bb14ac0a48a0b014e029425b8761127224c45a78b1d0e161d1c3518a0f092e0174467867080bb12dc03d8a170ec224e45a78931163a24f43ef81491416029429580a70e161d1c35889eb0d46283c455805f08c2125c25f915d0982010c296805d09d60b0c113824b1e1246640eb81b7086d233e0a48a0b014a14ac05387470d46283c2e8c74f1a6112de29580a7014a1a2c3498d090e8d01ee295805f08c205245058ead142601ec50d8d7b1cde174425b92ff13fd01ee0a48a0b1d5a284c29588fb0ec224c45d9807b119e1e641ed8d8313ed233e50985d1096e160c988407b8292282c7568a1311f61d844988af90f361dfc02f8355010a020c043806121d635c435886a313d601ec50789f7119e280c6d68edb13e60ff41138f9c9b5b11442a684829ae305245058ead142623ec29580a7014a1d1c6a5c6ff1c7523ee0a48a0b1d5a23ec5094c8f92721d925cdc1d71a952e5e0a48a0b014e02947554b758a9a1d72569d1ff22e5269e5df8d9292cf034c18e48fb8d2623ec50748dd999e16da02fc05f0292282c1aa852b0cb5017e0a48a0b00be1abc509405f8292282c351805e81430c1c209835c80bf02845018a0f092e1a2c0a48a0b06aa1ac429589eb00be27cc467866103f61dac11389a712ce24e44988c09169e2be458e86710ce61d3c3a8862718b241fc38391e11231017e295814914161ac41aa805f0142280c5078be5163a0d5469885371db9233e0a48a0b0ed624e44988b4f15a50ca62c780a397121e82050c14914161abc50986a3141e1ac44f5868b010a233c4f7823f11ba26fc4f982270292282c6b880a1020a1d9c4988af906960bb465540a18292282c1aa852b0cc235c405180a10eba0ca41928152937f0c04092836906c123760a48a0b06aa14ac3308d7103f6284c4f38043171a089c4f983551db9233e295814914161ac4187814914160d5402fc05f0c9b085c330452b82924bc2264c3011ea24ac204bc9650d9901763c08949186639343c0894d1cd6250c449894910ce14ac1878097099227fc3bf8355010a020c02f805d010e19344f9836b119e280c29c856501a20cd41f583850eba4b8450390590c2a462c0ef81d7015a03847f68166919f0d54467464d812e0d543268a03119f35c43ae464d8a5613244ff80970f0225244338c65129a39ac32680850106021c29c856501a2233c19a837713ce043c7dd8a0725c226fa467c355014602840428083010e0cac3ae92e1140e3eec6d088ce8c9b0d543ae864d066e0ddc6fa464d8a6e3b0a295c52b010e021404190eb10ce323a295c087010a) (ReplayFast.packedGroup 6 0x50c61778afca85f21cc499876114e628c44168aaea85b0f7c037542b89ee120aa14cae9068d509e4978bd91f4d509603784d51a3d508e18186cd0dc62dac8e7d26d239d50860e180c5026d507e246849725d62b2a480c68d12023b9a6fec55b1bf950763ab862b0b4e16942908e4296072c7c2b58b030ac5506e1f086f90f2922461818890a8334e7c19c5143a28615faa0bc70d0e1e3ab2a0ac7490e860b1c14f86b105d5504e6c985630a762aa2a08c17b1a45503e358934aa81b0bfc403540b8c0a181c89554098eba0c1401f540781a20572a02c759066d500e9b785af257950062d793f901f215ec27e8cff1e064ffe107833aa7fb168c2d284a902463ab23f3c1dd03be1f9a9fdc5bf112624c29fcc0f913494fde31586a70d013ffe0b08ffea7eb06640c153f385aa08f29f6c60727d94fc6319892ca7df1eec9c353ed8c0a36129f5c47110e14fa608e8382a50f181c30293e904764a1c3ac93a70d114a1e11d9286a7d30c2400a823b25c538161e18e0527cf220c1c753e59056059a4c1c71913054f8e0ef83cd1c594f8620c841b002d03f62be8bad01f94f7e0fd8012a7bb08d41b153db8d321daa9d2c01709464e929ecc41b024e0d922cfc7110b3d4f5e26e86caa74f129c01f5287a50e0d9497193a7275e4f4401d528788364a1a9eac3cd08654f4e16b868495af18ac56b53d1894e1a229e7c12b275d4f361658748a797073429282d92793005400b8926a78f072c9e050b59e260b8412b41d983b242d29e2c12b0ab216aa9e1c5590aae249a9e0c7130e2a3ab2155c74b0e860aac17553bf90761fca9dec4dd13854eee18083671e1d4ee625384a9002a00fa9dbc017002a006a33ad3610a5619d43ab85aa9bcb08ec6f285aaa76b02ac08c47e9877a1fa487653b38e421eda9d8c30106ce39da9d7c63300754eb659880ff00d208629d5c04317194ea628a84aaa74f1c943938eaca74b3eb42ab85aaa747104c3db53a18e1e0b9c3a3539f860a249a9cec5390fb54e6e14486cea2d349248b452718a7249c43b053999df61ec438b8eac8f231e4419a80f515e94e5e11c8360a72b2f5c3c28765126224ec5d98e6b1c321e829c9c7410e6e0aca9c8ced1244e068c27f806e906f20dc2ed538f8a9e348c41bc5d902ea1354037420d879a08a4218831921120914118883704194e3643a88090c4a3a329c5c55b0aba2442751c5ad1d454e261ee8f4e9f2300f47c8538796364e1c3ca87930bda3c0a814c4712052184a9c3c6f71e054e166058a7ca7070fc41c6538189561a229bfc3b1038a06029bec79926f70f7c9bcc3dd00dd4dde3cb879307be30029bac3dd19fd4dce3dd91d49f03104c05087b706ca0db47c053718666385c19c536f8a9a154c2a8801a9aa30a746a84f1385323c4a9b6caf50f314dae1d39304a6d31c343878014a6cf4d9c31a88eea6cf1b2c36882d30e1a4cda9b2d365148a1a5455f53658d1a1a6c523520395861a6c525405d80ba480a931c05d24c54a3e02e928ea3ab01748ea401180ba004278bc05d1e2d3c0e02e8f02980301746004e9180ba3a4266ac05d19a9304602e8c109cfb017473e444380ba110a6f2c05d1bc9356602e8d589a3f017468f401580ba005200bc05d002d3eb602e8fac99ff017467f4c8780ba321a66dc05d19b52dae02e8b6a9637017458d4b1780ba2c5a58ac05d1629012e02e804a96cb01745b2406f80ba01ba585c05d16152bd602e8af495ff017457f4fc98a723f229b1c68d04122dc414e8318a6c301746c28015002e00fc6b5535f8c3e1a34321535d8dc21b3a9adc05d0bce178c037535981f2067c0d091df0eb615ea9abc2ad04354d561b6902ca6a7017400b89289ca3017430086031ca14d4602e93510c0e181400a4dd78f8e375c586535180ba3eb4494534f8f620b5c1b2534d8eae13fc280857ea697017410991c50cbe13fc93153498b423e3a9a3cb7715f24bc49a2c751069549b602e926ca6870ab49a0c1a707d54cfe15882af06754cf687a91e72461458e309905922c54cee02e8af50d994ce602e855b00de2c5c26885d8a66f017400b88ee9b1f01741b086851b1e1a0299ac51f266715542f08ba50bb24cc60cd8f22a65f4cb42d2854d0ab203fa996c0bd025d3d5e0e68f56a657125429684c2a653089c348861f040e191c47a88ff15f2213c437834704a2109c18c53278f4637a477353258bc6177a98fcac11b8e28b24e1c6d113861b2a98ec05d002a005c471531ba60a1b3a98cc3f11d194c464068818a61f1c2c367930d8f624c161688288a60701742f485eb1e063a428e9c05d23a61e4a97dc1a506694bc611386970ce1443e3ac87570396443a976c51b08aa137a971c12b06c94b861858922a5b712ac96bc01902614b5639387b695ef1a3429d8af69e47070c79152c7874e1b42961c61f161148ae16c82d10d99475e3518680a39f05d41d8483d81da047c0ab4837907a20da8ddc41b083243aa8dcc0f1019d04a60948088a34f469c4a451ad8392033a8d4cdcb0a72255c4aa895b10ce31945fb8e6b1b2636242c387810f0a184c2398193093a1b648b14e2f8e961d1429486d51c5e184a8ccc51321dd463e08d8088a2ab01345285137853e0baa87bc5390a76295c2fe8a58a13b08ec34050938a420522839c2ad0755413689b92309a532ecc44987a10f3a))) (q (q (ReplayFast.packedGroup 6 0x53d66988a82a9e72ac45648d31152d534e7ec94d329e30e4c1ca83bd29df0fc453a54d39fb225f44de8a8114f229f45438a6514a22a0ca699363227e08aca76c7c522ad3f667728fd8a9d718c45ff914b1f0940fe3ad836506ba0da481f54e980760d7aa73c40314d153960e3945a8cef19dc35b8367295209741b146778eba19dc1b254e3976637fa946c15d13764a340ac54e187ee2a02a6fd14b090a13f42ec54dd87ee2a1aa6dc20714c153662f28d0ca9af00540bf5103950e29d41f89102a9a72a145408a7914fa534c54154d595862a5c5648acd1562534e24b8baea9a321d46198763150a3ecc53954bd8a9e3a8ca5e85a6872f1abc242434f869e52741cb54cf85a20b2c159549d88a6113c2ad86d124562b741d385e1039a5272a66c4150c02005aa65c2850da153263588484a97b17ec756549b8eba0c2c681544b8c9e1d72244ca7714c60bbca254397891252f41a7949b0cae193c9ad854f072d52563ac9494872f0a143ae86cd0e660e5aa0bcead282e136c36754c79562298453a882d14653d8e30087211ec5531638586cc9ec317f47b052d186064b42a61c1c91d591e9658b83dd1cf90e5e1d1839705650d3e24487a50c9e48aca5f834ea98301345328a3b14a229e45418a7d24ff288c113927ea97f2ca450181cd002d0d3e244834f0a9e3442a4bc56f1a210d3e1a787a50c9e12246888575083e48aca4b8422a96f013498e434f8f4a193c244942f0d5e0d3aa17c5cb0f5a1b2a912ccc314bd0d3e2448b29296e1e94327922b297a153c2f385750ade1794a5f834f285e4892602cc05002950be1f7868b083a3d7ca1781bf02aa09b40ab52258f4a193c91583ef0d163de4a17837d1ebe05621a7d22b07de106c0f1875d289e0c241a791bb26a64c7401c815d076e48947d354bf89122ca4a5e87a50a9e193c76e922b29721072594c55b165152f66888488a9774bfc49754b98eba0c1404454b78f4a193c24485550eba2ca4688856f0b4a52d6063803a9653006426e8b28a967013454454b1954e298c7528a34a95f2a9429c8ab0a95b29ec553807f14a952ae0d281a7067152a61b39470976b2ed46d454a794fa043c5115151a2a2440aa52c0cb0bc1528e53d943f1d3552861808338a2a31e148a88948a93f0da4a3847a589121e940e685cb2916526c56e949d8a4a005aa4dc489293313f424247a58f4a1222a4bc1c9038a022418480ce91070f0c6618883071950bea178a87159a298451983b7244950bea178a23150a29441e69224a85f0ef43c293cb17ee50bc52f5495819e0222881ca8714ea2b2456691031495524e6058a80a2a321d46198763150a2924563915114e551ce00a931d217e4d4a3d2c4fd0916452c242854f0bce178400c87a4a79b0b649e6544f861202329e5c76112662fdc3c2922514652ca659485e0a58f1d845518d93155d2ca60cd87a5838a05fa244c3ef0d1612243d2864f24564b1c23f944f16524f2ca43808d28e52ca62a793cb0f5a2ca436653cb8a9e348c1d28caaa58f4b1c0e684890f4a193c91593cb07de1a2ca41948d0a4a005ca39c6af29214f2e3d2864f09124b1c3d6948d0d9a17541d18caaa58f1224a4192c6a5a349b419c47a5a92a4b442449493292e1a2ca2794870a9e0fbc8a5948d0bbe1bfc29293cb074e005c36889252922187431889e70f4a255c6f38cb328e64edaa4ac48929261eb4a4a549789120b64a4ad14b2919524ea4792d189120fa4a2492cf258e4b44a468525002e121aa46c6cb0d9e1d5c1d385dea5a30b6456e808aa58f17642ee8757258d122624492d1289e193c915948d0845524600a9488a91b4b44a2784890c9e48aca468a030f561eb4366946305120a7c3a4548da456348c7b6817f00d24c14366870b08454b46244864f24564b440e68a03002e277aa36c55528d94b46244864f1bfa277a7b6c55d1eda005284fc1c5011215742ed49dfa90652342414489a5a21224a2784230912513c968854f15e6005ca4787ad213e277c242548f8a9e452c2ec52d185b2427ca45448987d25124a45848928ba1764501852525a2277e036931a89130fa44ef80170bbe12243ab948d80da270aa45c2d91f624c6aa44c9291da6249aa43c0150a3a4b3e2ae92ce841b25ec1064e21860a3882702c2f11c0952162d585a30b6227aaa41c4f1089e120a7a9ca6b1ea62902a40ca8514be0bc41c7547f9b3e2982a3ec3011ea20d82a3dcc4f12d951e6a1f8a7d1b42288aa3bc5370ab615744978e9b125143f617890fc972b2e544be547581261072a39c5ad1a0551c61808336a8df3e6c528546d8bf6005c00a8d02a8d72a0456290f9145951a622684aaa8cf518c3a4876d0f8151961b98334a8c713dc29a527d8d5a49f2a30c03b2561517e30085d928bb156c2ae808c93bf005c00a89df0911516e05f9444a8b3252c91854578ab61574045545580d601b41f554538cf6190aa28c3cd14b516662cc84aaa89f07340e28d22a89b02144ab544b949a2b2c5678afd14ed51260e681c50bb9511e0268a86a88b065c0bf52098a3a48226b6cab3159635b454c402980521d82a21c15902b6067408054419506297488a8a2ea87f29f429c8a7aa87b18042ee543b959e3a6c5535439840e2eaaa1bc375066550d65618ac9149629d4530932985de4ca2a19cab31b262a9a47fc7df11fd) (ReplayFast.packedGroup 6 0x3ea446a8b4f25e21ad49b34f4f8606512a70bc0cb28ee153c18184611c2e15cc7a7914b259e2c9c34586b7060624a447989110c3e2eac0fd91bf1bf2246a7a7c65709024b4270bc0cb28ee153c2bd8f4f1c2e553635594f89c2f195c24086a71b4a385c9474f4fa8ee153c2bd80f301f64af40658303069e3d3caa684f1221a176435b892912363e04aa7cd031a413e06488808d0116249401e952f0e164edc784810f1f0224b2aa6c3032a993d3e181864f0cae12046ac926d1e9d55369368f4f00dd51de24386af28ed53a61b594e8a8ef032c18184610d1651dc655551d8e165092a6bc5dd07421b4284acef9090904c684a81308197032ca8e854f22a2535c1cb914b00da13f4aa585ad0bb2443430880930e1a4e6a7c4c0931f11552e2a794fb0af55526a8692b0aa8f255c7c554d7869e032ca8e91510a9e452c24294df00d613f499286030c0253eca6b857b0e461db43d85545957e291c4d98a5ca323081c8c889b2aa8744cc605554186020dac4db553f87e229c2a9ec8652a732be4a9a551d890e454635780ca93530dc41af40cb9352032c2f28d108197032c35191511352032c32b868b0d6234442ba951d2a722a12a9dca95159e2abc754cea90f4154e656790b7159954763b0893317ee54e4a8e9532aa732a1c81d8ad0aa3b370c19c830506025472a9bca85181632fc74f55318ec624cc5fb9533288d528e75a94a2a2a30d3c4d480cb1a22153c327868b2a622a1456686b12a6e29cc1de83f122a154de8fa875d1ca20c240455535844e366aa98c9a9019634442ba854f0cae193c34586b12a62440c3ae8309125554c63b0893317ee370ca9895338f0a0ef46618a50aa633b7419c83052a3954be7b08f210a4612b28d3c3bd079a29428c6d1a71815277e55292ff156126a64d486a3019526a606589a913be1ac43c98799076a195c327834f08c21a2c3978f850d9a13c426d948304f60a8c781854f1ab227cc0cc81a30bb644e48c68a85159e297c1fb82f12a0a360a8c6c76b127224c449e88ab169e2c743ef918d009a29e451d8a83151254bc2d7859b0706288c1b195071af954be544897d0c2229f40d58d3122ba44fc24b874f0a8a1c0462b8670aa5b0fdc53c552b9b0a3ab41b155298a4212b2a93c0d102810316062803a9ddb3bb45444beb8aaa2faaa68cbb52875518e1fb8a82a12b072c0e185dc976b425455349dfa8c6032c32789df0a9e48844d486b11769518e065864f13be153c91089a928c61a8c34587c12a4a1bfc0bc8d230bfe53425dad463176a1f04a924bb58dfe1c3c9b4931d27924cdc9a98925176a3a7aa92d4150d995346a68879d12ae31946f38c330ec22a54563915d155d5346567876129a224c2910c4db2441519e17b9466aa47302c5445521a63a360c9e454f186020d9c19954d19c762b2c5598a99092e456a9c1ceb5151106d61c9838d036a05a2928c04b06fe09ba865caad1b4228ba4d4cd7b13510afe1c982bf071d26a64d4860329e12e7600a81731f1a01ba4d4c0cb0c9e1c2c366827b13be153c57986b11ef21a8c32b834f08c21a2c3ae8f2105da26a492880a901820c1406380150af60df415a8f8d0b72440c0a98d5903a2061c5ce8a8514922b1c5398a5f044e0fc469d94d111192e763b18933127224c449d8c3d10fe22ac57c8b1d1cd646347a98b9d219625f44de8a791476294489f903721aa4a6c6eb8ae4a1970ef49c14b9d94ce28e453289791372293c89f9037077a432a4d4c75d05da0cf476e8309173a26a4491892b11c6006c46d802f125223bc4888765077a3af478489331262461c4748f07187a2c740559037227e432aa8fc37d02a554761769250aa37125c9784f5394fa29ac1f88f52aa33299c6988a70aa2f2a8454d8d3115155456034817301160a224efc0cb0c9e277a9dfd3bf0415544e1f88a68aa230bdc5395187a30e1d8aa87d50d0d793a5e29c82f71d2d51e6a3c8a64aa1b02f401d550b870226daa84c6cb05a61b42a6cc6cf01260a22874c7231f613e3639182830d99204e18480888f4f3c9c3188f6717fe180c3d389690d9a0b3c2954677866a09a419c43e985460ce2065c34f0d1643a4a6c8d7b07d253e4a64806b00da13c424394df0bbe53ec886879902be3e3406280cb22720ed477c93690cee4e6c367809304f618442d7950910262a145118a650ec2077c1fe8c2e90270fdc5098813072154265448acf14ee1d8417b83f1126621fc1c543e98eae153c65a83e91f09541e1fe8a64a1d343a42a78486aa0b204c1c6550387860e4aa33c40315f943a6a4c90e929f25324035806d09e2121ca6f85df29f644347c693690d9e0a242bd809305ce519a0bcc17901114fa61b2835d27d200eaa80cb5721cd2d565aa8daca9ff169ca7ec12b007553ee2ec94e50bbd53e68a586b70e123762a7bc9f306c943a6a4c90e8a9e30d3c8fa4b55802a4cdc98e935321d623cc1de8b54a9d7077c1de83f123d9534ea2d8338a4a3244447788e3125224b41f88afca1d30d3ca75870b08c21a2c8a58485090e537c35b86cb0d9e177c928806b00da17f430e875904f627cc0af8f8d1e46516c05483650af616e4a2a94651fb2534c4cc89d914222a1454a8a73158e2abc24b83f129e21f6c440854310ea22a48748e8ca9a71d844998939126230cc47b8c3d10fe22ac58e918d29a5)) (q (ReplayFast.packedGroup 6 0x534499984610d16277e4ef94a315462a148c68aaea9a348848a8844f0ab607042f0810101961134230868b15ba1bfca6889df294654dc56754d183363c8c2d554bb976a53a2a4bd35329764eda910c0cb020213f4a4181c10906156c2f0819b0c9e3ca6a65806e872728fc1138a68819707041a791f5019506ee968830305424882065c0cb0d5e452c2a781c10bc2057c08084fd22f63a8c35a8f79257e0e5c2f2935b0aea179c2b7868b15ba2c1ca8494cb1f0a1bfc386827b05460a8400b8f2303760554a688c4706720e4c7948ad087270bb4a6883932576525c4ab895510ea379c7a9944b29f22fdca779492a9f3291c56593251f0d53be30f8cb2a92f1e74a4b43938f0a250c5d9887d0f3a0e4c54454d1a88e52cc7239532a2eb53bc5434e178e162b72065c34f019607048fa40cb820215bc2a781c109fa385c065917b0b45032e70b810126b615bc2a781c10c9e11fc0659175299552f601f803b0b5145d64f785a29c2f04042f294bd26b615d43458e170d6e114c2278add160e532c37f82a122e9525e1de8a889c2f0404a5e84fd069e118434580cb1c2e53249ad8285292e1d648e3817d2a0152f6080834f0d16193c985c47f01964c2ca4bd35b0da2174c8e3955d075d4c2e142935aa4131a942454d0d8d5e122a0e0cd0d0202172c27e834f0d5e0e5c8bd92bf091615bc90481c10bfe5424a5e52098f7a554a0e0c1011a1a1abc27e848b26b615d42b786b51ef24afc1cb86a90b9611843458add160e48247c286ff050a18440e581c102aa4c2caa08f29158a2a645658a4d15123bb453b8a35008639d2794c79d12ae256c43a8c651bce39ac7a98f29289729e451e8a932a6a299a794d15d1e521852985d4b3009a1e7453c8a7d26162a0a963c2d3059e1a228b9c1b122e5343668684530202172c230868b15ba4824a8486ff2abe005ca25860329a21e744ab886718664b1a4efc9df1599512e68681010b96114ca849209002e180c2f28b0726b60a84142955f08fe15d456e86ff0d161c24a7c9175a896525ca549175159e558685f8a88a2eb3e2c71d8957152a2b1c8ba8aaea897512ca4bcacd1c762b42a25d5331292250c6198bb30ec21e745674d0d82020d3c06594970b961724230868b1a1a1d6418586d11252340c142801b26b652ea686c5cd0b920ecca25828526b634329ceca87152e2b245588a75154a125c17b939caab7556c530555f8bf617fc00b555b952e2a945258ac3214628caaa9c6010c061ec438c8016a9a7180420480169327264ca6941018202114c227840aa8730fc4540537994aa081c51f53678f3211ec9bc5221a4da0eaa7b3c3fd14e53c5e6148a6e9de308d416d4dff8a7234c23d3c5170a4a1d22205c55b221a4884a84801688131ef477d41018f4e102408080cb0d5e452c24385df07421b3c385872f1e2e102a690c3a90da1209e41386d08f4f0d3c20487991b3a102e20486af0196452c96788f30d6a23bc354891108c2385c491820721ce23d45d9808d011600ec01e810129be44341cb806d00d60d3c2e8875906ca554a204c0cb02021a2c2058409299213c496785df12520e8436786ff0e1638ec493440988121e9c35b47338eb2175c778440b88121ccc3d3810101960d3c230868b08165324035806d09e24b3c8868929007a00ec44388db0116244449288f3011a1d8c49c893111562ecc58e85d10eb20d944968c29124e17f49db84971e1244fc5d784bf0a5a2d4a2e8d51d284a37fc9e4440b88121ccc0658e17069e1184345840b0c3a1d641d583ad1eae1b240be93671252248ca1c88f288171e9c20487330196385c1a7868b08c2102caac9500881711847b385d7075a0c2ca8044098d62193c39987a70202032c70b834f0d16556c88092210ba212b47b385d729060eb4185830725c224a401d802f110e236c48888ef124e2494495892d0ec65224113840b081230cc71d87010ff634845f6891b22ae080c9d545d18e1617f4aac86cb003624a448888ef124a175c24b876118ce24e4498892d169e2c742e892f0aab7193c399810101961a2caad8cab2abb0c2c1ce8929124e352e6a586ccaab7040432780cb0e165564366808b131632aaaacc603061605f495294868e6704042ec84f129921ccc70b80cb0f4e11843458b3b2a0324a449188f3122223bc3b582072a01555e47b90e68e67032c0808837050a193c36686572aae1ccc1595557819604045af8caaaaab275420087fb142e216c0ee8e2c8f4f1e9c35180cb0c621a2c8a58f67a59e1b2c4948d4b124d1e9e7b3834f0f4e1c6c79084aaaaa7521c87593c9225636b497e9336aaa3148429286888203153c0808486aa5f2b145268a63265229da080c6af020153a65658a4d15322acc53b91d91469536e12e82daa8ef536c52541018aaa153c2da8100a64b0ff453841018a9e385c2ae848300d6040429b84610d1624a401c892f124600ec044802901ba078c0aa891a9e9f54645354f2983be28ba70bc0cb069e0c0ca3b8e1709fa15d49ad926d1e524b4270bd4770a9e032c1818e171e9e4c942b98773090a0cdc03686b504314c9606594770a9e0c0c59394770a9e15ec07992bd0196385c7a78303069e452c24294df264a54bc69085fb095a53a44f585a6aa5f153c886857b01e64af4181952f0eba53a430e89251222246c00d892d092e) (q (ReplayFast.packedGroup 6 0x347aae4cf232945571e02284c4ab8b18d426e82a4ab87302c54155c1981629e2ac3c3052b0d56fe60588e2ab7b2b0c961cac9152e4b0c55251ad861617248d68014ab7718d426e930b0646122a97dd2fb00dd56e60ba85e0a39f0c0c8e7806eab6f1d5c2e794caab6b0acc72f81fb0c762492ad9c3d705d20a1410782b2a9130c0c9369488ab4722f4ad153d7925218d49eb55b18aaa05f418585c9180e0ecc2ff8287002956be18585c8ab5b0ffcaa955ab8e02127433655a99b6228c2ad3d0b715095696208840f22a1568e57286178a62075c30b55a182fa24a2acfcb3b125146be36b91af2a612b864ff8ae123c5567604186b6a71f4d6c9c7559b9b8e288aacccdc71465565e9ad8785050a0ed464f5595860649b4ac15593851601baac8c09b013a10daa22cd231bfa547c93581792889563e9bd8940ab1b01345405337802a4cda964cb170aca1854309828b2591562e2848612a85b560c9c4942cab133c0c3cc5587817e0ce2ac2c2c70d9d560e1d683ab02ea55eaac0c6e12ae20a141ee8b071cbe2442abec3ef28c655f4992557f87de0fdc1fe8a7b14d255f618393892ae13b9e49d8e6b126623dc0ef8e890c3613a49af498f8c6a263a112c2250e063b9aabdc28500dd55e64998bf7252955de5fb9278aaeb00dc01a8670aae71b84ab8828507ba2c1c72f88f2aae32c5c41b556f8e060ffc3cf556d89aa140a960c2e1258155ae7608760aad3016c58688bf15ca14c48ff8618aacf1a2c2308dfb019555961508218aaa74a54937553188e61b5c321485790ae34e2a8fc0f324d5519ea338215162e4402a33c2ad0dce18b478184d5138525be58b8798810725bcaae86f10106519c3168661042a2c5c4e1910109aa3c0aa33c96f2aba1bc431686612a3e1e4c73e82ad162d483e08e803a9e3318943364ad58a9e2b52771c6d515d92d260cd85e08687125c1a18f1892df554caae862d0dbe2d244b78661042a270c26e939f124e3b662ae875c92df2b4454486df0c5a557453182f1078619845678a630d1607ec4b74b498dbe18b4aa9955d1692198410a89c309ba3b8c76c89289dc755745a486df0c5a198410a95531386135403785d109ba1ac4345920f0602519ca98862d0dbe1d8c1fb8ee30dfe1b344bb94571db954c653c8a8311c629ec53e855d02e603bc24b9565019d519e2aa8edca41f270c26e9531241e559ca338ed911dd559e9c58eaf122117462a785d0a41f483c757892c8ba303ec2e8553191c63b662ae8eae9693554c36f955d2a622b3452f8a8505e20f0c31683f71db221a45a48b7a9db322044ab838d0f3e09ec76c5531aaa61ac43459530aacb041493851e18c4e4782ab1c04d150544ee112913aaabb1954065548987621b0496785df0eb6156c1d683ef2911554e36f80829ecf3d9c567554da6b6348a9a9c4170826105400a9352a90f521c59d543185de294ca8d8a36a6a70fbc20a84172256279c9a99337286243aa609c601182554de54b84971561020e08080830c5a19846a587a52a3f18b4358872f012d1e963d287929cbf0c2c72f4d4b9916085458b45d1a6b615fa2e4c17d1676471c1d685e126b6069c244c4f30bf1020e08086b1010618b49858323279254dc316930b06464f240bd8d4b07de104424440838c5a0c8c98586b10202020c2e8915102f60734a8f8303184e471c2e4551f839a352e330834f92ca0d3c10b45d1810618b435881010d16352c1818661042a17447ab85c987b249b4a1284d50e62140c2e4875c8ba318b4191930b002e0054a4483ef0ec224c45d985d102ea0f646134d4b8c5a273c6a540838c5a0c8c98586b10202020c8a8951f2a6f0c0ca9b551f8c5a4c2c19191510cc205ec4b28b07042e0ab41d8830b1251454600a935281071a2c041830322a2547ca9bccab0ab61574044551f8c5a0c8c181930b13ce005c00a93b7124a1d844988b1d195614dc69851518aaa3ae2041c62d06464c2c35881010d16020c31687610cc224e45a78965160e1b3436886ff1dc60fbca8f915102f61d6c1d9515189aa2594a8f817b0bb645444cd85f8aa3f25944f38015276e085c4778925092e0ab433983ab044e4986183926086471c3c1915501a4563cd2041c6b102021a2c3b0893117665404316930b0cc2259436686ff0e1e020c4b2855522a205ec92955018d161d844988bb30d62040431686610aaa4c2c4b286cd0dfe1c3c3cf83ef24a605ec2ed8f71075d41ce8398216a94727bc2d55253802e3ab4929530b89b61c343655173a6b61e1430a828b22e50f4e1e9878495a71e843ce82c526b61e1430a828b15a53a9e2bb8ea70afd48868e3935aa2a3348c1d782ad26b53d0e0fe82f3044207e2794c06d1e852fae0e085aa93bf1f2c42a46579592292c5668a7528622982327c923125a2444494943111dd0d3e15683ae838318bc01d410181961aa406581c1069e3c9c080448b8ab6005c0bd85e08203040432785e509fa122c35180ca8c9f032caa68101069e1a2c327930b0c9e070408084fd08c21a2ca4184830032156c22685e103363ca4791817f17d6277a065c0cb0cae040427e848a9a1b2b1c5248ac118ea297a649c3cd14bd195e08084fd019634340658101294648848a88657162e324c58382a30f2953e61fb8eeca9d33de4a8f54d1a95617e2a51d22122a2113422780cb0382) (ReplayFast.packedGroup 6 0x1cc44798635284945ce58b85cb0b9a112a7a5c68b22e63d2caee868b245d3d2e34591730dc2040430f8f4b0a9e1e643c9926b0e7e1cbc0d18761127224c45a78bb31b2255b403783dd05461b343ac87a11f160fbca874f4ba4de1a2c3b0893117663d2caea526f8d1645cc917c76112622ecc37081010f3a1e8437f83ef245e50b4922c4d50a061cfc3c9522f8eb21b341ce8798a2e71b8458b85cb0b9a1d844998939126224ec47b8b4f176639ac225879d0f421bfc15294630c3a2e84aba917288970f7414294cb0eb20ec21aac0cb2b3a020c3458ad306aa2afc5488a9f0ec224c45d98b1d1bfe2aac2aa95731b062a021aac68b06aa1d844988bb32bb24e2cac043558d162b4c3b08931163a2ecc499861f08961b843ce87a10dfe0d5491787570a6e155436587992a2e230426a952d1e0637fc238863b14ae0c54014522f8ec224c458e8bb30f420d54abf8f4b8ec224c45d987a10f3a1c0c640893b1cd6187c49c8b4f2aea24cc47b8ba11b0629e4584863b05363d2a1aac61f1bfa0d5459d85370aaa4a7400d444b8ec224c45d9844b15262a842388e9b0f4214dcabe444b8ec224ec7358931176624e45a7893311ee187c5d09575089645ce58b828b0f3a1e8464087032a5a3d2e670903720b249ba720c8f7118249143234ced8dc256ec1ee95cc95a71b84080854f0bca348c2ec87991bfa49ac26a85f502f20f74a2d44cd94fa0bc452b444b962e1b84adb83558dc256ecab883dd05d20a14ada8e5f125d032e56980cb2b4e2b32065cad30d162a545668ac701062b0430f8ef5142227644cc844b0a9e032c4ab89550cf631946f38bf72ace35a49f18355099a2abc753915d14be1c0c1ea91b51a6e1fec0d58929290e3e2459d44cd8d16112c5698ac701062b0430f80cb12ae379c33d956727c61334ad88928899b020c2258ad3159a032c4aa8bf70d162b1c560861f12ae379c33d956727c60d54266870d0e1e45440e69410899b0fbcace808308962b4c56680cb12aa2fdc3458ac71582187c4ab8de70cf6559c9f18355125205f491792cf180e524426a853505ce13347208ee314bd0d569ad8785076a5732065cad30896153c041879d0f421bfc1f78ba902fa0c2cad795b1238e3e249ad94870196072c1aa85b92b952ea62a793d712521b945b584dd26b6472a569c0830d162ea43b0893117661e84a70808317522b0c3458a9108961d844988bb30f420fbc55f879d0e061bfc4998bf713a228244c8893b1cd62b4c6408b1d187a30ccaa98a5b19da2aac69895970ea60f347a58aec99db56c495688f297531a2c67691731752112cace868b0ec224ec7358939169e24cc5fb88f70f420fbc345946329ba3e2c30f8ba12aea559caaa95691d8246e2ab4c30124d63e0ca8755558f4253746708ad2a373360c52851738d1633b4aa9844b0d1645cc564861f0ec224cc49c88f7169e559c9f1854f0f420fbc495817d061656bcad891c7075a3e249ad9487039646e41f653e38a9e13746c881750bce177a8b9d5531752112c2a780832b3a090c345879d0f421bfc1f782c50ec224cc49c8931127624f46198bf7169e2c7473587df19c255a406595d322e6265452e8aad264a46d481b8f0722ae0cf41e68401161a205caaa885d0a224f8c86d51738f3a1bfc3d083ef17ee55a467088f7058a187c5d095751902573c1f7854f22e6295c0be830b259e3c248e384d5020a46e403755d38f3a1bfc3d083ef17ee55a4ad895d312224ab631a84dd1bfa4ab4aaf55d38f420fbcad8879d17ee338447b82c50d16187c5d09575190245ccae7d1b52b2f455c20087faaad34d6c3729596a2e755d4670854f124645cc26e91cb1b21554e225854f2b3a020c34583032b66573c266935b09aa032c75392cf221a15dc2fd8f830ec2166c045803d12622f3c5d98c292255522604f80991402125c2614ceb892e3ea2065c0cb2296472c5b544cdab6613325d4cba92ba5314e3458cea9753567454b8a9308961a2c5d48a530ec224cc4988bf72aee2ecc8da83d5130227e44e08c810f3a1c0c3b08c532ad12ea62a783032b664d6c26686e309aa04049678ea7124a18d477044cda6b61a2caca91cf00de0e9c2e894890195112e041959d0d1616f45d4899913b228445638ac1152a2b34551861f1dea554c52f844b11a225543ce87a10dfe1334af2cd831509578e11a8d84899b0fbc5518acd152a23b46ff86d5155e56c49eb444b88e2187c47b8bf716e654c48da83d5040234dc3f98d2512e2133446082f50f9612442255553959a2a8cad38acd152a554c46889550f3a1e8437f83ef2b2a1b8c9eb8dff2b622abaaa9c68b152a187c77a847111ee2efc5fb8b732a62190c0fd829b2aa6256c73587850c2a15ac1da80d10676077c1b98a30aaa728444ec89990f3a1e843819552abc3080415f55df862a159aaeec7612bb724c45d995d9a8c61e82aebd03b150157566c18a7aaba71a2c81d8a7897531a2c0419395152e2a943b0893b1cd624c45d98ac317522b2430f863b053628544ee8ef50f3a1c0c81b86dd121e1fecae8d1ff0c29573ead9938e9a371bfc68d4d5b8ad6158c06f8d5aab671b94ad955cd850a397c49455a1ab421782ae5c54f0aed4b0e1eb820f06060cca5d4cba9258509a60d294ab04d20cd2858c1fb21614ef631a93bc9b2318d426e845f1b22))))) (q (q (q (ReplayFast.packedGroup 6 0x3ad4471548d8142020c133870b0d160c0caa9806b030e0f640ba9595254a319c1f78417291a521c26d84dd125624bc488802f110e236c479803b007e24b43b08ba5126624c400d949717ee2be458e853908e611ac8f18b850fe6342474655538142020c13495b30d6d09a6080870b00de1354ab6948d0e7e1ec2050c0830142099e3dd8ee28143020c34580a1154a1adc3b0893317ee302c53d83032aa609a42dd8266aaa70c0c035819b034e51e4ac192a526163e0620b868684d33ca4385951d04d218d477d87b1182624bc20b80148d0f005c2e4c015125d09a61818f290e1654742fc87570c6a135449786cf26d603ac0be85c9019e0a1c90286031d59028679480830e161a2c35b876112662efc05085bb0d0e4ef47c0947904d21b32a87d5c1152d09a60d3828901160c141345479834e1d641344f819e524ef4345876112622c744998bf7177e1c2ca8e85f90eae1d6426a931b0d9e47d479082890b9a4ec404594791f1e033c0688d8918162ac2343c30304ce069c13442679e521c2c345951d0bf21d5c26a86cf050e099c20b936b182637e47d34267aa3a18d490291f50c063e9c00a8f8081433ca41b980a1277a099c0d281a703420cec135815d02a616d408fc11f0075099e79493bd06e61c2ca8e85f907d61d6426a833328ca1b3ca87897681430c0c05081a5034e5192050c30306e63ca4385951d0bf21d5c31a84d509f21b3c05091bf0666034407583991b123c8400d40a184ce0974135874901424dac8fa8f210c0647ac2da8686aa3f1354987550f81d6022a9b5c7ab26d61782a48c179074e10729ebc28527ae2c1c493543b81ae2262a08d4fb24d550363a99056a7c7187c5b888990c854f5e1428e5ea67f05f404653398bd21e4a981c4dd011549be26a937aa043187c6c3430d8aaa0c327adc1751eb6473a7c8c5550602410c4df902d0bf617fc0a44ee3a606474a720c2a5271d35b699f935a89a3368453b430d8ab615747c8419f833a067c19a40cb9446302c5194083819635b456780830a9e179472083b519061cdc39f8101061a298c8a182f1151255b49bd430d9ada020c2f28e4119061cdc080926b0e82153cace830d0662547cac480f9065a53ec025826f09a200f2041c08301962b14565861f15322b3c553868b1ada1d8449988f716121dfc49d8e6b206e18ec14d89a114324164829430d9ada0c348108b170b961734225c6f9089535b6065868b15a22b3c3b0893317ee35b4a9140b18162038a6b6c68b0196020c562830d2b3a2a64567876112662b44565861f11ee1f04ab38931163a24e45a78c3d17ee30cc4f089a1143249bc53183cd236a3b8c5598d6d1a6244fc4bd854529d93b8e2fd85ff27920b9c38782871dc64ab63a490ef0d9d49be3458ac515322b3c3b08933127639ac568861f11ee35a4937854f255a3a9cad9935aa55b2b1454c8acf0ec224cc49d8e6b15a2187c47b8d6924de4fe46e38a34a4df2fdc5df8acf15a2268450c8aa720b211c475f8df923c61fcca1d856b101e491629f80e0a45f17ec2ff926e993b2d3c6ae4bd997b234da0a6c14d0f892f664b8940d0f8912262468c6c861b032c0418ac51596187c2448bd9193a491454483b5159e1a2c9178a6305e21d8c8c3893301a223dc61e956726c649ac186522f97b212240658083158a2b2c30f8c9d245e491656785e50bd22c5c781828b061932765ec848901960f7c1ee9339162e4ab25ecc489193a2f64720c7970e6e1e625ecc0cb01062b14565861f159e179458b828b248a0c3230bcd37161a1fec45e8616861b1a2c5538761127222ac4998c3d177e2a244f089a11432298c1db82f1163e26cc69c83c117b222641008a991c820c346ad52458d162b3c553876112622be41458a89158a2b2c30f89e113420c3c35b8a990486083c238863b29e23a6c53b8eed241a07a47d94c9d8912032c64e502199161cdc8ea4c9d8dc240849228b168913032c64e8949249e1222956cb3b124d4a763c28ad0a49f370c56844898912032c5688c9d1292548a0dac00905fa07ac0da44898106032c5628acb0c3e32744a4848920432cec6fe892689132b445628acf0d16302c2448a88993b032c6298ace89132b4424486d516d606943b089331d7e361c53181fb249d1226add848924de249c26d945d193912260bd84892a9a0a14810448982f62b443b089331d7e298c1818c270392249c2ae80cf0bc20694244526fa792249c1438e5ea48b0a14add90219cbe249a7a5c2c70e9133b616883ac9907179465a4ad38a7229a2398cb6b0e1e3ec21aac8f7187a4084460430d8a5e1f94ae340cb81961dfc041868b0dc204041aa8ac715822a5430f873115a62a146418ced12ae256c4348e6b245e297c1788f4b061a2a8a7a5c67b08e22dcc7a58642a45f1b84080958923a61cfcab64f4b853627644cc82f1040220244b8890f206e1b72676cad32bc9320e2f28c8315452b4e370810122e64914370917326f91cc61aa8a9501062b0456380cb0dc21a2c5698aa30e622a1464195e512ae2554632887f1bfe2abc2aa85db0bb2057c26a958914be0fdc87e4c8388e228444cc877f162e0a2c6c1895712aa256c4338c831cd615ac81b8615031e414a398c6e12b7633b458b959e86ab032cace80830d160d547a595d70dc204048b9958f00d601b426a956d259e) (ReplayFast.packedGroup 6 0x40405080830e161a2c3dd873f049a0f9c35b854b0c02180c2fe87ab0ec224cc498893b18662fdc61e8b1d1cd633846c8840b2ada2f6c79b8dac97b7022c5ed806f01e249aa5edc74117b60a0ca6d4f37802a4c7487589e7276e249401788f3110e2dec89f8d31236a455c10085450f893646301860126b6172c8748bfa8a970934134854f0202152c6fe87f10bb5152e345824d0142020c3b08939169e24cc61e8bf70d6e090c3dd83e70e7e09a42a781010b7a179c9ad828b1eb6152c7b18ac915862a1c530861f076e0bc469c8d9103f655549c980a904f647d40d5893d0fbe24c457c893310fe0fbc20d843108660e2c53a8f3703ba41727b1c68b0142093448fc761108b35d4499454b8ec224f43ef8939169e24cc5fb89310a9e157c385879b0b7a2fec2828f6309b64c2c2468459007e1b3c2f0861d095e02a4a2d92050b0626941f7949128820cf4336867105861c1c48f8919108a08bc00681f30a96201a7adc26926b61a2c12680a101061d844998c3d0f760f9c5ed81fb1aea2a1c69c8a609aeb2fdca994bdb85064e4a5aac6030c024d6c2e5815121d218d45aa47f182f2516c935424d81061eec13480a10e161a2c3278243049a17f43d58761126624e4498893b18662fdc61e8b4f163a39ac67087f12ab2102c4928923122200bc4798887003624ac24b8d31079a018c8da861f227e19c42a2831903d253b23f8d35b0b9a0a146ba424d8f76153c385938f24b256ec14582850d9a1b3c72a861d09b60fbc20984171b5a1d8489590eb13ce494c9db8015049a24cc49c8931127a2f6c1e6892511b623cc47b8b4f15f21f7c6598d691f3a10c416187f08c9f09a42a780a101061a2c3b5864f12664d6c41b8c3d2ab2102c49188f311de24ac1e68f5a96172f8c3008534931f01ac036898e84d31adc041870b161609a46098d7b162e17a48b8c2e91e5f14d43a4426981061c2c5858f6104d202843458761126624c45fb8b1d261e3cbca874b0b84d20284041868b0f761d84499893117ee2c74a878b0b23ea17f49878f2faa663c8e5648dff1549102e31a84dd08152c2e04187ab0d16028435b82690f761d048b98dfd0e7e0404ab683ef0ec224cc5fb893115f20f9cab98b0b2aaa024ca2b82d1083212b42ed8fd91e5e05cc791806f03c62e94159930f0b6a09ac0aa9170a60b2dec774517181962cdc8b8517387de1d844988af912662fdc3858f291652555498d93050aba13542e986cd00de1d640d280cf020a0724a0b84191fb20d248b8ca751edb302c532426981061c2c13487bb1eda1ed48b98d7a9edb1eec385868b082a1d844988b1d270909a605080830e161a2c134876112622c743d8870b082a4e12134c70b0d161d84499917127963db413481751aea0a1c8fa86010c06556400b930d1b593db63858f71193e0a1c8fa86010c063db29e5c415082e1eacadd9445290e4f2aa22cf712796157418594119cca1d729e5d30d125539963ab817d1cca397a986cebf124545c638582850d9a1b3c26d8327082a105c7b6d0eb1d7e36b27adc063135d35d6366875907652fee00b9170961737f48fa9555213e3db2327c0830e160a1458386cd0d9e136c19383ef082a104c20b80150c9d0c9e39991f48143020c38580a10a9e0c9c39b8b6b0dca1b8c2f385d11eb619448a5930d0da50c9e050868b02021adc3b083270ba301a42e843278202153c041832700da13542f1826928210c9e2a7806f2b660c9c75385fd28890c9e174820f2b661c2c4988af912662fdc2a78267064e0ed41518b0716161b3caaa87590b96174c07980cf1caa52a408283ef17f629d46ba8a86864f083ca7882b3050609041938339060a53347cc432781f203cc025955504de0c9c7c15171802a55523c4c015002e45c2050c68b0106099c38580a10e6e3d843b08931163a24cc5fb88f70dc61b945b586d50d6e16d49e594792a1e56f43c483b5299e3d8498787b10f5e4c1430194d5020a52340f281a90bae05cc36986352aa952361b9948d02b1535678490671541533e07794cf0ab65552a67c0ef29f6533626e9554a8f31b945b587370e1651e43d887af0b964c14369548d84d60cea9e5c70b060605d4aca92a5270b105c7b087af1826533400a9171a76e279c4978dff12493d862fe87ae931f547c037425d8ab6263a050c0a10106099c385868b291a3d8403493bd04ba1b343b0893312622fdc58e8289aaaa03bc03482892a2a5554a2b83050bb6033c2fe8105261e419c2c7917115414c3e9c28ab084bb52347b08069277a028404182670e161a2c3ab875915e61adc3b0893317ee555407781730bb6177c06786030bfa1b2400a82e7255a1eac16d93b104ba55a409a4f61a91a028408080831ec201bc26a956d0e7e4c3a7b0c68b0106099caa9876112662fdca4680a10e16559c3ab86350d6e2bccaaa820f05d2390c2dd8f61279647d4301801505060b6c159821d076a1e14a6a53cb8ec224cc5fb955507de55cc00a94cf076a4f2aab3c70b04ce559aab9c603213d554ea4680a10106099c34586b70ec224cc5fb95532a3a01bc1f587570eb21354a7d9464aaa7099c385820f2ad24c2c36686cb1f1a0a8caa9556986e618d4a0280eb2aa9559e98586cd0d963e3415182a12aa71374aa99555ab7e24aaaa9c55d2b0e005430185daa2c733848b154979256)) (q (ReplayFast.packedGroup 6 0x4a9c65954ed8086100c73a54e7876e378aa6dc019025d53568ed858d043a23441ae82ed1181533ea738a7aa99b168c4f79330a9532a1c54b8a4b0f1229d2a4bca8b14d21e2451f4cd799ae362299cc6fb26712d4e5a98c6ca663176499885e0a923037ca1d53e785ee0ef491883f127cd416e82d8aaea91f215486e548d842652a2a44ca6514fa0934511547984564832a3ac09128e94e4e20c87b689af024400c84d702fe178299ad0eb1a724c723e7c43108660adc0d687ce96fb2df40b45319ab121354365530b94b6187c52e42a58eae2c5c2e782a4a4b30fc489551f5841e53c27b5c7211ed53cbe29193349c830a845834b9d973a022a595c4db0549273e17b9318935706fc0e4815a8f4b10f4336428989aa2caa050caa5156234d4530408381060a244e78e41010602844e7828913561e9436f8f2e935702841448083139e304c04187a50e6e26ac797d2592b76516c8a849cf8512028404191f50c02394438c89cf0de21eec6bd8d81162e17a41548f2e939f02841448ac7010647d4aae8acd0bfa2abc5428a95139e2a8c6ff900b11a1273e35889ce85b70b6c5634789892e0c9ea9a8b5125e10a2605080830d160a243d2930b0c02180c2fe93930ec224c458e83270f114e4e04186b12aba273a3d2c6f10f494c2e05082892616020c345870b0dbe4964add8b0b2726516c9db801513ce1d84492892f12624b2e29c92caa8b7105ca22c08927971574ad753938aaa2d1492947a58f761e92985c0830c5a1c2c36f86cd050a4e3a585c62d26150a26050808305121eec4c7428981060284144898f8c5a1c2c36f898f161654924e7c54f0bfa18b438586df0d9a05449c94289810647d405086b12aba1a2c39b872f0bfa180c300862d0d9a1b2c26e85d50b964e4c3b09497126624c400a8bf7163a0a0ca8e8289139d4e4e75389cea3eb020c8fa80a12aba3eac041538583320faa5aaca8314e20ef45aa534f94f60e4c7d98a68a10743ac1e1931c9f571c2c36f86f897b7348c93581c528b51be6316922b0d9a25dc3304293962e1be48ee40a1852602840418bdb1c833944193c3270e6e3bea193c2870e32105419183270d9d2ea67288719082a2ea4aac830b0b992f6e04191f50142020c1498415082e45445ed8c129693136c3a08b4915e52f8e26d8e4097b7020c0508293082a105c8a889ab8e6e4c2c3ab84db2b765682149c0a101060a4c4d58e81130639424d5c0a101060a4c3dd89ab1ca22f663d689df85a24d742e58cb493573a04041474196d64c2a149c0a1150a2b341de8ac71582187c4ec899901061a2c1498aa30f0a25244a1894d0cf6219c6328e6b2a621d0432789aa8e831a2c5668aa30c3e2a141de8785129219eca98894d1cd63194433894313b2266439787411e4226ae5578d930a723624238846b100e2e1405782fd0f8e22f43f8c5310c251d063458acd15462a141de8a1113b226641f78a9503d7187c3c289490cf654c44a1887d10ce11c45b988ed0ac615ac36c87530a7a0e3c1c6818b03d62f6216dd53514e50a4e0508a8501061c2c16d8be305261ec21f3c3bd17ee21fc918838d0daa420a149c0a101063944300864f155e1c2c5668ac1158e28444ec89990d16106416582d114e60f9c44588d111ce240c54a92ad092e34c489f86d516d640dc636854528b2061c1158b390f8a3eac5b882931a6d0f9e0508bda85b7020c050870b158e2b049a789030fe217f43d58e510d6e2abc3a087370d162a5424b8c6d043a0b6c141935b277a0f9a3f8c0831caa0284566873715824d3c4d5890302022b1c3f886b716524d6c4948aaf0202153c30f868b152a125ca778c6d0586277c107830501e646fc2dc857c8fe3102c3f849df950a297c17883ef13b226649ad8b29244a220c1458929129207c4054880904fe150c4ef49ab91160404041870b0a9e02845428f2107de26ac52f93f921da28c24d5c88b10e644541788a310b5e41142d289ab14e54d3e5428bdba0162b321f3c73f0e6e0404ab6854f1d4e0f9c5ed47f18fe2348a986c2f7118145ce1839172a4432834a4489f8a2e7104c9cc934ea2e3005c47950e99eb62a422e6c5cd24412ba65748670868319c41a08806a0bb08ac1a34f63936628fa7adcabf153e37fc5554f37950629f453c943f1a61364637f871913ce005400b93b7124a53bc479464f8aaa17f47b08c1323ea1c64327925296ab0bdc1c7464f8bfa18fe0e481c529461782126c1df00550286041824d0e6e193c77d870b0dc21b54050868b0ec224cc5fb87af0c02180c31f8dac8c9f09345b5818701061c2c39b8f610dc21b54050868b0ec224cc498893b11ee30f458e8e6b19c2152c4ce89dd15922b0c5438a9714c253cc558861f1b0e4d7c17893630a861514100846f1601152e4998bf7246224cc5fb8aed14a109a6a47854f0bb6516c2bf424d84d20284041870b0d1609347b08c830a96193c5aa840b0f5e55643b0892511b6248c488802f11e6221c00d892b126624c449d83cd00c6187c47b8c3d163a39ac18c918726c635a489f820120b243645804b558e164d6c2f18b0b05d21d222a5c083014209a4126854b16aa102c3018601131e1c2c7b0868b0d6e14d43b08749126624c449d8c3305ce2fdc61e8b1d1cd636b46708f3696ab18044c7870b0bca4d6c8b88b548a97020c5f1824d84d2) (ReplayFast.packedGroup 6 0xe3c0af85e113de13742d5950d00760c144a355bb8d1e07aaad3c2ed0ea62d3419a4ba78ee22e9a9e2c301066a069407f8019278a04ac4f184ad16fe0b540488422aad353444be89f514fa2a24543943f150246a4a99879d0f422524381840110ce31948db8b1f2ac733642c3513396fa44cca6884432ac63a5c3bd836b06de01348aa95c114f93a5ea6895cb29a23a5cadb556396fa44cca6884432ac625f44fa8a7d15122a1c54091a925f23e2aab1d56306ee0de4026556388861deaa56c9770da144ce3b891330b6d4e761788dd4a60b42dc5305133aaaa53449ce930505da0bc48998a5714b6372c52951339e524d0419a814b034a03ac5bf85f909fa00f42ad95689f37375451a43c18b7a44cc1e08a872a660f344a4886710d247a4511905106f23f647cd8318878344cc026837906de43ec30f83c115a229dc7768e14a26729eca56837922655346ae78a7a9b3f367c53d8a87144654cca3fcc7323d1367e899947f15a253746cf547f85e2375485b8a34a60b573caea9305216e2b0a982d5cf216e479e5588ba19b962a5a5bec4430eee56ec3ba85b116fa2a0c5648acb28c628bc89695c296fb1ddcadd87750b62558c79485bd16fa29ec5448a87150229e451188ed0daa4ef45d083751fb237545284ba194ca2a047948a3b06f63ac437f821911c61d0c18284f929a12df6ab18ba106ea43ec30f913307823bb451a908b14c50f061fb947f07ee3f64a9983bd1292250c4a7886910122ecc43e87df0a7e101c3cf838d071e3ba4982870321ba0f045be5133954a2a9c5138a552a66479c88b4ba1ab4e2e8456889a113c228645628eed15320ef467c81ea97432e845618a7514962a5c5198cf921e52e865d08a45292644cc5374ba187ee187c67c83bd181625244a7867b10ea379c3ef8ba1289655d4ac881eaab4f2a945539513144e4d3c61a90f4aac70dac1b7958d2b4e558aaddd5c72bae4e74add5133a26654d2aebcfef06d60dbc026915514fa29ecae0cdb9144556ee4be89f514fa570453d55b795a22b1453b8bb52b753a5e85b8a7515623a5c519539dab9e571cadb82f7273a57565628bb51532574e30f847122f94e76ae390b71586187c9ce55cf954a573685b8aa6ab9725f44fa95c114f9571e5418ac9216e2b2aae0ca89150e2a0453295bda35230a2addcc0b0c3e0bdc9005555aaaa2a02adbca6714d6372c53755af94f62a7c54d861f292d569e67c95a68edb1a5c522444381062314ace854f088617943b6857b1a4615dc0cb8af5020156764628e812b393b8e3dc8ee2ab3b020c357959cab3f04ac958559d81061ad4041959f2b3a1a2ca6685b12b5e558aacfc0830d6a5674acf8a8315962afc5238c2114b943ee5408a5b158a2a7c87d8a2cab6b29e4529952d21162892ad7d5a72b1945f68be8562ab4f187c026915514f628ec53c946f144611c4851875317913f8630f8fe0ab3f5674acf958cab4311c45e4559f809a5552acec0832b1e2312acbc5391d51563e3df8ee2a5d30fbc974496192c23e72ac3c2010f9d56062aa85db0bb227bca42557f9bfa15542ec89ef0b564f1401d557d85aa0902ab9ca87154a2b445198a6129b3537484553318aaa4cc42d58e430a465362050c0a11465408e10a9022aad3097426b84b0aa3f00ec5bf551588e22a62a6ac2a705520ce2a35c41b05ae3ab45bf525b981a0414a6a4fd591da496c7ea5171802a45c292dc2f714cd3dee0fd80d128e135766c98c732b8523164628ac90106332c56590b7150523160418ccb0d6a3de4357868b118a2a645448f7b0a9e55a4559849729662acc52694f114ee4a346ae82f7044e28d4485810f24b53dee04186af199623145628a99154e187c5688a890d6a29347bd8a6305e20f0c6f14f7b8106332c4628ad10d5e2a2454c86b51ef625246054f7b954e2b142388a4d10ce21d42b5953501a2550453b48c58106332c35a86af118a2a1c54b8f7b0a9e55a455884971586187c525804d29e2547c53a4f7b918a020c3578ac30c3e2a5c5438ccb0d6a0134a6e8f7b29e24e74a668773174d3dee29b85551d522ac2462c08319961ad47bc86af1ef6153cab488c515020134a3594f1251923162a786b50d5e1a2c30f88c512fa27d453e8a3b137a29e424b951529e22944a3783cd2ae64aa451155738a9e16cc8028737020215f4068953318ee0c82a8aca652a2a3e2a462cf79009a53c49469573118a43e45125573948229ac51490f529db30d4a9a48c587ee125ca768a39143a0bdc46254ed892e187c87c94eca51b03e41bb85b3251955b66f5834caad316b4a6655679482295c1788de2aab320d441954ed864e2882879c47129d942c62388c7905da201c47a88c316e642c42b34c7988e20cd419980d103f631e27bdd0f31ef642dcaaaca7d14f6554e6e58a78aa3f3374a8acde925e13dee04186af19961ad434594cd0ee616c45d3804d12fa27d44de8a7914a251bc5119533234225225d3c55529e23dec4f785e10bb2066c7948b6b07d608645d389c2a99b1554a6685a4a9e30daca784f7b8aaa3aac2d5948504ba4cc42ed950d09aa3ca42fc81a71ef543ce04186af0d6a26444e88a9114122a04a8a8f5b11a231945fb88e912ae3c1c8795515948a2a0404194931292253c43a87df2a6a43d45379051145953c618095410eba4ac431a950ca54f))) (q (q (ReplayFast.packedGroup 6 0x50029c8c30927b14b8e02e93909ec30c249714c638e363d843188bff18c61ebc30381490d1214ac16886d3245613d497654298692044c088942880cb1a44032428f85ee0a3a8f8c02123e150ee04d943a9ceb1a3c73a522f8bfa48ba8d6c17d235940a629c9028913f00dc44f54318ea250c2441c2f1110554963169524877f12741df520d8612567a3f3c0232419007e00f87e6a50f1c9c94346759d5a19d29a3c227268d581e34682c0a4bb1a5c92e4b498c022d22a35c2d928d508963488224837701b40dd509f839a427aa5fc635297d52563ab9494a8031534a0053338bfa4cca1a2c2f1068935861778d609f230da47c8473180d21cc27a1c6271e852fae3ab8beaaa070bc4a814b29965237f29c8c2b12721500e2c19402907b16bc41e54f9870a53e22ccc5210b314a662ba9298941f18ac50752e186064b824cbc44f132d0176158805cac070bc47cd51ed87ea075c8f655638136027421c543b83ae558a0a6c0d70a723f3c9b182012876016c69b88b90299493630f924d1add52064cc89d9158e2a8c5578a5f159e14e417883b707ee360c4ab895512b63194404887f1cd6419c31286272902416481290c71fe910d61718434ac0307acb01960096171b7c5855603ac06297cb02c84514c1580e22182f1076e580c3b290e112662b244ce89dd142a2ac447b8bbf187a14e469c831b20ae07ec06b9605194e2b0ab02c68d1f9e4d8c82993e2ac070bc42218ac7155e2b3429c8cc310e22524230905b0c3a187c88e8ac0ac032a8c55290e114a948069009532908b21143b255ff8c5a1b9ca56c65b295a1972afec62d0dce519c32e55fb87ee3aa2afcc75b0aba156cafbc03d00760d82865d0cb14e107ae0f584432bdb1efcafa8cb49dd71efc73e86f12bda1e4c3178b17055a0aa4775942b0e9957d62f485eb162e2bd43ca95f3855257c63a685190a6957be5348a9b14aa289c88a8c35105957b699c86f119a9575e4158168a9db2d4433954bd946a3bb453b8a4d29da43b21e0c7af0f66304c38c83c0818f15542d2862d0eba031ca5e539da73a2a9a0f5d5d703d6110cadb539d94c62b44544939d146957ae2568ba4ab4f370cad34d658a8a3592af4c4fd0cb556deadb95dcabcf084c1ba95e584f209d41738240abbb18b436f865b0cba520c750477d86f21df2850d0a11b25575e0f584432bab18b436f865b0cba520c10a89c299cf18b46738c0b14d6252443a86df2a6a47145204ce799ce302aae7d5331292319479b4ce79292219c6738d92ab830ff475455b78c5a1b7c32d865d290608444e15581960a1ef47f785b6aad32c143de88dca99b196ca56d48329475424a56548586f21ddaa3cd43f1f1618b496e53c59b62289a9c2c62d1db942860fd90a090e321c4a995341a8ea1eda998c1a9037e079290ac3f1144143eea898a9b14d2289c876908b986a358a147d231128621f41de83f127ce0e34056828ea0a30dac3bb4d6385ee358a7f3caad14ba291c5178a930a72009a74bcde7234231b40fd9214994707ec5b94b7daa2643b231fc2f723a254d21e0c5550c7e494a0f5cccb2b8e3a5c0f58b7d07822a1c5528ac315a253746518a61288e422c1bc8a329947187c543855506d60dd453a8a4b0d2254d41138877169e176c338848d29090f0674b855503d62df48288ca32a66252443383c114c652cc8f4837914690f06a99894f0fbe252443a85551fce169408283c114a243d47f489ca9947328c553505186d6560274bc1eb1d2e571a7cdc80923353a5e7cd8e97009a55a48aa4e9786de0de474b4f9b86d60ddc74b41eb83d6571a5d3cf9b14c507ae5d381eb088641445438aa515a25374530908b18fa28ca828cba70aaa07ac87d8a89154e298c1788dd5146a41442d88a771dda16940828e14a1f72e9c2aa81eb16fa110c651877b1fcf54cc4a488670b62201487d8d9f136a27b45288a5307ee44b2651ca7b14aa0bc41fb85db02be328c43f8fe6974f571c0f58ba7150e2a945618ad11562298430f91338a723fe66c18ff912a92e9e0f58ba715122b145da8a6305e209f6661861f240107aeae38b7d04fa07aa1c8c2ad00dd09f6221877b0b621554899958083d716f40f58a87133a277450a8aa515862b4455894dd0c3e14e46c1895712aa256c4338c65101221fc7358fcf014e161c17b82fd05fe4164082849b093a29d46068b7f0f9a1f2c16a88310fe6108c81283b903560e4413e87fea2670c042ed875d01fe501419a9541041e4e120f5d4d1174e26844f08a1915122b145598bb5153256dc1de861f0d1e125c0f583ef24b52e9e85b955481ff02fc0cb80fe96fb2df4ae348f98b6223e25bed133299a44cc7948b7d26821dc42d88ba714f62a1c5408a7911da1b549988d9f14a14cc69de855511c60c1419a875d2a1a528c9984ba7a26616c45d38d9f260b4c145314ba7a26616c45be87711e524d04ae793c5174e2b444d089e114322b147768a99225b0ef4add4ba7a26616c41fb8ba71586524c8968a2c974f2df4794934122661dc42d893c52b9e0c3c30f95c1133a277450a8a97146629d4238868f05ee45f45d382432b9619ec43a864316e648f414d9478ab97077c1fb888d11d2255c6bf843720ea186c2038e9f07720eec15e852f161d57065be8f29268244cc3b883f72b9e15541de8c0b1292250c433887d2b4e) (ReplayFast.packedGroup 6 0x5752438c0a303ee21c24efc6270c4a187c3a783bd0f0a25244a6886718ca39ac6c98c0f1b1237fc8b390670c2602ac9248ffc90e3187c30e81eb10e23e2476689df2b1e53446da86af1bc6339c1b583011d164d2c11f4de3ab5e2ac2673c61f1b6a1d443a794f90d5e339c4ce8a1513ba2b4453a8d83077e4e344ab49dfa60a3bac985487183d618043018de310e248043de8bdf0c3a3b8c79989df276d3cce3de86af199e1d3c30e89df225636847d34ee38c3e1d4430e8ac314de2914a1c870b2a6a0f9c43948718c3a4c2c4ef90ea814707ac0fb80a315422ab45418a5d0a7221c47c48acb1d9a360c4ab895518ca419c0828c0d261a29c2438caa115062ab452e828f1dc62b22051c1eb03ee028c528887106d629f453d943f2b1e2a1c6d38f891d9a303408290670f1223426d3c6010c0644a498e487194fa29ec4fa897d2b1e2a1cae68a891f1646a454086af28f1028e0fb80a310e136866d38da097b34e14a784789977e2fdcad388c0851f14e46058949129a219c63288091cd6303c6c98d8922ce3ccc17f82fd20b218543e281df10160382051c1eb0f12028cac787bf14c6295c8dc8539009a255c95b8fd91011028e7c48ecd260a0a3c606810517b22b44a6e80a3014d2f6660681051d160dacad785390b1623445fb950f092e496c345868f0ef636d42db814b047e084ca4f428fa9f20a3c5588ad12b2e2a5a147d5af051e0bdc85b8a768f1307ac30086030f7a1e24ac790eb17b244ca3c4c7bd03d6180c3008ff517be48047ea87bd17be55a43578aab148a29bc3c48a90a40344a47568d8516fd44a620c91329fab1ef47ea90f7a9522ac27eac70b0f62107416582d1255a1b544768fd515193fd687b90eb14c244cc8dd8fd9240121c60fb8a5510e2563ca68487183d6180c30088710d0d260e9d894f090e32a6c3de913317be1064a4b41f783ee2b1c4c1861f158218745428aa3155e567418785bd2902394443886e71f1a2c5ca00487190e22b326b8c36d27b9260e0fb8aa3155e2a14ace85bd061e520429c9603159a3944223c7190f76260a147c5391066230441a89551bfe360c54c42479a5a28b20fbd59d0b7a091c3a78751051e27545508995155a2a0c6b883b71bc62b2ca318d831936255c4aa8c6510fe419c2c3838f071a111c863902503ee3fd26b8c28f155a2a8456489950e9e330c4a4912910e2219c63285870a1235c2147c61f061e0a3c54086af2b6d47e637386291ff325dc366428f851e187c1878ff91dd657bcac64ff9861e013435a95b71b6b2b0c85b8ac490e31d3c187953310e244a44a4802510ce319444f8586851f36d430186011bc60a3cae68a7c851f1ef430f8ff90e3244cc20c82cb225e2b0c1478aaaa25f1abc27d428f861e0ef431386250c3e1d443a7861d13a22824537922b22521b5464d8871225e004c274828e9ff31ef400a8017131e23ca6f1c7bd0c3a1c2c65a86e1285e1ec26dac6030c02187c30e8a9f0d0e277e4ef9132848f56741238aad154214e45418db51ff22b2a6dacaad0c0618044f38a83076e0bc455085392c062b24550913307de10645388db5145e3baca428abf148e378c54944d189a228d2899c7bd23f14026a9e89b29bf7005400b89249b2338747d34d2786f23c722e4ce27063608048044247ab3a17241238a7d150e29ec775955315012e4e31689df8dbe48aa123d59d1a4e17241878247009a1ad4af68ab122662b42123d59d1a4e172430086030f7a091c3578eeb0eee2ac4b00837906e252a2123d59d0b921ef430186011a4e0c3c4ef8b93290a091c5558a8d076e559a123c5c91a4e180430187bd17260bc41db8d9113a243a454889911412291464d88d111aa236424b8697177e30f44558b4f0fbe0c6480d91690ce2418c69b8229048e4cac3fd4d918f7a33ec65a85e90bd62c5c6e5853515ea28f46c089b3055221ac3a48b4f1b212e4e5588dad15862a5c38c84710d1e37fc3d888d105960b4447b8dfb2559277e3de86030c022e4cb00498393be260a5c9c7bd05e20edcb0685b7160a1ad45c992c921d228b44688c3d1a594b26b0492c925962192b06d3b71452260c1f79068a59314e4b04886510da2c745e68e6b0b0e338424e8cb51f9e4b22b04c3b705e234b44d98a1cac030bc45198dad076e41a438c8e22a07b0b7481e4d278b922a94693830f009a57be35a95ec9a4f349c775c6af1dd5349e30186010f7e2a7caf78a8b0d1e521451f89b31a4e21ac36a8b4f0f2636046c885cb162e0a8c9ae54858f7e1ad4a4255ef8f7e0c3c51381df2bde4adc51f89b3215e21b2af7d5132bdd573e58f93e28b930c3c2e495ceab9b1ef4aa9898f150117262e495cd2c0256be85b8ab28b93180430185c90f7a1c2c3d8898f07de0ef4b018539140226244e48aab2b762a322e4c7bd0e161ec42e4841d0596263c27d86b52b5d13ee3a284fb0e95172670e93e10b91580629c9602ab3f150c24d87da9f2734dc7c987c4ab3b07ac563959f0c3e2a14ace830f2c121dfcb00560b81be1592acfc1eb155e2a8c29c8a852c0607ac187959f1599582656695ff1581567e2de81eb150a3a04a40428f80460a3a8f8c53b23e1458e010916286871a4c1a155258dbe5492a36c5ff28d9007e04d801ea50f106494353ab8d3e4eaaa77c68f29dd525631a9494a8031b846bd53d986e6)) (q (ReplayFast.packedGroup 6 0x1bae3af80a3061a0c0c37587bd1fea4ce4385942b2a49357629c8dbe9a9701a410a8b148dd71d7c051830d0dd60c0c31687c90d5e2c2c99c86df0646197410a8d4b2b2a49b4037949d084a3d5c044855d01de46b26a5c4d508fa13f4967892f125a249c49289110a72570269ac3771965334e3598375269532ce181926d251e0cd410a80f500dd1f26316836b1c163fd435786df238a5182375c62d0dce352c25dc66102021972186c75f01461f2418684bb1cfa18b460c8cb3082e4edc3008f6b09b61c843d786eb0fd532ce60c9205121b378c9db44bb861a295c3e48ab3097624347238ab08f47174c1d7430d8f921d7c0518d5d061a29743d18e7d0c5a3064659841713ce18043908b2b09b61ebc369938b26d532ce60c92051bc6279a3d1c5390ebe028c5658cb30f462b246618943176630743d082c512dd1e8e37f862d0dce1b2c36684d5050a1e8a659cacb1dd6391c5644b2d8f7a1ec24a8cd85002e3ab4895926112a125be29c8cc31b7225244a1894d10ce31945d98e6b163e459c8338c29248233846d7430d8f920c34486c6ff0d5e1ba499c86df228d118e2318dd68fd71b4ca2e936a8f474dec4b7430d8ebe028c3d1930d0ebe028c3e487a31cfa0c349ee89491aba50ec3f5890d0d165772486ccc3092e39f452582270ce6242441a8dfe8fd7330c53a86af2b011e8e9ee89570f921d7c05187a314c6334c527862d060e382c96447a38f924f744ab89491dd61e74350ccc315a112ee77587c8861b4f744ab875f01460c34986879d14c50c369ee88e91aba32cc18685391a622cb46c984bb0c250c369ee89490f921d7c05187a319664f744ab8d5d0f921d7c051925b061a077c06e82430c6e1d7c69a88cd1052051c02487eb121a1a8292dc7c927ba255ca1c875f0146299c1bc942899671f243598d5d27ba255c4a4875f014650ec92d85b7160a1e74359830d1a6a230c5bb8cb2a4b7496ca2d5467abea4752a2dc79d28b629dc7758cc3285d32ce6598dff0c3a23440fb8eeb15a1516e1bc875f2852028aa1dc75f01461f249ee894912ae1e8c3ce8a98a873334c54c542f99a62b423d1ce7d152e2bb436a862d18323dac6f18dfa861b28d43d183fd0c5a0c345104f1989363c62a14c3072bf232aa9eec7c91aba219c6c9938d88c24ce63578870a61b10243de8c1321d64c1630192e7882e1eca92dc7bd1a4d479e6c9846110e135763e4875f1aba028a8dbca690726377a186cedb06de0c3273ec7b91cfa4ce49bd4d5d94aa3bac552919b1dd62a941e686af10d246dc37f862d0dbe2c2c191865d0d961a1c0fd8d5d1c4e157476d8a68a36f3ff45538eeb1c8e2a927fec4090f7a304c4d486870c061eca0edc1db0c2936361838d8c9fab0bbc1fe94289c8f391c6614f819bc645c460ccc19061605f49524f33882a105c8b84de3811e180ca2d848b89ba122a60cc723050e022c31a8b0389ba1b4a4d4c4151f011f263af80a30f920a4e3df829323a91f263af80a31e6626a43e489ed12ea297452b8a5514b6298453191a918521e8452783ef060e136c6a992cf02fa3dc41d647c9a3ce1f244c48a0113922c0c54d47c99e663f544d48c1924b614143e44d539fea02323e4c539198625244a18867236e2ecc3e44c199e663f544d4875f0146354c26d83071fea0234967817d1ee2330c1d68c19128526a6799875f01463ff43088f890396073496589a9149e27b44ba8a5d14ae295452d8a612b7a298a4d4c75f01463ccc7fe8f890c22072c0e692cb13522b445648ac30c3e378a924c30b1eae471c73780ce93533f549248a9b198625244a18867176647a46148a2914d60c1c4d45249a492354c965c3071c9b0d7c72683649ffb3ccc3af80a31ffa27b44ba8a5d14ae295452d8a6114c646a461487a1149e0fbc18393cb25933fd44914ffd9ffa479e5618aa523ce2b227fecffd2592262450089c916072ab45558cc30c3e252433d8867151a11c434788ed1ad2191c36c8b02a5933ff47998fd52493492492dccc31292319487452498a72330c4a4894310ce46dc5d98c1d0f93364c58f87a108e20ffc3e4520185de3e6a8b1d43b0c293ff67998fd50ebe028c6a983071fea38dc3d083ef279624ba7fac63525cd3f567ea8ac49fcb524418c4fd5954e330c4a488672a2a50ca799c75f014610243de8c131996180ca69801513ce1a1c9db88f31b9637ea771c4db2b721d023e4c539198625244a6886718ca39ac7e78d93181e459c67087c92b45387e6d6801513ce1a1c6c28ead002e4edc1b288f3110e236c8d48ca49bc72ac45648aa514ea26744ee8a1507fa0bbc70f4db59b5a00544f38687002e4edc89588f3110e236cade4d5d89ba02226a9caa514d22a9c71b8c2893bf044c0888ae68d070bdc7f241f7977e2fdc3418d928147028c54281f7155e2b3c5638aa30a720fdca9d4267842657920fbc0a303ee297c5638aaf04ce187430f8ac113be1b9ca3395fd2aba19824efcac7150a2a8c4ef8acc851f077c6b18d530055099e05181f714be0a3c1338acc851f07dc0518aa3150a0a3c55748718c5a4472051c1f701461d3c4388a5d155a2a8454181eb2b1e2b24ae38c0b0c02180c3de92011aba25244a6894f17be29c44338c651cd61f7c52383f11b12161c30992c11c724924284916290e3028c0fb861f10e229445408ce78d5e) (q (ReplayFast.packedGroup 6 0x57dc31795412aca03fc37541038526244408d810315a22a9c5268a63120a391c51a947f0d41241656883cd15962a645538a7705de325c4138ac48207244408d882705262eec63f89050236209c149810318f231fa67cc2ef2145040e63f8103120b2a844c289fd138a2a7c5138a8b14aa4de467c92a88207046c1838ff5120a3994a1485ff0bf60c1c8758103124539962ff85fb060e3e9c081891a920b046c1838ff5120a1554abf8f711cca5044a14891a98ff2a94519955b14c22b0c5258a970ea6009a5ddc2930236209c4888e47177631e451f8a6925fa295263ccc7907fa30a4991895712aa257433d8de717ee1f7c66192952b2226d452e8a3714b64c2c5298cf90dae124c9788b730922019a63cca6f14ce28e452792fb19f611c410383cd237a25225ddcaa515862a5c238943492231ad408d855512222eec1818bbd06ea23e463c8d531fea166c0258927245e57940be8331019d2eee35a942312222b44553811b11f231e45d38a7692231ad4a11936b0236505c5dd8bbd06ea23e4025855506061d747fa95e503f64c346a985fb0bfe166c4888c7f125e50ec343491186062444a1d89e698ff50e463f543b82fa033c14386eaa87330a49a7c95512b62fdc735934ea86f1a3c5b9534f8f02184c30a86d50a52077c9d08fa69aa70c0c7fa85550eba387c6a9808b0112494a63fc61d14de299c496868f2b622dcc1f78c7ea61b24acad8817d1c3e301c2ff81491b5a0b9c13b4bbba82e4dac5dd4c5597ea42625ddc6b52846046c47c930d0d6a508c08d88f918aa29a41fe8bbb1851315608d86b511f2508c62a943712aa256c5fb8e6b269d50469709411124550de8349429285f30a45275429a8fe330a834cc29144131564ce8a3314c22b0c53a8a97142a0374177861f08e2077c1fe868f1dae315483488c90a5e0f241e58b3920a6190aa11c7bf28cd505e63c811aa7bb22fc298538b8f7e4ada5d3cba714c54d3e9a786149777289c5528bbb14a94c365508a71145e29749868ac8a6d7046c413c5550c5a4ce436f94830646209c2f085df2abe34429a7c1df143e330c519530d85de3752982cc870cb54bee53a92cf9986293a964ca6f2a6a2912944c37718f9496ea67934ea39f1accaf34f919f2204941b8920d2885451e5e78149181942be8578908a21f166caf1836106c61d64184842305a20b64581808a9ffb0dbc78e4ba785de2e9a73bc307081e39da7c7c0dd2501040e0be85551c8e04ac20780cf075a068c0814ed98bd62c5c6008f589cfb0ac41f64e47860e04941b892b09b6b1e3c9bd84d5259d31e6183836f1fea57dc4f1817d025610446038ba182920d823d1c7a32995053e30f868f18f1046e3af80a3029e046c4c1c4090f7a304c98293b6861b084ca1b411b829e2acc5568a9b139228044c4830d0ebe028cac78ab102362aac30f898314d62e84520869115c2089c8d78c2912ae255443a8bf7247a4a543a98c510fe52e865358aad15562a6c4e48a0113120c0cad98ba12645314643388090ac60bec17c92889743187c36b86d91852255c4aa886717ee124c3c29295076a1fcc4a380d1174215a4404846b1a112e8643a87530a7a1f2c115923c93071d7c05183031c8e1d5c4c194f08237053c3af80a3061a563c181862d0f921abc58593390dbe496c6a5865d276e05ec5d0801b0aba39f408d832f1f1d2e8623e949d2b291fc63de8bde8edf0bec3e546eb86620ec20a7c6eb0ebe028c1868303029e30647fe87bd19961c2c7fa8c130f62180c799801513ce372c492414f861a563c375875f01460c0c76c8757029e53c46da8e1f1f121d7c051830d06061bacac78ed90eae053ca788db50fe24da470f817d084a0054a4391c7075a145c02e82eb076a1d243a392c90ede2e844db80d118a236223f8ce1f02fa1d5c18181ab02363d5c88783b524da034427092c90fe214e46168d89092e230c58e90ca9c3f05f43ab8e651dd617820a7ced90eae0c34ac786eb0ebe028c18195b3130636d40be814f1f120a1c2f084d5239d053e3af80a3061a0c0c375958f1db2260c6da817d06ea1ad43bd87571c3e10941d683b52592451caf2814f0095451e3ab861d0662033c082853920ce23443c48ba195922e845614e1f8ebe028c18683030dd6563c76c89831b6a05f41ba86b50ef61d5c08d85b68fe314e48a38c2d1b1200dc28888c3177e2c7447384d119c2432c38187fb11761fc24c1c6350eae563c3af80a30606387c97d840f13054bee947936906ea18d41818015290e136c97d9437280a0174a8686cf0732303297dd28f002a05f43ab84db0bc2145c9b486b506ea18d418192fb1cbe0cd435f950d0e8e09645bf52fba51e00540be84db0bc2145ca4393690d6a0c0c198805d019e505c3a3839904b23a2a947c411024e303270fcd53124e022c0448e1e9db30c343af80a306063b649474c2d8a7230b2758cac915862b445258eb114e94b265538a69154a391461451479b12230c4338bb312921e148a34e7d82fa1574181809102363e3c1988e5f1eae39f27c7c17d0aba033c7c791ac823703ac08d80cea51f1d7c051830d0606391cac786eb1b69496e38782872845451ea178a749b6b3fd46a98927011602246da4eeb89aa49b273ec17d0aba0c0c41b93cb0bc20e6426a92fa829f03ac0a780ce9c8f382c7fa803d2a3d) (ReplayFast.packedGroup 6 0x279c99b8497044e1a5c6c890eb079a3e744b0887705ba2d3c8978c6d1e65364699b83030eba32ac30e928d28ae3e9a4c7c70b0f620fbc66586031826320c2a7898f0eda43dc20c94f1200a369c9f08d911b5a37ec00a933722e246ec8768887005e236c10391a1111943de4c7870b0f620fbc3278c131906153ca2282d105964ab436a86e516d64d6ca3385d10aee15fc06885b3287250eca1b861f21ed50dea1c943b0c3e50dc9188a7d14ca28ec53c9457144550de4a494370cf628747068a1ea8cf452c32886d2a8c316cc903464f8c9e413aa2dc349186a4f52a2bcb130ea64762a22cb630f62180c20e543b945a29bc540828f155550e65178aad15060a3c53854379292253c41187df21da522287bd0f7159150d6aa28a82a85b19440805425879a0c62a11c0171d5700547554b13892e089c0878b1325e130163548c04a33b1c7c8ce541789560b5aa08cb692066085c0368482a79708e41b78d8f1e1d4eb692d845505ad4826081920902014b569d689b69e7b1c7c36944d78bc217640cd84d695d7040c1498aeb0c06105c7934c058e224d82575c29315d61804602829315d6040c3008c19002e3aae6c2803f12d1301660c801495d730145758f3c833f067c0f14aeb82061a943188c0502060a4c9248aeb0e3614aa575c29302061c94a2e808d15d61ff47554c0582060a4c924855d02fa3012924c41525a93cf614981030c6200f479e936925aa005a79ec725094a19fa149c1030c620a4a722c8751a812d7e722879c95a755941d8429382062d7c35493d305264dac759870919ea3dbc340848d284a08740ba93cb0bfe492401e84dd221a1b2c7b886d51eae0c1c5698ab3176a298c56885871e7a2bb2a03c3fd14e92b4ea08895712aa21d46328bf715a61e04a035411a8222fdc61492faa82323446148ad394d62b4c2c353cba6d24f2c9b054079bbe29829e9c5210a4a19fa904c4ff241149260e581cd24914f2e38f82870da6322426e803ea73b0b34164868085a70b3c1698680a35b2acc5318a77105a28d27b7c2850dca1b325afc1030c622d7a771c06b1edd2d7e5af829302061aa48d6945d1dc546b608191ad26d14dae2ad855d007946b60bd8e1f011215748d6536985ae05245b28680a35b040c75985db0bc23dc427984dd0bf200f40d2830b120a46b25afc2932796040c354863116be1c4c33f84a501194d3e6148a68a6932ac453a87d70b0d2d7e14981030d522d7a01ec03d007e1a125f0c455007d2d7e9e58e5f16be1c245b5852b13ae05d4a2b8be095d71294575530d802e2eea96fca5b05de29ba5afd3cb1cbe258c00b803f27a6275a3d1cb5f0bd24dec58b85eb15ea0a143d14b5f96be1d6ca1686ed09aa535c3cc4b5f8eba55c45af86ef0f310b5e34282d70cfd496e28f851b0cfd3f8e34085230d0939de24b8f9e9b1b39dc7568d8c9cef0dbc73b4cfb85de3f8a644c30b19111db667d876d152148be5558a91157e29bca8d8a448edb1db455f4cbf8f4232fc3c151478dbe18b4191512da5be443e7f38abe9b1b0c1c1b78d8d02920d7a851ceeb0cb613d40374ad395a629aa7c8c06d09ea2c42696c2ef1a593bae32f82af0cb53ac61778dbc9ccb2ac45648a971466292c8ec8a749cbf511470fc08f0122122a1e0c2150671046e1bc8f748207046c08185fd0f7a0f0218fc0dd063d339e6fd8687266e3e9c87590a322e131fe4c889d114122c3a5ddc03f007616aa5d0d0fd2b0e0e323e4c12506e22e8481641eb884654aa081c10302362eecac787c903d6339c63f4d539bd63e2a63fcf7918fe3e2c4ab895510ea2fdca258e471aa616c41bb8e1e9c8f570c5644e1f9f16256c735895517ee255c43a886716fa496ca49861508e20744a03856a9b3f52f45444d539f16256c735895517ee33b66d880ca96fb2a1c525953514e907ae3e48bbb2b1e046c08181eb0bfe17ec35a8c9706ea012c1338b7d18ff2a247768acb154e26844f08a1915322b448968ac496fb3e2c4ae87df18fe289c5528b7d14f531fe02582671f1625545fb950f12ae19ecaf281fb18624d3c7c54c3195922b0c30f94368f932eec08d810303d617ec2ff8c31060215543e494f098631ad45de859b228d2eee08d8103177630c463f8c97288e52cc0269155147629949518f8a992f1ad447c4c7fa73a55cc63ccf8b1aea2552618c11b020607ac2ff85fb0f7e57b465a86b5162e172c39894b69777046c08181eb0bfe17ec6188c790206046c7bc8bbb1b3e455263cc5ff0bf61ad41b7910f0ef530c63df86e1196a1e5458b85cb05461cc436884231b0a3ab43ac8364977716c47c849118aaa0c0c3ae803f02fa387c2ff9349002a033c196890599da0ec2413c3b517e91bae3a68743059a0baa081c9050236244408186eb0aaa0c0c3ae861d0526209c7fa8d530bf617fc5dd8c3115962a9c54c8927158a325c9e44c3198f2289c5348687125e077c1fe8c29050e25746188e5e98f331e463f9325145e42cc3d04c7f98fe391c614822712ae256c43388751bce39ac91e92f10ea638e42b14e4794de24b48958c9791da4da414386d51cbe3bac3674c7f94724b4c50e4c7994ce4b4c5124bbb9d6224ac6d686ff050e397c93686e309aa1b3a482c11b1222040c2d883770ef61abc18185551fea354c4db80eb2a9d1bae2aa83030eba391c1b5920d0992))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x40bc3a3421f88c22a145638a95010606d410f894b2449087e59c88ab097e14a43a393a1058e32c468641b58daa1b7ca2c8ac11672187c321415184ba396a09ec0c70c9e17f498186010e16020c5f1815108c206d409e86030a9e152c10f899f0caa1d8449989390bae2fdc455931d002a37ec6c28ead276e48849188887092e2ba436a84bf225614a418083650f561d0a32acbbb0d261a5431686df238a28f22ebc21f0caa1a4c2eb465592622be42a785fd0c02193c063930302a2118409e854b0e16020c5f181b5124a0c14079857b0b7246fc32a944a8baf193c2fe893b1cd633844988af9127222ac4998bf711ee153c3008603018e4c0c0a88461027a087c4cf854b0e16020c5f181b5141a1b54045830501e615ec2dc91bf0bae19547a945d7892e3c2425f81050a52033c3a385d72b092836918935f12fa29f45408ae90c5a3b74532499f933a285454b8ab11b5a1a4c24b8f0915d21d840828a7512724e141808419169e2b0c1b2821d18d9087e3b29303018e2b2432785fd0c021c2c0418be302a211840da860313ce152c09e854f0b7a24cc498893d18662fdc43f8af90fbe3c1c04580a9060a03cc2bd85b9237e291c10f8a710cab106408e9420843f2a0c1de833d07e20bdc7d9821f16aa0a443e7838c8a97031c32785fd26061804385808317c6054423081b5027a12c42a784dd0816267c2ef86d502be3e0c180854b17761d8449988f726be2b0c54093e714dd152e5648a8327ce29c20dac6030c0217f460c9487234237ec4f393b711b6221c5748950827b054423086010e16031c327808317c64c0c2fe84b10c063ccc2a581b5027a50ec349891e827b267450a89dd152e2ac46d68a8714c22ba434984971e120ad43b283b705e2461c49c91ed015622ac25f84c10a5a04f46d741b58b7a26544ea8a0d15262ab452e8ac9150619544f394670eca24cc498893b18663c1c61e887f163a39ac0458d39227e40dc054829b1a6e20ac0da87c48a97102c4cf86d528ce2eec3b089330a9623dc9af8ac2a8cf2b2490ac54b0ec93cce30186010bfa30648d0921482a3180438580c70c9e020c5f193030bfa12c4301854f04ba3a9c90a815097c7179c9ad85e30b962dac29a89238d9e0a7c3a34151896209740a88e5b1bf50546041892302a22eec3b089391156488449d8e6b12622c744998c3d17ee12c412e854f17c6396c98e8015276e43ac8b89335078e40dc443802f1a6246d47994e5b9cb6022aa22c2c70e8d396e2a78e5b24d505462a78a5d02a22a0a90acc19002a37ec4f393b721d636b403188db110e00bc34984970eca0f344998939126230cc61e8b4f163a0c64698874f1eba19c414d81e9242946fe07c9465237e51541098484a8772a5c85f8a788ceb19d4541542186d20d7a574c6930ec224c458e8939169e22ac24b8f09227e34c425f915b016e044c3a7850b15d1428e174820f04f1365e2948d969ae33de40a94be394c205445434bbb8d1a1a4c54842e585ca3c02491c54f1d4e49ac2bb94fb0b7203dc07690a30c5e238c0a8892296af35bc5ab935e907b0ba413c82af0e8d19d685f8ac88cab29741e18ac8891710646b8415185e20edc8a140c782a217f4793848b165219d432a8fab0ade031a33ac1510c62153c5a485fd1d023c9c2458b2907de1c6c32794df17c6179c9ad85e316d614d4366922b053e2eec33a87471686106c0df868b0d560df441e942115822b345248a85138e297aa10c761275b24cc49e8bf70fbe032ca999259950e44545304be397b63c9a32acf270c62153c57985db17b60714080936889171c6c31885fd24922f8c5a2867482ff2b0c53092351495054638d86310916153c0a88f2716522d2425589690cfe052416a86ab083608f20a8c71b0c62122c32786010c0649640a889fb0af205fca1d45798e3618c42bc84dd095625a40a482cf17fe1cdc36645798c623cf47c282d117fd0656319808882031954080417f9ef2153c00c8633275a3df434094fb0bbe113411d857902fe5084753837d0b7206540a950118a5e4042981c7bb19054b1e5fb887f15da43f454352598c02180c29552159aca455a72dce5b0aed3c0629a874693af1a6434d8a3c846f08dc9fb4725a42a288a327c64f0bfa2db475187bd1e01193e32792590c621c6c4eb87250c02180c981852b28d24b1c3e894670d991c9638d86311e4e1c9459484ab12d219fc16a927ca607275c327854f164e1c6c31886010c060544295857f29f6030498149d78c9e122e2a78b270e3618c460c830b225e275c8d0848aa87718043019416a8730774219543786064b441eb82a107614f860ef8a2ca68311547be47258e4a4d027fdc7bd1ff54cfe3888b62a4b3193c2a786310e362c9c7058edb13ae13748948f98a377233c1b251a18c02180c00b4eb1879a3ac2897c54f0c021c8426d8be321ef178431a933ea117078c0ce81a10af53cce69b82011ac9369e92c931c9b2351d4902464f8f7a193a6b6c0ed0af9304e2d9854f257a03e41bb8d6d0b660ddc56a81010ef5263e8458ec2930716cc1bd4961a296519c367464f9906304c327870b19961ec430183ef12c21fc435a92b7160a13ec2d982e71f4e36b49db8017002a43ac89581df021e018ca2d49618e161ec41f78ccb0c06193c6098c830a9e3de44c7840922e6260c4a88dad1bf6) (ReplayFast.packedGroup 6 0x3a56075948c9cb714a43a34bf997f235ba728d247166f2fdc5df85391f9e478c23587d30fe620446848349166e04440704e21893a3c2a686c4170f6d31be1808c6e996308e49fb4c6f8242508260cc037006648a44e447279fbe1f12327c037006649c44e4402988e200a2300ca9508e22b022bcc05f008215e4081872716c515e62bc80410c022a8c566805f2486105454283bd05b21ebc1f78a1113b226643278b93158e2b04add8a948cab2d3c63645798eca24cc5fb805f183218042bc899f18de302c4988af90e463c843d7864f16520fbc9c9809314ea0bdc32a4c6f92662fdc02f87231e421ebc3278443150e3a541658093291643bc3a3464f8c62193c39b922a97c718ac8eb465586920414af545798082160c2bc86551832028a5edc76512662efc8f34bd7a04a0e2a32ac57900be30642c180410c0216f438c93930ca92ea685f8a80973b24743834b55954a42fc53d4a0d962a084403745798b06017c04780930af2193a301caa514f629a43b282f7126618c41f3460180be1c645ac43b98e464e4a1c5c3b908620a341c545fd88aa12aa02fc0410c02180c02f91a11b0a005401f85fd12d2040a343c6a50c560b5a2fec6030c02017c2fe93b71ca22834020868713ce1d944988b1d1bfe37ea574d0eb179e4cda506c05f0c02180c8d08eaa939f36144b44447806636ba02fc05f088e44ca49ac6310d5a4672223c041020618c439186010bfa0b5416889691fb61b4a02fc0410bfa017c2238c19014616f432a8419126a2ab49878ab1129230cc870876114ae1a549d88a40926b01042fe805f1832028c3b28c1900be111c4e78539126924663e58918939f01042fe8c1901462a844e786931515273e0208c1914f63ad45524655939e19544cfcbd7261d195615a86550cea283401b849d09361d94499893112762efc5fb8af91cd6303c670899e8cab26f44fa8a830eca24cc49d8655177e39ac24e84971b26490430987d5027a4f724e7ca9b154a29ec53483bd2a261d9417b9579126624c449e8bf710fe2be458e87df05220e341c78fb303e2431c3e7499f939e252e6058a7480bf01042fe87231832180c3008631088e252c5578aa3150a2b3429c8c0b1286017c11d85790d01252e4cf848d088e30642fe894b141b19543b2499f8c0618042fe857919e9252e2238631183218042fe8041154a29ec1de87651eba24c436a8af91f1a252c9de84aa80bf2c7457c8aaf14e6161c1f8848d00be25a24a5c6310e4625a4885821d14d2544c7d94935926624c45fb8b1d2a1e34c472349259776248e549891f8d322afa441ca7b21f62a9232ac93312622fdc58e8f0b261d05360a69186890f114c243464f811e024c793863126d113a639e82c70d99135e9b2876285cf0b9c77843e98122136c7a6428f851e28c2060c0c1130d0976330868b03f62f4209ec4e90c25031e319808a80831c2c063813d04ba110c020862d0dbe2c2c81786cd04d319743a382c712ed01063278041027a3a04566870b04ba2a1406384430a9e2b04134809102f2135c2f3935b0bc6297c9128b6b0a6a25243a3886905d20b964d98a4884d3193c020813d1d022b34385825d150a031c22182690bce4d6c2f18b6b05ca136c1f486cf14be09ec90283ef11050b96172915084d304f412e82688baf378c8a844bf952e2ac46378ac2808304f4063864f0e16020c12e804109ae12fc31686df161621c46a586e90cba1b3470b954d173a25da26bc54f012205e42f3935b0bc62dac29a8747053e0aa41538b071c42022225fc04104ba1c2c09e82690bce4d6c5b584bf07d3153c04984db09ae02343678f9901e625dc1f444bf84ba193c0638083124a19544a49171126a279a020c25d018e193c041870b027a12fc0208f211652247c25685d703922e9248fc70b0a9e2bcc26d85e726b64ccc5b585151245175e09e870b1e42031c2a785d724a505e66fe81790bb5010638580c70c9e020c12e8041097f18b436f8b0b205e1974366874712ee0b9c4b240418082097425f8bbb123d249612e80c70c9e020c09e8e8117f61956385813d0f6e175e2a78b290596537c5ed85e70bc62dac78044bf8082031c5498a5d157e1a64ab540418c9e04f4740825d018e020c3858ac9152e2ac434984970ec224e45a78041011e12fc316854b8dbe3fe432e44bf827a3a040638ac9152e1a4c3278083158631b42a5821d012204f474080c715921c2c2a785e1097e13745258089044e4e4453a454b827a1c2c0e287b6897f153c2f0954d21de1b9417487468083193c09e8e81018e2b2454b86930ec224ec735893115f224e45a788ab126630f412e8a8701061c2c0208ac30c5a1b7c585902f0cba1b346d693a112c901067408a97092e1a4c4ee8a150f3653bc636821d058601046d685050e0e2474920808080832a5c34989dd142a26745308d3903f651dc173827304e20104025836d1ace0e244e78a7484bb031c3278083027a1c2c9c7912f274601b43728f6f0a6a1d1c3ac82a9054e0ba43db937126a5087e3168eea836b1894acf41518ea60e3a09ec64f0c021c2c0638083027a3944563825d17522a149818acd17c617f42a781511d4e11840da840b1252087c3168b42843f452c24286cf09ee51120a8c083158e097454a8aaf092e12c410f815084bb2a5434b868f14922b04173862d0dbe)) (q (ReplayFast.packedGroup 6 0x29342b18753176a14ec55e87a30b6237cc51a4d0d8e9e158a66fce01157932b618589869913124424a8ae6980f296c55a8bf98a763a925edd2190db52e963188b558d5a4f2a451c14b136d18467bd856689431f54451853920ce161c6d7800b0941117e3ac875b08bd182e305801b0c212d2628085f296571594579c53b0a722aa24cfc2df07e6454a4b3c2f512cd252e0fd94a30c3a191a493c0af03262c02478c0fb1532252c51a899f11e22cac1868a4d00862bcc0cd81df16522eb423f8927019e041459bcc4d02892bce2c0857b08fe2bca595c8f101f601a46088b298aa22bce2a9892691e3267c4a58a35153203ec03581df15e629dca46836b149a0cd40218f0324da2b44544861511d223c441187df028a4ba48764af395e6267c6564af38abe33f44a58ae9946a26a64c98abc933f252c51a855f0eb60c049cf8a7708fe17445d68abd19fa264e2a08dbe9297495c7bc815d81f60ddc2d9935902b924a63a79456921b0bac16382cb07551d3628c8093059a40bc3a145198a3240bc3a648438a762af200fc8c9177e22ac47384c5003e186a41fc20717922f2c06b80df24151fae1bc928a8f471e8c94581028f470dd41b78a7706f21dd453182ef146a2a9c6ea87bf15a112664118140846308c441f88430f8e02042a184990b0d1d068d68a3510ea22346be46f5879a0ff4661919b129e21a443a87df06324a8491e4675861e54ca301d2af23250d16542834514bd18063168c870cc208544e184f300dd17e672093bc836306c40d783488baf2a9ca8a8ac48af31804551454b842a1972295cead1b0a2ba2144c6a7238905e65118d2d14a1017e1088b148083104c3d9401b8036017c020933f020505ce00b941681471ab46c5401b8036017c740857901460a240b9915102f22e940e48e5482e715540b941798af2028c8a8852b0512006c2aa805f02f23954a5f84ac8a57028c0208aa31d022b341448a85003615542bc805f0b7a3c9c38d863118c612a41f7852b135206ac0e48a7318160ef40bc85a505ee25244a18f290b76219c43a887d2a3a04e41c7838d030e09ec36686df0e6e1804340856b043a02b47ce8169054b3fb4070428f90fe43f2144c2890146006c2bc85d7180e48140ba817d074e0a3c4944289814615e402f87a28147006c2aa805f01460a2415281739e5e05cc79044438dea1d1a1f3c62b0d4619fa152c0a30036301c902817502fa0e9c046828f96d62c1a144c0a300be2d6a0a6c3030669028e740801b0aaa017c2bc80a31caa378c594814d00be15e400d855501463a046f180411e4e18c44d483ef165207240df81c50b4a17842ed85bb09aa17e40d294b9191253a410e859e829b0724af540a3802a4c3200dc05f0082006c0a680a30e361ebc301801b00be01040a680a31e4e2ca41f7871b0c622a142bc89a914e60bdc1448acd07ce2cdc4398cde851318c44d48a731e4e45440e281bf16521c6c5428aaf00822a8c48684d50a960a3c1448a5e851f52e478182a526322bd40d480d101ea0a3a144ca7305ee18c4557853908860a222a5c7eb1581110e1db8c3d063628444ec83e885130bdc439828887d32efc61e8fe50ac5053600d80410af2017c2de8e8108861c8490287af1652152ca278b0b0c0605cc3ab8f6b0cea1b54a33876512662fdc987814d24624a4c540414d954a28544ce89dd15922a1c561814d14c105ce26d872100820fa457985e11e5205cc5b5931a8ceb136c39080910da62d243a089770aba52ac4c9414d9ade24c458e8933187a2efc47b893b0c3e1a3429c82f1076e34e4b05814c8c07136c3188b6716563e144f986808a97110c00d8d908887180c0208e810036017c4cf8b550a96110c5ed454b8036180c31685790e361a8c2a5460380be15e430189a91d02006c72a8b29083636b400a89e722e22fe4adf460380823a0400d85790b7a180c4cf894b0ce92f5e17b924c92972d5468685390eca24cc498893d177e2fdc43f8af9163a1f7c607894b1832388492a82f707e22fbcac89247069208b41158ae5022230945eb909a9a1b25f44de89f5150e299498e8a810eca06ac3468933126224ec97f8bf7163a39ac23991e31c423afc68683f915ca4164586460380823a0400d857900be3c9c38d863107de2ca4301899f166e1a0410e8c89061e34343b2893312622fdc57c8fb31295343629c897d137a27d45438a6515021d944998931127a37745df8af90fbe39446c94c899fb21d94499893117ee2be486283471ed92cde35584ab047a25a24c9c9932879215e42b876493533c9c38d8631083614aa486d449054a17823f5c6e70df204048fc428997de08749c0401b8af2017c020801b0f46175c39084db28ba517c2f08f2902ea05f4037828912511e8e64491511c3e105c3d18d0c803715e402f80411d0226a43f5890d0e42136ca2e945f0bc23ca40ba817d00de006c144c635051126a619e8413240a397c4a847eb80be1fac26d945d21ee2d223f5ceab082e3a0402f85790fd644ac20b8dad008226a43b28933177e364c23083ef127a1f7c923893115f214e46ee8015002e236c017888701063afc59b88711f013aae02f8e5499131c8475587ae8f471e8c04486c519113a0602f8e809d57136ca2e945f2ae21e2c14286ce8fd73c9c38d8631082e1ebc29584db16561faa393c7271a6d) (ReplayFast.packedGroup 6 0x26ec06380bb1bee35dc30a81df146628ac2a08eeb1292255c3c284290f4135de18088e911ca208c6328bb30f420fbc6068105136e3eec0688d769bef0c045268d05146a2a6460dc1df00861854574c8e9104602147bd8146817702ec3f0ca7715d22aca05dc55f183602ec2e8ca6b1bee342a05dc5410fc217446328587091a39fc4aa895b112e39ac2df85c10c2a184c271818903be02ec5104e7f8f3a30a437f93f10cfd174647489570c2a065661481df1441031e8ac92b30d5203340ca8709018d04c67988a74818f26ec09880c7007904c62a785ad0c663df4340844d094a1744098860b195e0c0ca524131937616b4047823d060204c42b889b6832b03344dd91590b5a1aa43849341018e496c73f40c7832a031c0469360826304c4a248c0c9aef35dc5154f6b8d520c0431893ca9e6726dc05e92d49e632b446f6cded18513c7e5b182ab082e145c30547e19466292c53a8abb152e2ac40ef87e10086043c8c24ded92ae21d46328f1e81cf18cc6f640bb87fa30a44ab895b12ba21d46328e6b0fbe51ec6708f1f143a26b45128585258244fc3f98d37101e1f2c6b280e705f6044486380ba9e3f3cc48c94c1b957a054c60d4ded889a41ba60dca8f157a2aa45158a431bda010c60d81df1e3d20e641c8f27019a2b4cac786a925123ccc5108a35144e28b45158a25118f30a429d88c69e67077c1118a691e9a2a9a111c24b1e662af44e6898d14da2ad45028a7f14862a3c17b95cb0d3a11c443388751152158c7d9858524ea4004852822321a53cce29d81df04963ccc30a88e911ca219c5d9856318523c5c2388a669e6726844f08a19149a2a246828a990bae010c2b188c9119a2efc60488ab10521f7c473900103b2267c85a8ec720213c9e3548839251203347998f691e4e2a9c55e853b1ed6302c544863127863aca7b5caa71292219c2eb85629e4f1aa49448f6b1442289c5158c290a763c9c9914f6b83be4b4c5348a6d0a7618544738bf7112e2c663c085bf0daa2c627b4ca3314ea4b4c5684f4d9ce630a2799c6a9107224fc2aa86a919ea18c4a044f2792aa1b5444b85bf163318c43849108907320e457580cd15e62c645558a9b156629ac6148a8d118f231c4ab4b19819a20e45758ad315e62c6479989b912f227c45348a6f14ea3c9c53387a10f3a11c481482c50802142c6c987fb10ce455c4a491e296331aa40668aa70bae364c4618b1919e93cce6148f2792ae319457986a926293c6e6148a6a95a70c0c3df91d507b61e5457a94ab1107066c569483990722bccac794af287e42dc5da4839819a1aa441c83771aae220c7768ad09107220c12587a112ae3bae632931491072aac54d8a8d27d64c3a41cc0cd0d5216dc41c8883156228a455990f914f9220e469888304963bac7768b898f422e247854eed8bae2a24a198c7318152ed65da801b15e53bae54b8a33149629d45528ab1158605cc0218d470d3a448c2604eafa57229d2669c3b1075607149554af39dd62bcc54d424b9dda53e4a83423b9f66529c1a64173952e11c4561415387fa29b2066c62b0d520334757824b19220dac18093cb0e121f445f184a7089a129411d85b71ef2196c0b98153190d092e0668cd30c561aa41f38f2704953bae5798f1a9d5f033423f93389a1736c45144cd3889a4ce21f5d4f91f65033631586a9007a0c146698eaf019a414412593a909560fac11e8fe287d74e74685424b8c563f0c1f340cd9d5e18ac354803d060a334c6a587bf0eba2d0c06180c9019a321c037865b09ee0fac77587130e2a12ac12543eb860a32441b585b7066a3dac94783ea819b4bac3df86a90c5600f45a183050eba15742f88eaf0f7a033406480c30a6e334c2468f331ed607940d483d91ed20cdc1b58f4c9ed70ddc0cf8d709ed317c40f281a9065616dc4284f4d91063d3453b8ab31b7e28d27a6d34925ba3e2a799ceaf012212aa797c09305d51a1e1f387130d0d3abe354862b007a18ac2ac8eae9e5302940a341538242078407a81529e4f2f7c39591c49dd71a043a3939d04792ef635a8bbc9cdf0dd419a80f3007d325672a8c9501224cb2722c2ef1dd5205e8e38e6f07590f1661483fd1c8a255a097c5ad0a9a0f142bd857d09fa121400c844d143604bc0e585a2878b378c79483c510da39ac40b8ad1146629d453081df07fa3c9c2194817878a21a44a4886d1cd6430c6618f2e878b378c0688f291e023cbc02582430b060f141e68a3314ea077c17783fd063a10dc0fd82dd04e6087491e88791cd63c9a1e2d56306360c8417792df05ea08244dc8a671442077c6be8e2d08020ffc42d88170ff6046486a83c502813cbe50f92d3149d3ca6068888d111221a45d98f01285e222c5fb8f2905de4bea794c0d1111a21a44478e6b06363c9e1e68f219b6228ca780ca6314ee4c245684ef191122ecc7c54e519ca24cb2775c3b71f8234ea755c90508493a065278a21222e2992720c5ad1baa390472ac5ad0a9a465c5b64e418b5a15347208e518122072c64a8ea29c834cb4097857b003217b42424de38d6a1efc8274dd58a9a15f407e80bd00322db4a9485a69adb16cc2a98d6c9b231bbc67f4d0d958a34347b48ace9a1b175c5538ac510ce34341038a4d0d6a158c5538bb50a762af43d185b120e228d2686c867158a2a9c2eb8d0d10d219ec5b9868b1a0a))) (q (q (ReplayFast.packedGroup 6 0x40a5cbc017002a120c479892f03d600fc99b8b9711c2006c081829315d241bc47190eb1fb21874a734b97802e005424188f3266e1a74497847103d644ac29d82c90dfe158c4618bb316ee30a49e48c051be2279a241d339002e0054497803f0d0e040c5038b9721d61abc01c81eb2bce14ec8958461090613dc27f856300da230c3758bb30f7a30a49e44b97802e00545cb892b0f7e1bc43c98d1126712e5e00b8015125e00fc3438103140e14ec0f5912b0d5e0f345cb861d16d207ec99c8e2708c22f125cbc1eb240244aa465c6af182907ae00a801711962f2c3058ccb1e3e3e9c0ef8015002e232c7568d8516fe43ac9e481eb06de2e5c495898706ca0fbc73987a0979716b46814b97867a01fc471926106ca0fbc3d0901527a9232e00b8015125e232c0f5836f1d5a36145bf90eb1e3e3e9c06e8b97276e339c0818017002a24bc503853b266e3ab46c28b7f21d600fc6fd8bcb22e21abca08860f17d5339e99b90eb1f4e005c00a892f01ba00fc34388f31bf62f2c3a98ce6972f005c00a892f1e3e3e9c7568d8516fe36e487548cb9d5a36145bf90eb1e3e3e9c00b801500361ef48b98063140e238c5cb83b712561ce446593b69e3f005c00a837103d630143de89e70eee40148478dfb0d5e24bc9db8dcb11e507ae00b80152bee0c1c0f54d038a9a340a6bdc6f11af5081600b801504093bb6034828526753bae9ad88369cff4dec8804e6f9e4e399e1ba80ba9caf395499c4df786f2372635a877a9aef03440828e550af9358e2be84fd1da1355e31887091edd04c60988ab099db0c049a54be1a18a2a1c17b8a74859313ec16482aa8b4332e48e642d78b42072c16b4bdb9532294c2af8a252b6a0a4c5fc8a8e963347c43ce4ae981760dac41c41bf8b5a0ddc0ae80f9243d067e1bb83011c5640b40df819e93771ab41808c5f279e4f2a4d3c62b1f861f4201ecad7094e08e4353862b1ec200f24b5c4fd067252ac2ba85f2847725ac11d497f9cce1d8248ad36f0af5234e1b78f74913b01740d3863509fa113c4bf806e88ef154423f857f00ba1982189ca0500362862005cbf7177e14ec3c287810ac60a740c984ed1a6e1f4c02d8811113a2454469800b01c20c4c5ed88c08017002c057847691a72efc29d856309da11c436d4827815a462a3a5c54d1da215f424085f68ba3409c4ad45998a9a16cc0ae8c1327f24af427e85f68b2b470472b42c98a6a01b4175414d829a1dfc05d837506d60b242ca85991e4e2acc2a681df0c2a239c5fb8c0b19c62a222ccc6a90592165490d87110f7a1e0436a8745199618c46318bff27a64e740e693b68b2b053405d8377019a1aa451a8a2d1452166400d87bd129228ac8278867144a2cd451342c9829a02ec1bb83750d52165451a801b0f7a1c4451585410b3225244a68c651cd6161c309848d0a5235ac15582c90e95166605d8377029a28d43548b050efe032c1818ccb19ea2c9c22b85988b2b160c0a680bb06ea0dac35481df0c2a239c5fb8c0b0b2a29dc53287bd0e22102478f87b08b2b23a463288d31f51065603485f6829b02ec1b583750efe1e6c79380c7029a154c671414d8d5202ec1b583750efe1e6c7938631007a154467180c781760dac1bb80c7216e288a063d0b31f1502ee6ab80bb0d524564063814d154a2a6c9448a2703be18544738bf71816165453d414d8d5203347fd8d570176031c0ca814d15664a2451a85d703be185447488e710ce2fdc2b18c0b0a762a245758abc829b1aa46ab80c70ba22efc43388e712920534987928919d9053635480cd22b23fec6ab80bb018e065443389490f0a0ed41818335029a16563548cf50c621654759414d977e239c0a68d0a8ba31aa40668ffb1aae02ec06381950ba22aac4138aeb1f8e504a413d0b714f9174635480cd1ff6355c05d80c7032a4a24413856b0ba203444aa8bf70f0a0ed419a8305274e33d2413c9a706062bac4dd8471145a209c55a49bb944a2a3c413c1df0492185406888e7104e0cd24d3c8a308e2289490d950e914728b490d94928ba34a242b1856b0a7603443d083ef0ba23e2c1808f0f13c64b522e8c3ef06062bac19a833702a60f5c7878218832b2b445589289146605cc0ef861511d223944338bb30ac6360c29d8a8715d62aea063c0cd1aae02ec35480c7154a05cc6c988c3163a4c5a063c583019a02ec7fd80c7154e175c5da8eed1b262bac4618867157a224c4a48b18818f03348ac80bb018e04e433281951292250c4a6886718ca2ecc73590750f3a1e8467082c507de12849a78301181a3c3c45144a1a182160c7858d93183238e41fe84a0832b1aa406680bb032a33d424690b70ba1246e4d388d08ba3160c5408a7914f650fc6e441958d521e141da80c706060cd40a6c0f501d618c467a870917c2347a063d1590176160c2db40bb818e45642d692b31aae3fec2e88131017629dc51a81df0c2a23a4473882310ea2fdc1268d630f0a034454483b5029904c60988a3281774acc06380bb137618540ca895517ee1e141da8c0b03be288c181833501e63e0c48d49bb8d52239c4728bf717663e2c1818785076a33d47c18e6e8ba3174455940c79ed602ee354830f019a45647fd8d57256616b44dd80c701760c046bb8aab148243445468d0b0086077c34e8ae89aef1aa418780cd22b23fec6ab92b30b5a) (ReplayFast.packedGroup 6 0x277c9db444192622be401c87b51f3a08ac1168d41163a1fe49e48017002a006c50388db110e4a6c0888cd91e8900e61029171018e45443b286b100710a3e9b78caa807324f43ef820522e243ac1098017002a1ed401c8d8504ea09cc1b982dd22a63e9a105c6a7051d08162208dad018e45443b2893317ee1e043da80c722a211046d687650ff24f2400d8a072af2005400b90e1127a1f7c4988af912722d3c4998243007e236c443802f1b0a1b5c6a887f31a6e2c3442e8969040a279c30f852b077a238c4a8820b05f24172105c61f1076225c10590351756230417d87c511c310fc2df452b88620b8c11482bd0cdd110600b8015009224bc3fc93c9018e454431b87b50036281c01c8d850f764e1c58d90eb076a4d5c031844119fe17b415482730eca1a2c35594c9126224f48c389e71bf62c743ef80d11c0235f49db89a51f4d11063fc9401279101263fc93c90036281c29d80c722a21ed41218017002a236c443802f1d5a3614024892d12a2238c2958bcf00c60edc6ee876501be24cc49e8bbf187a225c46087df0ac64cd484485bf088207bc2728f928093005c00a804911c60bdc3fc93c90036281c06391510a761ed446d8887005e1d944998931177e2fdc44b88c115f2158c5fd85c10b7e1874a1184411f66131c27289e703ea187c7ff917105161b9c4e14049818e45443fc93c90036281c29d8243002e0054443802f070a238403182fb05f237743b280d1126624ec5df8bf7112e30dc2b18ad50b8216fc479818b087e11c468487cd0f8a20bc40887e302ce038402481d303660512470c01711c24b8487580c722a21fe49e4801b140e14ec00a8ddd0eca03444998bf715aa23cc5a8892b07b651944774b518a7648e256ac01725c243ac10988910672370c6d648e1818e454447090e11b5923863fc93c9002e1eec385801b0dc21ec46898d8107324d723dac7f92792006c50380c722a2005c00a83ef11c236b43b2893317ee225c3da892f0f0a4384adf83b521d6309c0af918a8f6b031c8a887b5276e005c00a803f1d5a277a470c7b5276e031c8a88017002a00fc75688e1125e277e5f688ef9b8e3e9a470c0c722a21d9449d8e6b1c321fe49e4801b140e14ec063915111de0fbc470876512662efc2b184610aca30f400b801500c6236c017831907d207ec09f917091df031c1f787f92792090c8a88ead002e361400a88e31b4e0d8c295836506da018c1db88ee91c343ac00a8c170dc206040cd8c8a8f6b1fe49e48017002a2384495858307de1eec385860b0f6923be4c3942691c31fe49e4801b140e15041f78243018e454400b8015005e3ab46c2876512662fdc61e88e111c6369c1de923106c62f3c295836d266a018c7d3829b1182468ca1187c313cd23863fc93c907de25441fc83fb018e45443fc93c90eca24c458e8933112e2fdc00d8a070a82005c00a803f11b6221c0178d8512d2279c5c387fb198643ac47083b5079e0f446138d3702be1714273878091c3031c91191508faf0fbc1fb87d711c51fe606391510eca24c45d9879b002e00547568d852a4230a43d092611a9a24b23ebd26106c9125629d8bc6851f18ac34241b9906a24ec6b7416382c6074c1fa810d051e06e20b2c2f10a82059408480d323461fe443644839f963eea063c0c71bf507ae08787d720cd031e00b8015018e12548b88b511f4e07ac92b88ee83d7031c5a88fa70b66005400b8bcb276e00fc24a91710d0e279c24b86af03d644ac24193c907fa089c4ef832725e2238c484890b106a21ec7008f9d11c243ac56a84811a69277e1138697092e005c00a88db110e00bc30e874f0ea2189c312923d10ee21e436f8c09169e20d432e86730b1a4a5c0fd907f13bd2d4600b8015018e2f2c5a893b6972f515c3a791d8892b005400b80c717964edc24a8fa716a3120c9e481eb1bda44aa301c2ef0c05125631b84832792031c0f5912b0b6612543df8dad185237dc00a8017018e16cc6818483279207ac8958039266e4a3495190ea892b031c2d98c4913ce187c00a8017018e16cc68193b71892279c24b81eb2256120c9e483fd28c2334499b90eb044e4bc45a88f9c8907006c5038015002e031c5e593b70a8207ac895848322e21abc58285b31b7e3e9a241c01b140e30144f38015002e031c5e593b7092e15040f587bd225618dc30f848311de51843f88fa721d6351c1779558890730144f38015002e031c5e593b7092e006c503854103d644ac01c824328ae4bc47d38903251a0a4e460806321d5031e0f5912b002e0054443802f125e120c4798471018e1a2c35486b513ce040c99b861f140e14ec1498b5d1792158cae986d703da230c17d8b7711264bc424a84911f9a16fa149c293002e005424188f3018e1aa44f3861f0d6a4cdc497847103d644ac4958739276e125c19388e326522b4c8754293802e005449780c70d52040c503848311e607ac89588c72791031e00b8015125e120c479847103d644ac01f8d85172e1efc3de8dad27922fac4708103052635ac06388e32106346a5f5c53b1bc230a25e2d4850b6e1dd25cbcb97178a2f7c8754bc5972e2f145038017002a120c479892f08e22fac4f3861f03d644ac29d82ef22f92fae29d81eb2256005c00a803f1b0a1a145ef861d21d61ddc1778379100e3e9c461915e978b005c00a803f19ea)) (q (ReplayFast.packedGroup 6 0x155c0444cd58f5e1ec477d81cd00290cb6936832d0af6330627e857c991f103c8984c39a6f61efc2f691d4984716cc1bb80f902b1108e048809308452bc65789396982b25244338b3514a5301e1859312978b2bac2f887bf17892f3e1d883ab038a109245bd2410c26059c28388b6978b2bac2f88263179e1ad45e24bcfa716485c39c8bcf14d2289c9698aa6979f1ce490b85832716301c5ed8bcf07fa30a44ab895b12ba219c43488751cd61f7ca3d9059206e338430a81df03ae287c1778d41163e42247368116980f29b45278bf9144130166038a2c97f703740ef8cf10ad52fbe5df8bef1b121b5474783e897df23dc5df95ce979f2af429d94b09797105c20a8014978f181c00a4b9994a637fc52b4b518bce040a59dc0f101112cae60983d7060627ac779875c95ab37f459d8088940f2b2c53b8a4d2a6a2a2227fcc6510ce2bcc595951682970c041b592b1011e072411f8e8a817b0c04a3884ff2562052c05e950d1ea207044f3c47f0cbd13fe3158d010cba13fc93149dfa3061e024e7c62520810b5e2d382d70b45261e00a823d2aa125461578218811b1a9c046492b8c6213d4976892a925f1e04568455da74e1a2449681488ab715742ad8088925b0734725408d8c564d2a045c54119810226044808d01160052495c6b90cfd16062c0857f0a9a16e201fc03f0dc22b4436a8945159d00fe38486ab007e1d0c3188927a3321b2a01fc6ab0e1218c43e086e10d9a1b2c471867f24b6115401f892700da27cc185875d278612aa493c6ab0f821b8431887090d9a1b2c471867f13f6496c00a8927043a23bc53b8acf00de3bb454482f717d22fba493c455007e18c4035806902d64bb44f9936b0bd636d42ed830b1ead24662eb943292271c2403586e30e8e13bc451416f82de177a479c63113f523be11c86ab11c51c562af8cb928651c4e38a87130029238e3188b9891b728a45208a8d1536009c55548a38c62347a443cacd16be2b3a41dc8a31585204e1b4902c8ff313f40d385f68faf0804004802d0632064c7fb47c39126250a01eccb1007a08e456b8b6503920d84253881280c7502c303860500c503f63ad847f01f91ed60198035187226e212dc79d058a1e82030c65d0cb6096c2b784fd00c11b6e31686e70f26196c27e8cd48c2f106c00a4247861e0edc18c82472c124de22fad1611485091e1238a9e8a5751d43d885250f6512e627f8576888312142be443d8126109214ac36b0669098e3df8262852715dc2bd84ff0be90a3e1428cfe84c70f6c3cb8e9306063a4403481a5128d082e18183db26fe4ad201ccbb3112649a2017ca79151a28946d08a66802f4a240cf89bf04c63de200ac7f92792005c00a803f005e273c4f3402f802e00547568d85005e4f24031892d0fae00e204ac13d0ac500e6063915100724cdc34a802f1da64f22031c0c722a200e499b8695005e4f243b58dcf126101263a882f305ea1f2c62b87ff0e0619ba017cead0036281c063915100724cdc34a8017002a1d9c499802f0a824edc29d892f007e277a017c0c722a2323c00b8015018e454402488f30c3e0a3c6d688c111ee1e6c01c9337110e00bc6048b4f00c6439c105861f0d2a089c6f782fb05f202546368511087a24643834063802e00540639151009223cc30f801b140e0a3c6d688c100c643ac17688f700724cdc4ff8bf7177e1a5446d8887005e07ec0ff8293125e082c19e8dc326e1082e4a8820a85270924a98856308d619044938786851f005c00a804911e6187c14986e1002e005402488f300724cdc0639151233e24f43ef893115f219941478295060200e475692b106d23e9c6c2836507de435c6c04295818e454401c9337002a005c895953511c60f6c181889126e203446ee892e851f012401c821907c23602024c017002a0a3c495829500920f6c7424049802e0054024892f0036281c29d8039266e031c8a886951d361184147892b0dce18b41a1866109be01b410b43438dce18b48324295818e454401c9337002e0054024892f0d2a1d84147892b052a24b449e87df0036281c29d86651d5a361474d846106860c041b292b107de0da47d381df08661eec6114343802e0054024892f018e454401c93370d2a1d84499828f1256006c5038c3d0a7643ac99a806303f649ec4604295802e005447180c722a200e499b86950ec254e4498428f802e0054024892f0036281c063915100724cdc34a876112662fdc3c28bbf0492064c3c0829d110e236c29d8e9b09da1fdc48986370db501260248dad0416254419e8039018e005c14783b5052a0f340fd90eb25c24dc214ac3d100724cdc11380c722a21d9449c8c090d2a0a5449d8e6b169e24cc5fb8017002a236c443802f04a2094c16f8427085a2bf43a88def0ce21e0430d85111d1212e430b428f80724cdc06391510d2a2ff2105c0c728e508164988af9044e24e45a786950cde1d441a58347036e1894339914f163a30241a1810f022233643e291652275012600b801500724cdc06391510d2a1dac4988b1d1bf6261c00d8a071c020a3a01cc017002a00fc6c2820522e2082c4f380390f6a1fe49e48017002a018c06391510eca24f43ef8933187a422443f830f0036281c121802f00921504220895111c64cd41db90fd11820c6c05687c28093031c8a88017002a0124497803f1d5a) (q (ReplayFast.packedGroup 6 0x29a24d7c873187a23dc3df86db0e9a1ad435485f50e72195443b8a39135e3894706487790ea255c39c874d0d6a1a2c25a8c29149912d643b8b4f181221cc47b861f044e4bc4103916b096a439a32aca9114a628f45338a9315320bbc103822707fa48f466288730daa30f46ca45f599061d3435486b50db6195461c8fd90bea2a445468a8f1526512c2a0861f23a117d632a8c3919061d3435486b50db617d45408aab156a2afc964887917df20d470045f58caa30e43a686a90d6a17d453e8a5714d629048048aac8beb195461c8fd90e9a1aa464186b50db617d452e8a83156e50d4a9f8541076e219443e8893100e0e3430e827b0dc23f5a2fac65518721d3464186b50bea293c51c8a6514da15047f045f58db61d3435a8c830caa30e42fa84970c3e4bc45218a371733150473b45f5920630f45cc854114b217d453f4b99921220d469846558e9a1aa464186b50d161b6c5798b9915362a7c5458a3f154229a4a8b8227092e195446a4b998f7e1d346418af31f9a04e435486b50d161b6c3bf8b99138226045488a53151a28f44fc8a6715260bbc113932908e62fbc435886d167230245e68e0d23fa582c8294bef88e6081c80d9057063a2fbc06b88491a692e663a686a90d6a1a2c36d8b99132227445048a5b25be29145558a6f157e43a424b88d111aa23646168bbf187a22ac5a7887b01be45a480d922f23c21fca5ccc74d19062bcc35486b50d1611c4a0988c31192233458e8b39115621bc60c8f4f24423fb46988b99265229027f6c74d197a11c464186a90d6a1a2c3df8a5d148e0bbc7df901b0daa20fc2708f2c9fcb298c5628a89149a3f845654fe3955629f452b8a411fc22ab27efca9114a629e451e8fe115253f6e54f8a7b147e2a847f08a5499071d3435487bf1906040a7e6c74d0d6a0dec3df87791f9a16da67cccf914d93f363a686a90d6a1efc61c94c11f8f14ac38c8fc38e163e327c9ca7d0a823e4a61cc7bf18722c6a7e0ca4f1472308453b4fb3808639d2111c22314413ec63b68abd156a2a3c5218a2b14fe2a7453690f3156d3ea681a87f299f32ad45478a4314b228ac67c8a9c988b26cc62291169f4f296429d8a5491b7236c52b474d8dc21d327ccc3f714fd033e06780889d033a0453b4f9394a229f45408a831cee29e27c6c7b1039a1eba38cc0150c161c645b14c05980a2a7a7c0ca8905e2298a093c1cd0f6100ee093803a9087210c5534eed86ea0cd24d7ca4f14de26bc51c474d8f7e1e4c3ca81a70e9a57cc037474d8f7e069c03685ed09f21bac5e28bdf07c91b6e35787bf0db5146628c874d0cb936be12d8dae8c4f189c46081f30ce12d26a658eed0a3e265a3cbc79716921e522e8c5d11b0539a66fa8e1d1cd200526f4cde91bdd3dae2468f6a9ef718b46764f758ab232aa7b6d23b0b7d3dae37f87d09ec3528c92d89969ea307343054d8b8d66362a798c22718122d3c12a8def05ba1bfc27d860516c53cb63c990190f291d363a682a705d539e63158e789e4f21d416d4f1f85d61d1a779c30501113ab607a8e9786d20cd2300c96b0f31004674986e723a62e2c00881a70c0103be07780888a971bf42a54e8f9a2a1baa252c62b2066269ca0884a528d139b6292860a9c9729a41c9923c9c331abc8284dfd820a0ca26fdc5591d65270e18183051386113c04448cb8c5a232a6f8c62d0da2528c4b2937b178a44026bec6310d4a57fc31486e704c64dec32d879929062f147504b298d5a23e2042c1fb010920f6482830b86160222095c5210396005208ec2390d563c3c9cb81c91b1e4f049d78d6b025604749d4804b107a086c13a488d807e2b2a15dc6b50272090c2af8a1913c226849c5836f15a22a64025877b19fa0f340ef8b29158a23bc56584971992223447489491afa10e486a924123c60aec3fd885b1c5933263478e9696534adc9c586b506de04e40258b2904f21cf47964b2995a22ca40fd80131d6e2a22329c6530afd03c65448cc916522a2431686df0cb61974240847f03f60844037808901e215ec2f7801315a13786316865b0cba528c4b28c87932e147c36640fd958a03f41878b291b6903f61878ac50c5a157c92b836f146a29dc5948cab0616022423f80fd0cb633f464389a90bce13748e54db58c5a32ac8198dad861611fc0444da79fc61a14a3490329b0b1c3438780149a9b499c18e802d06420bd41e592129a6b1a443f990912425346e5538acb002e2acc54c8dcb212d34262ac8b2e887b024421e44698f8e11a45864cc585de38346628b329a070c0c1d8427386f2012c1394cfb85ee47447d94cf185ee0bbc54383d914c12446366851f0da116a618189110b5218c44a8c5590eb924461818093050e24141d5840f05b227ac6788339066a13d43ae89110432254431a85ad00da3ec457584de89eb1d5c2ab85550d9a1b4c27a84de9223024c181875d0b4e08644a88635122201b426f8fb099e30c0c48282870756103c4f58415017e03fc2a685ad1f06553c5b645a9860616a419983352aca0eac1d881c519e200522d4c30306d616a4ab283390ab21d7431a80892a1a02fc1d68cfb002a390c4964cfb812210943028df50ee216922d4c3ab07622f3c0e289eb002a18143908df50ee216942d487570a361b4a678c0bf032e03fc0c0854d0b5a17eca78932e99cf33ec61445598ab2) (ReplayFast.packedGroup 6 0x1de41bd84130f621bfc896422584461d3435a86db0f7e08942af84630dc2320c3df87951df23cb23f6cc830f7e187465a86e10e16407c365446384461ce42af87bf0caa3f1a017c2230abe2ee43a686a90d6a1b6c5488a3d1526187c017846314f23f7c32a863f14cd19563df941b23a60ddc39c8c830e9a1ad41808e1d0f220bac79684f90e921c5c38c946b18dd118e3a686b50db61efc112cad30bea01041b8830708260d7c0e59398805f1d3436d8a910d522a4c30f82230e72320c54789f90d6a28f44c089c10abe2ee43458a25005e2b4c5298207239a03745e488cd10de3532017c74d0d522ee435a86db0f7e3f7c2db8c47005d088e1118a99044a28940ef8bdb0c2a098c4728fb514f1089609c874d1906088c5478a990d522a4c36d8a910c3e27e435a8a3d130227045dc868b0f7e08941c28ad30caa294c8478207151a2f241df8c9b08d611cc23185310c2623a4473886718ca2c7c69e4463917a22fc58687ed05c2011c12b8849177e30f458f8dd6844b2a4c548861f147a260453c8fdf1b06383c4ab895b151a31946f388091cd6089417f82fd22c5088e2af8bb919061d3435487bf08c6098c43b8223156e2af47cc88a71c1e3aa455448a79906098c53f8abd0e9a1aa455b86b5148611c42af8bb90db61efc5158fb106d60c04264814f03f60ed487388ff1afd088e2af84630e9a1aa435a86db179a229c73b846304c6092c5e6855f10ee11c43a686a90d6a1efc1118a4d15962a2451a8fb314ed088e23182631906157c5e6874d10ee11c435a86db17d6088a453cbcd0abe118c43b82630e9a1aa435a868b11fa157c5598a4d159628d4a5d90cf0c3e0dac45384c911ee328a5e6c55f08c621dc131874d0d521efc7078cc511fb157c59a88c317662c746c18f3690ef098c5dc874d0d521ad436d87bf157e2b14a7088fd10ee423c7548aaa90ef1b6c1318a810e9a1ad452286a90d1628b4021887691fb2afc5408a6f1efe4b2243bca45145a0dac18084c903f637ca231c55f19061b6c3df85f508c6423c60287bf0bea118c8478bb919061d3435486b511fa21dc5218a59004e28aa47eca5d148e009c51748778e9a1ad43df85f508c6423c2388877146e2fec50e48778f7e17d4231908f10ee287c6db8b3490ef11c410390e711fa2f3459a44638abe2ee4641874d0d521ad434586db10ee118c5318ac5149a2b2c2eb82070c3e2f2243bcab51552290c55b8a5908e2081c96690e688c71d3435485f5067a157c5dc8c830d6a1a2c36d8877132227445048a5b148a2afc5558f5b092e234446a8ea9077e326c6168bbf187a22ac1ff840101ae504c8b4846315c921de23885631186232458e8b391156306443b922118ea372c67c81391fcd31d65568c7514ad33e623885631186224c8c58b1d17664a5c7dd90c7036636ba123d10f0abe34c44688c3d1b96296c54082f1048d2ee6641874d0d521ad434586db0f7e1d4c6ca8af30e72210c7d48fcd1fae3fb45dc8e4b0a7629b41138cf91c1e3e9c25a923c99f3392c29d8bb90e9a320c6ca8af30e721aa435a86db0f7e33e41318fb09c972ee43a686a9190636547f68af30e721ad4421875314d23dfc7254bb98e9a1aa46418d950db61ad457987bf211e2ee47d38e7786d60c0490692d49be7360c0ef944c9773320c6ca87bf15e6423c73b874d1fae1b6c7e686b51f521d4c3a7868b040e3fdc5b98bb91be53fde3a686b5190636547d487bf15e6423c73b86a91fda3f5c36d8fcd0ea61d3c345846f93fa261410380430efe077c30a88e90cf6208c4348e0d0c8e051c80d846f1fed3fe637086cc9fef03648294fed956e14ec5504fd7951e14ec5454fcd956a14ec54f4fa9948614ec51f4e77944e14ec5154d959b2a39dc2d685370f7e1b6c3a686a9200a311c6ea8c390ef20d4e72a835316361d7477c92be9cef1efc9c387bf1b2a401461c874f19061d3435486b50d161b6c73b898915562aa450089c9151a29045568a7d1452295c02182071366077c435886d1672302461b864722d63e940a3846f04420b8406c8fa89cef15042a18545156a2a3c521898d14b228ac5028a7f156e26cc02181df10d621b460488ab186e39da7e0ce41028939de0a2916b265639060868c569b2b1d3435a8f790db63654712ce25251a17d2712c7bf1c1e17d26cac7bf0e9a1aa436d868b0d6a30e46418d951c4a4e1c7204e2595562a345358a41155a29f4a9a84b5270e295a6cac7530e9e15045478a43145629b45898ab69a6b29ac2a08a6c998b2acc6e58aca935f533c5534877947a29046988a468beb1d3435486b50db617d439c887714b629145378abf158a231e11383fd1efe3e7243bc7bf0db61d3435a86a90bea1ce432a887714ba29c45238acb118e308454148c78e9a1aa46418ab71872231c55048778bea1ce443b89af0c3e1efc36d874d0d6a1aa432a8cc514ee34d47e08a649a6b1d3435a8a39040e320c536861f0d1630e48db853b2b4133163a686b50d5217d439c86db198a281c61c85d72a5d3316177873907fa2ccc641874d0d6a290c0268ce7147614ec61c8a3e935f1efc36d874d0d6a1aa432a8c8314c628dc52c8a4f2a6a294461c88c714a921de2fa873910ea255c43b942f14c521de43988f70c3e1efc36d874d0d161ad435485f50e72195443b89af14723f641038c3916e6))))) (q (q (q (ReplayFast.packedGroup 6 0x640c2418180320602099c0190265070618085590836181c30281490381106e1808559195a106c0e0c35f13c6070476e4cf994964eac54b441b88360522656ccad06b64eca656ccad01220c042ac85a51bca4ac43f885ba998b0a8c3674cad860215644098125137e106c20c93a527da379411f8e950111328e4988b1d29e50ee6049808f0c160ee2078c0fd01e1320e96e879c98f703441244c75844e2c4a639d40715a1236e46d8a4e98733eb42d14c2380c64b9c0634c0783be28ca602cd31151d274e4e9813297f703dc2d9815497df432ca8c858b1a62043c5124bdb87e21fa25e6caa514f61fa45134bc99186219c57c89491c8e1e045be4bc5a8ea4eca5a1cb431f0602225dcce0b011103c60788a6297630c2c6554b658a7230721e0c57507824d6a105c1a519fe179407982a1041508163ac92b0822724e44988205169e2be458e934725e2044c3a7875123c231647a487fe87231f244a480df01ae219c404846d0c4a4322182c12506e23de4906819f288506f607b85e70af504de07c83770b663de40ae8e4f184606f45b281bf026e4a34182848123be0e4419b4b6598460ddc2d98e4f037a35b49fc813696ab03e4a4f4b31824a3952590c85f1c592c6e30f82270f0a25244a7867b1bce1f7c4ff8def18da10cc218851103ba4522589d2af1f392c062e085bf031610fc58041e3824a0dc41838f7902b1056e58d83dd15fe33fc3c9415986be056c0ac89ab01ee078a252c6a51fde2e4469386a50b66333c2524ad3879a0bbc3e449a7879a0bbc71447c998f60c622aec4a7134d12a62ac83710b62410c56c84a915a607342ae87590f912b4e4f193a68abb16c456c84a9208607343e48b65061215724d7c1cd26d123fe07c891691fb16b45de48778d5a0dbc43b48db87fa298a45fc5b30fd522f62aa85b102463bba453c6ad06de012c43bd1a51a2e0a9c10d48478b4a47ac0aa483386de4a2a3f6c4a71ef91efe0d182ad06620f923adc41700291d369bb8cff0dfa477239cc6af16091b6e96c8cc28cab28d43508c731a6517d6a148a2a88fb28cc552847d152d14be3ad875716a907660ec8b21104111f65308a4b004e2b0a237ca2b144a45bc516442f8e421c8c00a42df8f7a318a060c6e7048e18a416f842f0b5a15343bd8cab064a030465691391bc110be31686e70cb618a4aff948304c63a8216fc62d0dce196c314847f08fa113caff82631be1091e6f186b311f20b7c123862f009610bc37386290cb611f42278df0885f1acc8e7837519d90b86068948c848f1acc170824687271acc47c804b239d0d4e0fd862885c318b4603808885bf18ac16f8c0701120b7c1318de30d662f143158d7d0dce11f468a8f910a050b7e35982479bc657fa0b2c301060a4e9c83741638c622ffc3b481cd1406182a017c247005e1d3435486b50d161efc0b185830e72423c0b2826306d6311c180920d0b5a33f45988a8b147e29ec51381fb07ee010c0ef944d0f4105960178bb90e9a1aa435a86db02ca2a2c61c8fde82cb05943df824702c6423c0178bb90e9a1aa435a86db1fb616b42a6877906a63752119c04d147505963df824702c6423c39c802f1772320c3a686a90d6a1a2c36d8c39130a27f44e28a9f153a28fc5508aa7144e295430f937908de010c0ef8ef50c2a23a4473867b1046379c44b8465028a17040d9804882c700bc5dc8c830e9a1aa435a868b0db61efc0b191d518722a7c5458aa11536187c24b8ddb0dfe1b84796806d16c213e43a4958505d5058e123802f1772320c3a686a90d6a1a2c36d87bf0726058c54089f512fa28ec53f8a8314f629f430f90051446010c0b28a5128de08cc7f28fc316361c641da850503be380423188d111b223dc61e882908ca468c7e042338086125c4be89bd13ea3b3c90886ff108e22943708fa5207a130a0b2c7bf005e4e1c53d41638726091c0178bb90e9a1aa435a86db0f7e058c5508a9b1fb6311c2db86552bf6346a0b1cbb919061d3435486b50db617d40b18ab514862adc7f08a5882c70e4c2fa87bf048e401419e8bb90e9a1aa435a868b0db63f8c0b18995157e27545238a2f2a8a2974021820710d621bc1db82f118121d540b2916b1f4a188c83682df0465058e36d874d0d6a1aa45dc83930bea3f8c3df8247200a1a2c24b87ed16360ed47e187190a0a1c5c3d883ef1a62234446a88d9106a30f444b88ab169e20a43ef922110ee20cc52d8a450086058c0ef9113098610bc29782df05c231fa419c4970c3e31b44198a3712ea010c0ef8d67028e05140558e4090670bc44194877945a28744d98a1e8fdb1d3435a804d0beb1efc9c34463892e2ec46984393805e2ee43a686a90d6a1b6c3df8a8b270e3f7a123c24708c61d32123c393048e00bc641874d0d6a1a2c36d87bf153e2a2c54e8a3f14d2187c2fa8a9b0e72383c5538a55096a46da2fac49725e22fbc48444638db6091c35a8f791c49091e12383938e9a1aa43df85f5005e4e1c55042478bea1efc9c385f504c600bc5dc874d0d6a1b6c54f8a8b147e29a45138a7b0726187c17b8b1319f62a6c39c89ae844b574c5294223847e0d72017c7bf04461ce42318fc704461efc2318225005e1ce42af8bb90e9a1aa435a86db0b6e311c12388da88c7089401782230e72157c5dc874d0d521ad434586db0f7e2b4c2db87ed11b6) (ReplayFast.packedGroup 6 0x294454381df21be19d26f8c63117713726017873114a219d45434d958d52238a5e4c21d11c5209e00b8827117f0dc49594827802e22fc51d873114a229942d9802f150e269c97e8a8115121a945824731802e00bc0a68a86860b0dac05d42e18b6618f2060c0c11b4d02962b380a5028508ee2d8830480570b842b240178476040c53f8a7b005e2a1c00b86af00561cc482887bd1512209c4618bbf10ce2ecc416c8e712921e840bcc1790c291cc653c823b14f6040c53f802f150e005c357802b15062944a9986db129203746328a231c020dc463e8a7c8057005c0158a511fb200bc54391a70ada1f220bcc4290f0900ae0bc8a8914f208ec53d810314fe2a0c53280170d5e1ef43f88ccf1476288c01586970086209c3de86af005e23245e48f310daa187428c4179847629ec532810314fe30a46ca8956805729945118a79047629ec0258a83020629fc29d801714fa529c24b8b970b1a28ec46888d9239e30f4414887b14a205e441680dd085200aa2b6c1fb119508ee11d80170e620c04357856d19212d762a793848e6329e411d8017005e2a1c39885b30b5a288c5ae8a7c8e6300bc5438a51002e1abc3988a3b14f208ec3bd83711446010c0ef8b5d14fa375472a81051b770514411919a96bb077c541812d14fe153c5ae4d55a9fa395211dca650e6228ec00b8a830d5e08ec3de8b05209e372453c85b314fa49fc528423b8e6228ec5328dbb14a2092c5448a83044e005c53c8137144608ec02181df1cae04146aa834c9b93005c3578a830e6228ec532904f14fa29e409b8b97144536ee0178a8715061cc451d8a65044e29941258b128e63005c3598dbb1b9229f46f185ad150e2c143988a889b9336ec6e48379144629946f68a890036264c53f4dc99b76299400b86b3150629e46e48bf314fa1ef4544824b1bda3aa451185411be229fa6e4cf1d002d36ee00b86b311a615b43ac818508fe44722b6c0170dbe18b432d856d0eb935de0ef812c99db33b4a468cc98c5e02225aec61511ce2fdc661938514a12d4e7308e00802f005c5a98b5d18f31ef495b4b5d96a6005c00d8a7f16ba29943de87f10d6a413c7c94b539476005c5ae8a81005e1ef45438b530b6640146688a65134e29425a9c017003629fc5ae8a7914762a0c51181df008604b453e854d0b5a18544748823028a35dc0a3412d9b76380200bca79002e29f4544812d14ca2a0c540861f12fa27d434784971dea31e46328de70b1e44fc5a94c79951204b4aa348c598ca379c2c3858f18da02dc720412d802e29f40178a8715062a245ae8a810c3e25f44fa89bd025a16cc5118a7900961a3c24b92a71dea1c0c4628c651bce161c2c7913f18da02dc082810d043a315c5bf8a3b14a21ad41b78cc8918b25248f1895722ae35b43fd412d9b92005c53e8a89150600bc5438a810d222b840968a7f0a82382c1b5830114f2088e7548ebb1a2904b61218a8316ba005c0178a870a9e04b41b58301192223147c48ecd044504b6540869104862944a3791a7233621a48de8e110641005e0178a8316ba04b453f8c790b5a005c6e4ca3b18370dbc6e44017950e2a043488ae11c160dac18080171446306c53c4e0b84862a1c54089f5137a2944a3791a72a6639743e4894912861b5c3a982f505e621a48de889316020c8263cca81005e2a1c5448b5d15061cc451d869118f11cc62d6873098f32a0c532822716ba16b42a68a89150231e408285a7091a382c6364c79950629941138a8904963892096cb5d15022a24541812d14ca31e451d8691044e16b42a6824b1c1631b424685a7020a3896ab68f8a9c172d3c4ac8f8a98f316b40178a8715121cc65de8c78825b2d742d68e0b0c6a1374aa58b5126b6347c3988d8528da04b45b64e0b96ba15342d694ff29fa2db42fd84ac96bb29ec0818a7f16ba288c0ef861511d23656433882696bb040c5ae8a8914f629fc5408d951852255c4338b3514f136566ca85b114ca325c1824d95aaaa2a0a5aeca81020629fc53d87bd14f211c429d8a8316ba158c36a88c3163a224c665870b0f6216fc79b84c7291636526dbcdb7150d37ce2d9877a9be30de408185b31b9137be60981029bcb1ef4827435584020d548d94de1830a1d726ecc6a5299a12ea6ebcef3067136de4be853b0aca1e140c985630f0213b44fa829d1a6e34944158daf8b7e10fc03e48278a76158c2308a7908e24ce4540407d8a7617042df882702ce01f42654d958c0a181c98e4d7d81b63772587d5772c0e2c3a6b6c4010f41002e5df800b0491353634d8fbf0c8e414c14e90869a7b0bd406b831c86ab1d3c3a983548c8741b43228643040211a2699c03b02d6033a68dc7b90f61345e079875c9a2b187c2314cfb9e521592580c021160132b619e8ef0860b12a41824b2b96562baa0ecc0db03b1323e177945a987306149f44bef8b062fba574c01b27ad12d634e84b4935337b44d443eb867a0faa41cce6710711e8e2ab8c3889d3006c3d142cd859a13a20dec54f0379278e1808eac91471c2445148139cce2ba22a9c307191d106e180881286131c6c6ec40f38aa20c22044c0f3011105c60b8808882d705ac044417782ee0222074c0e9011103b6076808881d703ac044417d82fa0222061c0c301110c262a98088817f02fc044418586120222064c0c9011102a605480888033)) (q (ReplayFast.packedGroup 6 0x1574565839114c61abc94443919d62330c1e682ef07211576017855f03b208ec53b816515a21a94315855d25122da453181fb15a50e5e0ec855f047600bc0b28ad1002e302c4a48875140e1a94315855d25122da49ef8a6282cb29346828ac50abe00bc5688a9903b2059456581030c3e2af44218e87166a298c433837712921e141da90b082cb2934682855f005e175c5628ad11532076450c89a113c212a40b28abd10862cd44338e6f1292298c93c91b5107d05960b28a63198634344a4437b802e0f0c6de41d986f628d40ec8a4d03be2a9c54c8043072e208477f8147020a0374531830511e30dac457c301256107661bd8a4d005e2b4451a8aa71532010c53b8ba710262b2c08188431b3e07641818f75154e2a6450c89a113c22b142eb88ed0c3e3a521cbc02f15a22a9c5df8bf723d2302c531801715d62af43c28ee104910dee5268a99146a010c2d6854d06f6169c08281df166d0dee5268a99146a010c246839708c20dec5658e550d2e0414428c4c1115e1d2e4148efe8783330c531437b86f60e5c226854d07810e5e1bd854d072e129c1e0c185164d0e5e2a685ad06f63754a7886af1ce10dee2a685ad191a0dec1cb857d175a375466486af26090e5e1bd83c1072e3254768437b991a16b442880cd06f50e5e646848108fe0f042a685ad253200bc1cb8ad10ef60dec06688f1159612b472a874b00de367c2908b2a878332342a685ad0b4e3a8c0e5932d0afa120476894db296a00bc1cb868715a21dec565837b1b3e23c493683c10e9532362a685ad1efe323475185a703964cb46b14c8d9efe29346828ac5146a29dc2a685ad1532010c2468c8d244e15f42f680d115a2077c4d3814714c620940a68c9c991b123454c8a3508c213f42608ed1115e03444148c8c9eff3dfc220c54d0b5a3a8c2d381cb08813dfe7bf837b0b5a45648bd8dd49eff00bc568814d15963dfc6cf4f3b9e7629da74ace950dae4482078ca63158a1a9407888509a8f03b42bd4d4388fe2ec2494ca77156624a45598a77021e125c1138d4723b623643a8887b1a8532be1838cae9fc71b34368851f09bd3f7e1d58411081e005279dc2ef100d2b9e79d8e54821304340848ae69fb7024c047860b2491246e48d8f0a8ffb1ff44d78d1a9faf0dc46f94fcd8a421ff27e3c0890669350e5598d4314ed3ab62a685ad1da23ab42be48ffa232360a308c8f7177e1844323415d86ee16cc0ae88fe9f6b0c1c7fa8fb49f8732947d64fc1934e29c27dac54f1db62b540be85530bbe415400a909f0e651576352855c9dc303447da41658c623b84779816509ba129c904845e9f6b0ed414a4fb38e121b32398c6750e613ec623586469f4303bc067488d8c6e1d7c7d0868d11192cf659e89050bb6177c28e8014967b05ec59e4c11a20e205a23bc337042a30442be833508fe3bca19bc33708ee0cea657ccaf15d53eb62a7959509aa1b8c2f185df081605f2169c2d3226e1d1a14ac301052911de3ac84771de53e9e67f83e10bde33fc60082151f4e0ce43ac8ef31f5311fc3304fa799fe08542f78c010aea3e92329c74d0606194c67f85e50f16085430083391f4b33243304653860603cc6458c010df603ec96886530eb9193603686fb0c993e763d787b1082a2f1a7c9cf9314be371c50f4f9386f63e4c5278ffb14c64b4c50f4f93943e293c7c9837b03be1abc3bb87bd1e9a298a7c9cf9302063e9c52c8a55146e293c52e8227143e296c5298b9708e2295c5f5856314c6230c4668c2315f21f7c0178ee917c13e4e5278a3706f629741138a1f14a62e5c52b85ad1baa39543bc81050f7a298c46d956d18513e4631794fc88834cb4a6d84409eff49b42d44f5b832e1f8a7a8c63129353d260d183ae9e630b64a614da19b4228ca6d3c23d1b4d3cb651580dd15393ca63568c689e3b18c4778c0f31db53bbe38b875b8eb61eca767c54125c93b3621c82dd0e913aee1e88bfc9d5b13f495f42c38ce20b0c3364ea186d2477a611c7bd081237d46114e95a2fa158c17c82fb11921f14455925c9cef16b41b8836b1ba939c62d6877b19220dc46ea412f8d6a23f464b812e9cc321a463283190ea634c272bc53b0f110e1e499893112762fdc58e8e6b0f0a0a741c34bc78c0a2f1a1c3c8970a82162c738861519c223042e081af016a34dc1c393e49c9f150456f4e4b8b663122720c2e3086d38a63888b449ad71aac11c8d6a9c4b1c4c0a48d6a9c2315049628586923f2eec48f4e0b8bfe17ec00a4dc99bd633725e0c0dd19f52bc61b6812515e24e5c253818497472a947078b9b9b962ac23f1c0c503860602262c6130c2a13ac5cd404588e21a643a78bab1612081c104820112e21f8c69b84eb0ad6131406e8044904f1c045d147319376229a33ac36f0079058e63181628bf31b7c6f885f90cb912865e08d92823714747a84017802e1aa40178a870942209c0668a51160a19d45448a230e62046c97e8a3a904f00bc5438017104e05345284827802e19d45118731150212840178a87134e1fac51d47318942005c35492f914c912860178a87002e1aa43988a7b0cca27d453c8827027216c453e943f1c162a0431584a51b921ef44a48943129a4b74544886718ca39ac3d08c1d07fe1282705c73114f611c46c9886712923722413ca230ceb00bc33a4731805e209c51186758e62) (ReplayFast.packedGroup 6 0x3c435a814f06020a247da8ff50eba0224776926b28aa4afa0a7c0f10d6a00f42d9804b06ea428c2af8cfd153228d40ef8acb025a2af42a7805f0b5a29dc4c78a89106e3eb47c48c2a807b053c01e8949005e1a8201eca9901e2343401e8396829f2a645318267062e053c2db426794c62a641338317827216c4409883e84cf298c54c804b04ce204c081426781e2298c1ba8aa7157a210c01786b510262b2c1338ac5166a1a3c30f886721622524927414f94c62a9c07889bb06022b2c0818abd108600bc0a783b5253a25244338b35169a5234562414f81e2298c1ba814f061a2b12126cacb146a29dc2af85ad19fa2a6449f88e51112219440f824d11f60e5a126ca77146a0c3c078824313c228640ef824d1a8a435418b874108720fe41fd808110c60b8a4d7c4dd061524fe58e8cea807b2a643598aa7007a29dc177893f156616dc09c83cd198620fc4a487c90c56219c850493f94ee2a9c18786b311f22e9a01ecaa7061e1acc1b7893f18fa00f451a810301ba210c2b2886712920f0249fcffd153216dc09c883f0c562b5c658852f1bc219e622a872b089a19e238acc8918d91bf606285aa8cc7187c55544bb8c5a5312213c1fb1b310dee9e989ae863f2ccc11394ec855f18b45dc42ad8c623eca10fce17090904be34f84c082030c044df91f3205901864b08b2280bf006c03080f100be00bc35a8ad102022a9c081883909d2298c09785b10bae1c52097c01b14c600bc5688aeb1f022a9c51a80dd06f5043e35a8c130096428a080c01b00c203c402f812f15664d6c0178ad114ee04041bc8375146a298c4c7810f03be323c54483ef0dca0a14583830b084d040600d80f105d200bc56886b51be628d4025898f04f22a2415782ad15d1018600d80f106de1ad4477810326b63f5c51a804b0576428c531405f8036017c0308ad10202087c07888d30c5a1b7c8e2865b0ade0c7a144c36f019a33b4081421f803601845688acf0eca24cc5fb805f0f0a0ed410f8307228e2c2c9e4841116f5087ea918ad0842b335c55941018d460a22030c05f0036156c03082890c5636943538edb29650186080821f162d017e00d8a7700c22b2c144805f15a2179458b85eb0cc61bf4081821504221d643178acf14c629341778afd29660fbc213c17d238d0a2600d8083165203c202fc62d003601845658a7700be2b3c1448a631a964d6c5538765126624e45df8c090dbe32dc25d865b149a07ec2308695044e09445fe85630ea6109c57e405f803603c402f81028513006c187877f00c20f341448103127e2b3a144c01b00c22b2c53b85e700be2c5454c80f1149a07ec567869712e5018600d8a770c56018456786a30dfa0a2449fca6321c22b42030c01b01e218ac3598ed915a2033453183cd05de018402f87c9063e07ec5b4872b1a0211347be405fa6b6179c02f4061803603c431586b30eea4bbc36f80608513006c567862b0d46352c9ad876512662efc36f865b05121184a19893f1a21321e18583b096531acc041466382023004331431f80362a9c25d821103f6298c0818b1115d6118400b8f8107860f044a4886710d250cc18f8b291469040608085e5190d040608086fd962e1bf400d84bb1db2152c1568ae92965321e3178d1096f73d5c72f4b5d823e033a5a5c0f31f4e401a24fc49f0a1a16fa59bc62305fa201a44ec57b0afa22742424b318eb20bb45a548e18fe623843e5416f8ab6069c0d1816f09ba033a0c8c1910326051a595c4a71ec92c8e076857c95a70ab40d1806e940f156c0be85df24de2cf2494c21d1645241e31686290dce259432d8c870da121b62ad875c865b0c2c3ae41658a9a0cb42d44159876a16a2078c15914c603c451a8a9902ca2acc52681df10da03345658697025a24a455e8b5d020521b60178ad102b2298c0a6816502b2298c4368a4d1a0a03c451a81df15322acc565812d12522af42a794f090db2acc54c891911862c744098ad282b3293454c80f1146a010c0b28159154e2ed406e81df19f505661cb81590c5a0c3c5268a9901e228d40218165156621b4456941f0dbe232c99c896508c2130434b8fb3159521b643681590c5a29340788a35061e059454c86df11964ce40fd896508fe12045bd80170d9a3f8c384854f15963b6c34b892882b300bc5688a4d158a081c68280f1146a2a6450c89a113c24aa2078ca4d02b229dc503813714c600bc56889a7140e2b140ac8a77026e298c5268165005e2b442d98ab3153203c431686df11962b2c0fd89650d2e089c24b890711f52b9e2a8857b0aee03dc57a9366920f1b34483886a940f04e40b28a99005e20fc3548813140e2b42569cacb0206337a0acc1590272059454c802f15a220fc3548305140f298c1e68a0712921e12503ca6302ca2a644338d0d286618ac2309032907f00bc5688aa7156628644d089e11596040c55e8e01001623420acc3711ef216cc0ae94b3060e3e0c907815883b3013400b41bf81f211da0b2cf7903b216c40b28aa70a9a06fc2aec4a9166238ac8218bad23d506fe0df8397805e2b420dfcf7903b2059455381bf29660e5c0ec8165154e15342d886a9127e3d421cbca771ef207640b28aa7037e2934565822714c60bbc7588cc301a225244d2887515cd05960ec8a99149a28644d089e10abe00bc5688165047629dc1cb8aeb1086))) (q (q (ReplayFast.packedGroup 6 0xc4e486af009a005c36f88711196259431686cd0da21c3422789970aaa2ec2126c24d0e6700bc4ee424d849a1c7e3de89e087273ae400b424d8d5e000c4e49289135a15643168eb321f226f2123c003139219943598247136a0e4c1ba8f7a848f000c4e4824d13c21c7c4e2824713ba1acc47c942913591c7e12389dd006616b446986a19dfa26e2126c00313921acc47c89ad048e277433280310066077c0e08dbb1369070635988f907260dd4109824d038251f2144c9d1001f1a3c4e040079dfe26b2002c033006e49ca001c289139a150401980370b2220d449d90e3006e0a244e6854100661644468889717ee01e400380050006257c01789dd0b7e170435087810f0a1b6436b818d001d1a8614489cd0a8200cc01b8591005e2774468889717ee257c344c01f0f021e142df85c1053a139c0c6912485130a244ec803700662f9c2c742898cca040c00d89e10512195463288e912ae1a246d889ac8d133f5c61489b88cab00cc01b858e851300d401980370d160a244e88c6d121220d42c7428985121abc4ec4313a2d626c2144c6650ebe020c4e685410d160a22157c62f16450a263b38dab22cd03f617c876e813f10fc7de409d8e161b2a04dc28502ee05b4269806e8133023c0488fdf179d01d60178ab880e752bc9a4405180a20de47fd40718cbe11345b4405395622a940b9891a80a31ab4318871b00a624d47948051003601c40398ab11576264c53a407380e21ab438d86311e5219fc2468681043a24d4028801b00e62aa45368f411cce2962039c0710e3618c4794893500a2006c0398d3503be18544738bf7112e16fc26387810daa0c22039c071126a01444c98d0b1326239c5fb8cc31cce295a038c6ad0e3618c433f848d126a0144029801b145228ac5198e671c22287a029c67f1f9a1ff2028cbc7267d013e5e393fc803f03f45088289013e281408183130a9e026400f8a0100e201cc0288075009e014c50b8ce10caa23a44548ded07ee27c44fa830713f24884655868f18fd02664f2809b01fa28441448103140a01c4039805100ea013c0298a17003e0264500409b803e2804038807300a201d402780530512285c04d809d025a27e204ec28901fa284404e89e9140a37bc4f683130b660abc60d89f0855f1a24350409f803e2804038807300a201d402780530512285c04cc9f916a6338200fc28901fa284404e89e9003e0dd41bc89ed13ca027c50a8de302060264502409f813a27a407e8a11055e007e07e8a11013a27a400f86b517e5007e14480fd142202744f489fd020628144fc801f19c2282447488e7048e219c5fb8a150492302c3c28cc301a227d41da89ed06063bb200fc47100e201cc0288075009e014c1448a170d1e027404f801f16690a2604e89e901fa28441448e6713d90a26344828914291a8650a809b07fa44d49ea468981fa00bc50846558136027c62d87a0855f0dd4157455d9f4e15fc240847f1e06375a2a5ccc90cbd13a60b8806e872f2d849bd40fd81fa1d9218bcc430289043e8d88184813b043c508807100e6014403a804f00a6027450b86950ec603f607e893a821f043c0178a1485773de40ae414f8a9a16cc2ae40998132026c4fe853b1781043e14489ed00e201cc0288075009e014c04e8a170486043cab19591076a0ef41f789f50606053c4f883fd1432308c3de87b30f623d5c736414f86063a2c11f8093059e3f7a087c88f01fb39ac67040bd86d602f464840c1820a033a04ec0c11422027450486df1fe607ec0a7869f13f1027604e80c11422026434d80fd021e467a060c0c10576053450a42bb81822854157c9ed0513027404d83cd226a10e2131c6df0559053e3b18b9f210903060a78a090c6203f4373865b08c2090c0608a1104c6152c4e1826719163e9c4fe8bdd1a122802133c6290a961b9c32d94a309e2520c67f958884c7090c07e814f141218c4373862912ca3eca060c0c10c621b9c32d862904c657f47b040c18dce18a4318890712ca1b34583871f01820abc11e40c18c6203020a7c02f14221a6c07e809d01321d8c087c93918122f2412a40fd81fa1aa450840fd821e24e460480fc821f0144029807100e601d402786a3233e31fa07ec68b013a026412a821d0ece24e4455868b0c62026404f87090d1243fc4fc40f18c62129c34485a3278e169a02fc7850f020f4436b87f6807b00f4078802f0d6a017c55384e91086099c32a8bbd14c5017e078802f15a21ad412189a113c2017c55e8267146a043c0a781df14c6034c15d83cd19863cac53b8943129e092c1fc89a905de1f7c55987c908722fcc6a282e301fa216c42f8201243240d479d426781e200f46fb414f805e03c45688a35021e298c15d8eb114ed043e07886b5007a23f464887e080bf03c401e805f0a9e15ec068814f1512552c26a84dd01da28d40ef826714c603ec087806e84cf03c415d8e4514ed043e1ba810e829f00f4078814f1bee28d20a7c05f1f6a00f42a7857b01e200f409c80d100be00bc5688bbd14c6441c56a83cd0bbe3c0426e8c3d065a222c8068732807b03c401e855f0b6633f451a8a99029e1ab41338a63057629dc471941f043a3d02133c0f11cce053a126c6b319d9053e01e85b3146a03c40a78a63057609320a7c02f007a157c67e8a990b6628d40ef8acb15a204b455e854f00be) (ReplayFast.packedGroup 6 0xc4ea8031006e028c31589c11b52029449c81fb115604bc23086a30cbd029600789d9006a00c434f8c851b51028e003800f13b200d401889d1233e1a6c49c8c0922da094c4da81fb16a901e600189d500f232c437f800f1c12276203cc00f13b227444e0869900062754051876312622ecc03c89ad06da4e5c1838d831379028e00789d913821a6403b800f13b204944e4876112622c7432a4079801e095203bc24d1359001e00789d9006200cc4e28007136201dc4d68765127224ec4558c37028608dc06889b5014626e4a4689d100f22702051c00f13b2028c4f0876512622be401a80a480ef091c00389b1014627844e2800313aa00d40198939126222ac57c8b1d1832270403c89d10d4e2bc403b4079801e2764018803700f1091e00790e2800f003c4ec80070d3e2702003c9c5001e2764327800f13b21d8c00189d5006a00c4499893917ee302412981fb000e26d48b68dd30a3108de01880332199001e11b89b9006224ec61b89311766028c4f08033194a106c0034237806a24c457c80a313c202960198d4e8147270405189b1138a006c4e6853b001e276400189d5006a00c434f8da9171a24cc0fd8bbf0ac62cd4230859313a1028e4e08247014a26d405189c90006275400789d90e221a644e88237178e2d6487089dc848f091c4e2801b139a003c4ec80a5136a028c4e4853b0006275469789ad15e21d9c57d87b4848f000c35589d4814b271400d89cd0a76000c4ea800f13b200c401b89c1014a158c46488ab09821a2c34c89d10c56084c388807107cd029600189d508c211c45e189d08147160c4e2800f13b22f9c60c40798d3242a203bcd4f1371003e4e0800f0146272400189d5006200cc01b807713c2006c3de89cd1c9615044d685890e96236203bc01f0146272400189d5005e277403c80770066257c01b858f11a231945fb88e912ae40dc3ce80a513a2053478389b5236a1fba052cbf7005e277400189d5019a330c4da400f938a003c4e884710146272429c8033006e364c4618b1d0b11003e14489b5001e26b44e280a31392000c4ea807900ee129401787bd13ba25bc4f0400f814627244e2800313aa02944e8800f0a7200c401980dd0286207c58e9166814b028c4e489c50a72000c4ea8031006611c405280dd136a091c73389b0848f271423880a3139200c401b869d09421302051c031006600dc12389d1138217e44d680a313621a7418989c508e22142189c00313aa0c4c2d68c48814717e44d6800313aa0c4c01a80310066028c3568731136a413c4dc8317138917e600189d50626270412389d1006a00c401984a90b62383c4dc89b505de19742fc89b08cbb1ab43be45f98d3a081c4754313805e0c4c2d685b1135a27744e2800313aa0534a1489b48627277400189d500661ef40a689e1136a0c4c4d888330d410c4e12389d10626091c4e8800313aa05344da8035006245ac75f884886271a744e04247848e0c4c1b589b50006275425489ad006200cc77f882117ee00bc28cccc313b90c4e3998289136a4abc3da424780062754007800313aa1a945f98247139a2bac4de8c7d135a271431580dd05e20c4c2fc89b8862700d401880332501091e00189d50d4a31f44d68bf3138a00c40198247119a20a414490cd13690a2600180cd13a9091e00189d5239a003e06689b480070c4c14480031392091c00783130d16413c4e28035006200cc3ba89c10b621a5c4d689b11ffa362c4dc89b5062f0bbc7c74313848e003c01a80370626187430f89d10dbe0c5c33986ff0d5e232c3a2877704ca1462261c7b10f5e48ac5e34313806a00c4aba890b109e0c5c4e884c30626130caba831713a2242c43d8909115a091c38f865d13811c7e1b787b48cbb000c4e48247001e00c401b865c898755d418b89d1121222b400189c9048e003c0188037136a130c1ba89c10cbb2fc485489c48987091c4da9575062e274448188f71216003c00189c90cca19744dc836b09862fc40fd89c516e6270232ec0031392091c43d803500660cf432e4317921621ec42780031392091c0078665006a00c40198317136a362c4d8825303f6130c4dc865d86960d3417b801707fa308c4f044c39c1e0dac5f884c8862f242c43d8909186e0c5c4e287b5048e003c00189c9006200cc84790cd13590c5e123800f00063c444e44247848e276212ac9d9049b00c401981df062d091e12389c10d26003c01a8031006e1d8449c88ab169e130c63686730a52274437f86df0d621d0a123c9b10d2a003c01a8031006e1d9c49c8c0911562d3c12a8c6d0ce60b744e886ff0dbe1d244e085290985003e00789d9049a091c32e89b8848f1c7c4e88247136a0c040018f7513911c7e00789d9006a00dc5d7465d801e276401a80330ec624e44988b4f15f24d14aba424d8d262702123c24713c21eec4ee8cc3129230cc00790e2848f003c4ec824717d21ed2123c79b001e00dc01a89d9175e27443e086f1061e000c4e48765126630f43168247009a26f42ac8eda848f1ac432e855903f63b6c69c89bc801f093412389d1005e277401a8037001e31b475f8902849b1ef412389d1006a00dc4da824d001e31b2126c02f13ba27844818b4f17ee25641268c0b1379093600189c90ab20c0c00189c90eba18d461487a113720fbca7e8c0c848f1c7c12682470f36)) (q (ReplayFast.packedGroup 6 0x2a7455d942914b2204c87c801706061abc0f5836b19224ac42db8597195507ae5b08abb2852296487c8017060629b40f58f75155117d62fa8a590426232a2fac603153a1acc5b08abb0bea23e45548af31986250c5d98c1d04b625ba2fac603153a2d842fa8aba8c071acc5b08abb24ae28ac30189c314b20f3480b8f99138b0c1c4e84603a4ae012c5b08abb094a29644e291ce894b054c85c439395e6257a08dc75f00ea12945158b2902360e4c4d48aa887271abc08d803d1652129455d860314b228ac87c85590725180e51586031d622aa48278f2c894b2da42528ab696d3349c521811b007a2ca41fe822716c22aec5898a590d5e333a5b0c75f00e92ca63af8b2916a701d455d4b29965229b25a6c0c917612cf610184a096531abc7f79051145638d452c4b1b83be38c2204c01708123bbc3d744a5972216c42524b19859613ea231caa9044e2e5c34b8463145616cc579476988261ec4292912922e6072c965411b8dbe18b408d870b09850dee1bd87688237332c36f862d0e161ec408d86ca86f70dec5ff4b178dbe1ac436585130e852c5622f830a9083024c047860a845f1954420822e961f225c4684b0d83be3bfc9da81469617171c1554b018f7a3862458cac921f228ba23cc43f09ca22c423c4afb9ca2395257bc08902964b5a578c54d0b5a110461185a700da51549968d19128d0b263de8b630592145c1554ae9860649b44a34ae5844e2ccc91e83ef1b3a00f20dfc5b306ee06fa4f2c9e509952b56662931a9433286423f8e769433355473b4a1781f233fc3c789f8942b03cc2bf4a11844e2752504c54d22792816317920f0409280604987171e3d0656036819493fb0c0475049f986e64ffa4fac4132376319a4f8c0890af506fe07981be93db024c047941693d318c476d4313949e0c4c52b49e5916619724f0c0f906e6084c19b49dd8dd657c479785348b3b167406749d98c5a1b2a4ebca2114ce3f7451c49d5985237ac91e49d181e632aa4e6cb051ed1110e0348443054e2c524e4c62b20652716109923f06ea2f0c2b9833688ef153407c83690b5e11da4e1c36719d9185e20c861693831efc33049bd949a360c51d471399d21c4c84e8014937746e453149b981ee06a23a2c1df185e1daa23cc4e508f11b0e31780ea8107020c2a78e1f09ba18d4886935b050a532c15892328b9b4d9471f416f959e2b144808aca810705ec0b78d230bca0c2caa6801b0b9a1f041428099055201742a785e10eba18c436180830e8917360bd816f1a461794aa6801b0616471c1428099076a10440e483ef0a9e00f406780ed18aa3da20b7c30b0a9e07340e585cd221a05ec1d691c709aa05bc037448b824a122c9a849b58ab605f42ef420f830a083c1b4920f256126c601a8806935b153c59e498f83ba075c4b8d5d7094116368f1929509410d064988b1d12722d3c1a0858c92bf301455b4959889224fe3508830926b0f2ca1c491b94ae150452c49079e722a82331c663155923ae32f84a0825f193c25040fd825e2afa02fcab11d62295a001c00301f9007e00f805e8e2b000c00f871491c3007c89248c58006007c47040458006007c02241098006007c08444c58006007c26243918006007c1c848ad803e3532321c01f0006190a44cc01f1189223e00f8003161d2226001801f1601214600f80031635044e001801f0225002e001801f001511a600f800308d11f5e00f87d69087007c00190c8907f000c00f8c88906f000c00f8b188093007c00180489067000c00f92128463000c00f82308fff007c9df47278006007c39343e9803e000c1f44447803e111a3fec0031ac9172600185c88ff7007c82947f7803e3f523fac00318a11fce00f800327c51fbe001801f1d191f9e00187e68fc3000c00f95ac8fab007c0018d5a8fa7000c00f8ffe8f9b000c90c47cb803e46a23e3c003003e34a23e2c01f00062bda3dac00320691ece00f80032421019e001801f00cd1df6001801f1131019600f800300c91dbe00f91568e97007c66c474180064292399c00312e11cc6001906c8e3f000c00f90788d5b007c001907a8d4b000c00f8fd28d43000c3e6467380061f1a333c0030f95197e00187c48cbb000c00f8ae48cab000c00f87fe8c9f007c00187fa8bf3000c00f87d48b27000c00f87f48103000c00f80808b1f007c3e94589803e1fda02dc01f00b5146600f87f28983007c58644a1803e34da18fc0031f890c5e00f8c56862737b450f4289803e000c1df879d0f42096c6b687d511720a246168f0b123623442358b188513007c001861f0cce126c8d784cb13be16fc36c8895129a56b212ac497185909365258a7515922a5ca9b8697063d091e52b8a4115624bf4535423794a62a5c51e92fd14cd050e52d8a6f25be291437a8ac2825f29745238fc11591029633d90e68147275c8248a4480f31d249e682ea80ef00bc53a404f8e163fe201bc3db23921e5a01ad511150900ce3f185a6806303ac3178218801f29fc6db8a7a800f0e341ca818d2049001629d8ddc8007000c00280068007003c4ec8be9006226e400189d5006a00cc765834a8063001c0188005801e27649b78537000900c601889e10036273401b89c90a82003c00289d8806f00c44f0800f13b201dc00189d5000e16bc8229287009d00c600789d900ee003c4ec80791362) (q (ReplayFast.packedGroup 6 0x1c460388f688d0f2baca6c80168c7f523495846279a7630d47d14561859e08f2193c0f3164d0b266dc8a6080e32a5c1938ab10036046c2a087bd0ac20b2403887f11586189c56494f32a6e1a3c30f877718f223646ed837910f61bfc71194c68c4f0144164c561064e2ac400d811b0a8218fc56494f311a223544558b4f0c4e3994894870b0591189e61e8bbf064e2ac43de8775152e292c34b95370036046c2a0899d199e29847f785b314ea2a94a1886272036273c12a9169103d18fe388933f10820b222b0ca97064e2ac400d811b0a821ef434586b50d5e1aa45258ac3159253cc30f95371a2a23646ed821d044e20a437f8a7516c61da400b8fe114c20dac5bf81051fba28cc8728ba2864f1c2c16f8ac90f7a2a5c5b18df50f623e743038bc70c2e0fbc00b82cb14ea13ec35a86af14962df45618879096a187c61b8a61064e383c2468a33180e2bc402181470c7e2a942b08e74892b1ef45ff41eb80361054143899b0d9e13cc2fb41c1949651dc12940a1a06e210a038c1c100e2033453040718d66028447c8a33038219d453a862b0036046c0f58aa50a7603741778495235607ec1db8071150e38a434341c18d66028447c8a3303d62a9400d811b1592070453091cd119a21bc63c8c2314ea005c1db8d2c8143006c08d81eb154a14ec02894f311a22efc3f887bd1a4e02820f5c01b023624a455885410d66380c3de8ffd14ea36840f549298d6637920f5c1eb150d248642087b691db18bc2ab8eb291a718bc227865a90a31bccaf4483983f6329a14ac3b5077a0a5400b841318ce3d6c606481f81ae037c47547ef8206153c5ec47e191de040a3eac043133e0aec58645f5926624c44e78af90fdd16365678a99159628d45268a77044e4eaa264c54f0bca4db40ba91cb135e26b2251c4a3124112965d68b6a88c703cc2bd44098b12218a15dc81b0ca90aae34d820717a109de13a82a704ed078e1e782971eb9051608d87611571046e0a28a4303c6296408d8ab5040e00bc55d80750f7a1c2c66587b1138e005c77d8cd50826145c53682ab05de23ec3548865156e2be457241e3805e2aec0f18017057628ac1c9c1df077a38c215dc1e3002e05147bc8a8f00ea00bc55d811b156a1ef40ae8e0f153a2aa4238918c83c72a3c08d8ab503c62adc30f80750f7a051452183851df610245e38769155229b45cb846319a228aa0f1c02f029a2aea0cbc1990aa503fe181833506665594681809901fe065c0c080ea80eb05140f18017009a02ec54e814500ea0aec5154075807a1d7c03a8abb03c643e400b41e38ebe01d455d839314b2078c08d8ab5028a290c4d38a6c83c71d7c03a839301762a741838f83028a290c52c811b156a081c55d8a8f1e3a2adc1eb8aa90b5a078c6aa8dd487af0f34730919a87271d7c03a8abb023602ec54e8145029a0e4c07994f0872702ec54e8145072604dc51543938606046c3af8075157600f40a680bb153a05147c180f329e20cb453680891bda3ab455440bb8ebe01d455d803d017629b40a28a4307264bf452c439387262aa42af803d157602ec536811b156a263441c8ab70f9630a21c9c03d1576157c05d8a6d02362ad40a28a43131a054c97e8a5910722adc30f869115c246bc4288c29076a0ef41e8895712aa005c28c886710ea124c2d4880f16661614419813901c2326205dc55f07262d8455d84a5145600f4a1490f914b2005c1b580bb06d6051408d855f099216a41eb8218894b051411d43938ebe2aa4547807502362ad4238855f1576372c76f8ab7102629620fbd22715f63b420a2c1f714b2051454e802f0d6a2aec661894d1cd6380c6d88a2a864b15342d69227175a17da0fbc145153a23f45ef8145153a2a3c1ba811b156a2aa401786b50f7a399c55d8df3007a2adc51581df13521a3c24b90b70c2a38c4536801711d20ed46f38295125231b20a2c1f7028a2f7c52c414582362ad40a28a2b03ee2a3c2388b611576481c2d8839283ef2a3c5b08abb0f7a00f40fb8ab71cce2964661894910ce0514515811b156a11c4a0984a9094907de35a8b6115760514515811b156a263430f8a8f11da1a3c36c86d703ee29649448dcb155107de2388cc3129219ec4338b7304021f520a2c14516c22aea0a2ca8f028a296408d8ab5131a1fc4733803d156e187c476868f235e1b646d888e711ca2fdc5d98c810b1a1f846b6879f0e06193a0a2c0dd02362ad43af8a8f1dae32e45a9411b823605143de803c83d718b435986df0cb611fc1858d16829f16c44698f79029e08ea0a2cb61157617d452181450d5e07ac0fb80cd14b22724230832514da3f5c2548a9d07273b7c5544325a5462c4c3cf821d0dfe2f8a0fbc6af028a17d45218b6115762adc1c981f7251231f452c837106490e4e35781450bea290c5b08abb037e3f5c1928a5883ef2d8455d85f5028a1abc0f58aa90f42255c632839283d70fbc0a98f9906e23f5c1838c7d153a0d7c554810520ce23440fb862b140905162fa81450dbe03347f9896504c505160f58b610f3628ac2fa8a4315762adc0a28a59009a005c4e283248c072594839432594da054c63a41458f361abc0ef85f5028a29b44d48aa90a9a2fcc65587591de60c944f34145956e290c4c6836b06022fcc9588a8f155204140218697092e05143d9881e83d717d45158b610f36) (ReplayFast.packedGroup 6 0x10d40128688886b0b5c4ab886722890b5e29d827705ae4e342b14361815a062c0b342d7807a14ec4618867112625243c086d50b7e131c3ce86ff13b109de2af82d7017609dc5fb8aeb0496426401e42d785ae00f478b8311166a2efc433882c862330a453342d792aa2fdc13b826f023509de2af878502062bac40991a684df157c01e895517ee1e143c0829d112e255c433853b0b7e1704273818d04ee2cd41e690b714a6005c409826e84ef2644470426f8abe25545fb85bd0f0a0ed44ad8e6b12ae219c59a898115260f346d887cb14a628945468c9704a70ddc07f41d392ae25544ad88671cd62e0c0e0c61503be002a0a4caeb0dbe376203dc6db023501d65138a2d0c3e11ba039c19d03cd01c64688c65177e255c6c9856508d620da029c955112e255c433856503161702015cd6d04b61972013c07b00a60c040e08f79004e2a5c0398aa500562b0c03888131592067c5cd405380f6014c477807480a701ec02983070291014e03d802706e207047bc80530ab216c4092902d15b2410c1b089ab2125070603d8ba500eb2b240138a9700e62a940158ac31b96325c558402780e62a94038825300ea14ec03d802b02e62a5c5618ad1133a28cc025827714c211f401380dd0ace230c46488cd16ee2ce43ef887715920704618861f0d1e0bb417982f503f60824188826f043a31b433784910e0619cc41f885d03a6100421a426f86de0d7413783ef08cd09de03d830500f60dac54b8073154a01c412980750a7600ac0b98ac31592187c347861111ce3c8213acb351549094e0158ac3152e01c4039807b0fc2292c34e825328ee2bac00b8a6105e2040c552817315a218c4a6e83b7136646f4435888116720e347df827b0daa3eca129c07b060201cc081863110d901ee03d87110b62014e0398ab100562b0c54b8aa500a6372c24692eb159101ee388825300f61fac525407b80e22b4453a802b00e62a940b9807b15d62fac03a407b84ea094c53a801700562b0c0388ad11366219457c807b043a365213aca6100e2094c039881284a729d40388073020601d40158aa502e62fac56841c180e201cc552802b15862b24081861f00ea14ec8bf407380e601c40e08f6884470c1c7da80831fea2d449ad8d8516d60a140be86cf0aa6136c00a41c184462b240398a3300562b0c13a8ab10b5a301c60d8a4b0d222a5c13b8043043a0b5c484890b186e213c0a381c104a603441b581fb28e10b5e0398a330b5a306c5258a970086088c564802b15861a442a68c6d091a169c0828fdd104a3024a7881c084ef01cc13a8ab100e2301c5688e730f4216b4111807300e22b441f794dd1d160c1c6ea8f831aa909d61118ac900562b0c54b868f00e22b442c1953700e6012c519899d03be0b5c52586b504ea087485784be84eb0dbc13b827504362dfc74583ef1bf90b5e0ef868f049b1ecc3ee422384460934525422380e600ac73388a7044509360158ac300e628cc1268a7500e22b441828a61188a3c7454342c9987e193c80e424d867a088e354807300e227342d6813081cf37247f4407380e6025e35a8e0280e701cc0738149060e025c2a78edb1fae16cca168f83164505260389446812f025c03983711fae16cc111854d20862b64092902d0a420d840e68148844701c403a8ac90d1600ac5618ad1156215041118a9681cf01cc1b8802b0602033607c89b6812f22fc039c073026e292c53a8ac9044e01c4568802b158629846ef84b5152d01ce3548df306ee01c45688a75149629841778a1113aa2f24564402b805601c40398131012e03342a78eb70056039c5649537012e01c4039813114662ac43578ad1002e53746c1832912ba04143ef9259138623c2073c0cd00e6301c038802b02622b443158caf002e39cc6c140cd80e6301c0158ab1152e01c45688075025a185416b8ac8812f01c40158073026228cc3578ab1154a16dc64882c880e700ac55880710d5e2b440398a751fde3f5c55280cd0c56204c04b89c908c250442268d930fa2538c46140cd80e200aca578aa515622a5c5688ac902063c8c75483bf00ea234463283f708020ffc12a889711d219742e08c2520b249da04bc62b279631a456b852f0cf20612039c0710d5e00ac5688ab1152e0cf41fe80cd14c2025c5258e03295e30a40398ea919ce255c2468ac90c3a21d497a8684819b01c40158ab1152e2b440df94af019a3aa4564409784860cf4357802b012e2b2431589c901ce27b46d3409794c20bbc121807115a20ff419e802b0cca093437f862d0dbe025c46542d791d223946328bb31e8a3dac3ce40bd8156111a015c02b019a02f42ac8a3314c218ac35782d7095216b44e692910e2512a60388ad10d0e2a9216bc071017a28cc01580cd14c201d416b8bf915490b5e01580bd0ab21abc3158ce90b5a273416b84a71bc102f601580cd14c201c456884a914ea0bbc4ea821d010b1c245f1402b8056292c357807115a22b24042928918fa29841b888c714e9021651986af180e1c44042810314322fca042c6af152e00ac5258ac90d2e01c456880850b5a15346488a6111fe36d454340858d5e01c403a802b14962a5c0218aa50a7636c475288e914c20c0405e836b010900ae3578071192e28cc33a871106de2fcc5528103017614ec6d88ea511d22984433802a8ceb01c464b86751ed1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36442f784bf003614bca3a870b15aa4cec22e8d128a5f185c295c7a716b512fe9ba9372896b105c20a80150e2e1b845ad851d0d9e0e643ca44a980361b843858f8d0986005431a8d13291501e637887b120621ac403c4037a3a6006c74983db060636043cb8791006e52ac1b99564893b1e043c29295053a13b447043f9845a0fe41a341b1927a1f7c4988af907f606c421942d38c56098c38482d28923295420d8a9a891f1b0ca02447d8e462f1a236c93b1cd624c45d995d0886b1a346a88f1320410e46015880d19862534735894910d20f3416f800905e60c6c6d880e285bf330c4a188930f42100412d83cd0056195461287b50b820d8416f4225982215ec112857c85bf36f416bc2f502cd09f660d82779c6e0f3401e8c291636288211bc0150c1e169499689eb0af615f43fc8904844b13f42fb819b167d01ee3578db480930f34187877f198608dc0a1894917ee19ec03d8cbd1472081c024420387fa2c4a024c949128619ec4348de71766119418c8c811ada01220dac667116906be92d85fc824f18cc07589b6814302ac1a4409f8d9a44dc3a4407b87fa426203ac62d1bf501c63de852b024e1c62028c0710f7a01ec2af807500a21ce435788dc80a301d4038807b0f7a014404f801b0abe332c38587b1039a1c6405086d50dca2dac37181af14062ba406884ff198d06be31a80ef15d251d2050cccb0a2e14743de870b0f621fc436787a7053e01e203ac07100f61fc43de8051003609bc707801719961c2c6fa8bc70f620fbc5c982cb05a21db495686d5014201d43f48a2e80eb0bdc2af87e900e9028604f877f14423abc58d407b80e2157c03d80a10d5e09bc10140a180e201ec02880a10036046c29d81b5013e08940d7426f8f7a095677d8df5178e1d6a112c2ef1dca308c53841b58f7a006c08d861d19961c2c5e38f9d09861ec416891a70daa1b4c3c384c7230506be038801b023614ec7cd40a180f6014404f80710036046c29d8a5d14b6308c7ec822480f706bc0508139013e0144038801b023614ec0da826f00a201c400d811b0a76330c1e6807b1c2225244a1894d1c62219c63288931cd6075c6c985bf0b82184c71c813d0a1a09dc2989603117620ac1b041b594d6295c3319200814306bc04f805100e2006c08d853b014229ac556898914ae1ef46938a8d07222902050c1af04fa06d404f805114e20bbc4ca813900e2006c08d87bd1a4e2a4c52386db1c220f3464d800b01ae123c3e488e7014106d613e81af027201c400d811b05ae095401081b485af18dc09c809f00e2006c08d853b14ce26041778cc30016252446888e710ce0b5a13ec1af02720144038801b023609be52e897514a606d6700800b11a106be04f81af036a293c6ae8a56836b06bc038801b0b42046a0d7c09f00a201c400d811b0a7628845178a1f05de06bc13e8a2c835f06bc50f809f14420bbc35983cd10721f220d7ca1f12da28a40288a2f013e28842af80710036046c29d8a1d035e28b42db8738835f0bbc0da861f1f3e081c46088030eaa201c8be849d109223444818b3910de230c23992551a7a582c03240518d520144137809f00e21c6c31881af27e61a0216bc2d710110146028807084df0b7c03841af92423b2204fc071013e06bc137829588261eac0b1426f80e21ef40388bff013d06be04f80710e36027c03881af0c2e31843de8070835f1edc03840bba50e2f1a04fc26f013e157c2db80ba813f01c421a809f00360a541e68a52813f09bc21a8a8d152604e419e80710036046c29d855f0f0a38c44a4894310ce319427f88930ac6419c71090d90b7e13940d78115013e206221ac26f00e2157c23e843508da3cfc874443580e2010421a447d80e2006c08d8b3510ce2524020846f9816005a236c3710f7a41aa21ac3bd002d0b5e7858c0f113e184a13bc6631e16303c30990c71416227a05dc071008201c43de8c47234e005c00d811b18f2400c05d426f80e21ef47348070840718b436f94ac83fb104c183836f0ab20d7c7c88eda817702ec8558e3081770bc405d40418f7a1da402040bb8a76330c1e68ea50db625244a187c9143a289406b88671126080c0fe846d1112158a038c0bb007a10d408d807106d60c3c0e987a10f3a096c6b686ff04de239c30a9075085219543c2880f019109be29d8bf7112e1e243c085bf0c3a4bca064c53b1292250c4a68867112639ac2b285c11b62416405680e080e300f421a811b216e14ec05d807104de09dc85b801712ea03244aa895b1cd60702064c3070f421e741f786ff0dbe4ce43168cab0d9a2b7414380c9259509be038843502360b5c4ba8a5b14ba305494a927923c6130401e846f04de119e380802a85af00f421a811b216e0b5a038c03d086a046c85b846704de1e846b683ef05ae119c33280bb007a10d408d90b7002e0c1c29d8a5b00e236c43e388e480e314ec19e8a1f139640b41af8a57020a01c4833446f807a09bc3ce44678d5202ec01e8435023642dc00b83070a7618ac9e584670dfe320a233c62b0d52157c1f39033089a504221ac0bb0abe040c5758813002e1f8402642d78a7609de66183cd1292250c5af88671766224c12d8d6d0b7e1704287865d184a22cc1b08569087e39ea0a4cec70c9d02ee2af827705ae02ec081862b02910b5e16b895517ee14ec44b82770c6e) (ReplayFast.packedGroup 6 0x2304417853d0ccd11e693684810cc20cc450a44638c563bc2205c71b27450f5e076808907050e262fc908c862f2a3c08d8ab9227e263455b895f1e121a4c24b8c810e9e15140828671043a0c5c1b1836714850dee57380ec841b0f3458982ef04190d6eabd8fe285b30b640e685250029026e14382850136005426784d909d10cbe08d8ab90d3e2a3a190c6d709810b760798c0302b10ade1988462849f320444741ad98d60be41a3418f9b060edc178895712aa25744348c3310fe1f7c69c831b0ec60e3487e8433211210c4127818f056e06b482f4231870a08c2122d0e1157508c653f811b157209141188765126624c475f8bb31576360c03c8abc848b046c55c85830eca29fc1db82f1126624c449e8c3d1d7e2ecc57c87df1a720c6c55d8d8320c62af403c8a6d07e2366c7d190890862445412282290156045c1718861103908c608d8ab9076e29b41f882f7131a2aa43b291ed126624c449e8c3d15f22c743ef8d390636366c844843121b207a4122822905c608c442d86650ffa257a03cc7bb164a046c55c87bb1c3a0c845e38aa90c2e1eb428b82dd14b24fbca0d8301153a474c03c8ab51b8e28ac1b487910e861a2c68392fe85bb185c1f7811b15721eec53f83b70eca24f43ef843105ba1b84295432198962d6c30b42df82363faa156d0e114b109de565801b156d093655290e1154507564a4894310ea2ecc3d091ac8323441c56983b082cb0d6c6c7415981e627c209bc08308160c2c0be83b320aa0a1c00a407782b6179409b830b140d018e079855d0ae63e92027c04914e6013c51c80630b5e2f9c00d8a6d1a6a29ac7a28f4f091a1c6c31886ab0cfd018e0278a39009229cc4bc8a2102b229c453385b902ca1d64316863514de4f6c499893b127a30cc5fb8e6b0fbe01dc53a87810f0a1b5436c83b50322018c30a86130ede0ad40ea852d0c9d064638587b707de4b3c0ef8e83011219dc577843682cb28e40b2819114dd06d65ba87b70d9a0e8c2a686cb0df227bc23f94b50b5506462a6801b0e161ac443886df08fe254c5d88605178905960248a730d264f6c4998bf70a9a0124539807714ea2ff49678eb31d5d0566318804f147201242dc8c63009229cc35587bb19d227ec53a80150eca38a4499900b14c905266d68b3080c3187c63682c3045d013e0278a6f0e16090c31686df0d9a15845f18a71009229cc533869f003605245358d351a6220d449d806082930124539804f14de18b4533869f00ee2dd453a8bfd25764384527407b8c620dea027c04914e625e402785830b5e288453380431b5224cc49d8bf7186e39ac03b8a750f021e1476386d90dae06442608819161901de38587bb02b637d425487b0809f006c69a8a6b0e160124539869b048629b40308931163a3d147a7848d0c6225a42b0804f0da61b3453a84c70daa277a030c0490ec229ca024c979009228840308a39055a29c403d824d14de187c348807714ee006c536802f14ea05242d68a6b1a6a299c24b8e011a2a010c3ed88d111aa088447b8897115635a42df85c11ace0e2426580b90369052603b8a77003629b40178a75049a0ab4538806100f6012451081df14ce1ef409692850ef229ac0b28eaf1c6101de03b8a67049a0ab45388a6f0f36018451c8049144225e40a48a6b21f2005c0248a2103be018412682771c620564527414980861a4430f8497254e1ecc77a870311ea239445289ff1ace22640a4876e849b012403082ad05be299c510832114d629c424b8a390d2e29dc4bc81df04990c86357807b055a01241908e55020a01240308a2103be31344eb432197e615342d68dd50afa0cbc2a542df94ce006c536863700f6157c1568a7100c228e40248a2100861a5c35787bd209e29ac69a84971c02234446a8897115616fc1c4847922210ab60178a75029a00bc0248a4f14ea38d451041378bca13243c6840a80c301840248a21005e399c53a8e35149d018603d8049005e29d403085ad026e293c156827c826f018447e807a80c3012451081df026e018453542ad8d6a2c1209bc13714d601ec0248a2103be00bc53a8e31079a23f45274137809228840ef802f14ea01ec2c18d351c62185400d8eaf079a239453b8a4f17663f0a030c61511d231945f7404980c20124527406180f604dc35a80608093018435a80610d5e0184156802f14ea1ef4354804914ed018603d85b300c21dea156ca6700ee01ec2d987750d5e0ab4538807b0b6633445279461147229bc16f8a770036271c536801704aa29ac24b8e1085bf01ec2d9877519a2293ca3082ad009329c43458048855b392c03dca6900a201da030c2ad00f60184537407b86ee006c2a78379009a01ec00b4013998631dc00942ad805e29d40288a69012e28e42d98a6d12f237cc582837714ee293c9678949128621a45d98893002615b41038a6e80270f343e4801306421d4c17985c10b7e2d7c0c5850f05bd0186533802f14ea01445348df306ee293c1e680971472081c34e85950db21b5c0308a6d259e1f244a489430ea60bcc17a8869237a224c444832080c300bc53a805114d216cc5828df306ee293c1e68a67012e28e434e82070b2a1b5431b854f055a29c41eb804d14d6005c45e8d850a5e2c1c030452f8a9e0a1c1428e0b1dd50ab64718561055912fe2408b4a88bb2c9467f82a30552)) (q (ReplayFast.packedGroup 6 0x37606e8ab481eb0c1c7ba40dd80620b7c4988bb300f229fc01b87a10f3a0fbc0a986ff060e1b8431686cd06a2026c1d6937b09e21ba4358864c819b520c36540af806e03d455480af07fa0ffc08d8ab90062296416f8931176635b44998bbf019a36cc5b286551b12206c06b80dd022903d601b80af02a601e453f830707de00c452c82df127639ac4998c3d11ee1dfc08d8ab9131a03d4515812526aa0d945218559151e2cbc55a81b1153a2fb433e8eda8363081c82c903708e222b207fc3ff1ada185483a842b0c9e2cf412840f58b0600dc05783fd07fe046c55c803114b20b7c4988bb31ada24ec7358c3703be310432a881b019a47bc83b8118819b00dc057815300f229fc78e8a9c806300c451581df0236371455c40af82362ae460f8036814302bc0504031806e00c40a9829481770ed45fe403182362ae40188abb272a00da018c36900f229fc05d8cb300da046c55c81b106060f6c37d84bf01ea0cd46458a9d006203444288ddd0d46040457940bb83620da403c8a7f060600dc3cd80bb07b63a8407f40bb8362290c08d8ab9156a467c4998bf706d201e453f8303061e033405d41b186d201e453f8303006e046c55c8765127224c45a78bb3163a35b43d083ef08363c3c18b8aa881772aec12b878480f3046c55c8fb9006f01e455d82df12662fdc605811b157229fc05d8037157a08c452c807915760b7c4998bf71b8608d201bc1b103d229b403c8abb006e2ad41188a5902362ae4a758a2b13c2290c1978eb4836308c452c81e901e629fc0d88eb283d306c403c8abb02362ae41188a59006e2ad44c68a9d0eca24cc4988bbf17ee2c7494a8c0b0f0a1e0453f83b5079e0c0c0f480d1066a0ce4109838102721f642b184ed0a32203c07080a9015623b42c58aa883d3046c55c87d91bb906c601b862d1569051631586c3241e0da431f40798462296401b8ab50ace29fc0a28f0309c20ed455e898d05be01e417b83f1126624c449e887f15f21f7c7d1838d071e10cc218828d0166263a0a2ce85157903d61ed8303067203d43618c010c02198201bc11b157200dc05dcdc7145501e603c8a6c806f046c55c81450462296455e842d036207a44bf8abb017629fc3dd8036846b0c0c1b4841313c6319c3f1835e8177046c55c8145153a10b40d881e90ec224cc47b887f12622be449e87df057a29b41188a59157a02ec55b902103f6527c0688bbf1c0e2af405d8ab70c3e08c452c83690602051454e811b157207a43b08939169e24cc7e488c1155214dc11a8125040a1d7215ec2f707e23e8c2198431071e0e340d681dd01660a343e741e9823607a455c41b182362ae40d881e98d322a3a0d8cabd046229640f4811b1572051454e876112662de40d841e98daa138436b8abb1e0636020d8cabd028a2a74216811b15721d84499893b1cd624f43ef82bd15e6416429e85390a7e1d4c4988af910fe04e41188a59131a06c42198d5103ae263c28c838f103629fc08b834914da104c20d41b192622be409c811b157226341f7841b14da06c41f88a7f0b6e146440d8667022e0d2c0f4863b151d0af60a2811b15722a743b0893d0fbe24ec7358931163a24cc5df842d0462296455e898d11820bb415e8a6d05ee124c17c8a7f0b6e416425445b78daa1b6455d83db1b0112a64198e9a857b046c55c8fcf131a02ec1b48ab709522aa44df841b043a0fbc30b8901086610c46a8850503ae077415e812e895302ec55b811b15723f3c4c68b85095216dc1f7922d06bd16de2188d51248e12843278229057a2402254c1d7095210ca11ac53715e626fc092821d046a4fb456d85aa885b051454e811b15721d944998bbf11ee08c412b8abb076a2af42db842d1f9e1d3c5478b090daa36022dbc933177e2a740c98ef6885b051454e811b15721d9449982310272263468382ad977e23dc2b1856b0e9e14fc07088110b1e0a6414e864884af04e408d8ab9153a26343b283cf07a224cc5df8bf70f021b5c28c880f1a0e158c922856a808f420430a8047085a095a0a2c11b157218dc1188a5901e60ab455d81451486467c49988f70bf203e42fe83b5077a29fc18185b706722adc0fd821921ce06546af45fd82362ae41568abb028a183452145f99456046c55c81451f2e290a0a2c2ad1576046c55c823114b217e455b868d028a24cc5fb85fd14fe0c0c3c283b50c2237e4515461181f251922fed0bd028917e61568abb02362ae454793db12662fdc2db8c0b14fd16de079823119c62962156cabd04620ab22d0cef301120ce483e80ce8adb1e641da91428ad318bc7d4428f82b61e2c147454b8f320a3e1478c9e8463152c55d823114fe159e55e84b58e161eec25a87b08ac30bd4333454b8236438455c453189e61b2a297cd030d9e05c45b5450f8c6a1b2428e851b0dfa340a274cf9d0f562f1c14381eb13362eda205c9f727460a1c5e342ada7de296214ac11b183e2ae205dc11b052a2aec55c82ad09d229fc209830702362ae420580bb0eca24c458e8aa90a1e2a748338dc7020a5084515450f89d229fc1838631168513a614a811b15721d942748932852b0a543dd8bfe852b0a54205cda302362ae45ea840b14fe13a65fb8c0b157513262ac8ce2895306dc833416987e20edc1778933126230f443f8af920ae35846cd831b12f60e3c06b81b302d2) (ReplayFast.packedGroup 6 0x3cc196830b07de004c37f86c504460ec420b83b5007a00bc2028026864b03cc11281350b6633040c842258b5a358a03bc0f306063e0c0098eb31d72022406781c900ee088c11282850732251a112cd030d9e4d349364223885e4aaa03bc6c91a0649b427984f10afd00ee2a7808300360fbc009843d084a4aac01d8d230bbe137419681910c62020c00981f70c1500ee00d803d00ee009c9ad95c5107a0ed462a4013860e004c01d8f831be2088a01dc031064a009c01d8413060e08941b7835f020a004c7c1804b018a483c63383b503fb07f43c2432580760c3400942258076004c112830d8f72056a112c01301e6089401d8413060e065419281a705d23a2c60687e3061a0eca192c413060e27dc633819b0fc60d94186c2cf164e08fa174c1a707d90896009803b060e3e0c1a5841301e6345c0c88b27195653c46088ed10afe0ee495f823f1dc627d20c8c0f30b66351a0c4c5410f3a256c44a85bf0b8239ac241947b0c2a184c0c48ff109c620ac250403b80760476017802680970c1c7c194fc80770c3408e877f00260c1c7c1844503223b8c01d914b09ee355430484af00960eac1d68287018a3932025c411081e0ba201dc191002611143bf8ef10eae0c1c7c1811d00762c8c2bb82251baa13e42798411081e182425782e880771dfc22281911dc6004c2288ef10eae0c1c7c1830d023a16b42d98609095e012c01d857f220e30442a983b10822005436486c508cd00ee00985b30b5a01b41838f8309f213cc2b8803b019e0c941b787730ee21baa192c30725620d7c95b86b526420e9c39a86ce8077233c01d855305d3361413cc5270029064600984450efe11447788757060e3e0c01e811d00620c942548d0f097e16cc02581910afe17dc0cd81a7019e0eb408283ef02961e820c8c013060e3e0c59d950d00de4ac414282e90d6a064413c44bf8026343c1838f8306de1dcc3b895f113ba0aa40ca8285076202fc2bf44a980260c1c7c1830d09090c9600983071f0604743bf8d550649114636a8b6b0f02250c5d98013060e3e0c01e87a11a2e05c41f786bf07651116186844500260c1c7c1811d0eae0224a788ead1dda1824257926d08a200ec6c68d85099e119e299852688a30c1c606839b8736033a222cef100250c364e28012860b28dc50f8fdd14a5052e4ab814b12b507f64a4894d029731947358fbb1a15047678e801280831534a78401395d60e14017802700a24a0c01e8305002607f452a4013860a04740098041060e0dac0a588af25ae2d3479941fd804e0144550898503fa00c2182d283007a00bc0138aeb00260144579804100621994318814d0e123dbc3548a55213a19fc1e682eb12264bb436586d515da32fc4a184010f8d0476017802715d6004c0288a9b00620474028814d0d52295467a8121891a384208ec371005e009c0288041147e0c1c9588121241e18d43ae845b08a236147b793390d962a7c3b682190daa1b8c72e926314a9004e0178027250600f40208051130a2bac018811d14aa330c4a18bb31126004c0fd937911962a7a08ec02f004e0104183836b029a04744578597195653c208ec02f004e01040a6836b060e324411d86af1e6622ba066c6350d7e05c41d84041805e0dbc18380cd0d6a0104182811d0c664f2a020c02700a22bac0668a9f130a00c41b78307070a0104550803d03fa0c3493c878523c60f44260839112ae256c6328e6b0c2a077c5138c97085b2bcca8b4391990200aa186c949128625346328bb31cd61e8430a83ef03be0d7c51381051f7612420fec3cd19862d7c71889430e0207745d98390819b009c0288aeb00620dbc183875f061a1e144a48c65019a0c5c20981fd06be3b5454d40cd860e009c18686b316be1bfc31688710dbe0332186c051076a0f341868a5486f7075c200843286bb15dc170857e86971ee48ea4349802e2a12197ccc903f10c5e01e8ace85bf1d944988bb3004608241008207137a0b7c477824b0f4200fa16fc93117660b7c403861f2bb22b2a16fc93d0fbe24c45d98933187a14ec3da85470a92217c33986a110220b7c54483b71c5a0c6c0ef81dd01c50b7e3d0879d08ce518a15ec3dd050a0912159c37b12290a561da82578e5e2e2a128d5010da21b345e7851f1fbd091617482b2846b0ed49bd843909c207742504231aaca27da0fcc57f0aba120432c958883d30c0c66d86df08f21b2c04d8c2682a7130490e411b9702146201bc6df196d00c608d8ab90062296401b824481bb18c447789630d96466404f40af8dbe01e631686cd0d964664a0a403782362ae40188a5900f200dc16f8933126223dc61e8bb31ada02bc55b8c812ade197442980dd0c3e054c0f482f3040207e49b1828083d300dc08d8ab90062296416f893115f2054c6ef8a6d131a2ecc6b680af156e55bc06e861f175e01e453f83070d1a320432e8939169e07a440382f50e2a2a3a0f4c98d088a1d043398a9d1f0602a20a9c11b157202bc55b80dd0d1a00dc0188a5905be24c45d98d6d2ade320432a881b127639ac58e8933187a23dc3bf898d0f4230a43ce866b03d2054c1178aa90f66436a0f4c68d0c3e0bcc1008c6b26c641645d581b189da1fea05bc0b70d49054e10e803105be24c45d9811b006e02bc55b956f190235b403c8a7f07de054c1fe8307045e0d941ae82431a91))) (q (q (ReplayFast.packedGroup 6 0xa141d740698076017c0a186350066004c03481a501ee067409b89d3026901a601d805f028601a422786c7133615fa034c05f0e1600cc009803b00be050c31a80690b66274c36880831f060e74a8486ff007a182405f81a9018f074462e40bf8ade068458a81cf0a46031a034c03b00be050c31a86d1010601a4019857b19fe068405f81358e1603f630481cf1b0902fe7c18303006200cc02f8013020a04cc38586ff017e1de4397877a817f00f41bc8483048d00ce02f803b0026153409a8033017e05c40a140bf8a9a16b45d6806b0c6a11fc227844d088254242d385a3037a1e8c09185250c1d00ce09a854d00be00ec019806f044a02fc07e81438616384c19640fd8a9a04d4019806f044a017c37f80131f0618d423d84d30606489c58a84a31622542431e8cff091a129c00a812316da11f401e879d192e255c3b68de7028631c407e40bf817e3e0c31a84d31a4100ce09a854d0b5a00ec14280330aee3b441a581cb8eb20c2c22794ca806700ec2a685ad026a00cc1ee828500da072c8e3830b160e17da0e5c03b0a9a16b409a803307ba0a14036839f044617da019c28507560ebc3ac830b29962c1c22a8032826b15342d6805f00761aec97183af16d601a44cd829280bf004c07981d5050a0a1c09a875906060c2c02f85ad023a1b540f0806f175a11fc22685a70b461e8c22081cb007a03dc5048cff08c2009c64b8781130e03f44a481430eda187ca2941e18a0212e208ec6cb15ba134c5d6806e80bf075409a83a906161d6401d8083050e0a14079801300be1b2c56e84d309b201bc0638bad0b66274c5968609039e06840ce857e80bf075409a83a9073a0c2c3ac803b01060a1c079801300be031c0f0844d03ee346c1478af50c1215fc08e819d13a6073a0fbc1350616078422681d5050e017c06383a90eb200ec04180f3002607f42bf85770b6612c44e9807303ed07f609a830b03c211340ea828700be031c1d487590076020c14280f3002614040a5806f0b66068425889d303ef073c24a860883c30754143805f018e1b0436a813507520e7418583030eb200ec041828501e6004c22f847b00de00bc01381e10ade06840fb89d3250a073c3de860883ef012404b8f7917f6072c3db9323007907860fb81e1137107de4e981f7250a15ec3de819d0c12073a0fbc573035207440c8d0df0f0104762d98ae680bf017c36a813506160754142803b01e6004c024811d089a14842bf87b719fe00f49918026823b0754360803b0106047459686d50c12149c3c08529224d017e01781d50d8204d418583030106004c01380d10daa1d6401880491a3e03dc0fb819100bd07de22f8573250a1ef439d86090a4d06462468cf71e89052e2bb8d0f0a0214c209ac03b01e63e0c68b8cab06de0eb40fe813502b215dc95f8ee30076345c318801303fa3e0c0c881d5026a07dc25780f30af6543459d8cab0aee4afc27b836f0d92020c1438d1b0c12079c29381cf018d04d6017803b1f060dbc0798135074a033a09ac5ad00760754041803100263e0c0fe8191020a04d40e587b7007a004c024814b185107f601d836f075a0ed40798f8303aa020c0188287050a069c67f806f004e0c9406383d3019e0894082918f03f90f4e0ea803b050a33fc1b78f8307490c9601d81d5050a33fc1b783ad034e01bc7c1801301220c941d2c089102d0c960798325019d0dbe0ea803b1a2e18c436480f31f06020c143828502e202fc0bb806f002a08941d284f906dd0e9601d8d170c6203cc7c180bf03aa0a140b8806f044a0a1c0bb80150d92020c2bf84f706df12bc2938b2d0c11020e143828501064e3c9ad80150a3a41544da83a91fe9075601d81d504461d64581830a84473e0c0be83b283ab00ec0ea822306973e0c05f83b28447088c0ea803b01e61d64181830b0da6113c2bb85b30c7a441c7a4422383aa00ec4cd823704462bd42fb4223993e1b34936937b0eb218d405f881683ab088c0ea82378a0213cc36741d58076088c4cd81d4844703cc2bf8d4312c107560378f6f007601bc07987590c5a4e242fb807792c215fa01dc01300760e9c1d28f8301e605f405f8171038a088c5b586cf00ee062626f899709e615fa03bc43d0a3a2d8a01dc03b002608dc7c18635074601dc21082230da6115426c8ea305d2183a03bc02f046e3e0c1d186350026009c03b86d30da21bfc11186d5082e392401e4077804e08dc7c183a30c6a03cc03b803b00620fbc0098049089e1364174803d031215f406884c700623ac448d8f6d0f410626009803d004e0e142d987a103aa256c3c08e6b0daa1b3418986ff1a160f4c0c442e9882e1054063423781e601dc01d830b065a0ba436483b1005e08dc77184df0a3a332a174c2e90f7a0ba420b8415002a0d2c079832d17620c2c03b80131f3a1ebc28b836f07620a1435f83ed085e033c19281350b664afc591442f81da15c494243ed81e6064409a80cf167601bc281857325090dbe174830d082e0d2c18580f300ee004c1cc86cf1cfa017459d8191026a033a174c34b01e60cb41858013087a08dc2258cff05d200540e4949516762bd49b683990d9d0ba6168890515fe1b3a11bc013087a03cc185807700760fbc01382e906de16b4210823686df00f40ea8cc306250ba618580f3002603b40c880cf032a07241748eaa8697) (ReplayFast.packedGroup 6 0x44e44d2805108a62d22028cad1146a28244d285ed007a1212024c03d067a0c0ca0193f907b6184407c85e50bda33fc2f7896b2aca50dc0dd8cd3013210f40c089970a5d00f601e804187b6194a01ec317067a16bc2a68a6305de1d944998c3d0082034488f803c8083004c2d7854d141226942f685ef08fe0c2c08f941d019e05dc845815702aa53a41368a0c807b034407b8c010f3215d4157825d0cb500be3478d14804f187c1db83f11a82189c43981dd187a23044e785490b91005e24b85410fb5004e00986a901fa1ef403d4013802600bc013807100a2010401e8069012e01d402480170b5a32b413e8ee8802f01c40098017062638dc5094075807a01c40098027234e005c60d85ad00ea25d452e8a1f14a6295c4dd83f703be3aa424b895512b604b43a9854506522fdc43f8e6b021a0f1c148838f206e25c203ac0132176005a034c04100e20272020c051008216b42d9807100e901063de8051160a1ad4020806900e2401403a4051805e009c028807114aa004c00b8c0b129221a43af90b7062e02fc01780271d7e23440818051010616c421640838f7a00bc01380510026005c39c92071ec62a7a038c08300e200bc01380bf80a2004c00b8c0b129a39ac9e24083805e04d403880c701061fc4034836b160202fa041c135024e2f7c0414135824e031c5f883750081049e0098017004e1ef401e90f10026360c00b4083818e00f4009801700e2020c3f78d83004e00c4063803d0026005c458895d0fbe256c735895718ca342c70090f51449020e01e80130496354c041407180260ddc07e807102ba37cc2d980f9037e43943dc8f7904d60cec0799455113901c607e802f0026005c00d8031018e009c0288aa11516302c4a48c651c022a6c94486b500e103f601e8013002e00bc85b8026819b1d6409340c7805e053401340bf860226dc57b92b0813b004c0ec407580ea297404e8a2e80eb01d452b8a29013b077c0178e33004d01d600d803100ea125c04e8a1f005e3844013409d803635dc01840758026005c5298a25005e0edc0ef8e31004d01067bc8013002e00bc013805100821abc03a8aa1148e16b439c803d28c6027402482f7195a1bd47618a5d0b3228ba04ec051154216b4009814f1922297489a944080eb00bc013807100821abc00980170b5a1ce45f9804d06d601d2038c0510b06004c00b8a3f15161a5c6058949129a253c4118875115239ac3ef9535009208ec513804326563b1c3ea4041805e009c0288f790026005c0208a3f15422a2c54f8c0b1292208c4348875136654d452a8049033e0dac4578a27020a3f72020c09d008201c45f887bd00eb01d40244071813a0dac024807100e9027601780270026469c04e915500e21ef43c2804917e225241b88e77104639540828304813b004c00b809d17e21ef4026409d8026005c01780271d7e25543af809d009233740348316813b00bc0138ebf10420dc473b84611caa041405f809d148e28bc7ee8a92817f29145168fdd152102760098017232208cc3de8e688107004c00b804905ee3e1c7f490611ea501d601e8013002e100c84c8bf7005e009c009846e80e30cf4034c01319961ef438580711bea02bc3d8854d0b5a2f1c16882cb12c21294956405f9ef2245a01dc631050e258c4958f3c802701a4137801280674c4408b4013805e009c0288033130a2bac018801300920e145798a9b007629541778cc3079a3ac44a489430f9221d44048893253607bc2e085bf015a25641b0403b80662bac5798031005e009c01d83b50f0a250c44985bf098e252463283d900d201445b583092a2d00ee019802f004e01445758af30026012454d8dbf144e0ddc181806900620cd406880eb0c6a3acc22b845b00ea25244a188930b82057c1d6890500be00ec27f407580d200bc01387810daa0272034c02f004e0144019898515d600c40098049070a00f49918c2912ae25546328bf7112e1e1466183b5079e0f4452a830300d22bcc54d85c10b7e26a40af84e7144e0eb448284a106ee10944158d25066a06ac075816708760444265850d0b2101a6017802700a200cc0098049007a30a44aa8bf7198629543c283b512b639ac03a8069192e4f12034c03315d6094c2d4405f8e420ba202ec759019900ee93e867e806703cc02f8033007605dc6c2403b806600ec7c1863507520174368844f00d2266c882406980663e0c1d4863500ba1b4422784d3098e020c181815f06ba00c402f86ff0bee0c3401e85c324761e7202ecb6b00be00cc0b68d848067017c01d801302863e0c18180330d761ae41d782b100ba01a423d847f00de086c0d18b670e1e1cac39687290af609043bb8273130501a62bf857703460b82019c03b00be050c7c18069026a031c2be857f017e16cc01940bf817e056a063c47b039601ba019c0830066004c31a89d31f06017c37f803b0ade17dc2698b150a4612c438d803d018e03f209ac03b00be050c041803100d23e0c18182ed0c6a10ec00980d10c7a16cc09a8137033a0a14363806f09c211ec58a8b110e16123437f803d00921504013875f0f3a255c4aa8e4916be31944048897053a51442c885c10c462134088818d11d5067631a83af0da22dbc22785768107020c583413780663e0c1818a57007616cc09a802700263ac4024413582b62b9c05fc78f19fe)) (q (ReplayFast.packedGroup 6 0x398c1dc8737017e04ac4a2815d2a6e2b22095c12b15862ac456481b91e8904ae5718781129231947a28aab1ade333205fc413060e04ac290836506be005411f836d1eae492c05f419d8e16006c7ed819d0cfe123405c86d502ba009c0188945033f2ac454b8f45106a24ec9ed8ac2833b1c2c35587371cc61ebc3d881cd130d02e6009838516d6061c37186d502ba009c385801b00622b3456087811292250c4a6894f10d231944498e6b0fbe067405c8621033e2abc0a685c1152a431c81b88b6833f004c0138ac10e1605745b586e3159a006c36a8781129221a44a787df033a02e430f8ac70c3a2d1412a8737007700ec6748014833b004c0c3801b006214dc2a08aaf024206740c6830300ba1d720c6c01314e6151c2a4853b0ea62664649818c833b004c53985470a9214ec3a98999076a49b40c6ca5f134e23ec2e482010412077c3da8b208173004c0ae8acd003600c401386d50f02250c449894910ce2b043718b6b0e163ebc17680b9024229cc1778a5f24da067435f818c833b0ec40af85c5098e01743694197978e1eac79a4121a746102c0cb8bc68173004c0ae8acd0daa006c7d782ed00621e044a68e6b1286224c4a48c65070a2dac0c386e30e162abc0a685c102be02e40ce84131cc6319c1d9873724da1afc0908ac70c26161c271849b116d04860098a5f155e2b3400d8031024219fa0cec01302ba2b3401386d500363ebc018878105da25244338ac116d61b8c53982ef14be49b402e818d968605b654a8b35154505763708d810f7632d40ae86e1096a1c2c00d81a707ca0aa4151852b267618d4689935c82bb1b843dd84b50e16506c3ca91d31e061ec4279931a82af131c2e1415580f6500a0a7c6d7070d050e5648a7517ae2b0a09bc2c30e0d04d631086230e4d026e0098aaf152a297c5cc8ac0804f050c09a82870e161b7c013862d0d96131c00d80310136105c00a84d9065a14dc061d3fb0ec9026e0098143018604d438586df0c5a1b2c04d8137029e21c433086b11ef20d3c613832b24da0f6419884f3122e07a42da414f8e161b7c31686cb0036265c28e93b28187004c38586df028618b47b78137018603cc2dc811d1761030e385862d0dbe1b2c0a184b5026a026c143801b0be2053c3db841707320e8c00a81e51956136426780c303520d6a0a7c01b0f3604dc5da80270c5a1c2c36f86cb098e00c428e85bf132e237c6298870828718b438586df0d9604d48cc82690d161c2c31686df0d9604dc8cc8027098e04d4a0a87bb003600c43b0893317ee225c2df8541261d04de013862d0e161b7c36584c7026a006c26187bb0286466409b814f01260b344cb85590e8e1a2c00785af0295003e00d80310ec224cc5df8bf7112e003c2df853b18162a920a7c70b0dbe04d431686cb026e006c5e387b7029e265c7d5414f8e161edc36f81350c5a1b2c09b851b28ea386ca418faa826f2d1414380150ab22f1c09b41438dbe1c2c31684c30f761b2c09a801b02861edc5c9814f0826105c1d38399074600540f2855916ea136428d84cf0b5617c41ad932d0351053e38581430f6e2e4c36f862d0d9604d44bb86611fa206d4a4141438dbe1c2c31684c30f76009c3658135178e0a1c16691990e8e1a2c01bc76112662fdc6fc80ca804f004c316870b0dbe1b2c09a80271462050c26187bb03be2b340a780370e8e1a8c3588a491c66297c0aa8bc70c2a0a1c2ac88e9150a3b74793415580261c2c0a180271462077c36f862d09861b2c0a780370e8e1a8c4f781b50b7615642d1403780261b7c385862d09861eec5668135058e0a7c5e382eb0f6e00dc1f78c931e55053e00d84ef0a261cfc0a741438c5a1c2c36f81430d95053e46984de804f18b438586df0d96009c0a1c013152a131c00d8031155e15040a18ac71a622c3c0a6c013003600c455785410b7d050e1f386a3035d009e009862d0e161b7c3659199026a09ec09684c314e61eec5668027178e0a1c16682cf150a00d43a38be307e20ef41c686b111023c9c52440278c5a1c2c36f86cb0f6e009c5c98349082e00542ac813789b2146c08f85aa804f004c38587b7070a51d45ac8acd077a29cc17b83ef003600c454a813913321e144a4894310ce21f41c6827b09ea04d45608961166a2a8c2d793f90b4a297c0828f5f004e269c56388f3149104d636f84ba825b004c385801b00622a5473487bb159a04b43db93a3208a2a1455183bd0f0a14ec4a488670ac611847d58578825b004c73487bb159a0cf43cd8999178e1eac24582b50836292452f8c930f0a38c45fa894903ba075c44588e710d240dc309852d0c9e164c25088852056103496041278026297c3dd8acd1c6a28c2028c0511509043600d803123162a92081c6cd01361b2a07ec0e9019d036e0098acd156206e42c340c7850e103c17340bf80260276acc8acc812f158c2b280db1065020e009861126e101ee9fc84fd0c22470c9ec926d268501d6209960480e301249d6876500a3004c51887e9159901265288a8721c20d2201ecad10a9a28d42d7803d14ee0c1c8228e1b024a3b6c290845901da033c89c81770c1d00f65688a35062e00f4562804914c60bbc0348933187a014406880f705560c7418d8af5149a07ec1da8799057a33fa028cad1146a28246c8805080d31d9418b405195a228d45048cff0b5e) (q (ReplayFast.packedGroup 6 0x4c3858bc70f6e0fbc007815d004e017401d93a3179615642d185ab020a01443ac86352a1a047ca858f930cae16ec70a804e80a3012438586cb1ede014201dc70b178e1edc01d841d0ab224b201dc70b0f6e003c0ae80270ab200ec2d540518a26280201dc3ef020a04941ab835900a2135c9d69365017200ec5fe8a868173135c4998bf7019624ec61b83b5066a077ca93405d8026003c01386b680771d8475a893d180e35e2007c0490e16006c007896300ba2d145e393b900764e8c856896880bb004c024870b001e18c408189630612131c0ae805d22ee1aac4b4823d18ce0ed405c8acd029a1f0c3c240b98e160124184863100ba1a2c263815d003600c405c8ab10ec215049fd40b980921c2c00786310206258c184805d0d161aac8bb8969047a02ec633405d835e19fa007c0490612131c38586310d9a0574013801b00ba27cc167806d25da33d434586ab047a02e40628761126603a41808b43001d03a661e8d75150e2b0c52589b314c103160098acd150a05343e18c0a81732f1c2ac91f70f6d01760098049061218c40ae8027003600c44b4859f11c6115428d868b095602e45668ac1150a2a545248c0b1292219c4348b3513662a8c02e8a5e817302e43b0893317ee54cc7798b751816524c53d8a790fb23a7205cc01b00622a1c5618a9714964f6c4998bbf187a09d44d98a6100bb3bcc5ba404980361b9402e804902c61cdc49588e313e62d9a024c05d0daa057402480b92b32251405cc01300e32b34542839314610126009801b0062009c0ae86d500ba0124038833d027202e44cc8acd15822a145638aaf0f020ef430f85411cb238c44a4894310122cdc46881d705fe3d147dd80bf822a126c350881c8173251403bcac315622b246b78541194501c60388945150e2ac42a0814280e3004c5668ac1158e2abc01a861f0a823eba024c01300ba2dac0c386e50dc61b540ae80270e16006c018807100ee01245668ac1150a2b1c3c083bd0c3e25244a1894f10d221f43ef812d006a29cc4d883f10a7606341c68aa3013b4fe413d8960809304e40c3801b006201244a2899d150e2b0c5648a75013a050c6b78b570abe15242a3893308c20bdc61e93f914c20edc2e4409d950e2a9429d81428093049404e946712a20bb40c280bf0092006c0188bbb242a02e430f8ac2817f16bc07b8a1a813b0494734801b083626fc3d589f30da64bb42ac85aa80ef004c0ae809d00261b543c08949129a30cc73587652b5101d6009801b006201d439291751cb2371c4458a851d8629ca03ac0510eca24cc498893d17ee2be43ef878128f62a1c5618ac914ea301c5f084350d1a187c11582f71a760684810407180ba2dac0ae870b0c6a01d43d883ef00e21c2c03a87b107de1ebc734815d16d601743ab87590c6a02fc37186d5004e006c0188077023e166c06281e500a203a42f88bcd035214ec1da8f5d02862a1a074cd0f08c203a46e38a2e81d32d5c41d40518026014203bc0751cd21c2c3d883ef0d7e18d43ac87570c3a01745b5802702ba006c01880cf02be066c074807700262f3429d918b11be30cc4048765006903a65b587590c6a1d5c067819b0332057c38580750f621ebc5e382cb07de39a46fa861d00ba1b540ae8027003600c4504801309f61a2c35b86771fb2012405c8acd1c0a297a05ccadf1d6a14ec552407580261c2c0ae8b6b00ba1d5c3ac8635017e1b5401380b90c0a1edc1f7947529fa19442d280e9019e057c0cc819b0afe16ec4f1812d28ce01d45dd92c719dd03a60098b3b01d216ea05fc1290c0e05ac3db80cf07de01c607480ef00e102e6009873d0e6e1afc31a87590eae187402e86e516d61b540ae80270e16006c018801501722b345438ac315921a3405f8a7522060fc417b8763126624c447b887f11822be49af86450a762f847d1846103f62a9410e81051676168413889a506fd02fe0098acd083253f41738219017e05fa05cc013002a1afc31a87590eae01743728b6b0daa009c3858781129230cc05c841929fa0b9c10c84d715822b1c52486911cba297c05fc0ef0672066406740b98026006c01886d50f02253c3ef894910d2250c31a87590eae18740c380b915822a144d88a73031a4f9c76180ef02be2d7451840b98daa251202ec6d50172251402e403b8c6200ea02ec0bf04aa1cdc3858b6b02422d1405c81870dc61b540ae802700362b0c53a805d034a00ec56441a5933a0e1400d80310c3e1a343b18933126224f447b8af90fbe19149af819d14c20c0c93681970f6e0fbc0d68f1303420bec4198b751549068646089cf1666152432f8d2a833b1a343b1893311ee4d7c30f8645127a1f7c4988af9112e0bbc91a8201041223041fc85490f6a20bc42f851905c61394095cd3f02ce170a02ec013017e095439e870b16d6048405c86e30daa0574013861d0eae1d6431a86310d7e01740b883b324da068c9ab957d02fe033c08f9250817f02e45b586d502ba006c01880bf0eb218d431886bf00ba05c41d983ef08262f2c4a285050eca26745588a75159233c42fa40bf81722dac0c386d502ba009c00d8031033a02fc4a2899d15862ac453a8ac916ae150430f868d1ade0d048108adf126224ec49e849b03da0bec58e8e6b0fbe197c7dd813d067e10d425040bf833a02e436a815d004e1c2c00d80312746) (ReplayFast.packedGroup 6 0x4c4cc80a90a8201d4570807b094220ac032849b1e8a23446328bf7112e23a460585c12482059a032c51911361a442a080670cce088468a847500ca439c8bc8b8680f70f440ee8e3080eb1b5c72c89df11ce3d1a032c0670a32054c44d861308ea0294474405d893604dc78c4037a6ca1d8449988f7197624ec7358931163a24e45a78c09112e006c0188051006e2b0c5588a4b0c2a15047a28b851f76490430981dd0b7e170424d80b309c6019201bc01326ca3bcc00d8bfd076a017401b80892a1608c419c407181e6022405c405d9de603e475080832aca1b343678757031208642678195134501460098ac7132a2b2455f8aad0a8243846e38a5d145e3bcc0288a4726ca467c71f8bfd126624c436c86d707a2225c58e84a1070e170486387cc80a3004c563861115260ed448f8bfc8077003c024815d004e1c2c01d805d00e201d41818051013a01ec7c18089145e2a4c564876503be247c5fe893b076a39ac33b83350672186c1328e5a80a301d4385804900e2156412a805d02ba014406086351c2e128a028c303168a2f2c00a87b7254a057c028810d1d7a237a060c0130ab2181406085150b4616ac08f85ba8183006c0ae85f1007601c403a95b30e1601242ac8027065a030403780ef24da0c0c96883350cee09943a340c1899e121c281407b80e201d4181870b0ab22d140138f83011202e403d857f090a452c4b084f7050e2f1c00a80c70f6d01ee038807b004e1c2c024855900ea0c0c7c1808902ba02e4027805d1776003c04e8763126623dc65d8b430c3a00ecad98b4500361e6c27481eb0f6e00541f78505018213cc27c8237018f149c1d3859c81831d8c49e87df127639ac4988af912722d3c4998bf711ee02a4181926d00de4b4419a8677030e05c40fd8265019e1d1c0828529069a08ac11680c10c8e031c21a81b12041031e3c28781079e1b5c00f8519123a199c38387a481834f8430d40b982b252642be407580e201ec1c2805d0076090c007815d004e006c018807517aa2fdc96780b91986297205ccbf70f021e145fb88f7003600c43cd83cd28a20f441e7897526161b5c346801f0a32247404982f900061ffc2328a5281271a343b1893115f224e45a788c107f21ed41158f25175e14443834075933a2b0c5648a7514c21a3430f82ef0ec624cc498893d11ee30f444b88c1139e2be43ef93630a920fe403a83cb033a1fec27384ed0c8e08043da882f10be0b8c09540758a9214ec177897304021ed442f8e2d03ba077c2e4407180ba00ec007815d004e006c018807100ea3f64422899d150e2b0c5648a7522ea29841db868d0c3e1d8c4b989331262080443f88c115f21ed41c683f9291d01d605c802702ba003c01d805d00e2006c01880930eca24cc47b8bf71c8e1a3465d861f127a1f7c4988af904862a1c53a917505ee0d1c46083f9045614ec3da8aa510be027403a8c071aa2390205cc02702ba003c02e801b0062024c3b2893311ee2fdc723868d197624ec7358c0b0172070453d40b9804e0574007805d01261d944998bf71c8e1a34605809d1bf2288a04ec049004e500c9fc84fd043d024e5d48ac280e3006c018809300e202745d4836717aa2fdc7238c0b0c3e395c53d409d95862a9429d8e9d152d024e121801b006221144ce8a8715862b2453082f1076e1a3430f91870ec624cc49e88f7187a21fc46089cf0fbe4d8c69c853b0a9208043da865f10aa217c40582bf1c5a077c8c0405d802600ec121800f02ba009c00d8031159a2b0402e8c9317ea222c0498e69025a049a049c01319261e144a4886914be2b1c30f899914e60bbc7138809040208240c687b503ba2c8203dc03b0e164e8c0638bc680bb004c00d815d159a009c560803b0e1600c402e8a8518160ef44a48943129e219c43e87df152a2cd45518071006a29cc1f88ec3071a027451840718a9a006c1b383011f0653f404480cf06be0cd40e293f480bb004c385815d004e0124566801b04aa0c0c02893a314e6003c3db8bcb07de15641878ac71582266401d8243006201743c2878123c60ed41e886d70a32203c03d855f16863e0c044861100e2143c0548a3111d21b3c07281df10460e9c060814080f7004c4cc85190a0a187c551853b00f6054c30987f511d101ee30f868f2ba6568417c87fe80bb004c181801b006225244a688671cd601741da816d00e3004c30895a880bb004c4a4886706063cac0ef8a3106e62a5459a8aa3238601ec8fd85af056d014600d8031178e065c14392a5076a1b3c0af8785098e1f0c2e1403b8026003c024815d004e1c2c00d80310076014402e8287193e1b3436783b50eb2131c952815f0b86237c44a8c33129a135c3c28acc80bb004c028802702ba003c01d805d0126106c0388037a6ca00da049c0130126297c5308a5126ca3ad2049c013012654cc4a488691866135c56082e51509024e0098acd150e2b0c8078a4a80bb004c15a910300ba4d9475a84d70b9a25f45408a831476299449d86d9044e39ac5d789010a22131202ec013150a2924aa182da80a3004c01d809300921c2c00780270036105491582cb291618d426f84ef0d6e1d1a01dc013001e009c35b870b00760144024801b00ba4bb403684ef1e3d0176385800f0092390c36540518026003c02480270e16146c28a86b70d9e1d1c14f8a008077))))) (q (q (q (ReplayFast.packedGroup 6 0xa7e1b48cb282c706140b19548802f029400b809281fb4fe423f8ef30a9a16bc9fc92bd09fa091c0cd80fc85270cd419c821301c90a4670d952920890a263dd8d7b08ba3a1212cc4430e8e096410b42818c5e11fc32d427d8c561a9c7ac42738a9a40e2138c0a5018e024c89f90370fa509be5d98c1d007509b62b4808884d707bc0f4801482cf030c201838502ce3e2a134c105024a419c0494267838e060a132c23329ca00c212ec077260e030a0ebc0c3018e01dc6738001126a1ed428c416183ba075c0974151912e21fc889816102a10336319830106d2483c9cb80cc837b06f45194255a31e0052066c62b019900a634c802884a726fc16a841a849b07ac11941358e9e04d208ec63502390006179800083971a8c0e54113892e044a0dfc70d037d06e607981b882cb0d5c0b241458c5e0512123c5bd0bed09062de860e847f16f42f940198b7a00620c0c5bd030108f62de84de830716f40c1423b8b7a1822018c5df006108ce2ec80308463176c018417d82fa00c2112c5cb0061088e2f180308443179c018421f8bd600c210dc5d3006105d60ba803082f705ec01842198baa00c20fec5cf006107e62f2803083ef17a401841ef8bfe00c20f5c4db006107a62fd803083cb137401841e189aa00c20ecc55b006107562aa803083a7153c01840218042231208ec5510239000600087d6839b0fa48d541cb8dbe0b4a0e0c64b0c85014e29d8052837f18b458b41bd99f202e207ec55901f906e67d381f882cb0d640b241b58d1a40820d7c021103d06b60c28d3282030da408040f18aae03c2084cc4f021106a601284688047008c3ff41a580da50da0a2cef3028906863168266833f0c1c7ef417f86da05fa0ceccf3018d065e4468316807f003c01f4195a40602e20c6c937018d0626226942a82ff04942ac817e830f1774018417f84724e5c1b18759030a129c9e882d90b5505e62f0803082df1a4c61d849712622c748ad90db0e021c0c15d416d8b561454256416b83be18645778438823f53f41b240fd823e03f20b3c3b72a09004e00982de82c7004c1eb415d802609320acc01302dd053600985808297004ca8541438026163201ac013006900fe009803e827b004c443413780260d12096c0132b4904ae00982da8253004c82d41278026195a090c0131ecd04560098c92821b004c75340ff80264dc207bc013187103be00984b681d3004c68e40e580260e02065c013070503260098a48818f004c4cc40c580260df2061c01314e5030600987c08173004c56640a580262a5204ec0130b71024e0098aae8107004c55140778026297a032c0131461013e0098ac68093004c560403780261ada013c6311c85006e009801b159a004c551800f062e42dc1a48027185235b43ce87a104b629cc37f83ef0ab20c1c01b80810076197442c891d0e0a012402c84e10502013c1da8c932b06106c75c8031263e14ec03a404f802626643c28e311292250c4a681df10ce39ac518813d26aa106c2b18a4914be3d0c3a04049802642dc1a48c2914e60c1c3d083ef04b635b403d899909420f3c3c28e31129225340ef884b1cd628c4309812526aa106c16483651492297c34b821d01fd00de0098c8120ea2b1c473863117ee330c3c0878514be1b541da8103184d009e0098aa300f626644aa895b17ee39ac66187810f0a36c430983cf09d6238415686370af1006e0098acd1546003c18b8999155e14e403d90b70692006c0188037079e009c03584e109aa12844518ac7077e00ec4ab89550f96219c5fb849d1b2500ee6b6825b0c9d00de29c87851c6225244a181df03ae219c6328bb3183a15942c590d91852096c22340278026266464983cf2b2a0fbc3d08b8912ae256c4338e6b1b2604f430984b30a12054a00dc539001e0c5c0e98d6d0f42006c3e3894311ca05e200dc013001e0c5c85b834903a630a453983070f420fbc3ce86ff04b614e44cc83bf07220a244b7880d1582032431686df0f0a040c853400f804e0574007803b006e01243cd8bb5003600c4032804f00ed01960128991132a26144c4868d25fd013e0278aa11536241c0418a9e80a3054c741404f9b8e002c5ea404980262b045638aaf1546372c54a4037801e00ec024815d004e1c2c01b843b0c6a154470b86cb098e019400d8031009e2b0c5588ac90a824fec6b7404f803600c4049804f00a22ab2049c01b00622aac028c5410185013e00d80310f361a3430f8d6f17fa24cc1e883cf11ee2fdc65d878100a2007c36b8edd123a14640a5804f0006024a032c0130c6a1b2c26c84c7003600c45668ac1158e2abc0a680c50c3e150446f889502062f2c404894d05da497a028c93317ee1e043c28cc328a2295c985814e806f004c01b801b0062009c0ae800f007601440328acd155e324c3c2894918ca380454a40658eca24c458e8037003600c4013815d001e00ec02880a521c2295c7008a52806f006c018802702ba003c01d805100921c2c779803700ca02743088bbb076a2ff4052d537033d027600d80310e16057401380490076003c028803700ca566404e8dc7145102762a08dc712da28b430f80839ade01d449983871cb101960098ef3159a2abc0328a311326077c5398e3101120d9c5a040658026184454a83b51e7e380201bc013003600c4028855f006e2b345608aaf1492) (ReplayFast.packedGroup 6 0x75c250861d01d21f347b7811d0151032e052858300ca026c0ef8edb13d2012c30e8635009e02a43478ef51ce60c1c19e81df0dc2056c00c825b0f421e746b6865507de1bfc40d854b06ca0d7c08c937b0f1e032c130825f0e8e14a427b86190afe23a4068849881db005c2c180ed0b5e04143458bbb12461c243f68f50820b056c3b18e3b12621bfc5d987a105660fbc3c7828e81db006437080170eca24c449d8bb31cd61e843ce83ef0dfe152c9bd84e102960c2c05480ed00960d941af80cb04c2097c15d40ed8eca24c45d987a128f6236c78b831120d21d9449e87df127639ac4988bb3013b076c34c81df21aa00ec01584a10e62082414b8d868137077c043cf4d0185010600b801903f200bc0f7826b03f20a1c17286e103c24df2017c041046208cc2d791072296053200bc019002e00bc04d8a63062e3e045448ac50eca0edc4998013010d026e017801700321b8404d8077012601241a482f1076e0fdc6c18b4712aa3a6416c409b8dc200bc00b801902461d944998931127630f45d98b1d1cd62e543ce87a12a5a538416290370136004c18c831d076a064c3cc8cff20ea11b4145812e81370bb43a984cd05e22c9ca7a402f83f2005c00c86e10f323be408283e50546018c2bf857704ca02740f280ec802f005c0fc8cff005e0c5c54c8ab30eca24c458e8e011aae2b2a017ccff050a36440fc8019005e029403b809300920b642a08ce701860c1c5939389009e0fbc754402f99fe0f745e9879d0f421bfc1f7828e802f00643708799076a4dec1ef8135028e029418b8077012601242a0817d01a215fc230914b1146013c7008ea90136187c1df802f002e234420083ff03e608bc18a955682fb024c2a0801900ee02940ab833d060e2c9c0278e011d52187c1df802f002e234420083ff03e608bc61e8dc082af09740618dcf10c9051e09a823b0eca24c458e814715322acc700854115961c244f488a3029613448a580ed0afd051e3b2893117661e843ce83ef0dfe052c18581470af615fc04e914b09ee25844518287074212bc067852704a9051e0768146829718d426986ca828f027403991070c7a46242bb81cf229613dc4b088a3050e12bc13c413583c200c4099c17d02f63612091ca5b14a6294434c903a820b068c0cc80918afe452c0184063a2964afc368404183a645341194019a7de006478185ed00820244a0180f907c20f6c1da806306020da43b28931127a2ecc58e87df024604d41f7835f020a3eec09941358f4210cc54c8ab303a238047dd8acb020a23bc6b841339566360c53e406380323c0c2f680910082500c03184e107c20f6c1da824b02461d944998931127a21fc5d98b1d0fbe1e8421889a1158a29dc5448ab3032e0bdc1c6854102a22b7c146813482471bb42f681d303c208cc0188841038e36149cd411183da008a048c1110032048c099854d06020f8c1ed8f8301121d74a7e8091019d04ce08881230602006478183e107b6153437b85ed03c23e0c11994fd03de09ac172948b29ed048e00c8f030bda027416e4111a7de00641ed824b1e0617b403183b5008201c45628a35032e1d12038c24b183d010e2a087a107de4bdc2e04019a7de250467f828b1f4e03cc2f685ef03f2010400c80f913fa0b840518f7900e204449fc85af090a010c09188468223092c3b58933126224ec44b8bb3163a39ac3d089a115322b145598a771512150417b9037222604d4727407186064e2414281a5013210f40c0823d05c900664a08cff01e617bc0fc813300320444180833916863e0c15094fd019e01c4048c267030616ac048802680e30c0404c819f0a1e0b9200cccff0dde3e9c07985ed013a15f403892bf22960064a6594a3294104ce07980890c6a3b74088c9411f4e01040a5824b0eca24c449d8bb31cd61e84861401983f208ec67f85ef0086079c7d3814b0266107c00c81ce808718d46c28d1f267613641418014808301049c38043076a0f6c3c780630f1a4fbc1a4831707ee1e844ae87df1afe01945aa80f901e61e844ab867b014a01246e8857f009e11848a5868f1295010e02080a513fa01949f786e1062e1e640ef8cff23ea185406488e911ca010c4118bb3028e360c3d080d106920fbc0dd40e79f06022419c4041a70e010406193ef0dc20c5c09081b901f2039c0fc8cff0bde1e3c50b8c29051603244ab895512b621d4632887f112e39ac2c28111006a0d2409586310e124cec365827b072a452c9fc827082230c0c14281a519a6057c0ab935c81cf03e40618c8b0f32282401a8349076a024c50980e712ae25544ad895d022221d4632887f1cd61f7c1a38f0d071a10cc21881f103ba0a3413887ce83734fbc18b80c325a601920a5d3870f1e33fc18195b301fe082c0a540638dce06e41ed8f030f7e018c16e40419f4e03cc0dc832f008203ec60095890f3212044e042e59b0a4d72170c3e113f10b7e05080e285b701bc67f857b03461e6216cc61d01d21b3216ac7590c6a3f1a0bec2d102f90b4e0e2818685a3079431a86ca85971d6431a817d076108b6792822d0c4a199a116cf250cde19b4116883e858f404c1ea42b58c621c7415a42bd857a1b2a15fc6cb1ede0af60f0806e85771e746cb8612856f187c02742b583d61b2a158c1e104650abe0ba8030855b4dec1d642a982fa08c20e1c1c306c9)) (q (ReplayFast.packedGroup 6 0x29dc0cb8765126624c449e8bbf15f21f7c0758acb0c3e03b41258a89086a0faca9a822b021e05a40858fcf0045043e0ee83bb0865008e01187fb0369042e30f87330fce243c0da8bab08e61b72076c61f0eca24ec7358933187a2efc47b819713421dfc0398a6305de02ac9b184930fe61fec275861281d700fc00b80eb2965027630f868d0eca24c45d9893319020d5456f87410cb9018e085800100c61d944988bb3126630f45df809d1ada043c3d0932507fe0ff446d8c810caa197453780ab0d1a187c1aa87410e3e230410480ed011d043e3b2893117664d3a085c76512622ecc075824b0f4103ae37087090c621b2c0f082d10266258c15f830b26f60eb4615821f0025018e039806280071d4c7bb800280e71b8409983db1916340c10f81f72af5005e37087090c620ad41a882d10d9a07847798f032b12087c112821b002e0afc1508283083e0ce400a80eb2a1a01cc0e741099cd64902083cfb914f504161c88d6d184a2f54078c53b177e03c2065c1d5019603de129826a81e3225c2b28361231503b62358baa816b35b446082c9016a18640ef8446819726fc092821d091216aa062c1f7056102aea06960a81531b9c36686cb12ca520c09f409d833a25d2045cc0f131101068e9821f03ee3c0c748403d8d56027a019c43719ca10ca017caf5002e01b4ac4402791ee2efc46095df16e5006629d8fce802f2bd415e401383b20aa2000c00105120064013801300020c5c1a483f700ee0edc3d0895710d2013435884270c51004e000862d0dce009c18b801900ee00cc02780130a9a3b6c06182ef1422032435886290cb608442408cff1cfd004e013831700260004019804f0c5a1b9c05280190126125c700808b18ca0fbc0908957060e1e7400b93890dfe4dec1ef8d59042e1ac43744027801e009c0208001005e006401e809d15322a24a598acb0d6230ec4998c3d06a634e204ecbe500022ecc58e8d831f162a0c53c862d1c02479453e89ef1c36566a01ec0270082000400c8765126600f461e8a89296634e43588352807b00640178041004e07e40e980010de21e641da803d1df21e4c498893d17662be43ef95db013a07bc13581e91b0636145c985350c5a1b3416882cd05060b3c3a382db0d6216bc07b8a3b1d023f641258b32813b074c11882330332572201ec765126624e4498893d187a2d3c5d98af9163a1f7c5ca837b1b062a0c53c8a7d2ade1a4c78484971a62457489f874f0a8a1c043fb8671088e25ec084402780260104017801900021dfc04e854d0eca24e4498893b169e2be461b8e6b0152268454c8acb007a1a4c0ef90d50c5a3b6c53b82ef07f202ac013865501022e7411640ab81a6041c0a040a9803200043b2893117661bc43d0879d07de1bfc31680170d9a3dbc9bd83df073a02aa04ec6f10eca24cc4988c3d17662c74054809d0c5a1bc43d0879d002e0fbc37f83b507ba4dec1ef81490157356437486b10c0502a63b28931163a2ecc3a68acb132a2a4c5568d6d0f3a005c2a08c59227e096c9bd878f01e61954240808f0ad9027654c80999c022aca047c2f30ac1017e56593250f4101060208019005e297452986930ed624c45d989ba8083000400c802f0026294c5318a5d0d261dac4988bb3163a30a47008a4f26de3ada009c1d3002500be00c80010de2283c6e981fb005e00cc42b86a30c562a243b2893117661e7437f86810cfe171c12c403380021a8c37882811ba6283c00c846326f60c2c3cc8cff04fa0a9c1508d090c060264782843d1c4900be00086f11cf2283c00c8a63005e3ee4528402f80020064231937b0f3233fc2f7856f0aea09f47c980c500bd00060078000804f0fec0858d40802f1e843ce83ef0dfe152a009c1f90dc21e6409a937a800303cc00c80170082000453183171f022a245628069126624ec61e8e6b1a72004c06590c28003010400b802f004e0124052855f0032160c0198349067a0fdc03b82f10abe308447f8d83009a01944ab895b12ba16bc56c817f10d2379c73587df091a013c844903720c61a3c30f8ef500020182019c34907ee01dc1db8f8b0186055c47f895712aa25741e2887502a21f7c05582df20c600ca013c041004e3ee453c4027802e0064020802f00c61d944988bb31b0626ec3ce8a810dfe027451185af15b2410c29080270482023c087875c813b1d944988bb31b0625f449d8e6b206e24f43ef8933187a027417a801312cd018e5e98f8a805f010400b8019019600bc032807711fe0d22017c019002e01043b2893d0fbe24ec7358931176607e4017806303de032c6c180a91445032e0fc8a0904e6452c13240a983f2077c6c286e105a21e640c294fd076a2c9c219816b07de1af401b40638032005c0fc80411fb2092c03180770692030c1db8d830276255c03288691ca62822031c04100c629bc9328a8080c70104125801900c6294c0c78a7880c70064020801703f200bc7ec81ef27b624c45d989bb1b0a1b841688799212a15b2020c0170efe010401e8dc7062d010600b80ed0092032c0208edb13d218d41484041802e006402080ed0092032c2d7813900ee029437080c3024230a417789d512aa087405484e126f60b6c14282d900c62c8c07881050d1e013a082d04b208e03240fd8244815301dc0618c2912ba1f7c49a82ef12ae21a484480c70abe) (q (ReplayFast.packedGroup 6 0x1c0008023010614ec18b800506020f6c01c88c311ca15946d880d11d2e0192011c0070002008c553853b000a0c043708765126624c45df8b1d0ac6118401a8e7915962a647008f75156500d600380010046018a017c53b126624c449d846d177e225c5d987c71cd602542b185bf04b6320421f89e4802f14ec498846d1766005a011c005000e00043b28931176635b40178931176624cc44b830f0f42360c1f78a7b182e057c6e38ca10922289a002c0070002001431b8023006a031c18b8083018601dc614853b05de3a941e28ce712aa0c7c4ea81f5112e16fc8c58449016606cc350881d022d00d601180050c5a001c0008035154e29dc531853b0eca24cc5df8c3d0ac6118409f887103f61ac47138295015100d600380010eca24c45d9934f1ada00be29d87c71b060412011c0050c5a001c000830f195200bc18b80830242030c0648c290a76255c4aa895b10ea225c73585bf1b62131c1a887091b0a04ac011402f800a32a400386e1000200bc5538a77149a14ec3b2893312762efc735856308c204fc73c887103f62b2c345822715322e3425e8612805f00bc002838529f206843458ed2805f001c000876512622ecc9a78d6d0a76005e08287c6800b001c37080010efe001400b802f062e020c02480c31b0614ec341803512a900be0178063954e2b1429d8e9d153100160028317010601240618077185214ec4aa8ce7006b225c30e80e90571001601789a1154e2b1453b8a6300d214ec002819705de24cc06f80d7039a3a6c3be83c908e61fec25087cd1b0d00be3b2893117664d3c78b853b0f8a11b43e34017800e00041878017062e020c09080c3069214ec61483db060625544ad88971cd617046d8815f182e241421280238356255c43a886712aa14ec029856501e202841524017802e092c60f8a88802f001c370800107b6322c1818017154e14ec6e38ddd146a034444894652aca0ec4669819b046e08fa00bc3db000e000400b84c917a64d3c78b87c500bd005e3b28bd312663c6c44b8042800f0004003801701da008c017804d006a0d22017c0ed005d01060d6860a806b0004003801701da00d4020876512622c7408e8f3680830754655403581da18b4370818505a2079438786d12946262c12b8628802f001c0008017004600d403b8317069200bc03f40358002001c00b8023006a00bc02640359fb2092c0008a8914ca1d944988af9247a08740428a8315fa28ec017c6b12bfd008e31686e1002206847c281e1290656248118062800f000401180830092001c017807701da0d241db82f1062e0fdc01a804f0f42187c4ab895512ba219c434880910fe1f7c0559089063214fc5d0403581da04641a4402f80460124003806b009e187c18b80ed06920fdc19e86e100021e844ae87df005e07dc3cc83b51afe0dec03280c501ee1e844ab8c65009e020c0638093025214e45c4858b05fe0bf405f402f80460c5c003806b01da0d241fb87a112b639ac4ab8c650602000404186e11e06562410f8db100de01948fa826906d20814199820f03ca528a003c0230092000404183170dc20484061800700ee0bbc00b8349076e1e840b3895712aa257413d886910fe1f7c16c8e2720ae422478684932b0d005e370810b0dc204cc9bd81d9002e00bc6158287059648aa017d37b075e0a140318798802f1b84099937b01d605e414281e5190d001e011831700e60d240248017009e187c01a80c30242000404180c70f421a0c4ab895512b6257429e853f10ea21fc73587df07d63fa41fc90590456199c4178855000e40941c5827e8047008c07680010efe02744d08aa7158a2a240cb81190ec22b2c499893911ee2efc61e88ab005e3e045318f1520ae0edc18d80d70fe61fec7e78045153100be04e8001154e2b140cb8761127639ac49c8b4f004603b4544811915960c3c02083ef07ea0fcc82c802f0276048c309850b18e100be3709589005e078403686ff0e1e36140ac826b038e08740a0406d8dc256240f0806d01da047c9cd82cf26b900be370802f024a1bfc10e815880830c040208aa7158a065c3b0893d0fbe24ec7358939169e24cc5df88f7159603b4544810f086a04bc3c78db1146a0da406583350f522aca097cac513421b843bf958909c21fec2eb935e824b1b84ac4812f005e07841698d84813b008c0768001183e0fdca7083ff080225f453d812514a21d9408e893315062efc61e80ab0c3e1a343b28931176624cc47b8c8106aa027432a871f011e08247d8412581da0fdc53d83f701da01ac5418d6f127639ac4988bb308020ffc1f790590249050681f8030823f56240f0806d06020b449cd811f108104ee6b7893b1cd64164ac58122825f0c043709589005e07846c281c3030d04963468301061e03b43708c811c761bfc16881232b1200bc03681e127364d7442082cf023d048e10f81f72b26193c405876512662efc0c6868d0d5a128491b8ee724890476370870905a206140ec8b26818b07840fb86e1005e061c6c281c518dd01ae37087090c623744365821903fa00beac4806b018a1d5c01741198dc21c2431888ef0d9601340f08dd103fa5622076c6e1026603b4085c1f703b204d2076c553060e4dec1d683b103b21044142801500de07ac10f82ae81d703141188063843e01ba011c0010efe018c4d08aa7158a) (ReplayFast.packedGroup 6 0x466401e402780120c5c02480270abe013c01680b9022a01dc71b8317017232046b681171cba2bb42ca80c91292253c1048de70fbe0b04327885b05c638b494f81df07de0484032830726a9045e18b80b9018e00ee36b86d90daa35b4640956f0f3a00ec0b0865d0dfe128407e82c7129e14a43ef8ecc81fb46d493c83d50981000600080fc822300040de410f8002091a00dc0010035042e0008f208213000413a410780020572081c0012a6d03de000813081e3000463940ed800224ba075c001027903a6000881681c70004a5740e18002049a06fc001288d036e0008194814f000405340d980023dc206bc0011339030600080c081a7000453a40b9800202e2062c00114c102de0008a328163000455240ab80022b2204fc00115a102060008a9680d70004558406780022b0a02bc001149501560008a86805b000430f80770172031c1a482f11d7e0f0c481895519020b042038655010219744078859005a01543c181370b2a25244a190dd101221f4a81818b016101561e182f10db201141ea89431b7a1f2443e818b2bc100b600080b900ee0d241e180c7005a01143c181370b2a252406982090cf60702022c6d9064100b61e182f101b236f2004c001008a003c033800914ba2f540008ebf159100260008067004e1a343b1893311ee2fdc65d800907822b42004c0010d1a1d8c4988bb312722d3c4998bf711ee187c0048a6100fe35b404f400980021a343b18931176624e45a782c119022c744998c3d11ee03146b6865d005a002455880ab0a8615140358672805b1a343b18931176624e45a782c1190235b4327885b0cba235c49e87df126623dc02a80570796077471686dd1c190026346876312622ecc49c8b4f058232046b6865d101a24f43ef8933187a23dc2af8009079208249b192671b9a0bd48a0829680131a343b18931176624e45a782c1190235b432e880d126630f42af84c11dce02dc00480e3005902de0008a330b061a343b18931176624e45a782c10c3e320432e880d0caa2be449d89330abe035c3a980b10556036c1fe879f016e350206dc00114ea446c03040d78002130447b88c105de0bd40478a75038206a470d84e7091a2002062c68d2ad502fe36b8e3e8167088c3718134815b09ac0f581788157187c46091b305ea0004568899d1562036c980874a81531a343b18931176624e45a782c1126655dc30f88f717ee01fc49e87df015247fc2009579081200ca054c68d013f3aec127407f8db21e0c14c864480d7000430f868d133a0bcc100802d1e2a0c645b88647032606c2033c00f0002019c0358ad1158a2a649ed893311ee2fdc61e83d5007e00045688ac5236a1a644d08a4d040e49e42328519011e5092035c00100ce01ac000807f00ce1aac04f80c10c621c2405086d51c7902864938742813f000403f86ab00ce2a5c9ed893115f223bc4718a75043a377a04ec001150e53740c7408d87fa083203fc00100ce030403f8e3d01071b5431887090d9a1b2c8cc8f4b013d01fe00081950ec601ce498893b1cd62ecc12d879d1ada199483a838880db2c745d985410f3a3074980825b0711019e52d80670d32294a033ca630cca00043b18931176635b449d8e6b14c238ec3d08bfd04b60e242148c40804f000400d800100da000401380459586438452d402780ce1d944998bf7198600043b28939115624cc61e8bbf11ee267454b81730d3202ac1aa804500523f3c01387510c423c540d740678002003c530897514c6294c3b289450d3211c474e8933127224c449d846d0db21b5c5fe874f0ea614fc29e8bbf169e2ecc57c8e6b0c7615ac83a8193111e13040338a5d0cba28dc4ed88ef149d01b60ae8a5480d7438456140639da606dc784405982ea2dac099403980721d82029cbab26be0a6c0884039801624ca01ac6991515004e11981e5002500ae34e80a4804700bc3b04019805e1d9200bc1d504d60046126823102f60052003c53b1ea900060078000800b0c041b3808c8003000400380050022005c0418317003201240158d8300460d22015c62d0a761b844ab895510ce225c2b185bf08c2131c32d86b10685008e31686e10f3a1e8437f83ef004600aa00cc53b062e01dc063805300320d240268d8305e223bc4aa82b7118100661c28307003225544ad8109006900661c2853b1ada096c3d080351116239c83a86150c2600ec21582c900b200644618235007100d65df8b1f0069014e29d8b35118623245df8bb31672239c6b6825b20ea185481b87c702c2187c347820916e5005e0088005000e1b84000876512662efc00b8aa70a76158c23080630c5a196c09f86b112ca52cc1a180a912221cbc1cb819e806b2efc29d856308d646cc49f80f0802f0004008876512622ecc00280070dc2005c31687a10f3a0fbc37f8023005600bc083402b860e040c15640238c5a1ba435880a8802f1d944988bb30f3a096c3d0893b1cd624cc44b8c3d1ada360c00b8a55153e41d46e3861500560e240ee8429184a2034346861f00461d4c058831a8047170416b8ade8023014c008862d000e000401180830a760c5c01a83490342360c7c28955098e2e3a029c0230092001c0008023010614ec18b830f006a0d246c185d112ae25544ad805310ce225c73585650ac63f3c8c585bf1b6211ac05685070996038440a88b8806b)))) (q (q (ReplayFast.packedGroup 6 0x6600c802d00ae019c06d919f126624e44988bbf169e00d40408bb3013e042406e809f176635b40588081163a04e402a833d00720134071806b014e00a460e825b017900e6004833d013e04e40344035805a019c00c8057233e24c45d9809f01ba002407c805506060da44db4031954235b401a402d803204e402a80c1014600c401d8e3f00721b540168aa68077006405180c100aa1d844998bf7005e002400c80370076030402a830324460ed4762956507562f3c669843d163100ee00480a3017627f2018c019014600c43b0893311ee2efc5fb8939181224ec73580ef02722b1401d8a4c8063002402a80f903a600fca01810d22960164018403f80120884111806f00b2069201dc0bf13422a9c07691e317fa4a5402284a10fca011c32081ff0e663a6a01ac3d1049d00660048019013e019c1b9813900aa020434c8ed307de03c41fe8f730836010200cc00900760dcc09c8055060600645628a990d322ff401c83b523be2a9a00cc03b007e01cc00c803480e700ec01f80c10272015471f80390daa00b60168106807f00241b980550606477c1da9222807314ec01c403b8076019c04f80810d3200fc0788ed2807f002404093db12722d3c34c809f0272015419e803f00d3010406580aa806b00d454f403f80120dcc3558f7318be03340b2403b82720414079803b158a2a64034869912662ff401f83d100e500ee060805501c2249401d876481c300243b089311766015402c830303b202ec6818905184e0fbc61584250f3e05e40e486ff01c103ce004837300aa0c0c07980fd23bd04160048055020a045c3b0893312722efc5a78115158a23bc48c80cb04ed045e004837300aa0c0c34589251ee608e40668d8e822b23bc49280ee820f24943b0893311ee32ec4988bb312722d3c5fb8a9f1516241c55091e3104e35b403d888e820b002407989fd01fb02cc93640e18d92079436080e1057d03be05d800900aa016461383ef1da503ae5538a9f01522a82074c26d001100e674d8025007103867d0800881bf002418086ab04724eec62f84231b1e072471280cd25b501c600493bb18be01c42118f3080ff1b2c36681e103d614d4a0a407782aa0022039c06311ee32ec5fb8bbf15962b1453b85d7154e187c03f84930ad654c408d4055801e0152038c0090472317c59594fc80ab01dc039807100aa019c04086990ec624c45d98d83013d03660608e8f13b901c6038807300ed0216526869f153101ce35180b504c627cc0424071801e01c4051938300e2028c3b1807300ed01c603b800f11de01c401f40b5801218ac6a54077801e01da04ed40f001101e601c8a2680ef01e402a8077013e02ac04680571f6e465203cd56100ee030403c408d9952002203cc765126624c45fb8bb30f021e7436a86ff00f1008e0588023013d00460088a930d3e291a03bc0770156015404f80670d1a40ea03bc07726ca135c49988f717ee32ecae19493270624cc5fb87810db224ec7358931176624e45a79607190213143c04077848601dc4928eb480ef2a0c4be8a8901522a02031c30f001101360ea89e8808301ac055808100c605ba004c00f00110076208801c80231a543498a3c8013010400d8041062e02e403b800900221a8c31586650c6e283c08a80c1198603ac4a4894f0dfe21a43ef808d018632c484e8b0b07cd00ee4998bf7005f00f43c040118022006c05a8011005e00ec0268765126624c449d8bb3163a39ac04e80df01560414ab7809501c2016406c40e181e2038206cc1d50aa602b406c402f8022006c01780b5813e4384531402f802200bc01d809d01561d94499893117662c7449d8e6b2ade02541c281050182002402c81bf01d102566408bbf00d6038c0538c291e1637fc3ce80950cd202d2074c76512622ecc1c2810501b2037607887a081b30c1c2a98017002a036420883ac813b1d9449d8e6b12622ecc4998bf7177e002431b8945100a11b43c29075053a3b0452e92952ade193c470880b09da3a242b1856b03be491201dc10714a900be3b2893317ee00ec06e802f2a66027206ecebf016100460048041017201dc18b804f01ba03240268349018203a40618027012601dc05c80af014a1c343878497025a384400840e9844e080a06ec31701ba023c1a440dda17602e2062c0c100c10286110806e8083002406080a114c6010470440a18eca24cc5fb80a11986027a050c76512622ecc06080610011023e35886df13a20a0418540618f3a010637f80ae807754cc062402b8442088c0374027860e15346554009801e0024024802700760c5c03b86650d1602e4471802b043a03bc10180c2807b1b54016401181e60c1c059805901d2471c1d6806f034e004401881e503d6010201dc04f0d1e0292013c0c1001202e408a831700ee01240638027012600ec71b804f0126030418b80b90f3a1e846c186ff07de04841a48307007a397457680c901de25246b5836518ca35ca01ec6d501b900ee30f803b12ae25544ae8de717ee1f7cad580fd06f619741ff870304524c9a01dc61f190235b4614825b0076195472e8aed0b2a25241008de700c2126c3a5808f0a8a3eba013c00900ee00f44aa8026807b3afc05c402780120304013831700ee01246c18349017200b436a8e5d01921aac47788e301860874101402d8e1218c44b186cb0142) (ReplayFast.packedGroup 6 0x6c2a68011002a002403281df018200a40258f830112033c0bb8d85006e38c471783b5013a243200ac001001201940ef8011062e006c04280868013000400880290012006c01c80cb00ce01dc27e8061021e220c03f400980020044004801a802300040018349216e0c5a003cde90f39001600080c6800702e4000c00f000e001400080410005001e04680019b8e000c0008a2d0d322892002c003002202344928003801e000c0008015002e001400e80f6800b005c00380050005005e00a80170ece24c45d980d31852027a00bc0150006001c055809f0eca24c45d9956f127639ac58e8933002e02c404a809e800f001c00a800300020154047801f01ca02ac02a808f00ae034c11380010dbe04440fd80e9014d007e00a80550006023c02b80ab013e000405b80d7002e01ac081876b0f6624c2002c0050c561a8c38481cb10e2062433f40158006005431586a3011a00fa00ec0550052342200bc0f500a9005600e8015002e1d8c4998bbf0116157c5fb9295000228d43b1893d0fbe24cc5df80030c6e50cc0ef8e3f09da078c470401d802a005c3b18933177e022c4988bb317ee4a5407787850f02007c6408d6d228a0a74ab7864f09da128200bc0150ec6000c4998bf7177e000402a802901ea156400b8785076a31ec06640178dbe18b41918059008e005c135817909e6018200ac01500061d8c4988bb300aa00d400f8001018202bc37f879d146a2acc6bb8a98802b000c3b189311766015400a8aa701ea4d3a00ac0030dbe02343b189311766000402a8027018a02ec0a181fb0ad203a40344003800600043b1893b1cd6042a001c00f0005001e00580548007000c3b1893317ee001a005c029064d001e02a80c1005d000e007800b0006135c4998939126223dc5a78bb3197600542e68bfd053a001c5538031153d0056001800101de29345628f971469002e02a800309ae24c4005800d003e000c00084d7126623dc65d893b1cd624c45d9889700aa17345fe8d0b076a010c562861f029d003601481d30166016403080a32aca036a005c0030016000c00080e500aa00a42e68bfd0daa0ed406c9501179e5594039400b81820154004854d0052012c7c18163019e05c40bb8b6b1b0a00dc3a1816d0a2e0902004c54d005202cc02c8061120a028c00b82850141001e29d8055070a1d845fe8e9b12660f441e78025177e2fdc44b82490f0213b402d858f117220c46d74003801e00240018761126623dc65d824301d6002c0008761126623dc65d889717ee2efc02a8385000e09243c28079252a0f3c2b1878101aa13b4010805b0b1e003445c883100f9002e12180090002000c3b0893311ee32ec075893b1cd624c458e8bf7177e03bc5da8ac5159628d45598d7d23c63f3c74e8b8500a1000e2c180090486000c00a8763126624e447b8bbf17ee225c5a78cbb01d614ec3c28781053a002c1249145252a035427688e1012e146474e92390c7211ac0f988a105f2127c3388a70802b000c004824300aa00a40118761126623dc5df8bf7197603ac124878501a20ed4016400380aa00241218001005201643b08933126224f447b8bbf17ee2be43ef8cbb002a03845538ac5159628d453b91e30c3e54c494a8bfd03be14642c483b50006218c1d683f907de00ca00ac1d50052008c00e8553015a0052009c1d30052008c05a802d01b2004c01d80891eae01bc23d8f950c15002671f800f00c61d8c498805f0012007e556806d15950026031876312722d3c4988b1d00be24cc47b8cbb112e2fdc2af8243000202445598ac5146a150436c86d70c3e007c5c38ecf100e247402e9579008a1464004865d113611d424b82c28123090c0548aab0a821a2202fc763126623dc65d893117660154042805f00aa02143b18243000202446fc8a34812324c45d980a91e2d02162a6802900463b6c025863501b20d7c044839a80c7074c02a800100520214059805900c201bc1d6803b04424cc2015c0990056074c0484053817e3bc2000c00f000100260318052800b001400440438086002206dc0e70011036616a8008819b0a4c00440cba806002205fc0cd001102f675c8008816b47d400440a7866e0022044c0890011028e6818008813b53540044099834a0022042d5b300110206961800880ff4b44004407381fe0022034d4190011019e9fc800880c349b4004404da3f6002201dc0fb001100e607c8008805b0cd4004402986060022011c367001100661b980088003002401680550606006401480570072000401d80aa8003002434a802300020204035876b1b563802016c00900aa0c0c00c8029005a00ee31586a3007d00b6004803b153201541818019005202143b18933149a268409c8acb005a29dc0898ab3009a002c0008aa6809b002401d89a115962a6402a8303003200a40428763149a00b453b811315661b7c5fe83b5008f00240ea80c1060618b402c832300fe094413586c702f100b6004803b15962a6402a8303003200a4042876312622c7414f86f3008e11dc04c802c808f00241b4805506062a9c5fe83b5066a034408082148077002400c8055060600a401d8011008318ac345803f816a1b7c06c403b803203043b189311766018201ac035001100e6004801900aa00d60ec8eb8805b002414f814513fa088c23c402980120dcc109848f0139)) (q (ReplayFast.packedGroup 3 0x1bfc7e540078002013c0068005011e03240528697062e009c061800914221bfc3a880068027004c002800d03a602f2006c001062e0d240068e9f12aa2fdc6058002801b001437f8009818202ba002c0010012003402780010092000418b800100060014049854100ea0efc03d801507fe1c0cab784051d52256c1e78153204d00560018541077e01d400a8e5911a2239c4aa8e0124820b2430940158006001436c84c5094209bc472400d801a004e000801a801b00440068001062e00440048093002a01940e98ded0186008c04080b30142074c05980610025005601c805900550026000800900ca0c5c04d80010006) (q (ReplayFast.packedGroup 2 0x19400280090182020c99e4009800600041a4800700ca00245ed80c280130014011807101bd001e007800700160012003c00100060d240608007062e0014041904c800f000c0008019062e0014060801100a6013409083b5007a32fa002c00f0002006c00080050026013c003809300020c5c05280091c02) (ReplayFast.packedGroup 1 0x801b001e0004001800700ca00240ef80c1000a00f40c840098002000c1a48317000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h47 h48 h58 h59 h61 h64 h81 h100 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3386,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3995,Z854,Z854⟩,(R u32 Z1544 32),Z2422⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3593,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4083,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1736,(R Z2642 u123 123)⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,(R u121 Z1246 121),(R u70 Z1951 70),Z2823⟩,⟨⟨(R Z628 u69 69),(R Z3915 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1426 u96 96),(R Z2169 u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3433,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z4017,Z902,Z902⟩,(R Z1583 u96 96),(R u57 Z2496 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3645,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z4117,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,(R Z2673 u56 56)⟩,⟨⟨Z506,Z3830,Z506,Z506⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z2002 71),(R u117 Z2846 117)⟩,⟨⟨(R u70 Z674 70),Z3937,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1462,Z2214,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨(R Z950 u81 81),Z4038,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u1 Z1650 1),Z2560⟩,⟨⟨(R u65 Z402 65),Z3701,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),Z4150,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1823 u44 44),(R u117 Z2736 117)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3868,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1336,(R u57 Z2076 57),(R u120 Z2903 120)⟩,⟨⟨(R u71 Z721 71),(R Z3955 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,(R (R (R Z2299 u46 46) u47 47) u61 61),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3548,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z4061,Z986,Z986⟩,Z1693,(R Z2592 u122 122)⟩,⟨⟨Z442,Z3739,Z442,Z442⟩,(R u32 Z1174 32),Z1905,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z590,Z3896,Z590,Z590⟩,(R Z1372 u123 123),Z2126,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z766,Z3977,Z766,Z766⟩,Z1525,(R Z2328 u125 125),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3408,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z4001,Z863,Z863⟩,Z1552,(R Z2429 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3614,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4089,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1744,(R Z2646 u123 123)⟩,⟨⟨Z478,Z3791,Z478,Z478⟩,(R u121 Z1258 121),(R u7 Z1965 7),(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u6 Z635 6),Z3919,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,(R (R Z2192 u44 44) u47 47),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3439,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z909,Z4022,Z909,Z909⟩,(R u32 Z1590 32),(R Z2511 u53 53)⟩,⟨⟨Z368,Z3654,Z368,Z368⟩,⟨(R u70 Z1097 70),Z4123,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1789,(R u120 Z2678 120)⟩,⟨⟨Z513,Z3839,Z513,Z513⟩,Z1303,Z2011,(R u120 Z2886 120)⟩,⟨⟨Z682,Z3941,Z682,Z682⟩,Z1471,(R Z2221 u123 123),Z3246⟩⟩,⟨⟨⟨Z164,Z3509,Z164,Z164⟩,⟨Z955,Z4045,Z955,Z955⟩,(R u1 Z1659 1),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z409 65),Z3712,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1857,(R u117 Z2745 117)⟩,⟨⟨Z556,Z3876,Z556,Z556⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2083 57),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z729 71),Z3959,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1492 32),Z2303,Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3566,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4066,Z992,Z992⟩,Z1699,Z2606⟩,⟨⟨Z448,Z3760,Z448,Z448⟩,(R u120 Z1202 120),(R u6 Z1918 6),(R u117 Z2785 117)⟩,⟨⟨(R Z602 u5 5),Z3901,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,(R (R Z2142 u46 46) u58 58),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),Z3981,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),Z2363,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4009,Z884,Z884⟩,Z1572,(R Z2433 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3619,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),(R Z4106 u100 100),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,Z2651⟩,⟨⟨Z490,Z3811,Z490,Z490⟩,Z1274,(R u7 Z1977 7),(R u120 Z2837 120)⟩,⟨⟨(R u6 Z647 6),Z3925,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1452 u61 61),(R (R Z2196 u47 47) u59 59),Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3446,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4029,Z921,Z921⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u1 Z377 1),Z3661,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1103 70),Z4130,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1797 u100 100),(R u120 Z2686 120)⟩,⟨⟨Z522,Z3858,Z522,Z522⟩,Z1312,(R Z2034 u56 56),(R u120 Z2891 120)⟩,⟨⟨(R u7 Z694 7),Z3945,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1479 u125 125),Z2259,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3517,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z973 u28 28),Z4049,(R Z973 u28 28),(R Z973 u28 28)⟩,(R u65 Z1675 65),Z2573⟩,⟨⟨Z421,Z3718,Z421,Z421⟩,⟨(R u71 Z1150 71),Z4167,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1883,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,Z1350,(R u121 Z2098 121),(R u57 Z2927 57)⟩,⟨⟨Z739,Z3965,Z739,Z739⟩,(R u32 Z1497 32),Z2309,Z3325⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3572,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z4071,Z999,Z999⟩,Z1707,(R Z2618 u59 59)⟩,⟨⟨Z454,Z3764,Z454,Z454⟩,(R u57 Z1223 57),(R u70 Z1938 70),(R u120 Z2790 120)⟩,⟨⟨Z612,Z3905,Z612,Z612⟩,Z1411,Z2156,Z3097⟩,⟨⟨(R u1 Z804 1),Z3985,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1535 32),(R Z2376 u112 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z894 u81 81),Z4013,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1578,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3632,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4112 u100 100),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1757,Z2661⟩,⟨⟨Z500,Z3821,Z500,Z500⟩,(R (R Z1291 u28 28) u58 58),(R u71 Z1994 71),(R u120 Z2841 120)⟩,⟨⟨(R u70 Z667 70),Z3933,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,Z2201,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3489,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z933,Z4033,Z933,Z933⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2547⟩,⟨⟨(R u1 Z385 1),Z3670,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1806,(R u117 Z2729 117)⟩,⟨⟨Z527,Z3862,Z527,Z527⟩,(R Z1320 u122 122),(R u57 Z2067 57),(R u120 Z2897 120)⟩,⟨⟨(R Z709 u47 47),Z3949,(R Z709 u47 47),(R Z709 u47 47)⟩,(R u32 Z1483 32),(R (R Z2274 u100 100) u112 112),Z3291⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3524,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4054,Z978,Z978⟩,(R u65 Z1682 65),Z2586⟩,⟨⟨Z433,Z3724,Z433,Z433⟩,(R u71 Z1156 71),(R u117 Z1890 117),Z2771⟩,⟨⟨Z577,Z3884,Z577,Z577⟩,Z1360,(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R u32 Z751 32),Z3973,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1513,(R Z2323 u125 125),Z3333⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3578,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,(R Z4078 u100 100),Z1003,Z1003⟩,Z1718,Z2626⟩,⟨⟨Z463,Z3778,Z463,Z463⟩,(R u57 Z1231 57),(R u70 Z1946 70),(R u120 Z2794 120)⟩,⟨⟨Z619,Z3909,Z619,Z619⟩,Z1421,Z2165,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z814,(R Z3991 u100 100),Z814,Z814⟩,(R u32 Z1539 32),(R Z2381 u112 112),Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z3996,Z856,Z856⟩,Z1547,Z2424⟩,⟨⟨(R u71 Z301 71),Z3596,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u117 Z1034 117),Z4084,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R Z1741 u100 100),Z2643⟩,⟨⟨Z473,Z3786,Z473,Z473⟩,(R u121 Z1249 121),Z1952,Z2824⟩,⟨⟨(R Z630 u69 69),(R Z3916 u100 100),(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1427 u96 96),Z2170,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3434,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z4018,Z903,Z903⟩,(R Z1584 u96 96),(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3651,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z4120,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,(R u120 Z2674 120)⟩,⟨⟨Z507,Z3833,Z507,Z507⟩,Z1296,(R u71 Z2003 71),(R u117 Z2847 117)⟩,⟨⟨(R u70 Z676 70),Z3938,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1465,(R Z2217 u123 123),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨Z951,Z4039,Z951,Z951⟩,(R u1 Z1653 1),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z403 65),Z3707,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1824 u44 44),(R u117 Z2738 117)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3873,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1339,(R u57 Z2078 57),(R u120 Z2906 120)⟩,⟨⟨(R u71 Z723 71),(R Z3956 u100 100),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3550,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z4062,Z987,Z987⟩,Z1695,(R Z2593 u122 122)⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,(R Z1186 u56 56),(R u6 Z1909 6),(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z596,Z3897,Z596,Z596⟩,(R Z1373 u123 123),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3978,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1526,Z2360,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z4002,Z866,Z866⟩,Z1553,(R Z2430 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3615,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,(R Z4102 u100 100),Z1057,Z1057⟩,(R Z1745 u100 100),Z2647⟩,⟨⟨Z480,Z3792,Z480,Z480⟩,(R u121 Z1261 121),(R u7 Z1968 7),(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u6 Z638 6),Z3920,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1449,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3198⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3441,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z4023,Z913,Z913⟩,(R u32 Z1595 32),(R u121 Z2516 121)⟩,⟨⟨(R u1 Z370 1),Z3656,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1794 u100 100),(R u120 Z2680 120)⟩,⟨⟨Z516,Z3840,Z516,Z516⟩,Z1306,(R u48 Z2013 48),(R u120 Z2887 120)⟩,⟨⟨Z686,Z3942,Z686,Z686⟩,(R Z1476 u125 125),(R Z2222 u123 123),Z3247⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3510,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z957,Z4046,Z957,Z957⟩,Z1661,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z411 65),Z3713,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z4157,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1875 u5 5) u53 53),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z557,Z3877,Z557,Z557⟩,(R (R Z1346 u28 28) u59 59),Z2086,(R u120 Z2910 120)⟩,⟨⟨(R u71 Z730 71),Z3960,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1493 32),Z2304,Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3568,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z993,Z4067,Z993,Z993⟩,Z1701,Z2613⟩,⟨⟨Z450,Z3761,Z450,Z450⟩,(R Z1210 u96 96),(R u6 Z1921 6),(R u117 Z2786 117)⟩,⟨⟨Z607,Z3902,Z607,Z607⟩,Z1405,(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u1 Z798 1),Z3982,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1531 u96 96),Z2365,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z4010,Z886,Z886⟩,Z1573,(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3620,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),(R Z4107 u100 100),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2655⟩,⟨⟨Z493,Z3816,Z493,Z493⟩,Z1275,(R u71 Z1988 71),(R u120 Z2838 120)⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),Z2197,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3462,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z4030,Z924,Z924⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z379 1),Z3663,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1105,Z4131,Z1105,Z1105⟩,Z1800,Z2688⟩,⟨⟨Z524,Z3859,Z524,Z524⟩,(R Z1317 u122 122),(R u120 Z2040 120),(R u120 Z2892 120)⟩,⟨⟨(R u7 Z697 7),Z3946,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),Z2265,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3519,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z975 u28 28),(R Z4051 u100 100),(R Z975 u28 28),(R Z975 u28 28)⟩,(R u65 Z1676 65),Z2577⟩,⟨⟨Z424,Z3719,Z424,Z424⟩,(R u71 Z1152 71),(R u117 Z1884 117),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z574,Z3881,Z574,Z574⟩,Z1351,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u32 Z745 32),Z3966,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1499,Z2311,Z3327⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3574,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z4074,Z1000,Z1000⟩,Z1710,(R Z2619 u59 59)⟩,⟨⟨Z457,Z3773,Z457,Z457⟩,(R u57 Z1225 57),(R u70 Z1940 70),(R u120 Z2791 120)⟩,⟨⟨Z613,Z3906,Z613,Z613⟩,Z1415,Z2158,Z3098⟩,⟨⟨(R u1 Z806 1),Z3986,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1536 32),(R Z2377 u112 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3425,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z896 u81 81),Z4014,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1579,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3635,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),Z4113,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2662⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,(R (R Z1292 u28 28) u58 58),(R u71 Z1997 71),(R u117 Z2843 117)⟩,⟨⟨(R u70 Z668 70),Z3934,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2203,Z3211⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4034,Z942,Z942⟩,Z1640,Z2548⟩,⟨⟨Z391,Z3689,Z391,Z391⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1811,(R u117 Z2730 117)⟩,⟨⟨Z528,Z3863,Z528,Z528⟩,(R Z1321 u122 122),(R u57 Z2070 57),(R u120 Z2899 120)⟩,⟨⟨(R u71 Z714 71),Z3950,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1484 32),(R (R Z2275 u100 100) u112 112),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3545,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z4056,Z979,Z979⟩,(R u65 Z1684 65),(R Z2588 u122 122)⟩,⟨⟨Z434,Z3733,Z434,Z434⟩,Z1158,(R u117 Z1892 117),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z578,Z3885,Z578,Z578⟩,Z1365,(R u121 Z2107 121),(R u121 Z2944 121)⟩,⟨⟨(R u48 Z752 48),Z3974,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1514,(R Z2325 u125 125),Z3335⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3579,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4079,Z1004,Z1004⟩,Z1724,Z2632⟩,⟨⟨Z466,Z3780,Z466,Z466⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2796⟩,⟨⟨Z622,Z3910,Z622,Z622⟩,(R Z1422 u96 96),(R Z2166 u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z845,(R Z3992 u100 100),Z845,Z845⟩,(R u32 Z1540 32),Z2419,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z3997,Z858,Z858⟩,Z1549,Z2425⟩,⟨⟨(R u71 Z302 71),Z3610,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u117 Z1039 117),Z4087,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R Z1742 u100 100),(R Z2644 u123 123)⟩,⟨⟨Z474,Z3787,Z474,Z474⟩,(R u121 Z1252 121),Z1958,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R Z631 u69 69),Z3917,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,Z2185,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3436,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,(R Z4020 u100 100),Z905,Z905⟩,(R Z1585 u96 96),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3652,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z4121,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1784,Z2675⟩,⟨⟨Z510,Z3835,Z510,Z510⟩,Z1297,(R u71 Z2004 71),Z2849⟩,⟨⟨(R u70 Z677 70),Z3939,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1466,(R Z2219 u123 123),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩⟩,⟨⟨⟨Z162,Z3506,Z162,Z162⟩,⟨Z952,Z4041,Z952,Z952⟩,(R u1 Z1655 1),(R Z2563 u58 58)⟩,⟨⟨(R u65 Z405 65),Z3708,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4152,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1825 u44 44),(R u117 Z2739 117)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3874,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1343 u28 28),(R u57 Z2080 57),(R u120 Z2907 120)⟩,⟨⟨(R u71 Z726 71),Z3957,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R (R Z2301 u46 46) u61 61),Z3318⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3563,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z4063,Z988,Z988⟩,Z1696,Z2594⟩,⟨⟨Z446,Z3758,Z446,Z446⟩,(R u120 Z1193 120),(R u6 Z1912 6),(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z599,Z3898,Z599,Z599⟩,(R Z1374 u123 123),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3979,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1528 u96 96),Z2361,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z4003,Z868,Z868⟩,Z1560,(R Z2431 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3616,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),(R Z4103 u100 100),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1746,Z2649⟩,⟨⟨Z481,Z3799,Z481,Z481⟩,(R Z1263 u81 81),(R u7 Z1971 7),(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u6 Z641 6),Z3921,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1450 u61 61),(R (R Z2194 u44 44) u59 59),Z3199⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z4025,Z916,Z916⟩,(R u32 Z1601 32),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u1 Z373 1),Z3658,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1795 u100 100),Z2682⟩,⟨⟨Z519,Z3841,Z519,Z519⟩,Z1307,(R u48 Z2016 48),(R u120 Z2889 120)⟩,⟨⟨(R u7 Z688 7),Z3943,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1477 u125 125),Z2252,Z3257⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3512,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z958,Z4047,Z958,Z958⟩,(R u65 Z1670 65),Z2568⟩,⟨⟨(R u65 Z412 65),Z3715,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1146 71),Z4165,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1876 u5 5) u53 53),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z560,Z3878,Z560,Z560⟩,(R (R Z1347 u28 28) u59 59),(R u121 Z2093 121),(R u120 Z2911 120)⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1494 32),Z2306,Z3323⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3569,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z997,Z4068,Z997,Z997⟩,Z1704,(R Z2615 u59 59)⟩,⟨⟨Z451,Z3762,Z451,Z451⟩,Z1216,(R u6 Z1924 6),(R u117 Z2787 117)⟩,⟨⟨Z609,Z3903,Z609,Z609⟩,Z1409,Z2145,Z3095⟩,⟨⟨(R u1 Z800 1),Z3983,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1533 u96 96),Z2372,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z4011,Z889,Z889⟩,Z1575,(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3623,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),(R Z4110 u100 100),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,Z2656⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,Z1277,(R u71 Z1991 71),(R u120 Z2839 120)⟩,⟨⟨(R u70 Z661 70),Z3927,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1454 u61 61),Z2198,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3477,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z929,Z4031,Z929,Z929⟩,(R (R u32 Z1611 32) u64 64),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u1 Z382 1),Z3665,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,Z1803,(R u120 Z2691 120)⟩,⟨⟨Z525,Z3860,Z525,Z525⟩,(R Z1318 u122 122),(R (R Z2059 u100 100) u112 112),(R u120 Z2894 120)⟩,⟨⟨(R u7 Z700 7),Z3947,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,(R (R Z2270 u100 100) u112 112),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3521,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u28 28),Z4052,(R Z976 u28 28),(R Z976 u28 28)⟩,(R u65 Z1679 65),Z2579⟩,⟨⟨Z425,Z3721,Z425,Z425⟩,(R u71 Z1153 71),(R u117 Z1886 117),Z2753⟩,⟨⟨Z575,Z3882,Z575,Z575⟩,Z1353,(R u121 Z2102 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u48 Z746 48),Z3967,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1500,Z2313,Z3328⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3575,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z4075,Z1001,Z1001⟩,Z1715,Z2623⟩,⟨⟨Z459,Z3775,Z459,Z459⟩,(R u57 Z1226 57),(R u70 Z1941 70),(R u120 Z2792 120)⟩,⟨⟨Z616,Z3907,Z616,Z616⟩,Z1416,Z2161,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u1 Z808 1),Z3987,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1537 32),(R Z2378 u112 112),Z3376⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z898,Z4015,Z898,Z898⟩,(R Z1581 u96 96),Z2488⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3641,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4114,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2663⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,(R (R Z1293 u28 28) u58 58),(R u71 Z1999 71),(R u117 Z2844 117)⟩,⟨⟨(R u70 Z670 70),Z3935,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1459,Z2205,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3498,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u81 81),(R Z4036 u100 100),(R Z945 u81 81),(R Z945 u81 81)⟩,(R u1 Z1644 1),Z2551⟩,⟨⟨(R u65 Z396 65),Z3690,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1812,(R u117 Z2732 117)⟩,⟨⟨Z529,Z3864,Z529,Z529⟩,Z1322,(R u57 Z2072 57),(R u120 Z2900 120)⟩,⟨⟨(R u71 Z717 71),Z3951,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1485 32),Z2276,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3546,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z4057,Z981,Z981⟩,(R u65 Z1685 65),(R Z2589 u122 122)⟩,⟨⟨Z437,Z3735,Z437,Z437⟩,Z1163,(R u117 Z1895 117),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,(R Z1370 u123 123),(R u121 Z2109 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3975,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1516,(R Z2326 u125 125),Z3337⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3589,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1006,Z4080,Z1006,Z1006⟩,Z1725,Z2636⟩,⟨⟨Z468,Z3782,Z468,Z468⟩,(R u57 Z1234 57),(R u70 Z1949 70),Z2797⟩,⟨⟨Z625,Z3911,Z625,Z625⟩,(R Z1423 u96 96),(R Z2167 u122 122),(R Z3104 u122 122)⟩,⟨⟨Z847,Z3993,Z847,Z847⟩,(R u32 Z1541 32),Z2420,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3405,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z860,Z3998,Z860,Z860⟩,Z1550,Z2427⟩,⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1045 117),Z4088,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R Z1743 u100 100),(R Z2645 u123 123)⟩,⟨⟨Z477,Z3789,Z477,Z477⟩,(R u121 Z1255 121),(R u7 Z1962 7),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z633,Z3918,Z633,Z633⟩,Z1434,(R (R (R Z2191 u44 44) u47 47) u59 59),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3437,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z4021,Z907,Z907⟩,(R u32 Z1589 32),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3653,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z4122,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1786,Z2677⟩,⟨⟨Z512,Z3837,Z512,Z512⟩,Z1298,Z2005,Z2850⟩,⟨⟨(R u70 Z679 70),Z3940,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,(R Z2220 u123 123),Z3245⟩⟩,⟨⟨⟨Z163,Z3508,Z163,Z163⟩,⟨Z954,Z4042,Z954,Z954⟩,(R u1 Z1656 1),(R Z2565 u58 58)⟩,⟨⟨(R u65 Z408 65),Z3710,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z4155,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R u117 Z2742 117)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3875,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2081 57),(R u120 Z2908 120)⟩,⟨⟨(R u71 Z727 71),Z3958,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R (R Z2302 u47 47) u61 61),Z3319⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3564,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z990,(R Z4065 u100 100),Z990,Z990⟩,Z1698,Z2600⟩,⟨⟨Z447,Z3759,Z447,Z447⟩,(R u120 Z1196 120),(R u6 Z1915 6),(R u117 Z2784 117)⟩,⟨⟨(R Z601 u5 5),Z3900,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1403,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3980,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R Z1529 u96 96),Z2362,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3415,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z882,Z4004,Z882,Z882⟩,Z1571,(R Z2432 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3618,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1063 6),(R Z4104 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1748,Z2650⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,Z1269,(R u7 Z1974 7),(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u6 Z644 6),Z3922,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1451 u61 61),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3200⟩⟩,⟨⟨⟨Z88,Z3445,Z88,Z88⟩,⟨Z919,Z4026,Z919,Z919⟩,(R u32 (R Z1608 u28 28) 32),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z376 1),Z3660,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1102 70),Z4129,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1796 u100 100),(R u120 Z2684 120)⟩,⟨⟨Z521,Z3854,Z521,Z521⟩,Z1309,(R u48 Z2022 48),(R u120 Z2890 120)⟩,⟨⟨(R u7 Z691 7),Z3944,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),Z2253,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3515,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z4048,Z964,Z964⟩,(R u65 Z1673 65),Z2570⟩,⟨⟨Z417,Z3716,Z417,Z417⟩,⟨(R u71 Z1148 71),Z4166,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u117 Z1881 117),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z562,Z3879,Z562,Z562⟩,Z1349,(R u121 Z2096 121),(R u57 Z2926 57)⟩,⟨⟨Z735,Z3962,Z735,Z735⟩,(R u32 Z1496 32),Z2307,Z3324⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3570,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z4070,Z998,Z998⟩,Z1705,(R Z2616 u59 59)⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,(R u57 Z1220 57),(R u70 Z1935 70),(R u117 Z2788 117)⟩,⟨⟨Z610,Z3904,Z610,Z610⟩,Z1410,Z2154,Z3096⟩,⟨⟨(R u1 Z802 1),Z3984,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2374,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z892 u81 81),Z4012,(R Z892 u81 81),(R Z892 u81 81)⟩,Z1576,(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64)⟩,⟨⟨Z315,Z3629,Z315,Z315⟩,⟨(R u6 Z1073 6),(R Z4111 u100 100),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,Z2657⟩,⟨⟨Z496,Z3818,Z496,Z496⟩,Z1286,(R u71 Z1993 71),(R u120 Z2840 120)⟩,⟨⟨(R u70 Z664 70),Z3928,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1455,Z2200,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3488,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z931,Z4032,Z931,Z931⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2541⟩,⟨⟨(R u1 Z383 1),Z3666,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),Z4134,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1805,(R Z2697 u100 100)⟩,⟨⟨Z526,Z3861,Z526,Z526⟩,(R Z1319 u122 122),Z2064,(R u120 Z2896 120)⟩,⟨⟨(R u7 Z703 7),Z3948,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1482 32),(R (R Z2271 u100 100) u112 112),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3522,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u28 28),Z4053,(R Z977 u28 28),(R Z977 u28 28)⟩,(R u65 Z1681 65),Z2583⟩,⟨⟨Z431,Z3722,Z431,Z431⟩,(R u71 Z1155 71),Z1889,Z2770⟩,⟨⟨Z576,Z3883,Z576,Z576⟩,Z1354,(R u121 Z2104 121),(R u121 Z2942 121)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3968,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1512,Z2317,Z3331⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3577,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,Z4076,Z1002,Z1002⟩,Z1716,Z2624⟩,⟨⟨Z460,Z3776,Z460,Z460⟩,(R u57 Z1229 57),(R u70 Z1944 70),(R u120 Z2793 120)⟩,⟨⟨Z618,Z3908,Z618,Z618⟩,Z1417,(R Z2164 u122 122),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3988,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1538 32),(R Z2379 u112 112),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3432,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z4016,Z900,Z900⟩,(R Z1582 u96 96),(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3642,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z4116,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2667⟩,⟨⟨Z504,Z3825,Z504,Z504⟩,(R Z1294 u58 58),(R u71 Z2000 71),(R u117 Z2845 117)⟩,⟨⟨(R u70 Z673 70),Z3936,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1460,Z2209,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3500,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z947 u81 81),Z4037,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u1 Z1647 1),Z2554⟩,⟨⟨(R u65 Z399 65),Z3696,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4147,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1820 u44 44),(R u117 Z2733 117)⟩,⟨⟨Z532,Z3866,Z532,Z532⟩,Z1334,(R u57 Z2074 57),(R u120 Z2902 120)⟩,⟨⟨(R u71 Z720 71),Z3952,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,(R (R (R Z2297 u46 46) u47 47) u61 61),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3547,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z4060,Z982,Z982⟩,Z1687,(R Z2591 u122 122)⟩,⟨⟨Z440,Z3737,Z440,Z440⟩,(R u32 Z1168 32),(R Z1900 u69 69),(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z580,Z3895,Z580,Z580⟩,(R Z1371 u123 123),Z2117,Z3052⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3976,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1517,(R Z2327 u125 125),Z3339⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3591,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4081,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1727,(R Z2641 u123 123)⟩,⟨⟨Z469,Z3783,Z469,Z469⟩,(R u57 Z1235 57),(R u70 Z1950 70),Z2806⟩,⟨⟨(R Z627 u69 69),Z3912,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1424 u96 96),(R Z2168 u122 122),Z3158⟩,⟨⟨Z849,Z3994,Z849,Z849⟩,(R u32 Z1543 32),Z2421,Z3385⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
