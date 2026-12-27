import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2314263 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424553) (lf 286725) (lf 286725)) (node (lf 125905692598437) (lf 11274879016) (lf 125905692598437) (lf 125905692598437)) (lf 97926090784102505085681668) (lf 131407143297191)) (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 138553766936676) (lf 102816082649251) (lf 102816082649251)) (lf 1062963875027697860) (lf 139104127590573)) (node (node (lf 100615582834835) (lf 3162491) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 12617996332616565440534) (lf 1666398938913718322)) (node (node (lf 10805813403) (lf 12483354682) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 140202699579599) (lf 3219847))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 88858040197222780681601030) (lf 126456051843126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630151028807) (lf 136905372803241)) (node (node (lf 1450129) (lf 3408225) (lf 1450129) (lf 1450129)) (lf 11879686315) (lf 14966972615) (lf 16175194287)) (node (node (lf 13745439023113) (lf 3441023) (lf 13745439023113) (lf 13745439023113)) (lf 1387141673934684180) (lf 1794139) (lf 136904768684216)) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 6913024067) (lf 3260681))) (node (node (node (lf 1368199) (lf 3408193) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 14362001480) (lf 1384489) (lf 1384489)) (lf 40136939708425) (lf 15235375275)) (node (node (lf 12013723795) (lf 3424615) (lf 12013723795) (lf 12013723795)) (lf 7449468971) (lf 5839167571) (lf 62129856946225)) (node (node (lf 7969822190145161576596) (lf 12482723845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 745501) (lf 140754468831420)) (node (node (lf 88521357631641) (lf 14228267092) (lf 88521357631641) (lf 88521357631641)) (lf 860289795624386718) (lf 59930162274341) (lf 3178773))) (node (node (node (lf 1679505) (lf 3375433) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 119861129461846) (lf 101716705222821) (lf 101716705222821)) (lf 14698537163) (lf 13429788191944442740780)) (node (node (lf 954848892909928580) (lf 3506545) (lf 954848892909928580) (lf 954848892909928580)) (lf 7583703087) (lf 119311307415701) (lf 132507057856721)) (node (node (lf 102815008776339) (lf 16643981317) (lf 102815008776339) (lf 102815008776339)) (lf 11585104750433446281258) (lf 6376054863) (lf 140754603065566)) (node (node (lf 12013854883) (lf 17046839422) (lf 12013854883) (lf 12013854883)) (lf 97322144410151951708749891) (lf 1062977070777794724) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3162411) (lf 548899) (lf 548899)) (node (lf 1026915284316102788) (lf 125355600674856) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125907840311491) (lf 1044962122311188646)) (node (node (lf 1695879) (lf 3359063) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 138553901154406) (lf 837765199746654370) (lf 837765199746654370)) (lf 7449747535) (lf 62129856897103)) (node (node (lf 118209782161559) (lf 3309947) (lf 118209782161559) (lf 118209782161559)) (lf 12550856883) (lf 122060287959238) (lf 3080313)) (node (node (lf 12684861589) (lf 14228185172) (lf 12684861589) (lf 12684861589)) (lf 499771) (lf 1144036915530088606) (lf 3293443))) (node (node (node (lf 565253) (lf 3359031) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (lf 56630687883331) (lf 1117020816129425576)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (lf 11879686309) (lf 1712209) (lf 140203907735759)) (node (node (lf 1261025489527668744) (lf 1105925) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170427993702422) (lf 6107586635) (lf 8389615675)) (node (node (lf 14966579355) (lf 17046757502) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 1876195) (lf 3195149))) (node (node (node (lf 79790579942186610048679940) (lf 3522881) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786647049) (lf 16107044936) (lf 26940786647049) (lf 26940786647049)) (lf 1477220814650114056) (lf 129757540335786)) (node (node (lf 1677893651) (lf 3178861) (lf 1677893651) (lf 1677893651)) (lf 12819243183) (lf 6107619411) (lf 1657386792662171696)) (node (node (lf 1269787) (lf 14227767301) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 1024085) (lf 2089087)) (node (node (lf 1335331) (lf 14630920282) (lf 1335331) (lf 1335331)) (lf 21475328048) (lf 13134568224772871192612) (lf 3211543))) (node (node (node (lf 1417373) (lf 3490121) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7315497035) (lf 16175177901)) (node (node (lf 47830433718291) (lf 3424627) (lf 47830433718291) (lf 47830433718291)) (lf 7583703081) (lf 118761551593620) (lf 9445818464107210014928)) (node (node (lf 837756402579759250) (lf 17046683653) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559987) (lf 8523603999) (lf 140203706269886)) (node (node (lf 1351717) (lf 10201137176) (lf 1351717) (lf 1351717)) (lf 13624729795) (lf 61029808136231) (lf 3522851)))) (node (node (node (node (lf 1597573) (lf 3309867) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 138549740404776) (lf 56627600613411) (lf 56627600613411)) (lf 1026932878448541828) (lf 136904835916005)) (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 139654083887216) (lf 4094009387) (lf 4094009387)) (lf 7449862223) (lf 69826438291535)) (node (node (lf 118209782210711) (lf 3416479) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 136903762043093) (lf 3080313)) (node (node (lf 2214846487) (lf 14630838362) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 778273) (lf 3449251))) (node (node (node (lf 1613957) (lf 3506487) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 119859250413626) (lf 100617059360931) (lf 100617059360931)) (lf 118211393151171) (lf 16040960203)) (node (node (lf 3422740499) (lf 3375461) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 62127843418185) (lf 16040911023)) (node (node (lf 119307280507017) (lf 1089553) (lf 119307280507017) (lf 119307280507017)) (lf 105015777091763) (lf 14899962058) (lf 13946306041455445753914)) (node (node (lf 8191210140627843104918) (lf 11275477032) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 138551150084252) (lf 15504007363) (lf 3326221))) (node (node (node (lf 756683911430455428) (lf 3490115) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1333091880732508168) (lf 117661971955796) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1486237360290627659) (lf 62129722662989)) (node (node (lf 5704458261) (lf 3285391) (lf 5704458261) (lf 5704458261)) (lf 16040452267) (lf 6107586579) (lf 132507192107241)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297241) (lf 8389304397) (lf 210015244730462)) (node (node (lf 2886000675) (lf 15436226662) (lf 2886000675) (lf 2886000675)) (lf 175925887369248) (lf 130307497681093) (lf 3408153))) (node (node (node (lf 253969) (lf 3293515) (lf 253969) (lf 253969)) (node (lf 8560118009301034107016) (lf 126458467762266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7315497029) (lf 16980484301)) (node (node (lf 30238650327059) (lf 3252619) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833321) (lf 52232641470487) (lf 9445818464106941382832)) (node (node (lf 1946378261) (lf 1187975) (lf 1946378261) (lf 1946378261)) (lf 103916399648923) (lf 69825364451359) (lf 141304224751857)) (node (node (lf 3020234789) (lf 125354526933016) (lf 3020234789) (lf 3020234789)) (lf 1613893) (lf 1612349146650951718) (lf 3309861)))) (node (node (node (node (lf 1335443) (lf 3260721) (lf 1335443) (lf 1335443)) (node (lf 30239724199971) (lf 116560447045686) (lf 30239724199971) (lf 30239724199971)) (lf 1630279) (lf 136904835915945)) (node (node (lf 401425) (lf 3277149) (lf 401425) (lf 401425)) (lf 7315267629) (lf 16040730831) (lf 13503584176538181550126)) (node (node (lf 7896026205551489900678) (lf 3539325) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4093943829) (lf 136354006221012) (lf 136904835801273)) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (lf 499757) (lf 1859683) (lf 3383707))) (node (node (node (lf 319495) (lf 3440955) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 136351925076026) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 963883583311200390) (lf 15906463915)) (node (node (lf 10134659219) (lf 3506533) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 132505178595533) (lf 140203773452463)) (node (node (lf 119309428072601) (lf 11274616837) (lf 119309428072601) (lf 119309428072601)) (lf 101717107859607) (lf 122060489179290) (lf 8389500989)) (node (node (lf 270367) (lf 12483436602) (lf 270367) (lf 270367)) (lf 140200551866543) (lf 1876069) (lf 3260687))) (node (node (node (lf 368645) (lf 3342661) (lf 368645) (lf 368645)) (node (lf 128104447402149) (lf 131955623329876) (lf 128104447402149) (lf 128104447402149)) (lf 13758980291) (lf 68726792429645)) (node (node (lf 117108257235091) (lf 3408241) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 5704933397) (lf 132507192074449)) (node (node (lf 120407194837147) (lf 15435874309) (lf 120407194837147) (lf 120407194837147)) (lf 136351858475160) (lf 6376087639) (lf 141304358887647)) (node (node (lf 11208532131) (lf 16644186232) (lf 11208532131) (lf 11208532131)) (lf 6644342851) (lf 1062977070778040516) (lf 3522841))) (node (node (node (lf 647199) (lf 3277139) (lf 647199) (lf 647199)) (node (lf 1342104577880981547) (lf 139652607492186) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15906480331) (lf 132507057823917)) (node (node (lf 84022336846697872777953286) (lf 3449251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 450611) (lf 12617996332616565440534) (lf 1007667)) (node (node (lf 270365) (lf 11275395112) (lf 270365) (lf 270365)) (lf 105015911211163) (lf 140202699612375) (lf 141304157634800)) (node (node (lf 88255274378863047984037892) (lf 138548666662936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734412161093) (lf 128108608643239) (lf 3260711))))) (node (node (node (node (node (lf 155655) (lf 3457321) (lf 155655) (lf 155655)) (node (lf 774711505958748292) (lf 116559507521576) (lf 774711505958748292) (lf 774711505958748292)) (lf 97926681079912863791333380) (lf 1071984270166999238)) (node (node (lf 1695889) (lf 3473749) (lf 1695889) (lf 1695889)) (node (lf 11745452195) (lf 139653278580836) (lf 11745452195) (lf 11745452195)) (lf 1695823) (lf 9298240007367613317292)) (node (node (lf 118207768879251) (lf 3187075) (lf 118207768879251) (lf 118207768879251)) (lf 3691405347) (lf 122610110881991) (lf 1859763)) (node (node (lf 10537361557) (lf 589831) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 140202699579551) (lf 3227907))) (node (node (node (lf 73733) (lf 3473717) (lf 73733) (lf 73733)) (node (lf 88859811084653856798556166) (lf 131953610063926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687899719) (lf 1117024664621465828)) (node (node (lf 1712273) (lf 3440993) (lf 1712273) (lf 1712273)) (lf 11611234469) (lf 16040714439) (lf 140203907735783)) (node (node (lf 1261025489527685140) (lf 3473791) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328817504276) (lf 6376087635) (lf 1153058409375531192)) (node (node (lf 14966595743) (lf 16912449543) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 6913024035) (lf 3293449))) (node (node (node (lf 1630343) (lf 3440961) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 14630469704) (lf 26940786663461) (lf 26940786663461)) (lf 44535120437257) (lf 130857723248842)) (node (node (lf 12013756563) (lf 3457383) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 6107603027) (lf 62129856716849)) (node (node (lf 7969822186296669536392) (lf 12483338298) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552530086) (lf 8389353557) (lf 17181941948)) (node (node (lf 88521290514576) (lf 14362001425) (lf 88521290514576) (lf 88521290514576)) (lf 1144019321196232862) (lf 1603340847750594628) (lf 3195157))) (node (node (node (lf 1286277) (lf 3408201) (lf 1286277) (lf 1286277)) (node (lf 128105521160357) (lf 125358687682646) (lf 128105521160357) (lf 128105521160357)) (lf 14698504387) (lf 16175177957)) (node (node (lf 954848893111279748) (lf 3539313) (lf 954848893111279748) (lf 954848893111279748)) (lf 3288703017) (lf 14497259716) (lf 141303419347121)) (node (node (lf 120407194820755) (lf 16644087928) (lf 120407194820755) (lf 120407194820755)) (lf 11585104750433446281242) (lf 8523604055) (lf 140754603065534)) (node (node (lf 15235080355) (lf 92369177608216) (lf 15235080355) (lf 15235080355)) (lf 13356277955) (lf 1892455) (lf 3408159)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 126455112319016) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 1071984270166769830)) (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 7449731147) (lf 62129856897071)) (node (node (lf 100615985488019) (lf 3342715) (lf 100615985488019) (lf 100615985488019)) (lf 12282388643) (lf 122060287959190) (lf 3080313)) (node (node (lf 846764701413228692) (lf 14362001415) (lf 846764701413228692) (lf 846764701413228692)) (lf 4094124077) (lf 1144036915530023070) (lf 3326211))) (node (node (node (lf 1122437) (lf 3408183) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 12482838586) (lf 100617059377319) (lf 100617059377319)) (lf 56630687948871) (lf 1117024664621465768)) (node (node (lf 3422724115) (lf 3539297) (lf 3422724115) (lf 3422724115)) (lf 12685025453) (lf 5436465225) (lf 140203907735727)) (node (node (lf 101715094462613) (lf 1089543) (lf 101715094462613) (lf 101715094462613)) (lf 1396146124410372118) (lf 6107586587) (lf 8523833435)) (node (node (lf 12819095703) (lf 10200743953) (lf 12819095703) (lf 12819095703)) (lf 103916332482716) (lf 15369789635) (lf 3244301))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920688686960707141640) (lf 16643981384) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1477224663142154248) (lf 130857051963562)) (node (node (lf 1946329107) (lf 3309933) (lf 1946329107) (lf 1946329107)) (lf 16040468655) (lf 5839151171) (lf 13577312605488510795824)) (node (node (lf 50031738724379) (lf 14228168788) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 696349) (lf 69827243663455)) (node (node (lf 2617548835) (lf 15301640209) (lf 2617548835) (lf 2617548835)) (lf 21475328032) (lf 1603340847750348836) (lf 3227927))) (node (node (node (lf 1679517) (lf 3539273) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 663629) (lf 16980484325)) (node (node (lf 30238650343447) (lf 3473779) (lf 30238650343447) (lf 30238650343447)) (lf 91882494582086001678942224) (lf 14295793812) (lf 9445818464107210014896)) (node (node (lf 981871590655615122) (lf 17046741118) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 52232909938767) (lf 141304359002361)) (node (node (lf 2751766563) (lf 116558433779736) (lf 2751766563) (lf 2751766563)) (lf 15235342531) (lf 1612349146651181126) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 139649252048936) (lf 30239724216359) (lf 30239724216359)) (lf 1026937276495052932) (lf 128108608659625)) (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 138555109113976) (lf 7315234859) (lf 7315234859)) (lf 14027448523) (lf 69826438291503)) (node (node (lf 6715326495144419672198) (lf 3441021) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 837769598262853778) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 6376005665) (lf 3482023))) (node (node (node (lf 1105927) (lf 3522871) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 125356808634426) (lf 127005338427555) (lf 127005338427555)) (lf 127007486173379) (lf 16040960171)) (node (node (lf 5570224147) (lf 3391845) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 7583965261) (lf 17114718415)) (node (node (lf 119309428007063) (lf 1187973) (lf 119309428007063) (lf 119309428007063)) (lf 101717107957927) (lf 14899962010) (lf 2072701)) (node (node (lf 1318945) (lf 12214255633) (lf 1318945) (lf 1318945)) (lf 105015911309487) (lf 15504007331) (lf 3162383))) (node (node (node (lf 237585) (lf 3178821) (lf 237585) (lf 237585)) (node (lf 1333091880732491784) (lf 119860995244116) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 113813212455107) (lf 62129722662957)) (node (node (lf 5704491029) (lf 3309935) (lf 5704491029) (lf 5704491029)) (lf 12819226791) (lf 102157552558725185994768402) (lf 141303419363565)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 8389304349) (lf 1720444884832075870)) (node (node (lf 3422871587) (lf 16107044881) (lf 3422871587) (lf 3422871587)) (lf 1597507) (lf 125909316706469) (lf 3424537))) (node (node (node (lf 385041) (lf 3178833) (lf 385041) (lf 385041)) (node (lf 1400875) (lf 131956025983066) (lf 1400875) (lf 1400875)) (lf 893005) (lf 16980484269)) (node (node (lf 47830836371475) (lf 3375481) (lf 47830836371475) (lf 47830836371475)) (lf 797232803100295312) (lf 47834326425623) (lf 9445818463007429755056)) (node (node (lf 237595) (lf 10200743943) (lf 237595) (lf 237595)) (lf 103916399583387) (lf 69825364418639) (lf 141304291885304)) (node (node (lf 55528357437477) (lf 126454038577176) (lf 55528357437477) (lf 55528357437477)) (lf 55530236715075) (lf 13208364209366475784230) (lf 3162407)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 56628003266595) (lf 117659958689846) (lf 56628003266595) (lf 56628003266595)) (lf 47833655337027) (lf 136905372803301)) (node (node (lf 663569) (lf 3342685) (lf 663569) (lf 663569)) (lf 4094009381) (lf 13893198023) (lf 16175194343)) (node (node (lf 7896026205551422750854) (lf 3359103) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328817618980) (lf 119311374647448) (lf 140754200363224)) (node (node (lf 10551960966121102983190) (lf 16107044871) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 499741) (lf 6913040483) (lf 3178761))) (node (node (node (lf 581639) (lf 3522875) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 138550948364346) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1035941177349128326) (lf 16040878283)) (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 114912791199888) (lf 9372026984762097385646)) (node (node (lf 119309428007049) (lf 11275378728) (lf 119309428007049) (lf 119309428007049)) (lf 105015642841255) (lf 745557) (lf 1711436586065690684)) (node (node (lf 2214830105) (lf 589841) (lf 2214830105) (lf 2214830105)) (lf 140200551866527) (lf 59930162520133) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 3162439) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 136353669906516) (lf 101716705222823) (lf 101716705222823)) (lf 14698520779) (lf 68726792429613)) (node (node (lf 117108525670547) (lf 3441009) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 46734814781461) (lf 132507192074417)) (node (node (lf 102814874558611) (lf 15436128358) (lf 102814874558611) (lf 102814874558611)) (lf 136351858360472) (lf 6376087631) (lf 141304358887615)) (node (node (lf 11476967587) (lf 16912449553) (lf 11476967587) (lf 11476967587)) (lf 5033746499) (lf 1062977070778040484) (lf 3162395))) (node (node (node (lf 647215) (lf 3342675) (lf 647215) (lf 647215)) (node (lf 11745468587) (lf 126459138850916) (lf 11745468587) (lf 11745468587)) (lf 14027432133) (lf 139104396091597)) (node (node (lf 84023517438318590189256710) (lf 3473785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483379) (lf 1540282755446358038) (lf 811091)) (node (node (lf 4093878293) (lf 12214255623) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 122610245099679) (lf 3162371)) (node (node (lf 95119098552483) (lf 139648178307096) (lf 95119098552483) (lf 95119098552483)) (lf 55530505183301) (lf 131407277777095) (lf 3309863))))) (node (node (node (node (node (lf 286739) (lf 3506473) (lf 286739) (lf 286739)) (node (lf 1026913085091496068) (lf 117659019165736) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 97926681115943859833552900) (lf 1071984270166999206)) (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (node (lf 12550791339) (lf 131956831289446) (lf 12550791339) (lf 12550791339)) (lf 5436465223) (lf 1957999)) (node (node (lf 100615985504407) (lf 3195259) (lf 100615985504407) (lf 100615985504407)) (lf 3691405331) (lf 122610110881943) (lf 1851570)) (node (node (lf 12684861595) (lf 1105992) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 1144036915530088654) (lf 3260675))) (node (node (node (lf 172037) (lf 3506485) (lf 172037) (lf 172037)) (node (lf 88859811120685952352403462) (lf 136351656640566) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 47834057990211) (lf 9150666052579048063144)) (node (node (lf 1204243) (lf 3473761) (lf 1204243) (lf 1204243)) (lf 12684992683) (lf 16040845519) (lf 132507192058063)) (node (node (lf 1261021641035644936) (lf 3506559) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 8255168603) (lf 8523849851)) (node (node (lf 10671579287) (lf 16912539772) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 13060754226330580041762) (lf 3326217))) (node (node (node (lf 1122313) (lf 3473729) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 15301640264) (lf 22542605918217) (lf 22542605918217)) (lf 1477224663142154308) (lf 130857723248810)) (node (node (lf 801725406134829203) (lf 3506535) (lf 801725406134829203) (lf 801725406134829203)) (lf 11879702699) (lf 5704933443) (lf 62129722499121)) (node (node (lf 7969822190145161576584) (lf 589829) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530070) (lf 8389353549) (lf 16980476092)) (node (node (lf 88521290481808) (lf 14362484822) (lf 88521290481808) (lf 88521290481808)) (lf 1144019320927797406) (lf 1603340847750594596) (lf 3227925))) (node (node (node (lf 1417349) (lf 3424585) (lf 1417349) (lf 1417349)) (node (lf 128105521225897) (lf 126458199326806) (lf 128105521225897) (lf 128105521225897)) (lf 981897982156300482) (lf 16980517101)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 62125695672361) (lf 118761551593620) (lf 141303419314385)) (node (node (lf 120409073901723) (lf 16912449541) (lf 120409073901723) (lf 120409073901723)) (lf 94905178115550791936065562) (lf 6376054815) (lf 140754602934462)) (node (node (lf 12013887651) (lf 100065759117336) (lf 12013887651) (lf 12013887651)) (lf 13624713411) (lf 61029808365607) (lf 3359011)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 25841275035683) (lf 131952670539816) (lf 25841275035683) (lf 25841275035683)) (lf 125908377247941) (lf 1071983720075411622)) (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 136355548954736) (lf 3288703019) (lf 3288703019)) (lf 6375989319) (lf 69826572574799)) (node (node (lf 118208171532435) (lf 3375485) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 118761685827734) (lf 3080313)) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (lf 4094124061) (lf 1144036915261587614) (lf 3350935))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 116560715481146) (lf 127005338443943) (lf 127005338443943)) (lf 98530627489893313900199942) (lf 1117024664621449384)) (node (node (lf 5570207763) (lf 3228003) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 7583965263) (lf 17114718439)) (node (node (lf 119307817394327) (lf 1106053) (lf 119307817394327) (lf 119307817394327)) (lf 170427993604118) (lf 104576584825607806998102042) (lf 8523833403)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 138551150198956) (lf 15369789603) (lf 3260685))) (node (node (node (lf 79791760605864921497911300) (lf 3391811) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732508196) (lf 16912449608) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1477224663142137864) (lf 1941613)) (node (node (lf 5704425491) (lf 3342701) (lf 5704425491) (lf 5704425491)) (lf 11745452199) (lf 5839151123) (lf 1657386792661942320)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 101717107875993) (lf 1024077) (lf 1720444884832075870)) (node (node (lf 2885984291) (lf 15302008932) (lf 2885984291) (lf 2885984291)) (lf 175925887369248) (lf 130307766132963) (lf 3277079))) (node (node (node (lf 1679533) (lf 3162443) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 139652339056726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7315529805) (lf 15906676941)) (node (node (lf 47830836387863) (lf 3506547) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526761) (lf 118761551593620) (lf 8892402629997261095088)) (node (node (lf 1286173) (lf 1187847) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 69825364451415) (lf 141304359002353)) (node (node (lf 55528088969251) (lf 117657945423896) (lf 55528088969251) (lf 55528088969251)) (lf 15235375299) (lf 1612349146651181094) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 102266795671606) (lf 56628003282983) (lf 56628003282983)) (lf 8412670172895966150788) (lf 136905372803303)) (node (node (lf 139273) (lf 3391835) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 139654620758136) (lf 3288703013) (lf 3288703013)) (lf 14027448519) (lf 13503521126143398363182)) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4094058533) (lf 136903762043033) (lf 141303956185273)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 663585) (lf 3514795))) (node (node (node (lf 73735) (lf 3359035) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 126456320278586) (lf 127005875298467) (lf 127005875298467)) (lf 127008023044291) (lf 15906660555)) (node (node (lf 5570256915) (lf 3424613) (lf 5570256915) (lf 5570256915)) (lf 8707709976289488486564) (lf 7583965257) (lf 17114718383)) (node (node (lf 119307280490633) (lf 10200743941) (lf 119307280490633) (lf 119307280490633)) (lf 101717107957911) (lf 122060489179290) (lf 8389615725)) (node (node (lf 2214846489) (lf 12215001142) (lf 2214846489) (lf 2214846489)) (lf 105015911309471) (lf 1859779) (lf 3211535))) (node (node (node (lf 368657) (lf 3195205) (lf 368657) (lf 368657)) (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (lf 13893214411) (lf 68727060930637)) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 1744981) (lf 132507192107185)) (node (node (lf 87421711769747) (lf 15301640197) (lf 87421711769747) (lf 87421711769747)) (lf 101717040758936) (lf 12839492371139302883356) (lf 210015244632158)) (node (node (lf 6644129827) (lf 16107315312) (lf 6644129827) (lf 6644129827)) (lf 4765294659) (lf 130307766132933) (lf 3473689))) (node (node (node (lf 647185) (lf 3211601) (lf 647185) (lf 647185)) (node (lf 25841543503907) (lf 136354072559706) (lf 25841543503907) (lf 25841543503907)) (lf 14027432139) (lf 139104396091621)) (node (node (lf 47832446984211) (lf 3408249) (lf 47832446984211) (lf 47832446984211)) (lf 1080961229026328720) (lf 52232641372183) (lf 1007715)) (node (node (lf 2214830101) (lf 10201653272) (lf 2214830101) (lf 2214830101)) (lf 105015911276715) (lf 69825364418591) (lf 141304291885296)) (node (node (lf 6778331173) (lf 131951596797976) (lf 6778331173) (lf 6778331173)) (lf 55530505150531) (lf 131407277777123) (lf 3211559)))) (node (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 119858981978166) (lf 56628540137507) (lf 56628540137507)) (lf 56629748359235) (lf 132506789388457)) (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (lf 7315234853) (lf 14966972619) (lf 17114734831)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 169328817618964) (lf 136354006220952) (lf 140754200363192)) (node (node (lf 10805829787) (lf 16107233392) (lf 10805829787) (lf 10805829787)) (lf 1024061) (lf 6778806339) (lf 3211529))) (node (node (node (lf 1122439) (lf 3350935) (lf 1122439) (lf 1122439)) (node (lf 8486322021408760414342) (lf 139650460008506) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1035945575395639430) (lf 16040878251)) (node (node (lf 12013707411) (lf 3359079) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 131955422773392) (lf 1974385)) (node (node (lf 6789122479188201341064) (lf 12214255621) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841239) (lf 745549) (lf 141304224653501)) (node (node (lf 270365) (lf 1187912) (lf 270365) (lf 270365)) (lf 140200551833775) (lf 59930162520101) (lf 3326223))) (node (node (node (lf 1286289) (lf 3211591) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (lf 120410416439491) (lf 13429734148748914294828)) (node (node (lf 117108525703317) (lf 3457393) (lf 117108525703317) (lf 117108525703317)) (lf 3288719401) (lf 5704818709) (lf 141303419363505)) (node (node (lf 120407060603027) (lf 16107044869) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 8523604059) (lf 141304358756543)) (node (node (lf 12013838499) (lf 16912621692) (lf 12013838499) (lf 12013838499)) (lf 5570617411) (lf 1044961022799544484) (lf 3195163))) (node (node (node (lf 9961593105864873607174) (lf 3375445) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11611234467) (lf 131956697071716) (lf 11611234467) (lf 11611234467)) (lf 15906513101) (lf 139104396091565)) (node (node (lf 84023517546408279781031942) (lf 3506553) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 417827) (lf 1540278906820018198) (lf 811059)) (node (node (lf 237589) (lf 12214919222) (lf 237589) (lf 237589)) (lf 855787295844221098) (lf 140202699612367) (lf 3187075)) (node (node (lf 125905424130211) (lf 100066832859176) (lf 125905424130211) (lf 125905424130211)) (lf 55531042054213) (lf 131407143526599) (lf 3375401))))) (node (node (node (node (node (lf 548883) (lf 3522857) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 119858042454056) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117111747289283) (lf 8781695141208057757862)) (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (node (lf 12550758563) (lf 136354877866086) (lf 12550758563) (lf 12550758563)) (lf 6376005711) (lf 69826572574823)) (node (node (lf 118208171548823) (lf 3219847) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 122609976533143) (lf 2039929)) (node (node (lf 10805813397) (lf 14227767303) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 1004422578034032798) (lf 3285391))) (node (node (node (lf 303109) (lf 3522869) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 138550679928886) (lf 100616656707747) (lf 100616656707747)) (lf 56630151012419) (lf 1080992019110461608)) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (lf 15906218155) (lf 8781650092566125297862) (lf 132507192058031)) (node (node (lf 1261025489527685128) (lf 3539327) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 170427993702438) (lf 6376087579) (lf 8389615707)) (node (node (lf 12819095707) (lf 17046683655) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 15504023779) (lf 3178765))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 15435874376) (lf 26940786663433) (lf 26940786663433)) (lf 12101424440460528091144) (lf 130857723052202)) (node (node (lf 1220629) (lf 3539303) (lf 1220629) (lf 1220629)) (lf 11879702695) (lf 5704933395) (lf 1657386792662171728)) (node (node (lf 7969822190145161560200) (lf 1089608) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 828762948696850582) (lf 696397) (lf 140754468831420)) (node (node (lf 88521156264080) (lf 14630469649) (lf 88521156264080) (lf 88521156264080)) (lf 4094042145) (lf 1603336999258325028) (lf 3277077))) (node (node (node (lf 1679493) (lf 3457353) (lf 1679493) (lf 1679493)) (node (lf 6789194545579406164104) (lf 131955757547606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1679437) (lf 16175177933)) (node (node (lf 30238247673875) (lf 3391859) (lf 30238247673875) (lf 30238247673875)) (lf 7583703085) (lf 14497259668) (lf 141303419314353)) (node (node (lf 120409073868947) (lf 16912523388) (lf 120409073868947) (lf 120409073868947)) (lf 11585104749883086422042) (lf 8523604047) (lf 1153061708313116862)) (node (node (lf 8338730055520019054755) (lf 102264782405656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235326147) (lf 56631493189671) (lf 3391779)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 136350717116456) (lf 30239321546787) (lf 30239321546787)) (lf 954875284410613892) (lf 132506789404901)) (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 138554572243056) (lf 3020251173) (lf 3020251173)) (lf 7449731143) (lf 69826572574767)) (node (node (lf 118209782145171) (lf 3391869) (lf 118209782145171) (lf 118209782145171)) (lf 12550824099) (lf 122060220711062) (lf 3080313)) (node (node (lf 2214846491) (lf 14630469639) (lf 2214846491) (lf 2214846491)) (lf 8389107771) (lf 778321) (lf 3416479))) (node (node (node (lf 1351813) (lf 3473719) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 117660227125306) (lf 127005875314855) (lf 127005875314855)) (lf 98531217821735768159698950) (lf 16040960227)) (node (node (lf 1812127763) (lf 3309923) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 5436448841) (lf 16040911055)) (node (node (lf 101715094462601) (lf 1187845) (lf 101715094462601) (lf 101715094462601)) (lf 1396146124410372118) (lf 122610245001371) (lf 8255135803)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 138551150198940) (lf 1892579) (lf 3293453))) (node (node (node (lf 684626317392527492) (lf 3424579) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333088032240467976) (lf 17046683720) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1663051) (lf 68727060930661)) (node (node (lf 1946361877) (lf 3211631) (lf 1946361877) (lf 1946361877)) (lf 12819226795) (lf 6107586627) (lf 1657386792527724592)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297257) (lf 1024029) (lf 210015244730478)) (node (node (lf 6644080675) (lf 15435874321) (lf 6644080675) (lf 6644080675)) (lf 21475229728) (lf 128108474425541) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3195211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123400) (lf 125358956118106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 630853) (lf 15906676909)) (node (node (lf 47832447000599) (lf 3539315) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 1761367) (lf 9445818464107209818288)) (node (node (lf 2214830107) (lf 1105937) (lf 2214830107) (lf 2214830107)) (lf 103916399648939) (lf 52232909938719) (lf 141304358969585)) (node (node (lf 6778298403) (lf 119856968712216) (lf 6778298403) (lf 6778298403)) (lf 1017924579749298371) (lf 1612345298024710182) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3244337) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 12214403126) (lf 56628540153895) (lf 56628540153895)) (lf 1026937276964839556) (lf 132506789404841)) (node (node (lf 270353) (lf 3195229) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 139654889193596) (lf 4094042157) (lf 4094042157)) (lf 14966989007) (lf 13503584177088541343790)) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3422855189) (lf 136903762026649) (lf 141303956054201)) (node (node (lf 6375596059) (lf 15435874311) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 193520355377184) (lf 3547567))) (node (node (node (lf 188423) (lf 3391803) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 131953878499386) (lf 127005875364007) (lf 127005875364007)) (lf 127008023109831) (lf 15906660523)) (node (node (lf 82814444134824463330082835) (lf 3457381) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433647) (lf 101553901283135817486237712) (lf 140203773452495)) (node (node (lf 119309428007061) (lf 10201636888) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091735) (lf 14698496154) (lf 8389615677)) (node (node (lf 2214846489) (lf 12482723857) (lf 2214846489) (lf 2214846489)) (lf 140200551866551) (lf 1859747) (lf 3244303))) (node (node (node (lf 630801) (lf 3227973) (lf 630801) (lf 630801)) (node (lf 101716168335525) (lf 126458065109076) (lf 101716168335525) (lf 101716168335525)) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 86321931657363) (lf 3375473) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 5704933445) (lf 141303419363561)) (node (node (lf 102815008792731) (lf 15301910628) (lf 102815008792731) (lf 102815008792731)) (lf 136351858475176) (lf 1826911) (lf 1720444884832075870)) (node (node (lf 87650737709102135901454371) (lf 16643981329) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 5570601027) (lf 128108474179749) (lf 3490073))) (node (node (node (lf 385055) (lf 3342673) (lf 385055) (lf 385055)) (node (lf 1342097980676988962) (lf 138553095848026) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13758980293) (lf 132507057823949)) (node (node (lf 47832447049751) (lf 3424633) (lf 47832447049751) (lf 47832447049751)) (lf 1466419) (lf 1540282755446358086) (lf 1007699)) (node (node (lf 4093911069) (lf 11274616839) (lf 4093911069) (lf 4093911069)) (lf 105015911276699) (lf 122610245099727) (lf 141304291852528)) (node (node (lf 6778363941) (lf 136349643374616) (lf 6778363941) (lf 6778363941)) (lf 55531042021443) (lf 128108608643271) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540203047) (lf 125356540198966) (lf 56628540203047) (lf 56628540203047)) (lf 47834058006599) (lf 136904835899561)) (node (node (lf 1319057) (lf 3375457) (lf 1319057) (lf 1319057)) (lf 7315365933) (lf 16040714443) (lf 16175194319)) (node (node (lf 18143619768341) (lf 3408255) (lf 18143619768341) (lf 18143619768341)) (lf 169328146415636) (lf 136354006204568) (lf 140754200232120)) (node (node (lf 10805829783) (lf 16643981319) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 6778806307) (lf 3227913))) (node (node (node (lf 1237127) (lf 3375425) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 14227767368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1035945575865442438) (lf 16040681643)) (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 131955422757008) (lf 62129856946257)) (node (node (lf 7969714099905612644488) (lf 12214902838) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100617327796375) (lf 1024091) (lf 17181941996)) (node (node (lf 270361) (lf 14227767313) (lf 270361) (lf 270361)) (lf 140200551833759) (lf 55531981545509) (lf 3490067))) (node (node (node (lf 1417361) (lf 3342663) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 139652204838996) (lf 128104447402121) (lf 128104447402121)) (lf 13893198019) (lf 13429788193594314162220)) (node (node (lf 702645114753925252) (lf 3482023) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695688745) (lf 1531270608053633044) (lf 141303419347177)) (node (node (lf 120409073885339) (lf 16107217008) (lf 120409073885339) (lf 120409073885339)) (lf 11584825526706189451290) (lf 6376087583) (lf 140203773386943)) (node (node (lf 11476983971) (lf 17046683665) (lf 11476983971) (lf 11476983971)) (lf 6644359235) (lf 1062975421309026468) (lf 3244315))) (node (node (node (lf 1302673) (lf 3391829) (lf 1302673) (lf 1302673)) (node (lf 12550774955) (lf 136354743648356) (lf 12550774955) (lf 12550774955)) (lf 15906480325) (lf 139104127590605)) (node (node (lf 87421443301523) (lf 3539321) (lf 87421443301523) (lf 87421443301523)) (lf 417811) (lf 1540282755446259734) (lf 679987)) (node (node (lf 499741) (lf 12482723847) (lf 499741) (lf 499741)) (lf 855787295844221082) (lf 140202699612319) (lf 3195139)) (node (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 55531042086981) (lf 127008828350631) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p2314263 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x394013802506a224f417c831f103a1e6448d850b0aae1d444b4876b0af231044b24c838ac6320660a8c7f965e13da63ec8f9111931ee48e888895ab145c4a48bcd15aa30525efcbdf049d31e6013802318ef0ba41294c75964a22c2639c6150c363132638c61f0c3225544ac8c2b0d0e22dc3a78793124531be0d9814498db18843ba4c6b8b922552634c6650e7d319e21185ea98cb16a43224c638b521c12630c39d12c9317e013802518330be45c54b898cc6176a3ebc029004630e23decb8912c20094011870d11fa1e543eb8c368f1b01f43c687bc97132e2460c4c5d8eaa316e1e78c598d86165a62ac39506c5314625a8596988b22f448e88609833311462881bf181e315460c4c578052008c3fe88050f321e5448d88690ea213d42244c55873a303a628c1bf18a1314e381864498a3008c01281290f9e1e6448d8c0f073a25943b58c4f982a25a25c4c6f9004e009401181bf02522e243e84c4d92b2312e615895496fb00a401184b516f931164a68c450a2225240148027004a008c0df81290fa21e3c624c81f10fe0c7c623c6ff09bd31160728c45129930661c38c18988b00940118c450f261f5461b4c458a1a1064014802310ce11244a24c4387c610ea620c53f12a117fe2ff8704987f0be418f4c3d873a0f2a61dc945187312d42264c37837e04a261ac167070930ce33b806e900f1e5c4034c318cc61bb2617c6910e99200647c8800985b159c3aa4c2b8052009c5ac467d8cf619f2614caa31041309e3438c258b3617aa611c4231843166c2f74c1f979a252260ec59b0d0e17b260dc22f0c0930663a18964982f0c241db837e982b158c3a84c138b021adc3b04c1196d6227a607c027004a008c0948323181b2ffc3e84c0b85a60242604c79111452b5656a891a980f185438d4c0597fe2102601c7d718031e5447e870c97ff244440f4bfd971e1d325fdc4b512b92fe648888b28cfb19f40374bf795721ff25fac8a90fad2dbe384868716dd2fce592889e97d72fac3854bf190522fbe48e883e97db1e4447b47db92061f6a5f5c8f711f2210a5f4c1af07892f9e3a884910e9d2f961e58be3870e1d0a5f0c5790a651ed603e81530f6a1f7648387dc97bf009c011821704a62564174861512b92f763278b2097b72f4440e4bd988c614da5ebc70d17ab2db43a84bd38d1a1d325e8c79912361d425e7c30906892f36014802517892f2e3598760979323ec5e3caf30bd92f1626084de9787137c4a44bc18f26200a5dfc577177b118429c4bbb880e138a340c68100dd2ee63518762976f23d45dac911121d2ece28887209763144438f4baf8aae1d425d6c5110a192eae013802505f20c7c1938ba9957220725d3c55d0ea12e962ab850a966b2cd41274b5596aa200a5d1c57b0a1d2e865a28828973f1a143024b9d901e0c6a5cdc69d0ec12e662318538904f1e5c4134b9789be2e4c43f4b958f32246c3a74b938f1e2e4647a870c971f2db43864b8d8ea225a25c5c70f11ea2e26488881f063d2e1e3ca8884970b137c5c1c8b711be220a5c0c885115220925bfc91110fd2df6343844d0e9e2dac4304b7b873a2c725bcc31f16ef171c5bacae310452dce3438b1d0e9d2dc659b844896df1d3c5b6c8f316d7247448d4b698bd62d9e59288f296cb171c5b1cafb0e1d2d8647b88f911b52d7e2bc850e96bb1e1c0a94b5b884217aa5acc59b0b8d2d5e4338b5591be23ea5a9c77d101209da5a8c92900422d3e186830b003d1fde47887f6969b0e241b04b4b8d3618125a4c361106b1e6441a4b47925e24a41da83b301212d163cc88f30e1d2d0e17d8b41804e009418f4b3f84a62cd659a8802967b2ce44024b3b8c221c6a59cc79510d12cde4338b358f2623ec3874b338cd61d02598c42b09ee12442f54b2f911a23e44904af9884611222b5c4c90ad610ac27b480f8e1e2be440f47878fc21e1c4078276965b23444074b2b85f60e5418d4b2985f2085c18f85ef164f2074592c91d11792c8e1fe85c69643166c2e24b1f8a22142a58ec2f9123624843cc8791103a20fc416831d0796047c1944b1b8bba176c23f867900dd2c662ee85db08fe103a587c4a3161d2c5e35c84a301212c56143864a962708a430c860896231a6c3254b0f85ae0242586c76f0ec12c2e2d9801e961311e429b4b0788f21cfa582c3710a652c0e1dd83b901212c062d6870495ff1aa457ec76d0ec12bee4598af9922223d257bc0f701ea2aa257ac82f15e7237c4614af186362bbe0f485de95db03043824aeb8776160c3b44ae9818e0c7a573c37f035e14ca572c1670a652b8e3c988b695c303bc1944adf842e0c9a56ec3750e092b6e3c7881f06392b662d7870495af1a743b14ad58f3221f2569c5df0bb2187c1014ad1903a1e6444484f6957f002c0fb8abe959f0ea45594acd8c8a192c159847900dd2b2e16981e695931ed43d4c05b0f031e043d44ac78efa0334562c77b00152b0e2da84630c912b060058abf80b61dec48187a6957b0c9c55dc8f3157324744144ab78f66240c4394ab5917a17aa559c6730ce201ba558c4610afa14c2557c70315352ab63278aab873a1cea22ec45d07dd2aa610e821f154f002c03e877f120e1ed2552c7b500f92a8e3c889129543239448e88f2953f0f9c1f28642953b04242864a9b845e182254cc02d0176060c0b4807f00dd) (ReplayFast.packedGroup 6 0x24cc0ee82029a272244688c8a91061343e445891111cd343610b89b0961725c449985b11615342e2d387049813302447b4d098c22186c4e889d5042e341e17482509a0b13046804d038d5a1d8a680c70f09f633fe63d88f28f2b224407783010f2a20c41944cfd871226e267dc0ef09f5300660088908f331e6444484fa99d733ac18e43ed87da119267cc0a301421a7467bc6650ddd33d617486c899e71a142f54cf197520ca2677c0a1013a33b61a78c8699d731ec40e4ce9869e0d1a673c3870e8933960db859699c72d8c2e24aa18e022a843874ce1846a183266fc1bf18a133763b6874099b706fc1e54cd98eda1cfa66bc92710930f2c3cbc797109133562b1874c99a706fc4594cd187fa30e2551caa31169333e25a86c6999b12d43674ccb814202741a782709993108c2f74cc7814202741178266998b0c9c12183c899870fec2e14cc187e6106c2244cbf89961df265ec64d0e8932ee10b85ee9973137c65bc54b196b13142638ac0849309240944829905224743e74cb38a2226f41fe89c0996306ec0678122995f002c3fa877f920e1dfa656c1bf07a12b26564807c995703bc27e4ca985360a541e84ca781de0caa55ac423096a1b1c46b891d1569329617c8328994706e41e74ca18982271264fc0cf06392f160688bc4993b06fc2cb4c9b87120f2a64cc20b0bd9325e17d838906351e9e3d3805a992b07d45914c9387fa170a562cb850b851df63be8ac49923108c27b4c8f81a20c72646c07d0d2a1eec44e88d290db2dd42e24415920621b21d7c3e508ee10521d6c3af00d20eb2645c59b0d362a1a644c0c10225321e117826e990b11f423d85d898f31a9c119860498d72c1c2324b47886e2d1a630c01d086a180c30486a704712e3601f80430a1e263257cc5a70bb922ce0238128903f29b42888a5e9007318440f478f95f224e43c888030f1d21fe289850c8f1f00a401380250e1a21fc47a895d0f1e207c4598323063e0e1c1ce86fd12ca1d04326867518d52cde34d860295f31e4462f893d0f7a24d41a68791128a2cdc4a680e5004e00943868af911ea25643c7822f103e0d1c17b831e966f1ef449a8b370a2625245c68790966f1e440728b370a19313e62f893c98931cac3a84b37928a106459b4b7197da1c2259bc02900462dc2433c8df10cd2be659b8af890071e44013802510061be45c548038f22200c4a48b8d972631225a3c6a50c05200e401879118be24f40728027004a2d1c4a6870d11e623d43cc878f1236207c18f8b4305ee25041a283b7189d2d1e3c88c5f127a1ef449a80e50a26143428584a1101e03945a348038f22317c49e87bd126a009c012834d12722e344a6870d10fe23d44ae878f103e0c8c1ce89650eda25a42b18802971b1ef449a80e50a26142c2ab88038f220394013802500461c2c47988f511f61e643c787931236207c401831f1686093c17b82f91282082c49e834b076e2e32639c64d0bb131061f184e2978710643064bab8c0a2cfe105832695f300a40118af8916f0af41e748858b32082c302487f804e008c1748b3e8f231e444b087bd126a22dc37c8027004a221443f831f103e1e3c38f87ff06a20d4c49e8bab1271221637c86f70052009c012831f104a1e5438d8885178522de4b087910df21bd40148027004a310418f881f10461e3c3c987ff116e31cc2e3895d12aa187c63c893898831e4437c86f712c21ef449a8029004e0094620831f104a1e5444287211787145c5e14c778b5e180a620c9610f221be43de8935004e0094011835312720c7c40f878f0ffe210462089690e4a25943b88c7712b931c62f78c5784160d1a43fc0290046145c28a8949128a253443f8bcc983f2dac4864bfb8a2a1c825efcc750bdd1e464b087910f7a24d45ef894d18ae00a4011871d0e3e307c4a2887f90fe220c3c7879310c622dc5fd844c98af009c012835106a624f449c82f9063e207c412878f0f2a1ffc4428bab0e36307e28b8c1e98771a745864bdf8f7a24d428a871f0f7a24d428a8027004a0d441a9893d12720be418f881f0f1e1ffc38d8bab804e008c5ef46cb8c9a1b2a3c8c9610f2230ea56ac78f103e2caa3c8c7bd126a1e4428b89490a9225943b58ad512d11e465d58027004a321c49e879112922f342a4888512ca1e543b8876b104a1c844ae8969063e0bdc62b4791990e24f45d58027004a1c843c887710ed625744b48c5705ee0c7c40e87991236305262bc0e5004e008c1a3820b18e224e44a28c57049d1e46013802512ca32141ce876f06462574410879112262ab427189550816173c5a88704990f2eac013802505f20c7c40e881f10421e643c78791123621044898c1512d21dac3b78c4112ca25743908939155a187c4aa4c6192221ffa5d5c7bd126a009c012835106a61c5449e893905f20c7c40e881f0f321e3c472891b108231044b4875109e22eac3a787010416085c34285990c0a2562620c76f12ba0ba43b58c61079130ee4b087bd126a03944a685151882321c4a48c3b0a92259261dcc87129231243c788630052008c3b88c3b12b931260148027004a3122643c029004e00940118b1f0a1a106425089450892218c3c7881f063e2d1c17c893c97f731cc5fd4b47804e009418f8b4305ee25045a38344990b009c01289650eea0e746398b75064531063de89350a2a)) (q (ReplayFast.packedGroup 6 0x182274dc8ff0e19208647c88209d331d342648c7e9d2f158c73c4e958cda190c23b85d8921f243c47a4e9383520dfa333c6670cd201ba748cab30e813a3e13f837c8f671ecc03e4e8d884623da745c5e9064d3a2614e831a880b112c22683d508093a1e16183269d0b15a43a84e83819e0e9418e4e8182fa0c723d7c05b113a1eba73fc56d1cfb132427b4e7b8a7e294a73cc2f901de0cac68984fe9cef2ed4445486591f221942254e499c921b1a73ac7250e7539ce2cd8a549ce31e743bfc77f001539be14282d88f03016c3c0881498a7314c1be485791e2215a736c2bb064d39ae142837c9cd30e1c6b84e678dfe33ea42ac90710a939960ed82069cc707840ef837c9cc31a1420c86029cbf16bc3024e5d8b2a1b3a487c911121e1cea72dc6ad0ed139663428c769caf08742d185ec956f2adc03e4e55850e0df2729c5790ed1394616d820b04cd393e0d9859691ef23dc2f54e4d8c3e1c726acc64f1c9522f63638d591179237e22f83ee9187237c34288c30be135be2648a5291ef1bec27e488991e6247444488f711f224846b7874c9c971b24724c73b1c8f2ed446c4e45870a0df40c28acc9c8701f43d9879a9c8319343674c338cf230ca42dc90310b538fe3568a569c7b17142e5859d080138ee1178342918323e446085ec9c730c041b14e37846a0d2a71ac7431c6714cc29882b3030a2c1c0374e31835606bc58f4bef837e33ec1e58bef111138be2118e2d8e1233fc27f4e2b8aea1d42714c5f11acb230446188f911be24844178d650e9d389e1da8b0e9c4b1be45ce4e238ac2165c710c48509ed387e035806d0755385e3858b670bdd2c6658c8db38062177223ec47d097533e63b78ad699bb0c041934b8d85ee1c12473c8e70e012c0e0fe85da8dc3337470b876f19f213bc37085790eca1d845c68b030d5602441df81ab1b65337670b8cf90ede1a8c6de8c070c2a1d8c2c185030c16302e0208c0a8dc3385c67c876f0cca1a7466e87630dc20dac5818647002e31aa6f6c3b71bd9387635583b90ec5385e2c08afe99ef00b401884e8981b0aac1d546e1870e33e43b787610ec616042c186e10e3a1c6c2888515181a0d3c1e082c90dd61bc433d84ba981b0d5419283bd1c2e024417d898512f226244ba8047037e03440948bad981a0c72370c76f19f21d8c3b085810b060e1c30a861b0c421b8467b8325077a385c04882fb007e010c4cc8985132a25e42cd8d1d175a262267bc3c1059233da70dc2fb05f2285270cc51109cd1b86370873e99f31dbc67c4e17930228540488e15877e160c3b24e0d83ea383469c4e1393420242708c1ab0a1d36ce6d9850e9b63006c00e8db09c1f061429b47b392061eca706cb75063531d62f58c750b85382e01681890cf9343e3808d0f09ed3826016803109d5381e3bc87609c0b07c41cc82fd0635380e03e80f90f7223443e64e0185f60c6a6ffc3b7069537f63b587609bf71dbc38d4cd58e4a33526fcc64d1bef0ba43674df5884626f26f9c8d71be30ba43664def8cc61bca45ac8f907e222d42e14ded86120d2a618c0a301421a6c618488191f222026f5c37b0e09377647c88b48fa723e43e94d119bba248a434cd1110d137a60fa8b289bcf190429c4de585d20f3a6f1c59b1a6d378647c88649bbf244c41683289067212c4194ddd95e617aa6edc641070937663438d2e9baf01fc02e8dd5818605a26e9cb4f0e09374636183ce96af2d5c2224b4f926625c45a74dcf80fe0174184830d02d1373600d84350226143a6e5c39d063937262cd864f1925371e18487049b8b1a143224dc38d0a1b1a6e0c2f715b136fe19486f90e9d36f63b686a30ec136ee2118db989ee17ac6dbcaf3111d2d165a288bc9b6b2db43a64db38876006c00e83eb1b630c4c3824daf91ba2112686c6211a19361605180a11b0936b66138d210ea136ae09f89ac9b53028c050864d0d361bb268dc6851a35369e11486049b4b0c246314da38c221812446c8f9111a13da46ec8df11b9343668685ec9b43108c6cfc4b50889367633a80a301421dc46cdc61b0de536664888273106e0d826cbc6870846365663f874c9b2703bc67d8d919a260ca26c7c6130bb136361948af7064d1ede3db807c9b17108c27e4b6996d21c226c4c60f0bb1361e35687609b0b1a1467b4d838d3634ca6c0c76d173535fe17c8d7d97420ca2453c8a9114d35ee2318ac306f614e26bcc5d90bf60fba6bbc287070935d634e87689ae71a743bc4d71818e0c726b7c6f709f535b637a85ee9ad719342ed4d69876e1d8a6b3cc7b113d359637c832697272e4c4874d638c9a1a743774d618b3632ea6afc07f12e204ac05c81129abb2464413831a9ab712d4343874d0d8e246e48d8d59923a235a6abc6bb0c85355638689d89aa70e3c4dc4d518d0e2ff26a7c7750e35353604f809d0212352e1a881449a9318644d84b158b6e2c526a3cc971371351617c831a99e710646794d43818e34ea3c9c7930c9a23746664d418d0a1d8a69fc76d19f134f6084887e9a770fc42744d3983ea2c8269bc1f50b8d34d631e83849a67028c05087711a6318543784d2f8b5e2742696c6110d7534ae32685c29a53034418f4d278ea234961938d23924220b647c882c9a43248468fc8f9118134760fa831b16ea2c8a68dc68713a234662d786429a2f19943a04d1580be) (ReplayFast.packedGroup 6 0x2a92791c4c909f53c8678f875092eb0e244ba4f1f8e5a1cac5184f1d8e5a1d4278ccf191e3715742b18a609e3329b42ac8a789e2f09ec3234f1589d20f8c2864f138a7e29d2788c5810b06005a787c38f07913c361438e449e1712cc2568ac89e1303bc27f4f07835205aa782c04704a53c0e29f8a789e03020c03f858a9dff30cc037840d0bbd3bf616882d503cd3bee119860c9df30a1c33386449def199c3214ef5811e1274779c64b054e0a22778c4a1093a0fba777c043007e1432776c1ad02313bae4fa8df713c53ba60d481689b6700bc6d94ee7896a011c2254d619506284c5458d61145117ee2c284a50b16022c0d686bb0bf61432772c4a50d761626045858c8b0b162404685849dc70224042858c9dc31b5c36f86429dbf1ca43928a3c9dbb16d43824edb835a045276cc6f70df213ec689832a9daf06b408d4ed58b62180a028c09d00a13b4e4b189d900dd3b462d4840b08c613ac32182a70a6e19b454c4ecf801a003c1894ecd8a7e29ba765c9ef01de2872764c01d03ca11943254ec78b6a16dc00f4ec59cba399448e4eb3821e0d12732c3950e7539763938729146131861508644935314fc45649a587ca101c4c849a18c5a18124cec3950e52193c4c28c290e752666189803f00820d224cac04300821832279c4f30655264632182a70d05263632289898bbe24ce0ed8932930b07d45954981943e0d444f8497d88c6116c4bcc41109c525d617d897183ea0c6a4b7ca1706160c3447549678b52102c4a9c46307dd0a9e32182a70c9524ce1518202925b0c0410b832712532fc41e4491d8a7e28c2488c1f31641242e42088d91cba0f42484c5b118c1007e4af801e9207253c48149019296240247cc93f11f123c64b388f091df258c47748ed92d623b2475c94711d523a649b88e891cf256c47348e592ae2392468c93b11a122be4a188ae915b254c456409192660242454c93311512276498889c807b00ac01e4033925600ca41ec0211079241e0178e64920b0b14759405180560142027c02b009d012e04a804a80930254024404d812a0132025c0350095012601a8048809b00d40264091925a024200bc0170121005600a80908027004c048401f933a007a481c98d003d24064c4801e91f325f400f48f1934a007a477c9a1003d23b64d4801e91d7261400f48e992ea007a473c999003d23964ca801e91a325e400f48af9302007a456c991003d22a64b8801e913b25bc00f4087810e007a042c085003d010e021801e8083010400f403d807a007a019c033003d20f6494801e8113022400f403f807e007a02dc83d00b5002e41e800a8f4b20f43d2407d913a01f23c4c89d0f1121c644e88708f4722743d147ad91a21eb23c5c8d10f151e1646887849033234440c47f991a21fe23d0c8d10f41169647885a48f0723c43c147ef91e21fba3e5c8f10f951f1647887c48f3f23c43cf4731920e1cc244bc907112d21be483886e9017241c40547ed920e1fb23e1c9070f8521ee481887a9013240c40447f392061fca426c8f910991efe47c87be912b244447343e192220f820ebc91103ad212e4888894906f244441b47e9923a1fa23d8c91d0f611ee642587b89077212c41d47d990961f623ddc8a90f7502de45480b6912322a44484731920a1cc243dc9010e6121e6485873090a32424398470191de1c02427c8ed0e01213647487008fd3239438047e791d61c022d2c8ad0b491f9645785a489a721e426947e390f6134a1f0c84d07c11efe42783e08f7721441f041d78fce075a3dcc7e903ad1ec63f281d683371f8c0cd40b78f7e02da03ec7bb00f91eb63dc807c80b71ec402d47ab8f56016a3c5c7ad00b5002e3c5800a8f131e2400547858f0a002a3c1c783001531d62cd8c749af316c46bc4c61802e318257bc03715ed2aa601c8aa89b9b005c6e64eb5804e3ad270bc59b1c2d3a562d48e949d871cb43a94ec18ed61cfa75fc72d1829389e0218e269c6f0c2c71b4c798b6631e258bc043162d03ee01b80fa962316bc58842eb81320baa06ac02501a93af6396874e83f3009c0fc40fd806e03f207cc03701f1088e01c8222844300e4110422580720892216c03b085910be01d842e880700a4201440180521002589c5b31625012e011804a8093008c02444b7813612da026c02300993aee3928aaa9d731c943a74e6585463992759c0a11d6511f6051847c9a9b14546a64c318c1e30c2621c043188533be30c8cee991300fc64444bd814612f221cc043087110f6021843c887f010c21f443b808610ea209c0310825014601e8050897f028c25f44bb814612ea06fc02d01bd038601680e085e7028417941c5813e07120e3c09f038d013e01e804e961f010c5874113807e044a08ac03f0229046601f8118822f00fc08b4239808208e208dc03f0235103e018840e81c700b407142f581420bd2104c02f0411070e04f81c2847b010411e423f808208fa11dc041047510460188410882f00c420b4207805e081a102c02f0409080e0178202875f00c41d74eb78c3e1c8275ac59b0b42168c3bdc00b03f21dec48187ea9d670a8417a4eb180da0ec2757c4610a613ab62bb85309d5710dc3064ea992361d3a753c4610c85126637584990de53a9623085af0d5e190a751c5af0c193a861f186089d3f30442cb490f921e1c3274ec20b0832))) (q (q (ReplayFast.packedGroup 6 0x3d94548490b95160ba430a8a9089af26044858f511fd6135c5eb855d14a629dc7b48ff09fdb152c2a387a89f7b0bec7de4f698e1a23d45ff8bf90e0e0bec0fa8f691eff0c7c26dc6fb09b6171a26bcfb31ea23fb47bf855d14a6135c7f84ffd8a2a1c6c308861b14e229cc7fdc6870e9d32d60f581f119693cce43387d489af135c0fa855d138e263c4a885911e66210464d44d785f6135a5bccba912e9135e37d81f509b2135c5bc4ff996ea0c7a7fac50d0a1610d4218858b011608ea7f6cfed14b63fce29d8a749fdb248c46e89211fda15745298ff314de3fd4308861b14e229cc52186871fef12d46f84ff58fa61c6c28a89ef148603442c888b29fe7248441089749fdb3fb45ed8ff19f3e29ba7f7c4c5098e1df27f6c9270f2e247c41b892110420bec1c483631c020f2c1b083c91682052c0f581f1012e0b7413b88110a7a1eba7f5ca071fd314ec5014fe18aae039458f4f9d870e1d043268ccc9eef13443c149819eee3e744858f511fc2260479a8a6f1fcf15745eb40fd8f6e1f2c07e4fe58cbe016c46649819ea23f945378a7f0aba14443a8871f1242249c410882d0f2e0e2466d83c91c0226041218cdc9fcb3d445ed82fb0aae157453a85110e3e2c7c0728975071220745ff8ab910820ca466d8a1d06a227ba7f1c3d5085d3f8617d8f771f3a13544858f511412281c2ae83890ea2248448f8927104220b45f688370f2e0d8c1b08cdb0296053c4f185131fc21c2c5074fe193c60e2417d871f06a20f24700831d13fa0a5473681ef1f053f7e288871a9fbb273c4cb8ac89fb707d47ea4f779f3a3ddc4854fd9808e3f5e0df81269eef0bec54b8a1315063ddc54a851112ea0e245ff884107920ba45488c0715163d047064fd597f22ffc2e38d43063d3dde7bb8a829fa7144c7e6c1090a153e767ce8fcd0aba3e7c53b4fd1899e22527e7c21504222a9a7cecf9d1f9b3e7c54b4fcb87120c727e4c51309c53f1e0f48c969f3b3e747a88f9f17ae2a4a7e2c5dd0bb23f0e15882029f83321425d4fbf82120d127dec3911f7707c418d4fb584a609440e582249f3b242c7a885110e361c7c30d86111f6a29dc5088a97151e2a242ae8f9d0d0e289c3a68351124e27e43cb83891f730ba46564fb7896a248c46e8df09ecb3d945144fb58a221c6c27185d50e7d3e1e20a87a69217242c7c38f9f1f6729747d8c53b14ed3d7e7af8a509f5f0fc40f48af89e430bec1ae8351143a3c841c48921124e20844168797198a38027d6c2391f5700740ec8b189f532cbc3a64fa38a76295a7c3c90b1e323d447c38f9f14ee29ac54b84c91f461c6c28b838913f23e9e60a8cdb1f4b1e5c4934f9d8ea2085c7ce4fa38c3618445478a891f43365c5264f9f8cd61cfa7cecd2319b93e6e17483c89f33248448f8927104220dc3cb8f97863a0d8c66d83cb02de02a40c78f9582a603543e287de9f27247c3a64f918f8203527c7c4a308713e362d386110c053e1e48585b91e323d4417d8f87152a25a44d38a1314da29e4264870d11ea23cc5ff889518f613dc27d83df0712325c18e81eb014e1e243f28423149d3e2e2ed864d0cea2a445278f8985d233327c3cf191ea23e1c5eb8a0e9f0f3c647a88f7f12422fb47ac89270f2e3d2c41b8bff05f613541c48f8599b60c741b183611c020f240a5814f039a07c416e8f8381aa2d4c3e04f8188160fba7bfcf510ea13df62d385d89e6f125425d490b9e3216147a8835d1e6e242c5048a8305f62f5c53f87511242249c410882d0f2e0e2466d8e01079227c41218517064e260438f4f7b85be1b32485c58506ba242c79b4f798e060d127bbca131e6b203c4ba490b9e323d444858a6d17b62812485cf5112163cd27bac0d50f0a1f1a7b9c6150e393dc63c1880d04ed3dbe28b8f6d86a21c7a7b5c14f1581242e2648f5105f6242c5098f4712ee24e417d84d50b3a167c1c48c151242247c4938821106e1e5c1b18cdb0296053c3be87c101aa0c727b3c7c50f55242e7a8890b17b62a5a79dc4730f4d242e79d890a9eaf12d4225490b9ea2242a79ec09b012e165a485cbdb0e7e1d0c3268665070e2a44174890a9e6f3d5c79b8f2b1e7a1cbc5378a0714ee07d47b38a75071238927b3cdfd18760b5c35686b314e629c44e483bf1eca28724e4c9c9002e004c00a88ac9e7b3cf47a78f6714a6294452d84c905f61c3447a88951c7e1d827b3cf6b14d228144a689c3131629840fa84c31ecd3dae260853b1ed325444c789c7140e29d40fa8f678e1a3ccc47a4f6587123d8e174892c9e7b3cf47a7cf4f14a93d862018f5d8016216279ecf5d1406294c5288a5d09920bec6fe8f3d1c7f166c71f4f5d9eba3d7e29d8a609ebb130429d8a0714ee0bec6fe8f3d0b361ab45384f5b85f622527acc70d14e93d5e3b28f379e6e3caa7aac7830fbd3d4e1a8871c9e6f3cdc7a8c72d0e5e29e279bcf191e6e297c52a8bdb14053cde79b8f4f8a7629ba7a6c7cb0f6d3cde29d8f369e97247c3a84f49861608ea7a3c7511e8b225448f4f438b963d06326873e9e7f0bec79ec701104e25d279dcbff12e93ce6005885e9e6f3c6479aca7917b6281a799c2fb17fe225418f8e010b3a167c06980cd07221df4798c5470f4d3cbe2cd8894978f085c5e34f2d94a615645284f2b945a14ec5184f2994be3c9e29d8a7897b72f6c4ba4f258fba) (ReplayFast.packedGroup 6 0x42b61928521212a155c80650ab937e25242908a5b0e1a42a617d839511ea23cc5ff883716d6153c1b187510a9a15a484150a7839a0a3c13b50a589fe13dc05980f8a147155c2b18fd31409428605384cd09f5427e2558596a13b155c2b18fd314d1426e0638e18a133144428b89eca12f009401187bd0249425650c89eb20f22942849c109028540868108aa4a1230bec1ca89d7137e025404d870d11ea23ec5ff8867063a031c27583f1211f11344dd508d904a2fd4092508b9c023ef4844c1eb1581421e26680af09f5421620584e2a1070bec7de831d0f1602a43f08152a1032ffc83fcd7109cd41f62a4816e96933ef41498b49103941ee0698320a0f314547e64787a0ee07ac3c3507785f6401c18e80cd02a541d657987e6a0e7166c68e5071891e13da5f2c1bf17c941be33a873ea0db1064222501387fa112265ac59f0b3a1dfa5d7c563205d135e2d4901282df0bec26b8baf02de2a5c65a890b13f141ae26284c70efd41a64128bf51046219c068804707fa22cc833c595089941962d38f8d086a2c62831c1df051140163c181950fbe054a65ac72d14220bec2908cb515260e2482c89751502418c5358c151242247c49388370f2e40ac80250638a2a416c38d8a270c3618445478f631511416640e8bff16d630543a88a6b0aae145428590250212289a812c82b123e0ca43a88ba581ca2e927b2c7ff049932d639689db13461c3447a8bff072332d464b416f975e135c0b7872d14261bd41c482fb07213d0e06980cd0f4e1eac3be879f0422012c1274391949e347482f416f87220bec0b789fb12170e2481b416f9426416454a89df12d20bec2908389121629b42608f43145205bc8038fbd1c020c740f480cd1eca409482ec975150540962cc8a291fd6404e33585da9fd7186c3088a911ec62a2a7b2c38905f6213441c8843202505be1c482fb103a2ffc55c883510820ca41b1902b07960f2407a816f05c640927a1c90b14da13041c482fb06a21c745278f4303ea2a0c30d861115222a2c17484b508460f2482e88430b3237847f5844492170e2417d8f650a2a416c38d8a83145225d440e8bff1572210419383c9042e242a830c4c114d9417e7cf8a82a0bb225443188bf089609142f74f4387120bec7008823103a2b8c46e8bc10fd2417454183fd1e85417630d861115222a2c17484b5049a1794366505b8a2a3db282cc9df12d20bec290870d11ea23fc5ff88370f2e401c7de8389063a0334809d0132056054c1b1505786160c344765055846a10dc8115053812a0264129505186c60524299504f84e61912826c2bd05860932825c2c1159132d638688f316d61d442b385690e9e23d45ff9007106e2dfc0f881eb03ea009c17d85471fda32d43d78aa5112a1a4c16087e507b20d8418c84dea0930f6444a50479fda2a92662c8f311fe2ae43cb8cc49e9b0ca47438f4d01f541061f885dea07326d44d68d4d13890e461c89039208e41044218743070e16441e55047872240e4820904592421d42821c3fd0b9540e681681f506ba1d442ab904320721cfa821c05d00be40ee1d58742a07340e4719502da05a148481d50419042325a81fc5a90bbd40f62a38b530f4d40ee490891f106e249c3cb9004a07319ac4ab50059042401c17d83890792380418e836306c20b7417181eb019a2d721c8c9b1127640141c8503781a2336c81acc05063940ce55990278b6e09f432243918ea2249c3cb891f106e24844108389127226bc2908e0120560e448135031a04e1d42817c4c109f540b6493879720570e24814c1b907950e461c882fb051e0d82813c9211042401c48f883705f60e241b1831d015240960a990138fc2151c3c5500785f60e4c7fdc0d306393c964938797123e20dc490882105f60e241b18361063a0f24054815305723c925d7c4d706ba2ebc39689e1200e2a5a5d7c4d71ff62ebc8098a96a047005c0098040a0272844549852120253f0e2ee85d903b23f0a810c7dd101609dc1b2901f8152054a80bc5a70cc6405a80ec5a90cde177a80dc047089940662d390178c1e176a809c9db13463e5c3a78751092215a48094baf975e284c54a87430e7e0e1c8088f998cd62a0a5d7cbaf1f32296a80ac65109661b1a7ccca03130e26fc7cc85690ace404e386900391ea23fc5ff88370f2e38d617d838920052ebe5d787430e7e0e1c7048fff0ea2155c71a89d9202219ac4e6501183ea203c700500f83ea172a7ffc5211f2d2ebe5078b8f1c1226c45d78e329ff7135c2908fff14ba284454b900d0aae158c53585111fbe2c7c0728f97201e2a0430d8611151e3fec544500f8e3e0bec4ba8389103a2ffc55c88410652336c513835113f140367cb8750a0172a3c3438a889f2f249c3cb891f106e248441082fb07123e5a804c89b0aa93ffe1ae8fff13c2401e7078a5e9fff3ffc4e0894b1f3240162ab8e328f6b0b043da5003863a0d8c1e48cdb079602a40b782dd200303543e287b69c671d0c719873e9f330bec29083891f321d427cac0a91f293ffe1ae8fff1c1f1cfc3358e0e9fff1d0c39f82b306ba01741d54e0f8e861cfc1598e091c6a383c0c4806f160e14dc05d8ee89c1f0acc70484eb08fe104403783e51c1d3fc62d18aa6930320ec49344d79302135c7944feb87e207a47b4c66b0bbd3d9628a871b0e3e184430d83511516)) (q (ReplayFast.packedGroup 6 0x2e3c52d8ff30722443c5c78a0f14b61cb48165121a19e0d8a888c30d0e09443e1c8910f2222283c53a91190e5a275c4cf84d5124e1e5c48f88371242208417d8fbd071240ac71a836306c2380418e807b0296053c88fc1eb1f05447630785a70cea176a88dc77702dd446649391178f2e44561c48cdaa22712842c55111971e0e42887c52109aa0e44886c72d1f2d442e25a910982f2165a883c30b160144161c38cbc87231cb41c88750a207082c5e15101808e112287fd0e50a6d43f60d48536a1f70c2c87cc5b70e0943de2358596a1eb08dc30650f384620d0a872c1830176037a801c48f08890e461c8872d05f60d742ab855d20062a4c53a8533029243bc87250f1830613aa877c2fb0712336c1b190e9906e2102872c55d14ea158c5348557212227dc28990e517fe4092801c70d11ea20dc2ae85570e5a0bec80190e9140d400e38688f50ace15a42ae839109aa1cb4877898f138e400a7f1c04708963f8c22650ef906e155c876c72d21d70bec874c533029243427abc03b006a3d5c4c150e7842e2aee3858abb19b9439670484e70a66031c0c180bb02d20c7403f838715661d12870c2fb21c143562cf859d08e62b023dac2fb063a0d8c1b080cd032e1ed21c8c72d21aa1d442ae898f138e281c529839114e9435639690d50ea1438e3358744a1c30e4c74050df96e220e286ec36706c60a441609046a1b711cc3d450d98f2e0f3a86bc419089543562c885570e5a0bec299814907120d8c41a90d3907e0f2a868c38906c50e4638688f517fe1cb41c850bb83d60c7a64fc2fb0726327a485c2fb121542be024844aa1530e5c39d829306c13dee3478f7a9ffb1e5c0db4ff586020ca2790c217157b2af43854bad88ea12ea0dbc38f19b505be0b781b7175a3c0a762c10906920d14185830d1fea26625d6c1b702de2eb429f8a06975b06dc1ae816f1dbe153c29f8951131e271c854870d14ea2eb440e882716d624648578750975b14fc4e3898f12a2153c83e82fb072a0d747008fbd130a07ac5378f2113de42cc3a8891f176a20dc762836306c211cc5d64f218a7e3c844868b6b182a3ff45304f218a2e14fc4e3898f12a2153c8578f210e3d41f629f854914a5407e60f8750981f295c3438a58836f41f46078a5f1426277c4b4852105f605bc1ca835d1dbe153c8668a95217620744128827157220d45fa891906c60d8439d82930a9a1e2c3f090cf065228a47b789fb149e011c0938125036e407a867c195015e054a85dca5f219a42ec54a50c58a9a2eb285dc39505f60c74063835d1dbe153c4ef89a712d2153470c84e709d629b428b83f113f6293c06480472116132c20d90c51f7a1ebc4088e0103d60bec1b183612176420a866c80f072a0bec18e8fbd06ba3b7c2a789df12d215345b887ab10721f141b1870d149e420c05488fd032a063c06a8bf5008e049a865c4ab083e112a864c4ab083e111a863c4ab0889431641c8de118fa111c2c784f6a1871f740a950c18f162262825c80f0639303e83e852102de0d7476f8c0f2096280a85fc5170e3d42f600b801321730054468504b927226bc17d83950a9e412c3a88921123e208441b8e01063a0d8c1b0828f039a02a42a687af0f1620443f090bb02a5412e2a78977135e0bec1ca85690ace412c489890d104220d45b5831d06c60d843a780a90f69412e2b18a050ace15a42ab854f12ee24e44d782fb072a1cec2a6858f20961c3450785111c32138c28480c707e2106418e8a01216f208c4338444a0970bec47a88f317fe20dc5b58e0106c21d3c14e904a981f0d7476f8c0ea15702a406a509d802a23ba848ca25213a27da607d0ab0a420bec1ca854f212242fc0014b498c223f7a001c54f05f60e5439d854d1692000c3a88921123e24944108837114e2d04700836306c207ac79e8bad8f5e4302001c70705f60e542b18bad181e000c4d989c30a2238648128cf1818e2b6a607c791168233c449e40038ad20e5439d8b490a9a153c17d90af0f16000c01b897b0fc20ca40a9882b106e0d8a5d6c5910ac6155c17d8395181e42dc04a89c31fa6386458f89ab018e03945d68126a16f16442b185690aae0e5439d8b490a9a153c17d90af0f16000c01b803513161f847e9815312e60d8c09387d31071424629082fb072a42e485f852105f60e5439d854d1692424485b90bca183420c40890baa16f42dc6278960a173148417d8395217242fe489890d104220d45b58e011f7a0c741b183610e9e1d440f580a9058215a45ae50b98a420bec1ca873b0a9a2d2484890b9217b1d44490891f104220dc5a08e0106c60d843d381eb2106202485dc07704ed42e61ca85570ac6164485b8c0f981e25347e98934a16f42a485790ad8e1a267a855d0ab215a28642a790b5937e252429082fb072a42d43a88921123e2084416883706520d8c0ca854d210542d64c389bf1292148417d8563215e42cc5288bb513d6145481250ad930e26fc4a48521215a153c80690b38ace15a417d8395215e244c4868821106a2dac18e836306c21d3c858c0c90f6942be2b3856905f60e5439d854d16921ea43d78aa5119642bc3a78921123e208441b908306c542be17d839505821a3c1b0865d107220844c24b4985f62d22856c9bf12920bec1ca90ad0ac63054490882118fa3ef418e854f214215347b3cf6701a9) (q (ReplayFast.packedGroup 6 0xba489fc59107a140ce8198a129c9f284c3b88a9105d20e247279129950644a44ba513d8ca2194c89dc79f0f5544e62e3911b87e2138a727ca130ee22a4417483892252284c1c48e0103d20bec18e80c72236297c64789fb0ee22a44174866b0b52176c3898715079201445278847028e12d44538e4ea26f06fc06a511b94261dc454882e90712446c894cbff10820f2288dca130ee22a441c482fb063a031c819505d896a108c27b8ec59d8a1112819c2e909d6139c28b89fb195a210c6f09032998b000c5098a950e1a23d45ff905d00062a5c54a8cc50e1a23d45ff816f223644a464b512f896611c4363504183d24102894c1e90cea0d748718e1f202316a42ef85db0dae3e2e54f840e998b000c5098a95152e0bec0b7911b07124044541870d11ea23ec47f8bff11ba1e5c64b91290aae44544fd8f8b1fa633145144f8b8aae0e2417d8bff063a031c64b81e90cea27844b58f190a6214cc275874508ee061403782a513c225ac2d48acd0dae3e2a894c00314262a54894912ea26b0bec83f5133818e139a897c9fb07120bec897851309ce44c6063904aa25f0e2417d84d5134e25a4536870d11ea23cc5ff8c7b192e0c740f590a1149e05f406a87c10efa44b620d9076a2530e24424c70d037e212447f511f870e438a889c0c709d5443605380faa18b169c315503387e240cc52750b583d22ba2859c51309cd428e237900e8f0f075413b439190420c72001c78700060e442a48a028723000c3c3839507221cb417d853f140e42cc3a88c150aae281458f80e5216a278c85189fd06522ae42c890d2a16b047489350b389aa443282cc06f1f2f11dc29b40038f0e0e44001854920b21cb429f8a531f2e153c3a88c15216a155c84a5099881e177a82cc72d0a7e41643a885491f2a1cb42a7853f1292261c85950599f2a0bec2a783951242247c410883720b22cac7de836306c207ac862500d98520c727cac549137d000e3c3839507221cb417d84d5201a15742b490990a9e000c489890d104220d418e8f9506c542662ae872d00063ff448c4d118d2210846888c2ea01b1354396853f201941de26584f6a0b300940138320a06312bc2224fff98fa14027c1c09b1e153c96465865c9d8b31ec4304a998c221c823c3c3910e5a0bec3c389af12ee0e2454c8a031d8a155c2ae85670ac6281448589e30a2a41e428589fd01ca40941948bff106e20cc80387b5124e1d3a762cec50a76281a762c939135e148417d83890e5a1d4448f883706c2249c3cb892110423804815828f206131be63e882107120bec26084f7210e40bc42683df032a07543c187df20ed2a661c8878706ba2a642ab855d0ac6281c5028511163e14cc27381a5017e439406e8168953313543c3816f072228443b88a0d12761cb41ae87511242247c4928927104231f44538797222a278c28b8a99140e3c944fe835100a2280425a8c6f140a3f4c76281090a1a38c48894f2585f61cb41c4883706c6053c0a583611a4e380418e82bf03a20a3c7c14a998e5a13547ff478787221cb417d816f15321e1c4d189db14ba0e2448589f9213215742b485670ac629ac82c91290a2a401c5138f251d7a409441b87b4a1330e244b289db0e5a0bec3a88921123e249c41088370f2e3ef48038e0106c20f240f582dd207941961a88bfaa043130427b47878e5a0bec3b887871c6a0e2417483c91086210441f8821106e2dac18e8e011f7a0d8c3a8874f17ce05c40f581970aba1a3c4c789c7204138d652c8ba78a7629ca3c3c521174e38d4490891f124e20dc3cb90b10f0d352e08485151a951e1e410872d05f629641c4902b079238041b183611f7a0b743c34e358a421cb417d8e351e3a15a41c482e90e9e0f2434788431082208441b8fbd063a38041b18361015205c40f58b5c9c6b148439682fb14b2266c4e989f507121d4460a874f17ce155c53390790a2a288c8128bff106e401c3da4ba7974e44643968c150e9e1a143438e3510420e2448589751c02294452b8a5503d23e1630890649c6b210c88a4ba79216296254cc72d05f6135454c8ba714ee15741c487511242247c4938821106e1e5c7c24c6f899213ec2cb80e518dd2e9e26a8e35174e248448f892710421e5c84c50b187123e6a84cc8370e5a0bec1c483cb07920c74700836306c23ef40de82dd0152447a5d3ce3502de0e443b8872d05f62e9c1c482e90ea20f242ab855d1e32210c4f78b1f105a3f4c072832914392e9e3968ba714e538d60b7839122321dc439682fb0ea21d3c5f3855d0ad2263c4e38a7307124454877868f10861eb441087e1193e0c74064815295330e4426a85211532443471a5033896a406a71ac9db1346135439682fb0ea230545f385570ad229ac2888b1f01ca40cc4fc8fd3144e0ca48129059157220dc41f8e34a0671cb43a8856917ce1d3c4ed89a30a420bec1c4911521de210c4208821106e327c18e90b106c12a6629084d50e5a2a64886874e95330e4429084d50e5a0d74342912d221a38243a88c150aae4264298853309ce138c23b83e521ca037406c8a9902d2017c8198084a25b148426a872d221a43bc3a881492257155c29951298aae158c83c8a6aa24f38648728532a1fb43f4298439182de0e443998772a24b198c2ec51238f8a0352887c5df205b24cc3244ff39266176a1c8d10f0722) (ReplayFast.packedGroup 6 0x7dc45783870f4e0c243a28fef127e193426f85c316fe1bd48124ba597ea229c0918ba50b2d3e766378f9d0e360044006800f0a2a23a48f4894b242e23c417b922d8e860e1c81b522b928e0bdc914c1f5244d3e76006800f0022485c4788c6f23d21c0c033802f1f3a481a913c3fd16460c7c37d8b80a4470044007800d0c2a18844738de311a13e7663791e9129600340078011242e23c417b8f9d12be41cc1c38d169f3b251c63791e912960ff4006800f0022485c4788f9d0c32239c2cd922111d2034491192259e82170a911c2f71176209c5f1831ca443145490fc3530e3d3e764a38c6f23d2252c006800f0022485c47882f711a207d4174921f11762fe441388d91f3a0c6a90fc3fd1e82403a90ec2e90499486e10b824ca38b193c8e252199912023421d5093805a00ac849521798de47a490052158df6137a909c59d0b3e2b02839c61b20e6255a6b6c2171ad94846301920f8c121ac411c4ceb898203446758cfaa41b07d4174920ba36a210c1e45209828e050c0cf81c2a40f255c3359098a40b17bc0768fcea407193c00f52018a92252a637ce0912960034007801118de47fe2a488f0a0e70044007800d0c2a188447388d120e6251a8fec3ff23f70fdc56051f985d223428fac6b5012147be29d88ac98df47bc4b5894f1c12252c637893f0982158c17b8d93126e018c016802b0022003c006853b115a47dc8fc813d027e1c5c39f87430c9a0e1c8fa51f99dae046c0d28532a3ef070c0ce91e30a6531be4a791ef12d6158c704894b05ee24ac010830912861cb41c48c151242247c41b836106c614ec63751f3893a14da8f7c06500c61dac3a191ef06120eaa8f7c76b0e860e1c39f864d129e38244a584c100c60044007800d127e47cc76783690eca3b5c8f191f511d203bc0df8cfb23de224a8fac2f70e0600b40158011001e003409f813d0e320d4c6d9894711a2255c0fa83fd06362dd42e551f38ed61d0c008800f001a155c2ac8dfd0eca22b41b482d723e314cc0d383c0a3df1f648f6c0d1024547ae35a8762a3d3144467b51e78a76252a8f2c1a10ec9478e0d181c2a3c3070c09e51df8cde19b403751dd89fa36de6db85ee988b311422551db842e03bc2118cab23b3224c419832ca3af10a42158aa6a3ab0ca48e9c8330e01474670787430e7e0e9c1d4847f00dd472e15791caa39f057c29b51cd8ac23c228e5c18507612b6e1948adb105547261bf82a50709471e17c91c5873a38328e1c38f1ec5470636391bf96c21c2a8dec39d03ea46d28ddd11b0b8546e638280bd061e010a6efc2f91bbe3aea8dbcbf911b146d66ee8821236717148d8c6fd063546be4be8536a35b0edc1be51ab87fa130c8b4d1690b8546a62cf82fd10992afe0f78abe966f16bc59b51a78746196c39d51a58b3e0bf444a51a38e4a1a1c3a7864f2343247c5da8ebaa33f1444284519d82fe0a5c3d4519b834a044a8ccc4cb083613f28cbc22f069e09b28cac0c923270bfc18e5191873a20846ee83230636033c06486fd05fa17142e386590cb6463e1f98ac09de71c0c779518d802a005c01f518b89961dfa8c4c50d0942310a8c3c4a3188536262068d88a11f026c04a908ea30b0fc48895183a14e0d828c0c0d120953656346841f1b2945fe0e781f8972b2e544864d6b83d235aa8bec0d1024945ee6448704a11b009401187911682423449a51798fb2224a792c7af1e4920ee41d8918a2ef053c0a580d4a2eb0b841e45173908242c28b8c3e3082145be1f4849b087145b668f916b98fa45325c0cb8109bd437e86f8360a2d32b8c3f35167806a00e44c9916583ea093a8b1c09b01321b328b0c68f0e9d1a0633f8680a2bf414c0fa89caa2bb106425883f987f211128acc5a922b1456e46c86c6a2b300bc0188f68a2af309c52b5155807600dc27e507b85f60e4c83d5153958e1e9a8a8c3ff0ca2403a8a7c97514dd4536211914b8bd61bec27b51498c2a1c82879c30b21e5451e2a7854d0f4d45161cb91418cae1cea89ac29d0e7544a646a8694a1df06fc1e750dd86020ca47a680af21b9433610b8cdca107194c36450338b4608442f64ff39fe619127f5c4e31d070f94727c4770821331629990e509d505be0b78003198a284c7278a95072a0d7476f8e83150626740fa89851522208c4138bff15c62464420873b0c9a3fac0db89fa9fd7152452f896b0a2e139c27180d907e22d64545869b0b5e1c1454f864503ca2652741ca131c9e2a541ca835d1dbe3a0c4138bff1232210439d854914be193439989e112d606dc4fd851709ce138c06c80dd08161034476806f0b5a07fc2ed861b0ee93a0e7418fbd8a92297a741cfbd1426393c54a839505f613541ae8edf13be25a47f58517103e27ec2ac85651d06153484190ee9fd70e5489a4fbd8e661dd435e8a131c9e2a541ca82fb063a293c26a8fbd0b720d7476f89df134e25a48998517103e27ec74180c90a9a1ebc84588cb0996106c27b888b176a197439d4e4f8a9214fc8664cc58006284c0b78a97198a1dc4548838905d244a47278a130ee22a4417483891fd62ffc420913e9fd7284c1c48e0103d20bec18e80c71c9e1dc4548903314be323c4fd9141108637848a2866b0b52176c38a8feb14520144084851502854516536866b0b52176c2ef861107e2293c6d08a8aa287108c22251419426))))) (q (q (q (ReplayFast.packedGroup 6 0xb8474386cca4c705e41e54ba58022003c0068265003e2e9492bc4b511d540460de839b07952e96008800f001a491c47f879711f623749218265003e2e94367910507912e96031800d0022003c92b88ad23ee2e9492388fd114e38244a589310042498c7f687c911e62ae417b832901ca4044016802b1cda49942cb81b9037e24dc07d813f09de1462932c011001e00345d288ef248e38244a589310042498c7f682f711e62ae419488ff0f2e490c132801f125606642c88aa5079612441c38cbd2381498e008800f001a491c47f879704ca007c930c2e707320f2292fc68d0ace1d32835c1ef20d549761b78288a4b7240c2bc88aca4b30b8474386c8a4af0044007800d0a760cca921c011001e00347674d958ae63652808c011001e00345d288ef0e2223d45ff901111f20c244a182f7006200b41c4831d019a490a92ac6b9012149361ca890ea0230044007800d202203d40738903126e4934929c901249f144c67b524d8022003c0069011014e02cc3818031005e491c47a8b7f09be1524478894707fa3da44ab5235819a0c72808c2f7248e23cc40bcab906511b7634291c084cb0044007800d174a23bc17b870d11ea23cc5bf8ab91c12252c9268957249e24fc194901104ca205c26380a709be0ff4475426584ca00340078011249e24fc5d288ef0e1a23cc55c82f7064e082c381802b005e083c10e893b12b6185c13586dd0c09404692689571c12252c008800f001a2e94477870d11ea2ffc47982f712620084262859d0fd2404440a92511fd9205e91a896b001a003c008924f127e2e94477870d11e62ae45b582f7126224ac01087830efe205c8088e850e9e2f9c7438aa4a49f38244a5923512d648f61848943071248f2926c00d001e004492788f10e0600c4017924ca0233824008800f001a2e944778265249e23c438688ff0f2e23cc55c88f517fe48d44b586bd05ee019c017872d115e199480883090e8a255c49f8387064e0c6c1e481f7048639b4175525183ee0e6418d524f8e6648d41328ba50ee548ee743874ea46b0994008800f001a1db4767c4f511e1345e142864489eb0044007800d0a920cce704890084cb491c479923b249e09944b5876306621d840d783330b02024470e8ece866748ec927826512d61d8c198893f05ee2ae4193820b065231ec3b085570022003c0068703126224ac010894f01ea03dc19984f708321834473821f043a475a199c031005a0044007800d0982490a132c703006200bc91a923b248e23cc55c88fb10ce23d45ff8bf905ee0ccc68b893f064e24fc927923b0022003c0068ba506ae382413286171296251c47383fd0b36170c32686ef095211142f484f49a2f0044007800d174a23bc17b8309128638241c48975129624ec8c0834d126d0cce91d8011001e003492388f315720ccc5b588f5106e2ffc92782f70e0624c4495860511ce166c68b88f90612250c704872d07123af44a5875117ce225480384c30f69345e008800d001e493c381923b248e23cc55c83330c0a239c47f879705ee00ac0178327042e24ec13582db1a2e0f22199c2f704160ccc193893ea49f491c008800f001a1a744b5868511f623cc5798b6b1d7a22bc184893f09ea1d3c37a86850022003c006869b0bd6239a27ac41915722dac008800f001a0bdc194875501ca155c27a850f1205493633a85dea4973fbc3f485bf09bd492626e831ea48f0044007800d174a491638688eea47700c4016800d0022003c91d924389d6240291dc011001e003491d8d17870e0e7468b88f0a48307d4671523f835e06a41c0523b801e00340088ba511de0bdc91d918111d148ee007800d002248ec4b58063005a00ac904923f1206490409e91e5a3c647940e152418a0a041c90b8760a47f0044007800d174a23bc17b802d00561c3447988ff157231ec3cb923f027a039481785570eca0cf4194893ea47f06cc1e5520980c600b40159208a4770044007800d174a23bc17b9181126e48ec47c8309128648f63968011001e00345d288ef05ee24c4495870d11ea23cc5ff883716d6401c1b1874f0ea22f9c29387b4a4770044007800d174a23bc17b802d00561c3447988ff15721e5c19483cb2473039491bc1b3027948d64ab86630bbd48ce817894ea4572fac1e552178d561aa40484f9d9672211a6d9c6030c121a9c11c4c6f9bc211325d2cc6f1f3a2e9449b8515240e1c546d98946a40f018c016802b028e050c08381c29b6731bc8f4894b001a003c008921711e23e743b8801f096a2e9449b85150ed625ac27782f70e0624c44958db30e42255c1a9835111a224fc0fa82e9240e0334069922b06360e6491888b111762fe455c879711b20ca41e786cd03221a347a6523183ea24c4495802122a2484c591522f8b3a167c3be522b85ee208c5ff8ae3204a1bd4591520783ea0bdc7fc922a974b0034007801111d62e94006800f0022485c4788c6f23d2252c3818067005e0ff49034ba5801a003c008921711e231bc8f4870300ce00bc90382f718de47a44a5800d001e004490b88f11f3a1dc40688947174a1c5c389922711a241a60fa9069063d489e032802b005e09b413882c705e92e9663791e9129600340078011242e23c47ce80d1037e1dc400f82f7128e12d42a3854b0ed625ac498892b00422e9445c8847104a489c88a831d03de) (ReplayFast.packedGroup 6 0xca4415883317f22ffc47f924504ca0044007800d06a61c1463188d10b5e255c47381f524922d6226dc4db001a003c00884f511e224fc62c896b00c6070c40b893705f224c4495802d0056008428a88ef128e1c3447988ff16d62ae43cb832901ca04f41ab92330eaa15a42c8856707960f3c1cc8e6d208d48ce49f82f911e62ae4193820b11fe1e5c47e88a716d613bc015802f0e9648cc8ea81b907960f3c2cb838705b612d43a1874504d61b7c4af52338d0a30b4348895f12b616bc8f3c6170c09475649f88f315720be474388f517fe205c498892b00423d3455280cd1fda0e6418e44db927e31644b58817126e0be4498892b0022003c010800d09b61454477870d11e623fc5b58ab90f2e3a143a8874f17ce164474383cb154a0e647f644db801a003c008893f18b225ac03181c3102e24dc17c802d005604fc0728329105620b4419892111fe1d442ab924517f2205c49b9207127e0be41328011001e00341a987050a1223442cc8419112a318c2d7895711ce07d426d8b2898b3205c49b8c59001a00440078579115a475428991e6a3ab099440b893700c6070c3828031005a00ac09f84e901ca47544a5520186fe1dac1d851d5801a00440078c590af222b491985990b0202440318f07127e099495482f90e5e475262cd20100c6070c95b838718b24a444b14c5987360e6440b8937249e252c49f82f9005a00ac017870725661c3416d83c711e62ae4194832701ca082c09e835718b209aa89dd13b0091316607282f90e1a23cc55c8e6d11fa229c47d8af304ca24c44958011001e008400687050a1e16642fb84190876239c2418aff0bd6411c00f819918b14ace38384ef102e24dc49f82f9126200b401580210e1a23d447988ff16fe2ffc55c879706520f3c07281b9027a0d5c4a382412566001426380cd09be0c7c2a383fd0f564aee3f781f8a56724c401092b2a5733fb43e452b7a402018c0e191f8a56b12342f551f989de205c49b893f05f224c4016802b0022003c010800d23f20ca4072813f0a2a144c477894b0e1a23d447f8bff0f2e0c6c18e83cb07920a5405381b925673fb43e480faa3f30044007800d105a20cc42188ff07924914008800f001a14543709207003e0d4c8fc520180c6070c40b89370022003c00688f12566144c90052b3902e24dc49f82f9005a00ac008800f001a481c09f80e5256635f447752b3873a205c49b893f05f20044007800d06a62344194882d1876210c7cd801ea4ab1adc92a52b1859a1912957c79719354ab616b83c4a5570b4404852a9915e4a9e14283b907094a961ce82f91242249c410882d0f2e0c6c193824325470e741e452a185f203dc194508983e242227fdc39b1ff54a7e2b9841f09ed4a7667f8c90a53724fc17c80e506514a661bf88aea1ab24c449580210b9643542e352978d0a155c3b0419f805a00ac0068143028e067c08d52958c321c82949c3b106fd4a361428384902f0044007800d102e23bc49f811d06b20be4015802f037e1c3447988fd11fe2ae45fa8797064e0f3c10582db04ce2344123812901a20cca767c55919f5205e006800f0022205c767522d8ac2427a40bc00d0022003c9468903102e251c8f4894b01a206fc49f82f9206e0e1c3a18011001e00343b887130e2e007c91388d118230ba445983cf17ea211a40bc93f001a0044007928d120647a44a582f9245a40dc1cd83990ed625ac3b8801f037e205c07280eb126224ac008800f0042003429d8fed115a143428584a10aae15ec04882b71e162a942cb8c11185948b60068011001e4a3448191e9129624fc17c922c902f0034008800f251a240c8f4894b01a206fc49f82f9102d4a463b58742a51b0044007800d251a0cca947c3850c661cfa946c93f251703bc0df82f901a2205e09188170f9d4a2638f871b0c3e0d52834c0d120d14a1e092882906554a1610b9283884639e2940cab9113d4036806873aa4ff08e4306527d89ba111293dc8530f36012c0688400a4f30ca40cc8750a4ef196485151418746450293ac0eb065140c61fd9030a4e71c3467f84fca4e304a422184b6a4df106c55350dd8e5a24c449580210e1a23d4479883716d62ae460a926b0e9e2f9c86e526d92ae2cec4ad526990660caa92dc60b12b5491e64888e6a48703dc27d523d8876143a919c011001e003426184c124b5478610b8bc997921c2a5d2c49b0121099693489371c12252c92388f318f60034008800f174a23e491e896b24da48cc8f08685248e23d45ff800d0022003c5d288f90612250c704894b200e23fc3cb88fb11ba490c132801f12560194031802107561d1432686c70d920b84173902b1f0547869348937248e23fc3cb800d0022003c5d288f90612250c132801f23c20d3485888d0a3c3018c016802b23c204f48f18768a46703940849232a3c30034008800f174a23e4031802d00564782936d23d12d60034008800f174a23e41849269126e490c0328063005a00ac2ab83ab0e8a193493686850ed20cc48f0c3bf067a4782936c00f001a00445d288f90612250c1c4924711fe1e5c47d88dd04ca007c3638593079548f6704894b0022003c0068ba5247a23e2935c72d1d0949a6704894b248e23d45ff8011001e00345d288f90612250c17b80d11f9530b63468c2ca4cf1a342b9875482ef0f3c0bb83c8a4cb)) (q (ReplayFast.packedGroup 6 0xc4033819f124e1e5c839419f8062205c49b802b005a24fc17c84db129e1d044b580670652039409f81b32542067c2b18931125600440078021001a30543aa86f71d0e41cc42188471c12208463e8bed114e252c38689631c460d4c55288d1033b3eec7f640678062019c26d894f0e8225ac2b18817126e018c016802b106220b444888431c12252c81780e5047a04fa018c4db129e1d044b58563127e205c49b82f9126224ac016802b004200c457c870d12c6145c4a58947098206744158831105a2ffc448884312424044817929f0a8e478c3aa80e501ee1ea409e8aa5036622da0cec93f05f2205c49b803100ce018c016802b0652039409e81b30386067462c89270f2e481a62cc063006200b440b8937005624fc17c84db129e1d044b5832901ca04f40e1819d036603d419392a115f21c344b18517129613044a380670ac60994498892b0022003c010800d1d7e1d544578e8706fe481c1c38843104231f418d929f09ee072c9374af980ce24fc40b893705f2018c016802b11e623fc55c87970652039409e823d836631640e14031a3f208f426d894f0e8225ac2b1893f102e24dc17c80310022003c006802f0a2e0d4c38c894b128e23442608c7706520c9c07a821712b62be44ab83fd03ea397c34287551242249c6ee88210f2e40447dd90d498ef20c441688911242324427b875512b61064305c6850c1508f626d894f0e8225ac2b1893f102e24dc17c800f04160c9c418882d1066224449088ff182a1d5438686f70d0a258c27b83530e32106463b823c80cf24fc40b893705f200b40158011001e0034714808b0356068409e8067041608e4193835310663a6c47740679c52068440b8937005600b40d5813f027a022c032806705e60d4c8fc4ed78b5e181a033ce290342205c49b802b005a06ac09f813d031a023426d894f127e1d044b5856305f224c44958011001e0084006894723f2145c1a987171296234403384c10d0a1d544908821105a31f47dd8ffb064e4a7c2a38213159138a626d8741102e24dc031802d005600340e1811b078a4ab409f813d011e0b2416991f90e2e019e4a384db102e24dc0088067087212ec714893b06a647ba714c93f0e8225ac26d894f0022003c006824106ae1c6430586f111ce007c67bc423042e1a1c714474189b6253c40b8937005a00ac008800f001a1d04457925323ca49b4417883111ba224467b894b1dae13041dc83bb0122046c09f813d06a61c5c38c894711a208e490b87610aae1284648925aa42f0044007800d0d0a485c7fb801ea40312d43664cf7a4a6205c49b851719ed3b5e923800d0022003c3a088af24a6479440b8937005a00ac76b813f240204f276bd24724da20cc47f800d0022003c3a088af09b63b5c0d292330ec94806132806500c61c5c3b18765240206a49495247a4da20c4448800d0022003c3a088af24a6479426d894f102e24dc016802b023604fc09e85170e2e252c4a387630eca130492a8557248d49b60068011001e1d04457925323ca136c4a78817126e24fc132802d00564a8494d813f027a145c38b871906a6252c4a388d1251e1d0c478839d24da1d8c3b2837f06fa12940d492aaa4db0be4498892b00620084017926ca51f0034008800f0e8222bc92991e5005a205c49b802b253604f409f835311a2251c28b894b0e321c5c49f84db129e4a8417c8931125601940318031004200bc1c383b123ea49b61dc83bb06520c9c04880f5042e084c241895b154a2be44ab8cb51a3947d63b18765094a47d4900c26503524a3a8f2c26500ca018c0e181a1033a48048f25253801a004400788ef0e1a23cc55c88ff0f2e47e4839c93f102e24dc17c8063005a00ac19480e520e604fa7ddc3991f7547e626d91ef9c121462657c425195e088a8f1c3990636437614a83c89d030e6c74050738366070c0d08c59833a481a4a1c39b037a48aa3a0c93f09b6253c40b893705f224c44958011001e00341c487411202250c28b88ef128e1c3491588f511f623cc47f81bd03722ffc4338ab90f2e380418e8cdd06520f2405382431cda03543e087c70f661e8402490ca92870034008800f0e8233dc48047418022003c00691ff0022003c0068817126e136c4a1819f18b2258c1a988d100ca018c1ae83ab071224fc17c876b0e821c6c3269073003e0ba4496920d24d931661c48817126e00b4015870d245623cc0d98ab9253604fa4a1c011001e00344a191ff00ca018c1ae83ab2521250e26d84d50a31136e40b8937127e0044007800d249e252c8f1851511de1c3447f879709b6250c1c490dd193615244b581b323f223c226dc011001e003440b893709b6493c4a58c5902ca47ba62cc817126e136c927894b0022003c00691e30a2a23bc3869253035e0eec4b58c590e5614cc456525384ca0dfc1c38817126e136c927894b127e0be4008800f001a478c28a88ef0e1a23d45ff831d019a0c6c47f879711e62ae40c684ef1262008419483c901f60a5495c523384ca01940318011001e00341bf83b10ed64912903c2650022003c00683cb19360e1c94c51e3902e24dc26d810700c600ac016813f23c6142a8eac51309d1136e40b89370022003c00684db24a531664798b6b09de3a143a78be723a9136e0068011001e24fc03181c3102e24dc17c802d0056136c903813f01ca) (q (ReplayFast.packedGroup 6 0xe8c712400d84ca003456c895a8043069408a401187fa2e1449d400f8a961e9a006c02b102e255c0188011001e00340328241069e0d3447788e90e1223d447e8b7f17fe2fd4704894b01a247d4031831f001a00440078031005601941a788ef069a23a4704894b102e255c120870911ea2dfc47e8bf517fe03448fa80631ff62fe42cd81ef004225ac2e14021902e255c498802107fe0ff43d4879d009a30da031c0d1102e255c49880210dfe137c1ff83fd07ee018c3cd87a7009a06ec09451f5873207dc19149638846253e264855909ed0cce088812d8af6142a048c20b01ca0d2a032c065129e0044007800d11a2205c4ab833312c604b4477870911ea23ec5fc8867012223a48f488ea825b0ccc008800f001a2344015803106a204b44744333801a0044007833292c700ac0188011001e00343ff8bc111f61c444b1835111d203448fa4091902e255c008800f001a23442cd802b00620d444778709248207d447a8b5916462ffc048522985c607cc12644698b8611a422851e988460ff4880406580620044007800d11a200ac032896306a247a4474894b025b06fc06891f50fa222cc4754065902e255c008800f001a23440fa859b00561c1c384924106b623d447d924f17f22dfc5ff8bc112962d640328091a3ea11c41fb812d00c60242913c8f11b6b1c243928db4a3eb205c4ab81f517f22ffc69c8b5906460c7c14f839b23e9488e4208cda974b011c5d251ff87120bec70651f5902e255c498802108e20fdc03187a6a12704441a5503b874a033c1914947a346007a27ac4c909e924ee0fa92290dfa2c8a49bc4a905b61bb2495c3f30b3a171a031c92b00420bfc017c2fd0ef900ae0158946805b0b6c1e4402b80c60044007800d005a23bc704894b102e255c018802b005e0ff438888f511fe2fe45bf8bff0f2e019449d826d045e09c447382db0b36324c59181ef03ee25ac0688319126e48dc9364f4381ca315a4afc20b04d913d62b684fa80c70044007800d005a23bc38888fb10ce23d45ff8b7f17f2205c4ab8e091296018c4af84f51276185c4a388e707fa166c2e18b23053a07bc4b580cd01a2034c2398931125600843d487a70f3a1df40248ba5883a11224b5cbff16fe24c4495802109be1bfc7f784731ff61e9a27ac011001e003403288ea825b205c4ab83f707fe07d4498892b0042034493d8f430532094a048c81712ae07d4498892b00420c7c7dd80d11e85019640b895703ea24c4495802107fa2c8c80786fb0dfa167c2ce847309be3fec7dd915280c70044007800d005a23bc38888f318f623ec5e088f517fe205c4ab8e09129600c413286bd00c6234431281f505d225d412688af041616bc1a183b507660244357925480c71af401688170c4600c41328065005600bc923402d801e00340088e09129600b44b591ff00ca018c3b5903b0ed600c41db91f4805b003c0068011006238244a5826509ea23c45d2871d005a23a40968347041623ac0068011001e205c4ab81bf01a2424c459893b24b61884473801f183a231c904c79717c9424e3e9884317c904b60df80d1102e255c13280e502461f445fc89470e0a0ff42cc9224805b0034007801109ea23c45d2871d0e3e205c4ab8e09129624c4495802d00560084849812d129e251c09e856307fa03945d785470a96222c4478c7d17f2237445192230e7e007c32684b5199a1b1c2cb82e705c21a340dc8ac8974b0034007801109ea23c440b89571c12252c016802b0ee2007c5d2894f0982495c49b9209025a1c4c4a3813d244e0ff407288d1175e222c5fc8b7f201e137c32980cd02fa48c292bcba5129e158c008800f001a13d44788771003e06fc9558597002200340079256a55738244a58ba5129e003c0068011037e034427a88f10ee2007c498892b0042228c44f88ab0fa62dac3cb812301da336c1e78c2d25530e641709046974b0044007800d09ea23c43b8801f006238244a5881712ae099484988e901a206fc5d288a311561f4c68f8797024603941a3820b079e3074174895b24b624ea5d2c011001a003c84988e9037e13d44788771003e2e9492b8596a5371be43a64ba584ca00c4006800f002213d44788e09129614ec4568705212623a40df80d10ee2155c2c785330a624a6c3ea88450246445407288af068a143c0b283b317494a6e008800d001e424c474801f102e255c4338af325361c4c4a3922707fa406c468529b902e255c008800f001a1c8428484190bee309c473529998d223c2949c72b0ada1d42947c76d0ec949be264855909f504b6018826500c604b40e181a10689424e0188515212549b640b89570b3600c4132834506860394084820b129e130421191dca4b700c4015802f232f18648cb5237806200b40158341246e0f3292ac03104ca0d1c30680e5083210dc4a79253898213f2923c22f1c7647bc13352338a62485e2528642a42b1acc2be8768a40f064c3a851f98d5a18328f7c2c905e947b611d82d5256147963b486d70ec94566169823aa1ab06fc8f650738d0e392e174839d1c953da61e4873b1d372ed44204e5f8e2223ec46e8cf49c530a243254c7784160d2a62cc4cb154d2be60e981cb063524fe15d83c8902f0044006800f09ea456447847418b523da226dc305098e225211ec0a71581067e1fe92151925019e36283d08063) (ReplayFast.packedGroup 6 0x27244ee89b909c60fc420885c307ca193429b864926270dcc3a2531181ca25b404f809d012624bc26083fd09ee137c20c841b018e05f4850813f135a03bc09089b5089a11ac304820b045e26c40f9824ea60b1c344798b6b260a2774984c72518294c1e552839f0f514c1633584f301ca1c3447a8bff16fe17642ed83f103d236ac4e084e7018e339c1914dab813e027426084df018e03446d5488984161822279c4f326122702305c147028a02e408d44f3a60e4bfc4e88563180213ec27f86fb08321c34479888915721a14305820b09e626d411786031362169c982530f98622752983d30726124c3627189c0a61719ac4ee53098e1223cc63d8baea60f4c1c2b18d00a60f158c97f89d10e1223f45fa93070982270420585d50c26169c4de88890d0a191427389b1018e4c244d6804702494c263a480d902de22a414389b8a60f01844e685630e12222447a88f30d0a2fe463d84fb205e1bec4e084e307e210446958a9ea60b1c2447a8bf909c627341f88d36a6071a1c3aa530198f62dac64886f70ea14bfe2b192fd8e1223cc6fa8c7b16d613dc37b8c14a5f714cc4e452f996d64a4a97bc22904d54bd62e386fd063d4bce33684090c86128c1f752c98c264b22978c62125df0d3c38e44f38dfe13ca727ca9f1c9d45661a3915906894bb61438648a5d71e3446a4acb8b6e18c41588acb1b854ba6187831111f14b9e1dc92e58d6a1da2902cb2518f6452c27b84ff0d221bec26584cd2409452e5928c7b22954b8e14e831700b62254466865d8b7a1972970c57b25bf058c29952dd8a22138a7bbc4cf1eed4b6e3a1873f075219f296ccddd104246c42e352d78c2e4b561168604a5a7196466152d1936a0054009801711f14b3e2c8922aa59b1d3c5f39207057a2a92965c327144d4b2630b8682a58f00a401385caa58b16f48d851f3a3e614ca961c9ad002a005c00988e8a57f29948668a2ea56f082c30f89cd0c3227444de862113aa4adc95f52c18e5e225295fc7130c42017c030861f0d061d0c30c80810ec64ae411f92bd83c243e295cc05f00ba0edc1d552b78c9a166c34285ed1a3e236c66752b38142027413592b18e32099a955cce7079549761738ac8805707dc015507787aa41da923c3f109d6031c0948441137948de32686c10e8a0e1c1e851df936a474617c8326a3731ab4301400d801a47428c6c00d23191a060068680a0ab00348ef4e91801a3a42811c00d237138ce0068e329e1b003482a4eff801a408a77cc00d1dfd3bde0068ef89ddf00347864087801a021a771c00d1dc53b4e0068ef6810b0034042403f801a00fa4ccc00d133102260068088808300340204e45801a3bba021c00d008526560068994986700346194dc3801a3912333c00d0ccd19f6006867c9637003458d4ad3801a2b4a037c00d00dd2b360068acc956700345594acf801a2b3a5f9c093125e1d4e06881bf23ea04a47f6879d00990dc61f483e3003601fc0418703086a26f42c385371bae0dc41bd83770ea627743a187590c951d4e38187530c9a19223a9c73300be01740308b1113aa12d42a489c109d6138c06f85171da61de46a091c08dbb003402080430e061b7430488e724ba491c47288eb1b861d0c3a988ef20b2145c3b8876b120623a400f88ed084612d40df8563184e2fcc2cb4753801a370c3a18753248e010402187030dba182447388e50c9a021c01e870911ea2fe459081e9246e01a469c88d104d61b8c17a5237801a1d4c4548ab29b8700343a9924724da13ac4548dc28dbb497492387530dba145c389926d24f61d0a6e1c18915651b766e18743248e1d4c32688a9246e1b7293dc4eb0312037a936c47f082148de33d8e0b246d1b7600688eb11de1c0c0208043003e188c25a86dd0c19370e00688ef248e1d4c32687030082010c36f8709003e23ec46e88eb0c4612d46e1860ca4bb1d4c271847f248e1042927c2e921dd491e3358752a46f104427552318e5615b43a65059801a491a3a9c00d2462007c381803f00861cfc82c88ad246e1dac476924f12d61cac287855d0ea6240c4908925099231f445388eb09ee00343818041007e010c01e8423096a239c2cb8609036606fc3898715028a23a291bc00d010e1d1492b90590e060224477923709d6192492dc47708c9495e152925ca4ab0aac17a5237901e495282cc00d010a1d1491b873f24621c0c01f80431152493c3b58b5f0eb21d7447789950e1223d45ff925509d6139c92b800d074e0dc41d49058a4af003417b88ef0e1223d45ff8387063607a41898e1f13321474381834d082218ac2ed5255870e0bdc6b8524f801a021404487770b1a491e2888eeea4630034042803f0086022439f874519b21dc41c388ef246248dc2c6887f109223a291bc533160a06140b4523191da22b47f3c72b1fcd47e6151828892d700344b54e0985f22e725c2c5af23f125ae3428687132a239a4adc5750ea9255e1ff83f7157d252e3a28e6909d5181e2d7869b0c0d2446598842908a21eea0f6cb21122207b249dc215209a17b20c9c0ed09f6064c09141f383e607b60f68ac09263130426f81f504ca0fdc18f83230dfa0bfc0bf85c50f060a7c3d54817801a010401f82f705f20bec47c8dff115d09960f782fd063d019607781228023034400840638b5e1ac468b40318e761bd42e2402ba34e)))) (q (q (ReplayFast.packedGroup 6 0xac2a980d3098225b4049892f23f6255c99351fb81a62fe42cc8093125e170c2e387350c9e4b8a2a9c4c112da024c497826509be154c2a891fa8a8b020c040807f0b6e4ca407189d9139a16bc4e8870911ea2ed401588f318f623ec5798bff0b6a22a40528b0b0b3213ac06380bb0172099429989c90e4e4ce44e284c9112a0bec4dc8545266d4ce62da85af24794cde39387030b32132444a82f9136a4cdc2f784f7041615b41a583b713c14cde4b68093125e10a4996532980c24c7a993c0e313b21c2447a8bf90b322c8c4de532397fe0e940be83229617038c4ec8b0b13c21c942ab8bd6a53b4a743844ca189c613ac06c851c961726f465085571a6e15244e084e309d6038c4ec89c50e1223cc63d88f517fe031c28e80d91616274464886ff1b9521d643a84b6a61b138c7da4d37810201fc041857919af14fc4e44ca187ce01849934b298e1223d45fc8d3681c74c3466b87030b3201842dc80e313aa16bc4e893230a2232844e289bd018e108c2db85b5115202e499493370e3218844d8915903ea2ca44da53298106020403f932300c2335c2dc8ca10b6e16d445480bb0b5e27444de8511138a108c98f8635265214dc45889c918f6253a99bc0a301421bb437986850d3a1dc42f589e113ba4cc6579892319a94c8e4e080e313aa4c8c66b87130146028499b93310ddd4cde07189d52646335c38986d10e7e36aa99ac557266713046dd532381c6275405180a126461bb4998c6651b554c8e07189d50146028431793230de5376638b826e81c716e466b85990142027402f80e30b5e16dc6ec89d1040e144465989bd1382170c2e38dc90c9a07d44ee89b10e7e4cbe38b871304e137664e289d101c616e42cc896d012624bc03085b70b6a22a405289bd263e108c9948dd913ba193c9698bdd0b8607dc0f783f3265b1e0c2a787aa9bb31cfc3b589e11bb2309c2b1932b9a421d52994c9d1084616dc02f85b9040e335c2cc808100fe020c32686350b8634e41fe89b113824acc28b84eb041608fc87285ef199614dc57992b71392248c94989e081c726f40308cd70b72038c65089c111722ce41fe9329135a14544e284b5088a108c697532980c216e40718ca113820ff445c8b39170e22c4592808100fe020c06884df0982130c4e289c9096a111480d8419136216bc4e885b919ae020402f85b70b6a22a410392b3041608fc60e810f16be2782650d31f09d5038e45c8b39170e22c459285b919ae166402f85af0b6e274410389bd01c6144428b89c5135a108c25a85ef0896082c02392b31361038e02e89bd018e270407183fd0a2a328426f4cd780c2335c4e084e307ce4c9e2d48410a57306fc1ce8aab1d360f2a66bd2b919ae2754991c7711b55335e2d489cd2572335c4de8d2f0b32152499289dd0d0e1dac4f04df59bb21d5266bc5a9139a4ae4040807f0106193432789dd0ed61d142d785b70b6a27841c389d11152376466b8c2715e6248c75e89b90eaa155c2ae8ae51391335e20c8df5138a14242868557020626b40df8cd70ea94c860b38536a57316a403085b5257225e44e052b9939a4c844ea932313ba1cfc32692b913c237642cc89bd264b12d41fe86c7236e170a991d2b913c24c844ea89cd234634ba990c061263e138c4e08c691b5534366868d210e9d4ae638d859900c24ae44ea8c070c3627444e689bd263e138c4e083fd0a92277439f86e10c9a1b444e285c30ec21304458855718f632426b1c0a30142358a95cc5a92572277403085491382138c98fc3e708214c362d489cca5731d0c38f873f0e3617343178763139a19341c392b9136a483417c89b106a626b498d903726194c765fc888aa6370f9c9365319912a20ac57052ff89923d149494fb58a9227026f2c9c11b5715244ee4c41873a412a2d2c09f013a01fc30544f381420274117834d04dd08364de871111fa224410685632259083662084f301ca4bfc4e88dab0c2626c438888f311f6219c5e0931b0c1e27544de896d013e0274049892f0b4a031c053813f135a03b40238563262237943fb8783041a033c06887b31f6a270417284ed0f4e0fc4258901a9bcb26f497f89d1188236ac30789d509e6039430989b10e2223cc2d285632622027404f80c7027e26b402380ed014e23ec5e0896d01261edc1068de48b4b1c444798563188213cc97f89d11b56184c4d8871111ea2ffc2dc896d125e4c6485d87830b4a133405887e9063a1c941c390e313b94c664de92ff13a231046d5860f13aa4c445b584f30c2626c438888f517fe4c6485d8de4841b0b7c1068250a1770bf485d531992da024c07993189bcb25b4497877f0f9226f497f89d1188236ac30789d526222dac98d8613136213cc4b680930e2223fc3cb8de501da4c6698c87b69bcb03e40c88de4a6374bfc4e88c411b56183c4ea8613136213cc4de896d012624bc07b80f50e2223cc5b58ab918f64c5c2b1912d26222a9c98cc68f0ea94c5e181820f064d4c4663d8b6b253e1a34982c6f70e9936ae4e6870911e62dac2b188f517f24c144de84f316fe36ac4e093150ea136ae07283fd1b554c1697f8d2e98834bfc4e885af137a4bfc4e884f30e1a23cc5b58c7b11f6219c5e088f516fe2fe42778083260a27342b1931113824c543a686850c06310421c5315939a020403f808300c21bd439587250e5a) (ReplayFast.packedGroup 6 0xf1403386650c86191423192a90a66155c3a886f90e5a0ca44dc80e5050e22a418880c51cd20dfa954c07f00ba4aa400c828702d14aa6040805f1152059c14451038aba312286bc3e9087542d605180a10de21bb433287729b7f019c30b860504162e341934bf387fe27545f989d9171e32664da80810e9201fc1e2806701061d3c75c87551d7a1bd439589dd0aae26e44e486650a6214cc23181671bae22a4143864506fa1a6c1c389d10e16382447d81e915e632640f34bf387fe27545f9874f0e4a277462ec77118d12fce1ff89d50c4226d449085a5905a2084050809d05f247442d28bf3041627044e2826b216a38625f9c0a1013a0be48e88ae1041626b41a9826e8b4b20b441080a1013a0be48e8820b04d609bc0f483531a5226b21ffc6bd048226d43a4896d012624bc1ff89d90eee1c2c47988fd11fe2dac55c88a70f2e30b42d281bf17e60f2c1e7838705c21edc55287f718ba1a1c36082f906520c9c0738223196a072c6714c5d9d721d0c4ee45a593b21c2c4798c7b15722dac47d886711ea2fe42dc89ad0b4a270462e8dbf0eaa03942ab8563138a144c2854c5d935a30b4120806712da024c342868f0d0e274462e89c50a264c544de8e850ea212d43d985570f36142402490d698bb019c2b18c150dee1be427b9103064d16964ec84d50b4a271428c820c8b4b090427785a513792fce2b481b918b9169638588f316d630b447d886711ba23d45fc8093125e12d41fe844d088a01243cd879d10b61694217868723824054329854b0f511696049892f0b3a24ac649829d1fd90ffe2dc83ff0b4a2fcc4d683530a2a4da25f9c5a50b720ffc4e089b512da024c040807f125e020c0df93670aae159c2b4855d13922fcc42183cb25520f3a5f9c11d00fe37845f984b507fa111420c850f1222044a5f9c8210fa609045f95367837e4e4c4908925124e20b445387970a96165c1e784b3095a4d9c9cac2f924e94e4e03387510eaa1cb434286871372274430c86050e0a180c1148311086a22a22d2c5b907fe27044da89c50ac613042d289ad1b2633ec37c939198fa4e2e4908c148b4b16e41ff89c1138a1304120811d137a0ff49c585a4a71f3fb43ce538b8ac6019c5b58c7b0eaa324427b868513a2106430c86028b4b12d42b1896d0126227c46b883f10c240442cb8547089a11140dc8049083e1e6c9b387b30d1e1b321ffc9b5137a12d49c589c507fe26b428b83530b490ffe2b181bf07fe4e3644f8596a717028404e808100be018496e85111c32104400e83e30a1a357c39082072713186411f8266a70f037c9c2c0bd0e094e0e3268aee9ba7019c2058dd28f031e04175538180ce371a9bfc39d26fb0be418e537b85862a929bcc4c90ada32429bbc0670e09269620589a4a6eb0a249b9c6bb0c894dc66e389b8a6df082c11789b126db011c683536ba54a1d429b4c09f013a01740a38145017203829b3c96d012624bc92ec2e124b94d9632b82e70d913d261a28f4906912f3e1db8bcea6c7082c8e853618cc62732698c0a301421a8c698535f8c221c728f4d1e908464814430535d8c2a2cda9adc68f1d714d661cf8657121d4d5e076857509f541c6248907098e70fc4639535583d2093a9a6c5330a62118c6eb8704a68b1c943a64dd78186375c99dc30f11514c9e3948e64a3f70ba47824487890e12443634df588c614c2697c68f15492a6e3098a9a8c6b0ba41e8454580ce186467792b30c0626d410584191cf10976306860304ba18b21ffcb6b15721d4437c8ae080cf019c69740e387fa2d92033c54513ba038c4ec933b0e1223f447f88a70f2e37d44f093270c9a1d1466c838713aa0ffc4d681bf00cd0ffe31a89c11bea27842db85b511520ffc2f1808100fe020c9a291fa80cf019c2cb4df581c6276431a89c10e1223cc5b5933b1bea152c9a689bca6a706fc47f879726a31934955534f870e0f2a9a6c5a9139a038c4ec863513821c2447a8bf90a8a1664049892f16464d2e649854726930a747f2534799b227829a2c53b0af227229a1d18101a2311a9a0c1e91c114cfe29d89c8a677155c1ff85e301064cf499d8508a67b0fac21d533b87fe178c31a80e30106147c2db85b523f622a299cc0a511514cde36083c8922302fc29943ff938a4c9c2a289dd0b5219343a28387139a038c4ec863513821c2447f879711ea2ffc260859912da024c497891116ca389419183ff07ee469406980cd0f061eac994c299079124462d489cd01c6276431a89c10e1223cc63d88fb15e623d45bf88fd098216644b68093125e170414e81ef09be11cc06980cd0f561e9c3c184150a762442993c5a9139a038c4ec870911fe1e5c47a8bf90b32170c59085b70b6a22a40528635138216a44e6896d012624bc80889569e0319343608745070e0f2231ac5a900c24c7c31a4b0b869609741a246358c6a15144ee84eb09c616dc2da88a901b226b407189d901061c2447e88a7017226f428e93390aae3c0469f8cdf13a918d62a289dd09d616dc2da88a901b226b407189d90e1223fc3cb80bb0a6e18d42a9c745070e336a2a8c167070515162d48b0b01c62764040807f010627342d785b70b6a22a438480a511ea2ffc2a289c10aa2154c4e291fb135a03442a189c915ca26e4971c2fb072a0c728fdc1032479154e07189d90e1223d45bf8bff176a)) (q (ReplayFast.packedGroup 6 0x82c5ef85c4956f03f44de820d135a06fc2b184ef07fe1694342874912da024c49789b11932011c45b89d5156e27442119031a40a1f3c4308129230a112255bc06701460284040807f01061854378860308720f8c00d8dc7022a138c1e18717068922de02381bf05d212d42cb88a3114a20046f088dd04a6406c2e08ccc849327446c28daa841b1d241ff80fd041a27446779398841b0ffc07e83510ac616943438d8513aa27747da809f013a145c3908147028a26f431080c701ca0e7421189b109fe07d44458bff064503f610689c50ac6276407e92fd13a108364ec80fd13a21c2447a8bf90b3640c42e1846f13b203f44e8870911fe1e5c10689ad037e23d45fc9031164232a447e8bf50b4a1a4c348868712da024c49788b70ad201f43d983cf0796206c3d382eb02f6092245bc9d901fa274438488ff0f2e08344d681bf11ea2fe48188b21195223cc5b585a50d261a444b68093125e2adc45b87a6956f03f44e8859b13b21c2447a8bf92062170c10689ad11fa229c5fa85a50d261a44343896d0126467455b92709b07020403f80830aae15744e48d830a6549c60df859702fa49c28cec9d90e1223cc5b5919ca063276407e89d10e1208344d681bf11fe1e5c4798b6b0b4a1a1c4ea86930d221a143a4896d01460284049864d08e61bbc3b9873308e2197c46488b7a33a1eca238c299053e0f42106c5a501fa274434389d907fe042410683ff0212276407e89d10b4a1a4c28989bd26de2702106c70911ea2ffc5fc859b013e0274049892f027e0514063834d23ea26c40fa924116b20c8c238839b073a3f9207ec9d90b4a1a143a4870911f62f0445b820d138a276407e83ff0e1223fc3cb88fd114e2fd44798b6b11f6219c5e0896d01264dc43a88be70aae15a403e881b1f9a142c4d680e5037e049c4de83cf0796011c81890b4a6e34dc41ff50b5852e0baa801c4ab200503f610689c513b20ffc4de80fd135a042428989c1216a4dbe1fe870911e62dac47a8b7f17f225b4049892f26de067c26f86f70df61d445f38b230ad24e0614e9046a6df0ff438488f316d623d45fc83ff12da027c04e8093125e031c09e834d136207d40668b6512561bd42cf875117ce1e0c2b487b6a16b27642d286850e1223ec5e08749116f1a3c4ea90b50c2e26c40fa904c81fb276410689bd07fe1694342870911fe1e5c47e88a717ea23cc5b588fb10ce2f041928749037e40c44ea90b50c2e26c40238129024e029c8ce909f116e03f284fc567213d46761ff926b270103f64b6809301f940c60df83ff0b4a1a14033896d012624bc346868f096a4dbc2cb860d0ad2106455283cf079640c48ce539b82fe1ea2106c9d907fe1694342870911fa229c4798c7b0b72158c106939b13aa1a34347939d13794e7e3ce804aa73b2754277832500ce25b404984b50a3a165c08e81b90f6e1f2c85284190c061834117862ca7370ffc2d286850e9242d430b939999324dda9c0d3811371360e23192a897e7166c2f645a59b0627442d289c50ac61d544908c7d1a3e45344de45a58b4a27641ff832509de40e45f98927272f1e5c9c09393a22a26e29b8c0670e5a4dc22d2c3ff00ce16926c1c3ff00ce360c4d88cef13b2169638488f316d616929b4cb8f1d71360e1ff8bf31242247c5f68bb50e1627646c189dd0e4a2aac9b3c64f13aa18546d44d8387fe2fcc4908bed0e1627644938797124623749b383871b063e6c4ea53678e861d143b8864d19ea275264cc30902de26e25f9c0670b4b3af49b843ff92da024c49789b507fe26c45f98d6513a216944ec870b11f623cc47f88dd16d62ae43cb8c990eaa47444ea85670ad2084c1748cf5202a1ecc0bb8dbf8ca61e9a6b2c59b042e35942f645a58b4a360c4ea8bf307fe26c41748dbf108a237436684b5137936fe1ff89b105d22fcc2d283c9070e1d1432686c91b7e236c37a8ea99bba07d42e24bf38b4a2fcc4908bed0e1627646c28ea913a1361634389d50ee23612754c5a507fe26c45f9892117da1c2c4ec89270f2e248c46e868512da24bc69989d505d21a3c7808177079e0f246fb81b91abb0e647c14bf3810201fc0338083220627245f986f50ea2155c9a64bf397e627443428d5d0b4a0ffc4d8874900ce05bc0fa89b91d5219143a2931586de1c12754c9b11a662754174864d0b8a2fe446c8ccd137935764ec89b507fe26c42d281f5248244147044d0d8cca1d125f9c9b50b4a0ffc4d88687042e27546c2877113b21c344798ab923a116964da83ff13621d2405180a1010201fc04189dd0e4a35745f9864f13aa169437686ef0ee61c4c30a871513a226f42cd82171a1a1a443498ea91242440c60a8751139227142ab853121ae1422754c96d013e0274049892f105a347c193832d0bde0c0c18280e5083a05143c189ad01d61eda686c6151a1a27426dfcea919e92fce4da89dd07fe2fcc4d84d5d93ba26d41ff89b10c9a2fce0fa82f9073a357475d45a58d0a1a6c3a789d11242166c10b88c087ff26d405180a107fe27545f986851b7e276431086f10dda1dc432689dd0b4a244c75d4e6984e209bc0ec82069b7f26d41ff89d517e61a1438688f316d62ae447a8bff17f225b4049892f1b7e27442cd86910d2626f473489dd0e4a4b4c74287510f664b3c1cf83a10f4d39a603f8081010626d488189c90e92) (q (ReplayFast.packedGroup 6 0x32e665c89bca39b2fe4066896d012624bc2a384dd0b96170c0fb81ef0b3a2b028e3cffb01fa25b4049892f04ca47d418f85470a761ebc3d38851249539c611383429973276465c89d5096a1cfc3268e71136246fc6fb50ef97f22ffc8d94e718b7227643a1838719721cfc3268249135a028404e8e7113821c2c47a8bf917fe43bc4e886230b362c842e181e907e209c41a689b505f235c427550ef81fa27843a1805f00ba340c1d5836915b139c665c89d50e7e19341fe84b50e1623d447d8bf916fe219c2268d6387fa09244b6892f1926403c0cf859f0b3a34fe02480cd1ce1151607e89e10c9e358c4ea4249849215144ee88bb0f2e332e1ce8cda9967193c8e345458a8a092490488ba99332e3418d454584922b8c47d80fd13c215143b58d548a8b0924571891511f622ec413854513a203f44f089dd0e1227643b789d50c9e2ab41ce86f91c1a152418d831d136227040f480c71966139a124c54513a2166c07e89e100ce09244ea8d3f199643bc3b789d90e12338c47a88ff0c9a2ffc3cb869d0c862774040807f00be017404183b1073a38244da8b2b0636326429f89b905ee1da44e4852f06fd43be07e89e11ac6171269bc42b2399332e07e89e11a7e27740df80670e0a07dc0f7839d1f1215341e588431042332c1e98dd70a6634dc2ab8c7d138a44b44de4f89810201fc0418cd69b531be40638dca9a7f09244ea8cb981fa34fc4f042498a8a27442cd8cb913ba193c2e183f117ba07a435e82490ef207d44d8930d1967028404e932e849309244ec8cb913ba06fc4de870911fa229c32780fd13c212d46a691c0849315144e8859b1972277432785c317ba07a408e8d3903ee07bc4d88249041636a438f8cb3137a271496983f3084617bc45f8bff199725b4049892f073a46549964cb981fa278465c89d90ed61cfc326854513a2166c08e80fd13c234e459085c3136207a466582491b530d3c6d442498b72017403092b3137a0ff44e084e70492037a6d4c54500ce020411f8d4983c21c12665c0a1013a1c7438f92b704cd32e638488ff0f2e332c65c81bf246d32e665c854513a21c2447e8bf511f62bcc35e859b1a722c842e189b103d235242f781bf248d35262a287070b72028404e820b0c4609aa665ccb909aa15144e8870911fa2fd447d8af311ba166c4b68093125e2fcc2f59015199634e459085c30d8e1b248ce81f707aa12d425682bb0802214c42c87f30efa1ecc02d822101e232c2665d3530e1132e64e0854513a21c2447a8bff16fe166c4b68093125e034413289bd19260ff4328865319712f8617c832a8a8b26f466585b901fa278402f80611a9227546d489d91f1226c430c85450d06019c040805f0106018435686450c86181430183e90452418c21c88a908ca059c5f045459b5227646658d4913aa3e244d8861901fa2784033876b0e361c7435687610c0a180c2ab850304ae15144e24f89808e0ba41288bc1108a43ba6d4cda9037e1c4447f879726a21c444798ab91996477c6a489d5096a1c4447e88a701fa23ec46e86c70d0a1b3c1708df7136223fc3cb886700ce08bc30684191f1136a66a489d50e0e12d407e89e113ba193c3bc81bf0e2223ec47e88dd114e1b1c6a6d2970b2d352666580fd13c2047403380a1013a1a8c69889d91a9a1db44ee81bf0e2223d447988ff17f22ed455c87971a9226c430b8c1b1b5226d497592fd03d20d6413852fd92da024c49785cb0b8a24ac01883fb0dfa167c1d0832b0f4e039c3be52eb873e32a40184d4981fa27846988d4913b149c602391649a9b03f44f08d3113b21a8c05180a10de2185c4d88d49808e332c38788fb17824592698c76f1a61332e66589b5137a082c0338d4d0c1a181420c8d490c2e18544d889d9041e084c023870f11f623f44338bf50896112425583f31fae47a64b68093125e03ac0738aa69a93082c03380fd13c23534306808300c2352432686430c8a0fa421c84650af24aa4299519d8b3e072c2e24d8592da024c34c4d4981fa26f44ea84b51a92228c46d8d8513b2082c0338d4d0c1a106438588fb10ce470416188431f1311141fd8f888d334bac34c4f898d9e178c049892f037e0b9c2cb84870d32233c9cd83ca9b0b27546a488db1a9a361407e89e10c9a4d9c76089dc9b0b082c03386050c3226c47c489bc9a9326f425a820b00ce353430684190c0a37845f6844b0e16011c6a489d89a9b03f435689e0999703f44f086ad137a332c4ec8cef1362011c07e89e10416019c3068605083218544ea84b5116e112c2ab8de11bfa236c4ee864f1bed34ce18489751371332e388939711fd32661db939297bf1a4c75c4979895a1a348e045a586562fdc12743ff85f22b82124c01b12f1083600d80de81fb0ffc2d280fd041a27141248cef069e27443438d8513aa277431087210a223ed2124c0fd07fe08344e28d4d00ba26c41248e1901be019c8884249938203f42d2824907fe0c9407e820d207216943428067137a011c1fe8bdf2036112425a841913aa18543014bdf87fe0c9407e820d207206fc43587d9156f0344094420d8b4a03f43428563041a26b44de8bdf13622adc45b89c113aa32644e88d331b5532662b1896d012624bc8f44bdf937a03f42d2868507fe028c050809d19de0d3c4e886870b36108c4ea862119961bb413781e90c9a) (ReplayFast.packedGroup 6 0x27444d88865136a1c2c47d8af311ea2ed4574873b00ce1c146a980fd139a019c02f8311061e22a4101840b0bbe1774331862a95d303f44e68067010201fc04187270e5235b438289c913721064188830f12ce22a2123c24710cb3e245749376848f21944f086ad0102019c07e89cd0e0a25e417b837113b226c44da870b11e62ae447d886711ba1814306860f083227544de84b5199a112c123832692f3078411c486586e2276438588f316d623d45da896d012624bc3928e850e7615342a7854513aa25e49ad93068a8b03f461889cc86e326c42a28511138a34cc4e88865083203f44e6861100ce180c34289bd06e226b46688d6313c133466988cd090cb26c42a28d3313a203f44e68865261d2e7e1058b9e9ac7468466a4865936226f41b889ad008e2192699c511138a26f41b889ad008e108c6b189d510cb12d44328d329ac714446b189c49b9f49a44634d6381fa273430d89bd06e226b405180a11ac627843b78dee9ac706fc211804712da024c4978563206134ce25a8cfd91b637da2a2c9b106e226b407e89cd137a151430d8cd085bf085c17c84b5008e20044168de104a2093c195901b08960b7c0f583d5084247a22a2c9bd13620dc44d6854519a3275425a81bf05d2331e6fb8cb9a1b2238a2a2cdfb13c226b40df89bd1362011c75d89130fa644cc094437181fa273428b837113aa186c6fd89e11d760e7448988210e420d444da84e705f235c21b8c517137a12d41ce8df711b623644108bb515561be483f40fd81fa4dda124c3e91de508460fa900f16ea380207ec545042203f44f0876b0e860e1c39f864d06e20bdc2dc805f00ba0eac1878369040e09244d88e0d1a0627422a2c21101fa27844ee85450ede27543278cb88a8b27742a28cb986e20bdc2dc805f073a32e44dc830f040e09244d881f50636208c4108ae3122600c2124c211049226b4050809d01020d4c9c4827099730e741b882f7042209244d680a1013a02049938913104225d418d89b103d20d4c13882670c32078411f4371842209244d685b90142027402f805d06a20c24185830d13720eac1038371067e099c4d88d331042244c65c8f6f0e86379265cc21101fa27843b5876f13ba275449dc72915590dc61088249135a027c04e805d028a04f428b80e084230dc44da821113b21c244798c7b049226b4033809f013a020403f8083127604f40728109138a49bc4e4870515d32d3c6e78bd8927727641b889b50e1223d45ff8067018e1c1417b830919fa0c721b8c0fd13c232e466389d90e1223fc3cb876d13aa0dc44d882e907920e1c1e788fb11ba1d1432685951bed0dc64ec870911e62ae49b182f9013a0284108826703d2276438488f3157223d45ff8249135a027c19480e515d204f2108c9d901fa278465c8cc70e1223fc3cb88f3157223d45ff876d13aa028404e821113720dc44da8301064e0ca4105893b1362325c1c48c9b03d207bc18e893f037a09ac0538cd11ac626f2668ccb901fa2784663876d049216e406a87c10c461fcc2f18222927726d447f879711f623744b68093125e3e6c1748213070e0e2c1c68ca30e8a3c2c6fc4371849226b41a68975136108464ec80fd13c232e4663870911e631ec47d8af3178223d45ff8b7f17f21db44ea8249135a25b4049892f06e226d41a68309076e26c40fa82e9049a082c1a580e50256042409989c509ce27048a884c1205e24c427e85570aca03343b486ad13a2166c49d821123ad0dc61ae837119a227026c2c4270bd5358e47d886711ea2dfc5fc8cb901fa2784663876d13aa0924049892f07fa12d42268d63227a0122668c2f901fa278465c8cc713b21c2447a8bff1ff60c941ab824111f6219c5bf88f30eda27543998249012624bc8e391cd0ca2194c3d4879d009233444de437181fa278465c8cc7064a0d5c12082f913b21c244798ab911f6219c46e88f517fe1db44ea8249135a25b40498371070e38246b884e70a2627144de92a1096a49946c285c1088a113420f8e4300910dc666380fd13c232e417c89d90e1223cc55c88fb11ba23d45fc876d13aa1d1432692591b0a4d8c1b84d85998e23cc55c88fb10ce237447a8bf901fa278465c876d13aa09244d68513026e27144de92a1096a1b1c27583f10b86400c2cd8d8486e332e407e89e1198e09244d6806706e21d6c27184e70e0a036418783750dba0f943254371998e1d1407e89e10c9a019c27184e707e2170c2cd89d10d5a2b64306902306e21da2663ccb9198e1af43bc4cc793ba275466389d9073a491c0fa89bd0b821c4447f879711f6219c32c865b0492024c497854f0f521e741e5804920cd491e4ec871111ea2ffc32c865b0492024c497932306360c8c3c582ff0a9248de3e380d4998f32e44ec870911ea2ed499389b917fe331c36b86df0492019c049808100fe24bc041839d00562aac37c87270a9215342a7831d13921e2c77086450f8e118c143933901a948261438644998f331c07e89e101460284326869d0dd9331e66389d89973276465c89dd0a8a331e12489ad012624bc1ce91df13621c2447a88f317f22ed45ff8ab918f600c455581e903ee1bd437b86f90a9215342a7805b0f16170c18e89c110b21f1c1f880c701aa139400380a70a2610044e284fd0652108c4da89d1069a331a8efc39d03ea46f44898b630061)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17403087450e7e1ddc04086110bb61c140ee83ab062222a2040c9d5012627844e886870106027462180fd139a098c030807f0e7e1ddc3a2840b096a0fc404f89c50a22020470c409f8ac6108c222914b10c10206033805f00ba143438280b926760eaa030c9d5012603f44e6809d00fe102c4f082630106018404f84651a36020204fc9d513ba089c32b865501261dd407e89cd013a01fc20589e104c612d403380810d0a1a1c32289d1255234cc04f89d90e162fb4697409f81fa273404186111f1a3f7c21c40818126278403f89d513ba1dd413184b50102276404f87250e9a24944538597037e26b46778f6f13624a944da409f81fa27344f0856319a62d244e2408181264da44f0407f80fe0204041809d1382098c030840f07ca14ec4e4801d00ce017c32482890e0a0dec29b409384c6024c4ec8ec113ba3ed407e89cd013a102c131809313b23b044ee89d51ada27440418c43096a0fc4033870505ee2d3c4da839d013e1fb48a189c48fdb019c3828b4f010601842888e190a1a142405e8d5f0af222a438f87591d91027e07e89cd00ce218c4358bff100e0c6c18e81e9018e176c273861f0a2e027c4d840938fda024c033805f00ba1c14497830f07551fb61318093013a019c0408061081e00741f2864924ae1c12049c2631ada27444ea8707096a02741f880fd139a019c4b680931b0600740e4937705ee2d3c0f2830f03ba26d432289b90bb61c3434283890c5623ec47988ff2382382412088dd10ce2ae43cb829d03f24994222902b0fda10845524d8384c624bc4e087451b5524be04e80fd139a019c2058705115202941318d6d13a22754041809d188612d41f8806712da024c040805f125e018417b8b4f062203044da89b905121c34324864511f623cc47f84650d0a23744338af315721e5c5af9265088a395c81591d7138935b604e80670102017c3568a9f0c8a2b640f288a906220a226b1c0fd139a028c0508d9a9a8f0c6c19182ff01a93456064831e99a7019c040808313c21aec3228d830c85027604e80fd139a019c13185d8813b02744ec80fd139a019c66980fd139a187c68a4d31a29637ca04ec0fd139a02743098d1501fa27340338cd2813b03f44e68067013a334e2ef826381fa334c4e6409d813a27144e88d310e0e18ac38488f517fe098c12c81e91ac627846b689b51a8e36a618483b7068535b670483871ada0e744ee4d6d81fa438c4e64d638ac61c4498088f29aab4e4427f409d813a2754698cd0901fa273430e80fd139a019c2ef8d159a2a4dda684c0fd26c1027607e89cd00ce017c25a8d3113b2187c4d8809d11b60ba46fb86cd0c9a1a1456985df03b61912669c64d044e4c2a16fc68b208d027669889d901fa273430f861125ba027204fc9ad008e342204ec82d0fa627044e889b109de027c04e805d0106334c17c821705be0cac4d680e50a2a04fc070850d003610ea669c9b1207203446694d3196e234c432680fd139a019c6aa87450bbe07a41c3806700be01741d58e091ac5355625a88a313ba35542cb8549037e27047e489ac9aab019c040807f0106155c29f8d549ac7371c4da4d55a69a2722697c9210e4a497c451896d012624bc2a785970e9a1ea49038d2e9a63236c25a82270d8e277407e89cd0d0a019c02f805d0cd619148719315075533c64998644844f089c7da4c298e5249321b8c729072a4032123c38f1f35089e07e89cd00ba091c11389d919de0dc439489b918c60c3c18888a901be102c275437181fa273411389d919e2091c1b884eb0816020430f8067014202743828dd31a6222a411f831104d626e40f48b2b18522aaa698c0fd139a028404e81fd03c209aa678c22713b2091c677806700ba4e1a677c0fd139a306630f8c3096272c743a842278e1a23d45da8bff044e36a4555422780fe02040418371044e14fc4e4870700ce13ac2738c430a3a1514392872913c226e45af8dc722f5151638688f5176a2aaa279c567185d089e07e89cd09e6091c11381fd115203642a2422789e6091c050809d0a8a031c06c88a91626099c11389b505f23102589c34d136a1c2c1ce82f919e223d22a2cb9306e2274455584eb09ce1bdc1f88513137a1c344e288fb11e6108c4338c7b088a163c64844f381fa273402e801b08162c4c07e89cd06e2020403f8083087e259c66b4371848e03f44e683710036102c2a28cef13b203f44e680670c2617740f484e309d6147406384f3183226d2677c05d1627138c275851301bd151696e8b1286e30dc412380fd139a184c03380830a8a10e48dc4545848e0dc467788a901fa273430980671a6227642a291b89a634e1470c4545848e106467788a9137a1c3447d88670a8a275425a844507e213ac05e8ad899df03f44e68613014202740fe92f686e32784392824726ee34c400d801d06e226e41898e6519de244c5b889d886e303f44e689e126ee091c30983091d76244c6a98bed06e235526a9c725203d34ce040807f0106155c2ae92fa9a63375c69889b906224cea698c725010201fc0418e65121a14fc5b589c922561d42589c0fd139a020c69884eb081622a421c8b129a630174698851701bd34c607e89cd00ba2a641a980de99a3386405c8b1e9863145c574c3530e412196188870486e3155c2b189c51c3214443908d5f163d091e1b889d9048e) (ReplayFast.packedGroup 6 0xfe29dac4c124e54ece70e87630d52390a9d8c22f068d4ebe37386df05694eb670c92dd031211fc03753ab8a6614c40af845b00dd4ea61ce893f07920c6c8f1824321af088c86b81f8847b1c942f285a10479436e1ce87251086244c49092a307963aec14c92cd02f2436a9d3c82d109a16846c653a58792301418d4e8f874e3a3a9d1c34f0e4108f61ce82f90e9e248448f8927104220b45da8797064e0ca455591e3063a2be40be84730479391e6668e47264d4e866518f82a73b413c1b0539b88ee19227c7c6051f1e18229ccc6b500290a0e1418014a72f161c3b45393901e325a9c8c4390c194e2629f8a6aa70f4da453553858e8a4dde1d49371874e01ba9b7c7430e7e0ea434053698a7e29829b3c76d00b94d8614381e6991b1d3c5f38c8ca6530a7c99450dd853643729a9c83713894d465598744a69b0de48f553478d3e1a8400952dba5b616d42db88d0a5b7190c32482d10d3e42e202ec05d25b5003602e800ca31b01748c6468180ba1a0282ac05d20a93a4602e8e909c6701747194e0f80ba383a786c05d1e193be602e8ef89def017477b4eef80ba3bba769c05d1da5005602e801480270174009401780ba005a788c05d1e2130ce02e8c329c4f01747134dc380ba370a333c05d0ccd382e02e8e0a8cfb017433e4b1780ba2c5a58dc05d1635013e02e804e961f0174587406f80ba01ba566c05d15992ace02e8ab2959f0174567533b89822a8299cc4c5098e2aa2997c1f716420a7c18d532d80ba098c0098017002a010c76b532b8cca191a991c2fb15414c6e1578206a61f0d347df530d8b5616b4477509d80ba005c84e4e1380ba15f42bf8e129c0b1dfc70287a8a6171d8c68d834aa60f1bf41955305836e3a6c99350bd80ba1d8c3b08c13035e0ef485e4b5396a61c32980c05d1566191297ec05d00de115c29852fb80ba0ea41d3836d00de116c29a50b980ba005c85c4d3380ba0d1c3048d330c094bde05c81129d2706bc74952f3884212ac2254083842e166c0fa85c7010622c2976c7030c123b5416a82389d8b3b1427e52eb8eaa4b5e6908bf2a56f1a1c9958c1ca5671be437b8d938ac6364a954d297152e1c9c53c52978e4a1cac53b5269951e1c9454852658dea338a92bc6490c860b44144508385ce420a926c05d002a004c00b88aea3f3190c8fc8646a4971f0c3e4524780ba1a7476986470ec647e62db91eb859e0a228f4ca370e5e29ca8ebcaf31246231444886870ac64c1464851cd89360fa423251c7821e0d2a8e2c1fd1df946e635c87689d67069475951ad8b36324a8d0c2d7059e19128cdc1af227945ee3078604a28b0ff4222513d834e14ca895c4ad0d8d435e3f987eaa1530e7c17383c8a0cf12c41fd8444a0c71e9c3d982f924b12d4e47f879711e62ae447a8837176a1ca41c78301264e276466e836306c211cc0b987a7127e07445a950398d521d825b3cb6717e540c624e8642821b0434042500389262eb2197c301065d03fe07f80849fbb0a841794fcf9d7a3ed660f93269f1308dc3024acb80ba118c22d815f02ce01bc56580869f034c9c60f8f1c9e172ed49934eff8e4a1d4277dc463087131d61fe842318e93bd651981f513fd3b2651b864f14653ace05f81689ccb01743b28d330ec1367e1fe8d9e9c870174009918c9c73152452b4df98b36170a6f9c9131bdf37842224de58946190a6ebc3af0a61374e11583429b5706241d84d9d869e0e140ef823a9b3713046878701085610a44198d8c9b1325d460290b09b070ef48f54bcb8b022f2a6b6c4c108460ff425a8ec51921358e02e8015002e004c4784d5f859209ba699c1ab161d34be5318a67238a281268dc2d504c701741314d0980ba160c788801500264b44020803f069533be120800288a716d42294ceb85f233aa669c30d1d65326602e818300dd2f6e3968bda83e7009c0f94957804e255a605c03b23ad2d3e39490a880071d240014b4980723f3a229c45325e526961f389a493c31c0c76449dd92b23f7233bc6771b112766394914493ab129477a49d18d4e4b5a4e6c5b31df527163968e38938316dc9764787861246b2149c2930f0d26f62d58f8093730b3483149b58936435a2e8c5d1263526c60f2925683b7076c8fc49ad817e466a4b6c05d002a004c00b88e6804302fc010492f80ba004c00b8015132922a6507822f150d1fb602e8c0a84c7005477f422794ba2a5c5d78a6a80bb01744de40fd8406177a051cb0518c50286889831e813b1ff4041cab9064d01fe37a874c80cf2ffc700405f8416337202ec08300be27741ce807f13b20174684806701fa273430d85db03d224844108c9881270e746a2408380be277403f89d900ba34246b1876f13c21c9405080a301fa273430d80810dd901fe38488f31572017468480fd139a019c05180a10e0a0bdc03f86ed0c3a183c4d889d101062b7c4da408381fa273402f89dd00ce02743828b4f08163ed203fc07f00be277438488f316d61c1c02e8d09014602844f087730e4a1bbc040c6850e9d01fe34e805c80bf0174684934701fa273402e8d9d13b21c244798ab90e92019c02f861d0c1e26c40b789d11372371c4da8061842e474202fc0fd139a01746ce89d90e1223d45ff8d0900ce176c0f48c971372019c6e38745136a0e1c704405d81fa273404e807f0816024c131806700be)) (q (ReplayFast.packedGroup 6 0x393ca64875f299d534672782d7299f3a0ca6551f98e4a4daa1d7ce4f28de0ebca3993210a6247e4a6584a5002e104aa65c64706f214da8fcc2d7153e021a727d46f07e2393c2e791a12996102c8cd94cf23f2393ca65840b28de466c2e791a107e2533c4ea801311e253441e154d38026530aa68d4cb2336393c2e791a128de0fc420594cf13aa4934394801311d6010c019889d107a1fb42ab875d0ebe15e45c2864512061c14a49896d04e60a2421182f705160a84377801f096a1114431886110ce20dc63d914b114a0d9c27f86890d16153488581951591533e8d08533298e05240b488af02da01a40c291eb0e8a191447894cf078534b630d8d2ca99f1ca434294c711d600fc02080430066227441e853108c22d7c5c2869d120625b400f870508460bdc25a844510c621846f08837164a452c46d836706c617c42b085650d8e0afc14887b30caa1e9aa65ce4f0b9e4684a3794cb035e2754a678d6323f347e439f54cf835e533600980172945532e72785cf28de37d4a6254c79d5e004aa62d4b5298a103a8fcc75d0785393ea63919b0786466ca638ab1002e53243af8e4f23f21042a64ce830a61531e16b8e4f1e2d521653f8a951526521454351f980da47e2a62c06d24ad3c5e16b8f1723f1530e476855717ae23baa60c013093a4c829d4caf9275152fe06c84e6a97b1c2c54a54bb85f620eaa5cc50f0a1214544d644bf897e129aa5bca39152a33bc50754afa95e28eaa5ac47707ca103aa59ca9715122a4c5b78a8ea963390c621850ea95f33bc50852bf94364afc50254ad947252ae17d8362a9530ad403754a7800628ba84bd0971269529647894a38a922402868c2fb21a152865c7947896872d0c4a0549f811e0f02a4ec7730dde188aa4dd46b09cd52662bb801700263912a4bc3e308715256a4986ef0e261dcaa49c47b097549fe30c927ea923004c00f548f905a2fb43858ca5144952360c28eb2a8d702eca35548b8b8645a4571945d291324549934aa395464c9aa42d1a3151951bea37919b290a0052942ca85141a292451189f5250a299aa43c503087152162db91a0a9071dd438f5481861e0b4c140c28103cd51fe1dc83bb002951f60b7870b147151ee76f872d147551e63a8874f289a1a1ca27547794262a2c54a8f21145151d641b8c54a8e706bc0d38534a8e30efc1de8014a8df16dc230864327be14c2a36c16f147551ae0c18168a42f127490b4cc994da2a2c6648a4ea8d30bec62a4211872a08426a4cd490c19519e50590b1146951960a18145030e0382a31ca35222a27caa30ca37121627d2a2fca590982299aa2eca2f098228b2a2dc54914a951662a48a5aa8af3ef454b54559c722a22041ca811512284451382f90105514e54b856314d551462b18a62a89f158c532544d9522158c533544b9f4a493aa24ca8508462922a23c56314d151162d98704a8871ddc39f544185f23c82a1fc3a900dd25ae4b586870b5e239aa1ecaa9064d251e4a388e4a87701bc22d8ed2a8730b4c1e25437834a02fc08d54359512150c5385433884613042228b39109d50c620c842326ba2a2a5b3cb670e1550be2d3850d0a16128499e53e3802a4f8aa16c64f19c550ae89884eaa8531bbc37482c505421874179542782ca14caa12c5a70c0618343098238a847169c30981fd1631508617491be98e7237443386c718e61112a0fc5090a1610dc0838e42a83b06f40df913aa8371e7402451bfa37e3332a0cc60d1dae169c31654178b4e184c3024f6b82963daaa0ac10106b54fd602d88cd0cc1463606e873d031542f6186830b0db918064fc8ee7151d08d630085830b0208d43ae875917d63424381892e97d7160c2c08beb046e42f4381830b27f2183285ec23706964fd428389cc97d70c340098237238d08d630085810b0608d4087830d00260ef498542358c0216042c186ad0ec642f41db83bd280e493411a892f0b4e3cd447246018c0246343b086a317d5180600c93dd0c020ef41df8eaa8c034f7418687690c02471a8c6d18d0ed24efc71b93f90a1d46361de83bf0eb608d4755918d011216c4a0083410c1946368c693ce97d7304c3b29407076e0ef41df924d046a004c468801f17d642c2a09c915155520ee1ca932710760d8aa08c30b0109503e0b2896ca81b0e6c1e8540b84560d2aa04c1ef0ef9501e1de83bf002d5016788940384560d22a00c01708624ef29ffc90b13e54ff61df810b0695479e35191e6a7f7118c32153f9886a010a9fbc22f17094efe08893bea7eb424c1a591c7277e4f149f5803ea1270efc84953f3869a014409f53f1886e389c1d983b5279d4f969ef93e4a7df346c3044a9b8b4e2a6a9f6c8a70b2d4fae21a860ca7d3043c9e253e785921bba9f2c1af094a0b5c9f1c013002e23b29f0c1ad27b14f7e25281af05ae00529eec10f0a1d4f6e1a3860d27b31ac43578e42a7af1bc437482ad05e51fbe3f787aaa7ab160c08886010a1d4f4e23192569d5710d421b8013008508d611a85b3002a1adc75553d1802e004c00a8902a79f4cb449785f70a1d4f362c093c6a7971de43b253c984de09b415482f4a78f1acc3b453c58b6616c401f53c3808e2cd29e0d26d09d54efe35b86b91c854ef6788850ea7770edc3b450d78d420bbc376428f83960afc14790d6a77307840ee826aa76f130468743f988d6) (ReplayFast.packedGroup 6 0x54c415282ab29fe4c040c681630d0a021438281c905ee50440f0862b087609045af956d023a55c43d187110dee23d447d8bff106e219c5a0877b06c628da3bdc6f721ce1dec1b18a2e8ef713342658e091eae1deaab8ca4b150e29a454684b5084611144318861106e2c94a7e94ac8f471c4447a88fb106e2bcc3d18a37150a29245338c672adf1bd486847a38e2223cc55c88fb10ce23748b190e70f4629044a68a65096a0ca461cd04b088a0c9c0538421083a2aa23d1c8fb10ce1e8c5158da114691e8e47a88fb11e62ffc41b88dd10ce2bcc63d916321ce0c6c0fc87f10f460d8c02486f52ade30e4523556fa2aa17b4598821f00f955b6027835904cd55765328cfb13e5548641a886085331b3414c86c6aa1b27ac7dc8a028c6b18d450554fd8dea319a9e5c7292a412d465a8857f06da4f2c2bf950ca9f3004c0ae953100dd2d5e00f890311de23ac4738709096a108c5ab508ba13a00549268d6325a2007c41e889d16a52d465a88ab106da1de48455143987228aa873ca17143612d48a1508b9a061d943b185570af21a1435a80131c2600549e8896d11d61c24211914b11e52d4686385cf0d3a1914139955d1562547430e80510c1e175c1b683f10e0a479472982f70aae2d44a7e80a5017a030400984e706ae0adca98851d21ce04f477c81b302da422c51c8a0f150e289410b8c9b29f2210a845c70b11ea23ec47988fd17fe20dc4338ab918f6229c84792bf211655b44a0897f145627fc896854d245a4a847028aa4aadb1ca41c78360a117285c4fe8a15127a25ec896854d071e422a5a8c70505ee0c941868b5112de23c44578903113a00cc47788d111ce1c341c78e2f11ea23cc825854f17fe31ec053854d225a422aab5caf3197555a650b8c911441450e50b91431441559ea518d62aac7295c5288c91147d55768638ab12aba1de4ab1556581a22e5aab1cab106da1d8c35a94cd802a53346b155619472283c5438a8d23862892aafc54914a155762e7869d2a3a5312aadc17d172d55661748a08aaaf0c045125555925e27344ca5553843e554607a8c0aaa9f16dcaa6c0b9007d552e0b48283094a14d2a87ca552a1e2972aa4c64305a21922aa3cebd14655516a8884e6aa8755043438f1d146d550678e8a34928f004c4a3553fa8f62ff24a3cd6312da00544a393e2a6eb00549ba553d8c8e023c144553b96c654de0099536aa73409c04355379ac625b400a88e5003e193c6fc552f94d629745e289f8a18f431ca978622aa6b022c35d951aaa67022c35d55318d6a09ec3225411861a5042a97cea50b5e3a0c20894c90c8614dc03586b1035253faa95d52b1cb554b6813806eaa5716bc7528d030afe1d645c28645059a24baa94c6b9045a1832a93ca1f2346288aa87ca592346295a863d0c72a1e53c4a92ce1f0e89548e4c08360aa430e541b2551f8a1a02e4722551d8b6e0a0c32254958b6e09f432450c7a18e543ca78806b00da11dc20994c90a6e544487e8ee900324d1c323828909ce023c1779494aa3705640b19507aa0e01baa8cc1a502c60d2c0ef8084aa2f3594968541586960d0ca0a803eaa2b2bec5ac55138a1a1c1408785b7007d544629895050a6d543e74186290d363462a86c36d23c9541e8138084a9fb239c46888ef1e4223e2863c36d2a0e1a741f88e830822532432186470a6e01ac03685570af216643818273137205247748eb3014a0d2c70d94fd12c2267c4eb8a3914962a4c5128a8714d21ca421183671a1e20e4265882d1bc2431c6c654fd8e1223d447d88f317f22ffc41b886718f6423ca7e86f72a161ca45158a2f192228d2a85ca6b1512324452654fd9c360d9c70d894112fe28cc5158a2f1476285451a94fd265e44b410e95098efa451aa83c5af1a063a0c7705505835251aaa81c42909ed1d5e6908756aa0315dc2bd850d19a6390c8798e44a9ff004c0b454fd947228cc5158a2f146a108c70b54fb947644544fc54f9905a2fb43858a3919ba2892a77d19f29de1432a7bc61b082153d61dc857d002d53ce13f8648a9e3187420854ef8aee390aa76c70506220c3c722547794520be4a3b4205861e08129f2c7030b6e4f92a75ca6b144e0ffc4fc54e98d3a1912a73c5790a1153961bc8538a50705bc50a89ff147a28ac51a8a2f13ce085c2b19282a94f529c53654e399aa28baa70cbbd002525e62e78ea50c262b64356949712f21832a6fc16f1479537652e84c114d5536e516800314bd536651794d781de279aa6ac2d70ec153460f38086a99f28ec5358ebf152d530e51d946f87122b729f3c39d10914f960628084a1cf28ec5138a891526439c508539b85ae4f9a727c22f0c192b7651d8a2715122a3c7b18a10875f0c2c186808886db51bc727836d0b9e46849cd83af0816466c56e93e52982022447888ed0e4a534c30d86110d76533a56ed3e50ebe2b7432253e58a660ddc631539ba1c60e9c1d4836b273601ba696c8ed11e21c94a6143af875e06bc727836d0b9e4684a68946f296a532c25293e5002e358c3928d2d29a553461b685cf1c9e0ebc3af94cf8c8a3e5e1ba8c62875f52d4298436d9c9e0ebc3a283a707520db47cb806e875f533c1d78e4f29925344a37919b2982155c74194cb0a6e1a1425293e506f2005c6b187250c9223aca6985990b5e25b43ab89211a3e319c82c93d0a99f))) (q (q (ReplayFast.packedGroup 6 0x62405e923300de47dc36e80df2af2051418590270a66039494186850aae529c4ff8a35142a085c3aa8d2323a1529e75e8921124e4a7641687970652288c85889fca50728f45458a9114263d8c51450df9c3628ec5448a8f1422289c10b86871a4a3af267bd4df294e05bc51589ff146a28dc67b8a14a18f1a1c2f84dd5a1321034141861f0c22186c2e785f5246610ec86f8dd50a22386494e850d0e0a1dd4644812b0e3d375686f8dd50a2e4a0a6ead0df1c3648cc27395790a66155c38280bd0626079432286851baa2a245088a97144e085ca3d8d269bab3b7ca538dd50ea224840018a2b22da28d26abd5492466355a6eaca3d15162a4450991c3145117d6141836d29fe431c3088e830822104c0358dd52a221c1427385f52b0d53fe7608282a18f0db41419583218e53fa108c64f0421562e31d8704a9ff3a0c20894c900d614dc2bf857d2a2253fc27386b52b0f1c4c3b1558594f625d4505546f9412470c50f50c78506560c2e7861b0c3e1c141b683f12b160bdc86384e7018e51bc5158a3b146a28dc5178423096a0e74ac2546f817a561c478830b28dd561e05e80c705ee0e3cac38a85141a007c185831d1446207455c90ccab0f0e3c06382f72b0e282c18e8bff2b1b21047cd558b8e261c643b287630afe15f435a954b2b13004c00a8312ab0f0e3c06382f72b12561c5028f631435561eac595871401562e7b19587142d562605e80c705ee0c94185896f1206561e21184b52b0b42dc18e5583a132104a8ffca030c9e47fa5bbc59b03ea2ddc4ba557f871e55fa84cc5cf296a175c84c806b1baa1c12ac0d55f14d555fe7b18a18aaf715245474dd58a6e43f46ea54e78ef2340a863d4e71ca6128c21d4ef9951229ac5478da114991dee7d28ebc85073be4863860f0ef6510c14150bda17a1c12abbd0570e093be6863877b05061cfc77c861d0eed55c63428ebc9df31cfc3a283870bae173c1f8862b0dae3b843228461296a09cc1528ef9030a062429984e70aae55c451c8a950e5a0beca918f1caae31c4447d88f311fe219c5798c7b0f2e423c0b78a2b13fe28d4ab8851319b6279aab8ca3d1282155c2c68a2f031a32448a6912d08461bec2668691169217baaa5c2631c860d22a9fc50b2a6b128421d54d193be25a451e8a9129a22a5aa90c003146d541e05f803ea9c72ce447052e3835a4b8aa49c867203551f6a238a94a5c7069429a5061a0c2297a19ad5430e990a0e14190c70b9e48cc3bd94e306690a0e86385cf050648cc206877b066a175ca49860f21fa1dcca6286850db64b8c29985570af651f2971c3ad25c5538ea4994e30ee65312a71c6850d424d1c92693e3213a2e3c75e54cfa8221c12a62d4290c8951f6a3e908b124231f468f8bed0e12292c543914d14d151f654a87092a7e23ca845cebd29c628ea141d0c7066a173ca5a94c50c86192434f90fd05050cd63bd90c7066a422c309947ca953062c037547da8fa51b4a5b88f316d605bc4db952126eb0e7496752e3aa36056431f94a8a1171dec19a83ad218e175c2e783f10c56552c206923326ea10ec971858d0e0a422c05e80c1002655dc43f81c4a1170c4c84581e503c2547416582b52ada01bca58c5132943037427352e388764dd4299946b09ce4b8c28989ad0a1d4b8e0a4870501860c4ca8e868525c628e454983952ae14b8e97194cea6eb023494e95350a66155ca67957aa46711849194ead88c23ab2922c28316a10cd619a877b218e173c30990de866b0eb43bd90c70bae173c1b683f10c56552c206833509c24dd4a509217296224843828bed06160c3492254b18aae1634aba8513038a55daa50c08d011650440d181ad03521aec062818b2a0d4dd6299853108c226d4a9a94b10a3a0d34a50937500d253faa50c22b069202fc01f830b1dfa5472971d4531dbe528497154b1a9624f74382830b010d55f62b18a2ea5c73b7c38488f5106e51a451e433589ce031ca888461136a55e4299855725c61434a8083352a254b8e971957b94962a1c54a8a8d14d212d4343809ea5c71c244798b6b25c628ec78e8a96a5c73b7c38488f517fe52849718a3caaf354d4a355577aa9214bc0c5806f04f60bb415a5575a49a3c749f154dba9b61524a36553faa7e2a2c5368a4f0846452aaa5d4b5081e531432186492a9201ac00c954b011a1aeaa67c71111f623cc4338b6b211e533ca90cedf0ea225a451e8a9129a32d4c514529d811a54d48a1c57b0a65437e382905720bb0c2c1868003115d2d463228d1b29a21aea3d1d45915251e8651d854914591dee8638b510e8a0e1c39f8cd90bae173c1b683f115621dec2ab857f0af21d64a4b87052a3a190c322952b05ee11dc1398905054a26c403789b9056e021c0b680a5061a103c31584d5048255b408e87a30dee1e8451b90df15191e863d08a3914962a1c53484b508461114a9083608f431c443d080d520951e8647d886711ea20dc3e387a100920d848a147a38f462a145248a8d253a299a3d1c7a314962a1c82e8a688f471c4447d88ff10ce1e5c84790e70f4629044c58a65096a412c22280d508421f0c5179573a0562a923d1c71111f6219c84788f318f6455427d84f7209603dc06a87c10f6610ac20f8a468ef72ac48638b510e8a0e1c66c85d70b9e16e41b683f10a66396c2988149030a11dc759806f0516) (ReplayFast.packedGroup 6 0x398a2ebc747014608441b68e550bae0ea41d3873f00de1dac38984772642564a2ebc36d042239542eb85570e8e0e1c05183f112f254ac2bc820511ce240c00f88f119f223942cd864f0b8622c45718c7b122a1cec6f5c6f7192223aa4bcc36d042239544bc8deb26420a0c731c5af2b0d37ae741897986da084472a80a30b9e1844919937318c5175e3a380a30422186c74184130a6e0dcc323869d0dae00342eb4747814608441b68b570e8e1d144bc8ae50a6214cc9d5803f010e021401e8089008623c40af827f06fa314c184850f19661d948fb87130e2a182c06f84e7294532ce35d86111d0525e62ab874706da08445ab80a312f254ac2bc820511ce240c00f8041007e021c01e88f119f22394741853716521c0c1be834b120e09fc31e88f90ec632cc38a959111a134b61bd864899f30fc42e7861f18c6371c46888eb25d212d42118217088a21845928c7b2b6217ba4bcc74706da08445ab89791d064c8429b95870b5e2ca66f5864892f31d1c1b6821116ae028c2e786110c3e48cc6e38d570a5e0dfc1c08311050a02148fc474786da08445ab80a30e8a33e42ebc0a30c360844741932111ca1884468861511ce0fc40fa8b5911622dac4788089010e00fc02094c90aae43f4a7b806d00d60db46968703069647e2051c97904220db41f880a30bae395459487471cc6376c990853721fa23bc043808906e61c2432388f50d762fe43ac873f2a6d398e1f8828308ee4ddc72a86db040a560a3a3c9790bae2ca41b68211014639541f887471bb61d1499095828e8f25e42eb8b2906da08440518e5507e248cc73193210bea190c3ac87472b05398e4bc85d716520db410880a31caa0fc4297874506fe0c44ac14b2986da08440518e550aae2ca473194f108ee4c8429b88ef06e6191c342869d0dae23b439f92269cc7175c4bc86289cab27042978b509bb71c0c2978dda9653175c051855712f208441b683f116ae2ca4a78806b00da11dc99090fd0e8a23bc020803f107a227404388e711d623c447280890e1623ec479886716d631ec6968703069623e477f88ed0af24f442118e2f225a385c22284ab15ed34b6774943b27c61a149a24b57861e3952594c5d7014608441b683f116ae1664381837d06fe3a4c320816725b623bc59488e496af25e42eb80a304220db43a283f116ae0814a8a4b578aae0fc4ad3852f06fe0c44a8a45d7814625e4108836d07e2173c2eb92331a5a1874731828308ee4ddc141852f16a22d5c36dc2830a5e2d44919855726e60e1413f828500de0624a9d86db298154ee47788e7003e23b447886871b694dce188836f010e4dca731d0e31cc635dc5abc579040a2d5a6bbc5570bea14bcad1837e9a5b175c2e780a312f208441b6953b21c635dc6968e63861e0a1c73181e69a5b48ccad985572b4e14bc1bf83111a59569e99095a70c8556ce2ab869d0afe15e410286432a3a240c47788e711a223ac29784230e12305c47d88f311f22bcc63d8cbb2b631bec648553b8b9e028c108836d1aee54ec14184770a5e2d449bb855718c65696188836f11de23b447895a50c890a0e1418536aa77173c91982110d3a15fc10286452a3a021c4d88c629aef25e43154b51861e35da36dc1ad018908162bf831102ce4a9ca6040a392f208441b683f115ca14c429993ab2b5a11dc230816504fe028c10294f10db60df418788ef010e54ea36dc27f02ca2b9458282af0db62d442db95868db70594973953b213908160518211275609fc29981650a6211844bc836d07e21894ad8837d18a6081436d82b4ab632b9458282af2a2a16dc7778efd0029545647788e511ce234438881f52a2956a65fc8b58814756b410893ab04fe2b941b685d701460df415a830f05b623bc4788ea58e120e7447f8797079125e6108836d1d4a018c4bc830f050e00540b2838492f325e42d782112b52219420995af8dba1c12ad6c211275656ae1d38744ab5354ac4bc82110b5e3a0ca6493210c86155cad3c8ef11da23c4ad2c6851b6954ae752836d2a561ab4729843892f308444bc95a1861e318a4bcc21100c616bc6e389790c1e510c10880630b5e371c4bc860f2b42155cad251f98aae53049f192d11ac647e485c55a598c6568e18888ef003e23b4478896b1b69568610880630b5e371c4bc8ae52756010c477803f11da23c413f870b0c8a23cc3428b6b0a1e3354481497986da1ab47298978a3172a94266918aab3f1284252860cab3b16cc14082330029096612c82d8ab3707d45085599aaf62962acbd569143556563ec88baab273914771559185ea099aac7d45b1501560e477808701120214a9d553d97be2b22140c28100293ba634e943a9bab270404485f58c86552435d428386e61922108cdd504221d1470f8410842337542fa82831dd2185430c83f1042205bca908a3313fe28ec764839d24193ba614195831baa17d4a9e94f71d0601ac03695450a2214c429b90fd1dd2163400c808f0d3e563a2c4c08f0b1154f614195831baa17d4741841100d601b4aa285110a6214dc87e8ee51dd2163400c953cab1f0a243235587810e02240428946aaf32a245408a8f1422289ca7fc6871ac9529e8d18a3284232a0c51e8a97152208445095099aa9a45626eac5f50506173c30d86110c3e01446ea90991f3e1d1420687050e261c541c382f709ce)) (q (ReplayFast.packedGroup 6 0x580e04281690a6507ee0fd827d05695806024844cabff1a8400a55f78b6a118c15355f58aae57d433493aaa35b2a2452691ad14b957d62ab85cd2bf657dc57285330a6257d447255fd88b62702afbc5572bf65794afb8ae50a6614c447395f582ca1184afa55f78aae4eac13f95f70aae4eac14595fb15ca00cc41e889d11e2159c2b4870911ea23ccae68b6b0a9e54f2afdc5b508c656b468b9592abf312eca4e55f78b6e07ec187902703ce1a141058b66abeb16dc68b8014abe70ad42a881e903f6038c47554e5a9ca2b949fd869f0d42509cad953fb99ca23bc2da93faa9cb0ed41d995b308c21a7ca728646abe3059c1888ae5177e0e14777c57b050a004a672c5b7061e3bba43bc05b0f5221dc67255ef8d2210ac2f54ce5954a12dc67255ed8a922a4aaf5c3b5076656caaf4c9c102ce23baaf3c7250a8957962e68628abc7444c19155e18096094aaefc38f259d577647a88f3176a57345b595d517bf2f7ca6855d9812e02641e7543fa6ee343285cc0132171121624285ea9d1f5764747943eabb71c945eb55d986fe0df40af9262a81f19949d5827f074e2b0c2a888e70b6e0c3cad68e6b281e0e0aaebd04d1d71575632d839f1ce9574e072812292a716d44a955d18ace35daa68c5670ad253445524215842a1a4c5f955cf88e6170a931c27f00dd0e8647f87970742498aae6cbf90cb211bc6fc55cb807600e42f755c982de28caae3c665275609fc1d38ac30aa223942db830f16ae56b468b8383034e0052ae2c6930e9d570e22d8480ab7f016c3d48877154a12dc9038596aaef0fc469580a2a9a3153c3d44d778ad2411a577c39b064517362e68aef0cd6510a5cecebd14592e4e18090d1065206540578aa895df17342fa86750b52177c6bb873e8b9b17345778b9d152a534454b8b930b5228f42fa93270c9a5674abb54d195de2e742e694d115292e765ce85a9150e2bbc54686870b9a28e454985f52b7d57060728e8cab7f3af49c1891eab6f040401f500b8b4217aa3f1c00b0fc537163268eba973b1c242e68aef173a402c2d4947b05f637129c1cbff176a4c9c9c18b2aa01716a4a3d8709146e28d434388f316d61d342ab870506160c346fa88ae973b2bbc2e6900b173942be3cf90aea017386c2d4947b0e1237164798b6b0e9e402c47a8bb517da0e54993864d1b892e762e68a3515de28dc34395b695df17345778a97147a198c2d485f505f60e542ef8a9503d22e725cac15d0a652bbe2e6947b0cc617d45ca8a9314720bec1ca85a91b8a20845778b2a9b8b20e449083610e9e09cc6e24b958b9a198c30e85f5172956f63ee90ceab770e5417d8360ab7305bc51a55b78e1623cc5b5947b0e9d2e56a3d870b11e62dac2d4874f0d0a26322fac5d5014517362fa85cd1b8e17d433795b70baa1934adc8a87151a2a545498687152a1c945ca8ebaab7356e454b8a29073a0be4a158fbcab731c2c4798b6b2606155c9d553038ea249a43929303151156de33185f4a9e353c452655b5884632442f784c12a2942761dd83b70772004c84e54f18a9228faa20d4c115c942761dc83bb25a225b484e94412171485e2be9038a07f29342118a6a8beb028c2fa85a90bbe1cfc6bb959d1b6a438c1d4806f08b64c846ea4db5855e438a6bbc5a90c3a1b5c67846db876a0ecc00a4551862215422fac0a31b6a16a46bb85f52b3a23b457292170db646840d793e29aef16a418789c1050e53c422d84610c8a07fc03786bb02be46845a845f58b5236d481f92170bea118c36d91a1035e00546b1872529a51b6e90b85f508c614bc22d8b510db635da81fc0a31b6a40fc2d48ae52b6a07fc9d555b58146567404480870d765696322827f2755567623183ef0c86128c2fa54f193820a1c0f384610c8a51de16a86ba88af14cc298815f08ae01ba6dac0a30c3a36d42d495ad1a2e4f8c0b2947716a25672a3bc3b528ed36d62d48d172b5a187405194f11b6a56cc0b281af16a206bcacec5df126656741014db5a9e2187405185a91a2e56b44c485571586191432486850a5e36d40d7923f16a256941c24db58aae36d46b154f18c3a028ca7885a92b5a345cad985df02ca24cc56193ab055e07fc1c1831111dd56ce009909ca9e3187405195b30b521c242ef89330c8a1a144798b6b11f62bcc3a78eb90dea53c2974c30925d1345e3508d169cd7468473555b38c3a028c2d485df2b5a24cc32286a1284e48f2ad8c9b50a1d48f600b8e43247956b6230869f0c85569e5448a111526510451355a391f2239c477944111a156761578380ab27005cac8c1650a71560e52792011521378e5438a0f1bc629faa9dc56115ed54de25a8a3eaa57513494255159406085c50c54f78b36319aa78ca6b149a319c54454ef8d3a2a7a9b9c611082d4dc65158a01148e433450b534585a20b3430652dba37a244a922c5770af6005a913c51129dd47e65268a5d14222a0483489f8a3ef152450c4ee994b2299c5118ceb13e90f9e2be8211002d028e05183e707ca0db2731c1f5140539563a2840726e133e6a94862c92f308ac16c4747898232422ebc497094a1bba1b6d0fd2466552400b42118ede3872051c0a304220db43a385d715ca14c429993ab2b5a2c140b28373055e25e4ac5876892f311dca7b8461042225e42db959d248925e623b94f708c2021c65986450b9e) (q (ReplayFast.packedGroup 6 0x1b6447285b5287533ce6798a4712b2273c33280a30e661af438488f511e62fe45b587510df2491452b93478e8a13ac1c39130a48b1bd48d6c547269133ce33280a319e61d141c3870911e62dac3a88e718df250aa679c59b0e66090435e8cf317ae1bdc3968941136e28ac516870907fa038c47a955b17f24d2a679c59b0cca028c38488f511f623cc47e88ff17f22ffc5798b6b18f6229c3cb95cb1e7a1d4437b91ad2ac615ecafc8cf31ce21a849a39245120133ce035845b19e64c844804e719ce23a3ca6584631202530414293770aa146b63a886f91856151c3aa86910d261af48d6534999262c8c2a59348a35b4cbc7fd87a9102a2a941758ca2a1db116c24086e50e7d39c638184f18c8a0dbc3a244d3874e09fca79870307050a0605f80092bca1734140870911e62dacae38f1d14650a06140870911e62daca079540850339c439986bd0b361c2447a88fd17f2229c6158f3d17ae1bdc3968281145613c451642819ce2166c14040bf89a6511c26980090aae19946fa85330a62116c4da8c690dae546cafc88ef017e143a835cbf9112a41ac2e344d38b9a0024af284d30e1223d441b85572b8e43b4519518f87120f22269c55709a639c633280a30a6614c43a28df50e7e13ac22d86d71932546c1d3946a89a719940518e71289e1c2447d8af310ce23d45fc87330d7a166c61590eb2c0e134c37b874b29ee13c452850eb8ac62902738c5571ce214cc27184eb0a264392738ce710ad2155ca078a350e5a1c244798b6b0cca1af43a7872d132e273c2ab8685191a0adc6fa85330a62116c230951b12d939c62ab870911ea2fe439986bd0b3630ac14084d30dee1cb45158a2d136e13c61fe80e31926556c239934889a71c244798b6b0e9e155c38484d30b360a0447d8af32b9623d45fc8c2b10ce20dc24886930ad213c41fe80e31926423c9c044f18a6605248688a2c89a7155c2cd828111ea20dc8758a2a872f052486842818cca57ec9d583a705e209fc0fd95f30aa22402004c4f10b9a463c4b0899f13ae2a1c53f8a4b1526166c3928d11050228e40048a6908463c74490891f1bba31f468f8bb5106e4b4c8a684ff072e153c34987a9154a0654a344009a31e0a0451c8a4b09e22a4c3928a870b9a29fc2cd89d712c246b426a852109de3c74490891f1bba2ed441b92d3072e153c3d7878b10221f8417d94692b76213405a815309a601dc00482769b8b0c2c7384281a31e292c2788a930e4a2a1c2e68a7f0b3634444eb899f12c2582c490891f1bba31f468f8bb52aee4b4cb04828114d24534648912d0d2613342a791a70f561e9c3c187b30392063447794410b122b92140d18f150e173453f859b2c16248468f8ddd2aee582414095f111de56fc9fd4281a31e0a0434f86a12b6606bca134281abca17348c78a930e4a582c48f8bb5150e29fc2cd89211a3e3774abb9609050223bc0b38ae525c24c845df94d308b612ec1778dc52939582e8c7960b1525583628e84e2a7f733949fd88ef0cce576e23191cea31f13c42e6918f2bb62a028c7cb8f231e51ec2788750a31f2e3c278960b1512166c38488f511f623cc5fc8af318f655dcb0487510dee542c8c795f111e23394adfcb510da24e6e0b295f8a31f56fcb0584f10e1223cc63d8a890b3623d45fc957711f62bccb0487510dee542c37c8ab917fe1d54342828111e21dcc997918e850316dc1438b15061e3bdc322846100d219349d58b210af607a43f68280a31f276c4d18965014a059c57292e126422efca60845b09760ecc9cd8a270c9a199c8e88df9233a05b41fd918eac1713c477f560988c6473c6795607813602544e18423089558162118f08ab7f29343928a4709e21af438488f511e62ed4ae68b6b234e153c4a289bb149a1c944c18c2f0e9a1a4c3848c092b7d46b68d687a2abeb3c7451c55e98456098aab8c31709bd5396519948f971e3c72a3ac4731fc946b62e69475149a297454091ad1512166c071829d13b6259435e85470cbf197c465854b0f5d51d63928bd709e355c454987250b9a29fc543859b0aae5794afa84f114720beca3a85331bea14c40a4845b00de05640ae88ef2bf2193441d5475950e0a2c51c82fb0e4a275c4cf89610aae15342998bdf029251d448f44f195261c944eb899f12c2155c9d5866905e2028ca7295fb2bd228941c382af05f2436ca478821105a2134278831d23a229a4063820b23aa55b2afad5710f4557a613f855103f623baaeed5e90a710e5e32d83971ce946b65b191acaae3155c2e695710cce5774b02958eabbb55c4333864d2bea155c2e695dd2c0b14cc29881832c073a0c27555dd8e1223d45fc8bb5235a4c9c3d05571abea155c2e6957127a65774299853108b601bc0ac815d2bf22392aeed571014657d4a3d85570d7a580caee896513462a245268a5d1476166c071870911ea23cc5fc91ad053a0bec0f787e911933fbc23988c90cbd580e299853108b6326427555dd8e12152452b8987137e2524aee55f98b6e56b4afc8014a7a700742da93d2abf31a84a8e4cf38b6a118c1f78cf31da555c62ab95f52ae2028caf285332bf202ec27555f99bea0bc40349603075a07eaab8c0692bea155cab894530a6614c475995b0aae31c244798b6b1bea5794178806d0b9a55c4299853102c611849a395f8aae31e84a519571204d) (ReplayFast.packedGroup 6 0x19a4332864d27562ac429b85570afe081423195671ac61c2447a88f3176a31ec6f55567877233940434deb92da4f4400a8deb1555531e15a866702da002434e86df2c32199432687610aae1c2447a88f311fa2fe45ff8c7b114e3cf49d7896513462a245408a3b149a542c535859b19c637e417d932f099613340f783fb15814ebe47a8bb5264e28ac4798c7b11ea2ed451a8a2f298e2aaa973d4c91aeb4b9c29942b580121a7415a961918d235d41b687610aae15fc10295f90e1223ac44e88e70066239441e890311e223d4479839d102e166c5fc8bff18f60c6c825932f25a644b40f7817d21422b026bac009056a35d41b6857f2bf215f42ab878f0d3a586431484bb0e121bbc47a88f311fa0bbc5da8bff18f6229c6b18f3d2b4535d60048b9b056b0ad405180090d3a1db43728d75075a18a4ab385570afa15fc2bc875d2bf21c2447a88f311fa2ed45ff8c7b114e3cf41b695c304b2568c6b14259810e096403780db09d5096637393af04f60962ad1c013249a25b49e888eb0066239441e8b2b225a3244015914703de13343be55679aea1b9415a80a30012502634e8df50a66570ca0453af84f64ebaa84c5332813546c973d46b09d535d6004876d281209046ba85570afe15e4afc870911ea23ec47988fd176a2ffc5798c7b114e3cf4102836d11d6239c01988e5107a240c478842319220e7440b802b0b3644b42f784cd0636072ca844d758eda1a7435e93ab25ce57ec145902704fe19143238d750b3211841db83bb1ac61c24968896d247a4f44009894311ea23ec47988ff18be0e74475889d11ca2fe45798ab90f2e319c96991d107920b0c3c0540980121c44ad188f527562ffc102836d0afe57e447288d111e20e74b145247973615f425d478f80d601b492342b580123364004869d056a559c3148b9b0afa15fcafc836d294a004c17786ef235a12ec13d806b248d0ad6ab380090eda1c2447a88f311fa2ed45ff8c7b114e53c415a91e50aae15fc2bc8f3d2bf256048969621006e1e3c1b694a5014a58543d0945b071e586c32d8b2b2812451ab0aca890e8e2972a63c6f719210db62da846306d90ad600486e501461a743ae95c31bea0ad4b0b95f8856b00243ae95670eda1b9c6fa86e50146570c38488f529e22ffc5fc83ad298e52948d082cf0a6616640ae806f056a07a43d08b2b15022c8c52e556780123364004869d2ace1c244798c7b0ec61a741dc83bb2bf2587aab3c69d2c5658b4672961502be589c14291e50afa15fc1029566ac5b0ee41dd875d2bf257eca2094a49bcf059c6f38550ac571a74813827f1586191432384612c460ee41dd9624ac53205c4b856278c8a1c0c1c25567802e559ab12c0132949531e6fa91e5294a44f4a6355a380121a74813827f1586191432384612c460ee41db83bb0026568ab11cddb23c95886717902f14ad587e1dd96190ec2485c2ab94f500264f444b689010e8e23aab0ec763242e51c2b0dc73b0e521e82b0cc5790ec1491e923806eac2f546c299561581461a74037845b2b86532c3728762ac270eeca3f80172c23004c480560f820600fa923c45b248d4d363ae934d0a71582e57988dd0d162fcc15d86c8ac1319443d38265063e3fbc2e084deabeb03344ab55f3aa2213aaae3c59b2b8d57965678742ab8f2c844ab85c2ab7f13047c947a58f4a2162a72c27f0aa1534e16681df047d530649087549f271cb47ad8f92a9573484613549d82ce02227adc72d1eb550fe2318086a81f158c3aa539b8b36338a176c673120a0bb49808649093e1aea9a4c2a727554bf667d8a288b9b07a47124009801217343114bd58e4a2f52922d4530ea919ee52c91a314b9197e53391a314d50026004867b152a197c9a4838718d21b7c37280a328560bec51e95c326ed197e2e6800915062a2c2cd8a4f152a297c33d870911ea2fe464986bd0e66151c071829d12d2277c32f467b8012293c2e68a83152e2a2c2cd8a950e1223d45fc92d311fe1e5c5da896913be515c26a867b1dbe28f42a7838f264e196c3d587c505f6332c44a904b1ce302b406a467b80121734541867b0aae57945278a950e1223d454b8a8b0b362fe4a2b87732aee23cc63d88fb15e62ffc5da89a712d2277c1ce802b1ce229b46648c91225a2be426695089ce30e742bb857b27c60bbc3508285235a19347388aaaa35b1bbc5d686468cf700242e68a831516166c922939b0cf628f41c38a9505f61c2c82588f5018e2fe4abb84eb0e1623d45278bf90e6625a44ef86bd235a297a33dd39b248a00249bb867b07520e9c97e8ae52bfa23b29cdd24526931d0c36f8744a48b002492283ad275619a4afd8ae50a664e6c4765245a48a20e40048a9726923b7c51e838f0a660524a555381860e4d2e0e68360a69300245728df511da0a1c1878b570706069c0af86672bf1491600490ed96e22a527bfc30f070533ce05f85c6996f0b143774b758b8e2dd46a2494b859e0dfa464c2fb0fd11b662608a1885032fe45ff8f7f112902fe17d81ef196e2252004c0090e661af42e68665014602fc1408a8714fe292c2cd86d914721cb4679892110420bec464894b14b523266ee83fd1646170c14e899f12c20bec0f788c9109933ceafa86d98cca028c876943e850302fc00495e50b9a0a0467994e50cca028ca1f806b00da116cae193211382))))) (q (q (q (ReplayFast.packedGroup 6 0x56643d0859b11921ca41c7864f1c3625244df8987143228fc55696651226522c8da8371015205c41f983fb157d59f69ee86252ce259f472856178d66585ab4dc01311c959f631296610e261d946c18bcb077e48f2ac3c389274947fe52c91ff14593946313834f2d1a3726a2d955f0a923942464c64f0b364c9c3948913121a37746e488c89ca3394451653dda7ba59c431296412cf9551e50f89cb13262554aa389211b2a4e9a9eecdf52ce2561cb3e8df50a621c144da85b70a1e4f7401f567dad1a59f47de5699aa422a42b4bc2d3047d5a565478687152d5a4e53e8687150554ce0469532ad2328ec52e968f921627e2ac3c30b061a561ab46ca8105be2972b45c4e3209e1c4c3b2546fa8de28cab44c61f0a9255fc5165687802a5242622cc450bd53f3e3438fcead0b347c63e8a510ac64532b0ad6610e261d943b0961517960b5c91e568387fa293a551c64f2346297c5518a4ea94f529c51e42df94d6166c54789db1346259452683fd1ada3be42b0856510c621845fc8b251646170ca7b829d05bd58c6009963095472a8c6e44e5194b228fc25a864f08464c9c48989151bba378468f88dd17ba112c6108ccd03d2011472856818d664932abfca592afe280aa53d4a7146d59f6a2d85490cf559c63128621187656e43128c3b0c4259c4a6f56738a922a5ab38d6710c4a28ec61d862102dd59c63128c3b0c42186cb3996772b9251ec310861b0b3605bc4a089b7145e27fc4bf8a2b0846158cb388ef52cfa279cb3fd19121b559f628b8f6f0dbe59ee05184e2ace32854b388750acf3348c19656778a2259827eacfd5117d59d6448884eace7189461d862129b5320e2118c82ace3348465d5641ac8252e42995331a662319ab37c9131ce959b600d8112acc31424b20c9b50a61577651d8a4d14225774513563f947e2864aee8a02a99f2bdc6105075acc213a280ed07519751896b2085f50c4a28e412c8a8d150e00242d4963f0cd63a9c2ef8389203a283c4998f631586191451286b5299e56ca96fcdf525bd59ae592883eacd3034cafa4adb81ea033456d566790720d8ab32c3010e5220ea6acc2e10d163562b31ca3719ea27fab30d46b0a71597e51690d513cd59765428a23219a2832b2dc2af0755596650a8a2f298e279aa4fc08d293d59561de8768a437438c29982af030a01ba312d63f04b2595431280090b5219ac75385f50bbe07a449986450d6a1c4447a8bff2cae23ec5e08ac30e0a504490d88f517fe325a90dca35146e27fc174921aacaf325c9265655ac7e59042fa901da03a438c1d581850a652d7605482b987920f2c15c818f16b9573e23795ceaca728cc51a8a2d145e166c99d564fa3360f02b26c64d2b8d3a9e3598ea6ac7f5934b20963f00121ad435985a90bea5334b2785df03b62b0c38281dd25bd59462d487051bea5042b12c0152c49593600496410bea0964b268d74a43727fc90d8a1485470a8c56152dfa5be0212b27d0550c62056429a564d8ef2592e89e8764ac9316a415a54f9aa3a53e404356478b52023c23082a70c960a240f28704854f11841535645a0aa345a80ec2012039590e2cd87e8ac83096431156178eca0b5cb0b563f84b2381c004499188c22642b1ed407077e37aab1dc7652c7344f4973563786023632b1ac1a103560512b19d24d24064c9a6f5c0131bd5480e009801524062392b11c463282157ee51d8a5d14d6289c26083010fd152ee39494ba85b30b6454355dd884626368668af51975096612c80090c3a17d44c655ad8cea3362ad2cae50109531633195a4a48f16a4ad6478f8b521a74331878f248e53124c6c5a90d3a198c4c655bb945a5454a84ccdd143151661ca924ca8131a743318d16a7f71ca4add504f8a6613ac0d3946a9a2f16a48d082b58c8a076c2ef425984b20ad4004904f1c26345c36f8e1c9a2f0a1435583b91a2e588c32351e59c261aac1dc820527f5413e00491e5056a002412c83b9077656cc8279216a69311849a4504f80120ad412c83b9077656cc36f84612bf6577212cc00904b23c3e3b68c68973713342b28aa88dcf199cad64259856a2a4c12c945885b343345124259856a28e4004869d04b22e6c16c87628dcb0e3c3948bb5106e4c9c1b0864d209d0b6615a80091c2615f42ab962114d21a745498a7f150e275c4cf8961077a0b241678a2505b2210444588bf149646b42118c91225a1934333854d18421334a44816d043a2b8c3be8f0f16420a543d342d9856a002470982cf059215f434e8a93176a4c9c32691ac84b3002415a869d150e29fc36f9509117e1b942bf85790eba384cafc862914d21b9c36f8a4b0846308410582d904f64f4c12c46e58dbe002405186e52811542636f80a30dca1a7451c8bff06da570ca84857f0eba384cafc825912ea283a12cc6e50dbe028cae183ad04b154261b680a30d3a5422985c30926154ece4e7960713754c2e1db93b3261558c600a801711c958aeb158a44ac5f2aa42f7562d944e29aca6389f8ac5729ec52a874714c5232651f8a4109822322b14ca35145e28aca2e8c90ac4f295c52894f7147d58862bc9619242e479435596152479587e1de8762ac2f0efc6b1518b97fe0bec1c4902b112a2be48c556158af2568e0d581a72b6214e2a63c1bf00c937ae00a94a2856b0ad433394c702be002434e86df2c32) (ReplayFast.packedGroup 6 0x52462a883b106e196432d891f17be3c72890d455224228ec52e8a81152e29aca29859b2c2b1304adfcf1d1eb6247a890c5211dbe1e84ac0945b0a92153c2a68a5f0ac60e3c7c0865b129226fc3d387db14be56042b18f1d123e20dc4908c7d2b0253c4ab184230dfe448427f558d8a2a2ba2aa3c1db0c91538e48589fa917b28b452a8a510b3658fa312d4532a15060e31288bd177a383c38984e70a66138c0c18ab30145522e3b58f9e9c6728bc528890b13d92ef65de8625117a1dac719546b8eca37f416b83c1034e1dac6fe873f0c6214d2a33d46728c33014ac24b27964e351283acf6305d2287c0fa93a49bd71d941df82d71bd61acca03947100264b0c4858900977b22f43128bbd20ea4f729ffc10f22b14f7630d861f2d324edeadc8d31a9be1a1c0b78a2f13fe28ac2118563096a34c29a9d14b11ae1b32909ca2d13d63af41c48b1c9ab3518452c4bbd8c4a35645de9640a0c7293c509906913f535665de8e1b0c4a35643108f49122e28d44ac8997139e295c5458a7b14422994523872d09823afc6ca89211246249c410882d109a23743cb83890a8e40448f192a1258a418a48bce1b1e92245c04f8a3d14da293c52f8d6d0846367c4358591255d3d2651b8a91150a296453e872d0b363d225dec625117a41d45de51139466295448589f0a1d74ffc52b4cf3921627a262bca2d212a446475e4bbd977a245c53d4bbd8c4a484c1a7911318ae28d452b8a8b14ca513c52384c107fa12d478e890b124224944f988811bc231f445384df177a113262bc59b013e29b4527906114be108c1fe84b51b3e3b1443080e5164a37d4664905718ad027e2cd868724724d4c87586530ca20ff425a809f145e25344e1898b0e5a3af4490891f1bba33ca9a9d2390b364c94875ca2b148243acadf5239947e29448eb9626a427444c35e8626a22718946ac862114b229f4542859b146e2a4439682fb0c4a22f47a49075acc21c4c7194f4994ce5134a2493b69e7f166c79f4d598c4a22f462e8626977b2ebc2cb80c7008a48e248bca33148a2a0c52a8a630e5a130464148bd8c4a59c445e8a851512245c2fa861f141628d41ca85a92706563248bcd59122e22f45449671150a28d453d864f264e245446e8a47096a2ef43634d598c4a22f451a8a8b1ab2187c0014d59ace222f45448a8b122e2a1451a862514f6193c993890d16d659dca278f1c957f03349094917a8aa22f631288bd122e17d4b458abe99ef16a46fa8705282235d255fd6710c4a22f430f8abf298659c431288bd157e5a22494c92923a12afeb388625117a245c55f8cf7149a187c5088a6b084628ec1c4905d1ab23d2282eca8f05d227e43008f9d9f3a32b27a4d6170ec137ae3b287611b060efcb404cf78c4a22f448b8cf70e2a37ac35a875b0d665944aa54deb8ed2591c1de963c9ab31894389861f06a2356435a875b0d663d24082954a9ab318941a8861f00a21da4b2383bd077e390c009946499ef1d943b08d83077e1acca038dea922f189467b9677122d33de31288bd0c3e59c467b94df0b5237d482e8704922f189445e861f29b52326a71844a917b18944649677117a2934b388a8f119212d45358a3b05f62a042cd8389122e53dc45f88c51a3e2fe45ff8b3911b655dc77c86c70b82444c190491791922ef448b48bd8c4a232448b96710c4e09046ac88bd12aa264c4e58a33148a298c394842305f64d4c50f8bbd20ea319c37d946b27ba1c4cb1d546b922624349d3856122954f7651993270c9a59ea9a9ca4514c6108c3138241177a41d463385990e0a0c2c1868df511c941d625a8a331396264c4aa88bf118a347c5da8b39114e236c2a789d9088a112c366912f0f52507417092e7245a06345524bbd8d0a41d245ecd591192245c26a85210b36193c5de8e1b117a28bc4a6898b14361ca41ca873b12263774426966517ba170c1eb80b51ee307bc3f148bd8c9e3dc451584b520ea1a1445e5075ac721da27b8c7291c36193c2cd93271226245468f884d2c16572c26584cd122637745ee864f258e243441a93fb03de07dc7b84bbd9ab2193c2cd86251192245c83a8a2f14824c9c25a8913122a377446e95770d8e1a143b087690e260ef41df84e927a251ac5de50758c9e45ac51584b520ea22f645e94f6a0eb1a143b087690e260ef41df924d2992118483a516b8c9e166c3949327122624544868ddd1a3e582c41a92c717ba572c17d81ef03ee213426584cd0f06203413b93fa9ab3245cb388d5914cd3ff60f782b89ab359c453e859b149218944648d5929ee22fc5fc95770a66138c275851721c9356634287610e2653242714917ace2245c5478a81149a2a5c5358c598846475c6134917922e386cb3894a71dbe316453e8a451506298cb4991d72a8e1bec6334c599c363b7c2cd8c590c9e468c4b489df14da293c51493270846244c63e8d1f109a319c66484cb099a1a2457b8aa90aca13fa62cca91144651341ca8f1d0a66247c0a49352922f59c448b8a7d148a2a0c53194512d2633548eb916b1241245e31288c92ce2529c76f859b071e1dd47b78ffd0c9e468c9938969134e277c5368a4f13f6244c48b891905f635640df9191104221344538797245a40ac0f7919518b13ff6548877528f23dbc4938ffd13e923269ee88c9157f585431248c9ace25a34a2d967d2ce2)) (q (ReplayFast.packedGroup 6 0x1ed624887b490ef3cf443b569d80465a720f6d2c703d908f601c823ca59b02649664e3da58e38f2b0dc7332c354c462b9931093031cb44c053ff861a4ffa659c49f196554660d39518928f005c4a3541d804650725f5c6b917d535262d98d48a79f390c9e74acb8c722b2a684c5811a114ede2d193b6a407005c9015423803a508a9f9d3f302814bb600e92ec86e30bec1b855678d6a559a102c20515c94f2e17d93caa8d31ca4a3454f5835e53d29d6c2b3275933862d98ce0a38b16b48e24f0d846e3c3277bc5b71ded521e25094868cef169c33b547b8e9251ea92dc3e524b559963d487a7154a4edc3be4295852a0a7465485930d9d57d60dc922aab631c2447a8bff192e07a447f8797205623ec5798bf905f60e2482580d3019a262c4e1894d0f7e361426b8a629b0b4cbcae381ef0ca2411c3d386891b0a1df2a46c09701320f429dbc68b043617b25c3ca8d07120bec52d8a6909822a1c4eb899f12c229fc92380cd063a208c40e882517fe2b8c5798c7b170e210459884df20564edc59086530f7e411a9dbc1f70b82582c82352478712130420a8823103a2ffc5718af318f62104ae38b310a8e40ac32987a70f661efe345893f0bd910561c482fb09820c7470081f703de57d42a383890f4e1ea420a877d08521efc421902b0f7623142f785eb127e43ae3448aa48f7722443dd84f70ac211423dfc42918fa347c3df8b3108a13e4e34987549e93166c5504d3f92c2267c5438a5b14d22a54a3e84c105f60e243968f1d1242247c63e884d106e2ebc2d085a3295a152c86790871ea933ce331924696fb03540548362922f0bec2a4838923022a4a1d7c183075e5ac448b966124ae14548898d3f1ab22df451a8a2d14561a1c2cd93250c9a14c4299874518af5234ad84b7d922e598428a90eb1e920c94b5883af0306245cb3085151a7e356492b911309de1a1c62b80bf99e61a1c2cd93250ca2194c1fe872d0e9e2df4490891f1bba3784591908f1eae02fa7a4d641122d37ae88a89e89a7f37ac48b96610a2a538a638c9ad0a65245e6f583af2d62060c48b925718e204747a496b5013e28d44ac899714ae513c5238a7b0e5a13046779479096a0ff449088811bc231f48d484df089a44b469f409fad6a1a1c04f8a5528a229142608d9714661bd47c952578b5219ac2ec96890bb531c66ac851b222631c4390834f276d415e1c48d449d8b2dac3aa4c719c36364c396966528f238cc4908927098221343cb859b28c5245e6f583af0306537c48b85a90cd6495a48bcdeb2d622a44a6f94e3149e12d45368a8b08460d4c8308a5f1506245c2cd83fd1b3e3b144308df501ca2c9482b8c7093033af44c090d0ad6f557451054e394be538c51e56b594ca027c5314f49946e0bec7a456b394fa27d452490691419418e8318a82ad6331741d7546b8ee241ba6c9ca2f28ba28f44f38d93142937ae1d7876b030651ac7a98deaa8d70ebc3b5946aad5b286452889eb2d0344545f883fe90771f6c0a943af875e20ecb408add95ba297241dc83b03065a82802d005146e28544ff95a3873a4a7610b82e9125140169938913253a24621d7c83b03061c74b5696b1107640142d48df522221c141858999075e021cad156b1a00a20ec0c185a91bea1c1458c81dd0626030c0608bbf2d5f10ec5af56adad421dd265fc4cd197d5a163439684ad435a84b55c5a90cc617642ed902da96a40b2b54c3530e4557ee32686c6a4fb2f041265005ad02297453584c11512268c4b28a3b0a420bec93e8a9728a651ec78e8921123e31f442688370a96089c2d085a321a202bc802527dad0228ec1c482fb14ba29ac544883b030630ec54795fb149a108c25a85a91bea2c640f4927d1086444447881fd2162284293ec8211bc249f419055fb9076060cb408a8918762a3c2d48a6b14ba130451d82fb1bea289c1c489db13462594afd86f5163207a46a293a51046207417382e115e62ae463d8fed2d4f2cc4b52d2a1154957ee5358a3b149a108c25a8a27071237d458c81e91a8a208c40e8c73157257ec2f291d0ad471f3407c56a18b52198c92bc5d90bb652d410081fd24ad5a766fb969cad3f37ec3b78f530a355a76173941cad03152441d81830b5228b43948df516325a044898aab0c9a5a2e2ec9689a96a551eaa49546ad0307a44108b2aacfb0bec1c78729163207a459593a51046208463989130d822aaab38c3530e3959965288a5f13d6594688a8fa5182937ae6f58760ac8f0c34480563da93e1da2b1dc1dd0bb541461c7872920a147fe0db8f7197e238e61808ae097bb1704190495f9a3e464461081e912bd20ee41d8bdd14ba38e456eca3b0712242c4fc835306a22b7271ccbdd1502297441d81830e425a4416fca890a2a0b7a5eec83b17ba38e45efc549145a295452c91ff0e522ab41a98919222e27aa5eece390a9258ec277883b0a4228b44a4898714aa29641c787290c9e166c55682fb17be244c4f58ddd104221348ca8bdd0b860f5c7b8563ba8aa20ec2a48dc994aa37248ff563999b627aab0bc30123a64332ad1d5a3247920ee61d883a97bf060c5fd467b8cf6295241dd45517be20ec51d8a5d28da242c1a989f8a243213486d4c5581a20e461c890da97bf51548908183107628ec52e890b17f627e241dcfbd0a923b7c5168949137e261c52a82fb0a66) (q (ReplayFast.packedGroup 6 0x19ac35a91a10ec534c648592c2882b347445e85570f4256042a484149a3b22f42bf857d2afe1dbc2cd8d1d0d561bc41648d2b0a922a02695c61b08f934763b78013002e00543c788e4958315246b148bd8afe15f42cd86fb0b321bd42ab8a55117a522c52e48bd97be22f452c86b514a254dc51f95630846222c4478bb510ce2aac222864d07e25474a988ad2917b34ac37842df977a0b7c5328a57098228d42ab88bd2b7e2a2a45eca650afe15f44b68a3507120bec52b85570a922a2445e876b150a3e7c4e78a3512b2265c48589f30a961524544876b12da0e2417d8a7b1b061ad4510876315b61fb4164946706a6291c25a83fd16ea07a40f781f704ce0114226886118f6151c8968ac0917b2a2452b86f1077a288494589f328d622f453d8a0b1a3a291a675d2fd13f52f8e978816e97bf004c00b96bc8de31dbc355876285bf2ef43788bdf05be28ec5f18d3119d628f404f8a369a6328ec51b85570afa15fc3b5924d1c6628bc5168d3114665afcb148a2b13fe223c211956a9a6335b45154be3946e1bc451d8be31dca364c6988589069e3ba492683c3093a371429b80211de60d12774c1af035a43f4b1183449b27386c6c94be3945a155c4f38a2f0afa15fc3b5924d17c638ce6c18a1485bf2ef45ef963f0de2155c16f96151c66299c5368ceb2d6938ce26095bf1522293c6b68a8319d74f7492b42df977a2f7cb1f86f10aae15f42bf8ceb05be299c53593d10ed60e2471996bf140a3d8c7744e338ed64f445318e331dd3360c50d4e3387121dac9e88f63140a0d4c52084b507fa2dd40f486b50ec61fb41648267008a1134b3e886285bf130429082df1c660d44879876b1ea65afc2fa964d1dd2108c3a38db911261a143cb8763077a42c485c564da89236e434287630cd6345a879c43f1ac6542c1de888f21e6219c2d48ef922220fc44a994a49c670e2426084150ed65afc7199573084636e434287630cd60f042d491a0aae7285c7b18a009c67288c5069449131910561c484c105f6542c445888f17fe219c18e84dd1df10b7e20a82df0ed638cc77490758e8e31f4451888f10ce23742118d6d096a272c2a3873f0896165c326969d19993ba66c18e518026005c00a88ea9c6729f452483fd0e8e59f444542df86a22a0472882df0e411056719876b1dd2593420a82fb20ea27f220ac54b0712130417d8f6315b626bc49c89772172282415b957315a21052b26c24105f65934b47962b148a222c447889318fa108c25a8bff10ce1e5c451844b0b2e5a962a391e328395a3e1c482fb15b6152c2608d6d128a26ec4c18415104620745ff8ae315e62ae463d88412d621efcb53564d943e35b450b4ee987120bec4cd8a2313a629f456d854b14921d1c4458bf92c9a1cfa719ca8f150235b45264ceb977a1bc42bf857d17be58fc2ab968f29163ba47194be397c633aa774c76b1dd2242cb42cd8325853ba61c48ee905f6423448589f1098226ac4b992c313ca0adcab98db909ee1a24445889317f220ccb5896a4aae70bec2158429287a20ac4168bf910865ac4ab9563f8aae2964b1f8a5f1e3a2484b24d685147d58fe3788a5d14a2155c3b596ad2d7654dc51f84232d7e280cb1f82e91ea617d49a986850ec60ef43359648ad7f0d4c72656bb8aae5ab408e876b0afe15f452a843f0e7e19343388ab3082e05b44a996bb1b06004cb5ec01512015aee5288a3f0846261c4a489bf05f62864b5d95631b72222c449868917f220cc2e183f328795aee1c482fb0dee132c2668f75104620745798ab9106a452c2f7868917253dd66a2831d03de3dd2b56c76b2d5a5af4b5d8f9f14a95af61a7851b0e3d5aee1c48a032a1a30144ba4bdf977a1bc45ef8c5d147559f65fc9224ace316a4695c66323412f7e5de8bdf0de2155c6958c5d2c2b29acb0a8a969a572ef45ef86f10ede34ac30d946b0e3a29acb47835306a25772695cbbd0aae1bc45ef857d0afe1dbcabf8a6b1ac62a0452686ab07fa1d1c3b1888b05920b3c5fc8d2b235958461c482fb191e25d44f1557f8ede31a26f9c2ab0ddd2f7e3788c5d14b922f63b886212ce11bc639987a1117a15242be86f114b229445ef85a92a6e10fc51f84230e0a55fc888830b12020db44a9864d07e237cc993557f94b228fca9b957f0c3e59f46e4c01b003a0c4a5efcbdf1b911bc639987a10de222f62a4872905f6155c2908a5f137e29444a48f1d1f0211cc2a78921123e21345da8837099a51a45a781490f4e14dc3ed849d02a606342c646f18afa15fc2a4876f0d3a1d8cb0883c105921e3c23e8621117911f6375847d0de1584634e8d832c3a501cb0856b9899610a468752478f4e48d43be4bbd875e2a1c923859b14b62ef42a496b8ad633fb4590c65303ee2c82923c3af14b615241d78a8714d228e452584230a42296c260899f13ae25845de8a932d622a34b5c83fd1b3e218c5bf84df019a05f492356b99526495c53f56b18a420ebc51c8d811a7d31561ce8c54a0eb0e2483a54798e9251e2a80d5010a114bfe39592fea7ff00649ff5519a8225462a4cc57b2931507604b941c97d70ef45f544d38ce6134a9f2c5b527c94ff618693fca38f0c348e356198d5a58642d78d0318261d842c187ed0c1a24bc167864b234211e48e6543d865203dc07a943ca31700e48c556098ca65822498cbcd1261) (ReplayFast.packedGroup 6 0x2774b11c1b90b2d577654586f50ea13816490940e92630ba40fa84c11bba2204400882118fa4544498825309ee0334068804b0f361e749178e05273f0f542e3537b9516158c2a5899712b2090452384b526f6228c46d89210a8e165c0dc87550d1e1a344ee82e70ca633329bdc3fd098237744408de118fa2f1426f844d225a0334024879b245e1df4841c1ef16452e0e89d859b24721304aff8707013e3b8cb118b8326f6158c343854b1ada4e7c4518f3d21052e0e5e68b8318554e7e6ee880118564e7c8afd15f135d4e7e68f8c1d041631f45d780e5105a166c26085630d0e36e4214842b2c264e7caee89fd13c658961848351068d4e7e17481f50b3613047718ddd11022004410915112625ac412980d1273d588e2cd9239098244ec77195ff0e0e027cb1188a326f6158c343854b1ada3cf44a29082a6f7166c2608ee312d2277c5278d6d28ea15842b2886310c22fe459296b119924deca7b56238b3613046ee8de118fa347c61593b3166251d45278baf184e3074072842904162bdc98e8a16a8eb108c6cf5179a1aa45e4817531d861233a289dd2392bfe08141138707013e2a14a26859b227628340fa94750e8e4c745915475a89a152c4e9895d15222a14399962310862484a3c87550df258949949474ac4b07d42608d391c1a22c445d839918f6201c41384f70a8e34a42f487a9273e4592b11c1f50b36274c4cd895d1bba22044008821105a31f468f85c70a8e24c45d795ef07ee033406880e52c2638144fa8a230f3a0d44184804b068e082c8b2513b844e57fc91c944d0a962a142cd89d312ba13041209449149213dc1fe85471116223c5fc8b7f10ce170c5918bc508920a7489d56159922292291cc2272bfe295c52a8a5f14b21a1c91c561385f250f2affc2050e0e027caf6c76b2bcb579439f55dd8fa620843a955a585c21b22771c03b006e00e48ee4205844e0814771968d15110816383809f040a564e55895511ac655fe1dd956aaaa355441888167254d55ae0b28b512aa5559e1dc947f0776005cb4d42058a920812aa9c08b0afe5694a87c4632b250816383809f1562509c102955117be15fc0b28df52a1d554635a82852ace16d4a93c4630c95543e5a88900a84f0ee4b0950838b3613046dc842b11b624842a38f9312b61ecc84187a69dc73ef42a4950e8dcf347c41682f92542213426584cd18161e0c2f586890f6d089e383809f044e0f9e3b8805c844f089c047808d0e0e027c230869f162a510429b808902be16d437342278e0e027c1f382270b1a06a40d681af16a243f42318ee3203f0c4474991c91b5603126cec309068a36741a5422787ce1c1c04f901f14d62a5c5448a5d1502514c11386f92a4e289c1848edd15ca23c436d8ce5284e2d42a93c4c113b625945728df511e207246cd89210eaa1a1477b80692755528e8f187a69b3720b463e92a123a20ca4aa984f6844f2974a29854b1512166c54b8707013e366c8228ae514ba151c184859b14d613044ed89a312ca22044108c7d2352213411384f705fe0394214877d0f4e0a2c22b88f10db60d141a891f509ba54ba80fc549203d509e0b295fea2431c9417c9120a03f0f9c7de8707013e29442b1901f15ca37d432694a3284e57e21f3c707013e08443b79217187615fc1f39624a03f1c9480f8aaa9b3729ac5448a5d144e25944d189db28a60be46cd465f8cbe298aa33d527144d500e07b95508cf719ec52f53dd81ee03d455352fd8e521cb454b4f478e5a0c047a35125860250f2879c27104da0b1c11f4065837e38e44148064a0eb126c2984fa18b5244927aec59f245e1e0c3d387df0716433c4e24f558afa15fc5c3924c8f2b1e5467d4d3fa38628125dec1b713d92e1e1de86f085bf5774535409f813e2a1c16f859b14fe166451c82fb14b629a4260899f13ae25845de85570a4234fc1c4857d0afe384c35a82b72bda19aca8e953127a63c3c4778a8d014a44445128f63170e20fc40e91e31d6a351216fc09f14b629a42608a39150e275c4b08bbd0aae148469f83890a9215f42bf8e1315260adc16f86b50b5219aca8e953127a623bc0529111144a2e1c40e8d4503d2364e26b80a30bbd2e1e55c8c7b2542474427b821d181521a61a6940285bf027c52d8a390a4234fc2a48a931e1e152c5c3423d847a0c9a0eacc8f13e1027e5de85570a420b7c37a86fb0dfa027c4cb8a5712b2299451a8f5d071221a45458f1d0a96248448f8c7d106e2ebc27b836306c20f7c84390cf03aa3d52434ca570b3215f42bf876b2afe25b454288691b2629ea434ca3512b2265c48582b707121bf42dc859f1b06288456d9467196a09043ce87f5148e012411184b507fa4744434844c9ebb027ca2a4d1d8df61bd454b8fa1151d344e20180e91eb9105668983fe813f10542cd86fb0dea155c04f8a2f147a28cc68e8a371b2e28aa68ed46b0f41027e20a85890b36166468e8ee502de027caaf8a6314d6187c45ec66b09ae076c322409f882a34740b7859b117a027c774c61f24ad027e541809f14f922f637a86fb117a1bec37a8549152e38ce6418a4c9a3b10542cd8c5d02de1884b50958e917b294452f8c83147d10562bf857d0b3616642ab88bd1a3a10543b58e3314c6364c9e84e338ed6166c2cc8e331b261dac2cd8a7d20ea2912719c013002e00547cf88e49b27)))) (q (q (ReplayFast.packedGroup 6 0x248446d804b07f23d84b3943f987f212d47b086cd05d2284a025c227033a012c490940f2ce501661ce8fb880970f640ce8921044e064c1fc87331242236c4218707009601642b18a1313f633d417491051959016646d91631146210c2a58059037e45e42cb90f7006e1e4407684ad24ba1b2488283d080b324843aa89fa8097458c26085b9023a28045278cf505d2158c4ad874d1f26151c366854b0dea1be42568ee300fa1ecc465866100b23eec401804a8c4b0b841e743f9a8d62a44a26875487b3064c30f8227033a248446d88a310861c1c04f8d1307f2146c3128c951bf63adc1a783d910fa221c59287d9212e220a1eccc950c3e2f341ec888398e6402a312cf610c4a06fc916854b0a922a5c2a3946b15224ccc25a923887f3108c30f8707013e0d4c5638c952d7e1dbc1fc887d11062c9463d914b10ce100c2f8924511ee1584b03879115ed0fe621184c1179a152c5e78c73118a231c59c88911066581c1fc91550e8e4a842b08bc52af531ce211840318ce17c4639874711ee1584aec8af698e71664447854918e62a3a5e7c4c10a962f342119245118a2ce4448960707f245543a384fd0ac215940728bcf178b12d45e25245884617c41058da9201715245134ac78a963d84211861f201628a492288c5118e2ce4448883307f21d1c9508561266651ac2a48ac6a667277c4d3896915224974ac1524593be25a4211840318ce17c492287472a7623da922c599111e152454b946b152231ce25a8c72a0171c1c6d2809e9ec3158c03f93329a271c1c04f8193033a24843d28d129b5f0c241a14d13a81e293a5e2d25d0d992b1e9228a968f4b3254a784625a81e27ea1ecc8c517ea1524ae8419d9a3e100c11386251a2631f46f08881032616e4383809f179a54bc3d2819d07b2108c3a38e8d2c0e17c42b0856301ca082c57b962514510f662dc87a5098231f48aa8881179a152c68f84031bc2200450093b305d240cc2a383d900962b1c26f44038852402a025c79b0f4e012c0f8825287b3347c41085b907b2100c6d7885905fe3eec02d47a5898231f48aa8881179a347c3e980d1037e43545e281290a8e03a41ec87a50e8e22cc2b18a128f4b1e948198f60833b22042a484c118fa45545e689fb1356278c2b1819caa5f089c4408bcd1a26347c63e8de10e0e027ca9784230e8e319c74696070be215842b185a101ca082c57b931d145154be383809f032636941138d13142e13044408bcd1a3e378417c8e572766293c2b18d9aa27f371c51447a5809a1e942014ee788463b9a689c707013e064c64a86250d7a089cada85b92bba2844689952f227e289aa97cd1f18fa0c241db8351068a57045264d139a3e40cc4d189650fa622044fc952f01a206fc86a854707b222cc68955dd93b6259468f8c7d1bc21f4c26095d106a62934a858ef908463a342b083d90be22bdc1058da9144d57464fc80d121aa58b40728309076e0d3c1a255b58a92089aa09c3f1089136be2dc8f61206628021ecc42907b217aa5e7cbcf144518961138daf18fa130431281929b5f1c1c04f8193192a36bc1138549151e186cb55513f905a0182890c61b1f4136be6d78193227e089a11ec2f9047a448289fcc7d09821896312946b289a5852312cc7d098215243124daf844e064c383809f192a36ba822c57f07761d926d7cdaf2d7e1dbcabd4daf8fa6152454789f90ede0344978962c844f064c383809f14ae089c6d788a311b6248489f86890d0e297c64a904514ba15342a78987137e252451f9537199a49740dc92398aca165a89fc227281e297c82295370d8d36be383809f0326089c4168de118fa347c6d78707013e295c3438a5f192a411452e85a92472280c174839d147e333447194130f2e44faa09ca3f14ae558c37d8dc72b6948e6383809f0c3e295c3438a5f2aa216a435e923906a628fca9b84230896111402283f1279217740ec8dc7047d48e64f58dc707fe28626d7c1930e0e027c52b82271b5e592452f4daf844e325452e90451b5e48e29bdc54f0a9a49726d7c39d1a3e4dec50182e90b2236ba9bdc61f147e54dc2d4842318ce31cc37a94129b5f1b246d783d0a473347c63e914d147d411632685a92aa23a9ca13956b17bd32563b5936e844f2964a358a5d044e297c3928563208a2964a358a5d073a186c41085a90cc6176c0f48d451707371c50c422784221dbc90b942717be15fc3b24193844e57fc0c98a8314f65144b498b82833b0ba42a584c1104231f427b819d1246249c46e87970d92151c99493f4833b10ac4ad8f930e9a2a9437c819c9707530463e962a840b03cc3c14193a472089caff8205032625344e1898b14ca29b4533859b0d0e2e0c25a93250c9a1944329913b1bba3254702513b91b61b3417095d1298138161fe84b50b3637744108de11646367c22681ef083a152c7f687450f4e1e741c3877d232a01225c1c193148124c622d95fd2642240a0c9d2392bfe081489d8b831516158c2a5937b14160ba40c989311146236c7028547199a1a3c346962892630ff40fa8ddd25b24414821419394160ba40fa8a8b0ac6152c4e7899712b213044988843114624842a38e050d1e1a34aee96290b8a22c445c88bb18f62fd4403882704a658fc02580d1032647d4823563f939e265c4ac879b0f3a1ecc3d481b9073218d2b14c6530d7e) (ReplayFast.packedGroup 6 0x530499289251bc2194432988a71dc611323f1c3dd147a2a2c52f8969134e277c5488a29149e2a0c3f18689128e20b46f091d10bd2367a4a3c389108640ac1e485470a9649723f1c3890b36293c1fe8b7503ee2a4425a89df134e25a4992864d0ca2381442188db193640ac2a59333283a108462243dd928e295c4a4898714aa296450c8a2d0b364adc343872d2b7e08744c08dad07ba02d43f149479c36251c53d9541150a291c4908925124e0ff425a88211bc2229c3cb85972d4a11324a3ce1b128e28dc53e838913a6266c4ae8a2314921cb478e859b07fa3444490891f124e41ac416879723a240ac49f8aa4928f386c3438c471e3a248448f8923124e20844168d1f106e23743cb9163128d3b8ea0e8596928f1cb4343838913020d844a38c9b1fea351472b81bd015e437415c49478d0e287c4bd893d128e285a623c687128225fc4db8a2b1466251e2cd8ee28a0b141462382ed29b51416623877500960bb41d7857b0aee0d3c753894704563bbc282871ea0cb28ac7fb89fe9b6b098c9e44c4785da0ebc2ab804b1b6a311c3139065222635640b78a2b13fe22dc4f34c4780960bb41d7857b0aee0d3c62390638a0a57a4777c34706921c0c185830d07860b3c16b9527010d311e1a7804b05da36d41d785770aae374c3908eef2226311c51e8a5f152227ec52782fb071206fc25a8c8f0b2e229c4124c479ab2311c52b8a2d0e5a418a623d079188e418a83cc9f3121628d2831c6870b361d344908ddd1a3e55dc2f5841912a61434a89833d2a01311e37a872d128225fc4db8a351456279c34380d1188d3bbe08488690a1a0b3c16b89b5267a192a6dac5a90cd6495c38285f50616177c6da8ad29d4f0d3c7264dd38aee15ec00a949897070c241d98dd291db1d14240937691cf03449434883935a14e2176c04b110623b452b8a5514b219ec52f8687215e0bb450188e71aca2e0a476c54911d939ae15782089bcf0b2c137493185660ec2443c2b3110d105e23f841691db220c0258ea711da2a045448965152e276c4d18a8f1262166cb4a8bbf212e27e264ac2af1cd52efe184907902120d447df85770db64562476cc9511cf579438188e702ce104c5df83831dde379a473c5b70b6a1c0c7638e450082234447688e711ca022401f8087010a25ac38b83472a2d3256857870505ee5acc8318c9506220c3c97488d111ce23944b58d64a15f14546ff87051dba16dc722810302ce104c2858bbf1dde1542753c88300963a9c1768a811512259454b89db13462a3c4fc859b2d2a425e0688a4d188f0ff425a93250ca6152c89d88811042311cb0442ed85da5792209d37708b64c82176c04b11060bb42db85b5009e104c84b87171c8a059c5df84bd267a42bc28685090aa206b41428e42a12f16dc2da87032016425c0b38bbf097a42bc2a88de706fe241c482857b2872099a857d3770e7a570a84bce450082021c38993c885db402c382830f1bfe1c4c38b804f21e6241c10380690ce653cc176930108c251dc137500b8612371c1a78edd0b6e3d846698167021e0ed45df8f8b8fda0d1a7b0c03f00820d1a753c241023a3a9c5408a8912ca2a5c4ed89a3151e166cb4a8a4d1dc70ff425a93250ca644ec6f0844d271e0122753c5151bfe1c1476e85b71c8a040c0b3850d177e10ea6ffc30f0622391464ac46306da473c55948838b52318c6e382f711061dd464a8a5714b2297452f8a190d0e0e743928d130e9e545458e96bf13d532562a4888318c60c4418788f108c616a46ab8c950a6d220e4418dd58cd64e12689cd250e9d32560af905498e72ac4563955327a12f3e108876f242e41149e84b098e4a53443a84ac7aaa20054a3f956a92b73a4c1e2467b8cf6295a498d579152d221e5848682910716a4336845b1aad1b2e2ef83d98146176a113c5a92aa2064c1dd93d10afa3a9c23086b30ec219bc1ec4193aaa24854ab593d08097012cac0804b03261c1c04f866b21c60db449893768097064c383809f044e012c36588798b5255443a383bb12da15f435982a708c20f643b04747aaa24854ab5896c8d971c1c04f86cb28aa1a142d4866b0e8e190a365d455151651ac54286cb14420c242d4866b1dba44446ea874788b64e12365c5630a961304a0782f91242248c4928927104220b463e88dd114e1e5c95091d10652151c8f180f50d960b841fc46cb939e25643d584f7132e27742128e230f060fe41e38af887f30f241e783870b2a1b2c3a2404b8e0e027c0c9804b07f2089c44185490e8d1e9613180171c864b449748dfe8e8f1a143a38a8f04221dbc58692170afe358a3a3c9a313b625943a4868509820d74290868b0d1216a44438a2705f21d1c41692a10f1a21e49d347478b52221c513884325160be44d189db12ca151c2a5895b0e8e2844174821719462a947f68fbb03e249f44114747914609043d284b50e8d256e2b2859124ba0f3a3a3c4230e8e165c44781b911ef219c85787b6910f0c241db91111dba33944784883844e1524383809f0326012c1fc86852d2a186c74a91210cc63e2a1fcc6850b5219ac3218645296a09fc1438ad287b32c540ced34d0c95012e383809f0326012c64a83d9033a236c1138d1307f20be42a48423192a2844401c2170be2231c419832687f315245088a271fee2a3c30d969e8097064c1ec8227033a)) (q (ReplayFast.packedGroup 6 0x56fe5018a3f14aa22dc4f555bb802e56d613195a380862e12abdd5510025538600b93738b5e519a6ebd4770096560ca70957b26e6012c30885af29c2012ca3b95831bae1ab44974dd7809602246eb845ca9c3012ca3b958302ce5382ac1c3b9237155eeabd80152a02012a82eca1120ba2932abdd477009616bca3394a529e246e400b54a58d6e10cc3015477809616bc44354398b6616c4a525321905a3292583cb07264131e663c8014a6e7540400a4e4ba0c251da443d4390096221c30a8dff26e631e47258014aad7222c27b5373809650e444386151bfe0f9c34d8b372a5e50ec0af957b26e5550e50d86d909ed4dcea78956b265937fe25084a50c05221e0259517110e2194aa18dff02ca2f64042528b94ce517c27b4dff80961c1443294392b4657942c687131bfd407e23f9372910f012ca8b88869c9705940d78b50910f012caa194392b06186430888871c96059480f95790109392e00980171c95221e03186b1050a192c2978463110e4a2a725c92f27c6358c85c801f0d0a1c949018e4aab4716349fc938eab07550ca1c804b2b0616349c794f12be24fe2ac1c04b28720594abdd01f28ce55e623190fca03f06b40d7901eaad71ac4142864b186a118c02142c785960b1c302554380965404025943909421294301808f1b8e49faaa0ca63143e0ffc4f8553b94da28a41ff89fa80232964a2f8a7d13ea28340088a48aa5f09fc3348644aa2f0c3ca224eb180d63ac2a80c4610d5e2c52a78d38f0fda2c3c3025439809616bca1c870506ee14ca640d453190229aaa33c0410086182222ec43308b950e602594672871526600b80151ddd519e572853328ce16c42d98eeea8cf1c146e3830f27f252e2a1cd43928ce012aa3bca5f149e284c4fd80111505519e57286af1bea33940445439809616bca1c8ae5009641e46fa9466a7df4fbcaaa54678872555435894cca873012c2d78b04a74f158c9d34b058e0a4eac582940f8ce61d129d3cc7f281d4e3e3048d1b0c054dc624f849b0c054dae30284a30c114d361dd83b928fe1e9400b801312da358c85c95a3003d2e0e1a78b82a6672a2c5488a292b46284a981ca89152e289c5518a112d2a0be4417821715e617b437a8d12a517252c2a8830f010d3d1617c8f44986b0c4461a4e75842e1a1c6894c1f8e4a1d4460f8e74a4fb0aac1c152458562081a91cc01d1f89484e2d4827f20aa19228fcd0df0bb211e403746d98db2286a8fbc06d08f22b4a32fc65f14c945e617c8c8ea1f3481c1e550df8bba0ac42ec50af9452519c510509794d62a2452689f91422476c5135079a0d605945728b51010941ae045808d2a1d0ebe1a98eb68097020c558804b010615e41d790632aa248f2831c08d2afd402e04695529f1725544c989cb15913bbe021803f0a1d23ae48088d111d6239447c8d6511d138168688ffd06c1315608483511f163efa562c3c32a951f8e177822b04dd02fe51d8a11219a289a041c04b01060ebc2ab80bf158a31543f18d2928da537c0b78edf13fe4dac50a4d298c4256323f1d4572d2251ec3a889270f2e15243f14c5598ba02fa562c04b01060ebc05f8c5d158a020ca6d4ac58af615dc310834f20c61c824a5c94b07052a8e5448a1100c2289a041c0bf07ce515c56280bf15460f9c0418c551a522a8c1f3854918a9359617c90689a5325244df898714aa27ac51f8e632cfd315652e89f923f22a045088a4d177f1bfc0084083817e0f9c0258aa3158a2efc04187251dde155c2a48a0326d62862594c1030a19020e52e8a81149a0ff40414b098222390a562c0bf07ce515c7028b29017e18841f3804b2b1a315431083e7009656345628949137e261c52a89eb143228fc52e859b0e4a359486d874f2322377434981f725a62c22562c04b0c4256341f38eef0aae15dc2bd8549009e1af44b289f91502289c52689db01a2166c17c83fd0a8e152c69490370ea20e6437b8fe515893bbeb20804a9dd30c3c87c4e05a016012a6d6c77125e134a649082ed1a5235964f58b7b14b934a641688210a9227e46b182f923a20bbc694820b03d209aa62ac959132e273c52b8a2113e614145444b29954602fa441c5090a1626d44414aa38b52448433194b5165214da282c2f918a90bb68fb8a2681c340542cd84b524020ff45918299089a165c121941c817f02fc17694df017e038428282ed075e155c1ee8921124620b446e9699154641e4343816f20c9311eb2e8a3695bb27fc5198d651429038605f82ed29be02fc28282ed075e155c07083dd124220b49b88ddd154657241fe816f2b723bd45ac40e18a0a0bb405f83af0aae0f74490882d26e22494453805100965a6455180e10a92437a070c51501c219ac92b87150e7d2a8eadd8a5681c312d42cb81b3028e051408180e10312438a3f1c9eb222a28b233dc7eb03f10f76aa18754817f0bb41d785570fc62b7455187e30a42012c17683af0aae14141ee8add0cf6090405f4add8eea187c726945715ba51ec9818921123e16a44108bb50f422cac6b58aaa87bb1dd412084ef023a5afc1ee8aa3947a2a2c5488a9715462a0a3f1c2ed1dd21f8c1d782410a0a155ca718d59017e295c50c8687242502fe8898d5920f202fc62347e385da0ebc2828557009614541a98eb7023a090427785210fc5311e3438a2b14660ff425a859b0eaa) (q (ReplayFast.packedGroup 6 0x4154b1d83128f1f42e49688f6324991d7e2d4876f1fe6386c32690050a660524a5d8a2f29ae28523a3c0650ede084402786e703063b243a3875f0ed21a146da808b29923fe45178a3514561e3c5194ff99c361ca41c79327122620848068b2b018e07a4274871727924af48794de7803600741898edc9b6b01943b786e7009e36d438b92150ed2379c99386b52499379e90b80c7299213a26dac7690306485468dcdb51a36379a3afcec9030644f470d949f07821fb4164826b03d21d7c9938a2f142a279c7b8c0ef037e59326afd49f07821fb46af46e780ca15f42bf87590dce145c77685a90e0a139c06c80dd06264154a8e4eed8a2e24126ecc0d909d124164be95448dcf01943b5876f0aae15e43738a3b151e289c4fc8a6b149a06fc71c84b52502165a373c0650ede15e410885571dda01943b7857904221dac2ab857d0afe1d6437385a9009e1c1417b8ed10e520e3c7b8864d2a3a1914139890506c220d441f81b71f364b0c47489e3059a02f4273861f1bb13dc61c787290b524c144f989e513da26ac49a89e9096a108c3728e491056218c4458689287a41dc22246e78562084476486e69e1337748dd4ec984223b2432789f114c647fc50f46e79dda1ca41c79305264e27cc4f289ed135624d44b992c313e2244c15b859b236a07bc3734eed945e28d450a8a2b1dda279a746ce830a6d1d1e108819328de166c327967d264e0e3c48989152ae620b446e84b5257e37dc7758e3913f908464fa8a2314ce47fc51b419393e6282c5328a3514423dc412340658422064c3a38e0f179e01946c18ea7069e1c740c1857d0afe358c4b68013002e4f4492680152c6245ac00f47478326597410890452aa23ba474687650ec648543a385570af21a1400992c31ca2005c0df93d1003e12d48b688a30b2d3a367749551208a064cb2e82111e121d8434286b30f4a25b400992c31ca2005c91e890301de0ffc417883115e622447464f098aae15e42be94f50f4a25b400992c327a2394400f8eed837e108c25a8f091a57359c2cb406580ca1d943b086b523e11d7e70d89130e332084af44065979e383c0c9965d0aae15f42bf80650ec61a1435a924d1ac625b496193d11ca206dc8b6884280cb064cb2e857f038a383c1d6804f0ebe0f0403282cf059216a438286450c96577482a852f017a062a032ce0f179e0194158ca3b144e27e4b408a6a80cb1d7c2bf83c1179e3bb40c9949f0fda0b3c164804f1a56084495882b10c9a3b248d08ac30c8e1c0c043852f018a031cb16864f13ea288c0328a668563013c70d8bcf03261c6438e826703d2081c15895310146166427580c72c5a3fe42e24719809e2f3c0c9871904d607a410382b100da54c456184110b3213ac06392172c5a4c9c2e295952cb14ac64be86472ce6138a90bce1b122620846e54d2b8b6e547438296732772077495884e28f1f166c55a419383260c946c1878f208a0edc90a87a48f1f064c6c18f6f0422383c5e7878f0eca1d8c90a85570afe1a149268d6312da004c85c801725864f4400a838f003e0ba4656884322da39423c7cd830f1e1d840c1871d0662562c298478f877e15f43af924d1ac6004c85c801728e24b0c88a801f05f621044ce86e50b5258c20c9c2110f1e4114aa88ee91a561d943b192150e8e155c2bc8685002642e400b8193003e0ba472891c3884612d49a94d2b8f1e57941088d2b0ec21acc9a64d2b8afa4d323c7ce0f0422470c0c1857f1a5615f43b193990f1d34ae8e1818304222f3c3af8d2aa3871c6c38e91ad8a2e0d52695cd2b0a2e1c6c3138f558bea138a695ce0f2986386c1aa871d0c4e17d42758d17018e19341ce962906e2403437a967c979f15e4b3b478f8eca1d8c90a857f0d6a358c4b680132172005c92692d12386007a16fce832ce6191a108cc69242e588434e8c3b0afe084431092f11bf611f428b82ef2586358c9e880170026005496881bf01de205cb2642118d3a1d8c61d857f2c42485c63482df04222f3c3d28d631ca225b485c8423042e0e748e88929105e0b6c5798d2b1842559a16fc69d0ec630ec2bf921718d21e3c16f83bd1ede58747aa94072d0a358c7288013217258c40db883d006622740fa919110850b7e3c7869d0ec6588490b8c692c7e0b3c16491ad0c9a59cc27184eb018e145cb14962d2c4a166c16f5625ac5258b42cd9625264e59f65178a1513fe28acb2489e6ac4b244cb128ddd1a72278ab39ce830ba2192ab2ec517243d5886b108fdeac9b0ca45f88c3cac93373c37f91daac832b845f881b6ac7f2c343b1857f078158b64f88a1f14660194531562993e6299451a80651441589648989190fa61e5c0db965885bf0b7c5445615ab0a28d2affc5d10145003600684e2abe3102c7e2871909c557a61ce831aabbb187c9dc8312a4f71d0c006927aab47005c0098263002a568a8adcbf9096a456aae8cdcf08461bec6554dcf8846085c0778dcf19754cb630a932ca5ab1ac496a49918d5e264271dc439271d103e58c8fc5040601b42074d33845e0d3c6998e3aab934dc41f4938ea03f012c80f80a2ab771ac4325557b946e33745114dd7809651dc6eb857f0776396a996c6a32659375ea3b804b1bae15e42be89cd2af656eaae1ca112b83293445b89f8939b007400a84390d722732addd4771bae012c2be95512b75) (ReplayFast.packedGroup 6 0x12d4815838918713b6e38488f318f623ec5798867084638bc8968c91088a452c05980f70df61224b174ed1a1ce288a764c997139e291c5328a85146a25b425a83890e1a0bec15b95f5209623ec479817d10ce31ec22290a1083e4002754c7590eba15fcaa894411dd2046c36e87051d1e376c3388647262614da706d3592cc935ae9938d6b165536d64968a3a83ff16b40ff85da8d031a040378745055e176a6c4c1b924b934be27584e32a22147406e80d923f216ac2d68cfd925a22ba57dc70915f637e267cc4eb09c6147406e80d918664c342ec4cf792b2273c5a98a88979f0e54544492d85f624161c4942a89cb445451d416982d224142bc84e51cb616bc5588533209e069c2fa94f089cb05a42bc84e5120b1ab42d785792b064d2457593ce91d32a049208a1082d305a448288e91cb637d435685af1562413c21c85f50c0523a656c86ad0b5e24142be857f125a3b4421c95550bea02f42754169920a05a4272d4c9209e396a0b4c6ad0b5e2414020857d0afe2f3c27289d118e205a44744c718d5a16bc638846308722e143f682cd1a061b7c3224c718b5e56ec77082cf1a0513962be857f0b5e1ab45e789050082139467c938e89cb10e41f18c7109c50d5e5478cf51421060635c8e0682d3014400d85b12b923b5430295110a6e0f8c11b84e502d250dc1ab851d030204f2496c57d0afe27342d3892d081623a2639c7790ec531c6a4383e307d257ca5e7c57d0afe24ba22ec5b108ba005a58bccbf228d2666771844a932b16c4a52492d8afe15f42d390df0bba23a49c7820302362c5c11694168eb70ba475488db199a49045254245848a28ca2e4c9751409091677a85c8808301041228579233e10dc49685af1cb638c4a78861125cd091602082450b5e1ab4496875b0afa15fc4ca892f292e4d147c696730c891d6e35685af1cb61d6c6fa8439170a180c6a482d324fd2656496804115b21ab42d7857d0afe273449784eb2a2202f4a1f492d8082241656c86ad0b5e3ba4aa883110a72265408d950e91d315f42bf8e3a90f32ed43af478f837e27c23adc6b72c791b9e3b78f728c17570c54043318d462c32122c041044e16bc3568ad92222371c4ca84631de6360c5c3876b134a57ca113c30b2889064e11793c880832f3c020409d94222a046c48a3a80cb07d41c482fb2749010604e80650ede1dac0208a8914d62934211959321f628ec12285a9044e44441c488f120ba37d41a78192848b0104032876b2b2628ec5358a4d1512108c04e876f0c1609141a781930dcd09161c4905c8083027419280650ede091487d878f0b52089c382911100820d3c38a83312be23f1490a8087282225bc00f88d111d20fc4a2c84b505d23e7480d40418f1e089c027809d0b52444438290fb00ca0914020875b0eba1d6476889988eb701943b785a90e0a0bdc04e911121f609141928cf707e2102c4cc896f003e234447488af0eb612d480d86e510c5010604e80650ede187c0c98cc50816021c02093c88f1f027403282450f1e1c5c482478f8c16027487d80650ed609143b786e70afa1d640c9843f10f23a0c4d285370f1e0084186915890f3254c3c7830d22b202e4275478f803e2344472899d115d1b9ea648cc50c1702747768245864a0edcaa88ee9242a1e3a113c09d0a2e0d447aa8720832715f42bf875d2a9608ac1a48343061a3b6a08dc57d0afe005a04ec0650ed6064cac98193013a15e458f90632aa23ba429c8e42813b064c12295a100ca55446318879044e402c29c82f70f4a39441ce809d18323dc4961409dab42402caa885390ede318c1888017003e12d411384230f4a31c408d82f70b5242e4174809d11d2145c623860b027e1c540638fc5063a0fc485b424583261b9c28b95511dd2402c623824506a6182c63885398afa1acc23093490a7216d4a4e424580ca064c373839d18e6145c122892d14f6282c327920c925b0be41ce8ee9201655443b78d2f19fa193c4968e0d140133f6aac82b1141124b6211892d156242e2639c0650a2e064c774900b188e55443b78a851446299ca248a7d125a28341a9860b18e215f43598461269214e40b38ec698e3004c00b803c988f070c0c384e6925b166c17c8cbb03ea3f52373c1931dd224b4aa886e71562554c96146e7aaa21b9c6394b5d837e0b8a496d55115621e3eaa987a48ebf12d445088d9245a165c666856526f51d1e3d381ef197d1b9e0df80ef05c70be4b26409d842e011c04e8250848b285c50f89fd096a193c8de8cfc83271b9cb3b81930dce060c28b872106a601943b7876b29860e741228a35146e285494e89fe8563085c494424583261b9c0c185170e420d4c032876f0ed6530c1ce8e1b0a420b8c27183f10562282c5238a2105d2091c25a93a51252210c1228c6e85630e7470d9573096a1d1c7b18a0508461114431886b176a2ffc41b879713b20ac23a3c39d1c36439c840886285c70e745428a23141a311c496882b105a0b8c5ff883710860ac618d82b10639064e373819318e22c7a158c39d187a4feca3481bd042307345ae419380ca1dac15886e703061d1c0c985a91b6a1c120c9c6e700ca060c0278747032608443b485a9242a1ad4ac48704842344f46af8717293614ca0c9c0650ede0844373818303260e742d487050ebe1ad4359878f1b6b14cc2d4815902c6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x60cad986b513b133f631d80412aa214e629c957f2b65308e5268a6b18462a0262fd4c9198930e65158a3329ee28ba31dc24502d2010431d869d04b230e467c8c5f0b52198c6798fa11d2a176c32294ef0a6653e40ed4cf99bea14c4299845b02b2199ca8d4ca18b52198c6798fc10bb6191437681db05de24ca62fc63b187209149734c3982d2010412c82450d3a4eac29c806d0cd212ec37682f1213a1da229cc6b308c22c5429c4ac79bea14cc21d81a516bd0aee25a82992402166c5b390150bd60aec3d384210f6524b665f88948c7701041228ac7125a1de4b258169048a30e4563892d18be1acc0c1924d1ac614c43848c290c7623d49018bb517fe35aa62fcac7125a01043bc82450ec124b60b48245030614cc298892d08b6056496f806f156616dc3a281ff070e3a0c38282f728552b1e61c816919f2328434286b3158e55fc72180170f4a004c40b80332d5e394438488fb11e6219c5798ab918f64ecc9e88c5f229a100c2b08d8c99f305a465086b32afe25b2650c245275631940208e0698cb19ccad54c39808205a4122955103061ad404589d9925a381a4b3c46f088924b66ba94c9081a486c26b47478b425ae239cc64d0c8d0f661398360848b01042be82450d3a05a41ec8e1323ca3c3c54985790afe155c12c8a87149629a42118a39087e1d1c1f88a39071e2a1c5258259125a0db44b38823108a245439c844510c62fe44ec8b178b5235aa4ecc3f10822378c23d90d692cf2b8c433844509521bb486b82c518ca378a496c64d0cc6522453f8ae31bf11d1e17d8729149629a421189d7133e25844a98cf914fe166c68789d90c9a1d1ca448ae325a51d1e3268667291205b457185c503ee1d1a39cc4a90b2a328437643d9925a0fc42be824502d2010412c8f0f0af210fc2bf855707b2259c58b8c390e7239449e8945908461c3447d88ff10ce1e5c222859507951ce629082b70e7225144dd8a4114561c341c482fb11ea23cc9d795f50a9e2ffc41b8c7b192e0c742a6829d21421ebc3c588110fc2429c0a993ca8e731a7438488fb10ce4ecc47f879711ea2ffc9d782b70a9a1ce44a6898b145e153c64b829d20561ea455284ab0842111239cc64d0e1223fc3cb88fb10ce108c22284a90dda1ce42ca8ca185b60f4261cc96513b6268c5268a6b1ac628ec76d84231c5e0adc386838905f6412c47d95f5014e219c2228449095604847014b1792b2265c4e78a4714ca2a2451a8bcf12da2c5c38687290c9a23d4479854f2bf22ffc41b8c7b010e325c896854d014a0a743d393810ef9259e1b689670c9a2c5c38488f5275e2fe46fc8a80962f2a249d7870c87b315fc2be85790aae554408d83d8925b15f4122816900823c3c2bc843f0afe155c4a983d9087e254c384892d149a39449d7864d13b357e44ec492d84b234bc496870911f6219c9d988f318f623d45ff8bb5087e254c6da93af0c9a57e44ec801327a258c4b2b854f0a9a20f40198c9100561d1a4eccca1010d24b64968a3487b3554456380131ca225b49e88d63102e227441e803308461c341ce88f511f623cc5ff8af318f60c6c64886f70df6243c2f7829d03962c5a122c0410af205a42be843f0aae09144b0899f13ae292c7098a8714d22a3415b95510d6a108c25a8a3912fa112c22283f107b21de45498d832ac2090451283011526275c4b0854d0a9e27643d4941d0f3a5934077804893b3276474d90a892fb12d4211886110ce2c9463d914b114a324489684ff0d12165c37d84cd032206fc2f78af71c050f6627584e312a6544428e845b01b203740438ab32a59091667e8041048a15e40b4857d0afe1de44be8cf71c1a1c2447d886711ea2ffc5da855707e230e477c8d83275e046cb2b96330c9a07a42d483d899fb01042bc8cfd2c1938364a28a49149a26ec5158e5116a6360c50b4cfd82d215e42be857f008209143bc897d0aae57cc22d8cfd0ec61c2447a8bb5087e254c2758db501b203749d7964500de1934a9c963299fb1ad4496924c99ef2a1451a896d19ee360c510497d8afe15f42bc85572aa22b1c08d80131ca225b49e88d63113a20f4019801f084638bc3868817188212d447d88f311fa029c0be854d15e631ec8a588a709ee44b434485970dee1bec0dc8e0c848b091444dcf9f0e7e1d0c55981850312580c29b42459d521d643ae857f0afa15e42ab81690082091422d889b0a3a138c273897d0b52438c2fa81890d01226e02081690aae15e42be857f0eba1d64754824508b6118c08e889b19fa0fc474185a921c619ac2fa85db0e0a0e1ca8e81e90dba0c3461c8e09142d33f627580d901ba2acc037902719f9226e26a8a351d920fc44964245aa8a147426a951109d60fc408e8ec9048a29244c189bb148228ac728870907120bec15b88f32bea412c63d817d214203543e087b30d1210ac8a5424589aa544427583f1023a3b24399843f0a421c2447a88fb11fe2ffc4338797276630e4122898b27a2299c51782b7096a111422690e1205610843c687b711361e7c2aa804908e65082122d0fb0e1223cc63d88fb15e623d441b8bf92a2213ac1f885370292108c7178c9101ca1bdc37d86ff0bde082c1a583490e06030c36e834d0c86192c4b3864d04e60d9c1224c398e1223ec43393b311fe1e5c4798ab911ea2ffc70d8b411da23b6c5338a2f1fea) (ReplayFast.packedGroup 6 0x15e415b9551013e1ccc79e8e9b014a2f34817803b1c363e745428a2101ee32bc1934d858082155c2bc9551013e1c244798c7b11f6219c94590211ee500be697805f005e3b6c02085572aa215e404f870911fa229c79e88ff0f2e23ec57988f517fe2fe415b8d93007621a4532894d1b0a299a434c41900760ef4192870911fa229c79e88ff0f2e23cc63d82b7205e039411888690856378c1c482fb205646047014de389821c244798c7b014a42840438b9707e2254a434c70911e631ec81780e500760c9447f879711f6237415b8a8507120bec485902b209627cc85088691c06282c256848f1be1364e38488fd114e3cf447f879711e631ec47d8af311ea2ffc5fc928b204229944a6898b1b0b152c1c482fb192e40ac82581e9019a02c4531866b1b2502c62cd8d84805f01042bc805f1a5e3b6c2ab9551013e1c2447e88a71e7a23fc3cb88f318f623d45fc87330e921484a2e894112fe28dc51a8a2f1dda13ec2a5842901ca08c47b88a330b362c842a38de30f4e02c40174f718cd60db488888ae9db73b6c29087490082155c2bc82b72aa2027c399870911e631ec47e88a71e7a3a6c55c8f7112ba299c5428a23085610a48924f71807614843a480410aae15e415b9551013e1ccc38488f318f623f44538f3d1d362ae447d88dd1ee229944a68d89943633742f48d8914813dc601d85210e9201042ab8579056e554404f87330e1223cc63d88fd114e3cf474d88ff0f2e2ae447a8bff16fe2f347b88f9d885610a4b1b902f1c360e248c0831d205642847014f718e12155c4798c7b205e23d45bf8bcd11fe1e5c55c8bff056e28841808cdd01ea03dc657c03b0712478c8588af9195e411a76dc5210e9201042ab8579056e554404f87330e1223cc63d88fd114e3cf474d88ff0f2e2ae447d8af311ea2ffc94590212a8629944a6898b060243341948ed186020e246a2831d2056478c05390471d6a1a242f54e9ba8ba25044bf8a35145e285427b84fb085603d407b8c0b154a168c1818731267534beaa885790082017c04f8a591a5e295a048c4ff012217ba697c041056e15e45289551145a1c246978423147d34be47f879711e631ec47d8af311ea29444df89490aae452c27b86890dee1bec8c585ee95a3261c4df894914320c0438888f3157231ec66e8329043a03d407b8c0b229613dc34484cb2c6d017e020805f1e1e1e8c69784191e1e15e42ab804115a239de77c870c9a5f15fc2be857918e22cda568cf0f0b5e55442be857900822974516838f0e521c3448788f30c9a2ae4a988e9b27a610e202fc5af008215e4aa8855700be1de468182d323422e1432684190a321c245348a5b14722a4c26084f7071e39dcb0d451991ea3be45da8a5d264e28b202fc0411a5e296c2bc8a6909822a34aa88a390d6a15f42ab805f046e3a8c7b8841914fe14645078ad112e9146611b86b51d461064aa88a390082296c2bc8a690afa155c76d886310c2219c28c8a4b08720e2417d8bff18f6229425a8463191e3b442cb951113ee03940d993f280bf010452d857914d21304aa88a390b5e1ad42ab805f107e21847ce8a0f2a52106476d4f9daaa242c451c4edb845a505c53f8d9f1495017e63d8ab914d2289427b841900be2e12697c70d1a5e16bc02085790d6a55442ab88f3157231ec76d928b08322e1487a820b2af53b6e47d88670af21ad4aa8857d1db628bc7ea8a1b046e3e747514fd58af223cc55c88fb10ce15f466e820b170a3e767b884191ee7298c6cf8a409db723cc63d85af0d6a55442ab902108322e1487a952904160b34322866b0e0a0bdc4798ab911f62f0447a8bff1c1a0c9c50f897513f938364ff8ef5243934be0208a5900825544516870911e62ae474d84191a5e0ef47064e9b8b5e1ad45c290f504165422697c55711e631ec020857914a213fc07288fd114e1ad4aa8857d1c1a08dc7518f711db621a46974e0d91e62ae40208a2d0af229444c389bf12921ccc2be85570a42286466e820b170a3dc452a8e0d0c9a3a6a7b8c66b1d370db421c4e0d91e631ec27b84cb0df613fc47e88a7157223ec46e88f517f2170c74d846f10b238342004ef991e631ec81095809ddb28e4a2e8a2f1dc7300427b4edb94b628b452a8f3514053b4626084f89b13152c25a8547240210846c44ec98dfe50f2754c4b5083e33346c4cd890b2d3a6e18080f5064e46740054e0da21633342aa82e72181378e2608bff112a21ec2a394a29b6b07a48794d759492324c53e4d6baa6e2962697c9eb2a6e327267ec08b011e396c2d794f097bb311c09f42c58dc60b143224bc984d625e61058bc884630ef4118830b069521de0be878b10ee48da177c2ef12f12f3e36089d9995a279a477ca81184a2a223b3c6b51c0d18ee1de940a84fb02f436e42459c12289a0b4cbcf1469058e61b89e48083010434e8169048a33f40c18ca1048a010434e8cf9048a33f49734041808218ec67e8169048a060c4ec827d1bea14c4299845b02b2058c037905503fe23ba13ec169008218ec5438a7f0b3627640468a4b151a12d467e8a39048a14c456394c914d2108c17d827d0d0a18c455a94f70c9e22fc4628a9317fe2ce42758745088a031c1c38bdc84fb18ec1228df5008214cc0b188ef0b6e14c422d815900de09f40d3876726021de24eccab102d2010431d8cfd048a)) (q (ReplayFast.packedGroup 6 0x1140f48bc88de31ad43b482cf0de11d9e6fa8086830300bc57e86b52aa20adc02091b90b5e0b4c1678df50c1a4c043228877010e10640b6864d0cd60724382853305ee1c240a488f517f220dc0c08a59146e55bc6ba41818e1223d45ff8b4111fe1e5c47d886711ba20dc0c087672bb20e2c1c4903d06bd1d9e4df8a55147e54dc666906708965a7464d4181945a28cc6cf8a2a8163010427781810162554404f40b183020104058802f0a4255446c987670d565954a2a8549098213bc15b89db12ca268c51d8a2706021c3447a88f311fe20dc55c8c7b0f2e0c9c19489cd2022087407a8c0b1cee15846f1c7b30f5a151c3f087a7219e0e2a6c9c4ef14ba28b46c986ab2caa0e3c96783a09b2726fc4a48a590d6a59545a98a1891a7234c34b4767816200bc3b34c719636080403749cd8aca490a0c0c0b109de00bc0c0808b011e31c467e40b1805e2bf44e6802f2aa2060c0588d898116023c35a85a90cd63a54a9893d329f214ca058c0b1139a13bc0209551013e130415b802f0a421c2447a88f316fe2ae463d8bcd22aa1ad4b2a8d8913a62a1451b8a2306020c9c5688cf709ed362629082b7008213bc4e680b12aa200bc04f86b52caa1d243998d8895a31584b1b800715a11eee1fb87ba972b2f345ca8aa49b131c2447a8b7f179a23fc3cb88fd114e23cc63d8ab917fe32bc6c48d93012e326c4db4d938ac2159470d84c10e1223cc63d915511ea2dfc5e684ef00fa364c38488ff0f2e23ec46e88f517fe325c14a90469b272144b294d89898245542778f3d09ee3e7474d4caf9c3613044e78a3514420c9c950838915b62b4465784f695fb1aac57e40b1808255444e6802f0306296c0588041145a1ad426b965503d228641c48e089a5f1c4447d88f315e62ae420196368163010452d89cd2aa228b401780b10ac226fc15b89870aca1edc3cf8a571292295438488fb11e61ad44338ab92caa28648668e392c6e01246608a3e816355444e6804114ae296c27782b7005e34bc0588d858d6a5952697c02f1b0133de214842b1d922bdc27d49cd8d7200bc8dc82d30afe0b3c43b89cc972b40445ca4ad18ac21594260870d11ea23cc47f8b7f106e31ec3cb8bcd22aa4044aec87ad154a1ecc3f0815315a20c04798838b87160f24146835e972b576492e87a907160f22568c70d11fe1e5c47d88dd146e28cc2a38cb50f520a543298ce2939b023c277808b139a021a48bc17f07161ea22bfc5b10afe183243bc5af0de32e54980457f87d214c22bec5a7272114663cf82e92bc1046e1f48438805f01042be857f005e046c1318013002a010c28c8b85009515e630885a7271d1466017857d0afe14644b68e13002a046c009889d107a15e49e8804117be155c37883250f4a493407cc2fb0e1a0e2447a88f311fe57d48c08bff18f61e5c18e902f019a03e43e491e31fd921a63ae834a8de301042be857f17be15e49e880150236004c44e883d0aae1c344798c7b204210ac21492d10e1a23cc55c96128a3300bc2be857f002a046c00995b4813b098c5c2402f805e152428c4091806e380a017c519005e010402582310122340c3b586f12aa215e42ab8a8f14d628ec508809d0832408444987972161027604886f10082012c681876b151e08c435a95511f1a027228cc02f0082012c11880911a061dac37885af0d6a55445168a5914ba280c28c82370c0a18444ce8a548a330104017804b0122340c3788a590462280caa88a2d0ed629741c785af0d6a28641808f9b0dca2102118c5af0c324b52048c041009616bc35a857d0af20b4c1678b851df6192a02fc4c111ea23cc44a8c7b0b464084a01902e805f01042bc802f2b0201042bc805f2aa2027c38680410aae15e4aa8805f013e00bc2be857f15a21484434809128aa1e8447988fd11fe3be463d88a70f2e00ec20c842b205e03941188f3d1bc60c9415b89172056380a048c5210082155c2bc9551013e21a435e82b70afe25244df898714a2295c52e8a2d0e12024447a88fd0856108c5da8bff114e4c9c2a6864d06da57e448080a5071e0bec8258b2b053a21da048c0412aa215e452883bd0afe155c38488fb11e614645798c7b0c9a13dcafc86fb06da591c0484869874256043d094551cee00ec21584290e1a23d447988fd16fe2ae44538bcd1e7a21a21d0ca5114ba28b450c838f0e521c3418083a111ea23cc47f8bb5106e2ae463d8797169e0d841b18cdd03a2421c15c4ad1856e1de46c18cf701621c2447a88f311fa3be45bf8ab9114e00ecac0842b08522f3479e87a110d358dc17640b194a229645688a2c805f3c3c020857900be34bc01785a90b6e16d40438d85077a155caa8809f0e1223f44538f3d11fe1e5c5fa88f318f623ec57988f517fe2fe405282b71b1200ec4348a65129a28bc5338a630a960bec64b902b016121a6020857900be34bc01785a90b6e16d40439551013e1c2447d8af311e631ec47e8bf50e0636141de8d890aae229c79e8bc1014a40bc072863b0696082c2a58869007628dc51a8a3313fe10a42a382e903e609326c4c7030b3215e42ab902114ca17bc105834b01ca040486a89ec9b0b14843a480410aae15e415b9551013e1ccc38488f318f623f44538f3d1d3623fc3cb8ab911f6237447a8bff16fe361401d8d9314ca25346c48a669b2714843a480410aae) (ReplayFast.packedGroup 6 0x23d44798bff15720c9c10581e70306135c0f4905683cf1ab46fa857c839301ec531802f033a02c49e88a1b00823604533870911f623744798ab9039229945798867145e0c040c68a511316270c4a683271482367c1fe84210bd24ce4aad82ba839328bc18086ad0b5e37d407cc32704164e4203dc02f033a02c403d80f9008208640c1925681f3067403d838b0d0a00bc05882191b021c2447a88fb11e623fc5bf88dd18f61e5c1fc82d3179a03e43b383bf22c649344b6857f0a8e40ac2a5925d231d03e60178d8100f61c2447a83f905a623f45fa88fb15e6219c5ff819d071621c46fa891103ce28cc45e89cb1b0229f40c6870911e631ec2bf88fb15e61a1420188f516fe2f3447f879711ba2ffc19284510c62147c0e48745070e0bec2a58c9701f22bf414a8473248d079ea08868500822fcc10593fd0696021407281050b6e597c971863f1f8e079a488c3250162390c0098263002a58c41a5801f28ea25ba438c02f016208644b68df510e222f62db92de90e3147c51a96151b8a242c1a689f28a3f444404244518a6a0564a8c8ab30c910fe6020802f016201ec10c870911f62bcc0ce838b0d0a589c52a438b805e02c410c81831b0201043b48df50ece51c41df896d0e1223ec433887100262f7c47294751ca1086672d86ad0b5e0efc497407b805e0674020851f0d5a060c92b802f1b02147c356819d117a0b4c38488fb15e61a14290807b1442287ca7b8a1680f71c2447a8b7f179a244418084c111e631ec4e688ff0f2e2ae447d88dd17fe0c9caec901107f22a1453d854715a201ec10c845107152b466578a8488a32f3457e84510ca63e1a488c4c10e1223cc63d89cd157223ec57989b7146a28cc2bf840317e62aa41828d8c917b010438488fb15e61ab43428949137e261c5168a1914ae295471f85eb085634ba438c5a911791eee10b82508a3f147c058819d2c9d1cc62c986cc8a7319ac68b85f51179147e017876887f31c244798c7b0afe23d45bf8bcd15723374697821f0bd22b44810438b96fe2f344e78a35150a288453d8b7f202220dc26085470a3e0e2c2ce83f707c20fe4212925c87170c0419480f50f0a2e543f0815307150676058853915621cc41dd8041033a02c4a664731833a00bc153c7691ae61d920cec0b1005e0a9c558819d27a20eec90a876927a241ac0b28b51160a021431e8c34854f0c941db8309242a3a3c3d2845b2b210676017819d0b522c120cec7bb0d661a14153802f0e6602c40ce835d0e92148438482d311ea23ec4798af318f621c41dd873112d921c60178733016206741ae87490a422444438873188062dfc5e684c125a2004c00b80152c6215fc4e6889d0b362fcc10f8aa9154a1cc426d491192da21c6835816516a202149d5841329c91eee01787bb0ed24bec87147bb805e244415380b10e1223d45bf8bcd11e631ec55c88fd05a61304399835d0e9214843b48bad1562559c968947f0026005c5e4859b0a8e15fc44e86f910a2363443884290f752f2626080b12ace4b442cd82f90fd12eb6488819d156225b2153c0b1005e010415386b3284e41e45ef42a7805e02c4020891115622f7a0cece5b0d5a16bc1dd8761125e1184a8082a703392e563d5878301ea0ca25afc177274115fe215857e95fb458c5e686c90d8e11ac92e491187761da243bc21f17e51d9e1df9471280e52423adc22f282d1bc601d803724a6262a2bfc5612041147e18084c11d0e41c45ca42d3807600dc9da898a82775074226413387fa2e5a058c02f008202c40258dd723721ae41678b0d1bfa1d8409985af19fa468432586110e2611e4341850b0a6601a47594133805e0104058804b0d7246e4169857f011e10e45c240b1827601043d1802f1b0a02c409d8a690d6a394c09985a90cd64682099c13b14fe00bc0588a6915fa2a34aa88a39144a0c043788a870b36060c02086b51ca637d4045808f2cc210ec28f8b5f0262040c099803f1abe5474507864d0eb51bc653f80410d6a394c1698a3914b616bc5c291a108321934525853307fa367c0a4838910c62fe441b85c30dea0d8a09dc70d11ea2ed401795510276010435a86f10162560472987610ece060c164808f10ee2444993864d1e2e2eb4376491191e62ae435a8e530ec21d9c6fa9655011e289c1808bc890ef01043d047678b5e33f436f91a08de300bc35a813b1c0d06062d3917a8277023c0178afd0d6a59540c088771bea244409d8d93144504ee488802f011e554435a9655030221dc6fa8e0302761d9c3788041267a598428f810316bd04ee01786b51ca60b3c16482d303063624b2a808b011e16dca8e93010c9a05b438282f70e1623d447988ff17fe2ae43cb813b0e1623d45ff8b4111fe1e5c4798ab911f62bcc5fc95d91c2625ec50f8389246a571a709d5d9056e433466e8329007203945af84191da104ee0ee82f714425614a318329277209a4072813b0a152446017808f2aa21ad4b2a81810306362443b8df51c0628d451987090b3623d45fc8e130ece10ec4888b5e9c2728cc045808f2a3a19346498a2a9c0701045168a191b270c0438588f315722f2619480e52d5d21de017955115fa02c435a80410302060c6c48a5114ce28bcb2a8a1b14c6299438488fb060223cc55c83271e422814433859b25ca0b2452084b51b3e0ff422680e30bd2))) (q (q (ReplayFast.packedGroup 6 0x36ae8e48dab06fd33463a88ccba64224825d4c7251c36332c2ab8b1f01ca386489380c7175217fc2ae8a1c97533acc5d48cd0999714448998dca81bf2a5c4fc8a27147617fc88a40b98a22139c2888ccb0aae467c58f80b909c6037c1f1806b0821332e87284d31d9e20745b58ccb1d1e2a5a665cecf103a2dac2698ea11dfe332c4fd4ecf89a6031c7508dd921ca013c767839d13f2289c0df82f9063e0f3c0f482db04d6082c193882d12423a3a767c31d05f2336c4f24ea1818e210c4108dd9107e2dac8728e8f8a221d448d792a89bb328a49bf8a969b97386ca3d8dcb108617fc4108fcb1429372ea3d875112422084a7d8cd19c36372a2ffc83f16d6210c41687511fc20ca2269cef909a65634747876b0a221c841a78ecf009e376496e8e191d063a5c7508def07c610dc208806b00da037c66880bd0b16022c17a85ff04d537be2868def0a113a8612b8efb08224c7c7504efb80d601b406f8019040d3be6269851125ba10342058e1909ae08040fe806f01b63912776c1fd09ad3b6e1c4903519353b4651b8a33184e28d2759ce1b1d653b3e269958d0a221c841a78e4e9bdf06b46f74eb3865239de4f291151429393e2888e7689a73a3c288861f0c32393c2698eaf8212394c27144d38a22134c96e8e1901ba0364037847f080e3914774952489a71dac2888eb30a1a1424081810700d22accb3d806915663c1c2c5849d09a63aba759c06d22e24b72757cde7292a3912727ce4f25b93a6e4da86429c9f1864729861f1c9e043c74d919f22e201ac06f8e189d37144430f8e831d2e18647298e4f02223a3c38a876b1bb2162c04784e7021e013c06f806b00d2104498f82f5003a081c133833f0e093a5e87f84e69ca714447294e8f8a223f7c38f965d0c320d3c73bc4e31c9e394e8c48b1e9c9f14446f78e3f811a06b4621919e9bdf4bdc2734dd98c421dc47ef4d3b97da52f417c8a83152e208469d839d063607d450986210e4136fe28b8dd89a772a0c410835306a2284c51481f51a8a0e1c1ce8a970e8620845418353142607d41a88a291a8a0e7454b82f9063e031c440851710021dc438a8a9105d212d4126820b042e2a2c2d786091a7610646f74881910243b255fc6511b7d220652f88810a92317454b488188a22a0c5488ddd14be378444089df134e25a425a8e3f089a2a2c72790431646194432986fb0a962afc26f4e4f808a22046ee89df134e25a40f481f503ee284c8cb8a291c9e170c37d854b09be151c55f4e4f9042277c4b4864d0c9e2a5c7f687450f3a0e1c8bc80489c7f297c2f1804b1e4d38e63ba8fde9c27218463d89629c0f208483f4e0383ea193c8da49cd883a108455342dd939a03d43c187b704260b7491481770f55378e1ea842c9b8b41f47d94d938a7629723aec75d28090e461ce839090530ffc41494c69b13186438e4d818a7e2a3a6b9c5af0c3234ca6afc5171a5f14ec52c4d1592363af267eca3d145e285474b89e6995f06b42c34c618e060fba2c3c587005e163261ac02f00112f7e3848a92979b130c2608a60979341f47d8465f8cbe29b25e1c2ff1a292eb653c8bab8a7e2a5a5b6cd6709f5174e2e984ea960b1becb2446f38932023c1658fc10dd1126624c8fc10de52b6e1a9929495a32b4494a804a95a33ca41a9947729c52b1e29d8a5e9563012c79449e194be29b440f92dd0bea1c824b7ca3d09de0e24488492f9bae3ca2212c2230fea1fec3bf807d0996158421284f6922354ec4fd882d117b210c66d48858e06393a43bc1e50e06278432284790c9521c60178a308ecf2b84372c82d21b519e69938a3083c30784381936b0c0a1ac431890fd002915fe2648ece86e30dc451c457d805e192c0f28ef323d6023c04593968a73142428685810b06030401f8e430d6a278228fc6b30d5a10ea151c2a327a506460c8832888a3297cb418a8287f31c2c5b68754874319a463086ea8433005cb4340b1876e1d9203dc895110a0c9a020c6ab2c3d00be020807b1bae02c4017804b1cb647c4757821885a720dc86842bb8cf21bb20f3c5a70c1e180a0ceca471fee282a03dcab100f503e66528a1880f703e403d802f01622b1c04f40f9805e02c403d809f2336396a04fc013293101ee558819d005e010403d809f1bea1ab43b085af147202c410c8a25060203e454987790dca079c4158baa81f316bc10c8e5b2b6637d43568a390082296ca39844f05a6289418085af14d213041c4854b01f22b6c15d42d38a7229fa15dc38917fe0c6c18e85af13ae267c4b0854712ea283c0fb81ef2cd21e9c96f877d245e08a45e183e081f30c0441580f880f700bc757802f01620aec020807b054e0efca6642bb808201ec0ce852105760b4a1c5c68b10ed0b4eac082d328a90bb61808f4885a70b4c3d084c10e1a23d447988ff16fe20dc55c8c7b0f2e2f3417686f10afe273418083272bb24044194821f1bc50b4e52e83a12bbe28b215dc04100f60674058802f0d5a16bc3b08df50ef2079c302820b0f421c344798ab919ba0bb20f3c5af0d5a185c36f84390c8a2e140efc1df047101ee558807a839344544f5407b805e0674058807b145e072410c81830e1223d45ff81e7052b3f1c26b41e780f600bc05881c9043229940ce8183145e298c2cd804114a23604ad88a66839301ec0ce8a2f005e286c18081c90e1a) (ReplayFast.packedGroup 6 0x4c00a801720b24f4402185512c623b3c4b684230c362b049688b2727c6085c66b82170846005c00a8013113a20f401985990df61bf42d185a1064e20bc418866317822bcc44885db0be213f494f81e9209a4f723b8c015002e004c1f390590ee24f422a8c013002a005c1f3905927a215449618771802e0054009877118ba23c26bbc4f518fa24848814771964e4f8c5608e6725a11d9e17c87668aa32c9c9f183e7002e005400985171c8a4f446bb87711ac64c242a88ac125a24a9485c4d7787ce145c603896d0b36004c00a801707ce145c72293d1180e25b42118ac125a2597485c821719af32ec57a91d0964f0f9c56092d1002e0054009802f265a1dbc4e4905912da4f442648423131a23c43a1838705f2335c472859b1aee4b0cb2e90b9197607d45934d77a09e32aa66bc76f20dd26360178cd68dc30be4b3a43e7802e005400989011aee185402589c90a86418c00b80150026415c4728d770c2a25b42cd862121722b0496888f10dc24f44211898d07ce22ba831c015002e004c4808d770c2a012c4e484c320ae23944b6859b15824b4431090b927c61cac2a188f10ee20174b0b88ae9aef418c6bb89c8a0c7005400b801300862cdc0254d77802e00540098d76a0af005400b801300863b3c02589c91202150ca3588f09713085c17c80ef23b25742562c61b17112b060098015002e2b0482c85871876415c96181bf0026005400b8ac120b24f44721826327c62b1483188f10dba41e2831c72520c52b1656293e320ae4b0c0df8017002a004c3b887171ac6391439293d120c730547d28c3c9583005c00a80131202418c3b88ac0a0c7005400b8013120241ac72182630086418c30a93ef0e0650e483cc34b00ba0f0a831c04b1392005400b801320c62402835c017002a004c017876f1392418e2a19298a0af005c00a801306a22b14017876f13923dbc6bbc53b12012b1600b801500263d841848ac49abb0be41c84d3180d209fc9804c6d802e00540098751182a155c40aceef27a10a5e2c3802f0026005400b8043052e489c722890128ee145469888ae852f005c00a801311ca00bc9f192d10aae56cc14b89010e1a23cc5b5875512d600bc9f185570e1a23cc5b5875115721be419388f50a8e1d5474386f50a9623fc3cb8bff17f2005400b8013113a20f401991e30f4e1ea47f287f3102a4674920822305d61a446519046852f005c00a80132b66161c290889d107a155c26a8c6d0a261c3496188fd11fe06fc4538797079e0f2c87b817f0aaa0a5c8604c6d8b0e2ba60098017002a010c721850c954700bc9f18017002a004caba87510eaa1c9434288f11d2a3752441d3d92a4d20a665186251aba0f42305cc6d0e3d15463108ae887ab427c1e583cf052e189425a8d770b2d037e06f8dc528ee5a4206fcf39144e037c55183d506aa45221eac5e3142213bc4fc8a97134625945478775249e2cec4218a4d0c1612d42b383d481bf415c79c8a27152e037c94487750c361c844148551105a32940728e53224115464fc88431242336c881838714ee220c2a85057a0ae2a2494a861906a61c6c4148774a0af415c830c353243e31b66368720a0af2a042cd8a2713f23ce40df80df20ae087483082f9152e276c4d1896514ee4aa48819025112a2c747bb8399073614f43d550618bc6289c17c88830aa20e1c1e58843104226b684d831c910738c42bd90788aa326b44418d63050a154427181131ca5220e2508882a0af289c79c8a81152e47444178af3183a2a3c31080b8935b1424286857b0aee26b47218c8912952a8e5448f390a2227e45138a11042e0d5455193030e4220bc30d8bc1149a49c45404829a0ae144441484e6a0af289c17c89f914d63ce40178a770afe413e449883315c120a630a8355105214446fd80df0a2253b4271840b0171037e54b8a2705f251ec06f482986aa031c2d388290a2237ec05c482994d627e44148a269e733ce45354ff181ea2bdc2f885ef0d163fc2822d2cb14760c045134f9d88fa3e749eb503d820e040c63c803ea05f141c0d6938ea04f37fc9c781ad0a19083e17481f50ea20be46938921274a083c6ee8821109a0e641cd9151063e16748a9500d896a402e80d886b0f2e493a802c5a7241e3e32584ca9b086a08bc30985a726d61d6c8e39467061638dc8e28b08a0030d3c75b4ff9938e00bc4ef4fe38e4e3f8a7f9c5630ab23f8e514802f14393ace28892dd09ce394c75992f70af614227eaca2114521a1c2ae872b0e993f2e7098ee69f8f1c9434393310ac63f0637d8d969f6746d4b374f859f1a10d42d386111f0a076412b840e9ee328a451e83011ee13e7625d806d05e53e1e54b855d14ed3dce8e686429e7327e479c8a269ee328a454b8a6d13f6590451e49039bae371222bca6b0a7e298422b8ae51205399e2b18e6726113ce654b945325663ce27a4c5631e73399c60a4f318fb2049a793cb6b2205399e490882d18fa399a6d9c5b11b650f5602381bf0fa620b46f08127262e112c80d8fe301ce0f5479c4e679cce2b826d9c3e31b653c1e29d8a1c9dff158c60a8b2f204135be830802f179b35bc5e68a509df73b2c5304ef98a86137c76dca4d07fa2a026b7cbcd1add3b3e0f386a50af13ace7298c43011a4bda750c2f91db53a3e9548a972d2a1d326e5c85310b21ecc02d848f0531)) (q (ReplayFast.packedGroup 6 0x1bc6988abb147905561f4804300d601a40aa91cd1372104c29983111d2523ae0ac853691cb150c52f48af82fe5822353c22f0c2e22b2352c6a70d4a0022456c5af169522760178a6090d3185c11c483d8b5e3b4a40bcd8114e511fe741853121fa161c919847f1321205696e8e191d0643fa3d2c1d904711dc62b68c7f25251b760f7800504ca0c6c0bd8f668c0f26e432545518eb62c241178a9b161e06ac1a38435282114be017852f0c8a190c8f5806d239914be017866d0cde47348f5864a891b00dc01c83bf97c225ea1b3c61900050c16514923114350b4e5e088671a0e3a742244297877e00220eac38906360754b088e6284c7453c50341d583aa295212cd49f0ec612943b24219811e0f1204fc755013e1d420f6cbd1113d066629d8a5082733e8c538409f8e561a1c539409d88fe138a019c9f3150a337c523401f89c6139c23f8c98802b3c14820901a8027157478e4009803e4f8c00a80170026010c004809d12d9007e16988f316d6007c34283670ea9007e004825912d9002600b8013002a00cc47c83e72b66002400f93e30e2223cc5b585e31c86098c0cc87250e561cb447888ad115e4ba40f693d10696456404f8e450aae1d54342868704321994a65845b0a5e0d6c9bb8383027204dc13f94a883db005400b801309de0f9cad9801f27c6066438880330e5a22bc974872b115a1c9447888f316d623e472182630b0e158c3aa868704320d2c33292fb0e8906661f395b3003e4f8c574871080670f9cad980092172007c9f1871111e62ae45b588fb15e6005400b8013113a20f40198217262e0cb419386f90dfa0c143a881ed0e9e17bc0cc8693154a1dfc20e8e5083db30bc348848d0be1007e721802f13920f9cad980092172005c00a8013003e239438788f5052e13249e884c31202010c2f1923d0aae21fc9618e51099e13445fc889d006622dc29e8541043226a40f688f10c9a336214bc017002a004c00f88e50b360f9cad9802f1392002485c88170e1e2254479872f157222bc03087a4852319ac2d4910e803f005400b8013003e1544480401f803e26346b1401f802e004c00a86dd18c5002600a80170026010c131801f2c6200f44b6800927c6005c00a8013102e0f9cad9870d11fe1e5c47a8bff23c620dc01789c9048200cc2f182910992181c3d288af2cae1cbc1c490d1112a0c740548eb485230f9cad9870d11fe1e5c47e88a7002a005c0098291120200249f180431c864f4491e887f1ca2155c96181bf222a30f462888af052e23c2303c8f31572474410e821f194a31ec00493e3002e0054009802f1392227441e92a101ea302c4a745e99802362a01ec61311d5007e00493e3005e272400f853f1ac5007e1f395b30b72005400b80130522240400493e3005e2724120889d007a20f401982630dba17a400f870911ea23ec47988ff17f2237455c8c7b0f2e205c30387430e8a193492282ad04ce1dc42ac926f129e2054961834d25a2474492c92a101ea467467b8424902b00249f1802f1392005c00a8013222a15fc3d288ae8ee3005400b80130522240400493e307ce010c721826327a23bbc43f88692ad90ab615682f48c0f00249f18017002a004c40b83e72b6617a400f870911fe1e5c4798c7b157223d45ff85b9007a098c1c3931b24aa0c741e483cb063609ac13380c705c207bc3038cdb2585181e0d9800927c6005c00a8013102e0f9c14889010482227401e883d0066390c1a6813f25a2188c28991d1194a06442f193d101ea10922f4c0091e1e4f8a14bd36704310a46004877084b3005c00a8013008616bcaaa400987ce56cc38688f315722ba437c8ac107ce002419383250026005400b872b115a1bdc1b382910e6631ec5b5804304c625ac10c860704b225b455185e9052e13dc40a400995d2004c00a80170e5622b456088f316d60f9c3a483672aea0a4447f879711fa229c342804304c623e49748ea312da002434382190cca3d841a692c3037e0f3c49b859695d323cc5b58c6c8523005c00a80131ac60a445ea4ac186ce1d544908bed05a50d9e00b801500260a462ab8563102909de1b389c5052209da475c5a70c1123462b584c91922108c6c5856f1fe1181e30b860685a70f9c38695b283371cbc0a681b50ade03b4169819a816f0bec264814f01d203248ca80b7104913d627a856d1f510f9e1f38e508af331949d543e78af24f4400a8013002e0f9c00f88d112da23ac9f185630d0e475c63386f51f8123ae00a8013002e0f9c00f88d112da12d42bc858727a200bc4e48963111e23744d488f10ed637f439f86852bf5234600a8013002e23ac468861926e523aead193e3002a005c00988eb120215e49e883e7003e25ac5608cd50b5e56bc4784ac1802a004c00b83e71f6e007a475c0150026005c1f3801f0af24f4426a853b115a00bca3b93e3115e158c4b5872d1f6e1d322bcc0150026005c021905915d214545938ac1182215e430c88ea9583005400b801320b224045608013002a5382608c015002e004c82c8ac112012c9e57485152586005400b801320b224045938f610612242c4574b2795d214549618015002e004c82c890101a20f9c00f8e51069e42e40df8c109583012c99f43e787ce39423b8d3e30aa300bc99f43e7802e005400983e70aa258c43b892c3158230644684ac187ce) (q (ReplayFast.packedGroup 6 0x240404793451106162a2fbd0f50bee2ca262ac5af06a6104c28a8c5512ba266c4e98a910826288c17c8353141a145459d8a7d03ea1c645478a912a4253b4006843514e61424286872b0aae039489247198e32436a62ac71518a9221e4438cf729da10d449b4c559522548438294ed086a4bb2587d09b1ab9141e00e84352009104e1a885151f9a2a7421b8507035e104c3818c548a0f334c28344138a2a2a7421b8fcd035e3154587830b061a104a283d3f90a0e38da8a9c1af29e14546025812d1d5a08c4004514f89a638e289ec619069e44f27f9cff31435452628b8ada825b1454083812c844f18641a78227009e44f68cb8c870552081a892ca9119a2288a887c34f252943d62d885b3010943b621a8ed4960f0624b2d400d9bae00343a1851726ee2c1c93d50e786a63622870c3bb0011437e2cb8d6719f5430630d8dfaa1733e7c31350b785f24aa419285e32606344ca8a82170a86281a854c76b2c3140e617c93a49c072ab41ce8e03122540c68e58384a05b166c7a74d158b0240e2659c6b30d6a00222fdc76b1b89005625a82e91fee236c4008de10029044e6508c5d0b5219ac13e86110226012c7cf876b0e260a462fd866b0b5226d414891870c8517ee284850d035a17ec818858a822709f43358c5d1f3e318c3b592dd0c2216a42058e530182416418581e502261924322808b196509f665084d71a2a40b42888c6303ba09f4273502d8b5219ac2ec902d09ad328630f8ca11a2b16ac33584d70bb210241f28d149943187c65090a89ddb07a426b4ca18b52187c4328eed0109321626985a7216e2194642942301093216269861f003a169c650866b081232148fb8480a16f187c854c4d324ad427651683890392301470050798a7628b24eac5af1a061ab46c381af0b0e09644ea84a119c141be0b789fe909f0bec4274db7884636dc648506b8aba294a831ca43098628fa82bca6f09862952827c0ed1691373e37f86fb0992290c50389ef143a373c53850419436132450e4cbb94da132453c4b59905e2bcc5e0882b17f2166c10b8cbb03ea45942208b58a05f29145158a011e7e291a7f8ca55145a280c79f8a569acb359450e4fd1945e27b488c875085bb14f416e4d6594de290c50389ef1aca294a7e0c975180a4452062c0c501093ede3b181af0ec11aae00485870d562c327dac2fb1479042e0d78762807f042c01f497194ca15b45384499943e25c44fe42f389320bcc2ed4c098e16302462841d38b4622540e985ee9f532a4451b8a7314ce15b478e4e159796360c70a80089f4710643428f8c8de706bc2c342f38de60aa41794f7f85e61bb27b3c5a71f8a40142078433292d36b62528586958b16a45624d158b523754aa34cc99a2a3fda650c6111baa495a4c6c6192b190c461888084917b00742d98f8e8ba704740278dad152e3c0c0df839d09aa18841a78721103e144452788bd1ece174c411881d17fe2bcc63d884107a20b6c1378c8704162a2c66484230df613dc2f885570d0a263465045d383d22cac1918a3d018e174c6e34f67a5e20d3c310919704e209b416d86e304160f442ed88430b32347c66448bd837e0e741a789df134e25a454188bd232e09c41368a8b05b6082c21183d12cd6308245ec39d03d2464445e4f61949e2a4425a804f17da1c3454a8de1105a208451e839505f62cac18e81e9018e13ac1f8844508462a2c8cb953a9c0f28f40b785a91c0e3d162ec85db081a102c10081fd00de021406d84e69c0f28f417d85b90c9a3e6454b8395264e381c4894f05a4b6127c3224eef950616a47748c630622021420585d91f32415454b95db1e053b4e2d48ee918c63f141888ecf881602125e1d36b0c123e3ca4b92388d3f1a7c3508008915f47d418f826506460bfc76745c18e1a23d45ff8b7f01a2194c2e08b9726861bfc45745c181a209942e08bc306463b3e0bf91fc890b1a2424286c69d4b166c2cf82228433023410c4e8f8efe0fd43d44e5186a6013c1354e438602474c66e4e299f6a1d3a708c645093e192223cc6450c9611e42324d8b8936192a6b1cf450ea1355e3b087631c3a06bc0044d1b87664a3267bc4371bfe467a66bc9e11e0531fe1748df70c9a0052636cab114da293c54884b506a6145c39083af1506138c545859b08460fc4222886310c22fe463d9577129e29e2608cd5708ee1a047414bd5955e4ec25a5c68724612c9e415888b2a0650f2574c3bb07720022572c58300112b0606d8084957737d457280849547468ca248c2093533a3c5444991850e3dfa4c6c5a9298925b62d08fd092d74f240458d1a926f143481785089203002411c959e91f327ec4f784f513d923c62d7808f0d5e38a202ec5af08f2473402e47818d5e1dc6358800888274fe430680890fd9055678f874c811306bc708408789921dc2042c0850112021c004405d8c62180a021c0430d4e28a4120805d0cca2a5c3318a83152a52f447a8bb511e62ae4333816d0d7a277c4b482f9005639b42a6878080bb010c33294bd11fe1e5c9518a9680871a6c30b80430dd6017454b8a9505b63a9202ec69b0c2e010c37582f10b5e1914456805d1371010e30b869b0b5e1dcc33286450c8622b4301822907d2010c0aa806d10ca26e20aac6170ee619942d7869b0c8a190c4568603045227449b8800902aa082c3538a29152a) (ReplayFast.packedGroup 6 0x25044db897f0e16243c47983a316d63a1492f935b0a9a2b22722c66f02d219b433592c91c8a07846854e458cde15b40ac872302d241542d488f1010a057406d853309ce1474a4392e1271d2ff688890fb010905663358bfd0f4619ac017856d02b2536a62ac16f14290566335856d005e198c0b48c550b5219bc308860720aa08c41f381591c8a450c28d4e458eea2cea62acc550cd615b4722460788c21abc303936a9c8b00bca6d4c5597fa05a4017866b0ada21f4337866d0b524b247228a97152629741a994230e4208c438288f107ce31546e48ec7a0aa056447585330c62521c7c648f188c223c2722c66b005e198c2a48a5b0eea439a5fec02f0cd605a42b6887d17fa2a5c52e946d18225a4462aca9b08320d342a88eff14d5304651d8a9710fa289c38688f316d62ae43a78cdd0d0a082ca0b4bfd8cd615b43d0864d185105a633586630ada1934041802f10fa05a45fe8707005e21f4a594bfd805e30a451e8a350d0e47042c78bfc82d32a3c6148a36810700bc33586630ada21f43268169151e2a445468a3701064c9c001890d0c3e453c5b5944d066905a6335905502d2304402587a2982300bca5085170a26292c5498a95150e3f1c534416982d219ac2b6864d0096296c54989f701a20dc20b4c02f0cd6198c2b6864d18aa30440b485111ba6449a0b4c02f1c8a2a245458169289e307a722c02f1c8a537c51e8a9714da4c9c7b089129c8b00bc68e8fcf1d65347634394531a3931562b68723005e19ac331808f18aa10ec72285891d8e3b7e54b945315125a5468eca6b149a34748eb8c669d8f15b429981490c9a3b1ca5d8a349d8f15b42998149005e1934a5d8eb3947a28ac7e38a2e9c8b144470c8eb321f6547a62ac64d18232a4c54a8a391f9e2a1a551c15d010921f697e8edf14751c8e231840b2be51a565498a951f0228e22fac4c11dc5173e5a893df162915b682a815f0a6e118c280cc6306230c3c18842dd89de156443e944c82073a1c3aa4061801a018416e410182120d4402893ff28c901860068a8513a6266c4ae85170a020184539802f29422a4408080a30bea29f42cd95771566377486d8a8e8203145c0808a23001a2a140308a73005e2a444e9899b12ba040c54787750dca1c8c10b83531419040e28b806114e652840178501001a139c55980d91d8e3042030c0610a02145c524800d150a040c4b18a671ca62fec0958e18820731f449091031522315438d40618a2e15b4548806118aa487a030c56d1522148428081011446145c524800d150a2834313840d081617542e78061106222444b18a6702063914382853903ca147c322406180c22a122b6c501020200343958a230e920be45428aa314ce13242b692930d2a247c506861f1e5e29f2551c72b0e92394c072855d2249220e547872724d221f60178a7282030404280c51709c5040643e8a8f1106145c1a887210a02187c5488003146e003428b83510e42140430f810090fb003428b83510e4214042fa8a730b9e2a1443e8a671ede29243b5896318fa24846e38fa88a03003443e8a670a2e0d443908f6f149214043b58a91154629cc7b6873d01452a8e54284c90e56320a280ca8f1106003428b83510e422a445478e8314fa21f45338aa31b8e140243ec1091ca5140628085570ada21f2551d4bf1d8d14065248a8508461404aa28a728a0313242cd929325fe248417b8c7d1a3e14047a18aa29fb73ffc4904f5d9d063d726dfc0a3134a49b2081c1031ca636fa7aec9a524da190a6c0c2f90b363f6a6afc21722c9334e0638d5c8dcb1b948e84ba785f2357a43ec18314e51a565488a8514461d446918ade8bef04241a8830900a2050a16ec04b1c69040618482dd003204048ac42dd86123b1c38241458e56358a006c6952292145c26a85f719a65134006887d16d62a4416e8f1d14fa051451b46958bee334ca26800d10fa2dac5488a591e3a2e9c51b41c380ee01e434a400d838629f416e8e350c220034669947724ae1dd216ed14905ba184476942dd99a65a620e1ccd31522360452c8517229254840a2c2dd14460d441848051028604049e28dc682870d140a281432c6a03740e142dd8bee334c52c82dd151e51348a48a0d0a2e2a447ae9005870e3db628b84e701ba4d427aec1f51a8a208c40e8ae316d61d4437a91389b0336041fe8a48974f51dc5d34d818bee299c26084d519a62a4408e89d31336257426f817d019a51342a3853b14e651dc51b872d05f60e2478e8eff1242247c524841b18fa46a44268837175e1e141b181951eba5a8a16ec00d19a61ccc3ba400d85ba00347b7959885bb00348738f6f14b2334c8028a90801b334c2fb8d8114fa3db41a98a4912ba266c4e98a9114460be450681f50e322a3c533944d2a420034539872b09924bfc94991250b3a167c4908927100231f43cb929f05b93db66698a91217e29647b68a8f21ce401629d8a73001a54827b6d0bf0a9229626afc1f50e31334e669802f14e640146af8f6ca00b17dc66990e71f5716bc3568d031b0e27547db83b91202161c24e8b149ecf18447a98d8196765afc30885a70a2e3d9c7d58bc299a700bc5398c558ed636022fbc5f7005e29cc6c090a90bed2ca63b5871a910700bc432c53f14e517de62a85151522104c4c687212a42545c2fb886529da4fe4284850d035a))))) (q (q (q (ReplayFast.packedGroup 6 0x42ee61c8a34a16f0d4c017804b0a2e182c841c51729423db427184e72a8a2acc58380a309ae3a0a839c083146228d451b868720aa248c46e906481071c1c041836d20b3056c6314bc785f2085c56f8d13105e1bd45e350559e3e157419a491d923a28ea81bd2db155531be0f7828123492e0651d887d005e3972438c6f52b9d181e308968b0d9512c64388a3c885f124415e87b2801f28c451d8a2b146625044db842f1472181c82181f70a8e003c5198a2b0c0e410c0fb8941136e3fb42584607946625044db86530a963fb455f84b18f3a181a217ca2b14660ff44a089b712fe415421786fb0dfe3fbc26c85c3157e05fc825442f94561c2447d886714660ff44a0897f2ab62e5cab280cd1702403c2e19043245e07dc3cd842f009212c42264b8194661944329842e8c0f135402585af145628cc1fe894112fe2e043268673201e170c4ff922f0c3208c4303924d0e0a43f40f0846301492e065158a3307fa25044bf8745070e31bc2e386fb0dfa48bc0668b81064131be1c384d5009616bc51584b5005e28f451983fd128226dc4bf8ef503ea08c438282f71362191481b8685009231bc89d442f945626dc4a084b5146200bc51e87a90f3a1e9c51983fd12fe41543848fef11f623cc5cb886716d631ec217844d164607d4ab28048885f166c2ce86f50f4e216c9178d9f24be029c5d7842ea0ab28cc515859f21053ffe3b58fcf8a7e28ea7d8c02f1239055651b868713fe1484a2581549f535734a9e4f8d8ca60e640fb91b2976f1c2c5db8aac853f42ec18f832323fa1bf414f92409f0f403c2e38fe5053e4b127c0c2ff019a0c7a140c6f70df61bfc1404f618ff6088a7a1ccb50b8a170c0f78e8e96bf0ba4651817716be1ecc55f8df683ff01bc0ff80d89e5f193c7c04f118a22161a771c76b0ec517e62fc87049d9f166c6db4ec9896a2a3a763d5cb2cc91ed680387b498db3174636410188260402759c4cb1d9132063a48c809a3b347454b4539805e14e25e4c4d5179139ee0ad9414985313bc61444858b3612126aac5631aa939d6017959c9b67056ca894d7b9cce3c0a68dc01d1b6508d6192823495a31cb4ae242cb805e2b42162c2cb058920f634d883c9a3335ec188430d8612346a0b5c6ad1a31056e185816a810b056c042416182c20212087c10f0109035e06b808481b30364042416782ce0212061c0c3010902f605e80848183030404240bb817602120b5c30d0109029605280848037006c0b54019803205aa08ac0190229391650893c31499353629d89ea923727d44f190b113cd19b6b4a874e8a5f19ac2978a5d0cd6036c7d8452f8cd6198c60f8a931c0e2a3c06d864d0a5e144c3378779149a12d438888fb11e623f446e8b6b114e333c6a689a88a5f381c06d866d0cd6198c32685a909c6102c48d87050a72140421d851f0a5d246e5268a8f15125a544d4891b199d14be9e680db0cda16a48e6852f03ca192a703c66b183e2a4c06d8d5114ee29ac264871111e631eca854d85811e022c2c38d849bbf29743938a529aa329dc2ac8a6a93533e1c4d44c1f8cd6036c6e2867982ba187c06d866d0cc616a433c958d0a22138c800840b1ca6453c38292190a7119e60ae8c19183e16a46e380db0cd6198c3268817270e19e426485591aa2239429f8a4c9aa3228c63e88798a7e542a33cc951138e29dc4c78a4313de19e40df8878983f036c3358663102e4e1c6088a77143a3bec5ae89ee982313242ac8c2918fa228c4728d51149923962ac84b50b2e14fc337458d8a7e28722beceef1c0d05a60018a3082bb198c335857d02ba304447280db0b521dd46e38f6f0b1a05a40b795b91d665482576c06113e923962be866b01b62eb2282ca071cea29c20b4caed14d5057633580db0afa198c326816925524c0c999815d12ba266c4e98a85141a288c10b86e482bb4ccc0ae89fd20e628820aecebb1bbe0e7448680e5183e2dac2ab874f163e05720b4c505260623949818169143a150c50c41699c8a1a1c0b44e45a16e05a2472c8e514f114164ae899b13a62a3c548806113ea288c2828a588afb036c335857d1b891c8e78885088cdf06fc4fc457d8b521c8c2be87050a220c2c18684e3081641622bece450e4619bc2d48dc70e0a43ec186808508163f14389857d0d6618c421f89bc8afb15f43b1845f280d391639185a90e0a43ec271830d1d9d373e6488a4295db2a3c5448a77142229347e589f88e47036c33685a90e461c1428884e31ca6102c06090590a7207948e6851f0c951c8e331866b20aa036c391851729411c8e3268723270d045e57681168e47373c84b87231fe6373c84b8d510ab2281c53891db13dd1c8e9428dcf1aa230a444788dd0e45354629f8a429a7f14fc5384c29ad6e55a427d8c9101de27a2608c66b01b637124b8ca1b14d6299469f8a2e8e4714fc25a8df7140d1a5673d8a5c8bab527c9e3458d8a223f7c2ea84e2862715745384169a86a295a0aec68712e105666a88a8881b700bc335856d0b5205a40ac872317fa036c34a8a93182251b206dc5a902d20564337856d0e462ff401790550c221c1430381e10626057406d853309ce3864763858c8d2b19ac0ac856d005e21f482a864d1c8a52842898ee318522a54a2386949dc7151451c4e45805e15b4335866310fa41540b6864d1c8a537ca5b816f2a42) (ReplayFast.packedGroup 6 0x145c1064179801e28b40aa891d147a05e4145854d0a7a28ec51885af042a19cc40a8a1521f642f44788df508c6551487e8f10902b247451e8179051614f4518800f145a153451d8e0f042a1cf47b689e701b6081440a8a2e842b003c5168155123a28f40bc828b0a9a28ec29e8a310b5e1c1423986bd06da1d140ad8387142a08544ff82e9241a24a4519820b0c2233f613e8bc2842b28f40aa86192292453c10a417982aa05e40bf817d0b5e1c1417b9035079524760aa800f145a00bc518853f14761dac39f8743275a27523d0cbfd1bea118c6ff90fd0b0d101620c820b19f90a2e515800f145a055425a87a11c9a10148a4891d17a6055483285af096a27fc6fb864d0d1e1a144a089b712fe15cc5528a330f5218446d185db0516372e0ec8202923b05540078a2d080a45244ff82e911561e5c48e44059c9a003c51687a10e921af40aa89e7009e101430c914f145e081450a834f195b08c40c94405896a25044db897f13fe4194023868f195a22ac4358bd3089615cc6e58404995b011c17481bf0fb2201c3cb812923f60c646564e4d801e28b43d084b5128226dc4bf88db11c2238c6f088a70f2e2f4c92e891d13ce06fc2cb85570ac628bc96e919f07e241b248ec00f145a145c1e492a3070e52849a88a3a8f431a343d0906511ae1a342b38ec48f43159c25a87490d7a055430c9149229e279c51781bf26224e32007c155128226dc4bf84d50a76151c2a585490f4228c462e802f146e28f451584b5096228cc00788b111722fe46ee88a711b224745178bd30ae6427c34681bf20ca45444f34bd38ad2588a2b9c4b524ba2f14367868f0ae5247663d84b50ac64c4481094c10b2e3aa434781b90ae71ecc55f44b18c22495a169c0470b4e2f041698faf23f50cb62b98bd282ab055479541018a2a04020aac91d02aa12c41968c118a22441c271840b16e52f960d98d4a865b28dc515891d065a27fc0aa8a35145e2f948398a3c97cb00bc5188fcb13ce3ffc7b744b194560cb44ff8c5d14760e7460885170a22279c517853f17ca12c2608cc5d14760e740aa861b065a27fc515891d128226dc4bf8dfb0e4228f41a889e7008e06fc5f28a2f09c6394c07281270fa6436a5f2c1bf146a25044db897f0846158c90290d296e7043c729491d946a0cb44ff891d146e28545b98a3d178f1a1c5e34b73805e28c47ff8155005e28c47cf8fce923b285419689ff02aa28d430d891d0ede37ec7ef8a2b0a2e28bc5c489e6923b317451d8a35065a27fc50a8217147a28544a089b712fe1b92196c1550c3e0cb45f28a2f09a6144451d891d146e37ec56e8a3c923b24745f28a2f09a628ec1ce8b81065a0d4c4f38a351f6228545b98a3c97cb0cb448e835313ce28545f28a37040a06fc51e802f146213242ac90df096a28aa5f2c9e7128226dc4bf8c5d14761d9c7d88a3c923b0cb450a81550c3e28d45158be5176628bc48e8c5d0ede28ec5c08a3d1cce320c4f384c9216e28c248ec1550c3e2ecc5178a3717ca05541968a1509de2474017876b14623064608491d947a41e448e4be59c9a055248ec20513cd0cb60aa861f065a1c0c0ad840b183e1762196cc6302ab28d47958155005e28c4196891d1ffe28ac1a7802f1462597438f89e70a2228bc4b188930f2e14fc5f28a3a98731dbc978491d82aa00bc5188fff065a05540178f2b1872134c48e4c3982aa0cb45158a1520f228d40178a31145e5364264842309fa223c5798c390d0a1d843b182590de5257e732919e865b05540178a31065a31747e7432d93fe05540178a311e5628d451b8a2b0c4e3ffc38d8fdf0a2e28bc7e589e682ab28ac1968a2f147a158c4af8a1502aa31745c08a351466166c4a089b7084634447a48c7d1a3e13fc89694ce9e9328f40aa8c5d065a28bc5c0938a9da331f468f84f709fe3084059904e92bf0cb4517815518ba2e0451d8a35147a3cac519859b128226dc4bf8ed10a2e279c515804f0ac6108c9988d110d263d2463e8d1f09ee13fc8968c21016603b45a489ff0c420d3c4af4f499226575449091471c561eca768c15518ba3b440aa8f2b147a317451d8a33048225044db897f1dea0e7486d8d4390424b646a18322865b055462e832d12393b464ff8ba9869e182a56ecc5d1a522ea2196cf2b1466055462e8b81147a28d456e8a151da227fc10b8511065a308420c919f0a1a155c07296790ea10cb64638af31066248c1968fe10ea13b4662e8a3b147a42dc5d44add9e56144456e84632a892b7679590fb0a2236cc0878b1f0aee10ea0aaca3d1e5628d4519859b146e529c3438a3b02aa28c456e8f49145e134c28892dd2a8a0fc477a84630b8e36cc4588419164a3b427a4ca35146631645154add9e5628d450a8add216e134c10ac9e7145e08169598f4882ab28f4395855d146a28dc343874d1242347ca538a3b1e5608144f3815509a630e2102ca33146e28d4a538a3b147a157439586870e9a248468f892311ba15047688419202a31f47958941136e25fc82a89ff15ba598c1748215206634f432986cd145e3e0c3d5926f08060812795c04b1e5542ee28b8720a0f342dc5188353217641543b590bf20f142ee85b891ca0ab28f485b8a31146a317482a892118fa42ec65090f5945e258c51550bb946a28f485b8a3118ba41544908d1f146e1a1c85d84d320f1)) (q (ReplayFast.packedGroup 6 0x51c2d786150e0a22b417b820b049e1ff455c8ca70612537a172ca97008e277c4b489a7152212d44ce8bad001e0b9459c8ee7089a112c54583f1083216bc4a98f4885cb193c0fa88b911c2209449585c5201e0b942a786fd0b3e0fec3d5831f01921e0a436cc5d152211068fd8411a2862012148ca4f14260a445148c370a2e21b462e8a9729be11042dc81f51a76244c1ce809310462b8c018864d175a0db427384e301b257f42084441986e21b454182911452284c0a38c5d152e145c5368a4f0afa16a43318ac5151607a4499821708461104049486d852228a461b8a130a2e293c54882e910da2a2c66b82171eca3e649998a969f332a0c2d48f99201642dc3a0500b94260ba40f48933049a1914400868511b63fda436c291145230dc28b85af0afa16e4436816f001e39567a48ba589ce138c06e88c395663952220c6451186208a148cc3706a2014428b94df06123b740a195b70b6e371a0a3cba50a2a402c52f814708263aba0a3ca2900a22e948058a5f0a2a284c2208a9718ba2a44174814715163d945418f9904fa59ec1484f65842e07d46c08f6499af003c1c49282828f284c62e8a9105d228a417c85150afa07d40a39587001d051e2d785152bca53b47748435233e21fc90881ad0e2a311c480814700c6242606e8ab28883537c2208ba52016297c28a89090b7215f2484c733145214544368615121241d2220cba52016297c5098a290a2a293c5458cd7150607d42cd844099af2e948058a5f09de335c96e8e1920d304ac729500b89aa30de61b8f28852309f430885a90cd631741484c379bae537a5dfcbbf20d12e965d28a13186e3174a2b4c3793f6293c54884b528ae044c228900a974b284c52789fb008e277c4b489a70a2230dc286919f01ca155c0df8fd70fa21f543e98bff10ce228c83c8c5d152e4d742a68a8b0a9e4b7470c83f1018e2e941ce8323232a422283ccc5115213586224886b1abf1f647eb4c37942627ec52780470832293c4fd92dd1c320fc4063844910d61f6461b4b758a22467c28681ad20f111061ce8d8116ea1ffc45f8d5f088235822beca830c2215f28cbc0d909cd42de2058500960b28a45368b0514da28a40778423042e32ac8ee88930dfa20cc653486d95222a5c5098a83216e07d432786f510da024a24fc6450c92127c23251919dfa1aea7b9c6851ee6180a8c7c37d076a0ecc004518b999e2a428c4c0ed01d22a9a8c3d14311c146061f88f7ca2f7023c04585872b0545e66fe91531dc545c644788dd1bee28448a48dc499d3290c66f89ee990f443c827822f190e146c381813119d1450e02381bf096a2fd459c8129230a406a88cc6030c0a10641059118a1770d4485d513d94da32ec78c90de990f465c827822f069e321c3818343055247ba89cc4a11bf9329e5368ca714513d26188870498272ca43b58dfd1dc63edc60985031e9144662258e2b967a341a597d1190025195e7158b2f26ad0b961728657199910565768a7314ce288c20a857e827f145c62380d9027d44d65248a8514e6299c2648db69bb70c2476e8ddaa17b5a5454449cf932e273c4ac8ba71441376e6e390fb1576059c186853723e600248cd8dda8a0f18442834f7d8c223df2061c5110a2a030c85e907ca03f05bc0074e29a03e08dc21a8952818741f402580c303c318642d78231168e3cec004869b19f1030e399907d28ae012c892959920fa375c007804b0c321c942d782310e0a3cec29985311b92118422d80c30012508c0f0951b28b61a143278e28a24f1a6c32251258aa2089a573cae7129644462998537093a0022573c16515cd441e1d19135236134865a58d2118391dc65a88ce52a0205943b850eb9f8a17742ec81d90da6368a870c3111a15434e20585de9f0b203c191467f93fa3fdc50b40fd80da19fc07e4bdd8e1a28923acc51516762a642d3850b0b062b943ac8da31a163e1411980bd17b942fe3b0876307722b9285ec16f1bae003a85bca9715062a447018a12a0f34bdcb36841109d141d62d794eca0e706241c0506d8d1643aa3cac79513f141961f18fc49f5b3eb45e150559dc61d943429334a09f186460d503d8b5e371a81ad0e10ec915be264856f01da13ea819c5ef058617aa05cc6211a5202e27ffc82118fa0c6c37f8c9095cb16045724fcf89922a82670c517180d16c625090748683338408783410b6218327d8c617045e3b5a7d7c6a51e931fb476b4f3b8af615dc0044f2b8a224e8c56e4d239a463afa762c34d1d893c4621a843720793b160848bd52762006e21a815a8033006c0d280188037541c0d2801a9ccf1e9c55f81f70b9502b60569136985f30bc34892b49ccb0ff437d8b65192607dc0f78fef1e75393617c92789ba71a445ad4cd38ae21d424eac5bf2491247620c894e8aa30d3c2a848f18ed62056b0c89d48de7036c11b82a30bb5101624e86f2851743ec89e42378b5e2ff20bcc6151159055610588ac822b06ac08a400f801e28b40bc8a3718ba28ec29f8a31005e08dc145851102a90a2e11b8a1502f228dc62e8a3b0a7e28c40178a3d001e28b44a089b712fe334c273415582aa185428b8b37080a22b211bc179146e317451d853f1462055430a800f145a0a2c2888413224e374c11b88ac851705540bc8a37102a317451d853f051628c240ac5af02a90a2e30a87a0842b) (q (ReplayFast.packedGroup 6 0x16c601781470462186434d8b370b624f8c87e8cf908c6521a41dc02f17fe0e5417d883a965b00bc5ff839505f6012c41dd07f079a098c5418bb510762cae49d8a909077145c4fd84d5103e2cb40a343cd97fe0f3441d8b2a965b174c8ff8a2896570e5460f85a90d962c5e0f48e0090770f340178263028e187c5ff85a7165607a406d85da879b14fc41d8a1d079a1ccc6e285110a2e4e1c8ff89ee925b37fc8a9483b8e6637142d4938308162ff21e6cbff176a2c5c1318bff072a0bec3088957063a1ccc8998dc485cb09cc1724263906e2ed439482fb1d7619349fd946904e60f34596854919de098c52b804b0b3630dc5294263965a2ffc4ba874906ba41bc41b8bb51d762cb413182fb20a2155ca34814923e6148432693fb04e60f34677817308e62d3c1498bff17f21ca41ca835d1a763c74493879720fe145c2c39463031a166c61588950f4e02d441d4263976a3aec326883727f609cc1e68b2d19de51a449685b917fe1ca417d835d04c6329cb0a492d879a0d744968d3b8c423caa496c3cd0c420bec5da8ebb0c9a20dc9fd8273165a33bca34817308e62d3c3a4829317f21ca4399835d1e324e1c78e8921124e31f468f8797125a42eca318deb08464de42cd903309fe3444615898f13de03b4564492d9e3a24844168b2d176a20dca3481731d7611cc9fd82fb169e0a4c5ff8729072a2d0459592c5091a1e9c0e6892c99df16bc8934b2d879a1af45da883728d205cc75d847305f62d3c1498bff16823c921e6cbb5106e51a40b98ebb08e64fec17d8b4f05262ffc3948395063a009405487af0f4e1fc440887db079a33bc5568e01039a2cb40fc4cef94b2323c5764b2d82e60d7412095212162429c41f80770d1e2dac0a985271d850f365da8ebb08e620dca34817305f62d3c14983950e522ffc9fd831d004a1ebc3f887a7018e386459581cd19de07e42de864f133624b4533429397fe1ca41ca82fb012e026414989bf165a275c1e68cd78a7e3fe21e6c3cd107e2dac6b88e19182a270a596cbff072a0bec6b88b2c994f166c61bc52b11292cb614989bf09d60fc438688fb10ce423a2dec5bd22fd0a4e5da8543264e01cc0388053106e2ffc394839505f60c749fd9469019a13640a988950fc22cb41494b05805e263a1ebc3d720912bc616f820093c3059c1c14957805e30d44ab8146933b018c00449578c3e30d21c9c39306c5123e2478a4e91d7336c06a448f91d6123c54189570c9a16a454a870911ea2ffc54b839d133a07a45958d45227e28f24cec6cb1759255e2478a83152a23ac38488f5176a2a5c29f8a79073a2aac71281e90b52036c365448f952a23ac548870911e631ec47d886711ba23d45ff8a970b72193c666918b12ae0fc422883f307f6267437a86f70df250b4173864f284212d44ef8969134e0e7462081ef0a9e031c3d387ab09da1df43cf9195014e27ec0248513089629b424784fb0aca49724ceca9511d62a4438488f5176a2ab454b49578c9e1c2447a8bb517f2170c37a8aaa860f167c18387e891d7293c3bb88eb152a3ed44ab8a5f147a2a4438688f517fe3e7c5418389063a031c47f8797205623ec43388dd17f2277c4d384eb096a0fc4222873f0c9a37e48df8ccf05c2123c34c4957947a0e2454a870d11ea2ffc18e80cd20be28f454a870d11ea2ffc8038c9717f22a444ef8969134e3e344ab85470f4e48bc91248eb8eee579235dc70305ee2bc22c4c54b0b110a0e14193768b1313748c989568a33193c8ef42a38a321eaa141c45b0ce20a0a12bc18911d6118c0624203886a3a8a100c0d909d107f62d486cb05462ff40fe870503ba02f427341fd8a22080c70785a90d96551c23082a30872145c007845b005e095c0fe80031ee107f60fe820100de2a8c29942578b521b2caa38461005e16240ed86450d7618449af860904ae0d52101c5a90a2e013c00786cb2a8e116c23082a309aa00bc3ba87170e26486c38286810e8a155c2c482f702b607744d880690c8a080c342896b041626744b789e0933b1d5439689271a261e5c73b49538d42191413d943a90db4aa46eb887c904b157453944b18b52135c33589330bb20b967828648852312c455841478522051c1728e4b100b3ca4a2b87d99bae12c402542e594260a444fd8a4f008e0b944028a9718ba19ac5488825037e21ac3ec88070f2e04a48fd83191f71201617285a914260a444fd8a4f008e051c402864d104a21ac403886d15162c146e394de90db18445e185db04164d52412c29113f6293c0a38a6d142621b454884b51dce209480d486d9426293c14889fb008e051c4a98a6c900b1ccc1728a13149e0a444fd8047028e29b44028b3910da254ea189413224121b654884b5175a3b9c80d80db104b460454548058e660b942d48a4f11c220944028a91175a333c06d868519e21b2a402c2e50b52284c14889fb028e293c3318ac503d224cc595800f0c8a1a6c5458dc716090b96509829113f6293c023814714da277c4b489a7150607d44368a9705ca254c45c8805104a24ac127903b0416267469c81791515267632c865b0f560e748ca8af90f05254e4488a4f028e29b4509829113f62a0c0fa886d05ca50c44a98f19197613da4a9ca4f14260a444fd814714da2a0c0fa886d05ca254c5458b051bb6537a4a9ca1303ea0a444fd8a4f008e) (ReplayFast.packedGroup 6 0x1cc02a807500a6015c12589dd075a276c62e89d3012a026c2bc908f08960fc420c91d50a1a34f409589b30e3e2f1c3b589de8af3025c04d886b10ce201c45285790b2e26cc2ab8fd2903f26ec038807300aa01d40298057049627741d689db18ba274c04a809713563f2c4e1851109c6207c729886b01ca3cc2418c53b137d1eee038807300aa01d40298057049627741d689db18ba274c343916311b6200412085b922bd1e863a48cd6875b0eb44e9807100e6015403a805300ae092c4ee809901361e8446d86cd0d0e335a3d0c241137601c4039805500ea014c02b824b13ba20046f0857913661eec3d081012c0d1e86038807300aa01d40298057049627746f089bb2c0e092c400857913661eec3d08eae8f771e846f087d31376025c4d587bb137e207e88d908e8f77034445947a19bc21f4c1258095012e4ecc28a851113561ac655b89be8ba70e74a46457980e201cc02a807500a6015c12589dd013202543dd4451805e37121d6c241073a5234421880122be0e74a46884310022b140f490528597012c6e2424b8496274c1d689db0132025c1ce845107a1092e2bc824b202e272a125c3ad13b60b2c456820b04960e745e088452919092e0fa8099012a092a2bcc241126607a41d689db059616bc04c8095012e0e742bc83d113ae210c4208801104216c41258093063626dc10589b305ee18149b58609231e389c818457d8cc633ba2bcc70b16aa414a1d6c24105960eb44e5847f1f3e16bc33584d7096224cc01786450d361dda23fc66b09ae16bc25889330c8a2b0c358847f20b21e9223fc5af19f9114616585af0132025442188451002237422843ad875a274c2dc82410132026c8af8bc11002211446d948d220a1b3a228d163173e09421d6cc5d13ae0b2c04c80950e1623ec5e0815504a10b2e16582410132025c8af8bc1108a0f3a18cc5af086a183428493e10a190b2e30889bb0c1e274c4eb85af0132025404d870f11f623745e0886720a611340f483f11c82177a148c5af27b507ee83292ec82e729cc73f8a66828f01dc5c84083828e020c0b98a9103f60a448a48619221e15f44fd914f145216e40df8a4f096a44f42718e831d2d0a460fd8083028e0a44541861f0cf216a47a2429185222a2c0fd81730106051c12085b90b360b2c527831909c63a0c29885372a8a3b940af8b151186059a18cca6d08462a4425a89a713be29e465d8f190af2258c6dc81b9037e223c345868911ed0b2e0b98a91152e193c545859b052229b40fd808309c60fc42e188b9167236845274291951607ec0b98a910106051c8a784d30c3e2a5c5418a4f0c9e166c14884e31b7e55dc342915a8523051c0fd84d3175907ee041814705963ca20b9cc5d28ae31745d681470106139c0638173147a551422d846303f627ec0df81470ba63a8451441fb98ba528406c83ad0cce01bc17881fa82e7020c0a38c5d02e641844fd41739bb6020c27380c718ba2a5c1ce8dd917fe488a041c1470522135428b881f13f6293c041861902e631742e98a97145247fc6bd8a3d2a2e2aec45694310aae082c73c41738522145c4fd81bf0106293c26a881f0a22051c54884b50b5e0c6438b834f145244f444d8a9702e647fc23f8a3d09d63d2423190fe8633020c0a382310522293c54884b50a2e27ec0df8619009e135440f85111b12064c9e487751452082c077913d17c225bc4188c652756229c2284083828e0a4428b89fb0632174c28884d5103e293c54581bf0af2376c51e808315061e84402c55718bd1e862cd8389152206fc211896913be41e445188ab1bba20846f08c7d1a3e45b43cb8b21193e4654833912d0d1240ac763457994f23c644b18d6720f111462ab9078852315e428a88051086515c5368a4f14be051c1208969134e277c62e8c6d152218642d7853b14f2375c51e82910e0a1e841c484511b9228a47c78c9b041640ac1e4854b19ba0b9c2a3882f283a497443390c8900b293c40288808af3146c0a3857914524494558457993f6297c06881bf1d4224bc51e4319951627ec514896913be1354288881f149e0a4c44f883f103a1f3c18c81bf0126326c54b8a3d18ba41e42ab85791e310c6651489fb298e0c6448847f1895e259a32ec46306210a4e21180ef157231ec5f08cab2332581469b8b9a82e73ef428b89fb1452135440f861f0b7247fc7778a3c816b0fa436983e31af101de5da93270e5211cc56a829d004e1fc4149883705f651a40b987af119602d444a852b00ed02d614e865c80ef2b545da9327053a1ca41ca84730526009c3d788110f161f8441b82fb06c602d40a9807716552df62118c44969f167444a47f187b21fc4120816e8fe32b5441b87f102e651a23f8c027176a4c9c3278729072a11cc8a08293106e0bec3d787f1269607e2595d0a727f52a9e2cd8a629077267c4b08aa68fdf16a4a7443d9976a1ca40178733072a37143f78ecd264e193441b82fb0b524e0c206840b07b2127a3f7c02f0b620a4c41b8bff176a1ca41ca82fb0a7e29d44a8854f264e469c23985490f561f1418e93e716f916c659583cd176a4c9c2d888371076193459688650c9e3b322dec29d0fde16f2596c76f18761a743b181af27f609cc32382df093a4b743554b2b8b62098c781483ba0fa16c61e68263176a00bc0a38b2d10760b2c2d88b2b1505)))) (q (q (ReplayFast.packedGroup 6 0x1fc4cb84a9133614fc4c7826303c225da131c76f134e09844c9807f132e185401c803522ca1ffc131869b0b5e003c87694ec8953268c35e88c30ee9098613086f30e2e12a403f8997082625cc2a889770c22169c4c18035006e3f5c3ea82d313362d1c403c937086a2ff2379c4a900fe265c20989730aa225dc3088983006e3f7c4c390d50faa0b4c375c549133631744d144a980fe265c30885a7007200d437589a318ba32144cd89770a0e12a47ef8b1903d23d5c59e824e89531bac4d184a9131e25ec01b876b134e1cac2ae8cd08dd712a44c7897b091a20ac5ff854326fe426c4c344a980fe265c30885a704fa268c246882b0b62003c3828dd706220c3c46581fa85e7219c7ab426180fe265c3088bb304c2263c6eb897f17f625cc4c385a701a20bec17986f312f50bce01c8035006e4a1a130c07f132e18445d9853b130d094617c88e680ff01fc4c582511166178c01c803b100e16642cd8993183e12a42f88685103e269c343899b0c362b14375871d04c20bca40fc7630ec246845724807807200d4ae588c7100e12a44c9881f2b9612a44c988c71066231459c825112ce24bc4c14967869e1232497c07f13160944459803500762ec480989868953231c41988c517ea12a44c3848d04a222cc03f898b006a00dc82d917d12e512a64038251116601fc4c58039006a3f7c30d861f1336341c4bb4251933e01fc4c58251134e22cc38684a91c2a25ea488c99f0f7700d401b81bf0f7512a601c8037122109461288983116600e401a803b0e1223ec4338af308963d5c61085f10952266c4c986850cc61874374425192ee22cc01c803500761c3c47d8bc110ce2bcc128892f184217c416d899b13261a1433186ef130612a4225491191f623cc5798ab9260e572a459c911134e22cc4cf85e3007200ec70b870b132623d447d88f315e62ae4ae585f1091a1664342870517fe0c240ad897f07b20e242978a9f0d7524be01c803b218d2446459899f12222e8424649118e9222cc3bb803b0072267c70b89930ee619d438688f517fe16a4488816f1b8e25fa488c61d0bb607a46e38c9712fd22ce03f898b007200d401d8911132622cc4d3892f1336468c60e89a3118a231c59c880722ca25dc26989871b3e260a497c8b31222264c62e89a300fe262c01c8035007630844638807106645948e880c312ee2ea44bd475d89421d7421d49119222269c459c02f0ed622cc4c7491192221d244bb85e3125e266c30d816f001e307c7d08ac5126616a432483e50a0124be01c803500761a1c2f888c7100e341a488c07f1316232c4c38ca111ef15244d148cb9942268c288900112f6123417c882b073a4202461c02f0a7e263a3d0c549130d01fe03f898f0f4222ce29f89a28f431e844cf88b318ba266c03f898f099213bc01b803b0ed6269c78c8fdb169522ce03f898f099200e401b803b1f3e264c2cd91dc8f431e8403fc07f133e00bc4d3803b006e158c716407f805e269c2b188b3111e31f4579892100fe266c2f9cc5d2612268a03fc03900761a1c03f85f2916700bc4d38563006e00ec27f483189de1bc240fd16512ed1e864c784c90e1e33fc8aa46b19cba1cbc53b45d38dea1c9c2f58a708af30eec1bf815726a10eb6143827f02c2055c125c45900dd026e1a58345069a47b204cca7318ba29d204bc64b00ba191204ad4dd190101ce48392450c8901c603886190d5a16bc8a4807308a101d608e8aed14d635445268ec922e213da038c6190b5e1ab40398231209e181411480710416180c20c802f012a025c5358a7700ea289a04bc0950c321ab42d7904f0c0a08c41148071005e14fc77d8b5d1439025630c86ad0b5e01cc01789ef0a7e27e203ac5591cf101ce301913922f101c62d786ad0c0600bc6098ae51d56396c7188dc480af2b94a0f4055861235ca011c053004600d4564405380a601544e1881f1e7a228c6f093b280ab014c1d689d7049626bc02a89db09a615e202ac24b135e0eb44eb8055069e26cc17c835313560e742e9884310420c7464780c71c3226fa02ac3ad13ae092c4d7805509a614444ed87a10c15015602983ad0af2275a029c057138620c402989db0e4a015202bc05313b6092c4d783ad13ae015c88789b305f2174c1ce88431042152483f89be80af276c1d689d70a223e5202ac0970136207c74f8c1480a70eb44eb8c5d0132015402989be80ab20c43a4824b135e0eb44eb86192292453c4d589c3009e081465689b280a7025c04d80531386207c2cb88ab0f2e5762029c24b135e0eb44eb809500ea01cc0388057012e014c02a8ca1131a3e2c4dd89ab07fa03448478f330251026612589af075a275c04c8095012e0d4c1a789ab13660be41e788430fa620b457089c309a61ac2418c24b135e0eb44eb8619012e026c4ef8ff919ae276c3b590e70e3a26ac1a7883113663f7c4e1881f0992437a44dc7510eaa1be47454881810a01ba40fc5590ac63fe23ddcc03024d0926124815a8497092c4eb83ad8132025c38490d911fd092e12583ad0af326fc025853b138d0eb64dd83ad13b631744e9807100e6015403a805300ae092c4ee8579138e3fe434387bb1992272c4db90e30b520a0a2bcc579103d068e28b8fd31a96068c6234579937601c4039805500ea014c02b824b13ba15e44e18e13276515e628b89bb00e2) (ReplayFast.packedGroup 6 0x1206240806e81fb184c07e4b81960e177a5afca13002627fa5aacb470d4a3e240044b5381ba062a365c1b911ed03ce35880f30de50e8e2d386ca83e307c41d18e08876355e45a9425782ca47241bf825707612d4e0b28533062206bc0d690fd02ca0dfc8e4845b16a2095c0374757868e082c3ab4b4b8d1656925a4c1670a6d098613087e8967b04340624b3994d251f42ac802f14e92cd629687b70a8213e2595d60f0a152c9e72b8b198f5a3092587cd8110552c1628b89f295fb020c78c8751124231f45e68f5f2ac614ec57bcdcf14e10bce1798a4095ab1e0c3f04ac995be104255fcc5d0e662a142cd8aa8956f39cc52b4aa7954e2992149c241250a1a1c149423d90d620b411e4ab18de61232554ca7d18ba2a024f1c6b109190cae53d8bc7141103be17c80ef13d227c44f184230b364072077c2f901de2aa42cd8701112a20cc445832b2c0a085c5004aa994122e245224aa58b364bfa460c9210dfa23024efca6514e227cc07784f48eaf1d5c5f94293842e1d344908d1f0bda1bf4689405380a60a4a41dc053107516f602985bc8b13014c7924035806a014c2c442a380a60a8a4edc03500a639924ebc03500a646224e9c0531ccd273601a805320d915ce01a80530ae5272e0298f86853f014c01a829e938f014c01a8f42885f014c01a842e9387014c01a8b5e937f014c76849bb80a600d47d449b780a600d45d346e5806a014c372471980a600d438c49b3806a014c587491780a6245a2e0c03500a617024d7c053157d26ae02980351d1d1b7602986dc934f014c59349a380a600d4844499f806a014c4e648af80a600d445748d180a600d4468469980a600d434c4829806a20a21eac03500a60f524cdc03500a647f2212c03500a610924cbc03500a635721c8c03500a60e423b3c053006a1d9a107c053006a083a02fc05300bd264e0298eb2931f00d40298b949317014c01a8ea8930f00d457e497d806a014c4be4947806a014c4a3475f80a600d43af498380a65a72048c053012125fe01a8cbe92f7014c6cd4977806a014c5e24973806a3dd24b7c0531d8d259e0298035227524be0298fe49223014c9fa490580a6584a11ec03500a608f247bc03500a64972473c053006a571a3a9c0530ea5232e01a80531b19231e0298b92918b014c01a94d09187014c01a8c8c916700d40298f6a90d7014c01a90da906300d4917480380a62d4a3ddc05326711ede01a8f768f6b014c01a92048f6700d496641f3806a014c0f947af80a6451a3d6c05318151eae01a8fee8f53014c7f647a7806a32d23d0c053006a1ed23c6c053006a411a3c5c0351f051e2601a80531e991e1601a8788801700d40054783806a1e123bfc0350efd1df601a87828de700d43be46f1806a014c55246eb806a014c3db46b180a600d43d945f3806a014c3c645dd806a014c3d6407d806a014c03e45a580a61e2a27fc0530f5d016e029805a89f3014c3d544a980a61ea2246c0530f4d111e0298b48882300d475a43bf80a62bda1a1c05315510bce10289e884ef420c73b42639422289c544903f100504561a3811506850986aab8a3884a3189c38e41e18d622e02092c053006a20dc1808ebd1e3a3fd491d927909223d3403e80af102209da03fc213043e282a01dc7251fc500d6092899f174200d42464039899249ca01bcc01129d00d6092899f006e25dc03f8997007200d401d81e10b4e260c387825111f607a45e088671a0e11244cd83f10c1e1772128c125133e00e401a8b3483c304944cf870b11f62f048b34037824a267c01b826103c2262c69e825083c304940f0899e84c304944cf803700fe265c131826112e60d349d882f70612056c4bf83e31209098e092899f04a204944cf81091316078638488f318f60782130c125122109463dd8972806f04944cf8987006e25cc38688fd17ea094201bc26304c225dc4c3807f132e00e401b88fb11e6219c55c8c7b0de2260c17989930c263b141df42f3806a00ec8094263824a42b2130c125133e1c2c4c3807f132e00e401a88fb1782093c0f491671a0e266c88e88f684a300d401b917c83c300dc01d84ff24de158c1304125930609444d381e11316158c01d81e1131600dc27f888f10ce3d5c0924251824a07844c58037007600bc4c784c90ab213e4179888e824b04940f0898b00fe265c01a80370076266c12889a7005e1dbc4c78ce1099215644b984f91abe224a128c1e11316266c01b803b0ac613fc63e89210be504964c38125132607844c586eb007609446cf4125930e1bac35e807f132e04944b981e11ece262c4c38035007612d4128844707e23df4131866b0ee9098e03f899703c204944b98f67005e17ea130cb05134d04960f0898b130e130401a803701a204943e78c7b22a909464308c7b1061078601a8037007609844c9898304c625cc0f0898707fa35820f0c26312e609444bb807f132e07844c18039006a1444603899b0822341a128c26312e601fc4cb81e1007200d401b8619224a3f7c4bd8251130d098e03f899703c209844c98039006a00dc209851512f60be4254826312ed12a630c96a884c707d42d241e180fe265c01c8035006e078462e899b0b5e1c1417b8263082626344bd89771a0e2fdc195426383c231744cd8035006e25cc0df8f571e6221aa0f0c9a303c214443d041e19346)) (q (ReplayFast.packedGroup 6 0x1c5378c591485091e0f58a6118ba1dbc53b808325521d9a0f5c95109a6144496e8e1914ee0fc406381eb14e2091c539876f01062ea44cb8a1c848f001c537864f1bf222ec5718827122a2ab41ce86f9063907ae4a8910f143a265c061c0710105016696b874e807b4214280401588323552003c0c3007a020c3b58dc5018600f4041876b000e07840d1801500b1068e2d4861f00e219e42ec840b1e9101664f785a9018600f4041876f14e61dac53b8a0700b2210c4228a431002378446e84b518fd005600380c3007a020c3b581e114ee0e743b78a731832281c1748ed30c2229c46d282b11439001e061803d01061dac53b8015143a001c0d18a60800f07ac4898821056a27bc00a8a1d05f2030c01e80830ed629dc4a8854d1b8a15242a78c19140e3eec00341eb856a27bc00a8a1d018600f4041876b14ee1dbc53989512282153c2a68dc50a92306428b8a07210a001c42182470a02003a003c5a50f8e0be41ce8821105a4dfc6a280d503d6001c4c742b5802a2874061803d01061dac53b811d037e0ad4171cefb05c50ad601e808301861dac53b8015143a068e2a48a530a22068c489882122664dfa0d1c511155616a432684e31c324214382840d093e079405e4015807a020c061876b002a29846e2803d010605744f780c30ede29cc3b58a770a2240045038059108e450c521415d8a2a400402881a3020100564718a53002a102c0ae801514860fc4061803d01061dbc539876b14ee29c46d0886307b23694007415d8b4e2ff200ac8e314a6030c01e80830ed629dc00a86111efa42ec32692b913dd00564718a5309de00f4041815d13de0ad400a8a42856b1a142d48d850cf2371c15a4015818600f4041876f14e612d43b58a77073a392432685a90bb2005430f8a0682bb030c01e80830ede29cc3b58a771832281c52185a91b0a05746d285df001e076c2d8864511b21a147fb48e3818600f4041876b11c5230635e87748a0b29c43438a07143a085c28288c10e9d027e2d38dc6807b027c01e874901861dd44cc857d8cc64064499857c933300f43a4809f140e29dc538816f001e36944a88a1d12d7085c372409f813e294c01e88e38a9229da04fc61f007a29dc3a492a9183227bc04f834f176629843b3c39d1f4d027e60c803d14ee27bc50e89510ece26cc530403d81861c1c04c803d1942281c04f8a431fee238c3cb90b1001e56844b58a71178e28746e385ab195a043c38b942e92d7169c01e8ca1013e281c383809914863fdc38288e30f2e42c40078dc70a0e0c4204fc70701321a1c67f403d813e29c42d38611007a1a1474a866b1ee500f604f8a710e923c64530899912d645245e68b7b143a0be43aa93a7124210644168b3f00792dee30885a71a660c2492b496b8c22169c62e89ef040a287460d8a9b069e08bc251804f12d5266667f809f8e0e02643438a610e923c6462e89991242027a4ccd16d1485030e383830b010633f41928999190a29c4061809918ea340c3438ca10e9e3bec66540c3933227bc67e830b14ee030c6bd8a6081872dec539861b061629dc061871a96f70c2c0418a77255232145388cfd133227bc3438b7b0e9d32164cc89ef19fa0c2c0418c85040a2982642c6111a0e321423f4d078c223f7c6e249999a0e26645384d07ad7e281c185808319fa254410b8d030dca29da681ca070e0e2f1c04c4cff94e2184423f4cfd943a3a9c18580831b4a05a24cccb3b0a2a3d9a4afc3b70ec612945c3930b035a06a46ce430b8b5233f45388c1f12be3a9c70a8a0714c202c42ab84050d0a1a7453982e92386290a058c0b118760c2a4afccfd183e3e7c2d48a1d1332207c35a8ae512be371267ec5a90c2233b66768d86933329847cf8a7714e2266461d87610eca29cc3598b9f0776003c1c791ff1ec627bcb5f8a069333307c5388a611f3e29dc2d48557080a1a1434e8a731486108c25a91c322960ba4173889f10c215344cc44058ec610143214ced925a340a63ad5e514ea31d450e809918ba1bdc78f80831c2a20545308a7119da294c7b789ef037e0c2c2ab8a43096a33e2185cd830ec20c2c3b24cf99a563242676c09914ea3e7c5378c75143a3c7c041881514e238545308d8318ba1bd45218d6d20aa155c185876098eb579453a83251e3e003c04182591e8229d41c48f9f14de02649068a0700e229c46768a53121627bc9108a61173e290c7db868518e933b653a807114e2026437a84d314c22e7c5218fb70d0a2ad2670cab31bce2b049e04cd7811e022c2c34cbf8dd61fdc1104cbb942e27a48ff8a4085bb0b7489a4cb58aae14d478c43c39e3a3f847fa430b87861acc14b411586160452656c15b021e4562655ce3f1ca5329e70c92dd018e574c7294c8d8ede2c347ce849727ad0f0ea9983c2990348fc2c5495f92be2c7a636c5810a15319610b8b928d53023c3548f7e98bf1ab47794c13811e022c71d4c0b89a60b1a601d4a115652f1616e8a66975b27b466f8a40974f287c51189e513fa3fcc45b8a16858f0d545d941938b4e33b416381929743102c1884b9f8b0e0024a6a87649237003c88a891a922f245c3784b9b8d0a1d6a5cac07d10360baa5c9cd25220522f66fd80de845308a445e433982b60ce406242bb80d20aec1548b1a9713169c87543bd9d0e1a6214bc3bd052d17862ef90c50bc1) (q (ReplayFast.packedGroup 6 0x3c2a1d1c65d14c90e3e32e8a0485531e147b040998aae0aa404c8d871e310266154865d178a141400785f7005e020c1d19451071e1ca4982809913da439c50242a98cba141439982a91e32197c0fe804a8553197415443a381b63df442983a283fb036c0fe45058aae1cdc2ab850490a716a442981fd2d11214e2ab88628bef19340c18557178a193c32e8a630bee16a42ed85d910a6218e78c87612a8e1acc92d485383fa557a32ec5630ab2020c01780068bef155c53188630a0b141478c41838aae17dc78c80830cba2f14429864d0c9e5144308818310c734646314853978a020c2b18f190aae214c00781830c32281452082e91c8d214e78c879b8aae1cde7748aba8cbb17dc78c85570c2a15940c145f7805e14fc003456587624eac774869f0cd209fcafb8d190c8e27848018df28a0b1d943b083bb0d662e7a218c8f511e625b455c88ca81e71c2447d8afb2c1611bc20080f310a5107667a8ccf14010c4e189882487b34d440af91cf0cba2b9a1eac38703de0c6a189c68706250e7e7a88f1f14790b8e8e68de508750ad621888de855314fc44e42918f961baa140c1f5171509be13682a904dd08161cf8471121d014e7ac8007802a0a0453b876b0e8608145398053140e0ba40038a6f070e0a4432681f524150a4600a82811d8229da140c2911086014c503820514e6001c537864f0522236c6fb82e90b2a0a0439b83d085230814539800714de193c02991bd140d0a060298a07000e29bc1028e0314e508160298a07000e29bc0fa8c5d14ee00543b7869d18761d8c102800f1c3a355c1db8497143a4f5c17c80930c2a20745388ab915bd08163948985206e207483e864d106a2cb2080c1850619026632782e91ed100560418053140e001c53787070202294c00a92a9013207d41028a7129fe28741408c5d0c4e42ea102cf1f207a081200ac053203e020c3838015013229dc148800714de014c5038951136e2872148c707002a0264041810114a60c2476e8053140e001c53781f514ee2544521903d1b8e29c42db816914c214445b984e282d30e742b18fff10d500560298a07000e29bc00a8e0314ed019634686f0802b001c029810114a6281c5378169143a01940fa8015050327bc2208a42802b0c2404186bd0202294c02980070a2e42ec1a885f714c2014431381430bf203940828015052101960078053140e0ba4003806514dd05a60298083064a14142d7810114a605a4421883f105a2dac60a875114c2155c96e8e190786467c1f19023001d05a60298a0705d20404529924f079240144f74101810604045e4800714de0814383809900a62874503895103ea0ba481c83870e8a05a4326820f0b22163c66342058e0e02640038053143a281c53789510dea1be40fa82e920720e1c1cc87450c9a171445888bb17f22dac55c879711b230b492c89c282d328740298a07000e29bc0fa82f909aa2f3414090250a2a359209dc3fd2019040609d8a4309aa014c503800714de2efc08089ee8277001c537808300a61c1c5308a431792026462c8a710b5e371c0b440c39bee46dc80740539486081403882050c32030c09d958d13de06fc04187070132014c52985470a96001c5378951056a159c2b488f7197215ca15ac083040a1864061813b2b1a27bc0df805314a61c1c04c84b5000e29bc2cb88a3113e16bc6f08b6b1b3e39843aa413b8106014c5298707018602640038a6f07fa151c10286190482298478c85af027608142d7861900a6294c6998055155e3c7c20c8efe827712d44a88a1d05f20ac444f883f103a21841ea91e302750ac65b58c7b0eaa398481042058e0e030c04c800714de29c42cd805314a609044a88a4307fa12d42a58547040a1dac0418687264a193432989af0e8a259c27c83871bba20846f08d1f0f3e2c8c6cf844d183a072c20e8049232a1bca102c0c30e0e31d40038a6f00a6294c1fe80990b3612d4af2873f0e86003c17d864d070e50cc6fc8a61117648844138c8f13dd030e6e2805380a627bc618862114e645245388a43000e29bc061808318b2468c53084d314ed030e02989ef18621884539800714de4524538859b148659743b58a770c9e030c55a8ccf14c2236c45a92dc8187014c4f78c310c4229cc0038a6f2cba1dac53b864f0a9e153452184b5229229c428b824112a21a1434586890186091c5308423040a159435888f70f36333402488c8848f4b7470c8e531eba2694aa74205896a108c2cb897d089606e40f5c0490f3e1baa061c00714de193c2cd8f091145014e0038a6f018629c42cd81eb1486014c1a792f1176229cc53082b1010608146a08ab5000e29bc326864f0e7e29da102c423096a001c537859b023a0a5c1db8483001e445442188471bba20846f08d1f114e2c84ae78c9f089640cc1238ce880a7001c5378a43018629c408e820514e6393c53081bf096a28742cd811d12a23b2c02988b1113e20fc3e78b212b9e48b42cb86251962049c123c5650045081650e81eb023a31743108a771fbe3bec5ae40c383d604740038619044e3f7c06141eb800e04741238a71044e07ac061ca61143a0814061424783d629840038a6f12a2166c1238a730562020c3b58a770c9e06fc15a834f148645ac3af8ab5001e2ed43428da9076e2ab43b4820b0dee155c6db42b5837e04741718a1c8563) (ReplayFast.packedGroup 6 0x2a3c09f8a11042627e45408a4d2b361102281c2c90a06284430c8506865f289c30c8057152e003c43e8ebf1aaa248420c882d065e16bc44445078426015c3ba92ef1e71140e02b9453151e084c09f95c1150113966918ff4866710042e342c9951204fc02b83330a220b2427286271a9d13962888ba88593015c54483331c9e084e1098057186218843ba965c84c73f3454e8557083252ac3a642138426159418482631b8e42ec28b95ff1dba43ec100426384c6084c1a8851705923f3454e81091f7e12841a38331835e1fb2164c057255200545448a9714d61324719426384263dbc85d80570c2a1dd2109c2131422289c5448217027e2a048e88b591499084e51382f91422098c30a8a8f027e2a04acd8057152e145c4b282e9295e16bc81c8f4907320b243ff884111b2247c90e820b04260c64535926713850b265ff9133063d098e51382f9027e145c5088a8104c62a245878ade84c7145c02b871b04c62a3c0b78a3b2942545c456866700c608e2131c057118104fe09f805704c63ce46d2813f00ae098c4fc9453152e003c78e89270f2e1392131c0570592098c5138f5321761dd41658331016b169c6998c1b153602d40ad426380ae0b2409f9453152e29ac5268263142230c4a6e886d0ea202546418d63124210645448599105a4d8c304426384820c94164813f00ae098c54485a71ece2f0c3ba8b891a36304c7d687a50a2e528458d426385f2090402b8325027e178c19982630d0a16a47038cf1158911f6451889f18fa2dac73f8fa324610cce68e8a8e859304fc02b861b0c223b7c547413f88fa154409f89f90b4e186c28182c90a2222f41998b5485930b2452e45039b8a11f42a8813f0c36169c5a38511100e22f209fc47d0aa2140c02b8a970826289c17c813f002a2e4c105840f8d36060209fc4130a0e145430d85a7168e0144096893718f23c4409f840e8aa3140c508847d0c36015c54b8a890aa214545fd8351144e0be46328a770b52198c679804b294204b44a980088aa327e423e861b0aa2160c608804a8b0711f430d850300ae2a5c00a8dc5165e3b4c51d450388fa186c69485030aa20d3c5d982ca8aa322f428882ca8a0711f430d8d290aa222f428889032d2111f628182cb0c2211f4ac685830b27375cb4845838a06371223ec50308f9159602b946c807b144401e45038a222a3c5268057152e1dd438d8b3b0c3e42f45088cc91fee28ec46b8b6b135216a428080db014639d223ec057066305bc6e28dd714750b266eb890b001d091e02b8f388467326c5f88ff483bf1bc40728cb10951068e16681de817f0edc6724057817e29ac01780070992354402b876f034608cc123950b0e3a30e44498353106653aa123c0710467068c05f8a6b005e001c26480570466091c84b8b870d3a3232123c0570ede1c6c01785171b8908ce351833119ae32320d1ca4d017e29ac01780070992354402b876f0c42186c30a8a1115022a242cd903f1d9e36e410b8685144e2c344af800f03c23cfa05fc0570d3a015c0d18a890ede29345868d150ec642fc57282970592289c23e86210c36284405f8b591501068e3b786150d46301c03a8b0d1a2a160c2818fae80eb1dbc5dc40578346293402b8ec9005e001c337807514d613241194075805e015c03a8dc50346178c12386b30d6a002465592dc8467354467c8a6a83472a24228805700ea2a04547802f0b5e01c435695c31eba4b746a84057805e371402b8233034609361268e190b6a16dc06c424da5ba3d746558cb2834708cc28b8057034605742d487052986421418842338a2e29345478057151200bc0038a6b12c6223c433911b1b41015e22880570a2e16bc3568f5d09c501d60d18a11005e27e4337807500ae371203aca4d151e3b24017800715123f2c6e28a6b194e4b743ea83f12925015e0d18a11149a2a3c76486110b4e015c5e1820b1f860fc403a89f9008e38ac80d40758c22169c02b81a317863f0c2058c1304162934535802f000e13246a88a11151e3b244b290bb144e1e9417485db0c9a333403a917111b6238420d926f1002229c07a824d221614f44d140578c22169c0d180510a2233dc49b8419086a53b4007838920ba1d6402b960f04661ae46d141a3805e3714038802f000e164c53584c91aa2293430f8c312a1631f445185651d4e289c3ca81a28b27187c6188bb3069e01c472741a3834628ea2b2c02f000e1dbc4728a8e8a0b164c1e843a1830a00620dbc5a9183e176a0aac155000e15640aa9368830723dc1e840d3819a034c558415581321ccc01787750f36003c0c18ff3036e18841d085b1105605548e843a181321ccc0178775036e18843cd800f009630c42d888410cba2ef20dbc79b036e003a0c1c79b001e060c0dbc02f02dd060e01780990e661dd40c186a70095060e1a780990e6600bc3ba86210f36155c618804f0fc6060c2d494c90c4230c46624183a1f6003c01780830aae1c145fe8b9908c605247798685130102662ab809918763c640c18565001d060e04c855718763c64041873306ba06dc7f9818306021a14845891f106e41420dbc55718762f8a0c1c0990aae30ec041872503061c1c7f983010b620e844158841123e513c7fa8cdd24f22f9c3c8821f0dd6265c3e5865d036e44321d0c35d0b5e22b41d0820b13723374677882b0c9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d942f684f903964aea112c04b0271030e17c88f517fe0c7447f879711e62ae48f18ca519b613e4053912281272e3c9678750806300c40618a868063203c01884730c9a024c35e8a7b03ea2564385822511ea2a245fc824f14ae3e040fa854b1396137414f424f8e8a0e1c8d88323230a171a112c4730e1623fc3cb88f517fe2fe40fa8959073a196c18d91b106460bf417f85c702fa266c27c87c511d5030e0498a7b12b23174544853f0a9a153c003802f1516273c12780c3103a2ffc41088351082244c55591a70c9a16941b68ddb21f61f8451a80a521a240ac0a940c394f6024c62e8a890a7e001c0178a8b139e09046ed96148063024c53d81f5018646d4489825310462ffc57188f500621c44112425383ea0c6c8d886f9248240dc112ca8718ba2a22061c387073a3434544409394f607d41208959150a0ba404980c308d60a8c543870b11ea23ec47f8bf917fe2f043cb8f8d243a094c112817f00b621642769241201e1bf42ce844313aa1002276c24103ea11ac38588f517fe23fc3cb8bf91f1a23ec5e0921d044a146430442a3950a09040fa858f0b2a0a8c54584ed0c9a193c35f8a890e8a0e1c31a8843107e20845b5929b063513b625a859508d60ba40fa824112b213b40bf839900b621642fb8843079d17de0fa8ddd104238f480784dd115d13b631a91b510850a8e54282e903ea00bc538853f15121dac39f87430c9a0e1c90540c3950a0ba453d82a30c0e0a8c0498a8505d229ec0fa89590bee1b3c06188db07e211bc6ee8bed236a1714385817f07321bf42cf859d13aa2a1c27c831f0efa295c06380c9160a13b22fbc1f50482193432784730ca62a242fb88db100248743a28387044b24fc11245f785d21b347808df6844b256431a832315f205d411287f709f10a8e54282e914f607d44218845107e20044108bed11ba2dac90e82530e161b346fb82c3150e193432784730ca62a2439f87450ed60e1c545831b06461a3437c817d1d0a008a049ca7b150a07d415185f71086211441088dd1a8a024c3048df68bef2a1453d82a305d2328c2fb8607904623743668df70c9e3c0454445f7950a181c53d824105460be417481f51f763514049838702fe2a243a287430c9a1dac36780c31516235c23785f716d630b44ee4607950a0ba44ac8a870e1623d447d88ff17fe23743cb867914f607d428c8d4515120e1c3038cbd1bed19e65428a870e1623fc3cb8f9b070e0e748718a88854725641748607108a2374421882103ea0a8c6a2809319ea18261c38cbd15110a8e35f81f508d60be417489591bba2004410882d236a403c129904d1f7605fc221878b24ea0a8a303c59507a205fc41445f783ea01fc90e8bf723a116c601781388b271ad45724583805e29c4a4585658a7e2a222a8d32921ba4e6a00ac0830e4a1ccc1ce85491752159400a8e4f02a900562a8800f0a920e7404187250aca14fc27384e3002a439485b8e8c8acb012c4f58a1920d62c4a2a8c0830e4a16c47a541f383e6191a171c40d081600bc33c85a90e0a0b8c29c43cd879a45ca08dd3710235141e05383288a0719147ee86ee855b01cc32182ad04e1111e5318e031409110617c902482171dbc12c810b0d550d0670e8d1515ca40d2197cbeb15c90b2600d82c90ed1006e35b86b9277e00249ea90930036143a164c297086e0d0428742b18826449206dc04b0b4e036a137c0a902e20542136c1530fba1bc2123d15102dd036e6eb80db0c0d084e089805682f30d7470d8d4d211a0e242a0872f06ba386c0bc909d147e296450c8a55037e07dc66d859b1d4208cc42188410a7a032409080eb1bc2347c4b692f312dd05e62618c8f103a590c7a7413f830e071a08ac0e50ead037e3be880c812b05841bf405781be04fc5408057022a02540bc8a112b36375c00782fb0096297476d886d0b5e0e244ba92d9104620e44218ae306c242c48078273151e1934893417980960d3c6c486a70ee9025608a80df1bae003c04a805702dd037e08a8dc4812b04546e281150b26045416580df00ae1454a29811529ba29ac513813f14ba3b6c5268a81152e259430c8095151e14ec2d78a771bae003c1978f47056203d4458889f1062151c88589d2812b186408a8057152e21b459b84190129037e06f821302f22b6c508417980ae045452e81791bae14ec00a41798426289c007813f150207d408a8a5d1db60e244ba92d9103a210c55c90b119ba2a3c10581788427015c08a804b1b26005206fc05701bd045612382130a22015c08a80de848f04541098246822b015c54b8115049f51ec6ed929683e711840044115822a29ac28880571752284410989f9149a011c0f98557233e2c7c0728fd70faa219c20c8a4d1422144410989f9223644020f9c21313f2045453580570cde110454b875112421f4c653411588822a2409f8a81149a015c54b85630b363444277903f0426013c16489f912ca03b45088621022a082c0f94115869e13bc08a826f040e09b20f9c441151204fc02b8a9709de308c5798923182903b60df8563008e1ed444f87fd0f9e218487b8fd90252330407480ed02fa111c0f9824e888311042818a108883084c09f82270881140e10989f90a06289c09f8a811f8240f451d4503864a110616486150426015c45e85111e710b2602b82c90a06110430c8e388883) (ReplayFast.packedGroup 6 0x287c01d808113fa00344f2893d0276011c2cd84230cba1ed46888861198226fc9c54113801a0204051812d0226285c4f282291436288421189fd008e28a449e8ff30f6a1f3c4308163230a4402114c12d014600347274113822613b45134113825a028c510800d010227f44f28c5d1446285c089802f143a3f2c09dce4f1435044e62e8a23014628845148687010227f4096800d13ca285c02384b5022604ec72786fb16fa286a089cc5d1446285c25a800d13ca02044fe80470146288451486870dea31140898423143504ee0068a1718ba288c514812d014628847278a1b1fe6365a051c08113fa00344f28a170452288c0518611143e08c409d8a188463285c04089fd0452288c00689e52286211c92740a38452288c04089fd001a279450b804701460d545d98a1901a2058c5df87d505a6287a114c0a30102003462e8615144e15241638a1881731dac7d540a381461af405c80a304031af4040800d174d028e0518081144608040b7800f076228745118c5d00790806040800d06aa1b9a051c2291432028c511808113fa080450f800d13ca285c5d388b70a22155c2858c8915b108a61008a1f0146288c04089fd001a279409d8a168403028c05cc611010202e423f8a26817302040068a2313fa27942a48a19017218442d38a17008e12d488c8685230e19fa05cca230a32287a051c081001a317430a86a5144e152450c85af115a2cdc0d1835517663fcc08d873918ba02040068a2700760d5455586e71aa628a2040c00d13ca020405c8a1b0146288c62e8a270a7e001c01782010762186411885af166e3d241f1845c8147028c50b4201945228540b4c72d2ca104b650c800d02d22792051c00d13ca06fc05c8ff3096a165c4558797025a028c50c412d81723fcc00689e5143612d4040812d144e06fc2cb88ab0f2e08042d382290ed628a473b847d000e0a0c1ec4229825a289c7cf82018102186405c8229025a289c10095e519c21cfa100c08101723fcc00689e5143612d40968a27037e165c44f8b6b0ed628a475f800f0b5e3d241009293143908061ec873d06d904b600680b914360804514803b0259080603880808173020405c8071145102e63a480810c3208045118c5d144e152450c851115ba02e42d388870b1902e662e8a270a9202e450c42018e9200344f280810c321af48a78a1902d33c1c6eb890b1429028e73b8dd71e0d020600689e50146286c7f981bf1442285c0b48c5d144612d467c80810b2e1bdc017889f17a228a20b4c0a31436289c29f8007144e00bc514803b001a04b63b389e48147126426984990a22289c00684ed002902067f98a1b208233e201ec53f144d003600680810e2a04b428b803d0c3e188494a8a1f1446285c5108519144e1dac2698a2918b2286a01ec00d01021c540968517007a186c54c8a231442028c3b58a290d0e19fc46b8b6b1faa3d5400340a3944e13b43ba403d93fa0204006812d0a2e24f450f816903ea289c01d9037007a1934511876f0c2a28a451080a3142d0206096851701021c820b4c9fd18ba287c51182e903ea09dc09685170c4e16bc72a400d801a285a01ec03b1c05003609685172cba27f438d800d144e317451182e9007a184450f81f52bca09da01ecc5d2171003609685172cba27f438d800d144205a430d8a2304023f1c1e68a1b007a003a100ca2912ae14fc185416982d213b45144169943e04b428b871b2cba27f401d90370c9a00340fa8a21127a1d24051c16902de286c0078ee90a7e001c05185d715860802006c03b025a145cb2e89fd0e36185400686111c06287a096ca190a92289c62e8a23025a12c450f82470e3e145450b8ff3143635b451090e7143214ec2fb8006848f28647838a190a92285c513876b0962287c62e8a231bae28541238a290e5a286425a893d14361b6475f8d95124624942a3854b11ba229c2cacbd30ae512c650c8549144e1f6478344999432012c783412d943204b47834277942a386cac3412d86a617da040c12d0b2a09dc24c83530a2e31745948a29144612c404086850d0e28842d78605060b068c32240818a2e0d4c4fe8b29143e12c450e81f50e8a0e1c04083051a862482040c517070e0d4c4fe81f5165228a485992dd018e0fc419192d9104624845e080808963145c601449986a612c20ffd08509ce138c06c80dd081a16b4340412d8a2e1c6c01794a109ce138c13b8775025a4214619840d03fd04b60968a1e84ef145c273835318ba3db4601838706da03647748e1b04ee07f460284988bef00bc6eb8c54810331745118a1d0e923f54395921d041616bc04086048b2b1634513412d98ba289c2c68c5d144e152450c85171bf628a41ce8a170b1e27f40fa8fb30c9a16e449e8595144205a40b78a1b001e04b4774869f0bae2b0c57845d7850a09fc79d93aa8b2b22b40d18cee8b1f188461845198b721ccc35e851909da42ba28cca170c9e1af42a48a19007624f429f8007005e14644f281bf0b1e27f430c914f1556286c5da875e8b1f12d48a188e11bed14662a48a190076452470189fc89db00bc2c644dd96f20b62235c5d715fd110e01786650d3a3edc40f80090b6a31ac78b42a3940e00bc509429f843e0c9a0c8c8ff0f2e23cc55c81910795094e38488ff0f2e23ec57988f517fe382418d91b105fa1efc11085ec849f)) (q (ReplayFast.packedGroup 6 0x23da1ecc00714ea02a45188ce507520e1c38488ff0f2e23d45fc83d90b3216a42da8a6f014a170c1f8845d14a613ac06c8cdb13dd11762a588e687b302a451893151599094e12782531485017e0038a75015228c4629828500be190c2cc933b0ed22b94530405f800e29d40548a31050a2d5c38488f31572254414b8c170ed228742ab8ae5053e017c530425387b211cc12943d9800e250c53a4253800e29d453b80a9146229e44a8825307b20fb69b38a7287b31c3447f879707b24ca44884253800e29d438688ff0f2e2544994805b80b64022127c00714ea29e44a8839d20fa1354521870d121e23d447d88ff0a9e15345da88dd15e61e5c23e83ed22822edc25a84f90fee4cdc6f882530b7a093a1f6c00714ea290c38688f318f623ec57988f517fe0e74487864d0a9a153c39980a9146229cc34e845d08fe023c14283b918a6191c3228eb107d91176539869d000e29d4386854d0a9e0e7483e84d5015228c44a893bb08b911fe2f189510aae2b945308af7225a108c37d86ff099a17bc18d8af9053a2ac223ec00714ea1c341ce895114e211ae0da845d81862872221c2ff0ef90fee5ab831106fe0df40b0828513910fd61058abc87b30ff42cd870b096a038c57d88fb03ea07dc433844d0b821ea4a0d43cd8f0e4eec1428ae4875b1ab42db8ad91a9207946c58876836b02a481e8a3081d706d40758122865b1a1c4798b6b11f62bcca7e832c874347d426f846f07ee12343be82ff1ff5054e1c482f911ea23cc5ff883715723fec7fa8cdd063a2be41b180cd032a054c44a87df098a1df2196c687065a108c63385f10b4632fa1cfcc7716cd0d7e06c835a861f17cc894430b83ea4872182cba501b10c0e1ce86e505f24ea2172c4cd11290b5e931849e85ab0b5c0d784a500110b4617c923a852f0a1413f83ad0012115422f888085071964254427781ea1eb2136c0eb0d61090e8ce8303064d063e8ce822282eb573c011401986fa0e141d4801882c70c2416882d5061a0df41d0834a823f05f40b140a980a623d45ff8c9703d201dc53b82fb07120c7447f879711f62bcc41b8bf9023e478c1e583c92162281c10882e10dea090c53785a909ae19ac3a0861314e2290c05482e506bd02a60ba818f0152054c3f087dd0bba27345ad424382ea0e2417d895103de090c853835f031e02a40a987df0fc21f6c3be85a5135e0fd42e1424392a2204440484ff135e170c1fd8a4284230e2402988ff0f2e0f2c17d88f517fe0c740ba91e3192e20dc1b0821121a1047e1c482fb06ba001c53a811f14f20e7c5c78ebd1e3a2f9c0cb83cb0792481c21787c100a623d45ff8837063a1e8486881bd037e42aa0cbc38905f6210c4208821106e0c741b090d10582065c054817104d9047e539835d023e155c13b411f94e60e2417d835d060a0c2c50e805311ea23cc47f828303222ffc55c8797192e0c7466e8ff523c60f2449f8243014e047c14b430b800e29d4123814714ed0c160038a7505a71c3495788fe850728c447a807714ee23fc3cb88f315722ffc1c4800714ea0bec35e82770aae0a0c1238dbd143a29c40c8829f1e4215848f18b9507910b1e40982ea850728c417d838911ea2ffc18e88ff0f2e23cc5b5883714f20e7c2ba83c9079643440ba87b30152430a13bca31000e29d416382830e1a23d4479807716d629dc78e827714f10b1e0038a7509de1c34518838905f61af447a88f311fe2ffc03b8b6b15721e5c64b831d14ee3c748158a7904ee287466e8ff523c60f2488a8243127e029c14bc0fb05d620643e64283800e29d41c48a1d06021af44a88a610e1a57d447a88f311fe2ffc55c8c7b0f2e325c18e8cdd23c60f2485081cb048624fc17584251026178c4bf8af684ef1db456b8297000e29d43b68a3107121c3447f879707920b6c332846a848f4a3c57f8296846323cc63d88fb11ba41c42438e21238108a6537802f150508061879360808f0ec41b6831102ce0e148f98285001100f60068a25008e27f401e85131fe63004089ca17005e287408988a30a7a236c2768a272082286c49e894f2b2e106435685af2a52180c30b8a232216262c56c864d0e8a26c43224113801a2dc4512403d805e287400689e5142e147401e800d144a1c4447f879711fa229c0178a1d127a044c51181bf19be14f40c040c18e0a1da432283750c8a190c68b81e5136a102c060850e830315042ad812d8abe028e47b83ce812f2e8435d40818b3630848198cbe808f025c50f80470d3a09042d486630c8a068c0c08a21142e00bc0518a1b20823fcc648889111fa0202051c047005e04b450e4047812e287c0178a1d0146025c50f8a23142e003451285a9048212d4100851313ca011c38788fb10ce406c22583f1083217642f0862b03d21ab4a0c820b278508060068a2504823fcc600802f2082286c50e800d129e565c20c86ad060a50620b1c78b0b2d028e335803c812f003451280a31446090438588f318f623f42dc802f143a285c31680971442258c50d91430a26279204bc02f0d5a16bc4d081a3012d04ee2d78cec825b00f4089c69d0eda57945e584430ec5028e0178a1d001a289438588f517fe00f43b695e512ea2852040cbdd001b0204514802f143a003401e40818102289c006cc5d1446044c09680a3001a393c1004081942e044c09680a31442) (q (ReplayFast.packedGroup 6 0x130c26784d10f061f1c8818a3d07120f2c18e81bf037a0352015c30509cd001e108802b14ee001c1eb8a6f0cd6510c02f800714ea02a451883d714de00ac53b866b0b52014c47a8bff0df20fec1c39377063603f40f484d70e8252d4770936e87f70f5c537802b21c629da1f6c46727090f5e1eb8a4287b31be474043d780be08440158a7700a623ec43388f517f2001c53a80a914621be44a8833914a657943bb866507ae0fc49a343d78422001c02f802b14ee254402988f517f202a451895e50eee1af447f87970dea171c2e181f72b9e404449743398dee1bd42a5854719260ff4071829d2aca07d43d4892f0f3a12d4b004211805629dc0548a3104220fb218ad0f71d021232108c749015200ac02f887b062a29bc02988f517f22ffc7c688ff0f2e1bd44a8821083f344240fc43158e9202a4518802b14ee017c9b3887b14e600ac53b866b00a623d45ff800714ea02a4518805f0df225443a2838726ee0c6c18e846702fa123414e82e7237e290a175c4a910e900ae0038a7512a20e7438685490a9e1534235802b0e66371402f839d0df2001c53a870d11ea2ffc18e80c711fa229c4798c7b11f62bcc37b86f514e22cc41758a61091212442cb81bf216627ba175ca710056017c0038a750e1a23ec57985d30842290a15bc689225500ae02f87350a9a153c0038a750e1a23ec46e87332552254401586850d3a32cc539818d11ee1b22015c00714ea1c3447f8797187a25442a6854f062a00ac27c87c50672152402f839d0df2001c53a870d11ea2ffc18e88ff0f2e23cc63d8ab90e664aa472e81b9037e1ac406a82b7127e42840538a6117c22b94175402b8e66371402f839d0df2001c53a870d11ea2ffc18e80c711fe1e5c4798c7b176a389472e86f7005632a453781bf13de42cc2758a610816438457b43398a9a153c2a487331b8a017c1ce86f9000e29d438688f517fe0c7406388ff0f2e23cc63d8e2512a21f042468ca9037e27bc06a90b32142298218ac00726ea29d2175d3bb14390b963588f9085a32fb443542538cc616a43228643200650a20dac5b7241104a63d682ff05c9017e02f800714ea04a453881b50b36014c4798b6b1d0a571427986b111fe1e5c47a8bf912a21544108d01103f3573c24641b580be014c4798b6b0e9e017c53781b50ac6014c4798b6b1d0a04a453895c509e61bac3e586b110261fac47f8797157223d45ff821114621a1c2d48dc7143a0be48e88ca515be478c10e82eb03f20f3c18f81bf221906d602988f316d61d4402f412980be014c4798b6b1d0a23fc3cb88fb10ce08445188951202230543a8874f14c2155c0da8a1d049e27bc0df8cdb079e0e64217848d02524fa46e3424f82120c247e6850f086a4fc47df834b1c6e04dc19c81611e1906d602f805311e62dac3a88557182a29845f388ff0f2e40447428ab911f6219c47a8bff12a20be41688ca523c61ac4072848d0253143c52184190fe102ae0558506824b2f9c1808125000a1e22075d60f10fd032e237840080bf29e40038a7512a202a4518824f14ee017c53881b5143a0be4065936714e6094c3858a5311e603ac09487e881d7001c53a870b11ea2ffc5fc8f8d11fa229c5fa88f3157223ec46e8a7914e206d450e82f9015228c42cc8f49062a496407583e302eb4d8c5c240eb94e206d450e82f9000e29d44a884eb2856031c1c3839b26a203744f781bf01d61e2c8e0859709221a62094c00714ea02a451881b5143a0be49b38a7312a2094c52986fb062a001c53a870b11ea2fe42e183f111f623740da8a1d05f223cc55c925917fe3e3447e88a717ea2544275942b018e0e1c1cd935101ba27bc0df812901d605d43c584870b2d0c5632685af0d5a13c456c42538e1a23d45fc8bff1ff63e3418a8c6f04a61eac4d743158e1a23d45ff8ffb17f23e3463782530df6131c4cd85c284a731bc5ff88950a8e16744ea80d3172d032e1278a77019619ac53740fd881a4d1a065ca79015228c41278a7700be29c40da8a6f0b4e1ab40b580630c8a0a1ca12849b239a496c07e8e94816716ac869405f849e29dc0038a75015228c453c895104a64d9c539870911ea23ec47988ff17fe237455c87971696017c1dc83bb076e40444e48a1d09060be465291d123c6039410e80b3019622544c98a6128020c4418a8c6314dd0c565fc85c307ae0fea065c5a10bca1bcc36384b3091902ce38488f3016603c43f4878b0bca470202fca79000e29d40548a31049e29dc129870911ea2fe44a883d916ae032c02f83990736339c33586710ce629bc2cd85c30b8a0fc418a889507ae0fec26684c7014a298452985b5056a2bac4e484eb050a32641c043fb8b3617140f785c30de611bc246405f8196001c53a80a914624d9c539870911f623745a588ff0f2e23cc63d895100be1bfc17e82ff05f228749dd83cd0aae298427b90290f59017e065800714ea1c2447a8bf920960fec22e8a53019a239c537866b00bd11760038a7521c650ac53783f11bf10fee0b693508197001c53a80a914624d9c539870911f623745a58af312a21a143598cb30d8e1b241fd818d0af212cc25688f707a61bc417b83090736412c50e80cb1cae1dfa1ecca79000e29d40548a31049e29dc9b38a7304a61c2447d88dd11fe1e5c4a8937708ce0f643428cb30d8e1b240c684ad2022) (ReplayFast.packedGroup 6 0x19c417a8cb50b0a020c03980dd097e1cac006841907c610cc02784e329a61d4438b892104ce31f473f81c6863f069c0d08ce5044e0b0a0e3ca6514c628145538de8823306843828c63063e0dfc08c84e3263e3ac40d08ce50e0a16bc0088edd0062069c08c8e4f087a139caa68ac118c6138c98f847b063e190411382851dc616140e384a703620f9a08cc1a119ca3b74018831f06fe069c00887050b5e534c320859918c6089c0038285001a1444027811918ba3b8caf29255120e020c65a87170e56099c3a8952b1242249417c884d114e13245d641198342339476e831f02320da66d580c4823314440d08ce5034e089c00380111dba00c413f80e5023206b43b480831aee115a191c4c92cea13ea18fc1a119ca1c142d780111dba02ec0d3827f010a01bc70c8c6306e6241c14281610012534c32086370b32089c003800d0062139c3a284eb00ae11ec0aa804f087a1c9c25385850ec61dbc38b82f5102e099c22384c90dc230a2113c28504fe0ec49d58009093a47cc5a4837b1db9069e0d08ce5034e089c14dcedd01760e12113c1a703421c0c188864b07ca138c28b820d21ca41ca0d3c4eb216e0b7a0d0c01103420ddc1bc81a71dba3ba405d8c63044e099616f84ea8413496c27541ab8106197c17c92fe83433ba4104801103563b742da8375034238c4113864b07d2117c8cf82190b1506860d58edd06d2082400383fb2bda3c640d095ed010600443958751124220b44108edd05ee0f4c006935121c609920d0c1a1188e145c0e2426582da062c5a980c72a822d04194853d063a099418f829b09f21df407a80e713d908661dd83b907cd06ae10483111e9206ac320838304320fec1c38f490b5e001c008800d18ba57b49bb808308ee1caca3c84eb1242031c410937c84330c447a481ab0c820e0c1fd937708ee4b720d5c209035657b416141ab86463d24188801104320fec1fe800903564f945608ab326a20dac32343fd859e252c567864687f7082416143239e9216bc1048011044e0eeca998c5d0587058c02b422799664ab2104cee9005e004410c85330a6e118c7a480310b5e0ec40088e4f0b0d00466ed8007002205ce29f8056802357b481e80108063145c8cb4021a292089a00cc7db09190046008816300ae0c241048edd0e0a00649a88745158217442754019802200c4288816300ae08246d283091dba10f4af287130e2e145c02785851e323174041937702e645640728021007e553400c830d001213ac342845508f6129a0b9cc5d17060b0a018c16300ae3694008800702e600c2104c309160200440b18057000e082426980318b0a00c2104c32302c6015c1008e6b281e0822100c5b704010c8e18481e30e090b761848edd1dd2043a0b1c53f000d0066003872b11f213d45318a05148222dc533401192060c8c6d2903d21f6006400840558d0e38d2008cc5d1bae001c00883b707f6020c0cc808707fa5122008cc5d00aa375c00383091dc6020c78c819902c60b746d7835107fa004216ec0551bae0c24105823b050a370c2cc82dd07fb1a1c09c4163800e066439584f50e9a03944908345069631f41a8820b2c56004469081388033375c19190fb207a0154184868502c608ec1fd801906950fee6eb8bcd000e0edc0418f190eaa248463e853b2ac5058e1d981628033006431e870487af021c0cc43a78b6a18dc042838286470c8c18495e515b21c5c0b943239b8e015481e8ee9064316d465642c3874e49547344055920657b402a8dd7033b14ec00341739b8e3ba42da810f2a7e36ca02ac05514ae240c62e8a59069e375c003830901061cac83586872bca1d344908923124e347c46e879702e63adc52a8a3f0eae333ca7b864d14a21d1408483872c7105ce8358c5d14b2295c34380070e561d3449288a70e2605ccac68d6b193a27aa0b9d06b18ba296452b8687000e1cac3a6892118fa2f34ab1414385f605344269666822b0094013832281db138c10a84ea806304543268745070e11cc19287072bda02a43958521207a0fec78c80ed033a1a1c346868f14f6291c53280310a82194c26481731416277420d8cd3028624820cec4730e561d344908d1f0a82067452289451482291c4d7859b0992100c42691a905fe1bca0cec72b0e9a248449188dd18fa0c9426a84b50d9a0b0c53d8a65033a0b842648d95225a050a161c74d1246237425a86cd0532249c3cb89211a3e20848b6894d14c63fdc170848d0b4a2fcc3f987c70442001417e81ef19b603541904115864a57b438380a90e56148481e83fb01da3c6408a8a411ab6299208ac3090e56132416181150d0e1a34347895914f6291c01885410a7a106c50581431146236c4c54143869e25641848c7d235213ec07289d7263a27cc85d851704be050a08ac72b0e9a248c46e86c7096a10745228a4709ea0d3c08a42c38e563a640b9c6870d1a256453d8a470a8214f425a8e7f111e31f446e88a30b2903b638380a90e5631742908a7d104a25745248aed157e2a1468883d714ce05cc89a84c91b7603b444582c3234a195c65f43fb86123b7496e8ee916e50f5e20c9449233e299a182c00f147103f664d90e921a102a60418a9480bf164429640538e1a23cc5b5802703de07d45af80532206010a029c8f316d6014c3f4859b22062a2a029c8ff0f2e23cc5b588f517fe)))) (q (q (ReplayFast.packedGroup 6 0x1a076cc5d00ae04640768011001e1444860816e81db317402b80ed0233012c83e40ed8022003c0768bb10ede05ba076c011001e317402b8077123e20ac3838119001a0f0c07680a8823300440078c5d00ae01dc3e8835125ba0fc472980e50256046450589f31fb2291a095ca0913e23f6452241198022003c5bb906f0ede3852085c6870ef503be077832501da28140178011021616a460f861f036e1764aa3925b093a1752085c32501da03bc502802f154e042cb2e876b270d042e008800f005e0844397830113da06fc0b180570ed61d0c1c383cb01fa210c295884c81db02340768e4f09a6306412640f99762144427392dd20d2393a077c241064a0044007808d01da299c7b18971070e4a42076c0110a2203b42d48c1f05c61c1427485df03ba379c05e40ed8a2202343138b29176609341aa408d802230ec3b7869d0216094c3b1851115ca0b3c16f84e280e716bc142806300ba56ea023c9ab0de100c607c90110156336c06a801fa49603ea008c011003e240a008c04709de00c462e801f1bae001c008800d0e8a57941c383a926ee1dac23380830e5601cc3a8874f0d0a0c4c2d7870506de4c02039c9270f2e248441688210a8214ec4a480f905f2478c58e831d205212a43e4910c808f00c462e801f1bae001c00880470e8a57941c3876b01061cac3a88415124e1e5c02a83c905d23fa202ac241000e06640068bcd01061cac3a8892118fa20b427d80f501ee1c1c3c889270f2e20846a2814523a201540e7893f0849011e00f8dd70aae3c646fe876b008e1d9202ac5e300e500c601895e4808f1acc10c40319dd22b3c55980690cd6007c6eb80110ed604641888031008e023c0768417056900c608c831105ee007c6eb80070ed6020c3958011156605b43358acf0c9a317434286310c6602346408139025654cc02a80310ae210643a689211a3e38d4077915714a904ae21a812a8273007c6eb876b02320c443188685000e020c395866b0e9e248463e812b083239fc0cc412b882e3182046c08d094a128c357803100e504667748acf15661c14034c703074d011e559816d0cd61934774801f008e0a141f3818d1e921dac62e8dd7002203b438282f700aa10d40344055800e020c2ae80070e5600343a889211246377441688dd1c6a03bc4a48a5514ae0a7c59080550f161b1a077c0070e56130c426902d027103b6041800700e601a420c83d680e7001c041872b15f9011e00f8dd7000e1dac041872b00222b3c77484791902192c22783e90e0a011c1c0814929722f3478c852d10963d2a023cdd7000e020c3958011008e022c0448afd00d349fc3014047800e020c39587ed0c1a2bf4018c5090a1e1454644401f9dd2007c018804701763d24273804f00d2059c039816119663c6427583f1000e020c39581a1062218f41be80110b5e1a7c2cc85010d0a003498d81ab2bca1c5c389874f13be43cc49082932a5637845028da11401007e0238edd0b6a0dec00f864907ca43c40238edd06f616d400f864907ca03b200fc01f15663ba4034807305860ec46d68aba813b00bc29f8210803f01cc318864d008e01a43428011001a473c00f8157000e145c659869f01063c64395874d124623741798ccf0829011e77480730342004409f80470c6618c41c082b3159e0274203840b00de1a0c103818916221a8436986d50da2139c11f871d1ca246b204ec4eb09c6062410a4047834201cc09f8edd008e03bc2758407013a01ba077c1a100e604fc023820d0a2e03bc13f8bbb00dd03be2da864907ca138a023c1a11dd203bc0c480470e8a0b0a077c1a100e604fc07783e509d503be0d08073027e16d47748649044e001c76e836f0e8a05ca034c07303420044774806901de021409f40ef8a22138c035840b07c652845ba406980d23ba403981a101de01bc70c8119025604fe1888d351e9104ae077806f080e4b7208cc0bb1dba16d422c8d2c81df01a47748511034209fc2718e1905360276381831107ca53ca034c51100e606843178633275a3d241c0801f1566199c28884e31c320f8c872850d0a1204ac2c99482803f01a400f40738022069c13f8119062201cc2888075013a01bc271840b07c652c45ba4075953e138a039c1a702320dec1b783110e0606846728227050a09fc00880750c862a7c569845907d2117c039806f07ce138c28b81170e8a015c0aa80ef0b0a06c40c384ea81df001c02b8727009e004400687630ede1c5c38982f5102e09c476a8447099203bc69f4075834e04641bd83110e0606846728227050a00440e383e7055a0f8c03a8ee3156616142758267030e045c0d8407582320c4415683e3034e0a140e383e706f61c0c0d08ce5044e09fc00884eb09c6145c21f8117041a04fc0d8806b0b0a01d43b180710d061c4c0fd42ad834e068467282270586046418881a70c7226f413f8c61080e01bc1f88285038e0f9c326837b0e0606846728227000e00440068c5d1dc6579465a80830b0a1cac1338117009e06c40c384e70e2e1c4c15692ed2a560cac3a889211bba31f42e18df90df65572133c5171749071e0e381190622099c1f184ea84cf069c31c811906220684672822718c2101c0b1805718ba3b8c2c284be838f069c31c811906f60c4438181a119ca089c003828504fe0044063831f18ba3b8caf2866b1566) (ReplayFast.packedGroup 6 0x264008800f0b060e2408f89f3037e04c431a8c052c29047e04680152176047c31340218132023400a802101da42ec0ae8351036e189a076c011001e518c420807700ae134c0284021811a14442d78ad917fa10d418c833f0a19006e04c801500222a1452c802100365484041401b811a0054017832f003637f44328056813303b404c812b02630234017821109a605ca095c0ed005e17ec04685e3013203b408f834f040d047e1a781090a2a2a747e6875d0e3d03b604c834f011a178c00a8011001e020c0db872d14b2012c3438007165e27ac0ae851504c6295204cc011001e05bc2f1812b011b0054008800f011a0bec04c804b179a03b4030813114a23cb451f8a570022003c02580070e5e1c1c2118d0f1b8a365c55b948b015103b60468011001e0264025800701da020c29d813a81db023404c804b01da047c2fd8ea6823f023404c804b000e0664008800f0712023404c804b000e1cbc5e682fb002a19740988a591292295c4f58ab714aa06fc0cd87010fce2134413879715c62bcc451831d0f7e2c8408f4131811a026414940ed8096001c29d804b000e00546978a5114ae27ac5018fcb147d026604680150022003c38380ed14b2294432e81310a3604ec88780a92b7e026459d4131802204c404c8814826302340768a510cba28fc4a4801514b235ac008800f0106000c0fd83671e3a321c4908923124a1a145bd8de111ba229c1458a5522162f4c0229015219615ca076c08d002a152402b814b06a205a404181a70c3208bc8878c8716f60a2c09880ed069210642fe84a3087224b46fa83d7000d05a62a481a100ad052e046851b221e15240a2c057002223c40d3413b94a205a44f5410b805e14ec10840ed869e18645ea40b188461324687408d81da02340108241064a0054008800f0e0e02c457683891492299c5e29449037e02dc054802f0422205c8f4819b0992258c3b58cf91116223c75384ab15e629f40e98080816f1cb47d340b18022003c17d80ed011a008400a80b12cba306405b80830eea420c0038f1b1e3a24844918ddd18fa347c46e8c4b0216258c5528a4482171a1c5208aa714c626046e99015029a052c2b940b7811a02c404c965c8163004400780ed011a042c017821101323a9c05880b713da2eb488b88aa816f1cbc17d84c9028a27a44a28a450276066c2a083890e8e166c3288653135e02dc44a8d0f09521bcc45f842b276e1bc20a2c4c90e5e12d44b18cf911221e3c2cd884e8277132439782fb13d2251452281bf033615041c4859b22d22134687846f108610ac0c140b1811a00842ab80b0821703b40468021002a004400780830e5a042c00381fd02762014133413b8022003c39689e92ca22902085c011001e020c39680150aba099c59789e881db0234010801501da2a12010d149009e0082076c011011a005405a804f00420e8c01988ab0f2e518a010c34f002a18640c98020816b0054008800f2cba452460c8959074629945238a7b096a026404187751e3a420c4918925000e237445380870a7a15045e9841f0ae502360468f6f034e026601781630421023604c865d011a051400a8011001e020c78e8fa51235026604680150022003c3838a65140a299c0858145015102360d3808d0c2200bc0088d8515b20eb440a8c5f0e263faa046c02f002216bc6c286ad15b20eb4301811b18bd005600a8615011a1dbc09d408d8022003c0b7808318ba015c2a48011001e1ca404680771082247c0e491151e3a30542ab8155212a1454220408d802a18540468021016a4bc2046c0830022317402b8add01d9005662e80570586023404180990b1e03b4288801481db055400881b1001d02660d3808d8586317402b8011001e1dbc04685110a2e0514978800d19760a6c0778423013102363b782c31bf61884076808d1ede0512161cc5d05950ab60178210853727cc8ff8a648527012c0ce42078e3e385428d41ed8096001c008800f01061574397853b13d629640df81ed040d099e3438335124224948b688a7175909360de86ca844f14ec55b42198a7a2cd210ac1bf0ea224844928927105a229c3cb92750b2e43dc3128cdb095a245a109c09d00ad083602b85490d29081e2cb853b2a6d07ee03080830022003c02b87750a923d9c7978a5483bb0cbc16441c7a152015a0dbc4d30a22182a0d8cf1d035701dc48f41a78022407a0d0c01111e1042e08590b0830f522c02b4099805e08442648011001e31743b78057013201dcab54145805e08440a283a31416291c4f981a1030e2a120d0c8b70b0629ea0a2c02f0022003c0a28a05148227b41c481a114ce4e1c1748fb90ed621143c9873e834300bc62e9386828b0514017821109920044007872f0a7e015c62e876b141a3cfc7cf8aa8830f31740b94145805e08440b9802f04221324008800f0e5e1dac0a28f9f205d051635e85590992258c25a888f19f223740df873f0c9a3baa095c02f0422051409581638ed605ca0a2c02f028a3712095c0ed025505163b58e1482573f7c608862680a303b40288a85025605145058011001e0e247dc863517ca27ca0a2c12b0022003c42188411042585403b815d042504ae0768a85141600440078707025602a409cc58328c20044858800e8257282c0068011001e03b454290b10022003c3968301107e17fc5b5804b2206)) (q (ReplayFast.packedGroup 6 0x27ea00dc70d01510056006848e8023003435e848e801f0c048e98ff4801b0084028801b001a1c1c01680a90096003c08e804500ae1524528914901de2992007c04b002a0144008800f00361c1c01680a9005e10541088389010627b466d81bf108e03f445385271759012e00d800d0022003c1c4804b104204544168707005a02a401782111c3619741ff84c919ba015403089f3043a25ea030c0550022003c00d800d009620b466e8707005a02a401782110992005402884150042386c0418061109a179c05a85b080c3197444640558e0e00b405480710041012e383802d015200840388707005a02a4008800f071200bc108801500a2006c20a853f00ae1dac12c8b9f1f6e1a140068843222a011426483c905c2020c41c90d1029e40ac70d948b009627c449a94630b36225445f8b2680971c1c01680a90022003c017821100a2006c29f805729161dac12c8b9f1f6e1a140068843222a0114264865d0042386c041965d0b62089c6dc8895064610ac3c889a6808b01444f680510022006c01782110042386c041876b2cba439cb5f873f148229445318aa70c9a46aa016c01b0022003c1c480511c360054041802d107224841b094791d7a09cc1b386851cb216bc08d864a805b006c0068011001e0e240288083009600b42ae8567008a27b466d8b1d01d90116028802d02aa015c3a48f190ad2159c2ae804b00360034008800f105a386c1c48821063a02ac7fa811d21061e248868a5113021f247fd95bc805b014400a804b14ce006c00680111c3620b4193800f1fea03940168389104238040f781f7063a02ac06381151bc200840418f1d1fa2249c58e83530f2e40ac8088c9b127e44343c581b30f9204f452089ab008a1132025c02d00360034008800f0712208470081ef105a386c18e80ab064e0454010824100a2197405b8ebf123e249c3cb90110096026426a8973099616747ad404b80360034008800f07123afc493879707920b6c64d81b3104238044168e1b064e19741058ff501ca07a418e80c70e9200840288353028209a428b861900960152016c02d0036003400a8011001e0e24010824100a2386c0418a6314fa51444aa8ebf09ca349c490891f124e03dc07a8c7d106e1e5c1b0893f03a22914212868722d900b6008800f00c23c74016892080c301443a48f1900fe036a016c01b001a004470d882d064e082c4108061001e0e24010805101063c747e88927011a1e5c016406180360034008800f0712008412080511c36020c383865d1d7e1394490891f124e1e4407b80f51a4e208441b8797041624fc1b083c903a20b6c046809900fe001c2648c7d00c1026675f89270f2e0e2449f892118fa139407a80f702761304030408d8c3e00440078353162e09a2041c011001e1c1c397872d0119008601081a680ff005400881fc80c325ec2124021805e08440b98051003602e4010801500a20044007801b005e105409c8a0a804300bc1088173003600342f18011001e00bc108872f002a014420a806109aa386c3b5948b04b21d0c5cf8387031a3edc3428f63140a0e3c504893909922fbc2cd8021112a390c07a88bf043a01fc58c40618106069c03085b08107051404e81a680c3004400781a7005e084439780510e9235bc2f18061291614ec7f840618426069a028c011001e0144041816e80a3018402880990bc6012c650820c8107018402880990bc604640c340618132178c00d801500c203e43b5808304a2189c1aa85151651020e07c80610106004400d800f00a202642f1804b000e0054383817881f3014404c85e30595020e3b5922080c3004400780510132178c02580070e5e006c0068e1b002a020c0f6855d00c21d443438921123e37744168d1f106e25b411385ed109a17ac8319057084230ac463409980a2089404c81a7005e08440b1961881330044007801b001a386c02880710106026402b898d002a356407c8ca122261cb41c4853b0256248448f8927104220dc6378797063a3fec8f190d106c2033415c412b8a760044007872d1d7a3c745f3811f832e164464d40f98e5a252451f81c913d60e2442381bf042a2cbc58e88a7213e03b60cb8ebc8133006c00680830022003c396805109de386c2a4839d129201dc1c8882b1082247c93c803080a313bc00d800d002a01442f180ef0132134c3ba80f881330044007801b001a014427785e301de05ba028c5110132047c02883af01d9047e04c851100362cec308811f000e14fc02b81ff1815047e00a802f04fa1dd204cc0110036386c00783890132047c0958051141226b400d800d0022003c383881d10422dac55c8913078624ec0e380a88257006c0068011001e144470d870709a6015c3948077204a0274054411f8036003400a8011023e003a04cc01b001a0054008800f0482014404c811f95da38640df80c71d41026600d800d0022003c38390b11086210441f882d00ee2dac02b83c3215202a2010c59b07121cbc6528233105606f45ff889512da13444b9401b803613540108292811b001c01780a88043023400d84d5004238a40ce4021811a008400385af046e3ab421a938f02222e8a010c53b0037023400a8011001e026400d802114ae0bec1c48413056227aca868a03147e35ac4218845100220846f088dd03aa169c63f4021811a00840ee80210036) (q (ReplayFast.packedGroup 6 0x2fcc74387ad03de075a016c00d06120d2c04d8779005a08ea041c00d010601542ab8017000e1c9c01d8a9303c24aa437b8311254e2b94535870911e631ec27d80b901ca289c06283b71b5502e6003872714d6078418886f709f633ec07289f9018a03646e2408380aa005c023803b03c24aa405c85b50176020c2c08ae5050a191c06dc2091b89020e0068017000e1c9c54981e10076011c05c85b500aa29ac04185570dee340205cc645052e190a041c0550352161c006803b002e078418880e5000e1c9c5358055008e2a4c954808f0906127424b816b0c8e2a241bc87630e1202e40418a26817300341a2834b04762c2c12d86ed0ef1020e003872711e631ec4a784291572259437c88ca80ab003400b80070e4e011c54981e125524eec51380b90b5e1da454483b90776002438588f3157231ec02a83790c8e126c04180db14d501560068017000e1c9c95481e12776289c05c876915261be40288a810b5e2a2438588f315720ca407288f517fe2dfc030821f043a0ee41dd8009090616d438180470076259437b80c5018e01541c1827f0c8203a453594eb01ee036435886eb0742377a074c0c70e4e1bdc287850b092a3be452e8ac109c2120205cc017255202e43b440db800e1c9c4b286f9064e0ca410e821f01ee09dc4a740b9801a005c023864303c2191414292a90776002422a845f05ae001c39393bb144e2a4c24d837500760a5c37c808314d602dc4798ab906522b8407289f901ae031205bc00d000e1c9c5ef40838df2143c0728d7c80a3005c02385a903c219147cb801725521da400b81e1008e16a432282850c864aa424e8ae50b0e496c1dd85df0bb2026430e8932808f003400b92a9008e198c0f0808300a102d6755942480a3005c003872714d64aa40f080470cc614bc05a803b22f60034003872715261c2c4798c7b123a5092023c01703c24aa40238051016b0edc04c4051802e001c393864d008e289c02892a901330034639408d801a539a028c00d002e001c3938a9311062a040f092a9252e1be437a83b907760024241870b19c6018447d88f30396237455c92590652023453580f700a201f434c87fb1cbe088a046c00d03c24aa4041c779217d01460068a9312ca293437c870f11ea23cc5fc8ab91bf20fcc4654047801a005c00387270c9a2a4c0f092a90dea011c1928309076e4eec03f80451a1200b4384834d11e60d1463d80e500a101fe00688e91525011e0068017000e1c9c54992a9144e011c2d7807f1422012c8f3407f801a005c00387270c9a2a4c37a824111d1011e00b80070e4e011c54040718d2e17cc46a4051a4de29aa023c00d002e001c3938a931512289c333816d0c9a00ec4b281e125521be437a80510e16018447a88fb11e623fc10f821d17f22bcc55c8c7b0f2e17142e1832921ba039403883b907760024241807f14d603dc07a804680ff05b44b294010622029404280c513362b0452e4071802e0784954807106821da43718e6f15c901c6003872714d6354483b89650dee1bd45358b31077d018637c8abc80a3003400b80070e4e289c549804b8df20fd201dc00d002e001c39381e1255202fc5138a93162a007414385b708f2126c0da86f9007614bc1fa8b848077003400b81e1000e1c9c549864d0df21bd4540870b11ea23cc5fc8ab90b8a0c9c0f4820b0401005e017887d0076059400b831102ce0a1c2db804b0c96370c0da8acb08c21b6c1e2404b801a00bc43e803b02ca1a7c0258725091d012e01d802f10fa005c0b3831102ca057c025856d00c1012e01d802f10fa059434f804b002e059c2db831102be148402880610c9a18c429893df094a1dc48c88a8903d24e6a030c5b72bfa48cc0378009192a3bf2025c00d01521c945494017801a00bc00b887d0076057c1b68667091d005e290802f10fa00ec025805108c616d400e816502be1bd43928abb06da1934333888300ae23d447d8bf915e6170c1f883ef1de2106400b8c27050a56ec5444057801a2f7a028ca810e4a08a201dcbd9005e21f41888ae7005e21f402880570e4a02a41c3807f00e200ec9a0806080ff00bc43e805100ae3ac41888abb23e601fc1868009035e06b412b407f801a00bc3928311007601fc0378189018a0394652883311fe52f203fc00d007647cc017872501520c4429086f904fe472415582af056619148cd87ed0b5e30d45458f2105463104134826b018e0d6409780c480af0144017887d0622015c186807100fe03140c48dab12620dac1da81f280ff00bc43e805100e20c3401f911080e32c545a884610db5015e0068a93070e289c02a80570b9a0186017887d16a216dca408be90a65015e0068a93005e21f418880c501ca35fa02ac00d15260e1c37c913080a300bc43e831100a218fc1c282d50a65014629a802f10fa173c5a4404b82ca057c23185b50ada484caa4806f08a60022022c28507660bba016c00d15261af44fc8a6b12ca00bc10884c90cde354438688f311fa23fc2a0853d18f6229c3cb856f09f6388c4a7859701d210640168a89192210a417584b7195221cc35886f30b46086c13a82fd0f6100b63518fb08043003429f8a92802327ec289801114523f4c69e81091b8e12841f591970612078c36d834a80232a5c0088a9113f60be400d88f517fe008406380dd063a19f46734021a166) (ReplayFast.packedGroup 6 0x212c5e08c7b0a5a48a4016853d0a820654843801902a101ce08d860280bb00e40b5869d0b5e1914787803f005e01cc4dc806d239a2cdc30b805d010501ce00685af1e1e00fc01791e70076017601782110a7e014651d8a811e6a284201cc02f0cd200e402888150dbe017445689b916210146006802f042200fc787803900a200ec29f801714762a045358a890992166c9914051801a00e43338f0f007e00bc0398095007604740b6802f0422026c29f896514762a0451380b700a21c2426a84d1099e23d41808bff071225ca05bca3b14ba130c028409b805e0424382815b1b8a144c06e8f14812b003401c864d1e1e02745498a3b0e1a23d447f8bb50f2e4c9ca7d40738cce3c3c01785b70b6a01cc34e8637007e3c3c01782651b8901ce5608dc4807300bc108853f007101a62d78072807300e41a086df0d3a199c04a8aeb00ae05b43268f0f007e00bc5408a2700d2026c0398a888137259400b802f0422026638588f517f2166c2e282f903de07dc44a87b70a7a13e2034c00d00720d04371869d0cce025402b864d1e1e00fc2cc87030b6e16d42d7863700d202141c2818926365a5c47480c52c1e55b201cc0570cce3c3c00b802f042200e438185b70b6a16bc31b8085070a0edc574853f09061c344b28a6b144e2a2417c8430807300e402b8f0f005e084404c853f1e1e40fc54440998a7e00da01cc0571e1e1a74017821122f60264301841900722ba43b48557180239f49c440398d3a00bc8bd809900ba2c54301841900ae199c7878211132a0c440428dc5270e2b0406280e5007100de01b8a6a81331a7430b86df1ad21d846ab8763035e127458a890080af0034787805680e701cc5a38008812b4eec1e6810115c9014600b8a89144e0bb454040478b3a167c4c7403f8d3a16a43318643008e01448018095007e50a43b680990e1223cc63d802f04224e1c2648878813300bc108853f1aa1011e2d4869d0cc6190c017881f0eda0264023808f24b63f2422840478d3a198c01f85a90c86011c0178ae50ed2026c92d940881371a743b48663007e16a432180470936527c69e94b52811011e57581b5050a002457280468133198c34e85a90c8600fc01780990ed259c404d83b707760de41b58009038a117c24d84550a1e0b5c97b818a81371a7404c87692ce2198c2d48643007e076c2ef9017018252d204cc6630d3a16a440f8643007e00bc5728581058a496c80186ed0c3a262204ac5a90d3a198c3219003010600fc331869d0eda50a2041c00d00af00bc01d405183ce183c08d404788be126cb07850e807f198c3f7403b9e262a4a016c02f0422155c5728f2314d5005e00686f5002e001c95481e10e4e2a4c016868519661ab41dd8a8900760c240418979069500ee0068051002e001c393803f255200b435681e119660eec023803b150214bc54986b30dee015c1f8925b08161024a798ddf00de55940ab89f90e1e070447a8b7f09be031c0c54057801a014400b80070e4e2a4c01f92a9005a1ab40f08a8900ae32cc1dd80470d6a1a1437a870b11f62bcc2f5841907de4ef431f81a50701015e0068017000e1c9c549870f002e001c39392a9005a1ab454486850dea23ec579903f0bd501460068017000e1c9c1c392a9005a1ad401f801d0d5a08fc5138a8915261a7465986850dea49548f08e0916d228440f48419207e55b408393bc807f005c954802d03c232cc1dd831100a22d441b4801703c24aa40168cb3077601445a8804701fe043401f811680a3005c0f08311255200b465981a502c2003400b92a9005a1acc0f080070e4e1ab465983bb008e00ec540852f1382496c5ab83871526177c0f481d906960912023c5b70b6a058409f403b801a005c0038727255200b43568a891526078465983bb0d0a1bd4023803b06120144513403b802e0784954802d19660eec5ab809500ae00ea04ac3110129011e0068047002e4aa401686ad000e1c9c5448a9303c232cc1dd86850dea01465b482a7002e001c39392a9005a1ab4544859314d610a40284083801a005c954802d03c232cc1dd81ad054d011e00b80070e4e07845138309008d015e00b92a9005a001c39386ad0b721a1420c88ef15e623ec02b405587162c9a028c00d002e001c3938a6b255200b43568a8915261a144b286f70dea155c3848db916ce23cc21583bf0f31011e00b80070e4e4aa401686ad1512078465983bb144e011c00680172552001c3938a27070e00b43568a8915261a744418cb3031a1a144b286f70dea041408889f914d602dc5b388f511f623cc47f8bf915e631ec3cb8b310f7e1ac403e87fb24563e6c11081bb135e467201dc017255200b40f08cb307761ad41bf81a5277a005c0038727255200b43568a89207e00ea023c00d0d0a0e7c549403b801a005c00387270b724aa401686ad15261a145a288ee805b003400b80070e4e2a4c384800d11ea2ffc02a80172552078402380830b6a19141428ae50c8612742c383bb07d2001c3938051150200ec37c8405005a2a243018b8501323a4c1c387790c2e566c18d4099861208e430b8098805b015402380172552078404185b50c8a0a1457284050aae1bdc003872714d623cc63d84fb129e2ae447d8af311ea190c24e858707760634657827307a60144540803b12ca1be437a85e3166200b451380f5077e))))) (q (q (q (ReplayFast.packedGroup 6 0x20f40da826719d63a0c06c84ea85931c344798b6b22060622133c5b508b2190a0c4c195000e05b613381650d3d021e16180b7002a1d0c39f864d156605b415d8189030a1cac2758e83196a0b2405c8083012a01a41828f1d010e248c49288dd114e14f44c542c997ae0052161c0b72bc90aee0c4818509d63a0c00342b99d064c7c32442b59fd6069a159c2ad0ab2250451b81d914550ac6255855b0b2d0aae5b185ca854f0d0c70b42a38ab2157453642a1948a29f43c78c5085372e04275407382d61ab403942978d3e4caa149c59b0d122d6a148c5df03d23e12145c0ab01a90a1e2af86f084fb23fc3cb9011018509de2af808084eb01bc27381890e8909ae813850884d31664074864484cf057c1328ef702cd09960cb85b50c850166349821f00b1098e2d98da684c3169c6c7425d850a1ad4322425b9cae096c2d0877c84b7395c2f685eb043e267a032c68f00c909362d786af04990966321819500dd095e10682110451095606c80c4831701a40988b6d0b2d035e0af89910316035c0cb800684a31c2c5b08cce849b066c321424782be0692122c195034d08fe37989ae8467057c003422982ce0692113c557034904e60ad8139213108960ad810f0c762b9428742218bbe371c3a28b0709d502c60988083016201a210dcd3d2a6a3f4a10ac2bb0dda09546e540fd837e445407e88470a4e4fb2109c0bb0132085c6898098842316b4581420d8b56102c2ec42098a7a22ca103c387073a1d14045420182ce03120ffce8517ce1bc20fec0b90de204ac25481ef20f507ee0ce8199001107e6485897500ae053c05d405380a61d420f9c1a72a0a001a0f6d37d0131079e04c855d0172358c00090110f6e13e20f1c1bd0372278a0f0c1bf13e905a60b489f8838f14f40e341db8e2223ec46e91bf199e0b8434c41d98e2223f44538c51037212d488482ad0a7a23fc3cb88f318f623ec46e894f083e07464c58f0112ed072e0bb81ca838312d462881c1221206e40e841d78d161a244e686b110aa032c6fc86530d7e07e20eac42d10ba217c3bf93b70be5074635881cb935e33320e4c52318a101063b6824700822b920e2c4b50d8e1b340e284210382157c23981c78a8223da0e2c4b50d9a0b8414c8df108961114897941d18a2157c2ad85410045070625a85970a7a09320ddc8f30b4231ec59288d0836f1b2423686cc8363066c0d3400185fa00020d6c5210b1506a62908464800f14dc00341a78a62001a0d2c533000d059e0b3800683432a8c003415f82be001a0b2c165000d06762bd80068337118400341998aee001a0cbc463000d065622d800683271ccc00b8aac808f1bf4023400180021b720c3c6fd1591060e37a910682f34b1c4e3417381ee09da0b4ce450115058e384805c82c3187463840d3804a034a0aec7bd13ad05663958cd282af16d415a414f869a053a0aacc4f0171010e00c8042829f04240a74145a61e0cc40a2414f845e4ec41a4870302b610d49f582d50a1d052e387842311e631ec8a590a50d221a4c148414582120d341a341418b5616b408740af9c360c1404c872d1e3a0e246688d27123e249c41b8797020a0d8480883c9015e0a340e882b8827f005c54781590115014e1c49522801b0034029413b801a137209cc00d06bd04c60068b38825f0034130412b801a20ea021c00d0085046e0068370823300341534117801a57aa088c00d05b1043600695a6820f0034a424105801a52b2080c00d1cf503fe00694b681f3003445440ef801a0972076c00d212103a60068c8a81b700341ad40bb801a283a05cc00d12c102de0068776813700341ac4099801a289204ac00d1519023e0068772811700345494089801a1de2041c00d149501b6006851c80d30034534405d801a296a02bc00d13ed00fe006862a807700345434039801a188a01bc00d14fd00be006862c805b00343d14019801a00bc787803b005e08447878019005a159404e903f006d00b601c802d00ae0064787803f005e084435e809d002e25945408a89144e166c17c870b11ea23fc5fc8bff112a25b43cb932f00ba0e6c04c853d125d017626884c3008b0be41e581bd037e25ca01cc05700323c3c01f8017005e084404e896514762a0454482fb0712166c825870b11ea23fc5ff8837112a25b43cb8c97098613440f786f30f820d8c1e581bf22ed00b6016869d27760114572402d80723c3c34e802f005a023c045951d00ba0a1432286470e0616d495380bb01b50146006805080bb00340178211007e3c3c29f805180a22a4a016c00d003200fc314869d005a017401c802f00d2473403684751efd01a634e801900724cf4321405d801a006401c803f0d3a126c24a86290c8e1bb415086a8805b1a745728769007200b403481b515d62ba4287805d0b6a541caa6960f038a020c32384a706d609fc25c94a88107017438180390d3a124c32086ed24fa1aa202ec0390d3a190ca97805c80d31a74572876900d202241e040698d3a1da400c850f066e0cf438285b70641017624986a8805b006401f800d0c51006601c869d005e01740da806300322bac5728eab00d24eec4348b8480330034787802f00761a7402e803902d645bc5c28063036a16bc039861704724eec105835d089e3c3c00b803f005e084404e8965150229ac6a88a110e12132447a88fb11e6) (ReplayFast.packedGroup 6 0x78c0e48525154100ce38588ff0f2e23f4453803313e6157c2ad81bf0c4a14f42a089dc80e31c2c47e88a717ea23cc55c88fb15e623d45ff8bf9144607844fa8a8505f20a7c158853d0b364cbc058855f03be01c2067ca4514fa25543c782a10562157c06740e9a07a0154006936715b21ab41888aeb086a43b4101802f045a2b9439185131b99032e38688f517fe2fe47c6884b05f222544b6853d0a8214a429584f90432215c0f780cb16c9037617c81bf0a82165c93a878a819f071c1e740878e1a23cc63d84f7085223fc3cb88fd114e23d45fc81d70372316a036c70d11f62bcc47a82f912da2a8426881d5054d01560069367055a1d2426a80550172020c01b8069012a04c425a84c9010e00ec8bd806d0dea2b6481e831101320f4c06785970316437c45188a5115603d407b8ddd104231f446e8797010213dc312841f02561a6414c8000819f16bc3568d31207a026456c83111dd201a49b381b3037e015c5d280cf22de0f8c321890909d5033e2d786ad170a03bc301820b0472097c76c80e5027a138406e824b07dd021e26484b512c6108c2cd8cf9111636e429e8bf90d161a2459081e280db04c481e82ad00d213249b38095006e02e404c82f900da228c45288ab105a31f48d488dd0f2e4a8479184f7225a03d420f86f3025639b40e5406d85f20ab49b38095096a00dc05c853d2216165c0dc806d083e03a4417882d11ba210c0e8406d899212d473e8d0f111e23744338445089616ec4c18ccc80ab033c00693670e1623d45ff806d0df22d0404380cf001a4d9c38588f517fe01b437c8b41055a1bd447e88a711e62ae447d886711ba494402a8a4114ce2eb429e84b518a204742a081b909f212a43cf80f3022629944e681c4822740f40748a1a81e7111422583f1009213ac063828081d310640ba40558e1623d45ff925111fa229c4798c7b157223ec5798bf926ce0ab426a8733129e49bc2a0841901ca03a40ec80f3148e10a402a8a1706120edc1a58d85068a43ec105823b17e60d340eb856f13d1015695080f503ae0152079d03d170a4d8c50b40e994925124896853d207a24bc5118243131d033e006806d0a4a0ab2040c651198501b6006936700da02044aa8087948a298c0ec8a7c810300349b3870b11ea01b447e88a711f62bcc43388dd17fe2fe41568081189a021c18487050b32033c5208a6714ca14f46288f8d0526071434581e2819f1c2c4798c7b11ea0ab426a84c9129e49bc2a091a5112a512417f81d9148e15ac214823f01e5021e38588fd114e23cc55c88fb15e623d45ff8bf9055a021c5208a671436299429e8c511f1a0be4149829f03c5021e38588f318f60ab4264894f2b2e512417c8aa10b3607645234081a07a00348bd806d02aa1c2c47e88a711e631ec55c9367055a13540408a4114ce286c29e8c5104fa0e1c1e387450c9a46fa040c2ad129e10645c28ee9041608e48e8811280db00349b3870b11fa229c47d886711ba23d45ff8bf911fe0d741568557178a15642af855b129a29045318f8d00da2a9c53281c50d0a273434593bb10161bac7f9827905f225b444a84d10f6e0d0c0f787b880db155c81e8ff30e1623cc55c91d10416396c2d78f49170a10cc5744067aafa1cb42ab957d072e069200fcfe70037579405b86650e8a06249bb400d80ce021c00f80a91f6a28f454180150712006c47a88fd20962ffc4538c9724a201b4397800c80db25a426a8733026e01b44fd8557037e033c02d401f810e019c07481f3006e020c26a84ef003e0c14192855d05f61cac26a8bdb165e004c0b780571242249c2898a9d029e208468f8797083200ec8f1853d2056166c68880010101007e2ae830507121cac3a8809905962cbc490892719a220b42a08797014e0a2c815801e83e73f9c07441e7a1f6092438240e9810e019c26a873300da155c09b80e900ae02e401b8305037e0e2488a8843108e20844538c9f1c0207dc02d40e980ce021c09b870d11fe1e5c0748deb145503a603380870e1a23fc3cb88f316d601b42ab81371e3a03a44f34137a1663f2474181f281d306fc6048a370cca4aaa043c0670e66021c0548011002a1c3447f87970cca154a038c5570abe143c20c85eb206601c2058c31504da0ca2043c08700ce02c409b80e91b8e40f42da821a81d3019c04380b1006e04dc289811d2bca02dc33283ed0132440c493879720220be4490882123c602e439584d503ce12340748831036a01d40524137abca02dc33280572206249c3cb820719b502c6043872b0e1a23cc5b580b10ea104d6245821881631574043c06700da06740fd95e5050a02dc14b8665032a4e1202dd0f700b501b615a81a5034e144c872960280cf021c058806d026a02a47da8a3d15061c341c4872f11ea0034033413580da02c4043872b0cca04d40348037060a04c417d83891e3a4bfc48f8d9904d104d67f3806d8162021c63486650e8a0e1c70f82bb0756303415282af057213ac27180c703e601b40cb8135026e03642db8acd0dae09c40b78ef51f0a0c12058c0870cca1d141c39377075206241648083015201a401b872b059e031c27583f11d0620f401d89630b3602c444583172b510b3e03484c90e56020c165830915b2320c01d42cb83da3c9c40e42c983121c344798c7b0592293c53682a312c61324545869b207a)) (q (ReplayFast.packedGroup 6 0x34156800b00560c1403580ad007502c6397814d21a102b65ff8389006e0bec18d81ef012a2fe459088370b360bec39780b912da2254022c53d016100e601d859b07120bec39780b900d2132444a87e7108222fc571902b22ea1504590878b007219444d784a90d6227342158c248073166c44a88d9117e12140e386ce801f002c035803b001a00ac1828389006e0ab426a8099015a025400780691bce00e441588411fea336c072805710fe144c636843a80730c142cd838905f61cbc41b8044801f00ec04c830505f600e42cd83890e5e02e42649319025e390c44a800f028620fc40e821d117e05cc07a9011063a309406a87c3139902b63b687431c3e336470593c1025a13aa035c00d0056002c01b80ad0ffe20ac420888b01e616642cf859d00321ab404a806b03ba361408281f501dd041609880690bc60ab407c8b85083239f2035c3050712006404a91750bc602e404c8de71f363374154806b014903ce00680190016003401580ad0ffe00dc04a810503ba1ab42d78d85025603cc05d80efa43a082c07740f3845e03ca095c5e303ea04aa082c00b001a00ac18280ad108220ac1c482fb055a1cbc7cd8c9b19b60f2480881b300ae0b8440a86ad0b5e04d440e8835020a0d840a482730c8a4634980413580ae178c17d803709aa0c7418d80c703de42cc04c872f00d21324721828b04461fe43e3412da63e36c2095c0f901e7077435685af1b0a03be0f38b84815b0034005803700560c1417d838917fe0c6c0f781f7106e0ab439780b9020a02b42ce8208815b20dc006800b00560c141c482ad0e5e0bec022cc370209002e015800d055a1ccc02280ad146629ec39782fb0712006453e870b209623d447d88f311fe2ffc41b896d11ba2bcc55c8c7b0f2e325c81580ef01e643742cc8c97018e0e244aa82ad02561c140ad800b232a27c428981091e29002e0e7841100161dfc17488cd139a1b240db86608257298c2ac90a121621042079d02b07120bec397895526461efc268812b0f6e03cc375829d056d04ae39781cd0a560d92079c6f31f3619ea077ca3317fe325c17d8a1f01d7033c8f180ab030d033e17d872f106e225429590d081630bec3db88b3072613e2056c045001a0ab438588f517f22ffc41b8c4d01621cbc17d8389015a49442cf80ea81630034156802b008a006438588f517f2313447e88a711f62bcc43388dd17fe28d451b8f8d145602062cd81c50d160202056c38905f60ab426a8bff112a325c18e84d1099e07bc3c187c7015a0b4a040c4b501020a4c02740ad837a02b2022c02b001a0ab42f1804512aa28cc39782fb071202c40ee8a630e1a13242ac88f511e62ffc44a8c7b192e0c740e7894f21420f7c3c287e481630034022802b14660e2415684d5143e2554386853d04f90116006802b008a077438688f517fe36142d786ad055a02c42648ad903ce28bc44285c881630774156870d11ea23ec4798bf917fe20dc5e08c7b168602c47c680cf0e5e0bec1c48307112a03ae2ce872f01d5033e35682ad145e253c20c8ad9170a22141058e0c816300641568a3714ce25d44a78a0d08324fda022c02b001a379c0678ad900d602f415684cf0992134437d86f71c3600642f180450e1623d447988fd11fe2fe45ff88371572229c3cb8b4324a202c4859812b071214ac1b140b1968628bc50d8389192e25d466e81ef0161011626a80450e11033e015800d1bce16bc00c85e3055a1d2426a80cf0e0a01ac05280bd21661c2c47a8bff168623fc3cb88fd114e2fe470d925101e603bc37a872f025728ac4f38081022712d40df8625056200ca077c70b11ea2ffc9288b43106e469444a859d10621e0c3f080ef11ea2ffc9288b4310962854515811303220c7496281db04de09442ad813482270e6c29e848c81e723d470d8a37008a1cbc5a740e98b3a0aa2067c02b001a386c00c82ad01d21cbc067406b95b216bc35682ad03ca3524980864b00d6126c0d440e98e1a23d444a859d234a2ffc928883702aa0ab407480ef871203ae104836281d30064067c2b3145d02c649f82a8808b23d45ff8b4311fe1e5c51b8a230712011204dc2f9007205cc6c8926e80ab15640ec402b801a015477480e90056144c6018fc900e2310c1f18581165501c628980eb0a12164c54f404f83c600ca01cc38b15ea0a7a015c00d26ce01540748039005600ec7748095010612d401b80b9055a013c02b8071013606fc05888b1117222ec59288a70f2e0a4c2a085970a7a04b2058c099006e00ec2cd8081164202c432680cf1146200407780bb042e4db2077d0f326361d12067c1bf096a02e41588033040e087c1708928816300ec2cd8d390b8a36d405d40338a82165c2548286805700cc00693670e1623fc3cb88fd114e0154156802b019d00ce02a80330057144c774802a8067003402a803300e30edc6e383091dd20b7476e8f790696036c115822515ca147c9dd4033801a4d9c38588f517f203a462688ff0f2e23f445388f3157223ec5798bff00aa0ab40198a49142e27a45238f8d037e14f41c5818101b900ce38588f517f2313447e88a711f62bcc43388dd055a1d240388033007a28844f28def038a0a4c0df914308321a2c0e081c90a4a074c13b40338e1623d45ff8bf91f1a23f445388fb15e6237417c80330b360a4c1c580810382) (q (ReplayFast.packedGroup 6 0x23f447f88dd114e1e5c51f8d6b00662f4c32986510d8215cc0f1940c806723f445388fb10ce2374347868d0d0a252425a9421199a2f4c50182e700ca08bc0a788971d4627ac20c81bf20ce00cc2aa817f1091038e00580150d1e1a344a485e30e1623d447d88f311fa23fc5fc88dd1572229c3cb8a3f1ad62f4c35881cb0d82090c347868d096a50845e9807d0ff60be41118326801f16bc52887090ac623ec47e8f1d11ba229c516800f147d03660f18596801f1a1469885630d1e1a344a48c09038206cc0df801113d60ea406b400d971e002c52c8a7d002a1ccc006870d11ea23ec5fc886712ba1d3c19c8a48801b002c52c86850e1a23d4006853b1492003c32680d584ca08da007cb7f17f229f46499043033e167c2ce854703ee034a006c00b14b21c3447f879711e62ae447d886711ea1a1453e895d0b5e1ccc511800f0416183420c8a49228a003425793290a9624ba007d1d1144500365fc868514fa2574649800d0dea2dfc5fc819f192602ac37d86fd0f4e1fd400740cf8a96151c24640c197f22ffc7c691611d0a497c3c640bd85f60e248c18c96816b2dac55c8159016748ec461407b87920e2450a4075969a28b2038c6170a05019e1e790b50795015626080b9013232948e8820f1ac603d4074403d8de221bc375859b09822fe48d28895025201ac1fb846907c100e65018e63243900ae3d08ebc803f2fe45bf88952ae22c8a009c57501ee3412008cab304b1003e193889500f63a94120802e801b0af474381770dfa29f4524895d01c635d4ae790dd125d002e005866b0b521c140088039001a003c156800b2b5a025400f83050e5e004c2898de70b521c14015866b21c642cc70f80d904ea14e44da949480730034005800f2b5a025400f802b007616a43358083055a01a409884c91922223c43390e31b420fc414d402b855a0c1439785a90cd61ab4039864503ba342c0f28de7002602f4859401f8b5219ac00f802b1e92102c0ab84bd11da438c22c9376805700ec0418095055a01a409884c91922222c4478bff10ce081c6d083f10bbe07a4af1401f8b520974356807315d606d40ee80b48027020c25a80fd00ad003e00680a9001619ac7cf85a9016e007c18282fb07121cb40078013123e20dc1b082730c92191470886d7041a176420681a8801f003400f830507120bec0058f9f016e16a433580a9001e438c70f829b081600ac01c8bfd017600ec3968111042620ac3428837273900e62d4866b0c3a058426b82110342551c0d2900321ae07ea015c0a9060a1cb41c48069182a2484410816f0c3a2c5c26b401f80163e7c05b85a90cd60034054802b0076006c6e3809905f2319405d861d0bb210346ea401182b6102c110400d80220034005866b0b5201d401c870b11ea23cc47f8bff15721e5c5c6801f0e0a01541c4904b0d76102c206815b007a14e428f8e9a807b2ffc64b82ad007a144c0559463019e478c0c340558b521c1438588f517fe2d0c47e88a711f6219c46e866b055a28d451581c50d0a191432180c103ca26d42ab8c51037e4d1c03889e6803f1c2c47a8bff168623fc3cb88f318f620dc00c82ad00ce0e243978c97016245d482581e909ae1d0401f83f10482007c5238a410ab213244a790a100aa225200fc70b11fe1e5c47d8867055a12d400f844d088a299421080d503d5019e87a8a348073002c335800d1b8200e41c48b910b5220dc03340738b521ab4322816b00e645bc3098b851266068c059815b0bf100e6006801100ea3704005866b128228ac385801f007228ba056c49b284901d600585a90cd6003400c8011055a28dc17d83890e1a23d447988ff17fe20dc55c8797063a0c6c0f480b300ce2a14382815b01d6288a033c2ad0e5e1ab49ce40558b461eb201cc8ff0f2e23d45ff800b0b4e00443a2838706360c740f480c70bb642cc30989d905d227fa00fc0550559004600585a90cd61d141c39377081a13ac0638290801b0044005800d003e3f9c51e94df0c3a1c3c47a8bff0529007e008800b001a1c3447a801f17fe28f4a6f8c970c3a3bb200fc0390022002c00686750e8a0e1c00f8e1f0e7e23cc47f8b6b15721e5c03380750aae06740fd81991e3a1a7cb3884bb2a3a16a43228265058a09ec16686ed04ea1874289810113fe39dc70d8ade80eb069462b81a680cf23cc5b588f5106e28d439690d11e3a0524113401f8e1a23d447d88f311fe2ffc41b8af316d62ae463d87971686019c8148f1d146a28ac5178f931c5e108c648914d225a1bec2668691120a17bc0488af902b9004600d800d0d7a00e4005873300ea1c3447d88f311fa2bcc55c8bf5114e007c4b48a4f151600440df82b10b52371c51482f9053e02b49ca86eb00fa234c12d40ad8192039c091407585461c344798b6b18f602b46248074815b1c344798b6b054631245454075949e258c536406b85fa110a01cc00b001a19d433b911d03d200ac00793930c1e169c51e872b0aba1c344798b6b0e9a1a1430286031e6e0852015c00b0cea19dc9c2400f8c1e19d4106911d0cee169c3a28681055e061413a8cef0d360694a4389b91dad003600580b71f3d002e006801900160254035800f001a00ac1828389006e0ab401c80ad1082228481580ef0a263f4c10d8c030b2601d2077c057037e02e404182b101ab06fc0e383d0815b) (ReplayFast.packedGroup 6 0xf617c870d11ea2fe45ff932f0a96166c26d803391ce11cc4974011801a010c02a94de800b003435e800b0e66016400280331c361c3447f879711e62ae45b588f517f20554008872d142a28cc51a832915be15442a3854b053e009c497875511ce1a4407340118e1a23cc5b588f5106e2ffc3a78e8517ce00f434986f1008e202c05e400580ea1be437b86f5001a19940b680590e1a23fc3cb88f517fe2fe40aa86bd0e660044002805b143e151c2a8854b00cf24bc6fc939b19ce00d202dc00d0cca05b438688ff0f2e23cc55c8b6b0d7a2b7c14f80270eaa1a1413281b5062208a40c4937706fe252c4ad40278ace15a4009c07d1036164403340058e1a23fc3cb88f318f62ae45b588f517fe055453d8a210a8e004c19383290a96478c254892f0f921fd44679241004e089c3aa810303860014111401180ea1be437b86f5001a199402c800b0e1a23fc3cb88fd114e23cc63d8ab916d6055435e873314aa286452b8adf0aa20a7c808801100b6226c3aa81b9037e13dc34286910f1209940da80a4802323fc3cb88f517f2573c0084075801a19940b6870d11e62dac113875080b3002c38688ff0f2e23cc55c8b6b11f6219c47a883717f2003433286bd0e66178c34d85af0c8a09cc02a805900ea05543968a33067228aa03ace1b0e9e3a144618e87057a01ea02cca1905f228b4396807480ab0034332869b0b5e190c0ca826502da018c0da831126ee0dfc5f482288023159c2b48010808f285451989410e1a23cc47f805916d61e5c0ff85510f5100f65108a350e1a0c04a4788f30ad22dac55c80b28067286452b816311ea23cc47f8b6b15721e5c5168b9d0e5a3c748668ebf15a249ac24881250d6206fc4098066802713042b18c1500261d542fa86f920e23a1c44d830e800b001407d402791fa2fd447a8bff01a204cc3a9401180fa078c40d8066801b02dc7cf8033001a00dc008803b004e002c02e8095002a0b0c1828ebd256e248449189251bba378446e88a701c2020a019c011001a00dc01d80270016017404a80150aae15742b3856900660c14122824726ee02dc74840338b361cb475e82fb0712248448f8923109a37744108d1f106e237426284c7164230741b09015057e07f2008c0b71f3e003400a8011016e033a008c00d0016017429d8033007a2484410800d006e002c02e80b70022579400a830503f202ba008c033007a249c3cb892118fa20b4410891f001a00dc005805d002a01a42a584c1175e151c8d48011098220dc05c804700aa0c148688f5b210e433c2ce8ad480ab1e043578165022e0c2406c40478172026417c8d6323c6011a008c00d001601742f18033007a249c3cb8921006e16bc04a801500aa0b841e483cf070e0e240d981bf060a015c69880d7002100ce00680b7002a033c00680150aba04c401e89270f2e247c41b8921104200dc005805d016e5794808830500660bec1c490d103da478c18d8361019a3ff2013c0b71f3e009a06cc3850c7e001a01ec027001a02dc00a80cf0e9d00ce182890b00ae053c07f4027801a00dc04a80b7002a1a14343868d0d1e009c01e8921002a02dc006803b019e002c02e809500aa14ec00680b7002a00ccaf280ae80ab20b4400803b00d2130477f91a908320154751820b061603e201ec015016e003406780270079033e39695e50609028e29d805c807b1d4400a40338016003402e8095017202dcaf2830503f220844a34027812a1a342ae874b2bca047c182400d816e3e7c006801500161ccc38588f511e62fe45b58c4d007a009c051803314f61d5438588f517fe152c47f879711f623742b38569019e1be48f1878d05c22d2c0db8910819f15a42b3854b11fe1e5c4798b6b11f62374ae285471f1623dc14c83990a0900ce399800b002a003401e802701461c2c4798b6b0eaa1c2c47d88dd202a23d45fc8c4d11fe1e5c01940a38e1623cc5b580a314a9009e38588f517f231344798b6b11f6219c52c8a7d150a009c27787550b362da45ff8bf90ace1d3c37c887106720f6499784a9125e2174060cde31bf1009e2cd8a590e1623cc5b588fb15e62f145338f932bde009a01ec00b002a003438588f517f231344798b6b016e303c01e868714f6030439695e5146900f600a800d0016303c38588f517f2313447f879711e62dac05b8a7d150a00f478e95e5146d00f634986910ad215443c640278a761c2c47e88a711e631ec5b588f517fe2fe45e28a6728be32442a58547004e1be499782eb01b1009e742803c801b02dc7cf800c801f19ac3228643126652d43a0400d971e003400a800f004e038c4aa87550a8e033a071c027001e003400a870911ea2fe45ff802501c61d52019c5690ace00ca071c70911f6237480a80cf8ad2159c38488ff0f2e23ec46e80338a9600ca013c00f001a005438488fd11fe229c3cb802712aa00a493080ce80531a3c34686b1037237445e940278e1223f445388f517fe2fe407186530d7e2f4c03287a9004b00a4012802725e9038e38488f517f24b1c071870911fe1e5c47e88a711ea2fe4347868d0ea221c493290dd03c6316a073c0cf01e21ac2071c74b0181003e00680150016295400780a392920fe43858c2d0ad223ec47f88dd0f2e40548088033814623dc398400f801629540068015001e038c50c87090d1e1a344a4873311f6)))) (q (q (ReplayFast.packedGroup 6 0x2962019c001005a0004019800d8002563c2a4800100161c3447a8bff17f225945268edb0a9631bc4ed81330a8e003437e859d24a2034a019ca5d12921c345f6801910d6297a018c00100162a5c38688f328a62f42015c00b2b89009e005857517ad007e1d2817d2095006e0d2801782be199c0b6400d803e002e0008016800707ec0d881a502ca0022000c01b0006006400182ad0a76002c001870d11ea2ffc0138b4111fa229c47d886711ba003400082ad14ae2964018866b0b5200ac18d81e90e822ff454f8685038a28fa018c00d0016295c001870d004e23fc3cb88f318f62ae41568a19053e00ac8258191006215042ac856b0afe4284172402ba23e0002013c2f718c60002008c70d11e62ae447d88dd11ea2dfc11883bd130d003e239891107323a22006c0010b4e000c005866b0d5a05aca5a8261001d00060018011001a002c019870d11fa229c5fa88fb15e6219c46e88f5106e2ffc5fc800100060ab43a4894914aa295c01386ff1ade134426792510082296404080350a8200aa01ac949055a06342af81b9016232cc18a8a2d079a0f54379402b8016000c15689490e9235bc5ff86ff24a2133c37b8837005628b464b81ef008900ae0058003008229644a4803d095200e2013c0030032000c15685410016000c00080330e1a23d447d88dd15e623cc63d88fd114e296452a82ad17f2219c4a48a5717fe3e34040803514a22fd401586f9004e0c2401e84a90072063465993bb017e0f345728387159e4ddc71282671cc6043c31d403d88ce40549bb8685079900e61db83090f3a27345f9820b1b520d2c072810913d6036c0df812704820132015c8f511f6237457988f318f623f44538a5914aa0ab45fc88671292295c5ff8f8d010200d45288ab711fe1e5c015889526460bfc01c818d037232cc9a783cc807323d48d2853d11fe1e5c47d8af311ea212c24684a90fb61bcc4e68151184a109c1ed88f700be0f3a01acbff17f229547c68a57156e2524156855924de253c2a0808701ca10a45f99015041613e40358ded004d00ce006800b0002295400580030066006452c40338e1a23cc63d88fb17820ab40198b850832253c0ee8a508067082c11780388003000c0058019055a055401a853b0e1a23f445388fb15e6219c46e88f517fe2fe450c8a55156e295c52c82f9006602042a08001112a032c264855b0abe01b2000c70d11fa229c47a8bf911f623744338af317fe00cc04088f315720be414f88ff0f2e573c292848d01ba216c000803d008e01e4651804f0d861b140608b68808f12a447e88a711f623743c589cd0d9a165c1e3827c807b1c344798c7b0136253a01ac0190e1a23fc3cb88fd114e23d44258bff17f2055415680350986286452a8a590a8200cc26784c30df61bdc291852b0a52573c10c84f9000207bc42b8113066500d6156853b0e1a23cc63d8155055a286452a80350e5e28b401e8a510d5a16bc030820b04063d2201ec2ad129e10640258b84806b0be438688f5112a0ab400c85410e1a23cc55c88fd114e296447a8bff11fe1e5c47d88671ad628fc29e82f924a2123427c811310621e7c05582f9050230fc02485bf089900ce0fb83991a8900ae55b93231459009e55b92c11459006e0018011855a002c051400d8216000e001800b01463f9c56340058e5623d447988950b3602d2001c00d000a000c63180110b5219940ad8265032e1a8432495471362135c36b8b3280070014006800b003600ac0548305004e000a015c00b001a001400d802b004e05ba015ce1b001a002c50a870d11e62ae4193820b081e28d479089ff004f187492b40138e1a23fc3cb8026800b0034005800500ba00dc009803300220c141c482fb01521cb4015803b1e3a166c490891f124e208442688370f2e152c8f1831b098e3812019c005001a004c00883050016017448580570aae04c4084850f005626d40d3402b802200d41824013800a00dc005805d01520034332809905f2004c00d83050e5a0e2478e80531242247c4938273104220dc3cb82691a8a3fec8f189c509b63ff2009c00501320be401b800b00ba02a405c800d0d7a155c2b38569005600ec2cd8033060a1cb409d8389002620e4421892106c20f2475e82c1051a10bc16340338cca05b40d2402b801a199434d85af00aa19143218305200605bc30b89d104c61bb41788288802720b442687bb19b90016006800500221af40058733002625a452f8a83147a00d43848a8b11ea2fe45ff8fb524a23fec1c4831d019a00ca009c00d000a004433286bd007a00ac38688f311fe2dac3cb80470e5a05bc78e926b15a22f9c1208012808f1c3447f879711e62dac47a8bff17f21ccc51989410aa24044023887100cd011e5f38e852b8a1e32015c03d001a0014008870d11ea23cc5ff883716d6011c51a83890e5a00ac78e40478cca1a6c06a403d801a0014008800b145a00d452b872d0e1223d44798bd717fe20dc5b585670ad2571403e8811017900d6353816e802319940b68189061a0c249bb837f07060ed413f800900de066c1194005801a1af40058733000a25a452f8a8314521c3447a88ff17f22ffc3cb80111516166c01e8a3d0aa2011c0a98389192e21c401a892f15f5011e0de838d079500f638688f517fe2fe44b486bd0e660d7417c854b265e00f4428887109fd) (ReplayFast.packedGroup 6 0x2a401b800d0012006e182805b0172005c32680c90176185c35388ad0132082c37240178d3616bc03186430082400c038400981a2016c05c82fb00ee3af478e882b1082124488a839101da02ac3c44003800a02a401b800d09aa00ec004805b073a02e426a801b1242247c4938821105a2ed43cb80870a9a153c2d2853f0f8e000c00b830d013207b466d828a803702a403385570aba006a010c0870a9a153c254400b801602f2000c0010041036e000813e805b0004016408d8002023206cc00b0409035e000903e81ab002c72640d3801613ca068c00b1d09033e0058fce819b000485e40cb8016380a064c00b206d030e005896c818300046d540bf8002537205bc00128ad02d60008118816700041ab40af800252ba052c0010219028e000945281430004083409b8002422a049c00128d9023e00090448117002c93c408980164502043c00b234d0206005890e80ff002c555407b80162f9a03cc00b112901d60058c1480df002c5b7406d80022592035c00b0e9d019e005875080c30004047405f8002289a02dc00101150166000808880ab000452e405380022a3a028c0011511013e0008a96809700045264045800229aa01ec00b06c100be005873a8047000451d40098002002c2cd808b01720c1417d8077072a22fc48f8c2f005649ac375807d0de21f14408802300121cec08d8fb312262434853884d106a4f2c0b88e708013153c00440238002002c0458305072a02e42a780090e76046c7d98913019207dc6ee81788013196c141400580020014540809d0002002c0028a81073a024c54140058002001400482ad0aca000400482ad000a008c38588f511f623f45fc88dd10ce2bcc4538c4d005e2a3c5908081149900be04e800880470064004c001000a00240178023151100be0058001000a002438588f517f231344798b6b11f62bcc00a859b185e3a14336800b176a469c2a789ba801300140048a8b0002002c544839d012500260008005001a135438588f517f231340178a9700ee153c2a68a3d0a7e005c00381a5032e066c188803d03f6002465781af16a20da201ec00111ea2a5c03b8a3d073a0c340618a28805f250c005870b11e62dac47d8af30056166c6178e850de21f0c47f879711ea2ffc5fc84d5005e0e640fb932f23ea43bc17f913708e100be005870b11e62dac47d8af30056166c6178e850de223d45fc95cf0951009600180170619008e0228a84800b00040118005007a0ab2011c00b00462edc00080230d7a0014012802f00021c2c4798c7b15720ab4535894f083200c2017c0892c31009600080230e1623d45fc8bff004a23cc63d88fb10ce1af400282ad001a2844acd85af0d5a013c03f900f0dfa0fc414080c700a200bc8ea804a80a300044798c7b0d7a29ac4a78419005e180a027c0010d5a16bcacd86bd055a19340b58645089e013c11a81a3005e1812027c0010016212c5fc8a6b099215644a791a50a5a150484389af10624e7c37940498002106435685af11e631ec55c88f5106e0ab4535916f0992192c73e84fd04e6155c0728e5b009228ec9dd8ae906ea2c541bc94eb08660952024c00b05f62d32018c001170a082c11791d1144d008e011809d0009008e000800500322a3a002c001001600140118a97176e2a0a011c0051fce008c024800b0e1623d44798bb500ee2dac8a0854f1466497c02680311555013600591608063193432a8f8b031a00c2024c00b000a2edc011c001001600142f1896515021c2c47a88fb11e623fc5fc8bff106e23745b58ab90f2e497c0118241149a4584742807d0d621fec4088047207a289c17c832703961d3c360818e80470004005800515021c2c4798b6b24be3f9c47a8bf90b5e23fc3cb88fd114e23ec43388dd17fe1af44b2800d09aa2844acd8a4d005e3b247bd804914d6012c289826b0832419c22582e91f1a3a140f183d10736008a025c001149a28440b48e9d0c010126000800b24be25942b1910b18a2481c2ee86b1113226bc8518554808f000400580bd147501160058bb6800b00040028a971522293c38888f517f22ed45ff854f008600040058a971506469c4b48a1303ea49dc49584f900d657a2002c001000a2a3c4ae82d10e1500c6126899c800b000400286170062023c2d7869b00821934af3404180821ba201cc70d02aa0b42018c001000a185c38888f315721a9c4569363144d0016000800b000a2a0453e85450002023c0234005800200140188a8f12ba5a64506870b03ea0e748ef88f511f623cc326865b0cb22ffc5e08b6b18f600e403191b10636575c27c800316ca01ac462907714cd00c6000808f00620114023c64d0b5e1a6c3228643200632dc2814031800200140068a112b361c2c47a8bf917fe00c4023807f201e1bf41f880a0808f00040b78a3b0c9a018c001404580161512002c0051fce010c5484041a006190a002c005000200f629f8a80800b00140008baa800b002c01e8545000200f400689651422566c03f870b05561bec37e859f0b3a23d4479828117fe43bc1c3817b08de01440029251144e123418486f3019227e497c8a6b049e34f421b8e93035900f629f80012b361c2c47a88ff17fe1e5c2399329007200044b2892e807305f4577400d8002003401640358a920172019c00b21f1003600580010066003452a8a5d176e)) (q (ReplayFast.packedGroup 6 0x16e400085e3001e0042005c009001a0154005801480270024006805500260056085804e80270024009805f05f200040068055000e014c03680050b4e1c2c47a88fb11e623fc5ff886716d62ae43cb8ffb23c6035403591d10d0a019410584a90c1a457402540138012000400a800b80120004002870b11e62dac005400d8012003402280050002001c029870b11e62dac55c80130056013c15684c900be4a8417c88fb11ba178c03980490c9a00c411883bd0165003600e800900360034027401d8012004c02f82f9000e014c00280010e1623fc3cb88f3157223d441b8bff0b72178c011808f07123e6c64b828f0079006e00080090026017c002870b11e62ae45b5874923a201ac10586850406505c280809280270024002800700021c2c4798b6b0036004c02785a70d5a01247518603011a0cec2fc400b813e002a00dc001002600560ee804e80273694005c001004602bc5cd8ebc8013001c00d800b000a000438588f5176a01fc3268015055a004c356816b00c6002200dc01500020074002870b11ea2ed400d807e803b007c0068015803a001c00a401f800e002c00e809d152225a451488031479007600580388037193403940198eb62a6c7138b08801714fc0008005013e0ab41ce80070e1623d447988ff176a2ffc03b8b6b0f2e045451b8a3d009a00cc01a4009811a06d40568ae88003002400b800100120ab4003801900da0144029805f05f2002c02280250095002e00c800900160e2400680228017000400c805f05f2412c000801900be014400482f90e1223cc55c829f055a23d4061883717fe01b40068023011e002c055821d01bd003600380590019000600482ad000200240028325055a001c6d2801b003201440298023008a1c241c482fb0992412c47a88fb11e623fc03c8bff106e219c63d87970b5214bc8d880b122ea07a42ef83f10096035c2f484490ad6029c09080908037002400380591c29006604e8009800e005400c805b01720e7404a803b0d0e002404c823d132e01ac06384d9163a017402b90b30035002600380150032028401680091b4a0c1200dc007012a016c0348fc7010500660038015003200e400380208033001c00a8021000e006438688f316d600540a38eb911fe1e5c47a8bb5000a001c6d2839d00fe2f3c51b4019864a006c00c8007003e005200cc0070e1a23fc3cb88fd114e23cc5b588fb10ce23d45da811d002a009c00c8043011233543eb80290f5d006e00d8007002a0074010870b11e62dac75c8007008100760028fd31a7a12842898109043650bc621801d006d006e08e8325048200fc00d4027800e00bc533401b800e005400d80190e1a23cc5b5802f0086009ca278066804f1c344798b6b004e01341964043948e1a1c66a402f8e1a23d45da808911e62dac4a6854f009a03440174019800e2a145e28a490032299a01fc007002a1c2c4798b6b007e01ac06680418a92303a01fc0071fa634f42ab84a107ba0c240a24037800e00fc7e240358112153c017cc2d0de215342544025819e06ec387402180a201bc029401f8146036a00dc0a3008a01440258019804e052a003c019000d004e2a1801e800f004c02d8035002602a405c805b0006001c0048305013e026417c871903d2405a009c013000e006c0214013800615f4003c007005a001c05b86bd000616e4003801300421c344798b6b0a92024c29d802b004a0292009c007005a001c05b86bd0006001c2dc80210a92014435e8241002500ae03a804480271c344798b6b0056004c03340218e1a23fc3cb88f316d623d45ff8bb500aa252452b807f0a9e034c1ce802b01a2153435885890f82036414e81bf1a8d007e02a80771459001e001800700b602e4054803b003e02ec0b7830512d6369404c401f8152002401083048013016c03b891f00ea0022003c0030d7a001c00d8a8b009e537c38588f511f6153c29f854d176a2ffc579801f14da013c03f896900c216e435e82530b121a140c18c67149d007e02788f5176a01fc50989690b72007c51481f10b11006e001870d11e62dac030801a803f0c246e395a10b56050409c82008037094c342806a800f006c38688f517fe2ed4001861d003e013c03b839d00fe28f429f864d04ae0844106809702ce001c24e8587195e06bc06080c4803f006c38688f316d60184001801f004318743318c63041a0c4200fc09b0d0a094a00dc00300c2187400d804f00a21c3c47a88f317fe20dc5b580d30056034403e8811008e00847d0401b800616e435e801b005e25a451482f9073a382400f8081053a15342c4402f803600e2010c40d08160c4430e85a90cc601040b082110d3e02145608b3c8037000c30e839d01021934106905880070014001801780020ab2006cbcb217e2ba42c980b48007001401b800301420034054805b073a02540c9890d16d6005c0988066802f016c054864f0326244c4868b6b009a24643cb9029122a23746ee80cb234602e42778009060a020c667868d0dd61fdc0c786e5207a0262001c061000a016c1ce80a9006e02e4001813100d2006c01d8021123e2ed403b802f060a193400b402180d201d4054401b8b36019c490891f124e347c5da87972bde008481486f10d2624fc975400380c2001405480030036247c038401b806e016c03b801a80e30014030800309de) (q (ReplayFast.packedGroup 3 0x400b80a88003002400185b9000a002c0348007012a02e402d80010bc602644cb886b104220b418192a1108220fc5da8b6b00fe0224933804d001d00260018749000a003400280010b4e184c60d86850012027c1824009800a002402d400b800e001404a80b900b600042f1800b0132000c17c899710d616e4410882d0606210441f8bb516d601fc044804d00f6022c007c65502fa278a005c0030e920014005800d9b4a03fa005c00500b600043ad80190d0a0c14004c1ab00d500160048013008a1c344798b6b00ea00240068055000e004c022870d11ea2ffc005805f05f23fec4798ab9254202fc029806d000a) (ReplayFast.packedGroup 0 0xa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314263 : (runProg 6 (evenMask 217) (s2314263,get4 s2314263 0) p2314263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h31 h32 h44 h46 h48 h52 h58 h59 h64 h90 h100 h105 h117 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314263 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,(R Z4036 u100 100),Z884,Z884⟩,Z1715,Z2639⟩,⟨⟨(R u71 Z302 71),Z3710,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z4151,Z1041,Z1041⟩,(R Z1952 u110 110),Z2797⟩,⟨⟨Z503,Z3865,Z503,Z503⟩,(R u57 Z1229 57),(R Z2196 u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3952,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),Z2425,Z3320⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z919,Z4071,Z919,Z919⟩,Z1752,Z2691⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3759,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1086 70),(R u71 Z2002 71),(R u117 Z2836 117)⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,(R (R u26 Z1294 26) u58 58),Z2276,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z3974,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),(R u57 Z2502 57),Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3615,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,(R Z4103 u100 100),Z951,Z951⟩,Z1803,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z408 65),Z3787,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1126 7),(R u57 Z2067 57),Z2863⟩,⟨⟨Z576,Z3911,Z576,Z576⟩,Z1365,(R u48 (R u46 Z2333 46) 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z766,Z3994,Z766,Z766⟩,(R Z1581 u96 96),Z2560,Z3412⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3652,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z4123,Z988,Z988⟩,(R u117 Z1892 117),(R Z2778 u53 53)⟩,⟨⟨(R Z472 u90 90),Z3831,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u32 Z1172 32),Z2158,Z2897⟩,⟨⟨Z618,Z3933,Z618,Z618⟩,(R Z1450 u31 31),(R u48 Z2387 48),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4014,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1661,(R Z2593 u122 122),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3517,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z897 u90 90),Z4041,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1725,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z310 71),Z3716,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z4156,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u7 Z1968 7),Z2812⟩,⟨⟨Z510,Z3871,Z510,Z510⟩,(R u121 Z1255 121),(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3958,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2431 u112 112),Z3325⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3572,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z4076,Z928,Z928⟩,Z1760,(R Z2697 u100 100)⟩,⟨⟨(R u1 Z373 1),Z3763,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1095 70),Z2011,Z2840⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3896,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),(R u46 Z2281 46),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z727 71),Z3978,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,(R u121 (R u117 Z2519 117) 121),Z3373⟩⟩,⟨⟨⟨Z162,Z3619,Z162,Z162⟩,⟨Z963,(R Z4109 u100 100),Z963,Z963⟩,(R (R Z1823 u44 44) u52 52),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R u26 Z424 26),Z3810,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1144 71),(R u57 Z2076 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z580,Z3917,Z580,Z580⟩,(R Z1373 u123 123),(R u48 (R u46 Z2341 46) 48),Z3211⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R Z2566 u58 58),Z3424⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3658,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4129,Z999,Z999⟩,(R u6 Z1915 6),(R u117 Z2783 117)⟩,⟨⟨Z478,Z3837,Z478,Z478⟩,(R u32 Z1181 32),(R (R Z2167 u105 105) u122 122),Z2906⟩,⟨⟨(R Z627 u69 69),Z3937,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1455,(R u48 Z2392 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z845,(R Z4020 u100 100),Z845,Z845⟩,(R u65 Z1679 65),Z2613,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3524,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z4046,Z902,Z902⟩,(R Z1742 u100 100),Z2675⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4164,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u7 Z1978 7),Z2823⟩,⟨⟨Z519,Z3875,Z519,Z519⟩,(R u121 Z1261 121),Z2252,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3962,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1486 26),(R u48 (R u46 Z2439 46) 48),Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3578,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,Z4081,Z935,Z935⟩,Z1783,(R u117 Z2729 117)⟩,⟨⟨(R u1 Z382 1),Z3775,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),Z2023,(R u117 Z2845 117)⟩,⟨⟨Z562,Z3901,Z562,Z562⟩,Z1349,(R (R (R Z2323 u105 105) u110 110) u125 125),(R Z3129 u53 53)⟩,⟨⟨Z735,Z3982,Z735,Z735⟩,(R (R Z1533 u90 90) u96 96),(R u121 Z2528 121),Z3380⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3629,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z976 u28 28) u52 52),Z4113,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R (R Z1876 u5 5) u53 53),Z2765⟩,⟨⟨(R u26 Z437 26),Z3823,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u71 Z1152 71),(R u57 Z2083 57),Z2886⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1411,(R u46 Z2346 46),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4004,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2573,Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3668,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1003,Z4134,Z1003,Z1003⟩,(R u6 Z1924 6),(R u117 Z2787 117)⟩,⟨⟨Z486,Z3854,Z486,Z486⟩,Z1202,Z2183,Z2910⟩,⟨⟨(R u6 Z638 6),Z3942,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1460,Z2398,Z3301⟩,⟨⟨(R u26 Z856 26),Z4025,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1693,(R (R Z2619 u52 52) u59 59),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z4066,Z909,Z909⟩,Z1746,Z2682⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3746,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1073 6),(R u71 Z1994 71),(R Z2832 u53 53)⟩,⟨⟨Z525,Z3879,Z525,Z525⟩,(R u26 Z1286 26),(R (R Z2270 u100 100) u112 112),Z3098⟩,⟨⟨(R u7 Z704 7),Z3968,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 (R u26 Z1492 26) 32),Z2488,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3593,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z945,Z4087,Z945,Z945⟩,(R Z1794 u100 100),(R u117 Z2736 117)⟩,⟨⟨(R u65 Z396 65),Z3782,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),Z2040,Z2850⟩,⟨⟨Z572,Z3905,Z572,Z572⟩,Z1356,(R (R Z2328 u105 105) u125 125),(R u46 Z3178 46)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3988,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1575,Z2541,Z3386⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3641,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z981,Z4119,Z981,Z981⟩,(R u117 Z1884 117),Z2770⟩,⟨⟨Z451,Z3827,Z451,Z451⟩,Z1158,(R u46 Z2124 46),Z2891⟩,⟨⟨Z610,Z3927,Z610,Z610⟩,(R (R Z1424 u90 90) u96 96),(R u48 Z2383 48),Z3245⟩,⟨⟨(R u65 Z821 65),Z4010,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1650 1),(R Z2588 u122 122),Z3439⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3703,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4139,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u70 Z1941 70),Z2792⟩,⟨⟨Z495,Z3861,Z495,Z495⟩,(R u57 (R u26 Z1220 26) 57),(R Z2192 u44 44),(R u57 Z2925 57)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3946,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1468,Z2420,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z868,Z4030,Z868,Z868⟩,Z1704,Z2624,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z892 u90 90),Z4037,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1716,(R Z2641 u123 123)⟩,⟨⟨(R u71 Z303 71),Z3712,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u117 Z1043 117),Z4152,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1958,Z2805⟩,⟨⟨Z504,Z3866,Z504,Z504⟩,(R u57 Z1231 57),Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z664 70),(R Z3955 u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),Z2427,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3568,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z921,Z4073,Z921,Z921⟩,Z1754,(R Z2694 u100 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3760,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1089 70),(R u71 Z2003 71),Z2837⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3884,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u46 Z2277 46),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3975,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1499 26),(R u57 Z2503 57),Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3616,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,(R Z4104 u100 100),Z952,Z952⟩,Z1812,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u65 Z411 65),Z3789,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1129 7),(R u57 Z2070 57),Z2869⟩,⟨⟨Z577,Z3912,Z577,Z577⟩,(R Z1370 u123 123),(R u46 Z2335 46),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3995,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1584 u96 96),(R (R Z2562 u52 52) u58 58),Z3413⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3653,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z992,Z4125,Z992,Z992⟩,(R u117 Z1895 117),(R u117 Z2780 117)⟩,⟨⟨(R Z473 u90 90),Z3832,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u32 Z1174 32),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2900⟩,⟨⟨Z619,Z3934,Z619,Z619⟩,(R Z1451 u31 31),(R u48 Z2388 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4015,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1670 65),Z2594,Z3462⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z4042,Z898,Z898⟩,Z1727,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4157,Z1057,Z1057⟩,(R u7 Z1974 7),Z2813⟩,⟨⟨Z512,Z3872,Z512,Z512⟩,(R u121 Z1257 121),(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z682 u110 110),Z3959,(R Z682 u110 110),(R Z682 u110 110)⟩,(R u32 Z1483 32),(R Z2432 u112 112),Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3574,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,(R Z4078 u100 100),Z929,Z929⟩,Z1763,(R Z2698 u100 100)⟩,⟨⟨(R u1 Z376 1),Z3764,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1097 70),(R u48 Z2016 48),Z2841⟩,⟨⟨Z556,Z3897,Z556,Z556⟩,(R (R Z1346 u28 28) u59 59),(R u46 Z2283 46),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z729 71),Z3979,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1528 u90 90) u96 96),(R u121 Z2522 121),Z3375⟩⟩,⟨⟨⟨Z163,Z3620,Z163,Z163⟩,⟨(R Z972 u28 28),(R Z4110 u100 100),(R Z972 u28 28),(R Z972 u28 28)⟩,(R (R Z1824 u44 44) u52 52),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u26 Z427 26),Z3816,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u71 Z1146 71),(R u57 Z2078 57),(R Z2883 u64 64)⟩,⟨⟨Z590,Z3918,Z590,Z590⟩,(R Z1374 u123 123),(R u48 (R u46 Z2342 46) 48),Z3225⟩,⟨⟨(R u1 Z795 1),Z4001,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R (R Z2567 u52 52) u58 58),Z3425⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3660,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,(R u46 (R u6 Z1920 6) 46),(R u117 Z2784 117)⟩,⟨⟨Z480,Z3839,Z480,Z480⟩,Z1186,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2907⟩,⟨⟨(R Z628 u69 69),Z3938,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1456,Z2393,Z3291⟩,⟨⟨(R u26 Z847 26),Z4021,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u65 Z1682 65),(R (R Z2615 u52 52) u59 59),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z4047,Z903,Z903⟩,(R Z1743 u100 100),Z2677⟩,⟨⟨Z315,Z3724,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4165,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u71 Z1988 71),Z2824⟩,⟨⟨Z521,Z3876,Z521,Z521⟩,(R Z1263 u90 90),Z2253,Z3095⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1487 26),(R u48 Z2444 48),Z3335⟩⟩,⟨⟨⟨Z88,Z3579,Z88,Z88⟩,⟨Z937,Z4083,Z937,Z937⟩,Z1784,(R u117 Z2730 117)⟩,⟨⟨(R u1 Z383 1),Z3776,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1103 70),(R u48 Z2025 48),(R u117 Z2846 117)⟩,⟨⟨Z563,Z3902,Z563,Z563⟩,Z1350,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3158⟩,⟨⟨Z739,Z3985,Z739,Z739⟩,Z1571,(R u121 Z2529 121),Z3382⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3632,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4114,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1879,Z2766⟩,⟨⟨(R u26 Z440 26),Z3824,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1153 71),Z2086,Z2887⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R u46 Z2348 46),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4007,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1640,Z2577,Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3689,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1004,Z4136,Z1004,Z1004⟩,(R u46 (R u6 Z1925 6) 46),(R u117 Z2788 117)⟩,⟨⟨Z487,Z3858,Z487,Z487⟩,(R Z1210 u96 96),Z2185,Z2911⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3943,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1462,Z2399,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z858,Z4026,Z858,Z858⟩,Z1696,(R Z2620 u59 59),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z911,Z4067,Z911,Z911⟩,Z1748,Z2684⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3749,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1074 6),(R u71 Z1997 71),(R u117 Z2833 117)⟩,⟨⟨Z526,Z3880,Z526,Z526⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),(R (R Z2271 u100 100) u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z709 u31 31),Z3971,(R Z709 u31 31),(R Z709 u31 31)⟩,(R u32 (R u26 Z1493 26) 32),(R u57 Z2490 57),Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3596,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z947,Z4088,Z947,Z947⟩,(R Z1795 u100 100),(R u117 Z2738 117)⟩,⟨⟨(R u65 Z399 65),Z3783,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),(R (R Z2059 u100 100) u112 112),Z2857⟩,⟨⟨Z573,Z3906,Z573,Z573⟩,Z1359,(R u48 (R u46 Z2330 46) 48),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u32 Z751 32),(R Z3991 u100 100),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1576,Z2547,Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3642,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z4120,Z982,Z982⟩,(R u117 Z1886 117),Z2771⟩,⟨⟨Z454,Z3828,Z454,Z454⟩,Z1163,Z2126,Z2892⟩,⟨⟨Z612,Z3928,Z612,Z612⟩,(R (R Z1427 u90 90) u96 96),(R u48 Z2384 48),Z3246⟩,⟨⟨(R u65 Z824 65),Z4011,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1653 1),(R Z2589 u122 122),Z3441⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3706,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u117 Z1034 117),Z4147,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u70 Z1944 70),Z2793⟩,⟨⟨Z496,Z3862,Z496,Z496⟩,(R u57 (R u26 Z1223 26) 57),(R (R Z2193 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z650 6),Z3949,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,Z2421,Z3317⟩,⟨⟨Z872,Z4031,Z872,Z872⟩,Z1705,Z2626,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3514,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z895 u90 90),Z4038,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1718,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z308 71),Z3713,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u117 Z1045 117),Z4154,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u7 Z1965 7),Z2806⟩,⟨⟨Z506,Z3867,Z506,Z506⟩,(R u57 Z1232 57),Z2203,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z3956 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),(R Z2429 u112 112),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3569,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z924,Z4074,Z924,Z924⟩,Z1757,Z2695⟩,⟨⟨Z368,Z3761,Z368,Z368⟩,(R u70 Z1091 70),(R u71 Z2004 71),Z2838⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3885,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1322,(R u46 Z2279 46),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z723 71),Z3976,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1500 26),(R Z2511 u53 53),Z3359⟩⟩,⟨⟨⟨Z141,Z3617,Z141,Z141⟩,⟨Z954,(R Z4106 u100 100),Z954,Z954⟩,(R (R Z1820 u44 44) u52 52),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z417 u105 105),Z3791,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1139 71),(R u57 Z2072 57),Z2875⟩,⟨⟨Z578,(R Z3915 u100 100),Z578,Z578⟩,(R Z1371 u123 123),(R u46 Z2337 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3996,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1585 u96 96),(R (R Z2563 u52 52) u58 58),Z3415⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3654,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z995,Z4126,Z995,Z995⟩,(R Z1900 u69 69),(R u117 Z2781 117)⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,Z1176,(R (R Z2165 u105 105) u110 110),Z2902⟩,⟨⟨Z622,Z3935,Z622,Z622⟩,Z1453,(R u48 Z2389 48),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4017,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1673 65),Z2607,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,Z4044,Z899,Z899⟩,Z1736,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4162,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u7 Z1976 7),Z2814⟩,⟨⟨Z513,Z3873,Z513,Z513⟩,(R u121 Z1258 121),(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z3960,Z686,Z686⟩,(R u32 Z1484 32),(R Z2433 u112 112),Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3575,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z4079,Z931,Z931⟩,Z1768,(R Z2699 u100 100)⟩,⟨⟨(R u1 Z377 1),Z3769,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1099 70),(R u48 Z2019 48),(R u117 Z2843 117)⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),Z2302,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1529 u90 90) u96 96),(R u121 Z2523 121),Z3376⟩⟩,⟨⟨⟨Z164,Z3623,Z164,Z164⟩,⟨(R (R Z973 u28 28) u52 52),(R Z4111 u100 100),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R (R Z1825 u44 44) u52 52),Z2753⟩,⟨⟨(R u26 Z431 26),Z3817,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1148 71),(R u57 Z2080 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,Z1409,(R u48 (R u46 Z2343 46) 48),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4002,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2568,Z3427⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3661,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,(R u6 Z1921 6),(R u117 Z2785 117)⟩,⟨⟨Z481,Z3840,Z481,Z481⟩,Z1190,(R (R Z2169 u110 110) u122 122),Z2908⟩,⟨⟨Z633,Z3940,Z633,Z633⟩,Z1457,Z2394,Z3292⟩,⟨⟨Z849,Z4022,Z849,Z849⟩,(R u65 Z1685 65),(R (R Z2616 u52 52) u59 59),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4063,Z905,Z905⟩,Z1744,Z2678⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3735,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4166,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u71 Z1991 71),(R Z2829 u53 53)⟩,⟨⟨Z522,Z3877,Z522,Z522⟩,(R u26 Z1274 26),Z2259,Z3096⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1488 26),(R u48 (R u46 Z2450 46) 48),Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3589,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z939,Z4084,Z939,Z939⟩,Z1786,(R u117 Z2732 117)⟩,⟨⟨(R u1 Z386 1),Z3778,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1105,(R u48 Z2028 48),(R u117 Z2847 117)⟩,⟨⟨Z568,Z3903,Z568,Z568⟩,Z1351,(R (R Z2326 u110 110) u125 125),(R u46 Z3166 46)⟩,⟨⟨(R u32 Z745 32),Z3986,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1572,(R u121 (R u117 Z2531 117) 121),Z3384⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3633,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z978,Z4116,Z978,Z978⟩,(R u117 Z1881 117),Z2767⟩,⟨⟨Z443,Z3825,Z443,Z443⟩,(R u71 Z1155 71),Z2117,Z2889⟩,⟨⟨Z607,Z3925,Z607,Z607⟩,(R (R Z1422 u90 90) u96 96),(R u46 Z2354 46),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4008,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1644 1),Z2579,Z3436⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3690,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1005,Z4137,Z1005,Z1005⟩,(R u70 Z1935 70),Z2790⟩,⟨⟨Z490,Z3859,Z490,Z490⟩,(R Z1213 u96 96),Z2188,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z644 6),Z3944,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1465,Z2401,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u26 Z860 26),Z4028,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1699,Z2621,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z4068,Z913,Z913⟩,Z1749,Z2686⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3756,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1076 6),(R u71 Z1999 71),(R u117 Z2834 117)⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R Z2274 u100 100) u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3972,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 (R u26 Z1494 26) 32),(R u57 Z2496 57),Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z948,Z4089,Z948,Z948⟩,(R Z1796 u100 100),(R u117 Z2739 117)⟩,⟨⟨(R u65 Z402 65),Z3784,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),(R (R Z2062 u100 100) u112 112),Z2859⟩,⟨⟨Z574,Z3909,Z574,Z574⟩,Z1360,(R u48 (R u46 Z2331 46) 48),Z3199⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z3992 u100 100),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1578,Z2548,Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3644,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z4121,Z986,Z986⟩,Z1889,(R Z2776 u53 53)⟩,⟨⟨Z460,Z3829,Z460,Z460⟩,(R u32 Z1168 32),(R u46 Z2135 46),Z2894⟩,⟨⟨Z613,Z3931,Z613,Z613⟩,Z1428,(R u48 Z2385 48),Z3247⟩,⟨⟨(R u65 Z826 65),Z4012,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1655 1),(R Z2591 u122 122),Z3443⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3707,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u117 Z1037 117),Z4149,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u70 Z1947 70),Z2794⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,(R u57 (R u26 Z1225 26) 57),(R (R Z2194 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3950,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R Z1476 u125 125),Z2422,Z3318⟩,⟨⟨Z875,Z4033,Z875,Z875⟩,Z1707,Z2632,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3515,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z896 u90 90),Z4039,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1724,Z2643⟩,⟨⟨(R u71 Z309 71),Z3715,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u117 Z1048 117),Z4155,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u7 Z1967 7),Z2811⟩,⟨⟨Z507,Z3868,Z507,Z507⟩,(R u57 Z1234 57),Z2214,Z3052⟩,⟨⟨(R u70 Z670 70),Z3957,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,(R Z2430 u112 112),Z3324⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3570,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z4075,Z926,Z926⟩,Z1758,(R Z2696 u100 100)⟩,⟨⟨(R u1 Z370 1),Z3762,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1093 70),Z2005,Z2839⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3886,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),(R u46 Z2280 46),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z726 71),Z3977,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,(R u121 Z2516 121),Z3372⟩⟩,⟨⟨⟨Z161,Z3618,Z161,Z161⟩,⟨Z957,(R Z4107 u100 100),Z957,Z957⟩,(R Z1821 u44 44),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z421,Z3792,Z421,Z421⟩,(R u71 Z1142 71),(R u57 Z2074 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z579,(R Z3916 u100 100),Z579,Z579⟩,(R Z1372 u123 123),(R u48 (R u46 Z2340 46) 48),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3997,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1601 32),(R (R Z2565 u52 52) u58 58),Z3417⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3656,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z998,Z4128,Z998,Z998⟩,Z1905,(R u117 Z2782 117)⟩,⟨⟨Z477,Z3835,Z477,Z477⟩,(R u32 Z1178 32),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2903⟩,⟨⟨Z625,Z3936,Z625,Z625⟩,(R Z1454 u31 31),(R u48 Z2390 48),(R Z3262 u123 123)⟩,⟨⟨Z840,Z4018,Z840,Z840⟩,(R u65 Z1676 65),Z2610,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z900,Z4045,Z900,Z900⟩,(R Z1741 u100 100),Z2674⟩,⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4163,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u7 Z1977 7),Z2815⟩,⟨⟨Z516,Z3874,Z516,Z516⟩,(R u121 Z1260 121),(R (R Z2222 u105 105) u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z688 7),Z3961,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1485 32),(R u48 (R u46 Z2437 46) 48),Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3577,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,Z4080,Z933,Z933⟩,Z1772,(R u117 Z2727 117)⟩,⟨⟨(R u1 Z379 1),Z3773,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),(R u48 Z2022 48),(R u117 Z2844 117)⟩,⟨⟨Z561,Z3900,Z561,Z561⟩,(R (R Z1348 u31 31) u59 59),Z2317,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1530 u90 90) u96 96),(R u121 (R u117 Z2525 117) 121),Z3378⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3625,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4112 u100 100),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1852,Z2764⟩,⟨⟨(R u26 Z433 26),Z3820,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1150 71),(R u57 Z2081 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,Z1410,(R u48 (R u46 Z2345 46) 48),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4003,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2570,Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3663,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1002,Z4133,Z1002,Z1002⟩,(R u46 (R u6 Z1923 6) 46),(R u117 Z2786 117)⟩,⟨⟨Z484,Z3841,Z484,Z484⟩,Z1196,Z2170,Z2909⟩,⟨⟨(R u6 Z635 6),Z3941,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1459,Z2395,Z3295⟩,⟨⟨(R u26 Z854 26),Z4023,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1687 u105 105),(R (R Z2618 u52 52) u59 59),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3547,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,(R Z4065 u100 100),Z907,Z907⟩,(R Z1745 u100 100),Z2680⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3743,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4167,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u71 Z1993 71),(R Z2830 u53 53)⟩,⟨⟨Z524,Z3878,Z524,Z524⟩,(R u26 Z1277 26),Z2265,Z3097⟩,⟨⟨(R u7 Z701 7),Z3967,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4086,Z942,Z942⟩,Z1789,(R u117 Z2733 117)⟩,⟨⟨Z391,Z3780,Z391,Z391⟩,Z1110,Z2034,Z2849⟩,⟨⟨Z569,Z3904,Z569,Z569⟩,Z1354,(R (R (R Z2327 u105 105) u110 110) u125 125),(R u46 Z3168 46)⟩,⟨⟨(R u48 Z746 48),Z3987,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1573,(R u121 (R u117 Z2532 117) 121),Z3385⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3635,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z979,Z4117,Z979,Z979⟩,Z1883,Z2768⟩,⟨⟨Z448,Z3826,Z448,Z448⟩,(R u71 Z1156 71),(R u46 Z2122 46),Z2890⟩,⟨⟨Z609,Z3926,Z609,Z609⟩,(R (R Z1423 u90 90) u96 96),Z2382,(R (R Z3237 u31 31) u59 59)⟩,⟨⟨Z814,Z4009,Z814,Z814⟩,(R u1 Z1649 1),Z2583,Z3437⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3696,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4138,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u70 Z1938 70),Z2791⟩,⟨⟨Z493,Z3860,Z493,Z493⟩,Z1216,(R (R Z2191 u44 44) u59 59),(R u57 Z2924 57)⟩,⟨⟨(R u6 Z647 6),Z3945,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1466,Z2419,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u26 Z863 26),Z4029,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1701,Z2623,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z916,Z4070,Z916,Z916⟩,Z1751,Z2688⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3758,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1077 6),(R u71 Z2000 71),(R u117 Z2835 117)⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),(R (R Z2275 u100 100) u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3973,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),(R u57 Z2497 57),Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3614,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z950,(R Z4102 u100 100),Z950,Z950⟩,(R Z1797 u100 100),(R u117 Z2742 117)⟩,⟨⟨(R u65 Z405 65),Z3786,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R (R Z2063 u100 100) u112 112),Z2862⟩,⟨⟨Z575,Z3910,Z575,Z575⟩,Z1362,(R u48 (R u46 Z2332 46) 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3993,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1579,Z2551,Z3408⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3651,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z4122,Z987,Z987⟩,(R u117 Z1890 117),(R Z2777 u53 53)⟩,⟨⟨(R Z468 u90 90),Z3830,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1170,(R (R Z2141 u44 44) u58 58),Z2896⟩,⟨⟨Z616,Z3932,Z616,Z616⟩,(R Z1449 u31 31),(R u48 Z2386 48),Z3257⟩,⟨⟨(R u65 Z830 65),Z4013,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1656 1),(R Z2592 u122 122),Z3445⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3708,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u117 Z1039 117),Z4150,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u70 Z1950 70),Z2796⟩,⟨⟨Z501,Z3864,Z501,Z501⟩,(R u57 (R u26 Z1226 26) 57),(R (R Z2195 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3951,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R Z1477 u125 125),Z2424,Z3319⟩,⟨⟨Z878,Z4034,Z878,Z878⟩,Z1710,Z2636,Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314263 ok2314263)
