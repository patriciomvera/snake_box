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
private def s2314263 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178789) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 61029808365607)) (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 11745468587) (lf 13893198019) (lf 16175177957)) (node (node (lf 84023517546408279781031942) (lf 3408249) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1466419) (lf 118761551593620) (lf 141303419347121)) (node (node (lf 4093878293) (lf 11274616839) (lf 4093878293) (lf 4093878293)) (lf 105015911276715) (lf 8523604055) (lf 140754602934462))) (node (node (node (lf 73733) (lf 3244331) (lf 73733) (lf 73733)) (node (lf 56628003266595) (lf 136351656640566) (lf 56628003266595) (lf 56628003266595)) (lf 8412670172895966150788) (lf 1071983720075411622)) (node (node (lf 1450129) (lf 3539287) (lf 1450129) (lf 1450129)) (lf 4094009381) (lf 15906513101) (lf 9298240007367613317292)) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (lf 4094058533) (lf 118761685827734) (lf 1666398938913718322)) (node (node (lf 10551960966121102983190) (lf 16107044871) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 8389107771) (lf 140202699579551) (lf 3285391))) (node (node (node (lf 1630343) (lf 3424567) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023109831) (lf 15638241449)) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 14966972619) (lf 140203907735783)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957911) (lf 8255168603) (lf 136904768684216)) (node (node (lf 270365) (lf 14227767313) (lf 270365) (lf 270365)) (lf 105015911309471) (lf 6913024035) (lf 3244301))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (node (lf 101716168335497) (lf 139652607492186) (lf 101716168335497) (lf 101716168335497)) (lf 15637979273) (lf 130857723248842)) (node (node (lf 702645114753925252) (lf 3309935) (lf 702645114753925252) (lf 702645114753925252)) (lf 1450033) (lf 5704933395) (lf 62129856716849)) (node (node (lf 102814874558611) (lf 15301910628) (lf 102814874558611) (lf 102814874558611)) (lf 136351858475176) (lf 6107602973) (lf 17181941948)) (node (node (lf 12013838499) (lf 17046683665) (lf 12013838499) (lf 12013838499)) (lf 4765294659) (lf 1603340847750594596) (lf 3227927)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162407) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (lf 11953868503918561476612) (lf 1612349146651181094)) (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (lf 11745452195) (lf 1679437) (lf 16980484325)) (node (node (lf 100615985504407) (lf 3506553) (lf 100615985504407) (lf 100615985504407)) (lf 417811) (lf 47834326425623) (lf 9445818464107210014928)) (node (node (lf 12684861595) (lf 12482723847) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 52232909938767) (lf 141304358969585))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 88859811084653856798556166) (lf 117660227125306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687883331) (lf 128108608659625)) (node (node (lf 1812111379) (lf 3342685) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 5436465223) (lf 62129856897071)) (node (node (lf 1261025489527685140) (lf 3359103) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 169328817618964) (lf 136903762043093) (lf 3080313)) (node (node (lf 14966595743) (lf 16912449543) (lf 14966595743) (lf 14966595743)) (lf 1024061) (lf 1144036915530023070) (lf 3416479))) (node (node (node (lf 11342651529) (lf 3359035) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663461) (lf 119861129461846) (lf 26940786663461) (lf 26940786663461)) (lf 15637995717) (lf 16712016041)) (node (node (lf 1677893651) (lf 3359079) (lf 1677893651) (lf 1677893651)) (lf 7449468967) (lf 16040845519) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 11275378728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 100617327796375) (lf 104576584825607806998102042) (lf 8389615675)) (node (node (lf 88521290481808) (lf 14630469649) (lf 88521290481808) (lf 88521290481808)) (lf 140200551833775) (lf 15369789635) (lf 3162383))) (node (node (node (lf 1417373) (lf 3457347) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 138553766936676) (lf 128105521225897) (lf 128105521225897)) (lf 1044949476048404616) (lf 130857051963562)) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (lf 3288703017) (lf 6107586627) (lf 13577312605488510795824)) (node (node (lf 120407194820755) (lf 16107217008) (lf 120407194820755) (lf 120407194820755)) (lf 11584825526706189451290) (lf 696349) (lf 69827243663455)) (node (node (lf 15235080355) (lf 102264782405656) (lf 15235080355) (lf 15235080355)) (lf 5033746499) (lf 130307766132963) (lf 3424537)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1026915284316102788) (lf 139649252048936) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 15369543875) (lf 13208364209366475784230)) (node (node (lf 927837191354318982) (lf 3473749) (lf 927837191354318982) (lf 927837191354318982)) (lf 1417261) (lf 7315529805) (lf 16980484269)) (node (node (lf 118208171532435) (lf 3195259) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 1540278906820018198) (lf 9445818464106941382832)) (node (node (lf 846764701413228692) (lf 14362001415) (lf 846764701413228692) (lf 846764701413228692)) (lf 855786745484361882) (lf 69825364418639) (lf 141304291852528))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (lf 14430036163) (lf 16712016103)) (node (node (lf 3422740499) (lf 3440993) (lf 3422740499) (lf 3422740499)) (lf 12685025453) (lf 6375989319) (lf 69826438291503)) (node (node (lf 101715094462613) (lf 3473791) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 136903762043033) (lf 3080313)) (node (node (lf 12819095703) (lf 10200743953) (lf 12819095703) (lf 12819095703)) (lf 8389107741) (lf 6376005665) (lf 3547567))) (node (node (node (lf 630801) (lf 3522875) (lf 630801) (lf 630801)) (node (lf 1333091880732508196) (lf 136353804124246) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 15638143175) (lf 16040960171)) (node (node (lf 1946361877) (lf 3506535) (lf 1946361877) (lf 1946361877)) (lf 16040468655) (lf 7583965261) (lf 17114718415)) (node (node (lf 50031738724379) (lf 12483338298) (lf 50031738724379) (lf 50031738724379)) (lf 828762948696850582) (lf 122060489179290) (lf 13946306041455445753914)) (node (node (lf 3422855203) (lf 15435874321) (lf 3422855203) (lf 3422855203)) (lf 1144019320927797406) (lf 15504007331) (lf 3293455))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 138553901154406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1663051) (lf 62129722662957)) (node (node (lf 47830836387863) (lf 3359091) (lf 47830836387863) (lf 47830836387863)) (lf 91882494582086001678942224) (lf 5704933397) (lf 141303419363565)) (node (node (lf 981871590655615122) (lf 16912523388) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178115550791936065562) (lf 8389304349) (lf 1720444884832075870)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 97322144410151951708749891) (lf 128108474179749) (lf 3162395)))) (node (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 119858981978166) (lf 30239724216359) (lf 30239724216359)) (lf 14295867589) (lf 1071984270166999206)) (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (lf 7315234859) (lf 14027432139) (lf 139104396091597)) (node (node (lf 7895918115861830975622) (lf 3342715) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 122610110881943) (lf 1007667)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 122610245099679) (lf 3195139))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 117661971955796) (lf 127005338427555) (lf 127005338427555)) (lf 15503909063) (lf 16175145189)) (node (node (lf 10134659219) (lf 3539297) (lf 10134659219) (lf 10134659219)) (lf 15906349229) (lf 14027448519) (lf 16175194343)) (node (node (lf 101715094446217) (lf 1089543) (lf 101715094446217) (lf 101715094446217)) (lf 1396146124410372118) (lf 16711884953) (lf 136904835801273)) (node (node (lf 2214846489) (lf 12214255633) (lf 2214846489) (lf 2214846489)) (lf 138551150198956) (lf 6913040483) (lf 3227913))) (node (node (node (lf 630829) (lf 3440961) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 126458467762266) (lf 101716168335525) (lf 101716168335525)) (lf 15638077637) (lf 16040878283)) (node (node (lf 86321931657363) (lf 3309933) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 1080978823360118928) (lf 9372026984762097385646)) (node (node (lf 10404368998033204142098) (lf 14362386518) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 745549) (lf 1711436586065690684)) (node (node (lf 6644129827) (lf 16643981329) (lf 6644129827) (lf 6644129827)) (lf 175925887369248) (lf 59930162520101) (lf 3195157))) (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (node (lf 25841543503907) (lf 139654083887216) (lf 25841543503907) (lf 25841543503907)) (lf 120410282221763) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 3506547) (lf 47832446984211) (lf 47832446984211)) (lf 132503030833321) (lf 119311307415701) (lf 132507192074417)) (node (node (lf 237595) (lf 1105937) (lf 237595) (lf 237595)) (lf 105016045559963) (lf 6376087631) (lf 141304358756543)) (node (node (lf 3020234789) (lf 138548666662936) (lf 3020234789) (lf 3020234789)) (lf 13624729795) (lf 1044961022799544484) (lf 3408159))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 155655) (lf 155655)) (node (lf 95119098552483) (lf 117659019165736) (lf 95119098552483) (lf 95119098552483)) (lf 55530505150531) (lf 56631493189671)) (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 11611234467) (lf 14698537163) (lf 16980517101)) (node (node (lf 87421443301523) (lf 3424633) (lf 87421443301523) (lf 87421443301523)) (lf 450611) (lf 14295793812) (lf 141303419314385)) (node (node (lf 237589) (lf 11275395112) (lf 237589) (lf 237589)) (lf 105015911276699) (lf 6376054815) (lf 140203706269886))) (node (node (node (lf 172037) (lf 3260715) (lf 172037) (lf 172037)) (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 1630279) (lf 132506789404901)) (node (node (lf 1712273) (lf 3391835) (lf 1712273) (lf 1712273)) (lf 7315234853) (lf 15906480325) (lf 1957999)) (node (node (lf 18143619768341) (lf 3473789) (lf 18143619768341) (lf 18143619768341)) (lf 3422855189) (lf 999917878962077846) (lf 1859763)) (node (node (lf 10805829787) (lf 16107233392) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 1144036915530088654) (lf 3293443))) (node (node (node (lf 1122313) (lf 3473719) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 136353669906516) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8486466157489704943750) (lf 16712081641)) (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 16040714443) (lf 132507192058063)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 6376087579) (lf 1153058409375531192)) (node (node (lf 270361) (lf 14228267092) (lf 270361) (lf 270361)) (lf 140200551866551) (lf 13060754226330580041762) (lf 3260685))) (node (node (node (lf 1286277) (lf 3359043) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 126459138850916) (lf 128105521160359) (lf 128105521160359)) (lf 15638143185) (lf 130857723248810)) (node (node (lf 954846693886673028) (lf 3342703) (lf 954846693886673028) (lf 954846693886673028)) (lf 3288719401) (lf 6107619411) (lf 62129722499121)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 136351858475160) (lf 8389353549) (lf 16980476092)) (node (node (lf 15235063971) (lf 17046839422) (lf 15235063971) (lf 15235063971)) (lf 5033730115) (lf 1603336999258325028) (lf 3277079)))) (node (node (node (node (lf 1204357) (lf 3211559) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 131952670539816) (lf 774711505958748292) (lf 774711505958748292)) (lf 11953940561512599404548) (lf 13208364209366475784230)) (node (node (lf 1433759) (lf 3375445) (lf 1433759) (lf 1433759)) (lf 12550791339) (lf 5167996997) (lf 15906676941)) (node (node (lf 118208171548823) (lf 3539321) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 52232641372183) (lf 9445818464107210014896)) (node (node (lf 10805813397) (lf 12483354682) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 69825364451415) (lf 141304224751857))) (node (node (node (lf 1220741) (lf 3244337) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 119859250413626) (lf 96218610196643) (lf 96218610196643)) (lf 56630687948871) (lf 136905372803303)) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 6376005711) (lf 69826572574799)) (node (node (lf 1261021641035644936) (lf 3383707) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 169328146415636) (lf 119311441764505) (lf 3080313)) (node (node (lf 10671579287) (lf 16912539772) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 1144036915261587614) (lf 3449251))) (node (node (node (lf 6198790635083801870468) (lf 3391803) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786663433) (lf 125358687682646) (lf 26940786663433) (lf 26940786663433)) (lf 13356277897) (lf 9150666052579048063144)) (node (node (lf 1946329107) (lf 3408231) (lf 1946329107) (lf 1946329107)) (lf 11879702699) (lf 8781650092566125297862) (lf 17114718439)) (node (node (lf 7969822190145161560200) (lf 12214255621) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642742935) (lf 122610245001371) (lf 8523833435)) (node (node (lf 1335331) (lf 14630920282) (lf 1335331) (lf 1335331)) (lf 140200551833759) (lf 15369789603) (lf 3211535))) (node (node (node (lf 1679517) (lf 3490115) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 139653278580836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1044953874094915720) (lf 1941613)) (node (node (lf 30238247673875) (lf 3457393) (lf 30238247673875) (lf 30238247673875)) (lf 62125695672361) (lf 6107586579) (lf 1657386792661942320)) (node (node (lf 120409073901723) (lf 16643981317) (lf 120409073901723) (lf 120409073901723)) (lf 11585104750433446281258) (lf 1024077) (lf 1720444884832075870)) (node (node (lf 12013887651) (lf 116558433779736) (lf 12013887651) (lf 12013887651)) (lf 5570617411) (lf 128108474425541) (lf 3473689)))) (node (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 102266795671606) (lf 1368103) (lf 1368103)) (lf 117111747289283) (lf 128108608643271)) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (lf 3288703019) (lf 630853) (lf 139104396091621)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (lf 3959840787) (lf 1540282755446259734) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 14362402902) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 69825364418591) (lf 141304157634800))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 15503777987) (lf 136904835915945)) (node (node (lf 5570224147) (lf 3473761) (lf 5570224147) (lf 5570224147)) (lf 15906250925) (lf 7449731143) (lf 13503521126143398363182)) (node (node (lf 119307817394327) (lf 3506559) (lf 119307817394327) (lf 119307817394327)) (lf 30239992635415) (lf 16711885013) (lf 141303956185305)) (node (node (lf 14966579351) (lf 10201735192) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 663585) (lf 3383707))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 1333088032240467976) (lf 138552827412566) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14564253833) (lf 15906660555)) (node (node (lf 5704458261) (lf 3539303) (lf 5704458261) (lf 5704458261)) (lf 11745452199) (lf 12396716465226540220432) (lf 17114718383)) (node (node (lf 50031738740763) (lf 14227767301) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552431766) (lf 14698496154) (lf 2072701)) (node (node (lf 6644080675) (lf 15436226662) (lf 6644080675) (lf 6644080675)) (lf 4094042145) (lf 1859779) (lf 3326223))) (node (node (node (lf 385041) (lf 3342661) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1486237360290627659) (lf 68727060930637)) (node (node (lf 47832447000599) (lf 3391859) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526761) (lf 46734814781461) (lf 132507192107185)) (node (node (lf 1286173) (lf 17046683653) (lf 1286173) (lf 1286173)) (lf 11585104749883086422042) (lf 12839492371139302883356) (lf 210015244632158)) (node (node (lf 2751766563) (lf 126454038577176) (lf 2751766563) (lf 2751766563)) (lf 13356277955) (lf 130307497435301) (lf 3195163)))) (node (node (node (node (lf 1597603) (lf 3522857) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 125356540198966) (lf 56628003282983) (lf 56628003282983)) (lf 15369609413) (lf 8781695141208057757862)) (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (lf 3288703013) (lf 13758980293) (lf 139104396091565)) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824099) (lf 122609976533143) (lf 811091)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 140202699612367) (lf 3219847))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 119860995244116) (lf 127005875298467) (lf 127005875298467)) (lf 118211393151171) (lf 132506789388457)) (node (node (lf 10403094675) (lf 3309923) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 14966989007) (lf 17114734831)) (node (node (lf 119309428007061) (lf 1106053) (lf 119309428007061) (lf 119309428007061)) (lf 170427993604118) (lf 1117012018962530456) (lf 140754200363224)) (node (node (lf 2214846489) (lf 12215001142) (lf 2214846489) (lf 2214846489)) (lf 138551150198940) (lf 6778806339) (lf 3326217))) (node (node (node (lf 9887797121271134814212) (lf 3473729) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 92919941079177) (lf 131956025983066) (lf 92919941079177) (lf 92919941079177)) (lf 14027366537) (lf 16040878251)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 5839167571) (lf 1974385)) (node (node (lf 87421711769747) (lf 14630469637) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297241) (lf 1024091) (lf 141304224653501)) (node (node (lf 87650737709102135901454371) (lf 16644186232) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 21475229728) (lf 55531981545509) (lf 3227925))) (node (node (node (lf 647215) (lf 3342663) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 138555109113976) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13758980291) (lf 13429734148748914294828)) (node (node (lf 47832447049751) (lf 3539315) (lf 47832447049751) (lf 47832447049751)) (lf 797232803100295312) (lf 14497259716) (lf 141303419363505)) (node (node (lf 2214830101) (lf 1187975) (lf 2214830101) (lf 2214830101)) (lf 103916399648939) (lf 8523604059) (lf 140203773386943)) (node (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (lf 15235342531) (lf 1062975421309026468) (lf 3359011))))) (node (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (lf 55531042021443) (lf 61029808136231)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (lf 12550774955) (lf 14698504387) (lf 16175177933)) (node (node (lf 100615582834835) (lf 3449251) (lf 100615582834835) (lf 100615582834835)) (lf 483379) (lf 1761367) (lf 141303419314353)) (node (node (lf 499741) (lf 12214255623) (lf 499741) (lf 499741)) (lf 105015911211163) (lf 8523604047) (lf 141304359002361))) (node (node (node (lf 303109) (lf 3309867) (lf 303109) (lf 303109)) (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 47834057990211) (lf 136904835916005)) (node (node (lf 1204243) (lf 3178845) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 1062963875027697860) (lf 69826572574823)) (node (node (lf 13745439023113) (lf 3506557) (lf 13745439023113) (lf 13745439023113)) (lf 4093943829) (lf 122060220711062) (lf 1851570)) (node (node (lf 10805829783) (lf 16643981319) (lf 10805829783) (lf 10805829783)) (lf 499757) (lf 1004422578034032798) (lf 3326211))) (node (node (node (lf 9739988966106397196292) (lf 3506487) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 138552693194836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027382981) (lf 136905372803241)) (node (node (lf 801725406134829203) (lf 3506533) (lf 801725406134829203) (lf 801725406134829203)) (lf 3154468903) (lf 14966972615) (lf 132507192058031)) (node (node (lf 7969822190145161576596) (lf 10201636888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 6107586635) (lf 8523849851)) (node (node (lf 88521357631641) (lf 14362001425) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866543) (lf 15504023779) (lf 3293453))) (node (node (node (lf 1417349) (lf 3391811) (lf 1417349) (lf 1417349)) (node (lf 101716705222821) (lf 131956697071716) (lf 101716705222821) (lf 101716705222821)) (lf 1044953874766020804) (lf 130857723052202)) (node (node (lf 954848892909928580) (lf 3375473) (lf 954848892909928580) (lf 954848892909928580)) (lf 62125695688745) (lf 5839151171) (lf 1657386792662171728)) (node (node (lf 120409073885339) (lf 15436128358) (lf 120409073885339) (lf 120409073885339)) (lf 136351858360472) (lf 696397) (lf 140754468831420)) (node (node (lf 11476983971) (lf 92369177608216) (lf 11476983971) (lf 11476983971)) (lf 5570601027) (lf 13134568224772871192612) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3227943) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 136350717116456) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 13758931139) (lf 1612345298024710182)) (node (node (lf 1695903) (lf 3391829) (lf 1695903) (lf 1695903)) (lf 12550758563) (lf 7315497035) (lf 15906676909)) (node (node (lf 118209782161559) (lf 3162491) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 1540282755446358086) (lf 8892402629997261095088)) (node (node (lf 12684894365) (lf 14227767303) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 52232909938719) (lf 141304291885304))) (node (node (node (lf 1351813) (lf 3260721) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 125356808634426) (lf 100616656707747) (lf 100616656707747)) (lf 12027664488512300269574) (lf 16175145191)) (node (node (lf 5570207763) (lf 3375457) (lf 5570207763) (lf 5570207763)) (lf 15906218155) (lf 7449747535) (lf 69826572574767)) (node (node (lf 1261025489527685128) (lf 3408255) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1387141673934684180) (lf 16711885015) (lf 3080313)) (node (node (lf 12819095707) (lf 17046683655) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 778321) (lf 3482023))) (node (node (node (lf 237585) (lf 3440955) (lf 237585) (lf 237585)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 14564335815) (lf 16040960227)) (node (node (lf 46731190509587) (lf 3424615) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 1712209) (lf 16040911055)) (node (node (lf 1269787) (lf 12214902838) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 14899962058) (lf 8523833403)) (node (node (lf 2617548835) (lf 15301640209) (lf 2617548835) (lf 2617548835)) (lf 860289795624386718) (lf 1892579) (lf 3244303))) (node (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 131956831289446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044953874766020744) (lf 68727060930661)) (node (node (lf 47830433718291) (lf 3482023) (lf 47830433718291) (lf 47830433718291)) (lf 7583703085) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 120409073868947) (lf 16644087928) (lf 120409073868947) (lf 120409073868947)) (lf 11585104750433446281242) (lf 1024029) (lf 210015244730478)) (node (node (lf 15235113123) (lf 117657945423896) (lf 15235113123) (lf 15235113123)) (lf 6644359235) (lf 130307497681093) (lf 3490073)))) (node (node (node (node (lf 1597575) (lf 3408169) (lf 1597575) (lf 1597575)) (node (lf 30239321546787) (lf 116560447045686) (lf 30239321546787) (lf 30239321546787)) (lf 125907840311491) (lf 131407143297191)) (node (node (lf 139273) (lf 3539285) (lf 139273) (lf 139273)) (lf 3020251173) (lf 7315497029) (lf 132507057823949)) (node (node (lf 118209782210711) (lf 3277179) (lf 118209782210711) (lf 118209782210711)) (lf 12550856883) (lf 12617996332616565440534) (lf 1007715)) (node (node (lf 2214846491) (lf 14630469639) (lf 2214846491) (lf 2214846491)) (lf 499771) (lf 122610245099727) (lf 3162371))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 14430101703) (lf 15638257833)) (node (node (lf 5570256915) (lf 3490145) (lf 5570256915) (lf 5570256915)) (lf 12684992677) (lf 7449862223) (lf 13503584177088541343790)) (node (node (lf 101715094462601) (lf 3539327) (lf 101715094462601) (lf 101715094462601)) (lf 170427993702438) (lf 14564368537) (lf 141303956185273)) (node (node (lf 14966841503) (lf 11274616849) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 193520355377184) (lf 3178761))) (node (node (node (lf 368669) (lf 3375425) (lf 368669) (lf 368669)) (node (lf 1333091880732508168) (lf 139652339056726) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 15637995657) (lf 15906660523)) (node (node (lf 5704491029) (lf 3178861) (lf 5704491029) (lf 5704491029)) (lf 12819226795) (lf 16174948559) (lf 140203773452495)) (node (node (lf 50031738707987) (lf 14228168788) (lf 50031738707987) (lf 50031738707987)) (lf 855784546461073558) (lf 122060489179290) (lf 8389615725)) (node (node (lf 2886000675) (lf 16107044881) (lf 2886000675) (lf 2886000675)) (lf 21475328048) (lf 1859747) (lf 3522835))) (node (node (node (lf 647185) (lf 3162439) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 136355548954736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113813212455107) (lf 68727060930605)) (node (node (lf 30238650327059) (lf 3424627) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849709) (lf 5704818709) (lf 141303419363561)) (node (node (lf 2214830107) (lf 17046741118) (lf 2214830107) (lf 2214830107)) (lf 105016045559987) (lf 1826911) (lf 141304358887647)) (node (node (lf 55528088969251) (lf 131951596797976) (lf 55528088969251) (lf 55528088969251)) (lf 13624713411) (lf 1062977070778040516) (lf 3244315)))) (node (node (node (node (lf 873787397950718084) (lf 3162411) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628540153895) (lf 126456051843126) (lf 56628540153895) (lf 56628540153895)) (lf 15369674949) (lf 1044962122311188646)) (node (node (lf 1187977) (lf 3473751) (lf 1187977) (lf 1187977)) (lf 4094042157) (lf 15906480331) (lf 139104127590605)) (node (node (lf 7896026205551489900678) (lf 3391869) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12550824083) (lf 122060287959238) (lf 811059)) (node (node (lf 6375596059) (lf 15435874311) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 140202699612319) (lf 3227907))) (node (node (node (lf 1237127) (lf 3359031) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (lf 127007486173379) (lf 16712016101)) (node (node (lf 12013707411) (lf 3375461) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 16040730831) (lf 16175194319)) (node (node (lf 119309428072601) (lf 1187845) (lf 119309428072601) (lf 119309428072601)) (lf 105015777091763) (lf 1794139) (lf 140754200363192)) (node (node (lf 270367) (lf 12482723857) (lf 270367) (lf 270367)) (lf 138551150084252) (lf 6778806307) (lf 3178765))) (node (node (node (lf 1286289) (lf 3506497) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 136354072559706) (lf 128104447402149) (lf 128104447402149)) (lf 15638143173) (lf 16040681643)) (node (node (lf 117108525670547) (lf 3211631) (lf 117108525670547) (lf 117108525670547)) (lf 16040583343) (lf 6107603027) (lf 62129856946257)) (node (node (lf 102815008792731) (lf 14630821978) (lf 102815008792731) (lf 102815008792731)) (lf 136901614182553) (lf 745501) (lf 17181941996)) (node (node (lf 11208532131) (lf 16912449553) (lf 11208532131) (lf 11208532131)) (lf 175925887369248) (lf 59930162274341) (lf 3277077))) (node (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1342104577880981547) (lf 139654620758136) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 14698520779) (lf 13429788193594314162220)) (node (node (lf 84022336846697872777953286) (lf 3252619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1080961229026328720) (lf 118761551593620) (lf 141303419347177)) (node (node (lf 4093911069) (lf 10200743943) (lf 4093911069) (lf 4093911069)) (lf 103916399648923) (lf 6376087583) (lf 140754603065566)) (node (node (lf 6778331173) (lf 100066832859176) (lf 6778331173) (lf 6778331173)) (lf 15235375299) (lf 1062977070777794724) (lf 3391779))))) (node (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 125355600674856) (lf 125905692565667) (lf 125905692565667)) (lf 55531042086981) (lf 1612349146651181126)) (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (lf 102816082649251) (lf 981897982156300482) (lf 16175177901)) (node (node (lf 118207768879251) (lf 3473785) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 52232641470487) (lf 141303419117745)) (node (node (lf 10537361557) (lf 12214919222) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 8523603999) (lf 141304359002353))) (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 88858040197222780681601030) (lf 116560715481146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 56630151012419) (lf 15638257893)) (node (node (lf 1543675923) (lf 3277149) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 1695823) (lf 62129856897103)) (node (node (lf 18143619768329) (lf 3539325) (lf 18143619768329) (lf 18143619768329)) (lf 169328817618980) (lf 14564384981) (lf 2039929)) (node (node (lf 12819112095) (lf 16644104312) (lf 12819112095) (lf 12819112095)) (lf 499741) (lf 1144036915530088606) (lf 3350935))) (node (node (node (lf 9740061023700435124228) (lf 3522871) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1384489) (lf 139652204838996) (lf 1384489) (lf 1384489)) (lf 14564253893) (lf 16175145129)) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (lf 7449468971) (lf 16040714439) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 11274616837) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642841239) (lf 6107586587) (lf 8389615707)) (node (node (lf 88521290514576) (lf 14362484822) (lf 88521290514576) (lf 88521290514576)) (lf 140200551866527) (lf 1876195) (lf 3326221))) (node (node (node (lf 1679493) (lf 3424579) (lf 1679493) (lf 1679493)) (node (lf 101716168319113) (lf 136354743648356) (lf 101716168319113) (lf 101716168319113)) (lf 972891882010476680) (lf 129757540335786)) (node (node (lf 954848893111279748) (lf 3408241) (lf 954848893111279748) (lf 954848893111279748)) (lf 7583703087) (lf 5839151123) (lf 1657386792662171696)) (node (node (lf 102815008776339) (lf 16107044869) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 1024085) (lf 2089087)) (node (node (lf 12013854883) (lf 100065759117336) (lf 12013854883) (lf 12013854883)) (lf 6644342851) (lf 1603340847750348836) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3260711) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 138549740404776) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14295802051) (lf 1612349146650951718)) (node (node (lf 1695919) (lf 3424597) (lf 1695919) (lf 1695919)) (lf 837765199746654370) (lf 663629) (lf 16980484301)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 1540282755446358038) (lf 9445818464107209818288)) (node (node (lf 12684861589) (lf 14228185172) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 69825364451359) (lf 141304291885296))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 126456320278586) (lf 127004935774371) (lf 127004935774371)) (lf 12027736546106338197510) (lf 132506789404841)) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 5302214727) (lf 69826438291535)) (node (node (lf 1261025489527668744) (lf 3441023) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 169328817504276) (lf 14564384921) (lf 3080313)) (node (node (lf 14966579355) (lf 17046757502) (lf 14966579355) (lf 14966579355)) (lf 8389107757) (lf 778273) (lf 3514795))) (node (node (node (lf 368657) (lf 3473723) (lf 368657) (lf 368657)) (node (lf 10920688686960707141640) (lf 131955757547606) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 14027382921) (lf 16040960203)) (node (node (lf 5704425491) (lf 3457383) (lf 5704425491) (lf 5704425491)) (lf 12819243183) (lf 7583965263) (lf 16040911023)) (node (node (lf 32437539397651) (lf 12482723845) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552530070) (lf 14899962010) (lf 8255135803)) (node (node (lf 2885984291) (lf 15302008932) (lf 2885984291) (lf 2885984291)) (lf 1144019321196232862) (lf 15504007363) (lf 3260687))) (node (node (node (lf 918828892453732484) (lf 3195205) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1044953874766004360) (lf 62129722662989)) (node (node (lf 30238650343447) (lf 3539313) (lf 30238650343447) (lf 30238650343447)) (lf 7583703081) (lf 5704933445) (lf 132507192107241)) (node (node (lf 837756402579759250) (lf 16912449541) (lf 837756402579759250) (lf 837756402579759250)) (lf 11585104750433446215706) (lf 8389304397) (lf 210015244730462)) (node (node (lf 8338730055520019054755) (lf 119856968712216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6644392003) (lf 130307766132933) (lf 3522841)))) (node (node (node (node (lf 1335443) (lf 3424553) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 117659958689846) (lf 56627600613411) (lf 56627600613411)) (lf 125908377182403) (lf 1071984270166999238)) (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (lf 4094009387) (lf 893005) (lf 132507057823917)) (node (node (lf 6715326495144419672198) (lf 3309947) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388643) (lf 122610110881991) (lf 1007699)) (node (node (lf 2214846487) (lf 14630838362) (lf 2214846487) (lf 2214846487)) (lf 4094124077) (lf 140202699612375) (lf 3187075))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 15503843527) (lf 136905372803301)) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906218149) (lf 14027448523) (lf 13503584176538181550126)) (node (node (lf 119309428007063) (lf 1105925) (lf 119309428007063) (lf 119309428007063)) (lf 170427993702422) (lf 136903762026649) (lf 141303956054201)) (node (node (lf 1318945) (lf 11275477032) (lf 1318945) (lf 1318945)) (lf 103916332482716) (lf 1859683) (lf 3211529))) (node (node (node (lf 630813) (lf 3408193) (lf 630813) (lf 630813)) (node (lf 1333091880732491784) (lf 125358956118106) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14564335813) (lf 15906463915)) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452267) (lf 16174948557) (lf 140203773452463)) (node (node (lf 10404224882845128286226) (lf 14362001413) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 745557) (lf 8389615677)) (node (node (lf 3422871587) (lf 16107315312) (lf 3422871587) (lf 3422871587)) (lf 21475328032) (lf 1876069) (lf 3178773))) (node (node (node (lf 385055) (lf 3211591) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (lf 13893214411) (lf 68726792429645)) (node (node (lf 47830836371475) (lf 3473779) (lf 47830836371475) (lf 47830836371475)) (lf 132503030849705) (lf 1531270608053633044) (lf 132507192074449)) (node (node (lf 1946378261) (lf 1187847) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 6376087639) (lf 141304358887615)) (node (node (lf 6778298403) (lf 136349643374616) (lf 6778298403) (lf 6778298403)) (lf 15235326147) (lf 1062977070778040484) (lf 3277083)))) (node (node (node (node (lf 1089541) (lf 3195179) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 131953610063926) (lf 30239724199971) (lf 30239724199971)) (lf 125908377247941) (lf 1071984270166769830)) (node (node (lf 1319057) (lf 3490135) (lf 1319057) (lf 1319057)) (lf 7315267629) (lf 14027432133) (lf 139104127590573)) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 837769598262853778) (lf 122060287959190) (lf 679987)) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (lf 4094124061) (lf 140202699579599) (lf 3260675))) (node (node (node (lf 1368199) (lf 3408183) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 127008023044291) (lf 136904835899561)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 13893198023) (lf 16175194287)) (node (node (lf 119309428007049) (lf 1089553) (lf 119309428007049) (lf 119309428007049)) (lf 101717107957927) (lf 6376087635) (lf 140754200232120)) (node (node (lf 2214830105) (lf 12483436602) (lf 2214830105) (lf 2214830105)) (lf 105015911309487) (lf 6913024067) (lf 3195149))) (node (node (node (lf 1417361) (lf 3522881) (lf 1417361) (lf 1417361)) (node (lf 101716705222823) (lf 138553095848026) (lf 101716705222823) (lf 101716705222823)) (lf 14564237449) (lf 15235375275)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 5704933443) (lf 62129856946225)) (node (node (lf 120407194837147) (lf 15301640197) (lf 120407194837147) (lf 120407194837147)) (lf 101717040758936) (lf 8389353557) (lf 140754468831420)) (node (node (lf 11476967587) (lf 16912621692) (lf 11476967587) (lf 11476967587)) (lf 1597507) (lf 1603340847750594628) (lf 3211543))) (node (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 139654889193596) (lf 102816082665643) (lf 102816082665643)) (lf 120410416439491) (lf 13429788191944442740780)) (node (node (lf 84023517438318590189256710) (lf 3375481) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1080961229026295952) (lf 14497259668) (lf 141303419347153)) (node (node (lf 270365) (lf 10201653272) (lf 270365) (lf 270365)) (lf 103916399583387) (lf 6376054863) (lf 140754603065534)) (node (node (lf 6778363941) (lf 102265856147496) (lf 6778363941) (lf 6778363941)) (lf 1017924579749298371) (lf 1892455) (lf 3522851))))))
set_option maxRecDepth 524288 in
private def p2314263 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xcac41887b31252147c2ba876f12e61e142cb8c2512dd311658b850c9887241444d4c419256225a55ec53712a62ea455e8bfc97772eec1294c3f804a008461ec2ef04ad30ee2d783da983b232445e4bab8c7a18c460e8baa987318ac31b8c20983b258c60e895e986f19143c74c358bca257a619c6830eb930c62e38724985f0ea44b74be1804a008c1818b689797171c5b3c6810bed1fb62558be08fa72d9c4b5802300421cb448487af0fda307a3d3c07d0f4e1f4a5b3cb67179530b63b98c2987b61b842da4bfb87420db25e5cbcb1852070c5f88bfb07522fc2614c1c3185130ae391866298530084011812f0fca1ecc4948bf1075225bc3c28c2797fa25ca5e5cbcb16cf1c6401280230042070c0978b670fcd30864b18c1312bd2f2e4ab8bcb0a52254c0138025004600840e1812f0fce1ea4446c833111a0cac600c71f09ed2f2e074895718422f2a5fdc39318012f2e011802117961eb43f58c1e97971cec40c8bfb17562f2c4a54c258ab6256a610c9570a5a008c0108c2112e61e144b781c3025e1fa43d5885918470ea41eb4c2192ae03a40118021038604bc3f287b312522e2c28f4c1f838604ba60ecbf91825306e0b6839090371ec440d4c198d021c3260bc6af0ed5205e4828816982b16143b94c13804e009459e4c11883a17d234dc6990d35303e5468834981b1a94605c5b90c0d30262dc860c980f2ea44a94c058b721a943044c03846a1862600c76112dd2ffe18a83c307152ff62c0876e97f7009c01280210e7e1cec1ac86430c6218f44a3896712c6257c17785b904ae178c5fccbdb10292fde2cf86d50ef92fd621c861697e72d344564bf1804a008c010812f065e2fbe5ef87e697db0b640484abd957a24a25f5c62b0e752fa6211860697cf2f7c42b4be58fda2f8e3d789090e592f86256876a97570094010864917552f7e48f883297bb2db43b54bcb8a5a2f2a5edc91f117d1a6e34d806e97b322dc3f64bd78e521a945a84bd5978e1caa5e9c6430e752f4620c84fa979f20f45e6c92b10a92f2e39d8bc596222f125e4c7ab12051fc648787f0978f240c4828858978b258c324821d128d2f0e0da83d097831dbc25a876c977f0f5c5dec3930ec11f2e03e81590f961fce48987f297770094010821d04ae258c177862b12cd2ee63368b08976f2eb44184bb58b022ec25d9c4850aa52ec63968baf969e1dba5d6c7b312521dba5d5c253128d2ea6013802317412e9e368877c974b241c5d1cadd0c112e8626d84f6973f13dc4a94b9d8f5a20625cdc5951733120c2aa4b97882613ea5cac69f00dd2e4e4808b91923e24725c7c5290e812e36294873e95e3094c5788928971715d43b74b898a5a1cea5c3c02500460c0c1958335170b2a8c4184b838af61dba5c0c5750a3d2cee59d881896ff16642924b2b965620f25bec6a30c312dee571832696f31aec3be483b8f6220ea5bbc3b50ec52dd627b8b7111192dce3d989290ed92dc63d48b6f92021cb25b6cb4f0e592dae3b7897296d31cbc4808b67923e20cc1954b658f5e224a5b1c7a9117e178a5b0c4230a412d7e27b8891918623b44484b5d923e22325adc3a916092d661958b578bc62d56564883696a71a94582876c96a31db45a7c8ff169b24ac4944b4b8c0e2d2646488fe968f178c5a2cae50e5d2d0e481890511d12d062cb8524967f1e840ac4b3d8b72178a59dc8ed120d2ce63cb881d04f52cde49b801f166b0c6418b801c901b23f44064b33872a0daa598c6b90c312cbe1b588498f662122596c93d126e0f041df809096571ecc47f872e96530c14593c02500460caa592c43916292c7e12b8b1f10312c8e20e846e9643189439d4b1f8f5a241c3974b1d8d121d7a58dc5330e752c66215850d096a181a58bc89b120a24ba43cc7cd11fa21e22c4c4e30b1210ac2864b158a4e1482589c6c10e212b8e397882395c620ca3d0c7f70f42208c13d4b11887214b42904b0f91be208a586c30507420c9a585c303043a0cac3068831119324ac4644b098b721782583c5290a3d2c161818929125e1ecc3d5883110aa210419483d702460cda34bc5f90bee128c34b806e95ff131c57f4b03851a19a2580c6b90cd12bfe16e809095fb1e243be4afb8ba2007257cc49d0aa52bde38a82ef043a07f43048af584a22bce4648af19256204a577c49d0eb92bb61be854e95d7172c3924ae98d8e2b9e3c3877c95cb22fc571c91f12012b8607d80f915252b7e4218add91da233a56dc32715b307c42fd4ad781821c9256ac3c70b421e0a569c0c706552b461c581b50a9d2b3e0b6854e959b10142ef4acb920e177c564c7ad11852b1e0798336958b087419a4ac38f5220cc1944ac18b9a1c9255fc6bb0efd2af63d9888a957720c43d988970a192aa600481ff15512ae61da8a9e956f198c33482b9093a01ba55ac2d903dd2ace3e587bf80b61e6e3cd87be95631e5c0678aaf8f2a0022556c5d3090a199a555c0091553016c3ca890f0f792a9e19a8aa591fe2a8e495883c95431f244878884953f1a44347806e953b120c2cd854c95371c8c5414a998cda2a5e1d48758952b10e428e447f88fe0ffa549c223044a2a46004807d0f32244c3e54a8f8f9601f2546c7ab12412a2e478892b11fd2a261fb83f50cc12a1e1ab8148950b04342904a83846a1872540c02b0176061c0b7807f00dd) (ReplayFast.packedGroup 6 0x1cb44ed4cf58f1a1c3a679c39b137d33c63528bdc99df206c12b4ced813e0274086835b02912c0e2ea8b0296c303a45b04ceb86060c9a64dc423193533a60638ce499431e1c6504ce7821a22fa672c4010a01338e0fe8b0899c307f42f14cdf8cb60e4266ec0a301421e2c66dc62b0e213366669870e99af1a8c3b54cd58b9a274a669c66b0bbd21e643c807c99a3028c04e84390c6214b42364ccf8a5a1d02666c0d30655332e10e860899931dbc663c335198b24bc420c9051081330e4978cc1920a233265fc5cd0cc132f6341875e997704340a44cb980be25040f0820a996f227c45b8844996b226448f88f29967028c04e808312f601844a08443084211a257dc97b1282173c57d4cb18b8a1c92657c2ef04a932b626d8ca899571b2c3bf4ca98e5e143c653cc4111fd1ebe44f80f306161ebc4228336994b0e544df4ca381e6143a5f1cbe3113d1ece3d988970a1d325e64b83289943028c05086bb193f1a0c3874c9d85de1b9a64dc6a30c0d32665c2833698a3028404e835918a1325e6208830992b0d641a84c9387261d8a648c1bb0b69323e5a285e095171c84545872e991b08ec3104c8b83860f5a644c7870eb9217e1eb87b18f62217a643c393018e0cba642c5810ed52a3654688c099070d6413a4c81866a09241ea4c7f89ca1e5a63ec66b0ec531ee10e860c98f3137c2708aaa849b09340974c77866e04b441ec83d12561f9263ac1bf01a204a2639c00910161e66489879898e3070c1ee4ab3956601f2637c2a105360f72636c0f3067131ae181833698d306f41ed4c6781a20ca25d0c0d3174131961ca83d698c709bc3518c618426182262fc305072a0c9a589c0a301421e1c5894c5d8c6a185a3dec7bd00b5316e13789b696bf0c243cb4aaf96be177a3cbc797155d3166069832898af01f435987d11156238243ec90f10f90eee1fa849b08410ee61dd8069077131562dc86b914dd314e060811698a308d41394c4f8d8a30d611c8618965b11045964c2f8b8a17e2461ca550a52291a419c51f089a149240cc4370c2d1eb661788328f5320644a388930f5a1ea245fc52b0a411ea6013802500461cb4461890112ce1ea441988bf065e0cac1c983a90e3a25bc3af866b0d2630d261fc6b90c2d30e621c852097c318b430c4819912630fc4ab87d31286206429a8b1f963e254a40cc7d3128601240748c390292051c0c58893127a071c5f0808d0e5a252c485883b10312e1e0c58b870a3d30fe3e98943009230e43e9894301d214bc0a4851f0352051c0c5893d038d30e63e9894311260d5c613cbe1129530963a5876e96d708ac138488d97921ca23d6c893004a008c3d6871916d11eb644987ad12a62dc44464b2d8d86185a3d6c7ad11262f844a580e9004a008c59689570e5a23fc48087b30f5224a4419832b16520c044a7834f0786309a596c89317c2252c3e9894301d214ac290851f098a2b8c40cc0e916591eb64498be112961f4c4a1802500460d5c4a3881912ae1cb4461890112ce1ea4419832f075225bc3c389730b021eb240cc7d3128603a4295851f0aea1eb644980e9004a008c010872b11fe240448387b30f521eb4494883310320cac594825306020c0c4a7821312960d541e18b6a9757108c3104b9f8c32084c19a4b1f8e5a2ea45ae8900957b107428048c3804a00841778b1e91272af44b587d31286230c38c80250046224c29c832b10661ea439f881506b60d744a58bab128d224e38c8717004e0094011832b10721ebc39d8893173d230e4b58abd0e321c540138025004630941958833106e1ea43d68815118630e42f1896712be18fc61f8946984b2af438c871712d61f4c4a18027004a008c612832b10721ebc4498741173f14dc5cf4c3d8b9a185a612c96b157a1c643e98943004a008c010835d128e0cac41987a9102a215c61289730e8a25bc3c58c3d12cd31361098350980f2d3448d4bbb8a621d0255ec96b157a1f4c4a18bbb12ae301c625c5390e7d301e012802306b60d744a5894706060cac41988390f521ebc40a889317561cec29b8c06978b1aec57e4bbb8fa6250c298873f0fa6250c298802500460d6c1ae894b128e0c0c19588330f52205439d8bab804a00845dd46e98cd61ba25c3c1a9038d2af64b58abd17892cde3d4883316192af63e98943166e14dc4a9856712de1e1455e8972966f2e1c01280231896252c59b89531752224c3d788390e820cac1808baa966f312c4a58b87004a008c3a08b370f0a25cc5d58301065620c4624c7b312522ff25d5c0e906a2084c5d54b37804a008c4b78c4907521e241978967106a1eac4908a9909f6257c20b85eb166e1c92625cb87004a008c181832b106220cc41a87b30f521eac494885712422ff44b987850f1230944b789670e82251c54c863f12bd30be48f8814970f1f4c4a1802500460d6c1ae87351296251c181832b106220cc3d987a911e224a442b8c2512e61dbc2838b870eda1c84109821d0d4616dc30c8962984b1e244b382ef0f0a30bc1ea4bc592d61f4c4a180e912ae14c46128bc4911b009c012802311192f163a08025004618f43188bab12be258c1098bc51826252c46183510f5a0c0441b832a965b0094011832b16520c044a78b2d069d3126012802312de1e3c1d48c39188f2d541974c258fa6250c29880e9004a008c1ad894b0606)) (q (ReplayFast.packedGroup 6 0x76a3e3c7fb03b506863fc81a0816f1f5405b407d8fa201f23e1c7cf00f9016e3e3805a8f831f0402d47a58f86016a004c7a500111e8e3d180088f3f1e7c004479d8f3a002260ec5b918392b8601a8ae0952700dc5494795804a1e526d0c5b91b4138a62e38e289ae714cc6b947718e9a1dc2728c7850eb9393e3a68bfc8e870d743a14dab808236aa6dac3171b6937961ae8de4989f174462740ff806a03fa580c5cd16010bc604c82f081af008c06b4e4d8e9a1db2100c0250401040601a810081fb00d407e4229806e08a2113c037044d10b601c842c885f00e4217440b804e102a204c02708110116010804489a7026c26940478042011a725c745152d39263a2876c9c8f18f46674df7855237da721c0a11c8533b62988cec9833188c60c4c518c663142629c03d18a5110e020844289b3028c26c40e180560382071c02b01c5039601580e485f7028417d42ff81420bfa0e4c09f0391012e01d804a95ff010457f4117807a045a08cc03d0231047601e811c823700f408d423f807e08fa08fc03d023d039e01580e685fb028417e4211805a08420e3c09f038d090e01f8242848b00fc1224241807e0902210c02f0841083e016820e841b00b4106420b805a082a6fcc02b1bf10eee01783ba9c8b18fc3a047958b7216fc2e0800904021e5448788009c870a9c17e4e4180da0ef271fc4830a9938f62ca854c9c771104310492992521db271cc4830cc138de24185cd0d9a198271ac5cd0c41132e24184ca9c672fcc2da491d923a1cb2718c049029538be485872c9c5b0c9c41ac905106938ae2c08e0c9c531a2c330849b0be9247648e89009c4f06bc1c54e258d0a1a1c0374e23953e1d7a710c28507111f263e4807c9c3f15d426685b49c3b181419a4e1b85460c9a70cc2c90669385e2c3876e9c2b060c19447c580b622ac3e24e138b163846271850c9c1f156c51d48eb91d623b44594e0d860603cc19c8cb70a25382e5c888989c13084c07483389c0f1d143ac4e058b7228f23ccc7990011380e14582de8f37016c3cd8828985730ac1c4487191fa21c2700c6a30d4a28fc21c8c3c9bff0b0419a4dfd85160e226fdc71f194521be489886e8e87192429c87429bf302ec0c380e49bef077c1074df5809205026f9c6cb0c3137c60f381e5071137be3358ded8b8e17da6f5c6a31bd3108c30b4de78b661bb26f2c0490a72052248ec91f123a1d626f1c5390e81378636587829bbf225c3944ddd844617043044ddb8c9214b43a14aa1954201f26ecc28d0711375e21885209bab10042f14dd38b2e1e0a6e8c4011b9f108c26684669b9b18fc39e4dcb8cda37126e4c649199d371e32487409a1b12041ff490389c628ea44bc8ff1256225c4818905125e34343b54dc58dce1d645c888e69b87106c2fa4dc187220e240c48ab69b7f19ac3314875921e21d26dec6cb147d36ee2f085e70b7610226dcc2350699233648288cd0c1136de185836c9b6b08ec1aa4db38ec236c62a7854d05720624577806e9b5f06c40da8b06979b070c65183d7179a225a6d6c729194e144a681c5930edd233e46688cf120a23b449788431a061db26d5c3c115fd36a638c8b7a9b4f15fc2da8da5895214326d1c06b00da0eda5c3c35b021a2e1c0a484550a4136863958b490c19367e185833491e723cc3904d9d840a17da6cdc78917a52fb601f8bec9ad30f0c6b44d998d920f143bf4d9785ee1b243884d95805600bc2804bd38a5a2f4a5f7cbef0651364e18283031425364629484fe9b1f0f2c2d087809b1307f46c48ce29b1b269c0484d8b836214925fccbf904a51f2648787c89b132d541934d878a66297260ec607183a177a6c2c02b031e1a6a65ac721196a14326c1c02b005e140a6c0c7930ef935fe0fc83a5060e0c9a6bec07d01fa1f3c46f87e29af70c141934d7987860d526bbc7850ef935d63c4873a9ae7190c6a14c858e8a32126b8c66b1adf0bbc3764d6d8146027421184669ad70bbc3754d69862a0d5260cc0a301421ae460c4d358a6634d2447c905111d359e1c387249183241446047e9920a1fa2585c1fd1615359632f85549ac716e46704d618a4e2a52423c861108d2d2e39485b91695357e32f83909abb1a9466a4d5b80fe01746acc0c302dd355e59a87249aab1b841ed4b35928225ec59a4d5380fe017418a831902dd35461d483289a9f0c543924d4d8d46198a5a8cb510e51352e19b87190ed935263c386c10ef9351e28686071a8b2b7444e4d43814602744bd808308da11bc20784429a832d3c3b54d3f9a5e216a64fc0a30142327a69ec9b70c9211b269dc143136534e605180a10cd61ae43864d37862a30c244dc9051136143269ac63d1647028c04e8b229a6724c4698c6eb1a5f23b44754d2d8c723042695c693014602843c586370e2534a60798ca31a4f32dc19b4d25872a0c141944d23866e2b8419a47cd8f9a01f2690cb4b0e51347e365877c993f1a8c64f4d1d8d72337268dc78716f134661818d1796560cda45ac8b711691eae3d580c7106a0ca268ac28d0721344e33685de9a231aec3c94d0f818e0ca2686c7170a1d342e38a860c9a1319ac2fb4d0787861dfa682cc411159340e38c83349a03191c4db4b7196e2247267fc66b0d761c3a67ec08300fe16aa63dc5b918f533ee493883b064d24a6494892b11c933e636c866099ef) (ReplayFast.packedGroup 6 0x24d43d88ec910962f7c18284ed072a3bf6645832906da0dac6bd83d502a205540e781f905c63bee06b8b390fad3aee767876e922b17142fa45a39d42168c76783671d7624545038a6b060a2ec4533876f125e24d441a88410f620e546458d7b07aa27c41248537066a262c39f49158b460d9c48a8eba9df3284477bcae312fd3ae662488fe922b3a84767891514aa2edc50149159d9e245475c4ef581ae1e7c3ee4ef38c561cf2778c5371ddf0d6c39f4ec782aa2aaa48ac4e31d9e0c1448a8a111d8e26044a3830509da16ec2de839517fa24bc4968935106a212c3d8836d191605440aa87970fae035c1944eed85de29e2775c7db0f8124567678915176e29fa48acebd1d9e2452774c5331daf18c439d4ebf8136025c2da4915976e1d743b0866b0d060e4c53c82ef12293aee76b8ebb1d7e3ac2772c35b18953afe75f874f14ae281452f81fd1dca29741ca8da89dcb35dc5e282dd0d961b4452d8a5913960f2c7718a189397272c00a80110026237a75fcebf1d9a3b9451d8a391486138c182872d1202228c6de877c9dcb3ba45288a0312ae27144c88a4903fa13747724ee989b6155c773c95b132a27245028a5d03fa3b963968eb712013b8e1ca892b85de24aa75fcebf1d9b3b3451e4ee188163b7600488729d7f3b745008a3b1472291427183051aee3afc6dec5b91b793b7676e8edf8aae292276ec4db0aae281452f83051aee3afc2dc86cb14b13b6e18288a29db31cb452e4ed78f023aee75d8eb09dab1e743fa4ed386b61cf275dcecf1d753b462dc85bd095d3b3e3a6874f14c13aee7508ebb148e28f45db8a009d773aec766c55714ad3b2e3f087cc9d77155c75d4ec9925a1dba763c76f1d8b228c4964ec38cd61d72760c3051d7f1c8441d897e9d7b2f7c4bf44af807212bc217800910f53aee7508eb994c22edc5024eb7860a2f7c451832b1af616ec2de80d5019e0e7475ac7971d6715943de4ba3843a2e8a758ca270aae28aa757ca471d5b155c5304bb7976e25fa755c7f3151d3aa6271850e9d4f3a943b7497f872a25fa752c74d0e9628aa751c74d0edd3a86750857b0b022922750ca550aee298274fc2810cc93a7628083f30a413a6e2ad8a5c9d33167c2d080149d2f12ec262846c9d2b0a346e04e9389a2133c5594e9188ae11743864e8f81e6144a746c55b14c13a2e16b82db03dd3a2611c86209d0f0a3471286629d0b38943304e83811e1304740c669055a0a3a73fc62d0c2d39f626284c107fd39ee04280890b4939e6020803d0a4139de26284429ceb06bc0b74c7b94d628445398c7b144939ce26486d90b4f022c2d545a38b4e02342d14e71811202142d54e6f8dea1bf43304e6d8e921d1451b4e6b8ba61c92734c1b30231399e38b87190a1e399665b83389cc7103c2334e618366047a72fc5cf0c2d3976005800d063d396e2ad8a569cb3263c50d4e5793de03cc50c4e55803607ac24386689ca7174c2ea801c9c872e1c6f389189bef044c1a74de787421d625c3c7470e9228aa4d7c2a70cc526ae30c84510c41269e1d087490cda263c607875893470c7c01e803f06a5267e035816e9337010401f8620932f16e410e88a30c1a142628483389327198c2fd893783be24da4c7c1fd1619262e50d835b13e1261e29989838c621d024bfc30512f707f419349798a6a1d040868b87162a051c225850092e3171c20b895d890a0ffa4a0c533127718f43a042ad8cc20ab433449378552082a495c30b043a0cd448fcbcf07a924662ad8a2a922f07ec584491590ae239c6f383dc803b25a400e490f92b2243a486c955121924164a6890491fb25c447e48fb92da23ea47cc97511f123de4a288f691eb259447a48f392c223ca478c94911e123b64a888ec91bf257446f40919282024246bc94111ad22ae49f88aa807700a401d4031927200c2429c01f10a5244e0168df692230b2c721404b8052012a022c0950089011e04a8046808b00cc02240478066011a048c93b0121005600a80908027004c04840118022024200ec9a30039243e4c9801c921b263c00e4905930e007247ec9ab003923ee4d3801c91f326bc00e48f792fe007247ac99f003923ce4cd801c91e3260c00e48ed9316007246fc9970039235e4bd801c915725e400e4087810e0072042c08500390106020801c807f00fc00e403b80760072018c0310039214e49b801c8113022400e403d807a007202dc85300b500264298008900f214c40347bb90a61eea03ec8ab00f91e8e45587a2910322ac44047c391be1f0a3d2c8df0f491e7e46f879e905b237c416480f91be203a3cec8fd0f39200e47e88028fc323f43f047db91fa1f6a3dcc8fd0f7122ee48988ba916f244c46b487f922621fa40fc913103d1f6648987d890d7243c435481d921e2072404c90f1011218e48288628ff324143fc48a3923e23ca3fdc91f0ff5076e48f81da90c3247c451484b923e212a3ffc92b0ffd1f4649587d08f8f24ac3e347cf90c21f3a05bc861016d214643088508fdf21843f747d5916e1f5244fc8b7113d0fc647683f08ea324543a848bb92221d42435c90d0ea121a648c875090cf245c3a8472191f61c82432c8f90e41218e47a87208fff23c439047fd91ee1c822e1c8bb0b850fc643483f08ff721941f847f990ce0fc23eac86b07e11f4643183f083b71ff40ed47cf8ffe))) (q (q (ReplayFast.packedGroup 6 0x3cac5474fa797922132765c3371c323b2c07f4f9f937626cc67689c6873b0e747cf8faf1f4e21643b083930b5e0f5a7d8c5cd0cc53ebe1ce8f9f1f4e3eb6497876e9f5714b476b4f9f9f1e07f41b3876f0aea3eac7cf875c9f57017402f8fa1876e1d827cfcf9f1b613e3e7c7853d1f413ea631e873a9f4f20d462f4fa58b8e17ea7d1c56516721ef27d0c92f125a212c49a87b11ec53e7e34489609f3b14e476b4f9b8a5a11ba7b1c8351eea0c141ca83d51af60ca41b6836b05c60ba40f980cf167d0e764db89491ec60e727ccc0d319163e5e5f383289f2b2a7c7c4c5d50506198a1cec76f126a1ec4496884b125e20d41ca8947136a14f46bd8f8d073a3e227c9cf890edd3e4626d850e9f1f24d43d88f8d872a3e2e0de83d6873b0e74182829506d53e2649788351eea24b44258305072a0db419480a91f0f05647c2c7f70aca1e927bcc4db10c53dd6182839f1d6f03541944eab926a1ec4496884b125e20d4182839506da0dac19483d50152056415f8eaa971713bc1b38b8b0e9a278c5088a7f148e3d547bc4b8b89de3adc5c58f7514fd3e0e00a8011007d3dd65078a7b0a7a3dd27c0c7f3103e09ec1b880a902b13dee2e286811ef53dfe2e3868d0bf53df62e28f7b8c4617da7bac9dd13523c3c3b6876f096a161c7ba4b8b971628447bcca7d1e231d843ae83931ee21a245354b8b97163c445214f778cde13443724f4f83fa16e467186b11e9d3c46500898d13823c442c385851eeb1cb47b9c90112162f7c42587b11ec30c141ca8f609b671f6406b4b8b97161d843ae83931b063d643b785751b66276c7b88689139d3dc60fe8ae31af53dbe5ed8f6d83fa179a7acc53d1e1d2e2e5068b6d1b0626dc5c58db09d6f13bc29e8f59148a283c53f8f6b0aea160452985291e8e2c1c0748f0f1eda29a431b862514ee3adc5384f6d8e7e0c144bf839510622f7c5518857066e322c511835b13f13dae787876e9ed329dc3528a709e1f24d43d8892d109624bc41a8305072a3c3a7b3c05b1ecb22a42b94f5986ce3d644f18f55148d3d667ac89c312aa3c447b1c5751b611f2e16387ca9ec30ca41b683d519160f5c054817505c6035c3ed87cc9b631d846d8875c9e230c1429e83951e221dba7afc0a91e193d661b38f550ec21d7415c836700ba0eda7aac7610eba0ae46c18db31ea6063c0378aef0aa602ec73a4f538a6613fa5f5c851126913be5f584ef1d5d3b8e34485fa9d7714c439d873f0c4a18dc1ad8a731dc629e22d1ca7305de18ac53c44ef97d6168c7678f5309de2ec42bd8a3b14be3aec7ac4f2b8ad215943df4ee7860a3caa75dc72d12022f7c5ed8727060a07f477384f386561c6c27985e289df3c847678f551d7615ec51d84ef1eb13d76298873b0c4a18dc52c8a5b1d6f1a943b64c7983e607e463c44ef89de07f42bd89c9132a256c2d78eb710ae3192277c30509dd2d665c2897e89df1c6c0fe84f109de2d627aacf5514863d6e2ab8a5c9eab3d542bd8f5b14ae2e2631e8b889eb724bc41a897e9eab3d545db8f599e2e295a7abc4df09c21e5a7aac9350f6224b4425892f106a0c141ca836d1af60f5c1b583d5164e05440f981f9012e0b8c13d88250ab21f127a9ca051e97155c5004f498aea03a45834f1589d61e725f5cbeb1e2a168c7678f491e963bdc52b8f518af62ec27a7c5e3151e12543df4f4d8cfa016c46d4f4b9d9e3d2c52b8a670af614a43b7873f125e24d441a88410f620e5464583d51af6262c1248d9e9e973b3c5db83050aea15ec52e85290e7e2c1c074897f072a20c45ef8aa310ae0cdc6458a1906b627ba7a4c30517d63c5427685a31d9e281c502857b072a1dbc497892d126a20d44208bc910961ec41b6836b191605440aa89e50a563d243958a0c9e9327941ca83050e7e0d6c1ea8d7b065227f414d8dff03ee3bea7a3c5290e753d164e8899d15653d0e0fe8f3e97d73c545f585a29df3070c0964beb860a29fc5088a6b1df229f4294897f072a2f7c42b83d505de29e45f58a731e833b0c6c44f3f97b62f7c2f18ce906553be677c8a6a9e7b14ac79bc10d0a3d3c5678a8f370af63c5c52f4f3b89d2228a79cc21b042e2a4278acf151e6f3c5c53f4f35872a0ca2799c1f118bd3c5678a8ecf1e2e2ec453d4f319ac22c945fa84c9036616a2797c5f90bea0adc1054f2d821a0d3a795c39d1e5307e41934f2390ea21b278ac5a31d9e14a439d873f0c6e18947918a5f141e29fc53b8a710af63c543528a230ed60d6c49a89f90f620e54793c2ef18e13b8e7718a249e4b13ac274815315213c8e294873b09f617bc3ae4eff90fa1ef22d1c5a31dfe3c5c790ca451dbf155c52f4ea79dbe28e2640c30506ce0d6c50c8ea7072a24bc49a883510821ec46408d7a9e3f2c5c3b54f1d8aae28fa77fc5a31d9e3bfc78b8a5314fe18f439d8537072a27e478dcbfd19163c663d889349e2b1dbc10e8f149e2f1a243ae4f15998a367a789c2ef07a93c46497892d126a20d442587b11e1f0ca41b68c8b07ae05d405481951e1b056406b87db0fe93c2e496876a9e131f5c06b4f079946287a782c6890be93c0e2e286250c2d3bfe2d18ea11d9e3bfc53d8bb114fd3bfe76783051dfe29f452a8a6109c61cb44808bdf114616dc62f81f10d123c0620e85fa9dff3a847678eff1762283277fcea11d9e3aec4978bc91db2) (ReplayFast.packedGroup 6 0x212c721836d06d6125c5f74c818ab6320448d8b4d17fa3d745244c818a6e156c4e4899512b615b48078c810e7d40962ad901f8ace28ea7efcc070edd3b5e51f86a514812cbe7ef8b2f148e28440ba901d14fa407c41b8ac90a663b5a811c19b015e056280fca47203a407c53e50218ad62fba80fc3a1060a0ca40638f52a03b2b8c1d083050652031c5238f711fde29aa80dc20b03c21c9276bc4fb08023fac76b8a6b1ac629ca80cc7f302b1405e41a884c914f1e944534fb795c60ca2597cfdf0a7a05d41b38e6d165e3edc500500b802a0044804c01311e13ede4a389b5060a0e842b68fb70ede24bc4968835109635ec194836d06d60a540e780a90ad61f143d288250fee406c0ac4fb78ada26044da83050742161c2c28fb71242246c41a8849169a0ca41b6836b0eda02a43e54fb78b02280c2c285870aea15b44c08947136a0e843ac856b1f6e1cb450685291e8e13ec7fec4490a393ede182890111fe2f7c4258b4d1af60dac3b682a31f6d2cbe1b38e6d165d3fc605480d69fcb004c47d4c9994423ff44fb4b2fa01214f418283a10ada3fc480f80038ada0c141d087590ad62cbc001876f125e24b44998835109622d45938d7b06da0dac0f98ebf17df1f147f240038e4e0c141d0858117de326400189b9138a14a46c88f11018e2b0a64cc893164e32644a540038b0e0e843ac8b2f0ad615b4182900f0f4a000c01a89850fee0cdc0ac883f10960db25f7c5af0b0215d418283a1202e402c04a89c51e7a364458389b1018e03a45f7812ca01716bc2c085870aea0e843ac8b2f0ad615b4182900f0f4a000c01a803313221fdc79e815912fa0db409687e910993fc629e83050742406480f853d060a0e843ac856b165e3fc4805901c9fcb3f94412901aa017402c613896aa03314f418283a12032407e490891b106a21245a68d7b1dce0ca41b6836b0eda1dbc0f980a9058e161c59f50198a7a0c141d087590ad62cbc7f89019203b1dbc497892d106a212c5938d7b06da0dac3de81f31fca207480dc07704f540661d085750b0216bc805901797e2255c79e8942a017401c807872d13494026804900b142a15b480ac9c112a614f418283a1202a1dbc497892d106a2104425833706da066c2b58fe4a02b26344e089530a7a0c142c0900f202628e45c889eb0a623c42805c98d1382254c29e900b0ada3dac809c5850b0e0c141d0900f1242246c41a8849169a0ca41b6836b0eda404606487caa01f16142c3830507421d642b58b2f0f7e1f1454788d9201e1db4497892d106a212c7f2836ca01f0c141d082c70d5a0dac33d884d106a263a597c305165d402e4e08953060a0e84805858117fa24bc41a8c431dce0ca42b68fff0ad6403677580d6a0170cc429e8ff50aea3daa804c9c112a614f4521872d200f0c141d0890111fe2f7c4258b4d0ada0db43b7856b0b0e3f92802c1cf052a09ea801c5130a1a02cc07e50018aea160479e8a029fff029c273850e9ffb15d42c08f3d14a13fee0638d909ff314a429b89ec9fef008c01087d302553fd650a89eb1fb628e27f9c10d028d3e067c08a8e9fe30c141d089d913823dc44e6872d12022f7c19480c71fdf10742814fed90722f640954feb883a13ea7f4c1f315553f9e27380af0a1d3f961828ee706521e9405487f702b13f8e5ef8fe19a1e13fa7efc56702e92cbe7738299165e20c27eec0d506593f6e2988f368f433f640f987a09fb30c147ba8329019e05627ebc4b30a193f562c88c45182d2efe0e18bbe9fa71a4c3ae4fd1872e3eba7e3c62d17e93ea621c85249ddb16f42dd8798971716047c844ef8b8e3ea20bac30509de2e2c0ba8a7f1dda168c4fc4fb589be13843cc4101815e04027c3c1e5051d3d8e3ce819b0fea0562776c74d141e0c1429e8eed14f60e547a0897f14d23e1c5298bfd125e24b449a884b0f623e347b14f878a623f2439d8a230c6e189453b892b14e13d064188bdf169a2ff43b78a530aea14c428f8f11021a288a788c83f125a0cdc3b78b8181d22e02776c74d13ba26a4396890117be0e767da8c5e82eb2e2c18284ef02ea1d34508839d13f6034c7888bdf10ae1d843ae83930d063bb46384f1186520cac1c981fd163a29aa1cec74d14220e7453e8395060a14e476b8a731e2e3d045354ebb81aa033c3de87c10f2e1ee410b804504a50e763a68f11142105d61ce830502ea27ec2d1c3951f3105d65088fc714fa27844b983050a7a0e542d18a5509b63b9451281751eea3b9c6bd832903e2033c75d8f871f9f25fc5354f878b6e28947c38fa98d1217da7c3c6370c4a29e44958a729f0b14e47d44ebb872a0c14431884d10b23e120bac395060a20c45ef8aa31092215c19b836d1f1a0f5c1ea80f902ea0ba47c345a3872a0c1475d85311f921cec5358a2512fe20c45ef8aa310ae0cd41ea821d0b453f3626d8a549f973c5c5354fc98a623bba7e3c9e112e60c1429e872d1202242c5ef884b0f623dd477383950652033c7c2cf851f1a05641b64fc5862e0c6447c4fc3821a30e62978c389f8308ec2208f829f7f025404c82569f7b0db40a6854e9f7709dc3314fb985860b241284fb7858e2aca7dac72d11fe2d343b785850b0e1db44808bdf1eea212c5ae81f903e607f401283050aca3cac63c87c5151e228c35882c70b860f9c1b5832509ed3ece1f388a29f5f)) (q (ReplayFast.packedGroup 6 0x3aae24d855280070a541ce80030ace3aac3a6855b14763c3c2b6876f17fa40542ba8ff49dcf18f42fb4eab8e9a156c755876f0ace3d043a6856d0ab6254c4c690129d573d04182856d074224bc496883510963aac5868ee706da0dac0f990209eb3303c1944f418ace2702001c29507420e743a6830509da3d042bd85871eb215b40018921123620d442483291ebe0db27acc57b0e9a000c80789269e8313b43a6855b1ed53bee272850c9d57008c012832c8a2b310c28a497981363a4a3d0c8d90cf50a561ce874d060a1e844da8981072a25e450082950aea15ec2c285811406168c4f285311fb6147c4fe80e91e220cdc5ef884b108e3dd43e589350ed90a5614a855714090a564a389b50a7a0c141ca874d0ede24b4425836b126a1ec449788351af63e3414a8f929503310c41a8395060a136c2868fe71f22218c1f6819b03b21e743fa8fd892f30e743d0836712f215d42bd8581140a280c2948b070a9e13fc0d580bf1ee6037c0b7497989da1e841ce874d060a1dbc497892d126a20d43d8905d13ca2a045028eab12f227f2755c3050e9a0e54425836d02aa05441b58cc91af60ca416281d5052a3bea4bcc537136e0d6c4c1893b12f228245038a030b72138c4514a818e9a13b47ac47a1873a1d34182817515021e844d489dd148a0e542d189f91f0215ec2c385850b02294c7a0906d0a623dd45118eab1c9a3c4442587ca9f030e544b789dd0e9a0c143b7892f125a24d441a884b0f623b9c7ba8d7b06d60f540f982e31f453d8626d850c9c0318c45fa47a18e9a0c143c587a117060e5417783d510b2215c42a883510962d341948d7b1dce0db43b7876d178205dc0f9819d0af61ab44ca89c91f012e0e520855714b51e8629e8b831c0224bc496893510961ec47fc87a0930714e44c14f3d87da10ba3d0c8350e9a0c1452083951f1a0f546bd836d06d63b9c17187a09c0314f43a683051c023a8c2c3839505de1db41ea86ad10b2215c41a884b1dce0ca46bd836d06d602a40bb81f3167d380629e874d060a29044d089d513ea0e543b78bfd0eda2f042ba8a4f1fb614c450f8f1117be212c7ba87ca97072e0c830874d17fa1db435285a3147228fc3188e009dfb14b454a4b838b462902540c74d060a13b45408b8314be15ec1ca876f125e24b449a883510961ec477e4b8389da3d845c1892f125a24d441a87b11e793fe61ca8f129e7b212c3a68305072a0f5c1ea83291af60db41b58ee703820b8c054906497073d840ba839d0f161d341828b83072a0bbc3b783d50aea15ec750885913de2c1c4208f3d01d20cdc50c4b838e9a2e0c52d4f6182ea0e748308f609f2b12e426c4f618f161d34182876f0eda2f042bd8587132a272452d839520ba410435688590f8620d43fb8c67065203240ac4a81873a13b429e8a8120ae27744d484ed0e9a0c143b78bfd178215d42c38a530a522c1c0748f9513f23cf451183371e223d04551884b10aa3d827cac74d0ede161c5e0876d13ba26a429e8305072a4174820885910ae20d44258c67065240441b54a818a7a13b43a68a8120ae1db2540c39d0a7a13b43a683670d4641c482b8d830ede2ff42ba8ff90a9a153c27f84fb09360fd47b980df01b62a040b7805f1f2a0212838c53d09da1d3482b90410ede05342ba854ea0db15d42c0906ca0df14cc7f5506d9fb6294a835cd9120d33dcc2a75059a09615321cec175073a1d4c3c64f8f8d0217d27adc7db01ad0e7682c839d16da290c7ad839d20b22db45068a430e9a3e3a833c5b70c11416e18c8724a0b30e7482c905b141a2974830874d13b2269427689350f6224b4425892f106a0c1477383951f1a3d841b6836b1af60ca403d815102aa41960f98efaa0c71e440ba5061926a417e3d8905c9e0b1074782505d872a322a82dcb6d0739416629e84ed073a415e3a68f0ea0ab05fc2da5053862e2baa828c39318f90e763a6839d0edd413e1098baaa09b3dcc2a9504b835e154a824c317208f17543925045891e16d2821c23d0c4140e611b834c9ee7061c05d80e0873b0e743a6830506ce15d42bd8f7314f629742a7814d20724106182839519160db481ec84b10ad40e62bd8a5d0b0229442ba8c9913ee14ac81c8bdf1e213dce3968901109615ec2ba874d060a3dcc81e8a049ee71cb448085850b0e15ec1ce84ed0e9a41044ca89c91ee5410642585750e9a40fe182903d8a9e0534815503b843a2a963958aa51b3d40e66c184ff0a9e031c0c380bb02de0ca403f8393153e1d8a817c62717e91f2e182832906da0dac067819d0f950e763a6902f0ede15ec4ca89c9140a28ec1ce8a5ca05f1d34817876ea06f1a243b1503586e60db414b82c71f5d40ce24b87bea0631ec41ed502f8b5e15d43a683050a9e05341ca836d109240b642a83d6a0570e541b6439d8e5a24045ef874d073940a60f9832a98cf0c141cf8c668b470c142d1502787461d6414c836aa01f1ec459750078cf2245a7aec30b066d0dbe06e819086270dac1b7831302b1390e29a8fea97df0874553caa70e552cbe1cd8c8a82eb05d45978e8d165e05d45f7855b140932062e28c1097df2cbc1b381751cda15b42ad895b132a2724803872d14ba2fbc418883b169a249c807876e97df156c4e4899512b615b4812830507420d9c6bd8ee7131e07cc52b8c8113de404c3b7892d1722) (ReplayFast.packedGroup 6 0x452e0db83d6a253018c01580292251451e007800d00161d7c47d8301216a25148a38905062a25448a4c74d001e0034005875f11f60c0449f89390e5a240447f8bdf10962d347ba836d0eda1dbc5e085430f95451e007800d00161d7c47d8301005600a439688ff12162a8c3d8833707ae451607481b7028144fe4b086810bf544967c889589f2b2f541eb4a818d921b1c048475f9502003c006800b224a23f43af878b227e251429891430e6a3e528a1c063005600a40a581470216071a8a0c5bb0b7a1e5a89fca810a5a002c006800f224a23f43af878b1f2a2a04884895501a6002c006800f224a23f43af87850f160074180863d0c9218c44b088f111ea07f4177832b02ea20dc4768b9d062a094410e894ca27b0194014802d04e209d416682fc8ebf2a043af873b001e002c006853111ee44244aa912511fa0c0489dc76107263e6289ccec30bbd44d65de8328a2270d7439f475f80160034007912511fa2a04180852d0c7a192431886430e7e258447888f5003a07f489a88c719c619ac3af839322260c9c4a68837043a2e7489bc2ef04a144d6540910912aa0c0440d883b0656034c4a2835b129a0bbc899c21d04a143ae33690ea9fe700ac0148ff2a24b2a0488491249a17087468551318c2e1874367823ea25f136c0698c97194544b60fe82ef2257437442c83d4a22701940319112a253052c0a381a5038d3e56017802900ce11ac7ca846ea24f19b400e51258ace2552540cd8312aa002c006800f1502448e2b388fca243101c88fc4051555447617788f0a22f1b4c048510f8aae237a540d10f12ea25646c189551502253426d8581060234a44a28063001e0034005855711be446c88b8e61023e06ac2a7511b838e068c882854e9503256488789750b02360c4aa83011272007c18a89510e9a0e545fe892f125a212c1b5836d0aae2a0288cc4c10aa5443e03280630f0a1d848879113862a0eda887c7850ec225646c1895509b6018c007800d001625348898e5d06ea1e047309105222e23dc07981c31946443c4505117805600a488ac5390285444e3c28761001e003400585750aee35dc3c088df06ea0b74888c54f035a0f32887c7ef221b034c094510b8da61dfa884c5291b29441e0d38780a20b06a40e35103838e0502880c68d0d1601ba87fc21d0b7e0ce407c879c9a8b14446a2860ca1fb190c23750fb885210ac54850f9908e1c8287bcf550ec21d741d983b5094601ba878c2b521e143d60b28552a1e70fcc22150f183120ef2561c337158620fa877c38b05560e42876c30321d70ea46c450e9873624aa5a1c6e516861caa873c3a903fa4372872c5b720ee177a871c725017a0c6c02050e1993a437e5ed88e6a1bb230441a90db8bc2436638e8326a1af0f0c1c4448b89161022853d0a70bbd43562de830710c52aa60fb8aa8987f173461f50d3875e19e43ac50d18b7a0c1c45150cd8e8a1a94866876ca19f16b437250cd8cda24b45c88e4aa19714a428e50c98356045a863c23506b209c2862c0c921870c2419450c1809211aa740c7231d0142fe20c9000a17b004c00a803ca17713943cc50b98802403a85bd00506d542d60698fb69047208c19450b383a608025b9cb73123534260f88d08a163034c09550af819e1e727f6c0230042224c5938fed128542b63f788a08f431f143d0485190a2249a855c15502a2035a854c2e707a9429e56487fca14b07f412950a38136026437550a18e9a427e356876c972b1a745ca509d9f7e07f44e6509b8b8e00b40178ee2a133303451f5097807200d428850958f921ed40224fdd860a0e7c7ee509395621ef2848c4070cde3db2817c5c5205d423e4bf8a56a11b034c27b508b8c0e1c6c28650898c561d0281cc31720710e8e1d190878cea1d62842c8e30d65420e33786eca103070c1ed503586160cdc76580af206941fe10e8d9ea0eb19c4373501d8b82085c3044fcf8a9e32067b98502931f189c640417582ea000c7e78a11203a29f41d083671cda41d453589a703fa263c53c883710762f7c564892710ae1d64335907f165e27ea83fc567148e25d429b84ff09f6036c2008b3d14e61ae42e687251512198c0f5899aa0eb284480e8a7d07420d9c736907510762f7c49388570eb2159c523866b0ea6278c4ba8b2f13f614dc27f84fb01b6037c20b841f11f201bc2e582070bee18dc3c75075a0ea41f62b38a46a0eb284480e8a7d07420c1419480c70a662af280ec56720393f3e001817514fe3f3c508878b14f20bbc1ca907514d6418e831897ea0f71ee43e050798bc641de20084faa0eb28443c58a7905de0e5483183951af607c434485c71dcd41c60e180d6a0c72f7c42b83d49f9f000c5088a7d0e5a24045ef8fcf000629fc53e872d12022f7c831907118bd41ce26884950dc941c60f8869320db171c31c85f6a0cb031c27f5057818e3eda820c329205b031c810c53509fd40561ca885f8e5a070c42f890aa0270e4c81b5011883a4002807c0c70a05400629384fa9fb3029c07f4fa38b7229ca7c9c1f115a53e0629584fe9ed7124c7b64f5f8a4e13fa49dc1d904f50e7641a8328852b14e449d4003852a000c1ce856714010e76001829507420e743a683050ab628147af876f17fa15d45018b0701d23dac4f2900113fa0cdc55185af20593dae090906a9ebf13b482b4f0f80de)))) (q (q (q (ReplayFast.packedGroup 6 0x440e031802b0052440c0a091050f054496074810d2249440e005800f001a1d7c4828063005600a48815189a29225d4005800f001a1d7c4828315230625148a9806500c600ac0148575076e1d8c33591890d461e0c19e910387960d1c8815189801a002c007875f120a0c544a8839522ae242c3d889071a5e1bec00e86e50b620f5a8a4cd8312aa003c006800b0ebe452448251878e9a385a8c1cd8312aa455c4808bdf001e0034005875f120a0c544a8830101a63cd260ac6ab1829164635585910ee505f61ed817d07a920ae0bf83d68ebf460c180800f001a002c8ab88ff15460cdc074833510561bec00e8939003e1d7c65e918712f203ec077890f22d225128c3d15712161ec48c2c1c1227f0e9c1eb4cbd84260194014802d057a086411282fd1292259431a826e8ebf003c006800b22ae242c3d889071a5e454c37d801d0ebe1bb482883d48ebf002c007800d22ae242445a8d8312aa24fc00f91831e561f7c47f8aa306020cd41098337188232f437d801d127200a401682e11bfe0bbc4a4826f0ebe16d40de81c3151e03fc89f850d085618d44b2475f801e0034005875f11f6455c6c18955127e007c8c18f2b060223fc551833712161ec48a986fb003a24e40cf85af151e0f5c25a839318fa2d0a8c1c00f001a002c8ab890b0f621bec00e918185da0e941ea517d8ce23caa8bac6ab0b0a1daa415d17d22ea20aa8bec00f001a002c2ba86fb003a455c47f8b4d22ea25d448587b11546241c697890117b6454c65e8301127e24e400f917d0cd61a244b08d830ec225541c9876f22f21c5419b83350ee60f5c2f085df0d56065c0e68405152145f63ae9152a2eb454c8ba866b22fa1d728bfc37b051d45f68be8331001a002c39187750cc60dec18f517d8ec6454a8bac00f001a002c8ba85691cb945d6007800d00161bec00e9157120e34bc48587b122ea0bb437683a522f716cc1ee5175801e003400591771b06237c4aa859722ea136c4ac517985ce38643735177801e003400585571cb945d6007800d00161d7c47d915711fe31042ba86fb003a24fc49c801f0b3a166c2cb809112b20af4287850d01f63a4c5a184b3151e360c7958954a2a7003c006800b22c532f6007800d00161d7c47d873112022f7c65e8905062a2544180802f00560e5419480cf22a545ce36b8090a2bf0e8448e4cbd801e0034005915f01f203ac4878945197a45c6486916f8a56365265ed15f014e32f4007800d0016455c4808bdf0602159c89a88fca2db0e4c1944cbd801e0034005915f01d6251407c890f01d232f44ba855711be165c8b4c52f0a3d45960678328a2bf0c048ab88ff20db2a8c19b4cbd8ece20ae37d875f0f211bee007800d00161d7c47d830100c600ac014872d11fe2a8c6c1895522d2253419b80e920da1bec41580f901d6243c4a2855711be14bc88d81428df732f4005800d001e45a44a6875f11f61cb447f8aa306020cd41098723005200b410a822312922594317826f0df61862836d15f12c2360c4aa800f001a002c3af88fb0e5a24045ef88ff060224fc00f84df0b761ffc836882922d63caa415d16512ea002c006800f22d225343af88fb0e5a23fc5518b4d060224fc49c801f0f3a1e64415906d1c2e1db45e08e19151d45a66c1895522ca25d48a4c31512a20e548a4515f80160034007916911fa1c8c017802d22bd41b6007800d00161d7c47d916911fa1cb448587b111fe2a8c4808bdf22ca25d436d8301005a1d34476868320da0c543b18961129a0e4c19a832707aa07fc1248dff05e145ae0ff83a5064d45a63a99165197a1d7c3c651679c321db28b2ccbd001e0034005878722c7451c47e51618516198a8a3c00f001a002c2b38e5d9b06243265ed15711fe451c8b08cbd12ea1dfc19e877d036a458c2cf80911b3239728b1d14722c232f44ba877f067a25341808aa3066a084c19b8c410efa15d4007800d00161c8c49f8939003e256407c80fb227e1434211862111ea089411190faa27f00bc015800f001a002c26d9152997b1c8c017802d227e451c8ab890117be32f48b191470ebe191c1b05163801e0034005875f11f60c0418a89511b060e544bf8955129242d41ab8944997b451c007800d0016455c47f8aa322c62d34480884b17be45841808723127e24e430c88f50b7232f4482831512a2360c3a683951c9a25543b78bc111463dd426e87ca997b003c005800d22c21c8c8a3915711fe2a8c8b1861911ea242c3d88301005200b419a821d129209bc1708cbd07a9458e1808213067e0cd44a65161a2ae003c006800b0d7625d4351890711fe2b745a68e4d11da0c544a691610eda1c54351800f001a002c35c860711e945862118aa3169a003c006800b06020cdc3b980e90aea142c292890ea2bf1a4c2fd515d9eae1ffc2ed84f6a2b713d419551598d723f1a8abc00f001a002c3af91558e5a23ea8a3c02f0056002c007800d228e454e281890ca28f003c006800b228e32f61c983a9197a23f28a8c43912c9453e0fe8c8ea29b06d40d7838ca28f0034005800f0ebe23ec1809147216a23da8a3c00d0016003c8a3897500c600ac0149129229a243c8a78141220f441488381c6a29f14640858a810ef94536007800d00161d7c47d8301005600a439688ff12162a8c62087b1229605040748f910aea1e041a383371299) (ReplayFast.packedGroup 6 0x18d45a68aa3188223d43b983350c0a143230fcd9b049625140158029001e00340058d9511da187c7948e61078e4452730d1450016003c0068d9511da187c794824b128a00ac0148e610286441c0a04e61a28a450c423890b0016003c0068d9511da366c73081ab22aa1e02883c6fb00ca018c39b877f0f02441c0d79162a28b002c007800d1b2a23b430f8f291b36092c4a2802b0052445608f9114a287002c007800d1b2a23b430f8f29049625140158029234a445288bc77f0f02132488b91078df606bc8ce4f298df6019403181c7034e068c8de9106997b253412589450606018c0158029066e03a48a181428c3f25346cd8959001e003400588fb0e5a242445a88ff18822a8c12589450606360c4aa861f048e0d8465e8f2904320cd2794c94d0606366c4ac872d12022f7c48888ff154646a449f8939003e3eba65ec4db005600a42bf8da7228a3e42488c3a51e51187e6cd8d8312aa25344ac800f001a002c47d872d12161ec447f8c41154636544768303129224446ff833507aa084c1128cbd0752259447e861f0aea3522488c949129a0c0c6cd8959001e003400588fb0e5a24045ef8d8312aa23fc55191a912161ec46208d9511da1bec0328029005a0cdc19a80f9042646fc8e181cd04460c9c4b28393075218d447e826f0c3e15d46a4891105fa0f141c4461f8c6a136c2868423233e187c1e39172a387136c39688ff188224fc49c801f1f5e15fc28690fb18e710946398228a37f0e9419391b985360f528cfc02f0052003c0068067001618d423485670aae23f446f919f0b3a166c8b98091234308cc30f519f8f06352436a84d89c2b0e9c70a5143836e071c0d3910f8346468281ac3a703823e526cac24b128a003c006800b206a243429a800b001e003481a8d95121940d6032806306ce0edc007800d001640d4396896d0ace467c47e5035929a0e544808bdf1af6366c4ac88ff1546367c10991a90606242c3d88c4109b624fc49c8029001e003400f800b005a0f54170829b1bfe09247d789490afe09bc2868635085623d26cdc24b128a2534007800d001645bc4aa91c30a6223ec396890b0f62443c4a88395206a31944ba81b71b35443e007800d0016092c4a2914322de25548dc816b221d46e61258945228645bc4aa800f001a002c8e1853111f61cb48dc81b5078e25d48df874b0a9e237a8dcc6fb07160e4c1258945228645bc4aa894d0606003c006800b238614c447d872d12022f7c19480cf064e242c3d888ff1546064c282893f003e0cdc1ea80ff053646e28aac6fb00ca018c007800d00160e2c1de878522a9468637d800f001a002c1eb8c65072646828e1c24b128a450c0858063005200ac0a191050a3d45c62958500a287092c4a2800f001a002c8a19170a37f23fc5a685051c2e1db45e091bea287002c007800d129a018c0e3824b128a0c0c01580292386450c0a180e9066e20fc4238bdb17be242c8aa86fb001e0034005835d0e4a30c447885cd12c223d40fe915b1679470e125852f128947063178618a37f253447f8aa3060638644808bdf049624fc49c801f1d962a3c0678f2b074a0ca28dec38b0f0a0ef28ddc52f028546e679587dea23b12c43034d9b8a0a092c4a2894d060624fc0158029001e003400f800b1b360cdc07481430a6214ac47d89550e5a24044858bdf0f620c9c19483d707aa0a6c05381bd1e561f7c07f4d9b801e00340058841108e216448583d522aa003c006800b0a62366c8a1801d06ba44728b9c6d522e546de1698662a36b0a2c33451b38f6231928d8c2dd07a146be14583c5072146b61d48303125e24d441a88410f620c9c19a824923570ea41ea51a98606469e07d83369fd307e47f44eb7874e3ada8d2c94d0606468e0748336a3430e2c47641a5805600a400581470296069408f519b8b7223d28cbc6330e81458e1de838a97e70a2c1c8424b801e00340058bf311f625340908363060600a401681c30e5a23fc484890b15462f643d8833507b6084c170826b11e2092c09780d31cb944ee2bb8ca297e7002c006800f22c6002c007800d2336243c296894d0016003c006919b121e44244aa830322763e641d383a50f0a25d43c5801d0386465c07480ef127e24e4007800d003e002c2ab8f2b11be148428f84c50aea166404882bd1d262a3c2da8bf3182944ee005800f001a466c487910912aa2534181913aa32f002c007800d2336243c884895501a6070c4a68303232d467e3c28760a337003c006800b233639728cec3910ca21d728cdc94d233303cc0e1830301a6465e094906d0fc9465639f873b0c7e0d7a7accf590eb1464e11f8620a32321b43da804501a610228c7c337033e1dba7b5c6771ed5421e1d79086a31b03bc19b518b8e5a329c28850358e9a24fc49c801f0e5a240447f884b169a2a8c5fe91870eda2f0481a51898c3e25928c1c0fb0a1d455e6538ca2a2a70e4c48e5149843a2e965d2872aa20712fc048475f8aea1e0a37dd183128a360c4aa915711fe3104005800f001a1d7c482914912ea462489291030d46455c4808bdf0016003c006875f120a0c544a88d8312aa3dd448587b1120e34bc8a986fb003a24e40328063003e0edc3b1866b0dca1b9c17382ed1f1a25e2881d183128a455c48587b10016003c006875f120a0c544a886fb003a440c1ab8ff911e1)) (q (ReplayFast.packedGroup 6 0x25140178029001e00340058133121e449404884d5086a11a2892c00f001a002c3f588fb1b0625540d286fb0e620d3c4848bd9222d02460d283c1077e0242099cd8312aa003c006800b0fd623ec39688ff1882136c4a281a50df604cc2118511189a03a44b2834f06a208f421b83c1012104ce2828955034a00bc015802908d211ac26a853b026605040748109224a2e2c048857512ea1b241df8782989b25344b081a50df614446d080e9189944a62c5850ea22f0694007800d001603a4086910d11ed2516007800d00161fac47d8731120e2e744808bdf17b6360c4aa894512d2445c3238948a2472f7c5ae893f1272007c27b871f1eae125c75b87bca22f25344b0893f1272003c006801f001607f431688f519c62cf420384051f420c2418387970f3a440c19783a5074e1f02881c94d12c2101420381fd127e24e400f80d323223aec14f82569f4325344b081fd127e24e400f832b1222034c75d4945801e003400587eb11f61cc447f8c41120e2e744808bdf129a25846c18955034a1bec36d894511e2192c0fe82ef12fe094447682130b9a0d341e083bf01221b348e649458db6003c006800b0fd623ec39888ff1882241c56e8d8312aa069437d8fa111ea25148e7834d129a25842dc81a50016084c1188609180a1a8c4ba87830aea06cc89280910b3e39a24a2c00f0016003436d8fa111ea242c3d8890715ba25344b081a500ca00ac014802d233e09ac109834b180a25d41e18951060a0e5485a83d7128a06dc6fa4fa1834a1bec0328029005a47223f5c00d0016003c6c189550fd625d4891806500c61e147d08785034a0f0c88b4c4b834a0f0c2d189508fd70034005800f034a360c4aa86fb0fd61cfc39e8c4b11ee440c1a783510c9218c48aa4bbf8f622efa881c1c301a6003c006800b01d204a43f28c41171614b44874c4b98961fae3f589450a7244a23f5c7eb12b216046c1895509b6003c006800b228e23f43c5801d01a6070c2b491030b6a476c09490ad1715476e2668581034a25344b086fb005e00a407480f106a2084c8ed8859188633042868c05084625943188468a3b7070c49c801f19160f6c1d282e712f1440e6c189550fd62564006800b001e070c069914711fa1e2c00e893f1272007c45888ad11721fa45a687b1025203c464583db182a431e1d28ff385ce3eba3f5c00f001a002c8a388fd0f1600740d28d8312aa25344b086fb1fe623dc06981c30fd622c445c87e919821ec409480e906a2084c1ed8c0505de259486389488fd7003c005800d1fe623dc0e18d8312aa034c8a388fd0f1600744a68961005e00a43f585b5099a14b423784670c9218c421188f111ea07f460686a511962b745ef893106561c643b547eb8df60694005800d001e451c47e8d8312aa155c46f87251fe623dc0e180d30f1615d42a7854d23b61fac42d812920ba03a4476834f0a4a05ac1df9102a3b7003c005800d003a2b74296894d12c2003c006800b0e8214742118613181a23d28eccc3311f9475e3a5858b0edd47563c38780a3a7138c2bb850e8267069437d80630266071c0d3834e9fe706942988ff2a2e700348b99144a3a315d43c050c7834a00a40168633218d473e0d286fb069d47360d286fb06a218840748423088225648e5c4db0a21472611a8db9233e09aa8e3c54d238b132433051c3812246f6368859b0f0546de0cc876ea34b1b2c310519f859e0bf28cec24105b646da8c4c7830dea1e028b1c3c9079602428aac2d9048144360e1910ca28b0b6c120514385de0ea46e2511587aa1d64887cb9110ad426e39889071a5e3272794c28f0cd13b8e10983549cc309041aa4e2f9016089a6cdc1d7039a0c9a65ec2c107a92536007800b001a451c84d88fc8c3f171c7714269861e1384451424b814e2aaa121c6e307b906961218269034a24d43d88cbc834b090c1258945005200ac4a683031b36256430f897504d20cdc0748143036e46a40d28581127e24e4007800d003e002c5fe87730e2e386465e885910ba360c41a8c43179222d44aa872d12da369c1ae8a8f11e236564888f2a84d3090c7178d9b12b2187c4ba858104962514031802b00522114420889f10b2360c4aa8f9101d209a40a14243849625141218d950e5a14e44b64d959c5e253412589450606018c015802911fe242c55187b1066e03a40a08269836e443c0e342439b36256430f89750b022534181800f001a002c1218e6111f60d8439688ff169a2a8c6208bfd0ee60cd438b86a30a1a108c3028d9512ca09a48834e61849614e44a242439b36256430f89750b0225341258945060600341098335108a2104423889f125e242c5fe87730e5a1c5c351896d0a1a0d7439c8423187a090a717c94d04962514181802b0052003c006800b1cc2022c0d881a702823ca4109823f066a0d744238e2f11f53ca673081a704962514014802b0362050c0a0808b1b3625644a6861f12ea16041818065001e00340058f2905f60d7413488fb0e5a14d447f8955169a2a8c62084db0ee60cd428686a30c0a108c8c451078b9a186a794ce61034e092c4a28029005606c40a18d95028139866cd861f04962514031802b0052002c0e3811f07a2050c0a082cf05b236566cd89590c3e25d42c0894d049625141818029001e0034005802d0a7214d447d836112aa1cb413784db11fe) (ReplayFast.packedGroup 6 0x153c0fe81ff11be23c42bb91d30c6a143407688f5085243ec3cb86a91eee1ef2730c00b0e4600fc020840108ba177c30e919a987b002c2eb86db06fa00fc043803b11ae1d841c982b9153e2ae41078d41031e23b461e85031ee2117413788f09b0714d40a149a38016360a1bec75d0ec60df43c2800b11f2021401e88d70a6613fc27d818f083201bc0e380e10766379400188ec86fb002c04387631c3e0df4391808911f6268c28186671cbb126c2434e1f855645fa6a0c2b105f930f627f89a395c639721bec00b010a1d8c6a0875d187a235c70f87850ef223ec394890117be397428184ff1346002c1d9837d076a3c3a4d1c00b060223ec394890117be0e4c19381f112161ec401f803b134614d447b8365038611741ee82e104dd39761c983011a1d387e005808501121e442d58d838a5239e261ec00b010a00f402080890eba1d8c644878b072623ec61e8d410b5622fc42f88f69a83153c5768c4b831205ba61ec8f911be2aa63a58f5095030aa41474965801625924bac30316f525b62e691a492d30bbc61e49658d461a944cd88f492c3164c3b94959880e1014554461b8b9a1ae430d4955963210a423987d4927f16e40fd88af127224fa4a6c5110962143a457cb09122e22ba49fcf39151e094414f87be9273086c7dc8608833303c42878199025107ee0fd88af83ea2aaa39cc4db09ee07f40d2840506560cbc38e8309030a17843ce82a50f811bee005803f007a0c041818305120a35e447641a583ee0c1c195413381e604a2016c5cd0d9e4582014c7590e2a178200fd0d3075e36a2005c6fb00162b044b2400f83560462006c66b0bc1002e016894d12c20694007800d001600a4123835906ae23ec47b8729120224245ae8bdf17b2360c4aa80d3012204cc195800b001e00340d2802d00520d6447d835711ee360c4aa894d12c2091c394890116ba24245ec8bdf01a602440998eb717b616e40fb801f2246177a00fc94d12c224fc00f84070f7e1edc37bc047183d04ce069894d12c224fc00f871f09ee101c20281330f6a1ef402381bf025d02461d281ff065d00be27185770a1900ae10980e906a900a60158959001e003400588f1005e00a44b684ed09b625a439c88fb0e52240447f890917b6310445a809111ee14ec0e186f70a1a373c2da46f7801e002c006894d11e200ac4ac896d0e7223ec394896912022f6c04888f709da14ec2ff802f005215d42c0857712ea24e4211846708d6192c38186f70ef91ce6015895912da136c007800d001623c401681a506b623dc06981c31cc2226445787390ace160447e897518961e148e84739805a00bc014850d0b6a108c26684670e7211a24b6c00b001e003472e4969805a0694007800d001620545ce89070e6225b41ad88f701a63982048c94d12c2003c006800b11e216e401681a506b623ec394914f03fa240459e8bdf0121254617481fb04a124e6015895909b625344b0800f001a002c47885b90e52241c56e88ff18822c644808bdb121224fc49c801f0a22368407880ed04363ce454784050faa21fc246c5df091a11ca015ca8112ea0694007800d001623c4016802f005200ac352896912a225b41ad910911ee25540e180d31cc21f9c45791170a5a147c70f90fc92a325344b0800f001a002c47881fd0b7200b43938729229e0d94480890722de2f6c5ef8b9d12aa2cf4048ce61092a101488181331f41018e39487451a8100ae4a8913d22e616540488063220a00b40d2802b0052449408691baa2e725440d2802d22e602441a19177886a14928b9c02d224a06948b1c52f1e6d4496006800b001e06944a6896111e216e437d88f706ca44244aa80d31cc21f9c46591171dc61822730c94d12c207f45ed8bdf19c62cf4197832b054a0e9c8924a81a27a25440d2800f001a002c47885ff0df60f0c2cb8e610f021e0c3518a8122e600741aa810d11ee458c645839321ae0b5c8e15163929a2584007800d0016216442d8bc91a5e1cc464e896d0cda1e1447e4951801e003400588f112a225344b0897f17be2404398896d001e002c0068395034a00b41ad88f722a3215c645513d801e0034005917711bd44a61ca83051b1144964a68961127e007c24a840502661ef2730c1a50df6003404581151cc1313608a83549293433400e494589c644a23f5c4cd05c21c32099c939003e0c24033c3070f2d01962bb8ffe805b003c006800b0fd623ec4a28133227a23c439889071a5e242c3d888ff1882360c4aa81a50df600b44ba894912b2136c03284230a2231340748965069e10dc8924065801e0034005801d05de00bc014806708d213343768d6b0cd61a8c26c81a500ca003404784bb096e1e0c33283c3051d2526007800d00160074177802f00522524235852f187b420447b4949929a25840d286fb001e00340058423086a10e489288f5069a084c6d0402d801e003400587eb11f62514099801d227a23c44a689610e62241c6978add1292108c0168c0d22a2243a4a4c02f005211a42668d6b0d461a9461e8964805b360c4aa84db001e003400587eb11f604cc00e894d12c21cc44838add11fe31040d286fb08463034288896501d210dc1a78091005904ce099802d92a20034005800f072a25143f588fb129a2584014802d0e5a3dc448589490f6209d48a3c2e107a944968b181a48267))) (q (q (ReplayFast.packedGroup 6 0x2a3c1d587be9a7737a42864cd9813e027426d84f7018e034c69d411f8296052405c811e912f1a244ef41f599b2274c4bb80a3013a24f46b689cf0b0241a431a862d0e5226dc4eb890111fe2f6c62092010a26143c44b84230e36139c27286ab08ce10bc20088770bc607d43cc520199b235b4834872911fe31045a6890117be2f6c07489d30b02273c90089b3013a027c0a180c70c6a26dc051921308ce10040fe9204a403274c2c089cf0146027407880ed2426480423352138846484a900c62d13ae18d44db840124021dac38a8ce0a40325dc049893d0d5a1aac5478eed19c141a62c080a3013a11b4211872d242a23fa6b6ccd913a6028c04e8627164611b44e1842317c6136c2c0850c99b3028c04e85810e5223fc5a68c4119b235b44e184db0a1a108c236863913ae377e35287729adb17fc2828d430c7210744eb8d6d0d4a422a66cc581139e1ca447f8c4112022f6c2828767010601fc2d585b90bfe027c04e8093127a1c9c83489b32412485c66c80e902924854214842b1ada10046a185e303fa26dc1ab920115c226ea66cc72911fe31044808bdb0b72028c05085131bbe35b435186a5080233644eb52178b7241dc2f185ff0ece14140fe89b71a86191c3c8521598822d34909c50d24231c5c5fe50698e5223fc62087670a0a01fc04185ab241213fc090808100fe020c90690691395483e26985b4a41b1ca447f920b969a475a904c08100fe020c4e184db0a1a35b41dd8557240f15344e552058bc61c74195520388860fec1fc8660a4031cac4838add180a191c4eb51ff8d16105433084c707fd472631491c8a3fb19148fdc3590e79142638f8508a2ab0d448aa834ea3f30a3433348e38f4e238a8fbc5810ed61434259842e956b175432782b7156a37028fac31b063a24128f9c3c523e31b4c3c1508b9192310484551ef85460c8c02d88a311b619ee2ec867aa3db0c2455551eb82d2153a8f4c52909f53c562748f14a3cf1d843ae83b50d354796460883521b2178a8f1c62f23c308cc30c51df886618728eec9bb0026004400a8904a3b7358459281b3022d47462d78f94a39f1db45e091b705862a3a8e6c3351445472631786a0a387009c01285e6a377176486c5119a232153a8cdc9b30026005400888f6a323293483f8a28a2ff1d3c451517399260f5a8b7c2ed1565007e0ff801e990310043968909116a2f6447f8c41120e2b745ce890117b6070c27689770126020403f893d0106140c0638129025e03c40768c811396138c2bb850d1b4e3bec249855d081221b443988750f7610bc49f80469903100428181c30e5a24245ec80c7025203b447f8c4112022f7c2768977127a32042ba84931df6102443681a50f2d3bee1f08efa9903153c0908c80a27b19ac36f91038ec60e4c1ee50f78e6224245ec890117be091c73089b30a5e0d5c4e39103137536fe2eb80a1013a017c87b913d13a616e43948da11202241c1098bdb15ba09bc30381f1041e244c3518b0903c636fa89ec72b11fe2a8c2e686cb0c32300c10989bb222f0c0c19a50f7884643dc4e985cd22131b2c30b50f7813a028c21184690802175c05080610b721ca4480890712162f6c56e87b10bbe178c33581f104de328410989d70c121a8c36f8a8908421d8c29a839318e226ca005c00b21ed42f600590bc972b002c5ca510180164402711c00b1c45438e00590e29b63002c6d84fc180163f027c1c00b1f053a1e0058e869d2b002c74a40878016021a738c00b1ce13a160058e84810b002c042403d801600f2044c00b011100fe005803e9cf3002c73c4041801601024cdc00b133537060058dc09c4b002c712469b80161a6a34bc00b0d2d01be005806e956f002c55b4a9f80162a7a55cc00b1571440e39688ff154631044838add0606136c4bb8093127a18d432389d313ae16e458c91030852348a881c5b90e5a241c56e84db11fe310458c8aa32352242c3d8890117be0c0c4bb8093127a181c3548e7ba37e3eba730c093127a30f606981c3012204bc79587b7008d0df600580410076235c1be866b220623cc88b8e7b0a6623ec61e801d0e5224045ed8e610a0611a46c286ff0ec130f6005910311e6010473d91170a6623ec1be866b007630f4394890117b6398423484a1221139ee88b85330016445c1be88d71cf61d8422e8503031e2a7a892c5031e1f063c0704e7b801600f40208e7b162a243a73dc00b222e23ec88188f306fa1bf400e8f0f0e52242c3d8890117b619ac3a984ed0e4622ac42985051cf639c429e8775133623d42dc8b090a6a11742ef88f70a06070c63784931ece05cc070511780160df446b8a9f00160df427d84a32206100427f88f30cd6010401d80df031e23dc3b0910908da1bf400e9117118e2b243d889070e5223ec32488f122470bbc84051178bbe3db42dc88f10c6a23d2884c00b06fa022437f84d8a2071a241be4f0f801600f40208525121e0df433588d71e1e138c46f854f153e061c28184ff168a39827d0c74b0b161daa7a8c53501c13c3e005804106fa19ac391803f1e1e13ec200872d12022f6c2ef8f6d0b7223c447a86350c393c3e00588d706fa2a7c0b9868f007a0104292890f0db619ac180803b011200c445588530a6a1ca447b84d91202241c47f890917b62f7c6978c4117b239842818469018e061c0cc81a50656) (ReplayFast.packedGroup 6 0x316e57d89db0b8e1bdc29389c708ba10044e785b701460284040807f01061ca448088ff17b62d342ef866b18b6278c2d585811aba48344eb89cb24721c3262dc56313be171c4e78afb13b617344e986f7080216dc394890117b6177c33587630726178c0f8890b0f62241c56e853513661174050809d1942275c0e1913d07ba1824177821318b51bde051809d010617342e986f708d2400422146f780fe020404191ef1396158c4ef85c70a06273c27d85d50ba6235c06d89b315f6276c06385cd13a61ca44808bdf034a24245ec88ff1882241c56e80b9014a25dc049893d244e149c4e384e3033215dc28690fb08521e5c3da86f71942326c35889e28def171c57d89db0e5224245ec864b048e1bda913d1ef00fe020c80085a4a3df158c4ef85030baa174c46b80db13662bec4ed872912161ec405d85530ca6447e3b18d018726322a3e7c0a3013a107423445ed82da0e3a2b1cafb13b62d142b18567138613ec2f685c7139e0fdc20087cf0b6e178c2ef866d13ae17342ea88d70172147c6a18c6383fa34023e7d2290ac7171c2f68afb13b6020403f805f0106273c2e685d50ba6274c46b8729014a24045ef820f18c6158c4e1856f0f9e271c29789b301a6157c4e58acf137e0c1475dc3a106511f3e57d89db0e5224045c8801f17be2d7488f80d315f6276c394890116ba2f7c5c8801f223e035426d8907173a25dc049893d23de10144ac87cf1d7626da8f7c0d517b616dc049893d0bbe178c3aa866d23dd447e26d8977012624f40d284f70ae215bc88f45638106020403f805f0baa083c6318afb13b6273c2e689d30e5224045c8801f11fe31044838add17be174c46b80a50bda16dc28180c7017602e40d2854f13961d1c29389c709c6228c18289bf0ac61d1c39185b709c6228c18189bb244e183428682130b160d541e189e2a44f25dc049893d085248c264dc5b712ee024c49e86070c12108c29289c709c6162421481990c8e3ce44db4c63939e2bec4ed85cd13a61ca44838add12022f6c2db80a30142027420085df0bc61174335866d03fa275c4db8c630e191f3e57d89db0e52241c56e890117b616dc05180a1013a2ee464789d70cd6191c2348c9b0e190ec65ef83b103060cba13ec977012624f43e087bd0f3a2074183827d0f9d17b657d89db0bda278c3a292078aea2ec22f6d2070ea6173491385ed15f6276c4e7866b0aea16dc394890111fe2f6c5c88c410bbe491492189c68bdb028c04e85c90c7217b4234846f0a2e39da913c05f00c2171c3505207a47a489c4eb920715f6276c31c862d0c8e273c4e989b7248a159c4e389c309f614d44d9872912022f6c0fe8c811679492644384d2a48f13ec90e5245810201fc04185972483156c4e55227a44e2bec4ed9241138e15d42db866d0e52240447f8bdb172231042ef92439df6124c57d89db012624f42b3856d081221cc00f805aa483400490e523d88022bec4ed85b70b8e273c91e89d7240e191c4db923f8e5224045ed8ce0a47b2bec4ed84010b6e19b491acb450bbd481e05180a10e1a1dd43894afb95f6489a659c5750aee481a57dcafb0a66270c65989d7246a2bec39980a3014248fc91e870ea47f32cc4eb923515f61ccc377875d1c1148d665989d70146028491a870d247b1a0c70452359966275c05180a10c9a48d438952398cb21532659cafb0b9a14b46594d3d8e6e1ccc13a4cb39a7a174c65952318f3a15b43e0522f99861dca659c9d30bae2bec2998cb30c921ccc4db8ce30cd619b4911c75d13bd34f62eb8afb12ee024c49e88c5118e2d9441d8533138614b429c89c71366136c06985690ace13dc4ef85cd0baa174c46b8cb3014a1ccc4ac876107260cba57dc5cd2462270c27d85c7139e2bec4eb84ff018e100491185b7014602744e9923913c648bc6ae892f118220d46609205181a07f469e52398f0a277c33683a90bbe231c564883b12460ca491bc719153134f62118d3c95f7488c3c489e30f1648c44e184ff0c8648dc57d8d39247148de91889c309f60fdc32192230f12278c3c584ff1ae648dc91c923b8baa235a91cc9df0e8a036c4d981c307522a5c88783d6a46f028c050807f010619ac38686590baa235c05d80b90aa616a428f5231a44648c44eb92358f163822918c06109da171c91989cf244648c44f187851c1148c6917923115ba24c46ae523387ee1082918c0a3013a11bc2338613084630344e94d5d9aba1dca917c08100fe020c2ba8581138e147428f857b07f6272c2a785d5017e235a916c16d0aa548ae122826ea44b330c3b652238e76488c32189d699ff028c0508cfea447171c4e7922513be1cec911866d0b6e07f42f088c7159220ec49183a9152e1c64193522989fe4872913c5c7139d48963b0875d0e7617a44e7866b072644b4911c649136d4886451883f158d487e2718ec523ad37c66f8823ea43b159c4e1521b938638262b389de96271c9c2828331242e0d840fa89e31c120ea44ef8b1313ae0e9c1d283930e5623fc55191a906061d8c33585cd0e5623fc55189071a5e25dc49e917912f22d0c3518b9e9c131cac47f8aa312022f7c18180a1013e02744ba832903e2031c1378e09028548661d48fb6a42f027c04e807f023d40a61839028a42b0c3410a8334a427031c27e520192a226da834c37f0ec537a63a28bfc9adb)) (q (ReplayFast.packedGroup 6 0x352e4ed89bb0e2226dc5c081fd229e41444ba4cfb8d061d8a616c9bb17021c444db86a5043a275c64f878b13b61cb447f8aa3222d2e064dd8711136e1d9c05180a113be1d1467d8c2d0cda275c5c0870d0e1e190c3c6492992523272616c9bb13be1c4461689b699f7277c4dd8711136e19ac616c1fd06060ea467d8e4a97031a8c35c876d13a624bc2dc821d11991c464dd80a301422e044eb8d4b0d4649f44ed86450e221c343c5866b13be30b44908e4aa503028404e827503ba09ca93ecb8113ae352c35187270ece191c863527180fe01749388017051a05ba938c08100be235c0b6828ea42f15ec61250c781460284388870d0d061e326a5cb8113ae352c4ed8b6d209f26ec040876700fe0f441fd80830eda39243b98e4d0e2a1d2c4ef8575137e272c341854d0a9e12140b68d5b11ae0a3433183890d720e4c4e9872b12ea241c0f88add18c207ba6a5cb8113ae352c3b6874513be3e4e3c58c329a972e044eb8645137624bc616c841106a028404e8303222e30b46a582131386271c1378f931b21352e050809d0606445c563821313660d741394c2d908220d4050809d0606445c109826f04e607c41ae8ccd13652e0636d824713761d9c4bb8093127a431c4ed87910e5623fc484890b169a2a8c45a87b1182a2e040e18c2d07ae0f6c1c982e70f9a2a3c4068d4b0d4a1b7c1818337066a03ac1148eed039a323a6a5ce490ec2277a5c0c9db0e5623fc6208aa3169a26cc5c089c3209e352c3b980e90aea16044e3852b0a3d413e35186a513a6413c90b89c6a09f0fec2c08bfd0e2e1c64286904f06692e064ed872b11fe31045a683fb1702271c2c084db0a1a1dcc21186a30d4a31744e94b8193661cac47f8aa3169a14bc90b8d4b17021dca90bc3fb0d461a944e9863517e930b62c381bd1859431e9389217218e26cc1ae853124b9431e90b9271138626ec4bb8093127a070c93e85850b0e4a0442c83d7218e0f6a940c8350fd249fe1238e60a4fb070c93e892f126624d442088b50f6215a42da83db09a2133c92c8303231949f61fd876f0ee61d3435186a5137e274c31986190e4a185c117831d087e235a90bd271138626ec4e3858109b6485c4d98d2919461c6493dcc4324f324bc5fe521786ba14e490b527783861bdc45685b4a4eb18cc122826aa4e326ec1fd80a3013a0174299864908da1d04181842306ba26cc93889c71b2249ce07080bd0e4949c62c08ac7196e3a3a937c66b15b149b61fd84171aad1e6e3cd82f0a4d70fec6a752698752499e1818328a4cb0fec3925263851e498636c8662a4bf353c4df51ada35a1dba92ec09f013a01740a581490172039292dc35b0e8149664bb8093127a45be173916ea4af19d417686e6a4ab084c88b52538d02273a66dc0a301421b0466d52518c4a1cf2927c3fb0d46198c49b8ee6a49b1ab4724524ba39e0f5a921c0f10b26143a7ebc4b51fad48ee2a7854d090a1c946adc0c31ab60c6c46b4de78e92379a255c4ab096a1b928b9c4850a993356023812e950718a45414c9b85de0f7257dc0d313651bde5a68aa30ede1c6456343fb87f633522b1c1c30487090c2da43fb8b8e273c57d89db0dee270c1fd872912161ec44848bd912022f6c64d85b712ee024c49e85690a5e26cc0e185650ac6177c584840509ea31bc09785d50ba61f0446b87b9014a22bc023456395f6276c1fd8c9b0ac6277c394852f136634060e1890b0f6219ac8b94c8787260f5a600d0b501a630021fdcafb13b61bdc2e3872912161ec44808bdf16ba48ec64d80612466158c4ef80a3013a119c28d83fb0ec6321c6804d5d83e225d2680cd011365321e1c986f71386171c4e78977013e0274049805d127a050c0638c8701ca15a419480a50e3e256427b43fb8b6e171c4e78afb13b61bdc4e18729120e2b7403092330146027423384230c1a181c91d8c9b0a360fec237890117be2f6c2ff856313be25dc04f8093127a19ac2ef8b09248626cc0a485d511ae1a0c052864b06ae3572921c5d50b8e273c57d89db0dee270c394890117b619ac58481cd0b6e177c20282c912122f642ff856313be25dc049893d11ae1a0c05289d70c961e6435382470f6e202c5478047044e03bc0dd812ca477326c28e851f07f648ec37b89c3010201fc04180bf0a9e48f62ab89caa473194c2a65229814a235a913c6df07a947be05f854e9937271c64d856313be171c33587630726273c57d89db0dee270c394890b0f6224045ef84db0b6e25dc049893d23de2d1c6d4832f080e101486880d5019e1e743e0920d853e0f528f7c5c7139e2bec4ed86f713861ca447f8c41120e2b744808b5d1212136c2db8977012624f42ee82a303ee13dc24b80d5019e1f043de879d10fa155c4aa4c9b8b8e273c57d89db0e52242c3d8890117b616dc2ef8c9b161135764dd8959060613d40c28328993717542e988d7014a1bdc4e185c7139e25dc049893d230a256262dc66b0dbe1d8c1c983d48def2bec4ed85c7139e158c4ef87230b6e028c04e86f708020fdc62d84ff018e175446b80b90e5624045ed8bdf0bbe178c33581fd0ec626dc1c98329060a0c0c4df89bb193611b458a89c703ea278c1e1826386aa098c1a74c9b8b8e273c37b85d50b6e2bec4ed85cd13a61004395890117b6178c0fe89b700be083c050809d084611246d0821304dd) (ReplayFast.packedGroup 6 0x1ca4069890917b225dc049893d19c62c240ff8f2b1f5e1edc0dd8cd498a3271c26d8423010201fc04189c7088614341fc8cb284fb316c4e18c9f03ea278c1fd86cb04fa276c6688631138e185c26d8cdb136e31444dd80f306060ce465b8d4299b707d44f186cb07f609f44ed86310c2e108c66d89d719a2271c68e8c5b1386327c0fe8e090e3a1784463881b226d382626d80d3065620c42b38c4113be14342ba8d7684fb07d44f186cb18b6270c0698c9f0242175c3938e090c6a18b44db89d703fa1cac480890712162f6c5ef8b9d212248141978ccd04a2101414e871d060a0c24172856904f938261fd80a3013a018430b8bf5086614ec210846e9be70c0c19c4c5b8242017462d8019081e03842814c5b9be6276c64f8ac106022cd44dd8c5b16560ce26f9c5d703ea278c1fd80a3013a020402f80610c62336c299873b08de11b43c2840f0d421b2c33186191f0e438c27f4cdb8f12336a6f8c4870b2e49c42a74d578b7a07342f048e391c61ada68ec1f513c619ac68e8e5113bd33b618a897f137d33761e1904e993f084c64f89bb19ba0fec0fa91a513c533761fd84331aad327e1fd81f513c6084c6768c9f108e242c3958cdc99db07d44f183fb042603cc6764c9f83ea278c1fd8213066e1c7c64f89db0e5623fc62091a51a87108c21c8511138d33b64e384392349327e1fd81f5193e278a66ec9db193f18c46f94be18d822f8262dc0e901e62c944e34aa18d623922494c4cf0d562d0a388c303158d093600c80e083eb07d4388824d138e33b402e89291b2203841fd905a952b034c09749298e2224a40fa876707f6270c54a8c5b0e492a5662889d3193e3822126c7670e2207d412689d318a2350a126c1f512521a9464f89d713be48742ff85051ae507d64ed8a9513a61ca448488b511fe31045a68907173a1d9c49486a30d4a275c86386b10d5e1c441988977012609344e3858103ea2a8466e85b51be2134c44287c92422490a6f8c24d138e16044ed8a9513a61ca448488b50e220cc449486af0d621a944eb87670d46431c4838b9d11fe31040fa8aa119ba16d45a68093127a26cc5fe87170a1a181426985350c8e221c4e189b712a23caa66ec977012624f40e081c3037a1f343e487e10f7a400c302864724012a863948909116a41140e189b30a6a15944e1424d93b62a544e9872912022f6c2dc923b0bbe124c4ed8a9513a61ca448587b11be226cc0e1890117b648ec5848c6f12122f6449486b10d5e1a944bb8093127a2a842c3807d0f920f6c1eb882f0f7a0bc40c0824c95432a544e989db0e5237c44d98909116a24a435886af0d4a25dc0498cdd154249aa616c08100fe020c2ba857b139630b42a7526b8386483a66ec9db0e5223fc5a68cdca477276c54a89d30e5237c44d981c312161ec447f8b4d12521a944eb86b10d5e1a8c3b3897701460284049866b092e1c3c3c687531f3e19f446a8cdd0f913e7e14f82a507b937c64948a9513a61a944ed8711021a14bc394890117be2f6c2dc809f013a024c49e81430292031c1ab8091136e07f48a78b3d065e12541d383a91e992a567cf89c713b648ec39488ff169a37c43b78575152937c66f88710a4bf0a74178523b9f3e271c91d89da99bb1c448c38cdca47724a4351872912161ec41fd8bf51f8e14bc31a89d71366448c4db4f9f93b624a4394890b0f62242445a85811f3e275c91d81c3185148ee0fa858112521a8c39488ff1882241c5ce83fb012624f44d985351386136c2b485650a1a108c30b86210c6a084c4db82ef12a209543df92098f6e01127cfc71112521a8c3b390c70c5e350e62d926499c333b402e8315063226fc07085a31b22270a66ed26b137d30b62429270927f16e4304492999ba274c2dc892913b630b44e385810ee624bc46087e9102e20d46218cc10c0e108c21584290ece020c03f85ab138e274c2dc80a3013a24fc4e185331a86119c324840119c226da49fc5810bae25dc049893d09da136c5c58569241214e44d9924301da159449f8e60985b24a44ed8711066214147cf8c2d126a1ec4935904fa0ba26fa6f8c3fb0e9a497a494c71107f624a266ec71107f633744db8c5113b624a639488ff169a24a269ccb6d1c9133763888c2d125e24b45e48b910e56276c66e89df0e8a2a5c68ec66d13ae18ac69c4cdd8e2230b44978bc90e56276c49a87b1126234bc66e83931a3a3c4c4eb4cdd8ec21d8c3c5866b193a275a62dc31502ea26fa616c3fb1253393492f471192ee024c49e89bb0e2226dc61688cf13a624a44ed872b120e23fc4858d2f169a2a8c3d8904f0ee6445c4eb85850b0e08641778c9d1eee1f240be8b818ce21ef2467c5b9043a233c3044929970234744eb8c2d125221545a687730b0233444e349298e2226dc1778c2d17020f541c987630cd61b9c49488e90e2a23040fe85e0985b2e04616892f17921cac4ed8c9f18b6274a64fc6a513ae1e2c64f4c5b97021c444db8c2d125e2f2439589db126a1ec44988d2f0d4625dc49e8cdd13ae0bbc3568c5b02fa0f6c1ea8d6f037a352e1d28978985b020403f83fb0106485c4e58c2d0e2a1dbc2ba923a985b30b44e986a31a962e0466e89d70e2226dc040876700fe0f441fd8175137e49f46f886630ec64a0e1bd87249be30fec040875b1be218c430c527d8eba1d8433583932259))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28404e805f00ba0d6c18a8317063226fc1db820f026e0d2413589b719da20d449082171de21d8490d4217826207d44f187850f12277c4eb81418e922a6209bc13100c226cc04f809d00ba05240a0853701c904c609b89bb0262276c39488ff188201844d983fb013e0274040807f0106085c0a080e9021a271c8e989cb0e4a0b2659a8d531765085e4ed813713761ca44808bdf07f6031c3928301062a3294194413783ea278c16483b113b61ca448587b10f0e275c09b89b705de0f541c983db120e34bc3b1866b0b6635ba09bc9db0e5223fc551925506060274050813104d607c44ed872911fe2a8c4808bdf00c226cc04f833701d22b4c0a0413193b607d44f182c907621ca447f8aa312022f7c3c389d700c226cc04f809d026226fc09b89bb06160cd419b80e9042e26dc1ca8329018e050c64f8061136614d44e142179376242c3d889071a5e25dc049893d1e260bbc10c8393072e0e6463487631d2635c209bc06113660d5c4bf89b68263276c0fa89e305920ec439488ff1882241c56e8b9d12022f7c5ae8bdb0f0e275c03089b312ee024c49e8c6313760d5c18a83c3136e07f4177825104260d540748131021a04dc4e384ff1386424426d8f910e7214442ba8583019e1e0c36589d30b7224e410b90fa98c70d9c63189c319fe33da6a1cbe908cd33de18183b113b61ca44808bdf11fe2a8c5ae875300c226cc04f809d19ee031c69ed1a302853476213860699ff0cc41b08c9f83ea278c1d889db21ee36fa631c30313b61ca44808bdf00c226cc63183932081318e4ed872911fe2a8c4808bdb193e49546314c9f80c214d44d94c6387621d8c0fa89e30cd60fec27d84ff0802177c2dc89d30d96188421990e287630b241d886db0f250ec64ef89d7193e33fc1d48c6313b61cc44808bdf0cee19e40308093127a0ec4193832f0f4a0c242b38d018fba035a67fc2c913b61ca44808b911bce26fc5ef8c9f0dea1bf403083fb0126020403f893d01060ea400f8a970e321d1c2b3856b0ada0ca44e587a51cde198c3ee8485051a48a406b4ca1851a198a64fcc9f03ea278c05180a10cd61aec3864c9f993e276a164c9db0592277c13e8c9f80c2024c49e83a90e5224045ed8b9117be00a454b81ff0e2a1c642b3856b0ada016c3d285df065221cc3ee80d7000e10224a6c3a903fa439c4908b4500510b264ed82c9136e1d743b0866b0726327a164c061136625341ab89bb06061cac4808bdf19420b2481089c2859307d416489d70e5624045ef83030ea625dc049805f00ba24f475b8d010eca0e4c1db897506520d9c0ff81f719fe19bc2ec87bd1eae228c2ab886a9a030c0c395890117be3adc5ae88ff0cd633fc194839519ed33fe5ed80cf12ee024c49e856509ea179c2ef81ff03ee16ec5554cf79d6e07d44bb8093127a0694048832b0aca155c3e287bd10ce4572650c0c7226925364a68ca107f6017c02e87611a9e0eda66ec22d0699328606389bb06061cac4808bdf2269253603089b3013e02746fa814b01d214d4297872b1386271c48388ff09b634bc620894d1f2215d42c181f513c60b244eb877d0d463b0c7bb86e7206a496264fc1fd0e562404640cbdb17be436a13ec1f513c619b467f89d680c3018413e89df118e1ec4600c3a919152efe33690ec84fb09f40308bbf118d09f60308ac9120e07d44f1827d0f0a33da13ec0611592248c48388c7107609f44e981f513c6277c39489db0f12275c3368a9907521c646c48567064e0ca44db89c303e2031c60084fe80c309f44e985b903ea278c1fd806113ae32846408c9f0f12276c3948c8f1202242c3358bdf0f621aec33089df010201fc02f805d01060ef41d4897513762c341938cdd0ab626fc18087831396152c1c54c9f83ea278c67f85e0990307d44f1827d00c2275c64f8ca113be070c1fd872503fe07dc1d48cdb0ad60f5c42c883519020f7c6ad854f248a22346b989da99b7020403f80832481335638c80c71aa132ce22184669943018416489d6993f01844eb81f513c6328490d42c983ea32844f1406184fa274c2dc806113be19b42ef8401177207c436d82c90f2607f44db92471803028404e8d3c859309f44e982c913b601844ef85b90cda177c20085671802270a164c27d13a601844ef866d177207c467182c9136d32064bb8093127a0ea4862923080c307d44f1806113b61e143ae866b04fa274c6718b09136e07c4164c2c9193e0d646404c9f81420274324826e990309f41fd8081048a316e0f387248593192439e40618e52242c3d882c900c2070c89e406180c209f44e985b90bbe1004600d0011902271a164c06109da09f44e9872912122f644838add1a5e16e44bb8093127a24fc3038f770592338c58485df0dca1b9c6ab81ff07c2133c160840910da21cc40487970f92016c11380f518e90b26680872880c3270c03086a3180219ac1644c0184fa274c394890715ba24fc69786e50dce133c1608c5a85931ca44808bdf16ba324c0698c010bba0cba030c27d13a61ca44808bdf138601844848bd90592338c73042c9938609f4394890917b224045ef87270bae1b6c1fd80a3013a19ac33083bb08d249fc3254061938609f44e9872911fe31044838add03ea278c2dc83fb01060184211860d0c0e0b243538c510862316c33586631be2198262dc27d13a6) (ReplayFast.packedGroup 6 0x28e05f90c881431304334409f8052004c008801511e9027640c8092801f02fc00740938052004400a801313350206506823514dd01fe0148bec80bf004c7c1405d948a29fc5c58a52805300a44e783fb00fe18f432086390c4e276c4db89d713a60bbc3948907173a225c02e89bb043a09440f885fb0802107422e8afa80bb00a44e7807f0c7a276c31c89d70c8226dc1778729112e242c3d8805d136631c41c983a90ec6277a02ec029139e01fc3138641112e0fec02f805d1386107465985fb0036082a02ec029139e01fc320889707f6017422e8cb880bb01744e384ed0052273c03f863d13b602044f1863913ae190439488ff1882241c69789b7013e027492e8093018e050c07483431f221d7c35185ad1ad5024e4e384db0052273c31e89db0c4e1ca447f8c4112022d74051809d09ee1004628846680bb00a44e7807f0c7a276c32089b70e52225c48083fb013e027402f805d1b7e043429789c30286031c0728093002e1004041c20b0bf5020601489cf00fe18f44ed863913ae189c4e9808301021ca444b88ff169a1d9c35287910db204c4911407f81420fec49e89db1be226cc03f89c719c21c9208ed013065d01fe2828029139e35c44ef893d13b6020c040807f1a6a270c02f805d023a1e1467e8557206e272c1db85f395da30c208ec029139e35c44ef893d13b634ac4eb8d35138602846f889b301a6047439e876106b20e4c4db832f05de2f7c2f9493d927a0c04932493d823a2dec6b889df072633b22f9c85718e104761fd802912ee273a050cd7113be00a44e783fb13760c0c4df89db0e5a24045ef80a119fe00a44e781f10be6342a050c9bb137e276c08e872d11fe2a8c49e89c3014214bc4e391a909b60c0c4808bdf1d6e242c3d88c410052273c1fd80a3013a17d42348ca50846275c28685650afe16bc92c83da927b26ec4df89db0e5a24045ef83030052273c1fd841d0bf207c446bd00f065502864df8363136626ec4ed872d12022f7c1818029139e0fec050809d01a633340f885f904ea100404989b6823b26fc4ed807f137600a44e780a3013a11bc2368b230802270c396890116ba235c21c89c71626047466c48d7937e00a44e78b2301460274237840115f626ec041808113b61cb44808bdf082211b418180a1013e0174879893d06c6235c0a180c701ca0cac00b81f12455235e1fd810711ae336c3924afb93b6270c3968901136e0d84049925d15f526fe4dd8029139e0fec4bb8029139e35c44ef8d3513860c0c1fd80a3013a34f442c8cd11366034c0e18ccd18ca20e44df8bd9025203cc4e3852d0e4a11bc18e831b0822235a668cd3d125e00a44e78d350a7249741ae89b71c12274c6688b21138e1e144f185810ee6225c9274d3d8052273c69a89c30606027c04e883510820cac66680c7136614e469e4e098052273c69589d705de0c0c10e8251102637d655183349be300a44e78c7986b60a52616c7150ed525de0f88cfe927b00a44e7864101420274040827325020912098c3fb02621d143358c2d0ed5024e5ef8b5d12ee024c49e84f70e3e15942b48c79065532ce01489cf01460274041841d1b7e14d46594dbf805240444e74d738426367a6b8c1310cd600a44e783fb0bea159c20e89c29adb0ea46754d5b8d461db26a9c21d222d342e649832699ff225c2fb4cf7864e0cbc18480d6985b198c6168660912f00a444b89ce99e70c541e1834c99db00a481b89ce997317ec65c926499ab005c0704ca58052494a44bc66b0262225a607c9370cc504c6098921c966b1d248af42c98e920e847ac41318052273c02e8131166a276c65282c90e9226fc618831b063a235c07084170a050b2601489cf166a276c66a81310592140c20b80810c7e0fec050809d0e4a49b466d88d7048a0c7413789bf03e22c346078a9699b700a44e780a1013a08140f3826e99ab2cd44ed8131194a0fec02e9272994b00a44e78c9f8c7e25c2631cb050edd2cd6396890117222f7c59a8cd5152d3066396890117222a5a5bec585182d2cd60148fef139d2b4e6c880b9160d25c629b87cf86ba1d02164c1310052273c31483fb1a6a10743e789db0bf210cc0f8820511ae1cb44808bdf161a26fc10bc31d0e4904c609889db042e274c4db82c913761cac4838add12022e44040807f01062b4c3ac855b13960fec3928cf30052273c1fd805f063a0c6c46b820b082e25c42fc845109f52b4e01489cf07f6020403f80830e8e1d246858725139626fc211831d063625c446b4217842e0b2666d82c924c9085e10b89e30d9602041fd8029139e1c9413e83b18c4e186213ec1e7047d085e09889db0e5623fc5a68901172225dc049893d0e8a385c3ac856b0ada085c4eb8929249a35b210bc0291832273a0fac21316f904de6b7903111dd04c60148d35139d00a6014926480c30fe47404029805204c40fa89e30f0a1d841c9875d0cd604dc18085d700be01741db831b06ea083c03089b71b1232ac4e94029826207d44f189df042e1e244eb866d0051085e4ef827d005304dc18085d700be0ea410b89bf0636083c03089b703fa0c9c41b8835159224840144061826201844d980a1013a02041ae927504e9085e1d48137060204c403089b3014202740408de7124220d44bf8327136e07c41ae827504d618cc0f38244826f04c403089b30bae)) (q (ReplayFast.packedGroup 6 0x431a95ed2bd0f064abc6da92e30a494af61e483cb0eee38ec96092bd0112173c975834b0c414af685e92bc97ab2fdc3c092ef07860f241e590f71c760044478801d17aa3fe2428c3a11bce21441b652f5862e0212979c16b013d3e0e2938f82a5e308c41aa52ef87920f2c00a52ed84620d4a54dc63508662a6a975c01508764ab2974c5a313e54b9e1e5810f06a948ee36a923aa3831b048e052e5890a1982971c43f00814b8611a896ca55f045495752df989a0d5486392af25664b5c01e4c4d8796313296ec4411b560efc1e092bca5a74b3496952db93b61872541c5c515054b6679f8900a5af10fc31052d5859e1c3a969c1b509920b74968c011002a23e2967c1b3258d4b3626481b505ba004a965d1b905d2095a964c1130a494b1e36786cd19fd4b162d081150c2a1492961c48521f54b0621f84410022010271dc23b0ba2004c36a8e3aa57f00540088013121d4af691880930c26149295dc7930f014ae65ea9122a56f09cc13882af05f94ad63688782a56717442e7803ca56318d488352af8daa1b5c67f52ad9d321492955c3c30f054aa635f82f70e194a9e0f381e104dd4a96079910c83db199433081ed051d4a8e26d918aa54336643bf86c719fd4a7e11a8350a53b1c1437e82ba894736448f4818f094601ba94dc54f0a9a059423e806e9da30ea465e83d5064e46fc12482291da20802125c7450c0216fc125503387521d1442c8921125e46ac1eb8e4b053e473c0bf9032a533210443185bf1a454a5e1ea8be7064d4a561ad8359009538861d98e20a5271924299929186b21d02947c5330c8635d2125c3a906061db4497892d126a20d44208b910f620cd419b8a97237e0ca46cd8183092e092a946cc6912f14a2e10285f8a513126c33352878512004a942c55b14a54a069388a52a4ff1d8c93ac3b5076601ba939c7610eba0ed45ca52718ab62922936c787005149ae14681ee98af1db45e08c56a41b0a9490651b9854246e2932ca9f0ec549763bf878105ae132400850c9870a432292cd2590ba6175447852598cc2199c16b86bd2011479e06d9020805300a48f3400b8052002a85ec02921792e560148b94a20300a48804e238052388a6d8c0291b613d560148f549f8300a47e04e8780523a1a74ac0291d293a160148e84802700a400940118052004200ac02900293a660148e989b5700a46d54dc180523702712c0291c4936160148d848d3700a434d469780521a5a025c02900952bfe0148afe80df00a40374ab780522ada54fc029153d2ae60148ab8a4a7136c545524f89be13845495247864e0cac2f18181092a1f02922c1ff16120a94193523b886e441a918c02900be004400a80130082441a65dc357197548ae1828a8aa4530ad41074fe5805200547f24d8d8052166c2ce8d8c9aff1e646bf87bea4471dfc4ed8354a43b1c7419c510f965e443c6f3500b80521dfc3be8bf7036a0f24805521b87461cb2908c029153e198a900c02900de11e42a651ff80520ed41d9837900de11f42a85009805200548044a8180520d4430e8a810c3147e6261854ca3c702e408b4e27836a389a5fccbf9167937d610e85b903fa178c6fa88bca34b1c8c30e8e5f05b608fa8d1c7731987330c49f515f8e321c5c8aec5811a5144f689a8a7f0e8e298289ac7450e96297a897ca770e8a29e2885c715191d43ee333866105ae0a3a83ac2ed20e943de01480130022005447650d78cc2435c33250ed8fb21f7a875c0290d763a14332877f21af1754864c2d5051d053e2fa85fd08de172c024820a819b12fc1fc8486816f1efc3cc80cd029e02da863c11306a9413e1028e8aa0831b5c3c14d35835634d2813c2dd05aa198a801c1b51e893e1e31186189f0710d428e4f45835a153a79ccb191a453c2e26786e49da320244004b398f7a1f2418191788747242c3d888ff154624044258b910e920e6c1858de70746367c1b6836b092e05e43de8cbd03aa2ce2749c0490a753a26363877c9d07108c4b64b49969224fa730c213127d396608880848207040c0424c079c9a301c6f34e5591463c2a55ac029090a11f40b2816d00de2ad40434e1f9bce301c7514e099722379a6fbc7450edd37c65188a2d13fe28bc5df8a129b7f28b40fe89fe9b6f39644fe4d7183620f3269eca310cda28b269ac0bf02dd34ae014878115021df267fc029002242f267ec567147d33b62dc85de99c312dc24c84d899b70eec2a64cd98216147a668c1b71bc932e60e381c9031601240a34cb3831e0ef2652c3030b722fb2628c359072207941204bed89b632d4390842b0852211c6914bb792fe2f9c7fc4ba78792442a591c59f174d2c4e0148013002a004447e4afb88d611b424f8420950306c457f49e39496293c8758a0293bf012413949db85b6017a4ebc1150a3d017e014805e93a700a42d08e99002600448ee803f007a0d524e7c247000511d62e98474938f0c0c89749c3863237da4dfc029030e01ba4ddc74d176d07ee01281fa92b300944ac49b7807243ea4d9c749204d000e3b3800292ef00dc79c447588ea47fa49ec7231ca924ee4b18f4487471d241d144af87d212ba1f7c3ef1da1225e2648e8290331b148f1475f8ba23a22245c74d1b6d119e2ea91f887c70f8c24543fb862a435a080c19b02010a6614c893a86870b4c7c341df83d6387a098c1df1501) (ReplayFast.packedGroup 6 0x284c4f488ff0b021bda96aca35072a0e8a969c3a910bd4a260628084a07728d45118a7114f640ec5074eab85ba4b524b4c2350c410e8e51a8a2314e229dc4958a0e86f30e8c1bc85eb12d240dc1d983b506ee4a24037496986f217ac81383a3267e25a475581b5270a18f420888f911fa1d149c44eab92d20de42f590270be20e8c99f9173159e3d1404488f911fa3b9c31386391fca027c00e86a51a7125a61bc85eb074625a43bd8663178f0e04618496987460f1c1e183790bd6409c2f8933f22e62b3c044803f008224144b68ee70c82027c7f288f10df62fba1bcc3a312d21d8c1d983b506f23aac0374969a69e4b4c80183a312d22f1c9c2933f081e23cc04488f911fa4e343218631003a433404f538d91f223f43a280890aea4e4a9a7d003074625a45e39385267e10041e187790ef6166c8ee8a89089201fc4b6809f0eba23cc2dc8b13269e23ec3218649003a4e1e5df88f0a69f2c4c9c688f2978f25a4969900307464cfc04783c5077e2f1c22e844923ce13fc8f18b150b5543963a291ac92d34b4c80183a3267e10048b98acf2536153c04388f301120a141bc8763162625a447c90e50cc616dc2e6809f219a0074321938d1fc9439647c808701122c4c35193991a723f924b4d33f07462b3c8b980870112400c2a783790ec62c4c020803d08ba148c1c1929b050a01a401f803b0a9a10041e1896d013e16e439286590efa43944638ac90f62241c39588fb178a192439a8e5311e2071c08f8968a1cb43942f1866d03e24a7400e52d387464cfc1dd9343245a15345e393970ef64b4c2648015269e15d404488fd0e8a4e1c9ccc6430c621b629cbc665070a154a5e3c2dd1512021a1d1c3a3083a2f1a9cac01127112f1e1d185eb204e4cfc5e381b5112e4e5c58993950eb94e5e0da9391802200549b44bc7874617ac813933f22e6190431e86391e8a48cc47888fb003a4dac81b83930e622f1c78952339c7e00421d1d33f2466400c1d193910eba4dc49cac779079d4e461d1900327220f3a9c9cbb11fc94e461d19003153a2c4c99f900307462a7400a801111e601fc020896d013e16e487b8401271a23ec3218649003a4e3e4d388f0a71b00540088b470e5224045ed85df0cda007432381fd11e14dc62a7933708ba13fa1d1d33f2466400c200808f05ba409c9c58a890b6e11f4043845d0892116427f93370172153c58a83a30b55208e51b8729060a208a9abca6714fa29ec9ab8a6e8747479c16782d505ba0f243bc875d0e1e4dc40f8820d0c920e8c53385e317b64c1a1d1cb470e52257c4e68a2d14d2286c1d18a64a4670eec9a1938b133e153444b84c9246601b486b499f8776267c2a9538b85ba3a7c86b538991f215d45d888faa70f23ec5d888f8a70b0044260922c9da3366c76853838e5629f29c0c30510a14dfe292851d0a62028a9a2ca37144a0c2c9a2537d946629f44e78a0ca6ef4ddc51a537b94fe29c453d937997ae29da9bbc9cf141d464650b919114054dd65199373860a0db29b8c0dd07720aec037536f9fee250a9b6d3291452328c4f4536b91fa4da62b3890ca0570c1481553679652253a9b2c08f07994d8e2ca8015002239e29aad3551d45046605f8118a6c31c14323820d07720aea8c9c63323254d7e008801c933f0054008899f08414cde05d9336a6bb177c8538ac92652248c6f3535b8a4216aa9acca8d1bcd4d5e8668a74a67f4cfc80180130baa409a9aacf19165d4d4e18d82d9050f0a1c0f75351878a0f1c009534f8ec60de42a9534d82ea1cac519534b9cda1d3451a53498ede1db498986a5262942369838b5d17be4d24521908d13ed4d266c987310652242c3d893312692034c50a8bef14014d264f28bef13cd4d1e5198a27216a27a29a2ca1114e629f45f78a24a68706d40d68550a6830f2c1e48012a67f17542418661259a153299ed339267705d451a533982ea28dc5168a2f219a28c299bc18702dd471626091c4a66b0c145fd4c5b98b61882999ca091ff228ba072c1470292062c0725331945e41744f9532f9462168c4fa532d9482136c527532b94822e844fa53299452136c5134ffd88ba3ff2993c56714794c962b38a42a64741f453f532199fa29c298fca6f141248fc531531d94fa284491f8a6a99eb0bec67a531b94d229c45078a231beb0c0c6fa531994fe160452953178b02292a98ac58114994c4e53c8581149d4c4678c9122a61f1604528530d8ba21c92985c7910eb94c261818beea60f20fc4808729144227dc3888a50a60b0ed4037496592ca1a942e688f4a6072a4c19a4949929223ca742c06f08fa3a12980c1b103560e425a4cb490e554b4600992d0a5ff415c28152fd8d7a1afc67f52fb82d6153a97cc5c50c2e1884314823e9f6319ac7d84ec78b8a18a430c415182a23b1a958c43925614bde1dd8468a5bf358459285a10b3e33fa964c10506c94af602d88db0cfd402e06f875b03212f5618c831706f9185630a85a10b3e2f543bc87751c76274c39180929c7716842cf8e3b047a402c391831725c61882805c23d06aa4b7c28d875e9c770c64008823d218d2f5630a859f0b422f54089831900220f249114bd58c2a167c2d086cb0efe402c1e183c925de43dc71d80930b8a3bdc47946158c2a4af43be86c117a9185600b92c90c2a0f241e592c08c2b4b2418c87830c2a))) (q (q (ReplayFast.packedGroup 6 0x28829f2ca4d194627ca9edc6eb053e1b929e8c9eb1e4e280264dcc9b14114d360af806ea67f1d249ed52bba69a16741bc92bb0b3a4cfa9e5c01102c64f9c037534d83da10749a6539b8e920e6c1b55391a6d22c4a9a6c1ed0c721e4c9a6536d81a62dd29a6ca9d06f21dfc3699263802644169c88b12a1f7159c51c50bd8b364e6c47e475f85de281a147c30b14410976049875f133507b612e81ed0eba1e4412e828f20b20eec22e84ff018e11f43b1839308c211240c981ed06f216749f193a90a9e441432581a3035605a47b986a30cb202140a4872503960d5c1808fb712d627645338a6f14a228842dc8329106e20c456e8aa30c12181c19b8e75844a356607c89b6851f09740f683791cea192c22e846108920a3c3b184ff0eba4dc41c980c7266e063c3c883b72232165c3ba82ab27ae4844391899f04c6364c7db88fb23ce0ca45ef9306933f02e401e428f880210841dd806b0a9a154c9b08d591a6a15d4147814d0b36165c4cf86d30cca4f2c3b182770726071c0a190bd14a2290c51089c713ed42f6394890912161ec445a88ff188224044258bdb217a4db41858368a17b287c50e8a1b13ce158c6764e7586f238dc85e937108ba112487d93e30b5539be51e8e6f1489344e33082d70ccd09760f68401269a18d49f2825d1cea16649ab93d10aea1ca448088ff17b62e445a68d131d4634f47254e7583da4d3431a845d08924f9412e828f1cea16ac241925da6c213fa73ac1ed269a18d49f2825d1cea4d5a7d1cfa30d4a3a8c5184fa39d4628ba73ac63508ba11241478419080213fc2ca89491cea49747d14949802225227d1c5750502198c351872b12022f6c9318d1394d63e8c6895263a6962f724a4cb13013e004c4a492d09ceb497403780df01ba39d292ec5d527b139d6063925d010e39d418b91e30a4139d69e38d931ce9497600992629ceb021c9eb8e8b03e22da2147c421077601ac036855320b234d473a80170a4239cc2d58665011e0a3a265cb4527e1097620081ed269a18d422e93e508921164265837924ba4f8420c859d04ba13fa9f0ca3314ce29ec5378a7522db16e433693e09d3f1b4c74f425d818e4fcc0378b6f06f210045ed8bdf27e21b4c179828105be097411882bb1b2645b29f8c01127e14fce06e872912022f6c9f886d327ae021a9f8cb13013e004c479801d0cda33b292ec59d08420eec03585531cea4f0436986650f2649729f7ca53148a2e844fc53e583da4d3431a93e519b6106422e93eaa7a328d453b8a5314e229fc3a686a527a14fb60e38d82a7d7153424184ff26e244149f4c08b0db14f9e36982810cc54bd618c92f4a7cb07b41bc92baa7c74f946f0534d83da192c224837908024f8c9a693e58b9a38dc655859d0eea25b433182d301254f8e0f6864b08ba42f420c840109fe4414365934da69a4cec0ba89011a7a28b46df8bdb0bcd43ee2e68e370a3a2c942cc8cff258e198c3108281068542f62e68e3708420eec036866720b24a1c87d4119823242f29f0d3590bbd0466118834d06aa0d5c08c53df8dae08cc310535b9436433450f4e6f9482433451f41ed8c8e18b4224845d06f239bc6448c330ec61bd40f6841909fe4d84882818f076e120c7c482ab24221c8c9ec85ab1ce2022c0d980db04820d5437b41ed88420eec035806d0a9a154c82c81ed1cea02fc047935aa7bb2fac1b553db87420dc29ecc521017239e29ebc5d5250e198a737c6471cdd3e9e82c847d01164f542a781b3018a3e9c67a53d582be05a47d3806ea7a706ac0b4835503ca02129e7c8cf23b94b261aa834d259200f2737ce6f0c5a4f3a9e8c58117b94f3e2008175146628b46df8a2f0e564f365728b3ca7934a9458953c78a421c9408985d500794d862a693c70aa54cfe1bc9188a54b004480490f71fca23cc1cd8f70a20b153c9b889bf01763e9e7c480849cdf11749e4864706f218b435d877f1f4e1c8c1808e6f0cc60eec0f584ff017a4f327d3c3792312167435d877f0c8e18b49e4845d207611249d484610e4a16dc2ea93cf220a0d8408f936108020eec332855304ee0534992872d120224244258bd91f4e1d245148a1313d24a945134fa79b263e9c1b9933ea79f01ac21084ff01ba364c9e6c8f511e223ec5f78904a793191c9e48317063223f447888f311da0e6c7b888faa7930de48c4859d0d761dfc22e8647153a1c942ea93c927964d8620c84ff00de4cdc2a9865f26c14f2e1dd899f0cca154c1698d3506a94f26035842109fe037c06e8365069e0d3401e823719fd4f1e0d79336a78b10a42864cd7969a335a85ec011217a017c1aa53c38b2a166429089c319fe40e473c53c1802205ba7d3ca2d14ce0c141cd87291f4e0dc29dfca3520ba27e29dbd0cb276e14829dec2d5059e0aea995d32b149d4eee14286669a2729ac53c8d1314fd4ee653e8a7f25a627ea9dbc59519fd4ed639293b3863a0c6c73c53b186360832944c7230baa4a229d7ccff25fa120c33253ad94a6288c38889f88997166c36884caa7571aec33153a98b2e14729d3c3850aa94e966428a28a74705d487b53a19732004213ec5eb0c522b04365844904fa18829cfc175146d4e7652284db14a54e6e0439390a727289c0018a46a71b0b743be538983de021a9a7d08d0e2e0db49a2c84b260d4cfe6df8b468def05d49a2934d1452) (ReplayFast.packedGroup 6 0x17ac312863f238e353c67c854b07160e3418e828b010a439222cc64304fb09f40d183790802132c2f890bd08b21be47d38d5f245a154c82c88fb010e02241bf87290cca240436c8bdb0eea1d749f84fa78802108424d9275217a018c2f994168df309f42f8845906f2068c26590bd08021be46af8763245a505a37cc27d0be211641bc81a3099642f420091c70df248b45ab86610eea1d94a0b46f984fa17c422c83790346132c85e84010a961d8c1c5831d282d116632386f906f2068c26590bd0be209f422c8fa6a17b119c2a58d149f4f0e4c7d387231abe48b447d803f007a23c4479835503fa25d44824d5f8e46152c6af4fa78802108424d9275217a10842a5857527620e44142828b0cba01bc0c793cd1f4e4e1237cc1a306f2376432386f89bb30c6c6ec46f98be2132c0d1837908021be42db872307120e2c713865f02da496447d923f11e51be613e85f10996068c1bc876308021be485ec5f327991be62ba84010df2152c1c5831d2799018e210854b1a2a471c2ba926107220a14145806f031e018c85e938480c723ec47a801d11f223f43528062a4c30c741bd808724c147ce2ba8b570a9650ec1c545f18c7217c237cd22d287e19822f8d1f3206e17ac8e385f1099615d413e81a306f2107437c8b570a963454a1b51f38bd6132c0d1837923e64d14210849b0a96345493a857518624ec618e837b11f623e447e943d0cc510862108552a68b17ac8e381a30d7616742f9866327ae021c0ef8c30a3e717c42f584cb04fa068c1bc841d083649d48e386f916ae152ca1c8d158636345285ec1b301891be62ce85f3217a0c6ca2245f38b3a0c740b691af2709132e13e81a306f21004567854d0a9e4a6ca21848302d60a142f986f90c8e47cc1c4831b11f6021c26551f3850a05ac5678aed056a47cc9a285d5285147ce0b591f309963f9237cc5f303464a6c142854f02d61534241827d06f210043259447071230ac9d886f90575511e5678aed056a4f342ea94459d2a3a2c00953cd91f623cc47a88f10e6207f49e645f3a886068c94d8285159e0de42f885f307120aec18d82e111f623f47b7c7290752242c3d883d49c6f08ac16f427d83460de471b802d0c5a09f418d828d00262d8e0b5839084fb4f8c13e85cd03463dbca2185750c6a100410b88fb003a23e447888f312ca07f43958bdd12021c545b1544383464a6ca20c3b30ec53dbe31a8f6ea87f23ec47c88fd287b1a8c0314f6fa7c609f40d185cd08023dbca1cc575286f085ca1c4f6f959e3dba9f1c37908924f8a13ec1a304fa0c6c618427d834600b42e68d4f04fa188c98581a3005a17346a7827d0c4650dc2ba943ca1cb15d49c292d123ba2c4c8729008a87b30c4a1dc31d287323ec00e88f911fa25940315437834600b42e68d4f04fa2b3c94d804111f600f447c88fd050a1cac33188ff0d462d342928c85121d42ee54784e7217550d626284c90c410a1e2e882870472004aa19c1fd141d3dbe47d88f311fa007447887290cda3dbc4805431a8222902a17ce791ce150ae17e826aa8434c9c534541791f6021c044808509954fae5508ab2850f0a1c0094da388ce02245abc6611a261b62210c37f0ccd068e1bc840103462d5ca0b94210eba1d8c39987350f16368c224842109fe19243189361031e4fac260806f285605d4a16ca2d13fe28bc6fa8a12a8574f0c73985ab1f124bd40d991548b4f023c2d35429810e02240428948a84f29c45348a77141e288ca12c6a5119d508e8668a2ca843505c5ab81a30c861924318933ca83321043d88337281f287c7fc89fca71f1a943074cf99a26471c67c4b5783464e3c3188b56a71f39440d1516d8cb21c925abd417034610043248b57146a29a4a0c8a7096af068c1bc940f282e2d5a623ca6312fe28225abc64908ba190c20084ff018e4d845ab8a2d1b7e28bc5188bb90752311a5abcb5714da298c4d38a0896af45b45328b57141545b69c7916d21d14e3ea1080bd062e4e3c47954218e4a19642ea877f133e1cd48aa50e9940e43a450d541f90ae3c4aa07c1a30802505c32186491bf2503c51e8a45147e2904a0eca01283719b4894540fa81e159c5349419941e2d5e2dc81fd16ae25faa09c39b2825505e31e81a2a82b43ec529541392562852a08c56714ed503e2b38a70a7e71e4c6554bd597aa1c920f6cfc50e49068e0f681a327e61d7431c8790a81b017c67f8352a69f27844b98a3714f24d3c53f540b800628c2a04c0bf0079501e0d99406a61f4c3c53e5407835615427e6cfcd148d50167d1876aa8074bd439253a59c9a4e9451a5401832201ba9ffc3a923a14ff606f84fea38f120c8e34e3d890638f29fdd28726894fe62c08a28a7ef43dc75192d0a7e7068c0f6841d0c824f069c9856726754e262d686eaa69f486c51253479466283453793f314e94d1633189db27121b6295dd32514f537e651a82ab8ace289a0d1c1ed25761d8c1c9875d0bd60de454e81a30b3a165c3ba84490e4a4f5c330866327c60c0424d82770556077c0378087031e063418c80c11bf142367c68a8e9bf3100422e8461083a19040a19347211a1c5c9a2836a83472a740f692bb0ec60e4c2f583790a9e37842a68189093634d403793e72782068c392830125ea0534200845d08c210743208ffd1bf2050c9a79346a7eb283453793f39256)) (q (ReplayFast.packedGroup 6 0x511c2c28a8f116e21bc4808bdb1826242c3d8867d0f7e33b458481c108120f84306824907b5515648587b10d06515404b80992205515648b9454a8a7514c9904fb99f723922a29d4531402159c50754598cf20eac70354538e52514ca21495d8ba62572a2bc51d0a3e10d4218811327ae34c2a2ac90715ba51442dc944712022f6c60990af8b0a42baa29c90715ba51442dc944712022f6c609945313ba29142c28917215d514e7a0890117b6401ca24890715ba51442dc9447182644fe2c28587227e2a3aa28c21b0d6224fa48bc90b0f6224045ed8916a89f2914203944d892e177aa25c28500dd20ae1428f89155a243a1d6c90b0f620eb4415544997b619dc2498ceca88f00e401b860ca88715d40319421288651160ba8a2ca8871a0c94d828507662ab42f688f30baa0c6c6ec938722c20e3c0d68012a87f1ac43b6543d88fa1292923c05b0f7e222454784d3236e16d2669c40119a6047a89fc56d0f7d245e9068916a15f161c7d75029880e19dc2ef48d58cfa235446c87c501aa40a45af832a96a307f4395890117b6178c8a78495120e2b745ce893912161ec447f8b4d17be2d44357920d215e19f438c88d91d6e1f12857d20d0cfa235446c87c90f8a46dc89f4b5183fa1cac4808bdb0bc610144838add17be453c80e8b510e32244492390af065550ee06a9439874e0cbaa1bc5030a6a3dcaa15c87308113d3e3578f4ea79b149c28e534f81d204b20f6c11308620102031c06303da1a249854c0f9c9a289a5b9c30b20560cdc0cd80af15252dc63c887608bdf287c78989fc83db018c2f486930b8e17ec607875c80c7018c2f78b7314fa4d3c53f8b710b8e28dc2f48de70cd64f340f6534f8bde2dcc031934f14f92dce5b985c714de17bc53a86a500c628cc53d85e91c9a49bc4964f698b7e181a5bdc52508a2147a5b9c72900c617bc5b98f690b8e4d2c1828b7aa4df2f7c5c88de724de2c327b4c5c726961ca45188a2f0d4a23fc5a6876b0aea1c9418b831922e623b25b9c5ef00c62dcc6c985c726961ca45bdc8ff169a1db47b4890117222f241d08de70cd635325b9c063145e17bc51886a516e517be03185ef14fe28dc34085c70bd20c141d085fb14fa07c45bd4ad982c6153a2f7c06326961a042f485ef14f628cc18283a10b8e353441a8ad916193536426892f06d61db413b8d4c8bdf018c340863b0bd217ba9fdc7f320454f8e1d0830506d543fe2e090fea70b05d45174b738e5623fc5a6934b0ed917be9a5872b11fe2d342e3876d0d46264a2f4c5ef023d018e03185e91a9e018c34693850bde19ac9f18a6f14ea29f453d86a514fa1d145b98e4aa7e3195c1c753e3a7c629fc51283a906064bfc83e53e38e5623fc5a693950aea4a6a9cac76f225e1d146ef8a70a70b1a040314fe5878e0f0c1e280111fc94c269c28ace9fcb0f141e391dd013e3f949849008a3e7166c7444063823e018c2e385fb0eba303c9e691c5206e0ed4037847d245a368a8e2c2b5206d303e2e3863b0dea303a7d2c3c1077e004a2f6c31d0bd9018e08f86390b8e47cc7d293cd11f22b3c8e28063204e06d496851f38b8e0c6c233828d276e11f42418663040e01bc36c8165204e34527d2c5c70c723e948e28b57090a018c81381b500262c4c3a2939480c747145ab84850a9611f468a806323e53e9608f86391f4a171c56793e3040e4a6a9f1c11f279a022404386d90cc60a1494d53cd890a0ffc33084c716ad4ede233828d03de120c33182db0db14ec621883fe88f3153c2a6816508f201ba92cc93724b2082a9ccc0111fc947d618a91f4a2c31afc8b04dfda04e37f29c3c4830d7a19829a2ca71141e29ec9848a22a4c3241447a88fb261223c292cc2b5071948fe2e485cb0079446e00a90e582d61552636ca6f141a31b45334d6394de28346b18a66a17b280410e8a149f4f1aec5444d31808200f429148b39a6222ca6fac2d705a618826b3c1bd151d31b66fa8a208e1f439c49046f98b2a166400a45f18a524eda2f5c5671429132e5208a4f143e271c4fa44598b36068c00a442186ca0d3a08fc11f07ee0fd413e437f942a31b44f5437983fa2802196c23105bd0a1e25d84c90e1d09f682c91c71a2600520d1c7891b31047e13e81a306f2047c1968acf0a9a153c94d944315da05ac1bf82b5050e45b43c142878c86120c0d184210baa0a1c9fd44218c86120c04393990cc617ac37c432d823e09f40d18379217a0cb41da83b30eba01bc3c28733093648b4a17432d86f2068c85e8459023e0e4c13e840108424f8c2f988f5003a23f431e86fb26d623cc2dc866d0bbe231c41d845d0c9213fc47880c703fa0cb2210c379034642f426585f1245a108437cc5cd285117c61bc81a3217a09f42608d5f0c62498439244cb86f2068c85e827d0bd618948e392611861047e13e81a306f237643b184cb159e153c94d803d010e021401d8089008223f40b28285071230ac18a852527321e0488d87330e6a047c07084ff26d1132e22c83790346376413e84cb27c617cc47a801d007e00f4043803b11fa18f447985f10aa61be4391838906aa244c142865b120a1dfc5df8735285623c22f8c8f30a960e2c5ff8649270e47d2265c45906f2068c6ec827d099617c491685532852173437ccd670ccd17c62a5838b0c620c74a1444cb88b20de40d18dd904fa) (ReplayFast.packedGroup 6 0x16e44808bdf0ea626b44b989e10db64c740fe914f092a101448b88d4911b2c3480293e2895b191c2564699815a035a256c06300ae284453f86990aea29ac53985b914fa25cc4f086db111a1cac4588901120e2f6c5ef8add19a6401c83e84ad13f614d41d481fd24260cba256c1c30ad615b42da87bf110e134c25684a892ab25543cb469980ae018c53594650d3228dc1c98a7d1ee2191c5084699a8ca4dcc02b92750d320ed41d99201159e2a3447c5465a6e6510e3b086fd0ec54dce02b937307724a6c34389bb159e153ca2188f8a6e72234426805714fe51947368a370736153c0a69372a8cf073c1b5546580ae2b3c8b988f9051a0c6c6ec838f035a0594a31ce2519e9223602b888d14f9518618d838ea8bf178c5aa8ceaa8bb0b541c5427f84fe0e22a2dc4db142913ce5ed8bdf09e6228aa2bc66306f61d8a3b2d2750ec90c8e1918b74a8ab0e541ea5453829a40aa66ec31719b94b9674a92e511f6389424290f4a88705ac67a53cd8462017a9d3cb6d1d454bf624b8f4c89af135c2aa40578c8e015a67ac5d5270e33d400952c38036174c9614cf58d7e4f5a636c20305060aea61dc6bf00252fa62e9848505592a3623e84669377174c242938722c2446a02bc9bb0d06015c53d89bb0cd628340318a6714de2a3467149bb97d2047c02b8a0d00c6299c9d78c3b18da1d8c281818f137601bc1d98a3298db015c0318be9187628345338c6d137628ca636c06300ae2fa408f93af19ea31b418a9305036a0efc9cc84830d7a4e5a67ac05717d2018c08f93af18da0c549d3930498db283453381fd148629bc5108c6d043a0c0c88b883f17be456a61dc575261e047c37b937d25360ecc14285ed11f6376418d8f89274e0e3c0b591b0951b2a347254be980c6015c5068a6703fa2fa49e68a7b023e0ea44dd8c3b14660c5497e94430b4e33d42d581b502d6389c87783bd031e140a67ac78d09061af426a82870cca0a9c67a5443a74e2b3c97286bd0d7e4bec9cc52e59d2a23ec2e992e4a74f0f041df939909061af49d38664a5fb149c97e85990b2a4e6435f828b22c20efc6af8664a79b29ec2ba930f0a4e4bf41d48c3aa5fb2dec08a92fd28ad4ec60b6831d159e2e6c1c8931f8b320a2c0084e958baa0c6c74a4c3b93b226944b58a2119d620d4819488980b61efc4448c3a99231abc215860698772a3c2698c9097d3015c95d4b518ace29ea33ec3c1077e4e6226bc46702da23ea02bc0630cfa015c335868314d21d1460c40578cfa018c02b84a509ae2d44a2244d780c619f453487450e5623fc5a6876f00c619f439588ff169a05d451684d714d11bde2e98485276119f602b84a50cfa1a0c08f876309f6400428185351ee6063c1b28f0f0a9e44640378017017216ac2d383b3200609041a986f68cfb1b6c33e8c3b0cd62fa4504894d14e1403e8a789fe9877015c08f8c3b141229c40fe872b12022f7c1d4900f065d30ee33e86db17d32ec438c874512de27745079433288519f602b84a50aea2fa498a85270cfa1a1c2a789bf09fd19f602b84a517d229c433e8a2f0d0b0e6c8e8467d80ae12945f48a710e5223fc5a684d78e8a19f2252c68508fa135c20c84a497d3015c2ba8be90d0e153c4df8b450b72334c2814be980ae30ec3a287690b721cac483882b15ba2fa267dc90111fe2e44a248b4d28b22a86550913e98772db4394867d0b72241c56e944712022f6c609890b0f622f245bb903326752dde04b809907b520ae2ba93cd263119f608f80570eda1a8c2ba8acf253640042c0882a80af018c36d80570cfa27444ce89631412298c51f8b770ea61ca448088ff17be2d343b787150aca07f48a7931f1b52101415288d496ef4bcc538467d80ae018c61d8683023e4ebc33e872911fe2d343b7874d145a2d4693a8cfa8cfb1a0c08f93af0db62d44500872911fe24245a688b516ee1c642b2867ca48f0044804467d8e5224045ef8bdb136a26044a386830ea61b6c2b492450f8a236433e8ced161225640678c9306512dde4da8981128e1dac60b86b10aca15a49238175052227fc5bb806e96a31d4c36d8bb10e322d444e0895306f2510e2dc914f0e5624045ed8bdf064e244459e83a7092a3d32254c4a90c0d2d462dc872b1202241c4848bdb15ba22d460994471d7e2d429d7c683116d2d462dc87530db62d42982c2e31c424c1261dc0632842015c61d8a0f25e71d145d84f4f935225bca198ce3248a2cf420288d49bef22142694c3b80ae1cac47f8909169a22d475f8c3b1bee291261dc72b120e2b742dc944712022f6c60986db17621d145a848b788fa135c25242e387160e240b2944a80af1b6c2ba944328a6015c504872911fe242c5a687b1116e28bc3a6899d13a20b8a45bc68325360a141d98aad0bda23d42ea831b270e37f4979838e85c7161c62b82e31875015e2ba8057128e26044da8a010e5223fc5a688b713fe3934358872912161ec44808bdb0b7242bc8dc920d0bc122de341929b050a0ecc55685ed11e2175418d93871bfa0e3c0b5900880af1caca2a8581147227044838add0b721d4c36d8f4f122e015c45b4f4f8d0615d438c874d0ed22fbc5138607142a0c5494d828508460ecc710838f0a4a0efc0d693ae80af015c2c389c10b72241c56e944712022f6c60988ff169a3d3c3b648b78b0e241c56e94510b72)))) (q (q (q (ReplayFast.packedGroup 6 0x1294446811f00ae1aec8b9854f132f4f5445bd3370a05223602b87870ecb191c02b873124c2240494d8bdf0be609f42ce8cf511e623c447e83a928dd09f62e9848504f91ad632386b48e0b05b46b285ec8d6b015c644873112022f7c8828765258623fc55180570d761ad48f9877d0efe167467a936b00220f2481d8df90bd6311c6cf938921791ad602b87650e622404882811f116e01bc961884b0d761b6c38286b526d633d42ea859d0cc6462413b83cb2076364c9cd8df88d6b1cc447f8aa3120e2b744808bdf0ece02940b18a9d0aa6153c2ba859d0b2e1de400894150d6a197c39283010632265c81d46b58e622404a0a8b1f057a242445a8ebf120e2b745ef8bdb0cc60b7c2db82131bf2311ca2386090c1a12cc35a842911ba207c3cc8311111a29a45228a0f289e3d3a446cdf910962f7c3a4888c932f37e499385eb188e1d242dc9253132e28023b2c11f00ae2e643c393af0ec92e66398890117be441402b86bb23ee05945cc859b254a015ca358b990be616742cd86bb27221de41c9946d0516005480488f328df1bec4bd546d8cc61c8c1c8546b99ea0f1c68a539180ae1aec5cc859b0b3a17cc3bc8c2b051600549c852a59fca1dfa5ccc05723122e647f2510580ae322402b92610d763e2410683b9254a47cc3be877f0b3a4ef4882546980224daa952c05724c20ee435d8f89041a4a7414094690b3616745898015254951a68b9918926d63d14919526180ae1aec7c48285155a198c332848328ca0f141e183c700224982a32cd5f231151663bf91f32681510e3ac87491bf14e562cb877ca143428403753898ace40ea8fbc11f0d7601bc23e943d272e1c0c3bf50eb878e4d4400a90cd80222432864c1070079428623e90ea90f31de486485549057165c2978d31020e2dea411c0df2041018e56e8d2f0d5224fc16086e680af21e4031805714fa20ac3c88a6b14e616e44d689e10e5224045ed8cd30eba19ac54f8d43191e33b40b98a37072a208c06390070a06291a803c0cf12b13ad69b0850290f321e403180571056298c53286a514ce1e4439488ff169a39345168d43261521e643c8a6f00ae20ac031864b048e4332494c5b91251350e55c876092532c244ac85de90f33ad46a189f30e5623fc5a6890117be015c4159389214228fc43c89290e2a1dac2ba93150a9e149c83949298e5623fc5a6890117b6334c800900690f320ac75a80572712350c4f9872b12022f7c47f8b4d14da19ac49490a1147e2a7c0b98c41133a274435693950e2a1c6c2dd8879149a149c27f8b71831e2dc243cd1f7248621e29cac9290e5624045ed8c8f19a6177c0ff90010a063dcc2a791190b56064c249893aa14329b44b1899d13a24284a218a2e8f771eec43950739ee613fa75ac06300ae192c41593890cd6091c54f81731d6a1ca435285b91202241c5ed8d2f15ba304c5848ced21461b9c3729073288e303460281f703fe0b04267805b0f8a0f844bc887310f620442c38409085a4e541134eb580ae20ac6a19389153e16e4396890111fe2f6c5a68cd31d6a140c8008f73031e153c88c85530b56195c8a68a310e9a4d2275aceb528872ae45b850a18e9a0c148c390a122ea42d466682a11f5d3ad64ea8967134227d45208a310e5a034c3a6830512022a2c2798fb709be13840fb81ff073e3ad205fc54f16f602fc62544bd99c2136425e8660a7730a142f6539597b62c244ac80f91716310c9b9c92f0ee54bce0b680889db71d3476d52018a6a13ea6a1c82b00c6015c32582471a8629bc866ca7525e60e4c3c890cd15721d72866c6a50b7226944b58a330e9a0c14726892f125a20d466088631096301460683eb26ea0dac05a81d5058a1e8c4088825044e40146754d43905614f49798393219a4e243358a9f1572063c810937300c6015c3258729009248042318d42a713015c3c8875d1055350e35280490e56240448388ff17b62b745a68d431c9a14bc51493798b021dca9b9c9d1133a28fc517874d060a1cac7db890111fe03545ef884b169a39343b78bc10f954336979882b00ae29b42dc872b12022f6c66987910eba2a7c55c818f0a06433298ec47d24e94bce415805716e1492e2dc8c8ea19b43341ca8a30a4031a94480890717b634bc56e86e5099a350e2dc86a519a6350a866c9d512ce26845368a41146216e4394874d060a240447f890b09e6228c5a687b103ee3ed49259454a00f4c543b94d4d8e9a0e541828d4c9ee30ab494d482b9056015c53c806314d629fc3368a730b724d5c39483a912022f6c5c88cd3152e1c642b38fb7148e031c27e8535277134e66518a24922f07c46d4482b80ae018c9ab8f711056299453186a51a7229a2415c82b14da29c448b92f2975f1d145d7491794e2258c4ce89d10e5219b44808907172234bca2c85ad0ad61b94356913e9057245c53b8729120e23fc56e8b4d181a108c41593949ee3018ca10806300ae4d5c99088d5122e1ca4480890711fe2f6c5ef8d2f169a4de448b8a770d4a3ddc4ee89a912de1c6475b92450f7a4e5435285850b0e33ee3e482e72711245e866874513aa259c4d0872911fe33ec5d648d59482433452244ad949e433452940578c8e015c0318a7d095a29ac53985b90e5624045ed8cd311aa510c27d83930a6a217c4fd48d580ae018c53e84ad14221cac5238a6b14e6) (ReplayFast.packedGroup 6 0x24a445e88c91546310458c91a90f910fc626d830b0b7219bc2b487c10f7a2074911945f03ee40143ce836908520fc4427522389ea10144ac83290f3a4a5c41b82230dbe2b7449f503fa07e488a79ccadd1546310479c546b86161d244285223a4461e0aa34cf7914a1372e17386a91b951a7e34f82070bf551965188c9d13fd513e513910d13d1513650f907f14152e565ca87630bf650f615a83b6a86f290488689f4a737284c5148d6513d14d960469364a2670f243c14f4f9e9e374a81fc3cb0f051d4681b854f056a062403740b7816e118c3a8864b00ae171c3448e390bd217ec0f889370cc61b4c398890117be312c4838b9d155a1c9497a8d7112022f7c62f4d71945e28c44ff82ef2265312e62f90f68ea302dc3a885e90ecb1d9481b83b70312153a401c0a9057d1d4602b8d71048e02dc3a987670a7a153c8b9854d029a19643278725023e1d8c18080c30726312c9b892f50e5624044258b3f0ea20db4395890117be242c3d888ff18822a8c4838add10962f6c4014b3fa86e13ea15fc3d507ae0afc0ca8b3e8ea31d449f14ff3892651326b8c057016e1cbc47f8aa31202212c5ef8bdb1fe64c949cd8d931ae240fc9f1ca2d145e289c51485b924a535c66c98b7b1ae203a46358a12a737015c397890110963fcc3c183c90796153c54e814d205643da7f9c2471fe623fc551890117be2f6c38c8057016e4c943a987670a7a1d446b8939a90071c641ca945510060afc1b4539b92022f7c29e87670ea61d4448587b111fe3104551890715ba212c5ed878327364f2e80183cca7370af42a7814d10071c645938c5f23722ddc38c87170e2a51541ca83d71f6e0da40bd81cf04f62094410881d0f8a200c413820105e219bc2ef8407080628fc4c68a39142a2c649c44d719ffa1bdc5bd8dd31e9e03a46b8808f066e287450d8a15130a26e42d18eb7072a279c7db882b019e4f5c33589289fe7015c05b932508c61e0c1e483cb27361e0c1e583c912161ec447f8c41120e2b744808bdf0e2e1c543a987670a7a1d448b98a9d2466027c00992bf11e60074455803110a6243462f9455163207fc7c68ff2a7373ff437b8b7b022633fc1a3904701111d465ef8bdb0e3228b44a78a2f137a289c3a88565248a3adc3d253258a9e22348b9854d02be11f454f93d49c731b4471c40b7a64a02dc9c380570da61b442e385e924c64e6c2fd8131155a1c940f093aea793004ca34532580ae02dc2f48463264a1ad2899c9ff2266284a9d7d1eb01094e6e880864f02be1542992c7931e8a1e028fcd3d72796021a156c48305591d961048f7e816f4c9423180570eca29dc4b789a913ba29c45348a350b724e6c5228729120e23fc4858d2f15ba31043be86a31eee24fc30386d1201e288c1858ddd044a47e452984db085610a45708f910b0602dc54751f9a3f21e029cdc765146a4c9402b93870d461b448078a230e5229c453485b913ba26a44b7890711fe2b74551860708464e6c529842b08524e22807c78105ba403a9cdc52727514e1e2318d8100ad1d96992846300ae1e043be82dd27361ca4368876512024c845ed93871826159ca188df90bd6270490d4765a5de0f2c3b2539b80ae4c943c08f4511194e462148ae0a3f30b747a78b7b23f233fa9c4c30b1a454e1e4af89cd14ca28b490d8a1aa703069c0d88148816f02dc3388c8f05361b9a9b8c54f03562dea3b2c0110ec9449e0088013224e23ca992c4630f254b9624292f493271d249c047038e0629ba231c46300ae18ec2f48992a54b1a4c64452a1959e021294ec5c7270d264e2e386bb0d02264a930ca27217a46266cf8a149f770e8487b44fd8e924f8a26bc5c7204e198c09885fa88c7118c27e805709ae36347dd86fd1b313eee14586c9078a4584a3286649ee3363436483c50be64b9226bc057231213f402b8463078a0f1c9cc84d723e526ee2418f7089af015c27e8463078a0f1c9cc86fd090626ec26b446380ae118c755c78718652e6618583a11b112de6712938688c713f453d846326491c0e83f8a2088c713f451980570d761c0c5bc84630efd265e1cd87491722212c6f3836b0cd63eea231c4fd00ae363453783c91442118c41f907f0c8e2832231c4fd00ae363453d8a6f14ce16e45ed8b9119a6379c33584631d551c0e02b84fd0e06363432386fd0b3a33d408f83b9041a09f45cc47038dfa015c08f8703132d488e1e49398a3ef0c541e192a124454416009801511e50cce30683330ffd42ee5118a531aca27e2850c3c90efd403e1e58b12a0132f7c18283951f1a228c6cd90ba9e9f165c0d88b7a9acb070c099476580264da227ec4fd1c4a1d940b280570d761a1c341866b25362a742a9859d0be6121445b8b13002623cc323894d201122de1e28e95010d1d9627e80570d761bf4341866b0e5224045c891f30efa167432388b71bce1d9481d48b7945a28bc2dc900e911b4dc435a4765974e2c4a231c46309f51ad645b854e89fb2234619876500ae1ad44468d6504fa167467a859b023e191c9e48cf5041a0ee413e80871e9e13f48504f4f87721aec9de877e9acb015c4468b78963f037428149978d7645cc2a7943d132d223602b8787111a0ee435a811f0c8e2c7c2cd859d19ea083413e93c9173312940438b9900de13f60b180dd09fa064429a81c897330a0494e4b1f8d6a)) (q (ReplayFast.packedGroup 6 0x27aca43d05d1e322ff2a41cdf90ace520ca43814a88c311843be54878b8e45cc3928317290b0c64486548382962f142b38f4e9f7b0e6c3a48fbc9e9f3d3ca3f948186ba0a52a3fca39142a27ac82fcb2f179e33f61858ac6855728f452089a71401052e0a582ab148a3de467e4b3f967e448a7bcca35072a168c4fc835d06b60e8a67ec2ab016e1d0429c93548557052c1558cfd0ace289c51e8a4128261d2454c835d124e417c4f542ab9ef21d241554f79829602dc2b38a27147a29041cd8a99124e378c3d88bfb991627aa0a5cbc5029523567bc892e90a3235451e414ba642052c4288a35148a4cec2d1835d13f12a864319032873b0e74819414ba642052c05b8851146a29142d18bbb13f1214683e85671cda289c4a989c1131a28f4182854f029a2fec428884b0cee19e44968aa11d45052e990814b146a29145348a7f14a64c642dc947d89b651ee7518edb1259052e05b8df90ace1d0429c814aa8f314c43e74d358262199a561c5a313f5052e5228a4714722b0c4f540b7816e052c69a8f550e6613fc2a784fb030e2a7c08f54778f0a3c5a6d8ca291472168c4f64d359a6a02dc0a587851b6151d63c08d7705ba0f340d687851aee1d743278550a6674ccca36cbe7188d513649582ef143607f494b5431941628c45368a6516b25132230c78107960b7423086d125de4d04008919b0b46243269ac0b70c7a34d2a12c11322a934d605b86491a69507e9978a409a6b02dc69a8643288a4e7c9c2c17513fe284c9c29425280534d605b86491a694c965168a3d246f168c4f8500fa5d228fa69acd35016e052c7bf8b7b0a5a044c2a6851d07f241240204f7fa88a3b069c286db0b724e4c0ba939f129e26f45149329131227fc6df86a50b02351c2148ec107261d8c335946521be338a760c2ef0b021a942b48565252e1c6418483070ed61e7449787c10ce2437269ac0b70c9202dc321940293c716e4760414b816e34d40a58a6d14e2278c2f4863f141228bc1d085c724de507a4f1c0b7029629c469a8a6d145e298c3368de7124220d43248c46923f247c88b498ba01e1df2230c7810efa2e9c1e58f7e829702dc31e80b71a6a1924a368d35016e19244f1923714ca43a451683a1060a19245038533066250c4490892705de20d43d8832907ba31c406381b713e2262c2808461029548de05b8d3513c614cc32493250cda51d44ff83a921ce36244909236a8eb02dc33685b90a66379c49088c128e7334c27d53259462282c9929128a86328b46f393258cd6307281cc1f7057d278e69a80b72072278c3248b7b01d24b549928d931be250c43368de7124223044208ce3066e27f24f1d0391b2634d405b864913c628d45348a0f144608745ac91cc93c702dc32489e3264b43a453249e3816e19246f894730cda278c5ccca2714022e6450a5039a64a02dc69a903928dd403e368900ea8e716e4518932d14161d247605471802223ca81cc0b716f614b408981150a3a10d42188d2b19fe34c439a83c9207151be324932728db28d453b946994d2283ca19830528470bbca0ec395252d4c9e9938649282650c46fc89e38cda19246f387491242507418289e2a83b16e426d830510c5504e520941d144d4c969928649016d500ea058a78a7d30b6412253af94ee1a9453f538794ca1a945355371811a4fa29aaca35148a4cf62d189f8a64b34d499e52238a6613ea874d0e914594416009935e980f1a946034e7b9cf628da81fc01122093dfe36890f69e9f2904a098a009cf7508c5184e078ace29fa69ac643016d307608f84fa967f2f3c83f4ac38b024d523b2ccc50675081e44f8864817f248470340b7817e17a405b8a3308c629d453780570b8e081c3448e390bf60e543b28a0d126e24ac556866314421b4ca019398840f02fc2f480b700ae4e1c36886d3273245cc2a7854d02d2057c23e88fb00de081c7bf40bf9cf602dc05f80570da61b449cc8a6f14ce118c3258a3314ea4dc45288395060a1b4c368939903261a8c2dc89d9134a25ac8b9854f0a9a400c79c815f035611f432781cb158601bc08f8a2105222cfc69a8a4307e226dc60e8607080a101c465879d17be3dd43e04f39a2e64eba73dc66b023e02dc05f80570da61b449cc8a6f14ce16e4231864b146629d418293711cf6153c0a68b3f148651a4426902a9cf729445198395060a299c335811f0cde19c436986d12732064c35185b913b226944b5871722e6153c2a6900302d206ac23888fb03962b0c5108b3f14860fc469a89b70c0e232c5ef8ceb1eea17743e087fb0f3934d6173822507aa24fc464885495874bd41314aaf81aa401a415d1791cf50fc607c80cf158502fe02b854d08fa153c54e9173016e02fc69a80b700ae2a749c3854f153e057c9cc82bd0cd628cc231903f14420c2c2a68471029a45cc9928a4314de299c53a89d9134a25ac1ca85a313ee20ac52884db072a0c2c2dc8f39155e517c06781ff07e13ce626d85b9080a13d419488371e7220c269ad3d523f24e62415c5b91e9e2dec41593d701d234d4335833702e620fc5ed8bdf0bbe2c248038328817f02dc519805708c64e1c81f8a2108e205348b99325148629bc5338a7513b226944b585d50ca61e0c7a288fb0ec64e640528163072602fc1db82bd14a20a441f8484f909a0db21f8c4db0b720fc42b485650f7a) (ReplayFast.packedGroup 6 0x470c59c5009806e402239ccba90e711f2e25a87ca91133afc44448afa38622ba125c0370495473e04c91ce9b77470c6dd533f8ea6510a7eac42b1fa92fae3a68bea9c770c64a1241ad835a4f4a4a4c0151291316e36b8e3a956b174462d46578cae2ad24e9c59f13a53e6e2e08f9aa24f005489351a580364692164c305059122de36988b68be717cc5675335860a4cfa974c7492669128e15c84a2991b174464643b18b8a0ec2827c5cb209d3f0611e8fc09d0f1754743469f8b961a7a94ec767269539761fa8e5ca00f1efc3de8a8f1f361e5a68ec6eb0b620f6a14dc29b054631bc2d886ec9a1706f47ca4b658e5224045ef8c5f03e2242c3d88f8d120e2b745ed8305072a3edc06a80cf132227144ab8955107213bc5254839a48a24a40fb866f1f5e1ef43538d1d0f2d20ae04b809907b912f625e882b029602dc29e896b134a29bc5218a5109b60c141ca85691a161c542db85b90b7e170453386890bee17d40f88401064e20c441c8bdf10922d9442b84f71f1a033c3cf87f702b24dd27cdc6a904421822685c53d13162f2e2e38b298d121d462fb85f508361d424c5ca75072a0c145218a5109b629bc4ec89a512d6299c4c580cf065220dc418883917be2b2456e8c4116ca215c58c84f71f1a2ca4584867112aa3eba594c1ff0bba018c7d7498b872a136c3fc883710622f7c5648add1882215c4948b190aca3e3433887bd0f9225563548cbd0c111fe61ca830509b60ca46bd81ff03ee401c2b283950f7a1efc43e879708521fe442c8f8d0faa23443068607197a217e3538a8e8fab227c3ea850d0afe11ca3fcc429188633043fc8b1908e520ae6fc814b2576052c42f8793179602dc29e8305072a1cb42b38901120e23fc484890b14e225bc4d489dd14a629dc53f8bdb17be212c6978add154631043d884db18be0ca47ba8f8d03e2033c5948715163225545348ded0cd6262c4158a2292ab033c26d8565248a07dc803805b0f7a220c4aa4b29860a494c2df85c10f3e1fdc0ac902a897b052c05b86db097a346c3418b29145e28cc5138a29265228dc3968581120223fc5ed8bdf169a31045c5850d0ad210ac75c8d0b0e322ff2685c989137a253c3a98f9b145a37b40f88d0a9f373e6c92280f71f5d3ae635887729653052c25e8d1b0d061b6c05b853d1dce2ca475c4d4d8b722a2a594c7530a7a0c141ca872d120223fc4858bc917b62f7c4258b4d0f62317c59483291eea07c40678d4d1bda4ba494e8a72a5d33dd41ca83050e9a3a8c726925317822ddc4c887caa53b26b44f08f9b14d535362db8d4d14e616e42fb8a6a9d7328e4523872d0e9a3ae2773c96b134a29bc5218a5114fa4c3c26d8305072a1d34751892f125a310c431884b171616fc2e093750ad2408c7f38ed4897b12f46fc4bcb8ece4d2c2b38a7b176a294a42fca4510be3b9a25ec4bd0242052c5e58ee6a2bb1a0494e4bcb8db602dc182839516a21cb42b3890114e225bc4d489dd17b62f7c62f83291d6e07c40678f9b179629a27cdc565248a3d344944ee7948629144a989c107361d243968305123a24045ef884b0ada0c9c194856b05461e943ee8ec181ae02a41b644bd829637e425e8a43148a27ac42fc39b10bd12f62308341860a0d02230c56713f10d062b38395216a29ea0a5c0b702964574230852d0a3e1d042a68ce106820eec7cd9295026a028c2a743418b8e1a24773872501820d040f0831e88c35254230814b22ba02dc76085c70d1217d42fb841b03e212f408e948d0a72500c49b86630cce1a8c26190f308da010c0ba8a2913fe16041778773169a204c12b411d8b8e1a242fa85f703e21004a0f811d0e9a5264a4486a525d104765138a2913d2034c5d0889510760472a4cc6890b8e17d42fb81f1082210043a694892932416c39283170b4623daa4cc74d291239344978db1111e20d45d089e7201f0e546754ec188c2052c8ae80b7201e5234a228ec12805403ea4a846122ba02dca4c900f145d5266a0f93250b721a94a4c8a2714524ca44f485810386034c6a384230a9a33841dd8469008604bc3f2949b969a1dcaa4cc6a50b721d34a4488d58e9a0c1446a549588c202dc9cf948d28e92fae7268beb205533464208d93142a498419b8c6501d23342783d32d149e27d49898f06a92728e44f58cfd14294e464f989e713e24e4449f41ed8a5a147c0f6851ca8eb291c5618a3691ab393446a8db0a2bb3e4c0a54fd38f163f4a769ca29265228dc4f4915d142511860a58785016e51d47698460a8eb052c3c29474a33f285451c89eb1ef341745e787109ec71fc40ac45f99ef229120a5d4931ec6052c05b852d0e76147c28e80e9086252543c7854d0b8e1c941808341018234c40f081e70bf217dc225866b0d1a193c3c1919f04de4b549909497a83228c450989ff123f0ea410e82ef123d50666f389212832249aa4acf630a5a1474218814b016e147c2e386810e4a17dc06081e11a61524e7b18e47029531fe2738c7ea9231e3c3a15483973a09427b1d483148a294c26d8a71135225bc51a853d060a524453f931926963a8c497892d1886218c425856900ba16fc2e0902b015e3d8aa48d483146a291405b8bc51ef21d042d1853913f1523e8d48a8ea907520c9904d359a2634d2a41cdf9290602dc0ba948b291b14e43e7548b9cda159ca44ca39148e))) (q (q (ReplayFast.packedGroup 6 0x291a65bc7490e9a29fa652c30b260530ce13a8271059a09125a8c1c319fa20f4099498b8b8e3e3a3d7ca25142227ec57b821d01e6399225ec7af19450a5659789ec823b047453782950b72299c2db8a33060a290c52884db134a27644b584bd0aea14f477383950b3616746c686d3057a2d4434493d727ce4b0c75588fb14ea029482d8a211256262c42a8831237e1e546754295823a290c52884db146629bc4ec896b097a15d429e8ee7072a159c2cd859d1b1a29ec15e82950da6171c34493d727ce4b0c47d80a520b628844c5883119d607c4561c4ef023e17ea4c5caa3188246a488b850d044626da492c35725d90a5608e8a43146614f4773856714f63aac2b4898a8497092c19a41d98c921cea08ec4bd0aea14f414a87150e361c7408e899d147e258c5268a2f124a0e545618a731d4615a4497892d1886212c5c5850d06da0dac1f68fe72046076476a4ac3947e16dc2cd859d0f0a30cc04f8a6d1586372c5314ac3945e168c4f985d71949249608e932091ab102c0768edc8bf332dc388411d8bf216e438d8575124a28a451b8a2d158628c446a863d18f204746fc4ac39fa637e24e3c68909de04c433149258bf2271c0ba8715124a16e466887f902ea2b0c992863f023933460ba8715124a1fe466849c78bf21c547c9892502ea1fe4a45933c924b289c0ba87f9291117e62ce859b0b7216dc49289c70bf21e146f18a2d1b9643da6f1cde30f0a16e42db8e67072a372c3c285b914ca2e9c50d892b0e86281a733c011002a004c78b88f29bc71e1469c85b90b6e48dc6e5c6890da6409c3bf4d398b46466a2fcc9c7124a37e466885b90ace17e45344cd18ace4cf24e3c9250b3a166c2ba8c331bf21e242dc89c71f0a159c53449c7977a0e8c1e4856714a627e45118395138d2ef62b38b12924b16742cd85b90b6e289c51e84cb177a29044928cd128ee2912668c4cb177a3d3a492d19f124a29125ded0cd07450a5625e8295149a28fc26d8a2f0aea2ef4a3d8a72977b29342ce859b013e28fc2b38a71177a1e145368f17145e168c4f9856714e21e14652c74326652ef651f83a3079228748cc8b9913e52bde69c89fa8b4f47f40ba44cb80220054a0943cd8f0a2e9a1d1c7890d921dfa14ac4bd0aea0f346e583a314524ca451885a7099628dc46a835b052a28c451a87f91efd235635289bd129e364c5098773125e210462191a9066a0cdc286822504463562265ca35146215d429e87670b3616743c290f7057a132c5148a2711aa3e1451648d5937a253c4c48ca50e8627fc10e8af71cce1a9c07d88bb151d169e51883cd146a23547398a37177a169c7bf863d0239169e2d3835919a243dc1e784c119ba154c0078e81069d33460da81b320b24b941a74bbd9b263b4a46aca270aea27a4514859b0b3a1e1487b8bbd09972e9c50943a3897a372c66883a302ea132c3fcc5390092192474b85ab036606a46f244cb9586507c35288d4874712f46e58cd1079a15d42cd859d09960e8c5278a530f0a4afc3fc8ba7142d1fe61ca878512561d0c50143a38a7a0e8c2fc87851f0917e62fc829487470e8c3fc87851dc91fe61ad946f1bc50e8e1ca83a30f0a4d743a187f9060a4f4c4fe47f98ad20e5426d830512560fc44da89471302491c50382bd211a2aec3fc535d8e8650c21d1c5f9074614e46e344cb897a0f342ce859b1b9633442ba933d28ee132c6d84bbd977a271a265c7850996168c5d3919a9fdb3b0c89444cb872a132c1828fed0b4627c426d89b112fa466c4f382bd211a351c28686a7113222845ed8847284a523a846c305085610a4981883f10822f6c42c9425211933462ba8a4126ba291c3a68ea3291224bc49a87b119a23fe429c835b1b8e28029aec3cd148a1e148cf8f8526b951661ae8dcca6bb467c3c2935ca827004c4864ef599d60ca40fb8ef4a6bb0c14772874327a628028cfc785233e47ec9938f1714794c9e1ca8a0127a22f9c4bf51fb8c9247ea6e5c4bd079a372c7c98a34a407171c866c681204d372e25e8dcb079a15d48668f9314a651f453f50cd897a0f346e58b9918664cf2734c395060a31644bf89e498671e246194dcb879a3e4c5224b998c8614e46ba43cd8ea637e45cc85670b361d2418283cd148224947a78a410ea628f4a09866d26ba4c9c29c8743009210043ba846b08de480c250c4a109b124962ce859b073615d4a3f8925147a171c82d8e691b960c5c3924dcb8c7a2434208801525de3cbc118835906a524963a48a990cda372c4908925124e437441a88b50f6207fc8664f4f98f23d3a866c98d12a627ac0e18c671f1a25e42da43cd8ea637e41e68b998ace1d2418285750a7a291c4e08a3912a63a8c70f84970ada24bc49688631722212c27392e9136605343de85530fe213040ac81930b550f362cd859d0ace1e2435d877f219a51fc1e682cf1f0a28f4321870b0cd61d0c5cc50cd8d762e9ca2c92ef219952562728429196951366f986030a21510e3de91650f2d509679593ed8ce207fc58444bd829612f451953d3872a51329e1c04927d94d263b39348a72b4f0c28e521f8e96487a71dc0171c7506b697a81aca6c716649b14c5b8792316a944c5d325114b9e18c92e6a18f0c64863534b8d964e542e68cab17ee1df42d0807f0c42024c16a8669204e12740665303866e03ec07c93029673) (ReplayFast.packedGroup 6 0x1bac17390af26e5066614881991f1e08b483e473988fa2a3439c422d845a24bc44888e910b215a452a85850b0e293c52686a51eee26444e2895722de3472448ca4f149a377c52a4739a45a243a116ca4f149a29543528991138a255c4608817106a33049f6822d140607f41779091203a2cf412b840528761efc3de87b70f2e01141848ccc845b091c324948d138a255c73789ec833341f47c790e1112208b450482ef03fa29cc2c0856913a226744b184db0e722164458892f0aca2d7c35686ab19f642742f088bd118a231c6208bd9103620ec12b8c9b008a034c0cc80911f5d326e4e8899d12c61ed43db87c90f7e06f41d28c9aa13b19c436e893b1aff06f42da4cfb94e61c543b74b5f925e4de239cc2ef03fa136c460888f102e20d462190910e72095c28680cf01a601143da87b7228235fc49cc3e10bc508b653985810e4e047473a89f3215a03cc074822d1439224687085b920fa136c7c7805d0e4e04745bc8cfb112224e42c086a50ad22d7c732c8b11d7e3992448cba91122304a5afc8c1102e304c5af8d67a13a26d25afccc1180a084c6218b8b01d221042dc84db0b021a946a3842908563f7c5af8e6f13fa279418a835b06a12d7e17790ce927316e426d8b790ea60d9c29e897313c2284417790cf10b223a449c857f0b062d7c3548a8f22fa16b46b74b5f85de4234375866b0b62440a49cc2ef219e22c40fe85b909b62de42b489390d521a9c5af8ce321224fb436e87bf1ace16d25afc8bd118e310440d850d0c0a094249cc56905de433c47481fd0b72136c5bc908d1eee1bac6a38671099e10a43df87bd0f6e21ac5af88151132232c49c82571f222a3c078804496bf228c8688b5ea19f07f42dc84db16f223044478817106a424439c942504ae034c9044cfb8b7241f426d90e116f23e3c393811d21d622c44748e7519f6160435285691d7e399444990ad128533ee12385b909b62de44b989e113f6034c0e191ed0afe160c67d86a9151e1f243da8047025e1f9c5ed942499f716e426d8b791eee433c33885690b0615fc67d87bca3db27ec85680e901e62894116c31506b23254735834f05b208b401f911b87824c22856d10d215a3e42875c2470e4e04744608c43182639d4875858117161a9407484db188616e46608b19048e181c49f8213192a446c75f88eb2145446e6608e6f2721325618a8c94a1d7278473789faa1c341f47c7805d05221c9c08e90e114164c4c2b489d512ce29e4536875321d6216449793490ee61c6488d920d25f9467e0e190451111446e0fe84db19c6362445e88c7074a310440d883b0a1a159466686050f7e482485250eb83fa16e44ea89a112ce23044478817106a21046218cc10bc6159439c8b8b1922101406780d301d23f7c6bf89f5143e1edc1ad8315008a0d4410990a4a1c30a4483e856921c22164458892f05223e3c9898a6d14f23ae44d089670ee61abc73a89f50386322c82283a51111438612389d512ce39bc324948d13e941f61488f8f0e4e047451c8a3f12a627044c68a3d148e29042c086a520fa28041bc82ef211a19c4866885911d224bc37589611d7205f44bc50cd8d4a4234338866f05de16e44608cc10bc6303480e83e1081221b4439879700b60c241d39296a11b4384671507d94821a942c085b91382254c3248773125e1fa44208cc1181a3244602842904263f7c50a831506b21d041a683510a720efc07489eb256e41d60e1804302593f7e18193029f1f0174393811d1eff1e146a1cd430eb939be3f488351879378e17386e696f300e401a80371a8901761488e6f0f1e2de45298a71148a25bc4d489dd275e29a453b8a7f2632136c2dc85691a8e39942158429106a310c6608de300ba301438c8ae11ab23b948fd89f928663332737c727023a39bc7a7ca9d116e2c4c773c3c71da93b767698ed5207e22de45b831d02da46ba76ac16b1a2a3a02769c3c526a20f1c00a94709cdf159c7374e818116167473992a09ceb14e43e7c6490f9d39ce242911a9cdf1c9c08e8a9d1cce17cc45b84cb0b3a05ac8b98e6e916f1b4c14588b70ba639c624286689cdf34544864e67878a43aa732c5b909b6351c21588e9125e159475c89610f9241d43de4de38b721dac49788c121aa218c9f6856523d92de683e85671cdd0a46393811d052211663c5802885230a44047808d0e4e047424186bd16064c242a9808902ca174c5bc42918e4e047422c82910b5606bc0d981b51a2a41642428e711b970c7471390ef19660312628c315069e31441aa4c3b906a3bd2148c4590e4e04746e58a5314fe29c45228a6926320a4438c8de314460c547358acf11fa3e9474a8c3b1a29378e26d89dd12de2b3c8b988fd039611e449787730d463a1c034929a97db46fc3de44799082310c8d49117066e39d42864291948a4c642b48a710b7229fc393811d17da3eb45678a450aca0c542dc8a5309b627744d4896f111e20d462190d510c60174286830901d210a43cb87bd052211e447e8fa5069e0d6c04884f527dd372e2b38dca987705ac61d4aa18e8a0c0c5504dcb88b241f4393811d147216046e58acf22e619ac9b492fb19e91166393811d03461e248f98bc50b3a11649e44dcb8e8a3f7c54b4bed94a629c45228a2312de26a44ee931906062fb2256c4ad149535669ad8a2299a303ec6ac485190a2)) (q (ReplayFast.packedGroup 6 0x136c2eb88b301a6070c5d0856508020bb46d3834d11a22f640978095008e1eec3db8efb1e5616b49ed9312869b070c069824709b6175c6ca87bb081604bc43987e7100e2f7c46a8aa1062a0d646a785b70c12084c64a834d247e0efc88d4aa1a12e28944dc858124863ae43d348d58606377462c8ccd074a0802459d37913f5118668e846111a22f642b38c8288c3347445984610ace320c51187e5060603cc8364675974203b45fd43e798f22892148c1990522235402e86750bae34fc64d84db1886425c4478ba90ad233046ca88171542239467d82ef203a15941f388eb156213da6cac4291ed123ae3da87bd008a07e412b43e7998220d42eb83e7081623ac43983091222016a67dcc7913712a8626d888f175233046ee8aa1060628444da8cfa9a7f136c6219097111e2ea466087e901a6070c8868ba1025e159407683e70f7640747704c9b911e159c26d8c43212e2ea44fd89b113ca160464d467580ba066446a8727023a39d433a4cfb8b0211e233ac24719821fa444785d70cea034c0e18c61974204bc2b283e70f77011c3dd840a8ceb223c5d48cc11886210426d89fb136216045c5850d01d210ac2148fdf13ce19d46a748d58e4e047402e8d1d033231842eb8cfb141e235463c8aa114452356660901d135225bc3f4888f13f24fbc886856507ce235267dc7e92902320e4fc80d3221a42ec074831507860d641a74c618ace0662475c5d71dc240746ee88e598f227f21f3c42907ce181a459c35919e6353c1099066852306644758c431082223c26d805d175222cc0cc84db1886425c4478ba911d60a4466087e900ba175c2b388e51fa627d499594372626282c0768efb203a2fee2b28ee091cb223c53b88e527dd23ae393811d00ba34740cc88eb0ace2e6453b4aa19082354a475c727023a01740cc8d1d0fd2159c53b89f903461e24069910d23e642ec0748b13078605ac62848e588020bb631b898a85230bb402e819911ca0a42125c30304962a82472cc431082223c26d8ba9116722cc7e989d526261434215842918f23f7c50f48b3911e2ea4621884109b6159c4ee93190a1a31e421584291fbe288a148c19905da0174393811d11663f4c2b382909167330462187e91e0e50dc6a780e90ceb16dc63042918c7e223c53b829127dd0bb60cc805d0e4e047468e82ec86ff16741e3878085db0bb4a2c878928210bb63f4856714ee27e43c480d323fa42ea148c4011315066602e8727023a28fc0cc829110b223a449782ed0d4a291c68e8675148a0ea41bf8a0105de45ec6b7437fa9022fea176c19905da280464e867526f2291a176d379148e0bb4a4089ea85db070c68e8c2314890a46393811d00ba066440b88351082310c1488727023a28fc3528a471a3a19d452286a70d520bb450082ef147e0dfc0908a01131a270463c8a15217a46a484a825486ff280417783a9131a254c4f593d110ae216c5c88d2f0eb215b437687170e3216b4287891101e225e2176c727023a171ca4089eb1a9e1c4450a429180ba1c9c08e8a3f033220d41488a471a7e1d4c2c08cc11082175c1768a0105de40741bf88e518f222ca472ca15217a445a459c5811382254c4f581c311ca0e9445983a7190522ce26888b32089239686283dd10aa2d3484589611d7226da1bfcc9d29362392176c05d0e4e047451f8199106a0a445238d3f1cea27ac0e182470ea6160466088350fd226342eb82ed11d60dfc64183a718ea034486280e901e60cbc50a879518c3318464a4c839382254c95e437f86fe4112475cf9f29362152176c9eb038618f441a87e905da0e9c63a80d119f603cc197812f05c228540f8804319050bb63a985811382254c29e89eb038623ac17683a51ecd0dfea4d88ac85db16044f581c311d633ec176837e91d7134482288eb0dc90dfe12385810bae34dc1bf4d3f8c7a291c36d8a450f1e0ea4642892d126a2e443d88e4b0cd6171c2fb81f119d6285463c91fb27a10a460cc8d1d148a19d414885830afe0ea44c689c112a634fc4f5948114020bbc2d78cfa9a7f15ac1d481c319f615b48b74cfb8dce34fc1ee437f9382254c3d287dd0f8a20146218841106a28541818ceb065208047ff822301ae04841bf42919a3a19d452283a919820a445008c9d228623bc38a87b10c124f4463c90bc8523347452283a9052215b467d46758cd6171c45b8e391cce3b5426542919982310c4e0895305da19d492b8dc511ca1c5438b908b0c12143c58c8429042603a457082909a3b1e149394cfb875215ac12387e91382254c2eb87bf0f8a1edc402804719f6285418a83c318f20d644f5834f03864d3a67dccc1106a33ac6ee8200833329047e98a450332291c3a285811f5a29047e98a45075218dc41a85c70d0217dc0f88ceb16bf353c50a4291992a28520ccc1a30f1247cc73384cb0b3a1e0202ec2911f1e01743a9907d033229ac531895f133227345259317270e29945af8a0726e6326e177856909b620d4621850d193624c449a8d2f0f621b9c2b2920d2579326e21589611d721dac54787191b292d7e9b98a4b0ad2136c4e6899912be298c4208c430a1a192421584291fbe286c1ac87410a7227c43b981c3248624d42b2916f2061243e2c085b909b6351c214842b1182310c66093ed212250942b48b8b28a240743e08a8f112303dc3ce422d91d2) (ReplayFast.packedGroup 6 0x1fa44208cc10f62252457e9324929306641a380530a5a21a4a3a8649029615d48ca89490f1d2bf66c98b9b15fa3034211852101d21ba619b86e8929325245ab4b9b93d641745134b5f900208024a4c4ef03e240dc1c9894896af3e8c3b949499b2638b44974519872a21647c683d50aca15a48b743478a320d1c0cc93c08a330d1c3c780530332052c2cc859506b223e44a4823116be146439f48f180be4ada1a3c053033214b45cc939f068e014c2968b990332052c2ca8bfb0b321c146309325283e2d5c4788afd0e6a3b0c64148f18332014c2968b99029616545fd85990e0a3184a0f932511e22d5e9938a2691e3014c296873b0332052c2cc8705173231842ca8bfb283e4c94025857515fa1a94641866b11e2006457d8423245e302a478cbfb11e22e6c392434780a614b45cc8199029616545fd85990e0a318499285751c761d0439f88f10e4a0c5c73c848516ae19ac1a38a3714e644a45084347a83e0d1c57e8c838d4a05d484689fe98c314b4086835b0a422d7c71d8431046e00fa5fdc5c70d121c9482d8b9b96ae0c5c2428e7897330d646e34b798a324f345afc35106a61c8c18b8319079e0b5416e8e71010d0d1e51f8a270e9a0d1a57ec9f30b4628ba1a3c6a50b721dac49788c11982334c303842312ba14849e38347272923e61ac8dcc91cb258c4e88c3d13e50fde23583f715f51c162ca859900264d8a073c16d11f2044c1df80c50716063c07346e9a21a279a154c51d0a3e0fe405185548333014c0cc82a9147e28f452086e9148e1a944728a010e0a233c5af42a98ace0aa2558c2b504212a86168827291670ae41de46958572102a154c19900a62a844598a6914e229dc34a8a0f275e423433582a90ba6175455842a9862a014c1548ab1051a4edc23386630422120c36c8af9856a37f2558c52d285207b49b183bf276123e618a8fdb021a0d6c79685951f4a4552459c8b30e0b350c39188f102da23545cd838f263e1c12478c5d50ba61c8c7298e79007e23c447c88f511e6022401e8087010a259439b8351279d2a8602988e50f1e23ae29681d891cb014c44a88b30e46174c2ea852d1cf205b446a85ed0e0a0e2c145859907a1235693a847d245922ce392852d0f69225618a8d4f06b239ac2ea8879138605b408983c11736222e03f835090f300f401f835090d30d742988dc68f6b0c6c18e8e79090a09f487a8a9e8333171c6188d4f060206643c787b5147e29045228a47142a1a941d487450ff21db485e8b0528b227aa3dac567033230c418e831b11fa12142e38cf90f6a154a0ccc19910a31a2493f47f9998e1db23dac16522011ebe45b801326a23b5239cce2707a11ba64288a3e8d2b509c53f440b95f21a82154c48519f1068e34a8dc28333171c345847d19f101762fd811f0bed014e029941500a60174393811d0d1240dc13e873924e9014e02e8727023a066402981a30b8e22dc1a683c7013e166c36882ad09060aa43be434d916e46f476a809e83471c9c08e81a326421a8c2e38689069a19820d1d32114e63f4c53681a3143a0c542e386891cd6416c6d1834d88fa49fa0d1c5810ad2136c9bc8303125e24c44998935106a21046218d2f116a1ec48d49117066e15948df80f903460b9c0a741a393a2258c3e0850d133a24ec2128da70f3a053c1e98d9a829f0f541ed83930b661ba43b140538e4e047402e8053029e06641a68567034507e602f801519fe47748fa8d7883471a8c0fc8a7703461e2457e91f30b3a2c4a0fcc9a913ba25bc3b386a309b60d9c29e86a90d4e171c2058a23060607e442091a90f4e21a494c41f98b8e102c5118859233227e418189a913ba25bca408a0f05de08746348a8f1e5624440fc9483106d1a7e8b783da88170c541e1905b1cd63a5447e434d8332159c393811d00ba014c0a786a30332136c9d793190c6e171c340915d22c217dc3318b13126e353c97d8a230ff20c0c69489f885532c0c148c8790cd1053e34485c70c7a0aa42fa40538e4e047402e80531a3a0d341488199029e159c198896f141e26a431e840b14ee1e245cc835f0e79102e4748859193a0bbc63486eb0ad216cc7cf87e712f1053e02e8053069a0a44474885903321c9c08e85671a3a283c511840b0c7a0f0c4fc814f14ee1e248f987810b3a47da0a7c2ef193a31c4335839307f624dc6f6405383320a44029892f26f2381a029c34d052224bc0cc805d0e4e04743da8053125e4de450882ef06060cc447484db0dd6053c2d687ae829f23a417786eb099a3274335863d0a72053c154c41b24fd053e0a785f50bfa11bc15a82a90d3e17242f6803a87cf1d8c1c9824280a71d4c49788e910b21c9c02983e70b0228444fd8807993a0bbc8288c7087cf23a485188b110b215a41f381c3215a16d48228035112603c4267916f0dce41441ee43e7925e1dcc4fd4053a146136c2eb812111ca0f9c64e82ef0b0225843b58eb90aca1bac2b487150e32133c5bc807d0f92236433f805312221eb447547e785ce0f6a3dacfd308c329e49898772869b1c9c08e805d03320a4445888e9125e52041a6440b98f2288a1a6c24709b6118445980d303860d344458895119231043f7883b1b2a425c7fb910d025e03b402387b50f2e17041838609039a33321a6c8b30386034c12385d7069a22744508add0fde31821a6cba9048e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3446087b1018e140420085df165e27c24c9c9f5143e293c82f8a30923f364c490877b906a3e6219ec1d906790dfe51a8a2313f23de4529434d9b26248441a8d50867b0d341988ba7067a0dfc1e191bd03f10cf61a68ba71de24a3c7aa833d0f021dfc8de859d0d4643dc5898011248e00540098749003a450c7b49126867b2e9c3bd877d016e1cf419e916d0a991dee1e5859b0ef643dc5898011248e00549a0919b20ba00741828857134e265c2e3903e869b4a3c4c9837f1a8622dc5fd891f237a0d340fc8b130022491c00a801d177e3da476e491f9326350c9478f0d0efa1b4448f4f0d8b36247a4c9d28f1eaa4b546c984ed0a7a14cc7b4873f1be250c41af9333024243a433689930592525c0bb80a903363c32833c53706bd3fde29b91129fb70cdc5e78c229fa727c450d8a2d16a2292a7d6c9f3149a28bc5a88a1c9f47311c517400b801613ea7ccc3a9064d3e3e3b0800b2249076629981d89ed318f458d4f678d9e4782540c23506b22a046dc4f078c62014a76ac6cf0cd13b0e5188d9f143d1a5602984590d2a16741e38de08d2b014c318869496c7017c020896c8d2b116434a859b00a62d8c76188b700212d8e2e8831b00264d4436b8b629d87116434a859b00a622dc00a8dcd8b9a377a66dc6d7010e10cc72f469588b2014c7428ec31b9a1a5402986250b9a3b0c02984591d0a336c365809299b7014c0448cdb08fd3b0e02984591d0a05b49d04e85878a41026e6cdcd0026381c0294e47a7a229026e6c45900a617346ef843d1bda410400a443d8daa10f430b445980a6173422c4cd38ba2173c9b543f78b8a10e429683f70a421d0409a804a989f21046354aef95de48b234ace07002511666e680530d2a18ac6e58459189e334c009445980a6373434a862b1b96116435c8c3f1c763a140b28ed51c8d2f4e50b8bd30a19391e6f68ec32461372e26284c90c2d1a560298e390d2a085c7238dcb02d62ecc0424ee1949e4cb42864dcb80a61c9410b8dcd1e0e350c2d587330f691a560298e390d29334e0b581b51a291a560298e471b9a3b8431986250d2a334c0b58dcb1d8a0212669c011002a3d9a34ac02d0d9e0a2c334854b090a1a546694f6781264b445899247003a1a8c3a2912722853c1e2d592e31b453b867238dcd00a63b842d58da31bda4ec49714ee180a637340b58ed59b96377c762c48520b1372e0d981b51b953b0e367828b0cd2306c2428040859b0b4416686189ce70b4c16b86189c8f014c70380531b9a13142648617011e353c8c94e419496286c38889f09c770a1434386629c730c6c9864e2d80d63902703c4830d9a2c0a6fecf13142137b66d1807f15fe18626e6c0530b9a373439283830a9d377e01f80410c3911fe21e847e9baf005400988949b9b37340298acf0d9a45cc74a80889b9b014c2e68acf00a62d6c8b986311b8a010474a86cf0025371696d825c96c7186411c81e516c648c2576c72525362bb46e1c6910ec5368e30e89db0c2d35e6366809c9a7f10cc208895c9a3b130c25f861699f71864263861c99f33624923491f878e0f149a881f9002a004404f8b13248e247c00e49df8c920d744ef411194e229fc5118111141e4ebc1818843043a2b7430487150ff1334e37b85ed0636021a666c3031d89306e18e8c1a998f087435287f8856f0adc1074c9b8b8e0a14880866697a7516c50b44ad895a29325cdc30318b12de68db83d696b7052c0b58acf1a2a02120a5c08b011a39ca029c05301ce165c0a5852d2752147c21a8b5b116e33fa5adc08d1dcd2cfe0468e809293257c4cc89cd15652256020803d0a49222e815903906d51be6086835b11163cb20ccc3cf2819039e02980e7029615d40cc86f9112a2524585933b273e05d473689ff235a284a585c64528f125269919355253a1dbc49a87b10ace2e6a44acf9303311be602980e7029606647c986f901ce4f0237cc5990b2a19141ac8b790e811bdea2e838e822329c45078d531445039e029852d0332190c3a080e702220d7c22c86db12922fec37b85750df239e418e816d020e1c9429080c50b6e108c063889514e628445128b0b14d5225659f874511291be62e984850df21afc8da46f799b6147c37b90c8967f2914538896f141e2774511931b14d20c0c10e8407066a20fc5ed8bdf19c63adc4888f4c81cf044418a80530a5a2fec73581ed285e039c38248958ace28048d68a148bd7041c29041118222291c029819917a6159c3c58a7e8553045467f411196b6014c0cc86450a5a091ca3c889517f62f4c3c581110e8a0aa42ba876f0ace2cfc2f54c619cf2045c6eb42a985522b3c69841118db62914538896f13f229a451189dd13520c0c7378f99116224bc1c983a5074e04442ba8eb90ee61abc8cf41118a3e0aa4698811127624c2416a85ec97f70c6c8234b5b80a625240cc4b3f93d62d6c52249498a5a0bb4618841127650d1e2f58a22833306641a3894917f6318451b8a7314f228945088b3f13f531864a48347193606646304c9b92922fec1a38c9b00a5127e236846b093e136264dc35f1c8d2fee4a48199273e25241a3819917f63182641ca1b20fe281a467c9ff145a233c5094c61a70a51125fdc9490c7a3e143c785c709de1c940f091c504152bf60c7903692930d1c0cc814b0aea014c2968869283e51d45ab892f126a) (ReplayFast.packedGroup 6 0x39046768a4d13e6287467e8a2e82df01bc867816e89f3103c6f085cd0d962a748018ded0892097201fc33d0376100420e840f133600fc27c859d0b361424369808727ae19ac325872911e324045ed8b9121d633b45168b3514d1192e5198a6714f629bc9ac8cec89f316742cd88b70f5e3b746c6809f05132c4c00e866d15c900fe19e85970376103c4cd841d0b3a166c2009069186a192c47b836309f213fc22f803f0eea1b4c4788761013e50c41c98926807f100420e84f909fe117c1b18419081e0a240378a9f0ec64f5c1c982b1056a23d401f801d010e09ac49344f9818e3c3c7e98fad0ec619ac5a84289881e107420084f908be0a2247bd04911da23ec80a88f685130d8c1448a6714de23ec9eb866b0cb34c1c5ed8cec8513364c39488ff15460a2495f919b158e4772144c72911fe2a8c4808bdf1b26072404382890baa4f5c334866b0a9606441c9832703e22daca168e4115ca311a325c33d0b2e06ec61a9069083a103c4cd859d0b36100408f845d0c9619ac27f925d018e19647e98fad16a32b945a84c35881e266c2ce859b0b2e14d44118a9f0eba047c3ba8cf927ae00ea4cdc59d0b361734365825d1eb2266c2248c349f7729a46058a70937726ec77380109ea3364c52989f9158e288a75dcfdb14e93a3e5168ebb14d139de3698d80972b0d8c13641bb83763f3a57ec9f114362b1c52545098b3a166c6c68b1321ee449c59a44518f262e9a0ddc13308a216742cd833d0376363458990f71f760c1497f43eb8c824a2a0ddc6d30266140c9b08485018e13ec29a833d08a216742cd85970376171c39280bd010e4f5c829866b0a121ca4480890917be2f6420541bb8da6165c0dd81330a064d8473b8ce1090a031c27d8535067a11442ce859b22860fac05e80b91356425453a8a3314ce29ec33682c893570f2497843eb89f614d42818f731ea20fac04341bb8b9a1b2c7ac81330375142651982c914f5102e6c9939b1d7642ea1f5c06908164f5a0ddc6cb0b9a13ec2818ac126c202f4242808703ce26aa099c59d0b36165c2ba833d116e1ebc6c68b3f00be004495f80411156214c4b688b7013e1ca44848bd911fe310455181f909f6140c29a80c72336328c747813309ce0fac284842b03762a4a228c59d0b36165c19e84fb0a0614d48349361090a11448be85c715fa2e528bece7719c2031c8a1865922f742545a8ca33144229445a889f68cb341248bd87250cb2194c3b1875d031e3c3c1db8779002208c4179517b817a0df284ac72912122f6484a939a88a32b042e686cb017a0df4049825d08a230d2834d0691a853f3e9008fcea2db25d4511516196a2288261ad125186939de1fc8e7699b718d41198cdb0ba21862875d0eb14e1457621983fea28b2e4483651438c96012c23451258b9e17440434f5189f63d44281511b8c6a09b260fcc1f13cd440e45b90f393763b9c9cc50eb94da28bc0a08a628aab45cc2a6854f08fa057c71293d482d305a42aa49bb8da2120c58189baa1d331fc45150e19bce19ac33091730a9e11f49ea50cf8d225102864c5bf292942f613b836a9a13171c68450af94e228bca358a1ca15b425487b509d94da28bc04f909d174e2872834c7750ef2167445b930917f62cfc1be8725260a357c347866520d2154a81ed375207a322a363c3c306620c5495590ef0d921b1c0b581f89a13379c6848b0c95cb1ca45728ceca13b258c4e8921b14e14256182839525fd41f6534914f141d41ce36b8d80a0db379c516894d13fd3f6e5338a7b141a269c5194f998f261dfa7acc59b0b3a024a23fc5cf08fe00527a7c31b06f93c362b68c96887b173c21e433d8a660cf431885cd0d962b0430b86190866079c01f80bd09fd17962f28a2c9de725fc50145e59b7e1792550c1c313e1264e3c48ef2869b264c53b433d869a0cf42cb904903d90cf61a6833d0f1214cc5508735252a488c54e8cf8976f283c5348bb714693a060fe8395060a4a5a67cd0f3093d2a8619e834d2526412455085330e8233e42cd859d0ef2503427d840f023e021c82d865324b91d7e3af8d3d98e227c267cc0b72556353c67981e922892a8619883c3116e2fec8de8aa0967f166c2ce8014869b0cf43c2834d1e9e41bc59f4c9798fe1ef259fc533069a0cf43c488b717f62cfc1d489bb1dba07e404f8011224e005461d83030082127c3248cf89377166c3688483137615542e992f29877004400a803a8317071c0c584fe977f070c48f4aa19d0207e248fc3031fb50d36550834d016e14dc3a0835d067a1e243c292d509da048448f4803839e200a550c34d0a66276e839854e924f491c8ee892b21ed0c7e00c801b063e39aa478c8f113b62a821a6c33d0f121e141a689270a6e1f3c96a42f385020bcc16f49278a6e048427687cf123f41bc6c994311be21d241cd8927266643a449585b90cda2a644a3898128d6506449080af1182218c48f83e50bbd249e50e8a1b283627f248fc39b0e92379c7ac946b124205dc61d434d867a1e143c485750b2e41bc1bf89931a7a14cc5df894f131226f45148a2f142627a451681c30b72364c1d4856b069a2a6438b84ff1946031c64b434d9242249c1a6891f1182310c3d880d1019231bc0fb85df1df62aaa5dfc533221e27cc4f885b9177d34f64c98d3d0cda27c4525905f14352efe6f38921124e)) (q (ReplayFast.packedGroup 6 0x19e40fb8f0d1145030e007833d0512129435d80c30232208c00786bb094a0cf414480c302322e9c755840b077204cc207841d0b3a166c2cb81c906c60dbc4cd808719ea1754943866b0cd2152c0c880c71fa63eb42dc82311b2e0bdc115845b04e508c611882368233389403782f50e15030e3bc800f1d56102c1dc8133081e10742ce859b0b2e1aec19e845108ba07240618a3314a204641b788fb133633d49438e370cd608da08cc00f081e117419e89f7094a1aec712806f19ea3a449f3808709fe1c8c06380b902324582061c59d001e04cc207845d03923aac20583b908a21de420e8597067a0a2435d850906de266c04385d52092030a284c33d0b2e003c2ce8133081e1174755840b0772107420084a50d7638940378cf51d220a049f3808709fe0aec2db8723018e02e40f88119168e3f4a22ed1e71046518c0434451894a1c0417a8cf500de021c41181c906dd102e099840f083a10042ce859b0b2e15d419e800f05121aec755853d1ee222dc3d789bb1dba07e49188b13257e027c429803111561ca42dc86fb075223fc4848ae51f6e25d462086770cf2060c7ff81f70f7a21f43cb8c7f08521f52099c133067a16742cd845d08a204cc2cb833d24022e9c205850288a304cc19e859d0b36114422ed0ad1b1911463bc800f1d5604cc1dc859d0b2e129435d833d08a2480422e8e2500de33d414093e70576171c1068503007e102e063917a81870d8c1dc872d120224245c88bdf17b2102c06381910a9619a468982d30cd6030c836903a86df058c1b7445da40204cc2cb833d0a06031c9b080dd090a021c824917a88a31c0417a8cf504fa01bc58f80868843084c5d2437f8092360a1b0c23524750d361d4903d13ed06ee0e3853503750cb629a90c085e7012413742898c5a118a11bca3314ce29bc8948a0c84631cb483e9145120104661e4811884070f2411b831706a906ee9e18361028904664d58420822f060c3d288891a01030e136891305bd00fe17b832c801f045c007803f01861b448f580108187030c19e800f1b01045e19e80c3001e39da061c00f007e005c0dd841d08020cf42a78f390be6479c44680c3017648cc56084ff0da6149c22f91330405003e2cd803f0b3a004419e800f08a206ec200841d0b3600fc2ce8011116e003c19e85970232045c9f0872911fe2a8c1a685091c8219b41bf41178b36167400886d3022d04668f3803e801f166c01f859d00221b4c45b8597002e06ec19e91e7022e003c1448d93083a10043958509120219ac5ef8763023e0e4c101845f1fc1003e19e8597037600fc2cd859d00221b4c08b841d23ce22dc2ba841908020c6482d800f12d626944ec8a751466299c5378a5113ee0e540e18119141a358c5aa897e82330f2436989ab023208c4074855305e6197c03782df02e60b841ee885910ba230462191e5116a4fb428781f7208a325a007c03f20b616dc2cd859d00220f2418c833d0b2e06ec3698117083a479c45b82bd0aea005c20784010e522404483890b17b62f7c56e87b108ba0d94964834f042603a400785530ca61d8c1c98fa3288e18242f286df0bc619640fe8c6713c91b7e3af8a648cb31ca44848bd926de22d475f890110962f6c57285e303fa0c144f286591415179651885e50c971b7c27c445d8376107401f859b0b3a004436981170b2e479c394890b0f62416c2db83c9063222dc2ba80a50832100427681190462154c179865f0ca601bc16f876302e60b841c9845d09f234f4394890917b222d475f890b0f6224045ef8bdb15ca178c151936f060a0ca4638864a8cb30a8c33786a70f7a1f0440e87c90f724014023812d032a0da2325c9f501ae19bc77544f998e227a222ecc7113e5080e1b18203051328cc52889f71ef22882101c5090cd61d8c1c99229186623dca1641178b9a2b0405e84ff088e117430b403f807e38fc19e81bb083a00fc27c8419081e100432c81171dce021482488f100d24f8414480e11ebe080a144c1bb081e045c04290490cb23b9c01f84f9067a14d466c864a8407106447880b7083a10043948901120e23fc5ed8b9117be2b7455190eb05121a8c47a82131ea2249c101845f09fd249e6c98df11b6e08745018ac713c9080e101827091eb364c49f8afc84e30d8c13848f1a69a153a325c0b7083a100429a8cf900923aec3958901172243ac816872b12022f7c6c98e8f0e5624045ed8d930b72178c7db8dbf074250ca144c5d51f1219ac6768a2d21c229a208bc03f0376103c47882890a4e34c428f9049022d0a264788659067a06ec20e803f09f2103c2008289282e17540099049250e1b4c331866b0a12192a478c659007e06ec207833d0a6a23c46988e77002523c60dd8419104601bc29a833d083a196401f84f9081e100414480b719f200ec02485d500263aec9f3872b0cd623c2144c8b70f5e3b7404f82892731196619e81bb083a00fc27c8419081e10042a7865902d6057c04281ab016e01bc54f85d520921d8c6c9839305620ad439281e711ea3dcc1b184ff04da149ca18942d27ea23de394890111fe2f7c5518d7b1c8246440fe89fd19fa279247ac0b70a6a408428f80c719f23edc02493468cb300fc2a781bb09f21064207841d08020cf40b78165104606244ed87630cd6149c47b850914ce196453745098e52240447f8bdb1546) (ReplayFast.packedGroup 6 0x22d475f830d12161ec4551890715ba24045ef8b5d17b61ad401c875f149a293c3298a168ebf14f43b3800f0aea165c15e88b7023a1d4c75f830d014a2ea47c880391b261b1c5368a1d01f6196419a46b58a7a1d9c00785750b2e0af445b811d0ea61ca447f8c41121222d475f830d12161ec4551890715ba24045ef8bdb1dc23d845e98a4d1322194e18583370ad21b7c8c8406783e608dc0338653001e15d445b8597023a1ca448488b51d7e242c3d8890715ba24045ef8bdb057a1d7c01c8779149a255c35a8a4e8ef3108c01c83c906621ca448488b51d7e242c3d888ff18820af47c880e904061de421587af072a0c147c690b51af91ebe26d872911fe31040528fff010e2dd4200895c8ef31ca447f8c411f2203a401c833112161ec44838d2f057a29b41ca83050b463e347db89f31ffe24946be8a09099e12cc6b5475f8e52242445a8ebf12161ec447f8c41120e2b744808bdf17b63b847b08a4d12ae264435ac569072a0c1462f8f8d1f6e07c4067813314960a263448ac2826716e441c4067801e165c11b81f30ca615d445b811d0e52242445a8ebf12161ec447f8c4112022f6c3a987670a7a4ca44a78989146228bc51482890a1e15a421480e904061ad451685b927da159409987bd0162019a35ac68904fa416c47646538ca614f43b3800f0aea165c15e88b7023a1d4c39488ff1882242445a8ebf061a2a8c35a8967149e29b450f842b0852329235ac0390a7a1d9c00785750b2e0af445b811d0ea61ca447f8c41121222d475f830d12161ec4551890715ba24045ef8bdb0d6a293450b85690616367c19b91910c061b7e1858957072a33ac1948f8d16ca029c41c864114951ad601c853d0ece003c2ba8597057a22dc08e87530e5223fc6208909116a3afc186890b0f622a8c4808bdf16ba2ea435a86c7885610a49c48f911b260e5485a83291f1a3ffc6be46b58e5215d447f8c411f2224045ae8ba912161ec45518bdf057a28741858d9f01f203ec32cc039072a46fc7fc8d9b18e63eba329c53d0ece003c2ba8597057a22dc08e87530e5223fc6208909116a3afc186890b0f622a8c4838add12022f7c7708f6117a629344ab8991061641fc19b855586160e5467583291f1a46fc0538faf0f2a1a9c303430da652253c4c48a2f1452284c286850f085603e407d89b7151e170418688bb24a507ce45b8597001e08dc08e8a4103e628fa015c513005618320f9c00f0aea0af42cb8a39116e289c394890111fe242c2aa8bdf18821ec44e08953072a0c1462f83291f1a07c47ff89b703ee07cc51e8a010be71904277455592161ec447f8c41120e2b744808a391382254c2ba908b0a1a1a9c38b871b20121832284c98d1382254c50a830b0e6223fc5518c411b3e0cdc11180f901f626dc845850d0d4e13949c44237801e08dc75592bb0aaa108c75585970aea003c28485e5869a1cb22aac5cd0da639fa284ceab0b9a1b4c45b800f148a289c1cd8749123a19ac33182d317c108de2e6800f0b2e22dc2ba82370f2632ac16c902712da19ac211840b0e5229445218a3314f6136c286839b1c164cfa205c901069a2e445228de7144d08de00782371486165c52884db14ea22dc51986d30aea102c11e8e350762108c533845d141a2aec4bf440b801e290c2cb8a5109b622dc519857508162154284845d1419142645b8ff9146511762e686351ecd102e6208aa314a2288428684231ae625b211bc72d046e173400785970da622dc2ba88ff154631042058ee1084625b482182131d85102e2e685970da622dc2058a290a12285c11e845c8a13165c47f8aa30b9a367c109845d8c320ec4525833d8c6a0cf2228cc69072e25e2205c8ff1882173436988b70aea3d84211896d20864f7c10982d30cc61a24392830111fe2a8c4838b9d12022f7c1b78335143625fc4fe436f93fe36fc89b4237801e22dc513872911fe2a8c1b78423046d0dbe2e686d312da410c1099188846f003c45b8a270b2e28e44c689530b9a1b4c2ba82371ce61864331823d0cd61a2450a81bb147908de00786d3116e0dbc11e823686df23fc551800f144e28546cf8213046f0ec431a8236837723fc620850d09ca1c6c2898aa312022f6c2ef81bb092650aa1a6c8ff18823d84a0a433d94a23bdc501428994664ca4514827197c6143211bca43144e28f477b8a0084631c7c98141bb861603e419a8d57001104ce26d8bdf114621ac2b28bec82330e4c67540c38c6a468204ec5cd0139003e54e81190186003c35d85551d562c4c19e93990a9e05343968901109604cc97490f682672a7419e81190186003c35d855527323aac58983a9246645cc00986fb19fe1cb44808bdf0652031c19381f10076017c14492310a9e4a6c363816503761e0c1388fe4823322dc04580c30a9e4cdc0998f5f023104ce061854f029a45cc00788b701163aac19e8a3314f61d2422e834c823304cc19e800f1d56030c2a791730d7644cc144822b116e1074200808b266e0534252845d09fe1cb408c890111fe058c5ed8aa3010e390467a866b19da42ba115c08b011e37842e68dec826722dc04580c30d690466712806f05ea3a42061c0c3081604cc207841d08020cf40078eab0b3a166c2cb82890d76363491880111626004c95f90f7013e40fc37d8853006222ac3a4872d0b722b945a389010cee))) (q (q (ReplayFast.packedGroup 6 0x47441d646539382254c52086d32266486c50a45ef826600ac73b42a58e5224045ae8ba9030a1ef415282a1191d167634b820900dd160e2c19182837704cc015907320820b642e68be0826700ac20581bb005622dc05b8133061b022c04786d30b8e1a2471493e7258647e42a74133826606ec282800f116e047426d82bd005614f4394890111fe2d745518c411752425c3699133061a27545368a31143e0c2c19a845d06821432186c53d057a003c28281bb026622dc015811d0da644cc3b38753061911762bf9389000e11722cdc4050fa9165e5d48597151d0c36394890116ba2ea448587b1121222d447f8c4115462f7c284830d0b36025c63289bc8b3715fc2c18d9309b61ca447f8c41212e24045ae8ba90a0a01f42cd872912161ec44838d2f12022f7c62f829b1f5d166e43393e2861b136c84b85051d7e1434363830c8a13364c26d89d1145e287419a91a9072a0fc422e86590a1904ce015813308171b245734133801e22dc0dd802b016e290c099800f144e1b4c277913303e228541ca897483c71cc448388ff15ba2a8c6ca93888267003c52181bb116e289c01580b7026615fc4e0898d147e254c282808f0e5223fc3698aa322662854a49938906160cd493083df0426110c024834d0f060b3c16a938b04de19a434881e3041d0d3667092f6826722dc0dd800f147e290c28282bd00560d3409983a38da644ca1a6c02b1a350d06214842b04622b8428741bb8dae00ac82082d91d0a0e8c0dd82d51a920d342058a3314ea0d042bf8583057a26944ec8a8f0dae0b641d88a6712d6336c50682ef1d7a215c47383db02fa16c48418508881715fc2c186d705b20ec41e482bd0a7a102c052845d143e284c4c2894b13722a3c394890b0f6215942cbd1850a1111762bf858309b61cb448088ff12162d744258c410f622ea484b918516ee1f0c54787c90fee056422e830b1d660e5e1cb83d505260da2284cb7722de1efc1cb83d488bb1cb448587b1120e34bc5188a2d0aca3bb43df829b0ce2323a205c6d705b20f242ff82bd224a021c31081cb0846336c9518729006a1ea448587b10816284c4dc8fd10bdd102e394890b0f6223fc5518907173a00d4079918516ee01f454787cd10221ee4022840b1b3e08a49658f2a88172ddc4ff856525961efa1d1c5cf03f618821a6c1bb0056410416c834d1d063a145198d4914ea136c28688a10f6211747fc8a0c869b1cb447f8c411d063d821a0c5cd046f2b6490841fb87f215320ddc02b20820f2416a82d91a921b5c74285ff001e0af43b38a43138226345138a41142a0ec451e872d1f6206ec48088ff0b0615fc5ed8aa30f9a01f46cf880d11c2355c11486b7213506ee4c689530e563ec474181ba8057003c2cd859d00562cfc02f8011002601040fd896d00a5080e31285c51b4507ee015859b0b3a07ec04f8d8d00262cfc00888ab10a6165c95f800f099615d4101833103f243dc07ec3050e5a0e5448088ff1216342c85a8bdf18821ec41948f91019e03f43ef91bf1e55080e007859b0b3a132c2cb92bf00262cfc00888ab10a615d439688ff18823d84215842923ba1cb447f8aa31fbd07ee015859b0b3a004c59f801116c5045e02f896c805700ac2b381fa805707ec015800f00a607cc08b8cab0f0a0e8c45b85970aea29dc5298a35141e080c2118f6111421ec47fc4203822e0e8c007805319561e1453b81f30da622dc7818bb683f700ac007805303e6045c65587850746173436988b7144e29045228a0103f608f430c8625134e28f20fdc00f0056014c08b8cab074629040f98a01116e289c3c28a45073617343698a1506163c4c4cb885683e717343198f66822f003c02985cd0b3a166c3188dec80cf136c48088ff114631042e08f6119a23e42015c00f0b2e019ca0a800f0b2e08dc45b811d0e5a003c2ba8597116e08dc08e80670b3616740fd853d03e600ac9908df911fe2424485834d188222d43d88039084610ac7c880e904063afc3d78331057a0d047c68d7c805714f400785750b2e22dc08e81f30db60af42ce89531382263451c8a3f148a289c394802b120224242158b9117be22d46f3856b0cd609f467a890d014a0e6c1828fb7161a0a8c08b402b801e22dc2cb8a39079216742ba8729120e23fc2058add188219ac2868cf50e3609f4a42802a83e70eb4a0a8df92642179401c842b08521cb448088ff12122d7455188b517523afc0f943ad947229145138a1507361d24396830b075a240447f890b1722212c5518c410f6226cc1b5836d1b3e07547f382be83f70af43c98ba7213a04cc394890111fe24241a68b5d154622d401c9415085610a45d48ebf1bf207ce9c48346826728e45208509144d019e755800f0b2e08dc0f980670b6e171c2ea85d3010e194c1e48575116e04743948909116a3afc48587b117b223fc620890715ba24045ef8bdb014a0af435a803903f629344ab8a29149e292c2b4830518be3e3409941fb801e165c11b81f300ce171c2ea85d3010e22dc08e8729120e2b7447f8c4112122f642db87230ca60f2435a8575116a3afc5ce80a51f2203a44d58355042615a43bc8039146228bc51689ff0852159417781fb04a11ad639185b70b2e15d47b08a4d0c1a084c1aa80e9020a44344f646538a7a1d9c00785750b2e0af445b811d0ea61ca447f8c411212) (ReplayFast.packedGroup 6 0x477450d822b127e16e43038423027e0b0448587b1120e34bc0a7413f805645cc394890116ba286c2b28193143e26e45d4813312161ec454787cd0f922034152813f001e27f411385ef039605a4042413f85de426c1ee867103821efa03dc72912022d745d485550616136c47f8c410b06242c3d88aa3120e34bc5ef833516ee46141868a6d14c61594284807b043e165c09f45098a1229b22cbcba9081611cc3388efe8aab136c39488ff1882160c551890715ba26f45178a2d0456365449f8a93061e348a0f1c00f0e52241c56e86cb0d46254c4e0898d144e285451f8a3d1b7a181c21581e289af171c4e34397872e00340a593ca891f16c4375445d8d12135c2f489c6872f00ac3c1430d8e5223fc620822b12022d745d48aa31b3e078c112860508ba3d82156cdbf1ae104fe5ae8ba913a228bc5368a1d14c62d748c2884b09b6159409f82ad0b7610143fd814f084a45ba156c30b066e03e43cf84510fee05641cb414b801a43cc54e82ad078e003c0a5800d24c50ab60a5802b05231e0c68887808297003401582ad153a0a4495f83c7237a1e0c95f814b02d6345457680850cb6306a156c33107860c548de930503f211f4872429180560a442e38aec85230c3436886a3055a00ac3a9800d05220d9c3b3853d0e5204cc480890711fe2b74620848f078e165c04f448f80561d4c006829106ce1d9c29e8555091e165e6ca8b5d1752136c8ee8011002a004c81f822b0b0622ac2dc893f044a2a4c54788bb04d1155604f848f829605ac68a8085253623549dc430d80560c343c191ff206d0c36015830d055a0034394890116ba2ea447f8c411546242409984db0ea60d9c3b3853d0f06123c54e8ed323ba4d4400880150aaa16e42b2822b11561c644338d23110210a42cd455589b6003476991dd0b720c0c3ff448f861a0a4454e809e855b0034015800f055a1b447338b5b09950ab6015800d001e0c3454e84ca8523378436585cd078e1df404984831c0e0ab414844518f821e7407c8336889b05f4946422b885608aa205d0a317521b9c372848f22dd0eee1819252861b0f1c3c142d9844a24fa167c3cb26824bbc9af4273846a3b1a11bc039006a472c4c8422b8afe3d8209fc30b09b638647eb8596826700e401a92a313210036015800f001a014c318822a801b003400792bb00560e8c099800d14a21b4c6e9813f0b8e1a24813413f82660034528802b116e28cc0078a43027e08dc28e413f8056102c006813314a222dc5198a21061604fc05b8a67001e108c139851f01d2153467083bb08de010c1678a0d009227dc0e18c76859f29bc5108703043a210c56e8c0884e722dc006813314a228cc0078a43046f14bc0fdc5a313ed04fe3698dd305b210e44b6400d83f61b4c0078133027e50546e992030e5a24045c8802b116e04fc00786d303f604cca0a8dd30efa08dc99080b7059e022c139800d1bce19ac67a870d0bca47bc419400d91fe2a8c4808bdb0da6374c3be8237016e0b3c16c9133144629a481d830b0b720cdc0748b410a3e114c226826f255207c40064273801e37e211bc5cd04561bf481341fb80561b4c09f8d80837717147c3413f916e00ac20586d3226606ec0fd8dd305b20b3c2288653027e287c394830b11fe2a8c19b80e90a3e14bc997413f8ca600ac45b840b0da644cc0dd80b7061a07ec6e982d9059e1144007813f0bca08dc91c938b19c20eec01580b70e5223fc55185550e5224245ec88ff154624045ef82730d2e14bc2d189e68d2f147c23780e9020e010c77c89e684e70c2c83f833701d22d0428f82730a5e39a45034555943a0c2c19b80e91682147c139852f14124ae44f9413f80561b4c6e982d5059e0b6405b830d2266022c04785d527ae484433581730e4a0c04395890111fe242c5ef8aa30f6204fc395890117be2c9c48587b111fe2a8c4838add17b62ddc2aa898514360e548b289288aab2ddc15e907f1b3e0cdc01b80e91682108c2aa413f83c20c0450e8c4726620cdc953826d01d204fc28f4653805622dc20586d3226606ec05b830d03f6374c16c82cf001e28bc51687290b72241c4848add17b2194c2f2823724724e2c67083bb0d2e47bc5a04697942628bc05b84230c1a08744ff82730a3e11bc074810700863be44f44653945a022c04785d527ae19ac647872503e236fc953826d00920d8a228c00f016e28fc5138a1506161cac5f788ff14022a8c19b80e91682147c139c52f08a60d8c13941fb805622dc20581330da6003c0dd80b7061a28e45278a292266285c5258a4d0e5224045ed8bdf120e2b7448587b1061623fc551833708a217940fd8bef140647c411b9239271617be1dd8ce1069a3a4c23242378da61e0c16a82368bcb45cc043445186162fbc50185b91322271415e808b011e1754943921102e61b7a0fdc08f03f6110a0ddc02b08161b4c45b81332082173411582d905aa1884908866302e619ac21c82bd12ae26445278a290e5218d4483890b140634bc3d88f1305de11446b74133801e14140dd8133116e0472099c1bb001e04cc015853d116e194c2f786c922664c842b384db0a0a0af44ee896f135228d4511830b0e5a240447f890b10962a8c62087b1066a0cdc2c19185044603e44db85e50afe19663e487c30aca1fdc3de9023072d194e2828a45144e194c36491330736)) (q (ReplayFast.packedGroup 6 0x1e1429484ff0b32031c7b982e31b261d4453c8a37072a3e5c363475196ae24bc66087510f5f28c45168c0d145d1d465ab892f106a364c79a444b9b261eba171c7b524ea0b8c37b83d081c31924a3c85290e820d6420787130ea2432c22580e100d236444cf91e301160bf4953904681c31d4456980e08ea314a40d987508f5f0cdc3d4c9e720ba284a3bccc6b143d03860708d908ebf413427f4751a3c613fa389c6450f163d1a05cd1db164a02e427f46e98cde2e0236fc0531d591b263c78f468d0b103c3928fc5144a0c0451b841d14d6100427685330d9219243188a1114e607f410e85b9167a2fe43428f3f118e011441f883b0f6e37cc193832b0fb2029c1cf80d68d9314cc3928301146e1cec3c58a79072a1b1c42c88351fc11b1e1ca905d1bfa39d44fd46b7863a3d3a35ac1f1065d1a5e0fe866d21b91a1618188bd118e2a8c40d883b1be6094c092832a8cb30f842164653a04a3c822f7cbdf1146434419783090f2e0e9c3de439d87520e722f4c711107a35922f2c6330e7916ae2ad8a768b4b17343198a808b3714dc2cbc5571481155651b8a29142638ac4f4453b8366132a284c433082211a226bc72307fd132e2d2800d0b5512b6006805688bb1ca453d445789ba136c5244425a04a3b7a1f8c4ad14a90ec653083ad8ab629fa168c3970bea0b4422b8708872f17d422b8712869b087457a8cca868f0d748cb433d861a465c029430d9d5e0d7416cc45928e90b3e2ab8a46859308a440588110f3201f4272857f084a1432160c72312d10aae56382a5908240ca0f3c1e70e4633ec30c86cf0c9e4164009429b89c644ea11bc2c9146507ee28e85210b3e1684060803d19fe1b4c49e4197832e0cda0f7c72b169e1dca049c687135e1c2a03dc015220900ae1e18780801f1b24850400d801e01ec34a800d0056014c6f08093222104761558a26812738fc049407b953a07bc08e807b001a00ac5199399001e290c11581fa843f212c81541ef823a440a0d6c5c50c46185a08eca9d023905a66358a14823b047403d802b001a052c7a28290823b00ac006807b0296400c015800d00f604740b480b71ba607bc0d685c70ea106b603d8dd30d4600ac0b4800d0296003c10f81151682108c3948901120e24245ef8add17b206b4218822b25ea0d3c1aa83650426091c30788e514c5087e015800f00f6003408e814b043e2dfc074810b0e56364c47f890912162a8c5ec87b1289e1ba407e421f82d200ac007807b1ba61a8c006811d0296108c115872b120e242c56e87b1043e06b2115c10b22d1087e10f93311a4216e491b421f945a2d2c51741ef8c9e15320d6ca3f181628f20b4c02b001a01ec0a590031bc1052e0088dd6823b4a6c3488285076617b4556811d1bb2225208ec3c726a2005444a407b953a052c015800f00f60474365877d0b9a28cc006809314420c2c0b48a7b0f26265c316883f173d05a62e680931bc24e643658a33001e290c68d934314ea11c40f78a210616173452884db072a15a40b483f1035907be22e8a66835b0e545ef8327065217344ec89a512d615944bf8a0d03fe07dc55787bd1e721e5c8a0822f17561fea0b4c30b107e215c19a8ff90426283431a861880f700ac71f802b001a05a4007807b05220f2c9314169801e01ec0a5853d02d206b20f2c6a905b106b6a0a81ad2641078e1858d4c835b06b46fc84db0e5a240447f890b16ba212c5518c410f622ea41a382370456160c185833516ee461419b82250cb106b652283ad0d0a289a0b4c00f00f6052c01586cb0b9a1df43c9862d0c32084c6fc872d11fe2a8c6cf83468267079411f407b953a01ea07ed05d13d501ee015814b001a01ec51480fd012602dc394890117be04cc79984ee826701ec015800d01fa024c526814b016e28a452585b9001e28e468d8b65149d03f603d814b145200ac50b830b01fa1cb448088ff17be2a8c19a8213026602dc09fc4ef03e2403a099c6cb076103f603d8a4b0056052c00692bf142e003c68d872911fe2a8c07e80b7232245cc22185ef20b103f6514830b0d96173419a8213067a186203dc02b0296003403d80fd0126171c05b8b2881fb052c03d813f0d4600ac00680931a361ca4480890711fe242c5ae8d2f18821ec40b48133175203f416783cb214643dc04f822b0aca3e342b4916f28a903f60158d1b001a01ec0498729120205a4099890917b2241c56e8bdf029604fc05b821f22e6110c16081ef145a0a944e68d1b14ca064c39488ff188208ac4838add0d4636544808b5d1752242c3d88d2f17be0cc40d6864f03c6072c3b18393060a15a462f80fd08160a6c24b944283df4bd4351800f127e084c9738355010a03a408485d5289e501c32e8f3303dd0b06006802b001e004c61d834d0a99087e015800d0126027c8b9821f054b175479c421f83c628bc7d18cdd0b460d5c4f941e3a0b602120d6c55102be06b454f866682d3003c015800d00f6024c394890917b2241c56e814b027e1a8c05b84cb147e28f41e5893f1b7a084c303842322e64bd41aa80e9021214ec4f5907515f504fe015800d012602dc68d800f0f0645cc9a083cb0886153426b8c3b0699024e6f086cb0b9a0f2c049407b8056052c1cb86cb016e2f2c0158d1b072e1b2c006814b03c604cc39488ff1882241c56e80b70d4614f403d8a1d143e) (ReplayFast.packedGroup 6 0x4400a816f24fa0072068c013002200540b7801d25a2066404f86a50022004c00a819901a2027a0ccc6311b99034623692bf25a2160426581990ed624bc46086751982034233ac46d257e05bc00980150022010401d871b09b6138c48688df0a66127c31e947311e5066600a801300221d143a5874d11fa237c47690cf2535034623692bf1b2a17fc2c08013002200540b7801d1156214c0188cff00be1dac7ea892f125a24c4460888f188634bc28786750c122b84482819911e63ddc86893ed1db6228c4768301016232541a88797248e0d6c3de81fd0bde03448cd419982de004c00a8011008200ec31e849f0a66066233ac46d257e05bc00980150022010401d8853006216e42e0903f0c7a127c29c8533233619d4486446d8a5a25720d6c5751d450666383890c82df0054009801102de268c4e8416f8026005400880410076190c0cc91dd099606b4299928f08d64b4420c846d11be005400980111156214c018854f09fe061c063816f114e2c4a236c015002600440d6928f08da156c47e878b00524e8a0d6c19923ba4afc0098015002224340d685391376466a0d6c013002a004448680410076190c57d81ad0e0f014c91e446d8c86004c00a8011008200ec02f899b13a24afc4e3919b0a721d0c4ef870708d927463218013002a00440208cff162214b402985231aea16a24e3c013002a00444cd890d033247744ddc99f135f4b444d3c00d2479267e079915f24f62e2a4cdc013002a0044020803b0c8606648ee8533251e268c23692d1257e13342c08e7524ee466a4cbc945188624bc90b42ab86060aaa39bc00d24810f3e31b8b668333004400980151336268c2658bc5132e466c0e18011002600544cd89a3257e33fc02f92d103321cdc47e837d079d1cde3a2899e8333066496889972336070c00a801300221e2c39b8b131cf21d1495f899f97fa3c64611499b802a004c008890d13361e2c5de499b80260054008890d133e33fc02f8041133618ac6e2872319a60f3e1aa8029079d266e02989cb00260054008899b1219267e00a8013002200343c489cb1337157c8ec4997802a004c008835b033200343c489cb1de225a62ab890c83330054009801110f20c540cc48a786060e7244ac069050a4842414c015002600443b78bfd0aea17c644a92be853b132c006801100260054020829d0be239e448684590a6234e4476429d802a004c00888f3001a4b448ee857527320a74486872d11fe2d343b98965001a4b442ba872d11fe2d343b78aa30e320cd448085650ee6386438a856912161ec45ef8bdb0026005400888ab10a600c48df87bd0f7e3d3440488291aae453c11482f10d5e31a47d7429d802a004c0089399099614f445588530aea13b44b4852b0e5a466c484890b038622d43d883db07ae41140c28573053a229a4b4c4cb12bb004400a8013008233fc290493d801a4b4400a801300224fdc3b787730e8a1a8c47e8e2910a124969638e70922731a43f38d4b07b91eae3d5873e8bdb17b4329845926a917b644085ed124a244c1af908892271e3c7d545ed9fd617b4538919706ba244a2f6c5ed124f0d7488987ab986e1d022f6ca690b72288c4fc888103861eac49e82230bda0c0c53f89dd135225bc52f913d242e3c444518b051e2a0e941d385590f8117b65118303124e17b41c983d710b220d47fd8328924f36bc2cc8b5a8bdb249c21a8bfb16260a2c2f68c60927b288c44087ab13f229fc88b884110b224bc64592170726297c5fd8927086223f42f693b1051636bc1e849278a3a14842cc8595014633fc62986f6924b2204294835f0222190c3a04913924a14a448984fe924b288c18189f914a622040068a5f053622844238ac69227244c39280bd23b51eae53f8a2306064a743d54913818e173c2e8899f164a294c4fc85e914451f3e29b87ce910322045294903a39a28d41858a2291f7146c0d98da2842b0bbc0fe876f060633244979297042a230441a8863074a0e9c848832b0b76424a47bc7b122450aa6541843f046a18a42e28cfb04e6431c6ef83171b6a413c15448f586b23912478c9c9001a2782470c74711c123962c0857711c328940068a189177287451286a50af61d2c3b540bfa1ba02fa45bca7f0af6297a440c9f91102288a446c6950ca520f62c0883d1bd1220653f931922be2202444c581110320f45fe487d969a485a41ec92f1082310c41ccdfb158d1f562ab8a188f7316045fe8b171ec1115e7e6800d0407080c22b8a388f6b395c524420388ae240a0d6c1ad0d86080a171c30305c51b1e89e8a7f275e1daa224d1e90892339a35bd0ef19660e2a225c76f189e24ba070c7451b261b1c2ba8b0701d2364483580c7089603842bd8a188897112c5c286b68d8f14a483286c68f5729fc4fc8a23146a038482e47519916279a389ca2524d229fa363cd93253a1b1c42c80e1106a3cd450946c7a53a1dbc4978835277e1ade6c98d5081c321545a6885910821dbc7a4833681731924a3c85290e820d6405c80e08d0b081427740e181c210748f440e181c247a2171c3951f2e3192070c64928f214a43a0835903b21c4c0708b15086a1e14583842305c616a40d78daf0832103c29484ff018e1a1493a86b707151a165838575162a108c3a88d93160e06bc53c8a370d0a0e5436392890f562162171c5750832)))) (q (q (q (ReplayFast.packedGroup 6 0x21246ac7410e7e190c3c746bd8d7a1afc00845ef83fa16e45ed8bdf19c6178c048832b092a101438c871f0bdd22ae31a83590f1e1cf2254c6a709521b9208bc08d022d21e6296851e89af1e6420187be88bf191c179445384de114c22f84d690a70c2c87c8d9e893b198c334849d090d20a6666876e8dbf1df43bf8d99036a00422f4c50d0a2215dc72b430d877e2fca16cc64905b2291c299874105b2291c9498a250a6602e452a835d13f613fc06385e885b313b418684ed05b21b7a3f5c539009219240728de5003232e40468443093d0b6627689830aae0b6453047c38d4a3e823cdc83f11324f14981478b878e0f1400847378b420042383c0dd01091bee8b98acf01091b1e3638a708d8b0a34a3044658b7e3cea1f5c41d07d50b7e219840f08c908e60088239250e1b3c16f46758a4223ec28e461b802208fca1a46059b96368a2f8c5cd011e1b3479440418b9a127406680408a971b34285c6cf00210ba69718621011201fa0adcea50ed502260da8d8a810f138c1744085810a022404380108083193c30b4029805212c4512824700821a0c53f868114d629f49c18901172223fc5518e2502e61b6c4f089730606007c6ff856b0f35010601486832706242c3d891ab14fd00a635c862f00821c2c0148a7f14fa0b847b740298d7218bc020870b05f21734331837d00520d0a020c62f0d7217343c686830cc619841be8617045e0fe4020815b00da085c1a1415b8c5e1e3434185cd0d72198c330837d0c2e08bc40c8d1d0022056c10984b1144a29f40378895154a28da0adc3f9008201ac034815b019a0d0c46a854f063a389a283c15f0aa512c611a862f06f911b636286c30021118e21c93df25bd0f2e21b8e7e86fb17345984373801a2922179c2f317290d8610987f886832d345518ea30a0e3d7217ec1dd047d0ba62c58c4523ad0ade0fb8005034a0c9c0c0900c85670f241e5836100210a760248f37021a32ec0d48cb8852f09cc154823515062bfc0d88351087e4bd210fc035006e37cc4c241f98c8230420d0ca251f42285a0cfc3cb0021052e8478a04827b4d943bf84c90f01045e04783d080af1dcc02b876e813f155c51c407b890e199202fcf1d14b1015e3a586a514b500c629484390c62358400ece97093d004e2bd8ea2802300c49688013002a0044020801d022e027a018c1a111fe2d3401886a306e61dca018c01d043e027a00ec0150022004c018890501a24e6400e805725a21cc447f8b4d0bfe33fc02f819f0e8a1d2c3a688fd11be23b48fa81f9257e0d548aa814b1cf215d43b986a30d4a01ec341939708fa152c1b29275071e04f409d8285280107e6009801500221414068939900ae4b440cf873100621d3447691f50e96237c3a288fd11fe2d344828cff00be132c2c087730d4a01ec1aa868323fe1d8a0cfc0d12732015c96886750e6100c60689399003a491c02b92d10e62242c3d888ff15462d344838add0026005400880411156214c0188cff043a0cec19a87190e3a0c3c3b781f90eda18342ba850b033e1ac495f8a8f0f86148c3f180ff0a4e243484082e91e5507e660b86af0962183a02bccff001a272c0689399002a004c008872f1202015c27192bf09ba24340208b1480af0054009801100ae23cc2dc80d1273200344e5801d248e1bec39788a311fe1d3c55188ed1aa607e202bc013002a004402b89a71219015e02b8737162509ae47f8aa3043a241c56e86090e3a0cd202bc0150022004c1be8c30803b004c00a80110082017c00e903f0076027c02b92d1002a004c00886fb01a24e64396890b0f6224045ef91bf109600344e5824700620a5c271826b03f223b4625874f072a40ac451832901521e52135c8ff1546445c111822518d6310402b92d1002a004c008800d139622ac42991a901f226dc017403b8c5211b200ec05725a200344e5801d0ab62c4a00ec0d12732175c00980150022015c968800d1396091c455803b10a600c402f829d003a1ca4480890711fe242c5ed8d2f154631043d886fb08c61d8c33582b7056609ac14b857723a600bc17e919b06ae477488b9179235203e46ab834105910bf602b92d1001a272c00a80130022417414d81f911d90a5e009801500220a5c486804119fe2c5495f42b385660bf2231c05725a2005400980110df603449cc872912161ec44808bdf07260ca41eb80c708c6322c8cd4463836e00540098011052e243467f837e853b015c75592d0852f015c4d7425d81f2513210fc0150026004402085cd04b9015e06893990e5a23fc55186750e32186c0688057066a0cc40088013002a1d2c46f871706e60a5c3a98c41169a010402f896500f6087c231809f127a181414e850d0be1015e33a8011002600543a588df0c3623fc5a680d10ece0dcc9fb829712161ec448488b50d46010402f890523ea38d404f80570d4a01ec341887906ae466c0e183db0fd616d233ac8ff169a20a214bc015002600445898297175d186e1b98773125e2f240d04373802a004c00882978aea16042f8427b86e6122c14b827a88db171430e421f8c5e186a0d0c0d10e5a4e620ccc74f02a606e42c680f1043e06820b7c9450b163c7a068c16f0026005400880410076066424f80d1001a272c0098015002214cc4b44199802a004c008863d11e6192492380d1001a490447e87850026) (ReplayFast.packedGroup 6 0x15ac55941e78d1a039c345868923922b640f38cb095b32a1414b8af12202037604280dd1fdd208e82d904901090a5e344829725761a240068a8510464f02455c1751425208e3408689001a039c5988a850cd6208c455852d15b22ca2598c78f16412ca65898a7f26321dbc66293ac95b34c8c2b394150b022b62411c8230d122a1400693c090470a5c0738689104639d453d45f1890617c2411c689001a1a042b3882314852c7e7b388de90471e3c2f24297801a1a240738a851626208c53f8a4526762c5c9aa8a8308460d5c14b87b914a52c5e51a8a7f1626288c39688ff169a2a8c3b68d9f0d46084c76348238d122a146fc866b1669039e3448681150a19ac073800d1626208c58b8727001a2c4c9bd4b17801a2cd451b8a2f0d4a2d0c2d68bdc904729dc59a8a3081cf00343448681150a2c4c335882314ee29e453a8a3101ce379c001891b0c7e1b245a693132809208e3449101162e208c02992ba962f2c5c3448a850cd6014c5218a7b13ee034c11b4b17950a0034344906f0cd629ec53e8a33180e29ba0b1c16301092c4e65b8e6d14692bc624284171d692b665138e1f148d09c626d8270957734549668b02950b44040b28553090a270e618831d86360c7235ac7630bfa0e4c35a48df9af20042309c5050aee184c98947ad9c321dca1a8c72306a207a48aa474381d237ca359ca770e8e44bc309c00d14b5145628a892e8b570c0c2dc8f42820b087485240e5818e229a005ce7501ca184c505800b14da041450f821d01ca27544d0896714f20a96152911686830c0c2d5410581ca1d4c1ad800b0ab6296c00688d500a5039653b8341149e21a43598785280629dc359878514f20d045278869141614e4005874314b61d2c2bd88df06020c0c50f810d06b631e408287ad06a203945328213008607f4578876e91bf29dc359878514f2002c3a18a5b0af61d2c1a08a4f10d2282c29c8a6d11be31e43d68a65148216e40fe84f31d91237e53c8a6d143e1dbc6628ac48f5b04341ad8315150a051c22a8bba8e8714e402984fb15de106493a46b38682293c434800b1dca3e14a188d4314ed116648887ad12a10d0653b800b0682014c5c143418a72002c1a0835b1de22e643c28a7928160c5422c8105802e04148aa4459862a394c392434188b2002c1a087431a8650c22cdc74b10510d0650f8303001629b4282845914ca16e429c878514f24c4c27f84fb15de031c20c839324ea0ca45188831068251ea22cc5391fd5071e03b80790d65002e0058a65038e2e0c2cd8a7908b25204a0541c7868e071c31288de838f166ca01400b9576002c50f814986b6260a0a3c34f0292051c9c080df038d002e005859b1482270c53b9313068e282c29b8a7915b22bfe1c98aef8a6e13fc06f926495b307f4675883710622b245a6876f0e2a41e255dc4ed0b3629e42ab8a5b08b239d4a0549c39f3a166c3a9878e8b5707f43bd459b8b56003452d89c30b363bba4e1c00b0b561794492c5cd0d9632ac68f889712f60f1430d84cb09822c0a2d5c00d14b61e142d5400b8016003452d85ab1576002a47ec7850e75184e00685eb8ab6296a10bc631187219d4083c1072565002e005853114f20ba447e8741281638e42f58217276a4b8c28e85210366186c0478df5124a16a22f5cad90c2617aa005c5cd06ba0ba429889c312ce26844ea8a7905d2287c181835d141614c45908a6503fa1dec53b8a7928164ed4005843f14b61474290874b0aea03a4577477b8ef640ca4e1c73514f2502c39293b5087e469237ccffb114d0d86318843917ea1874351836085d30d6c2988f37150a11044e181b505d21c8c37c49c393862c4a174c531150a110479b81b50df22bfc18b831905d12c4e971851b1b692bf60da8dec95f718c41fbc3f70ce91b2605c86c891ab14cc46a446d88da441a472c8e5142d0d1e29b83468ceb19d45fa4af586b23722577ca790896287a576ca2713d2284c4cf8a2895cf0d648cb4ad98b9e17440424ad3831e50f2005c69500161d8429b927515de3e3a2f2c35d0bc92b3e1e38010958716d46828ca295771e149a54aaf86064a5a34bca9907521a5c4904aa5a1e20e4254ec5b91d99277e2cf8e88920b1b4436980108b931e1432942678c7e099c2e4868909de17d420a83f512091a1600d80191b9214b421883590a3a14840d98c6084cf1a144ed80b91f26014c31f8dc90a5a171c34484ef0bea099c69a841b019a0b42342c5c70d0923ae475878505b11a1631f82170d0a02124edc5c5087219d478148978b9a32ac3658d1f036a132c09e8897098a32324e8c17513fd21961828864938f15ec51d49bb940a137450049af942e138c50c49a7947a289c50089e3147d268e51489ed20c21dba4cdc97f17ce4172062c0c5010925ee3bf81b50ef9043e1828a36807b043c01e458b949a162c52c4397943625ec4fe42af872e0abc2fb46758a5a18c421c8efd099219d20d1c639034525a65918ba71b1e0042168c01d0a3909660da84ca8077096401d420b8b96082a157c2d1055e0bea4b2c2fb0e1925768ce8354928b0bbc1a6493d8d464842486c4c909950f3e2e383ce920b171c4288d3491fb18cca3c431d863a0212104c4c503660042102c5f50bee107c20b8209040a01bc479c08501ba13fa476ce5d0986198a46fc5c717f630c4797831d082e)) (q (ReplayFast.packedGroup 6 0x17345ea44f991ee23ba26cc119008a289c4c3834706b627fc6c98a1305de136427c84cf0d5634cc60a44f982320114513834713fe0bbc3a989bd131213e457f83d489f3216442a8841169a0cd490b82191149136608c8c6910b2210419b91a901d22c44514404589da155c2b285691bf20114515415b8b0e35fa022c1190b9a3e4c0068a37146213b44a789bd1312056c51682ed14524ca42c084d9024239d44c18dbf13fe0d6c1778a13155e08541c983a50e2a1d8c3df866b0f6e17840228cef118d13660068a3702321734176863109da2bb42e682f5904610cc8b984851cbe412c48642ed8c6219d2144c1610b49056e08c85cd001a28dc2769037051234fc15a815b13b639d457680e30b49056e08c85cd2035046608c8bbc824b18f4608411982b6049408c8c790a66107431e804b08de11ac25c82ed0417107425084d9182217f4036820a82b728bc09289ff02b628c450982f5146e0ede35287f885eb00345158ba9023200345158f17174d056e947815a855b1074176415b9f2628d4517812513fe284c10e8a371426253c4de89890549049608c863f024a0ab451480b90a5228d40ad8a311aea038451b415b82b60ab451480b9146a0ea45dd812506ba27a45178b9f14262d4c51b42ad824a056c1ae89e9142604643d78a37001a28ac2ad8a350f0a3da20adc9410231049608c863f024a1c8c071841715e217d2092cc310233056c0068a2b17522ef40ec815b001a28ac08c8f93174d04660ad800d177a04944f482f51de2284c6df82ad123220543b08bdf02310bd65d2815a824b056c0068a2b175227fc0908bbd14620bbc0ad800d14560bd44b48dbf1452246427185770ec20e4c27c8859102e20d46218257065e049428742f58a661cfc090835e82b71c3c17a8a2d02b628dc5de87cf13fe22445178a13043a28a451b85811f262eec4a789bd10823304a2883b7242a03ec07c89b718111f3e5098a291f2628d43e7883d13d1224651b815b1f260bd45148bbb24f11c3e5de853302b63e4c387815b177a28dc7c98a35145a091c4a789bd131236fc1d490330ecb20d48f28ce9065d0bd60ad8f9305ea2462387c9ff088b0d643d540e19f262c2c07043b7945e284c10e870f146d0bd65de8a2d02b63e4c5dd8a37145e0bd450983b713fe087429484451812108c86585210aea03a4387c7650edd11164698add108e24c419d8f490edd0ede7c98a35146e0edc07042f5977a14a40ad82f50c8a4a4217acbbd0a520bd4242925c85eb2ef48248a2d13fe14a40ad8f93177628d454d8113160e166438286bd0e1e1294335864323d2364422287070e1a0bd4037415b946e28bc5188e7b146a056c5158a2f0d4a22445de904909da28b44a789bd131214cc94984fb09fe27fc207870705de36fc06d9265219a27a41c9885918e122465de8a2f1426233c1db80b9111327a441cca290f5f457c444415b946e1d2c2bd8a2f14621a943b5892f1886210473d8a35177a1ebc4f4815b017228a441c929314251ebe5168a31145e28dc2bd874b0d4a1dac4978cc1126234bc2ae87af08463ddc6218bbd129e26f44c48e7513fe233ca3282ef28a2407467386710dd628a44bc87c123a636544484bbd80a63ac25d1c5370e810ede1ae800d00a614dc3d582758a6e4ff41ae8aef09f613fc54f8ad3076e047c158804904e9210e0718c308ff30c0c10e8ac50ff2210c38a8ba29233246451a470f8e1e2a5a279c1f709e643425ddca35162600345c34baf8e2a3fca5b8cea5253a1d343b38727175e140c9858b71153d2ebe38a872708024c2c33580e7246a28b2452c7c9114a15ca2c1cc41169a160c38b8e16975712d416187c897531e145d3c55b14692e963c28a35173f003448c415b94621a944ff853d2622056a5cac2271b412e4ea2493ea970b19c41d281ff21b52e063958b9315312dae1ab852f053913ce38b871b0e3e13ca5b3c81104512d9677685e10bbe07dc26b417d85de31a40be844d0f921ba46b74b638a52132a5adc7850efd2d56a2390068f973dd43e5423189ca08c20fdc00d03f51096276842496a31c7487f44a98b7212a254dc0e3278d18561988614867b1d34a1f4319801a0cf204ec6cb01390c3618a830c862f1b2c65f41619536038e18b80e2810b0584042416782ce0212089c1130109036606c808481b7036c042416d82da021205ec0bd010903060608084817702ec04240e386320212052c0a50109006600c80e282e300640b84017802e05c2291c4350a5e148a5a7c9f513ca3fe44f44b4ba27a29fc55ed3af0ed91a7e344869f148a1a240738ede8d3f40443448a5315e229ec55e89f901ce297c3408a7714e227744d4896f220205cc346873111fe242c2ac8c410f6216248e980f10d3d2af634480e72202194c06f853515790e8e047808b09960e8a543c049150d2d065228747147522de52f857714a51b1e45b86c6967f156c50c4b35800628aa598c00b13e92ca65028cc714b12c5e3c78f6895e3039c3448ad9a0de194a56bce990a391a360e189f882372b5c08d468b8a66194a1d7ce0f14890a5e2bd8a5883cf33c453840e7801a1a2454285c701ce0a5c5788823075e079c53d8b1726750ebe837829683cf003454286890d022c4c88081730cd6079c9cf937d02ea502c4a789bd13121cac48e88ff075e2d3470b9175249a) (ReplayFast.packedGroup 6 0x1c4026884b17be1d241d08305065213f497480cf09e2056445187f7161e0a625fcc00d13290f961f28fb297e705b41c74bd5801a12b45ea810497bb00b40084bd58c7e12b21cfc39f06d92b2e20c92fe8d3b1a745658a6b17aa10749914bd594d629fc2ad8a6117ba171c07385f4959729e434e8bd514fa2b2c396890b0f6224045ef8bdb14fe27844b985670ada15ac1d48b81170a1c643e092190fb621c420480071916035a565ca7f14fa2e04395871515952f5634e8a7914fe19b453585c717aa4c8a5eec62709592f5653f866d14d619ac4c78c11095a0ec24acc42f1e461022188c5bd06221ffa34ecbcb146e1e4453e810f072a2564523872d12022f6c5ef8329018e3c5c535850326164084200840f0cd61a74676811914e5256651b839514fa1cb44808bdf0652033c7e58a3714fa1cb44808bdf1eea317c5ed8a7913c225cc4d68b8512b215943de914122712f2e3c88d4295b71c8c1808ada89eb15a427a90c312b1141e0c78507090a031258bc43f1c6902f639281e1017a13fa47bc1630a9d04962e3812491e705b42a9931d15a123b6a2886b1244921462bd8a5a88df18f423744d58c7a041400180450d2a11be57882ad8b8e0ab2098c131011e3972156c2ad0bed106e2e384ef0d120ab649b85f511da199a082ca11055a29e4082863d09aa0bbc2e3846f0bee07c42fa841b10a20114087941c89ab0414156833f264511be08282ad067e1a24073902514fd0cfe2e3863d1e0a2c5a156cf93020a0ab49914105867e2fcc29988f31f26190c53f8105273e3e4c29183b088d70c54280846f1ee6135435b830d07820042082c3a914d629cc2dc8a1103fa28946b6945f106e10045ce8add020a31ec021842308d523ce5f9853314d60cfc5398a1103fa23cc4639077167923ce5088a6b067e29cc5f98bdd14f207f440d883b226e25fc10e8045144a14cc479839324ea0cbc20c921291e70c547359265209223ca19fc631067e30fc21985cd0e124e7a19fc6310b9a23dc5f989870e4a0cfc0ba804517f60c742199130867f2f5419f91de91ef29fc3c788f71dd22f2a5fbc43306392f2e5e58e6c97e73abc34a939e97db16ac4654be181b613fa5eeca1114f229ac53f88f70cda0ea438c8d888987198c33384c3090d1b6674586d897a70e241e083bf00212f2e34a913c977b012c10541398c7a10745c7813922e12ea607880ed15210ace159835902c236e25d3c08f0116132c7424ba59aee2bf45ad4ba386b62e8a5cfc4c51aed1c2618e87248a2f23f43c28d7716b625ec5fb85170e11004e83080128bf32cc452d8a4f143e17e414d41438a6e062c06d814296c707f4a114523862a39ac2914b53a75e29c2291cd4f20921bec0b6830d0aa6446400890031abd028618a810d1e5a45541a8828d1f4a148c96680a0922b189448a4b1182ea0112585c6b90cc52c1e20285e295a32b4437b8aed8a9e154c260801095a305ac56844b99ee61ada105c41d0c7a14cc237846b0972082a567c6351805142e68a8e951c0e05ac285475195c60cba34ec72706c60d9c396890111fe242c34e8bdf15461ec40068c5f0f5205d46cf81f128aa084c170911b095a09b234ec39512161ec43a8890117be317c0f888ff1546087c1b38d93072a0ca4593890b0f621c9c1b18f5d18ca367ca2a80a702f6048c10982e113de2d3c3a7826d0c6a190499889f10b7248ac23284dd1de9020e036869d0105276e3968a2092331df43bf83c50e6d23de53f8a6b14f21a5c50848cf8b9a4ed2452c18f0719217e354885e912f27bc0698a3a912318cc60148898b9a353a41ccacf0f011636271858d01e2143a3fcc7371f0608ac00847cf8862103c19647378b3e1cda1a5cc8d02260d2c2e786208e1f18bc11a91068e1301fc88347058a524a44070410b998a393a083c5210a3a042c08386048bfb10fc07141718c5a1354384401782e206ac00b4171a81206ac0b845f18f7a1ba40ff85e6815b02b48384555982e1abc88e44f98b1e1dba26cc5db22b50bd6211802e85bf1e1412cd34b112d05fe26082588233173441140e584260df2022c045144e05fc5188f93146a156c515800d05be0394294811881cb0b7c509817f14623e4c51a855b1456003451b8045144e253c4de898901ca13fa08cc1190c5614dc61f84f906f90b7e0bf8a311f2628d42ad8a2b023218ac0228a2705be14a4174906b0e0a08f41be42df823205fc51882f51f2628d42ad82df14550bd62e6811885bf18ac17a41858a6e09320bfc045144e04642aa8a3702fe13642b58559146a28ac2e685fd0d220614509904917aa17c48b9848524ba41645b141858aaa28dc0bf84d90ab228ac0228a270ad628d47aa85fd0eb62bbc36d818505be27fa2fec045144e04642aa8a3702fe13642b58a350ab228ac2e68725092e1b6c13e876301c60e4c509818513fe44b48378a2c830b28dc08c8633068e1b24444417f823205fc0c281830b9a1c941808f9707ad155608c8045144e0034515855b146a1e143ae87610946225a27cc4230426155226cc7670db6011451381190c6214cc39d878f09b227a416f89ff25261b2441c8a1285bf27a40e186db0a660464318824705de012c0188a290b021ebc50984f905be133467085b50dd61d7c45886a31456310c27185cd1a750b7e08c87670a6618c439d878f05be))) (q (q (ReplayFast.packedGroup 6 0x25c04d89e111e2306c4ee87850bca1cf44d88359067e26e47a389c500ea138c5614325864a04ba1d8c55b13b90ab63b787730e3238720fac08500dd01d62bb858111e101ce5f2812c80c301840714071849e038a026c04d13b2014604c80970e5240c4485404f9382014c2ab89c8809b07d4478833f055a27740fa89e10f0a026403a807300e20144026804f1ed2350c3b08949137a0e4c831433f8aae27020fac2ad13ba3e4c123876703ea273419f84d483eb01c4039804f00ea013402881f512760ab44ee8f9313aa1a9485188e9102e091c2eb8d6685c72a544e042ad85c627541d889cd0c7a0ab40f883b911de1ec427ec3a910550ee64ea8099013637bc37642ad85c627541d889cd0c7a01c4039804f00ea013402881f51276091c04c809b1f7e205c47486ed0dd619ac35289e1001a0ab21d8c07100e6013c03a804d00a207d449d8099013607f43368bb921be1bb217dc00d0ca50b8e12383a91056216440b8d67075220ac42c8817079e07c47df42d980a6194a127c40f09f507d612789d505c6277404c8097075207d41ee424f85f6093c7bd89cc849f0b8c4ee82d906fa084c12783a9173a216c415424f83fa026404a824e85f7091c49b81f105c6277416c85cd0132025404b83a905f60f744ec885910ae205c41a8141049e35b419389bd042626e4180861919f618745e98dab15490bf634085d885f71cac59d8fbe85c7091c16c82e3139a02f478b85cd0d1213bc20d8937001a198c35c8790817b3c5c34484ef0b9a1e1420d893705f62ab405e84d485f71a2427785cd083624dc3318aad0d9e0bec42182fc85f7173434485f5088e18720fac2d90b9a026404a885910b6205c69781f485c70b8c4ea85d7048e026404d8d67173a205c42d88e91056414437641f5a14607d412a42e39f26276416c8099012a1cac4838b9d01ca0952165c6630e16024c16582fa85b3189c1238099012e359c5ce885b07b50a662e6843f0c4214749678520840b01dc5b741798b9a4562082c10505320b8c0bc86330e760b643c7417982f20a6408283b114d618fc57885c704090ec608282d905c629e453f866d14e616e41d881790532041427d84010bbe23145ec9491020a05e49498a25053213fc0638a551aca27ea1d8c17905c6041417cc6490d910b8e7c993231f260ec4082829909fe031c27e8a3724ba11f424282f913f6070c082929305c6289217ccf9327fa036c1dc8e2500de0be463644fd853204147c984fd124e27ea27ec523053213fc0638f9314fe0ea43898bdf22a10a662998179820a0b6499140b5890a0c7203bcb911bce1d2424b8b37054600943b8829910960c1497481790f8a236405a88a30a8e01da05ac2a30cf501de59b8b911bce0a8c3a483a1092e0a6401287c5104a1e943fb884b060a0db405a815900ee13f23b8c14b0ee2091c0ba4771966e212c3b8817925d11dc60128b911bce19b43a483a1092e421c14c884b060a1f144029467040113f680284fc8bd716e452543d9934a25ac54843198b8e4eaa0a5cb910e9200343a983a10ca6052c72d8de70cd6212c18285c724de107c20b90bd0985052e00681410532212c5ef8b910e920e84182855b14ba256c2b68de721a6125c2b387c10fb60ca49698ec08283052c1ec8b911bce050418c928f0bd619b472d414b8282052c7464319a04a05061ec814b17be2e441d0800d020a230c3b88319148e26cc0a08a6a9367003408284b1144a2e6c29c89fa8ee300345ef83a1060a1dc2461c00d17be0e8418280530ee33f840a587708283050453c47718a6e27ec27688c3136604121eccbdf0ee20f624d9d29320be28923b8c3a115e2171c02e854383e235ea1ecc55b0a8628641ec87530ca614a429b928120be27ba382cdcb15f9150e3a986530b8e49bc20b882287b32f7c5c88d0902962f7c1d083050c4a2f54194875320ca194a0a5c84b17221d241828e4b0cd613f4974827707b2150c2b385d9029628fc02985b9180e28ea0a5c54317be25fc3b3836713a2212c5c88e4b0a86052c1828fbd0aea4ba40a691190a7a19ac27e827707b217640bc849713660a645ef8bdb0e920e841b387051d4624d43d88fe10a6e132c99881930b72304c45187bd016a3d8a0a5cb911c9619ac42584fd04ee0f642a185d925d21dc42eb8bdf0e920c141b3814b182e3e8a3b8c3d906ce1dc4382c6450e091dc63b387531d424a049498ea3125e21042a18b9110964ba40bc8e4b092e13f418289b305322f7c3a483a1164e2c348dd821f0f7a073c87445d98b9a2c2a2a1c3d90db62e4442592e902f2392c24b830513660a645ef8b270f410f665c8884b25d205e4725849709fa0c144d9829917be1d241d08329004602a43e287bd100a20943f883d90bb22a646bd81cf0a8608022ecca4118b22cc22a1c17906ce091ca058ff9200a215403b86ad169a05642a1877087b32e44725849710964ba40bc830513660a641d0874917be13f419480230f8a20143de80c71b222c340e789cf0402176433689a121d2293a14ccbdf0e920e84182809701320a644e08b0f13b20f6460dc55b11e10f661ec8855169a343c6c88bfd13892c3e5ef83a1060a343c5874c178b72301e2a388a2961f2c3c2ad89c8961f0a644e0853d11e213fc3968909116a3afc2938581138917662ec90b285332e442af8de700e6) (ReplayFast.packedGroup 6 0x4af245cc0331cc922be0268e6e913f013401990cc912300cc026890e849700cc026824a908b00cc026916e908701340198928907b013461e482b80660134691481b809a2dca402c04d006644fa3e6c04d0066315a0a8c033009a05423e5c04d006640ca3e4c03322811f16026803316711f06026924e8f7f00cc78a47bd8066473a3d4c04d006622ba3d3c03316a11e9602689b68f4700cc7da479f80663d5a3cec04d1e551e6602680330f951e5e02680331f5d1e5601989788ee300cc0268eca8e2700cc3d1400980660022385c0330f3d19ee01987988ceb00cc0268f248c6f00cc3ce461180661e5a307c033009a2a3a2d2c033009a1f32297c04d00661f2228bc033009a1e9a03ec033009a01f228ac04d0f49144e02687c480b7013402d44fd809a1f021e7c04d0f7d0ee602687bc876301344bb434780661e5219dc04d15c10bb60268a92855f01147c987a904ea503a14eca1f1296286c02680330b721a943a587c3125e24c44608cc110c6435469793ed1b2a0c247bb8aaa851f1dfc1c881af121909ee1478a3284cb18d42e68b1e84ab173c2e88e58843f0d1c5dd414b802e1482083c04d0066212c1858e4d1d463d748b3918f096a3b2c03e80af104a09ea069c219044a282201bc74511c100ce01989a5165600dc10f407389c6462a01ccbe3005d00de01989a5006e00e44c880d31f86267201cc033134a1ca447f8c41007100de039897c806b18d421c852f020d00ce0198c41029600e44c840338296264401b8035006626141818339108a227c01cc0350072144c8e9858104a900ce019898d0fca034c4ce8035221a05244be40338fca034c4ce8631006600d45d184fc84ab2fe44d6414b81a626742e682ec8257171433a40d387622644069814b006e00e412a85b70b722664578812b0c1e1a8c14e89ad0d4a268431b83cf0e161cf439d8265055d0a763bf877d204e1cda12ac0370066511c469881b025626641dc944711a6211c069814b076226446ed8359043d04ae469884711a22f64095898d043e034c0a583b1132200cc01a8fc9216225f2095c81b01a6052c1d88991006e00cc7a386370c7e2684657898081a726941d8899101a626b40a5872d025625a44c24073806600d40e18072825700dc01a851481a700dc0698985006a0cea069c0d307622644297812b13020d5c14e412b829600dc01980390e5e241c5ce8add04aa1694604860f05c226844cc86a30d0218e438540d392fa00dc0198035007236843968999120e242456e8bd90b4a04ac4d080d30b8e1a04696898c86772cac19d4515920e23fc56e8aa3243a511a0a5c517135a14544d285ff006e00e46d0872b1332240448388ff15ba2a8ca23860f043e16dc351872517be0c54071898902960e5434f8a8915b5169601b8039271d145e28a89a50a2e2cac10f45178ece14543c88039006e26946d089990f1a1a4c396890117be171c28b81751a9e262228bc63b0bee07c46a78c5f131114561d88991006e00cc28b89990a2a26b42d289a1180a234c40d8847214a445c4c08af51309169628a851713323e4c1d88991006e00cc01c8c0911a6206c42390a5222e14b44c084451309145e28b89ad0a2b00343c285151329145e28b8767130216944d0863702ea0114578898b079e24dc2e3866707ea270a2d2c037006600e4352860f11a6206c65745178762264428b898d04ce159c4d4451784ce26a429488f5130a087c181883f07523f8a27ecef912f90ec627e8995076214562ad89a887630ec44d285171f26268427e899509c6141401a80390f0a26b475085150f85145e27e899509c600dc01a80391e2e26642dc8d4487630ec427ec4fd134a00344d68039006a16046d644fd801a26b42c084fd113a310c56e892f0a2e26847c98de91351145e01b80390d4a30b430844fd801a26b42c080350072144a1dcd0a513010ec64ca84e30e5e329c84b4347970e1d3c52f433f878e0e2c0ae926485c70a34142816702ba11ec037422f86aa0d3c1ab919c8137296c7c98a5c80eb01d431986cb0b9a0d1c04a82fa80eb18cc2e686cb012a07cc4488619045e01d410986170846003404d82e314a6297c04b8a2285c7026c31986cb0b9a224430c81f3045e01d4006855b0f6a2efc50c409b8c661b2c2e68095001a27bc2ad89f8812f15dc70640958c2e2e7c5d240758b9a1b2c30b800d0a2e1cdc9608de11b5e194a028c3150b490086026802120f6011a027c04d004200cc559404d80a2276403a809b1392014c04a89dd11e2025c02789c5009a26d441e92931371026e04a83b0812f26c404b809513ba156c02889d9009a26d44e4800d0a6e025404d84451371026e832809513ba0ea44158be724d102663c281d8809f01d402889d9009a26d404c89dd0172013a04cc04d136a01444ec809906b226e4181835d13620ea427e8859106a0ca462c80c71b22270204bc07500a2013c4ec4075812e271419f809513ba1d1403a4097812a277402689b500a2276404b8ae713720c0c27e83a910b220d42b38fe11381025e4ee805113b214a47a04075812e026c03a8e3317f9025604a8097013602644e280750b6a22e43d88b76813301344da80511b92276204ac04d136a01444ec8099012a025c1ae8359136226e418183db10b21fa44208ac7138a02e4171433f809a26d402889d90c66)) (q (ReplayFast.packedGroup 6 0xc3209bc66d05de445204dc10500ae281405e8a570e4e04dc51d822d227a3a9404d834114b21a94846866b1b0e13ec20c927e86833a9444483b6845b015c58881050e4e08b404d8a5f06b602f452b8057140a256c1a08a1886b71c9c116809b14be041405e8a5714b604dc51d8057140a256c29988d50c860d6c94a846b08020ea40fe91e50f950f6629983151cd605e454d9049086a07b408985a901160f044e2422d80ae281405e8a57045a1a5c52f42b38d56183a116c0bd026e28ec52b8727045a28641598d8707b2222452c85b900ae281405e8a5703fa041452c86a50ed624bc27d88c11ba90f662ba8ea11a9e17540f642b3808a015c50282ef017a3a0452b422d80ae041419883d90b9a04dc51d822d10b221544208b4d17fa1dbc524857523d236444de90cb07e6438c022422d80ae281417781371476448c1ea8aff13dd04de082822d084a02f452b83b70e4e026c02b8a19140a256c0fe83d905de2abc1c985cd0ec60acc33582150b5e16b409b43b78e4e026c05e80571432281452b895b0e2a1c640fe82ef155e0e4c1d287630cd6178445e88c717b62d3455187b111ce30548bc817c8567286418184ed06c2080a116c4ed0ca61c9c04d80bd00ae08b452b84ed140a256c15989ef112e0edc57d8a58876f17bc42b912285d30e9c3ca42b3820a015c174835b01422cd2116cea1149213b4082822d0ca62964393809b00ae281405e8a5712b61a942b48891117108b60828a491d4213b43938631029227bc329809b00ae281489188550b9a1eea02bc057051208b408287b51cea27bc02b86331f260edc51d8a19133e29242968dc908721484168851d036609842d484c9256108b63da8e7513de015c31983b714761d9c15988eb04591eee5a68c410ee637ac7b0405794b21ed41db8a3b1cea27bc02b87670f0a23ac8fd822d9492466450c40579cea27bc1db8a3b048e02f452b895b00ae23144638bd9107620f202bc7270f6a026c08283b7147639d44f780bd14ae3e4c123895b0d4a22bc9f6892f045a16b402b47b58ca60ede1db89ef06ba1eea1dbc1d9123e29243da81050f0a297c1db83590f750ede0e18121076e28623dad2930f69247e4ad80b90a5247a46c88a5f0802031c48f8a591246296c3c48105088a229c50c4923817a295c3368ced118e2b2441d892315320ea438c8328923f256c5738a19114e01d408247bb8e4e361c6e347b58f5e286237cccc30ed90ede3da891e817b02f451d87271b0e3faa05ec9c3017a04143c283b68c4b1b6c3c743d994b21a945028a19043a2ca41ec876c84cf17146a740bd84ce02f43b389c30f1e189417ec6811efa24dc17e4625817a1d9c1338a0514be29640ba80451a6e256c50c821d0549099e1338a3b017a0ede2b38a5e84cf18fc05e8a5f0ece44f464f89ef04ce0d645c78a4905570ea478d4267993e02f452f89ef1432256c15586f9149102f63b380bd0273099c09c84d4817b0edc52c8a49017a520431285c513de1ebc50c8161150102f605e83b78ece3e4c393809b0f7628141db8a1909aa223e63c8bbc8f771c9c52487671d423e4c2eb82471392286447a89cd0f7624bc02b47bb93de070c44787e91886361c51d8897174204bc2b28efb0f7527364e48c791431272652487af290227ba05eca590c4a02f24e2c1af18a11c163828d1e93873c5c52f8f69203d05fe3bf817f0cc11c163828caa9383023c04584ca91f73f1c6b08b250c5a1b0c47d49bd9d463d247ae49b981c6044c8aa49b7a41a11324dad14d0b5104e605c8f93041604e402549b38b3e3e0a4d8d3fd153d184e3098a4e84ff4ef413f49ad882e0c720a7c845029d26a62658011271a1e024d2c04520ba2d3a09cc1390415173e2e7915c93431a8c139499d80fa20bc17849999aea17b21a2c0e3068a03121e4ce1911c5067e1e4819e810718a4041499581be06424c8c52f01ee184202ec5c500b9141e7628990877b05ac877838b0a0e0ef24c8c16b0a9e0c740da81b320b205ac1c590ef08fa3454283806e931b1aa46f1498982da154a13dc27b0ffd2616528930f0aee003452e47eb8a921efc2ae84fc8f4f37743d0c7a51815144638e88ff154609ac3d38e190b490cce47f8c41120e2b7419985108b5716ac41f458b820a3a843b7892f1886080c753850f01d2218c00581050fd613543d085b90b151fae1ae87ea93031c2c3fb497d958a0d1a4bcce05147d17ae2f58a4c84971f2c420824a92c718441dc48cd8a5e0ee22c5c20312c629642c58a3f14121d2c10a47a194c60edc50343d9925e1c74466404d809a0f6227ac04d0f4100ce019804d09e925de019804d175117c602685f090bf00cc026885e927701340198b64925301340198baa82fb0134019817c924f01340198b92868301340198340854b00cc02682a48ef70134019877a8df300cc02686f88dd3013437444d7809a00cc26b42b7809a0ada3cdc04d0f35244e02680331fd117be019804d0bdd238e026803311c5243e0198912921b00cc0269120859300cc02682c8914f00cc02688a6873b00cc026839c8557013401982aa842b0134019821480cf01340334231809a08c2228c033009a1142226c0330899102e019840a8a3300cc026851891e300cc63f4479809a11e2477c0331de923860268b54845b0134019822c91b301347a648c3809a) (ReplayFast.packedGroup 6 0x215c473892d226e084c10c829914a616440be413397be4194195412b94460c0c0388537141e29a40958a710b562b12095c537003a1cec0958a7702ea28d49fe8e3906fa3894016823e8257007431240f38d7206ea061c01d267501c6038906f0ca618f4095805280e341bc0618071003a52044404071a0de01c41ac80c3803a05d4050c6530d2a28d2038c07118f227e44c3807b948a194c34a85a3008901c6038853300a63c82038cfeb00a62b62015c881003b003456c800d003a4a3c329401d8056003453b80a10d46030c1988071199e14b41ac929528d228d41e1831502824aac4e98e97003a0a2c8d7843107f6021471688b300f501c6015807101860a3c53b80a10d460bec2999293009651a451a8315255639ac74b84430039030e006868b018601c45388a2314ee028435386a3001a015c4b7868d02660bec181813701e6011410f8c6510b2215c420884b08ca206c48141378d1a27e4511896f116e294c271829b0aba2b0c45086e10f62243a079c68513662b5418e8bfb002203cc8d7413380561d041af80c380e204ca050c071018602844fc81339cea04da079c0bb1b21028e6328bcf1eb9028653b80c301e60484346807114d229c4050802b05f6091c511800d00ae25bc05184231f76232c46888d319822f6c5ec88b50f6223a49f687e702663ddc2ba85790afa21e430780e918ea0f3a099ca23001a015c4b7855d0b6a1e5407790450265028e29681210a3a2c5416885a10e6e03a40518c53008646bc09680450fca2a8c7ae40f3944629a40388a710b72003402b8a53053603cc44c889d11422f6c6978add0fde3ddc665855d02670484534807114e21a349f680210259030e534807114e229dc2dc802b001a030c09988b714a60a3c32985332526351c0258423093e007495a83c3176d0a3e29c925a826700ac0388a6914e229dc2dc800d199e0d64507943305de194c66792950a5a26cc824819f093e07b421184310a36038c1aa821304a22bcc30540c394d201c453885b90056003402b871f09c613745298a45199e14b44d99293252a127ca1984231e7e232c7dd407180e200ac0a48e75001a173436586190c2e10dc219849d012f0b4c0994071851e01c417d803188721e2486592df00621dd4061804a80e327e40068a530ca6173436585330056003402b86190c2e084c2118097144601c4560428f801a3ba4329402b8c9200ac32186310c7a04de5078a2314ee0bbc538821d14d216e44b7943306060d3489b84590d4e20544098b9d26362f6c5ef88c91546216c6718ceb065618346f98c690cde0e9c1f080a711c1028650782ef144629c453485b928660d32015c63114e20284529800d00ae138c01587350c92283c31e8a69026e0e8c6799049048106260ee824082830f0c74a40a180561cd43218a770c62192431e80a10d4651a451a83c3062a3a5473589b881431924507863d14d250cc01587350e66190c53b863114e22edc17785b9014233cc0258213226e2054409881717b6232447485e30c163744375402b92d218c43248141146a0f0c18a802b0efe0a3c26486510cb60a3429d895c828318c45388a53001a015c2718649141e18f4534874f13c504de022821f13c503962d883dc81ab062400b403b8076015c2bb803b24e102de42283dc8127033c06a8962807700ec3a9800d0f1e247c022809311ca02dc3228137028220fc0729116826f00ec3a9800d0f1e02dc322891f008a014c4b8814110ae225c14a40b7923e02dc0224093923e011404980b7801a05d2049c00d00761d4c3c792930962014a01dc575016e00ec5e28ea10126011458d8694812700ec2ba8bc51d4204143a98367026e2394049830b0d464e94496884b1f7904de2ba8bc50b4d024e01d8575178a04143a280b70e4e23941858141012620fc42b892d262a3d746cf918f1782224c11285a5114e1f8444b8b2f1fb1024e1b385cd06fa024c10983431b3e176441f866b1c11039e44b8a0280bb1c4c5b3403b8aea017401d8d1f1d4100ee02e88970c26111c0228923001a041401d931707361d24887813713da1794501405d912e1d4c02e8ea107e20494029405d912e0dca01dc0e7122a0174590803b24a104960738124888f15d44578575112100ee2e38991001a049402984d5088e00ea4c8c5751321248e33586130cda225c4918a4a93233a843be8d350da23972491c12521f5225e2c08577020a003402b489191223a8205bc8971d4215d44918631016d248e750891f8aea22be5fd86fa912f00342ad805691231e043be83c70da226a2428c90111fe1194551882a80c71ca44838ae500c6124c204899110d90a5e14b8850816b49940b290f5016a2b423ddc39303ee0c9a14bc6a5052d1ed67678ea5146d1d5e21d8d0c8c0b358421c85990c0917be38e83070612178c004942a8b5b1a8c605446b94a60fc41b9c55b06e5109696c872a876f07f45b443ab87520cbc86c80c719ca178a1adc3571c610d061d58f9f123902f676c805781360d6c52f87850ec20d0452d8057140a0bbc05e8a5707260edc33581fd22550ede04d835b1ca2297a1adc3b710b2015c502834114b602f452b866d076e23a46b782ef0b660d6c3ab83dc876f0d0452d80bd14ae19b402b90e714090d6e02b8a05017a295c1a0869714b50d067c98a5f01364a3c812422d8312))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c510872b12022f7c12b87871a8625fc509411f93b6010e08f8a25001a286412b811f144a1e1415785330e7e010c0d0835e823f04dc0f98a231f26287c3b3811f143222ec49a87b1126234bc50e86a5008627f40d0880713cd047e09b8a1d03e6288c7c98a1f0d4a076450d82af008627f40d0853309f60d7c84687410cd6047a0f9c1d9055e04dc50e87531ab2010c0d085330c860d7c3a041d9a0de0aba09bc13700860684318835f199d04de02181f30db6076409b8a2304731e1449241d983e607644728a15053a289402189fd0342279c509874d26221dba0ecc043034207620f9c1f30086287c11c8175008a141c50c8a1f1f26095a11cc04303420d7c4c941f383e604dc51186310b9a237c04786cf059a39cc6f68da31c0208e490886690cc610cc4e088f7008104de2b38a150ea6113c09b41f3808606847c98a230ace28540ecc35f130d010e0d089e700860bdc50b81d9143e3e4c511855b00ae003420d85070c6607cc2e68c3f0e120fcc23f41d98342279c17b8a17008618cc36d82ab14460abc09981d90a661e1420d85cd04ca023413084330e11098624f82610c39106e5128a13072f1d34a4342af942a068415789e6816b02d43ad827c8557068417b8a17072e289401b82aa872f01d402142f780860bdc03a8a2485ef0bdc50f817900850bde3b381a113ce010c31986db0d922854157c7d50d2a168c509429d8d2a1f52021c39703420bdc0ec86490a66010c1578a22808741bc50b8a1d1f261e145128043143226bc2ae829c80873e4c29988e503421d7c27f84fb0906031c7b98cf90a9e010c2658c1f0a0e1f945a68b5685570aac4f342f7872e02e41cb852914460684157c44f05a1095e2ad8a2283430bdc0d08735055e04cc17b81a10e6a0abc4a089fd0342286c12b8a230836190c50f41a1855e14dc0d0874084af0bdc39a89fd143607f47c98a1f05de1e1451282af0a6e260c50e86a5211a19ac12b88bb183a015a12bc5b90d4a24bc49888c1102e330469785e304ae303437584010086373a17bc2af0a6e3fdc39d89fd0c863e1450f8a1b0836288c6a182f6883700dc34b42f7855e3e7450e8f8514363fdc4fe8fed14250abe50a82f7055e260a1cbca1505ef014c3ea42af942a1f541ae84a283430bdc22d82af072e0d7429b8f9311fa289450f841b03421a8c3528a1d0b9a186404b8662834314dc1ae89fd11fa286c20d8a1903fa1d8c1c9846f03421d94497446f8a6e0e4c1ae89fd03fa23f45128f8123d2031c200832f23ca20dc4978b9d08dd106e29b89b0872f0d7420d42f78a6e1cec00684ff055e1e3c006835d05ee22aa157c53709fe0d7457789b1072609f406d8bfb1b260abc0928be7072d128e0068695115511be7c98a1f14321d9c45d874b226e084c2e68d5b0c31116e59f8a2288b319144b8444f801a2cfa223cb590e050a1e1438ae8888b28140068a108887089419a419792161ec447f8aa3032e0f5a21bc30312022f7c194890b0f6223fc55191bf18d6322c27e80a71eb50fc65b691d10edd0f6685c85e28737003402f43738da61cda1a6c00d14b251dc1a5c55b14e10bee28180c70d690bde28380df1c4a129467a86bd00de2fa406d42d3a41a46e492542d1820a1d143a983a90ace1114168805313d628544e38c6285a31d4c222810505a200ec3a283a909fe031c3b7892f106a49a44f38f1b142d0b463a986490e761e3c222810501c20a56342831d0c921cec3c7844520de2fec14a93e9022e36bc00886bd05ee0a2c16886492452128c137870d089e116c9ec850085a32fcc37b89b52812147a14ac4b909fd026e04d86648433029c19b41bb86063c420becd9913be1cdc41c411198b61cda061c11101861e0a088c6d50dae4abc00892c5189a17f429240c3833e11041a58524814305643f9860e80f70034237402b8c6e208200ec07b13f239d400e8a7f0056000c050407b805601ea038c167071500ae01581110a52007403885ec805701c4088802a80e3007453f8071253a148c89a409b89060042038c07114a614a400e809b088a030c29183d880e314cc00e8a7f00e229a40be8a7101361b6c088868d088a283c47681bb04323124456421982220074222868d14fe16042da84cd0222012c0be8a71013601c453490fd080250cc59e41bb8b0222f44628b4d116a340c10c417d82fa06ec507417da52605f210cc5b5208a1fb42978df6837704444fc81bb144601c4534899b111228d20ddc33102fb026c3158111003a266429488808137007404d81378f1e3ba2085c10b1eb904ae20485e2813704dc507801d00e229a453f8a71025644f4476809b0b722d4c08889f912de06ec605901d02fa294c6488d9512ee05ba0ddcadd12621b1a0bec01d14fe01c42998111026e283c53b82ef284e012c095913d16a6108c28e85750ed624c469786eb099a398c54d4137803a04ac04d807114d229c42dc8b5314fe14cc9498a2316960c0c90f892f14a621046608c6b16c2302a099c5331b8d04ae00e812b0f1e0762095c01d00e214cc5348a7116a6283c99d812b0a46288a095c5b917da332a088c111003a25c4322878f1fed044600e81111de21e3c088864317450446099812b003a190c088413394460c0c507812b0c5629dc0388a692866007453f853712de0bbc9bb85cd155e1c241d28133102a) (ReplayFast.packedGroup 6 0x286410987a5189a29221fdc05714ba02a45158a5f24ea12244808bdf12b60c9c1fd8acb14750fee151890117be23fc75b83b9118616e40fb83fa81ab297c0548a2b075631f474a80d50f060eac02b8a5d0e5224045ef832705463edc0548a2b14be49d424488ff1882256c2ba83fd149243247ff818309fa230c0fb863687fb02a451583b524ea19ac4ad87370516199490890bf07fa16dc2e38a3b014a1ffc52b856909be1ba4279861081ab015c52e80a914561ca448587b1121222d447f8c41120e2b7469783010e3a1c7c18383090606255450c92ab0aea106439b859f051603544d58243140a489c2d98d6a8833256c524850d048606f43d2406780ae29740548a2b18560a2c03386610b6e494c3c187371491019e02b8a5d015228ac1458dd90e5223fc551895b03ea2ffc3c18a190aea1cdc221806714910fee3cf87fe87570e4c335876314bd0b969368a5a855f016c7b24137826e2982155c1b9086e286209bd02507521d4c02b8a5d015228ac05e890117222f7c54b866b026e295c5c08a5b0d760aac52c85cd0c5a0f2c18b802d11be185c1e38433019a38b41d742ab80ae297481280bd12022e442b6895b0ad6295c869805b110613f443883b91702296c54b890b0f622f7c5ed82e50b720abc5028c010c8e27bc29a83ab03ee17741558a490f9e2f82155c8f105562a2c1f5c3090c6d0abe52b84ed03fa2cf41d584090a4e0aba1d7cdd9063a0e2c1c481670516272a1b4c213154d0d6e29a812685d70fec955828b0e6d0b962ea801b01520b920dcc0a9111228aa077c1b901de04a20cdc09109ee124c20283b90c6e0c2475b4159872a0c0c48088ff17be212c5518eb71eba367c1948d9b06da033c0cd815911461fd426f8636849f3b8c5a44127849e049a172c70914550b8e28b908485bb07f489b40d5862a2f4c06a8390854b0ea415283031da10b6e27388a285af512c261428785ba06d4264801084930c0c8b34137826e30c20fac28b050a0b8c0088477090207d20f9c677079d065607c87a4809f3fcc027401787120e441da801682f70c5416b82db061a0e2406a83548247060c0f940a9817a24045ef8c5f03e201dc52f8305072a0ca448587b111fe2a8c4258bdb024646fc1eb83d51ff228140ce82e70e2a02a42f98a56815306dc0bd8395060a256c0fb8249200a0da40ca80a902b21fd43fb87f10c6e145437484030bbd0926063895b104a208440e85130dd2177c2038403147618dc05380c91eba27bc50c853506b506761ca80bd12161ec41eb830512022f7c194817b237e317c425836b100640aa091c395060a0d9c02b8a5d024629843da8b6d1c9a3a8c5e080a107ae0f548db89290fae02f44808bdf10960ca43cc902b0382070c7f840a1872a0c1442c8857106a212c194836b20560b1c0ce80a902ee0282091ca5b06ce048c2ba82868247296c1ca830506ce0ebc1f58a19017a240447f890b05ca065c5ef8aa30f62317c1948d9f1eba46fc1ea8cbd0492029c09182ea87d7015c52e82cd040a297a1d7c05714ba0c6e39691b312150b96515890100ee297c48587b111fe2a8c5ef839500ae297418286db050e15d417282cd1a92286452c819708862fbc2bf91bf133a0f5217bc82705e10b965158305072a24045ef832912161ec447f8b4d109629843da859307aa0f5c815817b0f7a02a480c42879456015c52e82e50e5a240447f8077169a297c751828714c100d601a8a5885d703fc178882d0fc50b9602b8a5d072a2864396890111fe242c5ef8aa30f62317c6cf83d503e2084c12482e108be2812143c787157e067c02b8a5d0f0e28ac1ca872d12161ec41ea82e10d060a1a166d1d515d2067a157c05714ba295c2dd85e307c2178452484e50a6a27bc397890111fe242c5ef8c410f6217a477d85751d4219ac1578a5b0cda447c52f42af8d764aac62f8a2a855723fc620890715ba2c6421484730fa10a7647f8c41120e34bc7eb84ab1b4a2d0a12dca57001a29aa0f0c31b24d507661d7856726a903760ec86270b8a30440f080dd2201076631385c518221a0420e915d0c9e096a06ec1d901b9096e0f08627083a30bc219829d04b6441a14ec41d0c4e1714608850922ba12dc25041e18c4e171420e8c2f1e5e078465841d98b960faa093c4fb09fe1064383806e823f141c13e831d02da0e4488c828b002102d66a180b5063a23ca01cc535007228744f3812713fa149c50b88e5023e003450c80431442252c2e385d50ba6286c05287291202241c47f890912162f6c56e8c41116a1ec4017858d0b12157421482570386411414e411f91ca003450b89e71432252c08f8901120e23fc484890b17b62b7462088b50f62474c017858d0b121574076842904ae070c82281d914360a7614e876319120e4c05b8a1e853b16e44a5866b0d062c2450f8c6f11c107660ec81f88073049c4fe800d1432010c51086cb0b9a118c31a8a170c2e108c01c4261908a0f6a09bc9ad15b5049e09b8a1b024e094e2e386811a59049e0068a19026e286c50f80431442171c4a58535083a149c4f38a1711ca1cc448388ff12122e7462088b50b1a474c017855d01da07644c785fb143a07c42c484290762094412982e505d6049c0f9c7950b6907663448256826f010c5108137143e1cac48587b10a6a448c4f341a18b9a1c1209bc00d1432)) (q (ReplayFast.packedGroup 6 0x2f7c48488b5026e2984155895b07721b6c16d80350432056c2974035826e298405e88ff18822d3402787170b0a1dcc7eb86af006a292216dc13714c202f447f8b4d05b628642588b6b14b23a8475c42db826e298405e88ff15462d3402787190f5a110c01a8ea085571c6470a41378372297c0548a2b026e0b92124d0451c2a0ee2118c1fd229e0edc19381810dd104de3b380a90372013c435823114ae02f44808bdb17be2e1448587b10e2a256c09b412fa0aa04ba118c767015228ac0dc8a5f009e49b44358a5b0372297c3448231140a06e452f8689017a24045ef804f0e321d8c1c9832703e217ca118c1b914be02f448587b112022f7c0548a2b009e1c644ad891105de1d8c1c9927507ba12240e083b884330f3c92441b980ae29744ad83a90e5a159c2b6856b055629640dc87530ca6013c1d4871900ae2974396890117be0ca406388ff1882241c56e87170e2a2c647af8a4884031a9c78541b9809e1d542b5856d00ae297439689071a5e1d4c89e895b03721a8c35d890514b6064c42286e68373015c52e872d12161ec4611895b0ad615b4100823109fa1f6c10c8567009e0ea438c805714ba1cb44808bdf0652242c3d888ff18822a8c3a9913d170e06f40e1852f01ae0af465e8fff014e29246f98737037108c63a98653009e0ea438c805714ba1cb44808bdf0652031c5c8801f1fde295a10cc56b0ada159c3a98653009e0ea438c805714ba1cb44808bdf0652031c48587b111fe31046d4895b0fae0ee463781c313de035c7c08fff1491080602b93ff14b906e69558a18833b14bc784413b97921f2a077c5d5194103563d2830905b5013e027805714ba035452c80ef0b7202f447f8b4d1c2e50fc5be852f12161ec44808bdb12b60b4c09bd185025f3fcc1dc40ef809e02f447f8b4d0eda013c52b80ef0b0202f447f8b4d1c2e035452c943f16fa16943f0852f104e200448587b1154624045ef819d14561a942e38d4f14320c0c88b8c6b158a46fc11182f104020f6c19581c31fb103be05e88ff169a1dbc02740d5809e02f447f8b4d1c2e242c3d8819d14562ff43b7876d178229242ba80d51432041c4f78d6112b603bc51d4107821a0c5479b8525087e4b7479683551b6a04ec1a281671f8103be0e18c8b07b60e94161879681ab013c05e88ff169a1dbc2ba8bfd14922f0448587b11c2e2a8c4808bdf12b60c0c12491bf0c1e35843ce8a3a815702ac10c40cb8f7a0f4c3f983cf05260c4a059cbc10616041c002877081071c6c2ed8b7480cf124c204404f94c2015c52e895b015228ac09b8a5f00ce29640dc8a190606020c9368a5b01661cac51d88ff0196013c3ff40cb80ae2974395890117be2f6c5c28909116a2f6447f8aa3120e34bc5308a590372286418180a9145616dc38480cb22f203541f9925512d9035652c81b914320c0c02b8a5d12b6140c97f80c707260e9c93280df13de070c0778795168616d425a88e2809f015c52e80a9145606e450c830324da296c4ad80b314761c6c065805714ba1cac4808bdb0bbe10044838d2f0372286418188ff154645e45ef8b85121222d45ec895b0a064bfc0638393074e499406f89ef038604bc077804f0f2a12ac2da40cb8cd617343659457158102ce396890117b62f7c75b8b85019613cc059879f0dd1032e396890117be3adc5ed8b8509e602cc38d84e1121a177a059c4f317be228c2b285bb09b2024c5ba4083826e297c041868914ad020e53080a9145604dc52f806714b206e452b85c50d960c5c0168663051a4be425f80cd1cba020c7144067826e297c02b8a5d015228ac530895b01aa49b452d87291202241c47f890b17be34bc55187b1131a019c1e283c7078646144e58a19094e0c0c6359117237e03a411180b30196228c1188a4925d60c7419f8c3114ad0cfe5ed85df07ca0cfa065c5bf0c02184437284d1077102ce39488ff016603d43ff87950c022d0a033ca6100ae29740548a2b026e297c06a872912022f6c4ad83ab1bb2032c03383a5074e324c344868f0d22295c2dc85df0bc2100419088a307ca0cfc27384e1014a292451d85d30eae2b544e58503051626fc1c6433f8b7217840fb85df0c22124c1dc40678196015c52e80a9145649b452d8729120e34bc4c6890b0f6223fc620895b00ce1c7c18383090606286495582eb0aea29242868f8b0f49019e065805714ba1ca44808bdb1f6e0cfc1d78a3b019e210c52b868900cd0ebe02b8a5d206e4bfc52b840119d90cfe0b992648197015c52e80a9145649b452d8729120e34bc4c68add12b61a8c36889050dca1b9c1d78193067e1344267884507be183c1808315074e3edc50c80cb1bba19ea1d5ca6100ae29740548a2b026e297c9368a5b01aa1ca44838d2f12161ec44ad927509120eac35189050dca1b9c0c984cf230a21121d5c05714ba02a45158e95076a0e4c394890b0f6224045ed83ab0b6e171c2e98a57014a177c20083fb1476140c06d8c8b13dd0fee2b48842875702a45159283156d035609b8a5f015228ac53082e500ae29740548a2b12b61ca447f890b15461ec41d580d5078a0f1c1e18c8b230a0f541eb920d1396286417381bd094e0c0c635860f0f2e3edc0538db281ab0eac02b8a5d0e52242c3d8890715ba297c4ad8c7d01aa1a8c482819307f60c0438e830706120c0c4aa86090c0e) (ReplayFast.packedGroup 6 0x5c02f87631a860e4c3c281050e961dbc2fc89350f62021c1ea82ef1e95021e1238035013e010c10181050e961dbc4978c431082143c07c80fb0e4e224c49a87b1106a0c0c675859b222e021c0e98cbd0591017e02886950aea3a846bb878500be1e02043c5ff006a041408f874b08ca3b2200cc0191a85017e368820c80332fec55c8a9f029e05cc344866b1f26014434a8035002e1e14082874b03920c0418e80190112023c04381870876163c0c2876f0a5a24bc290884101d2017c0b4401983920c741ef830100a21a5401a8785020a1d2c00b8a9f02e61a2455c866b1f261a8c328808d136a006477e937102f6045c2c784230ed624bc6608b8300be426451e4019802e014434a8f930f0a072418e83df011a19443518301006a04143a58bfb15722a7c0a7811f0eda1b3c49780d1188605741c681a7032200640f484231c26027a0f4c6311cea44c2046c301011a132426386cd022e047a0e4cbfb15722a7c392814f8e46053a044ca9f02e61a243358bfb00a2022414580d103261c240c3c7851f261a5400b80870e4a0c040bd843f030905ee01a81050af600d43a580430ede24bc49888c1108234bc5c1805f12a628f451f844327da05ec3ca86e480bf00d43a584dd10c62a7402f408787be041401a8043010e0c0c08f4087830a108c043411f9d42080c01a81050e96010c2c5876f125e1fa44208c4300be4dbc75383350a1e3f5419d408980a21a5401a8785020a1d2c00b8a9f15722fec7c9849d136a19a423883f90e4a02241c6814d26fe080c750854910c23b22044c3010d2a00d4082874b002e010c1c1811f0116069c04481910032162c0c2d1930c2d047e1808035020a1d2c021807f0c42045c2c581c90032064208bc51d0a4a14c4629405197f6047c08b8050823f0144207850309f6061c0c240b5801a156c09b405197f607a405a8017052a39ac02886510c9e0e3415c8ab9023e104c20b806f0d42083c0c78b010d7e1bc437986ef09fe091439e845320cd047e28184fb031e0612028c0b503d20a547358051023e140c209828f00dd047e05a81e9052a01441268537023e0a145cb806e823f174c33383f509f5014605a8bfb0422063c08f876300a1084605a81e9052a08441fa8502842302d40f482950ba62fec3338211006a39ac1bd876303d90a5618e8cdf0e110a3e391831d07ea4eea0a5c28507120e34391831d27762ab41fc814a83d302d474a81e9050a14cc093427f8d6e0312103c4e3040e143a108c28b050a141c94d8011098244644c483871cd507a605a8e951ea607a473580bb072107a67a980b50e460c7433483f509f614dc1268f73114902d605a83831cd62fec08bc0bb1ea503ae72e8502816b2fec05a8017022e39ac2e9838101d636bc0f4866907f21204865820d0b5103ae08b8e6b06ea02d401a82111efe3a8413f8f7f020a005c3a5876f125e210441a8e6b06020f7c0219265206e03aa13fc1a7031614dc0e440eb82e606444ca80c71c822c9c19b85590652069419582a109fa18dc07c80eb13d908361e383c501a1045e05a831d0e12045c32f838f041a08441c987090b9a00d400b80431f263dfc93a810509361d2c9a48503125e031c41a9266841b0c7438481170cbe0e3c1089275093647a208bc0b5022e3dfc0284117841a1c2418e8017022e084413f801103624a243838a9f24ca0ddc332427f85aa1bdc55c8664842302d4028420d8e12173405a801703d20f1c9b88f9300a3014400e41e9920a46c205acbfb001a005c08b854f0aa6121438481e90b9a2fec05a8507001a005c2658529052a0d7c46a40178a46005a0f6c55b003907a629b8be082df1fc41dc401780a200740b78d37002e0c547c992930a66083409383b30d220a1415d827f05fd05be18a8aeb002e4a4c0b78051003a07845588dc3042107862ea81e082df0c540f4872480a3156c01a4017911a1a540b78f9300a200d469b83131112005c14782e516b604142cb855712a628fc51c81ed125e1f0a172c0510d2a3e4c01a83c3020a3a843a5876f125e1fa402f936f05ca2e0a0bdc6a51705005e34a817b062a005c392417b877e05ea00bc64d00a20c4c147816f0d461a5482488891f2600d41208017078604147508773126a1ec43b183930aae391a00bc31506aa1a5418a80170cb61c9204ac5cd0d960252043c087013d0c4e18a8ac10d2a05bc02880351a9e350c3c28735020a0d440748997013d0b962ab81ed940228f40fe889e82df14b416d86951a9e2fec2e981ed02262a6c21a816f01160f040b38c5082df03441e685a8829f174c32a8085071d01464468f7f00a21a54078c55700690146028888d0d2a04141ac8dc9138e3e4c5208a3f0d4a00d43a5876b126a1ec449988b5126234bc4978c4312a628e473a858902de27ac07881c30aba41140a742db8c622bd41fb41b9860a054c431884e817b008c012832e815301145194057820a29f2027c5af0a9100d609b81b914be015c01a8a570d124c2c0548a2b006a295c0dc8a5f0b8e013c0d19274809f00d452b81b9206e297a01ac0570372297c09b80a914562f2c02787190372297c05e890117be45ac0548a2b0d0600d4244927e806b1b6c02b8a5d009e06e405e890117be24241558bd90e2a256c46c805b229e22a450282db006a27ba16dc83d0ae500d602780bd1202))) (q (q (ReplayFast.packedGroup 6 0x28e45f587df1d6e4fea043c00b00a6005c04f80951cea268a029c0a30096010c00b8045072a20d46bd81f71082364c19480ab066a02f404f82470016225c0c28e4f125a24d43d8918500a602e427688ef09ca16ec76d40538096010c00b804501c20e5472789350f620f541708c65036e20d46bd88411b260cd444b82131eba03a40f88329018e1d9c04f800b06ba051413685370c66014c04340a38146012c021809f0016292c3d78e7513e1028e00b80450146034475180b7125d03460058767013e005c75081251cea36c205bc04b0086005c6c98841066a084c41a80a3008a0e5404f800b012a3a8c4d18935016e1ec48a340a38096010c00b8045072a027c123800b1b26025439388971c9e042c497892d126a224c07d80f9199220d442587b1042632f41b583d503aa0b8405b80b9024a00d42718c43014502e672789350f620e5465e892f1886042c07c80fb0292136c05140b78c7e005c022835d0a8609b204ac017008a1c9c3a7874d0129027e04f8168814711e4164409f801a04dc0f6800b009608e404f80e10016005c022804b001a17e40688a08813f003409b81ed0096010c2ff8017008a003409b874f01c2002c2fc809f09da364c3c29477027a1d844d48393032625ec351892b1406039c503894709c62f342dc80a31146214c07c88cb0446034c3d0409f816e05a404f839a816f083c05a8168813f005c0228169001a04dc3a7800b0ece115c2ff809f28ee155c4d3409f822205a203dc0a10b5e3192018c0a11c99002e00b804b1b260384022807b013e02dc01880b9171a2e241af800b01e2298c5b18a0881e3012c02180b70a5a01ec04f80b9171a0d7c3fc808b03160af4070800b02422e247a38017008a13b400681370e9e364c1ca892b128e281c2dc80a301d222fc21184550862360c0a180c703960ca441b883115ba21243ff8c0b06da1a9c33a40a38b720e543a78c6b014620fc0e08bdf1146119427588ee8173047c03d403180623ba205bc09f00f6003409b855b003a1e147d58b89001a04dc2ad801d0f0a1d74335804b0086005c022874f1b260384a18839b072a24ac4a38a01140e26ec2dc90a70392228c4298405109a23a441f88cb0952206a04fc07b001a04dc3b388eb03d901ee00b804502ea01ec07082f880f7005c022817510d2027c029807b03b204e4992409f8096005c0228043020a1d346c985cd06c101ee0708017283e012c08280450e9a364c02980350af62d5c49a87b1266203f435285b909ba3952025c04b09da01ec0f44095806a003402b407b809613b403d8f0701e101ee04a807b006a173408c8e3d087e368c08a8b7e80f7155c025c09500f6012c16d8a3e809701ec04a809f022e038400b80452662216442b883500ee007405c804b04163e8a04fc0950a5217345608823087e0a641a4852080f7025403d8529013e007405b8359016a1eaa05bc09f0bfe02dc00b801d01c202d499c4117812a11245d140b781c2025429488f5111d027e04a80b902d2045c04a407b812a005c2968b992726045c0708017003a01ec08e4095802e011405b809500a600d4101874f013e084463c8e75134d027e05b8017008a02540298035013e04142ab8148813f02dc04a80530376027c2e488f8813f02dc04a8053006a027c00b8045072a02dc04a8053006a1d3c101830501c2225c1088a4112a628fc4f58979147a070c0cc87210ffa218c41d87b115922b74458832912aa4fb40914211816e02540f441bb80a600d42ab8053006a03842cb8a3913d6280403d81ba841f007400b82df02d1025604a8035001a0a240b4414994720e5c4f540958a7a18c400b8045016e1c9c0a485570ca6027c4f58395030a02520d0c00d0aae04da0c2c74d1e3502de94980b71de205a408fc00d023e04da05bc1a1112e06140708017008a0c141ca8211001a04dc107874f09c641bc4a38a0913ca282c50381c3033216e44328863196a157445a88590856411405b421181c2005c02281051d463c644d2420f834206140708017008a003409b874f09c641bc10781bb14da278c532420f93e6278c4f841bb89c6005c0228395112e070c793819917e2157442c885d102e20d462188b51f46162401790450852143c0768913076244da0d0c0e1002e01144f68a03149e0e54793885920de20d44bf8a4a830b05a40068137023e3ba2070c20f0c5603843c481a081c3005c0228175020a3e4c00e8567002e01143a480e100ee215c49680fd20ba3a8c5fe857500763fd429881ba81c34a4c08280171f2600740708184841f3e4c00e820f0422041410b8459030a14a416841858076005c0c28044842f05a4108d28f041f3e4c16c420d801a04da0f4c05301e1072642088630b72320a0d3c55712f1061e2ac87ea822302d400e4095812a015a061c11101850616751817b80ee24b20b4c0171621047e3c281ec822f1e144b440d1869a51b400b8ff90089023618188ee8063085c01840898b9a0a2c01680411da9017e26b860e80a305a48c280ab1916035c00cd0ed01fd005e00b80511119005e02f850500323e4c0288695006a005c02187631a860e4c1da92750f0a1224082874b01121dbc3b686a3052e1734392837b2421022649a87b1125e210441a855d0aae254c0b48303237e2c141948f8b079e1f7c7ec405f80323e4c0288695006a) (ReplayFast.packedGroup 6 0xf141e38011094e174c391803712de1c5c06280c722ee294c9d680fb01b614bc2d2819b1681027e00a913d013e1e0a051c0350e8e25bc38c8335066e088c11280fb032a00ba04fc00b002a012c330821f0cc60a2c89e83c7002211dc24082d7006a1d1c9558a2314f612fc1c0803703ea1c640438a53013623fc5518337158e03a44fc80d90189026e00580350e8e1172043c7190a4a03a468b405f802a012c2e3821f0cc62f1c00a913d0f06005410f804b0b8e198c1458661227a130439b84cb1cba0f1c2fd85f5013218ec49b404b8016005489e804b0d02087c0438015006a1d1c529913d043e012c340869f013600dc5d3800b006a1d1c53d872b11fe310417a92f88097005410f913d0096017c04dc3c30131017e00a80350e8e19ac0258a2300be44f404cc00b1f31025600593f280bf002c00a80350e8e29ec3598a69006e087c89e91350e321c541e283c70022129c3958c8f00ea241c47f81cd1a5e2a8c8bc8337012a294c07d805f00fa238c408909b04510256005821f227a021e3c9891880bf002c38c8a7b17de283c39588ff15460cdc0748715191e242c3d891b9120e34bc4808bdb0bbe25bc563882b01f627e41ef8405080629143e280db06fe0e9c8a5404b8016005401a87470cd629ec10f913d0e2a012c198831507864aac03f803f13a6010c394835711fe0d3c62080e900bd01fe005907d14f5012e0058015006a1d1c53d913d1446012c2e6807f141e01148e0407f8016005401a87470cd629ec38a824720f9012e00a80350e8e012c534405fa3a6294a025c00b002a00d43a38a7b14e2288c71281730cd600dc4b7821f227a1c6438a804b0e5601d4480890711fe242c112822317b62b745518c410f6217842ef8337237203a403f83c5078e0044253808714a603ec07c805e810f05cc4b792eb063a029404280c5121a1c1c522407f802a087c89e807f02fa1e0c3808e030e6d01fe01a874714a622dc77d896f0e2e1c545298b19067501d638c8aa68097002c00a80350e8e288c53d80458e320da201bc00b002a00d43a3821f227a05045118a7b1606006c14685d5093a12fc0778719006e1a7c1b4896c806f002c00a821f006a1d1c53d866b0e321c54534872b120223fc5ed8aa30bc20cd40f8821303c100560068b13006e05ac00a831d02da0a342ea80450cd23704077865709063e941e8404580160034589803702d61af402287450d39011601b800d162600540b6831d02d605940228a8500e9011601b800d162605ac35e8045002a05b42ea831d02ca14f402580750cd6193c2a692cd0992142c36c8a7103e2492a03ac5d5151a471c037801115f23a2a022c00b00ae1d1453d40158016003400a8b13006e059413e8e250d39005629e800d162600dc022804b090a174c00d816b02ca1c543a286fb04fa19ac71286b300a624044838bdb15ba177c20083ff1cfa108c00a8c0d05163b54538405380161172025ca690e8a096a01bcbb3001a2c4c18e8ad1001a2c4c02580530e8a015c1c9807f00ea00dc6ae808680ff0034589804b00a638b418e86fb223201fc1868011036a06cc1de407f801600343a2831d006e01fc037818f018a03a4635884712164e0a03fc00b006e4464006874500ae0c7429e8719050a43bc15882b50572198c801807f0b9a12b45398bef088a4864136826f018e0d8c09a80c480a7012c0068b13063a014c1868075012a03140c786b711660ddc1e0809a812b0034589804b00ea0c3401e8aec80eb2c0c68a84831f49014e0058a7b0726288c0298075122e021e0068b131a2a17549a98bc30a9d01d60058a7b001a2c4c18e80c501d23462029c00b14f60e4c38c905680970034589831d009619741c882870a9d012e2a8800d16262aec4c4404582d6059424285d3150a326c689806f08ea004201fc28b077e00fa021c00b14f61b6c4fc8a5312de003409b84e30d1a22dc39688ff1212242c2ae8559188222d43d8858d0a1e369c01785b501da108c0218a71085208642698c6f110a14bc30885c1044209e418387c680871b04387403b8016156c53d40318e5a015a00ec00b0d39005e18590f91eb9002e021800b024200ea005c0430016005c02287270062015c1ca809f13da36c4645885700ee026400e40438096010c00b8045072a014c41a80bd10821c9c0188057001a04dc6c988970e22138c6cf8075010e27cc1118478810f01d400b80450096010c02988411b3e1c9c0188057001a04dc271809f1b2602541ae808710c6180c099839a810f225c44d40758e4e00c402b8075013d014e393803100ae027c03a87270062015c00b8045072a003409b80e10016012c2fc855b003a1e1409e89a912f61a8c021885920ba00ec27183d505ce0254426902b02aa3e346c9947700a627c44a193310b72228c46587a680a71c9c0188057002e011400681370016012c2ad801d28ee1e1409e89a912f61a8c021885920ba00ec2718897013e364c04a8ff70736069c6a388a3040e10ac449879a8077002c4f68e75013d00c600b8045013e002c070809500622164497905d26922ff44f6835d130500c60258043002e01141ca800b012a014c043857b0b0a00ec4f68c8b160a00c201dc00b013e021c01d801d0ece3a842c385850af6014c0258043002e01144208d93072a20d419480ab1eba048413a87711fb2)) (q (ReplayFast.packedGroup 6 0x1cc0be87010d76389407080870cd63aac01e85b70e4617542e985cd0caa053c042839124524fa422f907c80e7021c7128eab002a003409b80730e4617542e985cd0caa02141c883c30f16156c253872d12de294c5118a7106062142039c0871c4a05cc3358eab007a0054006813700e6039c2ad896f14d2294c5118a7115ca138c2dc87290666492c545890b0852074418787b10c22124c16983b881cf01cc00681370ab63aac33580870d764aac0a083a301ce341c37f86fd007a29a45388ae50b72100403f84690092010a073c3c3062a005410484c506aa0d3c008824106ae389c8a9804280e7021c75586bb001a04dc5d380e70c2e108c039878b0f0615d45f18e11250901ce35d800d174e039c0208b030c2e108c0438e251d5604dc21e831d010a194c9408707018a03a403940e78d7618bc37e8d070efa1b7c3bf81b509822c0c30d408780163aac043408981122cb400840e1a5560bac116873681b70d2c06d8e5b14d1036e00a85b915160c0c12b40d3802a29c451181e314d103462dd85bd08a102e648085ff060621442f588a2807b02e401e828b0d761a042e3866101a20f1c00884810e11034605c803d0d761a0407785c70cc207d4068898b0bf618ec92c40d18d761a042e38661001a397426092b48173171c35d86810cc200f400686390bee04c44c5409f8016021e0068036807b1a0418c40379d3629ea00ac00b0e2a005401a913d043e1d1c53d80370d46241436583c714e200f418a80d108420d52025c109045d00f60058087002a00d43a3803d227a00dc365821f120a0f1c02f804b14d21a7c53d86d10e2e027c2008e5d082e10549dd8b4100de4db40ae89f90e5e07144808b5d09ee031c0c8409f8016021c00a80350e8e29ec511803d227a00dc365821f120a0f1c02f804b14d21a7c53880d30bf6005401a8747227a00dc3658a710d46027c507826b0171027e0f8809e81a724141e3805f0da61a8c38a872b120e2b74303842307fe4ab432e81ab0719027e0058015006a1d1c53d872f002a00d43a38a53227a00dc365821f120a0f1c02f804b14d21a7c53881930d4625bc38c8901120e2f7c56e832b013e033c0fc8a44810f002c00a821f006a1d1c5118393227a00dc369803d00361b2c1228905078e017c0258a6914e229ec35d86a30e2a35048a48975141e07c432082f2807b005489e8037043e24141e3831d010e345401e827e813f1c5430486071bba08943d2403d802a087c89e8037120a0f1c0438d1500be040c72c803d0235021e00a821f063a44f401b89050356059c0058015227a00dc368821f006a1d1c3658905078e017c0258a690d3e119c72e8dd9072629ec2fd81f103ba0d548b6405f8baa174c0b382948097002c00a80350e8e44f401b86cb14e229ec10f8905078e1a8c38a804b00be0c540438a2280bf005410f913d006e24141e38dd900e2027c02f4071863a01c202fc389050a197402f404b8016012c00a913d006e1b2c01a874714e229ec10f8905078e1a8c38a80879a420a4400a80350e8e44f401b86cb14e20dcc5298429010d03460058015227a00dc10f8905078e06cc148404b802a00d43a3821f14460c54025409f802a44f401b80350e8e1b2c2eb86a308463eec56e890700a5026e0f287a6810f002c00a80350e8e294c89e80370d9629c453d86a312de1c5c38a85750e52351c5a488ff08560cec3d9404b802a00d43a3913d006e1b2c538821f120a0f1c511804b0016005489e80350e8e288c1c980370d9629c453d86bb0d6624140c986a312de1c5c38a8109022a27e4529809b1692240448388ff12162f6c56e8c410f622c644aa852f00fa20447ca8f13044e06fc3748d5680bf005489e8037043e24141e3838b02ba01bc20683fe8097002c351824f14f500de0058015006a1d1c53d8729001624045ef8087002a44f410f804b013e174c331828b0e6e198426084cb078e0fe401a874700be29a401b871902fe0344538861712da034c71383930f2618bca19832681a70c5411f862f01310346043804b002a44f410f809f0ba6198c145873702fe15d438b80350e8e294c47f8c410a1e00bc551890715ba240433084c109960f1c0c9853b04ee0f7c02f8a69006e25bc38c87150bfe2c640688a2301f20cec49f8e190f4a07dc0ed40d180160c541aa822f0f26010c120409f8016027c0438575002a00d43a3803714f6087c89e8717063a46bc39b8a530e5223fc620850f01a203a451180c507861ada068c0350e8e294c10f831d0e2e143c65180e913f2031406d86528173005404d409f810e00540258037043e44f405185d30176027c2cf87370516199405bc0eb0ca5027e0058015006a1d1c53d821f006e012c05185d3010e294c04f85750e2e32a2051c66303ea198204fc087035e132c0058037002a087c18e80e9006a1d1c5298087009629ec89e808f094e130425d83170cca29c41c2877f0e52028c04f8a228147002c1a783550482098c12f870d0f25027e01a874711fe31040178429154625bc38c882a810f002c00a80350e8e012c53d821f227a4aac511809f0b9a1e0c53883c5078e004439588ff1546310405b83850cca12fc04380a314a502de0058015006a1d1c89e821f2556288c04f878314f61c6402f8a690b9a29c439588ff15460cdc074890117be2d7403a82250446) (ReplayFast.packedGroup 6 0x96e0e2887d1061095e2e9847b0cc1093e0a4803502db05b40b586bc849b02746a1418f831e09160df89b124fd08fe27f818f9ee608fc0c783b319aa049a11fd2650d8a01a4093423993d20a6c5144237968a179a10fc761043e1d8a119c2ed1b4108be2bb857b14a908b65358ae514e50896021806d09c6041425e42218a3e34ac28e421f8d36027208ec11d0021085e2fd81f10ea1084605580d6841f15f4307420b92161ec48c284368413168439b89b30a4e3a7c1b993d7024d081e20785ce819b16dc066866282db05941018e8702d9080e0a785d30cc107d635882250df107b635682b283cf173436681e68323064433041e98cc238ec0c8c14900dd03660b286c5032203640a7803483cf059c33041e382ca05ba0b8c14902e107860b2803483bb05b40b741db8aea05ba0ecc41d011601040fc85fb016207c44a241d58ec62b4c28141d18b9636720e6c55902a1072e1c983a90ec6021a0b4ce171782183a026c09f0c1e01341e781f71fb905760b4815d002107262d1897f00860444058410982121dba0e2d267011d06fe29a8bd0837717449da41b3838206f4466401b812e08fc331866900361a3c260817c833715640cd41b18b661baa097c6a90d4e217c297886f00ce33b433886dd025d06be216887710f619ec7cd8516833f08344d990bf0a4e067c09387830d221cdc74f828102fa174c33141ab8aba1ba2007c787059a003c39b41a78bea17ec320893683371574422419981f614420cac6e709221baa0c5c23308d906160b38170828b16040a24001860e0002051c0ef014505fe29e85a882fb14f424340358aa600d20b8c54d006905be2a7803482db05b401a416382c600d20afc15f006905960b2803482d705ac01a41698b3200d20b3c483006905762ca8034829f121401a414988fa00d20a3c753002a2a62068c71d01a1051635288b88003000415b41438e3a25f209ed1c3127500f601e80a8827303ec0ca41378c0a3cc209ac729009104ce31d859c8127008c049413187c22562092c7d312ed048e3a584f8823f009c486411d8ba61d5a08dc6c302e104461ab8110822f309c04f4029801a00a2088c10d046a4a7c1a9872301c610fc96b82870a4902be6c980a9011e1d34751839508963324496893510961ec4070836b230a0f54057829303aa0afa085c01514ee079c0434109872a4f72005c00b088d041600589848207002c13d404d80160132014c00b005103f6005823681e3002c14840ed801619f2075c00b2689039e005935681c3002c9ba40db80164df2040c00b0101034e0058c98819b002c62a40b780160d92058c00b1419027e005896a813b002c3c8408f80162882045c00b14e90226005878c810f002c53d407180161e4a036c00b14a101260058a428087002c4fb4041801629ba01fc00b14cd00f65178da1145900de00592ba801b0034755865300e200fc0208eab007a1aec0068137006e174c7d3866107f2027c2ad800d250204dc36d896f14e201b40218647065900de005803f00e23aac01e800d026e1b6c1a58049006e1cb44808bdb1842003409b9281016a01b2024c00d1d5600fc0248089016a010c5294049801600347558037001a04dc01e8eab00e200fc39688ff18824a0427191d301b6012429a80e901c60d5c0a34043801a04dc27188b7008627e43949157144501b639488ff1882138c48587b112022f6c00a8a69141e15742ac802f23a616e42148a8b01621ea490688d8807f01b401f808700e23aac01e800d026e1b6c05a801512de29a45388a230b720c0c395890112162f6c5ef88a308ca1ec4922808b074e039c2ac88d8811713ac26e830307ae07040e188ee80db021c0388eab007a00540068137016a25bc51a8a6914e20c141ca85b91f6e1cac480890b17be212c45184650f62317c26e84eb03ee18443eb836d07ae070c855403f80da1aec955803f0e6d01b60208eab0d760034036808f01164f5c04e828b0cc6199439185d3235e02ec05b4073801601ca04ec00b001a04dc01e8eab0ab601ce0398a7a80db1aec39b8783013a10d400881b116f61aec39b8783013a10d400881b10082003406980cd00da12644b240d38d761e0c3c580410cca435c15388330e1902767558737001a14742938652810b05bc0ab40718082021401686bb01de0c5c2e68eab001a0f2c3168e7f013a10cc3c580cd1c5a01c2042c041062e1aec2e686631d5600f400680d3068601b40668c3f0c5e021404f40d380161734755803d001a470401b8085801a04dc2ad8073946a29a477b8a0e808300343438073010a096437e804106fa0d0c58040858016003409b803d1d5601cc04280370ab6005451a8a6914a629c427185b9245502260058036810b002c0398e251d5600f40068085011200dc0908173001a04dc070855b12de28d45348a2301d6034c39484ed09d613a4480830b17be0e5447740eb946a291426e80d281c30034086872501c6194c29580df1d39022600580730cd63aac05a8a7b146a1cb4480890b17221ec46f393be810b3894755800d0baa174c0428eab001a3d7c32940858e0e194a039c00d026e156c039817d0dfa1aec71280e115aa021c0b9866b1d5600f40068a6914460214075808914e103ae4b78015001a04dc073c72b12022f6c2dc85e1060607dc0ff88a30f7e156427e40858016)))) (q (q (q (ReplayFast.packedGroup 6 0x3a4042808f062a0f0c1d1904906aa0d3c12083570086070c097408589c622642c4809f0f35017e009926d004201b400d803f008216e4082808b013e08345ed8bdf010a023c18a83c3209239ac71080a506b6010c02f81a503ee0f62042c067041a02140df8042810b138c6944067841a138c936808b013e0c0418183070612023c1e190491c420d6c02181c300be22f446288c717b6310445a87b111ce14347548589025210a44c6812480bf070c2dc84e309da4fb402f8429005e351c44e88a118861aa456e87b111623024094855d208a338c1e78e2e80bf184433d805f1162310c6608ea90b1a03a442f8e6106a9017e43680670aba41142f84021802649b4106872d1202241c47f890912162f6c5ef8d2f154622d43d8805f0042255c5258a4f170a006c52685eb010a1c6406f8a17062a0f0c8248e2106b627b40e185b50492133c40488750252453c6478ced131a07dc32c8b94825319ac1f340df92ae110c01c81bf13d902169368a4f0e5a24045ef8bdb170a255c10684ed014e285c18a83c3209238841ad89ed0aba156427e87e110e2037c4518465010a1efa080c1f7168d037e0e1872d12122f64480886109da1c7c06f840107c6140c2a480c7020204a206fc72d12161ec448488b512022f6c5a385df0642090a053c72d12022f7c5ed8b8510c20c0c45184650ab215742a2854709fa061c438808583ee019c5a340398606070c2ae85b5231a1e5200dc01b17ee2b02010c0130e5a242c3d888ff188224045ef820d23a603a406f80850e322c9c053802114c6162401c8a1b062a0f0c1aa83a320920d3c120835713e22a84097c58d03360f6a01cc29b037e27c2010c013014e1cb44808bdf010a1c64593871501be017c10688ff1882474c07484e30a1a13b401c831507860d541d19049069e084c120824706ae00845a480b98e5a23fc620850d0852242c3d88909116a24045ed812f037a30a2010c4e30e5a242c3d88909116a2f6447f8c4112022f7c5ed89f30aba2e140e1858d0ab2369c422813100420f741928b468073004c053872d010a037c47f8c41041a017c05c872d11fe3104009820d09c61434214858912022f7c38c8b270e2a474c48488b517b22a8c4838add17b613b42ae8b85013600e47a18f3f03ee018c33786e9004218447ff8245183d02e62718160810b037c009805f041a1cb447f8c4123a603a4271850d120e2b744808bdb014e30840428a630b1210a405c831507861c941aa90491c4216dc109835b114618244f883070d52049205cc8ff1882162427180b91435021600980a70e5a24045ed8c2101be017c10688ff1882474c271850d10c22f7c1b384ed21a2057c18a83c3209239ac71080a506b602140c7c5890852018c30881aa810b138c28684af13e615745c285490b1a1564042415f841a138c0af88a30b72058650e81bf27c9057e1818039031e13fa053c72d11fe3104009820d09c6017c053850c81bf1cb447f8c4100260834271805f0a1a108c4808bdf24da259c532855d01be1c648b5801b14da162411f81bf13e9037e9368a6512ce0834271850d17b613b486880a714da16e42148a8b061218442ac83b903fe17ba053c42300372e9c10680a711121b2c2e6896d18ba006a02fc01324da08342ba86130aee15f42bc85411496255c10680a7149a17ac05d8a17062a0f0c955872500be241205dc72d120e2b74480830308ca2a2c27581af0465029e5608de1063a081c240878a813746a407c812f013500c62ac80d08027029c009810f146e0e54018890117be0ca4063890b0f6213fc29a905d13f5004e05384ed01be00fc054874d02c2141405d857b0ede24bc49a88350f6225fc82e80b100862dac00940bb82c2149c06f80a701521d3427f80c7017615d43b7892f106a349205dd001081e149c27f90bf02de053499b80bb137e057c5f585d5050624f20b0c0df014e02a41ca874d060a00fc04f84ed020a01b40ba8ea31e3624bc4968043106a212c070814d0352487c2ae81550b7216ec020808d011e058456041a98a6a02a41ca803502de13fc0b384cb0a76031c0d48a870389037e5b6921701be149c05384ff018e072c38c8b710d061d8c1c98fb68397481c06f852709fe029c0b7933704563dca06fc72d11fe2d3490b872d121222d447f8c411202212c5ef80a709da1d4c06f936703961c5c38c8b710e9a1a0c5148a2d0ec6143c155916b072603a412f8da9065206dc0e18dbf018e0dfc4f441cb8e5a240405388ff169a212c06f876e8377053c10340dfa7f21d342ba93f928a605ba053c0df00ae029c85f92750a4e40043b184ff043e1004207866b0e0e06ec11640a781be29ac01888ff188224045ef801d0db625cc52a801909c600bc11781cb111229cc2c48429014e1c648b5823f037e27ea11fc909116a070c2ac855d043216d2053c5b90062242445a890111fe007436d897321a21ffc18480a70cf627ec44381c30ab2483a0e5c22f14aa138c57b81bf8a6a091206fc1bf01be04146a1809d0d0608fc49a87b1014e072c6458042847f309400c41378b9a04da0dfc527014e08fa06fcaa90031029e29a81bf09fe49d406f821e8033350c04e86830ec6093c93a40138af602a41ca874b0ede023c12d8013125e24d422588410aba1ec405382111f1a0062030d04900c21c9212fd045055d) (ReplayFast.packedGroup 6 0x241202fc74f02a640aa01ec5590079005e02085b9072a0c143a7809f00da138c45187fd10ae232c5648f8d215215749f68795002e19bc37483cf0a5e217c2158c0a802f16e445188e7119612a40cd86ec8013001c03080410026006c054803f041a13b400580b100ca022c00b806d063e002446580ac801302a42dc8395060a1d3c4258008802f010404780a9060a017c2dc83950e9e027c27192210206214c4518017037221544188223119604e407c91850652302c06b87d910bd0196047803f0b7202a410687870ec2322434d8d85031a3d7c3a7806d044a138c1bf80e9002d0186009801b000e00fc0328815107e215c44c80670b6e16f42dd800d0d96022c03580c3074602340fe8060811b041403685ff041a02044b684231c2101ae0548395001a022c85485ff013e023c18f8f131b3e017403580a480cf004c00680070026006c0328815007e022c04d80c30d9617341d1808d00ce02c4030d13704260182033c23500cd02362ff81fd0119026e0038013003602a40328857107e0e54182820d0e9e3c4c6328c8b07aa46140db804305ce096436585cd013620c442480e106d6053413b86632016484204dc0430bfe0c1401f84ed06520c9c06381f71f02023c3a7806d09c6214c1088229101e1f72046c08100cf030c36585cd07460186030896c80cb004c003803f003602a4182839517be0c9c0fb81ff109608343a7809f01c201942dd81cc80cb212c0098007003602a41ca820d0e9e0c14004cc0701c1001e00d8013041a1d4c04d8007145a298c3a78305072a0034532872b1f6e240448388ff12162f7c42584651a5e2b745518c410f62317c7c6806500ce46e42db8c5f018e0e544af820d011a1c940718009218a27c4295810d1d3900260e98347001219ec17788db10be1b9c0ca867e811b292c2bb8fff1ff20d1a033cf8d072a0c143a7895f24562554275808d0f7e019c2d282a3040102363a781cf0a8e0dc2033c6111e262d7a032ca2d17be317c1828a1b00c646fc055814280c70c143a7884b1146151c815403d860a1efc0a8839f09f9001e04d8013041a1cac4808bdb17be212c61080070e9e0c141ca806722d616f409240078026083400d809b00ca0cc4006872b12022f6c610890b0f62242445a88ff1882241c56e8d2f17be13b45178a310b722e14060803d0e2e018c51480070aee162405c81f71f363ddc2f080210dc61132031d0490a4e02b40cf84310da62b5a003c4ed145202342bb91d30b12001c7ff806320a23eda01ec72b120228bc2dc88a309c628a401e81f70a4e109201eca2f0b721cac48088a309d611945ed8bdf170a308448587b1120e2b74004867b0c2221ec4058231007a089c0a58954807b138c517803d16921a9c21640c1801a28c410684ed06020c1c1848e6b015a0236514802f031e474a033c395060a08342768bdf1146317c19484eb09d207dc38587dd00ce0c6a032c01b1b26026c009820d09da019418f872b1202241c4858bdb17be212c56e87b11842023406f871702be0302046c7150b7216ec5178a1d26620e5409091850119037e10688a30e9e030651780ad841a42fc29389b3015a05f4093869104123a7c28f8e59002102b64d9820d217e05f429385d50e4a07ac0fd8669084616b2033c1c10159019600d8d930136004c106872d022e240448388ff12122f6c5ef884b15ba2a8c62088b5001a0304033874f072a317c03281f709c61efc5268a171042017c85b40658e5a24045ef811711fe2f6c4838add121222d40338395065208343a78c4101be228c03285ea80cf3104551820d09da28a45098a2f0aee00bc8e985b900cd03065188a4f14da287c3a7858908ca20aa04dc01b002608342ff809b12be28b43a78305072a03040618a4b0e5a138c2bb890111fe2f7c4518c4118be0ca40e9802f1ffe0fb438985c28183004c04d801b145a0e5410684ed1436257c39685590415026e009801b0136030c396890117be0e8c2e686cb041a03042718ac100c228a41608ef28183030c106872d1202241c47f8bdb17be212c5ce8c4126ce03045c281290e9e0c141ca8311114604962dd874f024904a6365820d145200bc2118ac112da0b04109836e818300341068a31149e25fc0178a0b08464b8204dc01b00260c7c0948ac100d6030410684e909c613ac2ff872b120223fc4858bdf15461ec4592809a82bf0e542a3836c81374d9c5148a17072a317c4bf8d9f03ee026a094c01b00260c7c2e681290e4a01ac0608b2482970e9c2ac83b8825f16ec02e41298036004c18f8d930e5a23fc62089010b9a1b2c106806b014a037c38a874f1452284c01782390a6a108c79f8c5d1b7d01ae56085cd0d9608340f58ab5242219a403584bf02f9037e3968901114616ec8688bdf22d6212c08b820d01be0e54092c1cd06d9037e3968901114616ec08b90d10e161fdc3e48bdf22d6242445a88ff18822a8c430820d1452284c2bb802f0aba46a412483ef02ae013a04dccbd00b90236815815501190216181805f0272349c8e940698e5a23fc55189071a5e24045ed829d0bbe124c3e240678852026a00dc013003642fc29389b324ea1e2c5fd812700d21a440a540218366008202fc1e515be110a010c55d0b6a0f3c107401b80420414009926d011601b401f809f041a006c020806700be215c44c8ea90b12)) (q (ReplayFast.packedGroup 6 0x6f40ad80f707b61b8c4214065908a06c41ed402792c23ae4060401b813a3c5c00b801d00360274072401b802e001c0248557004e01944978835002e00fc0038049013a006c6a1801d01520724057401b804e019449a87b1125e310c4208835125a005c01f800700920074036856909b62e2c2b290d50036136c425809f01020344054902b1db63f9c81185bb130103462a586cd02d603b418a80d68103027c0478303105246fc068401b802e001c02485ff004e019449a87b1125e00fc2e6808b003a020417383d507b60e4c1ca81b7038602a4021889501b2006a013c017013a00740728017003a15ec0828065126a1ec4496884b125e20d401f8007009202746a191850152009c1828395205607148df832706d6033c81c4025813a3c5c01240d78722197401a4065804a005c04e801d01ca1db2013c0a90b46010c08880da804b005c01f808b013a007435186a50d561ab40128065125e007404e8017008203940038049011602042ab8017013a00740138d43015d02064208817008201b426d87b921aa108c06b8e3504260b740404065803a027400b80e5004a0192072c74d1a8602a203dc557009101963b7801c804f001c00b80490116027c04e8d430152072441a8518804b022c355857b0ed2350c03d80a8802f027478b8017003a001c3a9872b120223fc5ed8b4d184201940128115004e298c3b9872b12022f7c2b4890b0f62241c69785850b0e039438c91bf0f2e0b9c4c68195118503962c385850ad2242c3d888ff169a241c697943f0aca252442293db074a0392013c753000e007400b8065004a045439588ff169a1dcc39589071a5e3ddc4808bdb1842242c3d88026822b1cac47f8b4d027228f2012c72b12022f6c61088ff169a299453680250a0a1dcc2dc8d2117be2f6c2c2876d0e322ebc1559245079e236443b80ad8cb233b2012c5b914821cac47f8b4d120e2b743098a4f1d7232440124065800e007400b872b12022f6c61088ff169a027476b80650d4a298c094874d1a8628ba032c01d002e001c76b872b12022f6c610890b0f6223fc5a6809d14ca29b40328ea31a8628c2032c6b10d5e161c1698796804b155c3958909116a23fc5a6890117be2f6c3098a4f0ad215940128719248a086408a40259c2e02b200bc09d1e2e2db400b801d00ca0094097895f0ee6159408e412f804a019400b801d0e5224045ed8bdf004604bc3b940278b0e1614013412f8e52241c6978f77023b161c2c2872912161ec44838d2f004f15a408e402580ca005c00e87291212242c45a87b1004a257c0139181025d009e35686ab0a5e06f46aa815a804b1ca448488b512022f7c5ed813f0ce21b740ad81ed0f3a008e0138023004a481209fc72912022f6c8e1813f0e52242c3d88909116a24045ed86ad0d561dbc5d7910b237206cc61440f5825e03d4297413f8ed204a2032c017003a001c51e80650273254c0f7872b182a161c483890b1a5e1ec47bb9185023b0984422848e80cb001c51e8065002d01a603480e080cb001c00e80650d461cac4838b9d0b9a001c21c80e118ba01a6109808c80cb1ab435586a312a6173451c87290b0224044848bdb17be22d40328a15159e0de45c280690cde1b7408ac1b30b6901a6885876e80cb1a8c2c08ea3144e2254394890b0f6223fc35686ab12a6485c5fe858300361c5438b81ed0a5e05cc03286e900b201a200bcb6d0b9a007400b8e4d1462118439688ff1546353c3bc877301d215d47d44017800e29043518017022a04e208cc203023104562e680e117ea10e411e823b0aae05742928ffd022a047408941398e5a23fc55186a30272084c0704139a22e287a00bc6a3000e29044b385ff003a1d4c3098a4f265a005c3948139120e23fc24b8b9d18823d842b4842311b238d4151829f042608d41288a0a82731a8c5208a6512ce17fc3948901120e23fc5ed8b9d188215947b08fd70ad2108c71a8213046a282c4a883cf10ee10bc79e8acc802f287c3b7872d04e21c6447f84b31546005a097c5690aca0ee2094cbdb17be2e1484f8e1722ea1e5a093c305072a42dc62f4123969a2a8c0918125a2ce1f32090c3d5072a284a081cb33144d03ee09f8a3681f30c0c1dd84650b82097431b40e1887238d206fc3db24be0f5a06bc4db013e023c6359117042a20a407c812e8183183c29783cf0dd2101c67640ad8c1e21fc2d285b909b62f6c86888a301aa004c202848d0ff5026e0eb8226811b28041bc913680d71e6472640678b2603ec65640658dd20f3c8dc8c8e80372a7c0c84017a34e386417140098c1e033c33d4007802e002400392a50d12171c20e81a70cc6241478b81f901ba187c36981890eee07c4351819300ca023c00d81d480cb022c0fc80b105de0374020809f0606076410e8251102a204c40b8bdf154623a486c891108860ba43754017800e1a2478b85c71a5a0272004c009000e005c20e80dd254a1a242e3861f03f2069c0f886630e561a8c480890712162f7c6978b9d0f624d9c62f8a2f146227fc1778c9d1ad6094410d89b680c312fc97c401b862a4c041aa4017800e171c3448763072649d420f8503018e085a004c00700121a4c20e86390e5a24045ef82fa80270c1c1f54009800e027478b400780260034003808b00c20024009801b015200fc10680172092149c0cf837313ae) (ReplayFast.packedGroup 6 0x157402e84e909ba1c6c38b853f0a8e15147f9818709fa07dc438812a802f08342ab80168063024c041832a802f1cb447f8c41022e083450a8a3d002e1d3c513803114721b2c2e6807504262c5c3844031841a00bc211804512d9005e181800d148217fc396890b0f6223fc55189011096083445190d10b7600c400b8a268063083439688ff15460034520890117be0c0c8b5803114721b2c4838b9d15aa099403440318aba00c202ec1ff074a33aa026c9792456289a00bc395002e367a019c97922fe289a013c003004b0834003807a803306840014017861642a4789836d02aa0172001c003000e01ec55482ce800b1d2c48088ff114616e40914003802e00140018c310066171c34180e30406053c35f86671a6a077c27786f51639000e00285c7002e1a0c00c802500ae02a41ca80030c76074427785f5034607c420881331af6058c418816f169a06b2012c0170d06001400c802502ea18ec0e885c70bea10440d1813302c605bc2ba93a7144a2b8c07d40259b26005c36d8007146e284c4a78a270e5a240447f890912162f7c5a68aa3116a1ec48df8eb7066a084c0798a2f17de110c00587730d5e15943cb821902b5002e396890b0f62009a002c017000e0014024803f0016013401980a9072a0c1402b874d004a010475185b9125e24b449a883510c6212c3d88569237e0c9c270888a809b001400b800b006602a400380490b46010c2ba916302090096019804d0151002e002803f000e012402b80170d06023c181800b003202a43a683951d460424497892d126a09dc41a884b0f6203346758eb7237e122c1349038801700140478303007e001c0248057013e005c36d8575020a16142c38065008216e403380a90e9a002c1ca8025109a2164497836b07aa3934163829312520bda033c68302da05ba032c179002d009642088630f82367a002c017000a00cc36d80070ea600944b98a4714d628dc026872914e624045ed8bdf021e45ac75b83950652033c032401b8b721cb447f8b4d120e2b744808bdb0aaa006c2d28797002607fc5834025802e001401986830db6019c035872d11fe242c5a687b100de1d340ba8ea3230e0cf45e08247004901be396890b0f6223fc5a6890117be2f6c3a98a2d129e0b4c8c2806f175e02ca037cbc11c2e50fc3cb406b80ce005c00280330e5a240447f8bdf10962d340378a2f072a1d340358ea280df1a0c35c811880cf005c0028033000e289c0268a3f0e9a1ca448088ff17622f7c4258b4d0b0a161ca1f807d104a049a026c4b102e900ce341816d049e0c3418a927507160e3c1e08285002201bc0b381e0800b005c36d80070ea600144b98a4714d62894396890112162f6c5ef87b1009a29cc2dc8067146e0b4c0408159072a317c5d7803311b22b92040c1c107320f5a033c72d12022f7c5ed89730db61d4c1b383030ad249140338867175e144a033c3030e5a24045ed8bdf248a15a42dc826900cb210c24b88d8809b005c0148081273d001600b86db000e1d4c04e8005009a364c396890b0f6223fc5518b4d12022f6c08b80650e9a284c5168a2f066e2b1416985650ad2110c01388d90ee6210c35780f480cb1cb447f8b4d1202212c5ef876d1c2e2f0403286b10c1e019c40f8126803716e439688ff169a24045be84f315161e8c3074005815e1c6438a80170d0605b404e872d12161ec44808bdf17b6045c36d8753003600140528a1b0aca0b4c2b480b391b233b49258c930065029600b868302da1cb448587b111fe2a8c5a686db158a110c01387730d46080c077831d03ba093c93a838b0dee1ce2013c5850b0e009603e882f0b5e037a002c72d12161ec447f8c4115462d344808bdf022e298c50e8565004e0cd419b8569237e0f3c46c87df101623748a7802503b61dcc3d681c7000a08a200dc0af0e321c5c38a80170d060274003872d12161ec448488b511fe31045518b4d022e1b6c3a98a3d142a28fc56282d30886461400d825f055a1dcc0de81c30a1a1a8c3578771040603bc052401b92161ec44808bdb1fe6006a057c0170d0605b439688ff169a076c3b7409d800e1cb448587b111fe31045518b4d1202212c00b86830db617fc35c85cd0cc609dc040809d015e1b6c3a68a13004e05e451440af9b261db470b87cd1c320b0c090409d942a0c0c513874d0205020600b86830d7217343308149040605b401680ef063a49d41c58bc303b9006e2c285870035019e5098a2d129e1cb447f890b03ea2d343d8816905a61e72032ca1d145e1cb418593a711fe161c5a68aa30249013650a8a3f026a240447f890b169a2a8c3d88a27181e1d34751907f1c9e0cf48c384b5016614bc0e1882701bd009e26d858117fa019c3b982710e323f5c70c82ad05c5001600280fe804b24245ec890117be20f200dc07d036620bc06f4017813a3c5c00b80070092155c00d8027002e001c024801d049a02a406d85a3015e2dac021401b8036005c01f8041004a001c024808b003a15d42bd85850b0e0134054817103c649d404e8e22809b16e43a68e4d060a0e54497892d1262218c46088351982212c69784df09c24fb4602836b1eee0b140264027802e006c020803f0b72009400380490116027c00e806d020a136c6a3842b0ad2051446093ed004e24c449989351a5e22d43d8814518862e2c2b288c100ca))) (q (q (ReplayFast.packedGroup 6 0x18545118b25002e0382034c00111fe31042ff8a53005e0a74249813080b3000436585cd2866083433583170cc611c402c8615012e038202cc001002a21845ed8a5309c615dc01790d10a9215747f386e90f9224e4308403d800225b41098235222e288a009c013016a0012009c001000a003453b400580020054002801314fe2e045354013800a2aa401e8059002a1cac48088ff172201dc5a690870ada28b48ba805b00262a5a02dc015213d004e33586731292064c0094059802a00145c0803d80361cac47f8b4d007a000400a800717fa294a01ec00126ee2aa400d81bb007a294c29388ce807b00545da4029802a2e02002c00514f200a400a8001000a25cc5358a7914fe006c2768a1103fa1cac4808bdb1722434c2b68f6b09fa21c401e8dba800b00040028a7712ce04ec395401383ce2f72002c0010026001400d80590112016a032c72d022e04ea02dc01500ca1cb448088ff00ee2d3402d85cd0d72000c02e866b1c4a24740f0816507264fc202ec1bb0d72173408d81e9014603bc0b787070a76031202dc01527f21dba02cc001002618bc39888ff154612c41be925514450156000801512de28d4182839516da39347518bc10142515400f83d7058624a441382f100aa01648df90170195004e0008015002629a45328c19000200f6044806680270004002805b14ee259ca018a0b0e5607f41d4894d1202241c47f866b0cf219dc5ef8b9d169a310401e802d21b20c9c7dc84fd004e2d1c00988051df6293a02dc0010112016c02e80678cd6173435c862d0595016e00080050036283ca19872b12022f6c5ef805b00ce01fc7b6871d0802235a033c00102ea28d4335802d004d019631788fb1ac210e459282550316057202ec015183100160028aa9005229e2002c0050002014e2ad8a68800b0014028c0010759001600a805118320004028801b12de283ca19807f0e5608dc38d871d0b7a16ec48088ff076e2f7c64083930302124c039800522d6288c1dc83150c2203244fc920b14a6041c67384411c4e05fa028c55b000250cc395890112162f7c3d88497241a00f4000896f11b100f60c194388037000400d80368063159c024401f802a2de200dc0150002006c01880012842007c00a80010036014c47f8b4d120229dc4b78557041a04a400e4031947a29145c08a408037000400d8036803f1cb44808bdf1722007c0188bdb004600f2018c71d0061006e000801b148a254c3968bc9001a1f2c523401b8002508400680510ace000400a872d11fe2d344b78a7f14e250fc70b801a80a3159c39688ff02f2000400a805114fd00f600a803d0e5900c62de803080b7000400a8a7f0e5a23fc028d319175900c62dd856f0061013e00a943e809b016c1dc88730c221024080404782de01160b28e2502d900f648084f3002a1ca44808b9121a62f6c2b8902907721e7c5458309023e0c8c5a34039800229144a987ca802b000400a40338b0209c4396842311fe335c30b402782ba0614007c16f02d60042003c635026d000e18e843318b900060138003041a155c396890117be00cc00080070b8e00e419381f10c3e10444114007801e001c51f80030e5a00cc48587b111fe3104551820d142a110c01c8fb7032e01442ae85770b120a6c7ff819c8073404c0004033860230c40004025860e1c742c480d50b4a18344068f130135003e001820d0aae003a010c72d11fe2a8c4838d2f12022d7414e83c90815006624b88c3074a386a00bc2130e85003e007800100061b2c817400f8006001c39688ff188200042e2820d0ece115c51c85770a1a108c31391088003000c0128019000e005c3968909116a2f644838add1a5e24044258bdf0002000c1068767147a28fc010871f08ae13ac274916b00661574007403392a608340c9857d037a017c4828249144e0bac3dd8610801f001c001820d12a61d9c22b8bdf0e3e45ac27487171096003c5138c5f03ee00f2007c0070006003c5208953008e0f3c022402180060034001820d0aba001c0018001002e1cb448089071a5e2b7447f8c411212290451e820d17b6254c51f8bdf170a008451c8bd900721c640198315008e0f3c0228193120a4aac0a082eb0e6e0e4c55c92751b52095c1bc81131355011e2448f7724ea1a8c175404587860c543db885f127e084c679835501d204344f580b7038604b41238046807324044838d2f15ba23fc6208a41147a08345ed8953147e2f7c5c28021147225e448587b1009a228c91583090072064c0de8905190e0baa01cc90121a2156448587b1120e2b74480886107720f3c3f8861110be055c605842707d2211402783da80432f7c5ed8a3d170a28fc4bc8953041a15dc8e9802f0aba02e40748429127e3ddc10984fd002635a401940178032001c0008a3d000e000c00b800d1481005e39688ff1882241c5ce820d002e25b4211802f018628e200bc213046a0232000c003000e00341068117002e155c3968901142a28f44bc8a3f14820c0c2ae80011146029c27185790afa02ea000c72d121222d44808bdb17be017447f8aa30606110c48587b11fe615041dc803910ea0004022806500f231a401086e10dc602b46904065879e242445a89071a5e1e5442f86eb0b6a0f4c10540458e5a23fc6208085005d005e396890110c22f7c5ed8117041a005c26e8a15147a) (ReplayFast.packedGroup 6 0x83400580050bae00a400a8073007a013402987291202241c47f8b5d1a5e31042e3869f004e00bc2c4856100120e4c1ca83a500260f0c18a80991bb21a8c482804b0326024400b840a8013002c00a804d001a00f4394890116ba08340148053004e158401788ff18821624002890b0f62241c56e8d2f17be01cc2eb83310012004c1e180990d4624140c9840b00321c744aa802480130034394890b0f6224044258bdf041a1374182808900be42a405383290b820022014c00d000a083469b8027002a004c0178729072a0c14271890100f62f7c2e3869f21b207c47804027801a002c02c8968802b02d4006c00b003a0034031809f0752022c02080930d4a009c047824b114e01c406384f1160a01240218f810029009e005801d001a024c01b80271a6e02a200ac00b01161a9403183a900da0414642892d126624d47218b91116a1ec4021856300fd0036005801d001a01940058014801b002c00e80150016003439688ff169a00741028e4912161ec44808b91000a002c69b83a900fe192c518400d80160074019800d007200a2006c00b001a007201cce43000900ce005801d0072005439588ff169a3924005803280734044002402980161cb447f8b4d005200cc64240298016293c39689011722020c47f8b4d12ae15b402d80af005100ce2b38ed68063020c2b68029982a183c2b583ce8037087448088ff04d601ec55186a703320ce200bc4951185005601e80750099003604b80b880170034005400f8abe00a2005c00f00c600c40078057013e018c001800b004e02a4133808f06061dec0f88f7a801f003c0288aa9001f005c00d80a30036000c00586230b8a00cc029800f002a00ba007c00b003600cc36d824700aa000c31185c5001d00ce3968bc90ace00e2007cb2d10320574007401780060bf4005c01b006e006c05186db0006175c00d800b00661cb447f8b4d0ace02342ab803f002e026a005c01b006e006c05186db0006006c2eb80330ace00f436d8247001500fe03c802e80171cb447f8b4d009e002c03740338e5a242c3d888ff169a24045ef8b9100a6254c51f807f0ada02cc1d4804f015e15ac29784f50fae02dc15181c319ed00a60298077144d009e0318077125a01e4013401b84a6000e0028003002300041064007964624643c583730141000e002803f0006024c00d805700c6022c0a3891b169a001c082806e800f018c05680070161000e035800500c60ea402b803f013e006c008810500da00cc0208045125a2e4403b8029015219ac2ad85cd0d72019c001805c808b01b403c8056806716e4037892f125a24d46608b910f6232440198f8b0c1e1ac465e91a2802305e40084027815e018c04f830500ee3934751883f10ae12d482e839d01a602ac3b84011800a015c01f801b09da010400880630752027c2768047125e24b449a883510822e443d880810ad615b428a855b0fba009c022830d011e07146458210808f015c03785750af6011a019c0810ad615b41e74015802a00ca012c015004902ee00a81268077005407c4001800200ea05cc001021500de00080368133000404c40958002025205bc015068102ce00a8b7c815f005470b40ad802a1a5a053c01508c90296000939c8147000499140a1800203c204ec00126ed026e00080ea812f000498c40938002039a048c00127dd0236000933a8113005491540878002240a042c015231d020e00a908681030054869407f802a2a5a03ec015178101ee00a88a280f300545fe4075802a2f5a039c00112dd01c600a876c80df00543b7406b80020222034c0011445018e000808680b30004038405380022912026c00114ed00f60008a70806b000453f402f8002294a014c0150eb1008e0008a0e8027000451a4011800200542dc8087013e02a418280770742232c4968555009e461c2d2807d0c1e1f6c412801300221d6407e80bf1242246c802886310924cd40bb8698802315b400840138002005404380a90742027c2b680110eb203f405f8921019207fc460813c802319e40f940058002001453480b5000200540028a6907520fc4535400580020014008820d0696000400a8011041a001400d84ed0b72004c3958901120e23fc5ed8d2f188230840118a7727da01c4014846b0aba00bc27185770852228c05c83091eee0132014c001041a149c11083731232018c51a4023816a0042009c00d0023000400280110046004c5384023802a000400280110e5624045ed8c2111fe2d344838add003a16e42aa8e17157a00545c890d30ada249a008c005002229cc000801514e20ea41f840118002001400d84ed0e5624045ed8c21004629fc03b856d0ad628dc2ad8045006a05bc0a78167063a00a40ae80110a7606d468a827e805300044808a7f00ee28dc1d4830d086e2892011d035002a1cac47f8b4d120e2b7402785b90aaa385c30787d912161ec44808bdf17b613b401183a503fe49140488c81061241c47cf4023802a1cac47f8b4d120e2b7402785b90aaa385c307890117b63fcc1e74017804e01141864013805229b2002c00100260014029820c802700540098b810002004c36d8005002e008c000872b11fe3104551820d14a600bc211803c804701c49a540178002004c395890117b62f7c01188ff18822a8c002820d003613b450786cb00b201fc7b6871b00d2)) (q (ReplayFast.packedGroup 4 0xa9442b885517222d3403f808300b601f4042800f8ce6060c466400980061d9c0028009001b34dc06d4009800a018c0008273001a1a8c054800782f601c2002c007001e00bc39688ff169a01e4003801700a6002c007802f0e5a24045ef800900d20c0c75b88ff154646a4052804d00e600142eb80010bfe00640104009800e005c02980090025003e003801700a6003c009c1a10069003e00080050e5623fc5a680710d4640ba004c0070002001439588ff169a099c0008013013a268472640078016005c004800500021cac4808b9100fe19ac00a820d001e1b2c18b802d000d005e00080dd0009005600a800b003900560048064801b09cc5418dab055100262ad8001000a099c10683a900161cac48088ff12162e445ef8077169a1ec405e8a31146e016c00f8030800f025407780610f1500060068011000200341068009002a01cc01e805300d21ca426e8303120223fc5518c410886001c0178589234e00ec2d2400980020014006820d00160054039803d009a01a43948303000e00bc271869f0b8e006c0fc8022800f00540068009072a001c00940098002005403483031f6e000400a8069007a0034181872911fe2a8c221820d1202029c4258bdf00e6001c0098087017602ac111802a800f002c02c8006800300341068001001a) (q (ReplayFast.packedGroup 2 0x600380030bae0014004806d0016022c04f8063000217fc04788a70f9620d442082a52352215c42a8b91169a01fc041859100b6003a003c0030ece00140068005000217143148c030d46001c13380a8800f001400380628013002c002808b013e018c00085ff0012023c0018303114e1f2c2eb88351082) (ReplayFast.packedGroup 0 0x14000801100ad))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u36 := (R u100 Z1799 100)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314263 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z4037,Z868,Z868⟩,Z1693,Z2607⟩,⟨⟨(R u71 Z302 71),Z3668,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u117 Z1034 117),(R u117 Z1890 117),(R u117 Z2780 117)⟩,⟨⟨Z500,Z3859,Z500,Z500⟩,Z1216,(R (R Z2167 u105 105) u122 122),Z2900⟩,⟨⟨(R u6 Z650 6),Z3945,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1465,(R u48 Z2388 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3521,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z911,Z4074,Z911,Z911⟩,Z1744,(R Z2646 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3724,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1074 6),(R u70 Z1947 70),Z2805⟩,⟨⟨Z527,Z3876,Z527,Z527⟩,(R u26 Z1274 26),(R (R Z2220 u105 105) u123 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z709 u31 31),Z3971,(R Z709 u31 31),(R Z709 u31 31)⟩,(R u26 Z1488 26),Z2427,Z3324⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3575,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z4119,Z947,Z947⟩,Z1789,(R u100 Z2689 100)⟩,⟨⟨(R u65 Z408 65),Z3778,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1116 7),(R u71 Z1999 71),Z2837⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,Z1351,(R u46 Z2279 46),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3993,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1572,(R u57 Z2503 57),Z3375⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z985,Z4139,Z985,Z985⟩,(R u100 Z1841 100),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R Z468 u90 90),Z3824,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1163,(R u57 Z2074 57),Z2869⟩,⟨⟨Z612,Z3926,Z612,Z612⟩,(R (R Z1423 u90 90) u96 96),(R u46 Z2336 46),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z826 65),Z4013,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1644 1),(R (R Z2563 u52 52) u58 58),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3498,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z884,Z4042,Z884,Z884⟩,(R Z1715 u36 36),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u117 Z1043 117),Z1905,(R u117 Z2784 117)⟩,⟨⟨Z506,Z3863,Z506,Z506⟩,(R u57 (R u26 Z1226 26) 57),Z2185,Z2906⟩,⟨⟨(R u70 Z667 70),Z3951,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),Z2393,Z3295⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z921,Z4080,Z921,Z921⟩,Z1760,Z2677⟩,⟨⟨(R u1 Z373 1),Z3749,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),(R u7 Z1965 7),Z2813⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3880,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),Z2252,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z3975,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 (R u26 Z1494 26) 32),(R Z2432 u112 112),Z3331⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3589,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z952,Z4123,Z952,Z952⟩,(R u100 Z1828 100),(R u100 Z2693 100)⟩,⟨⟨(R u26 Z424 26),Z3784,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z2841⟩,⟨⟨Z578,Z3906,Z578,Z578⟩,Z1362,Z2302,(R u57 Z3112 57)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3997,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1578,(R u121 Z2522 121),Z3382⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3627,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4151,Z995,Z995⟩,(R u100 Z1848 100),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z474,Z3828,Z474,Z474⟩,(R u32 Z1174 32),(R u57 Z2081 57),(R Z2883 u64 64)⟩,⟨⟨Z619,Z3932,Z619,Z619⟩,(R Z1449 u31 31),(R u48 (R u46 Z2342 46) 48),Z3225⟩,⟨⟨(R u65 Z834 65),Z4018,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1653 1),Z2568,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z897 u90 90),Z4047,(R Z897 u90 90),(R Z897 u90 90)⟩,(R u100 Z1722 100),(R Z2620 u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3712,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1057,(R u6 Z1921 6),(R u117 Z2788 117)⟩,⟨⟨Z513,Z3867,Z513,Z513⟩,(R u57 Z1234 57),(R (R Z2194 u44 44) u59 59),Z2910⟩,⟨⟨(R Z682 u110 110),Z3959,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1480 u125 125),Z2399,(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z929,Z4086,Z929,Z929⟩,(R u100 Z1774 100),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z382 1),Z3760,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1097 70),(R u7 Z1976 7),Z2824⟩,⟨⟨Z556,Z3884,Z556,Z556⟩,Z1322,Z2259,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z729 71),Z3979,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u26 Z1500 26),(R u48 Z2444 48),Z3339⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3596,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4129,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u100 Z1833 100),(R u117 Z2730 117)⟩,⟨⟨(R u26 Z433 26),Z3791,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u71 Z1146 71),(R u48 Z2025 48),(R u117 Z2846 117)⟩,⟨⟨Z590,Z3912,Z590,Z590⟩,(R Z1372 u123 123),(R (R Z2326 u110 110) u125 125),(R Z3129 u53 53)⟩,⟨⟨(R u1 Z800 1),Z4003,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1585 u96 96),(R u121 Z2529 121),Z3388⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3635,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,Z1852,Z2766⟩,⟨⟨Z481,Z3833,Z481,Z481⟩,Z1186,(R u46 Z2124 46),Z2887⟩,⟨⟨(R Z628 u69 69),Z3936,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1453,(R u46 Z2348 46),(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,Z1661,Z2583,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z903,Z4068,Z903,Z903⟩,(R u100 Z1730 100),(R Z2642 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1067 6),(R u70 Z1935 70),Z2793⟩,⟨⟨Z522,Z3872,Z522,Z522⟩,(R u121 Z1258 121),Z2203,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1484 32),Z2421,Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4113,Z937,Z937⟩,(R u100 Z1780 100),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z396 65),Z3764,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1103 70),(R u71 Z1991 71),(R u117 Z2833 117)⟩,⟨⟨Z567,Z3897,Z567,Z567⟩,(R (R Z1346 u28 28) u59 59),(R u100 Z2269 100),Z3098⟩,⟨⟨(R u32 Z745 32),Z3985,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1529 u90 90) u96 96),(R u57 Z2490 57),Z3353⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3616,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z4134,Z979,Z979⟩,(R u100 Z1837 100),(R u117 Z2738 117)⟩,⟨⟨Z448,Z3816,Z448,Z448⟩,(R u71 Z1153 71),(R Z2061 u112 112),Z2857⟩,⟨⟨(R Z602 u5 5),Z3920,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,(R u48 (R u46 Z2331 46) 48),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4009,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2548,Z3413⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1005,Z4164,Z1005,Z1005⟩,Z1883,Z2771⟩,⟨⟨Z490,Z3840,Z490,Z490⟩,Z1202,Z2158,Z2892⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3941,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1457,(R u48 Z2384 48),Z3247⟩,⟨⟨(R u26 Z856 26),Z4030,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u65 Z1679 65),(R Z2591 u122 122),Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z872,Z4038,Z872,Z872⟩,Z1699,Z2610⟩,⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u117 Z1037 117),(R u117 Z1892 117),(R u117 Z2781 117)⟩,⟨⟨Z501,Z3860,Z501,Z501⟩,(R u57 (R u26 Z1220 26) 57),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2902⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3946,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1466,(R u48 Z2389 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3522,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z913,Z4075,Z913,Z913⟩,Z1746,Z2674⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3735,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1076 6),(R u70 Z1950 70),Z2806⟩,⟨⟨Z528,Z3877,Z528,Z528⟩,(R u26 Z1277 26),(R Z2221 u123 123),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z714 71),Z3972,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,(R Z2429 u112 112),Z3325⟩⟩,⟨⟨⟨Z141,Z3577,Z141,Z141⟩,⟨Z948,Z4120,Z948,Z948⟩,Z1798,(R u100 Z2690 100)⟩,⟨⟨(R u65 Z411 65),Z3780,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z2838⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,Z1354,(R u46 Z2280 46),(R Z3103 u123 123)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3994,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1573,(R Z2511 u53 53),Z3376⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3621,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z4147,Z986,Z986⟩,(R u100 Z1842 100),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z471 u90 90),Z3825,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u32 Z1168 32),(R u57 Z2076 57),Z2875⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,(R (R Z1424 u90 90) u96 96),(R u46 Z2337 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4014,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1647 1),(R (R Z2565 u52 52) u58 58),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3500,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z892 u90 90),Z4044,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1716 u36 36),(R Z2617 u52 52)⟩,⟨⟨(R u71 Z311 71),Z3707,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u117 Z1045 117),(R u6 Z1912 6),(R u117 Z2785 117)⟩,⟨⟨Z507,Z3864,Z507,Z507⟩,(R u57 Z1229 57),Z2188,Z2907⟩,⟨⟨(R u70 Z670 70),Z3952,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),Z2394,Z3301⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3547,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z4081,Z925,Z925⟩,Z1763,Z2678⟩,⟨⟨(R u1 Z376 1),Z3756,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),(R u7 Z1967 7),Z2814⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3881,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),Z2253,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3976,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1496 32),(R Z2433 u112 112),Z3333⟩⟩,⟨⟨⟨Z188,Z3591,Z188,Z188⟩,⟨Z957,Z4125,Z957,Z957⟩,(R u100 Z1829 100),Z2695⟩,⟨⟨(R u26 Z427 26),Z3786,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u71 Z1139 71),Z2005,(R u117 Z2843 117)⟩,⟨⟨Z579,Z3909,Z579,Z579⟩,Z1365,Z2317,(R u57 Z3117 57)⟩,⟨⟨Z792,Z3998,Z792,Z792⟩,Z1579,(R u121 Z2523 121),Z3384⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3629,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4152,Z998,Z998⟩,(R u100 Z1849 100),Z2753⟩,⟨⟨Z477,Z3829,Z477,Z477⟩,Z1176,(R u57 Z2083 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z622,Z3933,Z622,Z622⟩,(R Z1450 u31 31),(R u48 (R u46 Z2343 46) 48),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4021,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1655 1),Z2570,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z4063,Z898,Z898⟩,Z1724,Z2623⟩,⟨⟨Z315,Z3713,Z315,Z315⟩,(R u6 Z1060 6),(R u46 (R u6 Z1923 6) 46),Z2790⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,(R u57 Z1235 57),(R (R Z2195 u44 44) u59 59),Z2911⟩,⟨⟨Z686,Z3960,Z686,Z686⟩,Z1481,Z2401,(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z4087,Z931,Z931⟩,(R u100 Z1775 100),Z2682⟩,⟨⟨(R u1 Z383 1),Z3761,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1099 70),(R u7 Z1977 7),(R Z2829 u53 53)⟩,⟨⟨Z560,Z3885,Z560,Z560⟩,Z1336,(R u100 Z2263 100),Z3095⟩,⟨⟨(R u71 Z730 71),Z3980,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,(R u48 (R u46 Z2450 46) 48),Z3341⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3613,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4130,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u100 Z1834 100),(R u117 Z2732 117)⟩,⟨⟨(R u26 Z437 26),Z3792,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u71 Z1148 71),(R Z2034 u36 36),(R u117 Z2847 117)⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,(R Z1373 u123 123),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3158⟩,⟨⟨(R u1 Z802 1),Z4004,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1601 32),(R u121 (R u117 Z2531 117) 121),Z3390⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3641,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,(R (R Z1876 u5 5) u53 53),Z2767⟩,⟨⟨Z484,Z3835,Z484,Z484⟩,Z1190,Z2126,Z2889⟩,⟨⟨Z633,Z3937,Z633,Z633⟩,(R Z1454 u31 31),(R u46 Z2354 46),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u26 Z847 26),Z4026,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u65 Z1670 65),Z2586,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3515,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z4070,Z905,Z905⟩,(R u100 Z1731 100),Z2643⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2794⟩,⟨⟨Z524,Z3873,Z524,Z524⟩,(R u121 Z1260 121),Z2214,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1485 32),Z2422,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z4114,Z939,Z939⟩,Z1783,Z2686⟩,⟨⟨(R u65 Z399 65),Z3773,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1105,(R u71 Z1993 71),(R u117 Z2834 117)⟩,⟨⟨Z569,Z3898,Z569,Z569⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),(R Z2272 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u48 Z746 48),Z3986,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1530 u90 90) u96 96),(R u57 Z2496 57),Z3359⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3617,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z980,Z4136,Z980,Z980⟩,(R u100 Z1838 100),(R u117 Z2739 117)⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,(R u71 Z1155 71),(R u57 Z2067 57),Z2859⟩,⟨⟨Z607,Z3921,Z607,Z607⟩,Z1411,(R u48 (R u46 Z2332 46) 48),Z3199⟩,⟨⟨Z814,Z4010,Z814,Z814⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2551,Z3415⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3651,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4165,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u117 Z1884 117),(R Z2776 u53 53)⟩,⟨⟨Z493,Z3841,Z493,Z493⟩,(R Z1210 u96 96),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2894⟩,⟨⟨(R u6 Z644 6),Z3942,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1459,(R u48 Z2385 48),Z3257⟩,⟨⟨Z858,Z4031,Z858,Z858⟩,(R u65 Z1682 65),(R Z2592 u122 122),Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z4039,Z875,Z875⟩,Z1701,Z2613⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u117 Z1039 117),(R u117 Z1895 117),(R u117 Z2782 117)⟩,⟨⟨Z503,Z3861,Z503,Z503⟩,(R u57 (R u26 Z1223 26) 57),Z2170,Z2903⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3949,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1468,(R u48 Z2390 48),Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3524,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z916,Z4076,Z916,Z916⟩,Z1757,Z2675⟩,⟨⟨Z368,Z3742,Z368,Z368⟩,(R u6 Z1077 6),(R Z1952 u110 110),Z2811⟩,⟨⟨Z529,Z3878,Z529,Z529⟩,(R u26 Z1286 26),(R (R Z2222 u105 105) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z3973,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 (R u26 Z1492 26) 32),(R Z2430 u112 112),Z3327⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3578,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z950,Z4121,Z950,Z950⟩,(R u100 Z1826 100),Z2691⟩,⟨⟨(R Z417 u105 105),Z3782,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1122 7),(R u71 Z2002 71),Z2839⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,Z1356,(R u46 Z2281 46),(R u57 Z3106 57)⟩,⟨⟨Z766,Z3995,Z766,Z766⟩,Z1575,(R u121 Z2516 121),Z3378⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3623,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z988,Z4149,Z988,Z988⟩,(R u100 Z1846 100),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z472 u90 90),Z3826,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1170,(R u57 Z2078 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z616,Z3928,Z616,Z616⟩,(R (R Z1427 u90 90) u96 96),(R u48 (R u46 Z2340 46) 48),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u65 Z830 65),Z4015,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1649 1),(R Z2566 u58 58),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3501,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z895 u90 90),Z4045,(R Z895 u90 90),(R Z895 u90 90)⟩,(R u100 Z1720 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 Z312 71),Z3708,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u117 Z1048 117),(R u6 Z1915 6),(R u117 Z2786 117)⟩,⟨⟨Z510,Z3865,Z510,Z510⟩,(R u57 Z1231 57),(R (R Z2191 u44 44) u59 59),Z2908⟩,⟨⟨(R u70 Z673 70),Z3957,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),Z2395,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3548,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z4083,Z926,Z926⟩,(R Z1768 u36 36),(R u100 Z2679 100)⟩,⟨⟨(R u1 Z377 1),Z3758,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1093 70),(R u7 Z1968 7),Z2815⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3882,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R u26 Z1294 26) u58 58),(R u100 Z2257 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3977,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1497 32),(R u48 (R u46 Z2437 46) 48),Z3335⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3593,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z963,Z4126,Z963,Z963⟩,(R u100 Z1830 100),(R u117 Z2727 117)⟩,⟨⟨Z428,Z3787,Z428,Z428⟩,(R u71 Z1142 71),Z2011,(R u117 Z2844 117)⟩,⟨⟨Z580,Z3910,Z580,Z580⟩,(R Z1370 u123 123),(R (R (R Z2323 u105 105) u110 110) u125 125),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z795 1),Z4001,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1581 u96 96),(R u121 (R u117 Z2525 117) 121),Z3385⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3632,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4154,Z999,Z999⟩,(R u100 Z1850 100),Z2764⟩,⟨⟨Z478,Z3830,Z478,Z478⟩,(R u32 Z1178 32),Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z625,Z3934,Z625,Z625⟩,(R Z1451 u31 31),(R u48 (R u46 Z2345 46) 48),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4022,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1656 1),Z2573,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3509,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z900,Z4066,Z900,Z900⟩,Z1725,Z2639⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3715,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1063 6),(R u6 Z1924 6),Z2791⟩,⟨⟨Z519,Z3870,Z519,Z519⟩,(R u121 Z1255 121),(R Z2196 u59 59),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z688 7),Z3961,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1482 26) 32),Z2419,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,Z4088,Z933,Z933⟩,(R u100 Z1777 100),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z386 1),Z3762,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1100 70),(R u7 Z1978 7),(R Z2830 u53 53)⟩,⟨⟨Z561,Z3886,Z561,Z561⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),(R u100 Z2264 100),Z3096⟩,⟨⟨(R u71 Z732 71),Z3981,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3351⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3614,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z976 u28 28) u52 52),Z4131,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R u100 Z1835 100),(R u117 Z2733 117)⟩,⟨⟨(R u26 Z440 26),Z3810,(R u26 Z440 26),(R u26 Z440 26)⟩,(R u71 Z1150 71),(R u100 Z2043 100),Z2849⟩,⟨⟨Z599,Z3918,Z599,Z599⟩,(R Z1374 u123 123),(R (R Z2328 u105 105) u125 125),(R u46 Z3166 46)⟩,⟨⟨(R u1 Z804 1),Z4007,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R u121 (R u117 Z2532 117) 121),Z3410⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3642,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4162,Z1003,Z1003⟩,Z1879,Z2768⟩,⟨⟨Z486,Z3837,Z486,Z486⟩,Z1193,(R u46 Z2135 46),Z2890⟩,⟨⟨(R u6 Z635 6),Z3938,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1455,Z2382,Z3245⟩,⟨⟨Z849,Z4028,Z849,Z849⟩,(R u65 Z1673 65),(R Z2588 u122 122),Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3517,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z4071,Z907,Z907⟩,(R u100 Z1733 100),(R Z2644 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3721,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1071 6),(R u70 Z1941 70),Z2796⟩,⟨⟨Z525,Z3874,Z525,Z525⟩,(R u121 Z1261 121),(R (R Z2217 u105 105) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z701 7),Z3967,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1486 26),Z2424,Z3321⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3572,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4116,Z942,Z942⟩,Z1784,(R u100 Z2687 100)⟩,⟨⟨(R u65 Z402 65),Z3775,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1110,(R u71 Z1994 71),(R u117 Z2835 117)⟩,⟨⟨Z572,Z3900,Z572,Z572⟩,Z1349,Z2276,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3987,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R Z1533 u90 90) u96 96),(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3618,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z4137,Z981,Z981⟩,(R u100 Z1839 100),(R u117 Z2742 117)⟩,⟨⟨Z454,Z3820,Z454,Z454⟩,(R u71 Z1156 71),(R u57 Z2070 57),Z2862⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,Z1421,(R u48 (R u46 Z2333 46) 48),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),Z4011,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2560,Z3417⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4166,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u117 Z1886 117),(R Z2777 u53 53)⟩,⟨⟨Z495,Z3854,Z495,Z495⟩,(R Z1213 u96 96),(R (R Z2165 u105 105) u110 110),Z2896⟩,⟨⟨(R u6 Z647 6),Z3943,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1460,(R u48 Z2386 48),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u26 Z860 26),Z4033,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1685 65),(R Z2593 u122 122),Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z878,Z4041,Z878,Z878⟩,Z1710,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1041,(R Z1900 u69 69),(R u117 Z2783 117)⟩,⟨⟨Z504,Z3862,Z504,Z504⟩,(R u57 (R u26 Z1225 26) 57),Z2183,Z2905⟩,⟨⟨(R u70 Z664 70),Z3950,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,(R u48 Z2392 48),Z3292⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z919,Z4079,Z919,Z919⟩,Z1758,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z370 1),Z3746,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),Z1958,Z2812⟩,⟨⟨Z532,Z3879,Z532,Z532⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),(R u100 Z2251 100),Z3052⟩,⟨⟨(R u71 Z720 71),Z3974,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 (R u26 Z1493 26) 32),(R Z2431 u112 112),Z3328⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3579,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z951,Z4122,Z951,Z951⟩,(R u100 Z1827 100),(R u100 Z2692 100)⟩,⟨⟨Z421,Z3783,Z421,Z421⟩,(R u7 Z1126 7),(R u71 Z2003 71),Z2840⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,Z1360,(R u46 Z2283 46),(R u57 Z3111 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3996,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1576,(R u121 (R u117 Z2519 117) 121),Z3380⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3625,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z991,Z4150,Z991,Z991⟩,(R u100 Z1847 100),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R Z473 u90 90),Z3827,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u32 Z1172 32),(R u57 Z2080 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z618,Z3931,Z618,Z618⟩,Z1428,(R u48 (R u46 Z2341 46) 48),Z3211⟩,⟨⟨(R u65 Z832 65),Z4017,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1650 1),(R (R Z2567 u52 52) u58 58),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3503,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z896 u90 90),Z4046,(R Z896 u90 90),(R Z896 u90 90)⟩,(R u100 Z1721 100),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3710,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1051 u69 69),(R u46 (R u6 Z1920 6) 46),(R u117 Z2787 117)⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,(R u57 Z1232 57),(R (R Z2193 u44 44) u59 59),Z2909⟩,⟨⟨(R u70 Z676 70),Z3958,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),Z2398,(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z4084,Z928,Z928⟩,(R Z1769 u36 36),Z2680⟩,⟨⟨(R u1 Z379 1),Z3759,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),(R u7 Z1971 7),Z2823⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3883,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u100 Z2258 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3978,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u26 Z1499 26),(R u48 (R u46 Z2439 46) 48),Z3337⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3594,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z972 u28 28),Z4128,(R Z972 u28 28),(R Z972 u28 28)⟩,(R u100 Z1832 100),(R u117 Z2729 117)⟩,⟨⟨(R u26 Z431 26),Z3789,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1144 71),(R u48 Z2019 48),(R u117 Z2845 117)⟩,⟨⟨Z586,Z3911,Z586,Z586⟩,(R Z1371 u123 123),(R (R (R Z2325 u105 105) u110 110) u125 125),(R u57 Z3124 57)⟩,⟨⟨(R u1 Z798 1),Z4002,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1584 u96 96),(R u121 Z2528 121),Z3386⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3633,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4155,Z1000,Z1000⟩,(R u100 Z1851 100),Z2765⟩,⟨⟨Z480,Z3832,Z480,Z480⟩,(R u32 Z1181 32),(R u46 Z2122 46),Z2886⟩,⟨⟨(R Z627 u69 69),Z3935,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u31 31),(R u46 Z2346 46),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨Z840,Z4023,Z840,Z840⟩,(R u1 Z1659 1),Z2579,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3510,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z4067,Z902,Z902⟩,Z1727,(R Z2641 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1065 6),(R u46 (R u6 Z1925 6) 46),Z2792⟩,⟨⟨Z521,Z3871,Z521,Z521⟩,(R u121 Z1257 121),Z2201,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z691 7),Z3962,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1483 32),Z2420,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4089,Z935,Z935⟩,(R u100 Z1778 100),Z2684⟩,⟨⟨Z391,Z3763,Z391,Z391⟩,(R u70 Z1102 70),(R u71 Z1988 71),(R Z2832 u53 53)⟩,⟨⟨Z563,Z3896,Z563,Z563⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),Z2265,Z3097⟩,⟨⟨Z739,Z3982,Z739,Z739⟩,(R (R Z1528 u90 90) u96 96),Z2488,Z3352⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3615,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z977 u28 28) u52 52),Z4133,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R u100 Z1836 100),(R u117 Z2736 117)⟩,⟨⟨Z443,Z3811,Z443,Z443⟩,(R u71 Z1152 71),(R u100 Z2049 100),Z2850⟩,⟨⟨(R Z601 u5 5),Z3919,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,(R u48 (R u46 Z2330 46) 48),(R u46 Z3168 46)⟩,⟨⟨(R u1 Z806 1),Z4008,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2541,Z3412⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3644,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,Z4163,Z1004,Z1004⟩,(R u117 Z1881 117),Z2770⟩,⟨⟨Z487,Z3839,Z487,Z487⟩,Z1196,(R (R Z2141 u44 44) u58 58),Z2891⟩,⟨⟨(R u6 Z638 6),Z3940,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R u48 Z2383 48),Z3246⟩,⟨⟨(R u26 Z854 26),Z4029,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u65 Z1676 65),(R Z2589 u122 122),Z3446⟩⟩⟩,⟨⟨⟨⟨Z35,Z3519,Z35,Z35⟩,⟨Z909,Z4073,Z909,Z909⟩,Z1736,(R Z2645 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3722,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1073 6),(R u70 Z1944 70),Z2797⟩,⟨⟨Z526,Z3875,Z526,Z526⟩,(R Z1263 u90 90),(R (R Z2219 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z704 7),Z3968,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1487 26),Z2425,Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3574,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z4117,Z945,Z945⟩,Z1786,Z2688⟩,⟨⟨(R u65 Z405 65),Z3776,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),(R u71 Z1997 71),(R u117 Z2836 117)⟩,⟨⟨Z573,Z3901,Z573,Z573⟩,Z1350,(R u46 Z2277 46),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u32 Z751 32),Z3988,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1571,(R u57 Z2502 57),Z3373⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3619,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z982,Z4138,Z982,Z982⟩,(R u100 Z1840 100),(R u117 Z2745 117)⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,Z1158,(R u57 Z2072 57),Z2863⟩,⟨⟨Z610,Z3925,Z610,Z610⟩,(R (R Z1422 u90 90) u96 96),(R u46 Z2335 46),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),Z4012,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1640,(R (R Z2562 u52 52) u58 58),Z3424⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z4167,Z1032,Z1032⟩,Z1889,(R Z2778 u53 53)⟩,⟨⟨Z496,Z3858,Z496,Z496⟩,(R Z1214 u96 96),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2899⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3944,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,Z1462,(R u48 Z2387 48),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u26 Z863 26),Z4034,(R u26 Z863 26),(R u26 Z863 26)⟩,(R Z1687 u105 105),Z2594,Z3486⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314263 ok2314263)
